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

public section

namespace Anneal.Stdlib.SysrootNum

open Trusted.MirAst Trusted.MirSemantics Anneal.InitLemmas Anneal.MirWp
open Anneal.Stdlib

/-!
# Zero-TCB Verified `core::num` Sysroot Contracts (`Anneal.Stdlib.SysrootNum`)

Pure mathematical specifications, algebraic laws, `evalBinOp` bridges, static
admission proofs (`BodyStaticAdmittedV2`), and Profile v2 operational contracts
for all six `SysrootNumKind` operations invoked through
`TerminatorKind.sysrootCall` across all six `IntWidth`s and both signed and
unsigned modes:
- Checked-UB `unchecked_add`, `unchecked_sub`, and `unchecked_mul`
  (`SysrootNumKind.{uncheckedAdd, uncheckedSub, uncheckedMul}`): exact
  `PureStdlibResultV2` success theorems when in bounds (`scalarInBounds`), and
  exact `.fault .undefined` + `¬ WellFormedV2` UB witnesses upon overflow or
  underflow.
- Wrapping `wrapping_add`, `wrapping_sub`, and `wrapping_mul`
  (`SysrootNumKind.{wrappingAdd, wrappingSub, wrappingMul}`): total
  `PureStdlibResultV2` theorems for both unsigned and signed integers across
  arbitrary `IntWidth` (covering wraparound boundaries), plus operational and
  pure-spec agreement laws with `unchecked_*` when no overflow occurs and clean
  divergence upon wraparound.
- A `zerocopy`-motivated multi-step compound layout offset helper
  (`uncheckedStrideOffsetBody`, computing `base + count * elem_size` via
  chained `unchecked_mul` and `unchecked_add` `TerminatorKind.sysrootCall`
  terminators) with in-bounds `PureStdlibResultV2`, per-stage and unified
  overflow `.fault .undefined` / `¬ WellFormedV2` witnesses, and negative
  soundness (`¬ PureStdlibResultV2`).

Every MIR model executes directly under Anneal's Profile v2 semantics via
`TerminatorKind.sysrootCall` with zero new `CoreCallOp` axioms.

Gap: these models wrap `TerminatorKind.sysrootCall` inside synthetic
`anneal::stdlib_model::sysroot_num::*` caller bodies (`sysrootNumCallBody`,
`uncheckedStrideOffsetBody`); automated cross-crate capture bridging to
verbatim caller bodies in downstream crates remains separate from this library.
-/

/-! ## Pure Integer Bounds, Encoding/Decoding, & Algebraic Laws -/

/-- Minimum representable mathematical integer for `(w, s)`: `0` when unsigned,
`-2^(w.bitWidth - 1)` when signed. -/
@[expose] def scalarMinInt (w : IntWidth) (s : Bool) : Int :=
  if s then Neg.neg (Int.ofNat (intWidthHalfModulus w)) else 0

/-- Exclusive upper bound for representable mathematical integers of `(w, s)`:
`2^(w.bitWidth)` when unsigned, `2^(w.bitWidth - 1)` when signed. -/
@[expose] def scalarUpperBoundInt (w : IntWidth) (s : Bool) : Int :=
  if s then Int.ofNat (intWidthHalfModulus w) else Int.ofNat (uintMod w)

/-- Inclusive maximum representable mathematical integer for `(w, s)`:
`2^(w.bitWidth) - 1` when unsigned, `2^(w.bitWidth - 1) - 1` when signed. -/
@[expose] noncomputable def scalarMaxInt (w : IntWidth) (s : Bool) : Int :=
  if s then Int.ofNat (intWidthHalfModulus w - 1) else Int.ofNat (uintMax w)

/-- Representability predicate for mathematical integer `x : Int` at integer
type `(w, s)`: `0 ≤ x < 2^bits` when unsigned (`s = false`), and
`-2^(bits-1) ≤ x < 2^(bits-1)` when signed (`s = true`). -/
@[expose] def scalarInBounds (w : IntWidth) (s : Bool) (x : Int) : Prop :=
  scalarMinInt w s ≤ x ∧ x < scalarUpperBoundInt w s

/-- Canonical two's-complement residue in `[0, uintMod w)` for `x : Int`. -/
@[expose] noncomputable def specWrapBits (w : IntWidth) (x : Int) : Nat :=
  (intEmod x (Int.ofNat (uintMod w))).toNat

/-- Pure mathematical wrapping projection of `x : Int` into the representable
range of `(w, s)`: `x mod 2^bits` in `[0, 2^bits)` when unsigned, and the
unique congruent integer in `[-2^(bits-1), 2^(bits-1))` when signed. -/
@[expose] noncomputable def specWrapInt (w : IntWidth) (s : Bool)
    (x : Int) : Int :=
  let r := specWrapBits w x
  if s then
    if Nat.blt r (intWidthHalfModulus w) then Int.ofNat r
    else Int.negSucc (uintMod w - r - 1)
  else
    Int.ofNat r

/-- Canonical `ScalarVal` encoding of `x : Int` at width `w` and signedness
`s`, matching `evalBinOp`'s `truncateBits w (bvOfInt 128 x)` payload. -/
@[expose] noncomputable def encodeScalar (w : IntWidth) (s : Bool)
    (x : Int) : ScalarVal :=
  ⟨w, s, truncateBits w (bvOfInt 128 x)⟩

/-- Exact mathematical binary operation denoted by a `SysrootNumKind`. -/
@[expose] def specSysrootMath : SysrootNumKind → Int → Int → Int
  | .uncheckedAdd, l, r => l + r
  | .uncheckedSub, l, r => l - r
  | .uncheckedMul, l, r => l * r
  | .wrappingAdd, l, r => l + r
  | .wrappingSub, l, r => l - r
  | .wrappingMul, l, r => l * r

/-- Whether a `SysrootNumKind` is checked-UB (`unchecked_*`). -/
@[expose] def sysrootKindIsUnchecked : SysrootNumKind → Bool
  | .uncheckedAdd | .uncheckedSub | .uncheckedMul => true
  | .wrappingAdd | .wrappingSub | .wrappingMul => false

/-- Wrapping counterpart of any `SysrootNumKind`. -/
@[expose] def sysrootWrappingCounterpart : SysrootNumKind → SysrootNumKind
  | .uncheckedAdd | .wrappingAdd => .wrappingAdd
  | .uncheckedSub | .wrappingSub => .wrappingSub
  | .uncheckedMul | .wrappingMul => .wrappingMul

/-- Pure wrapping mathematical specification for `SysrootNumKind` at
`(w, s)`. -/
@[expose] noncomputable def specSysrootWrapping (w : IntWidth) (s : Bool)
    (k : SysrootNumKind) (l r : Int) : Int :=
  specWrapInt w s (specSysrootMath k l r)

/-- Pure checked-UB mathematical specification for `SysrootNumKind` at `(w, s)`:
`some res` when `scalarInBounds w s res`, else `none` (corresponding to
`.fault .undefined`). -/
@[expose] def specSysrootUnchecked (w : IntWidth) (s : Bool)
    (k : SysrootNumKind) (l r : Int) : Option Int :=
  let res := specSysrootMath k l r
  if decide (scalarMinInt w s ≤ res) && decide (res < scalarUpperBoundInt w s)
  then
    some res
  else
    none

/-- Pure wrapping addition specification at `(w, s)`. -/
@[expose] noncomputable def specSysrootWrappingAdd (w : IntWidth) (s : Bool)
    (l r : Int) : Int :=
  specWrapInt w s (l + r)

/-- Pure wrapping subtraction specification at `(w, s)`. -/
@[expose] noncomputable def specSysrootWrappingSub (w : IntWidth) (s : Bool)
    (l r : Int) : Int :=
  specWrapInt w s (l - r)

/-- Pure wrapping multiplication specification at `(w, s)`. -/
@[expose] noncomputable def specSysrootWrappingMul (w : IntWidth) (s : Bool)
    (l r : Int) : Int :=
  specWrapInt w s (l * r)

/-- Pure checked-UB addition specification at `(w, s)`. -/
@[expose] def specSysrootUncheckedAdd (w : IntWidth) (s : Bool)
    (l r : Int) : Option Int :=
  specSysrootUnchecked w s .uncheckedAdd l r

/-- Pure checked-UB subtraction specification at `(w, s)`. -/
@[expose] def specSysrootUncheckedSub (w : IntWidth) (s : Bool)
    (l r : Int) : Option Int :=
  specSysrootUnchecked w s .uncheckedSub l r

/-- Pure checked-UB multiplication specification at `(w, s)`. -/
@[expose] def specSysrootUncheckedMul (w : IntWidth) (s : Bool)
    (l r : Int) : Option Int :=
  specSysrootUnchecked w s .uncheckedMul l r

/-- Pure unsigned `Nat` wrapping addition modulo `uintMod w`. -/
@[expose] noncomputable def specSysrootUintWrappingAdd (w : IntWidth)
    (a b : Nat) : Nat :=
  Nat.mod (a + b) (uintMod w)

/-- Pure unsigned `Nat` wrapping subtraction modulo `uintMod w`. -/
@[expose] noncomputable def specSysrootUintWrappingSub (w : IntWidth)
    (a b : Nat) : Nat :=
  Nat.mod (Nat.mod a (uintMod w) + (uintMod w - Nat.mod b (uintMod w)))
    (uintMod w)

/-- Pure unsigned `Nat` wrapping multiplication modulo `uintMod w`. -/
@[expose] noncomputable def specSysrootUintWrappingMul (w : IntWidth)
    (a b : Nat) : Nat :=
  Nat.mod (a * b) (uintMod w)

/-! ### Internal Constructive `Int` & `Nat` Helpers -/

private theorem sn_int_le_of_not_lt {a b : Int} (h : ¬ (a < b)) : b ≤ a := by
  cases a with
  | ofNat x =>
    cases b with
    | ofNat y =>
      cases Nat.lt_or_ge x y with
      | inl hxy => exact False.elim (h ((int_ofNat_lt_iff x y).mpr hxy))
      | inr hyx => exact (int_ofNat_le_iff y x).mpr hyx
    | negSucc y => exact int_negSucc_le_ofNat y x
  | negSucc x =>
    cases b with
    | ofNat y => exact False.elim (h (int_negSucc_lt_ofNat x y))
    | negSucc y =>
      cases Nat.lt_or_ge y x with
      | inl hyx =>
        exact False.elim (h ((int_negSucc_lt_negSucc_iff x y).mpr hyx))
      | inr hxy => exact (int_negSucc_le_negSucc_iff y x).mpr hxy

private theorem sn_int_neg_ofNat_pos {n : Nat} (h : 0 < n) :
    Neg.neg (Int.ofNat n) = Int.negSucc (n - 1) := by
  cases n with
  | zero => exact False.elim (Nat.lt_irrefl 0 h)
  | succ _ => rfl

private theorem sn_int_add_comm (a b : Int) : a + b = b + a := by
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

private theorem sn_int_mul_comm (a b : Int) : a * b = b * a := by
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

private theorem sn_int_add_zero (a : Int) : a + 0 = a := by
  cases a with
  | ofNat x => exact congrArg Int.ofNat (Nat.add_zero x)
  | negSucc x => rfl

private theorem sn_int_sub_zero (a : Int) : a - 0 = a := by
  change a + Neg.neg (Int.ofNat 0) = a
  change a + 0 = a
  exact sn_int_add_zero a

private theorem sn_int_sub_self (a : Int) : a - a = 0 := by
  cases a with
  | ofNat x =>
    rw [int_ofNat_sub_of_le (Nat.le_refl x), Nat.sub_self]
    rfl
  | negSucc x =>
    change Int.subNatNat (x + 1) (x + 1) = Int.ofNat 0
    rw [int_subNatNat_of_le (Nat.le_refl (x + 1)), Nat.sub_self]

private theorem sn_int_mul_one (a : Int) : a * 1 = a := by
  cases a with
  | ofNat x => exact congrArg Int.ofNat (Nat.mul_one x)
  | negSucc x =>
    change Int.negOfNat ((x + 1) * 1) = Int.negSucc x
    rw [Nat.mul_one]
    rfl

private theorem sn_int_mul_zero (a : Int) : a * 0 = 0 := by
  cases a with
  | ofNat x => exact congrArg Int.ofNat (Nat.mul_zero x)
  | negSucc x =>
    change Int.negOfNat ((x + 1) * 0) = Int.ofNat 0
    rw [Nat.mul_zero]
    rfl

private theorem sn_half_sub_cancel (w : IntWidth) :
    uintMod w - intWidthHalfModulus w = intWidthHalfModulus w := by
  change intWidthModulus w - intWidthHalfModulus w = intWidthHalfModulus w
  rw [intWidthModulus_eq_half_add_half w, Nat.add_sub_cancel]

private theorem sn_bool_beq_refl (b : Bool) : (b == b) = true := by
  cases b <;> rfl

private theorem sn_same_scalar_guard_false (w : IntWidth) (s : Bool) :
    (!(IntWidth.beq w w && (s == s))) = false := by
  rw [stdlib_intWidth_beq_refl w, sn_bool_beq_refl s]
  rfl

private theorem sn_checkValV2_int_meta {w : IntWidth} {s : Bool}
    {a : ScalarVal} (h : checkValV2 (.scalar a) (.int w s) = true) :
    a.width = w ∧ a.signed = s ∧ truncateBits w a.bits = a.bits := by
  let ⟨bits, hEq, hTrunc⟩ := checkVal_int_iff.mp h
  injection hEq with hSv
  subst hSv
  exact ⟨rfl, rfl, hTrunc⟩

private theorem sn_bits_lt_uintMod {w : IntWidth} {bits : BitVec 128}
    (hTrunc : truncateBits w bits = bits) :
    bits.toNat < uintMod w := by
  have hMod : (truncateBits w bits).toNat = Nat.mod bits.toNat (uintMod w) :=
    toNat_truncateBits w bits
  rw [hTrunc] at hMod
  rw [hMod]
  exact nat_mod_lt bits.toNat (uintMod_pos w)

private theorem sn_scalar_eq_of_width_signed_toNat {a b : ScalarVal}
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

/-! ### Bounds, Encoding/Decoding, and Pure Algebraic Theorems -/

/-- Unsigned `scalarInBounds` characterization on `Int`. -/
theorem scalarInBounds_unsigned_int_iff (w : IntWidth) (x : Int) :
    scalarInBounds w false x ↔ (0 ≤ x ∧ x < Int.ofNat (uintMod w)) :=
  Iff.rfl

/-- Unsigned `scalarInBounds` characterization on `Int.ofNat n`. -/
theorem scalarInBounds_unsigned_ofNat_iff (w : IntWidth) (n : Nat) :
    scalarInBounds w false (Int.ofNat n) ↔ n < uintMod w := by
  constructor
  · intro h
    exact (int_ofNat_lt_iff n (uintMod w)).mp h.2
  · intro hLt
    exact ⟨int_ofNat_zero_le n, (int_ofNat_lt_iff n (uintMod w)).mpr hLt⟩

/-- Signed `scalarInBounds` characterization on `Int`. -/
theorem scalarInBounds_signed_iff (w : IntWidth) (x : Int) :
    scalarInBounds w true x ↔
      (Neg.neg (Int.ofNat (intWidthHalfModulus w)) ≤ x ∧
        x < Int.ofNat (intWidthHalfModulus w)) :=
  Iff.rfl

/-- `0` is always in bounds for every `(w, s)`. -/
theorem scalarInBounds_zero (w : IntWidth) (s : Bool) :
    scalarInBounds w s 0 := by
  cases s with
  | false =>
    exact ⟨int_le_refl 0, (int_ofNat_lt_iff 0 (uintMod w)).mpr (uintMod_pos w)⟩
  | true =>
    change Neg.neg (Int.ofNat (intWidthHalfModulus w)) ≤ 0 ∧
      0 < Int.ofNat (intWidthHalfModulus w)
    rw [sn_int_neg_ofNat_pos (intWidthHalfModulus_pos w)]
    exact ⟨int_negSucc_le_ofNat _ 0,
      (int_ofNat_lt_iff 0 (intWidthHalfModulus w)).mpr
        (intWidthHalfModulus_pos w)⟩

/-- `scalarMinInt w s` is always in bounds. -/
theorem scalarInBounds_min (w : IntWidth) (s : Bool) :
    scalarInBounds w s (scalarMinInt w s) := by
  cases s with
  | false => exact scalarInBounds_zero w false
  | true =>
    change Neg.neg (Int.ofNat (intWidthHalfModulus w)) ≤
        Neg.neg (Int.ofNat (intWidthHalfModulus w)) ∧
      Neg.neg (Int.ofNat (intWidthHalfModulus w)) <
        Int.ofNat (intWidthHalfModulus w)
    rw [sn_int_neg_ofNat_pos (intWidthHalfModulus_pos w)]
    exact ⟨int_le_refl _, int_negSucc_lt_ofNat _ _⟩

/-- `scalarMaxInt w s` is always in bounds. -/
theorem scalarInBounds_max (w : IntWidth) (s : Bool) :
    scalarInBounds w s (scalarMaxInt w s) := by
  cases s with
  | false =>
    change (0 : Int) ≤ Int.ofNat (uintMod w - 1) ∧
      Int.ofNat (uintMod w - 1) < Int.ofNat (uintMod w)
    exact ⟨int_ofNat_zero_le _,
      (int_ofNat_lt_iff _ _).mpr (Nat.sub_lt (uintMod_pos w) Nat.zero_lt_one)⟩
  | true =>
    change Neg.neg (Int.ofNat (intWidthHalfModulus w)) ≤
        Int.ofNat (intWidthHalfModulus w - 1) ∧
      Int.ofNat (intWidthHalfModulus w - 1) <
        Int.ofNat (intWidthHalfModulus w)
    rw [sn_int_neg_ofNat_pos (intWidthHalfModulus_pos w)]
    exact ⟨int_negSucc_le_ofNat _ _,
      (int_ofNat_lt_iff _ _).mpr
        (Nat.sub_lt (intWidthHalfModulus_pos w) Nat.zero_lt_one)⟩

/-- `specWrapBits w (Int.ofNat n) = Nat.mod n (uintMod w)`. -/
theorem specWrapBits_ofNat (w : IntWidth) (n : Nat) :
    specWrapBits w (Int.ofNat n) = Nat.mod n (uintMod w) :=
  rfl

/-- `specWrapBits w (Int.negSucc m) = uintMod w - (Nat.mod m (uintMod w) + 1)`.
-/
theorem specWrapBits_negSucc (w : IntWidth) (m : Nat) :
    specWrapBits w (Int.negSucc m) =
      uintMod w - (Nat.mod m (uintMod w) + 1) := by
  unfold specWrapBits
  rw [intEmod_negSucc_of_pos m (uintMod w) (uintMod_pos w)]
  rfl

/-- `specWrapBits w x` always lies strictly below `uintMod w`. -/
theorem specWrapBits_lt_uintMod (w : IntWidth) (x : Int) :
    specWrapBits w x < uintMod w := by
  cases x with
  | ofNat n =>
    rw [specWrapBits_ofNat]
    exact nat_mod_lt n (uintMod_pos w)
  | negSucc m =>
    rw [specWrapBits_negSucc]
    exact Nat.sub_lt (uintMod_pos w) (Nat.zero_lt_succ _)

/-- `(encodeScalar w s x).bits.toNat = specWrapBits w x` across all widths,
signedness modes, and mathematical integers `x : Int`. -/
theorem encodeScalar_toNat (w : IntWidth) (s : Bool) (x : Int) :
    (encodeScalar w s x).bits.toNat = specWrapBits w x := by
  unfold encodeScalar
  dsimp only
  cases x with
  | ofNat n =>
    rw [truncateBits_bvOfInt_ofNat_toNat, specWrapBits_ofNat]
  | negSucc m =>
    rw [truncateBits_bvOfInt_negSucc_toNat, specWrapBits_negSucc]

/-- `encodeScalar w s x` always satisfies `checkValV2` at `.int w s`. -/
theorem checkValV2_encodeScalar (w : IntWidth) (s : Bool) (x : Int) :
    checkValV2 (.scalar (encodeScalar w s x)) (.int w s) = true := by
  change checkVal (.scalar (encodeScalar w s x)) (.int w s) = true
  exact checkVal_int_iff.mpr
    ⟨truncateBits w (bvOfInt 128 x), rfl, truncateBits_idem w _⟩

/-- On unsigned `Int.ofNat n`, `encodeScalar w false (Int.ofNat n)` equals
`mkUint w n`. -/
theorem encodeScalar_ofNat_unsigned (w : IntWidth) (n : Nat) :
    encodeScalar w false (Int.ofNat n) = mkUint w n := by
  refine sn_scalar_eq_of_width_signed_toNat rfl rfl ?_
  rw [encodeScalar_toNat, specWrapBits_ofNat]
  unfold mkUint
  dsimp only
  rw [truncateBits_ofNat_toNat]

/-- Every `ScalarVal` decodes inside `scalarInBounds sv.width sv.signed`. -/
theorem decodeScalar_inBounds (sv : ScalarVal) :
    scalarInBounds sv.width sv.signed (decodeScalar sv) := by
  cases sv with
  | mk w s bits =>
    have hModLt : (truncateBits w bits).toNat < uintMod w := by
      rw [toNat_truncateBits]
      exact nat_mod_lt bits.toNat (uintMod_pos w)
    cases s with
    | false =>
      unfold decodeScalar scalarInBounds scalarMinInt scalarUpperBoundInt
      dsimp only
      exact ⟨int_ofNat_zero_le _, (int_ofNat_lt_iff _ _).mpr hModLt⟩
    | true =>
      unfold scalarInBounds scalarMinInt scalarUpperBoundInt
      dsimp only
      rw [sn_int_neg_ofNat_pos (intWidthHalfModulus_pos w)]
      have hDecEq : decodeScalar ⟨w, true, bits⟩ =
          decodeScalar ⟨w, true, truncateBits w bits⟩ := by
        unfold decodeScalar
        dsimp only
        rw [truncateBits_idem]
      rw [hDecEq]
      cases Nat.lt_or_ge (truncateBits w bits).toNat
          (intWidthHalfModulus w) with
      | inl hLt =>
        rw [decodeScalar_signed_of_lt_half hLt]
        exact ⟨int_negSucc_le_ofNat _ _, (int_ofNat_lt_iff _ _).mpr hLt⟩
      | inr hGe =>
        rw [decodeScalar_signed_of_ge_half hGe hModLt]
        refine ⟨?_, int_negSucc_lt_ofNat _ _⟩
        apply (int_negSucc_le_negSucc_iff _ _).mpr
        have h1 : uintMod w - (truncateBits w bits).toNat ≤
            uintMod w - intWidthHalfModulus w :=
          Nat.sub_le_sub_left hGe (uintMod w)
        rw [sn_half_sub_cancel w] at h1
        exact Nat.sub_le_sub_right h1 1

/-- Decoding `encodeScalar w s x` recovers `specWrapInt w s x`. -/
theorem decodeScalar_encodeScalar (w : IntWidth) (s : Bool) (x : Int) :
    decodeScalar (encodeScalar w s x) = specWrapInt w s x := by
  have hToNat : (truncateBits w (bvOfInt 128 x)).toNat = specWrapBits w x :=
    encodeScalar_toNat w s x
  have hLtMod : (truncateBits w (bvOfInt 128 x)).toNat < uintMod w := by
    rw [hToNat]
    exact specWrapBits_lt_uintMod w x
  cases s with
  | false =>
    change Int.ofNat (truncateBits w (truncateBits w (bvOfInt 128 x))).toNat =
      Int.ofNat (specWrapBits w x)
    rw [truncateBits_idem, hToNat]
  | true =>
    change decodeScalar ⟨w, true, truncateBits w (bvOfInt 128 x)⟩ =
      if Nat.blt (specWrapBits w x) (intWidthHalfModulus w) then
        Int.ofNat (specWrapBits w x)
      else Int.negSucc (uintMod w - specWrapBits w x - 1)
    cases Nat.lt_or_ge (specWrapBits w x) (intWidthHalfModulus w) with
    | inl hLt =>
      have hBlt : Nat.blt (specWrapBits w x) (intWidthHalfModulus w) = true :=
        nat_blt_true hLt
      rw [hBlt, decodeScalar_signed_of_lt_half (by rw [hToNat]; exact hLt),
        hToNat]
      rfl
    | inr hGe =>
      have hBlt : Nat.blt (specWrapBits w x) (intWidthHalfModulus w) = false :=
        nat_blt_false hGe
      rw [hBlt, decodeScalar_signed_of_ge_half (by rw [hToNat]; exact hGe)
        hLtMod, hToNat]
      rfl

/-- `encodeScalar w s (decodeScalar sv) = sv` for every valid scalar `sv` at
`.int w s`. -/
theorem encodeScalar_decodeScalar {w : IntWidth} {s : Bool} {sv : ScalarVal}
    (h : checkValV2 (.scalar sv) (.int w s) = true) :
    encodeScalar w s (decodeScalar sv) = sv := by
  let ⟨hW, hS, hTrunc⟩ := sn_checkValV2_int_meta h
  cases sv with
  | mk sw ss bits =>
    dsimp only at hW hS hTrunc
    subst hW
    subst hS
    have hLtMod : bits.toNat < uintMod sw := sn_bits_lt_uintMod hTrunc
    refine sn_scalar_eq_of_width_signed_toNat rfl rfl ?_
    rw [encodeScalar_toNat]
    cases ss with
    | false =>
      rw [decodeScalar_unsigned_of_lt hLtMod, specWrapBits_ofNat,
        nat_mod_eq_of_lt hLtMod]
    | true =>
      cases Nat.lt_or_ge bits.toNat (intWidthHalfModulus sw) with
      | inl hLt =>
        rw [decodeScalar_signed_of_lt_half hLt, specWrapBits_ofNat,
          nat_mod_eq_of_lt hLtMod]
      | inr hGe =>
        rw [decodeScalar_signed_of_ge_half hGe hLtMod, specWrapBits_negSucc]
        have hDiffPos : 0 < uintMod sw - bits.toNat := Nat.sub_pos_of_lt hLtMod
        have hPredLt : uintMod sw - bits.toNat - 1 < uintMod sw :=
          Nat.lt_of_lt_of_le (Nat.sub_lt hDiffPos Nat.zero_lt_one)
            (Nat.sub_le (uintMod sw) bits.toNat)
        rw [nat_mod_eq_of_lt hPredLt, Nat.sub_add_cancel hDiffPos,
          nat_sub_sub_self (Nat.le_of_lt hLtMod)]

/-- `specWrapInt w s x` always lies in `scalarInBounds w s`. -/
theorem specWrapInt_inBounds (w : IntWidth) (s : Bool) (x : Int) :
    scalarInBounds w s (specWrapInt w s x) := by
  rw [← decodeScalar_encodeScalar w s x]
  exact decodeScalar_inBounds (encodeScalar w s x)

/-- Whenever `scalarInBounds w s x` holds, `specWrapInt w s x = x`. -/
theorem specWrapInt_eq_self_of_inBounds {w : IntWidth} {s : Bool} {x : Int}
    (h : scalarInBounds w s x) :
    specWrapInt w s x = x := by
  cases s with
  | false =>
    let ⟨hLo, hHi⟩ := (scalarInBounds_unsigned_int_iff w x).mp h
    cases x with
    | negSucc m => exact False.elim (int_not_ofNat_le_negSucc 0 m hLo)
    | ofNat n =>
      have hLt : n < uintMod w := (int_ofNat_lt_iff n (uintMod w)).mp hHi
      change Int.ofNat (specWrapBits w (Int.ofNat n)) = Int.ofNat n
      rw [specWrapBits_ofNat, nat_mod_eq_of_lt hLt]
  | true =>
    let ⟨hLo, hHi⟩ := (scalarInBounds_signed_iff w x).mp h
    rw [sn_int_neg_ofNat_pos (intWidthHalfModulus_pos w)] at hLo
    change (if Nat.blt (specWrapBits w x) (intWidthHalfModulus w) then
        Int.ofNat (specWrapBits w x)
      else Int.negSucc (uintMod w - specWrapBits w x - 1)) = x
    cases x with
    | ofNat n =>
      have hLtHalf : n < intWidthHalfModulus w :=
        (int_ofNat_lt_iff n (intWidthHalfModulus w)).mp hHi
      have hLtMod : n < uintMod w :=
        Nat.lt_trans hLtHalf (intWidthHalfModulus_lt_modulus w)
      rw [specWrapBits_ofNat, nat_mod_eq_of_lt hLtMod, nat_blt_true hLtHalf]
      rfl
    | negSucc m =>
      have hLePred : m ≤ intWidthHalfModulus w - 1 :=
        (int_negSucc_le_negSucc_iff _ _).mp hLo
      have hLtHalf : m < intWidthHalfModulus w :=
        Nat.lt_of_le_of_lt hLePred
          (Nat.sub_lt (intWidthHalfModulus_pos w) Nat.zero_lt_one)
      have hLtMod : m < uintMod w :=
        Nat.lt_trans hLtHalf (intWidthHalfModulus_lt_modulus w)
      have hSuccLeHalf : m + 1 ≤ intWidthHalfModulus w :=
        Nat.succ_le_of_lt hLtHalf
      have hGeHalf : intWidthHalfModulus w ≤ uintMod w - (m + 1) := by
        have h1 : intWidthHalfModulus w + (m + 1) ≤ uintMod w := by
          change intWidthHalfModulus w + (m + 1) ≤ intWidthModulus w
          rw [intWidthModulus_eq_half_add_half w]
          exact Nat.add_le_add_left hSuccLeHalf (intWidthHalfModulus w)
        have h2 := Nat.sub_le_sub_right h1 (m + 1)
        rw [Nat.add_sub_cancel] at h2
        exact h2
      rw [specWrapBits_negSucc, nat_mod_eq_of_lt hLtMod, nat_blt_false hGeHalf]
      change Int.negSucc (uintMod w - (uintMod w - (m + 1)) - 1) =
        Int.negSucc m
      rw [nat_sub_sub_self (Nat.succ_le_of_lt hLtMod)]
      rfl

/-- Whenever `¬ scalarInBounds w s x`, wrapping strictly changes the value
(`specWrapInt w s x ≠ x`). -/
theorem specWrapInt_ne_self_of_not_inBounds {w : IntWidth} {s : Bool} {x : Int}
    (h : ¬ scalarInBounds w s x) :
    specWrapInt w s x ≠ x := fun hEq =>
  h (hEq ▸ specWrapInt_inBounds w s x)

/-- Exact characterization of when wrapping is lossless:
`specWrapInt w s x = x ↔ scalarInBounds w s x`. -/
theorem specWrapInt_eq_self_iff (w : IntWidth) (s : Bool) (x : Int) :
    specWrapInt w s x = x ↔ scalarInBounds w s x :=
  ⟨fun hEq => hEq ▸ specWrapInt_inBounds w s x, specWrapInt_eq_self_of_inBounds⟩

/-- `specWrapInt w s` is idempotent. -/
theorem specWrapInt_idem (w : IntWidth) (s : Bool) (x : Int) :
    specWrapInt w s (specWrapInt w s x) = specWrapInt w s x :=
  specWrapInt_eq_self_of_inBounds (specWrapInt_inBounds w s x)

/-- `specSysrootWrappingAdd` is commutative. -/
theorem specSysrootWrappingAdd_comm (w : IntWidth) (s : Bool) (l r : Int) :
    specSysrootWrappingAdd w s l r = specSysrootWrappingAdd w s r l := by
  unfold specSysrootWrappingAdd
  rw [sn_int_add_comm l r]

/-- `specSysrootWrappingMul` is commutative. -/
theorem specSysrootWrappingMul_comm (w : IntWidth) (s : Bool) (l r : Int) :
    specSysrootWrappingMul w s l r = specSysrootWrappingMul w s r l := by
  unfold specSysrootWrappingMul
  rw [sn_int_mul_comm l r]

/-- `specSysrootUncheckedAdd` is commutative. -/
theorem specSysrootUncheckedAdd_comm (w : IntWidth) (s : Bool) (l r : Int) :
    specSysrootUncheckedAdd w s l r = specSysrootUncheckedAdd w s r l := by
  unfold specSysrootUncheckedAdd specSysrootUnchecked
  dsimp only [specSysrootMath]
  rw [sn_int_add_comm l r]

/-- `specSysrootUncheckedMul` is commutative. -/
theorem specSysrootUncheckedMul_comm (w : IntWidth) (s : Bool) (l r : Int) :
    specSysrootUncheckedMul w s l r = specSysrootUncheckedMul w s r l := by
  unfold specSysrootUncheckedMul specSysrootUnchecked
  dsimp only [specSysrootMath]
  rw [sn_int_mul_comm l r]

/-- Right additive identity for wrapping addition on in-bounds inputs. -/
theorem specSysrootWrappingAdd_zero_right {w : IntWidth} {s : Bool} {l : Int}
    (hl : scalarInBounds w s l) :
    specSysrootWrappingAdd w s l 0 = l := by
  unfold specSysrootWrappingAdd
  rw [sn_int_add_zero l]
  exact specWrapInt_eq_self_of_inBounds hl

/-- Right subtractive identity for wrapping subtraction on in-bounds inputs. -/
theorem specSysrootWrappingSub_zero_right {w : IntWidth} {s : Bool} {l : Int}
    (hl : scalarInBounds w s l) :
    specSysrootWrappingSub w s l 0 = l := by
  unfold specSysrootWrappingSub
  rw [sn_int_sub_zero l]
  exact specWrapInt_eq_self_of_inBounds hl

/-- Self-cancellation law `wrapping_sub(x, x) = 0`. -/
theorem specSysrootWrappingSub_self (w : IntWidth) (s : Bool) (x : Int) :
    specSysrootWrappingSub w s x x = 0 := by
  unfold specSysrootWrappingSub
  rw [sn_int_sub_self x]
  exact specWrapInt_eq_self_of_inBounds (scalarInBounds_zero w s)

/-- Right multiplicative identity for wrapping multiplication on in-bounds
inputs. -/
theorem specSysrootWrappingMul_one_right {w : IntWidth} {s : Bool} {l : Int}
    (hl : scalarInBounds w s l) :
    specSysrootWrappingMul w s l 1 = l := by
  unfold specSysrootWrappingMul
  rw [sn_int_mul_one l]
  exact specWrapInt_eq_self_of_inBounds hl

/-- Right multiplicative annihilation law `wrapping_mul(x, 0) = 0`. -/
theorem specSysrootWrappingMul_zero_right (w : IntWidth) (s : Bool) (x : Int) :
    specSysrootWrappingMul w s x 0 = 0 := by
  unfold specSysrootWrappingMul
  rw [sn_int_mul_zero x]
  exact specWrapInt_eq_self_of_inBounds (scalarInBounds_zero w s)

/-- Pure agreement law: when the exact mathematical result is in bounds,
`specSysrootWrapping` equals the exact result and `specSysrootUnchecked` returns
`some` of that identical value. -/
theorem specSysrootWrapping_agrees_unchecked_of_inBounds {w : IntWidth}
    {s : Bool} {k : SysrootNumKind} {l r : Int}
    (hIn : scalarInBounds w s (specSysrootMath k l r)) :
    specSysrootWrapping w s k l r = specSysrootMath k l r ∧
    specSysrootUnchecked w s k l r = some (specSysrootWrapping w s k l r) := by
  have hWrap : specSysrootWrapping w s k l r = specSysrootMath k l r :=
    specWrapInt_eq_self_of_inBounds hIn
  refine ⟨hWrap, ?_⟩
  unfold specSysrootUnchecked
  dsimp only
  rw [decide_eq_true hIn.1, decide_eq_true hIn.2, hWrap]
  rfl

/-- Pure divergence law: when the exact mathematical result overflows or
underflows, `specSysrootUnchecked` is `none` and `specSysrootWrapping` differs
strictly from the mathematical result. -/
theorem specSysrootWrapping_diverges_unchecked_of_overflow {w : IntWidth}
    {s : Bool} {k : SysrootNumKind} {l r : Int}
    (hOvf : ¬ scalarInBounds w s (specSysrootMath k l r)) :
    specSysrootWrapping w s k l r ≠ specSysrootMath k l r ∧
    specSysrootUnchecked w s k l r = none := by
  refine ⟨specWrapInt_ne_self_of_not_inBounds hOvf, ?_⟩
  unfold specSysrootUnchecked
  dsimp only
  cases hLo : decide (scalarMinInt w s ≤ specSysrootMath k l r) with
  | false => rfl
  | true =>
    cases hHi : decide (specSysrootMath k l r < scalarUpperBoundInt w s) with
    | false => rfl
    | true =>
      exact False.elim (hOvf ⟨of_decide_eq_true hLo, of_decide_eq_true hHi⟩)

/-- Unsigned wraparound boundary: `uN::MAX.wrapping_add(1) = 0` for every
`IntWidth`. -/
theorem specSysrootWrappingAdd_uintMax_one (w : IntWidth) :
    specSysrootWrappingAdd w false (Int.ofNat (uintMax w)) 1 = 0 := by
  change Int.ofNat (specWrapBits w (Int.ofNat (uintMod w - 1) + Int.ofNat 1)) =
    Int.ofNat 0
  rw [int_ofNat_add, specWrapBits_ofNat, Nat.sub_add_cancel (uintMod_pos w),
    nat_mod_self]

/-- Unsigned wraparound boundary: `0uN.wrapping_sub(1) = uN::MAX` for every
`IntWidth`. -/
theorem specSysrootWrappingSub_zero_one_unsigned (w : IntWidth) :
    specSysrootWrappingSub w false 0 1 = Int.ofNat (uintMax w) := by
  change Int.ofNat (specWrapBits w (Int.negSucc 0)) = Int.ofNat (uintMod w - 1)
  rw [specWrapBits_negSucc, nat_zero_mod]

/-- Signed wraparound boundary: `iN::MAX.wrapping_add(1) = iN::MIN` for every
`IntWidth`. -/
theorem specSysrootWrappingAdd_signedMax_one (w : IntWidth) :
    specSysrootWrappingAdd w true (scalarMaxInt w true) 1 =
      scalarMinInt w true := by
  change (if Nat.blt
        (specWrapBits w (Int.ofNat (intWidthHalfModulus w - 1) + Int.ofNat 1))
        (intWidthHalfModulus w) then
      Int.ofNat
        (specWrapBits w (Int.ofNat (intWidthHalfModulus w - 1) + Int.ofNat 1))
    else
      Int.negSucc
        (uintMod w -
          specWrapBits w (Int.ofNat (intWidthHalfModulus w - 1) + Int.ofNat 1) -
          1)) =
    Neg.neg (Int.ofNat (intWidthHalfModulus w))
  rw [int_ofNat_add, Nat.sub_add_cancel (intWidthHalfModulus_pos w),
    specWrapBits_ofNat, nat_mod_eq_of_lt (intWidthHalfModulus_lt_modulus w),
    nat_blt_false (Nat.le_refl _)]
  change Int.negSucc (uintMod w - intWidthHalfModulus w - 1) =
    Neg.neg (Int.ofNat (intWidthHalfModulus w))
  rw [sn_half_sub_cancel w, sn_int_neg_ofNat_pos (intWidthHalfModulus_pos w)]

/-- Signed wraparound boundary: `iN::MIN.wrapping_sub(1) = iN::MAX` for every
`IntWidth`. -/
theorem specSysrootWrappingSub_signedMin_one (w : IntWidth) :
    specSysrootWrappingSub w true (scalarMinInt w true) 1 =
      scalarMaxInt w true := by
  change (if Nat.blt
        (specWrapBits w (Neg.neg (Int.ofNat (intWidthHalfModulus w)) - 1))
        (intWidthHalfModulus w) then
      Int.ofNat
        (specWrapBits w (Neg.neg (Int.ofNat (intWidthHalfModulus w)) - 1))
    else
      Int.negSucc
        (uintMod w -
          specWrapBits w (Neg.neg (Int.ofNat (intWidthHalfModulus w)) - 1) -
          1)) =
    Int.ofNat (intWidthHalfModulus w - 1)
  rw [sn_int_neg_ofNat_pos (intWidthHalfModulus_pos w)]
  have hSub : Int.negSucc (intWidthHalfModulus w - 1) - 1 =
      Int.negSucc (intWidthHalfModulus w) := by
    change Int.negSucc ((intWidthHalfModulus w - 1) + 0 + 1) =
      Int.negSucc (intWidthHalfModulus w)
    rw [Nat.add_zero, Nat.sub_add_cancel (intWidthHalfModulus_pos w)]
  rw [hSub, specWrapBits_negSucc,
    nat_mod_eq_of_lt (intWidthHalfModulus_lt_modulus w)]
  have hDiff : uintMod w - (intWidthHalfModulus w + 1) =
      intWidthHalfModulus w - 1 := by
    rw [Nat.sub_add_eq, sn_half_sub_cancel w]
  rw [hDiff,
    nat_blt_true (Nat.sub_lt (intWidthHalfModulus_pos w) Nat.zero_lt_one)]
  rfl

/-- Signed wraparound boundary: `iN::MIN.wrapping_mul(-1) = iN::MIN` for every
`IntWidth`. -/
theorem specSysrootWrappingMul_signedMin_negOne (w : IntWidth) :
    specSysrootWrappingMul w true (scalarMinInt w true) (Neg.neg 1) =
      scalarMinInt w true := by
  change (if Nat.blt
        (specWrapBits w
          (Neg.neg (Int.ofNat (intWidthHalfModulus w)) * Neg.neg 1))
        (intWidthHalfModulus w) then
      Int.ofNat
        (specWrapBits w
          (Neg.neg (Int.ofNat (intWidthHalfModulus w)) * Neg.neg 1))
    else
      Int.negSucc
        (uintMod w -
          specWrapBits w
            (Neg.neg (Int.ofNat (intWidthHalfModulus w)) * Neg.neg 1) -
          1)) =
    Neg.neg (Int.ofNat (intWidthHalfModulus w))
  rw [sn_int_neg_ofNat_pos (intWidthHalfModulus_pos w)]
  have hMul : Int.negSucc (intWidthHalfModulus w - 1) * Neg.neg 1 =
      Int.ofNat (intWidthHalfModulus w) := by
    change Int.ofNat ((intWidthHalfModulus w - 1 + 1) * 1) =
      Int.ofNat (intWidthHalfModulus w)
    rw [Nat.mul_one, Nat.sub_add_cancel (intWidthHalfModulus_pos w)]
  rw [hMul, specWrapBits_ofNat,
    nat_mod_eq_of_lt (intWidthHalfModulus_lt_modulus w),
    nat_blt_false (Nat.le_refl _)]
  change Int.negSucc (uintMod w - intWidthHalfModulus w - 1) =
    Int.negSucc (intWidthHalfModulus w - 1)
  rw [sn_half_sub_cancel w]

/-- Unsigned `Nat` bridge for `specSysrootWrappingAdd`. -/
theorem specSysrootWrappingAdd_unsigned_eq_nat (w : IntWidth) (a b : Nat) :
    specSysrootWrappingAdd w false (Int.ofNat a) (Int.ofNat b) =
      Int.ofNat (specSysrootUintWrappingAdd w a b) :=
  rfl

/-- Unsigned `Nat` bridge for `specSysrootWrappingMul`. -/
theorem specSysrootWrappingMul_unsigned_eq_nat (w : IntWidth) (a b : Nat) :
    specSysrootWrappingMul w false (Int.ofNat a) (Int.ofNat b) =
      Int.ofNat (specSysrootUintWrappingMul w a b) :=
  rfl

/-- Unsigned `Nat` bridge for `specSysrootWrappingSub` when `a, b < uintMod w`.
-/
theorem specSysrootWrappingSub_unsigned_eq_nat (w : IntWidth) {a b : Nat}
    (ha : a < uintMod w) (hb : b < uintMod w) :
    specSysrootWrappingSub w false (Int.ofNat a) (Int.ofNat b) =
      Int.ofNat (specSysrootUintWrappingSub w a b) := by
  change Int.ofNat (specWrapBits w (Int.ofNat a - Int.ofNat b)) =
    Int.ofNat (Nat.mod (Nat.mod a (uintMod w) +
      (uintMod w - Nat.mod b (uintMod w))) (uintMod w))
  rw [nat_mod_eq_of_lt ha, nat_mod_eq_of_lt hb]
  cases Nat.lt_or_ge a b with
  | inr hGe =>
    rw [int_ofNat_sub_of_le hGe, specWrapBits_ofNat]
    have hDiffLt : a - b < uintMod w :=
      Nat.lt_of_le_of_lt (Nat.sub_le a b) ha
    rw [nat_mod_eq_of_lt hDiffLt]
    have hSum : a + (uintMod w - b) = (a - b) + uintMod w := by
      have h1 : a + (uintMod w - b) = (a - b) + b + (uintMod w - b) := by
        rw [Nat.sub_add_cancel hGe]
      rw [h1, Nat.add_assoc, Nat.add_sub_of_le (Nat.le_of_lt hb)]
    rw [hSum, nat_add_mod_self_right, nat_mod_eq_of_lt hDiffLt]
  | inl hLt =>
    rw [int_ofNat_sub_of_lt hLt, specWrapBits_negSucc]
    have hPredLt : b - a - 1 < uintMod w :=
      Nat.lt_of_le_of_lt (Nat.le_trans (Nat.sub_le _ 1) (Nat.sub_le b a)) hb
    rw [nat_mod_eq_of_lt hPredLt, Nat.sub_add_cancel (Nat.sub_pos_of_lt hLt)]
    have hSum : (b - a) + (a + (uintMod w - b)) = uintMod w := by
      rw [← Nat.add_assoc, Nat.sub_add_cancel (Nat.le_of_lt hLt),
        Nat.add_sub_of_le (Nat.le_of_lt hb)]
    have hWrapLt : a + (uintMod w - b) < uintMod w := by
      have hPos := Nat.sub_pos_of_lt hLt
      have h := Nat.lt_add_of_pos_left (n := a + (uintMod w - b)) hPos
      rw [hSum] at h
      exact h
    rw [nat_mod_eq_of_lt hWrapLt]
    exact congrArg Int.ofNat
      (Nat.sub_eq_of_eq_add (by rw [Nat.add_comm]; exact hSum.symm))

/-! ## `evalBinOp` Characterization Bridges (`sysrootNumBinOp`) -/

private theorem overflow_decide_false_of_inBounds {w : IntWidth} {s : Bool}
    {x : Int} (h : scalarInBounds w s x) :
    decide (x < scalarMinInt w s ∨ x ≥ scalarUpperBoundInt w s) = false := by
  apply decide_eq_false
  intro hOr
  cases hOr with
  | inl hLt => exact int_not_lt_of_ge h.1 hLt
  | inr hGe => exact int_not_le_of_gt h.2 hGe

private theorem overflow_decide_true_of_not_inBounds {w : IntWidth} {s : Bool}
    {x : Int} (h : ¬ scalarInBounds w s x) :
    decide (x < scalarMinInt w s ∨ x ≥ scalarUpperBoundInt w s) = true := by
  cases hLo : decide (x < scalarMinInt w s) with
  | true => exact decide_eq_true (Or.inl (of_decide_eq_true hLo))
  | false =>
    have hGeMin : scalarMinInt w s ≤ x :=
      sn_int_le_of_not_lt (of_decide_eq_false hLo)
    cases hHi : decide (x < scalarUpperBoundInt w s) with
    | true => exact False.elim (h ⟨hGeMin, of_decide_eq_true hHi⟩)
    | false =>
      have hGeUpper : scalarUpperBoundInt w s ≤ x :=
        sn_int_le_of_not_lt (of_decide_eq_false hHi)
      exact decide_eq_true (Or.inr hGeUpper)

private theorem evalArithOp_unchecked_finish (w : IntWidth) (s : Bool)
    (result : Int) :
    (match truncateScalar w s result with
      | .error k => (Except.error k : Except FaultKind Val)
      | .ok (val, lossy) =>
        if (((if s then
              decide (result < Neg.neg (HPow.hPow (2 : Int) 127)) ||
                decide (result ≥ HPow.hPow (2 : Int) 127)
            else
              decide (result < 0) ||
                decide (result ≥ HPow.hPow (2 : Int) 128)) ||
            lossy) && true) then
          Except.error .undefined
        else if false then
          Except.ok (.tuple [.scalar val, .bool
            ((if s then
                decide (result < Neg.neg (HPow.hPow (2 : Int) 127)) ||
                  decide (result ≥ HPow.hPow (2 : Int) 127)
              else
                decide (result < 0) ||
                  decide (result ≥ HPow.hPow (2 : Int) 128)) ||
              lossy)])
        else
          Except.ok (.scalar val)) =
      if decide (result < scalarMinInt w s ∨
          result ≥ scalarUpperBoundInt w s) then
        Except.error .undefined
      else
        Except.ok (.scalar (encodeScalar w s result)) := by
  cases s with
  | false =>
    rw [truncateScalar_unsigned_eq]
    dsimp only
    rw [ite_bool_false (b := false) rfl, unsigned_overflow_flag_eq w result,
      Bool.and_true]
    change _ = if decide (result < 0 ∨ result ≥ Int.ofNat (uintMod w)) then
        (Except.error FaultKind.undefined : Except FaultKind Val)
      else Except.ok (Val.scalar (encodeScalar w false result))
    cases decide (result < 0 ∨ result ≥ Int.ofNat (uintMod w)) <;> rfl
  | true =>
    rw [truncateScalar_signed_eq]
    dsimp only
    rw [ite_bool_true (b := true) rfl, signed_overflow_flag_eq w result,
      Bool.and_true]
    change _ = if decide (result < Neg.neg (Int.ofNat (intWidthHalfModulus w)) ∨
          result ≥ Int.ofNat (intWidthHalfModulus w)) then
        (Except.error FaultKind.undefined : Except FaultKind Val)
      else Except.ok (Val.scalar (encodeScalar w true result))
    cases decide (result < Neg.neg (Int.ofNat (intWidthHalfModulus w)) ∨
      result ≥ Int.ofNat (intWidthHalfModulus w)) <;> rfl

private theorem evalArithOp_addUnchecked_eq (w : IntWidth) (s : Bool)
    (l r : Int) :
    evalArithOp .addUnchecked w s l r =
      if decide (l + r < scalarMinInt w s ∨
          l + r ≥ scalarUpperBoundInt w s) then
        .error .undefined
      else
        .ok (.scalar (encodeScalar w s (l + r))) := by
  cases s with
  | false => exact evalArithOp_unchecked_finish w false (l + r)
  | true => exact evalArithOp_unchecked_finish w true (l + r)

private theorem evalArithOp_subUnchecked_eq (w : IntWidth) (s : Bool)
    (l r : Int) :
    evalArithOp .subUnchecked w s l r =
      if decide (l - r < scalarMinInt w s ∨
          l - r ≥ scalarUpperBoundInt w s) then
        .error .undefined
      else
        .ok (.scalar (encodeScalar w s (l - r))) := by
  cases s with
  | false => exact evalArithOp_unchecked_finish w false (l - r)
  | true => exact evalArithOp_unchecked_finish w true (l - r)

private theorem evalArithOp_mulUnchecked_eq (w : IntWidth) (s : Bool)
    (l r : Int) :
    evalArithOp .mulUnchecked w s l r =
      if decide (l * r < scalarMinInt w s ∨
          l * r ≥ scalarUpperBoundInt w s) then
        .error .undefined
      else
        .ok (.scalar (encodeScalar w s (l * r))) := by
  cases s with
  | false => exact evalArithOp_unchecked_finish w false (l * r)
  | true => exact evalArithOp_unchecked_finish w true (l * r)

/-- Total `evalBinOp` characterization for all three wrapping `SysrootNumKind`s
across all widths `w` and signedness modes `s`. -/
theorem evalBinOp_sysroot_wrapping_ok {w : IntWidth} {s : Bool}
    {k : SysrootNumKind} {a b : ScalarVal}
    (hWrap : sysrootKindIsUnchecked k = false)
    (haW : a.width = w) (haS : a.signed = s)
    (hbW : b.width = w) (hbS : b.signed = s) :
    evalBinOp (sysrootNumBinOp k) (.scalar a) (.scalar b) =
      .ok (.scalar (encodeScalar w s
        (specSysrootMath k (decodeScalar a) (decodeScalar b)))) := by
  cases a with | mk wa sa ba =>
  cases b with | mk wb sb bb =>
  dsimp only at haW haS hbW hbS
  subst haW; subst haS; subst hbW; subst hbS
  cases k with
  | uncheckedAdd | uncheckedSub | uncheckedMul => cases hWrap
  | wrappingAdd => exact evalBinOp_add_eq _ _ ba bb
  | wrappingSub => exact evalBinOp_sub_eq _ _ ba bb
  | wrappingMul => exact evalBinOp_mul_eq _ _ ba bb

/-- In-bounds `evalBinOp` success characterization for all three unchecked
`SysrootNumKind`s across all widths `w` and signedness modes `s`. -/
theorem evalBinOp_sysroot_unchecked_ok {w : IntWidth} {s : Bool}
    {k : SysrootNumKind} {a b : ScalarVal}
    (hUn : sysrootKindIsUnchecked k = true)
    (haW : a.width = w) (haS : a.signed = s)
    (hbW : b.width = w) (hbS : b.signed = s)
    (hIn : scalarInBounds w s
      (specSysrootMath k (decodeScalar a) (decodeScalar b))) :
    evalBinOp (sysrootNumBinOp k) (.scalar a) (.scalar b) =
      .ok (.scalar (encodeScalar w s
        (specSysrootMath k (decodeScalar a) (decodeScalar b)))) := by
  cases a with | mk wa sa ba =>
  cases b with | mk wb sb bb =>
  dsimp only at haW haS hbW hbS
  subst haW; subst haS; subst hbW; subst hbS
  cases k with
  | wrappingAdd | wrappingSub | wrappingMul => cases hUn
  | uncheckedAdd =>
    dsimp only [specSysrootMath] at hIn
    dsimp only [evalBinOp, sysrootNumBinOp]
    rw [ite_bool_false (b := BinOp.addUnchecked.isShift) rfl,
      ite_bool_false (sn_same_scalar_guard_false _ _),
      evalArithOp_addUnchecked_eq _ _,
      overflow_decide_false_of_inBounds hIn]
    rfl
  | uncheckedSub =>
    dsimp only [specSysrootMath] at hIn
    dsimp only [evalBinOp, sysrootNumBinOp]
    rw [ite_bool_false (b := BinOp.subUnchecked.isShift) rfl,
      ite_bool_false (sn_same_scalar_guard_false _ _),
      evalArithOp_subUnchecked_eq _ _,
      overflow_decide_false_of_inBounds hIn]
    rfl
  | uncheckedMul =>
    dsimp only [specSysrootMath] at hIn
    dsimp only [evalBinOp, sysrootNumBinOp]
    rw [ite_bool_false (b := BinOp.mulUnchecked.isShift) rfl,
      ite_bool_false (sn_same_scalar_guard_false _ _),
      evalArithOp_mulUnchecked_eq _ _,
      overflow_decide_false_of_inBounds hIn]
    rfl

/-- Overflow/underflow UB `evalBinOp` characterization for all three unchecked
`SysrootNumKind`s across all widths `w` and signedness modes `s`. -/
theorem evalBinOp_sysroot_unchecked_ub {w : IntWidth} {s : Bool}
    {k : SysrootNumKind} {a b : ScalarVal}
    (hUn : sysrootKindIsUnchecked k = true)
    (haW : a.width = w) (haS : a.signed = s)
    (hbW : b.width = w) (hbS : b.signed = s)
    (hOvf : ¬ scalarInBounds w s
      (specSysrootMath k (decodeScalar a) (decodeScalar b))) :
    evalBinOp (sysrootNumBinOp k) (.scalar a) (.scalar b) =
      .error .undefined := by
  cases a with | mk wa sa ba =>
  cases b with | mk wb sb bb =>
  dsimp only at haW haS hbW hbS
  subst haW; subst haS; subst hbW; subst hbS
  cases k with
  | wrappingAdd | wrappingSub | wrappingMul => cases hUn
  | uncheckedAdd =>
    dsimp only [specSysrootMath] at hOvf
    dsimp only [evalBinOp, sysrootNumBinOp]
    rw [ite_bool_false (b := BinOp.addUnchecked.isShift) rfl,
      ite_bool_false (sn_same_scalar_guard_false _ _),
      evalArithOp_addUnchecked_eq _ _,
      overflow_decide_true_of_not_inBounds hOvf]
    rfl
  | uncheckedSub =>
    dsimp only [specSysrootMath] at hOvf
    dsimp only [evalBinOp, sysrootNumBinOp]
    rw [ite_bool_false (b := BinOp.subUnchecked.isShift) rfl,
      ite_bool_false (sn_same_scalar_guard_false _ _),
      evalArithOp_subUnchecked_eq _ _,
      overflow_decide_true_of_not_inBounds hOvf]
    rfl
  | uncheckedMul =>
    dsimp only [specSysrootMath] at hOvf
    dsimp only [evalBinOp, sysrootNumBinOp]
    rw [ite_bool_false (b := BinOp.mulUnchecked.isShift) rfl,
      ite_bool_false (sn_same_scalar_guard_false _ _),
      evalArithOp_mulUnchecked_eq _ _,
      overflow_decide_true_of_not_inBounds hOvf]
    rfl

/-- Unsigned `evalBinOp .addUnchecked` overflow UB witness. -/
theorem evalBinOp_addUnchecked_unsigned_ub {w : IntWidth} {a b : ScalarVal}
    (haW : a.width = w) (haS : a.signed = false)
    (hbW : b.width = w) (hbS : b.signed = false)
    (hOvf : uintMod w ≤ uintVal a + uintVal b) :
    evalBinOp .addUnchecked (.scalar a) (.scalar b) = .error .undefined := by
  apply evalBinOp_sysroot_unchecked_ub (k := .uncheckedAdd) rfl haW haS hbW hbS
  intro hIn
  dsimp only [specSysrootMath] at hIn
  rw [stdlib_decodeScalar_eq_uintVal haS, stdlib_decodeScalar_eq_uintVal hbS,
    int_ofNat_add] at hIn
  exact Nat.not_lt_of_ge hOvf
    ((scalarInBounds_unsigned_ofNat_iff w _).mp hIn)

/-- Unsigned `evalBinOp .subUnchecked` underflow UB witness. -/
theorem evalBinOp_subUnchecked_unsigned_ub {w : IntWidth} {a b : ScalarVal}
    (haW : a.width = w) (haS : a.signed = false)
    (hbW : b.width = w) (hbS : b.signed = false)
    (hOvf : uintVal a < uintVal b) :
    evalBinOp .subUnchecked (.scalar a) (.scalar b) = .error .undefined := by
  apply evalBinOp_sysroot_unchecked_ub (k := .uncheckedSub) rfl haW haS hbW hbS
  intro hIn
  dsimp only [specSysrootMath] at hIn
  rw [stdlib_decodeScalar_eq_uintVal haS, stdlib_decodeScalar_eq_uintVal hbS,
    int_ofNat_sub_of_lt hOvf] at hIn
  exact int_not_ofNat_le_negSucc 0 _ hIn.1

/-- Unsigned `evalBinOp .mulUnchecked` overflow UB witness. -/
theorem evalBinOp_mulUnchecked_unsigned_ub {w : IntWidth} {a b : ScalarVal}
    (haW : a.width = w) (haS : a.signed = false)
    (hbW : b.width = w) (hbS : b.signed = false)
    (hOvf : uintMod w ≤ uintVal a * uintVal b) :
    evalBinOp .mulUnchecked (.scalar a) (.scalar b) = .error .undefined := by
  apply evalBinOp_sysroot_unchecked_ub (k := .uncheckedMul) rfl haW haS hbW hbS
  intro hIn
  dsimp only [specSysrootMath] at hIn
  rw [stdlib_decodeScalar_eq_uintVal haS, stdlib_decodeScalar_eq_uintVal hbS,
    int_ofNat_mul] at hIn
  exact Nat.not_lt_of_ge hOvf
    ((scalarInBounds_unsigned_ofNat_iff w _).mp hIn)

/-! ## Profile v2 `TerminatorKind.sysrootCall` Stepping, UB & Determinism -/

/-- Operational UB witness bundle for a Profile v2 stdlib body on query `q`:
the program reaches `.fault .undefined` and is therefore not `WellFormedV2`. -/
@[expose] def SysrootNumUbV2 (b : Body) (q : Query) : Prop :=
  ReachesResultV2 (stdlibProg b) q (.fault .undefined) ∧
    ¬ WellFormedV2 (stdlibProg b) q

/-- Lift a finite reachability path ending in `evalStepV2 = .fault .undefined`
into `SysrootNumUbV2`. -/
theorem sysrootNumUbV2_of_step_fault {b : Body} {q : Query} {s₀ sF : State}
    (hInit : initStateV2 (stdlibProg b) q = .ok s₀)
    (hReach : ReachesV2 (stdlibProg b) s₀ sF)
    (hFault : evalStepV2 (stdlibProg b) sF = .fault .undefined) :
    SysrootNumUbV2 b q := by
  have hRes : ReachesResultV2 (stdlibProg b) q (.fault .undefined) := by
    unfold ReachesResultV2
    rw [hInit]
    have hNe : evalStepV2 (stdlibProg b) sF ≠ .fault .unsupported := by
      rw [hFault]; intro h; cases h
    exact ⟨sF, hReach, 0, validChoiceV2_zero _ _,
      by rw [evalStepV2Choice_eq_of_ne_unsupported 0 hNe, hFault]⟩
  exact ⟨hRes, fun hWf => hWf.2 .undefined hRes⟩

/-- Any UB-faulting query cannot satisfy `PureStdlibResultV2` for any return
value `v`. -/
theorem not_pureStdlibResultV2_of_ub {b : Body} {q : Query}
    (hUb : SysrootNumUbV2 b q) (v : Val) :
    ¬ PureStdlibResultV2 b q v :=
  fun hOk => hUb.2 hOk.1

private inductive SnReachesV2Head (p : Program) : State → State → Prop where
  | refl (s : State) : SnReachesV2Head p s s
  | head {s₁ s₂ s₃ : State} :
      StepV2 p s₁ (.step s₂) → SnReachesV2Head p s₂ s₃ →
        SnReachesV2Head p s₁ s₃

private theorem snReachesV2Head_trans {p : Program} {a b c : State}
    (h1 : SnReachesV2Head p a b) (h2 : SnReachesV2Head p b c) :
    SnReachesV2Head p a c := by
  induction h1 with
  | refl _ => exact h2
  | head hSt _ ih => exact .head hSt (ih h2)

private theorem snReachesV2_to_head {p : Program} {a b : State}
    (h : ReachesV2 p a b) : SnReachesV2Head p a b := by
  induction h with
  | refl => exact .refl _
  | tail _ hSt ih => exact snReachesV2Head_trans ih (.head hSt (.refl _))

private theorem snStepV2_det {p : Program} {s : State}
    {r1 r2 : StepResult State TerminalOut}
    (hNoFmt : programHasNoFmtWriteStr p = true)
    (h1 : StepV2 p s r1) (h2 : StepV2 p s r2) : r1 = r2 := by
  let ⟨c1, _, hE1⟩ := h1
  let ⟨c2, _, hE2⟩ := h2
  rw [evalStepV2Choice_eq_of_noFmt hNoFmt c1 s] at hE1
  rw [evalStepV2Choice_eq_of_noFmt hNoFmt c2 s] at hE2
  rw [← hE1, hE2]

private theorem snReachesV2Head_det_done {p : Program} {s0 s1 : State}
    {o1 o2 : TerminalOut}
    (hNoFmt : programHasNoFmtWriteStr p = true)
    (hR1 : SnReachesV2Head p s0 s1) :
    ∀ {s2 : State},
      StepV2 p s1 (.done o1) →
      SnReachesV2Head p s0 s2 →
      StepV2 p s2 (.done o2) →
      o1 = o2 := by
  induction hR1 with
  | refl s =>
    intro s2 hD1 hR2 hD2
    cases hR2 with
    | refl =>
      have hEq := snStepV2_det hNoFmt hD1 hD2
      injection hEq
    | head hSt _ =>
      have hEq := snStepV2_det hNoFmt hD1 hSt
      cases hEq
  | head hSt1 _ ih =>
    intro s2 hD1 hR2 hD2
    cases hR2 with
    | refl =>
      have hEq := snStepV2_det hNoFmt hSt1 hD2
      cases hEq
    | head hSt2 hRest2 =>
      have hEq := snStepV2_det hNoFmt hSt1 hSt2
      injection hEq with hMid
      subst hMid
      exact ih hD1 hRest2 hD2

private theorem pureStdlibResultV2_ret_unique {b : Body} {q : Query}
    {v1 v2 : Val}
    (h1 : PureStdlibResultV2 b q v1) (h2 : PureStdlibResultV2 b q v2)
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
    snReachesV2Head_det_done hNoFmt (snReachesV2_to_head hR1) hD1
      (snReachesV2_to_head hR2) hD2
  injection hOut with hRet
  injection hRet

/-- Negative soundness helper: once `PureStdlibResultV2 b q v1` holds, any
distinct candidate return value `v2 ≠ v1` is provably refutable via Profile v2
step determinism. -/
theorem not_pureStdlibResultV2_of_ne {b : Body} {q : Query} {v1 v2 : Val}
    (hOk : PureStdlibResultV2 b q v1) (hNe : v1 ≠ v2)
    (hNoFmt : programHasNoFmtWriteStr (stdlibProg b) = true := by rfl) :
    ¬ PureStdlibResultV2 b q v2 :=
  fun hBad => hNe (pureStdlibResultV2_ret_unique hOk hBad hNoFmt)

private theorem sn_evalOperandToSlotV2_copy_int {bodyLocals : List MirTy}
    {locals : List LocalSlot} {mem : MemoryState}
    {lid : Nat} {w : IntWidth} {s : Bool} {v : Val}
    (hTy : Trusted.MirSemantics.getElem? bodyLocals lid = some (.int w s))
    (hSlot : Trusted.MirSemantics.getElem? locals lid =
      some (.immediate (some v))) :
    evalOperandToSlotV2 bodyLocals locals mem (.copy ⟨lid, []⟩) =
      .ok (.int w s, some v, locals, mem) := by
  unfold evalOperandToSlotV2 readPlaceV2
  dsimp only
  rw [hTy, hSlot]
  rfl

private theorem sn_evalArgOperandsV2_two_copy_int {bodyLocals : List MirTy}
    {locals : List LocalSlot} {mem : MemoryState}
    {i1 i2 : Nat} {w : IntWidth} {s : Bool} {v1 v2 : Val}
    (hTy1 : Trusted.MirSemantics.getElem? bodyLocals i1 = some (.int w s))
    (hSlot1 : Trusted.MirSemantics.getElem? locals i1 =
      some (.immediate (some v1)))
    (hTy2 : Trusted.MirSemantics.getElem? bodyLocals i2 = some (.int w s))
    (hSlot2 : Trusted.MirSemantics.getElem? locals i2 =
      some (.immediate (some v2))) :
    evalArgOperandsV2 bodyLocals locals mem
        [.copy ⟨i1, []⟩, .copy ⟨i2, []⟩] =
      .ok ([(.int w s, v1), (.int w s, v2)], locals, mem) := by
  unfold evalArgOperandsV2
  rw [sn_evalOperandToSlotV2_copy_int hTy1 hSlot1]
  dsimp only
  unfold evalArgOperandsV2
  rw [sn_evalOperandToSlotV2_copy_int hTy2 hSlot2]
  rfl

private theorem sn_writePlaceV2_local_imm {bodyLocals : List MirTy}
    {l l1 : List LocalSlot} {mem : MemoryState}
    {lid : Nat} {dstTy : MirTy} {val : Val} {old : Option Val}
    (hChk : checkValV2 val dstTy = true)
    (hGet : Trusted.MirSemantics.getElem? l lid = some (.immediate old))
    (hSet : setElem? l lid (.immediate (some val)) = some l1) :
    writePlaceV2 bodyLocals l mem ⟨lid, []⟩ dstTy val = .ok (l1, mem) := by
  unfold writePlaceV2
  change writePlaceDestV2 l mem (.local lid) dstTy val = .ok (l1, mem)
  exact stdlib_writePlaceDestV2_local_imm hChk hGet hSet

/-- Single-step Profile v2 `.sysrootCall` fault transition for `stdlibProg body`
when `evalBinOp (sysrootNumBinOp op.kind) v1 v2 = .error k`. -/
theorem stdlib_sysrootNum_fault {body : Body} {bb : BasicBlock}
    {b i : Nat} {l l1 : List LocalSlot} {cm : CallerMemory} {m1 : MemoryState}
    {op : SysrootNumOp} {args : List Operand} {dst : Place}
    {target : BasicBlockId} {uw : UnwindAction} {t1 t2 : MirTy} {v1 v2 : Val}
    {k : FaultKind}
    (hBB : Trusted.MirSemantics.getElem? body.basicBlocks b = some bb)
    (hStmt : Trusted.MirSemantics.getElem? bb.statements i = none)
    (hEnd : Nat.beq i bb.statements.length = true)
    (hTerm : bb.terminator = .sysrootCall op args dst (some target) uw)
    (hArgs : evalArgOperandsV2 body.locals l (entryMemoryWithCaller cm) args =
      .ok ([(t1, v1), (t2, v2)], l1, m1))
    (hBin : evalBinOp (sysrootNumBinOp op.kind) v1 v2 = .error k)
    (_hClean : bb.cleanup = false := by rfl)
    (hUw : (fun
      | .cleanup _ => false
      | .continue_ => true
      | .unreachable => true
      | .terminate => true) uw = true := by rfl)
    (hTgt : Nat.blt target body.basicBlocks.length = true := by rfl)
    (hEmp : dst.projection.isEmpty = true := by rfl)
    (hMv : moveDefinitelyDisjoint args dst = true := by rfl)
    (hDstTy : Trusted.MirSemantics.getElem? body.locals dst.localId =
      some (.int op.width op.signed) := by rfl)
    (hMatch : callArgsMatchBody body.locals args
      [.int op.width op.signed, .int op.width op.signed] = true := by rfl) :
    evalStepV2 (stdlibProg body) (stdlibState cm b i l) = .fault k := by
  have hArgLen : Nat.beq args.length 2 = true := by
    cases args with
    | nil => cases hMatch
    | cons a1 rest1 =>
      have hM1 : callArgsMatchBody body.locals rest1
          [.int op.width op.signed] = true := by
        cases a1 <;> exact bool_and_right hMatch
      cases rest1 with
      | nil => cases hM1
      | cons a2 rest2 =>
        have hM2 : callArgsMatchBody body.locals rest2 [] = true := by
          cases a2 <;> exact bool_and_right hM1
        cases rest2 with
        | nil => rfl
        | cons _ _ => cases hM2
  have hTyRefl :
      MirTy.beq (.int op.width op.signed) (.int op.width op.signed) = true :=
    mirTy_int_beq_refl op.width op.signed
  have hAdm : sysrootCallTargetAdmittedV2 body (sysrootNumBody op) args dst
      (some target) uw (stdlibProg body).panicStrategy = true := by
    unfold sysrootCallTargetAdmittedV2
    cases uw with
    | cleanup _ => cases hUw
    | continue_ | unreachable | terminate =>
      dsimp only [stdlibProg, stdlibProgWith, callUnwindAllowedV2]
      rw [hTgt, hEmp, hMv,
        show (sysrootNumBody op).argumentCount = 2 from rfl, hArgLen]
      dsimp only [sysrootNumBody, List.length, Trusted.MirSemantics.getElem?]
      rw [hDstTy]
      dsimp only [isSupportedScalarOrUnitTy]
      rw [hTyRefl, show List.take 2 (List.drop 1
        [MirTy.int op.width op.signed,
         MirTy.int op.width op.signed,
         MirTy.int op.width op.signed]) =
        [.int op.width op.signed, .int op.width op.signed] from rfl]
      exact hMatch
  unfold stdlibState
  rw [evalStepV2_term (p := stdlibProg body) (body := body) rfl hBB hStmt hEnd
    (by rw [hTerm]; rfl)]
  unfold evalTerminatorV2
  rw [hTerm]
  dsimp only
  rw [ite_bool_false (by rw [hAdm]; rfl), hArgs]
  dsimp only
  rw [hBin]

/-! ## `TerminatorKind.sysrootCall` MIR Models & Static Admission -/

/-- Profile v2 MIR caller body invoking `TerminatorKind.sysrootCall op` on
`(_1, _2)` into `_0` and returning `_0`.
Locals: `_0 : T`, `_1 : T`, `_2 : T` where `T = .int op.width op.signed`. -/
@[expose] noncomputable def sysrootNumCallBody (op : SysrootNumOp) : Body :=
  let ty : MirTy := .int op.width op.signed
  let isUnsafe : Bool := sysrootKindIsUnchecked op.kind
  let identity : String :=
    match op.kind with
    | .uncheckedAdd => "anneal::stdlib_model::sysroot_num::unchecked_add"
    | .uncheckedSub => "anneal::stdlib_model::sysroot_num::unchecked_sub"
    | .uncheckedMul => "anneal::stdlib_model::sysroot_num::unchecked_mul"
    | .wrappingAdd => "anneal::stdlib_model::sysroot_num::wrapping_add"
    | .wrappingSub => "anneal::stdlib_model::sysroot_num::wrapping_sub"
    | .wrappingMul => "anneal::stdlib_model::sysroot_num::wrapping_mul"
  { identity := identity
    argumentCount := 2
    isUnsafe := isUnsafe
    isExternal := false
    abi := .rust
    locals := [ty, ty, ty]
    basicBlocks := [
      { statements := []
        terminator := .sysrootCall op [.copy ⟨1, []⟩, .copy ⟨2, []⟩]
          ⟨0, []⟩ (some 1) .unreachable
        cleanup := false },
      { statements := []
        terminator := .return_
        cleanup := false }
    ] }

/-- Profile v2 `TerminatorKind.sysrootCall` model for `unchecked_add`. -/
@[expose] noncomputable def uncheckedAddBody (w : IntWidth) (s : Bool) : Body :=
  sysrootNumCallBody ⟨.uncheckedAdd, w, s⟩

/-- Profile v2 `TerminatorKind.sysrootCall` model for `unchecked_sub`. -/
@[expose] noncomputable def uncheckedSubBody (w : IntWidth) (s : Bool) : Body :=
  sysrootNumCallBody ⟨.uncheckedSub, w, s⟩

/-- Profile v2 `TerminatorKind.sysrootCall` model for `unchecked_mul`. -/
@[expose] noncomputable def uncheckedMulBody (w : IntWidth) (s : Bool) : Body :=
  sysrootNumCallBody ⟨.uncheckedMul, w, s⟩

/-- Profile v2 `TerminatorKind.sysrootCall` model for `wrapping_add`. -/
@[expose] noncomputable def wrappingAddBody (w : IntWidth) (s : Bool) : Body :=
  sysrootNumCallBody ⟨.wrappingAdd, w, s⟩

/-- Profile v2 `TerminatorKind.sysrootCall` model for `wrapping_sub`. -/
@[expose] noncomputable def wrappingSubBody (w : IntWidth) (s : Bool) : Body :=
  sysrootNumCallBody ⟨.wrappingSub, w, s⟩

/-- Profile v2 `TerminatorKind.sysrootCall` model for `wrapping_mul`. -/
@[expose] noncomputable def wrappingMulBody (w : IntWidth) (s : Bool) : Body :=
  sysrootNumCallBody ⟨.wrappingMul, w, s⟩

/-- Trusted `sysrootNumBody op` passes `BodyStaticAdmittedV2` for every
`op : SysrootNumOp`. -/
theorem sysrootNumBody_admitted (op : SysrootNumOp) :
    BodyStaticAdmittedV2 (stdlibProg (sysrootNumBody op))
      (sysrootNumBody op) = true := by
  cases op with
  | mk k w s =>
    cases k <;> cases w <;> cases s <;> rfl

/-- `sysrootNumCallBody op` passes `BodyStaticAdmittedV2` for every
`op : SysrootNumOp`. -/
theorem sysrootNumCallBody_admitted (op : SysrootNumOp) :
    BodyStaticAdmittedV2 (stdlibProg (sysrootNumCallBody op))
      (sysrootNumCallBody op) = true := by
  cases op with
  | mk k w s =>
    cases k <;> cases w <;> cases s <;> rfl

/-- `uncheckedAddBody w s` passes `BodyStaticAdmittedV2`. -/
theorem uncheckedAddBody_admitted (w : IntWidth) (s : Bool) :
    BodyStaticAdmittedV2 (stdlibProg (uncheckedAddBody w s))
      (uncheckedAddBody w s) = true :=
  sysrootNumCallBody_admitted ⟨.uncheckedAdd, w, s⟩

/-- `uncheckedSubBody w s` passes `BodyStaticAdmittedV2`. -/
theorem uncheckedSubBody_admitted (w : IntWidth) (s : Bool) :
    BodyStaticAdmittedV2 (stdlibProg (uncheckedSubBody w s))
      (uncheckedSubBody w s) = true :=
  sysrootNumCallBody_admitted ⟨.uncheckedSub, w, s⟩

/-- `uncheckedMulBody w s` passes `BodyStaticAdmittedV2`. -/
theorem uncheckedMulBody_admitted (w : IntWidth) (s : Bool) :
    BodyStaticAdmittedV2 (stdlibProg (uncheckedMulBody w s))
      (uncheckedMulBody w s) = true :=
  sysrootNumCallBody_admitted ⟨.uncheckedMul, w, s⟩

/-- `wrappingAddBody w s` passes `BodyStaticAdmittedV2`. -/
theorem wrappingAddBody_admitted (w : IntWidth) (s : Bool) :
    BodyStaticAdmittedV2 (stdlibProg (wrappingAddBody w s))
      (wrappingAddBody w s) = true :=
  sysrootNumCallBody_admitted ⟨.wrappingAdd, w, s⟩

/-- `wrappingSubBody w s` passes `BodyStaticAdmittedV2`. -/
theorem wrappingSubBody_admitted (w : IntWidth) (s : Bool) :
    BodyStaticAdmittedV2 (stdlibProg (wrappingSubBody w s))
      (wrappingSubBody w s) = true :=
  sysrootNumCallBody_admitted ⟨.wrappingSub, w, s⟩

/-- `wrappingMulBody w s` passes `BodyStaticAdmittedV2`. -/
theorem wrappingMulBody_admitted (w : IntWidth) (s : Bool) :
    BodyStaticAdmittedV2 (stdlibProg (wrappingMulBody w s))
      (wrappingMulBody w s) = true :=
  sysrootNumCallBody_admitted ⟨.wrappingMul, w, s⟩

/-! ## Operational Execution Proofs (`TerminatorKind.sysrootCall`) -/

private theorem sysrootNumCallBody_init_ok (op : SysrootNumOp)
    (cm : CallerMemory) (a b : ScalarVal)
    (hCM : validCallerMemory cm = true)
    (haChk : checkValV2 (.scalar a) (.int op.width op.signed) = true)
    (hbChk : checkValV2 (.scalar b) (.int op.width op.signed) = true) :
    initStateV2 (stdlibProg (sysrootNumCallBody op))
        { args := [.scalar a, .scalar b], callerMem := cm } =
      .ok (stdlibState cm 0 0
        [.immediate none, .immediate (some (.scalar a)),
         .immediate (some (.scalar b))]) := by
  have hArgs : checkArgsMatchV2 [.scalar a, .scalar b]
      [.int op.width op.signed, .int op.width op.signed] = true := by
    change checkValV2 (.scalar a) (.int op.width op.signed) &&
      (checkValV2 (.scalar b) (.int op.width op.signed) && true) = true
    rw [haChk, hbChk]
    rfl
  exact stdlib_init_ok hCM rfl rfl rfl rfl rfl rfl rfl hArgs rfl rfl rfl rfl rfl

private theorem sysrootNumCallBody_callArgsMatch (op : SysrootNumOp) :
    callArgsMatchBody (sysrootNumCallBody op).locals
      [.copy ⟨1, []⟩, .copy ⟨2, []⟩]
      [.int op.width op.signed, .int op.width op.signed] = true := by
  simp only [sysrootNumCallBody, callArgsMatchBody,
    Trusted.MirSemantics.getElem?, List.isEmpty, mirTy_int_beq_refl]
  rfl

private theorem sysrootNumCall_exec_of_binOp (op : SysrootNumOp)
    (cm : CallerMemory) (a b res : ScalarVal)
    (hCM : validCallerMemory cm = true)
    (haChk : checkValV2 (.scalar a) (.int op.width op.signed) = true)
    (hbChk : checkValV2 (.scalar b) (.int op.width op.signed) = true)
    (hResChk : checkValV2 (.scalar res) (.int op.width op.signed) = true)
    (hBin : evalBinOp (sysrootNumBinOp op.kind) (.scalar a) (.scalar b) =
      .ok (.scalar res)) :
    PureStdlibResultV2 (sysrootNumCallBody op)
      { args := [.scalar a, .scalar b], callerMem := cm }
      (.scalar res) := by
  have hInit := sysrootNumCallBody_init_ok op cm a b hCM haChk hbChk
  apply pureStdlibResultV2_of_runs hInit
  apply runsV2_step (s' := stdlibState cm 1 0
    [.immediate (some (.scalar res)),
     .immediate (some (.scalar a)),
     .immediate (some (.scalar b))])
  · exact evalStepV2_sysrootNum_ok (p := stdlibProg (sysrootNumCallBody op))
      (body := sysrootNumCallBody op) rfl rfl rfl rfl rfl
      (sn_evalArgOperandsV2_two_copy_int rfl rfl rfl rfl)
      hBin
      (sn_writePlaceV2_local_imm hResChk rfl rfl)
      rfl rfl rfl rfl rfl rfl (sysrootNumCallBody_callArgsMatch op)
  apply runsV2_done (out := .returned ⟨.scalar res, cm⟩)
  · exact stdlib_return_ok hCM rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
  · rfl

private theorem sysrootNumCall_ub_of_binOp (op : SysrootNumOp)
    (cm : CallerMemory) (a b : ScalarVal)
    (hCM : validCallerMemory cm = true)
    (haChk : checkValV2 (.scalar a) (.int op.width op.signed) = true)
    (hbChk : checkValV2 (.scalar b) (.int op.width op.signed) = true)
    (hBin : evalBinOp (sysrootNumBinOp op.kind) (.scalar a) (.scalar b) =
      .error .undefined) :
    SysrootNumUbV2 (sysrootNumCallBody op)
      { args := [.scalar a, .scalar b], callerMem := cm } := by
  have hInit := sysrootNumCallBody_init_ok op cm a b hCM haChk hbChk
  have hFault : evalStepV2 (stdlibProg (sysrootNumCallBody op))
      (stdlibState cm 0 0
        [.immediate none, .immediate (some (.scalar a)),
         .immediate (some (.scalar b))]) = .fault .undefined :=
    stdlib_sysrootNum_fault rfl rfl rfl rfl
      (sn_evalArgOperandsV2_two_copy_int rfl rfl rfl rfl)
      hBin rfl rfl rfl rfl rfl rfl (sysrootNumCallBody_callArgsMatch op)
  exact sysrootNumUbV2_of_step_fault hInit (ReachesV2.refl _) hFault

/-- Unified total Profile v2 operational contract for all wrapping
`SysrootNumKind` operations across every width `w` and signedness `s`. -/
theorem sysrootWrapping_exec (cm : CallerMemory) (w : IntWidth) (s : Bool)
    (k : SysrootNumKind) (a b : ScalarVal)
    (hWrap : sysrootKindIsUnchecked k = false)
    (hCM : validCallerMemory cm = true)
    (haChk : checkValV2 (.scalar a) (.int w s) = true)
    (hbChk : checkValV2 (.scalar b) (.int w s) = true) :
    PureStdlibResultV2 (sysrootNumCallBody ⟨k, w, s⟩)
      { args := [.scalar a, .scalar b], callerMem := cm }
      (.scalar (encodeScalar w s
        (specSysrootMath k (decodeScalar a) (decodeScalar b)))) := by
  let ⟨haW, haS, _⟩ := sn_checkValV2_int_meta haChk
  let ⟨hbW, hbS, _⟩ := sn_checkValV2_int_meta hbChk
  exact sysrootNumCall_exec_of_binOp ⟨k, w, s⟩ cm a b _ hCM haChk hbChk
    (checkValV2_encodeScalar w s _)
    (evalBinOp_sysroot_wrapping_ok hWrap haW haS hbW hbS)

/-- Total Profile v2 operational contract for `wrapping_add` over arbitrary
`IntWidth` and signedness. -/
theorem wrappingAdd_exec (cm : CallerMemory) (w : IntWidth) (s : Bool)
    (a b : ScalarVal)
    (hCM : validCallerMemory cm = true)
    (haChk : checkValV2 (.scalar a) (.int w s) = true)
    (hbChk : checkValV2 (.scalar b) (.int w s) = true) :
    PureStdlibResultV2 (wrappingAddBody w s)
      { args := [.scalar a, .scalar b], callerMem := cm }
      (.scalar (encodeScalar w s (decodeScalar a + decodeScalar b))) :=
  sysrootWrapping_exec cm w s .wrappingAdd a b rfl hCM haChk hbChk

/-- Total Profile v2 operational contract for `wrapping_sub` over arbitrary
`IntWidth` and signedness. -/
theorem wrappingSub_exec (cm : CallerMemory) (w : IntWidth) (s : Bool)
    (a b : ScalarVal)
    (hCM : validCallerMemory cm = true)
    (haChk : checkValV2 (.scalar a) (.int w s) = true)
    (hbChk : checkValV2 (.scalar b) (.int w s) = true) :
    PureStdlibResultV2 (wrappingSubBody w s)
      { args := [.scalar a, .scalar b], callerMem := cm }
      (.scalar (encodeScalar w s (decodeScalar a - decodeScalar b))) :=
  sysrootWrapping_exec cm w s .wrappingSub a b rfl hCM haChk hbChk

/-- Total Profile v2 operational contract for `wrapping_mul` over arbitrary
`IntWidth` and signedness. -/
theorem wrappingMul_exec (cm : CallerMemory) (w : IntWidth) (s : Bool)
    (a b : ScalarVal)
    (hCM : validCallerMemory cm = true)
    (haChk : checkValV2 (.scalar a) (.int w s) = true)
    (hbChk : checkValV2 (.scalar b) (.int w s) = true) :
    PureStdlibResultV2 (wrappingMulBody w s)
      { args := [.scalar a, .scalar b], callerMem := cm }
      (.scalar (encodeScalar w s (decodeScalar a * decodeScalar b))) :=
  sysrootWrapping_exec cm w s .wrappingMul a b rfl hCM haChk hbChk

/-- Unsigned `Nat`-level Profile v2 contract for `wrapping_add`. -/
theorem wrappingAdd_unsigned_exec (cm : CallerMemory) (w : IntWidth)
    (a b : ScalarVal)
    (hCM : validCallerMemory cm = true)
    (haChk : checkValV2 (.scalar a) (.int w false) = true)
    (hbChk : checkValV2 (.scalar b) (.int w false) = true) :
    PureStdlibResultV2 (wrappingAddBody w false)
      { args := [.scalar a, .scalar b], callerMem := cm }
      (.scalar (mkUint w
        (specSysrootUintWrappingAdd w (uintVal a) (uintVal b)))) := by
  let ⟨haW, haS, _⟩ := sn_checkValV2_int_meta haChk
  let ⟨hbW, hbS, _⟩ := sn_checkValV2_int_meta hbChk
  have h := wrappingAdd_exec cm w false a b hCM haChk hbChk
  rw [stdlib_decodeScalar_eq_uintVal haS, stdlib_decodeScalar_eq_uintVal hbS,
    int_ofNat_add, encodeScalar_ofNat_unsigned] at h
  have hEq : mkUint w (uintVal a + uintVal b) =
      mkUint w (specSysrootUintWrappingAdd w (uintVal a) (uintVal b)) := by
    refine sn_scalar_eq_of_width_signed_toNat rfl rfl ?_
    unfold mkUint specSysrootUintWrappingAdd
    dsimp only
    rw [truncateBits_ofNat_toNat, truncateBits_ofNat_toNat, nat_mod_mod]
  rw [hEq] at h
  exact h

/-- Unsigned `Nat`-level Profile v2 contract for `wrapping_sub`. -/
theorem wrappingSub_unsigned_exec (cm : CallerMemory) (w : IntWidth)
    (a b : ScalarVal)
    (hCM : validCallerMemory cm = true)
    (haChk : checkValV2 (.scalar a) (.int w false) = true)
    (hbChk : checkValV2 (.scalar b) (.int w false) = true) :
    PureStdlibResultV2 (wrappingSubBody w false)
      { args := [.scalar a, .scalar b], callerMem := cm }
      (.scalar (mkUint w
        (specSysrootUintWrappingSub w (uintVal a) (uintVal b)))) := by
  let ⟨haW, haS, _⟩ := sn_checkValV2_int_meta haChk
  let ⟨hbW, hbS, _⟩ := sn_checkValV2_int_meta hbChk
  have haLt : uintVal a < uintMod w := by
    rw [← haW]; exact uintVal_lt_uintMod a
  have hbLt : uintVal b < uintMod w := by
    rw [← hbW]; exact uintVal_lt_uintMod b
  have h := wrappingSub_exec cm w false a b hCM haChk hbChk
  rw [stdlib_decodeScalar_eq_uintVal haS, stdlib_decodeScalar_eq_uintVal hbS]
    at h
  have hEq :
      encodeScalar w false (Int.ofNat (uintVal a) - Int.ofNat (uintVal b)) =
      mkUint w (specSysrootUintWrappingSub w (uintVal a) (uintVal b)) := by
    refine sn_scalar_eq_of_width_signed_toNat rfl rfl ?_
    have hDec := specSysrootWrappingSub_unsigned_eq_nat w haLt hbLt
    unfold specSysrootWrappingSub specWrapInt at hDec
    dsimp only at hDec
    have hBits := Int.ofNat.inj hDec
    rw [encodeScalar_toNat, hBits]
    unfold mkUint specSysrootUintWrappingSub
    dsimp only
    rw [truncateBits_ofNat_toNat, nat_mod_mod]
  rw [hEq] at h
  exact h

/-- Unsigned `Nat`-level Profile v2 contract for `wrapping_mul`. -/
theorem wrappingMul_unsigned_exec (cm : CallerMemory) (w : IntWidth)
    (a b : ScalarVal)
    (hCM : validCallerMemory cm = true)
    (haChk : checkValV2 (.scalar a) (.int w false) = true)
    (hbChk : checkValV2 (.scalar b) (.int w false) = true) :
    PureStdlibResultV2 (wrappingMulBody w false)
      { args := [.scalar a, .scalar b], callerMem := cm }
      (.scalar (mkUint w
        (specSysrootUintWrappingMul w (uintVal a) (uintVal b)))) := by
  let ⟨haW, haS, _⟩ := sn_checkValV2_int_meta haChk
  let ⟨hbW, hbS, _⟩ := sn_checkValV2_int_meta hbChk
  have h := wrappingMul_exec cm w false a b hCM haChk hbChk
  rw [stdlib_decodeScalar_eq_uintVal haS, stdlib_decodeScalar_eq_uintVal hbS,
    int_ofNat_mul, encodeScalar_ofNat_unsigned] at h
  have hEq : mkUint w (uintVal a * uintVal b) =
      mkUint w (specSysrootUintWrappingMul w (uintVal a) (uintVal b)) := by
    refine sn_scalar_eq_of_width_signed_toNat rfl rfl ?_
    unfold mkUint specSysrootUintWrappingMul
    dsimp only
    rw [truncateBits_ofNat_toNat, truncateBits_ofNat_toNat, nat_mod_mod]
  rw [hEq] at h
  exact h

/-- Operational wraparound boundary: `uN::MAX.wrapping_add(1) = 0uN` across all
`IntWidth`s. -/
theorem wrappingAdd_uintMax_one_exec (cm : CallerMemory) (w : IntWidth)
    (hCM : validCallerMemory cm = true) :
    PureStdlibResultV2 (wrappingAddBody w false)
      { args := [.scalar (encodeScalar w false (scalarMaxInt w false)),
                 .scalar (encodeScalar w false 1)],
        callerMem := cm }
      (.scalar (encodeScalar w false 0)) := by
  have h := wrappingAdd_exec cm w false
    (encodeScalar w false (scalarMaxInt w false))
    (encodeScalar w false 1) hCM
    (checkValV2_encodeScalar w false _) (checkValV2_encodeScalar w false _)
  have h1In : scalarInBounds w false 1 := by
    apply (scalarInBounds_unsigned_ofNat_iff w 1).mpr
    cases w <;> decide
  rw [decodeScalar_encodeScalar, decodeScalar_encodeScalar,
    specWrapInt_eq_self_of_inBounds (scalarInBounds_max w false),
    specWrapInt_eq_self_of_inBounds h1In] at h
  have hEq : encodeScalar w false (scalarMaxInt w false + 1) =
      encodeScalar w false 0 := by
    refine sn_scalar_eq_of_width_signed_toNat rfl rfl ?_
    rw [encodeScalar_toNat, encodeScalar_toNat]
    have hW := specSysrootWrappingAdd_uintMax_one w
    change Int.ofNat (specWrapBits w (scalarMaxInt w false + 1)) = Int.ofNat 0
      at hW
    exact Int.ofNat.inj hW
  rw [hEq] at h
  exact h

/-- Operational wraparound boundary: `0uN.wrapping_sub(1) = uN::MAX` across all
`IntWidth`s. -/
theorem wrappingSub_zero_one_unsigned_exec (cm : CallerMemory) (w : IntWidth)
    (hCM : validCallerMemory cm = true) :
    PureStdlibResultV2 (wrappingSubBody w false)
      { args := [.scalar (encodeScalar w false 0),
                 .scalar (encodeScalar w false 1)],
        callerMem := cm }
      (.scalar (encodeScalar w false (scalarMaxInt w false))) := by
  have h := wrappingSub_exec cm w false
    (encodeScalar w false 0) (encodeScalar w false 1) hCM
    (checkValV2_encodeScalar w false _) (checkValV2_encodeScalar w false _)
  have h1In : scalarInBounds w false 1 := by
    apply (scalarInBounds_unsigned_ofNat_iff w 1).mpr
    cases w <;> decide
  rw [decodeScalar_encodeScalar, decodeScalar_encodeScalar,
    specWrapInt_eq_self_of_inBounds (scalarInBounds_zero w false),
    specWrapInt_eq_self_of_inBounds h1In] at h
  have hEq : encodeScalar w false (0 - 1) =
      encodeScalar w false (scalarMaxInt w false) := by
    have hDec : decodeScalar (encodeScalar w false (0 - 1)) =
        scalarMaxInt w false := by
      rw [decodeScalar_encodeScalar]
      exact specSysrootWrappingSub_zero_one_unsigned w
    have hRound := encodeScalar_decodeScalar
      (checkValV2_encodeScalar w false (0 - 1))
    rw [hDec] at hRound
    exact hRound.symm
  rw [hEq] at h
  exact h

/-- Operational wraparound boundary: `iN::MAX.wrapping_add(1) = iN::MIN` across
all `IntWidth`s. -/
theorem wrappingAdd_signedMax_one_exec (cm : CallerMemory) (w : IntWidth)
    (hCM : validCallerMemory cm = true) :
    PureStdlibResultV2 (wrappingAddBody w true)
      { args := [.scalar (encodeScalar w true (scalarMaxInt w true)),
                 .scalar (encodeScalar w true 1)],
        callerMem := cm }
      (.scalar (encodeScalar w true (scalarMinInt w true))) := by
  have h := wrappingAdd_exec cm w true
    (encodeScalar w true (scalarMaxInt w true))
    (encodeScalar w true 1) hCM
    (checkValV2_encodeScalar w true _) (checkValV2_encodeScalar w true _)
  have h1In : scalarInBounds w true 1 := by
    change Neg.neg (Int.ofNat (intWidthHalfModulus w)) ≤ 1 ∧
      1 < Int.ofNat (intWidthHalfModulus w)
    rw [sn_int_neg_ofNat_pos (intWidthHalfModulus_pos w)]
    refine ⟨int_negSucc_le_ofNat _ 1, (int_ofNat_lt_iff _ _).mpr ?_⟩
    cases w <;> decide
  rw [decodeScalar_encodeScalar, decodeScalar_encodeScalar,
    specWrapInt_eq_self_of_inBounds (scalarInBounds_max w true),
    specWrapInt_eq_self_of_inBounds h1In] at h
  have hEq : encodeScalar w true (scalarMaxInt w true + 1) =
      encodeScalar w true (scalarMinInt w true) := by
    have hDec : decodeScalar (encodeScalar w true (scalarMaxInt w true + 1)) =
        scalarMinInt w true := by
      rw [decodeScalar_encodeScalar]
      exact specSysrootWrappingAdd_signedMax_one w
    have hRound := encodeScalar_decodeScalar
      (checkValV2_encodeScalar w true (scalarMaxInt w true + 1))
    rw [hDec] at hRound
    exact hRound.symm
  rw [hEq] at h
  exact h

/-- Operational wraparound boundary: `iN::MIN.wrapping_sub(1) = iN::MAX` across
all `IntWidth`s. -/
theorem wrappingSub_signedMin_one_exec (cm : CallerMemory) (w : IntWidth)
    (hCM : validCallerMemory cm = true) :
    PureStdlibResultV2 (wrappingSubBody w true)
      { args := [.scalar (encodeScalar w true (scalarMinInt w true)),
                 .scalar (encodeScalar w true 1)],
        callerMem := cm }
      (.scalar (encodeScalar w true (scalarMaxInt w true))) := by
  have h := wrappingSub_exec cm w true
    (encodeScalar w true (scalarMinInt w true))
    (encodeScalar w true 1) hCM
    (checkValV2_encodeScalar w true _) (checkValV2_encodeScalar w true _)
  have h1In : scalarInBounds w true 1 := by
    change Neg.neg (Int.ofNat (intWidthHalfModulus w)) ≤ 1 ∧
      1 < Int.ofNat (intWidthHalfModulus w)
    rw [sn_int_neg_ofNat_pos (intWidthHalfModulus_pos w)]
    refine ⟨int_negSucc_le_ofNat _ 1, (int_ofNat_lt_iff _ _).mpr ?_⟩
    cases w <;> decide
  rw [decodeScalar_encodeScalar, decodeScalar_encodeScalar,
    specWrapInt_eq_self_of_inBounds (scalarInBounds_min w true),
    specWrapInt_eq_self_of_inBounds h1In] at h
  have hEq : encodeScalar w true (scalarMinInt w true - 1) =
      encodeScalar w true (scalarMaxInt w true) := by
    have hDec : decodeScalar (encodeScalar w true (scalarMinInt w true - 1)) =
        scalarMaxInt w true := by
      rw [decodeScalar_encodeScalar]
      exact specSysrootWrappingSub_signedMin_one w
    have hRound := encodeScalar_decodeScalar
      (checkValV2_encodeScalar w true (scalarMinInt w true - 1))
    rw [hDec] at hRound
    exact hRound.symm
  rw [hEq] at h
  exact h

/-- Operational wraparound boundary: `iN::MIN.wrapping_mul(-1) = iN::MIN`
across all `IntWidth`s. -/
theorem wrappingMul_signedMin_negOne_exec (cm : CallerMemory) (w : IntWidth)
    (hCM : validCallerMemory cm = true) :
    PureStdlibResultV2 (wrappingMulBody w true)
      { args := [.scalar (encodeScalar w true (scalarMinInt w true)),
                 .scalar (encodeScalar w true (Neg.neg 1))],
        callerMem := cm }
      (.scalar (encodeScalar w true (scalarMinInt w true))) := by
  have h := wrappingMul_exec cm w true
    (encodeScalar w true (scalarMinInt w true))
    (encodeScalar w true (Neg.neg 1)) hCM
    (checkValV2_encodeScalar w true _) (checkValV2_encodeScalar w true _)
  have hNeg1In : scalarInBounds w true (Neg.neg 1) := by
    change Neg.neg (Int.ofNat (intWidthHalfModulus w)) ≤ Neg.neg 1 ∧
      Neg.neg 1 < Int.ofNat (intWidthHalfModulus w)
    rw [sn_int_neg_ofNat_pos (intWidthHalfModulus_pos w)]
    refine ⟨(int_negSucc_le_negSucc_iff _ 0).mpr (Nat.zero_le _),
      int_negSucc_lt_ofNat 0 _⟩
  rw [decodeScalar_encodeScalar, decodeScalar_encodeScalar,
    specWrapInt_eq_self_of_inBounds (scalarInBounds_min w true),
    specWrapInt_eq_self_of_inBounds hNeg1In] at h
  have hEq : encodeScalar w true (scalarMinInt w true * Neg.neg 1) =
      encodeScalar w true (scalarMinInt w true) := by
    have hDec :
        decodeScalar (encodeScalar w true (scalarMinInt w true * Neg.neg 1)) =
          scalarMinInt w true := by
      rw [decodeScalar_encodeScalar]
      exact specSysrootWrappingMul_signedMin_negOne w
    have hRound := encodeScalar_decodeScalar
      (checkValV2_encodeScalar w true (scalarMinInt w true * Neg.neg 1))
    rw [hDec] at hRound
    exact hRound.symm
  rw [hEq] at h
  exact h

/-- Unified in-bounds Profile v2 operational contract for all checked-UB
`SysrootNumKind` operations (`unchecked_add`, `unchecked_sub`, `unchecked_mul`)
across every width `w` and signedness `s`. -/
theorem sysrootUnchecked_exec (cm : CallerMemory) (w : IntWidth) (s : Bool)
    (k : SysrootNumKind) (a b : ScalarVal)
    (hUn : sysrootKindIsUnchecked k = true)
    (hCM : validCallerMemory cm = true)
    (haChk : checkValV2 (.scalar a) (.int w s) = true)
    (hbChk : checkValV2 (.scalar b) (.int w s) = true)
    (hIn : scalarInBounds w s
      (specSysrootMath k (decodeScalar a) (decodeScalar b))) :
    PureStdlibResultV2 (sysrootNumCallBody ⟨k, w, s⟩)
      { args := [.scalar a, .scalar b], callerMem := cm }
      (.scalar (encodeScalar w s
        (specSysrootMath k (decodeScalar a) (decodeScalar b)))) := by
  let ⟨haW, haS, _⟩ := sn_checkValV2_int_meta haChk
  let ⟨hbW, hbS, _⟩ := sn_checkValV2_int_meta hbChk
  exact sysrootNumCall_exec_of_binOp ⟨k, w, s⟩ cm a b _ hCM haChk hbChk
    (checkValV2_encodeScalar w s _)
    (evalBinOp_sysroot_unchecked_ok hUn haW haS hbW hbS hIn)

/-- Unified overflow/underflow UB witness for all checked-UB `SysrootNumKind`
operations (`unchecked_add`, `unchecked_sub`, `unchecked_mul`): proves exact
`.fault .undefined` reachability and `¬ WellFormedV2`. -/
theorem sysrootUnchecked_ub (cm : CallerMemory) (w : IntWidth) (s : Bool)
    (k : SysrootNumKind) (a b : ScalarVal)
    (hUn : sysrootKindIsUnchecked k = true)
    (hCM : validCallerMemory cm = true)
    (haChk : checkValV2 (.scalar a) (.int w s) = true)
    (hbChk : checkValV2 (.scalar b) (.int w s) = true)
    (hOvf : ¬ scalarInBounds w s
      (specSysrootMath k (decodeScalar a) (decodeScalar b))) :
    SysrootNumUbV2 (sysrootNumCallBody ⟨k, w, s⟩)
      { args := [.scalar a, .scalar b], callerMem := cm } := by
  let ⟨haW, haS, _⟩ := sn_checkValV2_int_meta haChk
  let ⟨hbW, hbS, _⟩ := sn_checkValV2_int_meta hbChk
  exact sysrootNumCall_ub_of_binOp ⟨k, w, s⟩ cm a b hCM haChk hbChk
    (evalBinOp_sysroot_unchecked_ub hUn haW haS hbW hbS hOvf)

/-- In-bounds Profile v2 operational contract for `unchecked_add`. -/
theorem uncheckedAdd_exec (cm : CallerMemory) (w : IntWidth) (s : Bool)
    (a b : ScalarVal)
    (hCM : validCallerMemory cm = true)
    (haChk : checkValV2 (.scalar a) (.int w s) = true)
    (hbChk : checkValV2 (.scalar b) (.int w s) = true)
    (hIn : scalarInBounds w s (decodeScalar a + decodeScalar b)) :
    PureStdlibResultV2 (uncheckedAddBody w s)
      { args := [.scalar a, .scalar b], callerMem := cm }
      (.scalar (encodeScalar w s (decodeScalar a + decodeScalar b))) :=
  sysrootUnchecked_exec cm w s .uncheckedAdd a b rfl hCM haChk hbChk hIn

/-- Overflow/underflow UB witness for `unchecked_add`. -/
theorem uncheckedAdd_ub (cm : CallerMemory) (w : IntWidth) (s : Bool)
    (a b : ScalarVal)
    (hCM : validCallerMemory cm = true)
    (haChk : checkValV2 (.scalar a) (.int w s) = true)
    (hbChk : checkValV2 (.scalar b) (.int w s) = true)
    (hOvf : ¬ scalarInBounds w s (decodeScalar a + decodeScalar b)) :
    SysrootNumUbV2 (uncheckedAddBody w s)
      { args := [.scalar a, .scalar b], callerMem := cm } :=
  sysrootUnchecked_ub cm w s .uncheckedAdd a b rfl hCM haChk hbChk hOvf

/-- In-bounds Profile v2 operational contract for `unchecked_sub`. -/
theorem uncheckedSub_exec (cm : CallerMemory) (w : IntWidth) (s : Bool)
    (a b : ScalarVal)
    (hCM : validCallerMemory cm = true)
    (haChk : checkValV2 (.scalar a) (.int w s) = true)
    (hbChk : checkValV2 (.scalar b) (.int w s) = true)
    (hIn : scalarInBounds w s (decodeScalar a - decodeScalar b)) :
    PureStdlibResultV2 (uncheckedSubBody w s)
      { args := [.scalar a, .scalar b], callerMem := cm }
      (.scalar (encodeScalar w s (decodeScalar a - decodeScalar b))) :=
  sysrootUnchecked_exec cm w s .uncheckedSub a b rfl hCM haChk hbChk hIn

/-- Overflow/underflow UB witness for `unchecked_sub`. -/
theorem uncheckedSub_ub (cm : CallerMemory) (w : IntWidth) (s : Bool)
    (a b : ScalarVal)
    (hCM : validCallerMemory cm = true)
    (haChk : checkValV2 (.scalar a) (.int w s) = true)
    (hbChk : checkValV2 (.scalar b) (.int w s) = true)
    (hOvf : ¬ scalarInBounds w s (decodeScalar a - decodeScalar b)) :
    SysrootNumUbV2 (uncheckedSubBody w s)
      { args := [.scalar a, .scalar b], callerMem := cm } :=
  sysrootUnchecked_ub cm w s .uncheckedSub a b rfl hCM haChk hbChk hOvf

/-- In-bounds Profile v2 operational contract for `unchecked_mul`. -/
theorem uncheckedMul_exec (cm : CallerMemory) (w : IntWidth) (s : Bool)
    (a b : ScalarVal)
    (hCM : validCallerMemory cm = true)
    (haChk : checkValV2 (.scalar a) (.int w s) = true)
    (hbChk : checkValV2 (.scalar b) (.int w s) = true)
    (hIn : scalarInBounds w s (decodeScalar a * decodeScalar b)) :
    PureStdlibResultV2 (uncheckedMulBody w s)
      { args := [.scalar a, .scalar b], callerMem := cm }
      (.scalar (encodeScalar w s (decodeScalar a * decodeScalar b))) :=
  sysrootUnchecked_exec cm w s .uncheckedMul a b rfl hCM haChk hbChk hIn

/-- Overflow/underflow UB witness for `unchecked_mul`. -/
theorem uncheckedMul_ub (cm : CallerMemory) (w : IntWidth) (s : Bool)
    (a b : ScalarVal)
    (hCM : validCallerMemory cm = true)
    (haChk : checkValV2 (.scalar a) (.int w s) = true)
    (hbChk : checkValV2 (.scalar b) (.int w s) = true)
    (hOvf : ¬ scalarInBounds w s (decodeScalar a * decodeScalar b)) :
    SysrootNumUbV2 (uncheckedMulBody w s)
      { args := [.scalar a, .scalar b], callerMem := cm } :=
  sysrootUnchecked_ub cm w s .uncheckedMul a b rfl hCM haChk hbChk hOvf

/-- Unsigned `Nat`-level in-bounds contract for `unchecked_add`. -/
theorem uncheckedAdd_unsigned_exec (cm : CallerMemory) (w : IntWidth)
    (a b : ScalarVal)
    (hCM : validCallerMemory cm = true)
    (haChk : checkValV2 (.scalar a) (.int w false) = true)
    (hbChk : checkValV2 (.scalar b) (.int w false) = true)
    (hLt : uintVal a + uintVal b < uintMod w) :
    PureStdlibResultV2 (uncheckedAddBody w false)
      { args := [.scalar a, .scalar b], callerMem := cm }
      (.scalar (mkUint w (uintVal a + uintVal b))) := by
  let ⟨_, haS, _⟩ := sn_checkValV2_int_meta haChk
  let ⟨_, hbS, _⟩ := sn_checkValV2_int_meta hbChk
  have hIn : scalarInBounds w false (decodeScalar a + decodeScalar b) := by
    rw [stdlib_decodeScalar_eq_uintVal haS, stdlib_decodeScalar_eq_uintVal hbS,
      int_ofNat_add]
    exact (scalarInBounds_unsigned_ofNat_iff w _).mpr hLt
  have h := uncheckedAdd_exec cm w false a b hCM haChk hbChk hIn
  rw [stdlib_decodeScalar_eq_uintVal haS, stdlib_decodeScalar_eq_uintVal hbS,
    int_ofNat_add, encodeScalar_ofNat_unsigned] at h
  exact h

/-- Unsigned `Nat`-level overflow UB witness for `unchecked_add`. -/
theorem uncheckedAdd_unsigned_ub (cm : CallerMemory) (w : IntWidth)
    (a b : ScalarVal)
    (hCM : validCallerMemory cm = true)
    (haChk : checkValV2 (.scalar a) (.int w false) = true)
    (hbChk : checkValV2 (.scalar b) (.int w false) = true)
    (hOvf : uintMod w ≤ uintVal a + uintVal b) :
    SysrootNumUbV2 (uncheckedAddBody w false)
      { args := [.scalar a, .scalar b], callerMem := cm } := by
  let ⟨haW, haS, _⟩ := sn_checkValV2_int_meta haChk
  let ⟨hbW, hbS, _⟩ := sn_checkValV2_int_meta hbChk
  exact sysrootNumCall_ub_of_binOp ⟨.uncheckedAdd, w, false⟩ cm a b hCM
    haChk hbChk (evalBinOp_addUnchecked_unsigned_ub haW haS hbW hbS hOvf)

/-- Unsigned `Nat`-level in-bounds contract for `unchecked_sub`. -/
theorem uncheckedSub_unsigned_exec (cm : CallerMemory) (w : IntWidth)
    (a b : ScalarVal)
    (hCM : validCallerMemory cm = true)
    (haChk : checkValV2 (.scalar a) (.int w false) = true)
    (hbChk : checkValV2 (.scalar b) (.int w false) = true)
    (hLe : uintVal b ≤ uintVal a) :
    PureStdlibResultV2 (uncheckedSubBody w false)
      { args := [.scalar a, .scalar b], callerMem := cm }
      (.scalar (mkUint w (uintVal a - uintVal b))) := by
  let ⟨haW, haS, _⟩ := sn_checkValV2_int_meta haChk
  let ⟨_, hbS, _⟩ := sn_checkValV2_int_meta hbChk
  have haLt : uintVal a < uintMod w := by
    rw [← haW]; exact uintVal_lt_uintMod a
  have hDiffLt : uintVal a - uintVal b < uintMod w :=
    Nat.lt_of_le_of_lt (Nat.sub_le _ _) haLt
  have hIn : scalarInBounds w false (decodeScalar a - decodeScalar b) := by
    rw [stdlib_decodeScalar_eq_uintVal haS, stdlib_decodeScalar_eq_uintVal hbS,
      int_ofNat_sub_of_le hLe]
    exact (scalarInBounds_unsigned_ofNat_iff w _).mpr hDiffLt
  have h := uncheckedSub_exec cm w false a b hCM haChk hbChk hIn
  rw [stdlib_decodeScalar_eq_uintVal haS, stdlib_decodeScalar_eq_uintVal hbS,
    int_ofNat_sub_of_le hLe, encodeScalar_ofNat_unsigned] at h
  exact h

/-- Unsigned `Nat`-level underflow UB witness for `unchecked_sub`. -/
theorem uncheckedSub_unsigned_ub (cm : CallerMemory) (w : IntWidth)
    (a b : ScalarVal)
    (hCM : validCallerMemory cm = true)
    (haChk : checkValV2 (.scalar a) (.int w false) = true)
    (hbChk : checkValV2 (.scalar b) (.int w false) = true)
    (hOvf : uintVal a < uintVal b) :
    SysrootNumUbV2 (uncheckedSubBody w false)
      { args := [.scalar a, .scalar b], callerMem := cm } := by
  let ⟨haW, haS, _⟩ := sn_checkValV2_int_meta haChk
  let ⟨hbW, hbS, _⟩ := sn_checkValV2_int_meta hbChk
  exact sysrootNumCall_ub_of_binOp ⟨.uncheckedSub, w, false⟩ cm a b hCM
    haChk hbChk (evalBinOp_subUnchecked_unsigned_ub haW haS hbW hbS hOvf)

/-- Unsigned `Nat`-level in-bounds contract for `unchecked_mul`. -/
theorem uncheckedMul_unsigned_exec (cm : CallerMemory) (w : IntWidth)
    (a b : ScalarVal)
    (hCM : validCallerMemory cm = true)
    (haChk : checkValV2 (.scalar a) (.int w false) = true)
    (hbChk : checkValV2 (.scalar b) (.int w false) = true)
    (hLt : uintVal a * uintVal b < uintMod w) :
    PureStdlibResultV2 (uncheckedMulBody w false)
      { args := [.scalar a, .scalar b], callerMem := cm }
      (.scalar (mkUint w (uintVal a * uintVal b))) := by
  let ⟨_, haS, _⟩ := sn_checkValV2_int_meta haChk
  let ⟨_, hbS, _⟩ := sn_checkValV2_int_meta hbChk
  have hIn : scalarInBounds w false (decodeScalar a * decodeScalar b) := by
    rw [stdlib_decodeScalar_eq_uintVal haS, stdlib_decodeScalar_eq_uintVal hbS,
      int_ofNat_mul]
    exact (scalarInBounds_unsigned_ofNat_iff w _).mpr hLt
  have h := uncheckedMul_exec cm w false a b hCM haChk hbChk hIn
  rw [stdlib_decodeScalar_eq_uintVal haS, stdlib_decodeScalar_eq_uintVal hbS,
    int_ofNat_mul, encodeScalar_ofNat_unsigned] at h
  exact h

/-- Unsigned `Nat`-level overflow UB witness for `unchecked_mul`. -/
theorem uncheckedMul_unsigned_ub (cm : CallerMemory) (w : IntWidth)
    (a b : ScalarVal)
    (hCM : validCallerMemory cm = true)
    (haChk : checkValV2 (.scalar a) (.int w false) = true)
    (hbChk : checkValV2 (.scalar b) (.int w false) = true)
    (hOvf : uintMod w ≤ uintVal a * uintVal b) :
    SysrootNumUbV2 (uncheckedMulBody w false)
      { args := [.scalar a, .scalar b], callerMem := cm } := by
  let ⟨haW, haS, _⟩ := sn_checkValV2_int_meta haChk
  let ⟨hbW, hbS, _⟩ := sn_checkValV2_int_meta hbChk
  exact sysrootNumCall_ub_of_binOp ⟨.uncheckedMul, w, false⟩ cm a b hCM
    haChk hbChk (evalBinOp_mulUnchecked_unsigned_ub haW haS hbW hbS hOvf)

/-! ### Operational Agreement & Wraparound Divergence Laws -/

private theorem specSysrootMath_counterpart (k : SysrootNumKind) (l r : Int) :
    specSysrootMath (sysrootWrappingCounterpart k) l r =
      specSysrootMath k l r := by
  cases k <;> rfl

private theorem sysrootKindIsUnchecked_counterpart (k : SysrootNumKind) :
    sysrootKindIsUnchecked (sysrootWrappingCounterpart k) = false := by
  cases k <;> rfl

/-- Operational agreement law: whenever no overflow occurs (`scalarInBounds`),
`wrapping_{add,sub,mul}` and `unchecked_{add,sub,mul}` return the exact same
`ScalarVal` whose decoded value equals the exact mathematical integer result. -/
theorem wrapping_agrees_unchecked_of_inBounds (cm : CallerMemory)
    (w : IntWidth) (s : Bool) (k : SysrootNumKind) (a b : ScalarVal)
    (hUn : sysrootKindIsUnchecked k = true)
    (hCM : validCallerMemory cm = true)
    (haChk : checkValV2 (.scalar a) (.int w s) = true)
    (hbChk : checkValV2 (.scalar b) (.int w s) = true)
    (hIn : scalarInBounds w s
      (specSysrootMath k (decodeScalar a) (decodeScalar b))) :
    let res := encodeScalar w s
      (specSysrootMath k (decodeScalar a) (decodeScalar b))
    PureStdlibResultV2 (sysrootNumCallBody ⟨sysrootWrappingCounterpart k, w, s⟩)
        { args := [.scalar a, .scalar b], callerMem := cm } (.scalar res) ∧
      PureStdlibResultV2 (sysrootNumCallBody ⟨k, w, s⟩)
        { args := [.scalar a, .scalar b], callerMem := cm } (.scalar res) ∧
      decodeScalar res =
        specSysrootMath k (decodeScalar a) (decodeScalar b) := by
  have hW := sysrootWrapping_exec cm w s (sysrootWrappingCounterpart k) a b
    (sysrootKindIsUnchecked_counterpart k) hCM haChk hbChk
  rw [specSysrootMath_counterpart] at hW
  refine ⟨hW, sysrootUnchecked_exec cm w s k a b hUn hCM haChk hbChk hIn, ?_⟩
  rw [decodeScalar_encodeScalar]
  exact specWrapInt_eq_self_of_inBounds hIn

/-- Operational divergence law: whenever overflow or underflow occurs
(`¬ scalarInBounds`), `wrapping_{add,sub,mul}` terminates cleanly with a wrapped
value strictly different from the mathematical result, while
`unchecked_{add,sub,mul}` faults `.undefined` (`¬ WellFormedV2`) and satisfies
no `PureStdlibResultV2`. -/
theorem wrapping_diverges_unchecked_of_overflow (cm : CallerMemory)
    (w : IntWidth) (s : Bool) (k : SysrootNumKind) (a b : ScalarVal)
    (hUn : sysrootKindIsUnchecked k = true)
    (hCM : validCallerMemory cm = true)
    (haChk : checkValV2 (.scalar a) (.int w s) = true)
    (hbChk : checkValV2 (.scalar b) (.int w s) = true)
    (hOvf : ¬ scalarInBounds w s
      (specSysrootMath k (decodeScalar a) (decodeScalar b))) :
    let res := encodeScalar w s
      (specSysrootMath k (decodeScalar a) (decodeScalar b))
    PureStdlibResultV2 (sysrootNumCallBody ⟨sysrootWrappingCounterpart k, w, s⟩)
        { args := [.scalar a, .scalar b], callerMem := cm } (.scalar res) ∧
      decodeScalar res ≠
        specSysrootMath k (decodeScalar a) (decodeScalar b) ∧
      SysrootNumUbV2 (sysrootNumCallBody ⟨k, w, s⟩)
        { args := [.scalar a, .scalar b], callerMem := cm } ∧
      (∀ v : Val, ¬ PureStdlibResultV2 (sysrootNumCallBody ⟨k, w, s⟩)
        { args := [.scalar a, .scalar b], callerMem := cm } v) := by
  have hW := sysrootWrapping_exec cm w s (sysrootWrappingCounterpart k) a b
    (sysrootKindIsUnchecked_counterpart k) hCM haChk hbChk
  rw [specSysrootMath_counterpart] at hW
  have hUb := sysrootUnchecked_ub cm w s k a b hUn hCM haChk hbChk hOvf
  refine ⟨hW, ?_, hUb, not_pureStdlibResultV2_of_ub hUb⟩
  rw [decodeScalar_encodeScalar]
  exact specWrapInt_ne_self_of_not_inBounds hOvf

/-- Negative soundness for wrapping sysroot calls via
`not_pureStdlibResultV2_of_ne`. -/
theorem sysrootWrapping_not_result_of_ne (cm : CallerMemory) (w : IntWidth)
    (s : Bool) (k : SysrootNumKind) (a b : ScalarVal) (wrong : Val)
    (hWrap : sysrootKindIsUnchecked k = false)
    (hCM : validCallerMemory cm = true)
    (haChk : checkValV2 (.scalar a) (.int w s) = true)
    (hbChk : checkValV2 (.scalar b) (.int w s) = true)
    (hNe : Val.scalar (encodeScalar w s
      (specSysrootMath k (decodeScalar a) (decodeScalar b))) ≠ wrong) :
    ¬ PureStdlibResultV2 (sysrootNumCallBody ⟨k, w, s⟩)
      { args := [.scalar a, .scalar b], callerMem := cm } wrong :=
  not_pureStdlibResultV2_of_ne
    (sysrootWrapping_exec cm w s k a b hWrap hCM haChk hbChk) hNe

/-- Negative soundness for in-bounds unchecked sysroot calls via
`not_pureStdlibResultV2_of_ne`. -/
theorem sysrootUnchecked_not_result_of_ne (cm : CallerMemory) (w : IntWidth)
    (s : Bool) (k : SysrootNumKind) (a b : ScalarVal) (wrong : Val)
    (hUn : sysrootKindIsUnchecked k = true)
    (hCM : validCallerMemory cm = true)
    (haChk : checkValV2 (.scalar a) (.int w s) = true)
    (hbChk : checkValV2 (.scalar b) (.int w s) = true)
    (hIn : scalarInBounds w s
      (specSysrootMath k (decodeScalar a) (decodeScalar b)))
    (hNe : Val.scalar (encodeScalar w s
      (specSysrootMath k (decodeScalar a) (decodeScalar b))) ≠ wrong) :
    ¬ PureStdlibResultV2 (sysrootNumCallBody ⟨k, w, s⟩)
      { args := [.scalar a, .scalar b], callerMem := cm } wrong :=
  not_pureStdlibResultV2_of_ne
    (sysrootUnchecked_exec cm w s k a b hUn hCM haChk hbChk hIn) hNe

/-! ## `zerocopy`-Motivated Compound Layout Offset Helper -/

/-- Pure-MIR Profile v2 model for `zerocopy`-style layout stride offset
arithmetic `base.unchecked_add(count.unchecked_mul(elem_size))` via two
chained `TerminatorKind.sysrootCall` terminators.
Locals: `_0 : uN` (return), `_1 : uN` (`base`), `_2 : uN` (`count`),
`_3 : uN` (`elem_size`), `_4 : uN` (`count * elem_size`). -/
@[expose] noncomputable def uncheckedStrideOffsetBody (w : IntWidth) : Body :=
  let ty : MirTy := .int w false
  { identity := "anneal::stdlib_model::sysroot_num::unchecked_stride_offset"
    argumentCount := 3
    isUnsafe := true
    isExternal := false
    abi := .rust
    locals := [ty, ty, ty, ty, ty]
    basicBlocks := [
      -- bb0: _4 = unchecked_mul(_2, _3) -> bb1
      { statements := []
        terminator := .sysrootCall ⟨.uncheckedMul, w, false⟩
          [.copy ⟨2, []⟩, .copy ⟨3, []⟩] ⟨4, []⟩ (some 1) .unreachable
        cleanup := false },
      -- bb1: _0 = unchecked_add(_1, _4) -> bb2
      { statements := []
        terminator := .sysrootCall ⟨.uncheckedAdd, w, false⟩
          [.copy ⟨1, []⟩, .copy ⟨4, []⟩] ⟨0, []⟩ (some 2) .unreachable
        cleanup := false },
      -- bb2: return _0
      { statements := []
        terminator := .return_
        cleanup := false }
    ] }

/-- `uncheckedStrideOffsetBody w` passes `BodyStaticAdmittedV2` for every
`IntWidth`. -/
theorem uncheckedStrideOffsetBody_admitted (w : IntWidth) :
    BodyStaticAdmittedV2 (stdlibProg (uncheckedStrideOffsetBody w))
      (uncheckedStrideOffsetBody w) = true := by
  cases w <;> rfl

private theorem uncheckedStrideOffset_init_ok (w : IntWidth)
    (cm : CallerMemory) (base count elemSize : ScalarVal)
    (hCM : validCallerMemory cm = true)
    (hBase : checkValV2 (.scalar base) (.int w false) = true)
    (hCount : checkValV2 (.scalar count) (.int w false) = true)
    (hElem : checkValV2 (.scalar elemSize) (.int w false) = true) :
    initStateV2 (stdlibProg (uncheckedStrideOffsetBody w))
        { args := [.scalar base, .scalar count, .scalar elemSize],
          callerMem := cm } =
      .ok (stdlibState cm 0 0
        [.immediate none,
         .immediate (some (.scalar base)),
         .immediate (some (.scalar count)),
         .immediate (some (.scalar elemSize)),
         .immediate none]) := by
  have hArgs : checkArgsMatchV2
      [.scalar base, .scalar count, .scalar elemSize]
      [.int w false, .int w false, .int w false] = true := by
    change checkValV2 (.scalar base) (.int w false) &&
      (checkValV2 (.scalar count) (.int w false) &&
        (checkValV2 (.scalar elemSize) (.int w false) && true)) = true
    rw [hBase, hCount, hElem]
    rfl
  exact stdlib_init_ok hCM rfl rfl rfl rfl rfl rfl rfl hArgs rfl rfl rfl rfl rfl

private theorem uncheckedStrideOffset_callArgs_bb0 (w : IntWidth) :
    callArgsMatchBody (uncheckedStrideOffsetBody w).locals
      [.copy ⟨2, []⟩, .copy ⟨3, []⟩]
      [.int w false, .int w false] = true := by
  simp only [uncheckedStrideOffsetBody, callArgsMatchBody,
    Trusted.MirSemantics.getElem?, List.isEmpty, mirTy_int_beq_refl]
  rfl

private theorem uncheckedStrideOffset_callArgs_bb1 (w : IntWidth) :
    callArgsMatchBody (uncheckedStrideOffsetBody w).locals
      [.copy ⟨1, []⟩, .copy ⟨4, []⟩]
      [.int w false, .int w false] = true := by
  simp only [uncheckedStrideOffsetBody, callArgsMatchBody,
    Trusted.MirSemantics.getElem?, List.isEmpty, mirTy_int_beq_refl]
  rfl

/-- In-bounds Profile v2 operational contract for `uncheckedStrideOffsetBody w`:
returns `base + count * elem_size` with unchanged caller memory whenever
`base + count * elem_size < uintMod w`. -/
theorem uncheckedStrideOffset_exec (cm : CallerMemory) (w : IntWidth)
    (base count elemSize : ScalarVal)
    (hCM : validCallerMemory cm = true)
    (hBase : checkValV2 (.scalar base) (.int w false) = true)
    (hCount : checkValV2 (.scalar count) (.int w false) = true)
    (hElem : checkValV2 (.scalar elemSize) (.int w false) = true)
    (hTotal : uintVal base + uintVal count * uintVal elemSize < uintMod w) :
    PureStdlibResultV2 (uncheckedStrideOffsetBody w)
      { args := [.scalar base, .scalar count, .scalar elemSize],
        callerMem := cm }
      (.scalar (mkUint w
        (uintVal base + uintVal count * uintVal elemSize))) := by
  let ⟨hBW, hBS, _⟩ := sn_checkValV2_int_meta hBase
  let ⟨hCW, hCS, _⟩ := sn_checkValV2_int_meta hCount
  let ⟨hEW, hES, _⟩ := sn_checkValV2_int_meta hElem
  have hMulLt : uintVal count * uintVal elemSize < uintMod w :=
    Nat.lt_of_le_of_lt (Nat.le_add_left _ _) hTotal
  let stride := mkUint w (uintVal count * uintVal elemSize)
  let total := mkUint w (uintVal base + uintVal count * uintVal elemSize)
  have hStrideVal : uintVal stride = uintVal count * uintVal elemSize := by
    unfold stride
    rw [uintVal_mkUint, nat_mod_eq_of_lt hMulLt]
  have hMulBin : evalBinOp .mulUnchecked (.scalar count) (.scalar elemSize) =
      .ok (.scalar stride) := by
    have hIn : scalarInBounds w false
        (decodeScalar count * decodeScalar elemSize) := by
      rw [stdlib_decodeScalar_eq_uintVal hCS,
        stdlib_decodeScalar_eq_uintVal hES, int_ofNat_mul]
      exact (scalarInBounds_unsigned_ofNat_iff w _).mpr hMulLt
    have h := evalBinOp_sysroot_unchecked_ok (k := .uncheckedMul) rfl
      hCW hCS hEW hES hIn
    dsimp only [sysrootNumBinOp, specSysrootMath] at h
    rw [stdlib_decodeScalar_eq_uintVal hCS,
      stdlib_decodeScalar_eq_uintVal hES, int_ofNat_mul,
      encodeScalar_ofNat_unsigned] at h
    exact h
  have hAddBin : evalBinOp .addUnchecked (.scalar base) (.scalar stride) =
      .ok (.scalar total) := by
    have hIn : scalarInBounds w false
        (decodeScalar base + decodeScalar stride) := by
      rw [stdlib_decodeScalar_eq_uintVal hBS,
        stdlib_decodeScalar_eq_uintVal rfl, hStrideVal, int_ofNat_add]
      exact (scalarInBounds_unsigned_ofNat_iff w _).mpr hTotal
    have h := evalBinOp_sysroot_unchecked_ok (k := .uncheckedAdd) rfl
      hBW hBS rfl rfl hIn
    dsimp only [sysrootNumBinOp, specSysrootMath] at h
    rw [stdlib_decodeScalar_eq_uintVal hBS,
      stdlib_decodeScalar_eq_uintVal rfl, hStrideVal, int_ofNat_add,
      encodeScalar_ofNat_unsigned] at h
    exact h
  have hInit := uncheckedStrideOffset_init_ok w cm base count elemSize
    hCM hBase hCount hElem
  apply pureStdlibResultV2_of_runs hInit
  apply runsV2_step (s' := stdlibState cm 1 0
    [.immediate none,
     .immediate (some (.scalar base)),
     .immediate (some (.scalar count)),
     .immediate (some (.scalar elemSize)),
     .immediate (some (.scalar stride))])
  · exact evalStepV2_sysrootNum_ok
      (p := stdlibProg (uncheckedStrideOffsetBody w))
      (body := uncheckedStrideOffsetBody w) rfl rfl rfl rfl rfl
      (sn_evalArgOperandsV2_two_copy_int rfl rfl rfl rfl)
      hMulBin
      (sn_writePlaceV2_local_imm (checkValV2_mkUint w _) rfl rfl)
      rfl rfl rfl rfl rfl rfl (uncheckedStrideOffset_callArgs_bb0 w)
  apply runsV2_step (s' := stdlibState cm 2 0
    [.immediate (some (.scalar total)),
     .immediate (some (.scalar base)),
     .immediate (some (.scalar count)),
     .immediate (some (.scalar elemSize)),
     .immediate (some (.scalar stride))])
  · exact evalStepV2_sysrootNum_ok
      (p := stdlibProg (uncheckedStrideOffsetBody w))
      (body := uncheckedStrideOffsetBody w) rfl rfl rfl rfl rfl
      (sn_evalArgOperandsV2_two_copy_int rfl rfl rfl rfl)
      hAddBin
      (sn_writePlaceV2_local_imm (checkValV2_mkUint w _) rfl rfl)
      rfl rfl rfl rfl rfl rfl (uncheckedStrideOffset_callArgs_bb1 w)
  apply runsV2_done (out := .returned ⟨.scalar total, cm⟩)
  · exact stdlib_return_ok hCM rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
  · rfl

/-- Stage-1 (`unchecked_mul`) overflow UB witness for
`uncheckedStrideOffsetBody w`: faults `.undefined` at `bb0` when
`count * elem_size ≥ uintMod w`. -/
theorem uncheckedStrideOffset_mul_ub (cm : CallerMemory) (w : IntWidth)
    (base count elemSize : ScalarVal)
    (hCM : validCallerMemory cm = true)
    (hBase : checkValV2 (.scalar base) (.int w false) = true)
    (hCount : checkValV2 (.scalar count) (.int w false) = true)
    (hElem : checkValV2 (.scalar elemSize) (.int w false) = true)
    (hMulOvf : uintMod w ≤ uintVal count * uintVal elemSize) :
    SysrootNumUbV2 (uncheckedStrideOffsetBody w)
      { args := [.scalar base, .scalar count, .scalar elemSize],
        callerMem := cm } := by
  let ⟨hCW, hCS, _⟩ := sn_checkValV2_int_meta hCount
  let ⟨hEW, hES, _⟩ := sn_checkValV2_int_meta hElem
  have hInit := uncheckedStrideOffset_init_ok w cm base count elemSize
    hCM hBase hCount hElem
  have hFault : evalStepV2 (stdlibProg (uncheckedStrideOffsetBody w))
      (stdlibState cm 0 0
        [.immediate none,
         .immediate (some (.scalar base)),
         .immediate (some (.scalar count)),
         .immediate (some (.scalar elemSize)),
         .immediate none]) = .fault .undefined :=
    stdlib_sysrootNum_fault rfl rfl rfl rfl
      (sn_evalArgOperandsV2_two_copy_int rfl rfl rfl rfl)
      (evalBinOp_mulUnchecked_unsigned_ub hCW hCS hEW hES hMulOvf)
      rfl rfl rfl rfl rfl rfl (uncheckedStrideOffset_callArgs_bb0 w)
  exact sysrootNumUbV2_of_step_fault hInit (ReachesV2.refl _) hFault

/-- Stage-2 (`unchecked_add`) overflow UB witness for
`uncheckedStrideOffsetBody w`: steps cleanly through `bb0` (`unchecked_mul`)
and faults `.undefined` at `bb1` (`unchecked_add`) when
`count * elem_size < uintMod w` and `base + count * elem_size ≥ uintMod w`. -/
theorem uncheckedStrideOffset_add_ub (cm : CallerMemory) (w : IntWidth)
    (base count elemSize : ScalarVal)
    (hCM : validCallerMemory cm = true)
    (hBase : checkValV2 (.scalar base) (.int w false) = true)
    (hCount : checkValV2 (.scalar count) (.int w false) = true)
    (hElem : checkValV2 (.scalar elemSize) (.int w false) = true)
    (hMulOk : uintVal count * uintVal elemSize < uintMod w)
    (hAddOvf : uintMod w ≤ uintVal base + uintVal count * uintVal elemSize) :
    SysrootNumUbV2 (uncheckedStrideOffsetBody w)
      { args := [.scalar base, .scalar count, .scalar elemSize],
        callerMem := cm } := by
  let ⟨hBW, hBS, _⟩ := sn_checkValV2_int_meta hBase
  let ⟨hCW, hCS, _⟩ := sn_checkValV2_int_meta hCount
  let ⟨hEW, hES, _⟩ := sn_checkValV2_int_meta hElem
  let stride := mkUint w (uintVal count * uintVal elemSize)
  have hStrideVal : uintVal stride = uintVal count * uintVal elemSize := by
    unfold stride
    rw [uintVal_mkUint, nat_mod_eq_of_lt hMulOk]
  have hMulBin : evalBinOp .mulUnchecked (.scalar count) (.scalar elemSize) =
      .ok (.scalar stride) := by
    have hIn : scalarInBounds w false
        (decodeScalar count * decodeScalar elemSize) := by
      rw [stdlib_decodeScalar_eq_uintVal hCS,
        stdlib_decodeScalar_eq_uintVal hES, int_ofNat_mul]
      exact (scalarInBounds_unsigned_ofNat_iff w _).mpr hMulOk
    have h := evalBinOp_sysroot_unchecked_ok (k := .uncheckedMul) rfl
      hCW hCS hEW hES hIn
    dsimp only [sysrootNumBinOp, specSysrootMath] at h
    rw [stdlib_decodeScalar_eq_uintVal hCS,
      stdlib_decodeScalar_eq_uintVal hES, int_ofNat_mul,
      encodeScalar_ofNat_unsigned] at h
    exact h
  have hAddErr : evalBinOp .addUnchecked (.scalar base) (.scalar stride) =
      .error .undefined :=
    evalBinOp_addUnchecked_unsigned_ub hBW hBS rfl rfl
      (by rw [hStrideVal]; exact hAddOvf)
  have hInit := uncheckedStrideOffset_init_ok w cm base count elemSize
    hCM hBase hCount hElem
  let s0 := stdlibState cm 0 0
    [.immediate none,
     .immediate (some (.scalar base)),
     .immediate (some (.scalar count)),
     .immediate (some (.scalar elemSize)),
     .immediate none]
  let s1 := stdlibState cm 1 0
    [.immediate none,
     .immediate (some (.scalar base)),
     .immediate (some (.scalar count)),
     .immediate (some (.scalar elemSize)),
     .immediate (some (.scalar stride))]
  have hStep0 : evalStepV2 (stdlibProg (uncheckedStrideOffsetBody w)) s0 =
      .step s1 :=
    evalStepV2_sysrootNum_ok
      (p := stdlibProg (uncheckedStrideOffsetBody w))
      (body := uncheckedStrideOffsetBody w) rfl rfl rfl rfl rfl
      (sn_evalArgOperandsV2_two_copy_int rfl rfl rfl rfl)
      hMulBin
      (sn_writePlaceV2_local_imm (checkValV2_mkUint w _) rfl rfl)
      rfl rfl rfl rfl rfl rfl (uncheckedStrideOffset_callArgs_bb0 w)
  have hFault1 : evalStepV2 (stdlibProg (uncheckedStrideOffsetBody w)) s1 =
      .fault .undefined :=
    stdlib_sysrootNum_fault rfl rfl rfl rfl
      (sn_evalArgOperandsV2_two_copy_int rfl rfl rfl rfl)
      hAddErr rfl rfl rfl rfl rfl rfl (uncheckedStrideOffset_callArgs_bb1 w)
  have hNe0 : evalStepV2 (stdlibProg (uncheckedStrideOffsetBody w)) s0 ≠
      .fault .unsupported := by
    rw [hStep0]; intro h; cases h
  exact sysrootNumUbV2_of_step_fault hInit
    (ReachesV2.tail (ReachesV2.refl s0)
      ⟨0, validChoiceV2_zero _ _,
        by rw [evalStepV2Choice_eq_of_ne_unsupported 0 hNe0, hStep0]⟩) hFault1

/-- Unified overflow UB witness for `uncheckedStrideOffsetBody w`: whenever
`base + count * elem_size ≥ uintMod w`, execution faults `.undefined` (either
at `bb0` or `bb1`), refuting `WellFormedV2` and every `PureStdlibResultV2`. -/
theorem uncheckedStrideOffset_overflow_ub (cm : CallerMemory) (w : IntWidth)
    (base count elemSize : ScalarVal)
    (hCM : validCallerMemory cm = true)
    (hBase : checkValV2 (.scalar base) (.int w false) = true)
    (hCount : checkValV2 (.scalar count) (.int w false) = true)
    (hElem : checkValV2 (.scalar elemSize) (.int w false) = true)
    (hOvf : uintMod w ≤ uintVal base + uintVal count * uintVal elemSize) :
    SysrootNumUbV2 (uncheckedStrideOffsetBody w)
      { args := [.scalar base, .scalar count, .scalar elemSize],
        callerMem := cm } ∧
    (∀ v : Val, ¬ PureStdlibResultV2 (uncheckedStrideOffsetBody w)
      { args := [.scalar base, .scalar count, .scalar elemSize],
        callerMem := cm } v) := by
  have hUb : SysrootNumUbV2 (uncheckedStrideOffsetBody w)
      { args := [.scalar base, .scalar count, .scalar elemSize],
        callerMem := cm } := by
    cases Nat.lt_or_ge (uintVal count * uintVal elemSize) (uintMod w) with
    | inl hMulOk =>
      exact uncheckedStrideOffset_add_ub cm w base count elemSize hCM
        hBase hCount hElem hMulOk hOvf
    | inr hMulOvf =>
      exact uncheckedStrideOffset_mul_ub cm w base count elemSize hCM
        hBase hCount hElem hMulOvf
  exact ⟨hUb, not_pureStdlibResultV2_of_ub hUb⟩

/-- Negative soundness for in-bounds `uncheckedStrideOffsetBody w` via
`not_pureStdlibResultV2_of_ne`. -/
theorem uncheckedStrideOffset_not_result_of_ne (cm : CallerMemory)
    (w : IntWidth) (base count elemSize : ScalarVal) (wrong : Val)
    (hCM : validCallerMemory cm = true)
    (hBase : checkValV2 (.scalar base) (.int w false) = true)
    (hCount : checkValV2 (.scalar count) (.int w false) = true)
    (hElem : checkValV2 (.scalar elemSize) (.int w false) = true)
    (hTotal : uintVal base + uintVal count * uintVal elemSize < uintMod w)
    (hNe : Val.scalar (mkUint w
      (uintVal base + uintVal count * uintVal elemSize)) ≠ wrong) :
    ¬ PureStdlibResultV2 (uncheckedStrideOffsetBody w)
      { args := [.scalar base, .scalar count, .scalar elemSize],
        callerMem := cm } wrong :=
  not_pureStdlibResultV2_of_ne
    (uncheckedStrideOffset_exec cm w base count elemSize hCM
      hBase hCount hElem hTotal) hNe

end Anneal.Stdlib.SysrootNum

end
