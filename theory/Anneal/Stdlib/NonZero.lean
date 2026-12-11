-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

module
prelude
public import Anneal.NatBitwise
public import Anneal.Stdlib.Common
public import Anneal.Stdlib.Result
public import Anneal.Stdlib.Cmp

public section

namespace Anneal.Stdlib.NonZero

open Trusted.MirAst Trusted.MirSemantics Anneal.InitLemmas Anneal.MirWp
open Anneal.Stdlib Anneal.Stdlib.Result Anneal.Stdlib.Cmp

/-!
# Zero-TCB Verified `core::num::NonZero` Contracts & MIR Models
  (`Anneal.Stdlib.NonZero`)

Pure mathematical specifications, algebraic laws, canonical Profile v2 niche
ADT layouts (`Option<NonZero<T>>`), `CoreContracts` equivalence and UB
soundness theorems, and operational `PureStdlibResultV2` / `PureStdlibAbortV2`
adequacy proofs for `core::num::NonZero`:
- `NonZero::<uN/iN>::new` (`CoreCallOp.nonZeroNew w s`) returning a niche
  `Option<NonZero<T>>` (`adtOptionShapeV2 (.nonZero w s) vs`) — `None` at `0`,
  `Some(NonZero(x))` on nonzero scalars, and `.error .undefined` on invalid /
  out-of-range scalars
- `NonZero::<uN/iN>::new_unchecked` (`CoreCallOp.nonZeroNewUnchecked w s`) —
  succeeds iff the input scalar is well-formed and nonzero, and faults with
  `.undefined` (both in `CoreContracts` and operationally as
  `ReachesResultV2 ... (.fault .undefined)` / `¬ WellFormedV2`) on `0`
- `NonZero::<uN/iN>::get` (`CoreCallOp.nonZeroGet w s`) — recovers the inner
  scalar (`get(new_unchecked(x)) = x` and `get(unwrap(new(x))) = x`), and
  faults `.undefined` on an invalid zero scalar
- `Option<NonZero<uN/iN>>::unwrap` (`CoreCallOp.optionUnwrap (.nonZero w s)`) —
  returns the inner `NonZero` scalar on `Some`, panics / aborts cleanly under
  `--panic abort` on `None`, and faults `.undefined` on invalid payloads
- `NonZero<uN>` constants (`MIN`, `MAX`) via `evalConstLitV2`,
  `NonZero<iN>` constants (`nonZeroSintMinScalar`, `nonZeroSintMaxScalar`)
  with `checkValV2`/`decodeScalar` theorems, and `NonZero<uN>::is_power_of_two`
  via `CoreCallOp.numIsPowerOfTwo`
- `zerocopy`-style alignment/size divisor safety witnesses
  (`divRemByNonZeroUsizeBody`, `checkedDivUsizeViaNonZeroBody`, and
  `alignmentLayoutNonZero_divRem_exec`): a checked `NonZero<usize>` (and any
  valid `LayoutData` alignment `2^alignLog2`) guarantees UB-free and panic-free
  division and remainder with exact Euclidean invariants.

Gap: these MIR bodies use `anneal::stdlib_model::nonzero::*` identities and
monomorphic by-value signatures invoking existing trusted `CoreCallOp`
contracts; automated bridging from captured sysroot `core::num::nonzero` MIR
remains follow-up work.
-/

/-! ## Pure Mathematical Specifications, Constants & Algebraic Laws -/

/-- Pure nonzero validity predicate on raw unsigned bit patterns (`n ≠ 0`). -/
@[expose] def specNonZeroIsValid (n : Nat) : Bool :=
  !Nat.beq n 0

/-- Pure nonzero validity predicate on mathematical signed integers
(`x ≠ 0`). -/
@[expose] def specNonZeroIntIsValid (x : Int) : Bool :=
  !decide (x = 0)

/-- Width-bounded unsigned nonzero predicate (`0 < n < 2^w`). -/
@[expose] noncomputable def specNonZeroUintInRange (w : IntWidth)
    (n : Nat) : Bool :=
  !Nat.beq n 0 && Nat.blt n (uintMod w)

/-- Pure specification of `NonZero::<uN>::new(n)`: `none` at `0`, `some n`
otherwise. -/
@[expose] def specNonZeroNew (n : Nat) : Option Nat :=
  if Nat.beq n 0 then none else some n

/-- Pure specification of `NonZero::<iN>::new(x)` over mathematical `Int`. -/
@[expose] def specNonZeroNewInt (x : Int) : Option Int :=
  if decide (x = 0) then none else some x

/-- Pure total specification of `NonZero::<uN>::new_unchecked(n)`: `some n` on
nonzero inputs and `none` (modeling UB) at `0`. -/
@[expose] def specNonZeroNewUnchecked (n : Nat) : Option Nat :=
  specNonZeroNew n

/-- Pure specification of `NonZero::<uN>::get(nz)`: identity on the underlying
nonzero value. -/
@[expose] def specNonZeroGet (n : Nat) : Nat := n

/-- Pure total specification of `Option<NonZero<uN>>::unwrap`: returns `some n`
on `Some(n)` and `none` (modeling panic) on `None`. -/
@[expose] def specNonZeroOptionUnwrap : Option Nat → Option Nat
  | some n => some n
  | none => none

/-- Pure specification of `NonZero::<uN>::is_power_of_two` over width `w`,
matching `Trusted.MirSemantics.countOnesFrom`. -/
@[expose] noncomputable def specNonZeroIsPowerOfTwo (w : IntWidth)
    (n : Nat) : Bool :=
  Nat.beq (countOnesFrom (Nat.mod n (uintMod w)) w.bitWidth) 1

/-- Pure specification of `NonZero::<uN>::MIN` (`1`). -/
@[expose] def specNonZeroUintMin : Nat := 1

/-- Pure specification of `NonZero::<uN>::MAX` (`2^w - 1`). -/
@[expose] noncomputable def specNonZeroUintMax (w : IntWidth) : Nat :=
  uintMax w

/-- Pure specification of `NonZero::<iN>::MIN` (`-2^(w-1)`). -/
@[expose] noncomputable def specNonZeroSintMin (w : IntWidth) : Int :=
  signedMinInt w

/-- Pure specification of `NonZero::<iN>::MAX` (`2^(w-1) - 1`). -/
@[expose] noncomputable def specNonZeroSintMax (w : IntWidth) : Int :=
  Int.ofNat (intWidthHalfModulus w - 1)

/-- Canonical unsigned `NonZero<uN>` scalar constant `MIN = 1`. -/
@[expose] noncomputable def nonZeroUintMinScalar (w : IntWidth) : ScalarVal :=
  mkUint w specNonZeroUintMin

/-- Canonical unsigned `NonZero<uN>` scalar constant `MAX = 2^w - 1`. -/
@[expose] noncomputable def nonZeroUintMaxScalar (w : IntWidth) : ScalarVal :=
  mkUint w (specNonZeroUintMax w)

/-- Canonical signed `NonZero<iN>` scalar constant `MIN = -2^(w-1)`. -/
@[expose] noncomputable def nonZeroSintMinScalar (w : IntWidth) : ScalarVal :=
  mkSint w (intWidthHalfModulus w)

/-- Canonical signed `NonZero<iN>` scalar constant `MAX = 2^(w-1) - 1`. -/
@[expose] noncomputable def nonZeroSintMaxScalar (w : IntWidth) : ScalarVal :=
  mkSint w (intWidthHalfModulus w - 1)

/-- `specNonZeroIsValid n = true ↔ n ≠ 0`. -/
theorem specNonZeroIsValid_iff (n : Nat) :
    specNonZeroIsValid n = true ↔ n ≠ 0 := by
  unfold specNonZeroIsValid
  cases h : Nat.beq n 0 with
  | true =>
    have hEq : n = 0 := (nat_beq_iff n 0).mp h
    constructor
    · intro hf; cases hf
    · intro hNe; exact False.elim (hNe hEq)
  | false =>
    constructor
    · intro _ hEq
      have ht : Nat.beq n 0 = true := (nat_beq_iff n 0).mpr hEq
      rw [h] at ht
      cases ht
    · intro _; rfl

/-- `specNonZeroIsValid n = true ↔ 0 < n`. -/
theorem specNonZeroIsValid_iff_pos (n : Nat) :
    specNonZeroIsValid n = true ↔ 0 < n := by
  rw [specNonZeroIsValid_iff]
  cases n with
  | zero =>
    constructor
    · intro hNe; exact False.elim (hNe rfl)
    · intro hPos; nomatch hPos
  | succ k =>
    exact ⟨fun _ => Nat.zero_lt_succ k, fun _ h => by cases h⟩

/-- `0` is never a valid `NonZero` value. -/
theorem specNonZeroIsValid_zero : specNonZeroIsValid 0 = false := rfl

/-- `specNonZeroNew 0 = none`. -/
theorem specNonZeroNew_zero : specNonZeroNew 0 = none := rfl

/-- `specNonZeroNew n = some n` whenever `n ≠ 0`. -/
theorem specNonZeroNew_of_ne_zero {n : Nat} (h : n ≠ 0) :
    specNonZeroNew n = some n := by
  unfold specNonZeroNew
  have hB : Nat.beq n 0 = false := by
    cases hb : Nat.beq n 0 with
    | false => rfl
    | true => exact False.elim (h ((nat_beq_iff n 0).mp hb))
  rw [hB]
  rfl

/-- `(specNonZeroNew n).isSome` agrees with `specNonZeroIsValid n`. -/
theorem specNonZeroNew_isSome_iff (n : Nat) :
    (specNonZeroNew n).isSome = specNonZeroIsValid n := by
  unfold specNonZeroNew specNonZeroIsValid
  cases Nat.beq n 0 <;> rfl

/-- Pure round-trip law: `get(new(n)) = some n` whenever `n ≠ 0`. -/
theorem specNonZeroGet_new_roundtrip {n : Nat} (h : n ≠ 0) :
    (specNonZeroNew n).map specNonZeroGet = some n := by
  rw [specNonZeroNew_of_ne_zero h]
  rfl

/-- Pure round-trip law: `get(new_unchecked(n)) = some n` whenever `n ≠ 0`. -/
theorem specNonZeroGet_newUnchecked_roundtrip {n : Nat} (h : n ≠ 0) :
    (specNonZeroNewUnchecked n).map specNonZeroGet = some n :=
  specNonZeroGet_new_roundtrip h

/-- Pure unwrap law: `unwrap(new(n)) = some n` when `n ≠ 0`, and `none` at `0`.
-/
theorem specNonZeroOptionUnwrap_new_of_ne_zero {n : Nat} (h : n ≠ 0) :
    specNonZeroOptionUnwrap (specNonZeroNew n) = some n := by
  rw [specNonZeroNew_of_ne_zero h]
  rfl

theorem specNonZeroOptionUnwrap_new_zero :
    specNonZeroOptionUnwrap (specNonZeroNew 0) = none := rfl

/-- `1 < uintMod w` for every `IntWidth`. -/
theorem one_lt_uintMod (w : IntWidth) : 1 < uintMod w := by
  cases w <;> decide

/-- `0 < uintMax w` for every `IntWidth`. -/
theorem uintMax_pos (w : IntWidth) : 0 < uintMax w := by
  unfold uintMax
  exact Nat.sub_pos_of_lt (one_lt_uintMod w)

/-- `uintMax w < uintMod w` for every `IntWidth`. -/
theorem uintMax_lt_uintMod (w : IntWidth) : uintMax w < uintMod w := by
  unfold uintMax
  exact Nat.sub_lt (uintMod_pos w) Nat.zero_lt_one

/-- `NonZero::<uN>::MIN` is in range and nonzero for every `IntWidth`. -/
theorem specNonZeroUintMin_valid (w : IntWidth) :
    specNonZeroUintInRange w specNonZeroUintMin = true := by
  unfold specNonZeroUintInRange specNonZeroUintMin
  rw [(nat_blt_iff 1 (uintMod w)).mpr (one_lt_uintMod w)]
  rfl

/-- `NonZero::<uN>::MAX` is in range and nonzero for every `IntWidth`. -/
theorem specNonZeroUintMax_valid (w : IntWidth) :
    specNonZeroUintInRange w (specNonZeroUintMax w) = true := by
  unfold specNonZeroUintInRange specNonZeroUintMax
  have hNz : (!Nat.beq (uintMax w) 0) = true :=
    (specNonZeroIsValid_iff_pos (uintMax w)).mpr (uintMax_pos w)
  rw [hNz, (nat_blt_iff _ _).mpr (uintMax_lt_uintMod w)]
  rfl

/-- `NonZero::<uN>::MIN ≤ NonZero::<uN>::MAX` for every `IntWidth`. -/
theorem specNonZeroUintMin_le_max (w : IntWidth) :
    specNonZeroUintMin ≤ specNonZeroUintMax w :=
  uintMax_pos w

/-- `signedMinInt w = Int.negSucc (intWidthHalfModulus w - 1)` for every width.
-/
theorem signedMinInt_eq_negSucc (w : IntWidth) :
    signedMinInt w = Int.negSucc (intWidthHalfModulus w - 1) := by
  have hH : HPow.hPow (2 : Int) (w.bitWidth - 1) =
      Int.ofNat (intWidthHalfModulus w) := by
    cases w <;> decide
  dsimp only [signedMinInt]
  rw [hH]
  have hPos : 0 < intWidthHalfModulus w := intWidthHalfModulus_pos w
  cases h : intWidthHalfModulus w with
  | zero => rw [h] at hPos; nomatch hPos
  | succ k => rfl

/-- `NonZero::<iN>::MIN` is nonzero for every `IntWidth`. -/
theorem specNonZeroSintMin_valid (w : IntWidth) :
    specNonZeroIntIsValid (specNonZeroSintMin w) = true := by
  unfold specNonZeroIntIsValid specNonZeroSintMin
  rw [signedMinInt_eq_negSucc w]
  have hNe : Int.negSucc (intWidthHalfModulus w - 1) ≠ (0 : Int) := fun h => by
    cases h
  rw [decide_eq_false hNe]
  rfl

/-- `NonZero::<iN>::MAX` is nonzero for every `IntWidth`. -/
theorem specNonZeroSintMax_valid (w : IntWidth) :
    specNonZeroIntIsValid (specNonZeroSintMax w) = true := by
  unfold specNonZeroIntIsValid specNonZeroSintMax
  have hPos : 0 < intWidthHalfModulus w - 1 := by
    cases w <;> decide
  have hNe : Int.ofNat (intWidthHalfModulus w - 1) ≠ (0 : Int) := fun h => by
    have hZ : intWidthHalfModulus w - 1 = 0 := Int.ofNat.inj h
    rw [hZ] at hPos
    nomatch hPos
  rw [decide_eq_false hNe]
  rfl

/-- `decodeScalar (nonZeroSintMinScalar w) = specNonZeroSintMin w`. -/
theorem decodeScalar_nonZeroSintMin (w : IntWidth) :
    decodeScalar (nonZeroSintMinScalar w) = specNonZeroSintMin w := by
  unfold nonZeroSintMinScalar specNonZeroSintMin
  rw [decodeScalar_mkSint_of_ge_half (Nat.le_refl _)
    (intWidthHalfModulus_lt_modulus w)]
  have hHalfSub : uintMod w - intWidthHalfModulus w = intWidthHalfModulus w := by
    change intWidthModulus w - intWidthHalfModulus w = intWidthHalfModulus w
    rw [intWidthModulus_eq_half_add_half w, Nat.add_sub_cancel]
  rw [hHalfSub, signedMinInt_eq_negSucc w]

/-- `decodeScalar (nonZeroSintMaxScalar w) = specNonZeroSintMax w`. -/
theorem decodeScalar_nonZeroSintMax (w : IntWidth) :
    decodeScalar (nonZeroSintMaxScalar w) = specNonZeroSintMax w := by
  unfold nonZeroSintMaxScalar specNonZeroSintMax
  exact decodeScalar_mkSint_of_lt_half
    (Nat.sub_lt (intWidthHalfModulus_pos w) Nat.zero_lt_one)

/-! ### `countOnesFrom` and `is_power_of_two` Algebraic Laws -/

/-- Step unfolding of `countOnesFrom` via `Nat.mod _ 2` and `Nat.div _ 2`,
avoiding raw `Nat.land` / `Nat.shiftRight` reduction in `module` mode. -/
theorem countOnesFrom_succ_eq (bits k : Nat) :
    countOnesFrom bits (k + 1) =
      Nat.mod bits 2 + countOnesFrom (Nat.div bits 2) k := by
  change Nat.land bits 1 + countOnesFrom (Nat.shiftRight bits 1) k = _
  have hAnd : Nat.land bits 1 = Nat.mod bits 2 :=
    Anneal.NatBitwise.land_two_pow_sub_one_eq_mod bits 1
  have hShr : Nat.shiftRight bits 1 = Nat.div bits 2 :=
    Nat.shiftRight_eq_div_pow bits 1
  rw [hAnd, hShr]

/-- `countOnesFrom 0 k = 0` for every bit-width `k`. -/
theorem countOnesFrom_zero : ∀ k : Nat, countOnesFrom 0 k = 0
  | 0 => rfl
  | k + 1 => by
    rw [countOnesFrom_succ_eq, nat_zero_mod, nat_zero_div, countOnesFrom_zero k]

/-- `countOnesFrom 1 (k + 1) = 1` for every `k`. -/
theorem countOnesFrom_one (k : Nat) : countOnesFrom 1 (k + 1) = 1 := by
  rw [countOnesFrom_succ_eq,
    nat_mod_eq_of_lt (by decide : 1 < 2),
    nat_div_eq_of_lt (by decide : 1 < 2),
    countOnesFrom_zero k]

/-- Every power of two `2^j` with `j < k` has `countOnesFrom (2^j) k = 1`. -/
theorem countOnesFrom_two_pow :
    ∀ {k j : Nat}, j < k → countOnesFrom (Nat.pow 2 j) k = 1
  | 0, _, h => by nomatch h
  | k + 1, 0, _ => countOnesFrom_one k
  | k + 1, j + 1, h => by
    rw [countOnesFrom_succ_eq, nat_pow_succ, nat_mul_mod_left,
      Nat.mul_comm (Nat.pow 2 j) 2,
      nat_mul_div_cancel_left (Nat.pow 2 j) (by decide : 0 < 2),
      Nat.zero_add]
    exact countOnesFrom_two_pow (Nat.lt_of_succ_lt_succ h)

/-- `0` is never a power of two at any `IntWidth`. -/
theorem specNonZeroIsPowerOfTwo_zero (w : IntWidth) :
    specNonZeroIsPowerOfTwo w 0 = false := by
  unfold specNonZeroIsPowerOfTwo
  rw [nat_zero_mod, countOnesFrom_zero w.bitWidth]
  rfl

/-- Every `2^j` with `j < w.bitWidth` satisfies
`specNonZeroIsPowerOfTwo w (2^j) = true`. -/
theorem specNonZeroIsPowerOfTwo_two_pow (w : IntWidth) {j : Nat}
    (h : j < w.bitWidth) :
    specNonZeroIsPowerOfTwo w (Nat.pow 2 j) = true := by
  have hMod : uintMod w = Nat.pow 2 w.bitWidth := by
    cases w <;> rfl
  have hLt : Nat.pow 2 j < uintMod w := by
    rw [hMod]
    exact nat_two_pow_lt_of_lt h
  unfold specNonZeroIsPowerOfTwo
  rw [nat_mod_eq_of_lt hLt, countOnesFrom_two_pow h]
  rfl

/-- `1 = 2^0` is a power of two at every `IntWidth`. -/
theorem specNonZeroIsPowerOfTwo_one (w : IntWidth) :
    specNonZeroIsPowerOfTwo w 1 = true :=
  specNonZeroIsPowerOfTwo_two_pow w (j := 0) (by cases w <;> decide)

/-- Every unsigned value `n` with `specNonZeroIsPowerOfTwo w n = true` is
nonzero (`specNonZeroIsValid n = true`). -/
theorem specNonZeroIsPowerOfTwo_implies_valid {w : IntWidth} {n : Nat}
    (hPow : specNonZeroIsPowerOfTwo w n = true) :
    specNonZeroIsValid n = true := by
  apply (specNonZeroIsValid_iff n).mpr
  intro hZ
  subst hZ
  rw [specNonZeroIsPowerOfTwo_zero w] at hPow
  cases hPow

/-! ## Scalar Validity & Niche `Option<NonZero<T>>` ADT Layout -/

private theorem bool_beq_refl_nz (b : Bool) : (b == b) = true := by
  cases b <;> rfl

/-- Elimination of `checkVal (.scalar sv) (.int w s) = true` across signed and
unsigned widths. -/
theorem checkVal_scalar_elim {sv : ScalarVal} {w : IntWidth} {s : Bool}
    (h : checkVal (.scalar sv) (.int w s) = true) :
    sv.width = w ∧ sv.signed = s ∧ sv.wf = true := by
  let ⟨bits, hEq, hTrunc⟩ := checkVal_int_iff.mp h
  injection hEq with hSv
  subst hSv
  refine ⟨rfl, rfl, ?_⟩
  unfold ScalarVal.wf
  dsimp only
  rw [hTrunc]
  exact beq_self_eq_true _

/-- Exact biconditional for `checkValV2 (.scalar sv) (.nonZero w s) = true`:
well-formed integer scalar of `(w, s)` with nonzero bit pattern. -/
theorem checkValV2_nonZero_iff {sv : ScalarVal} {w : IntWidth} {s : Bool} :
    checkValV2 (.scalar sv) (.nonZero w s) = true ↔
      checkVal (.scalar sv) (.int w s) = true ∧ sv.bits.toNat ≠ 0 := by
  change (checkVal (.scalar sv) (.int w s) && !Nat.beq sv.bits.toNat 0) =
      true ↔ _
  rw [bool_and_iff]
  constructor
  · intro ⟨hChk, hNz⟩
    refine ⟨hChk, fun hZ => ?_⟩
    rw [hZ] at hNz
    cases hNz
  · intro ⟨hChk, hNe⟩
    refine ⟨hChk, ?_⟩
    cases hB : Nat.beq sv.bits.toNat 0 with
    | false => rfl
    | true => exact False.elim (hNe ((nat_beq_iff _ _).mp hB))

/-- Any valid `NonZero` scalar has strictly positive `sv.bits.toNat`. -/
theorem checkValV2_nonZero_bits_pos {sv : ScalarVal} {w : IntWidth} {s : Bool}
    (h : checkValV2 (.scalar sv) (.nonZero w s) = true) :
    0 < sv.bits.toNat := by
  let ⟨_, hNe⟩ := checkValV2_nonZero_iff.mp h
  cases hN : sv.bits.toNat with
  | zero => exact False.elim (hNe hN)
  | succ k => exact Nat.zero_lt_succ k

/-- Any valid unsigned `NonZero<uN>` scalar has `0 < uintVal sv`. -/
theorem checkValV2_nonZero_uintVal_pos {sv : ScalarVal} {w : IntWidth}
    (h : checkValV2 (.scalar sv) (.nonZero w false) = true) :
    0 < uintVal sv := by
  let ⟨hInt, _⟩ := checkValV2_nonZero_iff.mp h
  let ⟨_, _, hWf⟩ := checkVal_uint_elim hInt
  unfold ScalarVal.wf at hWf
  unfold uintVal
  rw [eq_of_beq hWf]
  exact checkValV2_nonZero_bits_pos h

/-- `mkUint w n` is a valid `NonZero<uN>` scalar whenever `0 < n < uintMod w`.
-/
theorem checkValV2_mkUint_nonZero {w : IntWidth} {n : Nat}
    (hPos : 0 < n) (hLt : n < uintMod w) :
    checkValV2 (.scalar (mkUint w n)) (.nonZero w false) = true := by
  apply checkValV2_nonZero_iff.mpr
  refine ⟨checkValV2_mkUint w n, ?_⟩
  intro hZ
  have hToNat : (mkUint w n).bits.toNat = n := by
    unfold mkUint
    dsimp only
    rw [truncateBits_ofNat_toNat w n, nat_mod_eq_of_lt hLt]
  rw [hToNat] at hZ
  rw [hZ] at hPos
  nomatch hPos

/-- `mkSint w n` is a valid `NonZero<iN>` scalar whenever `0 < n < uintMod w`.
-/
theorem checkValV2_mkSint_nonZero {w : IntWidth} {n : Nat}
    (hPos : 0 < n) (hLt : n < uintMod w) :
    checkValV2 (.scalar (mkSint w n)) (.nonZero w true) = true := by
  apply checkValV2_nonZero_iff.mpr
  refine ⟨checkValV2_mkSint w n, ?_⟩
  intro hZ
  have hToNat : (mkSint w n).bits.toNat = n := by
    unfold mkSint
    dsimp only
    rw [truncateBits_ofNat_toNat w n, nat_mod_eq_of_lt hLt]
  rw [hToNat] at hZ
  rw [hZ] at hPos
  nomatch hPos

/-- The all-zero scalar fails `checkValV2` at `.nonZero w s`. -/
theorem checkValV2_nonZero_zero_false (w : IntWidth) (s : Bool) :
    checkValV2 (.scalar ⟨w, s, BitVec.ofNat 128 0⟩) (.nonZero w s) = false := by
  change (checkVal (.scalar ⟨w, s, BitVec.ofNat 128 0⟩) (.int w s) &&
    !Nat.beq (BitVec.ofNat 128 0).toNat 0) = false
  have hZ : (BitVec.ofNat 128 0).toNat = 0 :=
    bv_toNat_ofNat_of_lt (nat_two_pow_pos 128)
  rw [hZ]
  exact bool_and_false_right _

/-- `nonZeroUintMinScalar w` satisfies `checkValV2` at `.nonZero w false`. -/
theorem checkValV2_nonZeroUintMin (w : IntWidth) :
    checkValV2 (.scalar (nonZeroUintMinScalar w)) (.nonZero w false) = true :=
  checkValV2_mkUint_nonZero Nat.zero_lt_one (one_lt_uintMod w)

/-- `nonZeroUintMaxScalar w` satisfies `checkValV2` at `.nonZero w false`. -/
theorem checkValV2_nonZeroUintMax (w : IntWidth) :
    checkValV2 (.scalar (nonZeroUintMaxScalar w)) (.nonZero w false) = true :=
  checkValV2_mkUint_nonZero (uintMax_pos w) (uintMax_lt_uintMod w)

/-- `nonZeroSintMinScalar w` satisfies `checkValV2` at `.nonZero w true`. -/
theorem checkValV2_nonZeroSintMin (w : IntWidth) :
    checkValV2 (.scalar (nonZeroSintMinScalar w)) (.nonZero w true) = true :=
  checkValV2_mkSint_nonZero (intWidthHalfModulus_pos w)
    (intWidthHalfModulus_lt_modulus w)

/-- `nonZeroSintMaxScalar w` satisfies `checkValV2` at `.nonZero w true`. -/
theorem checkValV2_nonZeroSintMax (w : IntWidth) :
    checkValV2 (.scalar (nonZeroSintMaxScalar w)) (.nonZero w true) = true :=
  checkValV2_mkSint_nonZero (by cases w <;> decide)
    (Nat.lt_trans (Nat.sub_lt (intWidthHalfModulus_pos w) Nat.zero_lt_one)
      (intWidthHalfModulus_lt_modulus w))

/-- Canonical niche-optimized `AdtEnumLayout` for `Option<NonZero<T>>` at width
`w`: variant `0` (`None`) uses niche value `0`, variant `1` (`Some(NonZero)`)
is untagged at offset `0`, giving zero-overhead size `w.byteSize` and natural
alignment `uintAlignLog2 w`. -/
@[expose] noncomputable def optionNonZeroLayout (w : IntWidth) (s : Bool) :
    AdtEnumLayout :=
  { id := 7201
    size := w.byteSize
    alignLog2 := uintAlignLog2 w
    discrWidth := .isize
    discrSigned := true
    discriminants := [0, 1]
    tagOffset := 0
    tagWidth := w
    tagSigned := s
    tagValidStart := 0
    tagValidEnd := uintMax w
    encoding := .niche 1 0 0 0 }

/-- Variant structs `[None, Some(NonZero<T>)]` for `optionNonZeroTy w s`. -/
@[expose] noncomputable def optionNonZeroVariants (w : IntWidth) (s : Bool) :
    List MirTy :=
  let sz := w.byteSize
  let al := uintAlignLog2 w
  [MirTy.struct_
      { id := 7202, size := sz, alignLog2 := al, fieldOffsets := [] } [],
   MirTy.struct_
      { id := 7203, size := sz, alignLog2 := al, fieldOffsets := [0] }
      [.nonZero w s]]

/-- Canonical Profile v2 `MirTy` for `Option<NonZero<T>>` satisfying
`adtOptionShapeV2 (.nonZero w s)` with zero-overhead niche layout. -/
@[expose] noncomputable def optionNonZeroTy (w : IntWidth) (s : Bool) :
    MirTy :=
  .adtEnum (optionNonZeroLayout w s) (optionNonZeroVariants w s)

/-- Profile v2 value encoding of `NonZero::new(sv)` into `Option<NonZero<T>>`:
`None` (`adtVal 0 (.tuple [])`) when `sv.bits.toNat = 0`, and
`Some(sv)` (`adtVal 1 (.tuple [.scalar sv])`) otherwise. -/
@[expose] def optionNonZeroVal (sv : ScalarVal) : Val :=
  if Nat.beq sv.bits.toNat 0 then
    .adtVal 0 (.tuple [])
  else
    .adtVal 1 (.tuple [.scalar sv])

/-- `optionNonZeroVariants w s` satisfies `adtOptionShapeV2 (.nonZero w s)`. -/
theorem optionNonZeroTy_shape (w : IntWidth) (s : Bool) :
    adtOptionShapeV2 (.nonZero w s) (optionNonZeroVariants w s) = true := by
  cases w <;> cases s <;> rfl

/-- `optionNonZeroTy w s` has the exact zero-overhead niche layout `intLayout w`
(same size and alignment as `.int w s`). -/
theorem optionNonZeroTy_layout (w : IntWidth) (s : Bool) :
    layoutOfTyV2 (optionNonZeroTy w s) = some (intLayout w) := by
  cases w <;> cases s <;> rfl

/-- Zero-overhead niche guarantee: `Option<NonZero<T>>` has the same Profile v2
layout as `T`. -/
theorem optionNonZeroTy_layout_eq_int (w : IntWidth) (s : Bool) :
    layoutOfTyV2 (optionNonZeroTy w s) = layoutOfTyV2 (.int w s) := by
  cases w <;> cases s <;> rfl

/-- `optionNonZeroTy w s` is an admitted Profile v2 local type for all widths
and signedness modes. -/
theorem optionNonZeroTy_isSupported (w : IntWidth) (s : Bool) :
    isSupportedV2LocalTy (optionNonZeroTy w s) = true := by
  cases w <;> cases s <;> rfl

/-- `None` satisfies `checkValV2` at `optionNonZeroTy w s`. -/
theorem checkValV2_optionNonZero_none (w : IntWidth) (s : Bool) :
    checkValV2 (.adtVal 0 (.tuple [])) (optionNonZeroTy w s) = true := rfl

/-- `Some(sv)` satisfies `checkValV2` at `optionNonZeroTy w s` whenever `sv` is
a valid `.nonZero w s` scalar. -/
theorem checkValV2_optionNonZero_some {w : IntWidth} {s : Bool}
    {sv : ScalarVal}
    (hValid : checkValV2 (.scalar sv) (.nonZero w s) = true) :
    checkValV2 (.adtVal 1 (.tuple [.scalar sv])) (optionNonZeroTy w s) =
      true := by
  change checkValV2 (.scalar sv) (.nonZero w s) && true = true
  rw [hValid]
  rfl

/-- `optionNonZeroVal sv` satisfies `checkValV2` at `optionNonZeroTy w s` for
every well-formed scalar `sv : .int w s`. -/
theorem checkValV2_optionNonZeroVal {w : IntWidth} {s : Bool} {sv : ScalarVal}
    (hChk : checkVal (.scalar sv) (.int w s) = true) :
    checkValV2 (optionNonZeroVal sv) (optionNonZeroTy w s) = true := by
  unfold optionNonZeroVal
  cases hZ : Nat.beq sv.bits.toNat 0 with
  | true => exact checkValV2_optionNonZero_none w s
  | false =>
    apply checkValV2_optionNonZero_some
    change (checkVal (.scalar sv) (.int w s) && !Nat.beq sv.bits.toNat 0) = true
    rw [hChk, hZ]
    rfl

/-! ## `CoreContracts` Equivalence, Round-Trip & UB Soundness Theorems -/

/-- `evalConstLitV2` faults `.undefined` on the zero bit pattern for any
`.nonZero w s`. -/
theorem evalConstLitV2_nonZero_zero_ub (w : IntWidth) (s : Bool) :
    evalConstLitV2 (.nonZero w s) (.scalar (BitVec.ofNat 128 0)) =
      .error .undefined := by
  unfold evalConstLitV2
  dsimp only
  have hTr : truncateBits w (BitVec.ofNat 128 0) = BitVec.ofNat 128 0 :=
    stdlib_truncateBits_ofNat_of_lt (uintMod_pos w)
  have hNe : (truncateBits w (BitVec.ofNat 128 0) != BitVec.ofNat 128 0) =
      false := by
    rw [hTr]; exact bne_self_eq_false _
  have hZ : (BitVec.ofNat 128 0).toNat = 0 :=
    bv_toNat_ofNat_of_lt (nat_two_pow_pos 128)
  rw [hNe, hZ]
  rfl

/-- `evalConstLitV2` succeeds on any in-range nonzero literal
`0 < n < uintMod w`. -/
theorem evalConstLitV2_nonZero_ok {w : IntWidth} {s : Bool} {n : Nat}
    (hPos : 0 < n) (hLt : n < uintMod w) :
    evalConstLitV2 (.nonZero w s) (.scalar (BitVec.ofNat 128 n)) =
      .ok (.scalar ⟨w, s, BitVec.ofNat 128 n⟩) := by
  have hTr : truncateBits w (BitVec.ofNat 128 n) = BitVec.ofNat 128 n :=
    stdlib_truncateBits_ofNat_of_lt hLt
  have h128 : n < Nat.pow 2 128 := Nat.lt_of_lt_of_le hLt (uintMod_le_pow128 w)
  have hToNat : (BitVec.ofNat 128 n).toNat = n := bv_toNat_ofNat_of_lt h128
  have hNz : Nat.beq n 0 = false := by
    cases hB : Nat.beq n 0 with
    | false => rfl
    | true =>
      have hEq : n = 0 := (nat_beq_iff n 0).mp hB
      rw [hEq] at hPos
      nomatch hPos
  unfold evalConstLitV2
  dsimp only
  rw [hTr, bne_self_eq_false, hToNat, hNz]
  rfl

/-- Bridge for `CoreCallOp.nonZeroNew w s`: on any well-formed scalar `sv` and
valid `Option<NonZero>` enum target `(l, vs)`, returns `optionNonZeroVal sv`
with unchanged memory `m`. -/
theorem coreCall_nonZeroNew_eq_spec {m : MemoryState} {w : IntWidth} {s : Bool}
    {l : AdtEnumLayout} {vs : List MirTy} {sv : ScalarVal}
    (hShape : adtOptionShapeV2 (.nonZero w s) vs = true)
    (hLay : (layoutOfTyV2 (.adtEnum l vs)).isNone = false)
    (hChk : checkVal (.scalar sv) (.int w s) = true) :
    execCoreContractOpInfallible m (.nonZeroNew w s)
      [(.int w s, .scalar sv)] (.adtEnum l vs) =
      .ok (optionNonZeroVal sv, m) := by
  unfold execCoreContractOpInfallible optionNonZeroVal
  dsimp only
  rw [stdlib_intWidth_beq_refl w, bool_beq_refl_nz s]
  rw [hShape, hLay, hChk]
  cases Nat.beq sv.bits.toNat 0 <;> rfl

/-- `CoreCallOp.nonZeroNew` returns `None` (`adtVal 0 (.tuple [])`) on `0`. -/
theorem coreCall_nonZeroNew_zero {m : MemoryState} {w : IntWidth} {s : Bool}
    {l : AdtEnumLayout} {vs : List MirTy} {sv : ScalarVal}
    (hShape : adtOptionShapeV2 (.nonZero w s) vs = true)
    (hLay : (layoutOfTyV2 (.adtEnum l vs)).isNone = false)
    (hChk : checkVal (.scalar sv) (.int w s) = true)
    (hZero : sv.bits.toNat = 0) :
    execCoreContractOpInfallible m (.nonZeroNew w s)
      [(.int w s, .scalar sv)] (.adtEnum l vs) =
      .ok (.adtVal 0 (.tuple []), m) := by
  rw [coreCall_nonZeroNew_eq_spec hShape hLay hChk]
  unfold optionNonZeroVal
  rw [hZero]
  rfl

/-- `CoreCallOp.nonZeroNew` returns `Some(sv)`
(`adtVal 1 (.tuple [.scalar sv])`) on any nonzero well-formed scalar `sv`. -/
theorem coreCall_nonZeroNew_nonzero {m : MemoryState} {w : IntWidth} {s : Bool}
    {l : AdtEnumLayout} {vs : List MirTy} {sv : ScalarVal}
    (hShape : adtOptionShapeV2 (.nonZero w s) vs = true)
    (hLay : (layoutOfTyV2 (.adtEnum l vs)).isNone = false)
    (hChk : checkVal (.scalar sv) (.int w s) = true)
    (hNe : sv.bits.toNat ≠ 0) :
    execCoreContractOpInfallible m (.nonZeroNew w s)
      [(.int w s, .scalar sv)] (.adtEnum l vs) =
      .ok (.adtVal 1 (.tuple [.scalar sv]), m) := by
  rw [coreCall_nonZeroNew_eq_spec hShape hLay hChk]
  unfold optionNonZeroVal
  have hB : Nat.beq sv.bits.toNat 0 = false := by
    cases hb : Nat.beq sv.bits.toNat 0 with
    | false => rfl
    | true => exact False.elim (hNe ((nat_beq_iff _ _).mp hb))
  rw [hB]
  rfl

/-- Negative soundness / UB witness for `CoreCallOp.nonZeroNew`: an out-of-range
or ill-formed scalar (`checkVal = false`) faults `.undefined`. -/
theorem coreCall_nonZeroNew_ub_of_invalid_scalar {m : MemoryState}
    {w : IntWidth} {s : Bool} {l : AdtEnumLayout} {vs : List MirTy}
    {sv : ScalarVal}
    (hShape : adtOptionShapeV2 (.nonZero w s) vs = true)
    (hLay : (layoutOfTyV2 (.adtEnum l vs)).isNone = false)
    (hBad : checkVal (.scalar sv) (.int w s) = false) :
    execCoreContractOpInfallible m (.nonZeroNew w s)
      [(.int w s, .scalar sv)] (.adtEnum l vs) = .error .undefined := by
  unfold execCoreContractOpInfallible
  dsimp only
  rw [stdlib_intWidth_beq_refl w, bool_beq_refl_nz s]
  rw [hShape, hLay, hBad]
  rfl

/-- Fail-closed shape witness for `CoreCallOp.nonZeroNew`: a non-`Option` enum
target fails closed with `.error .unsupported`. -/
theorem coreCall_nonZeroNew_unsupported_of_bad_shape {m : MemoryState}
    {w : IntWidth} {s : Bool} {l : AdtEnumLayout} {vs : List MirTy}
    {sv : ScalarVal}
    (hBadShape : adtOptionShapeV2 (.nonZero w s) vs = false) :
    execCoreContractOpInfallible m (.nonZeroNew w s)
      [(.int w s, .scalar sv)] (.adtEnum l vs) = .error .unsupported := by
  unfold execCoreContractOpInfallible
  dsimp only
  rw [stdlib_intWidth_beq_refl w, bool_beq_refl_nz s]
  rw [hBadShape]
  rfl

/-- `CoreCallOp.nonZeroNewUnchecked` succeeds on any well-formed nonzero scalar
`sv` and preserves memory `m`. -/
theorem coreCall_nonZeroNewUnchecked_ok {m : MemoryState} {w : IntWidth}
    {s : Bool} {sv : ScalarVal}
    (hChk : checkVal (.scalar sv) (.int w s) = true)
    (hNe : sv.bits.toNat ≠ 0) :
    execCoreContractOpInfallible m (.nonZeroNewUnchecked w s)
      [(.int w s, .scalar sv)] (.nonZero w s) = .ok (.scalar sv, m) := by
  have hB : Nat.beq sv.bits.toNat 0 = false := by
    cases hb : Nat.beq sv.bits.toNat 0 with
    | false => rfl
    | true => exact False.elim (hNe ((nat_beq_iff _ _).mp hb))
  unfold execCoreContractOpInfallible
  dsimp only
  rw [stdlib_intWidth_beq_refl w, bool_beq_refl_nz s,
    mirTy_beq_refl (.nonZero w s), hChk, hB]
  rfl

/-- `CoreCallOp.nonZeroNewUnchecked` faults `.undefined` whenever
`sv.bits.toNat = 0`. -/
theorem coreCall_nonZeroNewUnchecked_zero_ub {m : MemoryState} {w : IntWidth}
    {s : Bool} {sv : ScalarVal}
    (hZero : sv.bits.toNat = 0) :
    execCoreContractOpInfallible m (.nonZeroNewUnchecked w s)
      [(.int w s, .scalar sv)] (.nonZero w s) = .error .undefined := by
  unfold execCoreContractOpInfallible
  dsimp only
  rw [stdlib_intWidth_beq_refl w, bool_beq_refl_nz s,
    mirTy_beq_refl (.nonZero w s), hZero]
  cases checkVal (.scalar sv) (.int w s) <;> rfl

/-- `CoreCallOp.nonZeroNewUnchecked` faults `.undefined` on an invalid scalar
(`checkVal = false`). -/
theorem coreCall_nonZeroNewUnchecked_invalid_ub {m : MemoryState}
    {w : IntWidth} {s : Bool} {sv : ScalarVal}
    (hBad : checkVal (.scalar sv) (.int w s) = false) :
    execCoreContractOpInfallible m (.nonZeroNewUnchecked w s)
      [(.int w s, .scalar sv)] (.nonZero w s) = .error .undefined := by
  unfold execCoreContractOpInfallible
  dsimp only
  rw [stdlib_intWidth_beq_refl w, bool_beq_refl_nz s,
    mirTy_beq_refl (.nonZero w s), hBad]
  rfl

/-- Exact biconditional characterization of `CoreCallOp.nonZeroNewUnchecked`:
succeeds iff `sv` satisfies `checkValV2 (.scalar sv) (.nonZero w s) = true`. -/
theorem coreCall_nonZeroNewUnchecked_ok_iff {m : MemoryState} {w : IntWidth}
    {s : Bool} {sv : ScalarVal} :
    execCoreContractOpInfallible m (.nonZeroNewUnchecked w s)
      [(.int w s, .scalar sv)] (.nonZero w s) = .ok (.scalar sv, m) ↔
      checkValV2 (.scalar sv) (.nonZero w s) = true := by
  constructor
  · intro hOk
    unfold execCoreContractOpInfallible at hOk
    dsimp only at hOk
    rw [stdlib_intWidth_beq_refl w, bool_beq_refl_nz s,
      mirTy_beq_refl (.nonZero w s)] at hOk
    cases hC : checkVal (.scalar sv) (.int w s) with
    | false =>
      rw [hC] at hOk
      cases hOk
    | true =>
      cases hZ : Nat.beq sv.bits.toNat 0 with
      | true =>
        rw [hC, hZ] at hOk
        cases hOk
      | false =>
        change (checkVal (.scalar sv) (.int w s) &&
          !Nat.beq sv.bits.toNat 0) = true
        rw [hC, hZ]
        rfl
  · intro hValid
    let ⟨hChk, hNe⟩ := checkValV2_nonZero_iff.mp hValid
    exact coreCall_nonZeroNewUnchecked_ok hChk hNe

/-- `CoreCallOp.nonZeroGet` returns `.scalar sv` with unchanged memory `m` on
every valid `NonZero` scalar `sv`. -/
theorem coreCall_nonZeroGet_ok {m : MemoryState} {w : IntWidth} {s : Bool}
    {sv : ScalarVal}
    (hValid : checkValV2 (.scalar sv) (.nonZero w s) = true) :
    execCoreContractOpInfallible m (.nonZeroGet w s)
      [(.nonZero w s, .scalar sv)] (.int w s) = .ok (.scalar sv, m) := by
  unfold execCoreContractOpInfallible
  dsimp only
  rw [stdlib_intWidth_beq_refl w, bool_beq_refl_nz s, mirTy_int_beq_refl w s,
    hValid]
  rfl

/-- `CoreCallOp.nonZeroGet` faults `.undefined` whenever
`checkValV2 (.scalar sv) (.nonZero w s) = false` (including `0`). -/
theorem coreCall_nonZeroGet_invalid_ub {m : MemoryState} {w : IntWidth}
    {s : Bool} {sv : ScalarVal}
    (hBad : checkValV2 (.scalar sv) (.nonZero w s) = false) :
    execCoreContractOpInfallible m (.nonZeroGet w s)
      [(.nonZero w s, .scalar sv)] (.int w s) = .error .undefined := by
  unfold execCoreContractOpInfallible
  dsimp only
  rw [stdlib_intWidth_beq_refl w, bool_beq_refl_nz s, mirTy_int_beq_refl w s,
    hBad]
  rfl

/-- `CoreContracts` round-trip law: `get(new_unchecked(sv)) = sv` on any
well-formed nonzero scalar `sv`. -/
theorem coreCall_nonZeroGet_newUnchecked_roundtrip {m : MemoryState}
    {w : IntWidth} {s : Bool} {sv : ScalarVal}
    (hChk : checkVal (.scalar sv) (.int w s) = true)
    (hNe : sv.bits.toNat ≠ 0) :
    (match execCoreContractOpInfallible m (.nonZeroNewUnchecked w s)
        [(.int w s, .scalar sv)] (.nonZero w s) with
      | .ok (v, m1) =>
        execCoreContractOpInfallible m1 (.nonZeroGet w s)
          [(.nonZero w s, v)] (.int w s)
      | .error k => .error k) = .ok (.scalar sv, m) := by
  rw [coreCall_nonZeroNewUnchecked_ok hChk hNe]
  exact coreCall_nonZeroGet_ok (checkValV2_nonZero_iff.mpr ⟨hChk, hNe⟩)

/-- `CoreCallOp.optionUnwrap (.nonZero w s)` on `Some(sv)` returns
`.ok (.scalar sv) m` when `sv` is a valid `NonZero` scalar. -/
theorem coreCall_optionUnwrap_nonZero_some {m : MemoryState} {w : IntWidth}
    {s : Bool} {l : AdtEnumLayout} {vs : List MirTy} {sv : ScalarVal}
    (hShape : adtOptionShapeV2 (.nonZero w s) vs = true)
    (hValid : checkValV2 (.scalar sv) (.nonZero w s) = true) :
    execCoreContractOpOutcome m (.optionUnwrap (.nonZero w s))
      [(.adtEnum l vs, .adtVal 1 (.tuple [.scalar sv]))] (.nonZero w s) =
      .ok (.scalar sv) m := by
  unfold execCoreContractOpOutcome
  dsimp only
  rw [hShape, mirTy_beq_refl (.nonZero w s)]
  change (if (!checkValV2 (.scalar sv) (.nonZero w s)) = true then
      CoreCallOutcome.fault .undefined else CoreCallOutcome.ok (.scalar sv) m) =
      CoreCallOutcome.ok (.scalar sv) m
  rw [hValid]
  rfl

/-- `CoreCallOp.optionUnwrap (.nonZero w s)` on `None` panics (`.panicked`). -/
theorem coreCall_optionUnwrap_nonZero_none_panics {m : MemoryState}
    {w : IntWidth} {s : Bool} {l : AdtEnumLayout} {vs : List MirTy}
    (hShape : adtOptionShapeV2 (.nonZero w s) vs = true) :
    execCoreContractOpOutcome m (.optionUnwrap (.nonZero w s))
      [(.adtEnum l vs, .adtVal 0 (.tuple []))] (.nonZero w s) = .panicked := by
  unfold execCoreContractOpOutcome
  dsimp only
  rw [hShape, mirTy_beq_refl (.nonZero w s)]
  rfl

/-- `CoreCallOp.optionUnwrap (.nonZero w s)` faults `.undefined` when a `Some`
payload fails `NonZero` validity (e.g. a corrupted zero scalar). -/
theorem coreCall_optionUnwrap_nonZero_invalid_ub {m : MemoryState}
    {w : IntWidth} {s : Bool} {l : AdtEnumLayout} {vs : List MirTy}
    {sv : ScalarVal}
    (hShape : adtOptionShapeV2 (.nonZero w s) vs = true)
    (hBad : checkValV2 (.scalar sv) (.nonZero w s) = false) :
    execCoreContractOpOutcome m (.optionUnwrap (.nonZero w s))
      [(.adtEnum l vs, .adtVal 1 (.tuple [.scalar sv]))] (.nonZero w s) =
      .fault .undefined := by
  unfold execCoreContractOpOutcome
  dsimp only
  rw [hShape, mirTy_beq_refl (.nonZero w s)]
  change (if (!checkValV2 (.scalar sv) (.nonZero w s)) = true then
      CoreCallOutcome.fault .undefined else CoreCallOutcome.ok (.scalar sv) m) =
      CoreCallOutcome.fault .undefined
  rw [hBad]
  rfl

/-- Full `CoreContracts` round-trip: `get(unwrap(new(sv))) = sv` on any
well-formed nonzero scalar `sv`. -/
theorem coreCall_nonZero_new_unwrap_get_roundtrip {m : MemoryState}
    {w : IntWidth} {s : Bool} {l : AdtEnumLayout} {vs : List MirTy}
    {sv : ScalarVal}
    (hShape : adtOptionShapeV2 (.nonZero w s) vs = true)
    (hLay : (layoutOfTyV2 (.adtEnum l vs)).isNone = false)
    (hChk : checkVal (.scalar sv) (.int w s) = true)
    (hNe : sv.bits.toNat ≠ 0) :
    (match execCoreContractOpInfallible m (.nonZeroNew w s)
        [(.int w s, .scalar sv)] (.adtEnum l vs) with
      | .error k => Except.error k
      | .ok (optV, m1) =>
        match execCoreContractOpOutcome m1 (.optionUnwrap (.nonZero w s))
            [(.adtEnum l vs, optV)] (.nonZero w s) with
        | .ok nzV m2 =>
          execCoreContractOpInfallible m2 (.nonZeroGet w s)
            [(.nonZero w s, nzV)] (.int w s)
        | .fault k => Except.error k
        | .panicked => Except.error .unsupported) = Except.ok (.scalar sv, m) := by
  rw [coreCall_nonZeroNew_nonzero hShape hLay hChk hNe]
  dsimp only
  have hValid : checkValV2 (.scalar sv) (.nonZero w s) = true :=
    checkValV2_nonZero_iff.mpr ⟨hChk, hNe⟩
  rw [coreCall_optionUnwrap_nonZero_some hShape hValid]
  dsimp only
  exact coreCall_nonZeroGet_ok hValid

/-- Bridge for `CoreCallOp.numIsPowerOfTwo w`: matches
`specNonZeroIsPowerOfTwo w (uintVal sv)` with unchanged memory `m`. -/
theorem coreCall_numIsPowerOfTwo_eq_spec {m : MemoryState} {w : IntWidth}
    {sv : ScalarVal}
    (hChk : checkVal (.scalar sv) (.int w false) = true) :
    execCoreContractOpInfallible m (.numIsPowerOfTwo w)
      [(.int w false, .scalar sv)] .bool =
      .ok (.bool (specNonZeroIsPowerOfTwo w (uintVal sv)), m) := by
  let ⟨hW, hS, _⟩ := checkVal_uint_elim hChk
  cases sv with
  | mk sw ss sb =>
    dsimp only at hW hS
    have hS' : ss = false := hS
    cases hW
    cases hS'
    have hLt : uintVal ⟨w, false, sb⟩ < uintMod w :=
      uintVal_lt_uintMod ⟨w, false, sb⟩
    unfold execCoreContractOpInfallible specNonZeroIsPowerOfTwo
    dsimp only
    rw [stdlib_intWidth_beq_refl w, nat_mod_eq_of_lt hLt]
    rfl

/-! ## Profile v2 MIR Bodies for `core::num::NonZero` -/

/-- Profile v2 `Body` modeling `core::num::NonZero::<uN/iN>::new` via
`CoreCallOp.nonZeroNew`.
Locals: `_0 : Option<NonZero<T>>`, `_1 : T`. -/
@[expose] noncomputable def nonZeroNewCallBody (w : IntWidth) (s : Bool) :
    Body :=
  { identity := "anneal::stdlib_model::nonzero::new"
    argumentCount := 1
    isUnsafe := false
    isExternal := false
    abi := .rust
    locals := [optionNonZeroTy w s, .int w s]
    basicBlocks := [
      { statements := []
        terminator := .coreCall (.nonZeroNew w s) [.copy ⟨1, []⟩]
          ⟨0, []⟩ (some 1) .continue_ },
      { statements := []
        terminator := .return_ }
    ] }

/-- Profile v2 `Body` modeling `core::num::NonZero::<uN/iN>::new_unchecked` via
`CoreCallOp.nonZeroNewUnchecked`.
Locals: `_0 : NonZero<T>`, `_1 : T`. -/
@[expose] noncomputable def nonZeroNewUncheckedCallBody (w : IntWidth)
    (s : Bool) : Body :=
  { identity := "anneal::stdlib_model::nonzero::new_unchecked"
    argumentCount := 1
    isUnsafe := true
    isExternal := false
    abi := .rust
    locals := [.nonZero w s, .int w s]
    basicBlocks := [
      { statements := []
        terminator := .coreCall (.nonZeroNewUnchecked w s) [.copy ⟨1, []⟩]
          ⟨0, []⟩ (some 1) .continue_ },
      { statements := []
        terminator := .return_ }
    ] }

/-- Profile v2 `Body` modeling `core::num::NonZero::<uN/iN>::get` via
`CoreCallOp.nonZeroGet`.
Locals: `_0 : T`, `_1 : NonZero<T>`. -/
@[expose] noncomputable def nonZeroGetCallBody (w : IntWidth) (s : Bool) :
    Body :=
  { identity := "anneal::stdlib_model::nonzero::get"
    argumentCount := 1
    isUnsafe := false
    isExternal := false
    abi := .rust
    locals := [.int w s, .nonZero w s]
    basicBlocks := [
      { statements := []
        terminator := .coreCall (.nonZeroGet w s) [.copy ⟨1, []⟩]
          ⟨0, []⟩ (some 1) .continue_ },
      { statements := []
        terminator := .return_ }
    ] }

/-- Profile v2 `Body` modeling the operational round-trip
`NonZero::get(NonZero::new_unchecked(x))`.
Locals: `_0 : T`, `_1 : T`, `_2 : NonZero<T>`. -/
@[expose] noncomputable def nonZeroRoundtripCallBody (w : IntWidth)
    (s : Bool) : Body :=
  { identity := "anneal::stdlib_model::nonzero::new_unchecked_get_roundtrip"
    argumentCount := 1
    isUnsafe := true
    isExternal := false
    abi := .rust
    locals := [.int w s, .int w s, .nonZero w s]
    basicBlocks := [
      { statements := []
        terminator := .coreCall (.nonZeroNewUnchecked w s) [.copy ⟨1, []⟩]
          ⟨2, []⟩ (some 1) .continue_ },
      { statements := []
        terminator := .coreCall (.nonZeroGet w s) [.copy ⟨2, []⟩]
          ⟨0, []⟩ (some 2) .continue_ },
      { statements := []
        terminator := .return_ }
    ] }

/-- Profile v2 `Body` modeling `Option<NonZero<uN/iN>>::unwrap` via
`CoreCallOp.optionUnwrap (.nonZero w s)`.
Locals: `_0 : NonZero<T>`, `_1 : Option<NonZero<T>>`. -/
@[expose] noncomputable def optionNonZeroUnwrapCallBody (w : IntWidth)
    (s : Bool) : Body :=
  { identity := "anneal::stdlib_model::nonzero::option_unwrap"
    argumentCount := 1
    isUnsafe := false
    isExternal := false
    abi := .rust
    locals := [.nonZero w s, optionNonZeroTy w s]
    basicBlocks := [
      { statements := []
        terminator := .coreCall (.optionUnwrap (.nonZero w s)) [.copy ⟨1, []⟩]
          ⟨0, []⟩ (some 1) .continue_ },
      { statements := []
        terminator := .return_ }
    ] }

/-- Zero-`CoreCallOp` Profile v2 `Body` evaluating `NonZero::<uN>::MIN` (`1`)
via `evalConstLitV2`. Locals: `_0 : NonZero<uN>`. -/
@[expose] noncomputable def nonZeroUintMinBody (w : IntWidth) : Body :=
  { identity := "anneal::stdlib_model::nonzero::uint_min"
    argumentCount := 0
    isUnsafe := false
    isExternal := false
    abi := .rust
    locals := [.nonZero w false]
    basicBlocks := [
      { statements := [
          .assign ⟨0, []⟩
            (.use (.constant ⟨.nonZero w false,
              .scalar (BitVec.ofNat 128 specNonZeroUintMin)⟩))
        ]
        terminator := .return_ }
    ] }

/-- Zero-`CoreCallOp` Profile v2 `Body` evaluating `NonZero::<uN>::MAX`
(`2^w - 1`) via `evalConstLitV2`. Locals: `_0 : NonZero<uN>`. -/
@[expose] noncomputable def nonZeroUintMaxBody (w : IntWidth) : Body :=
  { identity := "anneal::stdlib_model::nonzero::uint_max"
    argumentCount := 0
    isUnsafe := false
    isExternal := false
    abi := .rust
    locals := [.nonZero w false]
    basicBlocks := [
      { statements := [
          .assign ⟨0, []⟩
            (.use (.constant ⟨.nonZero w false,
              .scalar (BitVec.ofNat 128 (specNonZeroUintMax w))⟩))
        ]
        terminator := .return_ }
    ] }

/-- Profile v2 `Body` modeling `NonZero::<uN>::is_power_of_two(self)` as
`self.get().is_power_of_two()`.
Locals: `_0 : bool`, `_1 : NonZero<uN>`, `_2 : uN`. -/
@[expose] noncomputable def nonZeroIsPowerOfTwoCallBody (w : IntWidth) :
    Body :=
  { identity := "anneal::stdlib_model::nonzero::is_power_of_two"
    argumentCount := 1
    isUnsafe := false
    isExternal := false
    abi := .rust
    locals := [.bool, .nonZero w false, .int w false]
    basicBlocks := [
      { statements := []
        terminator := .coreCall (.nonZeroGet w false) [.copy ⟨1, []⟩]
          ⟨2, []⟩ (some 1) .continue_ },
      { statements := []
        terminator := .coreCall (.numIsPowerOfTwo w) [.copy ⟨2, []⟩]
          ⟨0, []⟩ (some 2) .continue_ },
      { statements := []
        terminator := .return_ }
    ] }

/-- `zerocopy`-style alignment/size divisor safety witness `Body`:
given `(total_bytes : usize, align_or_size : NonZero<usize>)`, extracts
`d = align_or_size.get()` and computes `(total_bytes / d, total_bytes % d)`
without UB or division-by-zero panic.
Locals: `_0 : (usize, usize)`, `_1 : usize`, `_2 : NonZero<usize>`,
`_3 : usize`, `_4 : usize`, `_5 : usize`. -/
@[expose] noncomputable def divRemByNonZeroUsizeBody : Body :=
  { identity := "anneal::stdlib_model::nonzero::div_rem_by_nonzero_usize"
    argumentCount := 2
    isUnsafe := false
    isExternal := false
    abi := .rust
    locals := [
      .tuple [.int .isize false, .int .isize false],
      .int .isize false,
      .nonZero .isize false,
      .int .isize false,
      .int .isize false,
      .int .isize false
    ]
    basicBlocks := [
      -- bb0: _3 = NonZero::<usize>::get(_2); goto bb1
      { statements := []
        terminator := .coreCall (.nonZeroGet .isize false) [.copy ⟨2, []⟩]
          ⟨3, []⟩ (some 1) .continue_ },
      -- bb1: _4 = _1 / _3; _5 = _1 % _3; _0 = (_4, _5); return
      { statements := [
          .assign ⟨4, []⟩ (.binaryOp .div (.copy ⟨1, []⟩) (.copy ⟨3, []⟩)),
          .assign ⟨5, []⟩ (.binaryOp .rem (.copy ⟨1, []⟩) (.copy ⟨3, []⟩)),
          .assign ⟨0, []⟩ (.aggregateTuple [.copy ⟨4, []⟩, .copy ⟨5, []⟩])
        ]
        terminator := .return_ }
    ] }

/-- `zerocopy`-style runtime-checked divisor witness `Body`:
models `NonZero::<usize>::new(d).map(|nz| total_bytes / nz.get())`, branching
on the niche `Option<NonZero<usize>>` discriminant to guarantee division safety
on the `Some` path and return `None` cleanly when `d == 0`.
Locals: `_0 : Option<usize>`, `_1 : usize` (`total_bytes`),
`_2 : usize` (`raw_divisor`), `_3 : Option<NonZero<usize>>`,
`_4 : isize` (discriminant), `_5 : NonZero<usize>`, `_6 : usize` (`nz.get()`),
`_7 : usize` (`total_bytes / _6`). -/
@[expose] noncomputable def checkedDivUsizeViaNonZeroBody : Body :=
  { identity := "anneal::stdlib_model::nonzero::checked_div_usize_via_nonzero"
    argumentCount := 2
    isUnsafe := false
    isExternal := false
    abi := .rust
    locals := [
      .option (.int .isize false),
      .int .isize false,
      .int .isize false,
      optionNonZeroTy .isize false,
      .int .isize true,
      .nonZero .isize false,
      .int .isize false,
      .int .isize false
    ]
    basicBlocks := [
      -- bb0: _3 = NonZero::<usize>::new(_2); goto bb1
      { statements := []
        terminator := .coreCall (.nonZeroNew .isize false) [.copy ⟨2, []⟩]
          ⟨3, []⟩ (some 1) .continue_ },
      -- bb1: _4 = discriminant(_3); switchInt(_4) [1: bb2, otherwise: bb4]
      { statements := [.assign ⟨4, []⟩ (.discriminant ⟨3, []⟩)]
        terminator := .switchInt (.copy ⟨4, []⟩)
          { branches := [(1, 2)], otherwise := 4 } },
      -- bb2 (Some): _5 = (_3 as Some).0; _6 = NonZero::get(_5); goto bb3
      { statements := [
          .assign ⟨5, []⟩
            (.use (.copy ⟨3, [.downcast 1, .field 0 (.nonZero .isize false)]⟩))
        ]
        terminator := .coreCall (.nonZeroGet .isize false) [.copy ⟨5, []⟩]
          ⟨6, []⟩ (some 3) .continue_ },
      -- bb3: _7 = _1 / _6; _0 = Some(_7); return
      { statements := [
          .assign ⟨7, []⟩ (.binaryOp .div (.copy ⟨1, []⟩) (.copy ⟨6, []⟩)),
          .assign ⟨0, []⟩
            (.aggregateOption 1 (.int .isize false) (some (.copy ⟨7, []⟩)))
        ]
        terminator := .return_ },
      -- bb4 (None): _0 = None; return
      { statements := [
          .assign ⟨0, []⟩ (.aggregateOption 0 (.int .isize false) none)
        ]
        terminator := .return_ }
    ] }

/-! ## Static Admission Witnesses (`BodyStaticAdmittedV2`) -/

theorem nonZeroNewCallBody_admitted (w : IntWidth) (s : Bool) :
    BodyStaticAdmittedV2 (stdlibProg (nonZeroNewCallBody w s))
      (nonZeroNewCallBody w s) = true := by
  cases w <;> cases s <;> rfl

theorem nonZeroNewUncheckedCallBody_admitted (w : IntWidth) (s : Bool) :
    BodyStaticAdmittedV2 (stdlibProg (nonZeroNewUncheckedCallBody w s))
      (nonZeroNewUncheckedCallBody w s) = true := by
  cases w <;> cases s <;> rfl

theorem nonZeroGetCallBody_admitted (w : IntWidth) (s : Bool) :
    BodyStaticAdmittedV2 (stdlibProg (nonZeroGetCallBody w s))
      (nonZeroGetCallBody w s) = true := by
  cases w <;> cases s <;> rfl

theorem nonZeroRoundtripCallBody_admitted (w : IntWidth) (s : Bool) :
    BodyStaticAdmittedV2 (stdlibProg (nonZeroRoundtripCallBody w s))
      (nonZeroRoundtripCallBody w s) = true := by
  cases w <;> cases s <;> rfl

theorem optionNonZeroUnwrapCallBody_admitted (w : IntWidth) (s : Bool) :
    BodyStaticAdmittedV2 (stdlibProg (optionNonZeroUnwrapCallBody w s))
      (optionNonZeroUnwrapCallBody w s) = true := by
  cases w <;> cases s <;> rfl

theorem nonZeroUintMinBody_admitted (w : IntWidth) :
    BodyStaticAdmittedV2 (stdlibProg (nonZeroUintMinBody w))
      (nonZeroUintMinBody w) = true := by
  cases w <;> rfl

theorem nonZeroUintMaxBody_admitted (w : IntWidth) :
    BodyStaticAdmittedV2 (stdlibProg (nonZeroUintMaxBody w))
      (nonZeroUintMaxBody w) = true := by
  cases w <;> rfl

theorem nonZeroIsPowerOfTwoCallBody_admitted (w : IntWidth) :
    BodyStaticAdmittedV2 (stdlibProg (nonZeroIsPowerOfTwoCallBody w))
      (nonZeroIsPowerOfTwoCallBody w) = true := by
  cases w <;> rfl

theorem divRemByNonZeroUsizeBody_admitted :
    BodyStaticAdmittedV2 (stdlibProg divRemByNonZeroUsizeBody)
      divRemByNonZeroUsizeBody = true := rfl

theorem checkedDivUsizeViaNonZeroBody_admitted :
    BodyStaticAdmittedV2 (stdlibProg checkedDivUsizeViaNonZeroBody)
      checkedDivUsizeViaNonZeroBody = true := rfl

/-! ## Operational Execution & UB Proofs (Profile v2) -/

private theorem stdlib_writePlaceV2_local_imm {bodyLocals : List MirTy}
    {l l1 : List LocalSlot} {mem : MemoryState} {lid : Nat} {dstTy : MirTy}
    {val : Val} {old : Option Val}
    (hChk : checkValV2 val dstTy = true)
    (hGet : Trusted.MirSemantics.getElem? l lid = some (.immediate old))
    (hSet : setElem? l lid (.immediate (some val)) = some l1) :
    writePlaceV2 bodyLocals l mem ⟨lid, []⟩ dstTy val = .ok (l1, mem) := by
  unfold writePlaceV2
  exact stdlib_writePlaceDestV2_local_imm hChk hGet hSet

private theorem stdlib_coreCall_fault {body : Body} {ps : PanicStrategy}
    {hlph : Bool} {bb : BasicBlock} {b i : Nat} {l l1 : List LocalSlot}
    {cm : CallerMemory} {op : CoreCallOp} {args : List Operand}
    {dst : Place} {target : BasicBlockId} {uw : UnwindAction}
    {dstTy : MirTy} {typedArgs : List (MirTy × Val)} {slot : LocalSlot}
    {k : FaultKind}
    (hBB : Trusted.MirSemantics.getElem? body.basicBlocks b = some bb)
    (hStmt : Trusted.MirSemantics.getElem? bb.statements i = none)
    (hLen : Nat.beq i bb.statements.length = true)
    (hTerm : bb.terminator = .coreCall op args dst (some target) uw)
    (hEmp : dst.projection.isEmpty = true)
    (hDstTy : Trusted.MirSemantics.getElem? body.locals dst.localId =
      some dstTy)
    (hArgs : evalArgOperandsV2 body.locals l (entryMemoryWithCaller cm)
      args = .ok (typedArgs, l1, entryMemoryWithCaller cm))
    (hLive : Trusted.MirSemantics.getElem? l1 dst.localId = some slot)
    (hNeDead : slot ≠ .dead)
    (hFault : execCoreCallOpWithMemOutcome (entryMemoryWithCaller cm)
      op typedArgs dstTy = .fault k)
    (hAdm : coreCallOperandsAdmittedV2 l op args dst = true := by rfl)
    (hVTab : execCoreCallOpWithVTablesOutcome body.vtables
      (entryMemoryWithCaller cm) op typedArgs dstTy =
      execCoreCallOpWithMemOutcome (entryMemoryWithCaller cm)
        op typedArgs dstTy := by rfl) :
    evalStepV2 (stdlibProgWith body ps hlph) (stdlibState cm b i l) =
      .fault k := by
  have hBody : activeFrameBody (stdlibProgWith body ps hlph)
      { defId := 0, blockIdx := b, stmtIdx := i, locals := l } = some body := rfl
  unfold evalStepV2
  dsimp only [stdlibState]
  rw [hBody]; dsimp only; rw [hBB]; dsimp only; rw [hStmt]; dsimp only
  rw [ite_bool_true hLen]
  rw [hTerm]; dsimp only
  unfold evalTerminatorV2
  rw [hTerm]; dsimp only
  rw [ite_bool_false (by rw [hEmp, hAdm]; rfl), hDstTy]
  dsimp only
  rw [hArgs]
  dsimp only
  rw [hLive]
  cases slot with
  | dead => exact False.elim (hNeDead rfl)
  | immediate _ | indirect _ | partialTuple _ | movedEnumDiscr _ =>
    dsimp only
    rw [hVTab, hFault]
    cases op <;> rfl

private theorem refsStay_optionNonZeroVal (cm : CallerMemory) (w : IntWidth)
    (s : Bool) (sv : ScalarVal) :
    refsStayInCallerMem cm (optionNonZeroTy w s) (optionNonZeroVal sv) =
      true := by
  unfold optionNonZeroVal
  cases Nat.beq sv.bits.toNat 0 <;> rfl

private theorem refsValid_optionNonZeroVal (cm : CallerMemory) (w : IntWidth)
    (s : Bool) (sv : ScalarVal) :
    refsValidInMem (entryMemoryWithCaller cm) (optionNonZeroTy w s)
      (optionNonZeroVal sv) = true := by
  unfold optionNonZeroVal
  cases Nat.beq sv.bits.toNat 0 <;> rfl

private theorem spans_optionNonZeroVal (cm : CallerMemory) (w : IntWidth)
    (s : Bool) (sv : ScalarVal) :
    spansPairwiseDisjoint (valueAccessSpans (entryMemoryWithCaller cm)
      (optionNonZeroTy w s) (optionNonZeroVal sv)) = true := by
  unfold optionNonZeroVal
  cases Nat.beq sv.bits.toNat 0 <;> rfl

/-- `NonZero::<uN/iN>::new` executes cleanly in Profile v2, preserves caller
memory, and returns `optionNonZeroVal sv` (`None` at `0`, `Some(sv)`
otherwise). -/
theorem nonZeroNewCall_exec (w : IntWidth) (s : Bool) (cm : CallerMemory)
    (sv : ScalarVal)
    (hCM : validCallerMemory cm = true)
    (hChk : checkVal (.scalar sv) (.int w s) = true) :
    PureStdlibResultV2 (nonZeroNewCallBody w s)
      { args := [.scalar sv], callerMem := cm }
      (optionNonZeroVal sv) := by
  have hChkArgs : checkArgsMatchV2 [.scalar sv] [.int w s] = true := by
    unfold checkArgsMatchV2
    change checkVal (.scalar sv) (.int w s) && true = true
    rw [hChk]; rfl
  have hInit : initStateV2 (stdlibProg (nonZeroNewCallBody w s))
      { args := [.scalar sv], callerMem := cm } =
      .ok (stdlibState cm 0 0
        [.immediate none, .immediate (some (.scalar sv))]) :=
    stdlib_init_ok hCM rfl rfl rfl rfl rfl rfl
      (by cases w <;> cases s <;> rfl) hChkArgs rfl rfl rfl rfl rfl
  apply pureStdlibResultV2_of_runs hInit
  have hLayNone : (layoutOfTyV2 (optionNonZeroTy w s)).isNone = false := by
    rw [optionNonZeroTy_layout w s]; rfl
  have hCall : execCoreCallWithMemOutcome (entryMemoryWithCaller cm)
      (.nonZeroNew w s) [(.int w s, .scalar sv)] (optionNonZeroTy w s) =
      .ok (optionNonZeroVal sv) (entryMemoryWithCaller cm) := by
    unfold execCoreCallWithMemOutcome execCoreContractOpOutcome
    dsimp only [optionNonZeroTy]
    rw [coreCall_nonZeroNew_eq_spec (l := optionNonZeroLayout w s)
      (optionNonZeroTy_shape w s) hLayNone hChk]
    rfl
  apply runsV2_step (s' := stdlibState cm 1 0
    [.immediate (some (optionNonZeroVal sv)), .immediate (some (.scalar sv))])
  · exact evalStepV2_coreCall_contract_ok
      (p := stdlibProg (nonZeroNewCallBody w s))
      (body := nonZeroNewCallBody w s) (callers := [])
      rfl rfl rfl rfl rfl rfl rfl rfl hCall
      (stdlib_writePlaceV2_local_imm (checkValV2_optionNonZeroVal hChk) rfl rfl)
  apply runsV2_done (out := .returned ⟨optionNonZeroVal sv, cm⟩)
  · exact stdlib_return_ok hCM rfl rfl rfl rfl rfl rfl rfl
      (refsStay_optionNonZeroVal cm w s sv)
      (refsValid_optionNonZeroVal cm w s sv)
      (spans_optionNonZeroVal cm w s sv)
      (by cases w <;> cases s <;> rfl)
  · rfl

/-- Specialization of `nonZeroNewCall_exec` on `0`: returns `None`. -/
theorem nonZeroNewCall_exec_zero (w : IntWidth) (s : Bool) (cm : CallerMemory)
    (sv : ScalarVal)
    (hCM : validCallerMemory cm = true)
    (hChk : checkVal (.scalar sv) (.int w s) = true)
    (hZero : sv.bits.toNat = 0) :
    PureStdlibResultV2 (nonZeroNewCallBody w s)
      { args := [.scalar sv], callerMem := cm }
      (.adtVal 0 (.tuple [])) := by
  have h := nonZeroNewCall_exec w s cm sv hCM hChk
  unfold optionNonZeroVal at h
  rw [hZero] at h
  exact h

/-- Specialization of `nonZeroNewCall_exec` on nonzero `sv`: returns
`Some(sv)`. -/
theorem nonZeroNewCall_exec_nonzero (w : IntWidth) (s : Bool)
    (cm : CallerMemory) (sv : ScalarVal)
    (hCM : validCallerMemory cm = true)
    (hChk : checkVal (.scalar sv) (.int w s) = true)
    (hNe : sv.bits.toNat ≠ 0) :
    PureStdlibResultV2 (nonZeroNewCallBody w s)
      { args := [.scalar sv], callerMem := cm }
      (.adtVal 1 (.tuple [.scalar sv])) := by
  have h := nonZeroNewCall_exec w s cm sv hCM hChk
  unfold optionNonZeroVal at h
  have hB : Nat.beq sv.bits.toNat 0 = false := by
    cases hb : Nat.beq sv.bits.toNat 0 with
    | false => rfl
    | true => exact False.elim (hNe ((nat_beq_iff _ _).mp hb))
  rw [hB] at h
  exact h

/-- `NonZero::<uN/iN>::new_unchecked` executes cleanly on any well-formed
nonzero scalar `sv`, returning `.scalar sv` with unchanged caller memory. -/
theorem nonZeroNewUncheckedCall_exec (w : IntWidth) (s : Bool)
    (cm : CallerMemory) (sv : ScalarVal)
    (hCM : validCallerMemory cm = true)
    (hChk : checkVal (.scalar sv) (.int w s) = true)
    (hNe : sv.bits.toNat ≠ 0) :
    PureStdlibResultV2 (nonZeroNewUncheckedCallBody w s)
      { args := [.scalar sv], callerMem := cm }
      (.scalar sv) := by
  have hChkArgs : checkArgsMatchV2 [.scalar sv] [.int w s] = true := by
    unfold checkArgsMatchV2
    change checkVal (.scalar sv) (.int w s) && true = true
    rw [hChk]; rfl
  have hInit : initStateV2 (stdlibProg (nonZeroNewUncheckedCallBody w s))
      { args := [.scalar sv], callerMem := cm } =
      .ok (stdlibState cm 0 0
        [.immediate none, .immediate (some (.scalar sv))]) :=
    stdlib_init_ok hCM rfl rfl rfl rfl rfl rfl rfl hChkArgs rfl rfl rfl rfl rfl
  apply pureStdlibResultV2_of_runs hInit
  have hCall : execCoreCallWithMemOutcome (entryMemoryWithCaller cm)
      (.nonZeroNewUnchecked w s) [(.int w s, .scalar sv)] (.nonZero w s) =
      .ok (.scalar sv) (entryMemoryWithCaller cm) := by
    unfold execCoreCallWithMemOutcome execCoreContractOpOutcome
    dsimp only
    rw [coreCall_nonZeroNewUnchecked_ok hChk hNe]
    rfl
  apply runsV2_step (s' := stdlibState cm 1 0
    [.immediate (some (.scalar sv)), .immediate (some (.scalar sv))])
  · exact evalStepV2_coreCall_contract_ok
      (p := stdlibProg (nonZeroNewUncheckedCallBody w s))
      (body := nonZeroNewUncheckedCallBody w s) (callers := [])
      rfl rfl rfl rfl rfl rfl rfl rfl hCall
      (stdlib_writePlaceV2_local_imm
        (checkValV2_nonZero_iff.mpr ⟨hChk, hNe⟩) rfl rfl)
  apply runsV2_done (out := .returned ⟨.scalar sv, cm⟩)
  · exact stdlib_return_ok hCM rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
  · rfl

/-- Operational UB witness: `NonZero::<uN/iN>::new_unchecked(0)` reaches
`.fault .undefined` in Profile v2, refuting `WellFormedV2`. -/
theorem nonZeroNewUncheckedCall_zero_ub (w : IntWidth) (s : Bool)
    (cm : CallerMemory) (sv : ScalarVal)
    (hCM : validCallerMemory cm = true)
    (hChk : checkVal (.scalar sv) (.int w s) = true)
    (hZero : sv.bits.toNat = 0) :
    ReachesResultV2 (stdlibProg (nonZeroNewUncheckedCallBody w s))
      { args := [.scalar sv], callerMem := cm } (.fault .undefined) ∧
    ¬ WellFormedV2 (stdlibProg (nonZeroNewUncheckedCallBody w s))
      { args := [.scalar sv], callerMem := cm } := by
  have hChkArgs : checkArgsMatchV2 [.scalar sv] [.int w s] = true := by
    unfold checkArgsMatchV2
    change checkVal (.scalar sv) (.int w s) && true = true
    rw [hChk]; rfl
  have hInit : initStateV2 (stdlibProg (nonZeroNewUncheckedCallBody w s))
      { args := [.scalar sv], callerMem := cm } =
      .ok (stdlibState cm 0 0
        [.immediate none, .immediate (some (.scalar sv))]) :=
    stdlib_init_ok hCM rfl rfl rfl rfl rfl rfl rfl hChkArgs rfl rfl rfl rfl rfl
  have hFault : execCoreCallOpWithMemOutcome (entryMemoryWithCaller cm)
      (.nonZeroNewUnchecked w s) [(.int w s, .scalar sv)] (.nonZero w s) =
      .fault .undefined := by
    unfold execCoreCallOpWithMemOutcome execAllocCoreCallOutcome
      execAllocCoreCallInfallible execCoreCallWithMemOutcome
      execCoreContractOpOutcome
    dsimp only
    rw [coreCall_nonZeroNewUnchecked_zero_ub hZero]
    rfl
  have hStep : evalStepV2 (stdlibProg (nonZeroNewUncheckedCallBody w s))
      (stdlibState cm 0 0 [.immediate none, .immediate (some (.scalar sv))]) =
      .fault .undefined :=
    stdlib_coreCall_fault rfl rfl rfl rfl rfl rfl rfl rfl
      (fun h => by cases h) hFault
  have hReach : ReachesResultV2 (stdlibProg (nonZeroNewUncheckedCallBody w s))
      { args := [.scalar sv], callerMem := cm } (.fault .undefined) := by
    unfold ReachesResultV2
    rw [hInit]
    have hNe : evalStepV2 (stdlibProg (nonZeroNewUncheckedCallBody w s))
        (stdlibState cm 0 0 [.immediate none, .immediate (some (.scalar sv))]) ≠
        .fault .unsupported := by
      rw [hStep]; intro h; cases h
    exact ⟨stdlibState cm 0 0 [.immediate none, .immediate (some (.scalar sv))],
      ReachesV2.refl _,
      ⟨0, validChoiceV2_zero _ _,
        by rw [evalStepV2Choice_eq_of_ne_unsupported 0 hNe, hStep]⟩⟩
  exact ⟨hReach, fun hWf => hWf.2 .undefined hReach⟩

/-- `NonZero::<uN/iN>::get` executes cleanly on any valid `NonZero` scalar `sv`,
returning `.scalar sv` with unchanged caller memory. -/
theorem nonZeroGetCall_exec (w : IntWidth) (s : Bool) (cm : CallerMemory)
    (sv : ScalarVal)
    (hCM : validCallerMemory cm = true)
    (hValid : checkValV2 (.scalar sv) (.nonZero w s) = true) :
    PureStdlibResultV2 (nonZeroGetCallBody w s)
      { args := [.scalar sv], callerMem := cm }
      (.scalar sv) := by
  have hChkArgs : checkArgsMatchV2 [.scalar sv] [.nonZero w s] = true := by
    unfold checkArgsMatchV2
    rw [hValid]; rfl
  have hInit : initStateV2 (stdlibProg (nonZeroGetCallBody w s))
      { args := [.scalar sv], callerMem := cm } =
      .ok (stdlibState cm 0 0
        [.immediate none, .immediate (some (.scalar sv))]) :=
    stdlib_init_ok hCM rfl rfl rfl rfl rfl rfl rfl hChkArgs rfl rfl rfl rfl rfl
  apply pureStdlibResultV2_of_runs hInit
  have hCall : execCoreCallWithMemOutcome (entryMemoryWithCaller cm)
      (.nonZeroGet w s) [(.nonZero w s, .scalar sv)] (.int w s) =
      .ok (.scalar sv) (entryMemoryWithCaller cm) := by
    unfold execCoreCallWithMemOutcome execCoreContractOpOutcome
    dsimp only
    rw [coreCall_nonZeroGet_ok hValid]
    rfl
  apply runsV2_step (s' := stdlibState cm 1 0
    [.immediate (some (.scalar sv)), .immediate (some (.scalar sv))])
  · exact evalStepV2_coreCall_contract_ok
      (p := stdlibProg (nonZeroGetCallBody w s))
      (body := nonZeroGetCallBody w s) (callers := [])
      rfl rfl rfl rfl rfl rfl rfl rfl hCall
      (stdlib_writePlaceV2_local_imm (checkValV2_nonZero_iff.mp hValid).1
        rfl rfl)
  apply runsV2_done (out := .returned ⟨.scalar sv, cm⟩)
  · exact stdlib_return_ok hCM rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
  · rfl

/-- Operational round-trip theorem: `get(new_unchecked(sv)) = sv` in Profile v2
for every well-formed nonzero scalar `sv`. -/
theorem nonZeroRoundtripCall_exec (w : IntWidth) (s : Bool) (cm : CallerMemory)
    (sv : ScalarVal)
    (hCM : validCallerMemory cm = true)
    (hChk : checkVal (.scalar sv) (.int w s) = true)
    (hNe : sv.bits.toNat ≠ 0) :
    PureStdlibResultV2 (nonZeroRoundtripCallBody w s)
      { args := [.scalar sv], callerMem := cm }
      (.scalar sv) := by
  have hValid : checkValV2 (.scalar sv) (.nonZero w s) = true :=
    checkValV2_nonZero_iff.mpr ⟨hChk, hNe⟩
  have hChkArgs : checkArgsMatchV2 [.scalar sv] [.int w s] = true := by
    unfold checkArgsMatchV2
    change checkVal (.scalar sv) (.int w s) && true = true
    rw [hChk]; rfl
  have hInit : initStateV2 (stdlibProg (nonZeroRoundtripCallBody w s))
      { args := [.scalar sv], callerMem := cm } =
      .ok (stdlibState cm 0 0
        [.immediate none, .immediate (some (.scalar sv)), .immediate none]) :=
    stdlib_init_ok hCM rfl rfl rfl rfl rfl rfl rfl hChkArgs rfl rfl rfl rfl rfl
  apply pureStdlibResultV2_of_runs hInit
  have hCall1 : execCoreCallWithMemOutcome (entryMemoryWithCaller cm)
      (.nonZeroNewUnchecked w s) [(.int w s, .scalar sv)] (.nonZero w s) =
      .ok (.scalar sv) (entryMemoryWithCaller cm) := by
    unfold execCoreCallWithMemOutcome execCoreContractOpOutcome
    dsimp only
    rw [coreCall_nonZeroNewUnchecked_ok hChk hNe]
    rfl
  have hCall2 : execCoreCallWithMemOutcome (entryMemoryWithCaller cm)
      (.nonZeroGet w s) [(.nonZero w s, .scalar sv)] (.int w s) =
      .ok (.scalar sv) (entryMemoryWithCaller cm) := by
    unfold execCoreCallWithMemOutcome execCoreContractOpOutcome
    dsimp only
    rw [coreCall_nonZeroGet_ok hValid]
    rfl
  apply runsV2_step (s' := stdlibState cm 1 0
    [.immediate none, .immediate (some (.scalar sv)),
     .immediate (some (.scalar sv))])
  · exact evalStepV2_coreCall_contract_ok
      (p := stdlibProg (nonZeroRoundtripCallBody w s))
      (body := nonZeroRoundtripCallBody w s) (callers := [])
      rfl rfl rfl rfl rfl rfl rfl rfl hCall1
      (stdlib_writePlaceV2_local_imm hValid rfl rfl)
  apply runsV2_step (s' := stdlibState cm 2 0
    [.immediate (some (.scalar sv)), .immediate (some (.scalar sv)),
     .immediate (some (.scalar sv))])
  · exact evalStepV2_coreCall_contract_ok
      (p := stdlibProg (nonZeroRoundtripCallBody w s))
      (body := nonZeroRoundtripCallBody w s) (callers := [])
      rfl rfl rfl rfl rfl rfl rfl rfl hCall2
      (stdlib_writePlaceV2_local_imm hChk rfl rfl)
  apply runsV2_done (out := .returned ⟨.scalar sv, cm⟩)
  · exact stdlib_return_ok hCM rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
  · rfl

/-- `Option<NonZero<uN/iN>>::unwrap` on `Some(sv)` returns `.scalar sv` cleanly
under any panic configuration `(ps, hlph)`. -/
theorem optionNonZeroUnwrapCall_exec_some_with (w : IntWidth) (s : Bool)
    (ps : PanicStrategy) (hlph : Bool) (cm : CallerMemory) (sv : ScalarVal)
    (hCM : validCallerMemory cm = true)
    (hValid : checkValV2 (.scalar sv) (.nonZero w s) = true) :
    StdlibResultWithV2 (optionNonZeroUnwrapCallBody w s) ps hlph
      { args := [.adtVal 1 (.tuple [.scalar sv])], callerMem := cm }
      (.scalar sv) := by
  have hChkArgs : checkArgsMatchV2 [.adtVal 1 (.tuple [.scalar sv])]
      [optionNonZeroTy w s] = true := by
    unfold checkArgsMatchV2
    rw [checkValV2_optionNonZero_some hValid]
    rfl
  have hInit : initStateV2
      (stdlibProgWith (optionNonZeroUnwrapCallBody w s) ps hlph)
      { args := [.adtVal 1 (.tuple [.scalar sv])], callerMem := cm } =
      .ok (stdlibState cm 0 0
        [.immediate none,
         .immediate (some (.adtVal 1 (.tuple [.scalar sv])))]) :=
    stdlib_init_ok hCM rfl rfl rfl rfl rfl rfl
      (by cases w <;> cases s <;> rfl) hChkArgs rfl rfl
      (by cases w <;> cases s <;> rfl) rfl rfl
  apply stdlibResultWithV2_of_runs hInit
  have hCall : execCoreCallWithMemOutcome (entryMemoryWithCaller cm)
      (.optionUnwrap (.nonZero w s))
      [(optionNonZeroTy w s, .adtVal 1 (.tuple [.scalar sv]))]
      (.nonZero w s) =
      .ok (.scalar sv) (entryMemoryWithCaller cm) := by
    unfold execCoreCallWithMemOutcome
    exact coreCall_optionUnwrap_nonZero_some (l := optionNonZeroLayout w s)
      (optionNonZeroTy_shape w s) hValid
  apply runsV2_step (s' := stdlibState cm 1 0
    [.immediate (some (.scalar sv)),
     .immediate (some (.adtVal 1 (.tuple [.scalar sv])))])
  · exact evalStepV2_coreCall_contract_ok
      (p := stdlibProgWith (optionNonZeroUnwrapCallBody w s) ps hlph)
      (body := optionNonZeroUnwrapCallBody w s) (callers := [])
      rfl rfl rfl rfl rfl rfl rfl
      (by cases w <;> cases s <;> rfl) hCall
      (stdlib_writePlaceV2_local_imm hValid rfl rfl)
  apply runsV2_done (out := .returned ⟨.scalar sv, cm⟩)
  · exact stdlib_return_ok hCM rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
  · rfl

/-- `Option<NonZero<uN/iN>>::unwrap` on `Some(sv)` returns `.scalar sv` cleanly
under `stdlibProg`. -/
theorem optionNonZeroUnwrapCall_exec_some (w : IntWidth) (s : Bool)
    (cm : CallerMemory) (sv : ScalarVal)
    (hCM : validCallerMemory cm = true)
    (hValid : checkValV2 (.scalar sv) (.nonZero w s) = true) :
    PureStdlibResultV2 (optionNonZeroUnwrapCallBody w s)
      { args := [.adtVal 1 (.tuple [.scalar sv])], callerMem := cm }
      (.scalar sv) :=
  optionNonZeroUnwrapCall_exec_some_with w s .unwind true cm sv hCM hValid

/-- `Option<NonZero<uN/iN>>::unwrap` on `None` aborts cleanly under
`--panic abort` (`stdlibAbortProg`) with unchanged caller memory. -/
theorem optionNonZeroUnwrapCall_aborts_none (w : IntWidth) (s : Bool)
    (cm : CallerMemory)
    (hCM : validCallerMemory cm = true) :
    PureStdlibAbortV2 (optionNonZeroUnwrapCallBody w s)
      { args := [.adtVal 0 (.tuple [])], callerMem := cm } := by
  have hInit : initStateV2
      (stdlibAbortProg (optionNonZeroUnwrapCallBody w s))
      { args := [.adtVal 0 (.tuple [])], callerMem := cm } =
      .ok (stdlibState cm 0 0
        [.immediate none, .immediate (some (.adtVal 0 (.tuple [])))]) :=
    stdlib_init_ok hCM rfl rfl rfl rfl rfl rfl
      (by cases w <;> cases s <;> rfl) rfl rfl rfl
      (by cases w <;> cases s <;> rfl) rfl rfl
  apply pureStdlibAbortV2_of_runs hInit
  have hPan : execCoreCallOpWithMemOutcome (entryMemoryWithCaller cm)
      (.optionUnwrap (.nonZero w s))
      [(optionNonZeroTy w s, .adtVal 0 (.tuple []))] (.nonZero w s) =
      .panicked := by
    unfold execCoreCallOpWithMemOutcome execAllocCoreCallOutcome
      execAllocCoreCallInfallible execCoreCallWithMemOutcome
    dsimp only
    exact coreCall_optionUnwrap_nonZero_none_panics
      (l := optionNonZeroLayout w s) (optionNonZeroTy_shape w s)
  have hStep : evalStepV2
      (stdlibAbortProg (optionNonZeroUnwrapCallBody w s))
      (stdlibState cm 0 0
        [.immediate none, .immediate (some (.adtVal 0 (.tuple [])))]) =
      .done (.aborted (extractCallerMemory cm (entryMemoryWithCaller cm))) :=
    evalStepV2_coreCall_panicked
      (p := stdlibAbortProg (optionNonZeroUnwrapCallBody w s))
      (body := optionNonZeroUnwrapCallBody w s) (callers := [])
      rfl rfl rfl rfl rfl rfl rfl
      (by cases w <;> cases s <;> rfl) rfl (fun h => by cases h)
      hPan rfl rfl rfl rfl
  rw [extractCallerMemory_entry cm hCM] at hStep
  exact runsV2_done hStep rfl

private theorem evalOperandToSlotV2_const_nonZero {bodyLocals : List MirTy}
    {locals : List LocalSlot} {mem : MemoryState} {w : IntWidth} {s : Bool}
    {n : Nat} (hPos : 0 < n) (hLt : n < uintMod w) :
    evalOperandToSlotV2 bodyLocals locals mem
        (.constant ⟨.nonZero w s, .scalar (BitVec.ofNat 128 n)⟩) =
      .ok (.nonZero w s,
        some (.scalar ⟨w, s, truncateBits w (BitVec.ofNat 128 n)⟩),
        locals, mem) := by
  unfold evalOperandToSlotV2
  dsimp only
  rw [evalConstLitV2_nonZero_ok hPos hLt, stdlib_truncateBits_ofNat_of_lt hLt]

/-- `NonZero::<uN>::MIN` evaluates cleanly in Profile v2 to
`nonZeroUintMinScalar w` (`1`). -/
theorem nonZeroUintMin_exec (w : IntWidth) (cm : CallerMemory)
    (hCM : validCallerMemory cm = true) :
    PureStdlibResultV2 (nonZeroUintMinBody w)
      { args := [], callerMem := cm }
      (.scalar (nonZeroUintMinScalar w)) := by
  have hInit : initStateV2 (stdlibProg (nonZeroUintMinBody w))
      { args := [], callerMem := cm } =
      .ok (stdlibState cm 0 0 [.immediate none]) :=
    stdlib_init_ok hCM rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
  apply pureStdlibResultV2_of_runs hInit
  apply runsV2_step (s' := stdlibState cm 0 1
    [.immediate (some (.scalar (nonZeroUintMinScalar w)))])
  · exact stdlib_assign_local_ok rfl rfl rfl
      (stdlib_evalRvalueV2_use_ok
        (evalOperandToSlotV2_const_nonZero Nat.zero_lt_one (one_lt_uintMod w))
        (mirTy_beq_refl (.nonZero w false)))
      (stdlib_writePlaceDestV2_local_imm (checkValV2_nonZeroUintMin w) rfl rfl)
      rfl
  apply runsV2_done (out := .returned ⟨.scalar (nonZeroUintMinScalar w), cm⟩)
  · exact stdlib_return_ok hCM rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
  · rfl

/-- `NonZero::<uN>::MAX` evaluates cleanly in Profile v2 to
`nonZeroUintMaxScalar w` (`2^w - 1`). -/
theorem nonZeroUintMax_exec (w : IntWidth) (cm : CallerMemory)
    (hCM : validCallerMemory cm = true) :
    PureStdlibResultV2 (nonZeroUintMaxBody w)
      { args := [], callerMem := cm }
      (.scalar (nonZeroUintMaxScalar w)) := by
  have hInit : initStateV2 (stdlibProg (nonZeroUintMaxBody w))
      { args := [], callerMem := cm } =
      .ok (stdlibState cm 0 0 [.immediate none]) :=
    stdlib_init_ok hCM rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
  apply pureStdlibResultV2_of_runs hInit
  apply runsV2_step (s' := stdlibState cm 0 1
    [.immediate (some (.scalar (nonZeroUintMaxScalar w)))])
  · exact stdlib_assign_local_ok rfl rfl rfl
      (stdlib_evalRvalueV2_use_ok
        (evalOperandToSlotV2_const_nonZero (uintMax_pos w)
          (uintMax_lt_uintMod w))
        (mirTy_beq_refl (.nonZero w false)))
      (stdlib_writePlaceDestV2_local_imm (checkValV2_nonZeroUintMax w) rfl rfl)
      rfl
  apply runsV2_done (out := .returned ⟨.scalar (nonZeroUintMaxScalar w), cm⟩)
  · exact stdlib_return_ok hCM rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
  · rfl

/-- `NonZero::<uN>::is_power_of_two` executes cleanly in Profile v2 and returns
`specNonZeroIsPowerOfTwo w (uintVal sv)` with unchanged caller memory. -/
theorem nonZeroIsPowerOfTwoCall_exec (w : IntWidth) (cm : CallerMemory)
    (sv : ScalarVal)
    (hCM : validCallerMemory cm = true)
    (hValid : checkValV2 (.scalar sv) (.nonZero w false) = true) :
    PureStdlibResultV2 (nonZeroIsPowerOfTwoCallBody w)
      { args := [.scalar sv], callerMem := cm }
      (.bool (specNonZeroIsPowerOfTwo w (uintVal sv))) := by
  have hChkInt : checkVal (.scalar sv) (.int w false) = true :=
    (checkValV2_nonZero_iff.mp hValid).1
  have hChkArgs : checkArgsMatchV2 [.scalar sv] [.nonZero w false] = true := by
    unfold checkArgsMatchV2
    rw [hValid]; rfl
  have hInit : initStateV2 (stdlibProg (nonZeroIsPowerOfTwoCallBody w))
      { args := [.scalar sv], callerMem := cm } =
      .ok (stdlibState cm 0 0
        [.immediate none, .immediate (some (.scalar sv)), .immediate none]) :=
    stdlib_init_ok hCM rfl rfl rfl rfl rfl rfl rfl hChkArgs rfl rfl rfl rfl rfl
  apply pureStdlibResultV2_of_runs hInit
  have hCall1 : execCoreCallWithMemOutcome (entryMemoryWithCaller cm)
      (.nonZeroGet w false) [(.nonZero w false, .scalar sv)] (.int w false) =
      .ok (.scalar sv) (entryMemoryWithCaller cm) := by
    unfold execCoreCallWithMemOutcome execCoreContractOpOutcome
    dsimp only
    rw [coreCall_nonZeroGet_ok hValid]
    rfl
  have hCall2 : execCoreCallWithMemOutcome (entryMemoryWithCaller cm)
      (.numIsPowerOfTwo w) [(.int w false, .scalar sv)] .bool =
      .ok (.bool (specNonZeroIsPowerOfTwo w (uintVal sv)))
        (entryMemoryWithCaller cm) := by
    unfold execCoreCallWithMemOutcome execCoreContractOpOutcome
    dsimp only
    rw [coreCall_numIsPowerOfTwo_eq_spec hChkInt]
    rfl
  apply runsV2_step (s' := stdlibState cm 1 0
    [.immediate none, .immediate (some (.scalar sv)),
     .immediate (some (.scalar sv))])
  · exact evalStepV2_coreCall_contract_ok
      (p := stdlibProg (nonZeroIsPowerOfTwoCallBody w))
      (body := nonZeroIsPowerOfTwoCallBody w) (callers := [])
      rfl rfl rfl rfl rfl rfl rfl rfl hCall1
      (stdlib_writePlaceV2_local_imm hChkInt rfl rfl)
  apply runsV2_step (s' := stdlibState cm 2 0
    [.immediate (some (.bool (specNonZeroIsPowerOfTwo w (uintVal sv)))),
     .immediate (some (.scalar sv)), .immediate (some (.scalar sv))])
  · exact evalStepV2_coreCall_contract_ok
      (p := stdlibProg (nonZeroIsPowerOfTwoCallBody w))
      (body := nonZeroIsPowerOfTwoCallBody w) (callers := [])
      rfl rfl rfl rfl rfl rfl rfl rfl hCall2
      (stdlib_writePlaceV2_local_imm rfl rfl rfl)
  apply runsV2_done
      (out := .returned ⟨.bool (specNonZeroIsPowerOfTwo w (uintVal sv)), cm⟩)
  · exact stdlib_return_ok hCM rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
  · rfl

/-- Specialization of `nonZeroIsPowerOfTwoCall_exec` on any power of two
`2^j` (`j < w.bitWidth`): returns `.bool true`. -/
theorem nonZeroIsPowerOfTwoCall_exec_two_pow (w : IntWidth) (cm : CallerMemory)
    {j : Nat} (hCM : validCallerMemory cm = true) (hJ : j < w.bitWidth) :
    PureStdlibResultV2 (nonZeroIsPowerOfTwoCallBody w)
      { args := [.scalar (mkUint w (Nat.pow 2 j))], callerMem := cm }
      (.bool true) := by
  have hMod : uintMod w = Nat.pow 2 w.bitWidth := by cases w <;> rfl
  have hLt : Nat.pow 2 j < uintMod w := by
    rw [hMod]; exact nat_two_pow_lt_of_lt hJ
  have hValid := checkValV2_mkUint_nonZero (nat_two_pow_pos j) hLt
  have hExec := nonZeroIsPowerOfTwoCall_exec w cm (mkUint w (Nat.pow 2 j))
    hCM hValid
  rw [uintVal_mkUint, nat_mod_eq_of_lt hLt,
    specNonZeroIsPowerOfTwo_two_pow w hJ] at hExec
  exact hExec

/-! ## `zerocopy`-Style Alignment & Size Divisor Safety Witnesses -/

private theorem bvOfInt_128_ofNat_of_lt {n : Nat} (h : n < Nat.pow 2 128) :
    bvOfInt 128 (Int.ofNat n) = BitVec.ofNat 128 n := by
  unfold bvOfInt intEmod
  dsimp only [Int.natAbs, Int.toNat]
  rw [nat_mod_eq_of_lt h]

/-- Unsigned `evalBinOp .div` never faults whenever `0 < uintVal b`. -/
theorem evalBinOp_uint_div_of_pos {w : IntWidth} {a b : ScalarVal}
    (hA : checkVal (.scalar a) (.int w false) = true)
    (hB : checkVal (.scalar b) (.int w false) = true)
    (hPos : 0 < uintVal b) :
    evalBinOp .div (.scalar a) (.scalar b) =
      .ok (.scalar (mkUint w (Nat.div (uintVal a) (uintVal b)))) := by
  let ⟨haW, haS, _⟩ := checkVal_uint_elim hA
  let ⟨hbW, hbS, _⟩ := checkVal_uint_elim hB
  cases a with
  | mk wa sa ba =>
    cases b with
    | mk wb sb bb =>
      dsimp only at haW haS hbW hbS hPos
      subst wa; subst haS; subst wb; subst hbS
      have hNe0 : (Int.ofNat (uintVal ⟨w, false, bb⟩) == (0 : Int)) = false := by
        dsimp only [BEq.beq]
        apply decide_eq_false
        intro hEq
        have hZ : uintVal ⟨w, false, bb⟩ = 0 := Int.ofNat.inj hEq
        rw [hZ] at hPos
        nomatch hPos
      have hQ128 : Nat.div (uintVal ⟨w, false, ba⟩) (uintVal ⟨w, false, bb⟩) <
          Nat.pow 2 128 :=
        Nat.lt_of_le_of_lt (Nat.div_le_self _ _)
          (Nat.lt_of_lt_of_le (uintVal_lt_uintMod ⟨w, false, ba⟩)
            (uintMod_le_pow128 w))
      have hGuard : (!(IntWidth.beq w w && (false == false))) = false := by
        rw [stdlib_intWidth_beq_refl w]; rfl
      dsimp only [evalBinOp]
      rw [ite_bool_false (b := BinOp.div.isShift) rfl,
        ite_bool_false hGuard,
        stdlib_decodeScalar_eq_uintVal (sv := ⟨w, false, ba⟩) rfl,
        stdlib_decodeScalar_eq_uintVal (sv := ⟨w, false, bb⟩) rfl]
      dsimp only [evalArithOp, intTdiv]
      have hDivZ : (true && (Int.ofNat (uintVal ⟨w, false, bb⟩) == (0 : Int))) =
          false := by
        rw [hNe0]; rfl
      rw [ite_bool_false hDivZ,
        ite_bool_false (b := (false && true && _)) rfl,
        truncateScalar_unsigned_eq, bvOfInt_128_ofNat_of_lt hQ128]
      dsimp only
      rw [ite_bool_false (b := (_ && BinOp.div.isUnchecked))
            (bool_and_false_right _),
        ite_bool_false (b := BinOp.div.isOverflowing) rfl]
      rfl

/-- Unsigned `evalBinOp .rem` never faults whenever `0 < uintVal b`. -/
theorem evalBinOp_uint_rem_of_pos {w : IntWidth} {a b : ScalarVal}
    (hA : checkVal (.scalar a) (.int w false) = true)
    (hB : checkVal (.scalar b) (.int w false) = true)
    (hPos : 0 < uintVal b) :
    evalBinOp .rem (.scalar a) (.scalar b) =
      .ok (.scalar (mkUint w (Nat.mod (uintVal a) (uintVal b)))) := by
  let ⟨haW, haS, _⟩ := checkVal_uint_elim hA
  let ⟨hbW, hbS, _⟩ := checkVal_uint_elim hB
  cases a with
  | mk wa sa ba =>
    cases b with
    | mk wb sb bb =>
      dsimp only at haW haS hbW hbS hPos
      subst wa; subst haS; subst wb; subst hbS
      have hNe0 : (Int.ofNat (uintVal ⟨w, false, bb⟩) == (0 : Int)) = false := by
        dsimp only [BEq.beq]
        apply decide_eq_false
        intro hEq
        have hZ : uintVal ⟨w, false, bb⟩ = 0 := Int.ofNat.inj hEq
        rw [hZ] at hPos
        nomatch hPos
      have hR128 : Nat.mod (uintVal ⟨w, false, ba⟩) (uintVal ⟨w, false, bb⟩) <
          Nat.pow 2 128 :=
        Nat.lt_of_lt_of_le
          (Nat.lt_trans (nat_mod_lt _ hPos) (uintVal_lt_uintMod ⟨w, false, bb⟩))
          (uintMod_le_pow128 w)
      have hGuard : (!(IntWidth.beq w w && (false == false))) = false := by
        rw [stdlib_intWidth_beq_refl w]; rfl
      dsimp only [evalBinOp]
      rw [ite_bool_false (b := BinOp.rem.isShift) rfl,
        ite_bool_false hGuard,
        stdlib_decodeScalar_eq_uintVal (sv := ⟨w, false, ba⟩) rfl,
        stdlib_decodeScalar_eq_uintVal (sv := ⟨w, false, bb⟩) rfl]
      dsimp only [evalArithOp, intTmod]
      have hDivZ : (true && (Int.ofNat (uintVal ⟨w, false, bb⟩) == (0 : Int))) =
          false := by
        rw [hNe0]; rfl
      rw [ite_bool_false hDivZ,
        ite_bool_false (b := (false && true && _)) rfl,
        truncateScalar_unsigned_eq, bvOfInt_128_ofNat_of_lt hR128]
      dsimp only
      rw [ite_bool_false (b := (_ && BinOp.rem.isUnchecked))
            (bool_and_false_right _),
        ite_bool_false (b := BinOp.rem.isOverflowing) rfl]
      rfl

/-- Negative soundness witness: unsigned `evalBinOp .div` by `0` faults
`.undefined`. -/
theorem evalBinOp_uint_div_zero_ub (w : IntWidth) {a : ScalarVal}
    (hA : checkVal (.scalar a) (.int w false) = true) :
    evalBinOp .div (.scalar a) (.scalar (mkUint w 0)) = .error .undefined := by
  let ⟨haW, haS, _⟩ := checkVal_uint_elim hA
  cases a with
  | mk wa sa ba =>
    dsimp only at haW haS
    subst wa; subst haS
    have hGuard : (!(IntWidth.beq w (mkUint w 0).width &&
        (false == (mkUint w 0).signed))) = false := by
      dsimp only [mkUint]
      rw [stdlib_intWidth_beq_refl w]; rfl
    have hZero : decodeScalar (mkUint w 0) = (0 : Int) := by
      rw [stdlib_decodeScalar_eq_uintVal (sv := mkUint w 0) rfl, uintVal_mkUint,
        nat_zero_mod]
      rfl
    dsimp only [evalBinOp]
    rw [ite_bool_false (b := BinOp.div.isShift) rfl, ite_bool_false hGuard,
      hZero]
    dsimp only [evalArithOp]
    rfl

/-- Negative soundness witness: unsigned `evalBinOp .rem` by `0` faults
`.undefined`. -/
theorem evalBinOp_uint_rem_zero_ub (w : IntWidth) {a : ScalarVal}
    (hA : checkVal (.scalar a) (.int w false) = true) :
    evalBinOp .rem (.scalar a) (.scalar (mkUint w 0)) = .error .undefined := by
  let ⟨haW, haS, _⟩ := checkVal_uint_elim hA
  cases a with
  | mk wa sa ba =>
    dsimp only at haW haS
    subst wa; subst haS
    have hGuard : (!(IntWidth.beq w (mkUint w 0).width &&
        (false == (mkUint w 0).signed))) = false := by
      dsimp only [mkUint]
      rw [stdlib_intWidth_beq_refl w]; rfl
    have hZero : decodeScalar (mkUint w 0) = (0 : Int) := by
      rw [stdlib_decodeScalar_eq_uintVal (sv := mkUint w 0) rfl, uintVal_mkUint,
        nat_zero_mod]
      rfl
    dsimp only [evalBinOp]
    rw [ite_bool_false (b := BinOp.rem.isShift) rfl, ite_bool_false hGuard,
      hZero]
    dsimp only [evalArithOp]
    rfl

/-- `zerocopy`-style divisor safety theorem: any valid `NonZero<usize>` divisor
guarantees UB-free and panic-free `(total_bytes / d, total_bytes % d)` in
Profile v2 together with the exact Euclidean invariant
`d * q + r = total_bytes ∧ r < d`. -/
theorem divRemByNonZeroUsize_exec (cm : CallerMemory)
    (lenSv nzSv : ScalarVal)
    (hCM : validCallerMemory cm = true)
    (hLen : checkVal (.scalar lenSv) (.int .isize false) = true)
    (hNz : checkValV2 (.scalar nzSv) (.nonZero .isize false) = true) :
    PureStdlibResultV2 divRemByNonZeroUsizeBody
      { args := [.scalar lenSv, .scalar nzSv], callerMem := cm }
      (.tuple [.scalar (mkUint .isize (Nat.div (uintVal lenSv) (uintVal nzSv))),
               .scalar (mkUint .isize (Nat.mod (uintVal lenSv) (uintVal nzSv)))]) ∧
    uintVal nzSv * Nat.div (uintVal lenSv) (uintVal nzSv) +
      Nat.mod (uintVal lenSv) (uintVal nzSv) = uintVal lenSv ∧
    Nat.mod (uintVal lenSv) (uintVal nzSv) < uintVal nzSv := by
  have hNzInt : checkVal (.scalar nzSv) (.int .isize false) = true :=
    (checkValV2_nonZero_iff.mp hNz).1
  have hNzPos : 0 < uintVal nzSv := checkValV2_nonZero_uintVal_pos hNz
  have hChkArgs : checkArgsMatchV2 [.scalar lenSv, .scalar nzSv]
      [.int .isize false, .nonZero .isize false] = true := by
    unfold checkArgsMatchV2
    change checkVal (.scalar lenSv) (.int .isize false) &&
      (checkValV2 (.scalar nzSv) (.nonZero .isize false) && true) = true
    rw [hLen, hNz]; rfl
  have hInit : initStateV2 (stdlibProg divRemByNonZeroUsizeBody)
      { args := [.scalar lenSv, .scalar nzSv], callerMem := cm } =
      .ok (stdlibState cm 0 0
        [.immediate none, .immediate (some (.scalar lenSv)),
         .immediate (some (.scalar nzSv)), .immediate none,
         .immediate none, .immediate none]) :=
    stdlib_init_ok hCM rfl rfl rfl rfl rfl rfl rfl hChkArgs rfl rfl rfl rfl rfl
  have hCall : execCoreCallWithMemOutcome (entryMemoryWithCaller cm)
      (.nonZeroGet .isize false)
      [(.nonZero .isize false, .scalar nzSv)] (.int .isize false) =
      .ok (.scalar nzSv) (entryMemoryWithCaller cm) := by
    unfold execCoreCallWithMemOutcome execCoreContractOpOutcome
    dsimp only
    rw [coreCall_nonZeroGet_ok hNz]
    rfl
  let qSv : ScalarVal := mkUint .isize (Nat.div (uintVal lenSv) (uintVal nzSv))
  let rSv : ScalarVal := mkUint .isize (Nat.mod (uintVal lenSv) (uintVal nzSv))
  have hAgg : evalRvalueV2 divRemByNonZeroUsizeBody.locals
      [.immediate none, .immediate (some (.scalar lenSv)),
       .immediate (some (.scalar nzSv)), .immediate (some (.scalar nzSv)),
       .immediate (some (.scalar qSv)), .immediate (some (.scalar rSv))]
      (entryMemoryWithCaller cm) (.tuple [.int .isize false, .int .isize false])
      (.aggregateTuple [.copy ⟨4, []⟩, .copy ⟨5, []⟩]) =
      .ok (.tuple [.scalar qSv, .scalar rSv],
        [.immediate none, .immediate (some (.scalar lenSv)),
         .immediate (some (.scalar nzSv)), .immediate (some (.scalar nzSv)),
         .immediate (some (.scalar qSv)), .immediate (some (.scalar rSv))],
        entryMemoryWithCaller cm) := by
    change (if (!(checkVal (.scalar qSv) (.int .isize false) &&
        (checkVal (.scalar rSv) (.int .isize false) && true))) = true then
      Except.error FaultKind.unsupported
      else Except.ok (Val.tuple [.scalar qSv, .scalar rSv], _, _)) = _
    have hQ : checkVal (.scalar qSv) (.int .isize false) = true :=
      checkValV2_mkUint .isize _
    have hR : checkVal (.scalar rSv) (.int .isize false) = true :=
      checkValV2_mkUint .isize _
    rw [hQ, hR]
    rfl
  refine ⟨?_, nat_div_add_mod (uintVal lenSv) (uintVal nzSv),
    nat_mod_lt (uintVal lenSv) hNzPos⟩
  apply pureStdlibResultV2_of_runs hInit
  apply runsV2_step (s' := stdlibState cm 1 0
    [.immediate none, .immediate (some (.scalar lenSv)),
     .immediate (some (.scalar nzSv)), .immediate (some (.scalar nzSv)),
     .immediate none, .immediate none])
  · exact evalStepV2_coreCall_contract_ok
      (p := stdlibProg divRemByNonZeroUsizeBody)
      (body := divRemByNonZeroUsizeBody) (callers := [])
      rfl rfl rfl rfl rfl rfl rfl rfl hCall
      (stdlib_writePlaceV2_local_imm hNzInt rfl rfl)
  apply runsV2_step (s' := stdlibState cm 1 1
    [.immediate none, .immediate (some (.scalar lenSv)),
     .immediate (some (.scalar nzSv)), .immediate (some (.scalar nzSv)),
     .immediate (some (.scalar qSv)), .immediate none])
  · exact stdlib_assign_local_ok rfl rfl rfl
      (stdlib_evalRvalueV2_binaryOp_ok (fun h => by cases h) rfl rfl
        (evalBinOp_uint_div_of_pos hLen hNzInt hNzPos))
      (stdlib_writePlaceDestV2_local_imm (checkValV2_mkUint .isize _) rfl rfl)
      rfl
  apply runsV2_step (s' := stdlibState cm 1 2
    [.immediate none, .immediate (some (.scalar lenSv)),
     .immediate (some (.scalar nzSv)), .immediate (some (.scalar nzSv)),
     .immediate (some (.scalar qSv)), .immediate (some (.scalar rSv))])
  · exact stdlib_assign_local_ok rfl rfl rfl
      (stdlib_evalRvalueV2_binaryOp_ok (fun h => by cases h) rfl rfl
        (evalBinOp_uint_rem_of_pos hLen hNzInt hNzPos))
      (stdlib_writePlaceDestV2_local_imm (checkValV2_mkUint .isize _) rfl rfl)
      rfl
  apply runsV2_step (s' := stdlibState cm 1 3
    [.immediate (some (.tuple [.scalar qSv, .scalar rSv])),
     .immediate (some (.scalar lenSv)), .immediate (some (.scalar nzSv)),
     .immediate (some (.scalar nzSv)), .immediate (some (.scalar qSv)),
     .immediate (some (.scalar rSv))])
  · exact stdlib_assign_local_ok rfl rfl rfl hAgg
      (stdlib_writePlaceDestV2_local_imm
        (checkValV2_tuple2 (checkValV2_mkUint .isize _)
          (checkValV2_mkUint .isize _)) rfl rfl)
      rfl
  apply runsV2_done (out := .returned ⟨.tuple [.scalar qSv, .scalar rSv], cm⟩)
  · exact stdlib_return_ok hCM rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
  · rfl

/-- `zerocopy` alignment witness: any Rust `LayoutData` with valid alignment
`lay.alignLog2 ≤ 29` yields a power-of-two `NonZero<usize>` (`2^alignLog2`),
guaranteeing UB-free division and remainder on any `usize` byte length. -/
theorem alignmentLayoutNonZero_divRem_exec (cm : CallerMemory)
    (lay : LayoutData) (lenSv : ScalarVal)
    (hCM : validCallerMemory cm = true)
    (hAlign : lay.alignLog2 ≤ 29)
    (hLen : checkVal (.scalar lenSv) (.int .isize false) = true) :
    let alignVal : Nat := Nat.pow 2 lay.alignLog2
    let alignSv : ScalarVal := mkUint .isize alignVal
    checkValV2 (.scalar alignSv) (.nonZero .isize false) = true ∧
    specNonZeroIsPowerOfTwo .isize alignVal = true ∧
    PureStdlibResultV2 divRemByNonZeroUsizeBody
      { args := [.scalar lenSv, .scalar alignSv], callerMem := cm }
      (.tuple [.scalar (mkUint .isize (Nat.div (uintVal lenSv) alignVal)),
               .scalar (mkUint .isize (Nat.mod (uintVal lenSv) alignVal))]) := by
  have hAlignLt64 : lay.alignLog2 < IntWidth.isize.bitWidth :=
    Nat.lt_of_le_of_lt hAlign (by decide : 29 < 64)
  have hAlignLtMod : Nat.pow 2 lay.alignLog2 < uintMod .isize :=
    nat_two_pow_lt_of_lt hAlignLt64
  have hValid : checkValV2 (.scalar (mkUint .isize (Nat.pow 2 lay.alignLog2)))
      (.nonZero .isize false) = true :=
    checkValV2_mkUint_nonZero (nat_two_pow_pos lay.alignLog2) hAlignLtMod
  have hPow : specNonZeroIsPowerOfTwo .isize (Nat.pow 2 lay.alignLog2) = true :=
    specNonZeroIsPowerOfTwo_two_pow .isize hAlignLt64
  have hExec := (divRemByNonZeroUsize_exec cm lenSv
    (mkUint .isize (Nat.pow 2 lay.alignLog2)) hCM hLen hValid).1
  rw [uintVal_mkUint, nat_mod_eq_of_lt hAlignLtMod] at hExec
  exact ⟨hValid, hPow, hExec⟩

private theorem truncateBits_isize_zero_nz :
    truncateBits .isize (BitVec.ofNat 128 0) = BitVec.ofNat 128 0 :=
  stdlib_truncateBits_ofNat_of_lt (uintMod_pos .isize)

private theorem truncateBits_isize_one_nz :
    truncateBits .isize (BitVec.ofNat 128 1) = BitVec.ofNat 128 1 :=
  stdlib_truncateBits_ofNat_of_lt (one_lt_uintMod .isize)

private theorem checkValV2_isize_zero_nz :
    checkValV2 (.scalar ⟨.isize, true, BitVec.ofNat 128 0⟩)
      (.int .isize true) = true := by
  change checkVal (.scalar ⟨.isize, true, BitVec.ofNat 128 0⟩)
    (.int .isize true) = true
  exact checkVal_int_iff.mpr
    ⟨BitVec.ofNat 128 0, rfl, truncateBits_isize_zero_nz⟩

private theorem evalSwitchBranches_isize_zero_ne_one (t otherwise : BasicBlockId) :
    evalSwitchBranches .isize (BitVec.ofNat 128 0) otherwise [(1, t)] =
      .ok otherwise := by
  unfold evalSwitchBranches
  have hNe : (BitVec.ofNat 128 0 == BitVec.ofNat 128 1) = false := by
    cases h : (BitVec.ofNat 128 0 == BitVec.ofNat 128 1) with
    | false => rfl
    | true =>
      have hEq : BitVec.ofNat 128 0 = BitVec.ofNat 128 1 := eq_of_beq h
      have hNat : (BitVec.ofNat 128 0).toNat = (BitVec.ofNat 128 1).toNat :=
        congrArg BitVec.toNat hEq
      have h0_128 : (0 : Nat) < Nat.pow 2 128 := Nat.le_of_ble_eq_true rfl
      have h1_128 : (1 : Nat) < Nat.pow 2 128 := Nat.le_of_ble_eq_true rfl
      change Nat.mod 0 (Nat.pow 2 128) = Nat.mod 1 (Nat.pow 2 128) at hNat
      rw [nat_mod_eq_of_lt h0_128, nat_mod_eq_of_lt h1_128] at hNat
      cases hNat
  change (if (truncateBits .isize (BitVec.ofNat 128 0) ==
      truncateBits .isize (BitVec.ofNat 128 1)) = true then Except.ok t
    else Except.ok otherwise) = Except.ok otherwise
  rw [truncateBits_isize_zero_nz, truncateBits_isize_one_nz, hNe]
  rfl

private theorem evalRvalueV2_discriminant_optNz_none
    (bodyLocals : List MirTy) (l : List LocalSlot) (cm : CallerMemory)
    (hTy : Trusted.MirSemantics.getElem? bodyLocals 3 =
      some (optionNonZeroTy .isize false))
    (hSlot : Trusted.MirSemantics.getElem? l 3 =
      some (.immediate (some (.adtVal 0 (.tuple []))))) :
    evalRvalueV2 bodyLocals l (entryMemoryWithCaller cm) (.int .isize true)
        (.discriminant ⟨3, []⟩) =
      .ok (.scalar ⟨.isize, true, BitVec.ofNat 128 0⟩, l,
        entryMemoryWithCaller cm) := by
  unfold evalRvalueV2
  dsimp only
  rw [hTy, hSlot]
  dsimp only [optionNonZeroTy, evalAdtDiscriminantOfVal, optionNonZeroLayout,
    Trusted.MirSemantics.getElem?, MirTy.beq, IntWidth.beq]
  exact congrArg (fun b => Except.ok (Val.scalar ⟨.isize, true, b⟩, l,
    entryMemoryWithCaller cm)) truncateBits_isize_zero_nz

private theorem evalRvalueV2_discriminant_optNz_some
    (bodyLocals : List MirTy) (l : List LocalSlot) (cm : CallerMemory)
    (sv : ScalarVal)
    (hTy : Trusted.MirSemantics.getElem? bodyLocals 3 =
      some (optionNonZeroTy .isize false))
    (hSlot : Trusted.MirSemantics.getElem? l 3 =
      some (.immediate (some (.adtVal 1 (.tuple [.scalar sv]))))) :
    evalRvalueV2 bodyLocals l (entryMemoryWithCaller cm) (.int .isize true)
        (.discriminant ⟨3, []⟩) =
      .ok (.scalar ⟨.isize, true, BitVec.ofNat 128 1⟩, l,
        entryMemoryWithCaller cm) := by
  unfold evalRvalueV2
  dsimp only
  rw [hTy, hSlot]
  dsimp only [optionNonZeroTy, evalAdtDiscriminantOfVal, optionNonZeroLayout,
    Trusted.MirSemantics.getElem?, MirTy.beq, IntWidth.beq]
  exact congrArg (fun b => Except.ok (Val.scalar ⟨.isize, true, b⟩, l,
    entryMemoryWithCaller cm)) truncateBits_isize_one_nz

private theorem evalRvalueV2_use_optNz_some_field
    (bodyLocals : List MirTy) (l : List LocalSlot) (cm : CallerMemory)
    (sv : ScalarVal)
    (hTy : Trusted.MirSemantics.getElem? bodyLocals 3 =
      some (optionNonZeroTy .isize false))
    (hSlot : Trusted.MirSemantics.getElem? l 3 =
      some (.immediate (some (.adtVal 1 (.tuple [.scalar sv]))))) :
    evalRvalueV2 bodyLocals l (entryMemoryWithCaller cm) (.nonZero .isize false)
        (.use (.copy ⟨3, [.downcast 1, .field 0 (.nonZero .isize false)]⟩)) =
      .ok (.scalar sv, l, entryMemoryWithCaller cm) := by
  unfold evalRvalueV2 evalOperandToSlotV2 readPlaceV2
  dsimp only
  rw [hTy, hSlot]
  rfl

/-- Runtime-checked `NonZero::<usize>::new` divisor safety theorem (zero path):
returns `None` cleanly without UB or panic when `dSv.bits.toNat = 0`. -/
theorem checkedDivUsizeViaNonZero_exec_zero (cm : CallerMemory)
    (lenSv dSv : ScalarVal)
    (hCM : validCallerMemory cm = true)
    (hLen : checkVal (.scalar lenSv) (.int .isize false) = true)
    (hD : checkVal (.scalar dSv) (.int .isize false) = true)
    (hZero : dSv.bits.toNat = 0) :
    PureStdlibResultV2 checkedDivUsizeViaNonZeroBody
      { args := [.scalar lenSv, .scalar dSv], callerMem := cm }
      (.optionVal none) := by
  have hChkArgs : checkArgsMatchV2 [.scalar lenSv, .scalar dSv]
      [.int .isize false, .int .isize false] = true := by
    unfold checkArgsMatchV2
    change checkVal (.scalar lenSv) (.int .isize false) &&
      (checkVal (.scalar dSv) (.int .isize false) && true) = true
    rw [hLen, hD]; rfl
  have hInit : initStateV2 (stdlibProg checkedDivUsizeViaNonZeroBody)
      { args := [.scalar lenSv, .scalar dSv], callerMem := cm } =
      .ok (stdlibState cm 0 0
        [.immediate none, .immediate (some (.scalar lenSv)),
         .immediate (some (.scalar dSv)), .immediate none, .immediate none,
         .immediate none, .immediate none, .immediate none]) :=
    stdlib_init_ok hCM rfl rfl rfl rfl rfl rfl rfl hChkArgs rfl rfl rfl rfl rfl
  apply pureStdlibResultV2_of_runs hInit
  have hCallNew : execCoreCallWithMemOutcome (entryMemoryWithCaller cm)
      (.nonZeroNew .isize false) [(.int .isize false, .scalar dSv)]
      (optionNonZeroTy .isize false) =
      .ok (.adtVal 0 (.tuple [])) (entryMemoryWithCaller cm) := by
    unfold execCoreCallWithMemOutcome execCoreContractOpOutcome
    dsimp only [optionNonZeroTy]
    rw [coreCall_nonZeroNew_zero (l := optionNonZeroLayout .isize false)
      (optionNonZeroTy_shape .isize false) rfl hD hZero]
    rfl
  apply runsV2_step (s' := stdlibState cm 1 0
    [.immediate none, .immediate (some (.scalar lenSv)),
     .immediate (some (.scalar dSv)),
     .immediate (some (.adtVal 0 (.tuple []))),
     .immediate none, .immediate none, .immediate none, .immediate none])
  · exact evalStepV2_coreCall_contract_ok
      (p := stdlibProg checkedDivUsizeViaNonZeroBody)
      (body := checkedDivUsizeViaNonZeroBody) (callers := [])
      rfl rfl rfl rfl rfl rfl rfl rfl hCallNew
      (stdlib_writePlaceV2_local_imm rfl rfl rfl)
  apply runsV2_step (s' := stdlibState cm 1 1
    [.immediate none, .immediate (some (.scalar lenSv)),
     .immediate (some (.scalar dSv)),
     .immediate (some (.adtVal 0 (.tuple []))),
     .immediate (some (.scalar ⟨.isize, true, BitVec.ofNat 128 0⟩)),
     .immediate none, .immediate none, .immediate none])
  · exact stdlib_assign_local_ok rfl rfl rfl
      (evalRvalueV2_discriminant_optNz_none _ _ cm rfl rfl)
      (stdlib_writePlaceDestV2_local_imm checkValV2_isize_zero_nz rfl rfl)
      rfl
  apply runsV2_step (s' := stdlibState cm 4 0
    [.immediate none, .immediate (some (.scalar lenSv)),
     .immediate (some (.scalar dSv)),
     .immediate (some (.adtVal 0 (.tuple []))),
     .immediate (some (.scalar ⟨.isize, true, BitVec.ofNat 128 0⟩)),
     .immediate none, .immediate none, .immediate none])
  · exact stdlib_switchInt_scalar_ok rfl rfl rfl rfl rfl
      (evalSwitchBranches_isize_zero_ne_one 2 4)
  apply runsV2_step (s' := stdlibState cm 4 1
    [.immediate (some (.optionVal none)), .immediate (some (.scalar lenSv)),
     .immediate (some (.scalar dSv)),
     .immediate (some (.adtVal 0 (.tuple []))),
     .immediate (some (.scalar ⟨.isize, true, BitVec.ofNat 128 0⟩)),
     .immediate none, .immediate none, .immediate none])
  · exact stdlib_assign_local_ok rfl rfl rfl
      (stdlib_evalRvalueV2_aggregateOption_none_ok rfl)
      (stdlib_writePlaceDestV2_local_imm rfl rfl rfl)
      rfl
  apply runsV2_done (out := .returned ⟨.optionVal none, cm⟩)
  · exact stdlib_return_ok hCM rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
  · rfl

/-- Runtime-checked `NonZero::<usize>::new` divisor safety theorem (nonzero
path): constructs `Some(NonZero(dSv))`, extracts `dSv` via `NonZero::get`, and
divides without UB or panic, returning
`Some(total_bytes / d)`. -/
theorem checkedDivUsizeViaNonZero_exec_nonzero (cm : CallerMemory)
    (lenSv dSv : ScalarVal)
    (hCM : validCallerMemory cm = true)
    (hLen : checkVal (.scalar lenSv) (.int .isize false) = true)
    (hD : checkVal (.scalar dSv) (.int .isize false) = true)
    (hNe : dSv.bits.toNat ≠ 0) :
    PureStdlibResultV2 checkedDivUsizeViaNonZeroBody
      { args := [.scalar lenSv, .scalar dSv], callerMem := cm }
      (.optionVal (some (.scalar (mkUint .isize
        (Nat.div (uintVal lenSv) (uintVal dSv)))))) := by
  have hNzValid : checkValV2 (.scalar dSv) (.nonZero .isize false) = true :=
    checkValV2_nonZero_iff.mpr ⟨hD, hNe⟩
  have hDPos : 0 < uintVal dSv := checkValV2_nonZero_uintVal_pos hNzValid
  have hChkArgs : checkArgsMatchV2 [.scalar lenSv, .scalar dSv]
      [.int .isize false, .int .isize false] = true := by
    unfold checkArgsMatchV2
    change checkVal (.scalar lenSv) (.int .isize false) &&
      (checkVal (.scalar dSv) (.int .isize false) && true) = true
    rw [hLen, hD]; rfl
  have hInit : initStateV2 (stdlibProg checkedDivUsizeViaNonZeroBody)
      { args := [.scalar lenSv, .scalar dSv], callerMem := cm } =
      .ok (stdlibState cm 0 0
        [.immediate none, .immediate (some (.scalar lenSv)),
         .immediate (some (.scalar dSv)), .immediate none, .immediate none,
         .immediate none, .immediate none, .immediate none]) :=
    stdlib_init_ok hCM rfl rfl rfl rfl rfl rfl rfl hChkArgs rfl rfl rfl rfl rfl
  apply pureStdlibResultV2_of_runs hInit
  have hCallNew : execCoreCallWithMemOutcome (entryMemoryWithCaller cm)
      (.nonZeroNew .isize false) [(.int .isize false, .scalar dSv)]
      (optionNonZeroTy .isize false) =
      .ok (.adtVal 1 (.tuple [.scalar dSv])) (entryMemoryWithCaller cm) := by
    unfold execCoreCallWithMemOutcome execCoreContractOpOutcome
    dsimp only [optionNonZeroTy]
    rw [coreCall_nonZeroNew_nonzero (l := optionNonZeroLayout .isize false)
      (optionNonZeroTy_shape .isize false) rfl hD hNe]
    rfl
  have hCallGet : execCoreCallWithMemOutcome (entryMemoryWithCaller cm)
      (.nonZeroGet .isize false) [(.nonZero .isize false, .scalar dSv)]
      (.int .isize false) =
      .ok (.scalar dSv) (entryMemoryWithCaller cm) := by
    unfold execCoreCallWithMemOutcome execCoreContractOpOutcome
    dsimp only
    rw [coreCall_nonZeroGet_ok hNzValid]
    rfl
  let qSv : ScalarVal := mkUint .isize (Nat.div (uintVal lenSv) (uintVal dSv))
  apply runsV2_step (s' := stdlibState cm 1 0
    [.immediate none, .immediate (some (.scalar lenSv)),
     .immediate (some (.scalar dSv)),
     .immediate (some (.adtVal 1 (.tuple [.scalar dSv]))),
     .immediate none, .immediate none, .immediate none, .immediate none])
  · exact evalStepV2_coreCall_contract_ok
      (p := stdlibProg checkedDivUsizeViaNonZeroBody)
      (body := checkedDivUsizeViaNonZeroBody) (callers := [])
      rfl rfl rfl rfl rfl rfl rfl rfl hCallNew
      (stdlib_writePlaceV2_local_imm (checkValV2_optionNonZero_some hNzValid)
        rfl rfl)
  apply runsV2_step (s' := stdlibState cm 1 1
    [.immediate none, .immediate (some (.scalar lenSv)),
     .immediate (some (.scalar dSv)),
     .immediate (some (.adtVal 1 (.tuple [.scalar dSv]))),
     .immediate (some (.scalar ⟨.isize, true, BitVec.ofNat 128 1⟩)),
     .immediate none, .immediate none, .immediate none])
  · exact stdlib_assign_local_ok rfl rfl rfl
      (evalRvalueV2_discriminant_optNz_some _ _ cm dSv rfl rfl)
      (stdlib_writePlaceDestV2_local_imm checkValV2_isize_one rfl rfl)
      rfl
  apply runsV2_step (s' := stdlibState cm 2 0
    [.immediate none, .immediate (some (.scalar lenSv)),
     .immediate (some (.scalar dSv)),
     .immediate (some (.adtVal 1 (.tuple [.scalar dSv]))),
     .immediate (some (.scalar ⟨.isize, true, BitVec.ofNat 128 1⟩)),
     .immediate none, .immediate none, .immediate none])
  · exact stdlib_switchInt_scalar_ok rfl rfl rfl rfl rfl
      (evalSwitchBranches_isize_one 2 4)
  apply runsV2_step (s' := stdlibState cm 2 1
    [.immediate none, .immediate (some (.scalar lenSv)),
     .immediate (some (.scalar dSv)),
     .immediate (some (.adtVal 1 (.tuple [.scalar dSv]))),
     .immediate (some (.scalar ⟨.isize, true, BitVec.ofNat 128 1⟩)),
     .immediate (some (.scalar dSv)), .immediate none, .immediate none])
  · exact stdlib_assign_local_ok rfl rfl rfl
      (evalRvalueV2_use_optNz_some_field _ _ cm dSv rfl rfl)
      (stdlib_writePlaceDestV2_local_imm hNzValid rfl rfl)
      rfl
  apply runsV2_step (s' := stdlibState cm 3 0
    [.immediate none, .immediate (some (.scalar lenSv)),
     .immediate (some (.scalar dSv)),
     .immediate (some (.adtVal 1 (.tuple [.scalar dSv]))),
     .immediate (some (.scalar ⟨.isize, true, BitVec.ofNat 128 1⟩)),
     .immediate (some (.scalar dSv)), .immediate (some (.scalar dSv)),
     .immediate none])
  · exact evalStepV2_coreCall_contract_ok
      (p := stdlibProg checkedDivUsizeViaNonZeroBody)
      (body := checkedDivUsizeViaNonZeroBody) (callers := [])
      rfl rfl rfl rfl rfl rfl rfl rfl hCallGet
      (stdlib_writePlaceV2_local_imm hD rfl rfl)
  apply runsV2_step (s' := stdlibState cm 3 1
    [.immediate none, .immediate (some (.scalar lenSv)),
     .immediate (some (.scalar dSv)),
     .immediate (some (.adtVal 1 (.tuple [.scalar dSv]))),
     .immediate (some (.scalar ⟨.isize, true, BitVec.ofNat 128 1⟩)),
     .immediate (some (.scalar dSv)), .immediate (some (.scalar dSv)),
     .immediate (some (.scalar qSv))])
  · exact stdlib_assign_local_ok rfl rfl rfl
      (stdlib_evalRvalueV2_binaryOp_ok (fun h => by cases h) rfl rfl
        (evalBinOp_uint_div_of_pos hLen hD hDPos))
      (stdlib_writePlaceDestV2_local_imm (checkValV2_mkUint .isize _) rfl rfl)
      rfl
  apply runsV2_step (s' := stdlibState cm 3 2
    [.immediate (some (.optionVal (some (.scalar qSv)))),
     .immediate (some (.scalar lenSv)), .immediate (some (.scalar dSv)),
     .immediate (some (.adtVal 1 (.tuple [.scalar dSv]))),
     .immediate (some (.scalar ⟨.isize, true, BitVec.ofNat 128 1⟩)),
     .immediate (some (.scalar dSv)), .immediate (some (.scalar dSv)),
     .immediate (some (.scalar qSv))])
  · exact stdlib_assign_local_ok rfl rfl rfl
      (stdlib_evalRvalueV2_aggregateOption_some_ok rfl rfl rfl
        (checkValV2_mkUint .isize _))
      (stdlib_writePlaceDestV2_local_imm
        (checkValV2_option_some (checkValV2_mkUint .isize _)) rfl rfl)
      rfl
  apply runsV2_done (out := .returned ⟨.optionVal (some (.scalar qSv)), cm⟩)
  · exact stdlib_return_ok hCM rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
  · rfl

end Anneal.Stdlib.NonZero

end
