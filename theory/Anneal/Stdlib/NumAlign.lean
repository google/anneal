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

namespace Anneal.Stdlib.NumAlign

open Trusted.MirAst Trusted.MirSemantics Anneal.InitLemmas Anneal.MirWp
open Anneal.Stdlib

/-!
# Verified Alignment & Overflowing Arithmetic (`Anneal.Stdlib.NumAlign`)

Pure specifications, algebraic laws, trusted `CoreContracts` bridges, and
zero-`CoreCallOp` Profile v2 MIR models covering unsigned alignment and
overflowing arithmetic across all six integer widths
(`u8`, `u16`, `u32`, `u64`, `u128`, `usize`):
- `is_multiple_of` (`CoreCallOp.numIsMultipleOf`)
- `next_multiple_of` (`CoreCallOp.numNextMultipleOf`) and `paddingNeeded`
- `div_ceil` (`CoreCallOp.numDivCeil`)
- `overflowing_add` (`CoreCallOp.numOverflowingAdd`)
- `overflowing_sub` (`CoreCallOp.numOverflowingSub`)
- `overflowing_mul` (`CoreCallOp.numOverflowingMul`)
- `alignPaddingInfoBody`: a `zerocopy`-style alignment and padding calculation
  combining `is_multiple_of`, `div_ceil`, `next_multiple_of`, and
  `overflowing_sub` in a single Profile v2 MIR body.

Every operational MIR body executes directly under Anneal's Profile v2
interpreter using only primitive MIR binary operations (`BinOp.rem`,
`BinOp.div`, `BinOp.eq`, `BinOp.lt`, `BinOp.add`, `BinOp.sub`,
`BinOp.addUnchecked`, `BinOp.addWithOverflow`, `BinOp.subWithOverflow`,
`BinOp.mulWithOverflow`), `Rvalue.aggregateTuple`, `SwitchInt`, `Goto`, and
`Return`, with zero trusted `CoreCallOp` axioms.

Gap: all operational MIR bodies in this module use synthetic
`anneal::stdlib_model::num_align::*` identities and by-value signatures rather
than captured sysroot `core::num` MIR; automated bridging to captured sysroot
`core` bodies is not yet implemented. In addition, the pure-MIR bodies for
`div_ceil`, `next_multiple_of`, and `alignPaddingInfoBody` fault with
`.undefined` on zero divisors or alignment overflow (witnessed by explicit UB
negative soundness theorems), whereas `CoreContracts` fails closed via
`corePanicTrap` (`FaultKind.unsupported`) on those branches; signed
`numOverflowing{Add,Sub,Mul}` (`s = true`) are verified separately in
`Anneal.Stdlib.SignedOverflow`.
-/

/-! ## Pure Specifications & Algebraic Laws -/

/-- Pure specification of `uN::is_multiple_of(n, rhs)`: returns `n == 0` when
`rhs = 0`, and `n mod rhs == 0` otherwise. -/
@[expose] def specIsMultipleOf (n rhs : Nat) : Bool :=
  if Nat.beq rhs 0 then Nat.beq n 0 else Nat.beq (Nat.mod n rhs) 0

/-- Pure mathematical specification of `uN::next_multiple_of(n, rhs)` over
`Nat` (returning `0` when `rhs = 0`). -/
@[expose] def specNextMultipleOf (n rhs : Nat) : Nat :=
  if Nat.beq rhs 0 then 0
  else
    let rem := Nat.mod n rhs
    if Nat.beq rem 0 then n else n + (rhs - rem)

/-- Padding bytes needed to advance `n` up to the next multiple of `rhs`:
`specNextMultipleOf n rhs - n`. -/
@[expose] def specPaddingNeeded (n rhs : Nat) : Nat :=
  specNextMultipleOf n rhs - n

/-- Pure mathematical specification of `uN::div_ceil(n, rhs)` over `Nat`
(returning `0` when `rhs = 0`). -/
@[expose] def specDivCeil (n rhs : Nat) : Nat :=
  if Nat.beq rhs 0 then 0
  else
    let d := Nat.div n rhs
    if Nat.blt 0 (Nat.mod n rhs) then d + 1 else d

/-- Pure specification of unsigned `uN::overflowing_add(a, b)` at width `w`:
`(wrapped_sum, overflowed)`. -/
@[expose] noncomputable def specOverflowingAdd (w : IntWidth) (a b : Nat) :
    Nat × Bool :=
  (Nat.mod (a + b) (uintMod w), Nat.ble (uintMod w) (a + b))

/-- Pure specification of unsigned `uN::overflowing_sub(a, b)` at width `w`:
`(wrapped_diff, borrowed)`. -/
@[expose] noncomputable def specOverflowingSub (w : IntWidth) (a b : Nat) :
    Nat × Bool :=
  (Nat.mod (Nat.mod a (uintMod w) + (uintMod w - Nat.mod b (uintMod w)))
     (uintMod w),
   Nat.blt a b)

/-- Pure specification of unsigned `uN::overflowing_mul(a, b)` at width `w`:
`(wrapped_prod, overflowed)`. -/
@[expose] noncomputable def specOverflowingMul (w : IntWidth) (a b : Nat) :
    Nat × Bool :=
  (Nat.mod (a * b) (uintMod w), Nat.ble (uintMod w) (a * b))

/-- Encode an overflowing `(Nat, Bool)` pair at unsigned width `w` as a
Profile v2 `.tuple [.scalar (mkUint w p.1), .bool p.2]` value. -/
@[expose] noncomputable def overflowingPairVal (w : IntWidth)
    (p : Nat × Bool) : Val :=
  .tuple [.scalar (mkUint w p.1), .bool p.2]

private theorem uintMod_eq_pow_bitWidth (w : IntWidth) :
    uintMod w = Nat.pow 2 w.bitWidth := by
  cases w <;> rfl

private theorem one_lt_uintMod (w : IntWidth) : 1 < uintMod w := by
  cases w <;> decide

private theorem nat_beq_zero_false_of_pos {a : Nat} (ha : 0 < a) :
    Nat.beq a 0 = false := by
  cases a with
  | zero => nomatch ha
  | succ _ => rfl

private theorem nat_mod_one (n : Nat) : Nat.mod n 1 = 0 :=
  Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ (nat_mod_lt n Nat.zero_lt_one))

private theorem nat_ble_eq_decide_le (a b : Nat) :
    Nat.ble a b = decide (a ≤ b) := by
  cases h : Nat.ble a b with
  | true => exact (decide_eq_true ((nat_ble_iff a b).mp h)).symm
  | false =>
    exact (decide_eq_false (Nat.not_le_of_gt ((nat_ble_false_iff a b).mp h))).symm

private theorem nat_blt_eq_decide_lt (a b : Nat) :
    Nat.blt a b = decide (a < b) := by
  cases h : Nat.blt a b with
  | true => exact (decide_eq_true ((nat_blt_iff a b).mp h)).symm
  | false =>
    exact (decide_eq_false (Nat.not_lt_of_ge ((nat_blt_false_iff a b).mp h))).symm

private theorem nat_wrapping_sub_of_le (w : IntWidth) {a b : Nat}
    (ha : a < uintMod w) (hle : b ≤ a) :
    Nat.mod (a + (uintMod w - b)) (uintMod w) = a - b := by
  have hb : b < uintMod w := Nat.lt_of_le_of_lt hle ha
  have hSplit : a + (uintMod w - b) = (a - b) + uintMod w := by
    have h1 := congrArg (fun k => k + (uintMod w - b)) (Nat.sub_add_cancel hle)
    rw [Nat.add_assoc, Nat.add_sub_of_le (Nat.le_of_lt hb)] at h1
    exact h1.symm
  rw [hSplit, nat_add_mod_self_right]
  exact nat_mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.sub_le a b) ha)

/-! ### `is_multiple_of` Algebraic Laws -/

/-- `is_multiple_of(n, 0)` equals `n == 0`. -/
theorem specIsMultipleOf_zero_right (n : Nat) :
    specIsMultipleOf n 0 = Nat.beq n 0 := rfl

/-- `0` is a multiple of `0`. -/
theorem specIsMultipleOf_zero_zero : specIsMultipleOf 0 0 = true := rfl

/-- `0` is a multiple of every `a : Nat`. -/
theorem specIsMultipleOf_zero_left (a : Nat) :
    specIsMultipleOf 0 a = true := by
  cases a with
  | zero => rfl
  | succ a' =>
    unfold specIsMultipleOf
    rw [nat_zero_mod (a' + 1)]
    rfl

/-- Every `n : Nat` is a multiple of `1`. -/
theorem specIsMultipleOf_one (n : Nat) : specIsMultipleOf n 1 = true := by
  unfold specIsMultipleOf
  rw [nat_mod_one n]
  rfl

/-- Every `a : Nat` is a multiple of itself. -/
theorem specIsMultipleOf_self (a : Nat) : specIsMultipleOf a a = true := by
  cases a with
  | zero => rfl
  | succ a' =>
    unfold specIsMultipleOf
    rw [nat_mod_self (a' + 1)]
    rfl

/-- `specIsMultipleOf n a` coincides with `Nat.beq (Nat.mod n a) 0` for all
`n, a : Nat` (including `a = 0` since `Nat.mod n 0 = n`). -/
theorem specIsMultipleOf_eq_mod_zero (n a : Nat) :
    specIsMultipleOf n a = Nat.beq (Nat.mod n a) 0 := by
  cases a with
  | zero =>
    unfold specIsMultipleOf
    rw [nat_mod_zero n]
    rfl
  | succ _ => rfl

/-- `specIsMultipleOf n a = true` iff `Nat.mod n a = 0`. -/
theorem specIsMultipleOf_iff_mod_zero (n a : Nat) :
    specIsMultipleOf n a = true ↔ Nat.mod n a = 0 := by
  rw [specIsMultipleOf_eq_mod_zero n a]
  exact nat_beq_iff (Nat.mod n a) 0

/-- `specIsMultipleOf n a = true` iff `a` divides `n` (`Dvd.dvd a n`),
holding uniformly for all `n, a : Nat` including `a = 0`. -/
theorem specIsMultipleOf_iff_dvd (n a : Nat) :
    specIsMultipleOf n a = true ↔ Dvd.dvd a n := by
  rw [specIsMultipleOf_iff_mod_zero n a]
  constructor
  · intro hMod
    exact nat_dvd_of_mod_eq_zero hMod
  · intro hDvd
    cases hDvd with
    | intro k hk =>
      rw [hk]
      exact nat_mul_mod_right a k

/-- Every product `a * k` is a multiple of `a`. -/
theorem specIsMultipleOf_mul_right (a k : Nat) :
    specIsMultipleOf (a * k) a = true :=
  (specIsMultipleOf_iff_dvd (a * k) a).mpr (nat_dvd_mul_right a k)

/-- Multiples of `a` are closed under addition. -/
theorem specIsMultipleOf_add {a m n : Nat}
    (hm : specIsMultipleOf m a = true) (hn : specIsMultipleOf n a = true) :
    specIsMultipleOf (m + n) a = true :=
  (specIsMultipleOf_iff_dvd (m + n) a).mpr
    (nat_dvd_add ((specIsMultipleOf_iff_dvd m a).mp hm)
      ((specIsMultipleOf_iff_dvd n a).mp hn))

/-! ### `next_multiple_of`, `paddingNeeded`, and `div_ceil` Algebraic Laws -/

/-- `specNextMultipleOf n 0 = 0` (the total default for the zero-divisor case,
which traps in `CoreContracts`). -/
theorem specNextMultipleOf_zero_right (n : Nat) :
    specNextMultipleOf n 0 = 0 := rfl

/-- `specDivCeil n 0 = 0` (the total default for the zero-divisor case, which
traps in `CoreContracts`). -/
theorem specDivCeil_zero_right (n : Nat) : specDivCeil n 0 = 0 := rfl

/-- `specDivCeil 0 a = 0` for every `a : Nat`. -/
theorem specDivCeil_zero_left (a : Nat) : specDivCeil 0 a = 0 := by
  cases a with
  | zero => rfl
  | succ a' =>
    unfold specDivCeil
    dsimp only
    rw [nat_zero_div (a' + 1), nat_zero_mod (a' + 1)]
    rfl

/-- `specDivCeil n 1 = n` for every `n : Nat`. -/
theorem specDivCeil_one (n : Nat) : specDivCeil n 1 = n := by
  unfold specDivCeil
  dsimp only
  rw [nat_div_one n, nat_mod_one n]
  rfl

/-- `specDivCeil n a` equals `Nat.div (n + a - 1) a` whenever `0 < a`. -/
theorem specDivCeil_eq_add_sub_div (n : Nat) {a : Nat} (ha : 0 < a) :
    specDivCeil n a = Nat.div (n + a - 1) a := by
  unfold specDivCeil
  rw [nat_beq_zero_false_of_pos ha]
  dsimp only
  exact nat_divCeil_rem_eq_add_sub_div ha

/-- Fundamental `zerocopy` coupling identity: for every `0 < a`,
`specNextMultipleOf n a = specDivCeil n a * a`. -/
theorem specNextMultipleOf_eq_divCeil_mul (n : Nat) {a : Nat} (ha : 0 < a) :
    specNextMultipleOf n a = specDivCeil n a * a := by
  have hNe0 : Nat.beq a 0 = false := nat_beq_zero_false_of_pos ha
  unfold specNextMultipleOf specDivCeil
  rw [hNe0]
  dsimp only
  have hDecomp : a * Nat.div n a + Nat.mod n a = n := nat_div_add_mod n a
  have hRemLt : Nat.mod n a < a := nat_mod_lt n ha
  cases hRem : Nat.mod n a with
  | zero =>
    rw [hRem, Nat.add_zero] at hDecomp
    change n = Nat.div n a * a
    rw [Nat.mul_comm]
    exact hDecomp.symm
  | succ r' =>
    rw [hRem] at hDecomp hRemLt
    have hRemLe : r' + 1 ≤ a := Nat.le_of_lt hRemLt
    change n + (a - (r' + 1)) = (Nat.div n a + 1) * a
    have hSum : a * Nat.div n a + (r' + 1) + (a - (r' + 1)) =
        (Nat.div n a + 1) * a := by
      rw [Nat.add_assoc, Nat.add_sub_of_le hRemLe, ← Nat.mul_succ,
        Nat.mul_comm]
    rw [hDecomp] at hSum
    exact hSum

/-- Fixed-point law: if `n` is already a multiple of `a` (`0 < a`), then
`specNextMultipleOf n a = n`. -/
theorem specNextMultipleOf_of_isMultipleOf {n a : Nat} (ha : 0 < a)
    (hMul : specIsMultipleOf n a = true) :
    specNextMultipleOf n a = n := by
  have hMod : Nat.mod n a = 0 := (specIsMultipleOf_iff_mod_zero n a).mp hMul
  unfold specNextMultipleOf
  rw [nat_beq_zero_false_of_pos ha]
  dsimp only
  rw [hMod]
  rfl

/-- `specNextMultipleOf 0 a = 0` whenever `0 < a`. -/
theorem specNextMultipleOf_zero_left {a : Nat} (ha : 0 < a) :
    specNextMultipleOf 0 a = 0 :=
  specNextMultipleOf_of_isMultipleOf ha (specIsMultipleOf_zero_left a)

/-- `specNextMultipleOf n 1 = n` for every `n : Nat`. -/
theorem specNextMultipleOf_one (n : Nat) : specNextMultipleOf n 1 = n :=
  specNextMultipleOf_of_isMultipleOf Nat.zero_lt_one (specIsMultipleOf_one n)

/-- Lower bound: `n ≤ specNextMultipleOf n a` whenever `0 < a`. -/
theorem specNextMultipleOf_ge (n : Nat) {a : Nat} (ha : 0 < a) :
    n ≤ specNextMultipleOf n a := by
  unfold specNextMultipleOf
  rw [nat_beq_zero_false_of_pos ha]
  dsimp only
  cases Nat.beq (Nat.mod n a) 0 with
  | true => exact Nat.le_refl n
  | false => exact Nat.le_add_right n (a - Nat.mod n a)

/-- Strict upper bound: `specNextMultipleOf n a < n + a` whenever `0 < a`. -/
theorem specNextMultipleOf_lt_add (n : Nat) {a : Nat} (ha : 0 < a) :
    specNextMultipleOf n a < n + a := by
  unfold specNextMultipleOf
  rw [nat_beq_zero_false_of_pos ha]
  dsimp only
  cases Nat.mod n a with
  | zero =>
    change n < n + a
    exact Nat.lt_add_of_pos_right ha
  | succ r' =>
    change n + (a - (r' + 1)) < n + a
    exact Nat.add_lt_add_left (Nat.sub_lt ha (Nat.zero_lt_succ r')) n

/-- Alignment divisibility: `specNextMultipleOf n a` is always a multiple of
`a` (`0 < a`). -/
theorem specNextMultipleOf_isMultipleOf (n : Nat) {a : Nat} (ha : 0 < a) :
    specIsMultipleOf (specNextMultipleOf n a) a = true := by
  rw [specNextMultipleOf_eq_divCeil_mul n ha, Nat.mul_comm]
  exact specIsMultipleOf_mul_right a (specDivCeil n a)

/-- Divisibility form: `Dvd.dvd a (specNextMultipleOf n a)` whenever `0 < a`.
-/
theorem specNextMultipleOf_dvd (n : Nat) {a : Nat} (ha : 0 < a) :
    Dvd.dvd a (specNextMultipleOf n a) :=
  (specIsMultipleOf_iff_dvd _ a).mp (specNextMultipleOf_isMultipleOf n ha)

/-- Idempotence of `next_multiple_of`: applying `specNextMultipleOf _ a` twice
equals applying it once whenever `0 < a`. -/
theorem specNextMultipleOf_idem (n : Nat) {a : Nat} (ha : 0 < a) :
    specNextMultipleOf (specNextMultipleOf n a) a = specNextMultipleOf n a :=
  specNextMultipleOf_of_isMultipleOf ha (specNextMultipleOf_isMultipleOf n ha)

/-- Fixed-point characterization: `specNextMultipleOf n a = n` iff
`specIsMultipleOf n a = true` (`0 < a`). -/
theorem specNextMultipleOf_fixed_iff (n : Nat) {a : Nat} (ha : 0 < a) :
    specNextMultipleOf n a = n ↔ specIsMultipleOf n a = true := by
  constructor
  · intro hFix
    have hMul := specNextMultipleOf_isMultipleOf n ha
    rw [hFix] at hMul
    exact hMul
  · exact specNextMultipleOf_of_isMultipleOf ha

/-- Minimality: `specNextMultipleOf n a` is the least multiple of `a` that is
at least `n` (`0 < a`). -/
theorem specNextMultipleOf_minimal {n a m : Nat} (ha : 0 < a)
    (hLe : n ≤ m) (hMul : specIsMultipleOf m a = true) :
    specNextMultipleOf n a ≤ m := by
  have hDvd : Dvd.dvd a m := (specIsMultipleOf_iff_dvd m a).mp hMul
  cases hDvd with
  | intro k hk =>
    unfold specNextMultipleOf
    rw [nat_beq_zero_false_of_pos ha]
    dsimp only
    have hDecomp : a * Nat.div n a + Nat.mod n a = n := nat_div_add_mod n a
    have hRemLt : Nat.mod n a < a := nat_mod_lt n ha
    cases hRem : Nat.mod n a with
    | zero =>
      change n ≤ m
      exact hLe
    | succ r' =>
      rw [hRem] at hDecomp hRemLt
      have hRemLe : r' + 1 ≤ a := Nat.le_of_lt hRemLt
      have hEq : n + (a - (r' + 1)) = a * (Nat.div n a + 1) := by
        have hEq0 : a * Nat.div n a + (r' + 1) + (a - (r' + 1)) =
            a * (Nat.div n a + 1) := by
          rw [Nat.add_assoc, Nat.add_sub_of_le hRemLe, ← Nat.mul_succ]
        rw [hDecomp] at hEq0
        exact hEq0
      change n + (a - (r' + 1)) ≤ m
      rw [hEq, hk]
      cases Nat.lt_or_ge (Nat.div n a) k with
      | inl hQLtK =>
        exact Nat.mul_le_mul_left a (Nat.succ_le_of_lt hQLtK)
      | inr hKLeQ =>
        have hMLe : a * k ≤ a * Nat.div n a := Nat.mul_le_mul_left a hKLeQ
        have hLtN : a * Nat.div n a < n := by
          have h1 : a * Nat.div n a < a * Nat.div n a + (r' + 1) :=
            Nat.lt_add_of_pos_right (Nat.zero_lt_succ r')
          rw [hDecomp] at h1
          exact h1
        rw [hk] at hLe
        exact False.elim (Nat.not_lt_of_ge hLe (Nat.lt_of_le_of_lt hMLe hLtN))

/-- Monotonicity of `specNextMultipleOf` in its first argument (`0 < a`). -/
theorem specNextMultipleOf_mono {m n a : Nat} (ha : 0 < a) (hLe : m ≤ n) :
    specNextMultipleOf m a ≤ specNextMultipleOf n a :=
  specNextMultipleOf_minimal ha
    (Nat.le_trans hLe (specNextMultipleOf_ge n ha))
    (specNextMultipleOf_isMultipleOf n ha)

/-- `n + specPaddingNeeded n a = specNextMultipleOf n a` whenever `0 < a`. -/
theorem specPaddingNeeded_add_self (n : Nat) {a : Nat} (ha : 0 < a) :
    n + specPaddingNeeded n a = specNextMultipleOf n a :=
  Nat.add_sub_of_le (specNextMultipleOf_ge n ha)

/-- `zerocopy` padding bound: `specPaddingNeeded n a < a` whenever `0 < a`. -/
theorem specPaddingNeeded_lt (n : Nat) {a : Nat} (ha : 0 < a) :
    specPaddingNeeded n a < a := by
  have hSum : n + specPaddingNeeded n a < n + a := by
    rw [specPaddingNeeded_add_self n ha]
    exact specNextMultipleOf_lt_add n ha
  exact nat_lt_of_add_lt_add_left hSum

/-- `specPaddingNeeded n a = 0` iff `n` is already a multiple of `a`
(`0 < a`). -/
theorem specPaddingNeeded_eq_zero_iff (n : Nat) {a : Nat} (ha : 0 < a) :
    specPaddingNeeded n a = 0 ↔ specIsMultipleOf n a = true := by
  constructor
  · intro hZero
    have hFix : specNextMultipleOf n a = n := by
      have hSum := specPaddingNeeded_add_self n ha
      rw [hZero, Nat.add_zero] at hSum
      exact hSum.symm
    exact (specNextMultipleOf_fixed_iff n ha).mp hFix
  · intro hMul
    unfold specPaddingNeeded
    rw [specNextMultipleOf_of_isMultipleOf ha hMul, Nat.sub_self]

/-- Ceiling-division covering bound: `n ≤ specDivCeil n a * a` whenever
`0 < a`. -/
theorem specDivCeil_mul_ge (n : Nat) {a : Nat} (ha : 0 < a) :
    n ≤ specDivCeil n a * a := by
  rw [← specNextMultipleOf_eq_divCeil_mul n ha]
  exact specNextMultipleOf_ge n ha

/-- Ceiling-division strict upper bound: `specDivCeil n a * a < n + a`
whenever `0 < a`. -/
theorem specDivCeil_mul_lt_add (n : Nat) {a : Nat} (ha : 0 < a) :
    specDivCeil n a * a < n + a := by
  rw [← specNextMultipleOf_eq_divCeil_mul n ha]
  exact specNextMultipleOf_lt_add n ha

/-- `specDivCeil n a ≤ n` whenever `0 < a`. -/
theorem specDivCeil_le_self (n : Nat) {a : Nat} (ha : 0 < a) :
    specDivCeil n a ≤ n := by
  rw [specDivCeil_eq_add_sub_div n ha]
  cases n with
  | zero =>
    rw [Nat.zero_add, nat_div_eq_of_lt (Nat.sub_lt ha (Nat.zero_lt_succ 0))]
    exact Nat.le_refl 0
  | succ m =>
    change HDiv.hDiv (m + 1 + a - 1) a ≤ m + 1
    have hEq : m + 1 + a - 1 = m + a := by
      rw [Nat.add_right_comm, Nat.add_sub_cancel]
    rw [hEq, Nat.add_div_right m ha]
    exact Nat.succ_le_succ (Nat.div_le_self m a)

/-- Exact cancellation: `specDivCeil (a * k) a = k` whenever `0 < a`. -/
theorem specDivCeil_mul_eq {a : Nat} (ha : 0 < a) (k : Nat) :
    specDivCeil (a * k) a = k := by
  unfold specDivCeil
  rw [nat_beq_zero_false_of_pos ha]
  dsimp only
  rw [nat_mul_mod_right a k, nat_mul_div_cancel_left k ha]
  rfl

/-- Galois-connection law for ceiling division: `specDivCeil n a ≤ k` iff
`n ≤ k * a` (`0 < a`). -/
theorem specDivCeil_le_iff {n a k : Nat} (ha : 0 < a) :
    specDivCeil n a ≤ k ↔ n ≤ k * a := by
  constructor
  · intro hLe
    exact Nat.le_trans (specDivCeil_mul_ge n ha) (Nat.mul_le_mul_right a hLe)
  · intro hLe
    have hMul : specIsMultipleOf (k * a) a = true := by
      rw [Nat.mul_comm]
      exact specIsMultipleOf_mul_right a k
    have hMin : specNextMultipleOf n a ≤ k * a :=
      specNextMultipleOf_minimal ha hLe hMul
    rw [specNextMultipleOf_eq_divCeil_mul n ha] at hMin
    cases Nat.lt_or_ge k (specDivCeil n a) with
    | inr hGe => exact hGe
    | inl hLt =>
      have hStep : (k + 1) * a ≤ specDivCeil n a * a :=
        Nat.mul_le_mul_right a (Nat.succ_le_of_lt hLt)
      have hStrict : k * a < (k + 1) * a := by
        rw [Nat.succ_mul]
        exact Nat.lt_add_of_pos_right ha
      exact False.elim
        (Nat.not_lt_of_ge hMin (Nat.lt_of_lt_of_le hStrict hStep))

/-- Monotonicity of `specDivCeil` in its dividend (`0 < a`). -/
theorem specDivCeil_mono_left {m n a : Nat} (ha : 0 < a) (hLe : m ≤ n) :
    specDivCeil m a ≤ specDivCeil n a :=
  (specDivCeil_le_iff ha).mpr (Nat.le_trans hLe (specDivCeil_mul_ge n ha))

/-! ### `overflowing_{add, sub, mul}` Algebraic Laws -/

/-- The wrapped sum of `specOverflowingAdd` lies strictly below `uintMod w`. -/
theorem specOverflowingAdd_fst_lt (w : IntWidth) (a b : Nat) :
    (specOverflowingAdd w a b).1 < uintMod w :=
  nat_mod_lt (a + b) (uintMod_pos w)

/-- `specOverflowingAdd` is commutative. -/
theorem specOverflowingAdd_comm (w : IntWidth) (a b : Nat) :
    specOverflowingAdd w a b = specOverflowingAdd w b a := by
  unfold specOverflowingAdd
  rw [Nat.add_comm a b]

/-- `specOverflowingAdd` overflow flag holds iff `uintMod w ≤ a + b`. -/
theorem specOverflowingAdd_snd_iff (w : IntWidth) (a b : Nat) :
    (specOverflowingAdd w a b).2 = true ↔ uintMod w ≤ a + b :=
  nat_ble_iff (uintMod w) (a + b)

/-- Non-overflowing case of `specOverflowingAdd`. -/
theorem specOverflowingAdd_no_overflow (w : IntWidth) {a b : Nat}
    (h : a + b < uintMod w) :
    specOverflowingAdd w a b = (a + b, false) := by
  unfold specOverflowingAdd
  rw [nat_mod_eq_of_lt h, (nat_ble_false_iff (uintMod w) (a + b)).mpr h]

/-- Overflowing case of `specOverflowingAdd` for `a, b < uintMod w`. -/
theorem specOverflowingAdd_overflow (w : IntWidth) {a b : Nat}
    (ha : a < uintMod w) (hb : b < uintMod w) (hGe : uintMod w ≤ a + b) :
    specOverflowingAdd w a b = (a + b - uintMod w, true) := by
  unfold specOverflowingAdd
  rw [(nat_ble_iff (uintMod w) (a + b)).mpr hGe]
  have hSumLt : a + b < uintMod w + uintMod w := Nat.add_lt_add ha hb
  have hSubLt : a + b - uintMod w < uintMod w := by
    have h1 := Nat.sub_lt_sub_right hGe hSumLt
    rw [Nat.add_sub_cancel] at h1
    exact h1
  have hMod : Nat.mod (a + b) (uintMod w) = a + b - uintMod w := by
    have hSplit : (a + b - uintMod w) + uintMod w = a + b :=
      Nat.sub_add_cancel hGe
    have h1 : Nat.mod ((a + b - uintMod w) + uintMod w) (uintMod w) =
        a + b - uintMod w := by
      rw [nat_add_mod_self_right, nat_mod_eq_of_lt hSubLt]
    rw [hSplit] at h1
    exact h1
  rw [hMod]

/-- Exact wrap + carry reconstruction law for `specOverflowingAdd`. -/
theorem specOverflowingAdd_reconstruct (w : IntWidth) {a b : Nat}
    (ha : a < uintMod w) (hb : b < uintMod w) :
    (specOverflowingAdd w a b).1 +
      (if (specOverflowingAdd w a b).2 then uintMod w else 0) = a + b := by
  cases Nat.lt_or_ge (a + b) (uintMod w) with
  | inl hLt =>
    rw [specOverflowingAdd_no_overflow w hLt]
    dsimp only
    exact Nat.add_zero (a + b)
  | inr hGe =>
    rw [specOverflowingAdd_overflow w ha hb hGe]
    dsimp only
    exact Nat.sub_add_cancel hGe

/-- The wrapped difference of `specOverflowingSub` lies strictly below
`uintMod w`. -/
theorem specOverflowingSub_fst_lt (w : IntWidth) (a b : Nat) :
    (specOverflowingSub w a b).1 < uintMod w :=
  nat_mod_lt _ (uintMod_pos w)

/-- `specOverflowingSub` borrow flag holds iff `a < b`. -/
theorem specOverflowingSub_snd_iff (w : IntWidth) (a b : Nat) :
    (specOverflowingSub w a b).2 = true ↔ a < b :=
  nat_blt_iff a b

/-- Non-underflowing case of `specOverflowingSub`. -/
theorem specOverflowingSub_no_overflow (w : IntWidth) {a b : Nat}
    (ha : a < uintMod w) (hLe : b ≤ a) :
    specOverflowingSub w a b = (a - b, false) := by
  have hb : b < uintMod w := Nat.lt_of_le_of_lt hLe ha
  unfold specOverflowingSub
  rw [nat_mod_eq_of_lt ha, nat_mod_eq_of_lt hb,
    nat_wrapping_sub_of_le w ha hLe, (nat_blt_false_iff a b).mpr hLe]

/-- Underflowing case of `specOverflowingSub` for `a < b < uintMod w`. -/
theorem specOverflowingSub_overflow (w : IntWidth) {a b : Nat}
    (hb : b < uintMod w) (hLt : a < b) :
    specOverflowingSub w a b = (uintMod w - (b - a), true) := by
  have ha : a < uintMod w := Nat.lt_trans hLt hb
  unfold specOverflowingSub
  rw [nat_mod_eq_of_lt ha, nat_mod_eq_of_lt hb, (nat_blt_iff a b).mpr hLt]
  have hDiffPos : 0 < b - a := Nat.sub_pos_of_lt hLt
  have hEq : a + (uintMod w - b) = uintMod w - (b - a) := by
    have hSum : (b - a) + (a + (uintMod w - b)) = uintMod w := by
      rw [← Nat.add_assoc, Nat.sub_add_cancel (Nat.le_of_lt hLt),
        Nat.add_sub_of_le (Nat.le_of_lt hb)]
    have hSub := congrArg (fun k => k - (b - a)) hSum
    rw [Nat.add_comm (b - a), Nat.add_sub_cancel] at hSub
    exact hSub
  rw [hEq, nat_mod_eq_of_lt (Nat.sub_lt (uintMod_pos w) hDiffPos)]

/-- `specOverflowingSub w a a = (0, false)` for every `a : Nat`. -/
theorem specOverflowingSub_self (w : IntWidth) (a : Nat) :
    specOverflowingSub w a a = (0, false) := by
  unfold specOverflowingSub
  have hLe : Nat.mod a (uintMod w) ≤ uintMod w :=
    Nat.le_of_lt (nat_mod_lt a (uintMod_pos w))
  rw [Nat.add_sub_of_le hLe, nat_mod_self,
    (nat_blt_false_iff a a).mpr (Nat.le_refl a)]

/-- Exact wrap + borrow reconstruction law for `specOverflowingSub`. -/
theorem specOverflowingSub_reconstruct (w : IntWidth) {a b : Nat}
    (ha : a < uintMod w) (hb : b < uintMod w) :
    (specOverflowingSub w a b).1 + b =
      a + (if (specOverflowingSub w a b).2 then uintMod w else 0) := by
  cases Nat.lt_or_ge a b with
  | inl hLt =>
    rw [specOverflowingSub_overflow w hb hLt]
    dsimp only
    have hDiffLe : b - a ≤ uintMod w :=
      Nat.le_of_lt (Nat.lt_of_le_of_lt (Nat.sub_le b a) hb)
    have h1 : uintMod w - (b - a) + b =
        (uintMod w - (b - a) + (b - a)) + a := by
      rw [Nat.add_assoc, Nat.sub_add_cancel (Nat.le_of_lt hLt)]
    rw [h1, Nat.sub_add_cancel hDiffLe, Nat.add_comm]
    rw [show (if (true : Bool) = true then uintMod w else 0) = uintMod w from rfl]
  | inr hGe =>
    rw [specOverflowingSub_no_overflow w ha hGe]
    dsimp only
    rw [Nat.sub_add_cancel hGe,
      show (if (false : Bool) = true then uintMod w else 0) = 0 from rfl,
      Nat.add_zero]

/-- `zerocopy` padding-subtraction bridge: `next_multiple_of(n, a)` minus `n`
via `overflowing_sub` never borrows and yields `specPaddingNeeded n a`. -/
theorem specOverflowingSub_nextMultipleOf (w : IntWidth) {n a : Nat}
    (ha : 0 < a) (hFit : specNextMultipleOf n a < uintMod w) :
    specOverflowingSub w (specNextMultipleOf n a) n =
      (specPaddingNeeded n a, false) :=
  specOverflowingSub_no_overflow w hFit (specNextMultipleOf_ge n ha)

/-- The wrapped product of `specOverflowingMul` lies strictly below
`uintMod w`. -/
theorem specOverflowingMul_fst_lt (w : IntWidth) (a b : Nat) :
    (specOverflowingMul w a b).1 < uintMod w :=
  nat_mod_lt (a * b) (uintMod_pos w)

/-- `specOverflowingMul` is commutative. -/
theorem specOverflowingMul_comm (w : IntWidth) (a b : Nat) :
    specOverflowingMul w a b = specOverflowingMul w b a := by
  unfold specOverflowingMul
  rw [Nat.mul_comm a b]

/-- `specOverflowingMul` overflow flag holds iff `uintMod w ≤ a * b`. -/
theorem specOverflowingMul_snd_iff (w : IntWidth) (a b : Nat) :
    (specOverflowingMul w a b).2 = true ↔ uintMod w ≤ a * b :=
  nat_ble_iff (uintMod w) (a * b)

/-- Non-overflowing case of `specOverflowingMul`. -/
theorem specOverflowingMul_no_overflow (w : IntWidth) {a b : Nat}
    (h : a * b < uintMod w) :
    specOverflowingMul w a b = (a * b, false) := by
  unfold specOverflowingMul
  rw [nat_mod_eq_of_lt h, (nat_ble_false_iff (uintMod w) (a * b)).mpr h]

/-- Multiplying `0` on the left yields `(0, false)`. -/
theorem specOverflowingMul_zero_left (w : IntWidth) (b : Nat) :
    specOverflowingMul w 0 b = (0, false) := by
  unfold specOverflowingMul
  rw [Nat.zero_mul, nat_zero_mod,
    (nat_ble_false_iff (uintMod w) 0).mpr (uintMod_pos w)]

/-- Multiplying `0` on the right yields `(0, false)`. -/
theorem specOverflowingMul_zero_right (w : IntWidth) (a : Nat) :
    specOverflowingMul w a 0 = (0, false) := by
  rw [specOverflowingMul_comm]
  exact specOverflowingMul_zero_left w a

/-- Multiplying by `1` on the right preserves any `a < uintMod w` without
overflow. -/
theorem specOverflowingMul_one_right (w : IntWidth) {a : Nat}
    (ha : a < uintMod w) :
    specOverflowingMul w a 1 = (a, false) := by
  have hMul : a * 1 < uintMod w := by rw [Nat.mul_one]; exact ha
  rw [specOverflowingMul_no_overflow w hMul, Nat.mul_one]

/-- `zerocopy` block-size bridge: `div_ceil(n, a).overflowing_mul(a)` never
overflows when `specNextMultipleOf n a < uintMod w` and recovers
`specNextMultipleOf n a`. -/
theorem specOverflowingMul_divCeil (w : IntWidth) {n a : Nat}
    (ha : 0 < a) (hFit : specNextMultipleOf n a < uintMod w) :
    specOverflowingMul w (specDivCeil n a) a =
      (specNextMultipleOf n a, false) := by
  have hProd : specDivCeil n a * a = specNextMultipleOf n a :=
    (specNextMultipleOf_eq_divCeil_mul n ha).symm
  have hLt : specDivCeil n a * a < uintMod w := by rw [hProd]; exact hFit
  rw [specOverflowingMul_no_overflow w hLt, hProd]

/-! ## Trusted `CoreContracts` Bridges -/

private theorem bv128_bne_self_false (x : BitVec 128) : (x != x) = false := by
  unfold bne
  rw [beq_self_eq_true]
  rfl

private theorem mkUint_eq_ofNat_of_lt {w : IntWidth} {n : Nat}
    (h : n < uintMod w) :
    mkUint w n = ⟨w, false, BitVec.ofNat 128 n⟩ := by
  unfold mkUint
  rw [stdlib_truncateBits_ofNat_of_lt h]

private theorem unsigned_nat_overflow_decide_eq_ble (w : IntWidth) (n : Nat) :
    decide (Int.ofNat n < 0 ∨ Int.ofNat n ≥ Int.ofNat (uintMod w)) =
      Nat.ble (uintMod w) n := by
  cases Nat.lt_or_ge n (uintMod w) with
  | inl hLt =>
    rw [(nat_ble_false_iff (uintMod w) n).mpr hLt]
    apply decide_eq_false
    intro hOr
    cases hOr with
    | inl h0 => exact int_not_lt_of_ge (int_ofNat_zero_le n) h0
    | inr hGe =>
      exact Nat.not_le_of_gt hLt ((int_ofNat_le_iff (uintMod w) n).mp hGe)
  | inr hGe =>
    rw [(nat_ble_iff (uintMod w) n).mpr hGe]
    exact decide_eq_true (Or.inr ((int_ofNat_le_iff (uintMod w) n).mpr hGe))

private theorem intHostOverflow_unsigned_or_lossy (w : IntWidth) (v : Int) :
    (intHostOverflow false v ||
      (truncateBits w (bvOfInt 128 v) != bvOfInt 128 v)) =
      decide (v < 0 ∨ v ≥ Int.ofNat (uintMod w)) := by
  unfold intHostOverflow
  exact unsigned_overflow_flag_eq w v

private theorem truncateBits_bvOfInt_ofNat_eq (w : IntWidth) (n : Nat) :
    truncateBits w (bvOfInt 128 (Int.ofNat n)) =
      truncateBits w (BitVec.ofNat 128 (Nat.mod n (uintMod w))) := by
  apply bitVec_eq_of_toNat_eq
  rw [toNat_truncateBits, toNat_truncateBits]
  have hBv : (bvOfInt 128 (Int.ofNat n)).toNat = Nat.mod n (Nat.pow 2 128) := by
    unfold bvOfInt
    exact nat_mod_mod n (Nat.pow 2 128)
  rw [hBv, nat_mod_mod_of_dvd (intWidthModulus_dvd_pow_128 w)]
  change Nat.mod n (uintMod w) =
    Nat.mod (Nat.mod (Nat.mod n (uintMod w)) (Nat.pow 2 128)) (uintMod w)
  rw [nat_mod_mod_of_dvd (intWidthModulus_dvd_pow_128 w), nat_mod_mod]

/-- Bridge between trusted `CoreCallOp.numIsMultipleOf` (`infallible`) and
`specIsMultipleOf` across all six unsigned integer widths. -/
theorem coreCall_numIsMultipleOf_eq_spec {m : MemoryState} {w : IntWidth}
    {a b : ScalarVal}
    (hA : checkVal (.scalar a) (.int w false) = true)
    (hB : checkVal (.scalar b) (.int w false) = true) :
    execCoreContractOpInfallible m (.numIsMultipleOf w false)
      [(.int w false, .scalar a), (.int w false, .scalar b)] .bool =
      .ok (.bool (specIsMultipleOf (uintVal a) (uintVal b)), m) := by
  let ⟨haW, haS, _⟩ := checkVal_uint_elim hA
  let ⟨hbW, hbS, _⟩ := checkVal_uint_elim hB
  cases a with
  | mk wa sa ba =>
    cases b with
    | mk wb sb bb =>
      dsimp only at haW haS hbW hbS
      subst wa; subst wb; subst sa; subst sb
      unfold execCoreContractOpInfallible
      dsimp only
      rw [stdlib_intWidth_beq_refl w]
      unfold specIsMultipleOf uintVal
      dsimp only
      cases Nat.beq (truncateBits w bb).toNat 0 <;> rfl

/-- Bridge between trusted `CoreCallOp.numIsMultipleOf` (`outcome`) and
`specIsMultipleOf` across all six unsigned integer widths. -/
theorem coreCall_numIsMultipleOf_outcome_eq_spec {m : MemoryState}
    {w : IntWidth} {a b : ScalarVal}
    (hA : checkVal (.scalar a) (.int w false) = true)
    (hB : checkVal (.scalar b) (.int w false) = true) :
    execCoreContractOpOutcome m (.numIsMultipleOf w false)
      [(.int w false, .scalar a), (.int w false, .scalar b)] .bool =
      .ok (.bool (specIsMultipleOf (uintVal a) (uintVal b))) m := by
  change CoreCallOutcome.ofExcept
    (execCoreContractOpInfallible m (.numIsMultipleOf w false)
      [(.int w false, .scalar a), (.int w false, .scalar b)] .bool) = _
  rw [coreCall_numIsMultipleOf_eq_spec hA hB]
  rfl

/-- Signed `CoreCallOp.numIsMultipleOf` fails closed with `.unsupported`. -/
theorem coreCall_numIsMultipleOf_signed_unsupported {m : MemoryState}
    {w : IntWidth} {a b : ScalarVal} :
    execCoreContractOpInfallible m (.numIsMultipleOf w true)
      [(.int w true, .scalar a), (.int w true, .scalar b)] .bool =
      .error .unsupported := rfl

/-- Bridge between trusted `CoreCallOp.numNextMultipleOf` (`infallible`) and
`specNextMultipleOf` whenever `0 < uintVal b` and the aligned value fits in
`uintMod w`. -/
theorem coreCall_numNextMultipleOf_eq_spec {m : MemoryState} {w : IntWidth}
    {a b : ScalarVal}
    (hA : checkVal (.scalar a) (.int w false) = true)
    (hB : checkVal (.scalar b) (.int w false) = true)
    (hPos : 0 < uintVal b)
    (hFit : specNextMultipleOf (uintVal a) (uintVal b) < uintMod w) :
    execCoreContractOpInfallible m (.numNextMultipleOf w false)
      [(.int w false, .scalar a), (.int w false, .scalar b)] (.int w false) =
      .ok (.scalar (mkUint w (specNextMultipleOf (uintVal a) (uintVal b))),
        m) := by
  let ⟨haW, haS, _⟩ := checkVal_uint_elim hA
  let ⟨hbW, hbS, _⟩ := checkVal_uint_elim hB
  cases a with
  | mk wa sa ba =>
    cases b with
    | mk wb sb bb =>
      dsimp only at haW haS hbW hbS
      subst wa; subst wb; subst sa; subst sb
      have hNe0 : Nat.beq (uintVal ⟨w, false, bb⟩) 0 = false :=
        nat_beq_zero_false_of_pos hPos
      have hSpecEq :
          (if Nat.beq (Nat.mod (uintVal ⟨w, false, ba⟩)
              (uintVal ⟨w, false, bb⟩)) 0 = true then
            uintVal ⟨w, false, ba⟩
          else
            uintVal ⟨w, false, ba⟩ +
              (uintVal ⟨w, false, bb⟩ -
                Nat.mod (uintVal ⟨w, false, ba⟩) (uintVal ⟨w, false, bb⟩))) =
            specNextMultipleOf (uintVal ⟨w, false, ba⟩)
              (uintVal ⟨w, false, bb⟩) := by
        unfold specNextMultipleOf
        rw [hNe0]
        rfl
      have hNoOvf :
          Nat.ble (Nat.pow 2 w.bitWidth)
            (specNextMultipleOf (uintVal ⟨w, false, ba⟩)
              (uintVal ⟨w, false, bb⟩)) = false := by
        rw [← uintMod_eq_pow_bitWidth w]
        exact (nat_ble_false_iff _ _).mpr hFit
      unfold execCoreContractOpInfallible
      dsimp only
      rw [stdlib_intWidth_beq_refl w, mirTy_int_beq_refl w false,
        ite_false_of (fun hc => by cases hc)]
      unfold execNextMultipleOf
      change (match (if Nat.beq (uintVal ⟨w, false, bb⟩) 0 = true then
          Except.error corePanicTrap
        else
          let rem := Nat.mod (uintVal ⟨w, false, ba⟩) (uintVal ⟨w, false, bb⟩)
          let res := if Nat.beq rem 0 = true then uintVal ⟨w, false, ba⟩
            else uintVal ⟨w, false, ba⟩ + (uintVal ⟨w, false, bb⟩ - rem)
          if Nat.ble (Nat.pow 2 w.bitWidth) res = true then
            Except.error corePanicTrap
          else
            Except.ok (⟨w, false, truncateBits w (BitVec.ofNat 128 res)⟩ : ScalarVal)) with
        | .error k => (Except.error k : Except FaultKind (Val × MemoryState))
        | .ok sv => .ok (.scalar sv, m)) = _
      rw [hNe0, ite_bool_false rfl]
      dsimp only
      rw [hSpecEq, hNoOvf]
      rfl

/-- Bridge between trusted `CoreCallOp.numNextMultipleOf` (`outcome`) and
`specNextMultipleOf` whenever `0 < uintVal b` and the result fits in
`uintMod w`. -/
theorem coreCall_numNextMultipleOf_outcome_eq_spec {m : MemoryState}
    {w : IntWidth} {a b : ScalarVal}
    (hA : checkVal (.scalar a) (.int w false) = true)
    (hB : checkVal (.scalar b) (.int w false) = true)
    (hPos : 0 < uintVal b)
    (hFit : specNextMultipleOf (uintVal a) (uintVal b) < uintMod w) :
    execCoreContractOpOutcome m (.numNextMultipleOf w false)
      [(.int w false, .scalar a), (.int w false, .scalar b)] (.int w false) =
      .ok (.scalar (mkUint w (specNextMultipleOf (uintVal a) (uintVal b))))
        m := by
  change CoreCallOutcome.ofExcept
    (execCoreContractOpInfallible m (.numNextMultipleOf w false)
      [(.int w false, .scalar a), (.int w false, .scalar b)]
      (.int w false)) = _
  rw [coreCall_numNextMultipleOf_eq_spec hA hB hPos hFit]
  rfl

/-- Fail-closed `corePanicTrap` witness for `CoreCallOp.numNextMultipleOf` when
the divisor `b` is `0`. -/
theorem coreCall_numNextMultipleOf_zero_trap {m : MemoryState} {w : IntWidth}
    {a b : ScalarVal}
    (hA : checkVal (.scalar a) (.int w false) = true)
    (hB : checkVal (.scalar b) (.int w false) = true)
    (hZero : uintVal b = 0) :
    execCoreContractOpInfallible m (.numNextMultipleOf w false)
      [(.int w false, .scalar a), (.int w false, .scalar b)] (.int w false) =
      .error corePanicTrap := by
  let ⟨haW, haS, _⟩ := checkVal_uint_elim hA
  let ⟨hbW, hbS, _⟩ := checkVal_uint_elim hB
  cases a with
  | mk wa sa ba =>
    cases b with
    | mk wb sb bb =>
      dsimp only at haW haS hbW hbS
      subst wa; subst wb; subst sa; subst sb
      unfold execCoreContractOpInfallible
      dsimp only
      rw [stdlib_intWidth_beq_refl w, mirTy_int_beq_refl w false,
        ite_false_of (fun hc => by cases hc)]
      unfold execNextMultipleOf
      unfold uintVal at hZero
      dsimp only at hZero
      rw [hZero]
      rfl

/-- Fail-closed `CoreCallOutcome.fault corePanicTrap` witness for
`CoreCallOp.numNextMultipleOf` when the divisor is `0`. -/
theorem coreCall_numNextMultipleOf_zero_outcome_trap {m : MemoryState}
    {w : IntWidth} {a b : ScalarVal}
    (hA : checkVal (.scalar a) (.int w false) = true)
    (hB : checkVal (.scalar b) (.int w false) = true)
    (hZero : uintVal b = 0) :
    execCoreContractOpOutcome m (.numNextMultipleOf w false)
      [(.int w false, .scalar a), (.int w false, .scalar b)] (.int w false) =
      .fault corePanicTrap := by
  change CoreCallOutcome.ofExcept
    (execCoreContractOpInfallible m (.numNextMultipleOf w false)
      [(.int w false, .scalar a), (.int w false, .scalar b)]
      (.int w false)) = _
  rw [coreCall_numNextMultipleOf_zero_trap hA hB hZero]
  rfl

/-- Fail-closed `corePanicTrap` witness for `CoreCallOp.numNextMultipleOf` when
`specNextMultipleOf (uintVal a) (uintVal b) ≥ uintMod w` (overflow). -/
theorem coreCall_numNextMultipleOf_overflow_trap {m : MemoryState}
    {w : IntWidth} {a b : ScalarVal}
    (hA : checkVal (.scalar a) (.int w false) = true)
    (hB : checkVal (.scalar b) (.int w false) = true)
    (hPos : 0 < uintVal b)
    (hOvf : uintMod w ≤ specNextMultipleOf (uintVal a) (uintVal b)) :
    execCoreContractOpInfallible m (.numNextMultipleOf w false)
      [(.int w false, .scalar a), (.int w false, .scalar b)] (.int w false) =
      .error corePanicTrap := by
  let ⟨haW, haS, _⟩ := checkVal_uint_elim hA
  let ⟨hbW, hbS, _⟩ := checkVal_uint_elim hB
  cases a with
  | mk wa sa ba =>
    cases b with
    | mk wb sb bb =>
      dsimp only at haW haS hbW hbS
      subst wa; subst wb; subst sa; subst sb
      have hNe0 : Nat.beq (uintVal ⟨w, false, bb⟩) 0 = false :=
        nat_beq_zero_false_of_pos hPos
      have hSpecEq :
          (if Nat.beq (Nat.mod (uintVal ⟨w, false, ba⟩)
              (uintVal ⟨w, false, bb⟩)) 0 = true then
            uintVal ⟨w, false, ba⟩
          else
            uintVal ⟨w, false, ba⟩ +
              (uintVal ⟨w, false, bb⟩ -
                Nat.mod (uintVal ⟨w, false, ba⟩) (uintVal ⟨w, false, bb⟩))) =
            specNextMultipleOf (uintVal ⟨w, false, ba⟩)
              (uintVal ⟨w, false, bb⟩) := by
        unfold specNextMultipleOf
        rw [hNe0]
        rfl
      have hOvfBool :
          Nat.ble (Nat.pow 2 w.bitWidth)
            (specNextMultipleOf (uintVal ⟨w, false, ba⟩)
              (uintVal ⟨w, false, bb⟩)) = true := by
        rw [← uintMod_eq_pow_bitWidth w]
        exact (nat_ble_iff _ _).mpr hOvf
      unfold execCoreContractOpInfallible
      dsimp only
      rw [stdlib_intWidth_beq_refl w, mirTy_int_beq_refl w false,
        ite_false_of (fun hc => by cases hc)]
      unfold execNextMultipleOf
      change (match (if Nat.beq (uintVal ⟨w, false, bb⟩) 0 = true then
          Except.error corePanicTrap
        else
          let rem := Nat.mod (uintVal ⟨w, false, ba⟩) (uintVal ⟨w, false, bb⟩)
          let res := if Nat.beq rem 0 = true then uintVal ⟨w, false, ba⟩
            else uintVal ⟨w, false, ba⟩ + (uintVal ⟨w, false, bb⟩ - rem)
          if Nat.ble (Nat.pow 2 w.bitWidth) res = true then
            Except.error corePanicTrap
          else
            Except.ok (⟨w, false, truncateBits w (BitVec.ofNat 128 res)⟩ : ScalarVal)) with
        | .error k => (Except.error k : Except FaultKind (Val × MemoryState))
        | .ok sv => .ok (.scalar sv, m)) = _
      rw [hNe0, ite_bool_false rfl]
      dsimp only
      rw [hSpecEq, hOvfBool]
      rfl

/-- Fail-closed `CoreCallOutcome.fault corePanicTrap` witness for
`CoreCallOp.numNextMultipleOf` on alignment overflow. -/
theorem coreCall_numNextMultipleOf_overflow_outcome_trap {m : MemoryState}
    {w : IntWidth} {a b : ScalarVal}
    (hA : checkVal (.scalar a) (.int w false) = true)
    (hB : checkVal (.scalar b) (.int w false) = true)
    (hPos : 0 < uintVal b)
    (hOvf : uintMod w ≤ specNextMultipleOf (uintVal a) (uintVal b)) :
    execCoreContractOpOutcome m (.numNextMultipleOf w false)
      [(.int w false, .scalar a), (.int w false, .scalar b)] (.int w false) =
      .fault corePanicTrap := by
  change CoreCallOutcome.ofExcept
    (execCoreContractOpInfallible m (.numNextMultipleOf w false)
      [(.int w false, .scalar a), (.int w false, .scalar b)]
      (.int w false)) = _
  rw [coreCall_numNextMultipleOf_overflow_trap hA hB hPos hOvf]
  rfl

/-- Signed `CoreCallOp.numNextMultipleOf` fails closed with `.unsupported`. -/
theorem coreCall_numNextMultipleOf_signed_unsupported {m : MemoryState}
    {w : IntWidth} {a b : ScalarVal} {dstTy : MirTy} :
    execCoreContractOpInfallible m (.numNextMultipleOf w true)
      [(.int w true, .scalar a), (.int w true, .scalar b)] dstTy =
      .error .unsupported := rfl

/-- Bridge between trusted `CoreCallOp.numDivCeil` (`infallible`) and
`specDivCeil` whenever `0 < uintVal b`. -/
theorem coreCall_numDivCeil_eq_spec {m : MemoryState} {w : IntWidth}
    {a b : ScalarVal}
    (hA : checkVal (.scalar a) (.int w false) = true)
    (hB : checkVal (.scalar b) (.int w false) = true)
    (hPos : 0 < uintVal b) :
    execCoreContractOpInfallible m (.numDivCeil w false)
      [(.int w false, .scalar a), (.int w false, .scalar b)] (.int w false) =
      .ok (.scalar (mkUint w (specDivCeil (uintVal a) (uintVal b))), m) := by
  let ⟨haW, haS, _⟩ := checkVal_uint_elim hA
  let ⟨hbW, hbS, _⟩ := checkVal_uint_elim hB
  cases a with
  | mk wa sa ba =>
    cases b with
    | mk wb sb bb =>
      dsimp only at haW haS hbW hbS
      subst wa; subst wb; subst sa; subst sb
      have hNe0 : Nat.beq (uintVal ⟨w, false, bb⟩) 0 = false :=
        nat_beq_zero_false_of_pos hPos
      unfold execCoreContractOpInfallible
      dsimp only
      rw [stdlib_intWidth_beq_refl w, mirTy_int_beq_refl w false,
        ite_false_of (fun hc => by cases hc)]
      unfold specDivCeil mkUint
      change (if Nat.beq (uintVal ⟨w, false, bb⟩) 0 = true then
          Except.error corePanicTrap
        else
          Except.ok (Val.scalar ⟨w, false, truncateBits w (BitVec.ofNat 128
            (if Nat.blt 0 (Nat.mod (uintVal ⟨w, false, ba⟩)
                (uintVal ⟨w, false, bb⟩)) = true then
              Nat.div (uintVal ⟨w, false, ba⟩) (uintVal ⟨w, false, bb⟩) + 1
            else
              Nat.div (uintVal ⟨w, false, ba⟩) (uintVal ⟨w, false, bb⟩)))⟩,
            m)) = _
      rw [hNe0]
      rfl

/-- Bridge between trusted `CoreCallOp.numDivCeil` (`outcome`) and
`specDivCeil` whenever `0 < uintVal b`. -/
theorem coreCall_numDivCeil_outcome_eq_spec {m : MemoryState} {w : IntWidth}
    {a b : ScalarVal}
    (hA : checkVal (.scalar a) (.int w false) = true)
    (hB : checkVal (.scalar b) (.int w false) = true)
    (hPos : 0 < uintVal b) :
    execCoreContractOpOutcome m (.numDivCeil w false)
      [(.int w false, .scalar a), (.int w false, .scalar b)] (.int w false) =
      .ok (.scalar (mkUint w (specDivCeil (uintVal a) (uintVal b)))) m := by
  change CoreCallOutcome.ofExcept
    (execCoreContractOpInfallible m (.numDivCeil w false)
      [(.int w false, .scalar a), (.int w false, .scalar b)]
      (.int w false)) = _
  rw [coreCall_numDivCeil_eq_spec hA hB hPos]
  rfl

/-- Fail-closed `corePanicTrap` witness for `CoreCallOp.numDivCeil` when the
divisor `b` is `0`. -/
theorem coreCall_numDivCeil_zero_trap {m : MemoryState} {w : IntWidth}
    {a b : ScalarVal}
    (hA : checkVal (.scalar a) (.int w false) = true)
    (hB : checkVal (.scalar b) (.int w false) = true)
    (hZero : uintVal b = 0) :
    execCoreContractOpInfallible m (.numDivCeil w false)
      [(.int w false, .scalar a), (.int w false, .scalar b)] (.int w false) =
      .error corePanicTrap := by
  let ⟨haW, haS, _⟩ := checkVal_uint_elim hA
  let ⟨hbW, hbS, _⟩ := checkVal_uint_elim hB
  cases a with
  | mk wa sa ba =>
    cases b with
    | mk wb sb bb =>
      dsimp only at haW haS hbW hbS
      subst wa; subst wb; subst sa; subst sb
      unfold execCoreContractOpInfallible
      dsimp only
      rw [stdlib_intWidth_beq_refl w, mirTy_int_beq_refl w false,
        ite_false_of (fun hc => by cases hc)]
      unfold uintVal at hZero
      dsimp only at hZero
      rw [hZero]
      rfl

/-- Fail-closed `CoreCallOutcome.fault corePanicTrap` witness for
`CoreCallOp.numDivCeil` when the divisor is `0`. -/
theorem coreCall_numDivCeil_zero_outcome_trap {m : MemoryState} {w : IntWidth}
    {a b : ScalarVal}
    (hA : checkVal (.scalar a) (.int w false) = true)
    (hB : checkVal (.scalar b) (.int w false) = true)
    (hZero : uintVal b = 0) :
    execCoreContractOpOutcome m (.numDivCeil w false)
      [(.int w false, .scalar a), (.int w false, .scalar b)] (.int w false) =
      .fault corePanicTrap := by
  change CoreCallOutcome.ofExcept
    (execCoreContractOpInfallible m (.numDivCeil w false)
      [(.int w false, .scalar a), (.int w false, .scalar b)]
      (.int w false)) = _
  rw [coreCall_numDivCeil_zero_trap hA hB hZero]
  rfl

/-- Signed `CoreCallOp.numDivCeil` fails closed with `.unsupported`. -/
theorem coreCall_numDivCeil_signed_unsupported {m : MemoryState}
    {w : IntWidth} {a b : ScalarVal} {dstTy : MirTy} :
    execCoreContractOpInfallible m (.numDivCeil w true)
      [(.int w true, .scalar a), (.int w true, .scalar b)] dstTy =
      .error .unsupported := rfl

/-- Bridge between trusted `CoreCallOp.numOverflowingAdd` (`infallible`) and
`specOverflowingAdd` across all six unsigned integer widths (including `u128`).
-/
theorem coreCall_numOverflowingAdd_eq_spec {m : MemoryState} {w : IntWidth}
    {a b : ScalarVal}
    (hA : checkVal (.scalar a) (.int w false) = true)
    (hB : checkVal (.scalar b) (.int w false) = true) :
    execCoreContractOpInfallible m (.numOverflowingAdd w false)
      [(.int w false, .scalar a), (.int w false, .scalar b)]
      (.tuple [.int w false, .bool]) =
      .ok (overflowingPairVal w
        (specOverflowingAdd w (uintVal a) (uintVal b)), m) := by
  let ⟨_, haS, _⟩ := checkVal_uint_elim hA
  let ⟨_, hbS, _⟩ := checkVal_uint_elim hB
  have hTupRefl : MirTy.beq (.tuple [.int w false, .bool])
      (.tuple [.int w false, .bool]) = true := by cases w <;> rfl
  unfold execCoreContractOpInfallible
  dsimp only
  rw [stdlib_intWidth_beq_refl w, hTupRefl,
    ite_false_of (fun hc => by cases hc)]
  unfold execOverflowingArith truncateScalarWithHostOverflow
  dsimp only
  rw [stdlib_decodeScalar_eq_uintVal haS, stdlib_decodeScalar_eq_uintVal hbS,
    int_ofNat_add, truncateScalar_unsigned_eq]
  dsimp only
  rw [intHostOverflow_unsigned_or_lossy w (Int.ofNat (uintVal a + uintVal b)),
    unsigned_nat_overflow_decide_eq_ble w (uintVal a + uintVal b),
    truncateBits_bvOfInt_ofNat_eq w (uintVal a + uintVal b)]
  rfl

/-- Bridge between trusted `CoreCallOp.numOverflowingAdd` (`outcome`) and
`specOverflowingAdd` across all six unsigned integer widths. -/
theorem coreCall_numOverflowingAdd_outcome_eq_spec {m : MemoryState}
    {w : IntWidth} {a b : ScalarVal}
    (hA : checkVal (.scalar a) (.int w false) = true)
    (hB : checkVal (.scalar b) (.int w false) = true) :
    execCoreContractOpOutcome m (.numOverflowingAdd w false)
      [(.int w false, .scalar a), (.int w false, .scalar b)]
      (.tuple [.int w false, .bool]) =
      .ok (overflowingPairVal w
        (specOverflowingAdd w (uintVal a) (uintVal b))) m := by
  change CoreCallOutcome.ofExcept
    (execCoreContractOpInfallible m (.numOverflowingAdd w false)
      [(.int w false, .scalar a), (.int w false, .scalar b)]
      (.tuple [.int w false, .bool])) = _
  rw [coreCall_numOverflowingAdd_eq_spec hA hB]
  rfl

/-- Bridge between trusted `CoreCallOp.numOverflowingSub` (`infallible`) and
`specOverflowingSub` across all six unsigned integer widths (including `u128`).
-/
theorem coreCall_numOverflowingSub_eq_spec {m : MemoryState} {w : IntWidth}
    {a b : ScalarVal}
    (hA : checkVal (.scalar a) (.int w false) = true)
    (hB : checkVal (.scalar b) (.int w false) = true) :
    execCoreContractOpInfallible m (.numOverflowingSub w false)
      [(.int w false, .scalar a), (.int w false, .scalar b)]
      (.tuple [.int w false, .bool]) =
      .ok (overflowingPairVal w
        (specOverflowingSub w (uintVal a) (uintVal b)), m) := by
  let ⟨haW, haS, haWf⟩ := checkVal_uint_elim hA
  let ⟨hbW, hbS, hbWf⟩ := checkVal_uint_elim hB
  cases a with
  | mk wa sa ba =>
    cases b with
    | mk wb sb bb =>
      dsimp only at haW haS haWf hbW hbS hbWf
      subst wa; subst wb; subst sa; subst sb
      have hTrA : truncateBits w ba = ba := eq_of_beq haWf
      have hTrB : truncateBits w bb = bb := eq_of_beq hbWf
      have hNatA : ba.toNat = uintVal ⟨w, false, ba⟩ := by
        unfold uintVal; rw [hTrA]
      have hNatB : bb.toNat = uintVal ⟨w, false, bb⟩ := by
        unfold uintVal; rw [hTrB]
      have hLtA : ba.toNat < intWidthModulus w := by
        rw [hNatA]; exact uintVal_lt_uintMod ⟨w, false, ba⟩
      have hLtB : bb.toNat < intWidthModulus w := by
        rw [hNatB]; exact uintVal_lt_uintMod ⟨w, false, bb⟩
      have hTupRefl : MirTy.beq (.tuple [.int w false, .bool])
          (.tuple [.int w false, .bool]) = true := by cases w <;> rfl
      have hSubBits :
          truncateBits w (bvOfInt 128 (Int.ofNat ba.toNat - Int.ofNat bb.toNat)) =
            BitVec.ofNat 128
              (Nat.mod (ba.toNat + (intWidthModulus w - bb.toNat))
                (intWidthModulus w)) := by
        have hEq := evalBinOp_sub_unsigned_eq w hLtA hLtB
        rw [evalBinOp_sub_eq, decodeScalar_unsigned_of_lt hLtA,
          decodeScalar_unsigned_of_lt hLtB] at hEq
        injection hEq with hV
        injection hV with hS
        exact congrArg ScalarVal.bits hS
      have hOvfFlag :
          decide (Int.ofNat ba.toNat - Int.ofNat bb.toNat < 0 ∨
            Int.ofNat ba.toNat - Int.ofNat bb.toNat ≥ Int.ofNat (uintMod w)) =
            Nat.blt ba.toNat bb.toNat := by
        cases Nat.lt_or_ge ba.toNat bb.toNat with
        | inl hLt =>
          have hNeg : Int.negSucc (bb.toNat - ba.toNat - 1) < 0 :=
            int_negSucc_lt_ofNat _ 0
          rw [int_ofNat_sub_of_lt hLt, decide_eq_true (Or.inl hNeg),
            (nat_blt_iff _ _).mpr hLt]
        | inr hGe =>
          rw [int_ofNat_sub_of_le hGe,
            unsigned_nat_overflow_decide_eq_ble w (ba.toNat - bb.toNat),
            (nat_ble_false_iff _ _).mpr
              (Nat.lt_of_le_of_lt (Nat.sub_le _ _) hLtA),
            (nat_blt_false_iff _ _).mpr hGe]
      unfold execCoreContractOpInfallible
      dsimp only
      rw [stdlib_intWidth_beq_refl w, hTupRefl,
    ite_false_of (fun hc => by cases hc)]
      unfold execOverflowingArith truncateScalarWithHostOverflow
      dsimp only
      rw [decodeScalar_unsigned_of_lt hLtA, decodeScalar_unsigned_of_lt hLtB,
        truncateScalar_unsigned_eq]
      dsimp only
      rw [intHostOverflow_unsigned_or_lossy w
          (Int.ofNat ba.toNat - Int.ofNat bb.toNat),
        hOvfFlag, hSubBits]
      unfold overflowingPairVal specOverflowingSub
      dsimp only
      rw [← hNatA, ← hNatB, nat_mod_eq_of_lt hLtA, nat_mod_eq_of_lt hLtB,
        mkUint_eq_ofNat_of_lt
          (nat_mod_lt (ba.toNat + (uintMod w - bb.toNat)) (uintMod_pos w))]

/-- Bridge between trusted `CoreCallOp.numOverflowingSub` (`outcome`) and
`specOverflowingSub` across all six unsigned integer widths. -/
theorem coreCall_numOverflowingSub_outcome_eq_spec {m : MemoryState}
    {w : IntWidth} {a b : ScalarVal}
    (hA : checkVal (.scalar a) (.int w false) = true)
    (hB : checkVal (.scalar b) (.int w false) = true) :
    execCoreContractOpOutcome m (.numOverflowingSub w false)
      [(.int w false, .scalar a), (.int w false, .scalar b)]
      (.tuple [.int w false, .bool]) =
      .ok (overflowingPairVal w
        (specOverflowingSub w (uintVal a) (uintVal b))) m := by
  change CoreCallOutcome.ofExcept
    (execCoreContractOpInfallible m (.numOverflowingSub w false)
      [(.int w false, .scalar a), (.int w false, .scalar b)]
      (.tuple [.int w false, .bool])) = _
  rw [coreCall_numOverflowingSub_eq_spec hA hB]
  rfl

/-- Bridge between trusted `CoreCallOp.numOverflowingMul` (`infallible`) and
`specOverflowingMul` across all six unsigned integer widths (including `u128`).
-/
theorem coreCall_numOverflowingMul_eq_spec {m : MemoryState} {w : IntWidth}
    {a b : ScalarVal}
    (hA : checkVal (.scalar a) (.int w false) = true)
    (hB : checkVal (.scalar b) (.int w false) = true) :
    execCoreContractOpInfallible m (.numOverflowingMul w false)
      [(.int w false, .scalar a), (.int w false, .scalar b)]
      (.tuple [.int w false, .bool]) =
      .ok (overflowingPairVal w
        (specOverflowingMul w (uintVal a) (uintVal b)), m) := by
  let ⟨_, haS, _⟩ := checkVal_uint_elim hA
  let ⟨_, hbS, _⟩ := checkVal_uint_elim hB
  have hTupRefl : MirTy.beq (.tuple [.int w false, .bool])
      (.tuple [.int w false, .bool]) = true := by cases w <;> rfl
  unfold execCoreContractOpInfallible
  dsimp only
  rw [stdlib_intWidth_beq_refl w, hTupRefl,
    ite_false_of (fun hc => by cases hc)]
  unfold execOverflowingArith truncateScalarWithHostOverflow
  dsimp only
  rw [stdlib_decodeScalar_eq_uintVal haS, stdlib_decodeScalar_eq_uintVal hbS,
    int_ofNat_mul, truncateScalar_unsigned_eq]
  dsimp only
  rw [intHostOverflow_unsigned_or_lossy w (Int.ofNat (uintVal a * uintVal b)),
    unsigned_nat_overflow_decide_eq_ble w (uintVal a * uintVal b),
    truncateBits_bvOfInt_ofNat_eq w (uintVal a * uintVal b)]
  rfl

/-- Bridge between trusted `CoreCallOp.numOverflowingMul` (`outcome`) and
`specOverflowingMul` across all six unsigned integer widths. -/
theorem coreCall_numOverflowingMul_outcome_eq_spec {m : MemoryState}
    {w : IntWidth} {a b : ScalarVal}
    (hA : checkVal (.scalar a) (.int w false) = true)
    (hB : checkVal (.scalar b) (.int w false) = true) :
    execCoreContractOpOutcome m (.numOverflowingMul w false)
      [(.int w false, .scalar a), (.int w false, .scalar b)]
      (.tuple [.int w false, .bool]) =
      .ok (overflowingPairVal w
        (specOverflowingMul w (uintVal a) (uintVal b))) m := by
  change CoreCallOutcome.ofExcept
    (execCoreContractOpInfallible m (.numOverflowingMul w false)
      [(.int w false, .scalar a), (.int w false, .scalar b)]
      (.tuple [.int w false, .bool])) = _
  rw [coreCall_numOverflowingMul_eq_spec hA hB]
  rfl

/-! ## Zero-`CoreCallOp` Profile v2 MIR Bodies -/

/-- Pure-MIR `Body` for `uN::overflowing_add(self, rhs) -> (uN, bool)`.
Locals: `_0 : (uN, bool)`, `_1 : uN`, `_2 : uN`. -/
@[expose] noncomputable def uintOverflowingAddBody (w : IntWidth) : Body :=
  { identity := "anneal::stdlib_model::num_align::overflowing_add"
    argumentCount := 2
    isUnsafe := false
    isExternal := false
    abi := .rust
    locals := [.tuple [.int w false, .bool], .int w false, .int w false]
    basicBlocks := [
      -- bb0: _0 = AddWithOverflow(_1, _2); return
      { statements := [
          .assign ⟨0, []⟩
            (.binaryOp .addWithOverflow (.copy ⟨1, []⟩) (.copy ⟨2, []⟩))
        ]
        terminator := .return_ }
    ] }

/-- Pure-MIR `Body` for `uN::overflowing_sub(self, rhs) -> (uN, bool)`.
Locals: `_0 : (uN, bool)`, `_1 : uN`, `_2 : uN`. -/
@[expose] noncomputable def uintOverflowingSubBody (w : IntWidth) : Body :=
  { identity := "anneal::stdlib_model::num_align::overflowing_sub"
    argumentCount := 2
    isUnsafe := false
    isExternal := false
    abi := .rust
    locals := [.tuple [.int w false, .bool], .int w false, .int w false]
    basicBlocks := [
      -- bb0: _0 = SubWithOverflow(_1, _2); return
      { statements := [
          .assign ⟨0, []⟩
            (.binaryOp .subWithOverflow (.copy ⟨1, []⟩) (.copy ⟨2, []⟩))
        ]
        terminator := .return_ }
    ] }

/-- Pure-MIR `Body` for `uN::overflowing_mul(self, rhs) -> (uN, bool)`.
Locals: `_0 : (uN, bool)`, `_1 : uN`, `_2 : uN`. -/
@[expose] noncomputable def uintOverflowingMulBody (w : IntWidth) : Body :=
  { identity := "anneal::stdlib_model::num_align::overflowing_mul"
    argumentCount := 2
    isUnsafe := false
    isExternal := false
    abi := .rust
    locals := [.tuple [.int w false, .bool], .int w false, .int w false]
    basicBlocks := [
      -- bb0: _0 = MulWithOverflow(_1, _2); return
      { statements := [
          .assign ⟨0, []⟩
            (.binaryOp .mulWithOverflow (.copy ⟨1, []⟩) (.copy ⟨2, []⟩))
        ]
        terminator := .return_ }
    ] }

/-- Pure-MIR `Body` for `uN::is_multiple_of(self, rhs) -> bool`.
Matches Rust's total semantics (`rhs == 0 => self == 0`, else
`self % rhs == 0`).
Locals: `_0 : bool`, `_1 : uN`, `_2 : uN`, `_3 : bool` (`rhs == 0`),
`_4 : uN` (`self % rhs`). -/
@[expose] noncomputable def uintIsMultipleOfBody (w : IntWidth) : Body :=
  { identity := "anneal::stdlib_model::num_align::is_multiple_of"
    argumentCount := 2
    isUnsafe := false
    isExternal := false
    abi := .rust
    locals := [.bool, .int w false, .int w false, .bool, .int w false]
    basicBlocks := [
      -- bb0: _3 = (_2 == 0uN); switchInt(_3) [0: bb2, _: bb1]
      { statements := [
          .assign ⟨3, []⟩ (.binaryOp .eq (.copy ⟨2, []⟩)
            (.constant ⟨.int w false, .scalar (BitVec.ofNat 128 0)⟩))
        ]
        terminator := .switchInt (.copy ⟨3, []⟩)
          { branches := [(0, 2)], otherwise := 1 } },
      -- bb1 (rhs == 0): _0 = (_1 == 0uN); return
      { statements := [
          .assign ⟨0, []⟩ (.binaryOp .eq (.copy ⟨1, []⟩)
            (.constant ⟨.int w false, .scalar (BitVec.ofNat 128 0)⟩))
        ]
        terminator := .return_ },
      -- bb2 (rhs != 0): _4 = Rem(_1, _2); _0 = (_4 == 0uN); return
      { statements := [
          .assign ⟨4, []⟩ (.binaryOp .rem (.copy ⟨1, []⟩) (.copy ⟨2, []⟩)),
          .assign ⟨0, []⟩ (.binaryOp .eq (.copy ⟨4, []⟩)
            (.constant ⟨.int w false, .scalar (BitVec.ofNat 128 0)⟩))
        ]
        terminator := .return_ }
    ] }

/-- Pure-MIR `Body` for `uN::div_ceil(self, rhs) -> uN` (`rhs != 0`; faults
`.undefined` via `BinOp.div` when `rhs == 0`).
Locals: `_0 : uN`, `_1 : uN`, `_2 : uN`, `_3 : uN` (`d = self / rhs`),
`_4 : uN` (`r = self % rhs`), `_5 : bool` (`0 < r`). -/
@[expose] noncomputable def uintDivCeilBody (w : IntWidth) : Body :=
  { identity := "anneal::stdlib_model::num_align::div_ceil"
    argumentCount := 2
    isUnsafe := false
    isExternal := false
    abi := .rust
    locals := [.int w false, .int w false, .int w false, .int w false,
      .int w false, .bool]
    basicBlocks := [
      -- bb0: _3 = Div(_1, _2); _4 = Rem(_1, _2); _5 = Lt(0, _4);
      --      switchInt(_5) [0: bb1, _: bb2]
      { statements := [
          .assign ⟨3, []⟩ (.binaryOp .div (.copy ⟨1, []⟩) (.copy ⟨2, []⟩)),
          .assign ⟨4, []⟩ (.binaryOp .rem (.copy ⟨1, []⟩) (.copy ⟨2, []⟩)),
          .assign ⟨5, []⟩ (.binaryOp .lt
            (.constant ⟨.int w false, .scalar (BitVec.ofNat 128 0)⟩)
            (.copy ⟨4, []⟩))
        ]
        terminator := .switchInt (.copy ⟨5, []⟩)
          { branches := [(0, 1)], otherwise := 2 } },
      -- bb1 (r == 0): _0 = _3; return
      { statements := [
          .assign ⟨0, []⟩ (.use (.copy ⟨3, []⟩))
        ]
        terminator := .return_ },
      -- bb2 (r > 0): _0 = Add(_3, 1uN); return
      { statements := [
          .assign ⟨0, []⟩ (.binaryOp .add (.copy ⟨3, []⟩)
            (.constant ⟨.int w false, .scalar (BitVec.ofNat 128 1)⟩))
        ]
        terminator := .return_ }
    ] }

/-- Pure-MIR `Body` for `uN::next_multiple_of(self, rhs) -> uN` (`rhs != 0` and
non-overflowing; faults `.undefined` via `BinOp.rem` when `rhs == 0` and via
`BinOp.addUnchecked` when `self + (rhs - rem) ≥ uintMod w`).
Locals: `_0 : uN`, `_1 : uN`, `_2 : uN`, `_3 : uN` (`rem = self % rhs`),
`_4 : bool` (`rem == 0`), `_5 : uN` (`rhs - rem`). -/
@[expose] noncomputable def uintNextMultipleOfBody (w : IntWidth) : Body :=
  { identity := "anneal::stdlib_model::num_align::next_multiple_of"
    argumentCount := 2
    isUnsafe := false
    isExternal := false
    abi := .rust
    locals := [.int w false, .int w false, .int w false, .int w false, .bool,
      .int w false]
    basicBlocks := [
      -- bb0: _3 = Rem(_1, _2); _4 = (_3 == 0uN);
      --      switchInt(_4) [0: bb2, _: bb1]
      { statements := [
          .assign ⟨3, []⟩ (.binaryOp .rem (.copy ⟨1, []⟩) (.copy ⟨2, []⟩)),
          .assign ⟨4, []⟩ (.binaryOp .eq (.copy ⟨3, []⟩)
            (.constant ⟨.int w false, .scalar (BitVec.ofNat 128 0)⟩))
        ]
        terminator := .switchInt (.copy ⟨4, []⟩)
          { branches := [(0, 2)], otherwise := 1 } },
      -- bb1 (rem == 0): _0 = _1; return
      { statements := [
          .assign ⟨0, []⟩ (.use (.copy ⟨1, []⟩))
        ]
        terminator := .return_ },
      -- bb2 (rem != 0): _5 = Sub(_2, _3); _0 = AddUnchecked(_1, _5); return
      { statements := [
          .assign ⟨5, []⟩ (.binaryOp .sub (.copy ⟨2, []⟩) (.copy ⟨3, []⟩)),
          .assign ⟨0, []⟩
            (.binaryOp .addUnchecked (.copy ⟨1, []⟩) (.copy ⟨5, []⟩))
        ]
        terminator := .return_ }
    ] }

/-- Pure-MIR `zerocopy`-style alignment and padding calculation body
`(len : usize, align : usize) -> (usize, usize, usize, bool)` computing
`(aligned_len, padding_needed, block_count, is_aligned)` using
`is_multiple_of`, `div_ceil`, `next_multiple_of`, and `overflowing_sub`
(`SubWithOverflow`) without `CoreCallOp`.
Locals: `_0 : (usize, usize, usize, bool)`, `_1 : usize` (`len`),
`_2 : usize` (`align`), `_3 : usize` (`rem = len % align`),
`_4 : bool` (`is_aligned`), `_5 : usize` (`q = len / align`),
`_6 : usize` (`aligned_len`), `_7 : usize` (`block_count`),
`_8 : usize` (`delta = align - rem`), `_9 : (usize, bool)` (`overflowing_sub`),
`_10 : usize` (`padding = _9.0`). -/
@[expose] noncomputable def alignPaddingInfoBody : Body :=
  { identity := "anneal::stdlib_model::num_align::zerocopy_align_padding_info"
    argumentCount := 2
    isUnsafe := false
    isExternal := false
    abi := .rust
    locals := [
      .tuple [.int .isize false, .int .isize false, .int .isize false, .bool],
      .int .isize false, .int .isize false, .int .isize false, .bool,
      .int .isize false, .int .isize false, .int .isize false,
      .int .isize false, .tuple [.int .isize false, .bool], .int .isize false]
    basicBlocks := [
      -- bb0: _3 = Rem(_1, _2); _4 = (_3 == 0); _5 = Div(_1, _2);
      --      switchInt(_4) [0: bb2, _: bb1]
      { statements := [
          .assign ⟨3, []⟩ (.binaryOp .rem (.copy ⟨1, []⟩) (.copy ⟨2, []⟩)),
          .assign ⟨4, []⟩ (.binaryOp .eq (.copy ⟨3, []⟩)
            (.constant ⟨.int .isize false, .scalar (BitVec.ofNat 128 0)⟩)),
          .assign ⟨5, []⟩ (.binaryOp .div (.copy ⟨1, []⟩) (.copy ⟨2, []⟩))
        ]
        terminator := .switchInt (.copy ⟨4, []⟩)
          { branches := [(0, 2)], otherwise := 1 } },
      -- bb1 (aligned): _6 = _1; _7 = _5; goto bb3
      { statements := [
          .assign ⟨6, []⟩ (.use (.copy ⟨1, []⟩)),
          .assign ⟨7, []⟩ (.use (.copy ⟨5, []⟩))
        ]
        terminator := .goto 3 },
      -- bb2 (unaligned): _8 = Sub(_2, _3); _6 = AddUnchecked(_1, _8);
      --                  _7 = Add(_5, 1); goto bb3
      { statements := [
          .assign ⟨8, []⟩ (.binaryOp .sub (.copy ⟨2, []⟩) (.copy ⟨3, []⟩)),
          .assign ⟨6, []⟩
            (.binaryOp .addUnchecked (.copy ⟨1, []⟩) (.copy ⟨8, []⟩)),
          .assign ⟨7, []⟩ (.binaryOp .add (.copy ⟨5, []⟩)
            (.constant ⟨.int .isize false, .scalar (BitVec.ofNat 128 1)⟩))
        ]
        terminator := .goto 3 },
      -- bb3: _9 = SubWithOverflow(_6, _1); _10 = _9.0;
      --      _0 = AggregateTuple [_6, _10, _7, _4]; return
      { statements := [
          .assign ⟨9, []⟩
            (.binaryOp .subWithOverflow (.copy ⟨6, []⟩) (.copy ⟨1, []⟩)),
          .assign ⟨10, []⟩ (.use (.copy ⟨9, [.field 0 (.int .isize false)]⟩)),
          .assign ⟨0, []⟩ (.aggregateTuple
            [.copy ⟨6, []⟩, .copy ⟨10, []⟩, .copy ⟨7, []⟩, .copy ⟨4, []⟩])
        ]
        terminator := .return_ }
    ] }

/-! ## `BodyStaticAdmittedV2` Static Admission Proofs -/

/-- `uintOverflowingAddBody w` is statically admitted under Profile v2. -/
theorem uintOverflowingAddBody_admitted (w : IntWidth) :
    BodyStaticAdmittedV2 (stdlibProg (uintOverflowingAddBody w))
      (uintOverflowingAddBody w) = true := by
  cases w <;> rfl

/-- `uintOverflowingSubBody w` is statically admitted under Profile v2. -/
theorem uintOverflowingSubBody_admitted (w : IntWidth) :
    BodyStaticAdmittedV2 (stdlibProg (uintOverflowingSubBody w))
      (uintOverflowingSubBody w) = true := by
  cases w <;> rfl

/-- `uintOverflowingMulBody w` is statically admitted under Profile v2. -/
theorem uintOverflowingMulBody_admitted (w : IntWidth) :
    BodyStaticAdmittedV2 (stdlibProg (uintOverflowingMulBody w))
      (uintOverflowingMulBody w) = true := by
  cases w <;> rfl

/-- `uintIsMultipleOfBody w` is statically admitted under Profile v2. -/
theorem uintIsMultipleOfBody_admitted (w : IntWidth) :
    BodyStaticAdmittedV2 (stdlibProg (uintIsMultipleOfBody w))
      (uintIsMultipleOfBody w) = true := by
  cases w <;> rfl

/-- `uintDivCeilBody w` is statically admitted under Profile v2. -/
theorem uintDivCeilBody_admitted (w : IntWidth) :
    BodyStaticAdmittedV2 (stdlibProg (uintDivCeilBody w))
      (uintDivCeilBody w) = true := by
  cases w <;> rfl

/-- `uintNextMultipleOfBody w` is statically admitted under Profile v2. -/
theorem uintNextMultipleOfBody_admitted (w : IntWidth) :
    BodyStaticAdmittedV2 (stdlibProg (uintNextMultipleOfBody w))
      (uintNextMultipleOfBody w) = true := by
  cases w <;> rfl

/-- `alignPaddingInfoBody` is statically admitted under Profile v2. -/
theorem alignPaddingInfoBody_admitted :
    BodyStaticAdmittedV2 (stdlibProg alignPaddingInfoBody)
      alignPaddingInfoBody = true := rfl

/-! ## Internal Operational Stepping & `evalBinOp` Helpers -/

private theorem same_uint_guard_false (w : IntWidth) :
    (!(IntWidth.beq w w && (false == false))) = false := by
  rw [stdlib_intWidth_beq_refl w]
  rfl

private theorem numAlign_goto_ok {body : Body} {bb : BasicBlock}
    {b i : Nat} {l : List LocalSlot} {cm : CallerMemory}
    {target : BasicBlockId}
    (hBB : Trusted.MirSemantics.getElem? body.basicBlocks b = some bb)
    (hStmt : Trusted.MirSemantics.getElem? bb.statements i = none)
    (hEnd : Nat.beq i bb.statements.length = true)
    (hTerm : bb.terminator = .goto target) :
    evalStepV2 (stdlibProg body) (stdlibState cm b i l) =
      .step (stdlibState cm target 0 l) :=
  evalStepV2_goto (p := stdlibProg body) (body := body) rfl hBB hStmt hEnd hTerm

private theorem numAlign_evalOperandToSlotV2_copy_local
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

private theorem numAlign_evalOperandToSlotV2_const_uint
    {bodyLocals : List MirTy} {locals : List LocalSlot} {mem : MemoryState}
    {w : IntWidth} {k : Nat} (hLt : k < uintMod w) :
    evalOperandToSlotV2 bodyLocals locals mem
        (.constant ⟨.int w false, .scalar (BitVec.ofNat 128 k)⟩) =
      .ok (.int w false, some (.scalar (mkUint w k)), locals, mem) := by
  have hTr : truncateBits w (BitVec.ofNat 128 k) = BitVec.ofNat 128 k :=
    stdlib_truncateBits_ofNat_of_lt hLt
  unfold evalOperandToSlotV2 evalConstLit
  dsimp only
  rw [hTr, bv128_bne_self_false, ite_false_of (fun hc => by cases hc),
    mkUint_eq_ofNat_of_lt hLt]

private theorem numAlign_evalPrimitiveOperandV2_const_uint
    {bodyLocals : List MirTy} {locals : List LocalSlot} {mem : MemoryState}
    {w : IntWidth} {k : Nat} (hLt : k < uintMod w) :
    evalPrimitiveOperandV2 bodyLocals locals mem
        (.constant ⟨.int w false, .scalar (BitVec.ofNat 128 k)⟩) =
      .ok (.scalar (mkUint w k), locals, mem) := by
  unfold evalPrimitiveOperandV2
  rw [numAlign_evalOperandToSlotV2_const_uint hLt]
  dsimp only
  have hPrim : (!isPrimitiveReadableTy (.int w false)) = false := rfl
  rw [hPrim]
  rfl

private theorem numAlign_evalArgOperandsV2_cons {bodyLocals : List MirTy}
    {locals locals1 locals2 : List LocalSlot} {mem mem1 mem2 : MemoryState}
    {opnd : Operand} {rest : List Operand} {ty : MirTy} {v : Val}
    {vs : List (MirTy × Val)}
    (hHead : evalOperandToSlotV2 bodyLocals locals mem opnd =
      .ok (ty, some v, locals1, mem1))
    (hTail : evalArgOperandsV2 bodyLocals locals1 mem1 rest =
      .ok (vs, locals2, mem2)) :
    evalArgOperandsV2 bodyLocals locals mem (opnd :: rest) =
      .ok ((ty, v) :: vs, locals2, mem2) := by
  unfold evalArgOperandsV2
  rw [hHead]
  dsimp only
  rw [hTail]

private theorem checkValV2_tuple4 {v0 v1 v2 v3 : Val} {t0 t1 t2 t3 : MirTy}
    (h0 : checkValV2 v0 t0 = true) (h1 : checkValV2 v1 t1 = true)
    (h2 : checkValV2 v2 t2 = true) (h3 : checkValV2 v3 t3 = true) :
    checkValV2 (.tuple [v0, v1, v2, v3]) (.tuple [t0, t1, t2, t3]) = true := by
  change checkValV2 v0 t0 && (checkValV2 v1 t1 &&
    (checkValV2 v2 t2 && (checkValV2 v3 t3 && true))) = true
  rw [h0, h1, h2, h3]
  rfl

private theorem numAlign_evalRvalueV2_aggregateTuple4_ok
    {bodyLocals : List MirTy} {locals : List LocalSlot} {mem : MemoryState}
    {t0 t1 t2 t3 s0 s1 s2 s3 : MirTy} {o0 o1 o2 o3 : Operand}
    {v0 v1 v2 v3 : Val}
    (h0 : evalOperandToSlotV2 bodyLocals locals mem o0 =
      .ok (s0, some v0, locals, mem))
    (h1 : evalOperandToSlotV2 bodyLocals locals mem o1 =
      .ok (s1, some v1, locals, mem))
    (h2 : evalOperandToSlotV2 bodyLocals locals mem o2 =
      .ok (s2, some v2, locals, mem))
    (h3 : evalOperandToSlotV2 bodyLocals locals mem o3 =
      .ok (s3, some v3, locals, mem))
    (hc0 : checkValV2 v0 t0 = true) (hc1 : checkValV2 v1 t1 = true)
    (hc2 : checkValV2 v2 t2 = true) (hc3 : checkValV2 v3 t3 = true) :
    evalRvalueV2 bodyLocals locals mem (.tuple [t0, t1, t2, t3])
        (.aggregateTuple [o0, o1, o2, o3]) =
      .ok (.tuple [v0, v1, v2, v3], locals, mem) := by
  have hArgs :=
    numAlign_evalArgOperandsV2_cons h0
      (numAlign_evalArgOperandsV2_cons h1
        (numAlign_evalArgOperandsV2_cons h2
          (numAlign_evalArgOperandsV2_cons h3
            (rfl : evalArgOperandsV2 bodyLocals locals mem [] =
              .ok ([], locals, mem)))))
  have hList : checkValV2List [v0, v1, v2, v3] [t0, t1, t2, t3] = true :=
    checkValV2_tuple4 hc0 hc1 hc2 hc3
  unfold evalRvalueV2
  dsimp only
  rw [hArgs]
  dsimp only [argValues]
  change (if (!checkValV2List [v0, v1, v2, v3] [t0, t1, t2, t3]) = true then
      Except.error FaultKind.unsupported
    else Except.ok (Val.tuple [v0, v1, v2, v3], locals, mem)) =
    Except.ok (Val.tuple [v0, v1, v2, v3], locals, mem)
  rw [hList]
  rfl

private theorem numAlign_evalRvalueV2_binaryOp_fault {bodyLocals : List MirTy}
    {locals locals1 locals2 : List LocalSlot} {mem mem1 mem2 : MemoryState}
    {dstTy : MirTy} {op : BinOp} {lhs rhs : Operand} {lv rv : Val}
    {k : FaultKind}
    (hNotOffset : op ≠ .offset)
    (hL : evalPrimitiveOperandV2 bodyLocals locals mem lhs =
      .ok (lv, locals1, mem1))
    (hR : evalPrimitiveOperandV2 bodyLocals locals1 mem1 rhs =
      .ok (rv, locals2, mem2))
    (hOp : evalBinOp op lv rv = .error k) :
    evalRvalueV2 bodyLocals locals mem dstTy (.binaryOp op lhs rhs) =
      .error k := by
  cases op <;> (first
    | exact False.elim (hNotOffset rfl)
    | (unfold evalRvalueV2; dsimp only; rw [hL]; dsimp only; rw [hR];
       dsimp only; rw [hOp]))

private theorem numAlign_assign_local_rvalue_fault {body : Body}
    {bb : BasicBlock} {b i : Nat} {l : List LocalSlot}
    {cm : CallerMemory} {lid : LocalId} {rv : Rvalue} {ty : MirTy}
    {k : FaultKind}
    (hBB : Trusted.MirSemantics.getElem? body.basicBlocks b = some bb)
    (hStmt : Trusted.MirSemantics.getElem? bb.statements i =
      some (.assign ⟨lid, []⟩ rv))
    (hTy : placeStaticTyV2 body.locals ⟨lid, []⟩ = some ty)
    (hRv : evalRvalueV2 body.locals l (entryMemoryWithCaller cm) ty rv =
      .error k)
    (hVt : body.vtables = [] := by rfl) :
    evalStepV2 (stdlibProg body) (stdlibState cm b i l) = .fault k := by
  unfold stdlibState
  rw [evalStepV2_stmt (p := stdlibProg body) (body := body) rfl hBB hStmt]
  unfold evalStatementV2
  dsimp only
  rw [hTy]
  dsimp only
  rw [show resolvePlaceDestV2 body.locals l (entryMemoryWithCaller cm)
      ⟨lid, []⟩ ty = .ok (.local lid) from rfl]
  dsimp only
  rw [hVt, hRv]

private theorem numAlign_stepV2_of_eval_step {p : Program} {s s' : State}
    (h : evalStepV2 p s = .step s') : StepV2 p s (.step s') :=
  ⟨0, validChoiceV2_zero p s, by
    rw [evalStepV2Choice_eq_of_ne_unsupported 0 (by rw [h]; intro hc; cases hc), h]⟩

private theorem numAlign_ub_of_reaches {body : Body} {q : Query} {s0 s : State}
    (hInit : initStateV2 (stdlibProg body) q = .ok s0)
    (hReach : ReachesV2 (stdlibProg body) s0 s)
    (hFault : evalStepV2 (stdlibProg body) s = .fault .undefined) :
    ReachesResultV2 (stdlibProg body) q (.fault .undefined) ∧
      ¬ WellFormedV2 (stdlibProg body) q := by
  have hRes : ReachesResultV2 (stdlibProg body) q (.fault .undefined) := by
    unfold ReachesResultV2
    rw [hInit]
    have hNe : evalStepV2 (stdlibProg body) s ≠ .fault .unsupported := by
      rw [hFault]; intro h; cases h
    exact ⟨s, hReach, ⟨0, validChoiceV2_zero _ _,
      by rw [evalStepV2Choice_eq_of_ne_unsupported 0 hNe, hFault]⟩⟩
  exact ⟨hRes, fun hWf => hWf.2 .undefined hRes⟩

private theorem evalBinOp_addWithOverflow_uint_all {w : IntWidth}
    {a b : ScalarVal}
    (hA : checkVal (.scalar a) (.int w false) = true)
    (hB : checkVal (.scalar b) (.int w false) = true) :
    evalBinOp .addWithOverflow (.scalar a) (.scalar b) =
      .ok (overflowingPairVal w
        (specOverflowingAdd w (uintVal a) (uintVal b))) := by
  let ⟨haW, haS, haWf⟩ := checkVal_uint_elim hA
  let ⟨hbW, hbS, hbWf⟩ := checkVal_uint_elim hB
  cases a with
  | mk wa sa ba =>
    cases b with
    | mk wb sb bb =>
      dsimp only at haW haS haWf hbW hbS hbWf
      subst wa; subst wb; subst sa; subst sb
      have hTrA : truncateBits w ba = ba := eq_of_beq haWf
      have hTrB : truncateBits w bb = bb := eq_of_beq hbWf
      have hNatA : ba.toNat = uintVal ⟨w, false, ba⟩ := by
        unfold uintVal; rw [hTrA]
      have hNatB : bb.toNat = uintVal ⟨w, false, bb⟩ := by
        unfold uintVal; rw [hTrB]
      have hLtA : ba.toNat < intWidthModulus w := by
        rw [hNatA]; exact uintVal_lt_uintMod ⟨w, false, ba⟩
      have hLtB : bb.toNat < intWidthModulus w := by
        rw [hNatB]; exact uintVal_lt_uintMod ⟨w, false, bb⟩
      rw [evalBinOp_addWithOverflow_unsigned_eq w hLtA hLtB, hNatA, hNatB]
      unfold overflowingPairVal specOverflowingAdd
      dsimp only
      rw [mkUint_eq_ofNat_of_lt
          (nat_mod_lt (uintVal ⟨w, false, ba⟩ + uintVal ⟨w, false, bb⟩)
            (uintMod_pos w)),
        nat_ble_eq_decide_le]

private theorem evalBinOp_subWithOverflow_uint_all {w : IntWidth}
    {a b : ScalarVal}
    (hA : checkVal (.scalar a) (.int w false) = true)
    (hB : checkVal (.scalar b) (.int w false) = true) :
    evalBinOp .subWithOverflow (.scalar a) (.scalar b) =
      .ok (overflowingPairVal w
        (specOverflowingSub w (uintVal a) (uintVal b))) := by
  let ⟨haW, haS, haWf⟩ := checkVal_uint_elim hA
  let ⟨hbW, hbS, hbWf⟩ := checkVal_uint_elim hB
  cases a with
  | mk wa sa ba =>
    cases b with
    | mk wb sb bb =>
      dsimp only at haW haS haWf hbW hbS hbWf
      subst wa; subst wb; subst sa; subst sb
      have hTrA : truncateBits w ba = ba := eq_of_beq haWf
      have hTrB : truncateBits w bb = bb := eq_of_beq hbWf
      have hNatA : ba.toNat = uintVal ⟨w, false, ba⟩ := by
        unfold uintVal; rw [hTrA]
      have hNatB : bb.toNat = uintVal ⟨w, false, bb⟩ := by
        unfold uintVal; rw [hTrB]
      have hLtA : ba.toNat < intWidthModulus w := by
        rw [hNatA]; exact uintVal_lt_uintMod ⟨w, false, ba⟩
      have hLtB : bb.toNat < intWidthModulus w := by
        rw [hNatB]; exact uintVal_lt_uintMod ⟨w, false, bb⟩
      rw [evalBinOp_subWithOverflow_unsigned_eq w hLtA hLtB]
      unfold overflowingPairVal specOverflowingSub
      dsimp only
      rw [← hNatA, ← hNatB, nat_mod_eq_of_lt hLtA, nat_mod_eq_of_lt hLtB,
        mkUint_eq_ofNat_of_lt
          (nat_mod_lt (ba.toNat + (uintMod w - bb.toNat)) (uintMod_pos w)),
        nat_blt_eq_decide_lt]

private theorem evalBinOp_mulWithOverflow_uint_all {w : IntWidth}
    {a b : ScalarVal}
    (hA : checkVal (.scalar a) (.int w false) = true)
    (hB : checkVal (.scalar b) (.int w false) = true) :
    evalBinOp .mulWithOverflow (.scalar a) (.scalar b) =
      .ok (overflowingPairVal w
        (specOverflowingMul w (uintVal a) (uintVal b))) := by
  let ⟨haW, haS, haWf⟩ := checkVal_uint_elim hA
  let ⟨hbW, hbS, hbWf⟩ := checkVal_uint_elim hB
  cases a with
  | mk wa sa ba =>
    cases b with
    | mk wb sb bb =>
      dsimp only at haW haS haWf hbW hbS hbWf
      subst wa; subst wb; subst sa; subst sb
      have hTrA : truncateBits w ba = ba := eq_of_beq haWf
      have hTrB : truncateBits w bb = bb := eq_of_beq hbWf
      have hNatA : ba.toNat = uintVal ⟨w, false, ba⟩ := by
        unfold uintVal; rw [hTrA]
      have hNatB : bb.toNat = uintVal ⟨w, false, bb⟩ := by
        unfold uintVal; rw [hTrB]
      have hLtA : ba.toNat < intWidthModulus w := by
        rw [hNatA]; exact uintVal_lt_uintMod ⟨w, false, ba⟩
      have hLtB : bb.toNat < intWidthModulus w := by
        rw [hNatB]; exact uintVal_lt_uintMod ⟨w, false, bb⟩
      rw [evalBinOp_mulWithOverflow_unsigned_eq w hLtA hLtB, hNatA, hNatB]
      unfold overflowingPairVal specOverflowingMul
      dsimp only
      rw [mkUint_eq_ofNat_of_lt
          (nat_mod_lt (uintVal ⟨w, false, ba⟩ * uintVal ⟨w, false, bb⟩)
            (uintMod_pos w)),
        nat_ble_eq_decide_le]

private theorem evalBinOp_eq_uint_all {w : IntWidth} {a b : ScalarVal}
    (hA : checkVal (.scalar a) (.int w false) = true)
    (hB : checkVal (.scalar b) (.int w false) = true) :
    evalBinOp .eq (.scalar a) (.scalar b) =
      .ok (.bool (Nat.beq (uintVal a) (uintVal b))) := by
  let ⟨haW, haS, haWf⟩ := checkVal_uint_elim hA
  let ⟨hbW, hbS, hbWf⟩ := checkVal_uint_elim hB
  cases a with
  | mk wa sa ba =>
    cases b with
    | mk wb sb bb =>
      dsimp only at haW haS haWf hbW hbS hbWf
      subst wa; subst wb; subst sa; subst sb
      have hTrA : truncateBits w ba = ba := eq_of_beq haWf
      have hTrB : truncateBits w bb = bb := eq_of_beq hbWf
      have hNatA : ba.toNat = uintVal ⟨w, false, ba⟩ := by
        unfold uintVal; rw [hTrA]
      have hNatB : bb.toNat = uintVal ⟨w, false, bb⟩ := by
        unfold uintVal; rw [hTrB]
      have hLtA : ba.toNat < intWidthModulus w := by
        rw [hNatA]; exact uintVal_lt_uintMod ⟨w, false, ba⟩
      have hLtB : bb.toNat < intWidthModulus w := by
        rw [hNatB]; exact uintVal_lt_uintMod ⟨w, false, bb⟩
      rw [(evalBinOp_cmp_eq w false ba bb).1,
        decodeScalar_unsigned_of_lt hLtA, decodeScalar_unsigned_of_lt hLtB,
        hNatA, hNatB]
      cases hEq : Nat.beq (uintVal ⟨w, false, ba⟩) (uintVal ⟨w, false, bb⟩) with
      | true =>
        rw [nat_eq_of_beq hEq, beq_self_eq_true]
      | false =>
        have hNe : (Int.ofNat (uintVal ⟨w, false, ba⟩) ==
            Int.ofNat (uintVal ⟨w, false, bb⟩)) = false := by
          cases hI : (Int.ofNat (uintVal ⟨w, false, ba⟩) ==
              Int.ofNat (uintVal ⟨w, false, bb⟩)) with
          | false => rfl
          | true =>
            have hNat : uintVal ⟨w, false, ba⟩ = uintVal ⟨w, false, bb⟩ :=
              Int.ofNat.inj (eq_of_beq hI)
            rw [hNat, nat_beq_refl] at hEq
            cases hEq
        rw [hNe]

private theorem evalBinOp_lt_uint_all {w : IntWidth} {a b : ScalarVal}
    (hA : checkVal (.scalar a) (.int w false) = true)
    (hB : checkVal (.scalar b) (.int w false) = true) :
    evalBinOp .lt (.scalar a) (.scalar b) =
      .ok (.bool (Nat.blt (uintVal a) (uintVal b))) := by
  let ⟨haW, haS, haWf⟩ := checkVal_uint_elim hA
  let ⟨hbW, hbS, hbWf⟩ := checkVal_uint_elim hB
  cases a with
  | mk wa sa ba =>
    cases b with
    | mk wb sb bb =>
      dsimp only at haW haS haWf hbW hbS hbWf
      subst wa; subst wb; subst sa; subst sb
      have hTrA : truncateBits w ba = ba := eq_of_beq haWf
      have hTrB : truncateBits w bb = bb := eq_of_beq hbWf
      have hNatA : ba.toNat = uintVal ⟨w, false, ba⟩ := by
        unfold uintVal; rw [hTrA]
      have hNatB : bb.toNat = uintVal ⟨w, false, bb⟩ := by
        unfold uintVal; rw [hTrB]
      have hLtA : ba.toNat < intWidthModulus w := by
        rw [hNatA]; exact uintVal_lt_uintMod ⟨w, false, ba⟩
      have hLtB : bb.toNat < intWidthModulus w := by
        rw [hNatB]; exact uintVal_lt_uintMod ⟨w, false, bb⟩
      rw [(evalBinOp_cmp_eq w false ba bb).2.2.1,
        decodeScalar_unsigned_of_lt hLtA, decodeScalar_unsigned_of_lt hLtB,
        hNatA, hNatB]
      cases hLt : Nat.blt (uintVal ⟨w, false, ba⟩) (uintVal ⟨w, false, bb⟩) with
      | true =>
        rw [decide_eq_true
          ((int_ofNat_lt_iff _ _).mpr ((nat_blt_iff _ _).mp hLt))]
      | false =>
        have hNotLt : ¬ (Int.ofNat (uintVal ⟨w, false, ba⟩) <
            Int.ofNat (uintVal ⟨w, false, bb⟩)) := fun hI =>
          Nat.not_lt_of_ge ((nat_blt_false_iff _ _).mp hLt)
            ((int_ofNat_lt_iff _ _).mp hI)
        rw [decide_eq_false hNotLt]

private theorem evalBinOp_div_uint_ok {w : IntWidth} {a b : ScalarVal}
    (hA : checkVal (.scalar a) (.int w false) = true)
    (hB : checkVal (.scalar b) (.int w false) = true)
    (hPos : 0 < uintVal b) :
    evalBinOp .div (.scalar a) (.scalar b) =
      .ok (.scalar (mkUint w (Nat.div (uintVal a) (uintVal b)))) := by
  let ⟨haW, haS, haWf⟩ := checkVal_uint_elim hA
  let ⟨hbW, hbS, hbWf⟩ := checkVal_uint_elim hB
  cases a with
  | mk wa sa ba =>
    cases b with
    | mk wb sb bb =>
      dsimp only at haW haS haWf hbW hbS hbWf
      subst wa; subst wb; subst sa; subst sb
      have hTrA : truncateBits w ba = ba := eq_of_beq haWf
      have hTrB : truncateBits w bb = bb := eq_of_beq hbWf
      have hNatA : ba.toNat = uintVal ⟨w, false, ba⟩ := by
        unfold uintVal; rw [hTrA]
      have hNatB : bb.toNat = uintVal ⟨w, false, bb⟩ := by
        unfold uintVal; rw [hTrB]
      have hLtA : ba.toNat < intWidthModulus w := by
        rw [hNatA]; exact uintVal_lt_uintMod ⟨w, false, ba⟩
      have hLtB : bb.toNat < intWidthModulus w := by
        rw [hNatB]; exact uintVal_lt_uintMod ⟨w, false, bb⟩
      have hPosB : 0 < bb.toNat := by rw [hNatB]; exact hPos
      have hNe0 : (Int.ofNat bb.toNat == 0) = false := by
        cases hI : (Int.ofNat bb.toNat == 0) with
        | false => rfl
        | true =>
          have hZ : bb.toNat = 0 := Int.ofNat.inj (eq_of_beq hI)
          rw [hZ] at hPosB
          nomatch hPosB
      have hDivZ : (true && (Int.ofNat bb.toNat == 0)) = false := by
        rw [hNe0]; rfl
      dsimp only [evalBinOp]
      rw [ite_bool_false (b := BinOp.div.isShift) rfl,
        ite_bool_false (same_uint_guard_false w),
        decodeScalar_unsigned_of_lt hLtA, decodeScalar_unsigned_of_lt hLtB]
      dsimp only [evalArithOp, intTdiv]
      rw [ite_bool_false hDivZ, ite_bool_false (b := (false && true && _)) rfl,
        truncateScalar_unsigned_eq]
      dsimp only
      rw [ite_bool_false (b := (_ && BinOp.div.isUnchecked))
          (Bool.and_false _),
        ite_bool_false (b := BinOp.div.isOverflowing) rfl,
        truncateBits_bvOfInt_ofNat_eq w (Nat.div ba.toNat bb.toNat),
        nat_mod_eq_of_lt
          (Nat.lt_of_le_of_lt (nat_div_le_self ba.toNat bb.toNat) hLtA),
        hNatA, hNatB]
      rfl

private theorem evalBinOp_div_uint_zero_ub {w : IntWidth} {a b : ScalarVal}
    (hA : checkVal (.scalar a) (.int w false) = true)
    (hB : checkVal (.scalar b) (.int w false) = true)
    (hZero : uintVal b = 0) :
    evalBinOp .div (.scalar a) (.scalar b) = .error .undefined := by
  let ⟨haW, haS, haWf⟩ := checkVal_uint_elim hA
  let ⟨hbW, hbS, hbWf⟩ := checkVal_uint_elim hB
  cases a with
  | mk wa sa ba =>
    cases b with
    | mk wb sb bb =>
      dsimp only at haW haS haWf hbW hbS hbWf
      subst wa; subst wb; subst sa; subst sb
      have hTrA : truncateBits w ba = ba := eq_of_beq haWf
      have hTrB : truncateBits w bb = bb := eq_of_beq hbWf
      have hNatA : ba.toNat = uintVal ⟨w, false, ba⟩ := by
        unfold uintVal; rw [hTrA]
      have hNatB : bb.toNat = uintVal ⟨w, false, bb⟩ := by
        unfold uintVal; rw [hTrB]
      have hLtA : ba.toNat < intWidthModulus w := by
        rw [hNatA]; exact uintVal_lt_uintMod ⟨w, false, ba⟩
      have hLtB : bb.toNat < intWidthModulus w := by
        rw [hNatB]; exact uintVal_lt_uintMod ⟨w, false, bb⟩
      have hZeroB : bb.toNat = 0 := by rw [hNatB]; exact hZero
      dsimp only [evalBinOp]
      rw [ite_bool_false (b := BinOp.div.isShift) rfl,
        ite_bool_false (same_uint_guard_false w),
        decodeScalar_unsigned_of_lt hLtA, decodeScalar_unsigned_of_lt hLtB,
        hZeroB]
      rfl

private theorem evalBinOp_rem_uint_ok {w : IntWidth} {a b : ScalarVal}
    (hA : checkVal (.scalar a) (.int w false) = true)
    (hB : checkVal (.scalar b) (.int w false) = true)
    (hPos : 0 < uintVal b) :
    evalBinOp .rem (.scalar a) (.scalar b) =
      .ok (.scalar (mkUint w (Nat.mod (uintVal a) (uintVal b)))) := by
  let ⟨haW, haS, haWf⟩ := checkVal_uint_elim hA
  let ⟨hbW, hbS, hbWf⟩ := checkVal_uint_elim hB
  cases a with
  | mk wa sa ba =>
    cases b with
    | mk wb sb bb =>
      dsimp only at haW haS haWf hbW hbS hbWf
      subst wa; subst wb; subst sa; subst sb
      have hTrA : truncateBits w ba = ba := eq_of_beq haWf
      have hTrB : truncateBits w bb = bb := eq_of_beq hbWf
      have hNatA : ba.toNat = uintVal ⟨w, false, ba⟩ := by
        unfold uintVal; rw [hTrA]
      have hNatB : bb.toNat = uintVal ⟨w, false, bb⟩ := by
        unfold uintVal; rw [hTrB]
      have hLtA : ba.toNat < intWidthModulus w := by
        rw [hNatA]; exact uintVal_lt_uintMod ⟨w, false, ba⟩
      have hLtB : bb.toNat < intWidthModulus w := by
        rw [hNatB]; exact uintVal_lt_uintMod ⟨w, false, bb⟩
      have hPosB : 0 < bb.toNat := by rw [hNatB]; exact hPos
      have hNe0 : (Int.ofNat bb.toNat == 0) = false := by
        cases hI : (Int.ofNat bb.toNat == 0) with
        | false => rfl
        | true =>
          have hZ : bb.toNat = 0 := Int.ofNat.inj (eq_of_beq hI)
          rw [hZ] at hPosB
          nomatch hPosB
      have hDivZ : (true && (Int.ofNat bb.toNat == 0)) = false := by
        rw [hNe0]; rfl
      dsimp only [evalBinOp]
      rw [ite_bool_false (b := BinOp.rem.isShift) rfl,
        ite_bool_false (same_uint_guard_false w),
        decodeScalar_unsigned_of_lt hLtA, decodeScalar_unsigned_of_lt hLtB]
      dsimp only [evalArithOp, intTmod]
      rw [ite_bool_false hDivZ, ite_bool_false (b := (false && true && _)) rfl,
        truncateScalar_unsigned_eq]
      dsimp only
      rw [ite_bool_false (b := (_ && BinOp.rem.isUnchecked))
          (Bool.and_false _),
        ite_bool_false (b := BinOp.rem.isOverflowing) rfl,
        truncateBits_bvOfInt_ofNat_eq w (Nat.mod ba.toNat bb.toNat),
        nat_mod_eq_of_lt (Nat.lt_trans (nat_mod_lt ba.toNat hPosB) hLtB),
        hNatA, hNatB]
      rfl

private theorem evalBinOp_rem_uint_zero_ub {w : IntWidth} {a b : ScalarVal}
    (hA : checkVal (.scalar a) (.int w false) = true)
    (hB : checkVal (.scalar b) (.int w false) = true)
    (hZero : uintVal b = 0) :
    evalBinOp .rem (.scalar a) (.scalar b) = .error .undefined := by
  let ⟨haW, haS, haWf⟩ := checkVal_uint_elim hA
  let ⟨hbW, hbS, hbWf⟩ := checkVal_uint_elim hB
  cases a with
  | mk wa sa ba =>
    cases b with
    | mk wb sb bb =>
      dsimp only at haW haS haWf hbW hbS hbWf
      subst wa; subst wb; subst sa; subst sb
      have hTrA : truncateBits w ba = ba := eq_of_beq haWf
      have hTrB : truncateBits w bb = bb := eq_of_beq hbWf
      have hNatA : ba.toNat = uintVal ⟨w, false, ba⟩ := by
        unfold uintVal; rw [hTrA]
      have hNatB : bb.toNat = uintVal ⟨w, false, bb⟩ := by
        unfold uintVal; rw [hTrB]
      have hLtA : ba.toNat < intWidthModulus w := by
        rw [hNatA]; exact uintVal_lt_uintMod ⟨w, false, ba⟩
      have hLtB : bb.toNat < intWidthModulus w := by
        rw [hNatB]; exact uintVal_lt_uintMod ⟨w, false, bb⟩
      have hZeroB : bb.toNat = 0 := by rw [hNatB]; exact hZero
      dsimp only [evalBinOp]
      rw [ite_bool_false (b := BinOp.rem.isShift) rfl,
        ite_bool_false (same_uint_guard_false w),
        decodeScalar_unsigned_of_lt hLtA, decodeScalar_unsigned_of_lt hLtB,
        hZeroB]
      rfl

private theorem evalBinOp_add_uint_no_ovf {w : IntWidth} {a b : ScalarVal}
    (hA : checkVal (.scalar a) (.int w false) = true)
    (hB : checkVal (.scalar b) (.int w false) = true)
    (hLt : uintVal a + uintVal b < uintMod w) :
    evalBinOp .add (.scalar a) (.scalar b) =
      .ok (.scalar (mkUint w (uintVal a + uintVal b))) := by
  let ⟨haW, haS, haWf⟩ := checkVal_uint_elim hA
  let ⟨hbW, hbS, hbWf⟩ := checkVal_uint_elim hB
  cases a with
  | mk wa sa ba =>
    cases b with
    | mk wb sb bb =>
      dsimp only at haW haS haWf hbW hbS hbWf
      subst wa; subst wb; subst sa; subst sb
      have hTrA : truncateBits w ba = ba := eq_of_beq haWf
      have hTrB : truncateBits w bb = bb := eq_of_beq hbWf
      have hNatA : ba.toNat = uintVal ⟨w, false, ba⟩ := by
        unfold uintVal; rw [hTrA]
      have hNatB : bb.toNat = uintVal ⟨w, false, bb⟩ := by
        unfold uintVal; rw [hTrB]
      have hLtA : ba.toNat < intWidthModulus w := by
        rw [hNatA]; exact uintVal_lt_uintMod ⟨w, false, ba⟩
      have hLtB : bb.toNat < intWidthModulus w := by
        rw [hNatB]; exact uintVal_lt_uintMod ⟨w, false, bb⟩
      rw [evalBinOp_add_unsigned_eq w hLtA hLtB, hNatA, hNatB,
        nat_mod_eq_of_lt hLt, mkUint_eq_ofNat_of_lt hLt]

private theorem evalBinOp_sub_uint_no_underflow {w : IntWidth}
    {a b : ScalarVal}
    (hA : checkVal (.scalar a) (.int w false) = true)
    (hB : checkVal (.scalar b) (.int w false) = true)
    (hLe : uintVal b ≤ uintVal a) :
    evalBinOp .sub (.scalar a) (.scalar b) =
      .ok (.scalar (mkUint w (uintVal a - uintVal b))) := by
  let ⟨haW, haS, haWf⟩ := checkVal_uint_elim hA
  let ⟨hbW, hbS, hbWf⟩ := checkVal_uint_elim hB
  cases a with
  | mk wa sa ba =>
    cases b with
    | mk wb sb bb =>
      dsimp only at haW haS haWf hbW hbS hbWf
      subst wa; subst wb; subst sa; subst sb
      have hTrA : truncateBits w ba = ba := eq_of_beq haWf
      have hTrB : truncateBits w bb = bb := eq_of_beq hbWf
      have hNatA : ba.toNat = uintVal ⟨w, false, ba⟩ := by
        unfold uintVal; rw [hTrA]
      have hNatB : bb.toNat = uintVal ⟨w, false, bb⟩ := by
        unfold uintVal; rw [hTrB]
      have hLtA : ba.toNat < intWidthModulus w := by
        rw [hNatA]; exact uintVal_lt_uintMod ⟨w, false, ba⟩
      have hLtB : bb.toNat < intWidthModulus w := by
        rw [hNatB]; exact uintVal_lt_uintMod ⟨w, false, bb⟩
      have hDiffLt : uintVal ⟨w, false, ba⟩ - uintVal ⟨w, false, bb⟩ <
          uintMod w :=
        Nat.lt_of_le_of_lt (Nat.sub_le _ _) (uintVal_lt_uintMod ⟨w, false, ba⟩)
      rw [evalBinOp_sub_unsigned_eq w hLtA hLtB, hNatA, hNatB,
        nat_wrapping_sub_of_le w (uintVal_lt_uintMod ⟨w, false, ba⟩) hLe,
        mkUint_eq_ofNat_of_lt hDiffLt]

private theorem evalBinOp_addUnchecked_uint_ok {w : IntWidth}
    {a b : ScalarVal}
    (hA : checkVal (.scalar a) (.int w false) = true)
    (hB : checkVal (.scalar b) (.int w false) = true)
    (hLt : uintVal a + uintVal b < uintMod w) :
    evalBinOp .addUnchecked (.scalar a) (.scalar b) =
      .ok (.scalar (mkUint w (uintVal a + uintVal b))) := by
  let ⟨haW, haS, haWf⟩ := checkVal_uint_elim hA
  let ⟨hbW, hbS, hbWf⟩ := checkVal_uint_elim hB
  cases a with
  | mk wa sa ba =>
    cases b with
    | mk wb sb bb =>
      dsimp only at haW haS haWf hbW hbS hbWf
      subst wa; subst wb; subst sa; subst sb
      have hTrA : truncateBits w ba = ba := eq_of_beq haWf
      have hTrB : truncateBits w bb = bb := eq_of_beq hbWf
      have hNatA : ba.toNat = uintVal ⟨w, false, ba⟩ := by
        unfold uintVal; rw [hTrA]
      have hNatB : bb.toNat = uintVal ⟨w, false, bb⟩ := by
        unfold uintVal; rw [hTrB]
      have hLtA : ba.toNat < intWidthModulus w := by
        rw [hNatA]; exact uintVal_lt_uintMod ⟨w, false, ba⟩
      have hLtB : bb.toNat < intWidthModulus w := by
        rw [hNatB]; exact uintVal_lt_uintMod ⟨w, false, bb⟩
      have hSumLt : ba.toNat + bb.toNat < intWidthModulus w := by
        rw [hNatA, hNatB]; exact hLt
      rw [evalBinOp_addUnchecked_unsigned_of_lt w hLtA hLtB hSumLt,
        hNatA, hNatB, mkUint_eq_ofNat_of_lt hLt]

private theorem evalBinOp_addUnchecked_uint_ub {w : IntWidth}
    {a b : ScalarVal}
    (hA : checkVal (.scalar a) (.int w false) = true)
    (hB : checkVal (.scalar b) (.int w false) = true)
    (hOvf : uintMod w ≤ uintVal a + uintVal b) :
    evalBinOp .addUnchecked (.scalar a) (.scalar b) = .error .undefined := by
  let ⟨haW, haS, haWf⟩ := checkVal_uint_elim hA
  let ⟨hbW, hbS, hbWf⟩ := checkVal_uint_elim hB
  cases a with
  | mk wa sa ba =>
    cases b with
    | mk wb sb bb =>
      dsimp only at haW haS haWf hbW hbS hbWf
      subst wa; subst wb; subst sa; subst sb
      have hTrA : truncateBits w ba = ba := eq_of_beq haWf
      have hTrB : truncateBits w bb = bb := eq_of_beq hbWf
      have hNatA : ba.toNat = uintVal ⟨w, false, ba⟩ := by
        unfold uintVal; rw [hTrA]
      have hNatB : bb.toNat = uintVal ⟨w, false, bb⟩ := by
        unfold uintVal; rw [hTrB]
      have hLtA : ba.toNat < intWidthModulus w := by
        rw [hNatA]; exact uintVal_lt_uintMod ⟨w, false, ba⟩
      have hLtB : bb.toNat < intWidthModulus w := by
        rw [hNatB]; exact uintVal_lt_uintMod ⟨w, false, bb⟩
      have hOvfB : uintMod w ≤ ba.toNat + bb.toNat := by
        rw [hNatA, hNatB]; exact hOvf
      dsimp only [evalBinOp]
      rw [ite_bool_false (b := BinOp.addUnchecked.isShift) rfl,
        ite_bool_false (same_uint_guard_false w),
        decodeScalar_unsigned_of_lt hLtA, decodeScalar_unsigned_of_lt hLtB]
      dsimp only [evalArithOp]
      rw [ite_bool_false (b := (false && _)) rfl,
        ite_bool_false (b := (false && false && _)) rfl,
        show Int.ofNat ba.toNat + Int.ofNat bb.toNat =
          Int.ofNat (ba.toNat + bb.toNat) from rfl,
        truncateScalar_unsigned_eq]
      dsimp only
      rw [ite_bool_false (b := false) rfl,
        unsigned_overflow_flag_eq w (Int.ofNat (ba.toNat + bb.toNat)),
        unsigned_nat_overflow_decide_eq_ble w (ba.toNat + bb.toNat),
        (nat_ble_iff _ _).mpr hOvfB]
      rfl

/-! ## Operational Execution Proofs & UB Negative Soundness Witnesses -/

/-- `uN::overflowing_add` executes cleanly in Profile v2 across all six
unsigned widths, preserves caller memory, and returns
`overflowingPairVal w (specOverflowingAdd w (uintVal a) (uintVal b))`. -/
theorem uintOverflowingAdd_exec (w : IntWidth) (cm : CallerMemory)
    (a b : ScalarVal) (hCM : validCallerMemory cm = true)
    (hA : checkVal (.scalar a) (.int w false) = true)
    (hB : checkVal (.scalar b) (.int w false) = true) :
    PureStdlibResultV2 (uintOverflowingAddBody w)
      { args := [.scalar a, .scalar b], callerMem := cm }
      (overflowingPairVal w
        (specOverflowingAdd w (uintVal a) (uintVal b))) := by
  have hInit : initStateV2 (stdlibProg (uintOverflowingAddBody w))
      { args := [.scalar a, .scalar b], callerMem := cm } =
      .ok (stdlibState cm 0 0
        [.immediate none, .immediate (some (.scalar a)),
         .immediate (some (.scalar b))]) := by
    have hChkArgs : checkArgsMatchV2 [.scalar a, .scalar b]
        [.int w false, .int w false] = true := by
      change (checkVal (.scalar a) (.int w false) &&
        (checkVal (.scalar b) (.int w false) && true)) = true
      rw [hA, hB]; rfl
    exact stdlib_init_ok hCM
      (by cases w <;> rfl) (by cases w <;> rfl) (by cases w <;> rfl)
      (by cases w <;> rfl) (by cases w <;> rfl) (by cases w <;> rfl)
      (by cases w <;> rfl) hChkArgs
      (by cases w <;> rfl) (by cases w <;> rfl)
      (by cases w <;> rfl) (by cases w <;> rfl) (by cases w <;> rfl)
  apply pureStdlibResultV2_of_runs hInit
  let resV := overflowingPairVal w
    (specOverflowingAdd w (uintVal a) (uintVal b))
  have hResChk : checkValV2 resV (.tuple [.int w false, .bool]) = true :=
    checkValV2_tuple2 (checkValV2_mkUint w _) rfl
  apply runsV2_step (s' := stdlibState cm 0 1
    [.immediate (some resV), .immediate (some (.scalar a)),
     .immediate (some (.scalar b))])
  · exact stdlib_assign_local_ok rfl rfl rfl
      (stdlib_evalRvalueV2_binaryOp_ok (fun h => by cases h)
        (stdlib_evalPrimitiveOperandV2_copy_local
          rfl rfl (by cases w <;> rfl) (by cases w <;> rfl))
        (stdlib_evalPrimitiveOperandV2_copy_local
          rfl rfl (by cases w <;> rfl) (by cases w <;> rfl))
        (evalBinOp_addWithOverflow_uint_all hA hB))
      (stdlib_writePlaceDestV2_local_imm hResChk rfl rfl) rfl
  apply runsV2_done (out := .returned ⟨resV, cm⟩)
  · exact stdlib_return_ok hCM rfl rfl rfl rfl rfl rfl rfl
      (by cases w <;> rfl) (by cases w <;> rfl) (by cases w <;> rfl)
      (by cases w <;> rfl)
  · rfl

/-- `uN::overflowing_sub` executes cleanly in Profile v2 across all six
unsigned widths, preserves caller memory, and returns
`overflowingPairVal w (specOverflowingSub w (uintVal a) (uintVal b))`. -/
theorem uintOverflowingSub_exec (w : IntWidth) (cm : CallerMemory)
    (a b : ScalarVal) (hCM : validCallerMemory cm = true)
    (hA : checkVal (.scalar a) (.int w false) = true)
    (hB : checkVal (.scalar b) (.int w false) = true) :
    PureStdlibResultV2 (uintOverflowingSubBody w)
      { args := [.scalar a, .scalar b], callerMem := cm }
      (overflowingPairVal w
        (specOverflowingSub w (uintVal a) (uintVal b))) := by
  have hInit : initStateV2 (stdlibProg (uintOverflowingSubBody w))
      { args := [.scalar a, .scalar b], callerMem := cm } =
      .ok (stdlibState cm 0 0
        [.immediate none, .immediate (some (.scalar a)),
         .immediate (some (.scalar b))]) := by
    have hChkArgs : checkArgsMatchV2 [.scalar a, .scalar b]
        [.int w false, .int w false] = true := by
      change (checkVal (.scalar a) (.int w false) &&
        (checkVal (.scalar b) (.int w false) && true)) = true
      rw [hA, hB]; rfl
    exact stdlib_init_ok hCM
      (by cases w <;> rfl) (by cases w <;> rfl) (by cases w <;> rfl)
      (by cases w <;> rfl) (by cases w <;> rfl) (by cases w <;> rfl)
      (by cases w <;> rfl) hChkArgs
      (by cases w <;> rfl) (by cases w <;> rfl)
      (by cases w <;> rfl) (by cases w <;> rfl) (by cases w <;> rfl)
  apply pureStdlibResultV2_of_runs hInit
  let resV := overflowingPairVal w
    (specOverflowingSub w (uintVal a) (uintVal b))
  have hResChk : checkValV2 resV (.tuple [.int w false, .bool]) = true :=
    checkValV2_tuple2 (checkValV2_mkUint w _) rfl
  apply runsV2_step (s' := stdlibState cm 0 1
    [.immediate (some resV), .immediate (some (.scalar a)),
     .immediate (some (.scalar b))])
  · exact stdlib_assign_local_ok rfl rfl rfl
      (stdlib_evalRvalueV2_binaryOp_ok (fun h => by cases h)
        (stdlib_evalPrimitiveOperandV2_copy_local
          rfl rfl (by cases w <;> rfl) (by cases w <;> rfl))
        (stdlib_evalPrimitiveOperandV2_copy_local
          rfl rfl (by cases w <;> rfl) (by cases w <;> rfl))
        (evalBinOp_subWithOverflow_uint_all hA hB))
      (stdlib_writePlaceDestV2_local_imm hResChk rfl rfl) rfl
  apply runsV2_done (out := .returned ⟨resV, cm⟩)
  · exact stdlib_return_ok hCM rfl rfl rfl rfl rfl rfl rfl
      (by cases w <;> rfl) (by cases w <;> rfl) (by cases w <;> rfl)
      (by cases w <;> rfl)
  · rfl

/-- `uN::overflowing_mul` executes cleanly in Profile v2 across all six
unsigned widths (including `u128`), preserves caller memory, and returns
`overflowingPairVal w (specOverflowingMul w (uintVal a) (uintVal b))`. -/
theorem uintOverflowingMul_exec (w : IntWidth) (cm : CallerMemory)
    (a b : ScalarVal) (hCM : validCallerMemory cm = true)
    (hA : checkVal (.scalar a) (.int w false) = true)
    (hB : checkVal (.scalar b) (.int w false) = true) :
    PureStdlibResultV2 (uintOverflowingMulBody w)
      { args := [.scalar a, .scalar b], callerMem := cm }
      (overflowingPairVal w
        (specOverflowingMul w (uintVal a) (uintVal b))) := by
  have hInit : initStateV2 (stdlibProg (uintOverflowingMulBody w))
      { args := [.scalar a, .scalar b], callerMem := cm } =
      .ok (stdlibState cm 0 0
        [.immediate none, .immediate (some (.scalar a)),
         .immediate (some (.scalar b))]) := by
    have hChkArgs : checkArgsMatchV2 [.scalar a, .scalar b]
        [.int w false, .int w false] = true := by
      change (checkVal (.scalar a) (.int w false) &&
        (checkVal (.scalar b) (.int w false) && true)) = true
      rw [hA, hB]; rfl
    exact stdlib_init_ok hCM
      (by cases w <;> rfl) (by cases w <;> rfl) (by cases w <;> rfl)
      (by cases w <;> rfl) (by cases w <;> rfl) (by cases w <;> rfl)
      (by cases w <;> rfl) hChkArgs
      (by cases w <;> rfl) (by cases w <;> rfl)
      (by cases w <;> rfl) (by cases w <;> rfl) (by cases w <;> rfl)
  apply pureStdlibResultV2_of_runs hInit
  let resV := overflowingPairVal w
    (specOverflowingMul w (uintVal a) (uintVal b))
  have hResChk : checkValV2 resV (.tuple [.int w false, .bool]) = true :=
    checkValV2_tuple2 (checkValV2_mkUint w _) rfl
  apply runsV2_step (s' := stdlibState cm 0 1
    [.immediate (some resV), .immediate (some (.scalar a)),
     .immediate (some (.scalar b))])
  · exact stdlib_assign_local_ok rfl rfl rfl
      (stdlib_evalRvalueV2_binaryOp_ok (fun h => by cases h)
        (stdlib_evalPrimitiveOperandV2_copy_local
          rfl rfl (by cases w <;> rfl) (by cases w <;> rfl))
        (stdlib_evalPrimitiveOperandV2_copy_local
          rfl rfl (by cases w <;> rfl) (by cases w <;> rfl))
        (evalBinOp_mulWithOverflow_uint_all hA hB))
      (stdlib_writePlaceDestV2_local_imm hResChk rfl rfl) rfl
  apply runsV2_done (out := .returned ⟨resV, cm⟩)
  · exact stdlib_return_ok hCM rfl rfl rfl rfl rfl rfl rfl
      (by cases w <;> rfl) (by cases w <;> rfl) (by cases w <;> rfl)
      (by cases w <;> rfl)
  · rfl

/-- `uN::is_multiple_of` executes cleanly in Profile v2 across all six unsigned
widths (including `rhs = 0`), preserves caller memory, and returns
`.bool (specIsMultipleOf (uintVal a) (uintVal b))`. -/
theorem uintIsMultipleOf_exec (w : IntWidth) (cm : CallerMemory)
    (a b : ScalarVal) (hCM : validCallerMemory cm = true)
    (hA : checkVal (.scalar a) (.int w false) = true)
    (hB : checkVal (.scalar b) (.int w false) = true) :
    PureStdlibResultV2 (uintIsMultipleOfBody w)
      { args := [.scalar a, .scalar b], callerMem := cm }
      (.bool (specIsMultipleOf (uintVal a) (uintVal b))) := by
  have hInit : initStateV2 (stdlibProg (uintIsMultipleOfBody w))
      { args := [.scalar a, .scalar b], callerMem := cm } =
      .ok (stdlibState cm 0 0
        [.immediate none, .immediate (some (.scalar a)),
         .immediate (some (.scalar b)), .immediate none, .immediate none]) := by
    have hChkArgs : checkArgsMatchV2 [.scalar a, .scalar b]
        [.int w false, .int w false] = true := by
      change (checkVal (.scalar a) (.int w false) &&
        (checkVal (.scalar b) (.int w false) && true)) = true
      rw [hA, hB]; rfl
    exact stdlib_init_ok hCM
      (by cases w <;> rfl) (by cases w <;> rfl) (by cases w <;> rfl)
      (by cases w <;> rfl) (by cases w <;> rfl) (by cases w <;> rfl)
      (by cases w <;> rfl) hChkArgs
      (by cases w <;> rfl) (by cases w <;> rfl)
      (by cases w <;> rfl) (by cases w <;> rfl) (by cases w <;> rfl)
  apply pureStdlibResultV2_of_runs hInit
  have h0Lt : (0 : Nat) < uintMod w := uintMod_pos w
  have hUVal0 : uintVal (mkUint w 0) = 0 := by
    rw [uintVal_mkUint, nat_zero_mod]
  have hEqB0 : evalBinOp .eq (.scalar b) (.scalar (mkUint w 0)) =
      .ok (.bool (Nat.beq (uintVal b) 0)) := by
    rw [evalBinOp_eq_uint_all hB (checkValV2_mkUint w 0), hUVal0]
  -- bb0 stmt 0: _3 = (_2 == 0uN)
  apply runsV2_step (s' := stdlibState cm 0 1
    [.immediate none, .immediate (some (.scalar a)),
     .immediate (some (.scalar b)),
     .immediate (some (.bool (Nat.beq (uintVal b) 0))),
     .immediate none])
  · exact stdlib_assign_local_ok rfl rfl rfl
      (stdlib_evalRvalueV2_binaryOp_ok (fun h => by cases h)
        (stdlib_evalPrimitiveOperandV2_copy_local
          rfl rfl (by cases w <;> rfl) (by cases w <;> rfl))
        (numAlign_evalPrimitiveOperandV2_const_uint h0Lt) hEqB0)
      (stdlib_writePlaceDestV2_local_imm rfl rfl rfl) rfl
  unfold specIsMultipleOf
  cases hBZ : Nat.beq (uintVal b) 0 with
  | true =>
    dsimp only
    -- bb0 term: switchInt(_3 = true) -> bb1
    apply runsV2_step (s' := stdlibState cm 1 0
      [.immediate none, .immediate (some (.scalar a)),
       .immediate (some (.scalar b)), .immediate (some (.bool true)),
       .immediate none])
    · exact stdlib_switchInt_bool_ok rfl rfl rfl rfl
        (stdlib_evalPrimitiveOperandV2_copy_local rfl rfl rfl rfl) rfl
    have hEqA0 : evalBinOp .eq (.scalar a) (.scalar (mkUint w 0)) =
        .ok (.bool (Nat.beq (uintVal a) 0)) := by
      rw [evalBinOp_eq_uint_all hA (checkValV2_mkUint w 0), hUVal0]
    -- bb1 stmt 0: _0 = (_1 == 0uN)
    apply runsV2_step (s' := stdlibState cm 1 1
      [.immediate (some (.bool (Nat.beq (uintVal a) 0))),
       .immediate (some (.scalar a)), .immediate (some (.scalar b)),
       .immediate (some (.bool true)), .immediate none])
    · exact stdlib_assign_local_ok rfl rfl rfl
        (stdlib_evalRvalueV2_binaryOp_ok (fun h => by cases h)
          (stdlib_evalPrimitiveOperandV2_copy_local
            rfl rfl (by cases w <;> rfl) (by cases w <;> rfl))
          (numAlign_evalPrimitiveOperandV2_const_uint h0Lt) hEqA0)
        (stdlib_writePlaceDestV2_local_imm rfl rfl rfl) rfl
    apply runsV2_done (out := .returned ⟨.bool (Nat.beq (uintVal a) 0), cm⟩)
    · exact stdlib_return_ok hCM rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    · rfl
  | false =>
    dsimp only
    have hBPos : 0 < uintVal b := by
      cases hBVal : uintVal b with
      | zero => rw [hBVal] at hBZ; cases hBZ
      | succ k => exact Nat.zero_lt_succ k
    -- bb0 term: switchInt(_3 = false) -> bb2
    apply runsV2_step (s' := stdlibState cm 2 0
      [.immediate none, .immediate (some (.scalar a)),
       .immediate (some (.scalar b)), .immediate (some (.bool false)),
       .immediate none])
    · exact stdlib_switchInt_bool_ok rfl rfl rfl rfl
        (stdlib_evalPrimitiveOperandV2_copy_local rfl rfl rfl rfl) rfl
    let remSv := mkUint w (Nat.mod (uintVal a) (uintVal b))
    -- bb2 stmt 0: _4 = Rem(_1, _2)
    apply runsV2_step (s' := stdlibState cm 2 1
      [.immediate none, .immediate (some (.scalar a)),
       .immediate (some (.scalar b)), .immediate (some (.bool false)),
       .immediate (some (.scalar remSv))])
    · exact stdlib_assign_local_ok rfl rfl rfl
        (stdlib_evalRvalueV2_binaryOp_ok (fun h => by cases h)
          (stdlib_evalPrimitiveOperandV2_copy_local
            rfl rfl (by cases w <;> rfl) (by cases w <;> rfl))
          (stdlib_evalPrimitiveOperandV2_copy_local
            rfl rfl (by cases w <;> rfl) (by cases w <;> rfl))
          (evalBinOp_rem_uint_ok hA hB hBPos))
        (stdlib_writePlaceDestV2_local_imm (checkValV2_mkUint w _) rfl rfl) rfl
    have hRemLt : Nat.mod (uintVal a) (uintVal b) < uintMod w := by
      let ⟨hbW, _, _⟩ := checkVal_uint_elim hB
      have hBLt : uintVal b < uintMod w := by
        rw [← hbW]; exact uintVal_lt_uintMod b
      exact Nat.lt_trans (nat_mod_lt (uintVal a) hBPos) hBLt
    have hUValRem : uintVal remSv = Nat.mod (uintVal a) (uintVal b) := by
      unfold remSv
      rw [uintVal_mkUint, nat_mod_eq_of_lt hRemLt]
    have hEqR0 : evalBinOp .eq (.scalar remSv) (.scalar (mkUint w 0)) =
        .ok (.bool (Nat.beq (Nat.mod (uintVal a) (uintVal b)) 0)) := by
      rw [evalBinOp_eq_uint_all (checkValV2_mkUint w _)
        (checkValV2_mkUint w 0), hUValRem, hUVal0]
    -- bb2 stmt 1: _0 = (_4 == 0uN)
    apply runsV2_step (s' := stdlibState cm 2 2
      [.immediate (some (.bool (Nat.beq (Nat.mod (uintVal a) (uintVal b)) 0))),
       .immediate (some (.scalar a)), .immediate (some (.scalar b)),
       .immediate (some (.bool false)), .immediate (some (.scalar remSv))])
    · exact stdlib_assign_local_ok rfl rfl rfl
        (stdlib_evalRvalueV2_binaryOp_ok (fun h => by cases h)
          (stdlib_evalPrimitiveOperandV2_copy_local
            rfl rfl (by cases w <;> rfl) (by cases w <;> rfl))
          (numAlign_evalPrimitiveOperandV2_const_uint h0Lt) hEqR0)
        (stdlib_writePlaceDestV2_local_imm rfl rfl rfl) rfl
    apply runsV2_done
      (out := .returned
        ⟨.bool (Nat.beq (Nat.mod (uintVal a) (uintVal b)) 0), cm⟩)
    · exact stdlib_return_ok hCM rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    · rfl

private theorem init_uintDivCeil (w : IntWidth) (cm : CallerMemory)
    (a b : ScalarVal) (hCM : validCallerMemory cm = true)
    (hA : checkVal (.scalar a) (.int w false) = true)
    (hB : checkVal (.scalar b) (.int w false) = true) :
    initStateV2 (stdlibProg (uintDivCeilBody w))
      { args := [.scalar a, .scalar b], callerMem := cm } =
      .ok (stdlibState cm 0 0
        [.immediate none, .immediate (some (.scalar a)),
         .immediate (some (.scalar b)), .immediate none, .immediate none,
         .immediate none]) := by
  have hChkArgs : checkArgsMatchV2 [.scalar a, .scalar b]
      [.int w false, .int w false] = true := by
    change (checkVal (.scalar a) (.int w false) &&
      (checkVal (.scalar b) (.int w false) && true)) = true
    rw [hA, hB]; rfl
  exact stdlib_init_ok hCM
    (by cases w <;> rfl) (by cases w <;> rfl) (by cases w <;> rfl)
    (by cases w <;> rfl) (by cases w <;> rfl) (by cases w <;> rfl)
    (by cases w <;> rfl) hChkArgs
    (by cases w <;> rfl) (by cases w <;> rfl)
    (by cases w <;> rfl) (by cases w <;> rfl) (by cases w <;> rfl)

/-- `uN::div_ceil` executes cleanly in Profile v2 across all six unsigned widths
when `0 < uintVal b`, preserves caller memory, and returns
`mkUint w (specDivCeil (uintVal a) (uintVal b))`. -/
theorem uintDivCeil_exec (w : IntWidth) (cm : CallerMemory)
    (a b : ScalarVal) (hCM : validCallerMemory cm = true)
    (hA : checkVal (.scalar a) (.int w false) = true)
    (hB : checkVal (.scalar b) (.int w false) = true)
    (hPos : 0 < uintVal b) :
    PureStdlibResultV2 (uintDivCeilBody w)
      { args := [.scalar a, .scalar b], callerMem := cm }
      (.scalar (mkUint w (specDivCeil (uintVal a) (uintVal b)))) := by
  let ⟨haW, _, _⟩ := checkVal_uint_elim hA
  let ⟨hbW, _, _⟩ := checkVal_uint_elim hB
  have hALt : uintVal a < uintMod w := by rw [← haW]; exact uintVal_lt_uintMod a
  have hBLt : uintVal b < uintMod w := by rw [← hbW]; exact uintVal_lt_uintMod b
  apply pureStdlibResultV2_of_runs (init_uintDivCeil w cm a b hCM hA hB)
  let q := Nat.div (uintVal a) (uintVal b)
  let r := Nat.mod (uintVal a) (uintVal b)
  let qSv := mkUint w q
  let rSv := mkUint w r
  have h0Lt : (0 : Nat) < uintMod w := uintMod_pos w
  have h1Lt : (1 : Nat) < uintMod w := one_lt_uintMod w
  have hUVal0 : uintVal (mkUint w 0) = 0 := by
    rw [uintVal_mkUint, nat_zero_mod]
  have hUVal1 : uintVal (mkUint w 1) = 1 := by
    rw [uintVal_mkUint, nat_mod_eq_of_lt h1Lt]
  have hQLt : q < uintMod w := Nat.lt_of_le_of_lt (nat_div_le_self _ _) hALt
  have hRLt : r < uintMod w := Nat.lt_trans (nat_mod_lt _ hPos) hBLt
  have hUValQ : uintVal qSv = q := by
    unfold qSv; rw [uintVal_mkUint, nat_mod_eq_of_lt hQLt]
  have hUValR : uintVal rSv = r := by
    unfold rSv; rw [uintVal_mkUint, nat_mod_eq_of_lt hRLt]
  -- bb0 stmt 0: _3 = Div(_1, _2)
  apply runsV2_step (s' := stdlibState cm 0 1
    [.immediate none, .immediate (some (.scalar a)),
     .immediate (some (.scalar b)), .immediate (some (.scalar qSv)),
     .immediate none, .immediate none])
  · exact stdlib_assign_local_ok rfl rfl rfl
      (stdlib_evalRvalueV2_binaryOp_ok (fun h => by cases h)
        (stdlib_evalPrimitiveOperandV2_copy_local
          rfl rfl (by cases w <;> rfl) (by cases w <;> rfl))
        (stdlib_evalPrimitiveOperandV2_copy_local
          rfl rfl (by cases w <;> rfl) (by cases w <;> rfl))
        (evalBinOp_div_uint_ok hA hB hPos))
      (stdlib_writePlaceDestV2_local_imm (checkValV2_mkUint w _) rfl rfl) rfl
  -- bb0 stmt 1: _4 = Rem(_1, _2)
  apply runsV2_step (s' := stdlibState cm 0 2
    [.immediate none, .immediate (some (.scalar a)),
     .immediate (some (.scalar b)), .immediate (some (.scalar qSv)),
     .immediate (some (.scalar rSv)), .immediate none])
  · exact stdlib_assign_local_ok rfl rfl rfl
      (stdlib_evalRvalueV2_binaryOp_ok (fun h => by cases h)
        (stdlib_evalPrimitiveOperandV2_copy_local
          rfl rfl (by cases w <;> rfl) (by cases w <;> rfl))
        (stdlib_evalPrimitiveOperandV2_copy_local
          rfl rfl (by cases w <;> rfl) (by cases w <;> rfl))
        (evalBinOp_rem_uint_ok hA hB hPos))
      (stdlib_writePlaceDestV2_local_imm (checkValV2_mkUint w _) rfl rfl) rfl
  have hLt0R : evalBinOp .lt (.scalar (mkUint w 0)) (.scalar rSv) =
      .ok (.bool (Nat.blt 0 r)) := by
    rw [evalBinOp_lt_uint_all (checkValV2_mkUint w 0) (checkValV2_mkUint w _),
      hUVal0, hUValR]
  -- bb0 stmt 2: _5 = Lt(0, _4)
  apply runsV2_step (s' := stdlibState cm 0 3
    [.immediate none, .immediate (some (.scalar a)),
     .immediate (some (.scalar b)), .immediate (some (.scalar qSv)),
     .immediate (some (.scalar rSv)), .immediate (some (.bool (Nat.blt 0 r)))])
  · exact stdlib_assign_local_ok rfl rfl rfl
      (stdlib_evalRvalueV2_binaryOp_ok (fun h => by cases h)
        (numAlign_evalPrimitiveOperandV2_const_uint h0Lt)
        (stdlib_evalPrimitiveOperandV2_copy_local
          rfl rfl (by cases w <;> rfl) (by cases w <;> rfl))
        hLt0R)
      (stdlib_writePlaceDestV2_local_imm rfl rfl rfl) rfl
  have hSpec : specDivCeil (uintVal a) (uintVal b) =
      if Nat.blt 0 r then q + 1 else q := by
    unfold specDivCeil
    rw [nat_beq_zero_false_of_pos hPos]
    rfl
  rw [hSpec]
  cases hRemPos : Nat.blt 0 r with
  | false =>
    dsimp only
    -- bb0 term: switchInt(_5 = false) -> bb1
    apply runsV2_step (s' := stdlibState cm 1 0
      [.immediate none, .immediate (some (.scalar a)),
       .immediate (some (.scalar b)), .immediate (some (.scalar qSv)),
       .immediate (some (.scalar rSv)), .immediate (some (.bool false))])
    · exact stdlib_switchInt_bool_ok rfl rfl rfl rfl
        (stdlib_evalPrimitiveOperandV2_copy_local rfl rfl rfl rfl) rfl
    -- bb1 stmt 0: _0 = _3
    apply runsV2_step (s' := stdlibState cm 1 1
      [.immediate (some (.scalar qSv)), .immediate (some (.scalar a)),
       .immediate (some (.scalar b)), .immediate (some (.scalar qSv)),
       .immediate (some (.scalar rSv)), .immediate (some (.bool false))])
    · exact stdlib_assign_local_ok rfl rfl rfl
        (stdlib_evalRvalueV2_use_ok
          (numAlign_evalOperandToSlotV2_copy_local rfl rfl
            (by cases w <;> rfl))
          (mirTy_int_beq_refl w false))
        (stdlib_writePlaceDestV2_local_imm (checkValV2_mkUint w _) rfl rfl)
        (by cases w <;> rfl)
    apply runsV2_done (out := .returned ⟨.scalar qSv, cm⟩)
    · exact stdlib_return_ok hCM rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
        (by cases w <;> rfl)
    · rfl
  | true =>
    dsimp only
    -- bb0 term: switchInt(_5 = true) -> bb2
    apply runsV2_step (s' := stdlibState cm 2 0
      [.immediate none, .immediate (some (.scalar a)),
       .immediate (some (.scalar b)), .immediate (some (.scalar qSv)),
       .immediate (some (.scalar rSv)), .immediate (some (.bool true))])
    · exact stdlib_switchInt_bool_ok rfl rfl rfl rfl
        (stdlib_evalPrimitiveOperandV2_copy_local rfl rfl rfl rfl) rfl
    have hQ1Lt : q + 1 < uintMod w := by
      have hCeilEq : specDivCeil (uintVal a) (uintVal b) = q + 1 := by
        rw [hSpec, hRemPos]; rfl
      rw [← hCeilEq]
      exact Nat.lt_of_le_of_lt (specDivCeil_le_self (uintVal a) hPos) hALt
    have hAdd1 : evalBinOp .add (.scalar qSv) (.scalar (mkUint w 1)) =
        .ok (.scalar (mkUint w (q + 1))) := by
      have hSumLt : uintVal qSv + uintVal (mkUint w 1) < uintMod w := by
        rw [hUValQ, hUVal1]; exact hQ1Lt
      have h := evalBinOp_add_uint_no_ovf (checkValV2_mkUint w _)
        (checkValV2_mkUint w 1) hSumLt
      rw [hUValQ, hUVal1] at h
      exact h
    -- bb2 stmt 0: _0 = Add(_3, 1uN)
    apply runsV2_step (s' := stdlibState cm 2 1
      [.immediate (some (.scalar (mkUint w (q + 1)))),
       .immediate (some (.scalar a)), .immediate (some (.scalar b)),
       .immediate (some (.scalar qSv)), .immediate (some (.scalar rSv)),
       .immediate (some (.bool true))])
    · exact stdlib_assign_local_ok rfl rfl rfl
        (stdlib_evalRvalueV2_binaryOp_ok (fun h => by cases h)
          (stdlib_evalPrimitiveOperandV2_copy_local
            rfl rfl (by cases w <;> rfl) (by cases w <;> rfl))
          (numAlign_evalPrimitiveOperandV2_const_uint h1Lt) hAdd1)
        (stdlib_writePlaceDestV2_local_imm (checkValV2_mkUint w _) rfl rfl) rfl
    apply runsV2_done (out := .returned ⟨.scalar (mkUint w (q + 1)), cm⟩)
    · exact stdlib_return_ok hCM rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
        (by cases w <;> rfl)
    · rfl

/-- UB negative soundness witness: `uintDivCeilBody w` reaches
`.fault .undefined` (and fails `WellFormedV2`) when `uintVal b = 0`. -/
theorem uintDivCeil_zero_ub (w : IntWidth) (cm : CallerMemory)
    (a b : ScalarVal) (hCM : validCallerMemory cm = true)
    (hA : checkVal (.scalar a) (.int w false) = true)
    (hB : checkVal (.scalar b) (.int w false) = true)
    (hZero : uintVal b = 0) :
    ReachesResultV2 (stdlibProg (uintDivCeilBody w))
      { args := [.scalar a, .scalar b], callerMem := cm }
      (.fault .undefined) ∧
    ¬ WellFormedV2 (stdlibProg (uintDivCeilBody w))
      { args := [.scalar a, .scalar b], callerMem := cm } := by
  have hInit := init_uintDivCeil w cm a b hCM hA hB
  have hFault : evalStepV2 (stdlibProg (uintDivCeilBody w))
      (stdlibState cm 0 0
        [.immediate none, .immediate (some (.scalar a)),
         .immediate (some (.scalar b)), .immediate none, .immediate none,
         .immediate none]) = .fault .undefined :=
    numAlign_assign_local_rvalue_fault rfl rfl rfl
      (numAlign_evalRvalueV2_binaryOp_fault (fun h => by cases h)
        (stdlib_evalPrimitiveOperandV2_copy_local
          rfl rfl (by cases w <;> rfl) (by cases w <;> rfl))
        (stdlib_evalPrimitiveOperandV2_copy_local
          rfl rfl (by cases w <;> rfl) (by cases w <;> rfl))
        (evalBinOp_div_uint_zero_ub hA hB hZero))
  exact numAlign_ub_of_reaches hInit (.refl _) hFault

private theorem init_uintNextMultipleOf (w : IntWidth) (cm : CallerMemory)
    (a b : ScalarVal) (hCM : validCallerMemory cm = true)
    (hA : checkVal (.scalar a) (.int w false) = true)
    (hB : checkVal (.scalar b) (.int w false) = true) :
    initStateV2 (stdlibProg (uintNextMultipleOfBody w))
      { args := [.scalar a, .scalar b], callerMem := cm } =
      .ok (stdlibState cm 0 0
        [.immediate none, .immediate (some (.scalar a)),
         .immediate (some (.scalar b)), .immediate none, .immediate none,
         .immediate none]) := by
  have hChkArgs : checkArgsMatchV2 [.scalar a, .scalar b]
      [.int w false, .int w false] = true := by
    change (checkVal (.scalar a) (.int w false) &&
      (checkVal (.scalar b) (.int w false) && true)) = true
    rw [hA, hB]; rfl
  exact stdlib_init_ok hCM
    (by cases w <;> rfl) (by cases w <;> rfl) (by cases w <;> rfl)
    (by cases w <;> rfl) (by cases w <;> rfl) (by cases w <;> rfl)
    (by cases w <;> rfl) hChkArgs
    (by cases w <;> rfl) (by cases w <;> rfl)
    (by cases w <;> rfl) (by cases w <;> rfl) (by cases w <;> rfl)

/-- `uN::next_multiple_of` executes cleanly in Profile v2 across all six
unsigned widths when `0 < uintVal b` and
`specNextMultipleOf (uintVal a) (uintVal b) < uintMod w`, preserving caller
memory and returning `mkUint w (specNextMultipleOf (uintVal a) (uintVal b))`.
-/
theorem uintNextMultipleOf_exec (w : IntWidth) (cm : CallerMemory)
    (a b : ScalarVal) (hCM : validCallerMemory cm = true)
    (hA : checkVal (.scalar a) (.int w false) = true)
    (hB : checkVal (.scalar b) (.int w false) = true)
    (hPos : 0 < uintVal b)
    (hFit : specNextMultipleOf (uintVal a) (uintVal b) < uintMod w) :
    PureStdlibResultV2 (uintNextMultipleOfBody w)
      { args := [.scalar a, .scalar b], callerMem := cm }
      (.scalar (mkUint w (specNextMultipleOf (uintVal a) (uintVal b)))) := by
  let ⟨haW, haS, haWf⟩ := checkVal_uint_elim hA
  let ⟨hbW, _, _⟩ := checkVal_uint_elim hB
  have hBLt : uintVal b < uintMod w := by rw [← hbW]; exact uintVal_lt_uintMod b
  apply pureStdlibResultV2_of_runs (init_uintNextMultipleOf w cm a b hCM hA hB)
  let r := Nat.mod (uintVal a) (uintVal b)
  let rSv := mkUint w r
  have h0Lt : (0 : Nat) < uintMod w := uintMod_pos w
  have hUVal0 : uintVal (mkUint w 0) = 0 := by
    rw [uintVal_mkUint, nat_zero_mod]
  have hRLtB : r < uintVal b := nat_mod_lt (uintVal a) hPos
  have hRLtW : r < uintMod w := Nat.lt_trans hRLtB hBLt
  have hUValR : uintVal rSv = r := by
    unfold rSv; rw [uintVal_mkUint, nat_mod_eq_of_lt hRLtW]
  -- bb0 stmt 0: _3 = Rem(_1, _2)
  apply runsV2_step (s' := stdlibState cm 0 1
    [.immediate none, .immediate (some (.scalar a)),
     .immediate (some (.scalar b)), .immediate (some (.scalar rSv)),
     .immediate none, .immediate none])
  · exact stdlib_assign_local_ok rfl rfl rfl
      (stdlib_evalRvalueV2_binaryOp_ok (fun h => by cases h)
        (stdlib_evalPrimitiveOperandV2_copy_local
          rfl rfl (by cases w <;> rfl) (by cases w <;> rfl))
        (stdlib_evalPrimitiveOperandV2_copy_local
          rfl rfl (by cases w <;> rfl) (by cases w <;> rfl))
        (evalBinOp_rem_uint_ok hA hB hPos))
      (stdlib_writePlaceDestV2_local_imm (checkValV2_mkUint w _) rfl rfl) rfl
  have hEqR0 : evalBinOp .eq (.scalar rSv) (.scalar (mkUint w 0)) =
      .ok (.bool (Nat.beq r 0)) := by
    rw [evalBinOp_eq_uint_all (checkValV2_mkUint w _) (checkValV2_mkUint w 0),
      hUValR, hUVal0]
  -- bb0 stmt 1: _4 = (_3 == 0uN)
  apply runsV2_step (s' := stdlibState cm 0 2
    [.immediate none, .immediate (some (.scalar a)),
     .immediate (some (.scalar b)), .immediate (some (.scalar rSv)),
     .immediate (some (.bool (Nat.beq r 0))), .immediate none])
  · exact stdlib_assign_local_ok rfl rfl rfl
      (stdlib_evalRvalueV2_binaryOp_ok (fun h => by cases h)
        (stdlib_evalPrimitiveOperandV2_copy_local
          rfl rfl (by cases w <;> rfl) (by cases w <;> rfl))
        (numAlign_evalPrimitiveOperandV2_const_uint h0Lt) hEqR0)
      (stdlib_writePlaceDestV2_local_imm rfl rfl rfl) rfl
  have hSpec : specNextMultipleOf (uintVal a) (uintVal b) =
      if Nat.beq r 0 then uintVal a else uintVal a + (uintVal b - r) := by
    unfold specNextMultipleOf
    rw [nat_beq_zero_false_of_pos hPos]
    rfl
  rw [hSpec] at hFit
  rw [hSpec]
  cases hRemZ : Nat.beq r 0 with
  | true =>
    -- bb0 term: switchInt(_4 = true) -> bb1
    apply runsV2_step (s' := stdlibState cm 1 0
      [.immediate none, .immediate (some (.scalar a)),
       .immediate (some (.scalar b)), .immediate (some (.scalar rSv)),
       .immediate (some (.bool true)), .immediate none])
    · exact stdlib_switchInt_bool_ok rfl rfl rfl rfl
        (stdlib_evalPrimitiveOperandV2_copy_local rfl rfl rfl rfl) rfl
    -- bb1 stmt 0: _0 = _1
    apply runsV2_step (s' := stdlibState cm 1 1
      [.immediate (some (.scalar a)), .immediate (some (.scalar a)),
       .immediate (some (.scalar b)), .immediate (some (.scalar rSv)),
       .immediate (some (.bool true)), .immediate none])
    · exact stdlib_assign_local_ok rfl rfl rfl
        (stdlib_evalRvalueV2_use_ok
          (numAlign_evalOperandToSlotV2_copy_local rfl rfl
            (by cases w <;> rfl))
          (mirTy_int_beq_refl w false))
        (stdlib_writePlaceDestV2_local_imm hA rfl rfl)
        (by cases w <;> rfl)
    apply runsV2_done (out := .returned ⟨.scalar a, cm⟩)
    · exact stdlib_return_ok hCM rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
        (by cases w <;> rfl)
    · change TerminalOut.returned ⟨.scalar a, cm⟩ =
        TerminalOut.returned ⟨.scalar (mkUint w (uintVal a)), cm⟩
      rw [mkUint_uintVal_eq haW haS haWf]
  | false =>
    rw [hRemZ, ite_bool_false rfl] at hFit
    -- bb0 term: switchInt(_4 = false) -> bb2
    apply runsV2_step (s' := stdlibState cm 2 0
      [.immediate none, .immediate (some (.scalar a)),
       .immediate (some (.scalar b)), .immediate (some (.scalar rSv)),
       .immediate (some (.bool false)), .immediate none])
    · exact stdlib_switchInt_bool_ok rfl rfl rfl rfl
        (stdlib_evalPrimitiveOperandV2_copy_local rfl rfl rfl rfl) rfl
    let deltaSv := mkUint w (uintVal b - r)
    have hSub : evalBinOp .sub (.scalar b) (.scalar rSv) =
        .ok (.scalar deltaSv) := by
      have hLe : uintVal rSv ≤ uintVal b := by
        rw [hUValR]; exact Nat.le_of_lt hRLtB
      have h := evalBinOp_sub_uint_no_underflow hB (checkValV2_mkUint w _) hLe
      rw [hUValR] at h
      exact h
    -- bb2 stmt 0: _5 = Sub(_2, _3)
    apply runsV2_step (s' := stdlibState cm 2 1
      [.immediate none, .immediate (some (.scalar a)),
       .immediate (some (.scalar b)), .immediate (some (.scalar rSv)),
       .immediate (some (.bool false)), .immediate (some (.scalar deltaSv))])
    · exact stdlib_assign_local_ok rfl rfl rfl
        (stdlib_evalRvalueV2_binaryOp_ok (fun h => by cases h)
          (stdlib_evalPrimitiveOperandV2_copy_local
            rfl rfl (by cases w <;> rfl) (by cases w <;> rfl))
          (stdlib_evalPrimitiveOperandV2_copy_local
            rfl rfl (by cases w <;> rfl) (by cases w <;> rfl))
          hSub)
        (stdlib_writePlaceDestV2_local_imm (checkValV2_mkUint w _) rfl rfl) rfl
    have hDeltaLt : uintVal b - r < uintMod w :=
      Nat.lt_of_le_of_lt (Nat.sub_le _ _) hBLt
    have hUValDelta : uintVal deltaSv = uintVal b - r := by
      unfold deltaSv; rw [uintVal_mkUint, nat_mod_eq_of_lt hDeltaLt]
    have hAddU : evalBinOp .addUnchecked (.scalar a) (.scalar deltaSv) =
        .ok (.scalar (mkUint w (uintVal a + (uintVal b - r)))) := by
      have hSumLt : uintVal a + uintVal deltaSv < uintMod w := by
        rw [hUValDelta]; exact hFit
      have h := evalBinOp_addUnchecked_uint_ok hA (checkValV2_mkUint w _) hSumLt
      rw [hUValDelta] at h
      exact h
    -- bb2 stmt 1: _0 = AddUnchecked(_1, _5)
    apply runsV2_step (s' := stdlibState cm 2 2
      [.immediate (some (.scalar (mkUint w (uintVal a + (uintVal b - r))))),
       .immediate (some (.scalar a)), .immediate (some (.scalar b)),
       .immediate (some (.scalar rSv)), .immediate (some (.bool false)),
       .immediate (some (.scalar deltaSv))])
    · exact stdlib_assign_local_ok rfl rfl rfl
        (stdlib_evalRvalueV2_binaryOp_ok (fun h => by cases h)
          (stdlib_evalPrimitiveOperandV2_copy_local
            rfl rfl (by cases w <;> rfl) (by cases w <;> rfl))
          (stdlib_evalPrimitiveOperandV2_copy_local
            rfl rfl (by cases w <;> rfl) (by cases w <;> rfl))
          hAddU)
        (stdlib_writePlaceDestV2_local_imm (checkValV2_mkUint w _) rfl rfl) rfl
    apply runsV2_done
      (out := .returned
        ⟨.scalar (mkUint w (uintVal a + (uintVal b - r))), cm⟩)
    · exact stdlib_return_ok hCM rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
        (by cases w <;> rfl)
    · rfl

/-- UB negative soundness witness: `uintNextMultipleOfBody w` reaches
`.fault .undefined` (and fails `WellFormedV2`) when `uintVal b = 0`. -/
theorem uintNextMultipleOf_zero_ub (w : IntWidth) (cm : CallerMemory)
    (a b : ScalarVal) (hCM : validCallerMemory cm = true)
    (hA : checkVal (.scalar a) (.int w false) = true)
    (hB : checkVal (.scalar b) (.int w false) = true)
    (hZero : uintVal b = 0) :
    ReachesResultV2 (stdlibProg (uintNextMultipleOfBody w))
      { args := [.scalar a, .scalar b], callerMem := cm }
      (.fault .undefined) ∧
    ¬ WellFormedV2 (stdlibProg (uintNextMultipleOfBody w))
      { args := [.scalar a, .scalar b], callerMem := cm } := by
  have hInit := init_uintNextMultipleOf w cm a b hCM hA hB
  have hFault : evalStepV2 (stdlibProg (uintNextMultipleOfBody w))
      (stdlibState cm 0 0
        [.immediate none, .immediate (some (.scalar a)),
         .immediate (some (.scalar b)), .immediate none, .immediate none,
         .immediate none]) = .fault .undefined :=
    numAlign_assign_local_rvalue_fault rfl rfl rfl
      (numAlign_evalRvalueV2_binaryOp_fault (fun h => by cases h)
        (stdlib_evalPrimitiveOperandV2_copy_local
          rfl rfl (by cases w <;> rfl) (by cases w <;> rfl))
        (stdlib_evalPrimitiveOperandV2_copy_local
          rfl rfl (by cases w <;> rfl) (by cases w <;> rfl))
        (evalBinOp_rem_uint_zero_ub hA hB hZero))
  exact numAlign_ub_of_reaches hInit (.refl _) hFault

/-- UB negative soundness witness: `uintNextMultipleOfBody w` reaches
`.fault .undefined` (and fails `WellFormedV2`) when `0 < uintVal b` and
`uintMod w ≤ specNextMultipleOf (uintVal a) (uintVal b)` (overflow). -/
theorem uintNextMultipleOf_overflow_ub (w : IntWidth) (cm : CallerMemory)
    (a b : ScalarVal) (hCM : validCallerMemory cm = true)
    (hA : checkVal (.scalar a) (.int w false) = true)
    (hB : checkVal (.scalar b) (.int w false) = true)
    (hPos : 0 < uintVal b)
    (hOvf : uintMod w ≤ specNextMultipleOf (uintVal a) (uintVal b)) :
    ReachesResultV2 (stdlibProg (uintNextMultipleOfBody w))
      { args := [.scalar a, .scalar b], callerMem := cm }
      (.fault .undefined) ∧
    ¬ WellFormedV2 (stdlibProg (uintNextMultipleOfBody w))
      { args := [.scalar a, .scalar b], callerMem := cm } := by
  let ⟨haW, _, _⟩ := checkVal_uint_elim hA
  let ⟨hbW, _, _⟩ := checkVal_uint_elim hB
  have hALt : uintVal a < uintMod w := by rw [← haW]; exact uintVal_lt_uintMod a
  have hBLt : uintVal b < uintMod w := by rw [← hbW]; exact uintVal_lt_uintMod b
  have hInit := init_uintNextMultipleOf w cm a b hCM hA hB
  let r := Nat.mod (uintVal a) (uintVal b)
  let rSv := mkUint w r
  have h0Lt : (0 : Nat) < uintMod w := uintMod_pos w
  have hUVal0 : uintVal (mkUint w 0) = 0 := by
    rw [uintVal_mkUint, nat_zero_mod]
  have hRLtB : r < uintVal b := nat_mod_lt (uintVal a) hPos
  have hRLtW : r < uintMod w := Nat.lt_trans hRLtB hBLt
  have hUValR : uintVal rSv = r := by
    unfold rSv; rw [uintVal_mkUint, nat_mod_eq_of_lt hRLtW]
  have hSpec : specNextMultipleOf (uintVal a) (uintVal b) =
      if Nat.beq r 0 then uintVal a else uintVal a + (uintVal b - r) := by
    unfold specNextMultipleOf
    rw [nat_beq_zero_false_of_pos hPos]
    rfl
  rw [hSpec] at hOvf
  have hRemNe0 : Nat.beq r 0 = false := by
    cases hRZ : Nat.beq r 0 with
    | false => rfl
    | true =>
      rw [hRZ, ite_bool_true rfl] at hOvf
      exact False.elim (Nat.not_lt_of_ge hOvf hALt)
  rw [hRemNe0, ite_bool_false rfl] at hOvf
  let s0 := stdlibState cm 0 0
    [.immediate none, .immediate (some (.scalar a)),
     .immediate (some (.scalar b)), .immediate none, .immediate none,
     .immediate none]
  let s1 := stdlibState cm 0 1
    [.immediate none, .immediate (some (.scalar a)),
     .immediate (some (.scalar b)), .immediate (some (.scalar rSv)),
     .immediate none, .immediate none]
  let s2 := stdlibState cm 0 2
    [.immediate none, .immediate (some (.scalar a)),
     .immediate (some (.scalar b)), .immediate (some (.scalar rSv)),
     .immediate (some (.bool false)), .immediate none]
  let s3 := stdlibState cm 2 0
    [.immediate none, .immediate (some (.scalar a)),
     .immediate (some (.scalar b)), .immediate (some (.scalar rSv)),
     .immediate (some (.bool false)), .immediate none]
  let deltaSv := mkUint w (uintVal b - r)
  let s4 := stdlibState cm 2 1
    [.immediate none, .immediate (some (.scalar a)),
     .immediate (some (.scalar b)), .immediate (some (.scalar rSv)),
     .immediate (some (.bool false)), .immediate (some (.scalar deltaSv))]
  have hStep0 : evalStepV2 (stdlibProg (uintNextMultipleOfBody w)) s0 =
      .step s1 :=
    stdlib_assign_local_ok rfl rfl rfl
      (stdlib_evalRvalueV2_binaryOp_ok (fun h => by cases h)
        (stdlib_evalPrimitiveOperandV2_copy_local
          rfl rfl (by cases w <;> rfl) (by cases w <;> rfl))
        (stdlib_evalPrimitiveOperandV2_copy_local
          rfl rfl (by cases w <;> rfl) (by cases w <;> rfl))
        (evalBinOp_rem_uint_ok hA hB hPos))
      (stdlib_writePlaceDestV2_local_imm (checkValV2_mkUint w _) rfl rfl) rfl
  have hEqR0 : evalBinOp .eq (.scalar rSv) (.scalar (mkUint w 0)) =
      .ok (.bool false) := by
    rw [evalBinOp_eq_uint_all (checkValV2_mkUint w _) (checkValV2_mkUint w 0),
      hUValR, hUVal0, hRemNe0]
  have hStep1 : evalStepV2 (stdlibProg (uintNextMultipleOfBody w)) s1 =
      .step s2 :=
    stdlib_assign_local_ok rfl rfl rfl
      (stdlib_evalRvalueV2_binaryOp_ok (fun h => by cases h)
        (stdlib_evalPrimitiveOperandV2_copy_local
          rfl rfl (by cases w <;> rfl) (by cases w <;> rfl))
        (numAlign_evalPrimitiveOperandV2_const_uint h0Lt) hEqR0)
      (stdlib_writePlaceDestV2_local_imm rfl rfl rfl) rfl
  have hStep2 : evalStepV2 (stdlibProg (uintNextMultipleOfBody w)) s2 =
      .step s3 :=
    stdlib_switchInt_bool_ok rfl rfl rfl rfl
      (stdlib_evalPrimitiveOperandV2_copy_local rfl rfl rfl rfl) rfl
  have hSub : evalBinOp .sub (.scalar b) (.scalar rSv) =
      .ok (.scalar deltaSv) := by
    have hLe : uintVal rSv ≤ uintVal b := by
      rw [hUValR]; exact Nat.le_of_lt hRLtB
    have h := evalBinOp_sub_uint_no_underflow hB (checkValV2_mkUint w _) hLe
    rw [hUValR] at h
    exact h
  have hStep3 : evalStepV2 (stdlibProg (uintNextMultipleOfBody w)) s3 =
      .step s4 :=
    stdlib_assign_local_ok rfl rfl rfl
      (stdlib_evalRvalueV2_binaryOp_ok (fun h => by cases h)
        (stdlib_evalPrimitiveOperandV2_copy_local
          rfl rfl (by cases w <;> rfl) (by cases w <;> rfl))
        (stdlib_evalPrimitiveOperandV2_copy_local
          rfl rfl (by cases w <;> rfl) (by cases w <;> rfl))
        hSub)
      (stdlib_writePlaceDestV2_local_imm (checkValV2_mkUint w _) rfl rfl) rfl
  have hDeltaLt : uintVal b - r < uintMod w :=
    Nat.lt_of_le_of_lt (Nat.sub_le _ _) hBLt
  have hUValDelta : uintVal deltaSv = uintVal b - r := by
    unfold deltaSv; rw [uintVal_mkUint, nat_mod_eq_of_lt hDeltaLt]
  have hSumOvf : uintMod w ≤ uintVal a + uintVal deltaSv := by
    rw [hUValDelta]; exact hOvf
  have hFault : evalStepV2 (stdlibProg (uintNextMultipleOfBody w)) s4 =
      .fault .undefined :=
    numAlign_assign_local_rvalue_fault rfl rfl rfl
      (numAlign_evalRvalueV2_binaryOp_fault (fun h => by cases h)
        (stdlib_evalPrimitiveOperandV2_copy_local
          rfl rfl (by cases w <;> rfl) (by cases w <;> rfl))
        (stdlib_evalPrimitiveOperandV2_copy_local
          rfl rfl (by cases w <;> rfl) (by cases w <;> rfl))
        (evalBinOp_addUnchecked_uint_ub hA (checkValV2_mkUint w _) hSumOvf))
  have hReach : ReachesV2 (stdlibProg (uintNextMultipleOfBody w)) s0 s4 :=
    .tail (.tail (.tail (.tail (.refl s0)
      (numAlign_stepV2_of_eval_step hStep0))
      (numAlign_stepV2_of_eval_step hStep1))
      (numAlign_stepV2_of_eval_step hStep2))
      (numAlign_stepV2_of_eval_step hStep3)
  exact numAlign_ub_of_reaches hInit hReach hFault

/-! ## `zerocopy`-Style Alignment & Padding Execution Proofs -/

private theorem init_alignPaddingInfo (cm : CallerMemory)
    (len align : ScalarVal) (hCM : validCallerMemory cm = true)
    (hLen : checkVal (.scalar len) (.int .isize false) = true)
    (hAlign : checkVal (.scalar align) (.int .isize false) = true) :
    initStateV2 (stdlibProg alignPaddingInfoBody)
      { args := [.scalar len, .scalar align], callerMem := cm } =
      .ok (stdlibState cm 0 0
        [.immediate none, .immediate (some (.scalar len)),
         .immediate (some (.scalar align)), .immediate none, .immediate none,
         .immediate none, .immediate none, .immediate none, .immediate none,
         .immediate none, .immediate none]) := by
  have hChkArgs : checkArgsMatchV2 [.scalar len, .scalar align]
      [.int .isize false, .int .isize false] = true := by
    change (checkVal (.scalar len) (.int .isize false) &&
      (checkVal (.scalar align) (.int .isize false) && true)) = true
    rw [hLen, hAlign]; rfl
  exact stdlib_init_ok hCM rfl rfl rfl rfl rfl rfl rfl hChkArgs
    rfl rfl rfl rfl rfl

private theorem alignPaddingInfo_bb3_runs (cm : CallerMemory)
    (len align : ScalarVal) (o8 : Option Val)
    (hCM : validCallerMemory cm = true)
    (hLen : checkVal (.scalar len) (.int .isize false) = true)
    (hPos : 0 < uintVal align)
    (hFit : specNextMultipleOf (uintVal len) (uintVal align) <
      uintMod .isize) :
    RunsV2 (stdlibProg alignPaddingInfoBody)
      (fun o => o = .returned
        ⟨.tuple
          [.scalar (mkUint .isize
             (specNextMultipleOf (uintVal len) (uintVal align))),
           .scalar (mkUint .isize
             (specPaddingNeeded (uintVal len) (uintVal align))),
           .scalar (mkUint .isize
             (specDivCeil (uintVal len) (uintVal align))),
           .bool (specIsMultipleOf (uintVal len) (uintVal align))], cm⟩)
      (stdlibState cm 3 0
        [.immediate none,
         .immediate (some (.scalar len)),
         .immediate (some (.scalar align)),
         .immediate (some (.scalar (mkUint .isize
           (Nat.mod (uintVal len) (uintVal align))))),
         .immediate (some (.bool
           (specIsMultipleOf (uintVal len) (uintVal align)))),
         .immediate (some (.scalar (mkUint .isize
           (Nat.div (uintVal len) (uintVal align))))),
         .immediate (some (.scalar (mkUint .isize
           (specNextMultipleOf (uintVal len) (uintVal align))))),
         .immediate (some (.scalar (mkUint .isize
           (specDivCeil (uintVal len) (uintVal align))))),
         .immediate o8,
         .immediate none,
         .immediate none]) := by
  let alignedSv := mkUint .isize
    (specNextMultipleOf (uintVal len) (uintVal align))
  let padSv := mkUint .isize (specPaddingNeeded (uintVal len) (uintVal align))
  let blkSv := mkUint .isize (specDivCeil (uintVal len) (uintVal align))
  let alignedFlag := specIsMultipleOf (uintVal len) (uintVal align)
  have hUValAligned : uintVal alignedSv =
      specNextMultipleOf (uintVal len) (uintVal align) := by
    unfold alignedSv
    rw [uintVal_mkUint, nat_mod_eq_of_lt hFit]
  have hSubOvf : evalBinOp .subWithOverflow (.scalar alignedSv) (.scalar len) =
      .ok (.tuple [.scalar padSv, .bool false]) := by
    rw [evalBinOp_subWithOverflow_uint_all (checkValV2_mkUint .isize _) hLen,
      hUValAligned, specOverflowingSub_nextMultipleOf .isize hPos hFit]
    rfl
  -- bb3 stmt 0: _9 = SubWithOverflow(_6, _1)
  apply runsV2_step (s' := stdlibState cm 3 1
    [.immediate none,
     .immediate (some (.scalar len)),
     .immediate (some (.scalar align)),
     .immediate (some (.scalar (mkUint .isize
       (Nat.mod (uintVal len) (uintVal align))))),
     .immediate (some (.bool alignedFlag)),
     .immediate (some (.scalar (mkUint .isize
       (Nat.div (uintVal len) (uintVal align))))),
     .immediate (some (.scalar alignedSv)),
     .immediate (some (.scalar blkSv)),
     .immediate o8,
     .immediate (some (.tuple [.scalar padSv, .bool false])),
     .immediate none])
  · exact stdlib_assign_local_ok rfl rfl rfl
      (stdlib_evalRvalueV2_binaryOp_ok (fun h => by cases h)
        (stdlib_evalPrimitiveOperandV2_copy_local rfl rfl rfl rfl)
        (stdlib_evalPrimitiveOperandV2_copy_local rfl rfl rfl rfl)
        hSubOvf)
      (stdlib_writePlaceDestV2_local_imm
        (checkValV2_tuple2 (checkValV2_mkUint .isize _) rfl) rfl rfl) rfl
  -- bb3 stmt 1: _10 = _9.0
  apply runsV2_step (s' := stdlibState cm 3 2
    [.immediate none,
     .immediate (some (.scalar len)),
     .immediate (some (.scalar align)),
     .immediate (some (.scalar (mkUint .isize
       (Nat.mod (uintVal len) (uintVal align))))),
     .immediate (some (.bool alignedFlag)),
     .immediate (some (.scalar (mkUint .isize
       (Nat.div (uintVal len) (uintVal align))))),
     .immediate (some (.scalar alignedSv)),
     .immediate (some (.scalar blkSv)),
     .immediate o8,
     .immediate (some (.tuple [.scalar padSv, .bool false])),
     .immediate (some (.scalar padSv))])
  · exact stdlib_assign_local_ok rfl rfl rfl
      (stdlib_evalRvalueV2_use_ok
        (stdlib_evalOperandToSlotV2_copy_field rfl rfl
          (stdlib_projectValFieldV2_tuple2_fst rfl))
        rfl)
      (stdlib_writePlaceDestV2_local_imm (checkValV2_mkUint .isize _) rfl rfl)
      rfl
  let resTuple : Val :=
    .tuple [.scalar alignedSv, .scalar padSv, .scalar blkSv, .bool alignedFlag]
  have hResChk : checkValV2 resTuple
      (.tuple [.int .isize false, .int .isize false, .int .isize false,
        .bool]) = true :=
    checkValV2_tuple4 (checkValV2_mkUint .isize _) (checkValV2_mkUint .isize _)
      (checkValV2_mkUint .isize _) rfl
  -- bb3 stmt 2: _0 = AggregateTuple [_6, _10, _7, _4]
  apply runsV2_step (s' := stdlibState cm 3 3
    [.immediate (some resTuple),
     .immediate (some (.scalar len)),
     .immediate (some (.scalar align)),
     .immediate (some (.scalar (mkUint .isize
       (Nat.mod (uintVal len) (uintVal align))))),
     .immediate (some (.bool alignedFlag)),
     .immediate (some (.scalar (mkUint .isize
       (Nat.div (uintVal len) (uintVal align))))),
     .immediate (some (.scalar alignedSv)),
     .immediate (some (.scalar blkSv)),
     .immediate o8,
     .immediate (some (.tuple [.scalar padSv, .bool false])),
     .immediate (some (.scalar padSv))])
  · exact stdlib_assign_local_ok rfl rfl rfl
      (numAlign_evalRvalueV2_aggregateTuple4_ok
        (numAlign_evalOperandToSlotV2_copy_local rfl rfl rfl)
        (numAlign_evalOperandToSlotV2_copy_local rfl rfl rfl)
        (numAlign_evalOperandToSlotV2_copy_local rfl rfl rfl)
        (numAlign_evalOperandToSlotV2_copy_local rfl rfl rfl)
        (checkValV2_mkUint .isize _) (checkValV2_mkUint .isize _)
        (checkValV2_mkUint .isize _) rfl)
      (stdlib_writePlaceDestV2_local_imm hResChk rfl rfl) rfl
  apply runsV2_done (out := .returned ⟨resTuple, cm⟩)
  · exact stdlib_return_ok hCM rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
  · rfl

/-- `zerocopy`-style alignment/padding calculation `alignPaddingInfoBody`
executes cleanly in Profile v2 when `0 < uintVal align` and
`specNextMultipleOf (uintVal len) (uintVal align) < uintMod .isize`, returning
`(next_multiple_of, padding_needed, div_ceil, is_multiple_of)`. -/
theorem alignPaddingInfo_exec (cm : CallerMemory) (len align : ScalarVal)
    (hCM : validCallerMemory cm = true)
    (hLen : checkVal (.scalar len) (.int .isize false) = true)
    (hAlign : checkVal (.scalar align) (.int .isize false) = true)
    (hPos : 0 < uintVal align)
    (hFit : specNextMultipleOf (uintVal len) (uintVal align) <
      uintMod .isize) :
    PureStdlibResultV2 alignPaddingInfoBody
      { args := [.scalar len, .scalar align], callerMem := cm }
      (.tuple
        [.scalar (mkUint .isize
           (specNextMultipleOf (uintVal len) (uintVal align))),
         .scalar (mkUint .isize
           (specPaddingNeeded (uintVal len) (uintVal align))),
         .scalar (mkUint .isize
           (specDivCeil (uintVal len) (uintVal align))),
         .bool (specIsMultipleOf (uintVal len) (uintVal align))]) := by
  let ⟨hLenW, hLenS, hLenWf⟩ := checkVal_uint_elim hLen
  let ⟨hAlW, _, _⟩ := checkVal_uint_elim hAlign
  have hLenLt : uintVal len < uintMod .isize := by
    rw [← hLenW]; exact uintVal_lt_uintMod len
  have hAlLt : uintVal align < uintMod .isize := by
    rw [← hAlW]; exact uintVal_lt_uintMod align
  apply pureStdlibResultV2_of_runs
    (init_alignPaddingInfo cm len align hCM hLen hAlign)
  let r := Nat.mod (uintVal len) (uintVal align)
  let q := Nat.div (uintVal len) (uintVal align)
  let rSv := mkUint .isize r
  let qSv := mkUint .isize q
  have h0Lt : (0 : Nat) < uintMod .isize := uintMod_pos .isize
  have h1Lt : (1 : Nat) < uintMod .isize := one_lt_uintMod .isize
  have hUVal0 : uintVal (mkUint .isize 0) = 0 := by
    rw [uintVal_mkUint, nat_zero_mod]
  have hUVal1 : uintVal (mkUint .isize 1) = 1 := by
    rw [uintVal_mkUint, nat_mod_eq_of_lt h1Lt]
  have hRLtAl : r < uintVal align := nat_mod_lt (uintVal len) hPos
  have hRLtW : r < uintMod .isize := Nat.lt_trans hRLtAl hAlLt
  have hQLtW : q < uintMod .isize :=
    Nat.lt_of_le_of_lt (nat_div_le_self _ _) hLenLt
  have hUValR : uintVal rSv = r := by
    unfold rSv; rw [uintVal_mkUint, nat_mod_eq_of_lt hRLtW]
  have hUValQ : uintVal qSv = q := by
    unfold qSv; rw [uintVal_mkUint, nat_mod_eq_of_lt hQLtW]
  -- bb0 stmt 0: _3 = Rem(_1, _2)
  apply runsV2_step (s' := stdlibState cm 0 1
    [.immediate none, .immediate (some (.scalar len)),
     .immediate (some (.scalar align)), .immediate (some (.scalar rSv)),
     .immediate none, .immediate none, .immediate none, .immediate none,
     .immediate none, .immediate none, .immediate none])
  · exact stdlib_assign_local_ok rfl rfl rfl
      (stdlib_evalRvalueV2_binaryOp_ok (fun h => by cases h)
        (stdlib_evalPrimitiveOperandV2_copy_local rfl rfl rfl rfl)
        (stdlib_evalPrimitiveOperandV2_copy_local rfl rfl rfl rfl)
        (evalBinOp_rem_uint_ok hLen hAlign hPos))
      (stdlib_writePlaceDestV2_local_imm (checkValV2_mkUint .isize _) rfl rfl)
      rfl
  have hEqR0 : evalBinOp .eq (.scalar rSv) (.scalar (mkUint .isize 0)) =
      .ok (.bool (Nat.beq r 0)) := by
    rw [evalBinOp_eq_uint_all (checkValV2_mkUint .isize _)
      (checkValV2_mkUint .isize 0), hUValR, hUVal0]
  -- bb0 stmt 1: _4 = (_3 == 0usize)
  apply runsV2_step (s' := stdlibState cm 0 2
    [.immediate none, .immediate (some (.scalar len)),
     .immediate (some (.scalar align)), .immediate (some (.scalar rSv)),
     .immediate (some (.bool (Nat.beq r 0))), .immediate none,
     .immediate none, .immediate none, .immediate none, .immediate none,
     .immediate none])
  · exact stdlib_assign_local_ok rfl rfl rfl
      (stdlib_evalRvalueV2_binaryOp_ok (fun h => by cases h)
        (stdlib_evalPrimitiveOperandV2_copy_local rfl rfl rfl rfl)
        (numAlign_evalPrimitiveOperandV2_const_uint h0Lt) hEqR0)
      (stdlib_writePlaceDestV2_local_imm rfl rfl rfl) rfl
  -- bb0 stmt 2: _5 = Div(_1, _2)
  apply runsV2_step (s' := stdlibState cm 0 3
    [.immediate none, .immediate (some (.scalar len)),
     .immediate (some (.scalar align)), .immediate (some (.scalar rSv)),
     .immediate (some (.bool (Nat.beq r 0))),
     .immediate (some (.scalar qSv)), .immediate none, .immediate none,
     .immediate none, .immediate none, .immediate none])
  · exact stdlib_assign_local_ok rfl rfl rfl
      (stdlib_evalRvalueV2_binaryOp_ok (fun h => by cases h)
        (stdlib_evalPrimitiveOperandV2_copy_local rfl rfl rfl rfl)
        (stdlib_evalPrimitiveOperandV2_copy_local rfl rfl rfl rfl)
        (evalBinOp_div_uint_ok hLen hAlign hPos))
      (stdlib_writePlaceDestV2_local_imm (checkValV2_mkUint .isize _) rfl rfl)
      rfl
  have hNe0 : Nat.beq (uintVal align) 0 = false := nat_beq_zero_false_of_pos hPos
  have hMulEq : specIsMultipleOf (uintVal len) (uintVal align) = Nat.beq r 0 := by
    unfold specIsMultipleOf; rw [hNe0]; rfl
  have hNextEq : specNextMultipleOf (uintVal len) (uintVal align) =
      if Nat.beq r 0 then uintVal len else uintVal len + (uintVal align - r) := by
    unfold specNextMultipleOf; rw [hNe0]; rfl
  have hCeilEq : specDivCeil (uintVal len) (uintVal align) =
      if Nat.blt 0 r then q + 1 else q := by
    unfold specDivCeil; rw [hNe0]; rfl
  cases hRemZ : Nat.beq r 0 with
  | true =>
    have hR0 : r = 0 := nat_eq_of_beq hRemZ
    have hMulT : specIsMultipleOf (uintVal len) (uintVal align) = true := by
      rw [hMulEq, hRemZ]
    have hNextR0 : specNextMultipleOf (uintVal len) (uintVal align) =
        uintVal len := by
      rw [hNextEq, hRemZ]; rfl
    have hCeilR0 : specDivCeil (uintVal len) (uintVal align) = q := by
      rw [hCeilEq, hR0]; rfl
    -- bb0 term: switchInt(_4 = true) -> bb1
    apply runsV2_step (s' := stdlibState cm 1 0
      [.immediate none, .immediate (some (.scalar len)),
       .immediate (some (.scalar align)), .immediate (some (.scalar rSv)),
       .immediate (some (.bool true)), .immediate (some (.scalar qSv)),
       .immediate none, .immediate none, .immediate none, .immediate none,
       .immediate none])
    · exact stdlib_switchInt_bool_ok rfl rfl rfl rfl
        (stdlib_evalPrimitiveOperandV2_copy_local rfl rfl rfl rfl) rfl
    -- bb1 stmt 0: _6 = _1
    apply runsV2_step (s' := stdlibState cm 1 1
      [.immediate none, .immediate (some (.scalar len)),
       .immediate (some (.scalar align)), .immediate (some (.scalar rSv)),
       .immediate (some (.bool true)), .immediate (some (.scalar qSv)),
       .immediate (some (.scalar len)), .immediate none, .immediate none,
       .immediate none, .immediate none])
    · exact stdlib_assign_local_ok rfl rfl rfl
        (stdlib_evalRvalueV2_use_ok
          (numAlign_evalOperandToSlotV2_copy_local rfl rfl rfl) rfl)
        (stdlib_writePlaceDestV2_local_imm hLen rfl rfl) rfl
    -- bb1 stmt 1: _7 = _5
    apply runsV2_step (s' := stdlibState cm 1 2
      [.immediate none, .immediate (some (.scalar len)),
       .immediate (some (.scalar align)), .immediate (some (.scalar rSv)),
       .immediate (some (.bool true)), .immediate (some (.scalar qSv)),
       .immediate (some (.scalar len)), .immediate (some (.scalar qSv)),
       .immediate none, .immediate none, .immediate none])
    · exact stdlib_assign_local_ok rfl rfl rfl
        (stdlib_evalRvalueV2_use_ok
          (numAlign_evalOperandToSlotV2_copy_local rfl rfl rfl) rfl)
        (stdlib_writePlaceDestV2_local_imm (checkValV2_mkUint .isize _) rfl rfl)
        rfl
    -- bb1 term: goto bb3
    apply runsV2_step (s' := stdlibState cm 3 0
      [.immediate none, .immediate (some (.scalar len)),
       .immediate (some (.scalar align)), .immediate (some (.scalar rSv)),
       .immediate (some (.bool true)), .immediate (some (.scalar qSv)),
       .immediate (some (.scalar len)), .immediate (some (.scalar qSv)),
       .immediate none, .immediate none, .immediate none])
    · exact numAlign_goto_ok rfl rfl rfl rfl
    have hJoin := alignPaddingInfo_bb3_runs cm len align none hCM hLen hPos hFit
    rw [hMulT, hNextR0, hCeilR0, mkUint_uintVal_eq hLenW hLenS hLenWf] at hJoin
    rw [hMulT, hNextR0, hCeilR0, mkUint_uintVal_eq hLenW hLenS hLenWf]
    exact hJoin
  | false =>
    have hRPos : 0 < r := by
      cases hRV : r with
      | zero => rw [hRV] at hRemZ; cases hRemZ
      | succ k => exact Nat.zero_lt_succ k
    have hMulF : specIsMultipleOf (uintVal len) (uintVal align) = false := by
      rw [hMulEq, hRemZ]
    have hNextNZ : specNextMultipleOf (uintVal len) (uintVal align) =
        uintVal len + (uintVal align - r) := by
      rw [hNextEq, hRemZ]; rfl
    have hCeilNZ : specDivCeil (uintVal len) (uintVal align) = q + 1 := by
      rw [hCeilEq, (nat_blt_iff 0 r).mpr hRPos]; rfl
    -- bb0 term: switchInt(_4 = false) -> bb2
    apply runsV2_step (s' := stdlibState cm 2 0
      [.immediate none, .immediate (some (.scalar len)),
       .immediate (some (.scalar align)), .immediate (some (.scalar rSv)),
       .immediate (some (.bool false)), .immediate (some (.scalar qSv)),
       .immediate none, .immediate none, .immediate none, .immediate none,
       .immediate none])
    · exact stdlib_switchInt_bool_ok rfl rfl rfl rfl
        (stdlib_evalPrimitiveOperandV2_copy_local rfl rfl rfl rfl) rfl
    let deltaSv := mkUint .isize (uintVal align - r)
    have hSub : evalBinOp .sub (.scalar align) (.scalar rSv) =
        .ok (.scalar deltaSv) := by
      have hLe : uintVal rSv ≤ uintVal align := by
        rw [hUValR]; exact Nat.le_of_lt hRLtAl
      have h := evalBinOp_sub_uint_no_underflow hAlign
        (checkValV2_mkUint .isize _) hLe
      rw [hUValR] at h
      exact h
    -- bb2 stmt 0: _8 = Sub(_2, _3)
    apply runsV2_step (s' := stdlibState cm 2 1
      [.immediate none, .immediate (some (.scalar len)),
       .immediate (some (.scalar align)), .immediate (some (.scalar rSv)),
       .immediate (some (.bool false)), .immediate (some (.scalar qSv)),
       .immediate none, .immediate none, .immediate (some (.scalar deltaSv)),
       .immediate none, .immediate none])
    · exact stdlib_assign_local_ok rfl rfl rfl
        (stdlib_evalRvalueV2_binaryOp_ok (fun h => by cases h)
          (stdlib_evalPrimitiveOperandV2_copy_local rfl rfl rfl rfl)
          (stdlib_evalPrimitiveOperandV2_copy_local rfl rfl rfl rfl) hSub)
        (stdlib_writePlaceDestV2_local_imm (checkValV2_mkUint .isize _) rfl rfl)
        rfl
    have hDeltaLt : uintVal align - r < uintMod .isize :=
      Nat.lt_of_le_of_lt (Nat.sub_le _ _) hAlLt
    have hUValDelta : uintVal deltaSv = uintVal align - r := by
      unfold deltaSv; rw [uintVal_mkUint, nat_mod_eq_of_lt hDeltaLt]
    have hSumFit : uintVal len + (uintVal align - r) < uintMod .isize := by
      rw [← hNextNZ]; exact hFit
    have hAddU : evalBinOp .addUnchecked (.scalar len) (.scalar deltaSv) =
        .ok (.scalar (mkUint .isize (uintVal len + (uintVal align - r)))) := by
      have hSumLt : uintVal len + uintVal deltaSv < uintMod .isize := by
        rw [hUValDelta]; exact hSumFit
      have h := evalBinOp_addUnchecked_uint_ok hLen
        (checkValV2_mkUint .isize _) hSumLt
      rw [hUValDelta] at h
      exact h
    -- bb2 stmt 1: _6 = AddUnchecked(_1, _8)
    apply runsV2_step (s' := stdlibState cm 2 2
      [.immediate none, .immediate (some (.scalar len)),
       .immediate (some (.scalar align)), .immediate (some (.scalar rSv)),
       .immediate (some (.bool false)), .immediate (some (.scalar qSv)),
       .immediate (some (.scalar
         (mkUint .isize (uintVal len + (uintVal align - r))))),
       .immediate none, .immediate (some (.scalar deltaSv)),
       .immediate none, .immediate none])
    · exact stdlib_assign_local_ok rfl rfl rfl
        (stdlib_evalRvalueV2_binaryOp_ok (fun h => by cases h)
          (stdlib_evalPrimitiveOperandV2_copy_local rfl rfl rfl rfl)
          (stdlib_evalPrimitiveOperandV2_copy_local rfl rfl rfl rfl) hAddU)
        (stdlib_writePlaceDestV2_local_imm (checkValV2_mkUint .isize _) rfl rfl)
        rfl
    have hQ1Lt : q + 1 < uintMod .isize := by
      rw [← hCeilNZ]
      exact Nat.lt_of_le_of_lt (specDivCeil_le_self (uintVal len) hPos) hLenLt
    have hAdd1 : evalBinOp .add (.scalar qSv) (.scalar (mkUint .isize 1)) =
        .ok (.scalar (mkUint .isize (q + 1))) := by
      have hSumLt : uintVal qSv + uintVal (mkUint .isize 1) < uintMod .isize := by
        rw [hUValQ, hUVal1]; exact hQ1Lt
      have h := evalBinOp_add_uint_no_ovf (checkValV2_mkUint .isize _)
        (checkValV2_mkUint .isize 1) hSumLt
      rw [hUValQ, hUVal1] at h
      exact h
    -- bb2 stmt 2: _7 = Add(_5, 1usize)
    apply runsV2_step (s' := stdlibState cm 2 3
      [.immediate none, .immediate (some (.scalar len)),
       .immediate (some (.scalar align)), .immediate (some (.scalar rSv)),
       .immediate (some (.bool false)), .immediate (some (.scalar qSv)),
       .immediate (some (.scalar
         (mkUint .isize (uintVal len + (uintVal align - r))))),
       .immediate (some (.scalar (mkUint .isize (q + 1)))),
       .immediate (some (.scalar deltaSv)),
       .immediate none, .immediate none])
    · exact stdlib_assign_local_ok rfl rfl rfl
        (stdlib_evalRvalueV2_binaryOp_ok (fun h => by cases h)
          (stdlib_evalPrimitiveOperandV2_copy_local rfl rfl rfl rfl)
          (numAlign_evalPrimitiveOperandV2_const_uint h1Lt) hAdd1)
        (stdlib_writePlaceDestV2_local_imm (checkValV2_mkUint .isize _) rfl rfl)
        rfl
    -- bb2 term: goto bb3
    apply runsV2_step (s' := stdlibState cm 3 0
      [.immediate none, .immediate (some (.scalar len)),
       .immediate (some (.scalar align)), .immediate (some (.scalar rSv)),
       .immediate (some (.bool false)), .immediate (some (.scalar qSv)),
       .immediate (some (.scalar
         (mkUint .isize (uintVal len + (uintVal align - r))))),
       .immediate (some (.scalar (mkUint .isize (q + 1)))),
       .immediate (some (.scalar deltaSv)),
       .immediate none, .immediate none])
    · exact numAlign_goto_ok rfl rfl rfl rfl
    have hJoin := alignPaddingInfo_bb3_runs cm len align
      (some (.scalar deltaSv)) hCM hLen hPos hFit
    rw [hMulF, hNextNZ, hCeilNZ] at hJoin
    rw [hMulF, hNextNZ, hCeilNZ]
    exact hJoin

/-- Algebraic `zerocopy` layout invariants satisfied by the four outputs of
`alignPaddingInfoBody` whenever `0 < a` and
`specNextMultipleOf n a < uintMod .isize`. -/
theorem alignPaddingInfo_invariants (n a : Nat) (ha : 0 < a)
    (hFit : specNextMultipleOf n a < uintMod .isize) :
    n ≤ specNextMultipleOf n a ∧
      specPaddingNeeded n a < a ∧
      n + specPaddingNeeded n a = specNextMultipleOf n a ∧
      specNextMultipleOf n a = specDivCeil n a * a ∧
      specOverflowingSub .isize (specNextMultipleOf n a) n =
        (specPaddingNeeded n a, false) :=
  ⟨specNextMultipleOf_ge n ha,
   specPaddingNeeded_lt n ha,
   specPaddingNeeded_add_self n ha,
   specNextMultipleOf_eq_divCeil_mul n ha,
   specOverflowingSub_nextMultipleOf .isize ha hFit⟩

/-- UB negative soundness witness: `alignPaddingInfoBody` reaches
`.fault .undefined` (and fails `WellFormedV2`) when `uintVal align = 0`. -/
theorem alignPaddingInfo_zero_ub (cm : CallerMemory) (len align : ScalarVal)
    (hCM : validCallerMemory cm = true)
    (hLen : checkVal (.scalar len) (.int .isize false) = true)
    (hAlign : checkVal (.scalar align) (.int .isize false) = true)
    (hZero : uintVal align = 0) :
    ReachesResultV2 (stdlibProg alignPaddingInfoBody)
      { args := [.scalar len, .scalar align], callerMem := cm }
      (.fault .undefined) ∧
    ¬ WellFormedV2 (stdlibProg alignPaddingInfoBody)
      { args := [.scalar len, .scalar align], callerMem := cm } := by
  have hInit := init_alignPaddingInfo cm len align hCM hLen hAlign
  have hFault : evalStepV2 (stdlibProg alignPaddingInfoBody)
      (stdlibState cm 0 0
        [.immediate none, .immediate (some (.scalar len)),
         .immediate (some (.scalar align)), .immediate none, .immediate none,
         .immediate none, .immediate none, .immediate none, .immediate none,
         .immediate none, .immediate none]) = .fault .undefined :=
    numAlign_assign_local_rvalue_fault rfl rfl rfl
      (numAlign_evalRvalueV2_binaryOp_fault (fun h => by cases h)
        (stdlib_evalPrimitiveOperandV2_copy_local rfl rfl rfl rfl)
        (stdlib_evalPrimitiveOperandV2_copy_local rfl rfl rfl rfl)
        (evalBinOp_rem_uint_zero_ub hLen hAlign hZero))
  exact numAlign_ub_of_reaches hInit (.refl _) hFault

/-- UB negative soundness witness: `alignPaddingInfoBody` reaches
`.fault .undefined` (and fails `WellFormedV2`) when `0 < uintVal align` and
`uintMod .isize ≤ specNextMultipleOf (uintVal len) (uintVal align)`. -/
theorem alignPaddingInfo_overflow_ub (cm : CallerMemory)
    (len align : ScalarVal) (hCM : validCallerMemory cm = true)
    (hLen : checkVal (.scalar len) (.int .isize false) = true)
    (hAlign : checkVal (.scalar align) (.int .isize false) = true)
    (hPos : 0 < uintVal align)
    (hOvf : uintMod .isize ≤
      specNextMultipleOf (uintVal len) (uintVal align)) :
    ReachesResultV2 (stdlibProg alignPaddingInfoBody)
      { args := [.scalar len, .scalar align], callerMem := cm }
      (.fault .undefined) ∧
    ¬ WellFormedV2 (stdlibProg alignPaddingInfoBody)
      { args := [.scalar len, .scalar align], callerMem := cm } := by
  let ⟨hLenW, _, _⟩ := checkVal_uint_elim hLen
  let ⟨hAlW, _, _⟩ := checkVal_uint_elim hAlign
  have hLenLt : uintVal len < uintMod .isize := by
    rw [← hLenW]; exact uintVal_lt_uintMod len
  have hAlLt : uintVal align < uintMod .isize := by
    rw [← hAlW]; exact uintVal_lt_uintMod align
  have hInit := init_alignPaddingInfo cm len align hCM hLen hAlign
  let r := Nat.mod (uintVal len) (uintVal align)
  let q := Nat.div (uintVal len) (uintVal align)
  let rSv := mkUint .isize r
  let qSv := mkUint .isize q
  have h0Lt : (0 : Nat) < uintMod .isize := uintMod_pos .isize
  have hUVal0 : uintVal (mkUint .isize 0) = 0 := by
    rw [uintVal_mkUint, nat_zero_mod]
  have hRLtAl : r < uintVal align := nat_mod_lt (uintVal len) hPos
  have hRLtW : r < uintMod .isize := Nat.lt_trans hRLtAl hAlLt
  have hUValR : uintVal rSv = r := by
    unfold rSv; rw [uintVal_mkUint, nat_mod_eq_of_lt hRLtW]
  have hNextEq : specNextMultipleOf (uintVal len) (uintVal align) =
      if Nat.beq r 0 then uintVal len else uintVal len + (uintVal align - r) := by
    unfold specNextMultipleOf; rw [nat_beq_zero_false_of_pos hPos]; rfl
  rw [hNextEq] at hOvf
  have hRemNe0 : Nat.beq r 0 = false := by
    cases hRZ : Nat.beq r 0 with
    | false => rfl
    | true =>
      rw [hRZ, ite_bool_true rfl] at hOvf
      exact False.elim (Nat.not_lt_of_ge hOvf hLenLt)
  rw [hRemNe0, ite_bool_false rfl] at hOvf
  let s0 := stdlibState cm 0 0
    [.immediate none, .immediate (some (.scalar len)),
     .immediate (some (.scalar align)), .immediate none, .immediate none,
     .immediate none, .immediate none, .immediate none, .immediate none,
     .immediate none, .immediate none]
  let s1 := stdlibState cm 0 1
    [.immediate none, .immediate (some (.scalar len)),
     .immediate (some (.scalar align)), .immediate (some (.scalar rSv)),
     .immediate none, .immediate none, .immediate none, .immediate none,
     .immediate none, .immediate none, .immediate none]
  let s2 := stdlibState cm 0 2
    [.immediate none, .immediate (some (.scalar len)),
     .immediate (some (.scalar align)), .immediate (some (.scalar rSv)),
     .immediate (some (.bool false)), .immediate none, .immediate none,
     .immediate none, .immediate none, .immediate none, .immediate none]
  let s3 := stdlibState cm 0 3
    [.immediate none, .immediate (some (.scalar len)),
     .immediate (some (.scalar align)), .immediate (some (.scalar rSv)),
     .immediate (some (.bool false)), .immediate (some (.scalar qSv)),
     .immediate none, .immediate none, .immediate none, .immediate none,
     .immediate none]
  let s4 := stdlibState cm 2 0
    [.immediate none, .immediate (some (.scalar len)),
     .immediate (some (.scalar align)), .immediate (some (.scalar rSv)),
     .immediate (some (.bool false)), .immediate (some (.scalar qSv)),
     .immediate none, .immediate none, .immediate none, .immediate none,
     .immediate none]
  let deltaSv := mkUint .isize (uintVal align - r)
  let s5 := stdlibState cm 2 1
    [.immediate none, .immediate (some (.scalar len)),
     .immediate (some (.scalar align)), .immediate (some (.scalar rSv)),
     .immediate (some (.bool false)), .immediate (some (.scalar qSv)),
     .immediate none, .immediate none, .immediate (some (.scalar deltaSv)),
     .immediate none, .immediate none]
  have hStep0 : evalStepV2 (stdlibProg alignPaddingInfoBody) s0 = .step s1 :=
    stdlib_assign_local_ok rfl rfl rfl
      (stdlib_evalRvalueV2_binaryOp_ok (fun h => by cases h)
        (stdlib_evalPrimitiveOperandV2_copy_local rfl rfl rfl rfl)
        (stdlib_evalPrimitiveOperandV2_copy_local rfl rfl rfl rfl)
        (evalBinOp_rem_uint_ok hLen hAlign hPos))
      (stdlib_writePlaceDestV2_local_imm (checkValV2_mkUint .isize _) rfl rfl)
      rfl
  have hEqR0 : evalBinOp .eq (.scalar rSv) (.scalar (mkUint .isize 0)) =
      .ok (.bool false) := by
    rw [evalBinOp_eq_uint_all (checkValV2_mkUint .isize _)
      (checkValV2_mkUint .isize 0), hUValR, hUVal0, hRemNe0]
  have hStep1 : evalStepV2 (stdlibProg alignPaddingInfoBody) s1 = .step s2 :=
    stdlib_assign_local_ok rfl rfl rfl
      (stdlib_evalRvalueV2_binaryOp_ok (fun h => by cases h)
        (stdlib_evalPrimitiveOperandV2_copy_local rfl rfl rfl rfl)
        (numAlign_evalPrimitiveOperandV2_const_uint h0Lt) hEqR0)
      (stdlib_writePlaceDestV2_local_imm rfl rfl rfl) rfl
  have hStep2 : evalStepV2 (stdlibProg alignPaddingInfoBody) s2 = .step s3 :=
    stdlib_assign_local_ok rfl rfl rfl
      (stdlib_evalRvalueV2_binaryOp_ok (fun h => by cases h)
        (stdlib_evalPrimitiveOperandV2_copy_local rfl rfl rfl rfl)
        (stdlib_evalPrimitiveOperandV2_copy_local rfl rfl rfl rfl)
        (evalBinOp_div_uint_ok hLen hAlign hPos))
      (stdlib_writePlaceDestV2_local_imm (checkValV2_mkUint .isize _) rfl rfl)
      rfl
  have hStep3 : evalStepV2 (stdlibProg alignPaddingInfoBody) s3 = .step s4 :=
    stdlib_switchInt_bool_ok rfl rfl rfl rfl
      (stdlib_evalPrimitiveOperandV2_copy_local rfl rfl rfl rfl) rfl
  have hSub : evalBinOp .sub (.scalar align) (.scalar rSv) =
      .ok (.scalar deltaSv) := by
    have hLe : uintVal rSv ≤ uintVal align := by
      rw [hUValR]; exact Nat.le_of_lt hRLtAl
    have h := evalBinOp_sub_uint_no_underflow hAlign
      (checkValV2_mkUint .isize _) hLe
    rw [hUValR] at h
    exact h
  have hStep4 : evalStepV2 (stdlibProg alignPaddingInfoBody) s4 = .step s5 :=
    stdlib_assign_local_ok rfl rfl rfl
      (stdlib_evalRvalueV2_binaryOp_ok (fun h => by cases h)
        (stdlib_evalPrimitiveOperandV2_copy_local rfl rfl rfl rfl)
        (stdlib_evalPrimitiveOperandV2_copy_local rfl rfl rfl rfl) hSub)
      (stdlib_writePlaceDestV2_local_imm (checkValV2_mkUint .isize _) rfl rfl)
      rfl
  have hDeltaLt : uintVal align - r < uintMod .isize :=
    Nat.lt_of_le_of_lt (Nat.sub_le _ _) hAlLt
  have hUValDelta : uintVal deltaSv = uintVal align - r := by
    unfold deltaSv; rw [uintVal_mkUint, nat_mod_eq_of_lt hDeltaLt]
  have hSumOvf : uintMod .isize ≤ uintVal len + uintVal deltaSv := by
    rw [hUValDelta]; exact hOvf
  have hFault : evalStepV2 (stdlibProg alignPaddingInfoBody) s5 =
      .fault .undefined :=
    numAlign_assign_local_rvalue_fault rfl rfl rfl
      (numAlign_evalRvalueV2_binaryOp_fault (fun h => by cases h)
        (stdlib_evalPrimitiveOperandV2_copy_local rfl rfl rfl rfl)
        (stdlib_evalPrimitiveOperandV2_copy_local rfl rfl rfl rfl)
        (evalBinOp_addUnchecked_uint_ub hLen
          (checkValV2_mkUint .isize _) hSumOvf))
  have hReach : ReachesV2 (stdlibProg alignPaddingInfoBody) s0 s5 :=
    .tail (.tail (.tail (.tail (.tail (.refl s0)
      (numAlign_stepV2_of_eval_step hStep0))
      (numAlign_stepV2_of_eval_step hStep1))
      (numAlign_stepV2_of_eval_step hStep2))
      (numAlign_stepV2_of_eval_step hStep3))
      (numAlign_stepV2_of_eval_step hStep4)
  exact numAlign_ub_of_reaches hInit hReach hFault

/-! ## Explicit `u32`, `u64`, `usize`, and `u128` Specializations -/

theorem u32_overflowingAdd_exec (cm : CallerMemory) (a b : ScalarVal)
    (hCM : validCallerMemory cm = true)
    (hA : checkVal (.scalar a) (.int .i32 false) = true)
    (hB : checkVal (.scalar b) (.int .i32 false) = true) :
    PureStdlibResultV2 (uintOverflowingAddBody .i32)
      { args := [.scalar a, .scalar b], callerMem := cm }
      (overflowingPairVal .i32
        (specOverflowingAdd .i32 (uintVal a) (uintVal b))) :=
  uintOverflowingAdd_exec .i32 cm a b hCM hA hB

theorem u64_overflowingAdd_exec (cm : CallerMemory) (a b : ScalarVal)
    (hCM : validCallerMemory cm = true)
    (hA : checkVal (.scalar a) (.int .i64 false) = true)
    (hB : checkVal (.scalar b) (.int .i64 false) = true) :
    PureStdlibResultV2 (uintOverflowingAddBody .i64)
      { args := [.scalar a, .scalar b], callerMem := cm }
      (overflowingPairVal .i64
        (specOverflowingAdd .i64 (uintVal a) (uintVal b))) :=
  uintOverflowingAdd_exec .i64 cm a b hCM hA hB

theorem usize_overflowingAdd_exec (cm : CallerMemory) (a b : ScalarVal)
    (hCM : validCallerMemory cm = true)
    (hA : checkVal (.scalar a) (.int .isize false) = true)
    (hB : checkVal (.scalar b) (.int .isize false) = true) :
    PureStdlibResultV2 (uintOverflowingAddBody .isize)
      { args := [.scalar a, .scalar b], callerMem := cm }
      (overflowingPairVal .isize
        (specOverflowingAdd .isize (uintVal a) (uintVal b))) :=
  uintOverflowingAdd_exec .isize cm a b hCM hA hB

theorem u32_overflowingSub_exec (cm : CallerMemory) (a b : ScalarVal)
    (hCM : validCallerMemory cm = true)
    (hA : checkVal (.scalar a) (.int .i32 false) = true)
    (hB : checkVal (.scalar b) (.int .i32 false) = true) :
    PureStdlibResultV2 (uintOverflowingSubBody .i32)
      { args := [.scalar a, .scalar b], callerMem := cm }
      (overflowingPairVal .i32
        (specOverflowingSub .i32 (uintVal a) (uintVal b))) :=
  uintOverflowingSub_exec .i32 cm a b hCM hA hB

theorem u64_overflowingSub_exec (cm : CallerMemory) (a b : ScalarVal)
    (hCM : validCallerMemory cm = true)
    (hA : checkVal (.scalar a) (.int .i64 false) = true)
    (hB : checkVal (.scalar b) (.int .i64 false) = true) :
    PureStdlibResultV2 (uintOverflowingSubBody .i64)
      { args := [.scalar a, .scalar b], callerMem := cm }
      (overflowingPairVal .i64
        (specOverflowingSub .i64 (uintVal a) (uintVal b))) :=
  uintOverflowingSub_exec .i64 cm a b hCM hA hB

theorem usize_overflowingSub_exec (cm : CallerMemory) (a b : ScalarVal)
    (hCM : validCallerMemory cm = true)
    (hA : checkVal (.scalar a) (.int .isize false) = true)
    (hB : checkVal (.scalar b) (.int .isize false) = true) :
    PureStdlibResultV2 (uintOverflowingSubBody .isize)
      { args := [.scalar a, .scalar b], callerMem := cm }
      (overflowingPairVal .isize
        (specOverflowingSub .isize (uintVal a) (uintVal b))) :=
  uintOverflowingSub_exec .isize cm a b hCM hA hB

theorem u64_overflowingMul_exec (cm : CallerMemory) (a b : ScalarVal)
    (hCM : validCallerMemory cm = true)
    (hA : checkVal (.scalar a) (.int .i64 false) = true)
    (hB : checkVal (.scalar b) (.int .i64 false) = true) :
    PureStdlibResultV2 (uintOverflowingMulBody .i64)
      { args := [.scalar a, .scalar b], callerMem := cm }
      (overflowingPairVal .i64
        (specOverflowingMul .i64 (uintVal a) (uintVal b))) :=
  uintOverflowingMul_exec .i64 cm a b hCM hA hB

theorem u128_overflowingMul_exec (cm : CallerMemory) (a b : ScalarVal)
    (hCM : validCallerMemory cm = true)
    (hA : checkVal (.scalar a) (.int .i128 false) = true)
    (hB : checkVal (.scalar b) (.int .i128 false) = true) :
    PureStdlibResultV2 (uintOverflowingMulBody .i128)
      { args := [.scalar a, .scalar b], callerMem := cm }
      (overflowingPairVal .i128
        (specOverflowingMul .i128 (uintVal a) (uintVal b))) :=
  uintOverflowingMul_exec .i128 cm a b hCM hA hB

theorem u64_isMultipleOf_exec (cm : CallerMemory) (a b : ScalarVal)
    (hCM : validCallerMemory cm = true)
    (hA : checkVal (.scalar a) (.int .i64 false) = true)
    (hB : checkVal (.scalar b) (.int .i64 false) = true) :
    PureStdlibResultV2 (uintIsMultipleOfBody .i64)
      { args := [.scalar a, .scalar b], callerMem := cm }
      (.bool (specIsMultipleOf (uintVal a) (uintVal b))) :=
  uintIsMultipleOf_exec .i64 cm a b hCM hA hB

theorem usize_isMultipleOf_exec (cm : CallerMemory) (a b : ScalarVal)
    (hCM : validCallerMemory cm = true)
    (hA : checkVal (.scalar a) (.int .isize false) = true)
    (hB : checkVal (.scalar b) (.int .isize false) = true) :
    PureStdlibResultV2 (uintIsMultipleOfBody .isize)
      { args := [.scalar a, .scalar b], callerMem := cm }
      (.bool (specIsMultipleOf (uintVal a) (uintVal b))) :=
  uintIsMultipleOf_exec .isize cm a b hCM hA hB

theorem u64_divCeil_exec (cm : CallerMemory) (a b : ScalarVal)
    (hCM : validCallerMemory cm = true)
    (hA : checkVal (.scalar a) (.int .i64 false) = true)
    (hB : checkVal (.scalar b) (.int .i64 false) = true)
    (hPos : 0 < uintVal b) :
    PureStdlibResultV2 (uintDivCeilBody .i64)
      { args := [.scalar a, .scalar b], callerMem := cm }
      (.scalar (mkUint .i64 (specDivCeil (uintVal a) (uintVal b)))) :=
  uintDivCeil_exec .i64 cm a b hCM hA hB hPos

theorem usize_divCeil_exec (cm : CallerMemory) (a b : ScalarVal)
    (hCM : validCallerMemory cm = true)
    (hA : checkVal (.scalar a) (.int .isize false) = true)
    (hB : checkVal (.scalar b) (.int .isize false) = true)
    (hPos : 0 < uintVal b) :
    PureStdlibResultV2 (uintDivCeilBody .isize)
      { args := [.scalar a, .scalar b], callerMem := cm }
      (.scalar (mkUint .isize (specDivCeil (uintVal a) (uintVal b)))) :=
  uintDivCeil_exec .isize cm a b hCM hA hB hPos

theorem u64_nextMultipleOf_exec (cm : CallerMemory) (a b : ScalarVal)
    (hCM : validCallerMemory cm = true)
    (hA : checkVal (.scalar a) (.int .i64 false) = true)
    (hB : checkVal (.scalar b) (.int .i64 false) = true)
    (hPos : 0 < uintVal b)
    (hFit : specNextMultipleOf (uintVal a) (uintVal b) < uintMod .i64) :
    PureStdlibResultV2 (uintNextMultipleOfBody .i64)
      { args := [.scalar a, .scalar b], callerMem := cm }
      (.scalar (mkUint .i64 (specNextMultipleOf (uintVal a) (uintVal b)))) :=
  uintNextMultipleOf_exec .i64 cm a b hCM hA hB hPos hFit

theorem usize_nextMultipleOf_exec (cm : CallerMemory) (a b : ScalarVal)
    (hCM : validCallerMemory cm = true)
    (hA : checkVal (.scalar a) (.int .isize false) = true)
    (hB : checkVal (.scalar b) (.int .isize false) = true)
    (hPos : 0 < uintVal b)
    (hFit : specNextMultipleOf (uintVal a) (uintVal b) < uintMod .isize) :
    PureStdlibResultV2 (uintNextMultipleOfBody .isize)
      { args := [.scalar a, .scalar b], callerMem := cm }
      (.scalar
        (mkUint .isize (specNextMultipleOf (uintVal a) (uintVal b)))) :=
  uintNextMultipleOf_exec .isize cm a b hCM hA hB hPos hFit

end Anneal.Stdlib.NumAlign

end
