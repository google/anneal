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
public import Init.Data.BitVec.BasicAux
public import Init.Data.UInt.BasicAux
public import Init.Data.Int.Basic
public import Init.Data.List.Basic
public import Init.Data.Option.Basic
public import Anneal.InitLemmas
public import Anneal.CanonicalDiode

public section

/-!
# Canonical Non-Overlong LEB128 Varints & ZigZag (`Anneal.Codec.Varint`)

Zero-TCB, Pass-1-pure (`prelude` + locked `Init.*` only, `0` `._unsafe_rec`,
`0` `_sparseCasesOn`, `0` `sorryAx`, axioms `⊆ [propext]`) canonical
non-overlong unsigned LEB128 varint codecs for `UInt32` (`1..=5` bytes) and
`UInt64` (`1..=10` bytes, rejecting 10th-byte overflow `> 0x01`), ZigZag
32/64 bijections, `Anneal.CanonicalDiode.PrefixCodec` roundtrip and
non-overlong injectivity laws, accumulator-loop equivalence, and explicit
`≤ 10` (`≤ 5` for `UInt32`) iteration-budget theorems ready to plug into
`Anneal.StepBound` loop combinators.
-/

namespace Anneal.Codec.Varint

open Anneal.InitLemmas Anneal.CanonicalDiode

/-! ## Part I: Constants and Arithmetic Helpers -/

/-- Maximum canonical LEB128 byte length for a 32-bit unsigned integer. -/
@[expose] def maxVarint32Bytes : Nat := 5

/-- Maximum canonical LEB128 byte length for a 64-bit unsigned integer. -/
@[expose] def maxVarint64Bytes : Nat := 10

/-- Strict upper bound `2^32` for `UInt32` values. -/
@[expose] def u32Bound : Nat := Nat.pow 2 32

/-- Strict upper bound `2^64` for `UInt64` values. -/
@[expose] def u64Bound : Nat := Nat.pow 2 64

/-- Strict upper bound `2^31` for non-negative `i32` magnitudes. -/
@[expose] def i32HalfBound : Nat := Nat.pow 2 31

/-- Strict upper bound `2^63` for non-negative `i64` magnitudes. -/
@[expose] def i64HalfBound : Nat := Nat.pow 2 63

private theorem pow128_eq_pow2 :
    ∀ k : Nat, Nat.pow 128 k = Nat.pow 2 (7 * k)
  | 0 => rfl
  | k + 1 => by
    rw [nat_pow_succ 128 k, pow128_eq_pow2 k, Nat.mul_succ 7 k,
        nat_pow_add 2 (7 * k) 7]

private theorem pow128_pos (k : Nat) : 0 < Nat.pow 128 k := by
  rw [pow128_eq_pow2]
  exact nat_two_pow_pos (7 * k)

private theorem u32Bound_lt_pow128_five : u32Bound < Nat.pow 128 5 := by
  dsimp only [u32Bound]
  rw [pow128_eq_pow2]
  exact nat_two_pow_lt_of_lt (by decide : 32 < 7 * 5)

private theorem u64Bound_lt_pow128_ten : u64Bound < Nat.pow 128 10 := by
  dsimp only [u64Bound]
  rw [pow128_eq_pow2]
  exact nat_two_pow_lt_of_lt (by decide : 64 < 7 * 10)

private theorem pow128_nine_mul_two_eq_u64Bound :
    2 * Nat.pow 128 9 = u64Bound := rfl

private theorem pow128_four_mul_sixteen_eq_u32Bound :
    16 * Nat.pow 128 4 = u32Bound := rfl

private theorem u8_ofNat_toNat (b : UInt8) : UInt8.ofNat b.toNat = b :=
  u8_eq_of_toNat_eq (u8_toNat_ofNat_of_lt (u8_toNat_lt b))

private theorem u32_ofNat_toNat (v : UInt32) : UInt32.ofNat v.toNat = v :=
  u32_eq_of_toNat_eq (u32_toNat_ofNat_of_lt (u32_toNat_lt v))

private theorem u64_ofNat_toNat (v : UInt64) : UInt64.ofNat v.toNat = v :=
  u64_eq_of_toNat_eq (u64_toNat_ofNat_of_lt (u64_toNat_lt v))

private theorem nat_div_pos_of_le {n k : Nat} (hk : 0 < k) (h : k ≤ n) :
    1 ≤ Nat.div n k := by
  have h1 : 1 * k ≤ n := by
    rw [Nat.one_mul]
    exact h
  exact (Nat.le_div_iff_mul_le hk).2 h1

private theorem nat_div_lt_of_lt_mul {n a b : Nat}
    (h : n < a * b) : Nat.div n b < a := by
  cases Nat.lt_or_ge (Nat.div n b) a with
  | inl hLt => exact hLt
  | inr hGe =>
    have hMul : a * b ≤ Nat.div n b * b := Nat.mul_le_mul_right b hGe
    have hLe : Nat.div n b * b ≤ n := by
      rw [Nat.mul_comm]
      have hEq := nat_div_add_mod n b
      have hL := Nat.le_add_right (b * Nat.div n b) (Nat.mod n b)
      rw [hEq] at hL
      exact hL
    exact False.elim (Nat.not_lt_of_le (Nat.le_trans hMul hLe) h)

private theorem nat_add_mul_mod_left {r k q : Nat} (hr : r < k) :
    Nat.mod (r + k * q) k = r := by
  rw [nat_add_mul_mod_self_left r k q, nat_mod_eq_of_lt hr]

private theorem nat_add_mul_div_left {r k q : Nat} (hk : 0 < k) (hr : r < k) :
    Nat.div (r + k * q) k = q := by
  have hEq : k * Nat.div (r + k * q) k + r = k * q + r := by
    have h := nat_div_add_mod (r + k * q) k
    rw [nat_add_mul_mod_left hr] at h
    exact h.trans (Nat.add_comm r (k * q))
  have hMul : k * Nat.div (r + k * q) k = k * q := Nat.add_right_cancel hEq
  exact Nat.eq_of_mul_eq_mul_left hk hMul

private theorem nat_add_128_mul_lt {r q bound : Nat}
    (hr : r < 128) (hq : q < bound) :
    r + 128 * q < bound * 128 := by
  have hqLe : q + 1 ≤ bound := hq
  have hMul : 128 * (q + 1) ≤ 128 * bound := Nat.mul_le_mul_left 128 hqLe
  rw [Nat.mul_succ, Nat.mul_comm 128 bound] at hMul
  have hLt : r + 128 * q < 128 * q + 128 := by
    rw [Nat.add_comm r (128 * q)]
    exact Nat.add_lt_add_left hr (128 * q)
  exact Nat.lt_of_lt_of_le hLt hMul

private theorem nat_pos_of_beq_zero_false {x : Nat}
    (h : Nat.beq x 0 = false) : 1 ≤ x := by
  cases x with
  | zero => nomatch h
  | succ k => exact Nat.succ_le_succ (Nat.zero_le k)

/-! ## Part II: Fuel-Bounded Canonical Non-Overlong LEB128 Core -/

/-- Fuel-bounded canonical non-overlong LEB128 encoder over `Nat` (`@Nat.rec`,
`0` `._unsafe_rec`). Emits a continuation byte (`0x80 | (n mod 128)`) only when
`128 ≤ n`, so the final byte of any multi-byte encoding is strictly nonzero. -/
@[expose] def encodeVarintNatFuel (fuel : Nat) : Nat → List UInt8 :=
  @Nat.rec (fun _ => Nat → List UInt8)
    (fun _ => [])
    (fun _ ih n =>
      match Nat.blt n 128 with
      | true => [UInt8.ofNat n]
      | false => UInt8.ofNat (128 + Nat.mod n 128) :: ih (Nat.div n 128))
    fuel

/-- Fuel-bounded canonical non-overlong LEB128 prefix decoder over `Nat`
(`@Nat.rec`, `0` `._unsafe_rec`). When `isFirst = false`, rejects a terminating
`0x00` byte so overlong encodings are impossible. -/
@[expose] def decodeVarintNatFuel (fuel : Nat) :
    Bool → List UInt8 → Option (Nat × List UInt8) :=
  @Nat.rec (fun _ => Bool → List UInt8 → Option (Nat × List UInt8))
    (fun _ _ => none)
    (fun _ ih isFirst bs =>
      match bs with
      | [] => none
      | b :: rest =>
        let x := b.toNat
        match Nat.blt x 128 with
        | true =>
          match !isFirst && Nat.beq x 0 with
          | true => none
          | false => some (x, rest)
        | false =>
          (ih false rest).map (fun r => ((x - 128) + 128 * r.1, r.2)))
    fuel

/-- Accumulator-style iterative LEB128 prefix decoder mirroring a compiled
loop (`acc += (b & 0x7F) * mult`, `mult *= 128`, `@Nat.rec`,
`0` `._unsafe_rec`). -/
@[expose] def decodeVarintNatLoop (fuel : Nat) :
    Bool → Nat → Nat → List UInt8 → Option (Nat × List UInt8) :=
  @Nat.rec (fun _ => Bool → Nat → Nat → List UInt8 → Option (Nat × List UInt8))
    (fun _ _ _ _ => none)
    (fun _ ih isFirst acc mult bs =>
      match bs with
      | [] => none
      | b :: rest =>
        let x := b.toNat
        match Nat.blt x 128 with
        | true =>
          match !isFirst && Nat.beq x 0 with
          | true => none
          | false => some (acc + x * mult, rest)
        | false =>
          ih false (acc + (x - 128) * mult) (mult * 128) rest)
    fuel

/-- Number of byte-inspection iterations performed by `decodeVarintNatFuel` on
`bs` within budget `fuel` (`0` when `fuel = 0` or `bs = []`). -/
@[expose] def decodeVarintNatSteps (fuel : Nat) : List UInt8 → Nat :=
  @Nat.rec (fun _ => List UInt8 → Nat)
    (fun _ => 0)
    (fun _ ih bs =>
      match bs with
      | [] => 0
      | b :: rest =>
        match Nat.blt b.toNat 128 with
        | true => 1
        | false => 1 + ih rest)
    fuel

theorem encodeVarintNatFuel_zero (n : Nat) : encodeVarintNatFuel 0 n = [] := rfl

theorem encodeVarintNatFuel_succ (f n : Nat) :
    encodeVarintNatFuel (f + 1) n =
      match Nat.blt n 128 with
      | true => [UInt8.ofNat n]
      | false =>
        UInt8.ofNat (128 + Nat.mod n 128) ::
          encodeVarintNatFuel f (Nat.div n 128) := rfl

theorem decodeVarintNatFuel_zero (isFirst : Bool) (bs : List UInt8) :
    decodeVarintNatFuel 0 isFirst bs = none := rfl

theorem decodeVarintNatFuel_succ_nil (f : Nat) (isFirst : Bool) :
    decodeVarintNatFuel (f + 1) isFirst [] = none := rfl

theorem decodeVarintNatFuel_succ_cons (f : Nat) (isFirst : Bool) (b : UInt8)
    (rest : List UInt8) :
    decodeVarintNatFuel (f + 1) isFirst (b :: rest) =
      match Nat.blt b.toNat 128 with
      | true =>
        match !isFirst && Nat.beq b.toNat 0 with
        | true => none
        | false => some (b.toNat, rest)
      | false =>
        (decodeVarintNatFuel f false rest).map
          (fun r => ((b.toNat - 128) + 128 * r.1, r.2)) := rfl

theorem decodeVarintNatLoop_succ_cons (f : Nat) (isFirst : Bool)
    (acc mult : Nat) (b : UInt8) (rest : List UInt8) :
    decodeVarintNatLoop (f + 1) isFirst acc mult (b :: rest) =
      match Nat.blt b.toNat 128 with
      | true =>
        match !isFirst && Nat.beq b.toNat 0 with
        | true => none
        | false => some (acc + b.toNat * mult, rest)
      | false =>
        decodeVarintNatLoop f false (acc + (b.toNat - 128) * mult)
          (mult * 128) rest := rfl

theorem decodeVarintNatSteps_succ_cons (f : Nat) (b : UInt8)
    (rest : List UInt8) :
    decodeVarintNatSteps (f + 1) (b :: rest) =
      match Nat.blt b.toNat 128 with
      | true => 1
      | false => 1 + decodeVarintNatSteps f rest := rfl

/-- Exact equivalence between the iterative accumulator loop and the recursive
canonical LEB128 decoder. -/
theorem decodeVarintNatLoop_eq :
    ∀ (fuel : Nat) (isFirst : Bool) (acc mult : Nat) (bs : List UInt8),
      decodeVarintNatLoop fuel isFirst acc mult bs =
        (decodeVarintNatFuel fuel isFirst bs).map
          (fun r => (acc + r.1 * mult, r.2))
  | 0, _, _, _, _ => rfl
  | _ + 1, _, _, _, [] => rfl
  | f + 1, isFirst, acc, mult, b :: rest => by
    rw [decodeVarintNatLoop_succ_cons, decodeVarintNatFuel_succ_cons]
    cases hLt : Nat.blt b.toNat 128 with
    | true =>
      dsimp only
      cases (!isFirst && Nat.beq b.toNat 0) <;> rfl
    | false =>
      dsimp only
      rw [decodeVarintNatLoop_eq f false (acc + (b.toNat - 128) * mult)
            (mult * 128) rest]
      cases hRec : decodeVarintNatFuel f false rest with
      | none => rfl
      | some r =>
        dsimp only [Option.map]
        have hArith :
            acc + (b.toNat - 128) * mult + r.1 * (mult * 128) =
              acc + (b.toNat - 128 + 128 * r.1) * mult := by
          rw [Nat.add_assoc, Nat.add_mul (b.toNat - 128) (128 * r.1) mult]
          have hMul : r.1 * (mult * 128) = (128 * r.1) * mult := by
            rw [Nat.mul_comm mult 128, ← Nat.mul_assoc, Nat.mul_comm r.1 128]
          rw [hMul]
        rw [hArith]

/-- Starting at `acc = 0`, `mult = 1`, `decodeVarintNatLoop` agrees identically
with `decodeVarintNatFuel`. -/
theorem decodeVarintNatLoop_init (fuel : Nat) (isFirst : Bool)
    (bs : List UInt8) :
    decodeVarintNatLoop fuel isFirst 0 1 bs =
      decodeVarintNatFuel fuel isFirst bs := by
  rw [decodeVarintNatLoop_eq]
  cases h : decodeVarintNatFuel fuel isFirst bs with
  | none => rfl
  | some r =>
    dsimp only [Option.map]
    rw [Nat.zero_add, Nat.mul_one]

/-- Every call to `decodeVarintNatSteps` performs at most `fuel` iterations. -/
theorem decodeVarintNatSteps_le_fuel :
    ∀ (fuel : Nat) (bs : List UInt8), decodeVarintNatSteps fuel bs ≤ fuel
  | 0, _ => Nat.le_refl 0
  | f + 1, [] => Nat.zero_le (f + 1)
  | f + 1, b :: rest => by
    rw [decodeVarintNatSteps_succ_cons]
    cases Nat.blt b.toNat 128 with
    | true => exact Nat.succ_le_succ (Nat.zero_le f)
    | false =>
      dsimp only
      rw [Nat.add_comm 1 (decodeVarintNatSteps f rest)]
      exact Nat.succ_le_succ (decodeVarintNatSteps_le_fuel f rest)

/-- Every call to `decodeVarintNatSteps` inspects at most `bs.length` bytes. -/
theorem decodeVarintNatSteps_le_length :
    ∀ (fuel : Nat) (bs : List UInt8), decodeVarintNatSteps fuel bs ≤ bs.length
  | 0, bs => Nat.zero_le bs.length
  | _ + 1, [] => Nat.le_refl 0
  | f + 1, b :: rest => by
    rw [decodeVarintNatSteps_succ_cons]
    cases Nat.blt b.toNat 128 with
    | true => exact Nat.succ_le_succ (Nat.zero_le rest.length)
    | false =>
      dsimp only
      rw [Nat.add_comm 1 (decodeVarintNatSteps f rest)]
      exact Nat.succ_le_succ (decodeVarintNatSteps_le_length f rest)

/-- Length bounds for canonical LEB128 encoding within budget `fuel ≥ 1`:
`1 ≤ (encodeVarintNatFuel fuel n).length ≤ fuel`. -/
theorem encodeVarintNatFuel_length_bounds (fuel : Nat) :
    ∀ (n : Nat), 1 ≤ fuel → n < Nat.pow 128 fuel →
      1 ≤ (encodeVarintNatFuel fuel n).length ∧
      (encodeVarintNatFuel fuel n).length ≤ fuel := by
  induction fuel with
  | zero =>
    intro _ hPos _
    nomatch hPos
  | succ f ih =>
    intro n _ hBound
    rw [encodeVarintNatFuel_succ]
    cases hLt : Nat.blt n 128 with
    | true =>
      exact ⟨Nat.le_refl 1, Nat.succ_le_succ (Nat.zero_le f)⟩
    | false =>
      dsimp only [List.length]
      have hGe : 128 ≤ n := (nat_blt_false_iff n 128).mp hLt
      rw [nat_pow_succ] at hBound
      have hDivLt : Nat.div n 128 < Nat.pow 128 f :=
        nat_div_lt_of_lt_mul hBound
      have hDivPos : 1 ≤ Nat.div n 128 :=
        nat_div_pos_of_le (by decide : 0 < 128) hGe
      have hFPos : 1 ≤ f := by
        cases f with
        | zero => exact False.elim (Nat.not_lt_of_le hDivPos hDivLt)
        | succ f' => exact Nat.succ_le_succ (Nat.zero_le f')
      have hRec := ih (Nat.div n 128) hFPos hDivLt
      exact ⟨Nat.le_trans hRec.1 (Nat.le_succ _), Nat.succ_le_succ hRec.2⟩

/-- Fuel irrelevance for encoding: once `n < 128 ^ f₁` and `1 ≤ f₁ ≤ f₂`,
extra fuel produces the exact same canonical byte sequence. -/
theorem encodeVarintNatFuel_fuel_irrel (f₁ : Nat) :
    ∀ (f₂ n : Nat), 1 ≤ f₁ → f₁ ≤ f₂ → n < Nat.pow 128 f₁ →
      encodeVarintNatFuel f₁ n = encodeVarintNatFuel f₂ n := by
  induction f₁ with
  | zero =>
    intro _ _ hPos _ _
    nomatch hPos
  | succ f₁ ih =>
    intro f₂ n _ hLe hBound
    cases f₂ with
    | zero => nomatch hLe
    | succ f₂ =>
      rw [encodeVarintNatFuel_succ, encodeVarintNatFuel_succ]
      cases hLt : Nat.blt n 128 with
      | true => rfl
      | false =>
        dsimp only
        have hGe : 128 ≤ n := (nat_blt_false_iff n 128).mp hLt
        rw [nat_pow_succ] at hBound
        have hDivLt : Nat.div n 128 < Nat.pow 128 f₁ :=
          nat_div_lt_of_lt_mul hBound
        have hDivPos : 1 ≤ Nat.div n 128 :=
          nat_div_pos_of_le (by decide : 0 < 128) hGe
        have hF1Pos : 1 ≤ f₁ := by
          cases f₁ with
          | zero => exact False.elim (Nat.not_lt_of_le hDivPos hDivLt)
          | succ f₁' => exact Nat.succ_le_succ (Nat.zero_le f₁')
        rw [ih f₂ (Nat.div n 128) hF1Pos (Nat.le_of_succ_le_succ hLe) hDivLt]

/-- Prefix decode-after-encode for canonical LEB128 over any fuel `≥ 1`,
preserving arbitrary trailing bytes `rest`. -/
theorem decodeVarintNatFuel_encodeVarintNatFuel (fuel : Nat) :
    ∀ (n : Nat) (isFirst : Bool) (rest : List UInt8),
      1 ≤ fuel → n < Nat.pow 128 fuel → (isFirst = true ∨ 1 ≤ n) →
      decodeVarintNatFuel fuel isFirst (encodeVarintNatFuel fuel n ++ rest) =
        some (n, rest) := by
  induction fuel with
  | zero =>
    intro _ _ _ hPos _ _
    nomatch hPos
  | succ f ih =>
    intro n isFirst rest _ hBound hFirst
    rw [encodeVarintNatFuel_succ]
    cases hLt : Nat.blt n 128 with
    | true =>
      dsimp only [List.cons_append, List.nil_append]
      rw [decodeVarintNatFuel_succ_cons]
      have hNlt : n < 128 := (nat_blt_iff n 128).mp hLt
      have hNlt256 : n < Nat.pow 2 8 :=
        Nat.lt_trans hNlt (by decide : 128 < Nat.pow 2 8)
      rw [u8_toNat_ofNat_of_lt hNlt256, hLt]
      dsimp only
      cases isFirst with
      | true => rfl
      | false =>
        cases hFirst with
        | inl hT => nomatch hT
        | inr hPos =>
          cases n with
          | zero => nomatch hPos
          | succ _ => rfl
    | false =>
      dsimp only [List.cons_append]
      rw [decodeVarintNatFuel_succ_cons]
      have hGe : 128 ≤ n := (nat_blt_false_iff n 128).mp hLt
      rw [nat_pow_succ] at hBound
      have hDivLt : Nat.div n 128 < Nat.pow 128 f :=
        nat_div_lt_of_lt_mul hBound
      have hDivPos : 1 ≤ Nat.div n 128 :=
        nat_div_pos_of_le (by decide : 0 < 128) hGe
      have hFPos : 1 ≤ f := by
        cases f with
        | zero => exact False.elim (Nat.not_lt_of_le hDivPos hDivLt)
        | succ f' => exact Nat.succ_le_succ (Nat.zero_le f')
      have hModLt : Nat.mod n 128 < 128 :=
        nat_mod_lt n (by decide : 0 < 128)
      have hByteLt256 : 128 + Nat.mod n 128 < Nat.pow 2 8 :=
        Nat.add_lt_add_left hModLt 128
      have hByteGe128 : 128 ≤ 128 + Nat.mod n 128 :=
        Nat.le_add_right 128 (Nat.mod n 128)
      rw [u8_toNat_ofNat_of_lt hByteLt256,
          (nat_blt_false_iff (128 + Nat.mod n 128) 128).mpr hByteGe128]
      dsimp only
      rw [ih (Nat.div n 128) false rest hFPos hDivLt (Or.inr hDivPos)]
      dsimp only [Option.map]
      rw [nat_add_sub_cancel_left 128 (Nat.mod n 128),
          Nat.add_comm (Nat.mod n 128) (128 * Nat.div n 128),
          nat_div_add_mod n 128]

/-- Exact iteration count on valid canonical encodings: `decodeVarintNatSteps`
inspects exactly `(encodeVarintNatFuel fuel n).length` bytes. -/
theorem decodeVarintNatSteps_encodeVarintNatFuel (fuel : Nat) :
    ∀ (n : Nat) (rest : List UInt8),
      1 ≤ fuel → n < Nat.pow 128 fuel →
      decodeVarintNatSteps fuel (encodeVarintNatFuel fuel n ++ rest) =
        (encodeVarintNatFuel fuel n).length := by
  induction fuel with
  | zero =>
    intro _ _ hPos _
    nomatch hPos
  | succ f ih =>
    intro n rest _ hBound
    rw [encodeVarintNatFuel_succ]
    cases hLt : Nat.blt n 128 with
    | true =>
      dsimp only [List.cons_append, List.nil_append, List.length]
      rw [decodeVarintNatSteps_succ_cons]
      have hNlt : n < 128 := (nat_blt_iff n 128).mp hLt
      have hNlt256 : n < Nat.pow 2 8 :=
        Nat.lt_trans hNlt (by decide : 128 < Nat.pow 2 8)
      rw [u8_toNat_ofNat_of_lt hNlt256, hLt]
    | false =>
      dsimp only [List.cons_append, List.length]
      rw [decodeVarintNatSteps_succ_cons]
      have hGe : 128 ≤ n := (nat_blt_false_iff n 128).mp hLt
      rw [nat_pow_succ] at hBound
      have hDivLt : Nat.div n 128 < Nat.pow 128 f :=
        nat_div_lt_of_lt_mul hBound
      have hDivPos : 1 ≤ Nat.div n 128 :=
        nat_div_pos_of_le (by decide : 0 < 128) hGe
      have hFPos : 1 ≤ f := by
        cases f with
        | zero => exact False.elim (Nat.not_lt_of_le hDivPos hDivLt)
        | succ f' => exact Nat.succ_le_succ (Nat.zero_le f')
      have hModLt : Nat.mod n 128 < 128 :=
        nat_mod_lt n (by decide : 0 < 128)
      have hByteLt256 : 128 + Nat.mod n 128 < Nat.pow 2 8 :=
        Nat.add_lt_add_left hModLt 128
      have hByteGe128 : 128 ≤ 128 + Nat.mod n 128 :=
        Nat.le_add_right 128 (Nat.mod n 128)
      rw [u8_toNat_ofNat_of_lt hByteLt256,
          (nat_blt_false_iff (128 + Nat.mod n 128) 128).mpr hByteGe128]
      dsimp only
      rw [ih (Nat.div n 128) rest hFPos hDivLt, Nat.add_comm 1]

/-- Canonical non-overlong `PrefixEncDec` and value bounds for
`decodeVarintNatFuel`: every accepted prefix is uniquely the canonical encoding
of the decoded value, strictly below `128 ^ fuel`. -/
theorem encodeVarintNatFuel_of_decodeVarintNatFuel (fuel : Nat) :
    ∀ (isFirst : Bool) (bs : List UInt8) (n : Nat) (rest : List UInt8),
      decodeVarintNatFuel fuel isFirst bs = some (n, rest) →
      n < Nat.pow 128 fuel ∧
      (isFirst = false → 1 ≤ n) ∧
      encodeVarintNatFuel fuel n ++ rest = bs := by
  induction fuel with
  | zero =>
    intro _ _ _ _ h
    nomatch h
  | succ f ih =>
    intro isFirst bs n rest h
    cases bs with
    | nil => nomatch h
    | cons b tail =>
      rw [decodeVarintNatFuel_succ_cons] at h
      cases hLt : Nat.blt b.toNat 128 with
      | true =>
        rw [hLt] at h
        dsimp only at h
        have hBlt : b.toNat < 128 := (nat_blt_iff b.toNat 128).mp hLt
        cases hZero : (!isFirst && Nat.beq b.toNat 0) with
        | true =>
          rw [hZero] at h
          nomatch h
        | false =>
          rw [hZero] at h
          injection h with hPair
          injection hPair with hN hRest
          subst hN
          subst hRest
          have hPow : 128 ≤ Nat.pow 128 (f + 1) := by
            rw [nat_pow_succ]
            have hP : 1 ≤ Nat.pow 128 f := pow128_pos f
            have hM := Nat.mul_le_mul_right 128 hP
            rw [Nat.one_mul] at hM
            exact hM
          have hNonZero : isFirst = false → 1 ≤ b.toNat := by
            intro hF
            rw [hF] at hZero
            exact nat_pos_of_beq_zero_false hZero
          refine ⟨Nat.lt_of_lt_of_le hBlt hPow, hNonZero, ?_⟩
          rw [encodeVarintNatFuel_succ, hLt]
          dsimp only [List.cons_append, List.nil_append]
          rw [u8_ofNat_toNat]
      | false =>
        rw [hLt] at h
        dsimp only at h
        have hBge : 128 ≤ b.toNat := (nat_blt_false_iff b.toNat 128).mp hLt
        have hBlt256 : b.toNat < 256 := u8_toNat_lt b
        have hSubLt : b.toNat - 128 < 128 := by
          have hSum : (b.toNat - 128) + 128 < 128 + 128 := by
            rw [nat_sub_add_cancel hBge]
            exact hBlt256
          exact nat_lt_of_add_lt_add_right hSum
        cases hRec : decodeVarintNatFuel f false tail with
        | none =>
          rw [hRec] at h
          nomatch h
        | some r =>
          rw [hRec] at h
          dsimp only [Option.map] at h
          injection h with hPair
          injection hPair with hN hRest
          subst hN
          subst hRest
          have hIH := ih false tail r.1 r.2 hRec
          have hHiLt : r.1 < Nat.pow 128 f := hIH.1
          have hHiPos : 1 ≤ r.1 := hIH.2.1 rfl
          have hRecEnc : encodeVarintNatFuel f r.1 ++ r.2 = tail := hIH.2.2
          have hNlt : (b.toNat - 128) + 128 * r.1 < Nat.pow 128 (f + 1) := by
            rw [nat_pow_succ]
            exact nat_add_128_mul_lt hSubLt hHiLt
          have hNge128 : 128 ≤ (b.toNat - 128) + 128 * r.1 := by
            have h1 : 128 * 1 ≤ 128 * r.1 := Nat.mul_le_mul_left 128 hHiPos
            rw [Nat.mul_one] at h1
            exact Nat.le_trans h1 (Nat.le_add_left (128 * r.1) (b.toNat - 128))
          have hNpos : 1 ≤ (b.toNat - 128) + 128 * r.1 :=
            Nat.le_trans (by decide : 1 ≤ 128) hNge128
          refine ⟨hNlt, fun _ => hNpos, ?_⟩
          rw [encodeVarintNatFuel_succ,
              (nat_blt_false_iff _ 128).mpr hNge128]
          dsimp only [List.cons_append]
          rw [nat_add_mul_mod_left hSubLt,
              nat_add_mul_div_left (by decide : 0 < 128) hSubLt,
              Nat.add_comm 128 (b.toNat - 128),
              nat_sub_add_cancel hBge,
              u8_ofNat_toNat, hRecEnc]

/-! ## Part III: `UInt32` (`1..=5` B) and `UInt64` (`1..=10` B) Codecs -/

/-- Canonical non-overlong LEB128 encoder for `UInt32` (`1..=5` bytes). -/
@[expose] def encodeVarint32 (v : UInt32) : List UInt8 :=
  encodeVarintNatFuel maxVarint32Bytes v.toNat

/-- Canonical non-overlong LEB128 prefix decoder for `UInt32` (`1..=5` bytes,
rejecting overlong encodings and 5th-byte overflow `> 0x0F`). -/
@[expose] def decodeVarint32 (bs : List UInt8) : Option (UInt32 × List UInt8) :=
  (decodeVarintNatFuel maxVarint32Bytes true bs).bind (fun r =>
    match Nat.blt r.1 u32Bound with
    | true => some (UInt32.ofNat r.1, r.2)
    | false => none)

/-- Canonical non-overlong LEB128 encoder for `UInt64` (`1..=10` bytes). -/
@[expose] def encodeVarint64 (v : UInt64) : List UInt8 :=
  encodeVarintNatFuel maxVarint64Bytes v.toNat

/-- Canonical non-overlong LEB128 prefix decoder for `UInt64` (`1..=10` bytes,
rejecting overlong encodings and 10th-byte overflow `> 0x01`). -/
@[expose] def decodeVarint64 (bs : List UInt8) : Option (UInt64 × List UInt8) :=
  (decodeVarintNatFuel maxVarint64Bytes true bs).bind (fun r =>
    match Nat.blt r.1 u64Bound with
    | true => some (UInt64.ofNat r.1, r.2)
    | false => none)

/-- `encodeVarint32` and `encodeVarint64` produce byte-for-byte identical output
for every `UInt32` value promoted to `UInt64`. -/
theorem encodeVarint32_eq_encodeVarint64 (v : UInt32) :
    encodeVarint32 v = encodeVarint64 (UInt64.ofNat v.toNat) := by
  dsimp only [encodeVarint32, encodeVarint64, maxVarint32Bytes, maxVarint64Bytes]
  have hLt64 : v.toNat < Nat.pow 2 64 :=
    Nat.lt_trans (u32_toNat_lt v) (nat_two_pow_lt_of_lt (by decide : 32 < 64))
  rw [u64_toNat_ofNat_of_lt hLt64]
  exact encodeVarintNatFuel_fuel_irrel 5 10 v.toNat
    (by decide) (by decide)
    (Nat.lt_trans (u32_toNat_lt v) u32Bound_lt_pow128_five)

/-- Canonical `UInt32` LEB128 `PrefixCodec`. -/
@[expose] def varint32PrefixCodec : PrefixCodec UInt32 UInt8 where
  enc := encodeVarint32
  dec := decodeVarint32

/-- Canonical `UInt64` LEB128 `PrefixCodec`. -/
@[expose] def varint64PrefixCodec : PrefixCodec UInt64 UInt8 where
  enc := encodeVarint64
  dec := decodeVarint64

theorem varint32_length_bounds (v : UInt32) :
    1 ≤ (encodeVarint32 v).length ∧ (encodeVarint32 v).length ≤ 5 :=
  encodeVarintNatFuel_length_bounds 5 v.toNat (by decide)
    (Nat.lt_trans (u32_toNat_lt v) u32Bound_lt_pow128_five)

theorem varint64_length_bounds (v : UInt64) :
    1 ≤ (encodeVarint64 v).length ∧ (encodeVarint64 v).length ≤ 10 :=
  encodeVarintNatFuel_length_bounds 10 v.toNat (by decide)
    (Nat.lt_trans (u64_toNat_lt v) u64Bound_lt_pow128_ten)

theorem varint32_nonEmptyEnc : NonEmptyEnc varint32PrefixCodec := by
  intro v hNil
  have hPos := (varint32_length_bounds v).1
  dsimp only [varint32PrefixCodec] at hNil
  rw [hNil] at hPos
  nomatch hPos

theorem varint64_nonEmptyEnc : NonEmptyEnc varint64PrefixCodec := by
  intro v hNil
  have hPos := (varint64_length_bounds v).1
  dsimp only [varint64PrefixCodec] at hNil
  rw [hNil] at hPos
  nomatch hPos

/-- `PrefixDecEnc` for canonical `UInt32` varints (`1..=5` bytes). -/
theorem varint32_prefixDecEnc : PrefixDecEnc varint32PrefixCodec := by
  intro v rest
  dsimp only [varint32PrefixCodec, encodeVarint32, decodeVarint32]
  have hBound : v.toNat < Nat.pow 128 maxVarint32Bytes :=
    Nat.lt_trans (u32_toNat_lt v) u32Bound_lt_pow128_five
  rw [decodeVarintNatFuel_encodeVarintNatFuel maxVarint32Bytes v.toNat true rest
        (by decide) hBound (Or.inl rfl)]
  dsimp only [Option.bind]
  rw [(nat_blt_iff v.toNat u32Bound).mpr (u32_toNat_lt v), u32_ofNat_toNat]

/-- `PrefixEncDec` (non-overlong canonicality) for `UInt32` varints. -/
theorem varint32_prefixEncDec : PrefixEncDec varint32PrefixCodec := by
  intro bs v rest h
  dsimp only [varint32PrefixCodec, encodeVarint32, decodeVarint32] at h
  dsimp only [varint32PrefixCodec, encodeVarint32]
  cases hDec : decodeVarintNatFuel maxVarint32Bytes true bs with
  | none =>
    rw [hDec] at h
    nomatch h
  | some r =>
    rw [hDec] at h
    dsimp only [Option.bind] at h
    cases hLt : Nat.blt r.1 u32Bound with
    | false =>
      rw [hLt] at h
      nomatch h
    | true =>
      rw [hLt] at h
      injection h with hPair
      injection hPair with hV hRest
      subst hV
      subst hRest
      have hRlt : r.1 < u32Bound := (nat_blt_iff r.1 u32Bound).mp hLt
      rw [u32_toNat_ofNat_of_lt hRlt]
      exact (encodeVarintNatFuel_of_decodeVarintNatFuel maxVarint32Bytes true bs
        r.1 r.2 hDec).2.2

/-- `PrefixDecEnc` for canonical `UInt64` varints (`1..=10` bytes). -/
theorem varint64_prefixDecEnc : PrefixDecEnc varint64PrefixCodec := by
  intro v rest
  dsimp only [varint64PrefixCodec, encodeVarint64, decodeVarint64]
  have hBound : v.toNat < Nat.pow 128 maxVarint64Bytes :=
    Nat.lt_trans (u64_toNat_lt v) u64Bound_lt_pow128_ten
  rw [decodeVarintNatFuel_encodeVarintNatFuel maxVarint64Bytes v.toNat true rest
        (by decide) hBound (Or.inl rfl)]
  dsimp only [Option.bind]
  rw [(nat_blt_iff v.toNat u64Bound).mpr (u64_toNat_lt v), u64_ofNat_toNat]

/-- `PrefixEncDec` (non-overlong canonicality) for `UInt64` varints. -/
theorem varint64_prefixEncDec : PrefixEncDec varint64PrefixCodec := by
  intro bs v rest h
  dsimp only [varint64PrefixCodec, encodeVarint64, decodeVarint64] at h
  dsimp only [varint64PrefixCodec, encodeVarint64]
  cases hDec : decodeVarintNatFuel maxVarint64Bytes true bs with
  | none =>
    rw [hDec] at h
    nomatch h
  | some r =>
    rw [hDec] at h
    dsimp only [Option.bind] at h
    cases hLt : Nat.blt r.1 u64Bound with
    | false =>
      rw [hLt] at h
      nomatch h
    | true =>
      rw [hLt] at h
      injection h with hPair
      injection hPair with hV hRest
      subst hV
      subst hRest
      have hRlt : r.1 < u64Bound := (nat_blt_iff r.1 u64Bound).mp hLt
      rw [u64_toNat_ofNat_of_lt hRlt]
      exact (encodeVarintNatFuel_of_decodeVarintNatFuel maxVarint64Bytes true bs
        r.1 r.2 hDec).2.2

theorem varint32_prefixFree : PrefixFree varint32PrefixCodec :=
  prefixFree_of_prefixDecEnc varint32_prefixDecEnc

theorem varint64_prefixFree : PrefixFree varint64PrefixCodec :=
  prefixFree_of_prefixDecEnc varint64_prefixDecEnc

theorem varint32_whole_lawful : Lawful varint32PrefixCodec.whole :=
  ⟨PrefixCodec.whole_decEnc varint32_prefixDecEnc,
   PrefixCodec.whole_encDec varint32_prefixEncDec⟩

theorem varint64_whole_lawful : Lawful varint64PrefixCodec.whole :=
  ⟨PrefixCodec.whole_decEnc varint64_prefixDecEnc,
   PrefixCodec.whole_encDec varint64_prefixEncDec⟩

theorem varint32_whole_decInj : DecInj varint32PrefixCodec.whole :=
  decInj_of_encDec varint32_whole_lawful.2

theorem varint64_whole_decInj : DecInj varint64PrefixCodec.whole :=
  decInj_of_encDec varint64_whole_lawful.2

theorem varint32_listCodec_lawful : Lawful (listCodec varint32PrefixCodec) :=
  listCodec_lawful varint32_prefixDecEnc varint32_prefixEncDec
    varint32_nonEmptyEnc

theorem varint64_listCodec_lawful : Lawful (listCodec varint64PrefixCodec) :=
  listCodec_lawful varint64_prefixDecEnc varint64_prefixEncDec
    varint64_nonEmptyEnc

/-! ## Part IV: Explicit Overflow & Overlong Rejection Theorems -/

private theorem decodeVarintNatFuel_cont_prefix (k : Nat) :
    ∀ (rem : Nat) (isFirst : Bool) (pre tail : List UInt8) (n : Nat)
      (rest : List UInt8),
      pre.length = k + 1 →
      (∀ b, b ∈ pre → 128 ≤ b.toNat) →
      decodeVarintNatFuel ((k + 1) + rem) isFirst (pre ++ tail) = some (n, rest) →
      ∃ lo hi,
        decodeVarintNatFuel rem false tail = some (hi, rest) ∧
        n = lo + Nat.pow 128 (k + 1) * hi := by
  induction k with
  | zero =>
    intro rem isFirst pre tail n rest hLen hCont h
    cases pre with
    | nil => nomatch hLen
    | cons b pre' =>
      cases pre' with
      | cons _ _ => nomatch hLen
      | nil =>
        have hGe : 128 ≤ b.toNat := hCont b (List.Mem.head [])
        rw [Nat.add_comm 1 rem] at h
        dsimp only [List.cons_append, List.nil_append] at h
        rw [decodeVarintNatFuel_succ_cons,
            (nat_blt_false_iff b.toNat 128).mpr hGe] at h
        dsimp only at h
        cases hRec : decodeVarintNatFuel rem false tail with
        | none =>
          rw [hRec] at h
          nomatch h
        | some r =>
          rw [hRec] at h
          dsimp only [Option.map] at h
          injection h with hPair
          injection hPair with hN hRest
          subst hN
          subst hRest
          exact ⟨b.toNat - 128, r.1, rfl, rfl⟩
  | succ k ih =>
    intro rem isFirst pre tail n rest hLen hCont h
    cases pre with
    | nil => nomatch hLen
    | cons b pre' =>
      have hGe : 128 ≤ b.toNat := hCont b (List.Mem.head pre')
      have hLen' : pre'.length = k + 1 := Nat.succ.inj hLen
      have hCont' : ∀ x, x ∈ pre' → 128 ≤ x.toNat :=
        fun x hx => hCont x (List.Mem.tail b hx)
      have hIdx : (k + 2) + rem = ((k + 1) + rem) + 1 := by
        rw [Nat.add_comm (k + 2) rem, Nat.add_succ, Nat.add_comm rem (k + 1)]
      rw [hIdx] at h
      dsimp only [List.cons_append] at h
      rw [decodeVarintNatFuel_succ_cons,
          (nat_blt_false_iff b.toNat 128).mpr hGe] at h
      dsimp only at h
      cases hRec : decodeVarintNatFuel ((k + 1) + rem) false (pre' ++ tail) with
      | none =>
        rw [hRec] at h
        nomatch h
      | some r =>
        rw [hRec] at h
        dsimp only [Option.map] at h
        injection h with hPair
        injection hPair with hN hRest
        subst hN
        subst hRest
        have hSub := ih rem false pre' tail r.1 r.2 hLen' hCont' hRec
        cases hSub with
        | intro lo hEx =>
          cases hEx with
          | intro hi hAnd =>
            refine ⟨(b.toNat - 128) + 128 * lo, hi, hAnd.1, ?_⟩
            rw [hAnd.2, Nat.mul_add, ← Nat.add_assoc, ← Nat.mul_assoc,
                Nat.mul_comm 128 (Nat.pow 128 (k + 1)), ← nat_pow_succ]

/-- Tenth-byte overflow rejection for `decodeVarint64`: whenever 9 continuation
bytes (`≥ 0x80`) are followed by a 10th byte `b9` with `b9.toNat > 0x01`,
`decodeVarint64` rejects with `none` (covering both `2 ≤ b9 < 128` value
overflow `≥ 2^64` and `b9 ≥ 128` 11+-byte length overflow). -/
theorem decodeVarint64_rejects_tenth_byte_overflow (pre : List UInt8)
    (b9 : UInt8) (tail : List UInt8)
    (hLen : pre.length = 9)
    (hCont : ∀ b, b ∈ pre → 128 ≤ b.toNat)
    (hOver : 1 < b9.toNat) :
    decodeVarint64 (pre ++ (b9 :: tail)) = none := by
  dsimp only [decodeVarint64, maxVarint64Bytes]
  cases hDec : decodeVarintNatFuel 10 true (pre ++ (b9 :: tail)) with
  | none => rfl
  | some r =>
    dsimp only [Option.bind]
    have hPre := decodeVarintNatFuel_cont_prefix 8 1 true pre (b9 :: tail)
      r.1 r.2 hLen hCont hDec
    cases hPre with
    | intro lo hEx =>
      cases hEx with
      | intro hi hAnd =>
        have hTail := hAnd.1
        rw [decodeVarintNatFuel_succ_cons] at hTail
        cases hLt : Nat.blt b9.toNat 128 with
        | false =>
          rw [hLt] at hTail
          nomatch hTail
        | true =>
          rw [hLt] at hTail
          dsimp only at hTail
          have hBeq0 : Nat.beq b9.toNat 0 = false := by
            cases hB : b9.toNat with
            | zero => rw [hB] at hOver; nomatch hOver
            | succ _ => rfl
          rw [hBeq0] at hTail
          injection hTail with hPair
          injection hPair with hHi _
          have hGe2 : 2 ≤ hi := by
            rw [← hHi]
            exact hOver
          have hGeBound : u64Bound ≤ r.1 := by
            rw [hAnd.2, ← pow128_nine_mul_two_eq_u64Bound,
                Nat.mul_comm 2 (Nat.pow 128 9)]
            exact Nat.le_trans (Nat.mul_le_mul_left (Nat.pow 128 9) hGe2)
              (Nat.le_add_left _ lo)
          rw [(nat_blt_false_iff r.1 u64Bound).mpr hGeBound]

/-- Fifth-byte overflow rejection for `decodeVarint32`: whenever 4 continuation
bytes (`≥ 0x80`) are followed by a 5th byte `b4` with `b4.toNat > 0x0F`,
`decodeVarint32` rejects with `none`. -/
theorem decodeVarint32_rejects_fifth_byte_overflow (pre : List UInt8)
    (b4 : UInt8) (tail : List UInt8)
    (hLen : pre.length = 4)
    (hCont : ∀ b, b ∈ pre → 128 ≤ b.toNat)
    (hOver : 0x0F < b4.toNat) :
    decodeVarint32 (pre ++ (b4 :: tail)) = none := by
  dsimp only [decodeVarint32, maxVarint32Bytes]
  cases hDec : decodeVarintNatFuel 5 true (pre ++ (b4 :: tail)) with
  | none => rfl
  | some r =>
    dsimp only [Option.bind]
    have hPre := decodeVarintNatFuel_cont_prefix 3 1 true pre (b4 :: tail)
      r.1 r.2 hLen hCont hDec
    cases hPre with
    | intro lo hEx =>
      cases hEx with
      | intro hi hAnd =>
        have hTail := hAnd.1
        rw [decodeVarintNatFuel_succ_cons] at hTail
        cases hLt : Nat.blt b4.toNat 128 with
        | false =>
          rw [hLt] at hTail
          nomatch hTail
        | true =>
          rw [hLt] at hTail
          dsimp only at hTail
          have hBeq0 : Nat.beq b4.toNat 0 = false := by
            cases hB : b4.toNat with
            | zero => rw [hB] at hOver; nomatch hOver
            | succ _ => rfl
          rw [hBeq0] at hTail
          injection hTail with hPair
          injection hPair with hHi _
          have hGe16 : 16 ≤ hi := by
            rw [← hHi]
            exact hOver
          have hGeBound : u32Bound ≤ r.1 := by
            rw [hAnd.2, ← pow128_four_mul_sixteen_eq_u32Bound,
                Nat.mul_comm 16 (Nat.pow 128 4)]
            exact Nat.le_trans (Nat.mul_le_mul_left (Nat.pow 128 4) hGe16)
              (Nat.le_add_left _ lo)
          rw [(nat_blt_false_iff r.1 u32Bound).mpr hGeBound]

/-- Any non-empty continuation prefix terminated by `0x00` is rejected by
`decodeVarintNatFuel` (and hence by both `decodeVarint32` and
`decodeVarint64`). -/
theorem decodeVarintNatFuel_rejects_overlong (fuel : Nat) (pre : List UInt8)
    (tail : List UInt8) (hNonEmpty : 1 ≤ pre.length)
    (hCont : ∀ b, b ∈ pre → 128 ≤ b.toNat) :
    decodeVarintNatFuel fuel true (pre ++ (UInt8.ofNat 0 :: tail)) = none := by
  cases hDec : decodeVarintNatFuel fuel true (pre ++ (UInt8.ofNat 0 :: tail)) with
  | none => rfl
  | some r =>
    cases Nat.lt_or_ge fuel pre.length with
    | inl hShort =>
      have hRec : ∀ (f : Nat) (isFirst : Bool) (xs : List UInt8),
          f ≤ xs.length →
          (∀ b, b ∈ xs → 128 ≤ b.toNat) →
          decodeVarintNatFuel f isFirst (xs ++ (UInt8.ofNat 0 :: tail)) = none := by
        intro f
        induction f with
        | zero => intro _ _ _ _; rfl
        | succ f' ih =>
          intro isFirst xs hLe hC
          cases xs with
          | nil => nomatch hLe
          | cons b xs' =>
            dsimp only [List.cons_append]
            rw [decodeVarintNatFuel_succ_cons]
            have hGe : 128 ≤ b.toNat := hC b (List.Mem.head xs')
            rw [(nat_blt_false_iff b.toNat 128).mpr hGe]
            dsimp only
            rw [ih false xs' (Nat.le_of_succ_le_succ hLe)
                  (fun x hx => hC x (List.Mem.tail b hx))]
            rfl
      rw [hRec fuel true pre (Nat.le_of_lt hShort) hCont] at hDec
      nomatch hDec
    | inr hLong =>
      have hSplit : pre.length + (fuel - pre.length) = fuel := by
        rw [Nat.add_comm]
        exact nat_sub_add_cancel hLong
      rw [← hSplit] at hDec
      cases hLenEq : pre.length with
      | zero => rw [hLenEq] at hNonEmpty; nomatch hNonEmpty
      | succ k =>
        rw [hLenEq] at hDec
        have hPre := decodeVarintNatFuel_cont_prefix k (fuel - (k + 1))
          true pre (UInt8.ofNat 0 :: tail) r.1 r.2 hLenEq hCont hDec
        cases hPre with
        | intro _ hEx =>
          cases hEx with
          | intro _ hAnd =>
            have hTail := hAnd.1
            cases hRem : fuel - (k + 1) with
            | zero => rw [hRem] at hTail; nomatch hTail
            | succ rem' =>
              rw [hRem, decodeVarintNatFuel_succ_cons] at hTail
              nomatch hTail

theorem decodeVarint64_rejects_overlong (pre tail : List UInt8)
    (hNonEmpty : 1 ≤ pre.length) (hCont : ∀ b, b ∈ pre → 128 ≤ b.toNat) :
    decodeVarint64 (pre ++ (UInt8.ofNat 0 :: tail)) = none := by
  dsimp only [decodeVarint64]
  rw [decodeVarintNatFuel_rejects_overlong maxVarint64Bytes pre tail
        hNonEmpty hCont]
  rfl

theorem decodeVarint32_rejects_overlong (pre tail : List UInt8)
    (hNonEmpty : 1 ≤ pre.length) (hCont : ∀ b, b ∈ pre → 128 ≤ b.toNat) :
    decodeVarint32 (pre ++ (UInt8.ofNat 0 :: tail)) = none := by
  dsimp only [decodeVarint32]
  rw [decodeVarintNatFuel_rejects_overlong maxVarint32Bytes pre tail
        hNonEmpty hCont]
  rfl

/-! ## Part V: Step-Bound (`≤ 10` / `≤ 5` Iterations) & Byte-Credit Theorems -/

/-- Every `decodeVarint64` inspection performs at most `10` iterations. -/
theorem decodeVarint64_steps_le_10 (bs : List UInt8) :
    decodeVarintNatSteps maxVarint64Bytes bs ≤ 10 :=
  decodeVarintNatSteps_le_fuel maxVarint64Bytes bs

/-- Every `decodeVarint32` inspection performs at most `5` iterations. -/
theorem decodeVarint32_steps_le_5 (bs : List UInt8) :
    decodeVarintNatSteps maxVarint32Bytes bs ≤ 5 :=
  decodeVarintNatSteps_le_fuel maxVarint32Bytes bs

/-- Linear MIR step-budget ceiling for a `UInt64` varint decode loop: any loop
performing `decodeVarintNatSteps 10 bs` iterations of cost `bodyBound` plus
exit cost `exitBound` finishes within `10 * bodyBound + exitBound` steps. -/
theorem varint64_step_budget_le (bs : List UInt8) (bodyBound exitBound : Nat) :
    decodeVarintNatSteps maxVarint64Bytes bs * bodyBound + exitBound ≤
      10 * bodyBound + exitBound :=
  Nat.add_le_add_right
    (Nat.mul_le_mul_right bodyBound (decodeVarint64_steps_le_10 bs)) exitBound

/-- Linear MIR step-budget ceiling for a `UInt32` varint decode loop
(`≤ 5 * bodyBound + exitBound` steps). -/
theorem varint32_step_budget_le (bs : List UInt8) (bodyBound exitBound : Nat) :
    decodeVarintNatSteps maxVarint32Bytes bs * bodyBound + exitBound ≤
      5 * bodyBound + exitBound :=
  Nat.add_le_add_right
    (Nat.mul_le_mul_right bodyBound (decodeVarint32_steps_le_5 bs)) exitBound

/-- Exact consumed-byte and byte-credit bounds for `decodeVarint64`: every
successful decode strictly reduces remaining length (`rest.length < bs.length`)
and consumes between `1` and `10` bytes (`1 ≤ bs.length - rest.length ≤ 10`). -/
theorem decodeVarint64_consumed_bounds {bs : List UInt8} {v : UInt64}
    {rest : List UInt8} (h : decodeVarint64 bs = some (v, rest)) :
    rest.length < bs.length ∧
    1 ≤ bs.length - rest.length ∧
    bs.length - rest.length ≤ 10 := by
  have hEnc := varint64_prefixEncDec bs v rest h
  dsimp only [varint64PrefixCodec] at hEnc
  have hLenEq : (encodeVarint64 v).length + rest.length = bs.length := by
    rw [← List.length_append, hEnc]
  have hSub : bs.length - rest.length = (encodeVarint64 v).length := by
    rw [← hLenEq, Nat.add_sub_cancel]
  have hBnd := varint64_length_bounds v
  refine ⟨PrefixCodec.dec_length_lt varint64_prefixEncDec varint64_nonEmptyEnc h,
    ?_, ?_⟩
  · rw [hSub]; exact hBnd.1
  · rw [hSub]; exact hBnd.2

/-- Exact consumed-byte and byte-credit bounds for `decodeVarint32`
(`rest.length < bs.length`, `1 ≤ bs.length - rest.length ≤ 5`). -/
theorem decodeVarint32_consumed_bounds {bs : List UInt8} {v : UInt32}
    {rest : List UInt8} (h : decodeVarint32 bs = some (v, rest)) :
    rest.length < bs.length ∧
    1 ≤ bs.length - rest.length ∧
    bs.length - rest.length ≤ 5 := by
  have hEnc := varint32_prefixEncDec bs v rest h
  dsimp only [varint32PrefixCodec] at hEnc
  have hLenEq : (encodeVarint32 v).length + rest.length = bs.length := by
    rw [← List.length_append, hEnc]
  have hSub : bs.length - rest.length = (encodeVarint32 v).length := by
    rw [← hLenEq, Nat.add_sub_cancel]
  have hBnd := varint32_length_bounds v
  refine ⟨PrefixCodec.dec_length_lt varint32_prefixEncDec varint32_nonEmptyEnc h,
    ?_, ?_⟩
  · rw [hSub]; exact hBnd.1
  · rw [hSub]; exact hBnd.2

/-! ## Part VI: ZigZag 32-Bit and 64-Bit Bijections -/

/-- Mathematical ZigZag map `Int → Nat`: `0 ↦ 0`, `-1 ↦ 1`, `1 ↦ 2`, `-2 ↦ 3`,
... matching the Protobuf `sint32`/`sint64` ZigZag specification. -/
@[expose] def zigzagEncodeInt : Int → Nat
  | Int.ofNat n => 2 * n
  | Int.negSucc k => 2 * k + 1

/-- Inverse ZigZag map `Nat → Int`. -/
@[expose] def zigzagDecodeInt (u : Nat) : Int :=
  match Nat.beq (Nat.mod u 2) 0 with
  | true => Int.ofNat (Nat.div u 2)
  | false => Int.negSucc (Nat.div u 2)

theorem zigzagDecodeInt_encodeInt (z : Int) :
    zigzagDecodeInt (zigzagEncodeInt z) = z := by
  cases z with
  | ofNat n =>
    dsimp only [zigzagEncodeInt, zigzagDecodeInt]
    have hMod : Nat.mod (2 * n) 2 = 0 := nat_mul_mod_right 2 n
    have hDiv : Nat.div (2 * n) 2 = n := by
      have h := nat_add_mul_div_left (r := 0) (k := 2) (q := n)
        (by decide : 0 < 2) (by decide : 0 < 2)
      rw [Nat.zero_add] at h
      exact h
    rw [hMod, hDiv]
  | negSucc k =>
    dsimp only [zigzagEncodeInt, zigzagDecodeInt]
    have hMod : Nat.mod (2 * k + 1) 2 = 1 := by
      rw [Nat.add_comm (2 * k) 1]
      exact nat_add_mul_mod_left (by decide : 1 < 2)
    have hDiv : Nat.div (2 * k + 1) 2 = k := by
      rw [Nat.add_comm (2 * k) 1]
      exact nat_add_mul_div_left (by decide : 0 < 2) (by decide : 1 < 2)
    rw [hMod, hDiv]

theorem zigzagEncodeInt_decodeInt (u : Nat) :
    zigzagEncodeInt (zigzagDecodeInt u) = u := by
  dsimp only [zigzagDecodeInt]
  have hModLt : Nat.mod u 2 < 2 := nat_mod_lt u (by decide : 0 < 2)
  cases hMod : Nat.mod u 2 with
  | zero =>
    dsimp only [zigzagEncodeInt]
    have hEq := nat_div_add_mod u 2
    rw [hMod, Nat.add_zero] at hEq
    exact hEq
  | succ m =>
    cases m with
    | zero =>
      dsimp only [zigzagEncodeInt]
      have hEq := nat_div_add_mod u 2
      rw [hMod] at hEq
      exact hEq
    | succ m' =>
      rw [hMod] at hModLt
      exact False.elim (Nat.not_lt_of_le
        (Nat.succ_le_succ (Nat.succ_le_succ (Nat.zero_le m'))) hModLt)

/-- Signed 32-bit range predicate: `Int.ofNat n` with `n < 2^31`, or
`Int.negSucc k` with `k < 2^31` (equivalently `-2^31 ≤ z < 2^31`). -/
@[expose] def InI32Range : Int → Prop
  | Int.ofNat n => n < i32HalfBound
  | Int.negSucc k => k < i32HalfBound

/-- Signed 64-bit range predicate: `Int.ofNat n` with `n < 2^63`, or
`Int.negSucc k` with `k < 2^63` (equivalently `-2^63 ≤ z < 2^63`). -/
@[expose] def InI64Range : Int → Prop
  | Int.ofNat n => n < i64HalfBound
  | Int.negSucc k => k < i64HalfBound

/-- Boolean range check for `InI32Range`. -/
@[expose] def inI32RangeB : Int → Bool
  | Int.ofNat n => Nat.blt n i32HalfBound
  | Int.negSucc k => Nat.blt k i32HalfBound

/-- Boolean range check for `InI64Range`. -/
@[expose] def inI64RangeB : Int → Bool
  | Int.ofNat n => Nat.blt n i64HalfBound
  | Int.negSucc k => Nat.blt k i64HalfBound

private theorem two_mul_i32HalfBound : 2 * i32HalfBound = u32Bound := rfl

private theorem two_mul_i64HalfBound : 2 * i64HalfBound = u64Bound := rfl

private theorem two_mul_lt_of_lt_half {n half bound : Nat}
    (hBound : 2 * half = bound) (h : n < half) : 2 * n < bound := by
  rw [← hBound]
  have h1 : n + 1 ≤ half := h
  have h2 : 2 * (n + 1) ≤ 2 * half := Nat.mul_le_mul_left 2 h1
  rw [Nat.mul_succ] at h2
  exact Nat.lt_of_lt_of_le
    (Nat.lt_trans (Nat.lt_succ_self (2 * n)) (Nat.lt_succ_self (2 * n + 1))) h2

private theorem two_mul_succ_lt_of_lt_half {k half bound : Nat}
    (hBound : 2 * half = bound) (h : k < half) : 2 * k + 1 < bound := by
  rw [← hBound]
  have h1 : k + 1 ≤ half := h
  have h2 : 2 * (k + 1) ≤ 2 * half := Nat.mul_le_mul_left 2 h1
  rw [Nat.mul_succ] at h2
  exact Nat.lt_of_lt_of_le (Nat.lt_succ_self (2 * k + 1)) h2

/-- ZigZag encode a 32-bit signed integer into `UInt32`. -/
@[expose] def zigzagEncode32 (z : Int) : UInt32 :=
  UInt32.ofNat (zigzagEncodeInt z)

/-- ZigZag decode a `UInt32` into a signed integer in `[-2^31, 2^31 - 1]`. -/
@[expose] def zigzagDecode32 (u : UInt32) : Int :=
  zigzagDecodeInt u.toNat

/-- ZigZag encode a 64-bit signed integer into `UInt64`. -/
@[expose] def zigzagEncode64 (z : Int) : UInt64 :=
  UInt64.ofNat (zigzagEncodeInt z)

/-- ZigZag decode a `UInt64` into a signed integer in `[-2^63, 2^63 - 1]`. -/
@[expose] def zigzagDecode64 (u : UInt64) : Int :=
  zigzagDecodeInt u.toNat

theorem zigzagEncodeInt_lt_u32Bound {z : Int} (h : InI32Range z) :
    zigzagEncodeInt z < u32Bound := by
  cases z with
  | ofNat n => exact two_mul_lt_of_lt_half two_mul_i32HalfBound h
  | negSucc k => exact two_mul_succ_lt_of_lt_half two_mul_i32HalfBound h

theorem zigzagEncodeInt_lt_u64Bound {z : Int} (h : InI64Range z) :
    zigzagEncodeInt z < u64Bound := by
  cases z with
  | ofNat n => exact two_mul_lt_of_lt_half two_mul_i64HalfBound h
  | negSucc k => exact two_mul_succ_lt_of_lt_half two_mul_i64HalfBound h

/-- Every `UInt32` ZigZag-decodes into `[-2^31, 2^31 - 1]`. -/
theorem zigzagDecode32_inRange (u : UInt32) : InI32Range (zigzagDecode32 u) := by
  dsimp only [zigzagDecode32, zigzagDecodeInt]
  have hDiv : Nat.div u.toNat 2 < i32HalfBound :=
    nat_div_lt_of_lt_mul
      (by rw [Nat.mul_comm, two_mul_i32HalfBound]; exact u32_toNat_lt u)
  cases Nat.beq (Nat.mod u.toNat 2) 0 <;> exact hDiv

/-- Every `UInt64` ZigZag-decodes into `[-2^63, 2^63 - 1]`. -/
theorem zigzagDecode64_inRange (u : UInt64) : InI64Range (zigzagDecode64 u) := by
  dsimp only [zigzagDecode64, zigzagDecodeInt]
  have hDiv : Nat.div u.toNat 2 < i64HalfBound :=
    nat_div_lt_of_lt_mul
      (by rw [Nat.mul_comm, two_mul_i64HalfBound]; exact u64_toNat_lt u)
  cases Nat.beq (Nat.mod u.toNat 2) 0 <;> exact hDiv

/-- ZigZag 32-bit left inverse on `[-2^31, 2^31 - 1]`. -/
theorem zigzagDecode32_encode32 {z : Int} (h : InI32Range z) :
    zigzagDecode32 (zigzagEncode32 z) = z := by
  dsimp only [zigzagDecode32, zigzagEncode32]
  rw [u32_toNat_ofNat_of_lt (zigzagEncodeInt_lt_u32Bound h)]
  exact zigzagDecodeInt_encodeInt z

/-- ZigZag 32-bit right inverse on all `UInt32`. -/
theorem zigzagEncode32_decode32 (u : UInt32) :
    zigzagEncode32 (zigzagDecode32 u) = u := by
  dsimp only [zigzagEncode32, zigzagDecode32]
  rw [zigzagEncodeInt_decodeInt u.toNat]
  exact u32_ofNat_toNat u

/-- ZigZag 64-bit left inverse on `[-2^63, 2^63 - 1]`. -/
theorem zigzagDecode64_encode64 {z : Int} (h : InI64Range z) :
    zigzagDecode64 (zigzagEncode64 z) = z := by
  dsimp only [zigzagDecode64, zigzagEncode64]
  rw [u64_toNat_ofNat_of_lt (zigzagEncodeInt_lt_u64Bound h)]
  exact zigzagDecodeInt_encodeInt z

/-- ZigZag 64-bit right inverse on all `UInt64`. -/
theorem zigzagEncode64_decode64 (u : UInt64) :
    zigzagEncode64 (zigzagDecode64 u) = u := by
  dsimp only [zigzagEncode64, zigzagDecode64]
  rw [zigzagEncodeInt_decodeInt u.toNat]
  exact u64_ofNat_toNat u

/-- Two's-complement 32-bit signed word interpretation `UInt32 → Int` into
`[-2^31, 2^31 - 1]`. -/
@[expose] def i32OfTwosComp (w : UInt32) : Int :=
  match Nat.blt w.toNat i32HalfBound with
  | true => Int.ofNat w.toNat
  | false => Int.negSucc (u32Bound - 1 - w.toNat)

/-- Two's-complement 32-bit word encoding `Int → UInt32` from
`[-2^31, 2^31 - 1]`. -/
@[expose] def twosCompOfI32 : Int → UInt32
  | Int.ofNat n => UInt32.ofNat n
  | Int.negSucc k => UInt32.ofNat (u32Bound - 1 - k)

/-- Two's-complement 64-bit signed word interpretation `UInt64 → Int` into
`[-2^63, 2^63 - 1]`. -/
@[expose] def i64OfTwosComp (w : UInt64) : Int :=
  match Nat.blt w.toNat i64HalfBound with
  | true => Int.ofNat w.toNat
  | false => Int.negSucc (u64Bound - 1 - w.toNat)

/-- Two's-complement 64-bit word encoding `Int → UInt64` from
`[-2^63, 2^63 - 1]`. -/
@[expose] def twosCompOfI64 : Int → UInt64
  | Int.ofNat n => UInt64.ofNat n
  | Int.negSucc k => UInt64.ofNat (u64Bound - 1 - k)

private theorem twosComp_sub_lt_half {w half bound : Nat}
    (hHalf : 2 * half = bound) (hGe : half ≤ w) (hLt : w < bound) :
    bound - 1 - w < half := by
  have hLe : w ≤ bound - 1 := Nat.le_sub_one_of_lt hLt
  have hAdd : (bound - 1 - w) + w = bound - 1 := nat_sub_add_cancel hLe
  have hSumLt : (bound - 1 - w) + half < half + half := by
    have h1 : (bound - 1 - w) + half ≤ (bound - 1 - w) + w :=
      Nat.add_le_add_left hGe (bound - 1 - w)
    rw [hAdd] at h1
    have h2 : bound - 1 < bound :=
      Nat.sub_lt (Nat.lt_of_le_of_lt (Nat.zero_le w) hLt) (by decide : 0 < 1)
    have h3 : bound = half + half := by
      rw [← hHalf, Nat.two_mul]
    have h12 : (bound - 1 - w) + half < bound := Nat.lt_of_le_of_lt h1 h2
    exact Nat.lt_of_lt_of_eq h12 h3
  exact nat_lt_of_add_lt_add_right hSumLt

private theorem twosComp_sub_ge_half {k half bound : Nat}
    (hHalf : 2 * half = bound) (hLt : k < half) :
    half ≤ bound - 1 - k ∧ bound - 1 - k < bound := by
  have hBoundPos : 0 < bound := by
    rw [← hHalf]
    have hkPos : 0 < half := Nat.lt_of_le_of_lt (Nat.zero_le k) hLt
    rw [Nat.two_mul]
    exact Nat.lt_of_lt_of_le hkPos (Nat.le_add_right half half)
  have hKLe : k ≤ bound - 1 := by
    have h2 : half ≤ bound := by
      rw [← hHalf, Nat.two_mul]
      exact Nat.le_add_right half half
    exact Nat.le_sub_one_of_lt (Nat.lt_of_lt_of_le hLt h2)
  have hLtBound : bound - 1 - k < bound :=
    Nat.lt_of_le_of_lt (Nat.sub_le (bound - 1) k)
      (Nat.sub_lt hBoundPos (by decide : 0 < 1))
  have hGeHalf : half ≤ bound - 1 - k := by
    have hSum : half + k ≤ bound - 1 := by
      have h1 : half + (k + 1) ≤ half + half := Nat.add_le_add_left hLt half
      rw [← Nat.two_mul, hHalf] at h1
      exact Nat.le_sub_one_of_lt h1
    have hSub : (bound - 1 - k) + k = bound - 1 := nat_sub_add_cancel hKLe
    rw [← hSub] at hSum
    exact nat_le_of_add_le_add_right hSum
  exact ⟨hGeHalf, hLtBound⟩

theorem i32OfTwosComp_inRange (w : UInt32) : InI32Range (i32OfTwosComp w) := by
  dsimp only [i32OfTwosComp]
  cases hLt : Nat.blt w.toNat i32HalfBound with
  | true => exact (nat_blt_iff w.toNat i32HalfBound).mp hLt
  | false =>
    exact twosComp_sub_lt_half two_mul_i32HalfBound
      ((nat_blt_false_iff w.toNat i32HalfBound).mp hLt) (u32_toNat_lt w)

theorem i64OfTwosComp_inRange (w : UInt64) : InI64Range (i64OfTwosComp w) := by
  dsimp only [i64OfTwosComp]
  cases hLt : Nat.blt w.toNat i64HalfBound with
  | true => exact (nat_blt_iff w.toNat i64HalfBound).mp hLt
  | false =>
    exact twosComp_sub_lt_half two_mul_i64HalfBound
      ((nat_blt_false_iff w.toNat i64HalfBound).mp hLt) (u64_toNat_lt w)

theorem twosCompOfI32_i32OfTwosComp (w : UInt32) :
    twosCompOfI32 (i32OfTwosComp w) = w := by
  dsimp only [i32OfTwosComp]
  cases hLt : Nat.blt w.toNat i32HalfBound with
  | true =>
    dsimp only [twosCompOfI32]
    exact u32_ofNat_toNat w
  | false =>
    dsimp only [twosCompOfI32]
    have hLe : w.toNat ≤ u32Bound - 1 := Nat.le_sub_one_of_lt (u32_toNat_lt w)
    rw [nat_sub_sub_self hLe]
    exact u32_ofNat_toNat w

theorem i32OfTwosComp_twosCompOfI32 {z : Int} (h : InI32Range z) :
    i32OfTwosComp (twosCompOfI32 z) = z := by
  cases z with
  | ofNat n =>
    dsimp only [twosCompOfI32, i32OfTwosComp]
    have hLt32 : n < u32Bound :=
      Nat.lt_trans h (nat_two_pow_lt_of_lt (by decide : 31 < 32))
    rw [u32_toNat_ofNat_of_lt hLt32, (nat_blt_iff n i32HalfBound).mpr h]
  | negSucc k =>
    dsimp only [twosCompOfI32, i32OfTwosComp]
    have hB := twosComp_sub_ge_half two_mul_i32HalfBound h
    rw [u32_toNat_ofNat_of_lt hB.2,
        (nat_blt_false_iff _ i32HalfBound).mpr hB.1]
    have hKLe : k ≤ u32Bound - 1 :=
      Nat.le_sub_one_of_lt
        (Nat.lt_trans h (nat_two_pow_lt_of_lt (by decide : 31 < 32)))
    rw [nat_sub_sub_self hKLe]

theorem twosCompOfI64_i64OfTwosComp (w : UInt64) :
    twosCompOfI64 (i64OfTwosComp w) = w := by
  dsimp only [i64OfTwosComp]
  cases hLt : Nat.blt w.toNat i64HalfBound with
  | true =>
    dsimp only [twosCompOfI64]
    exact u64_ofNat_toNat w
  | false =>
    dsimp only [twosCompOfI64]
    have hLe : w.toNat ≤ u64Bound - 1 := Nat.le_sub_one_of_lt (u64_toNat_lt w)
    rw [nat_sub_sub_self hLe]
    exact u64_ofNat_toNat w

theorem i64OfTwosComp_twosCompOfI64 {z : Int} (h : InI64Range z) :
    i64OfTwosComp (twosCompOfI64 z) = z := by
  cases z with
  | ofNat n =>
    dsimp only [twosCompOfI64, i64OfTwosComp]
    have hLt64 : n < u64Bound :=
      Nat.lt_trans h (nat_two_pow_lt_of_lt (by decide : 63 < 64))
    rw [u64_toNat_ofNat_of_lt hLt64, (nat_blt_iff n i64HalfBound).mpr h]
  | negSucc k =>
    dsimp only [twosCompOfI64, i64OfTwosComp]
    have hB := twosComp_sub_ge_half two_mul_i64HalfBound h
    rw [u64_toNat_ofNat_of_lt hB.2,
        (nat_blt_false_iff _ i64HalfBound).mpr hB.1]
    have hKLe : k ≤ u64Bound - 1 :=
      Nat.le_sub_one_of_lt
        (Nat.lt_trans h (nat_two_pow_lt_of_lt (by decide : 63 < 64)))
    rw [nat_sub_sub_self hKLe]

/-- Two's-complement word-level ZigZag 32-bit encoder `UInt32 → UInt32`. -/
@[expose] def zigzagEncode32Bits (w : UInt32) : UInt32 :=
  zigzagEncode32 (i32OfTwosComp w)

/-- Two's-complement word-level ZigZag 32-bit decoder `UInt32 → UInt32`. -/
@[expose] def zigzagDecode32Bits (u : UInt32) : UInt32 :=
  twosCompOfI32 (zigzagDecode32 u)

/-- Two's-complement word-level ZigZag 64-bit encoder `UInt64 → UInt64`. -/
@[expose] def zigzagEncode64Bits (w : UInt64) : UInt64 :=
  zigzagEncode64 (i64OfTwosComp w)

/-- Two's-complement word-level ZigZag 64-bit decoder `UInt64 → UInt64`. -/
@[expose] def zigzagDecode64Bits (u : UInt64) : UInt64 :=
  twosCompOfI64 (zigzagDecode64 u)

theorem zigzagDecode32Bits_encode32Bits (w : UInt32) :
    zigzagDecode32Bits (zigzagEncode32Bits w) = w := by
  dsimp only [zigzagDecode32Bits, zigzagEncode32Bits]
  rw [zigzagDecode32_encode32 (i32OfTwosComp_inRange w)]
  exact twosCompOfI32_i32OfTwosComp w

theorem zigzagEncode32Bits_decode32Bits (u : UInt32) :
    zigzagEncode32Bits (zigzagDecode32Bits u) = u := by
  dsimp only [zigzagEncode32Bits, zigzagDecode32Bits]
  rw [i32OfTwosComp_twosCompOfI32 (zigzagDecode32_inRange u)]
  exact zigzagEncode32_decode32 u

theorem zigzagDecode64Bits_encode64Bits (w : UInt64) :
    zigzagDecode64Bits (zigzagEncode64Bits w) = w := by
  dsimp only [zigzagDecode64Bits, zigzagEncode64Bits]
  rw [zigzagDecode64_encode64 (i64OfTwosComp_inRange w)]
  exact twosCompOfI64_i64OfTwosComp w

theorem zigzagEncode64Bits_decode64Bits (u : UInt64) :
    zigzagEncode64Bits (zigzagDecode64Bits u) = u := by
  dsimp only [zigzagEncode64Bits, zigzagDecode64Bits]
  rw [i64OfTwosComp_twosCompOfI64 (zigzagDecode64_inRange u)]
  exact zigzagEncode64_decode64 u

/-- Canonical signed `sint32` (two's-complement word) LEB128 `PrefixCodec`. -/
@[expose] def sint32PrefixCodec : PrefixCodec UInt32 UInt8 where
  enc w := encodeVarint32 (zigzagEncode32Bits w)
  dec bs := (decodeVarint32 bs).map (fun r => (zigzagDecode32Bits r.1, r.2))

/-- Canonical signed `sint64` (two's-complement word) LEB128 `PrefixCodec`. -/
@[expose] def sint64PrefixCodec : PrefixCodec UInt64 UInt8 where
  enc w := encodeVarint64 (zigzagEncode64Bits w)
  dec bs := (decodeVarint64 bs).map (fun r => (zigzagDecode64Bits r.1, r.2))

theorem sint32_prefixDecEnc : PrefixDecEnc sint32PrefixCodec := by
  intro w rest
  dsimp only [sint32PrefixCodec]
  have h := varint32_prefixDecEnc (zigzagEncode32Bits w) rest
  dsimp only [varint32PrefixCodec] at h
  rw [h]
  dsimp only [Option.map]
  rw [zigzagDecode32Bits_encode32Bits]

theorem sint32_prefixEncDec : PrefixEncDec sint32PrefixCodec := by
  intro bs w rest h
  dsimp only [sint32PrefixCodec] at h
  dsimp only [sint32PrefixCodec]
  cases hDec : decodeVarint32 bs with
  | none =>
    rw [hDec] at h
    nomatch h
  | some r =>
    rw [hDec] at h
    dsimp only [Option.map] at h
    injection h with hPair
    injection hPair with hW hRest
    subst hW
    subst hRest
    rw [zigzagEncode32Bits_decode32Bits]
    exact varint32_prefixEncDec bs r.1 r.2 hDec

theorem sint64_prefixDecEnc : PrefixDecEnc sint64PrefixCodec := by
  intro w rest
  dsimp only [sint64PrefixCodec]
  have h := varint64_prefixDecEnc (zigzagEncode64Bits w) rest
  dsimp only [varint64PrefixCodec] at h
  rw [h]
  dsimp only [Option.map]
  rw [zigzagDecode64Bits_encode64Bits]

theorem sint64_prefixEncDec : PrefixEncDec sint64PrefixCodec := by
  intro bs w rest h
  dsimp only [sint64PrefixCodec] at h
  dsimp only [sint64PrefixCodec]
  cases hDec : decodeVarint64 bs with
  | none =>
    rw [hDec] at h
    nomatch h
  | some r =>
    rw [hDec] at h
    dsimp only [Option.map] at h
    injection h with hPair
    injection hPair with hW hRest
    subst hW
    subst hRest
    rw [zigzagEncode64Bits_decode64Bits]
    exact varint64_prefixEncDec bs r.1 r.2 hDec

/-! ## Part VII: Kernel-Checked Positive & Negative Edge Canaries -/

/-- Edge-case canary covering `0`, `127`, `128`, `150`, `u32::MAX`, `u64::MAX`,
overlong rejection (`[0x80, 0x00]`), 5th-byte (`0x10`) and 10th-byte (`0x02`)
overflow rejection, and ZigZag 32/64 boundary values (`0`, `-1`, `1`, `-2`,
`-2^31`, `-2^63`). -/
theorem canary_varint_edge :
    encodeVarint32 (UInt32.ofNat 0) = [UInt8.ofNat 0] ∧
    encodeVarint32 (UInt32.ofNat 127) = [UInt8.ofNat 0x7F] ∧
    encodeVarint32 (UInt32.ofNat 128) = [UInt8.ofNat 0x80, UInt8.ofNat 0x01] ∧
    encodeVarint32 (UInt32.ofNat 150) = [UInt8.ofNat 0x96, UInt8.ofNat 0x01] ∧
    encodeVarint32 (UInt32.ofNat (u32Bound - 1)) =
      [UInt8.ofNat 0xFF, UInt8.ofNat 0xFF, UInt8.ofNat 0xFF,
       UInt8.ofNat 0xFF, UInt8.ofNat 0x0F] ∧
    decodeVarint32
      [UInt8.ofNat 0x80, UInt8.ofNat 0x80, UInt8.ofNat 0x80,
       UInt8.ofNat 0x80, UInt8.ofNat 0x10] = none ∧
    decodeVarint32 [UInt8.ofNat 0x80, UInt8.ofNat 0x00] = none ∧
    decodeVarint64 [UInt8.ofNat 0x80, UInt8.ofNat 0x00] = none ∧
    decodeVarint64
      [UInt8.ofNat 0x80, UInt8.ofNat 0x80, UInt8.ofNat 0x80,
       UInt8.ofNat 0x80, UInt8.ofNat 0x80, UInt8.ofNat 0x80,
       UInt8.ofNat 0x80, UInt8.ofNat 0x80, UInt8.ofNat 0x80,
       UInt8.ofNat 0x02] = none ∧
    decodeVarint64
      [UInt8.ofNat 0xFF, UInt8.ofNat 0xFF, UInt8.ofNat 0xFF,
       UInt8.ofNat 0xFF, UInt8.ofNat 0xFF, UInt8.ofNat 0xFF,
       UInt8.ofNat 0xFF, UInt8.ofNat 0xFF, UInt8.ofNat 0xFF,
       UInt8.ofNat 0x01] = some (UInt64.ofNat (u64Bound - 1), []) ∧
    zigzagEncodeInt (Int.ofNat 0) = 0 ∧
    zigzagEncodeInt (Int.negSucc 0) = 1 ∧
    zigzagEncodeInt (Int.ofNat 1) = 2 ∧
    zigzagEncodeInt (Int.negSucc 1) = 3 ∧
    zigzagEncode32Bits (UInt32.ofNat i32HalfBound) =
      UInt32.ofNat (u32Bound - 1) ∧
    zigzagEncode64Bits (UInt64.ofNat i64HalfBound) =
      UInt64.ofNat (u64Bound - 1) :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
   rfl⟩

end Anneal.Codec.Varint

end
