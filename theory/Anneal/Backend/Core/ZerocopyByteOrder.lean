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
public import Init.Data.List.Basic
public import Init.Data.Option.Basic
public import Anneal.InitLemmas
public import Anneal.NatBitwise
public import Anneal.PTree
public import Anneal.Backend.Rules
public import Anneal.Backend.Core

public section

/-!
# Width-Parametric Byte-Swap Algebra & `zerocopy::byteorder` Proofs
# (`Anneal.Backend.Core.ZerocopyByteOrder`)

Zero-TCB Pass-1 (`0`-TCB) proof module establishing universal byte-swap
algebra for `Anneal.Backend.Core.bswapW`, extensible `OpenRuleSpec` rewrite
rules (`ruleId := 43..47`), and a `[hand-transcribed model]` of
`google/zerocopy`'s byte-order-aware numeric types (`zerocopy/src/byteorder.rs`
at `491825bcdbd10e1357c10658819c148da26a9cdd`):

1. **Exact Bit- and Byte-Level Semantics of `bswapW`:**
   - `bswapW_testBit`: for every byte count `k : Nat`, bit `p < 8 * k` of
     `bswapW (8 * k) v` equals bit `8 * (k - 1 - p / 8) + p % 8` of `v`, and
     all bits `≥ 8 * k` are clear.
   - `bswapW_byteAt`: for every `i < k`, the `i`-th little-endian byte of
     `bswapW (8 * k) v` is the `(k - 1 - i)`-th byte of `v`.
   - `bswapW_involutive`, `bswapW_zero`, `bswapW_mask`: universal involution
     and boundary identities across all byte-aligned widths `w = 8 * k`.
   - `bswapW_land`, `bswapW_lor`, `bswapW_lxor`, `bswapW_bitNot`: universal
     homomorphism laws showing `bswapW (8 * k)` commutes with bitwise `&`,
     `|`, `^`, and `!` at every byte-aligned width.
2. **Extensible `OpenRulePack` Rules (`ruleId := 43..47`, `.eqExact`):**
   - `specBswapDouble` (`43`): `bswap(bswap(x)) = x` when `w % 8 = 0` and
     `coreNodeWidth arena x = w`.
   - `specBswapBitNot` (`44`): `bswap(~x) = ~bswap(x)` when `w % 8 = 0`.
   - `specBswapLand` (`45`): `bswap(a & b) = bswap(a) & bswap(b)`.
   - `specBswapLor` (`46`): `bswap(a | b) = bswap(a) | bswap(b)`.
   - `specBswapLxor` (`47`): `bswap(a ^ b) = bswap(a) ^ bswap(b)`.
   All five are proved sound (`OpenRuleSound`) and oracle-preserving
   (`OraclePreservingSpec`) unconditionally across `.ok`, `.trap`, `.poison`,
   and `.immediateUB`.
3. **`[hand-transcribed model]` of `zerocopy::byteorder`
   (`zerocopy/src/byteorder.rs:266-280, 385-397, 474, 570-630, 1336-1425`):**
   - Proves universal `new`/`get`/`set` round-trips, `from_bytes`/`to_bytes`
     bijections, and unsigned `ZERO` / `MAX_VALUE` invariants across all
     arbitrary byte widths `8 * k` and both host/wire endianness pairs
     (extending Kani's `kani::any()`-symbolic fixed-width harnesses
     `test_endian_unsigned`/`signed`/`float`, `test_zero`, and `test_max_value`
     at `byteorder.rs:1034-1055, 1336-1416`).
   - Proves the homogeneous `$name<O> op $name<O>` `@without_byteorder_swap`
     bitwise optimization (`byteorder.rs:266-268, 385-397`) and swap-free `Not`
     impl (`byteorder.rs:272-280`) exact for all byte widths `8 * k` and both
     endianness pairs (mixed native/byteorder operand impls are not modeled).
4. **Canaries & Fail-Closed Negative Controls:**
   - Concrete 16/32/64/128-bit and IEEE-754 float bit-pattern witnesses
     (matching `test_float_bit_patterns` at `byteorder.rs:1419-1425`), plus
     arena-level `OpenRuleSpec` acceptance witnesses.
   - Negative controls showing `w % 8 ≠ 0` (`w = 12`) breaks `bswapW`
     involution and is rejected by `specBswapDouble`, and width-mismatched
     `x` (`coreNodeWidth ≠ w`) is rejected by `specBswapDouble`.
-/

namespace Anneal.Backend.Core.ZerocopyByteOrder

open Anneal.InitLemmas Anneal.NatBitwise Anneal.PTree Anneal.Backend
open Anneal.Backend.Core

/-! ## 1. Bit- and Byte-Level Semantics of `bswapBytesAux` & `bswapW` -/

private theorem zbo_ite_true {α : Sort u} {t e : α} :
    (if true = true then t else e) = t := rfl

private theorem zbo_ite_false {α : Sort u} {t e : α} :
    (if false = true then t else e) = e := rfl

/-- The `i`-th little-endian byte of `v` (`(v / 256^i) % 256`). -/
@[expose] def byteAt (v i : Nat) : Nat :=
  Nat.mod (Nat.div v (Nat.pow 256 i)) 256

private theorem zbo_nat_pow_256 (i : Nat) :
    Nat.pow 256 i = Nat.pow 2 (8 * i) := by
  induction i with
  | zero => rfl
  | succ i ih =>
    have h1 : Nat.pow 256 (i + 1) = Nat.pow 256 i * 256 := nat_pow_succ 256 i
    have h2 : 8 * (i + 1) = 8 * i + 8 := Nat.mul_succ 8 i
    rw [h1, ih, h2, nat_pow_add]

private theorem zbo_testBit_byteAt (v i j : Nat) :
    Nat.testBit (byteAt v i) j =
      (decide (j < 8) && Nat.testBit v (8 * i + j)) := by
  dsimp only [byteAt]
  have h256 : (256 : Nat) = Nat.pow 2 8 := rfl
  rw [zbo_nat_pow_256 i, h256, testBit_mod_two_pow]
  have hsr : Nat.div v (Nat.pow 2 (8 * i)) = Nat.shiftRight v (8 * i) :=
    (Nat.shiftRight_eq_div_pow v (8 * i)).symm
  rw [hsr, testBit_shiftRight, Nat.add_comm j (8 * i)]

private theorem zbo_testBit_mul256_add_mod256 (acc cur p : Nat) :
    Nat.testBit (acc * 256 + Nat.mod cur 256) p =
      if Nat.blt p 8 then Nat.testBit cur p else Nat.testBit acc (p - 8) := by
  have h256 : (256 : Nat) = Nat.pow 2 8 := rfl
  have hShift : acc * 256 = Nat.shiftLeft acc 8 :=
    (Nat.shiftLeft_eq acc 8).symm
  have hDisj : Nat.land (acc * 256) (Nat.mod cur 256) = 0 := by
    apply eq_of_testBit_eq
    intro i
    rw [testBit_land, zero_testBit, hShift, testBit_shiftLeft, h256,
        testBit_mod_two_pow]
    cases Nat.lt_or_ge i 8 with
    | inl hlt =>
      rw [decide_eq_false (Nat.not_le_of_gt hlt), Bool.false_and,
          Bool.false_and]
    | inr hge =>
      rw [decide_eq_false (Nat.not_lt_of_ge hge), Bool.false_and,
          Bool.and_false]
  have hSum :
      acc * 256 + Nat.mod cur 256 =
        Nat.lor (acc * 256) (Nat.mod cur 256) := by
    have h := lor_add_land (acc * 256) (Nat.mod cur 256)
    rw [hDisj, Nat.add_zero] at h
    exact h.symm
  rw [hSum, testBit_lor, hShift, testBit_shiftLeft, h256, testBit_mod_two_pow]
  cases Nat.lt_or_ge p 8 with
  | inl hlt =>
    rw [nat_blt_true hlt, ite_true_of rfl,
        decide_eq_false (Nat.not_le_of_gt hlt), decide_eq_true hlt,
        Bool.false_and, Bool.true_and, Bool.false_or]
  | inr hge =>
    rw [nat_blt_false hge, ite_false_of (fun hc => by cases hc),
        decide_eq_true hge, decide_eq_false (Nat.not_lt_of_ge hge),
        Bool.true_and, Bool.false_and, Bool.or_false]

private theorem zbo_testBit_div256 (cur i : Nat) :
    Nat.testBit (Nat.div cur 256) i = Nat.testBit cur (i + 8) := by
  have hsr : Nat.div cur 256 = Nat.shiftRight cur 8 :=
    (Nat.shiftRight_eq_div_pow cur 8).symm
  rw [hsr, testBit_shiftRight]

private theorem zbo_bswapBytesAux_zero (acc cur : Nat) :
    bswapBytesAux 0 acc cur = acc := rfl

private theorem zbo_bswapBytesAux_succ (n acc cur : Nat) :
    bswapBytesAux (n + 1) acc cur =
      bswapBytesAux n (acc * 256 + Nat.mod cur 256) (Nat.div cur 256) := rfl

private theorem zbo_div_lt_of_lt_mul {p n : Nat} (h : p < 8 * n) :
    Nat.div p 8 < n := by
  cases Nat.lt_or_ge (Nat.div p 8) n with
  | inl hlt => exact hlt
  | inr hge =>
    have h1 : 8 * n ≤ 8 * Nat.div p 8 := Nat.mul_le_mul_left 8 hge
    have h2 : 8 * Nat.div p 8 ≤ p := by
      have hLe := Nat.le_add_right (8 * Nat.div p 8) (Nat.mod p 8)
      rw [nat_div_add_mod] at hLe
      exact hLe
    exact False.elim (Nat.not_lt_of_ge (Nat.le_trans h1 h2) h)

private theorem zbo_lt_of_add_lt_add_left {a b c : Nat}
    (h : a + b < a + c) : b < c := by
  cases Nat.lt_or_ge b c with
  | inl hlt => exact hlt
  | inr hge =>
    exact False.elim (Nat.not_lt_of_ge (Nat.add_le_add_left hge a) h)

private theorem zbo_sub_lt_of_lt_add {a b c : Nat}
    (hle : b ≤ a) (hlt : a < b + c) : a - b < c := by
  have h1 : b + (a - b) < b + c := by
    rw [Nat.add_sub_of_le hle]
    exact hlt
  exact zbo_lt_of_add_lt_add_left h1

private theorem zbo_le_sub_of_add_le {a b c : Nat} (h : b + c ≤ a) :
    c ≤ a - b := by
  have hle : b ≤ a := Nat.le_trans (Nat.le_add_right b c) h
  have h1 : b + c ≤ b + (a - b) := by
    rw [Nat.add_sub_of_le hle]
    exact h
  exact Nat.le_of_add_le_add_left h1

private theorem zbo_add_eight_sub_idx {n d : Nat} (hd : d < n) :
    8 * (n - 1 - d) + 8 = 8 * (n - d) := by
  have hPos : 0 < n - d := Nat.zero_lt_sub_of_lt hd
  have hEq : n - 1 - d + 1 = n - d := by
    rw [Nat.sub_sub n 1 d, Nat.add_comm 1 d, ← Nat.sub_sub n d 1]
    exact Nat.sub_add_cancel hPos
  have hMul : 8 * (n - 1 - d + 1) = 8 * (n - 1 - d) + 8 := Nat.mul_succ 8 _
  rw [← hMul, hEq]

/-- Exact bit-level invariant of `bswapBytesAux`: the low `8 * n` bits hold the
reversed low `n` bytes of `cur`, while bits `≥ 8 * n` hold `acc` shifted left
by `8 * n` bits. -/
theorem bswapBytesAux_testBit (n : Nat) :
    ∀ acc cur p : Nat,
      Nat.testBit (bswapBytesAux n acc cur) p =
        if Nat.blt p (8 * n) then
          Nat.testBit cur (8 * (n - 1 - Nat.div p 8) + Nat.mod p 8)
        else
          Nat.testBit acc (p - 8 * n) := by
  induction n with
  | zero =>
    intro acc cur p
    rw [zbo_bswapBytesAux_zero, Nat.mul_zero,
        nat_blt_false (Nat.zero_le p), ite_false_of (fun hc => by cases hc),
        Nat.sub_zero]
  | succ n ih =>
    intro acc cur p
    rw [zbo_bswapBytesAux_succ, ih]
    have hMulSucc : 8 * (n + 1) = 8 * n + 8 := Nat.mul_succ 8 n
    cases Nat.lt_or_ge p (8 * n) with
    | inl hlt =>
      have hLtSucc : p < 8 * (n + 1) := by
        rw [hMulSucc]
        exact Nat.lt_trans hlt (Nat.lt_add_of_pos_right (by decide : 0 < 8))
      rw [nat_blt_true hlt, nat_blt_true hLtSucc, ite_true_of rfl,
          ite_true_of rfl, zbo_testBit_div256]
      have hd : Nat.div p 8 < n := zbo_div_lt_of_lt_mul hlt
      have hIdx :
          8 * (n - 1 - Nat.div p 8) + Nat.mod p 8 + 8 =
            8 * (n + 1 - 1 - Nat.div p 8) + Nat.mod p 8 := by
        rw [Nat.add_sub_cancel n 1, Nat.add_right_comm,
            zbo_add_eight_sub_idx hd]
      rw [hIdx]
    | inr hge =>
      rw [nat_blt_false hge, ite_false_of (fun hc => by cases hc),
          zbo_testBit_mul256_add_mod256]
      cases Nat.lt_or_ge p (8 * (n + 1)) with
      | inl hLtSucc =>
        have hLtAdd : p < 8 * n + 8 := by rw [← hMulSucc]; exact hLtSucc
        have hRlt : p - 8 * n < 8 := zbo_sub_lt_of_lt_add hge hLtAdd
        have hPeq : p = (p - 8 * n) + 8 * n := by
          rw [Nat.add_comm]
          exact (Nat.add_sub_of_le hge).symm
        have hDiv : Nat.div p 8 = n := by
          have h1 := congrArg (fun z => Nat.div z 8) hPeq
          rw [nat_add_mul_div_left (p - 8 * n) n (by decide : 0 < 8),
              nat_div_eq_of_lt hRlt, Nat.zero_add] at h1
          exact h1
        have hMod : Nat.mod p 8 = p - 8 * n := by
          have h1 := congrArg (fun z => Nat.mod z 8) hPeq
          rw [nat_add_mul_mod_self_left (p - 8 * n) 8 n,
              nat_mod_eq_of_lt hRlt] at h1
          exact h1
        rw [nat_blt_true hRlt, nat_blt_true hLtSucc, ite_true_of rfl,
            ite_true_of rfl, Nat.add_sub_cancel n 1, hDiv, Nat.sub_self,
            Nat.mul_zero, Nat.zero_add, hMod]
      | inr hGeSucc =>
        have hGeAdd : 8 * n + 8 ≤ p := by rw [← hMulSucc]; exact hGeSucc
        have hRge : 8 ≤ p - 8 * n := zbo_le_sub_of_add_le hGeAdd
        rw [nat_blt_false hRge, nat_blt_false hGeSucc,
            ite_false_of (fun hc => by cases hc),
            ite_false_of (fun hc => by cases hc), Nat.sub_sub, ← hMulSucc]

private theorem zbo_rev_bit_lt {k p : Nat} (hp : p < 8 * k) :
    8 * (k - 1 - Nat.div p 8) + Nat.mod p 8 < 8 * k := by
  have hd : Nat.div p 8 < k := zbo_div_lt_of_lt_mul hp
  have hkPos : 0 < k := Nat.lt_of_le_of_lt (Nat.zero_le _) hd
  have hLe : k - 1 - Nat.div p 8 ≤ k - 1 := Nat.sub_le (k - 1) (Nat.div p 8)
  have hMulLe : 8 * (k - 1 - Nat.div p 8) ≤ 8 * (k - 1) :=
    Nat.mul_le_mul_left 8 hLe
  have hModLt : Nat.mod p 8 < 8 := nat_mod_lt p (by decide : 0 < 8)
  have h1 :
      8 * (k - 1 - Nat.div p 8) + Nat.mod p 8 < 8 * (k - 1) + 8 :=
    Nat.lt_of_le_of_lt (Nat.add_le_add_right hMulLe (Nat.mod p 8))
      (Nat.add_lt_add_left hModLt (8 * (k - 1)))
  have h2 : 8 * (k - 1) + 8 = 8 * k := by
    have hEq : (k - 1) + 1 = k := Nat.sub_add_cancel hkPos
    have hMul : 8 * ((k - 1) + 1) = 8 * (k - 1) + 8 := Nat.mul_succ 8 (k - 1)
    rw [← hMul, hEq]
  rw [h2] at h1
  exact h1

/-- Exact bit-level specification of `bswapW (8 * k) v` across all byte widths
`k : Nat` and bit indices `p : Nat`. -/
theorem bswapW_testBit (k v p : Nat) :
    Nat.testBit (bswapW (8 * k) v) p =
      if Nat.blt p (8 * k) then
        Nat.testBit v (8 * (k - 1 - Nat.div p 8) + Nat.mod p 8)
      else
        false := by
  dsimp only [bswapW, wordW, pow2W]
  have hDiv : Nat.div (8 * k) 8 = k := by
    have h := nat_add_mul_div_left 0 k (by decide : 0 < 8)
    rw [Nat.zero_add, nat_zero_div, Nat.zero_add] at h
    exact h
  rw [hDiv, testBit_mod_two_pow, bswapBytesAux_testBit]
  cases Nat.lt_or_ge p (8 * k) with
  | inl hlt =>
    have hRevLt := zbo_rev_bit_lt hlt
    rw [decide_eq_true hlt, Bool.true_and, nat_blt_true hlt,
        zbo_ite_true, zbo_ite_true,
        testBit_mod_two_pow, decide_eq_true hRevLt, Bool.true_and]
  | inr hge =>
    rw [decide_eq_false (Nat.not_lt_of_ge hge), Bool.false_and,
        nat_blt_false hge, zbo_ite_false]

/-- Byte-level reversal theorem: for `i < k`, byte `i` of `bswapW (8 * k) v`
is byte `k - 1 - i` of `v`. -/
theorem bswapW_byteAt (k v i : Nat) (hi : i < k) :
    byteAt (bswapW (8 * k) v) i = byteAt v (k - 1 - i) := by
  apply eq_of_testBit_eq
  intro j
  rw [zbo_testBit_byteAt, zbo_testBit_byteAt]
  cases Nat.lt_or_ge j 8 with
  | inr hge =>
    rw [decide_eq_false (Nat.not_lt_of_ge hge), Bool.false_and,
        Bool.false_and]
  | inl hlt =>
    rw [decide_eq_true hlt, Bool.true_and, Bool.true_and]
    have hP : 8 * i + j < 8 * k := by
      have hk : i + 1 ≤ k := hi
      have h1 : 8 * i + j < 8 * i + 8 := Nat.add_lt_add_left hlt (8 * i)
      have h2 : 8 * i + 8 = 8 * (i + 1) := (Nat.mul_succ 8 i).symm
      rw [h2] at h1
      exact Nat.lt_of_lt_of_le h1 (Nat.mul_le_mul_left 8 hk)
    rw [bswapW_testBit, nat_blt_true hP, ite_true_of rfl]
    have hComm : 8 * i + j = j + 8 * i := Nat.add_comm (8 * i) j
    have hDiv : Nat.div (8 * i + j) 8 = i := by
      rw [hComm, nat_add_mul_div_left j i (by decide : 0 < 8),
          nat_div_eq_of_lt hlt, Nat.zero_add]
    have hMod : Nat.mod (8 * i + j) 8 = j := by
      rw [hComm, nat_add_mul_mod_self_left j 8 i, nat_mod_eq_of_lt hlt]
    rw [hDiv, hMod]

private theorem zbo_sub_sub_self_le {a b : Nat} (h : b ≤ a) :
    a - (a - b) = b := by
  have h1 : (a - b) + b = a := Nat.sub_add_cancel h
  have h2 : (a - b) + (a - (a - b)) = (a - b) + b := by
    rw [Nat.add_sub_of_le (Nat.sub_le a b), h1]
  exact Nat.add_left_cancel h2

/-- Universal byte-swap involution at every byte-multiple width `w = 8 * k`. -/
theorem bswapW_involutive (k v : Nat) :
    bswapW (8 * k) (bswapW (8 * k) v) = wordW (8 * k) v := by
  apply eq_of_testBit_eq
  intro p
  rw [bswapW_testBit]
  dsimp only [wordW, pow2W]
  rw [testBit_mod_two_pow]
  cases Nat.lt_or_ge p (8 * k) with
  | inr hge =>
    rw [nat_blt_false hge, ite_false_of (fun hc => by cases hc),
        decide_eq_false (Nat.not_lt_of_ge hge), Bool.false_and]
  | inl hlt =>
    rw [nat_blt_true hlt, ite_true_of rfl, decide_eq_true hlt, Bool.true_and]
    have hRevLt := zbo_rev_bit_lt hlt
    rw [bswapW_testBit, nat_blt_true hRevLt, ite_true_of rfl]
    have hModLt : Nat.mod p 8 < 8 := nat_mod_lt p (by decide : 0 < 8)
    let q := k - 1 - Nat.div p 8
    have hComm : 8 * q + Nat.mod p 8 = Nat.mod p 8 + 8 * q :=
      Nat.add_comm (8 * q) (Nat.mod p 8)
    have hDivQ : Nat.div (8 * q + Nat.mod p 8) 8 = q := by
      rw [hComm, nat_add_mul_div_left (Nat.mod p 8) q (by decide : 0 < 8),
          nat_div_eq_of_lt hModLt, Nat.zero_add]
    have hModQ : Nat.mod (8 * q + Nat.mod p 8) 8 = Nat.mod p 8 := by
      rw [hComm, nat_add_mul_mod_self_left (Nat.mod p 8) 8 q,
          nat_mod_eq_of_lt hModLt]
    have hDle : Nat.div p 8 ≤ k - 1 := by
      have hd := zbo_div_lt_of_lt_mul hlt
      exact Nat.le_sub_of_add_le (Nat.succ_le_of_lt hd)
    have hInvQ : k - 1 - q = Nat.div p 8 := zbo_sub_sub_self_le hDle
    have hRec : 8 * (k - 1 - q) + Nat.mod p 8 = p := by
      rw [hInvQ]
      exact nat_div_add_mod p 8
    dsimp only [q] at hDivQ hModQ hRec
    rw [hDivQ, hModQ, hRec]

/-- Byte-swapping zero produces zero at every byte-multiple width. -/
theorem bswapW_zero (k : Nat) : bswapW (8 * k) 0 = 0 := by
  apply eq_of_testBit_eq
  intro p
  rw [bswapW_testBit]
  cases Nat.blt p (8 * k) with
  | false => rw [zbo_ite_false, zero_testBit]
  | true => rw [zbo_ite_true, zero_testBit, zero_testBit]

/-- Byte-swapping the all-ones mask `2^(8*k) - 1` fixes it. -/
theorem bswapW_mask (k : Nat) :
    bswapW (8 * k) (maskW (8 * k)) = maskW (8 * k) := by
  apply eq_of_testBit_eq
  intro p
  rw [bswapW_testBit]
  have hm : (maskW (8 * k)).testBit p = decide (p < 8 * k) :=
    testBit_two_pow_sub_one (8 * k) p
  rw [hm]
  cases Nat.lt_or_ge p (8 * k) with
  | inr hge =>
    rw [nat_blt_false hge, ite_false_of (fun hc => by cases hc),
        decide_eq_false (Nat.not_lt_of_ge hge)]
  | inl hlt =>
    have hmRev :
        (maskW (8 * k)).testBit (8 * (k - 1 - Nat.div p 8) + Nat.mod p 8) =
          decide (8 * (k - 1 - Nat.div p 8) + Nat.mod p 8 < 8 * k) :=
      testBit_two_pow_sub_one (8 * k) _
    rw [nat_blt_true hlt, ite_true_of rfl, hmRev,
        decide_eq_true (zbo_rev_bit_lt hlt), decide_eq_true hlt]

private theorem zbo_maskW_sub_eq_xor (w a : Nat) :
    maskW w - wordW w a = Nat.xor (maskW w) (wordW w a) := by
  let u := wordW w a
  let m := maskW w
  let x := Nat.xor m u
  have huLt : u < Nat.pow 2 w := nat_mod_lt a (nat_two_pow_pos w)
  have hmBits : ∀ i, m.testBit i = decide (i < w) := by
    intro i
    dsimp only [m, maskW, pow2W]
    exact testBit_two_pow_sub_one w i
  have hDisj : Nat.land u x = 0 := by
    apply eq_of_testBit_eq
    intro i
    rw [testBit_land, zero_testBit]
    dsimp only [x]
    rw [testBit_xor, hmBits]
    cases Nat.lt_or_ge i w with
    | inl hlt =>
      rw [decide_eq_true hlt]
      cases u.testBit i <;> rfl
    | inr hge =>
      have hu0 : u.testBit i = false :=
        testBit_eq_false_of_lt
          (Nat.lt_of_lt_of_le huLt
            (Nat.pow_le_pow_right (by decide : 0 < 2) hge))
      rw [hu0, Bool.false_and]
  have hLor : Nat.lor u x = m := by
    apply eq_of_testBit_eq
    intro i
    rw [testBit_lor]
    dsimp only [x]
    rw [testBit_xor, hmBits]
    cases Nat.lt_or_ge i w with
    | inl hlt =>
      rw [decide_eq_true hlt]
      cases u.testBit i <;> rfl
    | inr hge =>
      have hu0 : u.testBit i = false :=
        testBit_eq_false_of_lt
          (Nat.lt_of_lt_of_le huLt
            (Nat.pow_le_pow_right (by decide : 0 < 2) hge))
      rw [decide_eq_false (Nat.not_lt_of_ge hge), hu0]
      rfl
  have hAdd : u + x = m := by
    have h := lor_add_land u x
    rw [hLor, hDisj, Nat.add_zero] at h
    exact h.symm
  dsimp only [u, m, x] at hAdd
  have hSub :
      (wordW w a + (maskW w).xor (wordW w a)) - wordW w a =
        (maskW w).xor (wordW w a) := by
    rw [Nat.add_comm]
    exact Nat.add_sub_cancel _ _
  rw [hAdd] at hSub
  exact hSub

private theorem zbo_testBit_maskW_sub (w a p : Nat) :
    Nat.testBit (maskW w - wordW w a) p =
      (decide (p < w) && !(wordW w a).testBit p) := by
  rw [zbo_maskW_sub_eq_xor, testBit_xor]
  have hm : (maskW w).testBit p = decide (p < w) :=
    testBit_two_pow_sub_one w p
  rw [hm]
  cases Nat.lt_or_ge p w with
  | inl hlt =>
    rw [decide_eq_true hlt, Bool.true_and]
    cases (wordW w a).testBit p <;> rfl
  | inr hge =>
    have hu0 : (wordW w a).testBit p = false :=
      testBit_eq_false_of_lt
        (Nat.lt_of_lt_of_le (nat_mod_lt a (nat_two_pow_pos w))
          (Nat.pow_le_pow_right (by decide : 0 < 2) hge))
    rw [decide_eq_false (Nat.not_lt_of_ge hge), Bool.false_and, hu0]
    rfl

private theorem zbo_bswapW_wordW (w v : Nat) :
    bswapW w (wordW w v) = bswapW w v := by
  dsimp only [bswapW]
  rw [wordW_idem]

/-- `bswapW (8 * k)` commutes with bitwise AND. -/
theorem bswapW_land (k a b : Nat) :
    bswapW (8 * k) (Nat.land (wordW (8 * k) a) (wordW (8 * k) b)) =
      Nat.land (bswapW (8 * k) a) (bswapW (8 * k) b) := by
  apply eq_of_testBit_eq
  intro p
  rw [bswapW_testBit, testBit_land, testBit_land, bswapW_testBit,
      bswapW_testBit]
  cases Nat.lt_or_ge p (8 * k) with
  | inr hge =>
    rw [nat_blt_false hge, zbo_ite_false, zbo_ite_false,
        zbo_ite_false, Bool.false_and]
  | inl hlt =>
    have hRevLt := zbo_rev_bit_lt hlt
    rw [nat_blt_true hlt, zbo_ite_true, zbo_ite_true,
        zbo_ite_true]
    dsimp only [wordW, pow2W]
    rw [testBit_mod_two_pow, testBit_mod_two_pow, decide_eq_true hRevLt,
        Bool.true_and, Bool.true_and]

/-- `bswapW (8 * k)` commutes with bitwise OR. -/
theorem bswapW_lor (k a b : Nat) :
    bswapW (8 * k) (Nat.lor (wordW (8 * k) a) (wordW (8 * k) b)) =
      Nat.lor (bswapW (8 * k) a) (bswapW (8 * k) b) := by
  apply eq_of_testBit_eq
  intro p
  rw [bswapW_testBit, testBit_lor, testBit_lor, bswapW_testBit,
      bswapW_testBit]
  cases Nat.lt_or_ge p (8 * k) with
  | inr hge =>
    rw [nat_blt_false hge, zbo_ite_false, zbo_ite_false,
        zbo_ite_false, Bool.false_or]
  | inl hlt =>
    have hRevLt := zbo_rev_bit_lt hlt
    rw [nat_blt_true hlt, zbo_ite_true, zbo_ite_true,
        zbo_ite_true]
    dsimp only [wordW, pow2W]
    rw [testBit_mod_two_pow, testBit_mod_two_pow, decide_eq_true hRevLt,
        Bool.true_and, Bool.true_and]

/-- `bswapW (8 * k)` commutes with bitwise XOR. -/
theorem bswapW_lxor (k a b : Nat) :
    bswapW (8 * k) (Nat.xor (wordW (8 * k) a) (wordW (8 * k) b)) =
      Nat.xor (bswapW (8 * k) a) (bswapW (8 * k) b) := by
  apply eq_of_testBit_eq
  intro p
  rw [bswapW_testBit, testBit_xor, testBit_xor, bswapW_testBit,
      bswapW_testBit]
  cases Nat.lt_or_ge p (8 * k) with
  | inr hge =>
    rw [nat_blt_false hge, zbo_ite_false, zbo_ite_false,
        zbo_ite_false]
    rfl
  | inl hlt =>
    have hRevLt := zbo_rev_bit_lt hlt
    rw [nat_blt_true hlt, zbo_ite_true, zbo_ite_true,
        zbo_ite_true]
    dsimp only [wordW, pow2W]
    rw [testBit_mod_two_pow, testBit_mod_two_pow, decide_eq_true hRevLt,
        Bool.true_and, Bool.true_and]

/-- `bswapW (8 * k)` commutes with `w`-bit bitwise NOT (`maskW w - x`). -/
theorem bswapW_bitNot (k a : Nat) :
    bswapW (8 * k) (maskW (8 * k) - wordW (8 * k) a) =
      maskW (8 * k) - bswapW (8 * k) a := by
  have hBswapWord : wordW (8 * k) (bswapW (8 * k) a) = bswapW (8 * k) a := by
    dsimp only [bswapW]
    exact wordW_idem (8 * k) _
  rw [← hBswapWord]
  apply eq_of_testBit_eq
  intro p
  rw [bswapW_testBit, zbo_testBit_maskW_sub, zbo_testBit_maskW_sub,
      hBswapWord, bswapW_testBit]
  cases Nat.lt_or_ge p (8 * k) with
  | inr hge =>
    rw [nat_blt_false hge, zbo_ite_false, zbo_ite_false,
        decide_eq_false (Nat.not_lt_of_ge hge), Bool.false_and]
  | inl hlt =>
    have hRevLt := zbo_rev_bit_lt hlt
    rw [nat_blt_true hlt, zbo_ite_true, zbo_ite_true,
        decide_eq_true hlt, Bool.true_and,
        decide_eq_true hRevLt, Bool.true_and]
    dsimp only [wordW, pow2W]
    rw [testBit_mod_two_pow, decide_eq_true hRevLt, Bool.true_and]

private theorem zbo_eq_eight_mul_of_mod_zero {w : Nat} (h : Nat.mod w 8 = 0) :
    w = 8 * Nat.div w 8 := by
  have hdm := nat_div_add_mod w 8
  rw [h, Nat.add_zero] at hdm
  exact hdm.symm

/-! ## 2. Extensible `OpenRulePack` Byte-Swap Rules (`ruleId := 43..47`) -/

private theorem zbo_resolveFreezeOp_eq_of_nonFreeze (envFrz : Nat → Nat)
    (op : CoreOp) (hNf : OpTag.beq op.tag (.ctrl .freeze) = false) :
    resolveFreezeOp envFrz op = op := by
  cases op with
  | mk tag width srcW imm0 imm1 =>
    cases tag with
    | arith _ => rfl
    | bit _ => rfl
    | cmp _ => rfl
    | cast _ => rfl
    | ctrl c =>
      cases c with
      | var => rfl
      | lit => rfl
      | select => rfl
      | guardTrap => rfl
      | trapAlways => rfl
      | ext => rfl
      | freeze => nomatch hNf

private theorem zbo_resolveFreezeOp_width (envFrz : Nat → Nat) (op : CoreOp) :
    (resolveFreezeOp envFrz op).width = op.width := by
  cases op with
  | mk tag width srcW imm0 imm1 =>
    cases tag with
    | arith _ => rfl
    | bit _ => rfl
    | cmp _ => rfl
    | cast _ => rfl
    | ctrl c => cases c <;> rfl

private theorem zbo_coreNodeWidth_resolve (envFrz : Nat → Nat)
    (arena : IdxTrie CoreNode) (nid : Nat) :
    coreNodeWidth (resolveFreezeArena envFrz arena) nid =
      coreNodeWidth arena nid := by
  dsimp only [coreNodeWidth, resolveFreezeArena]
  rw [idxTrieGet_map17]
  cases idxTrieGet arena nid with
  | none => rfl
  | some d => exact zbo_resolveFreezeOp_width envFrz d.op

private theorem zbo_getCoreUnOp_resolve (envFrz : Nat → Nat)
    (arena : IdxTrie CoreNode) (nid : Nat) :
    getCoreUnOp (resolveFreezeArena envFrz arena) nid =
      match getCoreUnOp arena nid with
      | none => none
      | some (op, a0) => some (resolveFreezeOp envFrz op, a0) := by
  dsimp only [getCoreUnOp, resolveFreezeArena]
  rw [idxTrieGet_map17]
  cases idxTrieGet arena nid with
  | none => rfl
  | some d =>
    dsimp only [resolveFreezeNode]
    cases d.args with
    | nil => rfl
    | cons x0 r1 =>
      cases r1 with
      | cons _ _ => rfl
      | nil =>
        dsimp only
        cases Nat.blt x0 nid <;> rfl

private theorem zbo_getCoreBinOp_resolve (envFrz : Nat → Nat)
    (arena : IdxTrie CoreNode) (nid : Nat) :
    getCoreBinOp (resolveFreezeArena envFrz arena) nid =
      match getCoreBinOp arena nid with
      | none => none
      | some (op, a0, a1) => some (resolveFreezeOp envFrz op, a0, a1) := by
  dsimp only [getCoreBinOp, resolveFreezeArena]
  rw [idxTrieGet_map17]
  cases idxTrieGet arena nid with
  | none => rfl
  | some d =>
    dsimp only [resolveFreezeNode]
    cases d.args with
    | nil => rfl
    | cons x0 r1 =>
      cases r1 with
      | nil => rfl
      | cons x1 r2 =>
        cases r2 with
        | cons _ _ => rfl
        | nil =>
          dsimp only
          cases Nat.blt x0 nid && Nat.blt x1 nid <;> rfl

private theorem zbo_checkCoreUn1_resolve_nonFreeze (envFrz : Nat → Nat)
    (arena : IdxTrie CoreNode) (nid : Nat) (op : CoreOp) (a0 : Nat)
    (hNf : OpTag.beq op.tag (.ctrl .freeze) = false)
    (h : checkCoreUn1 arena nid op a0 = true) :
    checkCoreUn1 (resolveFreezeArena envFrz arena) nid op a0 = true := by
  dsimp only [checkCoreUn1] at h
  dsimp only [checkCoreUn1]
  rw [zbo_getCoreUnOp_resolve]
  cases hU : getCoreUnOp arena nid with
  | none => rw [hU] at h; nomatch h
  | some u =>
    cases u with
    | mk op2 x0 =>
      rw [hU] at h
      dsimp only at h
      dsimp only
      have hX0 := nat_eq_of_beq (bool_and_right h)
      have hOp := coreOp_eq_of_beq (bool_and_left h)
      rw [hOp, hX0, zbo_resolveFreezeOp_eq_of_nonFreeze envFrz op hNf,
          coreOp_beq_refl, nat_beq_refl]
      rfl

private theorem zbo_checkCoreBin1_resolve_nonFreeze (envFrz : Nat → Nat)
    (arena : IdxTrie CoreNode) (nid : Nat) (op : CoreOp) (a0 a1 : Nat)
    (hNf : OpTag.beq op.tag (.ctrl .freeze) = false)
    (h : checkCoreBin1 arena nid op a0 a1 = true) :
    checkCoreBin1 (resolveFreezeArena envFrz arena) nid op a0 a1 = true := by
  dsimp only [checkCoreBin1] at h
  dsimp only [checkCoreBin1]
  rw [zbo_getCoreBinOp_resolve]
  cases hB : getCoreBinOp arena nid with
  | none => rw [hB] at h; nomatch h
  | some u =>
    cases u with
    | mk op2 aa =>
      cases aa with
      | mk x0 x1 =>
        rw [hB] at h
        dsimp only at h
        dsimp only
        have hX1 := nat_eq_of_beq (bool_and_right h)
        have c1 := bool_and_left h
        have hX0 := nat_eq_of_beq (bool_and_right c1)
        have hOp := coreOp_eq_of_beq (bool_and_left c1)
        rw [hOp, hX0, hX1, zbo_resolveFreezeOp_eq_of_nonFreeze envFrz op hNf,
            coreOp_beq_refl, nat_beq_refl, nat_beq_refl]
        rfl

private theorem zbo_bool_and_intro {a b : Bool}
    (ha : a = true) (hb : b = true) : (a && b) = true := by
  rw [ha, hb]
  rfl

/-- Width-parametric byte-swap involution (`ruleId := 43`, `.eqExact`):
`bswap_w(bswap_w(x)) = x` whenever `w % 8 = 0` and `coreNodeWidth arena x = w`.
Witness fields: `w`, `n0 = x`, `n1 = bswap(x)`. -/
@[expose] def specBswapDouble : OpenRuleSpec CoreRuleWitness where
  ruleId := 43
  polarity := .eqExact
  check := fun arena _ _ lhs rhs cw =>
    Nat.beq (Nat.mod cw.w 8) 0 &&
    Nat.beq (coreNodeWidth arena cw.n0) cw.w &&
    checkCoreUn1 arena cw.n1 (CoreOp.bswap cw.w) cw.n0 &&
    checkCoreUn1 arena lhs (CoreOp.bswap cw.w) cw.n1 &&
    Nat.beq rhs cw.n0

theorem specBswapDouble_sound :
    OpenRuleSound CoreRuleWitness specBswapDouble := by
  intro env arena _ _ lhs rhs cw _ _ hChk
  have hRhs := nat_eq_of_beq (bool_and_right hChk)
  have c3 := bool_and_left hChk
  have hLhs := checkCoreUn1_eval env arena (bool_and_right c3)
  have c2 := bool_and_left c3
  have hMid := checkCoreUn1_eval env arena (bool_and_right c2)
  have c1 := bool_and_left c2
  have hWidth := nat_eq_of_beq (bool_and_right c1)
  have hMod0 := nat_eq_of_beq (bool_and_left c1)
  have hWeq : cw.w = 8 * Nat.div cw.w 8 := zbo_eq_eight_mul_of_mod_zero hMod0
  have hWt := evalCoreNode_wellTyped_of_width env arena hWidth
  dsimp only [specBswapDouble, ValOutcome.evalRel]
  rw [hRhs, hLhs, hMid]
  cases hX : evalCoreNode env arena cw.n0 with
  | trap tc => rfl
  | poison => rfl
  | immediateUB => rfl
  | ok v =>
    rw [hX] at hWt
    dsimp only [WellTypedAt] at hWt
    dsimp only [evalCoreOp, CoreOp.bswap, evalBitOpW, withArg1, evalUnaryW]
    rw [zbo_bswapW_wordW, hWeq, bswapW_involutive]
    have hVlt : v < pow2W (8 * Nat.div cw.w 8) := by
      rw [← hWeq]; exact hWt
    have hWordSelf : wordW (8 * Nat.div cw.w 8) v = v :=
      nat_mod_eq_of_lt hVlt
    rw [wordW_idem]
    exact congrArg ValOutcome.ok hWordSelf

theorem specBswapDouble_oraclePreserving :
    OraclePreservingSpec specBswapDouble := by
  intro envFrz arena _ _ lhs rhs cw hChk
  have hRhs := bool_and_right hChk
  have c3 := bool_and_left hChk
  have hLhs := bool_and_right c3
  have c2 := bool_and_left c3
  have hMid := bool_and_right c2
  have c1 := bool_and_left c2
  have hWidth := bool_and_right c1
  have hMod0 := bool_and_left c1
  dsimp only [specBswapDouble]
  rw [zbo_coreNodeWidth_resolve]
  exact zbo_bool_and_intro
    (zbo_bool_and_intro
      (zbo_bool_and_intro
        (zbo_bool_and_intro hMod0 hWidth)
        (zbo_checkCoreUn1_resolve_nonFreeze envFrz arena cw.n1
          (CoreOp.bswap cw.w) cw.n0 rfl hMid))
      (zbo_checkCoreUn1_resolve_nonFreeze envFrz arena lhs
        (CoreOp.bswap cw.w) cw.n1 rfl hLhs))
    hRhs

/-- Width-parametric byte-swap bitwise-NOT commutation (`ruleId := 44`,
`.eqExact`): `bswap_w(~x) = ~bswap_w(x)` whenever `w % 8 = 0`.
Witness fields: `w`, `n0 = x`, `n1 = ~x`, `n2 = bswap(x)`. -/
@[expose] def specBswapBitNot : OpenRuleSpec CoreRuleWitness where
  ruleId := 44
  polarity := .eqExact
  check := fun arena _ _ lhs rhs cw =>
    Nat.beq (Nat.mod cw.w 8) 0 &&
    checkCoreUn1 arena cw.n1 (CoreOp.bitNot cw.w) cw.n0 &&
    checkCoreUn1 arena lhs (CoreOp.bswap cw.w) cw.n1 &&
    checkCoreUn1 arena cw.n2 (CoreOp.bswap cw.w) cw.n0 &&
    checkCoreUn1 arena rhs (CoreOp.bitNot cw.w) cw.n2

theorem specBswapBitNot_sound :
    OpenRuleSound CoreRuleWitness specBswapBitNot := by
  intro env arena _ _ lhs rhs cw _ _ hChk
  have hRhs := checkCoreUn1_eval env arena (bool_and_right hChk)
  have c3 := bool_and_left hChk
  have hN2 := checkCoreUn1_eval env arena (bool_and_right c3)
  have c2 := bool_and_left c3
  have hLhs := checkCoreUn1_eval env arena (bool_and_right c2)
  have c1 := bool_and_left c2
  have hN1 := checkCoreUn1_eval env arena (bool_and_right c1)
  have hMod0 := nat_eq_of_beq (bool_and_left c1)
  have hWeq : cw.w = 8 * Nat.div cw.w 8 := zbo_eq_eight_mul_of_mod_zero hMod0
  dsimp only [specBswapBitNot, ValOutcome.evalRel]
  rw [hLhs, hN1, hRhs, hN2]
  cases evalCoreNode env arena cw.n0 with
  | trap tc => rfl
  | poison => rfl
  | immediateUB => rfl
  | ok v =>
    dsimp only [evalCoreOp, CoreOp.bswap, CoreOp.bitNot, evalBitOpW, withArg1,
      evalUnaryW]
    have hSubW : wordW cw.w (maskW cw.w - wordW cw.w v) =
        maskW cw.w - wordW cw.w v :=
      nat_mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.sub_le _ _) (maskW_lt cw.w))
    have hBsW : wordW cw.w (bswapW cw.w (wordW cw.w v)) =
        bswapW cw.w (wordW cw.w v) := by
      dsimp only [bswapW]; exact wordW_idem cw.w _
    rw [hSubW, hBsW, zbo_bswapW_wordW, hWeq, bswapW_bitNot]

theorem specBswapBitNot_oraclePreserving :
    OraclePreservingSpec specBswapBitNot := by
  intro envFrz arena _ _ lhs rhs cw hChk
  have hRhs := bool_and_right hChk
  have c3 := bool_and_left hChk
  have hN2 := bool_and_right c3
  have c2 := bool_and_left c3
  have hLhs := bool_and_right c2
  have c1 := bool_and_left c2
  have hN1 := bool_and_right c1
  have hMod0 := bool_and_left c1
  dsimp only [specBswapBitNot]
  exact zbo_bool_and_intro
    (zbo_bool_and_intro
      (zbo_bool_and_intro
        (zbo_bool_and_intro hMod0
          (zbo_checkCoreUn1_resolve_nonFreeze envFrz arena cw.n1
            (CoreOp.bitNot cw.w) cw.n0 rfl hN1))
        (zbo_checkCoreUn1_resolve_nonFreeze envFrz arena lhs
          (CoreOp.bswap cw.w) cw.n1 rfl hLhs))
      (zbo_checkCoreUn1_resolve_nonFreeze envFrz arena cw.n2
        (CoreOp.bswap cw.w) cw.n0 rfl hN2))
    (zbo_checkCoreUn1_resolve_nonFreeze envFrz arena rhs
      (CoreOp.bitNot cw.w) cw.n2 rfl hRhs)

/-- Shared rule template for binary bitwise commutation
`bswap(op(a, b)) = op(bswap(a), bswap(b))`. Witness: `n0 = a`, `n1 = b`,
`n2 = op(a, b)`, `n3 = bswap(a)`, `n4 = bswap(b)`. -/
@[expose] def mkBswapBinBitSpec (rid : Nat) (mkOp : Nat → CoreOp) :
    OpenRuleSpec CoreRuleWitness where
  ruleId := rid
  polarity := .eqExact
  check := fun arena _ _ lhs rhs cw =>
    Nat.beq (Nat.mod cw.w 8) 0 &&
    checkCoreBin1 arena cw.n2 (mkOp cw.w) cw.n0 cw.n1 &&
    checkCoreUn1 arena lhs (CoreOp.bswap cw.w) cw.n2 &&
    checkCoreUn1 arena cw.n3 (CoreOp.bswap cw.w) cw.n0 &&
    checkCoreUn1 arena cw.n4 (CoreOp.bswap cw.w) cw.n1 &&
    checkCoreBin1 arena rhs (mkOp cw.w) cw.n3 cw.n4

private theorem mkBswapBinBitSpec_oraclePreserving (rid : Nat)
    (mkOp : Nat → CoreOp)
    (hNf : ∀ w, OpTag.beq (mkOp w).tag (.ctrl .freeze) = false) :
    OraclePreservingSpec (mkBswapBinBitSpec rid mkOp) := by
  intro envFrz arena _ _ lhs rhs cw hChk
  have hRhs := bool_and_right hChk
  have c4 := bool_and_left hChk
  have hN4 := bool_and_right c4
  have c3 := bool_and_left c4
  have hN3 := bool_and_right c3
  have c2 := bool_and_left c3
  have hLhs := bool_and_right c2
  have c1 := bool_and_left c2
  have hN2 := bool_and_right c1
  have hMod0 := bool_and_left c1
  dsimp only [mkBswapBinBitSpec]
  exact zbo_bool_and_intro
    (zbo_bool_and_intro
      (zbo_bool_and_intro
        (zbo_bool_and_intro
          (zbo_bool_and_intro hMod0
            (zbo_checkCoreBin1_resolve_nonFreeze envFrz arena cw.n2
              (mkOp cw.w) cw.n0 cw.n1 (hNf cw.w) hN2))
          (zbo_checkCoreUn1_resolve_nonFreeze envFrz arena lhs
            (CoreOp.bswap cw.w) cw.n2 rfl hLhs))
        (zbo_checkCoreUn1_resolve_nonFreeze envFrz arena cw.n3
          (CoreOp.bswap cw.w) cw.n0 rfl hN3))
      (zbo_checkCoreUn1_resolve_nonFreeze envFrz arena cw.n4
        (CoreOp.bswap cw.w) cw.n1 rfl hN4))
    (zbo_checkCoreBin1_resolve_nonFreeze envFrz arena rhs
      (mkOp cw.w) cw.n3 cw.n4 (hNf cw.w) hRhs)

/-- `ruleId := 45` (`.eqExact`): `bswap_w(a & b) = bswap_w(a) & bswap_w(b)`. -/
@[expose] def specBswapLand : OpenRuleSpec CoreRuleWitness :=
  mkBswapBinBitSpec 45 CoreOp.land

/-- `ruleId := 46` (`.eqExact`): `bswap_w(a | b) = bswap_w(a) | bswap_w(b)`. -/
@[expose] def specBswapLor : OpenRuleSpec CoreRuleWitness :=
  mkBswapBinBitSpec 46 CoreOp.lor

/-- `ruleId := 47` (`.eqExact`): `bswap_w(a ^ b) = bswap_w(a) ^ bswap_w(b)`. -/
@[expose] def specBswapLxor : OpenRuleSpec CoreRuleWitness :=
  mkBswapBinBitSpec 47 CoreOp.lxor

theorem specBswapLand_sound :
    OpenRuleSound CoreRuleWitness specBswapLand := by
  intro env arena _ _ lhs rhs cw _ _ hChk
  have hRhs := checkCoreBin1_eval env arena (bool_and_right hChk)
  have c4 := bool_and_left hChk
  have hN4 := checkCoreUn1_eval env arena (bool_and_right c4)
  have c3 := bool_and_left c4
  have hN3 := checkCoreUn1_eval env arena (bool_and_right c3)
  have c2 := bool_and_left c3
  have hLhs := checkCoreUn1_eval env arena (bool_and_right c2)
  have c1 := bool_and_left c2
  have hN2 := checkCoreBin1_eval env arena (bool_and_right c1)
  have hMod0 := nat_eq_of_beq (bool_and_left c1)
  have hWeq : cw.w = 8 * Nat.div cw.w 8 := zbo_eq_eight_mul_of_mod_zero hMod0
  dsimp only [specBswapLand, mkBswapBinBitSpec, ValOutcome.evalRel]
  rw [hLhs, hN2, hRhs, hN3, hN4]
  cases evalCoreNode env arena cw.n0 with
  | trap tc =>
    cases evalCoreNode env arena cw.n1 <;> rfl
  | poison =>
    cases evalCoreNode env arena cw.n1 <;> rfl
  | immediateUB =>
    cases evalCoreNode env arena cw.n1 <;> rfl
  | ok a =>
    cases evalCoreNode env arena cw.n1 with
    | trap tc => rfl
    | poison => rfl
    | immediateUB => rfl
    | ok b =>
      dsimp only [evalCoreOp, CoreOp.bswap, CoreOp.land, evalBitOpW,
        withArg1, withArg2, evalUnaryW, evalBinaryW, ValOutcome.seq2,
        ValOutcome.bind]
      have hWbsA : wordW cw.w (bswapW cw.w (wordW cw.w a)) = bswapW cw.w a := by
        rw [zbo_bswapW_wordW]; dsimp only [bswapW]; exact wordW_idem cw.w _
      have hWbsB : wordW cw.w (bswapW cw.w (wordW cw.w b)) = bswapW cw.w b := by
        rw [zbo_bswapW_wordW]; dsimp only [bswapW]; exact wordW_idem cw.w _
      rw [zbo_bswapW_wordW, hWbsA, hWbsB, hWeq, bswapW_land]

theorem specBswapLor_sound :
    OpenRuleSound CoreRuleWitness specBswapLor := by
  intro env arena _ _ lhs rhs cw _ _ hChk
  have hRhs := checkCoreBin1_eval env arena (bool_and_right hChk)
  have c4 := bool_and_left hChk
  have hN4 := checkCoreUn1_eval env arena (bool_and_right c4)
  have c3 := bool_and_left c4
  have hN3 := checkCoreUn1_eval env arena (bool_and_right c3)
  have c2 := bool_and_left c3
  have hLhs := checkCoreUn1_eval env arena (bool_and_right c2)
  have c1 := bool_and_left c2
  have hN2 := checkCoreBin1_eval env arena (bool_and_right c1)
  have hMod0 := nat_eq_of_beq (bool_and_left c1)
  have hWeq : cw.w = 8 * Nat.div cw.w 8 := zbo_eq_eight_mul_of_mod_zero hMod0
  dsimp only [specBswapLor, mkBswapBinBitSpec, ValOutcome.evalRel]
  rw [hLhs, hN2, hRhs, hN3, hN4]
  cases evalCoreNode env arena cw.n0 with
  | trap tc =>
    cases evalCoreNode env arena cw.n1 <;> rfl
  | poison =>
    cases evalCoreNode env arena cw.n1 <;> rfl
  | immediateUB =>
    cases evalCoreNode env arena cw.n1 <;> rfl
  | ok a =>
    cases evalCoreNode env arena cw.n1 with
    | trap tc => rfl
    | poison => rfl
    | immediateUB => rfl
    | ok b =>
      dsimp only [evalCoreOp, CoreOp.bswap, CoreOp.lor, evalBitOpW,
        withArg1, withArg2, evalUnaryW, evalBinaryW, ValOutcome.seq2,
        ValOutcome.bind]
      have hWbsA : wordW cw.w (bswapW cw.w (wordW cw.w a)) = bswapW cw.w a := by
        rw [zbo_bswapW_wordW]; dsimp only [bswapW]; exact wordW_idem cw.w _
      have hWbsB : wordW cw.w (bswapW cw.w (wordW cw.w b)) = bswapW cw.w b := by
        rw [zbo_bswapW_wordW]; dsimp only [bswapW]; exact wordW_idem cw.w _
      rw [zbo_bswapW_wordW, hWbsA, hWbsB, hWeq, bswapW_lor]

theorem specBswapLxor_sound :
    OpenRuleSound CoreRuleWitness specBswapLxor := by
  intro env arena _ _ lhs rhs cw _ _ hChk
  have hRhs := checkCoreBin1_eval env arena (bool_and_right hChk)
  have c4 := bool_and_left hChk
  have hN4 := checkCoreUn1_eval env arena (bool_and_right c4)
  have c3 := bool_and_left c4
  have hN3 := checkCoreUn1_eval env arena (bool_and_right c3)
  have c2 := bool_and_left c3
  have hLhs := checkCoreUn1_eval env arena (bool_and_right c2)
  have c1 := bool_and_left c2
  have hN2 := checkCoreBin1_eval env arena (bool_and_right c1)
  have hMod0 := nat_eq_of_beq (bool_and_left c1)
  have hWeq : cw.w = 8 * Nat.div cw.w 8 := zbo_eq_eight_mul_of_mod_zero hMod0
  dsimp only [specBswapLxor, mkBswapBinBitSpec, ValOutcome.evalRel]
  rw [hLhs, hN2, hRhs, hN3, hN4]
  cases evalCoreNode env arena cw.n0 with
  | trap tc =>
    cases evalCoreNode env arena cw.n1 <;> rfl
  | poison =>
    cases evalCoreNode env arena cw.n1 <;> rfl
  | immediateUB =>
    cases evalCoreNode env arena cw.n1 <;> rfl
  | ok a =>
    cases evalCoreNode env arena cw.n1 with
    | trap tc => rfl
    | poison => rfl
    | immediateUB => rfl
    | ok b =>
      dsimp only [evalCoreOp, CoreOp.bswap, CoreOp.lxor, evalBitOpW,
        withArg1, withArg2, evalUnaryW, evalBinaryW, ValOutcome.seq2,
        ValOutcome.bind]
      have hWbsA : wordW cw.w (bswapW cw.w (wordW cw.w a)) = bswapW cw.w a := by
        rw [zbo_bswapW_wordW]; dsimp only [bswapW]; exact wordW_idem cw.w _
      have hWbsB : wordW cw.w (bswapW cw.w (wordW cw.w b)) = bswapW cw.w b := by
        rw [zbo_bswapW_wordW]; dsimp only [bswapW]; exact wordW_idem cw.w _
      rw [zbo_bswapW_wordW, hWbsA, hWbsB, hWeq, bswapW_lxor]

theorem specBswapLand_oraclePreserving :
    OraclePreservingSpec specBswapLand :=
  mkBswapBinBitSpec_oraclePreserving 45 CoreOp.land (fun _ => rfl)

theorem specBswapLor_oraclePreserving :
    OraclePreservingSpec specBswapLor :=
  mkBswapBinBitSpec_oraclePreserving 46 CoreOp.lor (fun _ => rfl)

theorem specBswapLxor_oraclePreserving :
    OraclePreservingSpec specBswapLxor :=
  mkBswapBinBitSpec_oraclePreserving 47 CoreOp.lxor (fun _ => rfl)

/-- Extended rule pack adding byte-swap involution and bitwise commutation
(`ruleId := 43..47`) on top of `coreFreezeRuleSpecs`. -/
@[expose] def byteOrderRuleSpecs : List (OpenRuleSpec CoreRuleWitness) :=
  specBswapDouble :: specBswapBitNot :: specBswapLand :: specBswapLor ::
    specBswapLxor :: coreFreezeRuleSpecs

theorem byteOrderRuleSpecs_sound :
    OpenSpecsSound byteOrderRuleSpecs :=
  ⟨specBswapDouble_sound,
    ⟨specBswapBitNot_sound,
      ⟨specBswapLand_sound,
        ⟨specBswapLor_sound,
          ⟨specBswapLxor_sound, coreFreezeRulePack.sound⟩⟩⟩⟩⟩

theorem byteOrderRuleSpecs_oraclePreserving :
    AllOraclePreserving byteOrderRuleSpecs :=
  ⟨specBswapDouble_oraclePreserving,
    ⟨specBswapBitNot_oraclePreserving,
      ⟨specBswapLand_oraclePreserving,
        ⟨specBswapLor_oraclePreserving,
          ⟨specBswapLxor_oraclePreserving,
            coreFreezeRuleSpecs_oraclePreserving⟩⟩⟩⟩⟩

/-! ## 3. `[hand-transcribed model]` of `zerocopy::byteorder`
(`google/zerocopy@491825bc`, `zerocopy/src/byteorder.rs:266-630, 1336-1425`) -/

/-- Host or wire byte order (`zerocopy::byteorder::Order`). -/
inductive EndianOrder where
  | big
  | little

@[expose] def EndianOrder.beq : EndianOrder → EndianOrder → Bool
  | .big, .big => true
  | .little, .little => true
  | .big, .little => false
  | .little, .big => false

/-- `[hand-transcribed model]` of `zerocopy::byteorder::$name<O>([u8; k])`:
stores the raw wire-order `8 * k`-bit representation as a normalized `Nat`
(native-endian packed view of the `[u8; k]` backing buffer). -/
structure ByteOrderWord (k : Nat) where
  rawWire : Nat

/-- Convert between host-native and wire representations by swapping iff
`host ≠ wire`. -/
@[expose] def convertEndian (k : Nat) (host wire : EndianOrder)
    (v : Nat) : Nat :=
  if EndianOrder.beq host wire then wordW (8 * k) v else bswapW (8 * k) v

/-- Model of `$name::<O>::new(n)` (`byteorder.rs:599-606`). -/
@[expose] def ByteOrderWord.new (k : Nat) (host wire : EndianOrder)
    (native : Nat) : ByteOrderWord k :=
  { rawWire := convertEndian k host wire native }

/-- Model of `$name::<O>::get(self)` (`byteorder.rs:615-620`). -/
@[expose] def ByteOrderWord.get {k : Nat} (host wire : EndianOrder)
    (x : ByteOrderWord k) : Nat :=
  convertEndian k host wire x.rawWire

/-- Model of `$name::<O>::set(&mut self, n)` (`byteorder.rs:627-629`). -/
@[expose] def ByteOrderWord.set {k : Nat} (host wire : EndianOrder)
    (_x : ByteOrderWord k) (native : Nat) : ByteOrderWord k :=
  ByteOrderWord.new k host wire native

/-- Model of `$name::<O>::from_bytes(bytes)` (`byteorder.rs:578-580`). -/
@[expose] def ByteOrderWord.fromBytes (k : Nat) (rawBytes : Nat) :
    ByteOrderWord k :=
  { rawWire := wordW (8 * k) rawBytes }

/-- Model of `$name::<O>::to_bytes(self)` (`byteorder.rs:587-589`). -/
@[expose] def ByteOrderWord.toBytes {k : Nat} (x : ByteOrderWord k) : Nat :=
  wordW (8 * k) x.rawWire

/-- Model of `$name::<O>::ZERO` (`byteorder.rs:570`). -/
@[expose] def ByteOrderWord.zero (k : Nat) : ByteOrderWord k :=
  { rawWire := 0 }

/-- Model of unsigned `$name::<O>::MAX_VALUE` (`byteorder.rs:474, 572`). -/
@[expose] def ByteOrderWord.maxValue (k : Nat) : ByteOrderWord k :=
  { rawWire := maskW (8 * k) }

/-- Model of homogeneous `@without_byteorder_swap` `BitAnd`
(`byteorder.rs:266, 385-396`). -/
@[expose] def ByteOrderWord.bitandNoSwap {k : Nat}
    (a b : ByteOrderWord k) : ByteOrderWord k :=
  { rawWire := Nat.land (wordW (8 * k) a.rawWire) (wordW (8 * k) b.rawWire) }

/-- Model of homogeneous `@without_byteorder_swap` `BitOr`
(`byteorder.rs:267, 385-396`). -/
@[expose] def ByteOrderWord.bitorNoSwap {k : Nat}
    (a b : ByteOrderWord k) : ByteOrderWord k :=
  { rawWire := Nat.lor (wordW (8 * k) a.rawWire) (wordW (8 * k) b.rawWire) }

/-- Model of homogeneous `@without_byteorder_swap` `BitXor`
(`byteorder.rs:268, 385-396`). -/
@[expose] def ByteOrderWord.bitxorNoSwap {k : Nat}
    (a b : ByteOrderWord k) : ByteOrderWord k :=
  { rawWire := Nat.xor (wordW (8 * k) a.rawWire) (wordW (8 * k) b.rawWire) }

/-- Model of swap-free `Not` (`byteorder.rs:272-280`). -/
@[expose] def ByteOrderWord.bitnotNoSwap {k : Nat}
    (a : ByteOrderWord k) : ByteOrderWord k :=
  { rawWire := maskW (8 * k) - wordW (8 * k) a.rawWire }

/-- Universal round-trip (`new` then `get`), extending Kani's fixed-width
`kani::any()`-symbolic `test_endian_unsigned`, `test_endian_signed`, and
`test_endian_float` harnesses (`byteorder.rs:1034-1055, 1357-1416`) to all
arbitrary byte widths `8 * k` and both endianness pairs (including arbitrary
IEEE-754 float bit patterns via `to_bits`/`from_bits`). -/
theorem byteorder_new_get_roundtrip (k : Nat) (host wire : EndianOrder)
    (native : Nat) :
    (ByteOrderWord.new k host wire native).get host wire =
      wordW (8 * k) native := by
  dsimp only [ByteOrderWord.new, ByteOrderWord.get, convertEndian]
  cases host <;> cases wire
  · dsimp only [EndianOrder.beq]
    exact wordW_idem (8 * k) native
  · dsimp only [EndianOrder.beq]
    exact bswapW_involutive k native
  · dsimp only [EndianOrder.beq]
    exact bswapW_involutive k native
  · dsimp only [EndianOrder.beq]
    exact wordW_idem (8 * k) native

/-- Universal `set` followed by `get` round-trip (`byteorder.rs:1374-1376`). -/
theorem byteorder_set_get (k : Nat) (host wire : EndianOrder)
    (x : ByteOrderWord k) (updated : Nat) :
    (x.set host wire updated).get host wire = wordW (8 * k) updated :=
  byteorder_new_get_roundtrip k host wire updated

/-- Universal `from_bytes` / `to_bytes` bijection on normalized `8 * k`-bit
wire representations. -/
theorem byteorder_from_to_bytes (k rawBytes : Nat) :
    (ByteOrderWord.fromBytes k rawBytes).toBytes = wordW (8 * k) rawBytes := by
  dsimp only [ByteOrderWord.fromBytes, ByteOrderWord.toBytes]
  exact wordW_idem (8 * k) rawBytes

/-- Byte-level wire layout of `new`: same-endian preserves every byte index;
cross-endian reverses byte `i` to byte `k - 1 - i` (`byteorder.rs:1362-1365`).
-/
theorem byteorder_new_byteAt (k : Nat) (host wire : EndianOrder)
    (native i : Nat) (hi : i < k) :
    byteAt (ByteOrderWord.new k host wire native).toBytes i =
      if EndianOrder.beq host wire then byteAt native i
      else byteAt native (k - 1 - i) := by
  dsimp only [ByteOrderWord.new, ByteOrderWord.toBytes, convertEndian]
  have hWordByte : byteAt (wordW (8 * k) native) i = byteAt native i := by
    apply eq_of_testBit_eq
    intro j
    rw [zbo_testBit_byteAt, zbo_testBit_byteAt]
    cases Nat.lt_or_ge j 8 with
    | inr hge =>
      rw [decide_eq_false (Nat.not_lt_of_ge hge), Bool.false_and,
          Bool.false_and]
    | inl hlt =>
      have hP : 8 * i + j < 8 * k := by
        have h1 : 8 * i + j < 8 * i + 8 := Nat.add_lt_add_left hlt (8 * i)
        have h2 : 8 * i + 8 = 8 * (i + 1) := (Nat.mul_succ 8 i).symm
        rw [h2] at h1
        exact Nat.lt_of_lt_of_le h1 (Nat.mul_le_mul_left 8 hi)
      rw [decide_eq_true hlt, Bool.true_and, Bool.true_and]
      dsimp only [wordW, pow2W]
      rw [testBit_mod_two_pow, decide_eq_true hP, Bool.true_and]
  have hBswapIdem : wordW (8 * k) (bswapW (8 * k) native) =
      bswapW (8 * k) native := by
    dsimp only [bswapW]; exact wordW_idem (8 * k) _
  cases host <;> cases wire
  · change byteAt (wordW (8 * k) (wordW (8 * k) native)) i = byteAt native i
    rw [wordW_idem, hWordByte]
  · change byteAt (wordW (8 * k) (bswapW (8 * k) native)) i =
      byteAt native (k - 1 - i)
    rw [hBswapIdem]
    exact bswapW_byteAt k native i hi
  · change byteAt (wordW (8 * k) (bswapW (8 * k) native)) i =
      byteAt native (k - 1 - i)
    rw [hBswapIdem]
    exact bswapW_byteAt k native i hi
  · change byteAt (wordW (8 * k) (wordW (8 * k) native)) i = byteAt native i
    rw [wordW_idem, hWordByte]

/-- Universal `ZERO` and `MAX_VALUE` invariants across all byte widths and
endianness pairs (`test_zero`, `test_max_value`, `byteorder.rs:1336-1354`). -/
theorem byteorder_zero_and_max (k : Nat) (host wire : EndianOrder) :
    (ByteOrderWord.zero k).get host wire = 0 ∧
      (ByteOrderWord.maxValue k).get host wire = maskW (8 * k) := by
  dsimp only [ByteOrderWord.zero, ByteOrderWord.maxValue, ByteOrderWord.get,
    convertEndian]
  have hZeroWord : wordW (8 * k) 0 = 0 :=
    nat_mod_eq_of_lt (pow2W_pos (8 * k))
  have hMaskWord : wordW (8 * k) (maskW (8 * k)) = maskW (8 * k) :=
    nat_mod_eq_of_lt (maskW_lt (8 * k))
  cases host <;> cases wire
  · exact ⟨hZeroWord, hMaskWord⟩
  · exact ⟨bswapW_zero k, bswapW_mask k⟩
  · exact ⟨bswapW_zero k, bswapW_mask k⟩
  · exact ⟨hZeroWord, hMaskWord⟩

/-- Exact soundness of `zerocopy`'s homogeneous `$name<O> op $name<O>`
`@without_byteorder_swap` bitwise optimization (`byteorder.rs:266-268`,
`byteorder.rs:385-396`) and swap-free `Not` impl (`byteorder.rs:272-280`),
formally proved for all arbitrary byte widths `8 * k` and both endianness
pairs (mixed native/byteorder operand impls are not modeled). -/
theorem byteorder_without_swap_sound (k : Nat) (host wire : EndianOrder)
    (a b : ByteOrderWord k) :
    (a.bitandNoSwap b).get host wire =
        Nat.land (a.get host wire) (b.get host wire) ∧
      (a.bitorNoSwap b).get host wire =
        Nat.lor (a.get host wire) (b.get host wire) ∧
      (a.bitxorNoSwap b).get host wire =
        Nat.xor (a.get host wire) (b.get host wire) ∧
      a.bitnotNoSwap.get host wire =
        maskW (8 * k) - a.get host wire := by
  dsimp only [ByteOrderWord.bitandNoSwap, ByteOrderWord.bitorNoSwap,
    ByteOrderWord.bitxorNoSwap, ByteOrderWord.bitnotNoSwap, ByteOrderWord.get,
    convertEndian]
  have hLandW :
      wordW (8 * k) (Nat.land (wordW (8 * k) a.rawWire)
        (wordW (8 * k) b.rawWire)) =
        Nat.land (wordW (8 * k) a.rawWire) (wordW (8 * k) b.rawWire) :=
    nat_mod_eq_of_lt
      (land_lt_two_pow (nat_mod_lt a.rawWire (nat_two_pow_pos (8 * k)))
        (nat_mod_lt b.rawWire (nat_two_pow_pos (8 * k))))
  have hLorW :
      wordW (8 * k) (Nat.lor (wordW (8 * k) a.rawWire)
        (wordW (8 * k) b.rawWire)) =
        Nat.lor (wordW (8 * k) a.rawWire) (wordW (8 * k) b.rawWire) :=
    nat_mod_eq_of_lt
      (lor_lt_two_pow (nat_mod_lt a.rawWire (nat_two_pow_pos (8 * k)))
        (nat_mod_lt b.rawWire (nat_two_pow_pos (8 * k))))
  have hXorW :
      wordW (8 * k) (Nat.xor (wordW (8 * k) a.rawWire)
        (wordW (8 * k) b.rawWire)) =
        Nat.xor (wordW (8 * k) a.rawWire) (wordW (8 * k) b.rawWire) :=
    nat_mod_eq_of_lt
      (xor_lt_two_pow (nat_mod_lt a.rawWire (nat_two_pow_pos (8 * k)))
        (nat_mod_lt b.rawWire (nat_two_pow_pos (8 * k))))
  have hNotW :
      wordW (8 * k) (maskW (8 * k) - wordW (8 * k) a.rawWire) =
        maskW (8 * k) - wordW (8 * k) a.rawWire :=
    nat_mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.sub_le _ _) (maskW_lt (8 * k)))
  cases host <;> cases wire
  · exact ⟨hLandW, hLorW, hXorW, hNotW⟩
  · exact ⟨bswapW_land k a.rawWire b.rawWire,
      bswapW_lor k a.rawWire b.rawWire,
      bswapW_lxor k a.rawWire b.rawWire,
      bswapW_bitNot k a.rawWire⟩
  · exact ⟨bswapW_land k a.rawWire b.rawWire,
      bswapW_lor k a.rawWire b.rawWire,
      bswapW_lxor k a.rawWire b.rawWire,
      bswapW_bitNot k a.rawWire⟩
  · exact ⟨hLandW, hLorW, hXorW, hNotW⟩

/-! ## 4. Concrete Canaries & Fail-Closed Negative Controls -/

/-- Arena witnessing `bswap_32(bswap_32(x)) = x` (`specBswapDouble`). -/
@[expose] def zboDoubleArena : IdxTrie CoreNode :=
  idxTrieSet
    (idxTrieSet
      (idxTrieSet .leaf 0 { op := CoreOp.var 32 0, args := [] })
      1 { op := CoreOp.bswap 32, args := [0] })
    2 { op := CoreOp.bswap 32, args := [1] }

/-- Arena witnessing `bswap_32(a & b) = bswap_32(a) & bswap_32(b)`
(`specBswapLand`). -/
@[expose] def zboLandArena : IdxTrie CoreNode :=
  idxTrieSet
    (idxTrieSet
      (idxTrieSet
        (idxTrieSet
          (idxTrieSet
            (idxTrieSet
              (idxTrieSet .leaf 0 { op := CoreOp.var 32 0, args := [] })
              1 { op := CoreOp.var 32 1, args := [] })
            2 { op := CoreOp.land 32, args := [0, 1] })
          3 { op := CoreOp.bswap 32, args := [2] })
        4 { op := CoreOp.bswap 32, args := [0] })
      5 { op := CoreOp.bswap 32, args := [1] })
    6 { op := CoreOp.land 32, args := [4, 5] }

/-- Concrete `u16`/`u32`/`u64`/`u128`, IEEE-754 float bit-pattern
(`byteorder.rs:1419-1425`), and `OpenRuleSpec` acceptance canaries. -/
theorem zbo_positive_canaries :
    bswapW 16 0x1234 = 0x3412 ∧
      bswapW 32 0x7FC01234 = 0x3412C07F ∧
      bswapW 32 0x80000000 = 0x00000080 ∧
      bswapW 64 0x0123456789ABCDEF = 0xEFCDAB8967452301 ∧
      bswapW 128 0x0123456789ABCDEF0011223344556677 =
        0x7766554433221100EFCDAB8967452301 ∧
      specBswapDouble.check zboDoubleArena .leaf .leaf 2 0
        { w := 32, n0 := 0, n1 := 1 } = true ∧
      specBswapLand.check zboLandArena .leaf .leaf 3 6
        { w := 32, n0 := 0, n1 := 1, n2 := 2, n3 := 4, n4 := 5 } = true := by
  decide

/-- Arena with width mismatch: node `0` is 32-bit, wrapped in 16-bit `bswap`.
-/
@[expose] def zboWidthMismatchArena : IdxTrie CoreNode :=
  idxTrieSet
    (idxTrieSet
      (idxTrieSet .leaf 0 { op := CoreOp.var 32 0, args := [] })
      1 { op := CoreOp.bswap 16, args := [0] })
    2 { op := CoreOp.bswap 16, args := [1] }

/-- Arena with non-byte-multiple width `w = 12`. -/
@[expose] def zboNonByteWidthArena : IdxTrie CoreNode :=
  idxTrieSet
    (idxTrieSet
      (idxTrieSet .leaf 0 { op := CoreOp.var 12 0, args := [] })
      1 { op := CoreOp.bswap 12, args := [0] })
    2 { op := CoreOp.bswap 12, args := [1] }

/-- Fail-closed negative controls:
1. Non-byte-multiple width `w = 12` drops high nibble `0x100` (`bswapW 12`
   processes only `12 / 8 = 1` byte), so `bswapW 12 (bswapW 12 0x123) ≠ 0x123`
   and `specBswapDouble.check` rejects `w = 12`.
2. Width-mismatched `x` (`coreNodeWidth = 32 ≠ 16`) is rejected by
   `specBswapDouble.check`. -/
theorem zbo_negative_controls :
    bswapW 12 (bswapW 12 0x123) ≠ 0x123 ∧
      specBswapDouble.check zboNonByteWidthArena .leaf .leaf 2 0
        { w := 12, n0 := 0, n1 := 1 } = false ∧
      specBswapDouble.check zboWidthMismatchArena .leaf .leaf 2 0
        { w := 16, n0 := 0, n1 := 1 } = false := by
  decide

end Anneal.Backend.Core.ZerocopyByteOrder
