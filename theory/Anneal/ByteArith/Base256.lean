-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

module
prelude
public import Init.NotationExtra
public import Init.Data.List.Basic
public import Init.Data.Nat.Basic
public import Init.Data.Nat.Div.Basic

public section

namespace Anneal.ByteArith

/-!
# Pure Base-256 Endian Byte Arithmetic (`Anneal.ByteArith.Base256`)

Constructive (`axioms ⊆ {propext}`, zero `Quot.sound`, zero `Classical.choice`,
zero `._unsafe_rec`), `BitVec`-free, bitwise-free base-256 little-endian and
big-endian byte arithmetic expressed solely in `Nat.div`/`Nat.mod` and
`HPow.hPow`. Covers generic fixed-width `List Nat` byte lists, `u16`/`u32`/
`u64`/`u128` polynomial expansions, round-trip and `swap_bytes` reversal
identities, and per-byte extraction lemmas.
-/

/-! ## Part 0: Pure `Nat` & `List` Helpers -/

private theorem nat_pow_zero (a : Nat) : HPow.hPow a 0 = 1 := rfl

private theorem nat_pow_succ (a n : Nat) :
    HPow.hPow a (n + 1) = HPow.hPow a n * a :=
  Nat.pow_succ a n

private theorem nat_pow_add (a m n : Nat) :
    HPow.hPow a (m + n) = HPow.hPow a m * HPow.hPow a n := by
  induction n with
  | zero => rw [Nat.add_zero, nat_pow_zero, Nat.mul_one]
  | succ n ih => rw [Nat.add_succ, nat_pow_succ, nat_pow_succ, ih, Nat.mul_assoc]

/-- Base-256 power equivalence: `256 ^ k = 2 ^ (8 * k)`. -/
theorem pow256_eq_pow2_mul8 (k : Nat) :
    HPow.hPow (256 : Nat) k = HPow.hPow (2 : Nat) (8 * k) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [nat_pow_succ, ih, Nat.mul_succ 8 k, nat_pow_add]

private theorem pow256_pos (k : Nat) : 0 < HPow.hPow (256 : Nat) k := by
  induction k with
  | zero => exact Nat.zero_lt_one
  | succ k ih =>
    rw [nat_pow_succ]
    exact Nat.mul_pos ih (by decide : 0 < 256)

private theorem nat_mod_mul_split_pos (v a b : Nat) (ha : 0 < a) (hb : 0 < b) :
    HMod.hMod v (a * b) =
      HMod.hMod v a + a * HMod.hMod (HDiv.hDiv v a) b := by
  have hdiv_q : HDiv.hDiv v a =
      b * HDiv.hDiv (HDiv.hDiv v a) b + HMod.hMod (HDiv.hDiv v a) b :=
    Eq.symm (Nat.div_add_mod (HDiv.hDiv v a) b)
  have hv_split : v =
      HMod.hMod v a + a * HMod.hMod (HDiv.hDiv v a) b +
        (a * b) * HDiv.hDiv (HDiv.hDiv v a) b := by
    have h1 : v = a * HDiv.hDiv v a + HMod.hMod v a :=
      Eq.symm (Nat.div_add_mod v a)
    rw [hdiv_q, Nat.mul_add, ← Nat.mul_assoc] at h1
    rw [Nat.add_comm (a * b * HDiv.hDiv (HDiv.hDiv v a) b)
        (a * HMod.hMod (HDiv.hDiv v a) b),
      Nat.add_assoc,
      Nat.add_comm (a * b * HDiv.hDiv (HDiv.hDiv v a) b) (HMod.hMod v a),
      ← Nat.add_assoc,
      Nat.add_comm (a * HMod.hMod (HDiv.hDiv v a) b) (HMod.hMod v a)] at h1
    exact h1
  have hrem_lt :
      HMod.hMod v a + a * HMod.hMod (HDiv.hDiv v a) b < a * b := by
    have hma : HMod.hMod v a < a := Nat.mod_lt v ha
    have hmb : HMod.hMod (HDiv.hDiv v a) b < b := Nat.mod_lt (HDiv.hDiv v a) hb
    have h1 : HMod.hMod v a + a * HMod.hMod (HDiv.hDiv v a) b <
        a + a * HMod.hMod (HDiv.hDiv v a) b :=
      Nat.add_lt_add_right hma (a * HMod.hMod (HDiv.hDiv v a) b)
    have h2 : a + a * HMod.hMod (HDiv.hDiv v a) b =
        a * (HMod.hMod (HDiv.hDiv v a) b + 1) := by
      rw [Nat.mul_succ, Nat.add_comm]
    rw [h2] at h1
    exact Nat.lt_of_lt_of_le h1 (Nat.mul_le_mul_left a hmb)
  have hmod := congrArg (fun z => HMod.hMod z (a * b)) hv_split
  rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hrem_lt] at hmod
  exact hmod

private theorem list_length_reverseAux {α : Type} (xs acc : List α) :
    (List.reverseAux xs acc).length = xs.length + acc.length := by
  induction xs generalizing acc with
  | nil => rw [List.reverseAux_nil, List.length_nil, Nat.zero_add]
  | cons _ _ ih =>
    rw [List.reverseAux_cons, ih, List.length_cons, List.length_cons,
      Nat.succ_add, Nat.add_succ]

private theorem list_length_reverse {α : Type} (xs : List α) :
    xs.reverse.length = xs.length := by
  unfold List.reverse
  rw [list_length_reverseAux, List.length_nil, Nat.add_zero]

private theorem list_reverse_append {α : Type} (xs ys : List α) :
    (xs ++ ys).reverse = ys.reverse ++ xs.reverse := by
  induction xs with
  | nil => rw [List.nil_append, List.reverse_nil, List.append_nil]
  | cons _ _ ih =>
    rw [List.cons_append, List.reverse_cons, List.reverse_cons, ih,
      List.append_assoc]

private theorem list_reverse_reverse {α : Type} (xs : List α) :
    xs.reverse.reverse = xs := by
  induction xs with
  | nil => rfl
  | cons _ _ ih => rw [List.reverse_cons, list_reverse_append, ih]; rfl

private theorem list_getElem?_append_left {α : Type} :
    ∀ (xs ys : List α) (i : Nat), i < xs.length → (xs ++ ys)[i]? = xs[i]?
  | [], _, _, hi => False.elim (Nat.not_lt_zero _ hi)
  | _ :: _, _, 0, _ => rfl
  | _ :: rest, ys, i + 1, hi =>
    list_getElem?_append_left rest ys i (Nat.lt_of_succ_lt_succ hi)

private theorem list_getElem?_append_right {α : Type} :
    ∀ (xs ys : List α) (j : Nat), (xs ++ ys)[xs.length + j]? = ys[j]?
  | [], _, j => by rw [List.nil_append, List.length_nil, Nat.zero_add]
  | _ :: rest, ys, j => by
    rw [List.cons_append, List.length_cons, Nat.succ_add]
    exact list_getElem?_append_right rest ys j

private theorem nat_sub_sub_self {a b : Nat} (h : b ≤ a) : a - (a - b) = b := by
  have h1 : (a - b) + b = a := Nat.sub_add_cancel h
  have h2 := congrArg (fun z => z - (a - b)) h1
  rw [Nat.add_sub_cancel_left] at h2
  exact Eq.symm h2

private theorem list_getElem?_reverse {α : Type} :
    ∀ (xs : List α) (i : Nat),
      i < xs.length → xs.reverse[i]? = xs[xs.length - 1 - i]?
  | [], _, hi => False.elim (Nat.not_lt_zero _ hi)
  | x :: rest, i, hi => by
    rw [List.reverse_cons, List.length_cons]
    cases Nat.lt_or_ge i rest.length with
    | inl hlt =>
      have hlen : rest.reverse.length = rest.length := list_length_reverse rest
      have h1 : (rest.reverse ++ [x])[i]? = rest.reverse[i]? :=
        list_getElem?_append_left rest.reverse [x] i (by rw [hlen]; exact hlt)
      rw [h1, list_getElem?_reverse rest i hlt]
      have hsub : rest.length + 1 - 1 - i = (rest.length - 1 - i) + 1 := by
        rw [Nat.add_sub_cancel, Nat.sub_sub, Nat.add_comm 1 i, ← Nat.sub_sub]
        exact Eq.symm (Nat.sub_add_cancel (Nat.sub_pos_of_lt hlt))
      rw [hsub]; rfl
    | inr hge =>
      rw [List.length_cons] at hi
      have heq : i = rest.length :=
        Nat.le_antisymm (Nat.le_of_lt_succ hi) hge
      subst heq
      have hsub : rest.length + 1 - 1 - rest.length = 0 := by
        rw [Nat.add_sub_cancel, Nat.sub_self]
      rw [hsub]
      have hlen : rest.reverse.length = rest.length := list_length_reverse rest
      have hidx : rest.length = rest.reverse.length + 0 := by
        rw [hlen, Nat.add_zero]
      rw [hidx, list_getElem?_append_right rest.reverse [x] 0]
      rfl

/-! ## Part 1: Core Base-256 Definitions & Fixed-Width Aliases -/

/-- Structural predicate asserting every element of `bs` is a byte (`< 256`).
Uses `List.foldr` to avoid compiler `_unsafe_rec` auxiliaries while remaining
`rfl`-reducible on `[]` and `b :: rest`. -/
@[expose] def BytesValid (bs : List Nat) : Prop :=
  bs.foldr (fun b acc => b < 256 ∧ acc) True

private theorem bytesValid_append {xs ys : List Nat}
    (hx : BytesValid xs) (hy : BytesValid ys) : BytesValid (xs ++ ys) := by
  induction xs with
  | nil => exact hy
  | cons _ _ ih => exact ⟨hx.1, ih hx.2⟩

/-- Reversing a valid byte list preserves `BytesValid`. -/
theorem bytesValid_reverse {bs : List Nat} (hv : BytesValid bs) :
    BytesValid bs.reverse := by
  induction bs with
  | nil => exact True.intro
  | cons _ _ ih =>
    rw [List.reverse_cons]
    exact bytesValid_append (ih hv.2) ⟨hv.1, True.intro⟩

/-- Produce `k` little-endian base-256 bytes from `n` using `@Nat.rec` (`0`
`._unsafe_rec`). -/
@[expose] def toLeBytesNat (k n : Nat) : List Nat :=
  @Nat.rec (fun _ => Nat → List Nat)
    (fun _ => [])
    (fun _ ih v => HMod.hMod v 256 :: ih (HDiv.hDiv v 256))
    k n

@[simp] theorem toLeBytesNat_zero (n : Nat) : toLeBytesNat 0 n = [] := rfl

@[simp] theorem toLeBytesNat_succ (k n : Nat) :
    toLeBytesNat (k + 1) n =
      HMod.hMod n 256 :: toLeBytesNat k (HDiv.hDiv n 256) := rfl

/-- Decode a little-endian byte list as `Σ bs[i] * 256^i` via `List.foldr`. -/
@[expose] noncomputable def fromLeBytesNat (bs : List Nat) : Nat :=
  bs.foldr (fun b acc => b + 256 * acc) 0

@[simp] theorem fromLeBytesNat_nil : fromLeBytesNat [] = 0 := rfl

@[simp] theorem fromLeBytesNat_cons (b : Nat) (rest : List Nat) :
    fromLeBytesNat (b :: rest) = b + 256 * fromLeBytesNat rest := rfl

/-- Produce `k` big-endian base-256 bytes from `n`. -/
@[expose] def toBeBytesNat (k n : Nat) : List Nat :=
  (toLeBytesNat k n).reverse

/-- Decode a big-endian byte list into a natural number. -/
@[expose] noncomputable def fromBeBytesNat (bs : List Nat) : Nat :=
  fromLeBytesNat bs.reverse

/-- Byte-swap the low `k` bytes of `n` (`swap_bytes`). -/
@[expose] noncomputable def swapBytesNat (k n : Nat) : Nat :=
  fromBeBytesNat (toLeBytesNat k n)

/- Fixed-width `u16`/`u32`/`u64`/`u128` base-256 encoders and byte-swappers. -/
abbrev u16ToLeBytesNat (n : Nat) : List Nat := toLeBytesNat 2 n
abbrev u32ToLeBytesNat (n : Nat) : List Nat := toLeBytesNat 4 n
abbrev u64ToLeBytesNat (n : Nat) : List Nat := toLeBytesNat 8 n
abbrev u128ToLeBytesNat (n : Nat) : List Nat := toLeBytesNat 16 n
abbrev u16ToBeBytesNat (n : Nat) : List Nat := toBeBytesNat 2 n
abbrev u32ToBeBytesNat (n : Nat) : List Nat := toBeBytesNat 4 n
abbrev u64ToBeBytesNat (n : Nat) : List Nat := toBeBytesNat 8 n
abbrev u128ToBeBytesNat (n : Nat) : List Nat := toBeBytesNat 16 n
noncomputable abbrev u16SwapBytesNat (n : Nat) : Nat := swapBytesNat 2 n
noncomputable abbrev u32SwapBytesNat (n : Nat) : Nat := swapBytesNat 4 n
noncomputable abbrev u64SwapBytesNat (n : Nat) : Nat := swapBytesNat 8 n
noncomputable abbrev u128SwapBytesNat (n : Nat) : Nat := swapBytesNat 16 n

/-! ## Part 2: Length, Validity, Range Bounds, & Round-Trips -/

@[simp] theorem toLeBytesNat_length (k n : Nat) :
    (toLeBytesNat k n).length = k := by
  induction k generalizing n with
  | zero => rfl
  | succ k ih => rw [toLeBytesNat_succ, List.length_cons, ih]

@[simp] theorem toBeBytesNat_length (k n : Nat) :
    (toBeBytesNat k n).length = k := by
  unfold toBeBytesNat
  rw [list_length_reverse, toLeBytesNat_length]

theorem toLeBytesNat_valid (k n : Nat) : BytesValid (toLeBytesNat k n) := by
  induction k generalizing n with
  | zero => exact True.intro
  | succ k ih => exact ⟨Nat.mod_lt n (by decide), ih _⟩

theorem toBeBytesNat_valid (k n : Nat) : BytesValid (toBeBytesNat k n) :=
  bytesValid_reverse (toLeBytesNat_valid k n)

/-- Every valid little-endian byte list decodes strictly below `256^length`. -/
theorem fromLeBytesNat_lt {bs : List Nat} (hv : BytesValid bs) :
    fromLeBytesNat bs < HPow.hPow (256 : Nat) bs.length := by
  induction bs with
  | nil => exact Nat.zero_lt_one
  | cons b rest ih =>
    rw [fromLeBytesNat_cons, List.length_cons, nat_pow_succ,
      Nat.mul_comm (HPow.hPow (256 : Nat) rest.length) 256]
    have h1 : b + 256 * fromLeBytesNat rest < 256 + 256 * fromLeBytesNat rest :=
      Nat.add_lt_add_right hv.1 (256 * fromLeBytesNat rest)
    have h2 : 256 + 256 * fromLeBytesNat rest =
        256 * (fromLeBytesNat rest + 1) := by
      rw [Nat.mul_succ, Nat.add_comm]
    rw [h2] at h1
    exact Nat.lt_of_lt_of_le h1 (Nat.mul_le_mul_left 256 (ih hv.2))

/-- Every valid big-endian byte list decodes strictly below `256^length`. -/
theorem fromBeBytesNat_lt {bs : List Nat} (hv : BytesValid bs) :
    fromBeBytesNat bs < HPow.hPow (256 : Nat) bs.length := by
  unfold fromBeBytesNat
  have h := fromLeBytesNat_lt (bytesValid_reverse hv)
  rw [list_length_reverse] at h
  exact h

/-- Round-trip: `fromLeBytesNat (toLeBytesNat k n) = n % 256^k`. -/
@[simp] theorem fromLeBytesNat_toLeBytesNat (k n : Nat) :
    fromLeBytesNat (toLeBytesNat k n) = HMod.hMod n (HPow.hPow (256 : Nat) k) := by
  induction k generalizing n with
  | zero => rw [toLeBytesNat_zero, fromLeBytesNat_nil, nat_pow_zero, Nat.mod_one]
  | succ k ih =>
    rw [toLeBytesNat_succ, fromLeBytesNat_cons, ih, nat_pow_succ,
      Nat.mul_comm (HPow.hPow (256 : Nat) k) 256]
    exact Eq.symm (nat_mod_mul_split_pos n 256 (HPow.hPow 256 k)
      (by decide) (pow256_pos k))

/-- Equivalent `2^(8 * k)` form of `fromLeBytesNat_toLeBytesNat`. -/
theorem fromLeBytesNat_toLeBytesNat_pow2 (k n : Nat) :
    fromLeBytesNat (toLeBytesNat k n) =
      HMod.hMod n (HPow.hPow (2 : Nat) (8 * k)) := by
  rw [fromLeBytesNat_toLeBytesNat, pow256_eq_pow2_mul8]

/-- Round-trip: `toLeBytesNat bs.length (fromLeBytesNat bs) = bs`. -/
@[simp] theorem toLeBytesNat_fromLeBytesNat {bs : List Nat}
    (hv : BytesValid bs) :
    toLeBytesNat bs.length (fromLeBytesNat bs) = bs := by
  induction bs with
  | nil => rfl
  | cons b rest ih =>
    rw [List.length_cons, fromLeBytesNat_cons, toLeBytesNat_succ,
      Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hv.1,
      Nat.add_mul_div_left _ _ (by decide : 0 < 256),
      Nat.div_eq_of_lt hv.1, Nat.zero_add, ih hv.2]

/-- Big-endian round-trip: `fromBeBytesNat (toBeBytesNat k n) = n % 256^k`. -/
@[simp] theorem fromBeBytesNat_toBeBytesNat (k n : Nat) :
    fromBeBytesNat (toBeBytesNat k n) =
      HMod.hMod n (HPow.hPow (256 : Nat) k) := by
  unfold fromBeBytesNat toBeBytesNat
  rw [list_reverse_reverse, fromLeBytesNat_toLeBytesNat]

/-- Big-endian round-trip: `toBeBytesNat bs.length (fromBeBytesNat bs) = bs`. -/
@[simp] theorem toBeBytesNat_fromBeBytesNat {bs : List Nat}
    (hv : BytesValid bs) :
    toBeBytesNat bs.length (fromBeBytesNat bs) = bs := by
  unfold toBeBytesNat fromBeBytesNat
  rw [← list_length_reverse bs,
    toLeBytesNat_fromLeBytesNat (bytesValid_reverse hv), list_reverse_reverse]

/-! ## Part 3: Reversal, `swap_bytes`, Per-Byte Extraction, & Polynomials -/

/-- `toLeBytesNat` of `swapBytesNat k n` reverses the LE byte list of `n`. -/
theorem toLeBytesNat_swapBytesNat (k n : Nat) :
    toLeBytesNat k (swapBytesNat k n) = (toLeBytesNat k n).reverse := by
  unfold swapBytesNat fromBeBytesNat
  have h1 :=
    toLeBytesNat_fromLeBytesNat (bytesValid_reverse (toLeBytesNat_valid k n))
  rw [list_length_reverse, toLeBytesNat_length] at h1
  exact h1

/-- Double `swap_bytes` recovers `n % 256^k`. -/
@[simp] theorem swapBytesNat_swapBytesNat (k n : Nat) :
    swapBytesNat k (swapBytesNat k n) =
      HMod.hMod n (HPow.hPow (256 : Nat) k) := by
  change fromBeBytesNat (toLeBytesNat k (swapBytesNat k n)) = _
  rw [toLeBytesNat_swapBytesNat]
  unfold fromBeBytesNat
  rw [list_reverse_reverse, fromLeBytesNat_toLeBytesNat]

/-- `swap_bytes` is strictly involutive for `n < 256^k`. -/
theorem swapBytesNat_involutive {k n : Nat}
    (h : n < HPow.hPow (256 : Nat) k) :
    swapBytesNat k (swapBytesNat k n) = n := by
  rw [swapBytesNat_swapBytesNat, Nat.mod_eq_of_lt h]

/-- Optional lookup of byte `i < k` in `toLeBytesNat k n`. -/
theorem toLeBytesNat_getElem? (k n i : Nat) (hi : i < k) :
    (toLeBytesNat k n)[i]? =
      some (HMod.hMod (HDiv.hDiv n (HPow.hPow (256 : Nat) i)) 256) := by
  induction k generalizing n i with
  | zero => exact False.elim (Nat.not_lt_zero _ hi)
  | succ k ih =>
    rw [toLeBytesNat_succ]
    cases i with
    | zero => rw [nat_pow_zero, Nat.div_one]; rfl
    | succ i =>
      change (toLeBytesNat k (HDiv.hDiv n 256))[i]? = _
      rw [ih (HDiv.hDiv n 256) i (Nat.lt_of_succ_lt_succ hi),
        Nat.div_div_eq_div_mul, Nat.mul_comm 256, ← nat_pow_succ]

/-- Per-byte LE extraction: `(fromLeBytesNat bs / 256^i) % 256 = bs[i]`. -/
theorem fromLeBytesNat_div_mod {bs : List Nat} (hv : BytesValid bs)
    (i : Nat) (hi : i < bs.length) :
    HMod.hMod (HDiv.hDiv (fromLeBytesNat bs) (HPow.hPow (256 : Nat) i)) 256 =
      GetElem.getElem bs i hi := by
  have h1 := toLeBytesNat_getElem? bs.length (fromLeBytesNat bs) i hi
  rw [toLeBytesNat_fromLeBytesNat hv, getElem?_pos bs i hi] at h1
  injection h1 with h2
  exact Eq.symm h2

/-- Per-byte BE extraction:
`(fromBeBytesNat bs / 256^(bs.length - 1 - i)) % 256 = bs[i]`. -/
theorem fromBeBytesNat_div_mod {bs : List Nat} (hv : BytesValid bs)
    (i : Nat) (hi : i < bs.length) :
    HMod.hMod
        (HDiv.hDiv (fromBeBytesNat bs)
          (HPow.hPow (256 : Nat) (bs.length - 1 - i))) 256 =
      GetElem.getElem bs i hi := by
  have hlt : bs.length - 1 - i < bs.reverse.length := by
    rw [list_length_reverse]
    cases hlen : bs.length with
    | zero => rw [hlen] at hi; exact False.elim (Nat.not_lt_zero _ hi)
    | succ m =>
      rw [Nat.add_sub_cancel]
      exact Nat.lt_succ_of_le (Nat.sub_le m i)
  have h1 := fromLeBytesNat_div_mod (bytesValid_reverse hv) (bs.length - 1 - i) hlt
  have hopt : bs.reverse[bs.length - 1 - i]? = some (GetElem.getElem bs i hi) := by
    have hlt' : bs.length - 1 - i < bs.length := by
      rw [list_length_reverse] at hlt; exact hlt
    rw [list_getElem?_reverse bs (bs.length - 1 - i) hlt']
    have hsub : bs.length - 1 - (bs.length - 1 - i) = i := by
      have hle : i ≤ bs.length - 1 := Nat.le_sub_one_of_lt hi
      exact nat_sub_sub_self hle
    rw [hsub, getElem?_pos bs i hi]
  have hpos := getElem?_pos bs.reverse (bs.length - 1 - i) hlt
  rw [hopt] at hpos
  injection hpos with hrev
  unfold fromBeBytesNat
  rw [h1, hrev]

/-- Explicit 2-byte (`u16`) little-endian polynomial sum. -/
theorem fromLeBytesNat_u16 (b0 b1 : Nat) :
    fromLeBytesNat [b0, b1] = b0 + 256 * b1 := by
  rw [fromLeBytesNat_cons, fromLeBytesNat_cons, fromLeBytesNat_nil,
    Nat.mul_zero, Nat.add_zero]

/-- Explicit 2-byte (`u16`) big-endian polynomial sum. -/
theorem fromBeBytesNat_u16 (b0 b1 : Nat) :
    fromBeBytesNat [b0, b1] = b1 + 256 * b0 := by
  unfold fromBeBytesNat
  change fromLeBytesNat [b1, b0] = _
  exact fromLeBytesNat_u16 b1 b0

/-- Explicit 4-byte (`u32`) little-endian polynomial sum. -/
theorem fromLeBytesNat_u32 (b0 b1 b2 b3 : Nat) :
    fromLeBytesNat [b0, b1, b2, b3] =
      b0 + 256 * (b1 + 256 * (b2 + 256 * b3)) := by
  rw [fromLeBytesNat_cons, fromLeBytesNat_cons, fromLeBytesNat_cons,
    fromLeBytesNat_cons, fromLeBytesNat_nil, Nat.mul_zero, Nat.add_zero]

/-- Explicit 4-byte (`u32`) big-endian polynomial sum. -/
theorem fromBeBytesNat_u32 (b0 b1 b2 b3 : Nat) :
    fromBeBytesNat [b0, b1, b2, b3] =
      b3 + 256 * (b2 + 256 * (b1 + 256 * b0)) := by
  unfold fromBeBytesNat
  change fromLeBytesNat [b3, b2, b1, b0] = _
  exact fromLeBytesNat_u32 b3 b2 b1 b0

/-- Distribution of `fromLeBytesNat` over list concatenation. -/
theorem fromLeBytesNat_append (xs ys : List Nat) :
    fromLeBytesNat (xs ++ ys) =
      fromLeBytesNat xs + HPow.hPow (256 : Nat) xs.length * fromLeBytesNat ys := by
  induction xs with
  | nil =>
    rw [List.nil_append, fromLeBytesNat_nil, List.length_nil, nat_pow_zero,
      Nat.one_mul, Nat.zero_add]
  | cons _ rest ih =>
    rw [List.cons_append, fromLeBytesNat_cons, fromLeBytesNat_cons,
      List.length_cons, ih, Nat.mul_add, ← Nat.add_assoc, ← Nat.mul_assoc,
      Nat.mul_comm 256 (HPow.hPow (256 : Nat) rest.length), ← nat_pow_succ]

/-- Splitting an 8-byte (`u64`) LE list into two 4-byte (`u32`) halves. -/
theorem fromLeBytesNat_u64_split {lo hi : List Nat} (hlo : lo.length = 4) :
    fromLeBytesNat (lo ++ hi) =
      fromLeBytesNat lo + HPow.hPow (256 : Nat) 4 * fromLeBytesNat hi := by
  rw [fromLeBytesNat_append, hlo]

/-- Splitting a 16-byte (`u128`) LE list into two 8-byte (`u64`) halves. -/
theorem fromLeBytesNat_u128_split {lo hi : List Nat} (hlo : lo.length = 8) :
    fromLeBytesNat (lo ++ hi) =
      fromLeBytesNat lo + HPow.hPow (256 : Nat) 8 * fromLeBytesNat hi := by
  rw [fromLeBytesNat_append, hlo]

end Anneal.ByteArith

end
