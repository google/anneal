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
# Fixed-Chunk (`as_chunks`) Index Algebra (`Anneal.ByteArith.ChunkIndex`)

Constructive (`axioms ⊆ {propext}`, zero `Quot.sound`, zero `Classical.choice`,
zero `._unsafe_rec`), `BitVec`-free `Nat.div`/`Nat.mod` index-algebra lemmas
for fixed-size chunking (`slice::as_chunks::<N>`):

1. In-bounds flat indexing `i * N + j < len` for chunk `i < len / N` and
   offset `j < N`.
2. Exact bijection between `(i, j)` (`i < q, j < N`) and `k < q * N` via
   `i = k / N` and `j = k % N`.
3. Remainder slice `[q * N, len)` disjointness and length `len % N < N`.
4. Non-overlap of distinct chunks `i₁ ≠ i₂` and list `take`/`drop` indexing.
-/

/-- Flat index `i * N + j` lies below `q * N` when `i < q` and `j < N`. -/
theorem chunk_elem_lt_mul {i q j N : Nat} (hi : i < q) (hj : j < N) :
    i * N + j < q * N := by
  have h1 : i * N + j < i * N + N := Nat.add_lt_add_left hj (i * N)
  have h2 : i * N + N = (i + 1) * N := Eq.symm (Nat.succ_mul i N)
  rw [h2] at h1
  exact Nat.lt_of_lt_of_le h1 (Nat.mul_le_mul_right N hi)

/-- `q * N ≤ len` for `q = len / N`. -/
theorem chunk_prefix_le_len (len N : Nat) :
    HDiv.hDiv len N * N ≤ len :=
  Nat.div_mul_le_self len N

/-- Element `j < N` of chunk `i < len / N` lies at flat index
`i * N + j < len`. -/
theorem chunk_elem_lt_len {i j N len : Nat}
    (hi : i < HDiv.hDiv len N) (hj : j < N) :
    i * N + j < len :=
  Nat.lt_of_lt_of_le (chunk_elem_lt_mul hi hj) (chunk_prefix_le_len len N)

/-- Forward projection of `(i, j) ↦ i * N + j` recovers chunk index `i`. -/
@[simp] theorem chunk_index_div (i j N : Nat) (hj : j < N) :
    HDiv.hDiv (i * N + j) N = i := by
  have hN : 0 < N := Nat.lt_of_le_of_lt (Nat.zero_le j) hj
  rw [Nat.add_comm, Nat.add_mul_div_right j i hN, Nat.div_eq_of_lt hj,
    Nat.zero_add]

/-- Forward projection of `(i, j) ↦ i * N + j` recovers intra-chunk index
`j`. -/
@[simp] theorem chunk_index_mod (i j N : Nat) (hj : j < N) :
    HMod.hMod (i * N + j) N = j := by
  rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hj]

/-- Inverse reconstruction `(k / N) * N + (k % N) = k`. -/
@[simp] theorem chunk_index_reconstruct (k N : Nat) :
    HDiv.hDiv k N * N + HMod.hMod k N = k := by
  rw [Nat.mul_comm]
  exact Nat.div_add_mod k N

/-- Quotient bound: `k < q * N` implies `k / N < q` when `0 < N`. -/
theorem chunk_index_quot_lt {k q N : Nat} (hN : 0 < N) (hk : k < q * N) :
    HDiv.hDiv k N < q :=
  (Nat.div_lt_iff_lt_mul hN).2 hk

/-- Remainder bound: `k % N < N` when `0 < N`. -/
theorem chunk_index_rem_lt (k : Nat) {N : Nat} (hN : 0 < N) :
    HMod.hMod k N < N :=
  Nat.mod_lt k hN

/-- Injectivity of `(i, j) ↦ i * N + j` for `j₁, j₂ < N`. -/
theorem chunk_index_inj {i₁ i₂ j₁ j₂ N : Nat}
    (hj₁ : j₁ < N) (hj₂ : j₂ < N) (heq : i₁ * N + j₁ = i₂ * N + j₂) :
    i₁ = i₂ ∧ j₁ = j₂ := by
  have hi : i₁ = i₂ := by
    rw [← chunk_index_div i₁ j₁ N hj₁, ← chunk_index_div i₂ j₂ N hj₂, heq]
  have hj : j₁ = j₂ := by
    rw [← chunk_index_mod i₁ j₁ N hj₁, ← chunk_index_mod i₂ j₂ N hj₂, heq]
  exact ⟨hi, hj⟩

/-- Exact length of the remainder slice `[q * N, len)`:
`len - (len / N) * N = len % N`. -/
@[simp] theorem chunk_remainder_len (len N : Nat) :
    len - HDiv.hDiv len N * N = HMod.hMod len N := by
  have h := Eq.symm (chunk_index_reconstruct len N)
  have h1 := congrArg (fun z => z - HDiv.hDiv len N * N) h
  rw [Nat.add_sub_cancel_left] at h1
  exact h1

/-- Remainder slice length is strictly below `N` when `0 < N`. -/
theorem chunk_remainder_len_lt (len : Nat) {N : Nat} (hN : 0 < N) :
    len - HDiv.hDiv len N * N < N := by
  rw [chunk_remainder_len]
  exact Nat.mod_lt len hN

/-- Half-open chunk `[i * N, i * N + N)` lies strictly before the remainder
slice `[(len / N) * N, len)` whenever `i < len / N`. -/
theorem chunk_interval_before_remainder {i N len : Nat}
    (hi : i < HDiv.hDiv len N) :
    i * N + N ≤ HDiv.hDiv len N * N := by
  rw [← Nat.succ_mul]
  exact Nat.mul_le_mul_right N hi

/-- Every element of chunk `i < len / N` is strictly below `(len / N) * N`,
hence disjoint from the remainder slice `[(len / N) * N, len)`. -/
theorem chunk_disjoint_from_remainder {i j N len : Nat}
    (hi : i < HDiv.hDiv len N) (hj : j < N) :
    i * N + j < HDiv.hDiv len N * N :=
  chunk_elem_lt_mul hi hj

/-- Distinct chunks `i₁ ≠ i₂` occupy non-overlapping half-open intervals
`[i₁ * N, i₁ * N + N)` and `[i₂ * N, i₂ * N + N)`. -/
theorem chunk_ranges_disjoint {i₁ i₂ N : Nat} (hne : i₁ ≠ i₂) :
    i₁ * N + N ≤ i₂ * N ∨ i₂ * N + N ≤ i₁ * N := by
  cases Nat.lt_or_ge i₁ i₂ with
  | inl hlt =>
    left
    rw [← Nat.succ_mul]
    exact Nat.mul_le_mul_right N hlt
  | inr hge =>
    right
    have hgt : i₂ < i₁ :=
      Nat.lt_of_le_of_ne hge (fun heq => hne (Eq.symm heq))
    rw [← Nat.succ_mul]
    exact Nat.mul_le_mul_right N hgt

/-- Distinct chunks never share a flat index for `j₁, j₂ < N`. -/
theorem chunk_elems_ne {i₁ i₂ j₁ j₂ N : Nat}
    (hne : i₁ ≠ i₂) (hj₁ : j₁ < N) (hj₂ : j₂ < N) :
    i₁ * N + j₁ ≠ i₂ * N + j₂ := by
  intro heq
  exact hne (chunk_index_inj hj₁ hj₂ heq).1

private theorem list_getElem?_drop {α : Type} :
    ∀ (k : Nat) (xs : List α) (j : Nat), (xs.drop k)[j]? = xs[k + j]?
  | 0, xs, j => by rw [List.drop_zero, Nat.zero_add]
  | k + 1, [], j => by
    rw [List.drop_nil]
    rfl
  | k + 1, _ :: rest, j => by
    rw [List.drop_succ_cons, Nat.succ_add]
    exact list_getElem?_drop k rest j

private theorem list_getElem?_take_of_lt {α : Type} :
    ∀ (n j : Nat) (xs : List α), j < n → (xs.take n)[j]? = xs[j]?
  | 0, _, _, hj => False.elim (Nat.not_lt_zero _ hj)
  | _ + 1, _, [], _ => by rw [List.take_nil]
  | _ + 1, 0, _ :: _, _ => rfl
  | n + 1, j + 1, _ :: rest, hj => by
    rw [List.take_succ_cons]
    exact list_getElem?_take_of_lt n j rest (Nat.lt_of_succ_lt_succ hj)

private theorem list_length_drop {α : Type} :
    ∀ (k : Nat) (xs : List α), (xs.drop k).length = xs.length - k
  | 0, _ => by rw [List.drop_zero, Nat.sub_zero]
  | _ + 1, [] => by rw [List.drop_nil, List.length_nil, Nat.zero_sub]
  | k + 1, _ :: rest => by
    rw [List.drop_succ_cons, List.length_cons, list_length_drop k rest,
      Nat.succ_sub_succ]

/-- Indexing element `j < N` inside chunk `i` (`(xs.drop (i * N)).take N`)
equals flat indexing `xs[i * N + j]?`. -/
theorem list_chunk_getElem? {α : Type} (xs : List α) (i j N : Nat)
    (hj : j < N) :
    ((xs.drop (i * N)).take N)[j]? = xs[i * N + j]? := by
  rw [list_getElem?_take_of_lt N j (xs.drop (i * N)) hj,
    list_getElem?_drop (i * N) xs j]

/-- The remainder slice `xs.drop ((xs.length / N) * N)` has exact length
`xs.length % N`. -/
theorem list_remainder_length {α : Type} (xs : List α) (N : Nat) :
    (xs.drop (HDiv.hDiv xs.length N * N)).length = HMod.hMod xs.length N := by
  rw [list_length_drop, chunk_remainder_len]

end Anneal.ByteArith

end
