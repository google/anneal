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
public import Init.Data.UInt.BasicAux
public import Init.Data.List.Basic
public import Init.Data.Option.Basic
public import Anneal.InitLemmas

public section

/-!
# Chunked Byte Buffers & Flatten-Equivalence (`Anneal.Codec.CordChunks`)

Zero-TCB, Pass-1-pure (`prelude` + locked `Init.*` only, `0` `._unsafe_rec`,
`0` `_sparseCasesOn`, `0` `sorryAx`, axioms `⊆ [propext]`) model of chunked
byte buffers (`List (List UInt8)`) with `flatten`, `totalLen`, `normalize`,
`peek`, `peekAt`, `seek`, `takeBytes`, `copyTo`, `splitAt`, `copySlice`, and
single-byte streaming loop combinators (`readByteStep`, `readBytesByStep`).

Every chunk-traversing operation is proved equivalent to the corresponding flat
`List UInt8` slice operation (`listNth`, `listDrop`, `listTake`) on
`flatten cs`, reducing chunk-boundary loops and re-chunking invariants to flat
byte-slice specifications.
-/

namespace Anneal.Codec.CordChunks

open Anneal.InitLemmas

/-! ## Part I: Flat-List Helper Lemmas over `listNth`, `listTake`, `listDrop` -/

private theorem listNth_append_left {α : Type} :
    ∀ (xs ys : List α) (idx : Nat),
      idx < xs.length → listNth (xs ++ ys) idx = listNth xs idx
  | [], _, _, h => by nomatch h
  | _ :: _, _, 0, _ => rfl
  | _ :: xs, ys, idx + 1, h =>
    listNth_append_left xs ys idx (Nat.lt_of_succ_lt_succ h)

private theorem listNth_append_right {α : Type} :
    ∀ (xs ys : List α) (idx : Nat),
      xs.length ≤ idx → listNth (xs ++ ys) idx = listNth ys (idx - xs.length)
  | [], ys, idx, _ => by
    dsimp only [List.nil_append, List.length]
    rw [Nat.sub_zero]
  | _ :: xs, ys, 0, h => by nomatch h
  | _ :: xs, ys, idx + 1, h => by
    dsimp only [List.cons_append, List.length]
    rw [listNth_succ, Nat.succ_sub_succ_eq_sub idx xs.length]
    exact listNth_append_right xs ys idx (Nat.le_of_succ_le_succ h)

private theorem listDrop_append_left {α : Type} :
    ∀ (xs ys : List α) (n : Nat),
      n ≤ xs.length → listDrop n (xs ++ ys) = listDrop n xs ++ ys
  | _, _, 0, _ => rfl
  | [], _, _ + 1, h => by nomatch h
  | _ :: xs, ys, n + 1, h =>
    listDrop_append_left xs ys n (Nat.le_of_succ_le_succ h)

private theorem listDrop_append_right {α : Type} :
    ∀ (xs ys : List α) (n : Nat),
      xs.length ≤ n → listDrop n (xs ++ ys) = listDrop (n - xs.length) ys
  | [], ys, n, _ => by
    dsimp only [List.nil_append, List.length]
    rw [Nat.sub_zero]
  | _ :: xs, ys, 0, h => by nomatch h
  | _ :: xs, ys, n + 1, h => by
    dsimp only [List.cons_append, List.length]
    rw [listDrop_succ_cons, Nat.succ_sub_succ_eq_sub n xs.length]
    exact listDrop_append_right xs ys n (Nat.le_of_succ_le_succ h)

private theorem listTake_append_left {α : Type} :
    ∀ (xs ys : List α) (n : Nat),
      n ≤ xs.length → listTake n (xs ++ ys) = listTake n xs
  | _, _, 0, _ => rfl
  | [], _, _ + 1, h => by nomatch h
  | x :: xs, ys, n + 1, h =>
    congrArg (List.cons x)
      (listTake_append_left xs ys n (Nat.le_of_succ_le_succ h))

private theorem listTake_append_right {α : Type} :
    ∀ (xs ys : List α) (n : Nat),
      xs.length ≤ n → listTake n (xs ++ ys) = xs ++ listTake (n - xs.length) ys
  | [], ys, n, _ => by
    dsimp only [List.nil_append, List.length]
    rw [Nat.sub_zero]
  | _ :: xs, ys, 0, h => by nomatch h
  | x :: xs, ys, n + 1, h => by
    dsimp only [List.cons_append, List.length]
    change x :: listTake n (xs ++ ys) =
      x :: (xs ++ listTake ((n + 1) - (xs.length + 1)) ys)
    rw [Nat.succ_sub_succ_eq_sub n xs.length]
    exact congrArg (List.cons x)
      (listTake_append_right xs ys n (Nat.le_of_succ_le_succ h))

private theorem listDrop_listDrop {α : Type} :
    ∀ (m n : Nat) (xs : List α),
      listDrop n (listDrop m xs) = listDrop (m + n) xs
  | 0, n, xs => by
    rw [Nat.zero_add]
    rfl
  | m + 1, n, [] => by
    rw [listDrop_nil, listDrop_nil, listDrop_nil]
  | m + 1, n, _ :: xs => by
    rw [listDrop_succ_cons, Nat.succ_add, listDrop_succ_cons]
    exact listDrop_listDrop m n xs

private theorem listNth_listDrop {α : Type} :
    ∀ (n k : Nat) (xs : List α),
      listNth (listDrop n xs) k = listNth xs (n + k)
  | 0, k, xs => by
    rw [Nat.zero_add]
    rfl
  | n + 1, k, [] => by
    rw [listDrop_nil, Nat.succ_add, listNth_succ]
    cases k <;> rfl
  | n + 1, k, _ :: xs => by
    rw [listDrop_succ_cons, Nat.succ_add, listNth_succ]
    exact listNth_listDrop n k xs

private theorem listTake_nil {α : Type} :
    ∀ n : Nat, listTake n ([] : List α) = []
  | 0 => rfl
  | _ + 1 => rfl

private theorem listTake_succ_cons {α : Type} (n : Nat) (x : α)
    (xs : List α) : listTake (n + 1) (x :: xs) = x :: listTake n xs := rfl

/-! ## Part II: Chunked Byte-Buffer Model (`CordChunks`, `flatten`) -/

/-- A single contiguous byte chunk. -/
abbrev Chunk : Type := List UInt8

/-- A chunked byte buffer represented as a sequence of byte chunks. -/
abbrev CordChunks : Type := List (List UInt8)

/-- Concatenate all chunks in order into a single flat byte list
(`List.foldr`, `0` `._unsafe_rec`). -/
@[expose] noncomputable def flatten (cs : CordChunks) : List UInt8 :=
  cs.foldr (fun c acc => c ++ acc) []

/-- Total number of bytes across all chunks (`List.foldr`,
`0` `._unsafe_rec`). -/
@[expose] noncomputable def totalLen (cs : CordChunks) : Nat :=
  cs.foldr (fun c acc => c.length + acc) 0

/-- Drop empty chunks without altering the flattened byte sequence. -/
@[expose] noncomputable def normalize (cs : CordChunks) : CordChunks :=
  cs.foldr (fun c acc => match c with | [] => acc | b :: bs => (b :: bs) :: acc)
    []

theorem flatten_nil : flatten [] = [] := rfl

theorem flatten_cons (c : Chunk) (cs : CordChunks) :
    flatten (c :: cs) = c ++ flatten cs := rfl

theorem flatten_append :
    ∀ (cs₁ cs₂ : CordChunks),
      flatten (cs₁ ++ cs₂) = flatten cs₁ ++ flatten cs₂
  | [], _ => rfl
  | c :: cs₁, cs₂ => by
    dsimp only [List.cons_append]
    rw [flatten_cons, flatten_cons, flatten_append cs₁ cs₂, List.append_assoc]

theorem totalLen_nil : totalLen [] = 0 := rfl

theorem totalLen_cons (c : Chunk) (cs : CordChunks) :
    totalLen (c :: cs) = c.length + totalLen cs := rfl

theorem totalLen_eq_flatten_length :
    ∀ cs : CordChunks, totalLen cs = (flatten cs).length
  | [] => rfl
  | c :: cs => by
    rw [totalLen_cons, flatten_cons, List.length_append,
        totalLen_eq_flatten_length cs]

theorem totalLen_append (cs₁ cs₂ : CordChunks) :
    totalLen (cs₁ ++ cs₂) = totalLen cs₁ + totalLen cs₂ := by
  rw [totalLen_eq_flatten_length, flatten_append, List.length_append,
      ← totalLen_eq_flatten_length, ← totalLen_eq_flatten_length]

theorem normalize_cons_nil (cs : CordChunks) :
    normalize ([] :: cs) = normalize cs := rfl

theorem normalize_cons_nonempty (b : UInt8) (bs : List UInt8)
    (cs : CordChunks) :
    normalize ((b :: bs) :: cs) = (b :: bs) :: normalize cs := rfl

theorem flatten_normalize :
    ∀ cs : CordChunks, flatten (normalize cs) = flatten cs
  | [] => rfl
  | [] :: cs => by
    rw [normalize_cons_nil, flatten_normalize cs, flatten_cons, List.nil_append]
  | (b :: bs) :: cs => by
    rw [normalize_cons_nonempty, flatten_cons, flatten_cons,
        flatten_normalize cs]

theorem normalize_nonempty :
    ∀ (cs : CordChunks) (c : Chunk), c ∈ normalize cs → c ≠ []
  | [], _, h => by nomatch h
  | [] :: cs, c, h => normalize_nonempty cs c h
  | (b :: bs) :: cs, c, h => by
    rw [normalize_cons_nonempty] at h
    cases h with
    | head => intro hNil; nomatch hNil
    | tail _ hMem => exact normalize_nonempty cs c hMem

/-! ## Part III: `peek`, `peekAt`, `seek`, `takeBytes`, `copyTo`, `splitAt` -/

/-- Inspect the first byte of a chunked buffer, skipping leading empty chunks
(`List.foldr`, `0` `._unsafe_rec`). -/
@[expose] noncomputable def peek (cs : CordChunks) : Option UInt8 :=
  cs.foldr (fun c ih => match c with | [] => ih | b :: _ => some b) none

/-- Random-access byte lookup at logical offset `idx`, crossing chunk
boundaries (`List.foldr`, `0` `._unsafe_rec`). -/
@[expose] noncomputable def peekAt (cs : CordChunks) (idx : Nat) : Option UInt8 :=
  cs.foldr
    (fun c ih i =>
      match Nat.blt i c.length with
      | true => listNth c i
      | false => ih (i - c.length))
    (fun _ => none)
    idx

/-- Paramorphic `List.foldr` step backing `seek` (`0` `._unsafe_rec`). -/
@[expose] noncomputable def seekFold (cs : CordChunks) : CordChunks × (Nat → CordChunks) :=
  cs.foldr
    (fun c p =>
      (c :: p.1, fun k =>
        match Nat.blt k c.length with
        | true => listDrop k c :: p.1
        | false => p.2 (k - c.length)))
    ([], fun _ => [])

private theorem seekFold_fst : ∀ cs : CordChunks, (seekFold cs).1 = cs
  | [] => rfl
  | c :: rest => congrArg (List.cons c) (seekFold_fst rest)

/-- Advance the logical cursor by `n` bytes across chunk boundaries (paramorphic
`List.foldr`, `0` `._unsafe_rec`). -/
@[expose] noncomputable def seek (cs : CordChunks) (n : Nat) : CordChunks :=
  (seekFold cs).2 n

/-- Read up to `n` bytes from the front of `cs` across chunk boundaries
(`List.foldr`, `0` `._unsafe_rec`). -/
@[expose] noncomputable def takeBytes (cs : CordChunks) (n : Nat) : List UInt8 :=
  cs.foldr
    (fun c ih k =>
      match Nat.ble k c.length with
      | true => listTake k c
      | false => c ++ ih (k - c.length))
    (fun _ => [])
    n

/-- Copy up to `n` bytes from `cs` across chunk boundaries and append them onto
`dst` (`List.foldr`, `0` `._unsafe_rec`, mirroring a chunk-by-chunk copy loop
`dst.extend_from_slice(...)`). -/
@[expose] noncomputable def copyTo (cs : CordChunks) (n : Nat) (dst : List UInt8) :
    List UInt8 :=
  cs.foldr
    (fun c ih k acc =>
      match Nat.ble k c.length with
      | true => acc ++ listTake k c
      | false => ih (k - c.length) (acc ++ c))
    (fun _ acc => acc)
    n dst

theorem peek_nil : peek [] = none := rfl

theorem peek_cons (c : Chunk) (rest : CordChunks) :
    peek (c :: rest) = match c with | [] => peek rest | b :: _ => some b := rfl

theorem peekAt_nil (idx : Nat) : peekAt [] idx = none := rfl

theorem peekAt_cons (c : Chunk) (rest : CordChunks) (idx : Nat) :
    peekAt (c :: rest) idx =
      match Nat.blt idx c.length with
      | true => listNth c idx
      | false => peekAt rest (idx - c.length) := rfl

theorem seek_nil (n : Nat) : seek [] n = [] := rfl

theorem seek_cons (c : Chunk) (rest : CordChunks) (n : Nat) :
    seek (c :: rest) n =
      match Nat.blt n c.length with
      | true => listDrop n c :: rest
      | false => seek rest (n - c.length) := by
  have hFst := seekFold_fst rest
  change (match Nat.blt n c.length with
    | true => listDrop n c :: (seekFold rest).1
    | false => (seekFold rest).2 (n - c.length)) =
    match Nat.blt n c.length with
    | true => listDrop n c :: rest
    | false => (seekFold rest).2 (n - c.length)
  rw [hFst]

theorem takeBytes_nil (n : Nat) : takeBytes [] n = [] := rfl

theorem takeBytes_cons (c : Chunk) (rest : CordChunks) (n : Nat) :
    takeBytes (c :: rest) n =
      match Nat.ble n c.length with
      | true => listTake n c
      | false => c ++ takeBytes rest (n - c.length) := rfl

theorem copyTo_nil (n : Nat) (dst : List UInt8) : copyTo [] n dst = dst := rfl

theorem copyTo_cons (c : Chunk) (rest : CordChunks) (n : Nat)
    (dst : List UInt8) :
    copyTo (c :: rest) n dst =
      match Nat.ble n c.length with
      | true => dst ++ listTake n c
      | false => copyTo rest (n - c.length) (dst ++ c) := rfl

/-- Split `cs` at logical offset `n` into the copied prefix bytes and the
advanced chunked cursor. -/
@[expose] noncomputable def splitAt (cs : CordChunks) (n : Nat) : List UInt8 × CordChunks :=
  (takeBytes cs n, seek cs n)

/-- Copy up to `len` bytes starting at logical offset `off` into `dst`. -/
@[expose] noncomputable def copySlice (cs : CordChunks) (off len : Nat)
    (dst : List UInt8) : List UInt8 :=
  copyTo (seek cs off) len dst

/-! ## Part IV: Flatten-Equivalence Theorems -/

/-- `peek` agrees identically with flat indexing at offset `0`. -/
theorem peek_eq_flatten :
    ∀ cs : CordChunks, peek cs = listNth (flatten cs) 0
  | [] => rfl
  | [] :: rest => by
    rw [peek_cons, flatten_cons, List.nil_append]
    exact peek_eq_flatten rest
  | (_ :: _) :: _ => rfl

/-- `peek cs = none` holds iff the flattened buffer is empty. -/
theorem peek_eq_none_iff_flatten_nil (cs : CordChunks) :
    peek cs = none ↔ flatten cs = [] := by
  rw [peek_eq_flatten]
  cases flatten cs with
  | nil => exact ⟨fun _ => rfl, fun _ => rfl⟩
  | cons _ _ =>
    constructor
    · intro hc; nomatch hc
    · intro hc; nomatch hc

/-- `peekAt` agrees identically with flat indexing
`listNth (flatten cs) idx`. -/
theorem peekAt_eq_flatten :
    ∀ (cs : CordChunks) (idx : Nat),
      peekAt cs idx = listNth (flatten cs) idx
  | [], idx => by
    rw [peekAt_nil, flatten_nil]
    cases idx <;> rfl
  | c :: rest, idx => by
    rw [peekAt_cons, flatten_cons]
    cases hLt : Nat.blt idx c.length with
    | true =>
      exact (listNth_append_left c (flatten rest) idx
        ((nat_blt_iff idx c.length).mp hLt)).symm
    | false =>
      rw [peekAt_eq_flatten rest (idx - c.length)]
      exact (listNth_append_right c (flatten rest) idx
        ((nat_blt_false_iff idx c.length).mp hLt)).symm

theorem peekAt_zero (cs : CordChunks) : peekAt cs 0 = peek cs := by
  rw [peekAt_eq_flatten, peek_eq_flatten]

/-- `seek` commutes with `flatten`, reducing chunk-boundary skipping to
`listDrop n (flatten cs)`. -/
theorem flatten_seek :
    ∀ (cs : CordChunks) (n : Nat),
      flatten (seek cs n) = listDrop n (flatten cs)
  | [], n => by
    rw [seek_nil, flatten_nil, listDrop_nil]
  | c :: rest, n => by
    rw [seek_cons, flatten_cons]
    cases hLt : Nat.blt n c.length with
    | true =>
      dsimp only
      rw [flatten_cons]
      have hLe : n ≤ c.length := Nat.le_of_lt ((nat_blt_iff n c.length).mp hLt)
      exact (listDrop_append_left c (flatten rest) n hLe).symm
    | false =>
      dsimp only
      rw [flatten_seek rest (n - c.length)]
      exact (listDrop_append_right c (flatten rest) n
        ((nat_blt_false_iff n c.length).mp hLt)).symm

theorem totalLen_seek (cs : CordChunks) (n : Nat) :
    totalLen (seek cs n) = totalLen cs - n := by
  rw [totalLen_eq_flatten_length, flatten_seek, listDrop_length,
      ← totalLen_eq_flatten_length]

theorem flatten_seek_zero (cs : CordChunks) :
    flatten (seek cs 0) = flatten cs := by
  rw [flatten_seek]
  rfl

theorem flatten_seek_add (cs : CordChunks) (m n : Nat) :
    flatten (seek (seek cs m) n) = flatten (seek cs (m + n)) := by
  rw [flatten_seek, flatten_seek, flatten_seek, listDrop_listDrop]

theorem peek_seek (cs : CordChunks) (n : Nat) :
    peek (seek cs n) = listNth (flatten cs) n := by
  rw [peek_eq_flatten, flatten_seek, listNth_listDrop, Nat.add_zero]

theorem seek_past_end :
    ∀ (cs : CordChunks) {n : Nat}, totalLen cs ≤ n → seek cs n = []
  | [], _, _ => rfl
  | c :: rest, n, hLe => by
    rw [seek_cons]
    rw [totalLen_cons] at hLe
    have hGeC : c.length ≤ n :=
      Nat.le_trans (Nat.le_add_right c.length (totalLen rest)) hLe
    rw [(nat_blt_false_iff n c.length).mpr hGeC]
    dsimp only
    have hRem : totalLen rest ≤ n - c.length := by
      have h1 : totalLen rest + c.length ≤ (n - c.length) + c.length := by
        rw [nat_sub_add_cancel hGeC, Nat.add_comm]
        exact hLe
      exact nat_le_of_add_le_add_right h1
    exact seek_past_end rest hRem

/-- `takeBytes` agrees identically with `listTake n (flatten cs)`. -/
theorem takeBytes_eq_flatten :
    ∀ (cs : CordChunks) (n : Nat),
      takeBytes cs n = listTake n (flatten cs)
  | [], n => by
    rw [takeBytes_nil, flatten_nil, listTake_nil]
  | c :: rest, n => by
    rw [takeBytes_cons, flatten_cons]
    cases hLe : Nat.ble n c.length with
    | true =>
      exact (listTake_append_left c (flatten rest) n
        ((nat_ble_iff n c.length).mp hLe)).symm
    | false =>
      dsimp only
      rw [takeBytes_eq_flatten rest (n - c.length)]
      have hGe : c.length ≤ n := Nat.le_of_lt ((nat_ble_false_iff n c.length).mp hLe)
      exact (listTake_append_right c (flatten rest) n hGe).symm

/-- `copyTo` agrees identically with appending `listTake n (flatten cs)` onto
`dst`. -/
theorem copyTo_eq_flatten :
    ∀ (cs : CordChunks) (n : Nat) (dst : List UInt8),
      copyTo cs n dst = dst ++ listTake n (flatten cs)
  | [], n, dst => by
    rw [copyTo_nil, flatten_nil, listTake_nil, List.append_nil]
  | c :: rest, n, dst => by
    rw [copyTo_cons, flatten_cons]
    cases hLe : Nat.ble n c.length with
    | true =>
      rw [listTake_append_left c (flatten rest) n
            ((nat_ble_iff n c.length).mp hLe)]
    | false =>
      dsimp only
      rw [copyTo_eq_flatten rest (n - c.length) (dst ++ c)]
      have hGe : c.length ≤ n := Nat.le_of_lt ((nat_ble_false_iff n c.length).mp hLe)
      rw [listTake_append_right c (flatten rest) n hGe, List.append_assoc]

theorem copyTo_nil_eq_takeBytes (cs : CordChunks) (n : Nat) :
    copyTo cs n [] = takeBytes cs n := by
  rw [copyTo_eq_flatten, List.nil_append, takeBytes_eq_flatten]

theorem copyTo_length (cs : CordChunks) (n : Nat) (dst : List UInt8)
    (h : n ≤ totalLen cs) :
    (copyTo cs n dst).length = dst.length + n := by
  rw [totalLen_eq_flatten_length] at h
  rw [copyTo_eq_flatten, List.length_append, listTake_length_of_le n (flatten cs) h]

theorem copyTo_append_seek (cs : CordChunks) (n : Nat) :
    copyTo cs n [] ++ flatten (seek cs n) = flatten cs := by
  rw [copyTo_eq_flatten, List.nil_append, flatten_seek,
      listTake_append_listDrop]

theorem splitAt_eq_flatten (cs : CordChunks) (n : Nat) :
    (splitAt cs n).1 = listTake n (flatten cs) ∧
    flatten (splitAt cs n).2 = listDrop n (flatten cs) :=
  ⟨takeBytes_eq_flatten cs n, flatten_seek cs n⟩

theorem splitAt_reconstruct (cs : CordChunks) (n : Nat) :
    (splitAt cs n).1 ++ flatten (splitAt cs n).2 = flatten cs := by
  dsimp only [splitAt]
  rw [takeBytes_eq_flatten, flatten_seek, listTake_append_listDrop]

theorem copySlice_eq_flatten (cs : CordChunks) (off len : Nat)
    (dst : List UInt8) :
    copySlice cs off len dst =
      dst ++ listTake len (listDrop off (flatten cs)) := by
  dsimp only [copySlice]
  rw [copyTo_eq_flatten, flatten_seek]

/-! ## Part V: Chunk-Boundary Loop Reduction & Re-Chunking Invariance -/

/-- Single-byte streaming read step across chunk boundaries: peeks the next
byte and advances the chunked cursor by `1`. -/
@[expose] noncomputable def readByteStep (cs : CordChunks) : Option (UInt8 × CordChunks) :=
  (peek cs).map (fun b => (b, seek cs 1))

theorem readByteStep_of_flatten_nil {cs : CordChunks} (h : flatten cs = []) :
    readByteStep cs = none := by
  dsimp only [readByteStep]
  rw [(peek_eq_none_iff_flatten_nil cs).mpr h]
  rfl

theorem readByteStep_of_flatten_cons {cs : CordChunks} {b : UInt8}
    {rest : List UInt8} (h : flatten cs = b :: rest) :
    readByteStep cs = some (b, seek cs 1) ∧ flatten (seek cs 1) = rest := by
  dsimp only [readByteStep]
  have hPeek : peek cs = some b := by
    rw [peek_eq_flatten, h]
    rfl
  rw [hPeek]
  refine ⟨rfl, ?_⟩
  rw [flatten_seek, h]
  rfl

/-- Iterated single-byte chunk-boundary reader (`@Nat.rec`, `0` `._unsafe_rec`),
modeling a loop that pulls `n` bytes one byte at a time via `readByteStep`. -/
@[expose] noncomputable def readBytesByStep (n : Nat) :
    CordChunks → List UInt8 × CordChunks :=
  @Nat.rec (fun _ => CordChunks → List UInt8 × CordChunks)
    (fun cs => ([], cs))
    (fun _ ih cs =>
      match readByteStep cs with
      | none => ([], cs)
      | some r =>
        let tail := ih r.2
        (r.1 :: tail.1, tail.2))
    n

theorem readBytesByStep_zero (cs : CordChunks) :
    readBytesByStep 0 cs = ([], cs) := rfl

theorem readBytesByStep_succ (n : Nat) (cs : CordChunks) :
    readBytesByStep (n + 1) cs =
      match readByteStep cs with
      | none => ([], cs)
      | some r =>
        let tail := readBytesByStep n r.2
        (r.1 :: tail.1, tail.2) := rfl

/-- Loop-reduction theorem: pulling `n` bytes one byte at a time across
arbitrary chunk boundaries produces the exact same prefix and suffix as flat
`listTake n (flatten cs)` and `listDrop n (flatten cs)`. -/
theorem readBytesByStep_eq_flatten :
    ∀ (n : Nat) (cs : CordChunks),
      (readBytesByStep n cs).1 = listTake n (flatten cs) ∧
      flatten (readBytesByStep n cs).2 = listDrop n (flatten cs)
  | 0, _ => ⟨rfl, rfl⟩
  | n + 1, cs => by
    rw [readBytesByStep_succ]
    cases hFlat : flatten cs with
    | nil =>
      rw [readByteStep_of_flatten_nil hFlat]
      dsimp only
      rw [listTake_nil, listDrop_nil]
      exact ⟨rfl, hFlat⟩
    | cons b rest =>
      have hStep := readByteStep_of_flatten_cons hFlat
      rw [hStep.1]
      dsimp only
      have ih := readBytesByStep_eq_flatten n (seek cs 1)
      rw [hStep.2] at ih
      rw [listTake_succ_cons, listDrop_succ_cons]
      exact ⟨congrArg (List.cons b) ih.1, ih.2⟩

/-- Re-chunking invariance: any two `CordChunks` with identical `flatten` agree
on `peek`, `peekAt`, `takeBytes`, `copyTo`, `copySlice`, and
`flatten ∘ seek`. -/
theorem rechunk_invariance {cs₁ cs₂ : CordChunks}
    (h : flatten cs₁ = flatten cs₂) :
    peek cs₁ = peek cs₂ ∧
    (∀ idx, peekAt cs₁ idx = peekAt cs₂ idx) ∧
    (∀ n, flatten (seek cs₁ n) = flatten (seek cs₂ n)) ∧
    (∀ n, takeBytes cs₁ n = takeBytes cs₂ n) ∧
    (∀ n dst, copyTo cs₁ n dst = copyTo cs₂ n dst) ∧
    (∀ off len dst, copySlice cs₁ off len dst = copySlice cs₂ off len dst) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [peek_eq_flatten, peek_eq_flatten, h]
  · intro idx; rw [peekAt_eq_flatten, peekAt_eq_flatten, h]
  · intro n; rw [flatten_seek, flatten_seek, h]
  · intro n; rw [takeBytes_eq_flatten, takeBytes_eq_flatten, h]
  · intro n dst; rw [copyTo_eq_flatten, copyTo_eq_flatten, h]
  · intro off len dst; rw [copySlice_eq_flatten, copySlice_eq_flatten, h]

/-! ## Part VI: Kernel-Checked Positive & Negative Edge Canaries -/

/-- Edge-case canary covering empty buffers, leading/internal empty chunks,
cross-chunk `peek`/`peekAt`/`seek`/`copyTo`/`copySlice`, past-end `seek`, and
`readBytesByStep` equivalence. -/
theorem canary_cordChunks_edge :
    peek ([] : CordChunks) = none ∧
    peek [[], [UInt8.ofNat 0x41, UInt8.ofNat 0x42], [], [UInt8.ofNat 0x43]] =
      some (UInt8.ofNat 0x41) ∧
    peekAt [[], [UInt8.ofNat 0x41], [], [UInt8.ofNat 0x42, UInt8.ofNat 0x43]] 2 =
      some (UInt8.ofNat 0x43) ∧
    flatten (seek [[UInt8.ofNat 1, UInt8.ofNat 2], [], [UInt8.ofNat 3, UInt8.ofNat 4]] 3) =
      [UInt8.ofNat 4] ∧
    copyTo [[UInt8.ofNat 1], [], [UInt8.ofNat 2, UInt8.ofNat 3]] 2 [UInt8.ofNat 0] =
      [UInt8.ofNat 0, UInt8.ofNat 1, UInt8.ofNat 2] ∧
    copySlice [[UInt8.ofNat 10, UInt8.ofNat 20], [UInt8.ofNat 30, UInt8.ofNat 40]] 1 2 [] =
      [UInt8.ofNat 20, UInt8.ofNat 30] ∧
    seek [[UInt8.ofNat 1], [UInt8.ofNat 2]] 5 = [] ∧
    (readBytesByStep 3 [[], [UInt8.ofNat 1], [UInt8.ofNat 2, UInt8.ofNat 3]]).1 =
      [UInt8.ofNat 1, UInt8.ofNat 2, UInt8.ofNat 3] :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

end Anneal.Codec.CordChunks

end
