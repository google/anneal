-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

module
prelude
public import Anneal.ByteRun.Copy
public import Anneal.ByteArith.Base256
public import Anneal.ByteArith.ChunkIndex

public section

namespace Anneal.ByteArith

open Trusted.MirAst Trusted.MirSemantics Anneal.MirTotal Anneal.ByteRun
open Anneal.InitLemmas

/-!
# Bulk-Copy, Fill Frame, & `UInt8` Byte-Codec Laws (`Anneal.ByteArith.CopyFrame`)

Composes `Anneal.ByteRun.Copy`, `Anneal.ByteArith.Base256`, and
`Anneal.ByteArith.ChunkIndex` with zero TCB changes (`0` `._unsafe_rec`):

1. **`List UInt8` Base-256 Codecs:** `fromLeUInt8`/`toLeUInt8` and
   `fromBeUInt8`/`toBeUInt8` round-trip and per-byte extraction lemmas.
2. **Disjointness & Chunk Bridges:** propositional characterization, symmetry,
   subrange monotonicity, and `as_chunks` disjointness bridges for
   `ByteRun.rangesDisjoint`.
3. **Bulk-Copy (`copy` / `copy_nonoverlapping`), `write_bytes` (`memset`), and
   `ByteRun` Splitting Frame Laws:** verbatim preservation of disjoint memory,
   overlap-tolerant read-then-write copy soundness, fail-closed non-overlapping
   copy soundness, constant-byte fill soundness, and adjacent run splitting.
-/

/-! ## Part 1: `List UInt8` Base-256 Round-Trips & Byte Extraction -/

private theorem list_length_map {α β : Type} (f : α → β) :
    ∀ (xs : List α), (xs.map f).length = xs.length
  | [] => rfl
  | _ :: rest => congrArg Nat.succ (list_length_map f rest)

private theorem list_map_append {α β : Type} (f : α → β) :
    ∀ (xs ys : List α), (xs ++ ys).map f = xs.map f ++ ys.map f
  | [], _ => rfl
  | _ :: rest, ys => congrArg (List.cons _) (list_map_append f rest ys)

private theorem list_map_reverse {α β : Type} (f : α → β) :
    ∀ (xs : List α), xs.reverse.map f = (xs.map f).reverse
  | [] => rfl
  | x :: rest => by
    rw [List.reverse_cons, list_map_append, list_map_reverse f rest]
    change (rest.map f).reverse ++ [f x] = (f x :: rest.map f).reverse
    rw [List.reverse_cons]

private theorem uint8_toNat_lt (b : UInt8) : b.toNat < 256 :=
  b.toBitVec.isLt

private theorem uint8_toNat_ofNat_of_lt {v : Nat} (hv : v < 256) :
    (UInt8.ofNat v).toNat = v := by
  change HMod.hMod v 256 = v
  exact Nat.mod_eq_of_lt hv

private theorem uint8_ofNat_toNat (b : UInt8) : UInt8.ofNat b.toNat = b := by
  cases b with
  | ofBitVec bv =>
    cases bv with
    | ofFin f =>
      apply congrArg UInt8.ofBitVec
      apply congrArg BitVec.ofFin
      apply Fin.eq_of_val_eq
      exact Nat.mod_eq_of_lt f.isLt

private theorem bytesValid_map_uint8 (bs : List UInt8) :
    BytesValid (bs.map UInt8.toNat) := by
  induction bs with
  | nil => exact True.intro
  | cons b _ ih => exact ⟨uint8_toNat_lt b, ih⟩

private theorem map_uint8_toNat_ofNat {ns : List Nat} (hv : BytesValid ns) :
    (ns.map UInt8.ofNat).map UInt8.toNat = ns := by
  induction ns with
  | nil => rfl
  | cons _ _ ih =>
    change (UInt8.ofNat _).toNat :: _ = _
    rw [uint8_toNat_ofNat_of_lt hv.1, ih hv.2]

private theorem map_uint8_ofNat_toNat (bs : List UInt8) :
    (bs.map UInt8.toNat).map UInt8.ofNat = bs := by
  induction bs with
  | nil => rfl
  | cons b _ ih =>
    change UInt8.ofNat b.toNat :: _ = _
    rw [uint8_ofNat_toNat b, ih]

private theorem list_getElem_map {α β : Type} (f : α → β) :
    ∀ (xs : List α) (i : Nat) (hi : i < xs.length)
      (hi' : i < (xs.map f).length),
      GetElem.getElem (xs.map f) i hi' = f (GetElem.getElem xs i hi)
  | [], _, hi, _ => False.elim (Nat.not_lt_zero _ hi)
  | _ :: _, 0, _, _ => rfl
  | _ :: rest, i + 1, hi, hi' =>
    list_getElem_map f rest i (Nat.lt_of_succ_lt_succ hi)
      (Nat.lt_of_succ_lt_succ hi')

/-- Decode little-endian `List UInt8` into `Nat`. -/
@[expose] noncomputable def fromLeUInt8 (bs : List UInt8) : Nat :=
  fromLeBytesNat (bs.map UInt8.toNat)

/-- Encode `n` as `k` little-endian `UInt8` bytes. -/
@[expose] def toLeUInt8 (k n : Nat) : List UInt8 :=
  (toLeBytesNat k n).map UInt8.ofNat

/-- Decode big-endian `List UInt8` into `Nat`. -/
@[expose] noncomputable def fromBeUInt8 (bs : List UInt8) : Nat :=
  fromBeBytesNat (bs.map UInt8.toNat)

/-- Encode `n` as `k` big-endian `UInt8` bytes. -/
@[expose] def toBeUInt8 (k n : Nat) : List UInt8 :=
  (toBeBytesNat k n).map UInt8.ofNat

abbrev u16ToLeUInt8 (n : Nat) : List UInt8 := toLeUInt8 2 n
abbrev u32ToLeUInt8 (n : Nat) : List UInt8 := toLeUInt8 4 n
abbrev u64ToLeUInt8 (n : Nat) : List UInt8 := toLeUInt8 8 n
abbrev u128ToLeUInt8 (n : Nat) : List UInt8 := toLeUInt8 16 n
abbrev u16ToBeUInt8 (n : Nat) : List UInt8 := toBeUInt8 2 n
abbrev u32ToBeUInt8 (n : Nat) : List UInt8 := toBeUInt8 4 n
abbrev u64ToBeUInt8 (n : Nat) : List UInt8 := toBeUInt8 8 n
abbrev u128ToBeUInt8 (n : Nat) : List UInt8 := toBeUInt8 16 n

@[simp] theorem toLeUInt8_length (k n : Nat) : (toLeUInt8 k n).length = k := by
  unfold toLeUInt8
  rw [list_length_map, toLeBytesNat_length]

@[simp] theorem toBeUInt8_length (k n : Nat) : (toBeUInt8 k n).length = k := by
  unfold toBeUInt8
  rw [list_length_map, toBeBytesNat_length]

/-- Round-trip: `fromLeUInt8 (toLeUInt8 k n) = n % 256^k`. -/
@[simp] theorem fromLeUInt8_toLeUInt8 (k n : Nat) :
    fromLeUInt8 (toLeUInt8 k n) = HMod.hMod n (HPow.hPow (256 : Nat) k) := by
  unfold fromLeUInt8 toLeUInt8
  rw [map_uint8_toNat_ofNat (toLeBytesNat_valid k n),
    fromLeBytesNat_toLeBytesNat]

/-- Round-trip: `toLeUInt8 bs.length (fromLeUInt8 bs) = bs`. -/
@[simp] theorem toLeUInt8_fromLeUInt8 (bs : List UInt8) :
    toLeUInt8 bs.length (fromLeUInt8 bs) = bs := by
  unfold toLeUInt8 fromLeUInt8
  rw [← list_length_map UInt8.toNat bs,
    toLeBytesNat_fromLeBytesNat (bytesValid_map_uint8 bs),
    map_uint8_ofNat_toNat]

/-- Big-endian round-trip: `fromBeUInt8 (toBeUInt8 k n) = n % 256^k`. -/
@[simp] theorem fromBeUInt8_toBeUInt8 (k n : Nat) :
    fromBeUInt8 (toBeUInt8 k n) = HMod.hMod n (HPow.hPow (256 : Nat) k) := by
  unfold fromBeUInt8 toBeUInt8
  rw [map_uint8_toNat_ofNat (toBeBytesNat_valid k n),
    fromBeBytesNat_toBeBytesNat]

/-- Big-endian round-trip: `toBeUInt8 bs.length (fromBeUInt8 bs) = bs`. -/
@[simp] theorem toBeUInt8_fromBeUInt8 (bs : List UInt8) :
    toBeUInt8 bs.length (fromBeUInt8 bs) = bs := by
  unfold toBeUInt8 fromBeUInt8
  rw [← list_length_map UInt8.toNat bs,
    toBeBytesNat_fromBeBytesNat (bytesValid_map_uint8 bs),
    map_uint8_ofNat_toNat]

/-- Reversal identity between big-endian and little-endian `UInt8` codecs. -/
theorem toBeUInt8_eq_reverse_toLeUInt8 (k n : Nat) :
    toBeUInt8 k n = (toLeUInt8 k n).reverse := by
  unfold toBeUInt8 toBeBytesNat toLeUInt8
  exact list_map_reverse UInt8.ofNat (toLeBytesNat k n)

/-- Equivalent `2^(8 * k)` form of `fromLeUInt8_toLeUInt8`. -/
theorem fromLeUInt8_toLeUInt8_pow2 (k n : Nat) :
    fromLeUInt8 (toLeUInt8 k n) = HMod.hMod n (HPow.hPow (2 : Nat) (8 * k)) := by
  rw [fromLeUInt8_toLeUInt8, pow256_eq_pow2_mul8]

/-- Equivalent `2^(8 * k)` form of `fromBeUInt8_toBeUInt8`. -/
theorem fromBeUInt8_toBeUInt8_pow2 (k n : Nat) :
    fromBeUInt8 (toBeUInt8 k n) = HMod.hMod n (HPow.hPow (2 : Nat) (8 * k)) := by
  rw [fromBeUInt8_toBeUInt8, pow256_eq_pow2_mul8]

/-- Per-byte LE extraction for `List UInt8`. -/
theorem fromLeUInt8_div_mod (bs : List UInt8) (i : Nat) (hi : i < bs.length) :
    HMod.hMod (HDiv.hDiv (fromLeUInt8 bs) (HPow.hPow (256 : Nat) i)) 256 =
      (GetElem.getElem bs i hi).toNat := by
  unfold fromLeUInt8
  have hi' : i < (bs.map UInt8.toNat).length := by
    rw [list_length_map]; exact hi
  rw [fromLeBytesNat_div_mod (bytesValid_map_uint8 bs) i hi',
    list_getElem_map UInt8.toNat bs i hi hi']

/-- Per-byte BE extraction for `List UInt8`. -/
theorem fromBeUInt8_div_mod (bs : List UInt8) (i : Nat) (hi : i < bs.length) :
    HMod.hMod
        (HDiv.hDiv (fromBeUInt8 bs)
          (HPow.hPow (256 : Nat) (bs.length - 1 - i))) 256 =
      (GetElem.getElem bs i hi).toNat := by
  unfold fromBeUInt8
  have hi' : i < (bs.map UInt8.toNat).length := by
    rw [list_length_map]; exact hi
  have h1 := fromBeBytesNat_div_mod (bytesValid_map_uint8 bs) i hi'
  rw [list_length_map, list_getElem_map UInt8.toNat bs i hi hi'] at h1
  exact h1

/-! ## Part 2: `rangesDisjoint` Algebra & Chunk-Disjointness Bridges -/

/-- Propositional characterization of `ByteRun.rangesDisjoint`. -/
theorem rangesDisjoint_iff (o1 s1 o2 s2 : Nat) :
    rangesDisjoint o1 s1 o2 s2 = true ↔ o1 + s1 ≤ o2 ∨ o2 + s2 ≤ o1 := by
  unfold rangesDisjoint
  constructor
  · intro h
    cases (bool_or_eq_true_iff _ _).mp h with
    | inl h1 => exact Or.inl ((nat_ble_iff _ _).mp h1)
    | inr h2 => exact Or.inr ((nat_ble_iff _ _).mp h2)
  · intro h
    apply (bool_or_eq_true_iff _ _).mpr
    cases h with
    | inl h1 => exact Or.inl ((nat_ble_iff _ _).mpr h1)
    | inr h2 => exact Or.inr ((nat_ble_iff _ _).mpr h2)

/-- Symmetry of `ByteRun.rangesDisjoint`. -/
theorem rangesDisjoint_symm {o1 s1 o2 s2 : Nat}
    (h : rangesDisjoint o1 s1 o2 s2 = true) :
    rangesDisjoint o2 s2 o1 s1 = true := by
  apply (rangesDisjoint_iff o2 s2 o1 s1).mpr
  cases (rangesDisjoint_iff o1 s1 o2 s2).mp h with
  | inl h1 => exact Or.inr h1
  | inr h2 => exact Or.inl h2

/-- Disjointness is preserved when shrinking the left interval to a subrange. -/
theorem rangesDisjoint_subrange_left {o1 s1 o1' s1' o2 s2 : Nat}
    (hStart : o1 ≤ o1') (hEnd : o1' + s1' ≤ o1 + s1)
    (hDisj : rangesDisjoint o1 s1 o2 s2 = true) :
    rangesDisjoint o1' s1' o2 s2 = true := by
  apply (rangesDisjoint_iff o1' s1' o2 s2).mpr
  cases (rangesDisjoint_iff o1 s1 o2 s2).mp hDisj with
  | inl h1 => exact Or.inl (Nat.le_trans hEnd h1)
  | inr h2 => exact Or.inr (Nat.le_trans h2 hStart)

/-- Distinct fixed-width chunks `[base + i₁ * N, +N)` and
`[base + i₂ * N, +N)` satisfy `ByteRun.rangesDisjoint`. -/
theorem rangesDisjoint_of_chunk_ne (base i₁ i₂ N : Nat) (hne : i₁ ≠ i₂) :
    rangesDisjoint (base + i₁ * N) N (base + i₂ * N) N = true := by
  apply (rangesDisjoint_iff _ _ _ _).mpr
  cases chunk_ranges_disjoint (N := N) hne with
  | inl h1 =>
    left
    rw [Nat.add_assoc]
    exact Nat.add_le_add_left h1 base
  | inr h2 =>
    right
    rw [Nat.add_assoc]
    exact Nat.add_le_add_left h2 base

/-- Every chunk `i < len / N` is disjoint from the remainder slice
`[base + (len / N) * N, base + len)`. -/
theorem rangesDisjoint_chunk_remainder (base i N len : Nat)
    (hi : i < HDiv.hDiv len N) :
    rangesDisjoint (base + i * N) N
      (base + HDiv.hDiv len N * N) (len - HDiv.hDiv len N * N) = true := by
  apply (rangesDisjoint_iff _ _ _ _).mpr
  left
  rw [Nat.add_assoc]
  exact Nat.add_le_add_left (chunk_interval_before_remainder hi) base

/-! ## Part 3: Bulk-Copy, `copy_nonoverlapping`, `write_bytes`, & Run Split -/

private theorem natBeq_zero_false_of_pos {n : Nat} (h : 0 < n) :
    Nat.beq n 0 = false := by
  cases n with
  | zero => exact False.elim (Nat.lt_irrefl 0 h)
  | succ _ => rfl

/-- Arbitrary-byte-list `copyRangeComp` soundness (models overlap-tolerant
`ptr::copy` for both forward `src < dst < src + len` and backward
`dst < src < dst + len` overlap as well as disjoint copies): destination
`[dst, dst + len)` receives the pre-copy source bytes and every disjoint slice
is preserved verbatim. -/
theorem copyRangeComp_sound_bytes (m m' : MemoryState) (src dst : MemPlace)
    (bs : List AllocByte) (alignLog2 : Nat)
    (hPos : 0 < bs.length)
    (hReadSrc : readBytes m src bs.length alignLog2 = .ok bs)
    (hCopy : copyRangeComp m src dst bs.length alignLog2 = .ok m') :
    writeBytes m dst alignLog2 bs = .ok m' ∧
    readBytes m' dst bs.length alignLog2 = .ok bs ∧
    (∀ (otherPlace : MemPlace) (otherSz otherAlign : Nat),
      (!Nat.beq dst.allocId otherPlace.allocId ||
        rangesDisjoint dst.offset bs.length otherPlace.offset otherSz) = true →
      readBytes m' otherPlace otherSz otherAlign =
        readBytes m otherPlace otherSz otherAlign) := by
  have hBlt : Nat.blt 0 bs.length = true := (nat_blt_iff 0 bs.length).mpr hPos
  unfold copyRangeComp at hCopy
  rw [natBeq_zero_false_of_pos hPos] at hCopy
  change (match readBytesComp m src bs.length alignLog2 with
    | Except.error k => Except.error k
    | Except.ok b => writeBytesComp m dst alignLog2 b) = Except.ok m' at hCopy
  rw [readBytesComp_eq, hReadSrc] at hCopy
  dsimp only at hCopy
  rw [writeBytesComp_eq] at hCopy
  refine ⟨hCopy,
    readBytes_after_writeBytes_same m m' dst alignLog2 bs hBlt hCopy, ?_⟩
  intro otherPlace otherSz otherAlign hDisj
  exact readBytes_after_writeBytes_disjoint m m' dst otherPlace alignLog2
    otherSz otherAlign bs hBlt hDisj hCopy

/-- Kernel-reducible `ptr::copy_nonoverlapping`: fails closed with
`.error .undefined` if `src` and `dst` overlap within the same allocation (and
`.error .unsupported` on `sz = 0`). -/
@[expose] def copyNonOverlappingComp (m : MemoryState) (src dst : MemPlace)
    (sz alignLog2 : Nat) : Except FaultKind MemoryState :=
  if Nat.beq sz 0 then
    .error .unsupported
  else if !Nat.beq dst.allocId src.allocId ||
      rangesDisjoint dst.offset sz src.offset sz then
    copyRangeComp m src dst sz alignLog2
  else
    .error .undefined

/-- Soundness and framing for `copyNonOverlappingComp`: destination receives
source bytes, source itself is preserved verbatim, and every slice disjoint
from `dst` is preserved verbatim. -/
theorem copyNonOverlappingComp_sound (m m' : MemoryState) (src dst : MemPlace)
    (bs : List AllocByte) (alignLog2 : Nat)
    (hPos : 0 < bs.length)
    (hReadSrc : readBytes m src bs.length alignLog2 = .ok bs)
    (hCopy :
      copyNonOverlappingComp m src dst bs.length alignLog2 = .ok m') :
    (!Nat.beq dst.allocId src.allocId ||
      rangesDisjoint dst.offset bs.length src.offset bs.length) = true ∧
    readBytes m' dst bs.length alignLog2 = .ok bs ∧
    readBytes m' src bs.length alignLog2 = .ok bs ∧
    (∀ (otherPlace : MemPlace) (otherSz otherAlign : Nat),
      (!Nat.beq dst.allocId otherPlace.allocId ||
        rangesDisjoint dst.offset bs.length otherPlace.offset otherSz) = true →
      readBytes m' otherPlace otherSz otherAlign =
        readBytes m otherPlace otherSz otherAlign) := by
  unfold copyNonOverlappingComp at hCopy
  rw [natBeq_zero_false_of_pos hPos] at hCopy
  cases hDisj :
      (!Nat.beq dst.allocId src.allocId ||
        rangesDisjoint dst.offset bs.length src.offset bs.length) with
  | false =>
    rw [hDisj] at hCopy
    nomatch hCopy
  | true =>
    rw [hDisj] at hCopy
    change copyRangeComp m src dst bs.length alignLog2 = .ok m' at hCopy
    have hCore := copyRangeComp_sound_bytes m m' src dst bs alignLog2 hPos
      hReadSrc hCopy
    have hSrcKeep : readBytes m' src bs.length alignLog2 = .ok bs := by
      rw [hCore.2.2 src bs.length alignLog2 hDisj]
      exact hReadSrc
    exact ⟨rfl, hCore.2.1, hSrcKeep, hCore.2.2⟩

private theorem list_length_replicate {α : Type} (n : Nat) (x : α) :
    (List.replicate n x).length = n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [List.replicate_succ, List.length_cons, ih]

private theorem list_drop_take_replicate {α : Type} (x : α) :
    ∀ (len j : Nat), j < len →
      ((List.replicate len x).drop j).take 1 = [x]
  | 0, _, hj => False.elim (Nat.not_lt_zero _ hj)
  | _ + 1, 0, _ => rfl
  | len + 1, j + 1, hj => by
    rw [List.replicate_succ, List.drop_succ_cons]
    exact list_drop_take_replicate x len j (Nat.lt_of_succ_lt_succ hj)

/-- Kernel-reducible `ptr::write_bytes` (`memset`) filling `[dst, dst + len)`
with constant initialized byte `val` (`len = 0` rejected fail-closed with
`.unsupported`). -/
@[expose] def fillBytesComp (m : MemoryState) (dst : MemPlace) (val : UInt8)
    (len alignLog2 : Nat) : Except FaultKind MemoryState :=
  if Nat.beq len 0 then
    .error .unsupported
  else
    writeBytesComp m dst alignLog2 (List.replicate len (AllocByte.init val none))

/-- Soundness and framing for `fillBytesComp` (`write_bytes` / `memset`):
destination `[dst, dst + len)` holds `len` copies of `val`, every individual
offset `dst + j` (`j < len`) reads `[.init val none]`, and every slice disjoint
from `[dst, dst + len)` is preserved verbatim. -/
theorem fillBytesComp_sound (m m' : MemoryState) (dst : MemPlace)
    (val : UInt8) (len alignLog2 : Nat) (hPos : 0 < len)
    (hFill : fillBytesComp m dst val len alignLog2 = .ok m') :
    writeBytes m dst alignLog2 (List.replicate len (AllocByte.init val none)) =
      .ok m' ∧
    readBytes m' dst len alignLog2 =
      .ok (List.replicate len (AllocByte.init val none)) ∧
    (∀ j : Nat, j < len →
      readBytes m' ⟨dst.allocId, dst.offset + j⟩ 1 0 =
        .ok [AllocByte.init val none]) ∧
    (∀ (otherPlace : MemPlace) (otherSz otherAlign : Nat),
      (!Nat.beq dst.allocId otherPlace.allocId ||
        rangesDisjoint dst.offset len otherPlace.offset otherSz) = true →
      readBytes m' otherPlace otherSz otherAlign =
        readBytes m otherPlace otherSz otherAlign) := by
  let bs := List.replicate len (AllocByte.init val none)
  have hLen : bs.length = len := list_length_replicate len _
  have hBlt : Nat.blt 0 bs.length = true :=
    (nat_blt_iff 0 bs.length).mpr (by rw [hLen]; exact hPos)
  unfold fillBytesComp at hFill
  rw [natBeq_zero_false_of_pos hPos] at hFill
  change writeBytesComp m dst alignLog2 bs = .ok m' at hFill
  rw [writeBytesComp_eq] at hFill
  have hSame := readBytes_after_writeBytes_same m m' dst alignLog2 bs hBlt hFill
  rw [hLen] at hSame
  refine ⟨hFill, hSame, ?_, ?_⟩
  · intro j hj
    have hSubIn : Nat.ble (j + 1) bs.length = true :=
      (nat_ble_iff (j + 1) bs.length).mpr (by rw [hLen]; exact hj)
    have hAl0 :
        ∀ a, findAllocation dst.allocId m.allocations = some a →
          isAligned a (dst.offset + j) 0 = true := by
      intro a _
      dsimp only [isAligned]
      have h0 : Nat.ble 0 a.alignLog2 = true :=
        (nat_ble_iff 0 a.alignLog2).mpr (Nat.zero_le a.alignLog2)
      have hMod : Nat.mod (dst.offset + j) 1 = 0 := Nat.mod_one _
      have hB : Nat.beq (Nat.mod (dst.offset + j) (Nat.pow 2 0)) 0 = true := by
        change Nat.beq (Nat.mod (dst.offset + j) 1) 0 = true
        rw [hMod]; rfl
      exact (bool_and_iff _ _).mpr ⟨h0, hB⟩
    have hSub := readBytes_after_writeBytes_subslice m m' dst alignLog2 j 1 0
      bs hBlt (by decide) hSubIn hFill hAl0
    rw [list_drop_take_replicate (AllocByte.init val none) len j hj] at hSub
    exact hSub
  · intro otherPlace otherSz otherAlign hDisj
    have hDisj' :
        (!Nat.beq dst.allocId otherPlace.allocId ||
          rangesDisjoint dst.offset bs.length otherPlace.offset otherSz) =
          true := by
      rw [hLen]; exact hDisj
    exact readBytes_after_writeBytes_disjoint m m' dst otherPlace alignLog2
      otherSz otherAlign bs hBlt hDisj' hFill

private theorem list_length_append {α : Type} :
    ∀ (xs ys : List α), (xs ++ ys).length = xs.length + ys.length
  | [], _ => by rw [List.nil_append, List.length_nil, Nat.zero_add]
  | _ :: rest, ys => by
    rw [List.cons_append, List.length_cons, List.length_cons,
      list_length_append rest ys, Nat.succ_add]

private theorem list_take_append_exact {α : Type} :
    ∀ (xs ys : List α), (xs ++ ys).take xs.length = xs
  | [], _ => rfl
  | x :: rest, ys => by
    rw [List.cons_append, List.length_cons, List.take_succ_cons,
      list_take_append_exact rest ys]

private theorem list_drop_append_exact {α : Type} :
    ∀ (xs ys : List α), (xs ++ ys).drop xs.length = ys
  | [], _ => rfl
  | _ :: rest, ys => by
    rw [List.cons_append, List.length_cons, List.drop_succ_cons,
      list_drop_append_exact rest ys]

private theorem list_take_self {α : Type} :
    ∀ (xs : List α), xs.take xs.length = xs
  | [] => rfl
  | _ :: rest => by
    rw [List.length_cons, List.take_succ_cons, list_take_self rest]

/-- Byte length of concatenated `ByteRun` lists is additive. -/
theorem runsByteLen_append (r1 r2 : List ByteRun) :
    runsByteLen (r1 ++ r2) = runsByteLen r1 + runsByteLen r2 := by
  unfold runsByteLen
  rw [flattenByteRuns_append, list_length_append]

/-- Splitting a bulk write of adjacent runs `r1 ++ r2`: both the left prefix
`r1` at `dst` and the right suffix `r2` at `dst + runsByteLen r1` read back
verbatim. -/
theorem writeBytes_runs_append_split (m m' : MemoryState) (dst : MemPlace)
    (r1 r2 : List ByteRun) (alignLog2 align1 align2 : Nat)
    (hPos1 : 0 < runsByteLen r1) (hPos2 : 0 < runsByteLen r2)
    (hWrite : writeBytes m dst alignLog2 (flattenByteRuns (r1 ++ r2)) = .ok m')
    (hAlign1 : ∀ a, findAllocation dst.allocId m.allocations = some a →
      isAligned a dst.offset align1 = true)
    (hAlign2 : ∀ a, findAllocation dst.allocId m.allocations = some a →
      isAligned a (dst.offset + runsByteLen r1) align2 = true) :
    readBytes m' dst (runsByteLen r1) align1 = .ok (flattenByteRuns r1) ∧
    readBytes m' ⟨dst.allocId, dst.offset + runsByteLen r1⟩ (runsByteLen r2)
        align2 = .ok (flattenByteRuns r2) := by
  have hLenTot : (flattenByteRuns (r1 ++ r2)).length =
      runsByteLen r1 + runsByteLen r2 := runsByteLen_append r1 r2
  have hPosTot : Nat.blt 0 (flattenByteRuns (r1 ++ r2)).length = true :=
    (nat_blt_iff 0 _).mpr (by
      rw [hLenTot]
      exact Nat.lt_of_lt_of_le hPos1 (Nat.le_add_right _ _))
  have hPos1B : Nat.blt 0 (runsByteLen r1) = true := (nat_blt_iff 0 _).mpr hPos1
  have hPos2B : Nat.blt 0 (runsByteLen r2) = true := (nat_blt_iff 0 _).mpr hPos2
  have hIn1 : Nat.ble (0 + runsByteLen r1) (flattenByteRuns (r1 ++ r2)).length =
      true :=
    (nat_ble_iff _ _).mpr (by
      rw [Nat.zero_add, hLenTot]; exact Nat.le_add_right _ _)
  have hIn2 :
      Nat.ble (runsByteLen r1 + runsByteLen r2)
        (flattenByteRuns (r1 ++ r2)).length = true :=
    (nat_ble_iff _ _).mpr (by rw [hLenTot]; exact Nat.le_refl _)
  have hLeft := readBytes_after_writeBytes_subslice m m' dst alignLog2
    0 (runsByteLen r1) align1 (flattenByteRuns (r1 ++ r2))
    hPosTot hPos1B hIn1 hWrite
    (fun a hf => by rw [Nat.add_zero]; exact hAlign1 a hf)
  rw [Nat.add_zero, List.drop_zero, flattenByteRuns_append,
    list_take_append_exact (flattenByteRuns r1) (flattenByteRuns r2)] at hLeft
  have hRight := readBytes_after_writeBytes_subslice m m' dst alignLog2
    (runsByteLen r1) (runsByteLen r2) align2 (flattenByteRuns (r1 ++ r2))
    hPosTot hPos2B hIn2 hWrite hAlign2
  rw [flattenByteRuns_append,
    list_drop_append_exact (flattenByteRuns r1) (flattenByteRuns r2),
    list_take_self (flattenByteRuns r2)] at hRight
  exact ⟨hLeft, hRight⟩

end Anneal.ByteArith

end
