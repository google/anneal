-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

module
prelude
public import Anneal.ByteArith

public section

namespace Anneal.ByteArith

open Trusted.MirAst Trusted.MirSemantics Anneal.MirTotal Anneal.ByteRun

/-!
# End-to-End Canaries for `Anneal.ByteArith` (`Anneal.ByteArith.Canaries`)

Constructive (`axioms ⊆ {propext}`, zero `Quot.sound`, zero `Classical.choice`,
zero `._unsafe_rec`) self-contained canaries verifying that `Anneal.ByteArith`
discharges endian round-trips, `swap_bytes`, per-byte extraction, disjoint and
overlapping copy framing, `write_bytes` (`memset`) framing, and `as_chunks`
indexing with zero manual `* 256` arithmetic boilerplate.
-/

/-- `u16`/`u32`/`u64`/`u128` LE/BE round-trips, `swap_bytes` involution, and
per-byte extraction via `Base256` & `CopyFrame` (zero manual `* 256` steps). -/
theorem canary_endian_roundtrip_and_extract (b0 b1 b2 b3 : UInt8)
    (n : Nat) (hn : n < HPow.hPow (256 : Nat) 8) :
    u32ToLeUInt8 (fromLeUInt8 [b0, b1, b2, b3]) = [b0, b1, b2, b3] ∧
    u32ToBeUInt8 (fromBeUInt8 [b0, b1, b2, b3]) = [b0, b1, b2, b3] ∧
    u64SwapBytesNat (u64SwapBytesNat n) = n ∧
    HMod.hMod (HDiv.hDiv (fromLeUInt8 [b0, b1, b2, b3]) (HPow.hPow 256 2)) 256 =
      b2.toNat ∧
    HMod.hMod (HDiv.hDiv (fromBeUInt8 [b0, b1, b2, b3]) (HPow.hPow 256 1)) 256 =
      b2.toNat ∧
    fromLeUInt8 (u16ToLeUInt8 n) = HMod.hMod n (HPow.hPow 2 (8 * 2)) ∧
    fromLeUInt8 (u128ToLeUInt8 n) = HMod.hMod n (HPow.hPow 2 (8 * 16)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact toLeUInt8_fromLeUInt8 [b0, b1, b2, b3]
  · exact toBeUInt8_fromBeUInt8 [b0, b1, b2, b3]
  · exact swapBytesNat_involutive hn
  · exact fromLeUInt8_div_mod [b0, b1, b2, b3] 2 (by decide : 2 < 4)
  · exact fromBeUInt8_div_mod [b0, b1, b2, b3] 2 (by decide : 2 < 4)
  · exact fromLeUInt8_toLeUInt8_pow2 2 n
  · exact fromLeUInt8_toLeUInt8_pow2 16 n

/-- Sample 16-byte buffer for copy, overlapping copy, fill, and chunk tests. -/
@[expose] def sampleChunkMem0 : MemoryState :=
  let bytes :=
    [0x10, 0x20, 0x30, 0x40, 0x50, 0x60, 0x70, 0x80,
     0x90, 0xA0, 0xB0, 0xC0, 0xD0, 0xE0, 0xF0, 0xFF].map
      (fun b => AllocByte.init b none)
  { nextAllocId := 2
    allocations := [{
      allocId := 1, alignLog2 := 3, mutability := .mut,
      bytes := bytes, live := true
    }] }

/-- Sample two-allocation memory for cross-allocation equal-offset copy
tests. -/
@[expose] def sampleTwoAllocMem0 : MemoryState :=
  { nextAllocId := 3
    allocations := [
      { allocId := 1, alignLog2 := 2, mutability := .mut,
        bytes := [0x11, 0x22, 0x33, 0x44].map (fun b => AllocByte.init b none),
        live := true },
      { allocId := 2, alignLog2 := 2, mutability := .mut,
        bytes := List.replicate 8 (AllocByte.init 0xEE none),
        live := true }
    ] }

/-- Disjoint (same- and cross-allocation) `copyNonOverlappingComp`,
forward/backward-overlapping `copyRangeComp`, fail-closed zero-size and
forward/backward/self-overlap guards, and `fillBytesComp` (`memset`) canary. -/
theorem canary_copy_and_fill_framing :
    (∃ mDisj : MemoryState,
      copyNonOverlappingComp sampleChunkMem0 ⟨1, 0⟩ ⟨1, 8⟩ 4 2 = .ok mDisj ∧
      readBytesComp mDisj ⟨1, 8⟩ 4 2 =
        .ok ([0x10, 0x20, 0x30, 0x40].map (fun b => AllocByte.init b none)) ∧
      readBytesComp mDisj ⟨1, 0⟩ 4 2 =
        .ok ([0x10, 0x20, 0x30, 0x40].map (fun b => AllocByte.init b none)) ∧
      readBytesComp mDisj ⟨1, 12⟩ 4 2 =
        .ok ([0xD0, 0xE0, 0xF0, 0xFF].map (fun b => AllocByte.init b none))) ∧
    (∃ mCross : MemoryState,
      copyNonOverlappingComp sampleTwoAllocMem0 ⟨1, 0⟩ ⟨2, 0⟩ 4 2 = .ok mCross ∧
      readBytesComp mCross ⟨2, 0⟩ 4 2 =
        .ok ([0x11, 0x22, 0x33, 0x44].map (fun b => AllocByte.init b none)) ∧
      readBytesComp mCross ⟨1, 0⟩ 4 2 =
        .ok ([0x11, 0x22, 0x33, 0x44].map (fun b => AllocByte.init b none)) ∧
      readBytesComp mCross ⟨2, 4⟩ 4 2 =
        .ok (List.replicate 4 (AllocByte.init 0xEE none))) ∧
    copyNonOverlappingComp sampleChunkMem0 ⟨1, 0⟩ ⟨1, 8⟩ 0 2 =
      .error .unsupported ∧
    copyNonOverlappingComp sampleChunkMem0 ⟨1, 0⟩ ⟨1, 2⟩ 4 0 =
      .error .undefined ∧
    copyNonOverlappingComp sampleChunkMem0 ⟨1, 2⟩ ⟨1, 0⟩ 4 0 =
      .error .undefined ∧
    copyNonOverlappingComp sampleChunkMem0 ⟨1, 0⟩ ⟨1, 0⟩ 4 2 =
      .error .undefined ∧
    fillBytesComp sampleChunkMem0 ⟨1, 4⟩ 0xAB 0 2 = .error .unsupported ∧
    (∃ mFwd : MemoryState,
      copyRangeComp sampleChunkMem0 ⟨1, 0⟩ ⟨1, 2⟩ 4 0 = .ok mFwd ∧
      readBytesComp mFwd ⟨1, 2⟩ 4 0 =
        .ok ([0x10, 0x20, 0x30, 0x40].map (fun b => AllocByte.init b none)) ∧
      readBytesComp mFwd ⟨1, 8⟩ 4 0 =
        .ok ([0x90, 0xA0, 0xB0, 0xC0].map (fun b => AllocByte.init b none))) ∧
    (∃ mBwd : MemoryState,
      copyRangeComp sampleChunkMem0 ⟨1, 2⟩ ⟨1, 0⟩ 4 0 = .ok mBwd ∧
      readBytesComp mBwd ⟨1, 0⟩ 4 0 =
        .ok ([0x30, 0x40, 0x50, 0x60].map (fun b => AllocByte.init b none)) ∧
      readBytesComp mBwd ⟨1, 8⟩ 4 0 =
        .ok ([0x90, 0xA0, 0xB0, 0xC0].map (fun b => AllocByte.init b none))) ∧
    (∃ mFill : MemoryState,
      fillBytesComp sampleChunkMem0 ⟨1, 4⟩ 0xAB 4 2 = .ok mFill ∧
      readBytesComp mFill ⟨1, 4⟩ 4 2 =
        .ok (List.replicate 4 (AllocByte.init 0xAB none)) ∧
      readBytesComp mFill ⟨1, 6⟩ 1 0 = .ok [AllocByte.init 0xAB none] ∧
      readBytesComp mFill ⟨1, 0⟩ 4 2 =
        .ok ([0x10, 0x20, 0x30, 0x40].map (fun b => AllocByte.init b none))) :=
  ⟨⟨_, rfl, rfl, rfl, rfl⟩, ⟨_, rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl, rfl, rfl,
   ⟨_, rfl, rfl, rfl⟩, ⟨_, rfl, rfl, rfl⟩, ⟨_, rfl, rfl, rfl, rfl⟩⟩

/-- Parametric `as_chunks` indexing and disjoint-chunk copy framing canary:
updating chunk `i₁` preserves any distinct chunk `i₂ ≠ i₁` and the remainder
slice `[q * N, len)`. -/
theorem canary_as_chunks_index_and_frame (m m' : MemoryState) (aid base : Nat)
    (len N i₁ i₂ j : Nat) (hN : 0 < N) (hi₁ : i₁ < HDiv.hDiv len N)
    (hi₂ : i₂ < HDiv.hDiv len N) (hne : i₁ ≠ i₂) (hj : j < N) (val : UInt8)
    (hFill : fillBytesComp m ⟨aid, base + i₁ * N⟩ val N 0 = .ok m') :
    i₁ * N + j < len ∧
    HDiv.hDiv (i₁ * N + j) N = i₁ ∧
    HMod.hMod (i₁ * N + j) N = j ∧
    len - HDiv.hDiv len N * N < N ∧
    readBytes m' ⟨aid, base + i₂ * N⟩ N 0 =
      readBytes m ⟨aid, base + i₂ * N⟩ N 0 ∧
    readBytes m' ⟨aid, base + HDiv.hDiv len N * N⟩
        (len - HDiv.hDiv len N * N) 0 =
      readBytes m ⟨aid, base + HDiv.hDiv len N * N⟩
        (len - HDiv.hDiv len N * N) 0 := by
  have hSound := fillBytesComp_sound m m' ⟨aid, base + i₁ * N⟩ val N 0 hN hFill
  have hDisjChunk :
      (!Nat.beq aid aid ||
        rangesDisjoint (base + i₁ * N) N (base + i₂ * N) N) = true := by
    rw [rangesDisjoint_of_chunk_ne base i₁ i₂ N hne]
    cases (!Nat.beq aid aid) <;> rfl
  have hDisjRem :
      (!Nat.beq aid aid ||
        rangesDisjoint (base + i₁ * N) N
          (base + HDiv.hDiv len N * N) (len - HDiv.hDiv len N * N)) = true := by
    rw [rangesDisjoint_chunk_remainder base i₁ N len hi₁]
    cases (!Nat.beq aid aid) <;> rfl
  have _ := hi₂
  refine ⟨chunk_elem_lt_len hi₁ hj, chunk_index_div i₁ j N hj,
    chunk_index_mod i₁ j N hj, chunk_remainder_len_lt len hN, ?_, ?_⟩
  · exact hSound.2.2.2 ⟨aid, base + i₂ * N⟩ N 0 hDisjChunk
  · exact hSound.2.2.2 ⟨aid, base + HDiv.hDiv len N * N⟩
      (len - HDiv.hDiv len N * N) 0 hDisjRem

/-- Adjacent `ByteRun` write splitting and list `as_chunks` indexing canary. -/
theorem canary_runs_split_and_list_chunks (m m' : MemoryState) (dst : MemPlace)
    (r1 r2 : List ByteRun) (alignLog2 align1 align2 : Nat)
    (hPos1 : 0 < runsByteLen r1) (hPos2 : 0 < runsByteLen r2)
    (hWrite : writeBytes m dst alignLog2 (flattenByteRuns (r1 ++ r2)) = .ok m')
    (hAlign1 : ∀ a, findAllocation dst.allocId m.allocations = some a →
      isAligned a dst.offset align1 = true)
    (hAlign2 : ∀ a, findAllocation dst.allocId m.allocations = some a →
      isAligned a (dst.offset + runsByteLen r1) align2 = true)
    (xs : List UInt8) (i j N : Nat) (hj : j < N) :
    readBytes m' dst (runsByteLen r1) align1 = .ok (flattenByteRuns r1) ∧
    readBytes m' ⟨dst.allocId, dst.offset + runsByteLen r1⟩ (runsByteLen r2)
        align2 = .ok (flattenByteRuns r2) ∧
    ((xs.drop (i * N)).take N)[j]? = xs[i * N + j]? ∧
    (xs.drop (HDiv.hDiv xs.length N * N)).length = HMod.hMod xs.length N := by
  have hSplit := writeBytes_runs_append_split m m' dst r1 r2 alignLog2 align1
    align2 hPos1 hPos2 hWrite hAlign1 hAlign2
  exact ⟨hSplit.1, hSplit.2, list_chunk_getElem? xs i j N hj,
    list_remainder_length xs N⟩

end Anneal.ByteArith

end
