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

public section

/-!
# Multi-Format Object Relocation Encoding & Patching
# (`Anneal.Backend.MiniMach.Reloc`)

Pass-1-pure (`prelude` + locked `Init.*` + `Anneal.InitLemmas`, zero `sorryAx`,
zero `._unsafe_rec`, zero `_sparseCasesOn`, axioms `⊆ {propext}`) verification
of object-file relocation range checking, two's-complement bitfield packing,
and disjoint byte-image patching across ELF64, Mach-O, and COFF:

1. **Multi-Format Relocation Taxonomy (`ObjFormat`, `RelocKind`):** Covers 11
   canonical relocations across ELF64 (`R_X86_64_PC32`, `R_AARCH64_CALL26`,
   `R_AARCH64_ADR_PREL_PG_HI21`, `R_RISCV_PCREL_HI20`, `R_RISCV_CALL_PLT`),
   Mach-O (`ARM64_RELOC_BRANCH26`, `X86_64_RELOC_BRANCH`, `ARM64_RELOC_PAGE21`),
   and COFF (`IMAGE_REL_AMD64_REL32`, `IMAGE_REL_ARM64_BRANCH26`,
   `IMAGE_REL_ARM64_PAGEBASE_REL21`).
2. **Signed Two's-Complement Bitfield Round-Trip (`SignedDelta`,
   `fitsSignedHalf`, `encodeTwosComp`, `decodeTwosComp`,
   `decode_encode_twosComp_roundtrip`):** Proves exact lossless encoding and
   decoding for every in-range signed offset (positive `[0, half)` and negative
   `[-half, -1]`) across arbitrary half-range `half > 0`, including 21-bit
   4096-byte page deltas (`pageDelta`) and 26-bit aligned branch targets.
3. **Disjoint Byte-Image Patching & Commutativity (`patchSlice`,
   `extractSlice`, `relocsDisjoint`, `patchSlice_preserves_outside`,
   `applyReloc_disjoint_commute`, `extractSlice_patchSlice_roundtrip`):**
   Proves that patching a relocation slot writes its exact little-endian bytes,
   preserves all bytes outside `[offset, offset + width)`, and commutes across
   any pair of disjoint relocation records.
-/

namespace Anneal.Backend.MiniMach

open Anneal.InitLemmas

/-! ## 1. Multi-Format Relocation Taxonomy -/

/-- Object container format (`3` constructors). -/
inductive ObjFormat where
  | elf64
  | macho
  | coff

/-- Canonical relocation kinds across ELF64, Mach-O, and COFF (`11`
constructors, `0` `_sparseCasesOn`). -/
inductive RelocKind where
  | elfX86Pc32
  | elfAarch64Call26
  | elfAarch64AdrPrelPgHi21
  | elfRiscvPcrelHi20
  | elfRiscvCallPlt
  | machoArm64Branch26
  | machoX86Branch
  | machoArm64Page21
  | coffAmd64Rel32
  | coffArm64Branch26
  | coffArm64PagebaseRel21

@[expose] def RelocKind.format : RelocKind → ObjFormat
  | .elfX86Pc32 => .elf64
  | .elfAarch64Call26 => .elf64
  | .elfAarch64AdrPrelPgHi21 => .elf64
  | .elfRiscvPcrelHi20 => .elf64
  | .elfRiscvCallPlt => .elf64
  | .machoArm64Branch26 => .macho
  | .machoX86Branch => .macho
  | .machoArm64Page21 => .macho
  | .coffAmd64Rel32 => .coff
  | .coffArm64Branch26 => .coff
  | .coffArm64PagebaseRel21 => .coff

/-- Patched byte width in the object image (`4` or `8` bytes). -/
@[expose] def RelocKind.patchWidthBytes : RelocKind → Nat
  | .elfX86Pc32 => 4
  | .elfAarch64Call26 => 4
  | .elfAarch64AdrPrelPgHi21 => 4
  | .elfRiscvPcrelHi20 => 4
  | .elfRiscvCallPlt => 8
  | .machoArm64Branch26 => 4
  | .machoX86Branch => 4
  | .machoArm64Page21 => 4
  | .coffAmd64Rel32 => 4
  | .coffArm64Branch26 => 4
  | .coffArm64PagebaseRel21 => 4

/-- Signed bitfield width of the encoded immediate. -/
@[expose] def RelocKind.bitWidth : RelocKind → Nat
  | .elfX86Pc32 => 32
  | .elfAarch64Call26 => 26
  | .elfAarch64AdrPrelPgHi21 => 21
  | .elfRiscvPcrelHi20 => 20
  | .elfRiscvCallPlt => 32
  | .machoArm64Branch26 => 26
  | .machoX86Branch => 32
  | .machoArm64Page21 => 21
  | .coffAmd64Rel32 => 32
  | .coffArm64Branch26 => 26
  | .coffArm64PagebaseRel21 => 21

/-- Half-range `2^(bits - 1)` for signed two's-complement range checks. -/
@[expose] def halfRange20 : Nat := 524288
@[expose] def halfRange21 : Nat := 1048576
@[expose] def halfRange26 : Nat := 33554432
@[expose] def halfRange32 : Nat := 2147483648

/-- Exact asymmetric `R_RISCV_CALL_PLT` (`auipc` + `jalr` signed `lo12`)
negative and positive magnitude ceilings:
`[-2^31 - 2048, +2^31 - 2049]` = `[-0x80000800, +0x7FFFF7FF]`. -/
@[expose] def riscvCallPltMinNeg : Nat := 2147485696
@[expose] def riscvCallPltMaxPos : Nat := 2147481599

/-- Symmetric two's-complement half-range `2^(bits - 1)` for symmetric
relocation kinds, returning `none` for `.elfRiscvCallPlt` whose `auipc` +
`jalr` range `[-0x80000800, +0x7FFFF7FF]` is asymmetric. -/
@[expose] def RelocKind.signedHalfRange : RelocKind → Option Nat
  | .elfX86Pc32 => some halfRange32
  | .elfAarch64Call26 => some halfRange26
  | .elfAarch64AdrPrelPgHi21 => some halfRange21
  | .elfRiscvPcrelHi20 => some halfRange20
  | .elfRiscvCallPlt => none
  | .machoArm64Branch26 => some halfRange26
  | .machoX86Branch => some halfRange32
  | .machoArm64Page21 => some halfRange21
  | .coffAmd64Rel32 => some halfRange32
  | .coffArm64Branch26 => some halfRange26
  | .coffArm64PagebaseRel21 => some halfRange21

/-- Maximum negative magnitude accepted by `RelocKind`. -/
@[expose] def RelocKind.signedMinNegMag : RelocKind → Nat
  | .elfX86Pc32 => halfRange32
  | .elfAarch64Call26 => halfRange26
  | .elfAarch64AdrPrelPgHi21 => halfRange21
  | .elfRiscvPcrelHi20 => halfRange20
  | .elfRiscvCallPlt => riscvCallPltMinNeg
  | .machoArm64Branch26 => halfRange26
  | .machoX86Branch => halfRange32
  | .machoArm64Page21 => halfRange21
  | .coffAmd64Rel32 => halfRange32
  | .coffArm64Branch26 => halfRange26
  | .coffArm64PagebaseRel21 => halfRange21

/-- Maximum positive magnitude accepted by `RelocKind`. -/
@[expose] def RelocKind.signedMaxPosMag : RelocKind → Nat
  | .elfX86Pc32 => halfRange32 - 1
  | .elfAarch64Call26 => halfRange26 - 1
  | .elfAarch64AdrPrelPgHi21 => halfRange21 - 1
  | .elfRiscvPcrelHi20 => halfRange20 - 1
  | .elfRiscvCallPlt => riscvCallPltMaxPos
  | .machoArm64Branch26 => halfRange26 - 1
  | .machoX86Branch => halfRange32 - 1
  | .machoArm64Page21 => halfRange21 - 1
  | .coffAmd64Rel32 => halfRange32 - 1
  | .coffArm64Branch26 => halfRange26 - 1
  | .coffArm64PagebaseRel21 => halfRange21 - 1

/-! ## 2. Signed Delta & Two's-Complement Round-Trip -/

/-- Canonical signed delta representation:
- `isNeg = false, mag = m` represents `+m` (`m ≥ 0`),
- `isNeg = true, mag = m` represents `-m` (canonical when `0 < m`). -/
structure SignedDelta where
  isNeg : Bool
  mag : Nat

/-- Computes exact signed difference `tgt - src`. -/
@[expose] def signedSub (tgt src : Nat) : SignedDelta :=
  match Nat.ble src tgt with
  | true => { isNeg := false, mag := tgt - src }
  | false => { isNeg := true, mag := src - tgt }

/-- Unit expected by `fitsRelocKind` for each `RelocKind`:
- `bytes`: signed byte displacement (`signedSub tgt src`)
- `words4`: signed 4-byte instruction-word offset (`branch26Delta src tgt`)
- `pages4096`: signed 4096-byte page difference (`pageDelta src tgt`)
- `riscvHi20`: signed 20-bit upper immediate rounded with `+0x800`
  (`riscvHi20Delta src tgt`). -/
inductive RelocUnit where
  | bytes
  | words4
  | pages4096
  | riscvHi20

/-- Expected unit of `SignedDelta` for `fitsRelocKind`. -/
@[expose] def RelocKind.unit : RelocKind → RelocUnit
  | .elfX86Pc32 => .bytes
  | .elfAarch64Call26 => .words4
  | .elfAarch64AdrPrelPgHi21 => .pages4096
  | .elfRiscvPcrelHi20 => .riscvHi20
  | .elfRiscvCallPlt => .bytes
  | .machoArm64Branch26 => .words4
  | .machoX86Branch => .bytes
  | .machoArm64Page21 => .pages4096
  | .coffAmd64Rel32 => .bytes
  | .coffArm64Branch26 => .words4
  | .coffArm64PagebaseRel21 => .pages4096

/-- Computes exact 4096-byte page delta `floor(tgt/4096) - floor(src/4096)` for
AArch64 ADRP / Mach-O `PAGE21` / COFF `PAGEBASE_REL21` relocations. -/
@[expose] def pageDelta (srcAddr tgtAddr : Nat) : SignedDelta :=
  signedSub (Nat.div tgtAddr 4096) (Nat.div srcAddr 4096)

/-- Computes the 4-byte instruction-word displacement `(tgtAddr - srcAddr) / 4`
for `R_AARCH64_CALL26` / `ARM64_RELOC_BRANCH26` / `IMAGE_REL_ARM64_BRANCH26`,
returning `none` when `tgtAddr - srcAddr` is not 4-byte aligned. -/
@[expose] def branch26Delta (srcAddr tgtAddr : Nat) : Option SignedDelta :=
  let d := signedSub tgtAddr srcAddr
  if Nat.beq (Nat.mod d.mag 4) 0 then
    let q := Nat.div d.mag 4
    if Nat.beq q 0 then some { isNeg := false, mag := 0 }
    else some { isNeg := d.isNeg, mag := q }
  else none

/-- Computes the RISC-V `R_RISCV_PCREL_HI20` 20-bit upper immediate
`floor((tgt - src + 0x800) / 4096)` accounting for signed 12-bit `lo12`
`[-2048, +2047]` rounding (`+0x800` carry). -/
@[expose] def riscvHi20Delta (srcAddr tgtAddr : Nat) : SignedDelta :=
  let d := signedSub tgtAddr srcAddr
  match d.isNeg with
  | false => { isNeg := false, mag := Nat.div (d.mag + 2048) 4096 }
  | true =>
    if Nat.ble d.mag 2048 then { isNeg := false, mag := 0 }
    else { isNeg := true, mag := Nat.div (d.mag + 2047) 4096 }

/-- Checks whether `d` fits in signed two's-complement range `[-half, half - 1]`
and has canonical non-zero magnitude when negative. -/
@[expose] def fitsSignedHalf (half : Nat) (d : SignedDelta) : Bool :=
  match d.isNeg with
  | false => Nat.blt d.mag half
  | true => Nat.blt 0 d.mag && Nat.ble d.mag half

/-- Checks whether `d` lies in asymmetric signed bounds `[-minNeg, +maxPos]`
and has canonical non-zero magnitude when negative. -/
@[expose] def fitsSignedBounds (minNeg maxPos : Nat) (d : SignedDelta) : Bool :=
  match d.isNeg with
  | false => Nat.ble d.mag maxPos
  | true => Nat.blt 0 d.mag && Nat.ble d.mag minNeg

/-- Exact asymmetric range checker specialized to `RelocKind` in the unit given
by `k.unit`: raw bytes for `elfX86Pc32`/`machoX86Branch`/`coffAmd64Rel32`/
`elfRiscvCallPlt` (`[-2^31 - 2048, +2^31 - 2049]`), 4-byte words
(`branch26Delta`) for `*Call26`/`*Branch26`, 4096-byte pages (`pageDelta`) for
`*Page21`/`*AdrPrelPgHi21`, and `+0x800`-rounded 20-bit upper immediates
(`riscvHi20Delta`) for `elfRiscvPcrelHi20`. -/
@[expose] def fitsRelocKind (k : RelocKind) (d : SignedDelta) : Bool :=
  fitsSignedBounds k.signedMinNegMag k.signedMaxPosMag d

private theorem nat_blt_eq_ble_pred (a n : Nat) (hPos : 0 < n) :
    Nat.blt a n = Nat.ble a (n - 1) := by
  cases h : Nat.blt a n with
  | true =>
    have hLt : a < n := (nat_blt_iff a n).1 h
    have hLe : a ≤ n - 1 := by
      have hS : a + 1 ≤ (n - 1) + 1 := by
        rw [Nat.sub_add_cancel hPos]
        exact hLt
      exact Nat.le_of_add_le_add_right hS
    exact Eq.symm ((nat_ble_iff a (n - 1)).2 hLe)
  | false =>
    have hGe : n ≤ a := (nat_blt_false_iff a n).1 h
    have hGt : n - 1 < a := by
      have hLtN : n - 1 < n := by
        have hEq : (n - 1) + 1 = n := Nat.sub_add_cancel hPos
        rw [← hEq]
        exact Nat.lt_succ_self (n - 1)
      exact Nat.lt_of_lt_of_le hLtN hGe
    exact Eq.symm ((nat_ble_false_iff a (n - 1)).2 hGt)

private theorem fitsSignedHalf_eq_fitsBounds_of_pos (half : Nat)
    (hPos : 0 < half) (d : SignedDelta) :
    fitsSignedHalf half d = fitsSignedBounds half (half - 1) d := by
  cases d with
  | mk isNeg mag =>
    cases isNeg with
    | true => rfl
    | false => exact nat_blt_eq_ble_pred mag half hPos

/-- Every symmetric relocation kind with `k.signedHalfRange = some half`
satisfies `fitsSignedHalf half d = fitsRelocKind k d` identically. -/
theorem fitsSignedHalf_eq_fitsRelocKind (k : RelocKind) (half : Nat)
    (d : SignedDelta) (h : k.signedHalfRange = some half) :
    fitsSignedHalf half d = fitsRelocKind k d := by
  cases k with
  | elfX86Pc32 =>
    cases h
    exact fitsSignedHalf_eq_fitsBounds_of_pos halfRange32
      ((nat_blt_iff 0 halfRange32).1 rfl) d
  | elfAarch64Call26 =>
    cases h
    exact fitsSignedHalf_eq_fitsBounds_of_pos halfRange26
      ((nat_blt_iff 0 halfRange26).1 rfl) d
  | elfAarch64AdrPrelPgHi21 =>
    cases h
    exact fitsSignedHalf_eq_fitsBounds_of_pos halfRange21
      ((nat_blt_iff 0 halfRange21).1 rfl) d
  | elfRiscvPcrelHi20 =>
    cases h
    exact fitsSignedHalf_eq_fitsBounds_of_pos halfRange20
      ((nat_blt_iff 0 halfRange20).1 rfl) d
  | elfRiscvCallPlt => nomatch h
  | machoArm64Branch26 =>
    cases h
    exact fitsSignedHalf_eq_fitsBounds_of_pos halfRange26
      ((nat_blt_iff 0 halfRange26).1 rfl) d
  | machoX86Branch =>
    cases h
    exact fitsSignedHalf_eq_fitsBounds_of_pos halfRange32
      ((nat_blt_iff 0 halfRange32).1 rfl) d
  | machoArm64Page21 =>
    cases h
    exact fitsSignedHalf_eq_fitsBounds_of_pos halfRange21
      ((nat_blt_iff 0 halfRange21).1 rfl) d
  | coffAmd64Rel32 =>
    cases h
    exact fitsSignedHalf_eq_fitsBounds_of_pos halfRange32
      ((nat_blt_iff 0 halfRange32).1 rfl) d
  | coffArm64Branch26 =>
    cases h
    exact fitsSignedHalf_eq_fitsBounds_of_pos halfRange26
      ((nat_blt_iff 0 halfRange26).1 rfl) d
  | coffArm64PagebaseRel21 =>
    cases h
    exact fitsSignedHalf_eq_fitsBounds_of_pos halfRange21
      ((nat_blt_iff 0 halfRange21).1 rfl) d

/-- Encodes an in-range `SignedDelta` into `[0, 2 * half)` two's complement. -/
@[expose] def encodeTwosComp (half : Nat) (d : SignedDelta) : Nat :=
  match d.isNeg with
  | false => d.mag
  | true => 2 * half - d.mag

/-- Decodes a raw `[0, 2 * half)` two's-complement word back to `SignedDelta`.
 -/
@[expose] def decodeTwosComp (half raw : Nat) : SignedDelta :=
  match Nat.blt raw half with
  | true => { isNeg := false, mag := raw }
  | false => { isNeg := true, mag := 2 * half - raw }

/-- **Lossless Two's-Complement Round-Trip
(`decode_encode_twosComp_roundtrip`):** For every `half : Nat` and every
`d : SignedDelta` passing `fitsSignedHalf half d = true`, decoding
`encodeTwosComp half d` recovers `d` identically (symbolic over arbitrary
`half`, covering 20/21/26/32-bit widths). -/
theorem decode_encode_twosComp_roundtrip (half : Nat) (d : SignedDelta)
    (hFit : fitsSignedHalf half d = true) :
    decodeTwosComp half (encodeTwosComp half d) = d := by
  cases d with
  | mk isNeg mag =>
    cases isNeg with
    | false =>
      dsimp only [fitsSignedHalf] at hFit
      dsimp only [encodeTwosComp, decodeTwosComp]
      rw [hFit]
    | true =>
      dsimp only [fitsSignedHalf] at hFit
      have hPos : 0 < mag := (nat_blt_iff 0 mag).1 (bool_and_left hFit)
      have hLe : mag ≤ half := (nat_ble_iff mag half).1 (bool_and_right hFit)
      have h2Half : 2 * half = half + half := Nat.two_mul half
      have hGeHalf : half ≤ 2 * half - mag := by
        have hAdd : half + mag ≤ 2 * half := by
          rw [h2Half]
          exact Nat.add_le_add_left hLe half
        have hMagLe2 : mag ≤ 2 * half :=
          Nat.le_trans hLe (by rw [h2Half]; exact Nat.le_add_left half half)
        have hStep : half + mag ≤ (2 * half - mag) + mag := by
          rw [Nat.sub_add_cancel hMagLe2]
          exact hAdd
        exact Nat.le_of_add_le_add_right hStep
      have hBltFalse : Nat.blt (2 * half - mag) half = false :=
        (nat_blt_false_iff (2 * half - mag) half).2 hGeHalf
      have hSubSub : 2 * half - (2 * half - mag) = mag := by
        have hMagLe2 : mag ≤ 2 * half :=
          Nat.le_trans hLe (by rw [h2Half]; exact Nat.le_add_left half half)
        have hSubLe : 2 * half - mag ≤ 2 * half := Nat.sub_le (2 * half) mag
        have hAdd : (2 * half - (2 * half - mag)) + (2 * half - mag) =
            mag + (2 * half - mag) := by
          rw [Nat.sub_add_cancel hSubLe, Nat.add_comm mag (2 * half - mag),
              Nat.sub_add_cancel hMagLe2]
        exact Nat.add_right_cancel hAdd
      have _ := hPos
      dsimp only [encodeTwosComp, decodeTwosComp]
      rw [hBltFalse, hSubSub]

/-! ## 3. Relocation Records, Disjointness, and Byte-Image Patching -/

/-- Single relocation patch record in an object section image. -/
structure RelocRecord where
  kind : RelocKind
  offset : Nat
  payload : Nat

/-- Checks whether `r`'s patched byte range `[r.offset, r.offset + width)` lies
within section length `imgLen`. -/
@[expose] def relocInBounds (imgLen : Nat) (r : RelocRecord) : Bool :=
  Nat.ble (r.offset + r.kind.patchWidthBytes) imgLen

/-- Checks whether two byte intervals `[o1, o1 + w1)` and `[o2, o2 + w2)` are
strictly disjoint. -/
@[expose] def intervalsDisjoint (o1 w1 o2 w2 : Nat) : Bool :=
  Nat.ble (o1 + w1) o2 || Nat.ble (o2 + w2) o1

@[expose] def relocsPairDisjoint (r1 r2 : RelocRecord) : Bool :=
  intervalsDisjoint r1.offset r1.kind.patchWidthBytes
    r2.offset r2.kind.patchWidthBytes

/-- Checks pairwise disjointness across a list of `RelocRecord`s (`0`
`._unsafe_rec`). -/
@[expose] def relocDisjointFromAll (r : RelocRecord) : List RelocRecord → Bool
  | [] => true
  | x :: rest => relocsPairDisjoint r x && relocDisjointFromAll r rest

@[expose] def relocsDisjoint : List RelocRecord → Bool
  | [] => true
  | r :: rest => relocDisjointFromAll r rest && relocsDisjoint rest

/-- Functional byte image `Nat → Nat`. -/
abbrev ByteImage := Nat → Nat

/-- Updates one byte at `addr` in `img`. -/
@[expose] def writeByte (img : ByteImage) (addr byteVal : Nat) : ByteImage :=
  fun i =>
    match Nat.beq i addr with
    | true => Nat.mod byteVal 256
    | false => img i

/-- Writes `w` little-endian bytes of `val` starting at `off` via structural
recursion on `w`. -/
@[expose] def patchSlice (img : ByteImage) (off : Nat) :
    Nat → Nat → ByteImage
  | 0, _ => img
  | w + 1, val =>
    patchSlice (writeByte img off (Nat.mod val 256)) (off + 1) w (Nat.div val 256)

/-- Reads `w` little-endian bytes starting at `off` via structural recursion. -/
@[expose] def extractSlice (img : ByteImage) (off : Nat) : Nat → Nat
  | 0 => 0
  | w + 1 =>
    Nat.mod (img off) 256 + 256 * extractSlice img (off + 1) w

/-- Applies a single `RelocRecord` to `img`. -/
@[expose] def applyReloc (img : ByteImage) (r : RelocRecord) : ByteImage :=
  patchSlice img r.offset r.kind.patchWidthBytes r.payload

/-- Applies a list of `RelocRecord`s sequentially via `List.foldl`. -/
@[expose] def applyRelocs (img : ByteImage) (rs : List RelocRecord) :
    ByteImage :=
  List.foldl applyReloc img rs

private theorem writeByte_other (img : ByteImage) {addr i : Nat}
    (hNe : i ≠ addr) (b : Nat) :
    writeByte img addr b i = img i := by
  dsimp only [writeByte]
  cases hEq : Nat.beq i addr with
  | false => rfl
  | true => exact False.elim (hNe (nat_eq_of_beq hEq))

private theorem writeByte_same (img : ByteImage) (addr b : Nat) :
    writeByte img addr b addr = Nat.mod b 256 := by
  dsimp only [writeByte]
  rw [nat_beq_refl]

/-- **Patch Non-Interference (`patchSlice_preserves_outside`):** Patching
`[off, off + w)` leaves every byte at `i < off` or `off + w ≤ i` unchanged. -/
theorem patchSlice_preserves_outside :
    ∀ (w : Nat) (img : ByteImage) (off val i : Nat),
      (i < off ∨ off + w ≤ i) →
      patchSlice img off w val i = img i
  | 0, _, _, _, _, _ => rfl
  | w + 1, img, off, val, i, hOut => by
    dsimp only [patchSlice]
    have hNe : i ≠ off := by
      cases hOut with
      | inl hLt =>
        intro hEq
        rw [hEq] at hLt
        exact Nat.lt_irrefl off hLt
      | inr hGe =>
        intro hEq
        rw [hEq] at hGe
        have hLt : off < off + (w + 1) := by
          rw [Nat.add_comm w 1, ← Nat.add_assoc]
          exact Nat.lt_of_lt_of_le (Nat.lt_succ_self off) (Nat.le_add_right _ _)
        exact Nat.lt_irrefl off (Nat.lt_of_lt_of_le hLt hGe)
    have hOutNext : i < off + 1 ∨ (off + 1) + w ≤ i := by
      cases hOut with
      | inl hLt => exact Or.inl (Nat.lt_trans hLt (Nat.lt_succ_self off))
      | inr hGe =>
        refine Or.inr ?_
        rw [Nat.add_assoc, Nat.add_comm 1 w]
        exact hGe
    rw [patchSlice_preserves_outside w _ (off + 1) (Nat.div val 256) i hOutNext,
        writeByte_other img hNe _]

/-- Computes `256^n` structurally (`0` `._unsafe_rec`). -/
@[expose] def pow256 : Nat → Nat
  | 0 => 1
  | n + 1 => 256 * pow256 n

private theorem pow256_pos : ∀ w, 0 < pow256 w
  | 0 => by decide
  | n + 1 => Nat.mul_pos (by decide : 0 < 256) (pow256_pos n)

/-- **Little-Endian Patch/Extract Round-Trip
(`extractSlice_patchSlice_roundtrip`):** Reading back `w` bytes from
`patchSlice img off w val` recovers `Nat.mod val (256^w)` identically. -/
theorem extractSlice_patchSlice_roundtrip :
    ∀ (w : Nat) (img : ByteImage) (off val : Nat),
      extractSlice (patchSlice img off w val) off w =
        Nat.mod val (pow256 w)
  | 0, _, _, val => by
    dsimp only [extractSlice, pow256]
    have hMod1 : Nat.mod val 1 = 0 := Nat.mod_one val
    exact Eq.symm hMod1
  | w + 1, img, off, val => by
    dsimp only [patchSlice, extractSlice, pow256]
    have hHead :
        patchSlice (writeByte img off (Nat.mod val 256)) (off + 1) w
          (Nat.div val 256) off = Nat.mod val 256 := by
      rw [patchSlice_preserves_outside w _ (off + 1) (Nat.div val 256) off
            (Or.inl (Nat.lt_succ_self off)),
          writeByte_same, nat_mod_mod]
    rw [hHead, nat_mod_mod,
        extractSlice_patchSlice_roundtrip w _ (off + 1) (Nat.div val 256)]
    have h256Pos : 0 < 256 := by decide
    have hPowPos : 0 < pow256 w := pow256_pos w
    have hDivEq :
        val = 256 * Nat.div val 256 + Nat.mod val 256 :=
      Eq.symm (nat_div_add_mod val 256)
    have hQ :
        Nat.div val 256 =
          pow256 w * Nat.div (Nat.div val 256) (pow256 w) +
            Nat.mod (Nat.div val 256) (pow256 w) :=
      Eq.symm (nat_div_add_mod (Nat.div val 256) (pow256 w))
    let q := Nat.div (Nat.div val 256) (pow256 w)
    let rLo := Nat.mod val 256
    let rHi := Nat.mod (Nat.div val 256) (pow256 w)
    have hDecomp : val = (rLo + 256 * rHi) + (256 * pow256 w) * q := by
      have hStep1 : val = 256 * (pow256 w * q + rHi) + rLo :=
        Eq.trans hDivEq (congrArg (fun x => 256 * x + rLo) hQ)
      have hStep2 :
          256 * (pow256 w * q + rHi) + rLo =
            (rLo + 256 * rHi) + (256 * pow256 w) * q := by
        rw [Nat.mul_add, ← Nat.mul_assoc, Nat.add_comm _ rLo,
            Nat.add_comm ((256 * pow256 w) * q) (256 * rHi), ← Nat.add_assoc]
      exact Eq.trans hStep1 hStep2
    have hRemLt : rLo + 256 * rHi < 256 * pow256 w := by
      have hMod1 : rLo < 256 := nat_mod_lt val h256Pos
      have hMod2 : rHi < pow256 w := nat_mod_lt (Nat.div val 256) hPowPos
      have hLe2 : rHi + 1 ≤ pow256 w := hMod2
      have hMul : 256 * rHi + 256 ≤ 256 * pow256 w := by
        rw [← Nat.mul_succ]
        exact Nat.mul_le_mul_left 256 hLe2
      rw [Nat.add_comm]
      exact Nat.lt_of_lt_of_le (Nat.add_lt_add_left hMod1 _) hMul
    have hModEq : Nat.mod val (256 * pow256 w) = rLo + 256 * rHi :=
      Eq.trans
        (congrArg (fun x => Nat.mod x (256 * pow256 w)) hDecomp)
        (Eq.trans
          (nat_add_mul_mod_self_left (rLo + 256 * rHi) (256 * pow256 w) q)
          (nat_mod_eq_of_lt hRemLt))
    exact Eq.symm hModEq

private theorem patchSlice_eq_of_in_range :
    ∀ (w : Nat) (img1 img2 : ByteImage) (off val i : Nat),
      off ≤ i → i < off + w →
      patchSlice img1 off w val i = patchSlice img2 off w val i
  | 0, _, _, off, _, i, hGe, hLt => by
    rw [Nat.add_zero] at hLt
    exact False.elim (Nat.lt_irrefl i (Nat.lt_of_lt_of_le hLt hGe))
  | w + 1, img1, img2, off, val, i, hGe, hLt => by
    dsimp only [patchSlice]
    cases Nat.eq_or_lt_of_le hGe with
    | inl hEq =>
      subst hEq
      rw [patchSlice_preserves_outside w _ (off + 1) _ off (Or.inl (Nat.lt_succ_self off)),
          patchSlice_preserves_outside w _ (off + 1) _ off (Or.inl (Nat.lt_succ_self off)),
          writeByte_same, writeByte_same]
    | inr hGt =>
      have hGeNext : off + 1 ≤ i := hGt
      have hLtNext : i < (off + 1) + w := by
        rw [Nat.add_assoc, Nat.add_comm 1 w]
        exact hLt
      exact patchSlice_eq_of_in_range w _ _ (off + 1) (Nat.div val 256) i
        hGeNext hLtNext

/-- **Disjoint Relocation Commutativity (`applyReloc_disjoint_commute`):**
Applying two disjoint `RelocRecord`s in either order produces the exact same
byte at every address `i`. -/
theorem applyReloc_disjoint_commute (img : ByteImage) (r1 r2 : RelocRecord)
    (hDisj : relocsPairDisjoint r1 r2 = true) (i : Nat) :
    applyReloc (applyReloc img r1) r2 i =
      applyReloc (applyReloc img r2) r1 i := by
  dsimp only [applyReloc]
  have hDisjOr := (bool_or_eq_true_iff _ _).1 hDisj
  -- Split whether `i` lies in `r1`'s interval or outside it.
  cases hLt1 : Nat.blt i r1.offset with
  | true =>
    have hiOut1 : i < r1.offset ∨ r1.offset + r1.kind.patchWidthBytes ≤ i :=
      Or.inl ((nat_blt_iff i r1.offset).1 hLt1)
    cases hLt2 : Nat.blt i r2.offset with
    | true =>
      have hiOut2 : i < r2.offset ∨ r2.offset + r2.kind.patchWidthBytes ≤ i :=
        Or.inl ((nat_blt_iff i r2.offset).1 hLt2)
      rw [patchSlice_preserves_outside _ _ _ _ i hiOut2,
          patchSlice_preserves_outside _ _ _ _ i hiOut1,
          patchSlice_preserves_outside _ _ _ _ i hiOut1,
          patchSlice_preserves_outside _ _ _ _ i hiOut2]
    | false =>
      have hGe2 : r2.offset ≤ i := (nat_blt_false_iff i r2.offset).1 hLt2
      cases hIn2 : Nat.blt i (r2.offset + r2.kind.patchWidthBytes) with
      | true =>
        rw [patchSlice_preserves_outside _ _ _ _ i hiOut1]
        exact patchSlice_eq_of_in_range _ _ _ _ _ i hGe2 ((nat_blt_iff _ _).1 hIn2)
      | false =>
        have hiOut2 : i < r2.offset ∨ r2.offset + r2.kind.patchWidthBytes ≤ i :=
          Or.inr ((nat_blt_false_iff _ _).1 hIn2)
        rw [patchSlice_preserves_outside _ _ _ _ i hiOut2,
            patchSlice_preserves_outside _ _ _ _ i hiOut1,
            patchSlice_preserves_outside _ _ _ _ i hiOut1,
            patchSlice_preserves_outside _ _ _ _ i hiOut2]
  | false =>
    have hGe1 : r1.offset ≤ i := (nat_blt_false_iff i r1.offset).1 hLt1
    cases hIn1 : Nat.blt i (r1.offset + r1.kind.patchWidthBytes) with
    | true =>
      have hLt1End : i < r1.offset + r1.kind.patchWidthBytes := (nat_blt_iff _ _).1 hIn1
      have hiOut2 : i < r2.offset ∨ r2.offset + r2.kind.patchWidthBytes ≤ i := by
        cases hDisjOr with
        | inl h12 =>
          exact Or.inl (Nat.lt_of_lt_of_le hLt1End ((nat_ble_iff _ _).1 h12))
        | inr h21 =>
          exact Or.inr (Nat.le_trans ((nat_ble_iff _ _).1 h21) hGe1)
      rw [patchSlice_preserves_outside _ _ _ _ i hiOut2]
      exact patchSlice_eq_of_in_range _ _ _ _ _ i hGe1 hLt1End
    | false =>
      have hiOut1 : i < r1.offset ∨ r1.offset + r1.kind.patchWidthBytes ≤ i :=
        Or.inr ((nat_blt_false_iff _ _).1 hIn1)
      cases hLt2 : Nat.blt i r2.offset with
      | true =>
        have hiOut2 : i < r2.offset ∨ r2.offset + r2.kind.patchWidthBytes ≤ i :=
          Or.inl ((nat_blt_iff i r2.offset).1 hLt2)
        rw [patchSlice_preserves_outside _ _ _ _ i hiOut2,
            patchSlice_preserves_outside _ _ _ _ i hiOut1,
            patchSlice_preserves_outside _ _ _ _ i hiOut1,
            patchSlice_preserves_outside _ _ _ _ i hiOut2]
      | false =>
        have hGe2 : r2.offset ≤ i := (nat_blt_false_iff i r2.offset).1 hLt2
        cases hIn2 : Nat.blt i (r2.offset + r2.kind.patchWidthBytes) with
        | true =>
          rw [patchSlice_preserves_outside _ _ _ _ i hiOut1]
          exact patchSlice_eq_of_in_range _ _ _ _ _ i hGe2 ((nat_blt_iff _ _).1 hIn2)
        | false =>
          have hiOut2 : i < r2.offset ∨ r2.offset + r2.kind.patchWidthBytes ≤ i :=
            Or.inr ((nat_blt_false_iff _ _).1 hIn2)
          rw [patchSlice_preserves_outside _ _ _ _ i hiOut2,
              patchSlice_preserves_outside _ _ _ _ i hiOut1,
              patchSlice_preserves_outside _ _ _ _ i hiOut1,
              patchSlice_preserves_outside _ _ _ _ i hiOut2]

end Anneal.Backend.MiniMach

end
