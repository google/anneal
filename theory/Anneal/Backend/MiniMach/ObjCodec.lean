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
public import Anneal.Backend.MiniMach.Core

public section

/-!
# Prefix-Free Instruction Stream Codec (`Anneal.Backend.MiniMach.ObjCodec`)

Pass-1-pure (`prelude` + locked `Init.*` + `Anneal.InitLemmas`, zero `sorryAx`,
zero `._unsafe_rec`, zero `_sparseCasesOn`, axioms `⊆ {propext}`) generic
prefix-free instruction stream encoder/decoder and concrete ISA instances:

1. **Generic Prefix-Free Codec (`IsaCodec`, `encodeOps`, `decodeOps`):**
   Parameterizes encoding and decoding over any `IsaSpec` satisfying
   `encodeOp_length = instSize`, `0 < (encodeOp op).length`, and prefix-free
   left invertibility `decodeOp (encodeOp op ++ rest) = some (op, rest)`.
2. **Exact Stream Round-Trip & Size Theorems (`encodeOps_len_eq_opsBytes`,
   `decodeOps_encodeOps_roundtrip`, `encodeBlocks_len_eq_totalBytes`):**
   Eliminates assembler/disassembler desynchronization by proving that every
   well-formed instruction stream decodes back to the exact source list and
   that emitted byte length matches `opsBytes` / `totalBytes` identically.
3. **Synthetic Length-Matched Model Codec Instances:**
   - `x86VarLenCodec` (`x86_64Isa`): synthetic variable-length model codec
     encoding logical registers and label IDs to match `x86_64Isa` byte lengths
     (`2`-byte short branches, `3`-byte ALU/mov/nop/ret, `5`-byte `jmp .long_`,
     `6`-byte `brIf .long_`) with a proved prefix-free inverse (not hardware
     x86-64 bitfields).
   - `aarch64FixedCodec` (`aarch64Isa`): synthetic length-matched model codec
     encoding logical registers and label IDs into `4`-byte instructions and
     `8`-byte `brIf .long_` sequences with a proved prefix-free inverse (not
     hardware AArch64 bitfields).
-/

namespace Anneal.Backend.MiniMach

open Anneal.InitLemmas

/-! ## 1. Generic Prefix-Free `IsaCodec` and Stream Round-Trip -/

/-- Well-formedness predicate lifted structurally over `List MachOp`. -/
@[expose] def AllWfOps (P : MachOp → Prop) : List MachOp → Prop
  | [] => True
  | op :: rest => P op ∧ AllWfOps P rest

/-- Well-formedness predicate lifted over `List MachBlock`. -/
@[expose] def AllWfBlocks (P : MachOp → Prop) : List MachBlock → Prop
  | [] => True
  | b :: rest => AllWfOps P b.ops ∧ AllWfBlocks P rest

/-- Prefix-free ISA instruction codec paired with exact byte-size and
non-emptiness proofs. -/
structure IsaCodec where
  isa : IsaSpec
  wfOp : MachOp → Prop
  encodeOp : MachOp → List Nat
  decodeOp : List Nat → Option (MachOp × List Nat)
  hLen : ∀ op, wfOp op → (encodeOp op).length = instSize isa op
  hNonEmpty : ∀ op, wfOp op → 0 < (encodeOp op).length
  hPrefixFree : ∀ op rest, wfOp op →
    decodeOp (encodeOp op ++ rest) = some (op, rest)

/-- Encodes an instruction list into a flat byte stream (`0` `._unsafe_rec`).
 -/
@[expose] def encodeOps (c : IsaCodec) : List MachOp → List Nat
  | [] => []
  | op :: rest => c.encodeOp op ++ encodeOps c rest

/-- Encodes all blocks in order into a flat byte stream. -/
@[expose] def encodeBlocks (c : IsaCodec) : List MachBlock → List Nat
  | [] => []
  | b :: rest => encodeOps c b.ops ++ encodeBlocks c rest

/-- Fuel-bounded total byte-stream decoder via `@Nat.rec` (`0` `._unsafe_rec`).
 -/
@[expose] def decodeOpsFuel (c : IsaCodec) (fuel : Nat) (bs : List Nat) :
    Option (List MachOp) :=
  @Nat.rec (fun _ => List Nat → Option (List MachOp))
    (fun cur =>
      match cur with
      | [] => some []
      | _ :: _ => none)
    (fun _ ih cur =>
      match cur with
      | [] => some []
      | b :: bs' =>
        match c.decodeOp (b :: bs') with
        | none => none
        | some (op, rest) =>
          match ih rest with
          | none => none
          | some ops => some (op :: ops))
    fuel bs

/-- Top-level total instruction-stream decoder using `bs.length` fuel. -/
@[expose] def decodeOps (c : IsaCodec) (bs : List Nat) :
    Option (List MachOp) :=
  decodeOpsFuel c bs.length bs

private theorem list_length_append {α : Type} :
    ∀ (xs ys : List α), (xs ++ ys).length = xs.length + ys.length
  | [], _ => by dsimp only [List.nil_append, List.length]; rw [Nat.zero_add]
  | _ :: xs, ys => by
    dsimp only [List.cons_append, List.length]
    rw [list_length_append xs ys, Nat.succ_add]

/-- **Layout-Size Agreement (`encodeOps_len_eq_opsBytes`):** Emitted byte
stream length matches `opsBytes c.isa ops` identically. -/
theorem encodeOps_len_eq_opsBytes (c : IsaCodec) :
    ∀ (ops : List MachOp),
      AllWfOps c.wfOp ops →
      (encodeOps c ops).length = opsBytes c.isa ops
  | [], _ => rfl
  | op :: rest, hWf => by
    dsimp only [encodeOps, opsBytes]
    rw [list_length_append, c.hLen op hWf.1,
        encodeOps_len_eq_opsBytes c rest hWf.2]

/-- **Program Layout-Size Agreement (`encodeBlocks_len_eq_totalBytes`):**
Total encoded program byte length matches `totalBytes c.isa blocks`. -/
theorem encodeBlocks_len_eq_totalBytes (c : IsaCodec) :
    ∀ (bs : List MachBlock),
      AllWfBlocks c.wfOp bs →
      (encodeBlocks c bs).length = totalBytes c.isa bs
  | [], _ => rfl
  | b :: rest, hWf => by
    dsimp only [encodeBlocks, totalBytes, blockBytes]
    rw [list_length_append, encodeOps_len_eq_opsBytes c b.ops hWf.1,
        encodeBlocks_len_eq_totalBytes c rest hWf.2]

/-- **Fuel-Indexed Stream Round-Trip (`decodeOpsFuel_encodeOps_roundtrip`):**
Any well-formed instruction sequence `ops` encoded with `encodeOps c` decodes
back to `some ops` whenever `fuel ≥ (encodeOps c ops).length`. -/
theorem decodeOpsFuel_encodeOps_roundtrip (c : IsaCodec) :
    ∀ (ops : List MachOp) (fuel : Nat),
      AllWfOps c.wfOp ops →
      (encodeOps c ops).length ≤ fuel →
      decodeOpsFuel c fuel (encodeOps c ops) = some ops
  | [], 0, _, _ => rfl
  | [], _ + 1, _, _ => rfl
  | op :: rest, 0, hWf, hFuel => by
    dsimp only [encodeOps] at hFuel
    rw [list_length_append] at hFuel
    have hPos : 0 < (c.encodeOp op).length + (encodeOps c rest).length :=
      Nat.lt_of_lt_of_le (c.hNonEmpty op hWf.1) (Nat.le_add_right _ _)
    exact False.elim (Nat.not_lt_zero _ (Nat.lt_of_lt_of_le hPos hFuel))
  | op :: rest, f + 1, hWf, hFuel => by
    have hPos := c.hNonEmpty op hWf.1
    cases hEnc : c.encodeOp op with
    | nil =>
      rw [hEnc] at hPos
      exact False.elim (Nat.not_lt_zero 0 hPos)
    | cons b0 bs0 =>
      have hDec := c.hPrefixFree op (encodeOps c rest) hWf.1
      rw [hEnc] at hDec
      dsimp only [List.cons_append] at hDec
      dsimp only [encodeOps]
      rw [hEnc]
      dsimp only [List.cons_append, decodeOpsFuel]
      rw [hDec]
      dsimp only
      have hFuelRest : (encodeOps c rest).length ≤ f := by
        dsimp only [encodeOps] at hFuel
        rw [hEnc, List.cons_append, List.length, list_length_append] at hFuel
        have hLe : (encodeOps c rest).length + 1 ≤
            (bs0.length + (encodeOps c rest).length) + 1 :=
          Nat.add_le_add_right (Nat.le_add_left _ _) 1
        exact Nat.le_of_succ_le_succ (Nat.le_trans hLe hFuel)
      change
        (match decodeOpsFuel c f (encodeOps c rest) with
         | none => none
         | some ops => some (op :: ops)) = some (op :: rest)
      rw [decodeOpsFuel_encodeOps_roundtrip c rest f hWf.2 hFuelRest]

/-- **Exact Assembler/Disassembler Round-Trip
(`decodeOps_encodeOps_roundtrip`):** For every well-formed instruction list
`ops`, `decodeOps c (encodeOps c ops) = some ops`. -/
theorem decodeOps_encodeOps_roundtrip (c : IsaCodec) (ops : List MachOp)
    (hWf : AllWfOps c.wfOp ops) :
    decodeOps c (encodeOps c ops) = some ops :=
  decodeOpsFuel_encodeOps_roundtrip c ops (encodeOps c ops).length hWf
    (Nat.le_refl _)

/-! ## 2. Concrete Variable-Length x86-64 Codec Instance -/

/-- Well-formedness bounds for compact x86-64 variable-length encoding. -/
@[expose] def x86WfOp : MachOp → Prop
  | .nop => True
  | .movImm d i => d < 16 ∧ i < 256
  | .addReg d l r => d < 16 ∧ l < 16 ∧ r < 16
  | .jmp tgt _ => tgt < 256
  | .brIf c tgt .short_ => c < 16 ∧ tgt < 16
  | .brIf c tgt .long_ => c < 16 ∧ tgt < 256
  | .ret src => src < 16

/-- Synthetic length-matched x86-64 model encoder mapping each `MachOp` to `2`
(`short_`), `3` (fixed), `5` (`jmp .long_`), or `6` (`brIf .long_`:
`[0x0F, 0x85, c, tgt, 0x00, 0x00]`) bytes carrying logical register/label IDs
with disjoint leading tags (length-matched to `x86_64Isa`, not raw hardware
`rel8`/`rel32` bitfields). -/
@[expose] def x86EncodeOp : MachOp → List Nat
  | .nop => [0x90, 0x00, 0x00]
  | .movImm d i => [0xB8, d, i]
  | .addReg d l r => [0x01, d * 16 + l, r]
  | .jmp tgt .short_ => [0xEB, tgt]
  | .jmp tgt .long_ => [0xE9, tgt, 0x00, 0x00, 0x00]
  | .brIf c tgt .short_ => [0x75, c * 16 + tgt]
  | .brIf c tgt .long_ => [0x0F, 0x85, c, tgt, 0x00, 0x00]
  | .ret src => [0xC3, src, 0x00]

/-- Prefix-free decoder matching `x86EncodeOp` (fails closed with `none` on
truncated or unrecognized byte prefixes; uses nested 2-branch `List` matches
and explicit `Nat.beq` dispatch for zero `_sparseCasesOn`). -/
@[expose] def x86DecodeOp : List Nat → Option (MachOp × List Nat)
  | [] => none
  | tag :: tail =>
    if Nat.beq tag 0x90 then
      match tail with
      | [] => none
      | b1 :: t1 =>
        match t1 with
        | [] => none
        | b2 :: rest =>
          if Nat.beq b1 0 && Nat.beq b2 0 then some (.nop, rest) else none
    else if Nat.beq tag 0xB8 then
      match tail with
      | [] => none
      | d :: t1 =>
        match t1 with
        | [] => none
        | i :: rest =>
          if Nat.blt d 16 && Nat.blt i 256 then some (.movImm d i, rest) else none
    else if Nat.beq tag 0x01 then
      match tail with
      | [] => none
      | dl :: t1 =>
        match t1 with
        | [] => none
        | r :: rest =>
          let d := Nat.div dl 16
          let l := Nat.mod dl 16
          if Nat.blt d 16 && Nat.blt r 16 then some (.addReg d l r, rest) else none
    else if Nat.beq tag 0xEB then
      match tail with
      | [] => none
      | tgt :: rest =>
        if Nat.blt tgt 256 then some (.jmp tgt .short_, rest) else none
    else if Nat.beq tag 0xE9 then
      match tail with
      | [] => none
      | tgt :: t1 =>
        match t1 with
        | [] => none
        | b2 :: t2 =>
          match t2 with
          | [] => none
          | b3 :: t3 =>
            match t3 with
            | [] => none
            | b4 :: rest =>
              if Nat.blt tgt 256 && Nat.beq b2 0 && Nat.beq b3 0 && Nat.beq b4 0 then
                some (.jmp tgt .long_, rest)
              else none
    else if Nat.beq tag 0x75 then
      match tail with
      | [] => none
      | ct :: rest =>
        let c := Nat.div ct 16
        let tgt := Nat.mod ct 16
        if Nat.blt c 16 then some (.brIf c tgt .short_, rest) else none
    else if Nat.beq tag 0x0F then
      match tail with
      | [] => none
      | b1 :: t1 =>
        match t1 with
        | [] => none
        | c :: t2 =>
          match t2 with
          | [] => none
          | tgt :: t3 =>
            match t3 with
            | [] => none
            | b4 :: t4 =>
              match t4 with
              | [] => none
              | b5 :: rest =>
                if Nat.beq b1 0x85 && Nat.blt c 16 && Nat.blt tgt 256 &&
                   Nat.beq b4 0 && Nat.beq b5 0 then
                  some (.brIf c tgt .long_, rest)
                else none
    else if Nat.beq tag 0xC3 then
      match tail with
      | [] => none
      | src :: t1 =>
        match t1 with
        | [] => none
        | b2 :: rest =>
          if Nat.blt src 16 && Nat.beq b2 0 then some (.ret src, rest) else none
    else none

private theorem pack16_div (hi lo : Nat) (hLo : lo < 16) :
    Nat.div (hi * 16 + lo) 16 = hi := by
  rw [Nat.add_comm, Nat.mul_comm hi 16,
      nat_add_mul_div_left lo hi (by decide : 0 < 16),
      nat_div_eq_of_lt hLo, Nat.zero_add]

private theorem pack16_mod (hi lo : Nat) (hLo : lo < 16) :
    Nat.mod (hi * 16 + lo) 16 = lo := by
  rw [Nat.add_comm, Nat.mul_comm hi 16, nat_add_mul_mod_self_left,
      nat_mod_eq_of_lt hLo]

theorem x86EncodeOp_len (op : MachOp) (_hWf : x86WfOp op) :
    (x86EncodeOp op).length = instSize x86_64Isa op := by
  cases op with
  | nop => rfl
  | movImm _ _ => rfl
  | addReg _ _ _ => rfl
  | jmp _ sz => cases sz <;> rfl
  | brIf _ _ sz => cases sz <;> rfl
  | ret _ => rfl

theorem x86EncodeOp_nonEmpty (op : MachOp) (_hWf : x86WfOp op) :
    0 < (x86EncodeOp op).length := by
  cases op with
  | nop => dsimp only [x86EncodeOp, List.length]; decide
  | movImm _ _ => dsimp only [x86EncodeOp, List.length]; decide
  | addReg _ _ _ => dsimp only [x86EncodeOp, List.length]; decide
  | jmp _ sz => cases sz <;> (dsimp only [x86EncodeOp, List.length]; decide)
  | brIf _ _ sz => cases sz <;> (dsimp only [x86EncodeOp, List.length]; decide)
  | ret _ => dsimp only [x86EncodeOp, List.length]; decide

theorem x86Decode_encode_prefixFree (op : MachOp) (rest : List Nat)
    (hWf : x86WfOp op) :
    x86DecodeOp (x86EncodeOp op ++ rest) = some (op, rest) := by
  cases op with
  | nop => rfl
  | movImm d i =>
    change (if Nat.blt d 16 && Nat.blt i 256 then some (MachOp.movImm d i, rest) else none) = _
    rw [(nat_blt_iff d 16).2 hWf.1, (nat_blt_iff i 256).2 hWf.2]
    rfl
  | addReg d l r =>
    change
      (if Nat.blt (Nat.div (d * 16 + l) 16) 16 && Nat.blt r 16 then
        some (MachOp.addReg (Nat.div (d * 16 + l) 16) (Nat.mod (d * 16 + l) 16) r, rest)
       else none) = _
    rw [pack16_div d l hWf.2.1, pack16_mod d l hWf.2.1,
        (nat_blt_iff d 16).2 hWf.1, (nat_blt_iff r 16).2 hWf.2.2]
    rfl
  | jmp tgt sz =>
    cases sz with
    | short_ =>
      change (if Nat.blt tgt 256 then some (MachOp.jmp tgt .short_, rest) else none) = _
      rw [(nat_blt_iff tgt 256).2 hWf]
      rfl
    | long_ =>
      change (if Nat.blt tgt 256 && true && true && true then
        some (MachOp.jmp tgt .long_, rest) else none) = _
      rw [(nat_blt_iff tgt 256).2 hWf]
      rfl
  | brIf c tgt sz =>
    cases sz with
    | short_ =>
      change
        (if Nat.blt (Nat.div (c * 16 + tgt) 16) 16 then
          some (MachOp.brIf (Nat.div (c * 16 + tgt) 16) (Nat.mod (c * 16 + tgt) 16) .short_, rest)
         else none) = _
      rw [pack16_div c tgt hWf.2, pack16_mod c tgt hWf.2,
          (nat_blt_iff c 16).2 hWf.1]
      rfl
    | long_ =>
      change (if true && Nat.blt c 16 && Nat.blt tgt 256 && true && true then
        some (MachOp.brIf c tgt .long_, rest) else none) = _
      rw [(nat_blt_iff c 16).2 hWf.1, (nat_blt_iff tgt 256).2 hWf.2]
      rfl
  | ret src =>
    change (if Nat.blt src 16 && true then some (MachOp.ret src, rest) else none) = _
    rw [(nat_blt_iff src 16).2 hWf]
    rfl

/-- Verified synthetic length-matched x86-64 model `IsaCodec` instance. -/
@[expose] def x86VarLenCodec : IsaCodec where
  isa := x86_64Isa
  wfOp := x86WfOp
  encodeOp := x86EncodeOp
  decodeOp := x86DecodeOp
  hLen := x86EncodeOp_len
  hNonEmpty := x86EncodeOp_nonEmpty
  hPrefixFree := x86Decode_encode_prefixFree

/-! ## 3. Concrete Fixed-Width 32-Bit RISC / AArch64 Codec Instance -/

/-- Well-formedness bounds for AArch64 4-byte / 8-byte encodings. -/
@[expose] def aarch64WfOp : MachOp → Prop
  | .nop => True
  | .movImm d i => d < 31 ∧ i < 256
  | .addReg d l r => d < 31 ∧ l < 31 ∧ r < 31
  | .jmp tgt _ => tgt < 256
  | .brIf c tgt _ => c < 31 ∧ tgt < 256
  | .ret src => src < 31

/-- Synthetic length-matched AArch64 model encoder mapping each `MachOp` to `4`
bytes (fixed, `jmp`, or `brIf .short_`) or `8` bytes (`brIf .long_`) carrying
logical register/label IDs with disjoint leading tags (not raw hardware AArch64
bitfields). -/
@[expose] def aarch64EncodeOp : MachOp → List Nat
  | .nop => [0x10, 0x00, 0x00, 0x00]
  | .movImm d i => [0x11, d, i, 0x00]
  | .addReg d l r => [0x12, d, l, r]
  | .jmp tgt .short_ => [0x14, tgt, 0x00, 0x00]
  | .jmp tgt .long_ => [0x15, tgt, 0x00, 0x00]
  | .brIf c tgt .short_ => [0x16, c, tgt, 0x00]
  | .brIf c tgt .long_ => [0x17, c, tgt, 0x00, 0x00, 0x00, 0x00, 0x00]
  | .ret src => [0x18, src, 0x00, 0x00]

/-- Prefix-free decoder matching `aarch64EncodeOp` (nested 2-branch `List`
matches and explicit `Nat.beq` dispatch for zero `_sparseCasesOn`). -/
@[expose] def aarch64DecodeOp : List Nat → Option (MachOp × List Nat)
  | [] => none
  | tag :: t0 =>
    match t0 with
    | [] => none
    | b1 :: t1 =>
      match t1 with
      | [] => none
      | b2 :: t2 =>
        match t2 with
        | [] => none
        | b3 :: rest4 =>
          if Nat.beq tag 0x10 then
            if Nat.beq b1 0 && Nat.beq b2 0 && Nat.beq b3 0 then
              some (.nop, rest4)
            else none
          else if Nat.beq tag 0x11 then
            if Nat.blt b1 31 && Nat.blt b2 256 && Nat.beq b3 0 then
              some (.movImm b1 b2, rest4)
            else none
          else if Nat.beq tag 0x12 then
            if Nat.blt b1 31 && Nat.blt b2 31 && Nat.blt b3 31 then
              some (.addReg b1 b2 b3, rest4)
            else none
          else if Nat.beq tag 0x14 then
            if Nat.blt b1 256 && Nat.beq b2 0 && Nat.beq b3 0 then
              some (.jmp b1 .short_, rest4)
            else none
          else if Nat.beq tag 0x15 then
            if Nat.blt b1 256 && Nat.beq b2 0 && Nat.beq b3 0 then
              some (.jmp b1 .long_, rest4)
            else none
          else if Nat.beq tag 0x16 then
            if Nat.blt b1 31 && Nat.blt b2 256 && Nat.beq b3 0 then
              some (.brIf b1 b2 .short_, rest4)
            else none
          else if Nat.beq tag 0x18 then
            if Nat.blt b1 31 && Nat.beq b2 0 && Nat.beq b3 0 then
              some (.ret b1, rest4)
            else none
          else if Nat.beq tag 0x17 then
            match rest4 with
            | [] => none
            | b4 :: t4 =>
              match t4 with
              | [] => none
              | b5 :: t5 =>
                match t5 with
                | [] => none
                | b6 :: t6 =>
                  match t6 with
                  | [] => none
                  | b7 :: rest8 =>
                    if Nat.beq b4 0 && Nat.beq b5 0 && Nat.beq b6 0 && Nat.beq b7 0 then
                      if Nat.blt b1 31 && Nat.blt b2 256 && Nat.beq b3 0 then
                        some (.brIf b1 b2 .long_, rest8)
                      else none
                    else none
          else none

theorem aarch64EncodeOp_len (op : MachOp) (_hWf : aarch64WfOp op) :
    (aarch64EncodeOp op).length = instSize aarch64Isa op := by
  cases op with
  | nop => rfl
  | movImm _ _ => rfl
  | addReg _ _ _ => rfl
  | jmp _ sz => cases sz <;> rfl
  | brIf _ _ sz => cases sz <;> rfl
  | ret _ => rfl

theorem aarch64EncodeOp_nonEmpty (op : MachOp) (_hWf : aarch64WfOp op) :
    0 < (aarch64EncodeOp op).length := by
  cases op with
  | nop => dsimp only [aarch64EncodeOp, List.length]; decide
  | movImm _ _ => dsimp only [aarch64EncodeOp, List.length]; decide
  | addReg _ _ _ => dsimp only [aarch64EncodeOp, List.length]; decide
  | jmp _ sz => cases sz <;> (dsimp only [aarch64EncodeOp, List.length]; decide)
  | brIf _ _ sz => cases sz <;> (dsimp only [aarch64EncodeOp, List.length]; decide)
  | ret _ => dsimp only [aarch64EncodeOp, List.length]; decide

theorem aarch64Decode_encode_prefixFree (op : MachOp) (rest : List Nat)
    (hWf : aarch64WfOp op) :
    aarch64DecodeOp (aarch64EncodeOp op ++ rest) = some (op, rest) := by
  cases op with
  | nop => rfl
  | movImm d i =>
    change (if Nat.blt d 31 && Nat.blt i 256 && true then
      some (MachOp.movImm d i, rest) else none) = _
    rw [(nat_blt_iff d 31).2 hWf.1, (nat_blt_iff i 256).2 hWf.2]
    rfl
  | addReg d l r =>
    change (if Nat.blt d 31 && Nat.blt l 31 && Nat.blt r 31 then
      some (MachOp.addReg d l r, rest) else none) = _
    rw [(nat_blt_iff d 31).2 hWf.1, (nat_blt_iff l 31).2 hWf.2.1,
        (nat_blt_iff r 31).2 hWf.2.2]
    rfl
  | jmp tgt sz =>
    cases sz with
    | short_ =>
      change (if Nat.blt tgt 256 && true && true then
        some (MachOp.jmp tgt .short_, rest) else none) = _
      rw [(nat_blt_iff tgt 256).2 hWf]
      rfl
    | long_ =>
      change (if Nat.blt tgt 256 && true && true then
        some (MachOp.jmp tgt .long_, rest) else none) = _
      rw [(nat_blt_iff tgt 256).2 hWf]
      rfl
  | brIf c tgt sz =>
    cases sz with
    | short_ =>
      change (if Nat.blt c 31 && Nat.blt tgt 256 && true then
        some (MachOp.brIf c tgt .short_, rest) else none) = _
      rw [(nat_blt_iff c 31).2 hWf.1, (nat_blt_iff tgt 256).2 hWf.2]
      rfl
    | long_ =>
      change (if Nat.blt c 31 && Nat.blt tgt 256 && true then
        some (MachOp.brIf c tgt .long_, rest) else none) = _
      rw [(nat_blt_iff c 31).2 hWf.1, (nat_blt_iff tgt 256).2 hWf.2]
      rfl
  | ret src =>
    change (if Nat.blt src 31 && true && true then
      some (MachOp.ret src, rest) else none) = _
    rw [(nat_blt_iff src 31).2 hWf]
    rfl

/-- Verified synthetic length-matched AArch64 model `IsaCodec` instance. -/
@[expose] def aarch64FixedCodec : IsaCodec where
  isa := aarch64Isa
  wfOp := aarch64WfOp
  encodeOp := aarch64EncodeOp
  decodeOp := aarch64DecodeOp
  hLen := aarch64EncodeOp_len
  hNonEmpty := aarch64EncodeOp_nonEmpty
  hPrefixFree := aarch64Decode_encode_prefixFree

end Anneal.Backend.MiniMach

end
