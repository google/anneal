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
public import Init.Data.List.Basic
public import Init.Data.Option.Basic
public import Anneal.InitLemmas

public section

/-!
# UTF-16 Code-Unit Modified UTF-8 (MUTF-8) Codec and Validator
(`Anneal.Ffi.Mutf8`)

Zero-TCB Pass-1 formalization of JNI / JVM Modified UTF-8 strictly over
**UTF-16 code units (`List UInt16`)** rather than Unicode scalar values:

1. **MUTF-8 byte DFA (`Mutf8State`, `mutf8Step`, `mutf8ValidBody`,
   `decodeMutf8Body`, `mutf8ValidCStr`):**
   - Universally proves position-independent rejection of interior `0x00` bytes
     (`mutf8ValidBody_rejects_interior_nul`) and rejection of any byte
     `≥ 0xF0` at any position covering raw 4-byte UTF-8 (`0xF0..0xF4`) and
     invalid bytes (`0xF5..0xFF`) (`mutf8ValidBody_rejects_ge_F0`,
     `mutf8ValidBody_rejects_four_byte_lead`);
   - Models the JVM Modified UTF-8 transitions accepting `U+0000` as
     `[0xC0, 0x80]`, all BMP code units (`U+0001..U+FFFF`), lone surrogates
     (`U+D800..U+DFFF`), and 6-byte CESU-8 surrogate pairs while rejecting
     overlong 2- and 3-byte encodings, stray continuation bytes (`0x80..0xBF`),
     and truncated sequences (exercised by concrete positive and negative
     canaries in `Anneal.Ffi.Canaries`; universal decode-to-encode canonicality
     is left for future work);
   - `mutf8ValidCStr` validates NUL-terminated C strings (`body ++ [0x00]`)
     suitable for `NewStringUTF`.
2. **Total encoder and universal round-trip (`encodeMutf8Unit`, `encodeMutf8`,
   `encodeMutf8CStr`):** Proves universally for **every** `us : List UInt16`
   (covering all `65,536` UTF-16 code units including `U+0000` and all `2,048`
   surrogates):
   - `decodeMutf8Body_encodeMutf8`: `decodeMutf8Body (encodeMutf8 us) = some us`
   - `mutf8ValidBody_encodeMutf8`: `mutf8ValidBody (encodeMutf8 us) = true`
   - `mutf8ValidCStr_encodeMutf8CStr`:
     `mutf8ValidCStr (encodeMutf8CStr us) = true`
   - `encodeMutf8_no_nul`: `(0 : UInt8) ∉ encodeMutf8 us`
   - `encodeMutf8_length_le`: `(encodeMutf8 us).length ≤ 3 * us.length`

Every recursive helper uses `List.foldl`/`List.foldr` (`0` `._unsafe_rec`),
exhaustive constructor matching (`0` `_sparseCasesOn`), and only `propext`.
-/

namespace Anneal.Ffi.Mutf8

open Anneal.InitLemmas

private abbrev leRfl {a b : Nat} (h : Nat.ble a b = true := by rfl) : a ≤ b :=
  (nat_ble_iff a b).mp h

private abbrev ltRfl {a b : Nat} (h : Nat.blt a b = true := by rfl) : a < b :=
  (nat_blt_iff a b).mp h

/-- Four-state DFA for UTF-16 code-unit Modified UTF-8 decoding. -/
inductive Mutf8State : Type where
  | ready : Mutf8State
  | need1 (lo hi acc : Nat) : Mutf8State
  | need2 (lo hi acc : Nat) : Mutf8State
  | err   : Mutf8State

/-- Return `true` iff `st` is `.ready` (exhaustive 4-arm match, `0`
`_sparseCasesOn`). -/
@[expose] def isReadyMutf8 : Mutf8State → Bool
  | .ready       => true
  | .need1 _ _ _ => false
  | .need2 _ _ _ => false
  | .err         => false

/-- Lead-byte transition for non-ASCII MUTF-8 bytes (`x ≥ 0x80`). -/
@[expose] def mutf8LeadStep (x : Nat) : Mutf8State :=
  match Nat.beq x 0xC0 with
  | true => .need1 0x80 0x80 0
  | false =>
    match Nat.ble 0xC2 x && Nat.ble x 0xDF with
    | true => .need1 0x80 0xBF (x - 0xC0)
    | false =>
      match Nat.beq x 0xE0 with
      | true => .need2 0xA0 0xBF 0
      | false =>
        match Nat.ble 0xE1 x && Nat.ble x 0xEF with
        | true => .need2 0x80 0xBF (x - 0xE0)
        | false => .err

/-- Single-byte transition of the UTF-16 code-unit MUTF-8 DFA. -/
@[expose] def mutf8Step (st : Mutf8State) (b : UInt8) :
    Mutf8State × Option UInt16 :=
  let x := b.toNat
  match st with
  | .ready =>
    match Nat.beq x 0 with
    | true => (.err, none)
    | false =>
      match Nat.blt x 0x80 with
      | true => (.ready, some (UInt16.ofNat x))
      | false => (mutf8LeadStep x, none)
  | .need1 lo hi acc =>
    match Nat.ble lo x && Nat.ble x hi with
    | true => (.ready, some (UInt16.ofNat (acc * 64 + (x - 0x80))))
    | false => (.err, none)
  | .need2 lo hi acc =>
    match Nat.ble lo x && Nat.ble x hi with
    | true => (.need1 0x80 0xBF (acc * 64 + (x - 0x80)), none)
    | false => (.err, none)
  | .err => (.err, none)

/-- Run the MUTF-8 state transition across `bs` (`List.foldl`, `0`
`._unsafe_rec`). -/
@[expose] def runMutf8State (st : Mutf8State) (bs : List UInt8) : Mutf8State :=
  bs.foldl (fun s b => (mutf8Step s b).1) st

/-- Return `true` iff `bs` is a valid non-NUL-terminated MUTF-8 byte sequence.
-/
@[expose] def mutf8ValidBody (bs : List UInt8) : Bool :=
  isReadyMutf8 (runMutf8State .ready bs)

/-- Run the MUTF-8 decoder accumulating emitted `UInt16` code units in reverse
order (`List.foldl`, `0` `._unsafe_rec`). -/
@[expose] def runDecodeMutf8 (st : Mutf8State) (revOut : List UInt16)
    (bs : List UInt8) : Mutf8State × List UInt16 :=
  bs.foldl
    (fun p b =>
      let r := mutf8Step p.1 b
      match r.2 with
      | none => (r.1, p.2)
      | some u => (r.1, u :: p.2))
    (st, revOut)

/-- Decode a non-NUL-terminated MUTF-8 byte slice into UTF-16 code units, or
`none` if invalid (exhaustive 4-arm match, `0` `_sparseCasesOn`). -/
@[expose] def decodeMutf8Body (bs : List UInt8) : Option (List UInt16) :=
  let r := runDecodeMutf8 .ready [] bs
  match r.1 with
  | .ready       => some r.2.reverse
  | .need1 _ _ _ => none
  | .need2 _ _ _ => none
  | .err         => none

/-- Strip a single trailing `0x00` terminator, returning `none` if `bs` is
empty or does not end with `0x00`. -/
@[expose] def stripTrailingNul (bs : List UInt8) : Option (List UInt8) :=
  match bs.reverse with
  | [] => none
  | last :: revInit =>
    match Nat.beq last.toNat 0 with
    | true => some revInit.reverse
    | false => none

/-- Validate a NUL-terminated C string for JNI `NewStringUTF`: must end with
a single trailing `0x00`, and the preceding payload must satisfy
`mutf8ValidBody` (ruling out any interior `0x00`). -/
@[expose] def mutf8ValidCStr (bs : List UInt8) : Bool :=
  match stripTrailingNul bs with
  | none => false
  | some body => mutf8ValidBody body

/-- Encode one UTF-16 code unit `u : UInt16` into `1..3` MUTF-8 bytes. -/
@[expose] def encodeMutf8Unit (u : UInt16) : List UInt8 :=
  let n := u.toNat
  match Nat.beq n 0 with
  | true => [UInt8.ofNat 0xC0, UInt8.ofNat 0x80]
  | false =>
    match Nat.blt n 0x80 with
    | true => [UInt8.ofNat n]
    | false =>
      let hi1 := Nat.div n 64
      let bLast := UInt8.ofNat (0x80 + Nat.mod n 64)
      match Nat.blt n 0x800 with
      | true => [UInt8.ofNat (0xC0 + hi1), bLast]
      | false =>
        let hi2 := Nat.div hi1 64
        let bMid := UInt8.ofNat (0x80 + Nat.mod hi1 64)
        [UInt8.ofNat (0xE0 + hi2), bMid, bLast]

/-- Encode a sequence of UTF-16 code units into non-NUL-terminated MUTF-8
bytes (`List.foldr`, `0` `._unsafe_rec`). -/
@[expose] def encodeMutf8 (us : List UInt16) : List UInt8 :=
  us.foldr (fun u acc => encodeMutf8Unit u ++ acc) []

/-- Encode a sequence of UTF-16 code units into a NUL-terminated MUTF-8 C
string (`encodeMutf8 us ++ [0]`). -/
@[expose] def encodeMutf8CStr (us : List UInt16) : List UInt8 :=
  encodeMutf8 us ++ [0]

/-! ## Soundness, Round-Trip, and Adversarial Rejection Theorems -/

private theorem runDecodeMutf8_fst :
    ∀ (bs : List UInt8) (st : Mutf8State) (revOut : List UInt16),
      (runDecodeMutf8 st revOut bs).1 = runMutf8State st bs
  | [], _, _ => rfl
  | b :: rest, st, _ => by
    dsimp only [runDecodeMutf8, runMutf8State, List.foldl]
    cases (mutf8Step st b).2 <;>
      exact runDecodeMutf8_fst rest (mutf8Step st b).1 _

/-- `mutf8ValidBody bs` holds iff `decodeMutf8Body bs` succeeds. -/
theorem mutf8ValidBody_eq_isSome_decodeMutf8Body (bs : List UInt8) :
    mutf8ValidBody bs = (decodeMutf8Body bs).isSome := by
  dsimp only [mutf8ValidBody, decodeMutf8Body]
  rw [runDecodeMutf8_fst]
  cases runMutf8State .ready bs <;> rfl

private theorem runMutf8State_append :
    ∀ (xs ys : List UInt8) (st : Mutf8State),
      runMutf8State st (xs ++ ys) = runMutf8State (runMutf8State st xs) ys
  | [], _, _ => rfl
  | b :: xs, ys, st => runMutf8State_append xs ys (mutf8Step st b).1

private theorem runDecodeMutf8_append :
    ∀ (xs ys : List UInt8) (st : Mutf8State) (revOut : List UInt16),
      runDecodeMutf8 st revOut (xs ++ ys) =
        let m := runDecodeMutf8 st revOut xs
        runDecodeMutf8 m.1 m.2 ys
  | [], _, _, _ => rfl
  | b :: xs, ys, st, _ => by
    dsimp only [List.cons_append, runDecodeMutf8, List.foldl]
    cases (mutf8Step st b).2 <;>
      exact runDecodeMutf8_append xs ys (mutf8Step st b).1 _

private theorem runMutf8State_err :
    ∀ (bs : List UInt8), runMutf8State .err bs = .err
  | [] => rfl
  | _ :: rest => runMutf8State_err rest

private def Mutf8StateLoGe80 : Mutf8State → Prop
  | .ready         => True
  | .need1 lo _ _  => 0x80 ≤ lo
  | .need2 lo _ _  => 0x80 ≤ lo
  | .err           => True

private theorem mutf8LeadStep_loGe80 (x : Nat) :
    Mutf8StateLoGe80 (mutf8LeadStep x) := by
  dsimp only [mutf8LeadStep]
  cases Nat.beq x 0xC0 with
  | true => exact leRfl
  | false =>
    cases (Nat.ble 0xC2 x && Nat.ble x 0xDF) with
    | true => exact leRfl
    | false =>
      cases Nat.beq x 0xE0 with
      | true => exact leRfl
      | false =>
        cases (Nat.ble 0xE1 x && Nat.ble x 0xEF) with
        | true => exact leRfl
        | false => exact True.intro

private theorem mutf8Step_preserves_loGe80 (st : Mutf8State) (b : UInt8) :
    Mutf8StateLoGe80 (mutf8Step st b).1 := by
  cases st with
  | ready =>
    dsimp only [mutf8Step]
    cases Nat.beq b.toNat 0 with
    | true => exact True.intro
    | false =>
      cases Nat.blt b.toNat 0x80 with
      | true => exact True.intro
      | false => exact mutf8LeadStep_loGe80 b.toNat
  | need1 lo hi acc =>
    dsimp only [mutf8Step]
    cases (Nat.ble lo b.toNat && Nat.ble b.toNat hi) <;> exact True.intro
  | need2 lo hi acc =>
    dsimp only [mutf8Step]
    cases (Nat.ble lo b.toNat && Nat.ble b.toNat hi) with
    | true => exact leRfl
    | false => exact True.intro
  | err => exact True.intro

private theorem runMutf8State_preserves_loGe80 :
    ∀ (bs : List UInt8) (st : Mutf8State),
      Mutf8StateLoGe80 st → Mutf8StateLoGe80 (runMutf8State st bs)
  | [], _, h => h
  | b :: rest, st, _ =>
    runMutf8State_preserves_loGe80 rest (mutf8Step st b).1
      (mutf8Step_preserves_loGe80 st b)

private theorem mutf8Step_nul_of_loGe80 {st : Mutf8State}
    (hLo : Mutf8StateLoGe80 st) :
    (mutf8Step st (0 : UInt8)).1 = .err := by
  have hZ : (0 : UInt8).toNat = 0 := rfl
  cases st with
  | ready => rfl
  | need1 lo hi acc =>
    dsimp only [mutf8Step]
    have hPos : 0 < lo := Nat.lt_of_lt_of_le (ltRfl : 0 < 0x80) hLo
    have hBle : Nat.ble lo 0 = false := by
      cases hB : Nat.ble lo 0 with
      | false => rfl
      | true =>
        have hLe := (nat_ble_iff lo 0).1 hB
        exact False.elim (Nat.not_lt_of_ge hLe hPos)
    rw [hZ, hBle]
    rfl
  | need2 lo hi acc =>
    dsimp only [mutf8Step]
    have hPos : 0 < lo := Nat.lt_of_lt_of_le (ltRfl : 0 < 0x80) hLo
    have hBle : Nat.ble lo 0 = false := by
      cases hB : Nat.ble lo 0 with
      | false => rfl
      | true =>
        have hLe := (nat_ble_iff lo 0).1 hB
        exact False.elim (Nat.not_lt_of_ge hLe hPos)
    rw [hZ, hBle]
    rfl
  | err => rfl

private theorem runMutf8State_eq_err_of_mem_nul :
    ∀ {bs : List UInt8} {st : Mutf8State},
      Mutf8StateLoGe80 st →
      (0 : UInt8) ∈ bs →
      runMutf8State st bs = .err
  | [], _, _, hMem => by cases hMem
  | b :: rest, st, hLo, hMem => by
    cases hMem with
    | head _ =>
      change runMutf8State (mutf8Step st (0 : UInt8)).1 rest = .err
      rw [mutf8Step_nul_of_loGe80 hLo]
      exact runMutf8State_err rest
    | tail _ hTl =>
      change runMutf8State (mutf8Step st b).1 rest = .err
      exact runMutf8State_eq_err_of_mem_nul
        (mutf8Step_preserves_loGe80 st b) hTl

/-- Any byte sequence containing an interior `0x00` byte is rejected by
`mutf8ValidBody`. -/
theorem mutf8ValidBody_rejects_interior_nul {bs : List UInt8}
    (hMem : (0 : UInt8) ∈ bs) :
    mutf8ValidBody bs = false := by
  dsimp only [mutf8ValidBody]
  rw [runMutf8State_eq_err_of_mem_nul (st := .ready) True.intro hMem]
  rfl

private theorem nat_ble_false_of_gt {a b : Nat} (h : b < a) :
    Nat.ble a b = false := by
  cases hB : Nat.ble a b with
  | false => rfl
  | true =>
    exact False.elim (Nat.not_lt_of_ge ((nat_ble_iff a b).1 hB) h)

private theorem nat_blt_false_of_ge {a b : Nat} (h : b ≤ a) :
    Nat.blt a b = false := by
  cases hB : Nat.blt a b with
  | false => rfl
  | true =>
    exact False.elim (Nat.not_lt_of_ge h ((nat_blt_iff a b).1 hB))

private theorem nat_beq_false_of_lt {a b : Nat} (h : a < b) :
    Nat.beq a b = false := by
  cases hB : Nat.beq a b with
  | false => rfl
  | true =>
    have hEq := (nat_beq_iff a b).1 hB
    rw [hEq] at h
    exact False.elim (Nat.lt_irrefl b h)

private theorem nat_beq_false_of_gt {a b : Nat} (h : b < a) :
    Nat.beq a b = false := by
  cases hB : Nat.beq a b with
  | false => rfl
  | true =>
    have hEq := (nat_beq_iff a b).1 hB
    rw [hEq] at h
    exact False.elim (Nat.lt_irrefl b h)

private theorem bool_and_tt : (true && true) = true := rfl
private theorem bool_and_tf : (true && false) = false := rfl
private theorem bool_and_ff : (false && false) = false := rfl

/-- Any byte sequence beginning with a raw 4-byte UTF-8 or invalid lead byte
(`0xF0..0xFF`) is rejected by `mutf8ValidBody`. -/
theorem mutf8ValidBody_rejects_four_byte_lead (b : UInt8) (rest : List UInt8)
    (hGe : 0xF0 ≤ b.toNat) :
    mutf8ValidBody (b :: rest) = false := by
  change isReadyMutf8 (runMutf8State (mutf8Step .ready b).1 rest) = false
  dsimp only [mutf8Step, mutf8LeadStep]
  have hNe0 : Nat.beq b.toNat 0 = false :=
    nat_beq_false_of_gt (Nat.lt_of_lt_of_le (ltRfl : 0 < 0xF0) hGe)
  have hGe80 : Nat.blt b.toNat 0x80 = false :=
    nat_blt_false_of_ge (Nat.le_trans (leRfl : 0x80 ≤ 0xF0) hGe)
  have hNeC0 : Nat.beq b.toNat 0xC0 = false :=
    nat_beq_false_of_gt (Nat.lt_of_lt_of_le (ltRfl : 0xC0 < 0xF0) hGe)
  have hGtDF : Nat.ble b.toNat 0xDF = false :=
    nat_ble_false_of_gt (Nat.lt_of_lt_of_le (ltRfl : 0xDF < 0xF0) hGe)
  have hNeE0 : Nat.beq b.toNat 0xE0 = false :=
    nat_beq_false_of_gt (Nat.lt_of_lt_of_le (ltRfl : 0xE0 < 0xF0) hGe)
  have hGtEF : Nat.ble b.toNat 0xEF = false :=
    nat_ble_false_of_gt (Nat.lt_of_lt_of_le (ltRfl : 0xEF < 0xF0) hGe)
  rw [hNe0]; dsimp only
  rw [hGe80]; dsimp only
  rw [hNeC0]; dsimp only
  rw [hGtDF]
  cases hC2 : Nat.ble 0xC2 b.toNat with
  | true =>
    rw [bool_and_tf]; dsimp only
    rw [hNeE0]; dsimp only
    rw [hGtEF]
    cases hE1 : Nat.ble 0xE1 b.toNat with
    | true =>
      rw [bool_and_tf]; dsimp only
      rw [runMutf8State_err]
      rfl
    | false =>
      rw [bool_and_ff]; dsimp only
      rw [runMutf8State_err]
      rfl
  | false =>
    rw [bool_and_ff]; dsimp only
    rw [hNeE0]; dsimp only
    rw [hGtEF]
    cases hE1 : Nat.ble 0xE1 b.toNat with
    | true =>
      rw [bool_and_tf]; dsimp only
      rw [runMutf8State_err]
      rfl
    | false =>
      rw [bool_and_ff]; dsimp only
      rw [runMutf8State_err]
      rfl

/-- State invariant: every pending continuation state caps `hi ≤ 0xBF`. -/
private def Mutf8StateHiLeBF : Mutf8State → Prop
  | .ready        => True
  | .need1 _ hi _ => hi ≤ 0xBF
  | .need2 _ hi _ => hi ≤ 0xBF
  | .err          => True

private theorem mutf8LeadStep_hiLeBF (n : Nat) :
    Mutf8StateHiLeBF (mutf8LeadStep n) := by
  dsimp only [mutf8LeadStep]
  cases Nat.beq n 0xC0 with
  | true => exact (leRfl : 0x80 ≤ 0xBF)
  | false =>
    dsimp only
    cases (Nat.ble 0xC2 n && Nat.ble n 0xDF) with
    | true => exact leRfl
    | false =>
      dsimp only
      cases Nat.beq n 0xE0 with
      | true => exact leRfl
      | false =>
        dsimp only
        cases (Nat.ble 0xE1 n && Nat.ble n 0xEF) with
        | true => exact leRfl
        | false => exact True.intro

private theorem mutf8Step_preserves_hiLeBF (st : Mutf8State) (b : UInt8) :
    Mutf8StateHiLeBF (mutf8Step st b).1 := by
  cases st with
  | ready =>
    dsimp only [mutf8Step]
    cases Nat.beq b.toNat 0 with
    | true => exact True.intro
    | false =>
      dsimp only
      cases Nat.blt b.toNat 0x80 with
      | true => exact True.intro
      | false => exact mutf8LeadStep_hiLeBF b.toNat
  | need1 lo hi acc =>
    dsimp only [mutf8Step]
    cases (Nat.ble lo b.toNat && Nat.ble b.toNat hi) <;> exact True.intro
  | need2 lo hi acc =>
    dsimp only [mutf8Step]
    cases (Nat.ble lo b.toNat && Nat.ble b.toNat hi) with
    | true => exact leRfl
    | false => exact True.intro
  | err => exact True.intro

private theorem mutf8Step_ge_F0_of_hiLeBF {st : Mutf8State} {b : UInt8}
    (hHi : Mutf8StateHiLeBF st) (hGe : 0xF0 ≤ b.toNat) :
    (mutf8Step st b).1 = .err := by
  cases st with
  | ready =>
    dsimp only [mutf8Step, mutf8LeadStep]
    have hNe0 : Nat.beq b.toNat 0 = false :=
      nat_beq_false_of_gt (Nat.lt_of_lt_of_le (ltRfl : 0 < 0xF0) hGe)
    have hGe80 : Nat.blt b.toNat 0x80 = false :=
      nat_blt_false_of_ge (Nat.le_trans (leRfl : 0x80 ≤ 0xF0) hGe)
    have hNeC0 : Nat.beq b.toNat 0xC0 = false :=
      nat_beq_false_of_gt (Nat.lt_of_lt_of_le (ltRfl : 0xC0 < 0xF0) hGe)
    have hGtDF : Nat.ble b.toNat 0xDF = false :=
      nat_ble_false_of_gt (Nat.lt_of_lt_of_le (ltRfl : 0xDF < 0xF0) hGe)
    have hNeE0 : Nat.beq b.toNat 0xE0 = false :=
      nat_beq_false_of_gt (Nat.lt_of_lt_of_le (ltRfl : 0xE0 < 0xF0) hGe)
    have hGtEF : Nat.ble b.toNat 0xEF = false :=
      nat_ble_false_of_gt (Nat.lt_of_lt_of_le (ltRfl : 0xEF < 0xF0) hGe)
    rw [hNe0]; dsimp only
    rw [hGe80]; dsimp only
    rw [hNeC0]; dsimp only
    rw [hGtDF]
    cases Nat.ble 0xC2 b.toNat with
    | true =>
      rw [bool_and_tf]; dsimp only
      rw [hNeE0]; dsimp only
      rw [hGtEF]
      cases Nat.ble 0xE1 b.toNat with
      | true => rw [bool_and_tf]
      | false => rw [bool_and_ff]
    | false =>
      rw [bool_and_ff]; dsimp only
      rw [hNeE0]; dsimp only
      rw [hGtEF]
      cases Nat.ble 0xE1 b.toNat with
      | true => rw [bool_and_tf]
      | false => rw [bool_and_ff]
  | need1 lo hi acc =>
    dsimp only [mutf8Step]
    have hGtHi : Nat.ble b.toNat hi = false :=
      nat_ble_false_of_gt
        (Nat.lt_of_le_of_lt hHi (Nat.lt_of_lt_of_le (ltRfl : 0xBF < 0xF0) hGe))
    rw [hGtHi]
    cases Nat.ble lo b.toNat <;> rfl
  | need2 lo hi acc =>
    dsimp only [mutf8Step]
    have hGtHi : Nat.ble b.toNat hi = false :=
      nat_ble_false_of_gt
        (Nat.lt_of_le_of_lt hHi (Nat.lt_of_lt_of_le (ltRfl : 0xBF < 0xF0) hGe))
    rw [hGtHi]
    cases Nat.ble lo b.toNat <;> rfl
  | err => rfl

private theorem runMutf8State_eq_err_of_mem_ge_F0 {b0 : UInt8}
    (hGe : 0xF0 ≤ b0.toNat) :
    ∀ {bs : List UInt8} {st : Mutf8State},
      Mutf8StateHiLeBF st →
      b0 ∈ bs →
      runMutf8State st bs = .err
  | [], _, _, hMem => by cases hMem
  | b :: rest, st, hHi, hMem => by
    cases hMem with
    | head _ =>
      change runMutf8State (mutf8Step st b0).1 rest = .err
      rw [mutf8Step_ge_F0_of_hiLeBF hHi hGe]
      exact runMutf8State_err rest
    | tail _ hTl =>
      change runMutf8State (mutf8Step st b).1 rest = .err
      exact runMutf8State_eq_err_of_mem_ge_F0 hGe
        (mutf8Step_preserves_hiLeBF st b) hTl

/-- Position-independent rejection of any raw 4-byte UTF-8 or invalid byte
(`0xF0..0xFF`) appearing anywhere in `bs`. -/
theorem mutf8ValidBody_rejects_ge_F0 {bs : List UInt8} {b : UInt8}
    (hMem : b ∈ bs) (hGe : 0xF0 ≤ b.toNat) :
    mutf8ValidBody bs = false := by
  dsimp only [mutf8ValidBody]
  rw [runMutf8State_eq_err_of_mem_ge_F0 hGe (st := .ready) True.intro hMem]
  rfl

private theorem nat_div_ge_of_mul_le {a b k : Nat} (hb : 0 < b)
    (h : k * b ≤ a) : k ≤ Nat.div a b := by
  have hLt : k * b < (Nat.div a b + 1) * b := by
    have hMod : Nat.mod a b < b := Nat.mod_lt a hb
    have hEq : b * Nat.div a b + Nat.mod a b = a := Nat.div_add_mod a b
    rw [Nat.mul_comm b (Nat.div a b)] at hEq
    have h1 : Nat.div a b * b + Nat.mod a b < Nat.div a b * b + b :=
      Nat.add_lt_add_left hMod (Nat.div a b * b)
    rw [hEq] at h1
    have h2 : Nat.div a b * b + b = (Nat.div a b + 1) * b := by
      rw [Nat.add_mul, Nat.one_mul]
    rw [h2] at h1
    exact Nat.lt_of_le_of_lt h h1
  cases Nat.lt_or_ge (Nat.div a b) k with
  | inr hGe => exact hGe
  | inl hBad =>
    have hLe : (Nat.div a b + 1) * b ≤ k * b :=
      Nat.mul_le_mul_right b hBad
    exact False.elim (Nat.not_lt_of_ge hLe hLt)

private theorem nat_div_lt_of_lt_mul {a b k : Nat}
    (h : a < k * b) : Nat.div a b < k := by
  cases Nat.lt_or_ge (Nat.div a b) k with
  | inl hOk => exact hOk
  | inr hGe =>
    have hMul : k * b ≤ Nat.div a b * b := Nat.mul_le_mul_right b hGe
    have hEq : b * Nat.div a b + Nat.mod a b = a := Nat.div_add_mod a b
    rw [Nat.mul_comm b (Nat.div a b)] at hEq
    have hLeA : Nat.div a b * b ≤ Nat.div a b * b + Nat.mod a b :=
      Nat.le_add_right (Nat.div a b * b) (Nat.mod a b)
    rw [hEq] at hLeA
    exact False.elim (Nat.not_lt_of_ge (Nat.le_trans hMul hLeA) h)

private theorem nat_add_sub_cancel_left' (k x : Nat) : (k + x) - k = x := by
  rw [Nat.add_comm k x, Nat.add_sub_cancel]

private theorem u16_ofNat_toNat (u : UInt16) : UInt16.ofNat u.toNat = u :=
  u16_eq_of_toNat_eq (u16_toNat_ofNat_of_lt (u16_toNat_lt u))

private theorem runDecodeMutf8_c0_80 (revOut : List UInt16) :
    runDecodeMutf8 .ready revOut [UInt8.ofNat 0xC0, UInt8.ofNat 0x80] =
      (.ready, UInt16.ofNat 0 :: revOut) :=
  rfl

private theorem mutf8Step_ready_E0 :
    mutf8Step .ready (UInt8.ofNat 0xE0) = (.need2 0xA0 0xBF 0, none) :=
  rfl

private theorem runDecodeMutf8_encodeMutf8Unit (u : UInt16)
    (revOut : List UInt16) :
    runDecodeMutf8 .ready revOut (encodeMutf8Unit u) = (.ready, u :: revOut) := by
  have hU16Lt : u.toNat < 65536 := u16_toNat_lt u
  dsimp only [encodeMutf8Unit]
  cases hZero : Nat.beq u.toNat 0 with
  | true =>
    have hEq0 : u.toNat = 0 := (nat_beq_iff u.toNat 0).1 hZero
    have hU0 : UInt16.ofNat 0 = u :=
      u16_eq_of_toNat_eq (by rw [hEq0]; rfl)
    rw [runDecodeMutf8_c0_80, hU0]
  | false =>
    cases hAsc : Nat.blt u.toNat 0x80 with
    | true =>
      have hLt80 : u.toNat < 0x80 := (nat_blt_iff u.toNat 0x80).1 hAsc
      have hLt256 : u.toNat < 256 := Nat.lt_trans hLt80 (ltRfl : 0x80 < 256)
      dsimp only [runDecodeMutf8, List.foldl, mutf8Step]
      rw [u8_toNat_ofNat_of_lt hLt256, hZero]
      dsimp only
      rw [hAsc]
      dsimp only
      rw [u16_ofNat_toNat u]
    | false =>
      have hGe80 : 0x80 ≤ u.toNat := by
        cases Nat.lt_or_ge u.toNat 0x80 with
        | inl hLt =>
          rw [(nat_blt_iff u.toNat 0x80).2 hLt] at hAsc
          cases hAsc
        | inr hGe => exact hGe
      have hMod64Lt : Nat.mod u.toNat 64 < 64 :=
        Nat.mod_lt u.toNat (ltRfl : 0 < 64)
      have hBLastLt : 0x80 + Nat.mod u.toNat 64 < 256 :=
        Nat.lt_of_lt_of_le
          (Nat.add_lt_add_left hMod64Lt 0x80) (leRfl : 0x80 + 64 ≤ 256)
      have hBLastLo : Nat.ble 0x80 (0x80 + Nat.mod u.toNat 64) = true :=
        (nat_ble_iff _ _).2 (Nat.le_add_right 0x80 (Nat.mod u.toNat 64))
      have hBLastHi : Nat.ble (0x80 + Nat.mod u.toNat 64) 0xBF = true :=
        (nat_ble_iff _ _).2
          (Nat.le_trans (Nat.add_le_add_left (Nat.le_of_lt_succ hMod64Lt) 0x80)
            (leRfl : 0x80 + 63 ≤ 0xBF))
      have hDivMod : Nat.div u.toNat 64 * 64 + Nat.mod u.toNat 64 = u.toNat := by
        rw [Nat.mul_comm]
        exact Nat.div_add_mod u.toNat 64
      cases hTwo : Nat.blt u.toNat 0x800 with
      | true =>
        have hLt800 : u.toNat < 0x800 := (nat_blt_iff u.toNat 0x800).1 hTwo
        have hHiGe2 : 2 ≤ Nat.div u.toNat 64 :=
          nat_div_ge_of_mul_le (ltRfl : 0 < 64) hGe80
        have hHiLt32 : Nat.div u.toNat 64 < 32 :=
          nat_div_lt_of_lt_mul hLt800
        have hB1Lt256 : 0xC0 + Nat.div u.toNat 64 < 256 :=
          Nat.lt_of_lt_of_le
            (Nat.add_lt_add_left hHiLt32 0xC0) (leRfl : 0xC0 + 32 ≤ 256)
        have hB1GeC2 : 0xC2 ≤ 0xC0 + Nat.div u.toNat 64 :=
          Nat.add_le_add_left hHiGe2 0xC0
        have hB1LeDF : 0xC0 + Nat.div u.toNat 64 ≤ 0xDF :=
          Nat.le_trans (Nat.add_le_add_left (Nat.le_of_lt_succ hHiLt32) 0xC0)
            (leRfl : 0xC0 + 31 ≤ 0xDF)
        dsimp only [runDecodeMutf8, List.foldl, mutf8Step, mutf8LeadStep]
        rw [u8_toNat_ofNat_of_lt hB1Lt256, u8_toNat_ofNat_of_lt hBLastLt]
        rw [nat_beq_false_of_gt (Nat.lt_of_lt_of_le (ltRfl : 0 < 0xC2) hB1GeC2)]
        dsimp only
        rw [nat_blt_false_of_ge (Nat.le_trans (leRfl : 0x80 ≤ 0xC2) hB1GeC2)]
        dsimp only
        rw [nat_beq_false_of_gt
          (Nat.lt_of_lt_of_le (ltRfl : 0xC0 < 0xC2) hB1GeC2)]
        dsimp only
        rw [(nat_ble_iff _ _).2 hB1GeC2, (nat_ble_iff _ _).2 hB1LeDF,
          bool_and_tt]
        dsimp only
        rw [hBLastLo, hBLastHi, bool_and_tt]
        dsimp only
        rw [nat_add_sub_cancel_left', nat_add_sub_cancel_left',
          hDivMod, u16_ofNat_toNat u]
      | false =>
        have hGe800 : 0x800 ≤ u.toNat := by
          cases Nat.lt_or_ge u.toNat 0x800 with
          | inl hLt =>
            rw [(nat_blt_iff u.toNat 0x800).2 hLt] at hTwo
            cases hTwo
          | inr hGe => exact hGe
        have hHi1Ge32 : 32 ≤ Nat.div u.toNat 64 :=
          nat_div_ge_of_mul_le (ltRfl : 0 < 64) hGe800
        have hHi1Lt1024 : Nat.div u.toNat 64 < 1024 :=
          nat_div_lt_of_lt_mul hU16Lt
        have hHi2Lt16 : Nat.div (Nat.div u.toNat 64) 64 < 16 :=
          nat_div_lt_of_lt_mul hHi1Lt1024
        have hMidLt64 : Nat.mod (Nat.div u.toNat 64) 64 < 64 :=
          Nat.mod_lt (Nat.div u.toNat 64) (ltRfl : 0 < 64)
        have hB1Lt256 : 0xE0 + Nat.div (Nat.div u.toNat 64) 64 < 256 :=
          Nat.lt_of_lt_of_le
            (Nat.add_lt_add_left hHi2Lt16 0xE0) (leRfl : 0xE0 + 16 ≤ 256)
        have hBMidLt256 : 0x80 + Nat.mod (Nat.div u.toNat 64) 64 < 256 :=
          Nat.lt_of_lt_of_le
            (Nat.add_lt_add_left hMidLt64 0x80) (leRfl : 0x80 + 64 ≤ 256)
        have hHi1Recon :
            Nat.div (Nat.div u.toNat 64) 64 * 64 +
              Nat.mod (Nat.div u.toNat 64) 64 = Nat.div u.toNat 64 := by
          rw [Nat.mul_comm]
          exact Nat.div_add_mod (Nat.div u.toNat 64) 64
        have hBMidHi :
            Nat.ble (0x80 + Nat.mod (Nat.div u.toNat 64) 64) 0xBF = true :=
          (nat_ble_iff _ _).2
            (Nat.le_trans
              (Nat.add_le_add_left (Nat.le_of_lt_succ hMidLt64) 0x80)
              (leRfl : 0x80 + 63 ≤ 0xBF))
        cases hHi2Zero : Nat.beq (Nat.div (Nat.div u.toNat 64) 64) 0 with
        | true =>
          have hHi2Eq0 : Nat.div (Nat.div u.toNat 64) 64 = 0 :=
            (nat_beq_iff _ _).1 hHi2Zero
          have hMidEqHi1 : Nat.mod (Nat.div u.toNat 64) 64 = Nat.div u.toNat 64 := by
            rw [hHi2Eq0, Nat.zero_mul, Nat.zero_add] at hHi1Recon
            exact hHi1Recon
          have hBMidGeA0 :
              0xA0 ≤ 0x80 + Nat.mod (Nat.div u.toNat 64) 64 := by
            rw [hMidEqHi1]
            exact Nat.add_le_add_left hHi1Ge32 0x80
          rw [hHi2Eq0]
          dsimp only [runDecodeMutf8, List.foldl]
          rw [mutf8Step_ready_E0]
          dsimp only [mutf8Step]
          rw [u8_toNat_ofNat_of_lt hBMidLt256, u8_toNat_ofNat_of_lt hBLastLt]
          rw [(nat_ble_iff _ _).2 hBMidGeA0, hBMidHi, bool_and_tt]
          dsimp only
          rw [hBLastLo, hBLastHi, bool_and_tt]
          dsimp only
          rw [nat_add_sub_cancel_left', nat_add_sub_cancel_left',
            Nat.zero_mul, Nat.zero_add, hMidEqHi1, hDivMod,
            u16_ofNat_toNat u]
        | false =>
          have hHi2Ge1 : 1 ≤ Nat.div (Nat.div u.toNat 64) 64 := by
            cases hZ : Nat.div (Nat.div u.toNat 64) 64 with
            | zero =>
              rw [hZ] at hHi2Zero
              cases hHi2Zero
            | succ k => exact Nat.succ_le_succ (Nat.zero_le k)
          have hB1GeE1 : 0xE1 ≤ 0xE0 + Nat.div (Nat.div u.toNat 64) 64 :=
            Nat.add_le_add_left hHi2Ge1 0xE0
          have hB1LeEF : 0xE0 + Nat.div (Nat.div u.toNat 64) 64 ≤ 0xEF :=
            Nat.le_trans
              (Nat.add_le_add_left (Nat.le_of_lt_succ hHi2Lt16) 0xE0)
              (leRfl : 0xE0 + 15 ≤ 0xEF)
          dsimp only [runDecodeMutf8, List.foldl, mutf8Step, mutf8LeadStep]
          rw [u8_toNat_ofNat_of_lt hB1Lt256, u8_toNat_ofNat_of_lt hBMidLt256,
            u8_toNat_ofNat_of_lt hBLastLt]
          rw [nat_beq_false_of_gt
            (Nat.lt_of_lt_of_le (ltRfl : 0 < 0xE1) hB1GeE1)]
          dsimp only
          rw [nat_blt_false_of_ge
            (Nat.le_trans (leRfl : 0x80 ≤ 0xE1) hB1GeE1)]
          dsimp only
          rw [nat_beq_false_of_gt
            (Nat.lt_of_lt_of_le (ltRfl : 0xC0 < 0xE1) hB1GeE1)]
          dsimp only
          rw [nat_ble_false_of_gt
            (Nat.lt_of_lt_of_le (ltRfl : 0xDF < 0xE1) hB1GeE1)]
          cases hC2' : Nat.ble 0xC2 (0xE0 + Nat.div (Nat.div u.toNat 64) 64) with
          | true =>
            rw [bool_and_tf]; dsimp only
            rw [nat_beq_false_of_gt
              (Nat.lt_of_lt_of_le (ltRfl : 0xE0 < 0xE1) hB1GeE1)]
            dsimp only
            rw [(nat_ble_iff _ _).2 hB1GeE1, (nat_ble_iff _ _).2 hB1LeEF,
              bool_and_tt]
            dsimp only
            rw [(nat_ble_iff _ _).2
              (Nat.le_add_right 0x80 (Nat.mod (Nat.div u.toNat 64) 64)),
              hBMidHi, bool_and_tt]
            dsimp only
            rw [hBLastLo, hBLastHi, bool_and_tt]
            dsimp only
            rw [nat_add_sub_cancel_left', nat_add_sub_cancel_left',
              nat_add_sub_cancel_left', hHi1Recon, hDivMod,
              u16_ofNat_toNat u]
          | false =>
            rw [bool_and_ff]; dsimp only
            rw [nat_beq_false_of_gt
              (Nat.lt_of_lt_of_le (ltRfl : 0xE0 < 0xE1) hB1GeE1)]
            dsimp only
            rw [(nat_ble_iff _ _).2 hB1GeE1, (nat_ble_iff _ _).2 hB1LeEF,
              bool_and_tt]
            dsimp only
            rw [(nat_ble_iff _ _).2
              (Nat.le_add_right 0x80 (Nat.mod (Nat.div u.toNat 64) 64)),
              hBMidHi, bool_and_tt]
            dsimp only
            rw [hBLastLo, hBLastHi, bool_and_tt]
            dsimp only
            rw [nat_add_sub_cancel_left', nat_add_sub_cancel_left',
              nat_add_sub_cancel_left', hHi1Recon, hDivMod,
              u16_ofNat_toNat u]

private theorem runDecodeMutf8_encodeMutf8 :
    ∀ (us revOut : List UInt16),
      runDecodeMutf8 .ready revOut (encodeMutf8 us) =
        (.ready, us.reverse ++ revOut)
  | [], revOut => rfl
  | u :: rest, revOut => by
    change runDecodeMutf8 .ready revOut
      (encodeMutf8Unit u ++ encodeMutf8 rest) =
        (.ready, (u :: rest).reverse ++ revOut)
    rw [runDecodeMutf8_append, runDecodeMutf8_encodeMutf8Unit]
    rw [runDecodeMutf8_encodeMutf8 rest (u :: revOut)]
    have hRev : (u :: rest).reverse ++ revOut =
        rest.reverse ++ (u :: revOut) := by
      rw [List.reverse_cons, List.append_assoc]
      rfl
    rw [hRev]

private theorem list_reverse_append {α : Type} :
    ∀ (xs ys : List α), (xs ++ ys).reverse = ys.reverse ++ xs.reverse
  | [], ys => by
    rw [List.nil_append]
    exact (List.append_nil ys.reverse).symm
  | x :: xs, ys => by
    rw [List.cons_append, List.reverse_cons, List.reverse_cons,
      list_reverse_append xs ys, List.append_assoc]

private theorem list_reverse_reverse {α : Type} :
    ∀ (xs : List α), xs.reverse.reverse = xs
  | [] => rfl
  | x :: xs => by
    rw [List.reverse_cons, list_reverse_append, list_reverse_reverse xs]
    rfl

/-- Universal round-trip theorem: `decodeMutf8Body (encodeMutf8 us) = some us`
for **every** UTF-16 code-unit sequence `us : List UInt16` (including `U+0000`
and lone surrogates `U+D800..U+DFFF`). -/
theorem decodeMutf8Body_encodeMutf8 (us : List UInt16) :
    decodeMutf8Body (encodeMutf8 us) = some us := by
  dsimp only [decodeMutf8Body]
  rw [runDecodeMutf8_encodeMutf8 us []]
  dsimp only
  rw [List.append_nil, list_reverse_reverse]

/-- Every encoded UTF-16 code-unit sequence satisfies `mutf8ValidBody`. -/
theorem mutf8ValidBody_encodeMutf8 (us : List UInt16) :
    mutf8ValidBody (encodeMutf8 us) = true := by
  rw [mutf8ValidBody_eq_isSome_decodeMutf8Body, decodeMutf8Body_encodeMutf8]
  rfl

/-- `stripTrailingNul (body ++ [0])` recovers `some body`. -/
theorem stripTrailingNul_append_zero (body : List UInt8) :
    stripTrailingNul (body ++ [0]) = some body := by
  dsimp only [stripTrailingNul]
  rw [list_reverse_append]
  have hRev0 : ([0] : List UInt8).reverse = [0] := rfl
  rw [hRev0]
  dsimp only [List.cons_append, List.nil_append]
  have hZ : (0 : UInt8).toNat = 0 := rfl
  rw [hZ]
  dsimp only
  rw [list_reverse_reverse]

/-- Every NUL-terminated encoded MUTF-8 C string satisfies `mutf8ValidCStr`. -/
theorem mutf8ValidCStr_encodeMutf8CStr (us : List UInt16) :
    mutf8ValidCStr (encodeMutf8CStr us) = true := by
  dsimp only [mutf8ValidCStr, encodeMutf8CStr]
  rw [stripTrailingNul_append_zero]
  exact mutf8ValidBody_encodeMutf8 us

/-- `encodeMutf8 us` never contains a `0x00` byte. -/
theorem encodeMutf8_no_nul (us : List UInt16) :
    ¬ ((0 : UInt8) ∈ encodeMutf8 us) := by
  intro hMem
  have hFalse := mutf8ValidBody_rejects_interior_nul hMem
  have hTrue := mutf8ValidBody_encodeMutf8 us
  rw [hTrue] at hFalse
  cases hFalse

private theorem encodeMutf8Unit_length_le (u : UInt16) :
    (encodeMutf8Unit u).length ≤ 3 := by
  dsimp only [encodeMutf8Unit]
  cases Nat.beq u.toNat 0 with
  | true => exact leRfl
  | false =>
    cases Nat.blt u.toNat 0x80 with
    | true => exact leRfl
    | false =>
      cases Nat.blt u.toNat 0x800 with
      | true => exact leRfl
      | false => exact leRfl

/-- Encoded MUTF-8 byte length is bounded by `3 * us.length`. -/
theorem encodeMutf8_length_le :
    ∀ (us : List UInt16), (encodeMutf8 us).length ≤ 3 * us.length
  | [] => Nat.le_refl 0
  | u :: rest => by
    change (encodeMutf8Unit u ++ encodeMutf8 rest).length ≤
      3 * (rest.length + 1)
    rw [List.length_append]
    have hUnit := encodeMutf8Unit_length_le u
    have hRest := encodeMutf8_length_le rest
    have hStep : 3 + 3 * rest.length = 3 * (rest.length + 1) := by
      rw [Nat.mul_add, Nat.mul_one, Nat.add_comm]
    rw [← hStep]
    exact Nat.add_le_add hUnit hRest

end Anneal.Ffi.Mutf8

end
