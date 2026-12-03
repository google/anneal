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
public import Anneal.CanonicalDiode
public import Anneal.Codec.Varint

public section

/-!
# Protobuf Binary Wire Format & Framed Encoders (`Anneal.Codec.ProtoWire`)

Zero-TCB, Pass-1-pure (`prelude` + locked `Init.*` only, `0` `._unsafe_rec`,
`0` `_sparseCasesOn`, `0` `sorryAx`, axioms `⊆ [propext]`) formalization of the
standard Protobuf binary wire format:

1. **Wire types (`WireType`, `0..5`):** exhaustive 6-constructor enum rejecting
   reserved wire types `6` and `7` (and every `≥ 6`).
2. **Field numbers (`FieldNumber`, `1..2^29 - 1`):** bounded subtype rejecting
   `0` and out-of-range values `≥ 2^29`.
3. **Tags (`Tag`, `encodeTag` / `decodeTag`):** `(fieldNumber << 3) | wireType`
   as a canonical non-overlong `UInt32` varint (`tagPrefixCodec`), with exact
   `PrefixDecEnc`, `PrefixEncDec`, `PrefixFree`, and `1..=5` byte bounds.
4. **Length-delimited & fixed-width payloads:** `encodeLenDelim` /
   `decodeLenDelim` (with `lenDelimPrefixCodec` over byte payloads of length
   `< 2^64`) and 4-byte / 8-byte fixed-width prefix codecs.
5. **Compositional `AppendEncoder` & `Framed` laws:** append-only encoders
   (`IsAppendEncoder`) and prefix-framed encoder/decoder pairs (`Framed`,
   `CanonicalFramed`) with sequential composition (`Framed.seq`),
   left-inverse / bijective mapping (`Framed.map_left_inv`), length-delimited
   nesting (`Framed.lenDelim`), and tagged-field framing
   (`Framed.taggedField`).
-/

namespace Anneal.Codec.ProtoWire

open Anneal.InitLemmas Anneal.CanonicalDiode Anneal.Codec.Varint

/-! ## Part I: Private Arithmetic & Slice Helpers -/

private theorem nat_add_mul_mod_eight {r q : Nat} (hr : r < 8) :
    Nat.mod (q * 8 + r) 8 = r := by
  rw [Nat.add_comm (q * 8) r, Nat.mul_comm q 8,
      nat_add_mul_mod_self_left r 8 q, nat_mod_eq_of_lt hr]

private theorem nat_add_mul_div_eight {r q : Nat} (hr : r < 8) :
    Nat.div (q * 8 + r) 8 = q := by
  have hEq : 8 * Nat.div (q * 8 + r) 8 + r = 8 * q + r := by
    have h := nat_div_add_mod (q * 8 + r) 8
    rw [nat_add_mul_mod_eight hr] at h
    exact h.trans (congrArg (fun x => x + r) (Nat.mul_comm q 8))
  have hMul : 8 * Nat.div (q * 8 + r) 8 = 8 * q := Nat.add_right_cancel hEq
  exact Nat.eq_of_mul_eq_mul_left (by decide : 0 < 8) hMul

private theorem listTake_append_exact {α : Type} :
    ∀ (xs ys : List α), listTake xs.length (xs ++ ys) = xs
  | [], _ => rfl
  | x :: xs, ys => congrArg (List.cons x) (listTake_append_exact xs ys)

private theorem listDrop_append_exact {α : Type} :
    ∀ (xs ys : List α), listDrop xs.length (xs ++ ys) = ys
  | [], _ => rfl
  | _ :: xs, ys => listDrop_append_exact xs ys

private theorem u32_ofNat_toNat_pw (v : UInt32) : UInt32.ofNat v.toNat = v :=
  u32_eq_of_toNat_eq (u32_toNat_ofNat_of_lt (u32_toNat_lt v))

/-! ## Part II: Wire Types (`0..5`, Rejecting `6`/`7`) -/

/-- Standard Protobuf binary wire types (`0..5`). Wire types `6` and `7` are
invalid and rejected by `WireType.ofNat?`. -/
inductive WireType : Type where
  | varint : WireType
  | fixed64 : WireType
  | len : WireType
  | startGroup : WireType
  | endGroup : WireType
  | fixed32 : WireType

/-- Numeric wire-type code (`0..5`). -/
@[expose] def WireType.toNat : WireType → Nat
  | .varint => 0
  | .fixed64 => 1
  | .len => 2
  | .startGroup => 3
  | .endGroup => 4
  | .fixed32 => 5

/-- Parse a wire-type code (`0..5`), rejecting `6`, `7`, and all `≥ 6`. -/
@[expose] def WireType.ofNat? : Nat → Option WireType
  | 0 => some .varint
  | 1 => some .fixed64
  | 2 => some .len
  | 3 => some .startGroup
  | 4 => some .endGroup
  | 5 => some .fixed32
  | _ + 6 => none

/-- Structural Boolean equality on `WireType` (`0` `_sparseCasesOn`). -/
@[expose] def WireType.beq (a b : WireType) : Bool :=
  Nat.beq a.toNat b.toNat

theorem WireType.toNat_lt_six (wt : WireType) : wt.toNat < 6 := by
  cases wt <;> decide

theorem WireType.toNat_lt_eight (wt : WireType) : wt.toNat < 8 :=
  Nat.lt_trans (WireType.toNat_lt_six wt) (by decide : 6 < 8)

theorem WireType.ofNat?_toNat (wt : WireType) :
    WireType.ofNat? wt.toNat = some wt := by
  cases wt <;> rfl

theorem WireType.toNat_ofNat? {n : Nat} {wt : WireType}
    (h : WireType.ofNat? n = some wt) : wt.toNat = n := by
  cases n with
  | zero => injection h with hEq; rw [← hEq]; rfl
  | succ n1 =>
    cases n1 with
    | zero => injection h with hEq; rw [← hEq]; rfl
    | succ n2 =>
      cases n2 with
      | zero => injection h with hEq; rw [← hEq]; rfl
      | succ n3 =>
        cases n3 with
        | zero => injection h with hEq; rw [← hEq]; rfl
        | succ n4 =>
          cases n4 with
          | zero => injection h with hEq; rw [← hEq]; rfl
          | succ n5 =>
            cases n5 with
            | zero => injection h with hEq; rw [← hEq]; rfl
            | succ _ => nomatch h

theorem WireType.toNat_injective {a b : WireType} (h : a.toNat = b.toNat) :
    a = b := by
  have h1 : WireType.ofNat? a.toNat = WireType.ofNat? b.toNat :=
    congrArg WireType.ofNat? h
  rw [WireType.ofNat?_toNat, WireType.ofNat?_toNat] at h1
  injection h1

theorem WireType.beq_iff (a b : WireType) : a.beq b = true ↔ a = b := by
  dsimp only [WireType.beq]
  constructor
  · intro h
    exact WireType.toNat_injective (nat_eq_of_beq h)
  · intro h
    rw [h]
    exact nat_beq_refl b.toNat

theorem WireType.ofNat?_six_none : WireType.ofNat? 6 = none := rfl

theorem WireType.ofNat?_seven_none : WireType.ofNat? 7 = none := rfl

theorem WireType.ofNat?_ge_six_none {n : Nat} (h : 6 ≤ n) :
    WireType.ofNat? n = none := by
  cases n with
  | zero => nomatch h
  | succ n1 =>
    cases n1 with
    | zero => exact False.elim (Nat.not_le_of_gt (by decide : 1 < 6) h)
    | succ n2 =>
      cases n2 with
      | zero => exact False.elim (Nat.not_le_of_gt (by decide : 2 < 6) h)
      | succ n3 =>
        cases n3 with
        | zero => exact False.elim (Nat.not_le_of_gt (by decide : 3 < 6) h)
        | succ n4 =>
          cases n4 with
          | zero => exact False.elim (Nat.not_le_of_gt (by decide : 4 < 6) h)
          | succ n5 =>
            cases n5 with
            | zero => exact False.elim (Nat.not_le_of_gt (by decide : 5 < 6) h)
            | succ _ => rfl

/-! ## Part III: Field Numbers (`1..2^29 - 1`, Rejecting `0` & Out-of-Range) -/

/-- Maximum legal Protobuf field number `2^29 - 1 = 536870911`. -/
@[expose] def maxFieldNumber : Nat := Nat.pow 2 29 - 1

/-- Propositional validity predicate for a Protobuf field number
(`1 ≤ n ≤ 2^29 - 1`). -/
@[expose] def ValidFieldNumber (n : Nat) : Prop :=
  1 ≤ n ∧ n ≤ maxFieldNumber

/-- Boolean check for `ValidFieldNumber`. -/
@[expose] def validFieldNumberB (n : Nat) : Bool :=
  Nat.ble 1 n && Nat.ble n maxFieldNumber

theorem validFieldNumberB_iff (n : Nat) :
    validFieldNumberB n = true ↔ ValidFieldNumber n := by
  dsimp only [validFieldNumberB, ValidFieldNumber]
  rw [bool_and_iff, nat_ble_iff, nat_ble_iff]

/-- Validated Protobuf field number in `1..2^29 - 1`. -/
structure FieldNumber where
  val : Nat
  valid : ValidFieldNumber val

theorem FieldNumber.ext {a b : FieldNumber} (h : a.val = b.val) : a = b := by
  cases a with
  | mk va hva =>
    cases b with
    | mk vb hvb =>
      dsimp only at h
      subst h
      rfl

/-- Smart constructor for `FieldNumber`, returning `none` for `0` or
`n ≥ 2^29`. -/
@[expose] def FieldNumber.mk? (n : Nat) : Option FieldNumber :=
  if h : validFieldNumberB n = true then
    some ⟨n, (validFieldNumberB_iff n).mp h⟩
  else
    none

theorem FieldNumber.mk?_eq_some_of_valid {n : Nat} (h : ValidFieldNumber n) :
    FieldNumber.mk? n = some ⟨n, h⟩ := by
  dsimp only [FieldNumber.mk?]
  rw [dite_true_of ((validFieldNumberB_iff n).mpr h)]

theorem FieldNumber.mk?_val (fn : FieldNumber) :
    FieldNumber.mk? fn.val = some fn := by
  cases fn with
  | mk v hv => exact FieldNumber.mk?_eq_some_of_valid hv

theorem FieldNumber.val_of_mk? {n : Nat} {fn : FieldNumber}
    (h : FieldNumber.mk? n = some fn) : fn.val = n := by
  dsimp only [FieldNumber.mk?] at h
  cases hB : validFieldNumberB n with
  | false =>
    rw [dite_false_of (by rw [hB]; intro hc; nomatch hc)] at h
    nomatch h
  | true =>
    rw [dite_true_of hB] at h
    injection h with hEq
    rw [← hEq]

theorem FieldNumber.mk?_zero_none : FieldNumber.mk? 0 = none := by
  dsimp only [FieldNumber.mk?]
  rw [dite_false_of (by decide : validFieldNumberB 0 ≠ true)]

theorem FieldNumber.mk?_ge_bound_none {n : Nat} (h : Nat.pow 2 29 ≤ n) :
    FieldNumber.mk? n = none := by
  dsimp only [FieldNumber.mk?]
  have hFalse : validFieldNumberB n ≠ true := by
    intro hT
    have hV := (validFieldNumberB_iff n).mp hT
    have hLt : maxFieldNumber < Nat.pow 2 29 := by
      dsimp only [maxFieldNumber]
      exact Nat.sub_lt (nat_two_pow_pos 29) (by decide : 0 < 1)
    exact Nat.not_lt_of_le (Nat.le_trans h hV.2) hLt
  rw [dite_false_of hFalse]

/-! ## Part IV: Protobuf Field Tags (`encodeTag` / `decodeTag`) -/

/-- A decoded Protobuf field tag: a valid field number paired with a valid wire
type. -/
structure Tag where
  fieldNumber : FieldNumber
  wireType : WireType

theorem Tag.ext {a b : Tag} (hFn : a.fieldNumber.val = b.fieldNumber.val)
    (hWt : a.wireType = b.wireType) : a = b := by
  cases a with
  | mk fa wa =>
    cases b with
    | mk fb wb =>
      dsimp only at hFn hWt
      have hF : fa = fb := FieldNumber.ext hFn
      subst hF
      subst hWt
      rfl

private theorem tag_raw_lt_u32Bound (t : Tag) :
    t.fieldNumber.val * 8 + t.wireType.toNat < u32Bound := by
  have hFnLe : t.fieldNumber.val ≤ maxFieldNumber := t.fieldNumber.valid.2
  have hWtLt : t.wireType.toNat < 8 := WireType.toNat_lt_eight t.wireType
  have hMul : t.fieldNumber.val * 8 ≤ maxFieldNumber * 8 :=
    Nat.mul_le_mul_right 8 hFnLe
  have hStep : maxFieldNumber * 8 + 8 = u32Bound := rfl
  have hSum : t.fieldNumber.val * 8 + t.wireType.toNat <
      maxFieldNumber * 8 + 8 :=
    nat_add_lt_add_of_le_of_lt hMul hWtLt
  rw [hStep] at hSum
  exact hSum

/-- Raw 32-bit unsigned tag word `(fieldNumber << 3) | wireType`. -/
@[expose] def tagValue (t : Tag) : UInt32 :=
  UInt32.ofNat (t.fieldNumber.val * 8 + t.wireType.toNat)

/-- Decode a raw 32-bit tag word into a `Tag`, rejecting field number `0` and
wire types `6`/`7`. -/
@[expose] def decodeTagValue (raw : UInt32) : Option Tag :=
  (WireType.ofNat? (Nat.mod raw.toNat 8)).bind (fun wt =>
    (FieldNumber.mk? (Nat.div raw.toNat 8)).map (fun fn =>
      ⟨fn, wt⟩))

theorem decodeTagValue_tagValue (t : Tag) :
    decodeTagValue (tagValue t) = some t := by
  dsimp only [decodeTagValue, tagValue]
  rw [u32_toNat_ofNat_of_lt (tag_raw_lt_u32Bound t),
      nat_add_mul_mod_eight (WireType.toNat_lt_eight t.wireType),
      WireType.ofNat?_toNat t.wireType]
  dsimp only [Option.bind]
  rw [nat_add_mul_div_eight (WireType.toNat_lt_eight t.wireType),
      FieldNumber.mk?_val t.fieldNumber]
  rfl

theorem tagValue_of_decodeTagValue {raw : UInt32} {t : Tag}
    (h : decodeTagValue raw = some t) : tagValue t = raw := by
  dsimp only [decodeTagValue] at h
  cases hWt : WireType.ofNat? (Nat.mod raw.toNat 8) with
  | none =>
    rw [hWt] at h
    nomatch h
  | some wt =>
    rw [hWt] at h
    dsimp only [Option.bind] at h
    cases hFn : FieldNumber.mk? (Nat.div raw.toNat 8) with
    | none =>
      rw [hFn] at h
      nomatch h
    | some fn =>
      rw [hFn] at h
      dsimp only [Option.map] at h
      injection h with hEq
      subst hEq
      dsimp only [tagValue]
      rw [FieldNumber.val_of_mk? hFn, WireType.toNat_ofNat? hWt,
          Nat.mul_comm (Nat.div raw.toNat 8) 8, nat_div_add_mod raw.toNat 8]
      exact u32_ofNat_toNat_pw raw

/-- `decodeTagValue` rejects field number `0` (`raw.toNat < 8`). -/
theorem decodeTagValue_rejects_field_zero {raw : UInt32} (h : raw.toNat < 8) :
    decodeTagValue raw = none := by
  dsimp only [decodeTagValue]
  cases hWt : WireType.ofNat? (Nat.mod raw.toNat 8) with
  | none => rfl
  | some _ =>
    dsimp only [Option.bind]
    have hDiv : Nat.div raw.toNat 8 = 0 := Nat.div_eq_of_lt h
    rw [hDiv, FieldNumber.mk?_zero_none]
    rfl

/-- `decodeTagValue` rejects reserved wire types `6` and `7`. -/
theorem decodeTagValue_rejects_wire_type_6_7 {raw : UInt32}
    (h : Nat.mod raw.toNat 8 = 6 ∨ Nat.mod raw.toNat 8 = 7) :
    decodeTagValue raw = none := by
  dsimp only [decodeTagValue]
  cases h with
  | inl h6 => rw [h6, WireType.ofNat?_six_none]; rfl
  | inr h7 => rw [h7, WireType.ofNat?_seven_none]; rfl

/-- Encode a Protobuf field tag as a canonical `UInt32` LEB128 varint
(`1..=5` bytes). -/
@[expose] def encodeTag (t : Tag) : List UInt8 :=
  encodeVarint32 (tagValue t)

/-- Decode a Protobuf field tag from the front of `bs`, rejecting overlong
varints, 32-bit overflow, field number `0`, and wire types `6`/`7`. -/
@[expose] def decodeTag (bs : List UInt8) : Option (Tag × List UInt8) :=
  (decodeVarint32 bs).bind (fun r =>
    (decodeTagValue r.1).map (fun t => (t, r.2)))

/-- `PrefixCodec` for Protobuf binary field tags. -/
@[expose] def tagPrefixCodec : PrefixCodec Tag UInt8 where
  enc := encodeTag
  dec := decodeTag

theorem tag_length_bounds (t : Tag) :
    1 ≤ (encodeTag t).length ∧ (encodeTag t).length ≤ 5 :=
  varint32_length_bounds (tagValue t)

theorem tag_nonEmptyEnc : NonEmptyEnc tagPrefixCodec :=
  fun t => varint32_nonEmptyEnc (tagValue t)

theorem tag_prefixDecEnc : PrefixDecEnc tagPrefixCodec := by
  intro t rest
  dsimp only [tagPrefixCodec, encodeTag, decodeTag]
  have h := varint32_prefixDecEnc (tagValue t) rest
  dsimp only [varint32PrefixCodec] at h
  rw [h]
  dsimp only [Option.bind]
  rw [decodeTagValue_tagValue t]
  rfl

theorem tag_prefixEncDec : PrefixEncDec tagPrefixCodec := by
  intro bs t rest h
  dsimp only [tagPrefixCodec, encodeTag, decodeTag] at h
  dsimp only [tagPrefixCodec, encodeTag]
  cases hV : decodeVarint32 bs with
  | none =>
    rw [hV] at h
    nomatch h
  | some r =>
    rw [hV] at h
    dsimp only [Option.bind] at h
    cases hT : decodeTagValue r.1 with
    | none =>
      rw [hT] at h
      nomatch h
    | some t' =>
      rw [hT] at h
      dsimp only [Option.map] at h
      injection h with hPair
      injection hPair with hTeq hRest
      subst hTeq
      subst hRest
      rw [tagValue_of_decodeTagValue hT]
      exact varint32_prefixEncDec bs r.1 r.2 hV

theorem tag_prefixFree : PrefixFree tagPrefixCodec :=
  prefixFree_of_prefixDecEnc tag_prefixDecEnc

theorem tag_whole_lawful : Lawful tagPrefixCodec.whole :=
  ⟨PrefixCodec.whole_decEnc tag_prefixDecEnc,
   PrefixCodec.whole_encDec tag_prefixEncDec⟩

/-! ## Part V: Length-Delimited & Fixed-Width Payloads -/

/-- Encode a length-delimited byte slice as `<u64 varint len> ++ payload`. -/
@[expose] def encodeLenDelim (payload : List UInt8) : List UInt8 :=
  encodeVarint64 (UInt64.ofNat payload.length) ++ payload

/-- Decode a length-delimited byte slice from the front of `bs`, rejecting
malformed/overlong length varints and truncated payloads. -/
@[expose] def decodeLenDelim (bs : List UInt8) :
    Option (List UInt8 × List UInt8) :=
  (decodeVarint64 bs).bind (fun r =>
    match Nat.ble r.1.toNat r.2.length with
    | true => some (listTake r.1.toNat r.2, listDrop r.1.toNat r.2)
    | false => none)

/-- Decode-after-encode for length-delimited payloads of length `< 2^64`. -/
theorem decodeLenDelim_encodeLenDelim (payload rest : List UInt8)
    (hLen : payload.length < u64Bound) :
    decodeLenDelim (encodeLenDelim payload ++ rest) = some (payload, rest) := by
  dsimp only [decodeLenDelim, encodeLenDelim]
  rw [List.append_assoc]
  have hV := varint64_prefixDecEnc (UInt64.ofNat payload.length) (payload ++ rest)
  dsimp only [varint64PrefixCodec] at hV
  rw [hV]
  dsimp only [Option.bind]
  rw [u64_toNat_ofNat_of_lt hLen, List.length_append,
      (nat_ble_iff payload.length (payload.length + rest.length)).mpr
        (Nat.le_add_right payload.length rest.length)]
  dsimp only
  rw [listTake_append_exact payload rest, listDrop_append_exact payload rest]

/-- Encode-after-decode (canonicality) for length-delimited payloads. -/
theorem encodeLenDelim_of_decodeLenDelim {bs payload rest : List UInt8}
    (h : decodeLenDelim bs = some (payload, rest)) :
    encodeLenDelim payload ++ rest = bs ∧ payload.length < u64Bound := by
  dsimp only [decodeLenDelim] at h
  cases hV : decodeVarint64 bs with
  | none =>
    rw [hV] at h
    nomatch h
  | some r =>
    rw [hV] at h
    dsimp only [Option.bind] at h
    cases hLe : Nat.ble r.1.toNat r.2.length with
    | false =>
      rw [hLe] at h
      nomatch h
    | true =>
      rw [hLe] at h
      injection h with hPair
      injection hPair with hPay hRest
      subst hPay
      subst hRest
      have hLeNat : r.1.toNat ≤ r.2.length :=
        (nat_ble_iff r.1.toNat r.2.length).mp hLe
      have hTakeLen : (listTake r.1.toNat r.2).length = r.1.toNat :=
        listTake_length_of_le r.1.toNat r.2 hLeNat
      have hLtBound : (listTake r.1.toNat r.2).length < u64Bound := by
        rw [hTakeLen]
        exact u64_toNat_lt r.1
      refine ⟨?_, hLtBound⟩
      dsimp only [encodeLenDelim]
      rw [hTakeLen, List.append_assoc,
          listTake_append_listDrop r.1.toNat r.2]
      have hU64 : UInt64.ofNat r.1.toNat = r.1 :=
        u64_eq_of_toNat_eq (u64_toNat_ofNat_of_lt (u64_toNat_lt r.1))
      rw [hU64]
      exact varint64_prefixEncDec bs r.1 r.2 hV

/-- Byte payload with length strictly below `2^64`. -/
abbrev BoundedPayload : Type := Subtype (fun bs : List UInt8 => bs.length < u64Bound)

/-- Canonical `PrefixCodec` for length-delimited Protobuf payloads. -/
@[expose] def lenDelimPrefixCodec : PrefixCodec BoundedPayload UInt8 where
  enc p := encodeLenDelim p.1
  dec bs :=
    (decodeVarint64 bs).bind (fun r =>
      match Nat.ble r.1.toNat r.2.length with
      | true =>
        let taken := listTake r.1.toNat r.2
        if h : Nat.blt taken.length u64Bound = true then
          some (⟨taken, (nat_blt_iff taken.length u64Bound).mp h⟩,
                listDrop r.1.toNat r.2)
        else none
      | false => none)

theorem lenDelim_prefixDecEnc : PrefixDecEnc lenDelimPrefixCodec := by
  intro p rest
  cases p with
  | mk xs hxs =>
    dsimp only [lenDelimPrefixCodec, encodeLenDelim]
    rw [List.append_assoc]
    have hV := varint64_prefixDecEnc (UInt64.ofNat xs.length) (xs ++ rest)
    dsimp only [varint64PrefixCodec] at hV
    rw [hV]
    dsimp only [Option.bind]
    have hToNat : (UInt64.ofNat xs.length).toNat = xs.length :=
      u64_toNat_ofNat_of_lt hxs
    have hBle : Nat.ble (UInt64.ofNat xs.length).toNat (xs ++ rest).length = true := by
      rw [hToNat, List.length_append]
      exact (nat_ble_iff xs.length (xs.length + rest.length)).mpr
        (Nat.le_add_right xs.length rest.length)
    rw [hBle]
    dsimp only
    have hTake : listTake (UInt64.ofNat xs.length).toNat (xs ++ rest) = xs := by
      rw [hToNat]
      exact listTake_append_exact xs rest
    have hDrop : listDrop (UInt64.ofNat xs.length).toNat (xs ++ rest) = rest := by
      rw [hToNat]
      exact listDrop_append_exact xs rest
    have hBlt : Nat.blt (listTake (UInt64.ofNat xs.length).toNat (xs ++ rest)).length
        u64Bound = true := by
      rw [hTake]
      exact (nat_blt_iff xs.length u64Bound).mpr hxs
    rw [dite_true_of hBlt]
    simp only [hTake, hDrop]

theorem lenDelim_prefixEncDec : PrefixEncDec lenDelimPrefixCodec := by
  intro bs p rest h
  dsimp only [lenDelimPrefixCodec] at h
  dsimp only [lenDelimPrefixCodec]
  cases hV : decodeVarint64 bs with
  | none =>
    rw [hV] at h
    nomatch h
  | some r =>
    rw [hV] at h
    dsimp only [Option.bind] at h
    cases hLe : Nat.ble r.1.toNat r.2.length with
    | false =>
      rw [hLe] at h
      nomatch h
    | true =>
      rw [hLe] at h
      dsimp only at h
      cases hLt : Nat.blt (listTake r.1.toNat r.2).length u64Bound with
      | false =>
        rw [dite_false_of (by rw [hLt]; intro hc; nomatch hc)] at h
        nomatch h
      | true =>
        rw [dite_true_of hLt] at h
        injection h with hPair
        injection hPair with hP hRest
        subst hP
        subst hRest
        have hLeNat : r.1.toNat ≤ r.2.length :=
          (nat_ble_iff r.1.toNat r.2.length).mp hLe
        have hTakeLen : (listTake r.1.toNat r.2).length = r.1.toNat :=
          listTake_length_of_le r.1.toNat r.2 hLeNat
        dsimp only [encodeLenDelim]
        rw [hTakeLen, List.append_assoc,
            listTake_append_listDrop r.1.toNat r.2]
        have hU64 : UInt64.ofNat r.1.toNat = r.1 :=
          u64_eq_of_toNat_eq (u64_toNat_ofNat_of_lt (u64_toNat_lt r.1))
        rw [hU64]
        exact varint64_prefixEncDec bs r.1 r.2 hV

theorem lenDelim_nonEmptyEnc : NonEmptyEnc lenDelimPrefixCodec := by
  intro p hNil
  dsimp only [lenDelimPrefixCodec, encodeLenDelim] at hNil
  cases hV : encodeVarint64 (UInt64.ofNat p.1.length) with
  | nil => exact varint64_nonEmptyEnc (UInt64.ofNat p.1.length) hV
  | cons _ _ =>
    rw [hV] at hNil
    nomatch hNil

/-- Exact fixed-width byte slice decoder (`n` bytes). -/
@[expose] def decodeFixedBytes (n : Nat) (bs : List UInt8) :
    Option (Subtype (fun xs : List UInt8 => xs.length = n) × List UInt8) :=
  if h : Nat.ble n bs.length = true then
    some (⟨listTake n bs,
           listTake_length_of_le n bs ((nat_ble_iff n bs.length).mp h)⟩,
          listDrop n bs)
  else
    none

/-- Canonical `PrefixCodec` for fixed-width `n`-byte payloads (e.g., `n = 4`
for `WireType.fixed32`, `n = 8` for `WireType.fixed64`). -/
@[expose] def fixedBytesPrefixCodec (n : Nat) :
    PrefixCodec (Subtype (fun xs : List UInt8 => xs.length = n)) UInt8 where
  enc p := p.1
  dec := decodeFixedBytes n

theorem fixedBytes_prefixDecEnc (n : Nat) :
    PrefixDecEnc (fixedBytesPrefixCodec n) := by
  intro p rest
  cases p with
  | mk xs hxs =>
    dsimp only [fixedBytesPrefixCodec, decodeFixedBytes]
    have hLe : n ≤ (xs ++ rest).length := by
      rw [List.length_append, hxs]
      exact Nat.le_add_right n rest.length
    rw [dite_true_of ((nat_ble_iff n (xs ++ rest).length).mpr hLe)]
    have hTake : listTake n (xs ++ rest) = xs := by
      rw [← hxs]
      exact listTake_append_exact xs rest
    have hDrop : listDrop n (xs ++ rest) = rest := by
      rw [← hxs]
      exact listDrop_append_exact xs rest
    simp only [hTake, hDrop]

theorem fixedBytes_prefixEncDec (n : Nat) :
    PrefixEncDec (fixedBytesPrefixCodec n) := by
  intro bs p rest h
  dsimp only [fixedBytesPrefixCodec, decodeFixedBytes] at h
  dsimp only [fixedBytesPrefixCodec]
  cases hB : Nat.ble n bs.length with
  | false =>
    rw [dite_false_of (by rw [hB]; intro hc; nomatch hc)] at h
    nomatch h
  | true =>
    rw [dite_true_of hB] at h
    injection h with hPair
    injection hPair with hP hRest
    subst hP
    subst hRest
    exact listTake_append_listDrop n bs

/-! ## Part VI: `AppendEncoder` & `Framed` Composition Laws -/

/-- A streaming byte encoder that appends the encoding of `a : α` to an
existing byte accumulator `acc`. -/
structure AppendEncoder (α : Type) where
  encodeInto : α → List UInt8 → List UInt8

/-- Standalone byte output of an append-style encoder. -/
@[expose] def toBytes {α : Type} (encodeInto : α → List UInt8 → List UInt8)
    (a : α) : List UInt8 :=
  encodeInto a []

/-- Append-only law: `encodeInto a acc` always appends `encodeInto a []` to the
end of `acc` without mutating or inspecting prior bytes. -/
@[expose] def IsAppendEncoder {α : Type}
    (encodeInto : α → List UInt8 → List UInt8) : Prop :=
  ∀ (a : α) (acc : List UInt8), encodeInto a acc = acc ++ encodeInto a []

/-- Any pure encoder `enc : α → List UInt8` defines a lawful `AppendEncoder`
by suffix concatenation. -/
@[expose] def AppendEncoder.ofPure {α : Type} (enc : α → List UInt8) :
    AppendEncoder α where
  encodeInto a acc := acc ++ enc a

theorem isAppendEncoder_ofPure {α : Type} (enc : α → List UInt8) :
    IsAppendEncoder (AppendEncoder.ofPure enc).encodeInto := by
  intro a acc
  dsimp only [AppendEncoder.ofPure]
  rw [List.nil_append]

theorem toBytes_ofPure {α : Type} (enc : α → List UInt8) (a : α) :
    toBytes (AppendEncoder.ofPure enc).encodeInto a = enc a :=
  List.nil_append (enc a)

/-- Sequential composition of two append encoders. -/
@[expose] def AppendEncoder.seq {α β : Type} (eA : AppendEncoder α)
    (eB : AppendEncoder β) : AppendEncoder (α × β) where
  encodeInto p acc := eB.encodeInto p.2 (eA.encodeInto p.1 acc)

theorem isAppendEncoder_seq {α β : Type} {eA : AppendEncoder α}
    {eB : AppendEncoder β}
    (hA : IsAppendEncoder eA.encodeInto)
    (hB : IsAppendEncoder eB.encodeInto) :
    IsAppendEncoder (AppendEncoder.seq eA eB).encodeInto := by
  intro p acc
  dsimp only [AppendEncoder.seq]
  rw [hB p.2 (eA.encodeInto p.1 acc), hA p.1 acc, hB p.2 (eA.encodeInto p.1 []),
      List.append_assoc]

theorem toBytes_seq {α β : Type} {eA : AppendEncoder α} {eB : AppendEncoder β}
    (hB : IsAppendEncoder eB.encodeInto) (p : α × β) :
    toBytes (AppendEncoder.seq eA eB).encodeInto p =
      toBytes eA.encodeInto p.1 ++ toBytes eB.encodeInto p.2 :=
  hB p.2 (eA.encodeInto p.1 [])

/-- Contravariant map over an append encoder. -/
@[expose] def AppendEncoder.contramap {α β : Type} (f : β → α)
    (e : AppendEncoder α) : AppendEncoder β where
  encodeInto b acc := e.encodeInto (f b) acc

theorem isAppendEncoder_contramap {α β : Type} (f : β → α)
    {e : AppendEncoder α} (h : IsAppendEncoder e.encodeInto) :
    IsAppendEncoder (e.contramap f).encodeInto :=
  fun b acc => h (f b) acc

/-- Repeated/concatenated append encoder over `List α` (`List.foldl`). -/
@[expose] def AppendEncoder.list {α : Type} (e : AppendEncoder α) :
    AppendEncoder (List α) where
  encodeInto xs acc := xs.foldl (fun a x => e.encodeInto x a) acc

private theorem foldl_appendEncoder {α : Type}
    (encodeInto : α → List UInt8 → List UInt8)
    (h : IsAppendEncoder encodeInto) :
    ∀ (xs : List α) (acc : List UInt8),
      xs.foldl (fun a x => encodeInto x a) acc =
        acc ++ xs.foldl (fun a x => encodeInto x a) []
  | [], acc => by
    dsimp only [List.foldl]
    rw [List.append_nil]
  | x :: xs, acc => by
    dsimp only [List.foldl]
    rw [foldl_appendEncoder encodeInto h xs (encodeInto x acc),
        foldl_appendEncoder encodeInto h xs (encodeInto x []),
        h x acc, List.append_assoc]

theorem isAppendEncoder_list {α : Type} {e : AppendEncoder α}
    (h : IsAppendEncoder e.encodeInto) :
    IsAppendEncoder (AppendEncoder.list e).encodeInto :=
  fun xs acc => foldl_appendEncoder e.encodeInto h xs acc

/-- Length-delimited wrapper around any append encoder. -/
@[expose] def AppendEncoder.lenDelim {α : Type} (e : AppendEncoder α) :
    AppendEncoder α where
  encodeInto a acc := acc ++ encodeLenDelim (toBytes e.encodeInto a)

theorem isAppendEncoder_lenDelim {α : Type} (e : AppendEncoder α) :
    IsAppendEncoder (AppendEncoder.lenDelim e).encodeInto :=
  isAppendEncoder_ofPure (fun a => encodeLenDelim (toBytes e.encodeInto a))

/-- Tagged length-delimited Protobuf field encoder
(`tag(fn, .len) ++ len ++ body`). -/
@[expose] def AppendEncoder.taggedLenDelim {α : Type} (fn : FieldNumber)
    (e : AppendEncoder α) : AppendEncoder α where
  encodeInto a acc :=
    acc ++ encodeTag ⟨fn, .len⟩ ++ encodeLenDelim (toBytes e.encodeInto a)

theorem isAppendEncoder_taggedLenDelim {α : Type} (fn : FieldNumber)
    (e : AppendEncoder α) :
    IsAppendEncoder (AppendEncoder.taggedLenDelim fn e).encodeInto := by
  intro a acc
  dsimp only [AppendEncoder.taggedLenDelim]
  rw [List.nil_append, List.append_assoc]

/-- Prefix byte decoder returning a decoded value and the unconsumed suffix. -/
abbrev ByteDecoder (α : Type) : Type := List UInt8 → Option (α × List UInt8)

/-- Sequential decoder combinator. -/
@[expose] def seqDec {α β : Type} (dA : ByteDecoder α) (dB : ByteDecoder β) :
    ByteDecoder (α × β) :=
  fun bs =>
    (dA bs).bind (fun rA =>
      (dB rA.2).map (fun rB => ((rA.1, rB.1), rB.2)))

/-- Functorial map over a prefix byte decoder. -/
@[expose] def mapDec {α β : Type} (f : α → β) (d : ByteDecoder α) :
    ByteDecoder β :=
  fun bs => (d bs).map (fun r => (f r.1, r.2))

/-- Length-delimited decoder lifting a whole-buffer inner decoder `decInner` to
a prefix byte decoder. -/
@[expose] def lenDelimDec {α : Type} (decInner : List UInt8 → Option α) :
    ByteDecoder α :=
  fun bs =>
    (decodeLenDelim bs).bind (fun r =>
      (decInner r.1).map (fun a => (a, r.2)))

/-- Tagged-field prefix decoder verifying the expected `Tag` before invoking
the field payload decoder. -/
@[expose] def taggedFieldDec {α : Type} (expected : Tag)
    (decPayload : ByteDecoder α) : ByteDecoder α :=
  fun bs =>
    (decodeTag bs).bind (fun r =>
      match Nat.beq r.1.fieldNumber.val expected.fieldNumber.val &&
            WireType.beq r.1.wireType expected.wireType with
      | true => decPayload r.2
      | false => none)

/-- Framing law: decoding `enc a ++ rest` always yields `some (a, rest)` for
arbitrary trailing bytes `rest`. -/
@[expose] def Framed {α : Type} (enc : α → List UInt8)
    (dec : ByteDecoder α) : Prop :=
  ∀ (a : α) (rest : List UInt8), dec (enc a ++ rest) = some (a, rest)

/-- Canonical framing law: both `Framed` (`PrefixDecEnc`) and canonical
non-malleability (`PrefixEncDec`). -/
@[expose] def CanonicalFramed {α : Type} (enc : α → List UInt8)
    (dec : ByteDecoder α) : Prop :=
  Framed enc dec ∧
  ∀ (bs : List UInt8) (a : α) (rest : List UInt8),
    dec bs = some (a, rest) → enc a ++ rest = bs

theorem framed_iff_prefixDecEnc {α : Type} (enc : α → List UInt8)
    (dec : ByteDecoder α) :
    Framed enc dec ↔ PrefixDecEnc (PrefixCodec.mk enc dec) :=
  Iff.rfl

theorem canonicalFramed_iff_prefixLawful {α : Type} (enc : α → List UInt8)
    (dec : ByteDecoder α) :
    CanonicalFramed enc dec ↔
      PrefixDecEnc (PrefixCodec.mk enc dec) ∧
      PrefixEncDec (PrefixCodec.mk enc dec) :=
  Iff.rfl

theorem Framed.prefixFree {α : Type} {enc : α → List UInt8}
    {dec : ByteDecoder α} (h : Framed enc dec) :
    PrefixFree (PrefixCodec.mk enc dec) :=
  prefixFree_of_prefixDecEnc h

theorem Framed.whole_decEnc {α : Type} {enc : α → List UInt8}
    {dec : ByteDecoder α} (h : Framed enc dec) :
    DecEnc (PrefixCodec.mk enc dec).whole :=
  PrefixCodec.whole_decEnc h

theorem CanonicalFramed.whole_lawful {α : Type} {enc : α → List UInt8}
    {dec : ByteDecoder α} (h : CanonicalFramed enc dec) :
    Lawful (PrefixCodec.mk enc dec).whole :=
  ⟨PrefixCodec.whole_decEnc h.1, PrefixCodec.whole_encDec h.2⟩

/-- Lift an `AppendEncoder` with a framed `toBytes` decoder to arbitrary
accumulator prefixes. -/
theorem Framed.of_appendEncoder {α : Type} {e : AppendEncoder α}
    {dec : ByteDecoder α}
    (hApp : IsAppendEncoder e.encodeInto)
    (hF : Framed (toBytes e.encodeInto) dec) (a : α)
    (acc rest : List UInt8) :
    dec (listDrop acc.length (e.encodeInto a acc ++ rest)) = some (a, rest) := by
  rw [hApp a acc, List.append_assoc, listDrop_append_exact acc]
  exact hF a rest

/-- Sequential composition preserves `Framed`. -/
theorem Framed.seq {α β : Type}
    {encA : α → List UInt8} {decA : ByteDecoder α}
    {encB : β → List UInt8} {decB : ByteDecoder β}
    (hA : Framed encA decA) (hB : Framed encB decB) :
    Framed (fun p : α × β => encA p.1 ++ encB p.2) (seqDec decA decB) := by
  intro p rest
  dsimp only [seqDec]
  rw [List.append_assoc, hA p.1 (encB p.2 ++ rest)]
  dsimp only [Option.bind]
  rw [hB p.2 rest]
  rfl

/-- Sequential composition preserves `CanonicalFramed`. -/
theorem CanonicalFramed.seq {α β : Type}
    {encA : α → List UInt8} {decA : ByteDecoder α}
    {encB : β → List UInt8} {decB : ByteDecoder β}
    (hA : CanonicalFramed encA decA) (hB : CanonicalFramed encB decB) :
    CanonicalFramed (fun p : α × β => encA p.1 ++ encB p.2)
      (seqDec decA decB) := by
  refine ⟨Framed.seq hA.1 hB.1, ?_⟩
  intro bs p rest h
  dsimp only [seqDec] at h
  cases h1 : decA bs with
  | none => rw [h1] at h; nomatch h
  | some rA =>
    rw [h1] at h
    dsimp only [Option.bind] at h
    cases h2 : decB rA.2 with
    | none => rw [h2] at h; nomatch h
    | some rB =>
      rw [h2] at h
      dsimp only [Option.map] at h
      injection h with hPair
      injection hPair with hP hRest
      subst hP
      subst hRest
      rw [List.append_assoc, hB.2 rA.2 rB.1 rB.2 h2]
      exact hA.2 bs rA.1 rA.2 h1

/-- Mapping a framed decoder through a left-invertible function `f` with
right-section `g` (`∀ b, f (g b) = b`) yields a framed codec for `β`. -/
theorem Framed.map_left_inv {α β : Type}
    {enc : α → List UInt8} {dec : ByteDecoder α}
    (f : α → β) (g : β → α) (hInv : ∀ b : β, f (g b) = b)
    (hF : Framed enc dec) :
    Framed (fun b => enc (g b)) (mapDec f dec) := by
  intro b rest
  dsimp only [mapDec]
  rw [hF (g b) rest]
  dsimp only [Option.map]
  rw [hInv b]

/-- Mapping a canonically framed codec through a bijection preserves
`CanonicalFramed`. -/
theorem CanonicalFramed.map_bijective {α β : Type}
    {enc : α → List UInt8} {dec : ByteDecoder α}
    (f : α → β) (g : β → α)
    (hFG : ∀ b : β, f (g b) = b) (hGF : ∀ a : α, g (f a) = a)
    (hCF : CanonicalFramed enc dec) :
    CanonicalFramed (fun b => enc (g b)) (mapDec f dec) := by
  refine ⟨Framed.map_left_inv f g hFG hCF.1, ?_⟩
  intro bs b rest h
  dsimp only [mapDec] at h
  cases hD : dec bs with
  | none => rw [hD] at h; nomatch h
  | some r =>
    rw [hD] at h
    dsimp only [Option.map] at h
    injection h with hPair
    injection hPair with hB hRest
    subst hB
    subst hRest
    dsimp only
    rw [hGF r.1]
    exact hCF.2 bs r.1 r.2 hD

/-- Length-delimited framing law: any whole-buffer `DecEnc` codec whose outputs
fit within `< 2^64` bytes becomes `Framed` under `encodeLenDelim` and
`lenDelimDec`. -/
theorem Framed.lenDelim {α : Type} {c : Codec α (List UInt8)}
    (hDecEnc : DecEnc c)
    (hLen : ∀ a : α, (c.enc a).length < u64Bound) :
    Framed (fun a => encodeLenDelim (c.enc a)) (lenDelimDec c.dec) := by
  intro a rest
  dsimp only [lenDelimDec]
  rw [decodeLenDelim_encodeLenDelim (c.enc a) rest (hLen a)]
  dsimp only [Option.bind]
  rw [hDecEnc a]
  rfl

/-- Canonical length-delimited framing law: any whole-buffer `Lawful` codec
whose outputs fit within `< 2^64` bytes becomes `CanonicalFramed` under
`encodeLenDelim` and `lenDelimDec`. -/
theorem CanonicalFramed.lenDelim {α : Type} {c : Codec α (List UInt8)}
    (hLaw : Lawful c)
    (hLen : ∀ a : α, (c.enc a).length < u64Bound) :
    CanonicalFramed (fun a => encodeLenDelim (c.enc a)) (lenDelimDec c.dec) := by
  refine ⟨Framed.lenDelim hLaw.1 hLen, ?_⟩
  intro bs a rest h
  dsimp only [lenDelimDec] at h
  cases hLD : decodeLenDelim bs with
  | none => rw [hLD] at h; nomatch h
  | some r =>
    rw [hLD] at h
    dsimp only [Option.bind] at h
    cases hIn : c.dec r.1 with
    | none => rw [hIn] at h; nomatch h
    | some a' =>
      rw [hIn] at h
      dsimp only [Option.map] at h
      injection h with hPair
      injection hPair with hA hRest
      subst hA
      subst hRest
      dsimp only
      rw [hLaw.2 r.1 a' hIn]
      exact (encodeLenDelim_of_decodeLenDelim hLD).1

/-- Tagged-field framing law: prepending `encodeTag expected` to a `Framed`
payload codec yields a `Framed` tagged-field codec. -/
theorem Framed.taggedField {α : Type} (expected : Tag)
    {enc : α → List UInt8} {dec : ByteDecoder α}
    (hF : Framed enc dec) :
    Framed (fun a => encodeTag expected ++ enc a)
      (taggedFieldDec expected dec) := by
  intro a rest
  dsimp only [taggedFieldDec]
  rw [List.append_assoc]
  have hT := tag_prefixDecEnc expected (enc a ++ rest)
  dsimp only [tagPrefixCodec] at hT
  rw [hT]
  dsimp only [Option.bind]
  rw [nat_beq_refl expected.fieldNumber.val,
      (WireType.beq_iff expected.wireType expected.wireType).mpr rfl]
  exact hF a rest

/-- Canonical tagged-field framing law: prepending `encodeTag expected` to a
`CanonicalFramed` payload codec preserves `CanonicalFramed`. -/
theorem CanonicalFramed.taggedField {α : Type} (expected : Tag)
    {enc : α → List UInt8} {dec : ByteDecoder α}
    (hCF : CanonicalFramed enc dec) :
    CanonicalFramed (fun a => encodeTag expected ++ enc a)
      (taggedFieldDec expected dec) := by
  refine ⟨Framed.taggedField expected hCF.1, ?_⟩
  intro bs a rest h
  dsimp only [taggedFieldDec] at h
  cases hT : decodeTag bs with
  | none => rw [hT] at h; nomatch h
  | some r =>
    rw [hT] at h
    dsimp only [Option.bind] at h
    cases hEq : (Nat.beq r.1.fieldNumber.val expected.fieldNumber.val &&
                 WireType.beq r.1.wireType expected.wireType) with
    | false =>
      rw [hEq] at h
      nomatch h
    | true =>
      rw [hEq] at h
      have hFnEq : r.1.fieldNumber.val = expected.fieldNumber.val :=
        nat_eq_of_beq (bool_and_left hEq)
      have hWtEq : r.1.wireType = expected.wireType :=
        (WireType.beq_iff r.1.wireType expected.wireType).mp
          (bool_and_right hEq)
      have hTagEq : r.1 = expected := Tag.ext hFnEq hWtEq
      rw [List.append_assoc, hCF.2 r.2 a rest h, ← hTagEq]
      exact tag_prefixEncDec bs r.1 r.2 hT

/-- Canonical tagged length-delimited message field framing: combines
`CanonicalFramed.taggedField` with `CanonicalFramed.lenDelim`. -/
theorem CanonicalFramed.taggedLenDelim {α : Type} (fn : FieldNumber)
    {c : Codec α (List UInt8)} (hLaw : Lawful c)
    (hLen : ∀ a : α, (c.enc a).length < u64Bound) :
    CanonicalFramed (fun a => encodeTag ⟨fn, .len⟩ ++ encodeLenDelim (c.enc a))
      (taggedFieldDec ⟨fn, .len⟩ (lenDelimDec c.dec)) :=
  CanonicalFramed.taggedField ⟨fn, .len⟩ (CanonicalFramed.lenDelim hLaw hLen)

/-! ## Part VII: Kernel-Checked Positive & Negative Edge Canaries -/

/-- Positive and negative edge-case canaries covering standard Protobuf binary
tags (fields `1`, `2`, `16`), rejection of field `0` and wire types `6`/`7`,
length-delimited roundtrip, and truncated payload rejection. -/
theorem canary_protoWire_edge :
    encodeTag ⟨⟨1, ⟨by decide, by decide⟩⟩, .varint⟩ = [UInt8.ofNat 0x08] ∧
    encodeTag ⟨⟨2, ⟨by decide, by decide⟩⟩, .len⟩ = [UInt8.ofNat 0x12] ∧
    encodeTag ⟨⟨16, ⟨by decide, by decide⟩⟩, .varint⟩ =
      [UInt8.ofNat 0x80, UInt8.ofNat 0x01] ∧
    decodeTag [UInt8.ofNat 0x00] = none ∧
    decodeTag [UInt8.ofNat 0x0E] = none ∧
    decodeTag [UInt8.ofNat 0x0F] = none ∧
    decodeLenDelim (encodeLenDelim [UInt8.ofNat 1, UInt8.ofNat 2]) =
      some ([UInt8.ofNat 1, UInt8.ofNat 2], []) ∧
    decodeLenDelim [UInt8.ofNat 0x03, UInt8.ofNat 0xAA] = none :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

end Anneal.Codec.ProtoWire

end
