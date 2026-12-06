-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

module
prelude
public import Anneal.Stdlib.Common

public section

namespace Anneal.Stdlib.Char

open Trusted.MirAst Trusted.MirSemantics Anneal.InitLemmas Anneal.MirWp
open Anneal.Stdlib

/-!
# Zero-TCB Verified `core::char` Contracts & MIR Models (`Anneal.Stdlib.Char`)

Pure specifications, algebraic laws, and zero-`CoreCallOp` Profile v2 MIR
models for `core::char`.

**MIR-modeled operations (12 Profile v2 `Body` models + `PureStdlibResultV2`
theorems):**
- `From<char> for u32` (`charToU32Body`)
- `From<u8> for char` (`charFromU8Body`)
- `PartialEq::eq` / `PartialEq::ne` on `char` (`charEqBody`, `charNeBody`)
- `Ord::cmp` on `char` (`charCmpBody`)
- ASCII classification (`is_ascii`, `is_ascii_digit`, `is_ascii_uppercase`,
  `is_ascii_lowercase`)
- ASCII case conversion (`to_ascii_lowercase`)
- UTF-8 / UTF-16 encoded byte/code-unit lengths (`len_utf8`, `len_utf16`)

**Pure specifications & algebraic laws only (6 helpers without MIR bodies):**
- `is_ascii_alphabetic`, `is_ascii_alphanumeric`, `is_ascii_control`,
  `is_ascii_hexdigit`, `to_ascii_uppercase`, `eq_ignore_ascii_case`.

Gap: the 12 MIR bodies use non-core `anneal::stdlib_model::char::*` identities
and by-value signatures rather than captured `&self` sysroot `core::char` MIR,
and the 6 pure-spec-only helpers listed above do not yet have MIR `Body`
models or `PureStdlibResultV2` operational contracts.
-/

/-! ## Scalar Code-Point Bounds -/

/-- Every Lean `Char` has `c.toNat < 0x110000` (`Nat.isValidChar`). -/
theorem char_toNat_lt_unicode_max (c : Char) : c.toNat < 0x110000 := by
  have h : Nat.isValidChar c.val.toNat := c.valid
  cases h with
  | inl hLow => exact Nat.lt_trans hLow (Nat.le_of_ble_eq_true rfl)
  | inr hHigh => exact hHigh.2

/-- Every Lean `Char` satisfies `c.toNat < uintMod .i32`. -/
theorem char_toNat_lt_u32Mod (c : Char) : c.toNat < uintMod .i32 :=
  Nat.lt_trans (char_toNat_lt_unicode_max c)
    (by change 0x110000 < Nat.pow 2 32; exact Nat.le_of_ble_eq_true rfl)

/-! ## Pure Specifications & Algebraic Laws -/

/-- Pure specification of `u32::from(c : char)` (`c as u32`). -/
@[expose] def specCharToU32 (c : Char) : Nat :=
  c.toNat

/-- Pure specification of `char::from(b : u8)` (`b as char`). -/
@[expose] def specCharFromU8 (n : Nat) : Char :=
  Char.ofNat (Nat.mod n 256)

/-- Pure specification of `char::is_ascii`. -/
@[expose] def specCharIsAscii (n : Nat) : Bool :=
  Nat.ble n 0x7f

/-- Pure specification of `char::is_ascii_digit` (`'0'..='9'`). -/
@[expose] def specCharIsAsciiDigit (n : Nat) : Bool :=
  Nat.ble 0x30 n && Nat.ble n 0x39

/-- Pure specification of `char::is_ascii_uppercase` (`'A'..='Z'`). -/
@[expose] def specCharIsAsciiUppercase (n : Nat) : Bool :=
  Nat.ble 0x41 n && Nat.ble n 0x5a

/-- Pure specification of `char::is_ascii_lowercase` (`'a'..='z'`). -/
@[expose] def specCharIsAsciiLowercase (n : Nat) : Bool :=
  Nat.ble 0x61 n && Nat.ble n 0x7a

/-- Pure specification of `char::is_ascii_alphabetic`. -/
@[expose] def specCharIsAsciiAlphabetic (n : Nat) : Bool :=
  specCharIsAsciiUppercase n || specCharIsAsciiLowercase n

/-- Pure specification of `char::is_ascii_alphanumeric`. -/
@[expose] def specCharIsAsciiAlphanumeric (n : Nat) : Bool :=
  specCharIsAsciiAlphabetic n || specCharIsAsciiDigit n

/-- Pure specification of `char::is_ascii_control`. -/
@[expose] def specCharIsAsciiControl (n : Nat) : Bool :=
  Nat.ble n 0x1f || Nat.beq n 0x7f

/-- Pure specification of `char::is_ascii_hexdigit`. -/
@[expose] def specCharIsAsciiHexdigit (n : Nat) : Bool :=
  specCharIsAsciiDigit n ||
    (Nat.ble 0x41 n && Nat.ble n 0x46) ||
    (Nat.ble 0x61 n && Nat.ble n 0x66)

/-- Pure specification of `char::to_ascii_lowercase`. -/
@[expose] def specCharToAsciiLowercase (n : Nat) : Nat :=
  if specCharIsAsciiUppercase n then n + 32 else n

/-- Pure specification of `char::to_ascii_uppercase`. -/
@[expose] def specCharToAsciiUppercase (n : Nat) : Nat :=
  if specCharIsAsciiLowercase n then n - 32 else n

/-- Pure specification of `char::eq_ignore_ascii_case`. -/
@[expose] def specCharEqIgnoreAsciiCase (a b : Nat) : Bool :=
  Nat.beq (specCharToAsciiLowercase a) (specCharToAsciiLowercase b)

/-- Pure specification of `char::len_utf8`. -/
@[expose] def specCharLenUtf8 (n : Nat) : Nat :=
  if Nat.blt n 0x80 then 1
  else if Nat.blt n 0x800 then 2
  else if Nat.blt n 0x10000 then 3
  else 4

/-- Pure specification of `char::len_utf16`. -/
@[expose] def specCharLenUtf16 (n : Nat) : Nat :=
  if Nat.blt n 0x10000 then 1 else 2

/-- Every byte `b < 256` yields `(specCharFromU8 b).toNat = b`. -/
theorem specCharFromU8_toNat {b : Nat} (hLt : b < 256) :
    (specCharFromU8 b).toNat = b := by
  unfold specCharFromU8 Char.ofNat
  rw [nat_mod_eq_of_lt hLt]
  have hVal : Nat.isValidChar b :=
    Or.inl (Nat.lt_trans hLt (Nat.le_of_ble_eq_true rfl))
  rw [dite_eq_left hVal]
  rfl

/-- A code point `n` is ASCII iff `n ≤ 0x7f`. -/
theorem specCharIsAscii_iff (n : Nat) :
    specCharIsAscii n = true ↔ n ≤ 0x7f :=
  nat_ble_iff n 0x7f

theorem specCharIsAsciiDigit_iff (n : Nat) :
    specCharIsAsciiDigit n = true ↔ (0x30 ≤ n ∧ n ≤ 0x39) := by
  unfold specCharIsAsciiDigit
  rw [bool_and_iff, nat_ble_iff, nat_ble_iff]

theorem specCharIsAsciiUppercase_iff (n : Nat) :
    specCharIsAsciiUppercase n = true ↔ (0x41 ≤ n ∧ n ≤ 0x5a) := by
  unfold specCharIsAsciiUppercase
  rw [bool_and_iff, nat_ble_iff, nat_ble_iff]

theorem specCharIsAsciiLowercase_iff (n : Nat) :
    specCharIsAsciiLowercase n = true ↔ (0x61 ≤ n ∧ n ≤ 0x7a) := by
  unfold specCharIsAsciiLowercase
  rw [bool_and_iff, nat_ble_iff, nat_ble_iff]

theorem specCharIsAsciiDigit_isAscii {n : Nat}
    (h : specCharIsAsciiDigit n = true) : specCharIsAscii n = true := by
  let ⟨_, hLe⟩ := (specCharIsAsciiDigit_iff n).mp h
  exact (specCharIsAscii_iff n).mpr (Nat.le_trans hLe (Nat.le_of_ble_eq_true rfl))

theorem specCharIsAsciiUppercase_isAscii {n : Nat}
    (h : specCharIsAsciiUppercase n = true) : specCharIsAscii n = true := by
  let ⟨_, hLe⟩ := (specCharIsAsciiUppercase_iff n).mp h
  exact (specCharIsAscii_iff n).mpr (Nat.le_trans hLe (Nat.le_of_ble_eq_true rfl))

theorem specCharIsAsciiLowercase_isAscii {n : Nat}
    (h : specCharIsAsciiLowercase n = true) : specCharIsAscii n = true := by
  let ⟨_, hLe⟩ := (specCharIsAsciiLowercase_iff n).mp h
  exact (specCharIsAscii_iff n).mpr (Nat.le_trans hLe (Nat.le_of_ble_eq_true rfl))

theorem specCharIsAsciiAlphabetic_isAscii {n : Nat}
    (h : specCharIsAsciiAlphabetic n = true) : specCharIsAscii n = true := by
  unfold specCharIsAsciiAlphabetic at h
  cases hU : specCharIsAsciiUppercase n with
  | true => exact specCharIsAsciiUppercase_isAscii hU
  | false =>
    rw [hU, Bool.false_or] at h
    exact specCharIsAsciiLowercase_isAscii h

theorem specCharIsAsciiAlphanumeric_isAscii {n : Nat}
    (h : specCharIsAsciiAlphanumeric n = true) : specCharIsAscii n = true := by
  unfold specCharIsAsciiAlphanumeric at h
  cases hA : specCharIsAsciiAlphabetic n with
  | true => exact specCharIsAsciiAlphabetic_isAscii hA
  | false =>
    rw [hA, Bool.false_or] at h
    exact specCharIsAsciiDigit_isAscii h

theorem specCharIsAsciiControl_isAscii {n : Nat}
    (h : specCharIsAsciiControl n = true) : specCharIsAscii n = true := by
  unfold specCharIsAsciiControl at h
  cases h1 : Nat.ble n 0x1f with
  | true =>
    exact (specCharIsAscii_iff n).mpr
      (Nat.le_trans ((nat_ble_iff n 0x1f).mp h1) (Nat.le_of_ble_eq_true rfl))
  | false =>
    rw [h1, Bool.false_or] at h
    rw [(nat_beq_iff n 0x7f).mp h]
    rfl

theorem specCharIsAsciiHexdigit_isAscii {n : Nat}
    (h : specCharIsAsciiHexdigit n = true) : specCharIsAscii n = true := by
  unfold specCharIsAsciiHexdigit at h
  cases hD : specCharIsAsciiDigit n with
  | true => exact specCharIsAsciiDigit_isAscii hD
  | false =>
    rw [hD, Bool.false_or] at h
    cases hU : Nat.ble 0x41 n && Nat.ble n 0x46 with
    | true =>
      rw [bool_and_iff, nat_ble_iff, nat_ble_iff] at hU
      exact (specCharIsAscii_iff n).mpr
        (Nat.le_trans hU.2 (Nat.le_of_ble_eq_true rfl))
    | false =>
      rw [hU, Bool.false_or, bool_and_iff, nat_ble_iff, nat_ble_iff] at h
      exact (specCharIsAscii_iff n).mpr
        (Nat.le_trans h.2 (Nat.le_of_ble_eq_true rfl))

/-- ASCII uppercase (`0x41..=0x5a`) and lowercase (`0x61..=0x7a`) are
disjoint. -/
theorem specCharIsAsciiUppercase_lowercase_disjoint (n : Nat) :
    ¬ (specCharIsAsciiUppercase n = true ∧ specCharIsAsciiLowercase n = true) := by
  intro ⟨hU, hL⟩
  let ⟨_, hULe⟩ := (specCharIsAsciiUppercase_iff n).mp hU
  let ⟨hLGe, _⟩ := (specCharIsAsciiLowercase_iff n).mp hL
  have hBad : Nat.ble 0x61 0x5a = true :=
    Nat.ble_eq_true_of_le (Nat.le_trans hLGe hULe)
  cases hBad

private theorem specCharIsAsciiUppercase_false_add32 {n : Nat}
    (h : specCharIsAsciiUppercase n = true) :
    specCharIsAsciiUppercase (n + 32) = false := by
  let ⟨hGe0, _⟩ := (specCharIsAsciiUppercase_iff n).mp h
  cases hU : specCharIsAsciiUppercase (n + 32) with
  | false => rfl
  | true =>
    let ⟨_, hLe2⟩ := (specCharIsAsciiUppercase_iff (n + 32)).mp hU
    have hGe : 0x41 + 32 ≤ n + 32 := Nat.add_le_add_right hGe0 32
    have hBad : Nat.ble (0x41 + 32) 0x5a = true :=
      (nat_ble_iff _ _).mpr (Nat.le_trans hGe hLe2)
    cases hBad

private theorem specCharIsAsciiLowercase_false_sub32 {n : Nat}
    (h : specCharIsAsciiLowercase n = true) :
    specCharIsAsciiLowercase (n - 32) = false := by
  let ⟨_, hLe⟩ := (specCharIsAsciiLowercase_iff n).mp h
  cases hL : specCharIsAsciiLowercase (n - 32) with
  | false => rfl
  | true =>
    let ⟨hGe2, _⟩ := (specCharIsAsciiLowercase_iff (n - 32)).mp hL
    have hSub : n - 32 ≤ 0x7a - 32 := Nat.sub_le_sub_right hLe 32
    have hBad : Nat.ble 0x61 (0x7a - 32) = true :=
      (nat_ble_iff _ _).mpr (Nat.le_trans hGe2 hSub)
    cases hBad

/-- `to_ascii_lowercase` maps `'A'..='Z'` into `'a'..='z'`. -/
theorem specCharToAsciiLowercase_of_uppercase {n : Nat}
    (h : specCharIsAsciiUppercase n = true) :
    specCharIsAsciiLowercase (specCharToAsciiLowercase n) = true := by
  unfold specCharToAsciiLowercase
  rw [h, ite_true_of rfl]
  let ⟨hGe, hLe⟩ := (specCharIsAsciiUppercase_iff n).mp h
  exact (specCharIsAsciiLowercase_iff (n + 32)).mpr
    ⟨Nat.add_le_add_right hGe 32, Nat.add_le_add_right hLe 32⟩

/-- `to_ascii_uppercase` maps `'a'..='z'` into `'A'..='Z'`. -/
theorem specCharToAsciiUppercase_of_lowercase {n : Nat}
    (h : specCharIsAsciiLowercase n = true) :
    specCharIsAsciiUppercase (specCharToAsciiUppercase n) = true := by
  unfold specCharToAsciiUppercase
  rw [h, ite_true_of rfl]
  let ⟨hGe, hLe⟩ := (specCharIsAsciiLowercase_iff n).mp h
  have h1 : 0x61 - 32 ≤ n - 32 := Nat.sub_le_sub_right hGe 32
  have h2 : n - 32 ≤ 0x7a - 32 := Nat.sub_le_sub_right hLe 32
  exact (specCharIsAsciiUppercase_iff (n - 32)).mpr ⟨h1, h2⟩

/-- `to_ascii_lowercase` is idempotent. -/
theorem specCharToAsciiLowercase_idem (n : Nat) :
    specCharToAsciiLowercase (specCharToAsciiLowercase n) =
      specCharToAsciiLowercase n := by
  cases h : specCharIsAsciiUppercase n with
  | false =>
    have hSpec : specCharToAsciiLowercase n = n := by
      unfold specCharToAsciiLowercase
      rw [h, ite_false_of (fun hc => by cases hc)]
    rw [hSpec]
    exact hSpec
  | true =>
    have hSpec : specCharToAsciiLowercase n = n + 32 := by
      unfold specCharToAsciiLowercase
      rw [h, ite_true_of rfl]
    rw [hSpec]
    unfold specCharToAsciiLowercase
    rw [specCharIsAsciiUppercase_false_add32 h,
      ite_false_of (fun hc => by cases hc)]

/-- `to_ascii_uppercase` is idempotent. -/
theorem specCharToAsciiUppercase_idem (n : Nat) :
    specCharToAsciiUppercase (specCharToAsciiUppercase n) =
      specCharToAsciiUppercase n := by
  cases h : specCharIsAsciiLowercase n with
  | false =>
    have hSpec : specCharToAsciiUppercase n = n := by
      unfold specCharToAsciiUppercase
      rw [h, ite_false_of (fun hc => by cases hc)]
    rw [hSpec]
    exact hSpec
  | true =>
    have hSpec : specCharToAsciiUppercase n = n - 32 := by
      unfold specCharToAsciiUppercase
      rw [h, ite_true_of rfl]
    rw [hSpec]
    unfold specCharToAsciiUppercase
    rw [specCharIsAsciiLowercase_false_sub32 h,
      ite_false_of (fun hc => by cases hc)]

/-- `eq_ignore_ascii_case` is reflexive and symmetric. -/
theorem specCharEqIgnoreAsciiCase_refl (n : Nat) :
    specCharEqIgnoreAsciiCase n n = true :=
  (nat_beq_iff _ _).mpr rfl

theorem specCharEqIgnoreAsciiCase_symm (a b : Nat) :
    specCharEqIgnoreAsciiCase a b = specCharEqIgnoreAsciiCase b a := by
  unfold specCharEqIgnoreAsciiCase
  cases h : Nat.beq (specCharToAsciiLowercase a) (specCharToAsciiLowercase b) with
  | true =>
    exact ((nat_beq_iff _ _).mpr ((nat_beq_iff _ _).mp h).symm).symm
  | false =>
    cases h2 : Nat.beq (specCharToAsciiLowercase b) (specCharToAsciiLowercase a) with
    | false => rfl
    | true =>
      have ht := (nat_beq_iff _ _).mpr ((nat_beq_iff _ _).mp h2).symm
      rw [h] at ht
      cases ht

/-- `specCharLenUtf8 n` is always in `{1, 2, 3, 4}`. -/
theorem specCharLenUtf8_bounds (n : Nat) :
    1 ≤ specCharLenUtf8 n ∧ specCharLenUtf8 n ≤ 4 := by
  unfold specCharLenUtf8
  cases Nat.blt n 0x80 with
  | true => exact ⟨Nat.le_refl 1, Nat.le_of_ble_eq_true rfl⟩
  | false =>
    cases Nat.blt n 0x800 with
    | true =>
      exact ⟨Nat.le_of_ble_eq_true rfl, Nat.le_of_ble_eq_true rfl⟩
    | false =>
      cases Nat.blt n 0x10000 with
      | true =>
        exact ⟨Nat.le_of_ble_eq_true rfl, Nat.le_of_ble_eq_true rfl⟩
      | false =>
        exact ⟨Nat.le_of_ble_eq_true rfl, Nat.le_refl 4⟩

/-- `specCharLenUtf8 n = 1 ↔ specCharIsAscii n = true`. -/
theorem specCharLenUtf8_eq_one_iff_isAscii (n : Nat) :
    specCharLenUtf8 n = 1 ↔ specCharIsAscii n = true := by
  unfold specCharLenUtf8 specCharIsAscii
  cases h1 : Nat.blt n 0x80 with
  | true =>
    have hLt : n < 0x80 := (nat_blt_iff n 0x80).mp h1
    have hLe : Nat.ble n 0x7f = true :=
      (nat_ble_iff n 0x7f).mpr (Nat.le_sub_one_of_lt hLt)
    exact ⟨fun _ => hLe, fun _ => rfl⟩
  | false =>
    have hGe : 0x80 ≤ n := (nat_blt_false_iff n 0x80).mp h1
    have hNotLe : Nat.ble n 0x7f = false := by
      cases hb : Nat.ble n 0x7f with
      | false => rfl
      | true =>
        have hBad : 0x80 ≤ 0x7f := Nat.le_trans hGe ((nat_ble_iff n 0x7f).mp hb)
        cases (Nat.ble_eq_true_of_le hBad : Nat.ble 0x80 0x7f = true)
    rw [hNotLe]
    constructor
    · intro hEq
      cases h2 : Nat.blt n 0x800 with
      | true => rw [h2] at hEq; cases hEq
      | false =>
        rw [h2] at hEq
        cases h3 : Nat.blt n 0x10000 with
        | true => rw [h3] at hEq; cases hEq
        | false => rw [h3] at hEq; cases hEq
    · intro hF; cases hF

/-- `specCharLenUtf16 n` is always `1` or `2`. -/
theorem specCharLenUtf16_bounds (n : Nat) :
    1 ≤ specCharLenUtf16 n ∧ specCharLenUtf16 n ≤ 2 := by
  unfold specCharLenUtf16
  cases Nat.blt n 0x10000 with
  | true => exact ⟨Nat.le_refl 1, Nat.le_of_ble_eq_true rfl⟩
  | false => exact ⟨Nat.le_of_ble_eq_true rfl, Nat.le_refl 2⟩

/-! ## Pure-MIR Bodies (Zero `CoreCallOp`) -/

/-- Pure-MIR `Body` for `u32::from(c : char)` (`c as u32`).
Locals: `_0 : u32`, `_1 : char`. -/
@[expose] noncomputable def charToU32Body : Body :=
  { identity := "anneal::stdlib_model::char::to_u32"
    argumentCount := 1
    isUnsafe := false
    isExternal := false
    abi := .rust
    locals := [.int .i32 false, .char]
    basicBlocks := [
      { statements := [
          .assign ⟨0, []⟩ (.cast .intToInt (.copy ⟨1, []⟩) (.int .i32 false))
        ]
        terminator := .return_ }
    ] }

/-- Pure-MIR `Body` for `char::from(b : u8)` (`b as char`).
Locals: `_0 : char`, `_1 : u8`. -/
@[expose] noncomputable def charFromU8Body : Body :=
  { identity := "anneal::stdlib_model::char::from_u8"
    argumentCount := 1
    isUnsafe := false
    isExternal := false
    abi := .rust
    locals := [.char, .int .i8 false]
    basicBlocks := [
      { statements := [
          .assign ⟨0, []⟩ (.cast .intToInt (.copy ⟨1, []⟩) .char)
        ]
        terminator := .return_ }
    ] }

/-- Pure-MIR `Body` for `PartialEq::eq` on `char`.
Locals: `_0 : bool`, `_1 : char`, `_2 : char`. -/
@[expose] noncomputable def charEqBody : Body :=
  { identity := "anneal::stdlib_model::char::eq"
    argumentCount := 2
    isUnsafe := false
    isExternal := false
    abi := .rust
    locals := [.bool, .char, .char]
    basicBlocks := [
      { statements := [
          .assign ⟨0, []⟩ (.binaryOp .eq (.copy ⟨1, []⟩) (.copy ⟨2, []⟩))
        ]
        terminator := .return_ }
    ] }

/-- Pure-MIR `Body` for `PartialEq::ne` on `char`.
Locals: `_0 : bool`, `_1 : char`, `_2 : char`. -/
@[expose] noncomputable def charNeBody : Body :=
  { identity := "anneal::stdlib_model::char::ne"
    argumentCount := 2
    isUnsafe := false
    isExternal := false
    abi := .rust
    locals := [.bool, .char, .char]
    basicBlocks := [
      { statements := [
          .assign ⟨0, []⟩ (.binaryOp .ne (.copy ⟨1, []⟩) (.copy ⟨2, []⟩))
        ]
        terminator := .return_ }
    ] }

/-- Pure-MIR `Body` for `Ord::cmp` on `char`.
Locals: `_0 : Ordering`, `_1 : char`, `_2 : char`. -/
@[expose] noncomputable def charCmpBody : Body :=
  { identity := "anneal::stdlib_model::char::cmp"
    argumentCount := 2
    isUnsafe := false
    isExternal := false
    abi := .rust
    locals := [.ordering, .char, .char]
    basicBlocks := [
      { statements := [
          .assign ⟨0, []⟩ (.binaryOp .cmp (.copy ⟨1, []⟩) (.copy ⟨2, []⟩))
        ]
        terminator := .return_ }
    ] }

/-- Pure-MIR `Body` for `char::is_ascii(c : char) -> bool`.
Locals: `_0 : bool`, `_1 : char`, `_2 : u32`. -/
@[expose] noncomputable def charIsAsciiBody : Body :=
  { identity := "anneal::stdlib_model::char::is_ascii"
    argumentCount := 1
    isUnsafe := false
    isExternal := false
    abi := .rust
    locals := [.bool, .char, .int .i32 false]
    basicBlocks := [
      { statements := [
          .assign ⟨2, []⟩ (.cast .intToInt (.copy ⟨1, []⟩) (.int .i32 false)),
          .assign ⟨0, []⟩
            (.binaryOp .le (.copy ⟨2, []⟩)
              (.constant ⟨.int .i32 false, .scalar (BitVec.ofNat 128 0x7f)⟩))
        ]
        terminator := .return_ }
    ] }

/-- Parametric Pure-MIR `Body` for inclusive `u32` range check on `c as u32`
(`lo <= c as u32 && c as u32 <= hi`). Locals: `_0 : bool`, `_1 : char`,
`_2 : u32`, `_3 : bool`. -/
@[expose] noncomputable def charInRangeBody (ident : String) (lo hi : Nat) :
    Body :=
  { identity := ident
    argumentCount := 1
    isUnsafe := false
    isExternal := false
    abi := .rust
    locals := [.bool, .char, .int .i32 false, .bool]
    basicBlocks := [
      -- bb0: _2 = _1 as u32; _3 = (lo <= _2); switchInt(_3) [1: bb1, _: bb2]
      { statements := [
          .assign ⟨2, []⟩ (.cast .intToInt (.copy ⟨1, []⟩) (.int .i32 false)),
          .assign ⟨3, []⟩
            (.binaryOp .le
              (.constant ⟨.int .i32 false, .scalar (BitVec.ofNat 128 lo)⟩)
              (.copy ⟨2, []⟩))
        ]
        terminator := .switchInt (.copy ⟨3, []⟩)
          { branches := [(1, 1)], otherwise := 2 } },
      -- bb1: _0 = (_2 <= hi); return
      { statements := [
          .assign ⟨0, []⟩
            (.binaryOp .le (.copy ⟨2, []⟩)
              (.constant ⟨.int .i32 false, .scalar (BitVec.ofNat 128 hi)⟩))
        ]
        terminator := .return_ },
      -- bb2: _0 = false; return
      { statements := [
          .assign ⟨0, []⟩ (.use (.constant ⟨.bool, .scalar 0⟩))
        ]
        terminator := .return_ }
    ] }

/-- Pure-MIR `Body` for `char::is_ascii_digit(c : char) -> bool`. -/
@[expose] noncomputable def charIsAsciiDigitBody : Body :=
  charInRangeBody "anneal::stdlib_model::char::is_ascii_digit" 0x30 0x39

/-- Pure-MIR `Body` for `char::is_ascii_uppercase(c : char) -> bool`. -/
@[expose] noncomputable def charIsAsciiUppercaseBody : Body :=
  charInRangeBody "anneal::stdlib_model::char::is_ascii_uppercase" 0x41 0x5a

/-- Pure-MIR `Body` for `char::is_ascii_lowercase(c : char) -> bool`. -/
@[expose] noncomputable def charIsAsciiLowercaseBody : Body :=
  charInRangeBody "anneal::stdlib_model::char::is_ascii_lowercase" 0x61 0x7a

/-- Pure-MIR `Body` for `char::to_ascii_lowercase(c : char) -> char`.
Locals: `_0 : char`, `_1 : char`, `_2 : u32`, `_3 : bool`, `_4 : bool`,
`_5 : u8`, `_6 : u8`. -/
@[expose] noncomputable def charToAsciiLowercaseBody : Body :=
  { identity := "anneal::stdlib_model::char::to_ascii_lowercase"
    argumentCount := 1
    isUnsafe := false
    isExternal := false
    abi := .rust
    locals := [.char, .char, .int .i32 false, .bool, .bool,
      .int .i8 false, .int .i8 false]
    basicBlocks := [
      -- bb0: _2 = _1 as u32; _3 = (0x41 <= _2); switchInt(_3) [1: bb1, _: bb3]
      { statements := [
          .assign ⟨2, []⟩ (.cast .intToInt (.copy ⟨1, []⟩) (.int .i32 false)),
          .assign ⟨3, []⟩
            (.binaryOp .le
              (.constant ⟨.int .i32 false, .scalar (BitVec.ofNat 128 0x41)⟩)
              (.copy ⟨2, []⟩))
        ]
        terminator := .switchInt (.copy ⟨3, []⟩)
          { branches := [(1, 1)], otherwise := 3 } },
      -- bb1: _4 = (_2 <= 0x5a); switchInt(_4) [1: bb2, _: bb3]
      { statements := [
          .assign ⟨4, []⟩
            (.binaryOp .le (.copy ⟨2, []⟩)
              (.constant ⟨.int .i32 false, .scalar (BitVec.ofNat 128 0x5a)⟩))
        ]
        terminator := .switchInt (.copy ⟨4, []⟩)
          { branches := [(1, 2)], otherwise := 3 } },
      -- bb2 ('A'..='Z'): _5 = _1 as u8; _6 = _5 + 32u8; _0 = _6 as char;
      -- return
      { statements := [
          .assign ⟨5, []⟩ (.cast .intToInt (.copy ⟨1, []⟩) (.int .i8 false)),
          .assign ⟨6, []⟩
            (.binaryOp .add (.copy ⟨5, []⟩)
              (.constant ⟨.int .i8 false, .scalar (BitVec.ofNat 128 32)⟩)),
          .assign ⟨0, []⟩ (.cast .intToInt (.copy ⟨6, []⟩) .char)
        ]
        terminator := .return_ },
      -- bb3 (not uppercase): _0 = _1; return
      { statements := [
          .assign ⟨0, []⟩ (.use (.copy ⟨1, []⟩))
        ]
        terminator := .return_ }
    ] }

/-- Pure-MIR `Body` for `char::len_utf8(c : char) -> usize`.
Locals: `_0 : usize`, `_1 : char`, `_2 : u32`, `_3 : bool`, `_4 : bool`,
`_5 : bool`. -/
@[expose] noncomputable def charLenUtf8Body : Body :=
  { identity := "anneal::stdlib_model::char::len_utf8"
    argumentCount := 1
    isUnsafe := false
    isExternal := false
    abi := .rust
    locals := [.int .isize false, .char, .int .i32 false, .bool, .bool, .bool]
    basicBlocks := [
      -- bb0: _2 = _1 as u32; _3 = (_2 < 0x80); switchInt(_3) [1: bb1, _: bb2]
      { statements := [
          .assign ⟨2, []⟩ (.cast .intToInt (.copy ⟨1, []⟩) (.int .i32 false)),
          .assign ⟨3, []⟩
            (.binaryOp .lt (.copy ⟨2, []⟩)
              (.constant ⟨.int .i32 false, .scalar (BitVec.ofNat 128 0x80)⟩))
        ]
        terminator := .switchInt (.copy ⟨3, []⟩)
          { branches := [(1, 1)], otherwise := 2 } },
      -- bb1 (< 0x80): _0 = 1usize; return
      { statements := [
          .assign ⟨0, []⟩
            (.use (.constant ⟨.int .isize false, .scalar 1⟩))
        ]
        terminator := .return_ },
      -- bb2: _4 = (_2 < 0x800); switchInt(_4) [1: bb3, _: bb4]
      { statements := [
          .assign ⟨4, []⟩
            (.binaryOp .lt (.copy ⟨2, []⟩)
              (.constant ⟨.int .i32 false, .scalar (BitVec.ofNat 128 0x800)⟩))
        ]
        terminator := .switchInt (.copy ⟨4, []⟩)
          { branches := [(1, 3)], otherwise := 4 } },
      -- bb3 (< 0x800): _0 = 2usize; return
      { statements := [
          .assign ⟨0, []⟩
            (.use (.constant ⟨.int .isize false, .scalar 2⟩))
        ]
        terminator := .return_ },
      -- bb4: _5 = (_2 < 0x10000); switchInt(_5) [1: bb5, _: bb6]
      { statements := [
          .assign ⟨5, []⟩
            (.binaryOp .lt (.copy ⟨2, []⟩)
              (.constant ⟨.int .i32 false, .scalar (BitVec.ofNat 128 0x10000)⟩))
        ]
        terminator := .switchInt (.copy ⟨5, []⟩)
          { branches := [(1, 5)], otherwise := 6 } },
      -- bb5 (< 0x10000): _0 = 3usize; return
      { statements := [
          .assign ⟨0, []⟩
            (.use (.constant ⟨.int .isize false, .scalar 3⟩))
        ]
        terminator := .return_ },
      -- bb6 (>= 0x10000): _0 = 4usize; return
      { statements := [
          .assign ⟨0, []⟩
            (.use (.constant ⟨.int .isize false, .scalar 4⟩))
        ]
        terminator := .return_ }
    ] }

/-- Pure-MIR `Body` for `char::len_utf16(c : char) -> usize`.
Locals: `_0 : usize`, `_1 : char`, `_2 : u32`, `_3 : bool`. -/
@[expose] noncomputable def charLenUtf16Body : Body :=
  { identity := "anneal::stdlib_model::char::len_utf16"
    argumentCount := 1
    isUnsafe := false
    isExternal := false
    abi := .rust
    locals := [.int .isize false, .char, .int .i32 false, .bool]
    basicBlocks := [
      -- bb0: _2 = _1 as u32; _3 = (_2 < 0x10000); switchInt(_3)
      -- [1: bb1, _: bb2]
      { statements := [
          .assign ⟨2, []⟩ (.cast .intToInt (.copy ⟨1, []⟩) (.int .i32 false)),
          .assign ⟨3, []⟩
            (.binaryOp .lt (.copy ⟨2, []⟩)
              (.constant ⟨.int .i32 false, .scalar (BitVec.ofNat 128 0x10000)⟩))
        ]
        terminator := .switchInt (.copy ⟨3, []⟩)
          { branches := [(1, 1)], otherwise := 2 } },
      -- bb1 (< 0x10000): _0 = 1usize; return
      { statements := [
          .assign ⟨0, []⟩
            (.use (.constant ⟨.int .isize false, .scalar 1⟩))
        ]
        terminator := .return_ },
      -- bb2 (>= 0x10000): _0 = 2usize; return
      { statements := [
          .assign ⟨0, []⟩
            (.use (.constant ⟨.int .isize false, .scalar 2⟩))
        ]
        terminator := .return_ }
    ] }

/-! ## Operational Execution Proofs (Profile v2) -/

private theorem evalRvalueV2_cast_char_to_uint {bodyLocals : List MirTy}
    {locals locals1 : List LocalSlot} {mem mem1 : MemoryState}
    {w : IntWidth} {opnd : Operand} {c : Char}
    (hOp : evalOperandToSlotV2 bodyLocals locals mem opnd =
      .ok (.char, some (.char c), locals1, mem1)) :
    evalRvalueV2 bodyLocals locals mem (.int w false)
        (.cast .intToInt opnd (.int w false)) =
      .ok (.scalar (mkUint w c.toNat), locals1, mem1) := by
  unfold evalRvalueV2
  dsimp only
  rw [hOp]
  dsimp only
  have hNotEq : (!MirTy.beq (.int w false) (.int w false)) = false := by
    rw [mirTy_int_beq_refl w false]; rfl
  rw [hNotEq, ite_false_of (fun hc => by cases hc)]
  rfl

private theorem evalRvalueV2_cast_u8_to_char {bodyLocals : List MirTy}
    {locals locals1 : List LocalSlot} {mem mem1 : MemoryState}
    {opnd : Operand} {sv : ScalarVal}
    (hW : sv.width = .i8) (hS : sv.signed = false)
    (hOp : evalOperandToSlotV2 bodyLocals locals mem opnd =
      .ok (.int .i8 false, some (.scalar sv), locals1, mem1)) :
    evalRvalueV2 bodyLocals locals mem .char (.cast .intToInt opnd .char) =
      .ok (.char (Char.ofNat (uintVal sv)), locals1, mem1) := by
  unfold evalRvalueV2
  dsimp only
  rw [hOp]
  dsimp only
  rw [ite_false_of (fun hc => by cases hc)]
  unfold evalIntToIntCast intLikeBits uintVal
  dsimp only
  rw [hS, ite_false_of (fun hc => by cases hc)]
  dsimp only
  rw [hW]
  have hLt : (truncateBits .i8 sv.bits).toNat < uintMod .i8 := by
    rw [toNat_truncateBits]; exact nat_mod_lt _ (uintMod_pos .i8)
  have hMod : uintMod .i8 = 256 := rfl
  have hBle : Nat.ble (truncateBits .i8 sv.bits).toNat 255 = true :=
    (nat_ble_iff _ _).mpr (Nat.le_sub_one_of_lt (hMod ▸ hLt))
  rw [hBle]
  rfl

private theorem evalBinOp_u32_le_const (n k : Nat)
    (hn : n < uintMod .i32) (hk : k < uintMod .i32) :
    evalBinOp .le (.scalar (mkUint .i32 n)) (.scalar (mkUint .i32 k)) =
      .ok (.bool (Nat.ble n k)) := by
  change (if !(IntWidth.beq .i32 .i32 && (false == false)) then
      Except.error FaultKind.unsupported
    else Except.ok (Val.bool (decide (decodeScalar (mkUint .i32 n) ≤
      decodeScalar (mkUint .i32 k))))) = _
  rw [stdlib_intWidth_beq_refl .i32,
    show (!(true && (false == false))) = false from rfl,
    ite_false_of (fun hc => by cases hc),
    stdlib_decodeScalar_eq_uintVal (sv := mkUint .i32 n) rfl,
    stdlib_decodeScalar_eq_uintVal (sv := mkUint .i32 k) rfl,
    uintVal_mkUint, uintVal_mkUint,
    nat_mod_eq_of_lt hn, nat_mod_eq_of_lt hk]
  change Except.ok (Val.bool (decide (Int.ofNat n ≤ Int.ofNat k))) =
    Except.ok (Val.bool (Nat.ble n k))
  cases h : Nat.ble n k with
  | true =>
    rw [decide_eq_true ((int_ofNat_le_iff _ _).mpr ((nat_ble_iff _ _).mp h))]
  | false =>
    have hNle : ¬ (Int.ofNat n ≤ Int.ofNat k) := fun hi => by
      have ht := (nat_ble_iff _ _).mpr ((int_ofNat_le_iff _ _).mp hi)
      rw [h] at ht; cases ht
    rw [decide_eq_false hNle]

private theorem evalBinOp_u32_lt_const (n k : Nat)
    (hn : n < uintMod .i32) (hk : k < uintMod .i32) :
    evalBinOp .lt (.scalar (mkUint .i32 n)) (.scalar (mkUint .i32 k)) =
      .ok (.bool (Nat.blt n k)) := by
  change (if !(IntWidth.beq .i32 .i32 && (false == false)) then
      Except.error FaultKind.unsupported
    else Except.ok (Val.bool (decide (decodeScalar (mkUint .i32 n) <
      decodeScalar (mkUint .i32 k))))) = _
  rw [stdlib_intWidth_beq_refl .i32,
    show (!(true && (false == false))) = false from rfl,
    ite_false_of (fun hc => by cases hc),
    stdlib_decodeScalar_eq_uintVal (sv := mkUint .i32 n) rfl,
    stdlib_decodeScalar_eq_uintVal (sv := mkUint .i32 k) rfl,
    uintVal_mkUint, uintVal_mkUint,
    nat_mod_eq_of_lt hn, nat_mod_eq_of_lt hk]
  change Except.ok (Val.bool (decide (Int.ofNat n < Int.ofNat k))) =
    Except.ok (Val.bool (Nat.blt n k))
  cases h : Nat.blt n k with
  | true =>
    rw [decide_eq_true ((int_ofNat_lt_iff _ _).mpr ((nat_blt_iff _ _).mp h))]
  | false =>
    have hNlt : ¬ (Int.ofNat n < Int.ofNat k) := fun hi => by
      have ht := (nat_blt_iff _ _).mpr ((int_ofNat_lt_iff _ _).mp hi)
      rw [h] at ht; cases ht
    rw [decide_eq_false hNlt]

private theorem u32_const_eval {bodyLocals : List MirTy}
    {locals : List LocalSlot} {mem : MemoryState} {k : Nat}
    (hk : k < uintMod .i32) :
    evalPrimitiveOperandV2 bodyLocals locals mem
      (.constant ⟨.int .i32 false, .scalar (BitVec.ofNat 128 k)⟩) =
      .ok (.scalar (mkUint .i32 k), locals, mem) := by
  unfold evalPrimitiveOperandV2 evalOperandToSlotV2 evalConstLit
  dsimp only
  have hTr : truncateBits .i32 (BitVec.ofNat 128 k) = BitVec.ofNat 128 k :=
    stdlib_truncateBits_ofNat_of_lt hk
  have hNe : (truncateBits .i32 (BitVec.ofNat 128 k) != BitVec.ofNat 128 k) =
      false := by
    rw [hTr]; exact bne_self_eq_false _
  rw [hNe]
  rfl

private theorem char_ofNat_toNat_eq (c : Char) : Char.ofNat c.toNat = c := by
  have hV : Nat.isValidChar c.toNat := c.valid
  unfold Char.ofNat
  rw [dite_eq_left hV]
  apply Char.ext
  cases c with
  | mk cv _ =>
    cases cv with
    | ofBitVec cbv =>
      apply congrArg UInt32.ofBitVec
      exact bitVec_eq_of_toNat_eq rfl

/-- Universal operational contract for `u32::from(c : char)`. -/
theorem charToU32_exec (cm : CallerMemory) (c : Char)
    (hCM : validCallerMemory cm = true) :
    PureStdlibResultV2 charToU32Body
      { args := [.char c], callerMem := cm }
      (.scalar (mkUint .i32 (specCharToU32 c))) := by
  have hInit : initStateV2 (stdlibProg charToU32Body)
      { args := [.char c], callerMem := cm } =
      .ok (stdlibState cm 0 0 [.immediate none, .immediate (some (.char c))]) :=
    stdlib_init_ok hCM rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
  apply pureStdlibResultV2_of_runs hInit
  apply runsV2_step (s' := stdlibState cm 0 1
    [.immediate (some (.scalar (mkUint .i32 c.toNat))),
     .immediate (some (.char c))])
  · exact stdlib_assign_local_ok rfl rfl rfl
      (evalRvalueV2_cast_char_to_uint rfl)
      (stdlib_writePlaceDestV2_local_imm (checkValV2_mkUint .i32 c.toNat) rfl rfl)
      rfl
  apply runsV2_done (out := .returned ⟨.scalar (mkUint .i32 (specCharToU32 c)), cm⟩)
  · exact stdlib_return_ok hCM rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
  · rfl

/-- Universal operational contract for `char::from(b : u8)`. -/
theorem charFromU8_exec (cm : CallerMemory) (sv : ScalarVal)
    (hCM : validCallerMemory cm = true)
    (hSv : checkVal (.scalar sv) (.int .i8 false) = true) :
    PureStdlibResultV2 charFromU8Body
      { args := [.scalar sv], callerMem := cm }
      (.char (specCharFromU8 (uintVal sv))) := by
  let ⟨hW, hS, _⟩ := checkVal_uint_elim hSv
  have hChkArgs : checkArgsMatchV2 [.scalar sv] [.int .i8 false] = true := by
    unfold checkArgsMatchV2
    change checkVal (.scalar sv) (.int .i8 false) && true = true
    rw [hSv]; rfl
  have hInit : initStateV2 (stdlibProg charFromU8Body)
      { args := [.scalar sv], callerMem := cm } =
      .ok (stdlibState cm 0 0 [.immediate none, .immediate (some (.scalar sv))]) :=
    stdlib_init_ok hCM rfl rfl rfl rfl rfl rfl rfl hChkArgs rfl rfl rfl rfl rfl
  apply pureStdlibResultV2_of_runs hInit
  apply runsV2_step (s' := stdlibState cm 0 1
    [.immediate (some (.char (Char.ofNat (uintVal sv)))),
     .immediate (some (.scalar sv))])
  · exact stdlib_assign_local_ok rfl rfl rfl
      (evalRvalueV2_cast_u8_to_char hW hS rfl)
      (stdlib_writePlaceDestV2_local_imm rfl rfl rfl)
      rfl
  have hEq : Char.ofNat (uintVal sv) = specCharFromU8 (uintVal sv) := by
    unfold specCharFromU8
    have hLt : uintVal sv < 256 := by
      have h1 : uintVal sv < uintMod sv.width := uintVal_lt_uintMod sv
      rw [hW] at h1
      exact h1
    rw [nat_mod_eq_of_lt hLt]
  apply runsV2_done (out := .returned ⟨.char (specCharFromU8 (uintVal sv)), cm⟩)
  · rw [← hEq]
    exact stdlib_return_ok hCM rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
  · rfl

/-- Universal operational contract for `PartialEq::eq` on `char`. -/
theorem charEq_exec (cm : CallerMemory) (a b : Char)
    (hCM : validCallerMemory cm = true) :
    PureStdlibResultV2 charEqBody
      { args := [.char a, .char b], callerMem := cm }
      (.bool (Nat.beq a.toNat b.toNat)) := by
  have hInit : initStateV2 (stdlibProg charEqBody)
      { args := [.char a, .char b], callerMem := cm } =
      .ok (stdlibState cm 0 0
        [.immediate none, .immediate (some (.char a)),
         .immediate (some (.char b))]) :=
    stdlib_init_ok hCM rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
  apply pureStdlibResultV2_of_runs hInit
  have hOp : evalBinOp .eq (.char a) (.char b) =
      .ok (.bool (Nat.beq a.toNat b.toNat)) := by
    unfold evalBinOp
    dsimp only
    cases h : Nat.beq a.toNat b.toNat with
    | true =>
      have hNat := (nat_beq_iff a.toNat b.toNat).mp h
      have hInt : (Int.ofNat a.toNat == Int.ofNat b.toNat) = true := by
        rw [hNat]
        exact decide_eq_true rfl
      rw [hInt]
    | false =>
      have hNe : (Int.ofNat a.toNat == Int.ofNat b.toNat) = false := by
        refine decide_eq_false (fun hEq => ?_)
        have ht := (nat_beq_iff a.toNat b.toNat).mpr (Int.ofNat.inj hEq)
        rw [h] at ht; cases ht
      rw [hNe]
  apply runsV2_step (s' := stdlibState cm 0 1
    [.immediate (some (.bool (Nat.beq a.toNat b.toNat))),
     .immediate (some (.char a)), .immediate (some (.char b))])
  · exact stdlib_assign_local_ok rfl rfl rfl
      (stdlib_evalRvalueV2_binaryOp_ok (fun h => by cases h) rfl rfl hOp)
      rfl rfl
  apply runsV2_done (out := .returned ⟨.bool (Nat.beq a.toNat b.toNat), cm⟩)
  · exact stdlib_return_ok hCM rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
  · rfl

/-- Universal operational contract for `PartialEq::ne` on `char`. -/
theorem charNe_exec (cm : CallerMemory) (a b : Char)
    (hCM : validCallerMemory cm = true) :
    PureStdlibResultV2 charNeBody
      { args := [.char a, .char b], callerMem := cm }
      (.bool (!Nat.beq a.toNat b.toNat)) := by
  have hInit : initStateV2 (stdlibProg charNeBody)
      { args := [.char a, .char b], callerMem := cm } =
      .ok (stdlibState cm 0 0
        [.immediate none, .immediate (some (.char a)),
         .immediate (some (.char b))]) :=
    stdlib_init_ok hCM rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
  apply pureStdlibResultV2_of_runs hInit
  have hOp : evalBinOp .ne (.char a) (.char b) =
      .ok (.bool (!Nat.beq a.toNat b.toNat)) := by
    unfold evalBinOp
    dsimp only
    cases h : Nat.beq a.toNat b.toNat with
    | true =>
      have hNat := (nat_beq_iff a.toNat b.toNat).mp h
      have hInt : (Int.ofNat a.toNat != Int.ofNat b.toNat) = false := by
        rw [hNat]
        have hT : (Int.ofNat b.toNat == Int.ofNat b.toNat) = true :=
          decide_eq_true rfl
        change (!(Int.ofNat b.toNat == Int.ofNat b.toNat)) = false
        rw [hT]
        rfl
      rw [hInt]
      rfl
    | false =>
      have hNe : (Int.ofNat a.toNat != Int.ofNat b.toNat) = true := by
        have hF : (Int.ofNat a.toNat == Int.ofNat b.toNat) = false := by
          refine decide_eq_false (fun hEq => ?_)
          have ht := (nat_beq_iff a.toNat b.toNat).mpr (Int.ofNat.inj hEq)
          rw [h] at ht; cases ht
        change (!(Int.ofNat a.toNat == Int.ofNat b.toNat)) = true
        rw [hF]
        rfl
      rw [hNe]
      rfl
  apply runsV2_step (s' := stdlibState cm 0 1
    [.immediate (some (.bool (!Nat.beq a.toNat b.toNat))),
     .immediate (some (.char a)), .immediate (some (.char b))])
  · exact stdlib_assign_local_ok rfl rfl rfl
      (stdlib_evalRvalueV2_binaryOp_ok (fun h => by cases h) rfl rfl hOp)
      rfl rfl
  apply runsV2_done (out := .returned ⟨.bool (!Nat.beq a.toNat b.toNat), cm⟩)
  · exact stdlib_return_ok hCM rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
  · rfl

/-- Universal operational contract for `Ord::cmp` on `char`. -/
theorem charCmp_exec (cm : CallerMemory) (a b : Char)
    (hCM : validCallerMemory cm = true) :
    PureStdlibResultV2 charCmpBody
      { args := [.char a, .char b], callerMem := cm }
      (.ordering (cmpOrderingOfInt (Int.ofNat a.toNat) (Int.ofNat b.toNat))) := by
  have hInit : initStateV2 (stdlibProg charCmpBody)
      { args := [.char a, .char b], callerMem := cm } =
      .ok (stdlibState cm 0 0
        [.immediate none, .immediate (some (.char a)),
         .immediate (some (.char b))]) :=
    stdlib_init_ok hCM rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
  apply pureStdlibResultV2_of_runs hInit
  apply runsV2_step (s' := stdlibState cm 0 1
    [.immediate (some (.ordering
        (cmpOrderingOfInt (Int.ofNat a.toNat) (Int.ofNat b.toNat)))),
     .immediate (some (.char a)), .immediate (some (.char b))])
  · exact stdlib_assign_local_ok rfl rfl rfl
      (stdlib_evalRvalueV2_binaryOp_ok (fun h => by cases h) rfl rfl rfl)
      rfl rfl
  apply runsV2_done (out := .returned ⟨.ordering
      (cmpOrderingOfInt (Int.ofNat a.toNat) (Int.ofNat b.toNat)), cm⟩)
  · exact stdlib_return_ok hCM rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
  · rfl

/-- Universal operational contract for `char::is_ascii`. -/
theorem charIsAscii_exec (cm : CallerMemory) (c : Char)
    (hCM : validCallerMemory cm = true) :
    PureStdlibResultV2 charIsAsciiBody
      { args := [.char c], callerMem := cm }
      (.bool (specCharIsAscii c.toNat)) := by
  have hInit : initStateV2 (stdlibProg charIsAsciiBody)
      { args := [.char c], callerMem := cm } =
      .ok (stdlibState cm 0 0
        [.immediate none, .immediate (some (.char c)), .immediate none]) :=
    stdlib_init_ok hCM rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
  apply pureStdlibResultV2_of_runs hInit
  apply runsV2_step (s' := stdlibState cm 0 1
    [.immediate none, .immediate (some (.char c)),
     .immediate (some (.scalar (mkUint .i32 c.toNat)))])
  · exact stdlib_assign_local_ok rfl rfl rfl
      (evalRvalueV2_cast_char_to_uint rfl)
      (stdlib_writePlaceDestV2_local_imm (checkValV2_mkUint .i32 c.toNat) rfl rfl)
      rfl
  have h7fLt : (0x7f : Nat) < uintMod .i32 := by
    change 0x7f < Nat.pow 2 32; exact Nat.le_of_ble_eq_true rfl
  have hOp := evalBinOp_u32_le_const c.toNat 0x7f (char_toNat_lt_u32Mod c) h7fLt
  unfold specCharIsAscii
  apply runsV2_step (s' := stdlibState cm 0 2
    [.immediate (some (.bool (Nat.ble c.toNat 0x7f))),
     .immediate (some (.char c)),
     .immediate (some (.scalar (mkUint .i32 c.toNat)))])
  · exact stdlib_assign_local_ok (v := .bool (Nat.ble c.toNat 0x7f)) rfl rfl rfl
      (stdlib_evalRvalueV2_binaryOp_ok (fun h => by cases h)
        (stdlib_evalPrimitiveOperandV2_copy_local rfl rfl rfl rfl)
        (u32_const_eval h7fLt) hOp)
      rfl rfl
  apply runsV2_done (out := .returned ⟨.bool (Nat.ble c.toNat 0x7f), cm⟩)
  · exact stdlib_return_ok hCM rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
  · rfl

private theorem charInRange_exec (ident : String) (lo hi : Nat)
    (hLo : lo < uintMod .i32) (hHi : hi < uintMod .i32)
    (cm : CallerMemory) (c : Char)
    (hCM : validCallerMemory cm = true) :
    PureStdlibResultV2 (charInRangeBody ident lo hi)
      { args := [.char c], callerMem := cm }
      (.bool (Nat.ble lo c.toNat && Nat.ble c.toNat hi)) := by
  have hInit : initStateV2 (stdlibProg (charInRangeBody ident lo hi))
      { args := [.char c], callerMem := cm } =
      .ok (stdlibState cm 0 0
        [.immediate none, .immediate (some (.char c)),
         .immediate none, .immediate none]) :=
    stdlib_init_ok hCM rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
  apply pureStdlibResultV2_of_runs hInit
  apply runsV2_step (s' := stdlibState cm 0 1
    [.immediate none, .immediate (some (.char c)),
     .immediate (some (.scalar (mkUint .i32 c.toNat))), .immediate none])
  · exact stdlib_assign_local_ok rfl rfl rfl
      (evalRvalueV2_cast_char_to_uint rfl)
      (stdlib_writePlaceDestV2_local_imm (checkValV2_mkUint .i32 c.toNat) rfl rfl)
      rfl
  have hGe := evalBinOp_u32_le_const lo c.toNat hLo (char_toNat_lt_u32Mod c)
  apply runsV2_step (s' := stdlibState cm 0 2
    [.immediate none, .immediate (some (.char c)),
     .immediate (some (.scalar (mkUint .i32 c.toNat))),
     .immediate (some (.bool (Nat.ble lo c.toNat)))])
  · exact stdlib_assign_local_ok rfl rfl rfl
      (stdlib_evalRvalueV2_binaryOp_ok (fun h => by cases h)
        (u32_const_eval hLo)
        (stdlib_evalPrimitiveOperandV2_copy_local rfl rfl rfl rfl)
        hGe)
      rfl rfl
  cases h1 : Nat.ble lo c.toNat with
  | true =>
    dsimp only [Bool.true_and]
    apply runsV2_step (s' := stdlibState cm 1 0
      [.immediate none, .immediate (some (.char c)),
       .immediate (some (.scalar (mkUint .i32 c.toNat))),
       .immediate (some (.bool true))])
    · exact stdlib_switchInt_bool_ok rfl rfl rfl rfl rfl rfl
    have hLe := evalBinOp_u32_le_const c.toNat hi (char_toNat_lt_u32Mod c) hHi
    apply runsV2_step (s' := stdlibState cm 1 1
      [.immediate (some (.bool (Nat.ble c.toNat hi))),
       .immediate (some (.char c)),
       .immediate (some (.scalar (mkUint .i32 c.toNat))),
       .immediate (some (.bool true))])
    · exact stdlib_assign_local_ok rfl rfl rfl
        (stdlib_evalRvalueV2_binaryOp_ok (fun h => by cases h)
          (stdlib_evalPrimitiveOperandV2_copy_local rfl rfl rfl rfl)
          (u32_const_eval hHi) hLe)
        rfl rfl
    apply runsV2_done (out := .returned ⟨.bool (Nat.ble c.toNat hi), cm⟩)
    · exact stdlib_return_ok hCM rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    · rfl
  | false =>
    dsimp only [Bool.false_and]
    apply runsV2_step (s' := stdlibState cm 2 0
      [.immediate none, .immediate (some (.char c)),
       .immediate (some (.scalar (mkUint .i32 c.toNat))),
       .immediate (some (.bool false))])
    · exact stdlib_switchInt_bool_ok rfl rfl rfl rfl rfl rfl
    apply runsV2_step (s' := stdlibState cm 2 1
      [.immediate (some (.bool false)), .immediate (some (.char c)),
       .immediate (some (.scalar (mkUint .i32 c.toNat))),
       .immediate (some (.bool false))])
    · exact stdlib_assign_local_ok rfl rfl rfl rfl rfl rfl
    apply runsV2_done (out := .returned ⟨.bool false, cm⟩)
    · exact stdlib_return_ok hCM rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    · rfl

/-- Universal operational contract for `char::is_ascii_digit`. -/
theorem charIsAsciiDigit_exec (cm : CallerMemory) (c : Char)
    (hCM : validCallerMemory cm = true) :
    PureStdlibResultV2 charIsAsciiDigitBody
      { args := [.char c], callerMem := cm }
      (.bool (specCharIsAsciiDigit c.toNat)) :=
  charInRange_exec "anneal::stdlib_model::char::is_ascii_digit" 0x30 0x39
    (by change 0x30 < Nat.pow 2 32; exact Nat.le_of_ble_eq_true rfl)
    (by change 0x39 < Nat.pow 2 32; exact Nat.le_of_ble_eq_true rfl)
    cm c hCM

/-- Universal operational contract for `char::is_ascii_uppercase`. -/
theorem charIsAsciiUppercase_exec (cm : CallerMemory) (c : Char)
    (hCM : validCallerMemory cm = true) :
    PureStdlibResultV2 charIsAsciiUppercaseBody
      { args := [.char c], callerMem := cm }
      (.bool (specCharIsAsciiUppercase c.toNat)) :=
  charInRange_exec "anneal::stdlib_model::char::is_ascii_uppercase" 0x41 0x5a
    (by change 0x41 < Nat.pow 2 32; exact Nat.le_of_ble_eq_true rfl)
    (by change 0x5a < Nat.pow 2 32; exact Nat.le_of_ble_eq_true rfl)
    cm c hCM

/-- Universal operational contract for `char::is_ascii_lowercase`. -/
theorem charIsAsciiLowercase_exec (cm : CallerMemory) (c : Char)
    (hCM : validCallerMemory cm = true) :
    PureStdlibResultV2 charIsAsciiLowercaseBody
      { args := [.char c], callerMem := cm }
      (.bool (specCharIsAsciiLowercase c.toNat)) :=
  charInRange_exec "anneal::stdlib_model::char::is_ascii_lowercase" 0x61 0x7a
    (by change 0x61 < Nat.pow 2 32; exact Nat.le_of_ble_eq_true rfl)
    (by change 0x7a < Nat.pow 2 32; exact Nat.le_of_ble_eq_true rfl)
    cm c hCM

/-- Universal operational contract for `char::to_ascii_lowercase`. -/
theorem charToAsciiLowercase_exec (cm : CallerMemory) (c : Char)
    (hCM : validCallerMemory cm = true) :
    PureStdlibResultV2 charToAsciiLowercaseBody
      { args := [.char c], callerMem := cm }
      (.char (Char.ofNat (specCharToAsciiLowercase c.toNat))) := by
  have hInit : initStateV2 (stdlibProg charToAsciiLowercaseBody)
      { args := [.char c], callerMem := cm } =
      .ok (stdlibState cm 0 0
        [.immediate none, .immediate (some (.char c)),
         .immediate none, .immediate none, .immediate none,
         .immediate none, .immediate none]) :=
    stdlib_init_ok hCM rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
  apply pureStdlibResultV2_of_runs hInit
  apply runsV2_step (s' := stdlibState cm 0 1
    [.immediate none, .immediate (some (.char c)),
     .immediate (some (.scalar (mkUint .i32 c.toNat))),
     .immediate none, .immediate none, .immediate none, .immediate none])
  · exact stdlib_assign_local_ok rfl rfl rfl
      (evalRvalueV2_cast_char_to_uint rfl)
      (stdlib_writePlaceDestV2_local_imm (checkValV2_mkUint .i32 c.toNat) rfl rfl)
      rfl
  have h41Lt : (0x41 : Nat) < uintMod .i32 := by
    change 0x41 < Nat.pow 2 32; exact Nat.le_of_ble_eq_true rfl
  have h5aLt : (0x5a : Nat) < uintMod .i32 := by
    change 0x5a < Nat.pow 2 32; exact Nat.le_of_ble_eq_true rfl
  have hGe := evalBinOp_u32_le_const 0x41 c.toNat h41Lt (char_toNat_lt_u32Mod c)
  apply runsV2_step (s' := stdlibState cm 0 2
    [.immediate none, .immediate (some (.char c)),
     .immediate (some (.scalar (mkUint .i32 c.toNat))),
     .immediate (some (.bool (Nat.ble 0x41 c.toNat))),
     .immediate none, .immediate none, .immediate none])
  · exact stdlib_assign_local_ok rfl rfl rfl
      (stdlib_evalRvalueV2_binaryOp_ok (fun h => by cases h)
        (u32_const_eval h41Lt)
        (stdlib_evalPrimitiveOperandV2_copy_local rfl rfl rfl rfl) hGe)
      rfl rfl
  unfold specCharToAsciiLowercase specCharIsAsciiUppercase
  cases h1 : Nat.ble 0x41 c.toNat with
  | false =>
    dsimp only [Bool.false_and]
    rw [ite_false_of (fun hc => by cases hc)]
    apply runsV2_step (s' := stdlibState cm 3 0
      [.immediate none, .immediate (some (.char c)),
       .immediate (some (.scalar (mkUint .i32 c.toNat))),
       .immediate (some (.bool false)),
       .immediate none, .immediate none, .immediate none])
    · exact stdlib_switchInt_bool_ok rfl rfl rfl rfl rfl rfl
    apply runsV2_step (s' := stdlibState cm 3 1
      [.immediate (some (.char c)), .immediate (some (.char c)),
       .immediate (some (.scalar (mkUint .i32 c.toNat))),
       .immediate (some (.bool false)),
       .immediate none, .immediate none, .immediate none])
    · exact stdlib_assign_local_ok rfl rfl rfl rfl rfl rfl
    rw [char_ofNat_toNat_eq c]
    apply runsV2_done (out := .returned ⟨.char c, cm⟩)
    · exact stdlib_return_ok hCM rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    · rfl
  | true =>
    dsimp only [Bool.true_and]
    apply runsV2_step (s' := stdlibState cm 1 0
      [.immediate none, .immediate (some (.char c)),
       .immediate (some (.scalar (mkUint .i32 c.toNat))),
       .immediate (some (.bool true)),
       .immediate none, .immediate none, .immediate none])
    · exact stdlib_switchInt_bool_ok rfl rfl rfl rfl rfl rfl
    have hLe := evalBinOp_u32_le_const c.toNat 0x5a (char_toNat_lt_u32Mod c) h5aLt
    apply runsV2_step (s' := stdlibState cm 1 1
      [.immediate none, .immediate (some (.char c)),
       .immediate (some (.scalar (mkUint .i32 c.toNat))),
       .immediate (some (.bool true)),
       .immediate (some (.bool (Nat.ble c.toNat 0x5a))),
       .immediate none, .immediate none])
    · exact stdlib_assign_local_ok rfl rfl rfl
        (stdlib_evalRvalueV2_binaryOp_ok (fun h => by cases h)
          (stdlib_evalPrimitiveOperandV2_copy_local rfl rfl rfl rfl)
          (u32_const_eval h5aLt) hLe)
        rfl rfl
    cases h2 : Nat.ble c.toNat 0x5a with
    | false =>
      rw [ite_false_of (fun hc => by cases hc)]
      apply runsV2_step (s' := stdlibState cm 3 0
        [.immediate none, .immediate (some (.char c)),
         .immediate (some (.scalar (mkUint .i32 c.toNat))),
         .immediate (some (.bool true)),
         .immediate (some (.bool false)),
         .immediate none, .immediate none])
      · exact stdlib_switchInt_bool_ok rfl rfl rfl rfl rfl rfl
      apply runsV2_step (s' := stdlibState cm 3 1
        [.immediate (some (.char c)), .immediate (some (.char c)),
         .immediate (some (.scalar (mkUint .i32 c.toNat))),
         .immediate (some (.bool true)),
         .immediate (some (.bool false)),
         .immediate none, .immediate none])
      · exact stdlib_assign_local_ok rfl rfl rfl rfl rfl rfl
      rw [char_ofNat_toNat_eq c]
      apply runsV2_done (out := .returned ⟨.char c, cm⟩)
      · exact stdlib_return_ok hCM rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
      · rfl
    | true =>
      rw [Bool.true_and, ite_true_of rfl]
      apply runsV2_step (s' := stdlibState cm 2 0
        [.immediate none, .immediate (some (.char c)),
         .immediate (some (.scalar (mkUint .i32 c.toNat))),
         .immediate (some (.bool true)),
         .immediate (some (.bool true)),
         .immediate none, .immediate none])
      · exact stdlib_switchInt_bool_ok rfl rfl rfl rfl rfl rfl
      -- _5 = _1 as u8
      apply runsV2_step (s' := stdlibState cm 2 1
        [.immediate none, .immediate (some (.char c)),
         .immediate (some (.scalar (mkUint .i32 c.toNat))),
         .immediate (some (.bool true)),
         .immediate (some (.bool true)),
         .immediate (some (.scalar (mkUint .i8 c.toNat))),
         .immediate none])
      · exact stdlib_assign_local_ok rfl rfl rfl
          (evalRvalueV2_cast_char_to_uint rfl)
          (stdlib_writePlaceDestV2_local_imm (checkValV2_mkUint .i8 c.toNat)
            rfl rfl)
          rfl
      -- _6 = _5 + 32u8
      have hCLe5a : c.toNat ≤ 0x5a := (nat_ble_iff c.toNat 0x5a).mp h2
      have hCLtU8 : c.toNat < uintMod .i8 :=
        Nat.lt_of_le_of_lt hCLe5a
          (by change 0x5a < Nat.pow 2 8; exact Nat.le_of_ble_eq_true rfl)
      have hSumLtU8 : c.toNat + 32 < uintMod .i8 :=
        Nat.lt_of_le_of_lt (Nat.add_le_add_right hCLe5a 32)
          (by change 0x5a + 32 < Nat.pow 2 8; exact Nat.le_of_ble_eq_true rfl)
      have hSumLt128 : c.toNat + 32 < Nat.pow 2 128 :=
        Nat.lt_of_lt_of_le hSumLtU8 (uintMod_le_pow128 .i8)
      have hAdd : evalBinOp .add (.scalar (mkUint .i8 c.toNat))
          (.scalar ⟨.i8, false, BitVec.ofNat 128 32⟩) =
          .ok (.scalar (mkUint .i8 (c.toNat + 32))) := by
        have hDec1 : decodeScalar (mkUint .i8 c.toNat) = Int.ofNat c.toNat := by
          rw [stdlib_decodeScalar_eq_uintVal (sv := mkUint .i8 c.toNat) rfl,
            uintVal_mkUint, nat_mod_eq_of_lt hCLtU8]
        have hDec2 : decodeScalar ⟨.i8, false, BitVec.ofNat 128 32⟩ =
            Int.ofNat 32 := rfl
        have hHost1 : decide (Int.ofNat c.toNat + Int.ofNat 32 < 0) = false := by
          rw [int_ofNat_add]
          exact decide_eq_false
            (fun h => int_not_lt_of_ge (int_ofNat_zero_le (c.toNat + 32)) h)
        have hHost2 : decide (HPow.hPow (2 : Int) 128 ≤
            Int.ofNat c.toNat + Int.ofNat 32) = false := by
          rw [int_ofNat_add]
          apply decide_eq_false
          intro hle
          have hPowEq : (HPow.hPow (2 : Int) 128 : Int) = Int.ofNat (Nat.pow 2 128) :=
            rfl
          rw [hPowEq] at hle
          exact Nat.not_lt_of_ge ((int_ofNat_le_iff _ _).mp hle) hSumLt128
        have hTrSum : truncateScalar .i8 false (Int.ofNat c.toNat + Int.ofNat 32) =
            .ok (mkUint .i8 (c.toNat + 32), false) := by
          have hBv : bvOfInt 128 (Int.ofNat (c.toNat + 32)) =
              BitVec.ofNat 128 (c.toNat + 32) := by
            apply bitVec_eq_of_toNat_eq
            unfold bvOfInt
            exact nat_mod_mod (c.toNat + 32) (Nat.pow 2 128)
          unfold truncateScalar mkUint
          dsimp only
          rw [int_ofNat_add, hBv]
          have hEq : truncateBits .i8 (BitVec.ofNat 128 (c.toNat + 32)) =
              BitVec.ofNat 128 (c.toNat + 32) :=
            stdlib_truncateBits_ofNat_of_lt hSumLtU8
          have hBne : (truncateBits .i8 (BitVec.ofNat 128 (c.toNat + 32)) !=
              BitVec.ofNat 128 (c.toNat + 32)) = false := by
            rw [hEq]
            unfold bne
            rw [beq_self_eq_true]
            rfl
          rw [hBne]
          rfl
        unfold evalBinOp evalArithOp BinOp.isShift BinOp.isUnchecked
          BinOp.isOverflowing
        dsimp only
        rw [show (mkUint .i8 c.toNat).width = .i8 from rfl,
          show (mkUint .i8 c.toNat).signed = false from rfl,
          stdlib_intWidth_beq_refl .i8,
          ite_false_of (fun hc => by cases hc),
          ite_false_of (fun hc => by cases hc),
          ite_false_of (fun hc => by cases hc),
          ite_false_of (fun hc => by cases hc),
          hDec1, hDec2]
        rw [hHost1, hHost2, hTrSum]
        rfl
      apply runsV2_step (s' := stdlibState cm 2 2
        [.immediate none, .immediate (some (.char c)),
         .immediate (some (.scalar (mkUint .i32 c.toNat))),
         .immediate (some (.bool true)),
         .immediate (some (.bool true)),
         .immediate (some (.scalar (mkUint .i8 c.toNat))),
         .immediate (some (.scalar (mkUint .i8 (c.toNat + 32))))])
      · exact stdlib_assign_local_ok rfl rfl rfl
          (stdlib_evalRvalueV2_binaryOp_ok (fun h => by cases h)
            (stdlib_evalPrimitiveOperandV2_copy_local rfl rfl rfl rfl) rfl hAdd)
          (stdlib_writePlaceDestV2_local_imm
            (checkValV2_mkUint .i8 (c.toNat + 32)) rfl rfl)
          rfl
      -- _0 = _6 as char
      apply runsV2_step (s' := stdlibState cm 2 3
        [.immediate (some (.char (Char.ofNat (c.toNat + 32)))),
         .immediate (some (.char c)),
         .immediate (some (.scalar (mkUint .i32 c.toNat))),
         .immediate (some (.bool true)),
         .immediate (some (.bool true)),
         .immediate (some (.scalar (mkUint .i8 c.toNat))),
         .immediate (some (.scalar (mkUint .i8 (c.toNat + 32))))])
      · have hUv : uintVal (mkUint .i8 (c.toNat + 32)) = c.toNat + 32 := by
          rw [uintVal_mkUint, nat_mod_eq_of_lt hSumLtU8]
        have hCast := evalRvalueV2_cast_u8_to_char
          (bodyLocals := charToAsciiLowercaseBody.locals)
          (mem := entryMemoryWithCaller cm) (opnd := .copy ⟨6, []⟩)
          (sv := mkUint .i8 (c.toNat + 32))
          (locals := [.immediate none, .immediate (some (.char c)),
            .immediate (some (.scalar (mkUint .i32 c.toNat))),
            .immediate (some (.bool true)), .immediate (some (.bool true)),
            .immediate (some (.scalar (mkUint .i8 c.toNat))),
            .immediate (some (.scalar (mkUint .i8 (c.toNat + 32))))])
          rfl rfl rfl
        rw [hUv] at hCast
        exact stdlib_assign_local_ok rfl rfl rfl hCast rfl rfl
      apply runsV2_done (out := .returned ⟨.char (Char.ofNat (c.toNat + 32)), cm⟩)
      · exact stdlib_return_ok hCM rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
      · rfl

/-- Universal operational contract for `char::len_utf8`. -/
theorem charLenUtf8_exec (cm : CallerMemory) (c : Char)
    (hCM : validCallerMemory cm = true) :
    PureStdlibResultV2 charLenUtf8Body
      { args := [.char c], callerMem := cm }
      (.scalar (mkUint .isize (specCharLenUtf8 c.toNat))) := by
  have hInit : initStateV2 (stdlibProg charLenUtf8Body)
      { args := [.char c], callerMem := cm } =
      .ok (stdlibState cm 0 0
        [.immediate none, .immediate (some (.char c)), .immediate none,
         .immediate none, .immediate none, .immediate none]) :=
    stdlib_init_ok hCM rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
  apply pureStdlibResultV2_of_runs hInit
  apply runsV2_step (s' := stdlibState cm 0 1
    [.immediate none, .immediate (some (.char c)),
     .immediate (some (.scalar (mkUint .i32 c.toNat))),
     .immediate none, .immediate none, .immediate none])
  · exact stdlib_assign_local_ok rfl rfl rfl
      (evalRvalueV2_cast_char_to_uint rfl)
      (stdlib_writePlaceDestV2_local_imm (checkValV2_mkUint .i32 c.toNat) rfl rfl)
      rfl
  have h80Lt : (0x80 : Nat) < uintMod .i32 := by
    change 0x80 < Nat.pow 2 32; exact Nat.le_of_ble_eq_true rfl
  have h800Lt : (0x800 : Nat) < uintMod .i32 := by
    change 0x800 < Nat.pow 2 32; exact Nat.le_of_ble_eq_true rfl
  have h10000Lt : (0x10000 : Nat) < uintMod .i32 := by
    change 0x10000 < Nat.pow 2 32; exact Nat.le_of_ble_eq_true rfl
  have hLt1 := evalBinOp_u32_lt_const c.toNat 0x80 (char_toNat_lt_u32Mod c) h80Lt
  apply runsV2_step (s' := stdlibState cm 0 2
    [.immediate none, .immediate (some (.char c)),
     .immediate (some (.scalar (mkUint .i32 c.toNat))),
     .immediate (some (.bool (Nat.blt c.toNat 0x80))),
     .immediate none, .immediate none])
  · exact stdlib_assign_local_ok rfl rfl rfl
      (stdlib_evalRvalueV2_binaryOp_ok (fun h => by cases h)
        (stdlib_evalPrimitiveOperandV2_copy_local rfl rfl rfl rfl)
        (u32_const_eval h80Lt) hLt1)
      rfl rfl
  unfold specCharLenUtf8
  cases h1 : Nat.blt c.toNat 0x80 with
  | true =>
    rw [ite_true_of rfl]
    apply runsV2_step (s' := stdlibState cm 1 0
      [.immediate none, .immediate (some (.char c)),
       .immediate (some (.scalar (mkUint .i32 c.toNat))),
       .immediate (some (.bool true)),
       .immediate none, .immediate none])
    · exact stdlib_switchInt_bool_ok rfl rfl rfl rfl rfl rfl
    apply runsV2_step (s' := stdlibState cm 1 1
      [.immediate (some (.scalar (mkUint .isize 1))),
       .immediate (some (.char c)),
       .immediate (some (.scalar (mkUint .i32 c.toNat))),
       .immediate (some (.bool true)),
       .immediate none, .immediate none])
    · exact stdlib_assign_local_ok rfl rfl rfl rfl
        (stdlib_writePlaceDestV2_local_imm (checkValV2_mkUint .isize 1) rfl rfl)
        rfl
    apply runsV2_done (out := .returned ⟨.scalar (mkUint .isize 1), cm⟩)
    · exact stdlib_return_ok hCM rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    · rfl
  | false =>
    rw [ite_false_of (fun hc => by cases hc)]
    apply runsV2_step (s' := stdlibState cm 2 0
      [.immediate none, .immediate (some (.char c)),
       .immediate (some (.scalar (mkUint .i32 c.toNat))),
       .immediate (some (.bool false)),
       .immediate none, .immediate none])
    · exact stdlib_switchInt_bool_ok rfl rfl rfl rfl rfl rfl
    have hLt2 := evalBinOp_u32_lt_const c.toNat 0x800 (char_toNat_lt_u32Mod c) h800Lt
    apply runsV2_step (s' := stdlibState cm 2 1
      [.immediate none, .immediate (some (.char c)),
       .immediate (some (.scalar (mkUint .i32 c.toNat))),
       .immediate (some (.bool false)),
       .immediate (some (.bool (Nat.blt c.toNat 0x800))),
       .immediate none])
    · exact stdlib_assign_local_ok rfl rfl rfl
        (stdlib_evalRvalueV2_binaryOp_ok (fun h => by cases h)
          (stdlib_evalPrimitiveOperandV2_copy_local rfl rfl rfl rfl)
          (u32_const_eval h800Lt) hLt2)
        rfl rfl
    cases h2 : Nat.blt c.toNat 0x800 with
    | true =>
      rw [ite_true_of rfl]
      apply runsV2_step (s' := stdlibState cm 3 0
        [.immediate none, .immediate (some (.char c)),
         .immediate (some (.scalar (mkUint .i32 c.toNat))),
         .immediate (some (.bool false)),
         .immediate (some (.bool true)),
         .immediate none])
      · exact stdlib_switchInt_bool_ok rfl rfl rfl rfl rfl rfl
      apply runsV2_step (s' := stdlibState cm 3 1
        [.immediate (some (.scalar (mkUint .isize 2))),
         .immediate (some (.char c)),
         .immediate (some (.scalar (mkUint .i32 c.toNat))),
         .immediate (some (.bool false)),
         .immediate (some (.bool true)),
         .immediate none])
      · exact stdlib_assign_local_ok rfl rfl rfl rfl
          (stdlib_writePlaceDestV2_local_imm (checkValV2_mkUint .isize 2) rfl rfl)
          rfl
      apply runsV2_done (out := .returned ⟨.scalar (mkUint .isize 2), cm⟩)
      · exact stdlib_return_ok hCM rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
      · rfl
    | false =>
      rw [ite_false_of (fun hc => by cases hc)]
      apply runsV2_step (s' := stdlibState cm 4 0
        [.immediate none, .immediate (some (.char c)),
         .immediate (some (.scalar (mkUint .i32 c.toNat))),
         .immediate (some (.bool false)),
         .immediate (some (.bool false)),
         .immediate none])
      · exact stdlib_switchInt_bool_ok rfl rfl rfl rfl rfl rfl
      have hLt3 := evalBinOp_u32_lt_const c.toNat 0x10000
        (char_toNat_lt_u32Mod c) h10000Lt
      apply runsV2_step (s' := stdlibState cm 4 1
        [.immediate none, .immediate (some (.char c)),
         .immediate (some (.scalar (mkUint .i32 c.toNat))),
         .immediate (some (.bool false)),
         .immediate (some (.bool false)),
         .immediate (some (.bool (Nat.blt c.toNat 0x10000)))])
      · exact stdlib_assign_local_ok rfl rfl rfl
          (stdlib_evalRvalueV2_binaryOp_ok (fun h => by cases h)
            (stdlib_evalPrimitiveOperandV2_copy_local rfl rfl rfl rfl)
            (u32_const_eval h10000Lt) hLt3)
          rfl rfl
      cases h3 : Nat.blt c.toNat 0x10000 with
      | true =>
        rw [ite_true_of rfl]
        apply runsV2_step (s' := stdlibState cm 5 0
          [.immediate none, .immediate (some (.char c)),
           .immediate (some (.scalar (mkUint .i32 c.toNat))),
           .immediate (some (.bool false)),
           .immediate (some (.bool false)),
           .immediate (some (.bool true))])
        · exact stdlib_switchInt_bool_ok rfl rfl rfl rfl rfl rfl
        apply runsV2_step (s' := stdlibState cm 5 1
          [.immediate (some (.scalar (mkUint .isize 3))),
           .immediate (some (.char c)),
           .immediate (some (.scalar (mkUint .i32 c.toNat))),
           .immediate (some (.bool false)),
           .immediate (some (.bool false)),
           .immediate (some (.bool true))])
        · exact stdlib_assign_local_ok rfl rfl rfl rfl
            (stdlib_writePlaceDestV2_local_imm (checkValV2_mkUint .isize 3) rfl rfl)
            rfl
        apply runsV2_done (out := .returned ⟨.scalar (mkUint .isize 3), cm⟩)
        · exact stdlib_return_ok hCM rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
        · rfl
      | false =>
        rw [ite_false_of (fun hc => by cases hc)]
        apply runsV2_step (s' := stdlibState cm 6 0
          [.immediate none, .immediate (some (.char c)),
           .immediate (some (.scalar (mkUint .i32 c.toNat))),
           .immediate (some (.bool false)),
           .immediate (some (.bool false)),
           .immediate (some (.bool false))])
        · exact stdlib_switchInt_bool_ok rfl rfl rfl rfl rfl rfl
        apply runsV2_step (s' := stdlibState cm 6 1
          [.immediate (some (.scalar (mkUint .isize 4))),
           .immediate (some (.char c)),
           .immediate (some (.scalar (mkUint .i32 c.toNat))),
           .immediate (some (.bool false)),
           .immediate (some (.bool false)),
           .immediate (some (.bool false))])
        · exact stdlib_assign_local_ok rfl rfl rfl rfl
            (stdlib_writePlaceDestV2_local_imm (checkValV2_mkUint .isize 4) rfl rfl)
            rfl
        apply runsV2_done (out := .returned ⟨.scalar (mkUint .isize 4), cm⟩)
        · exact stdlib_return_ok hCM rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
        · rfl

/-- Universal operational contract for `char::len_utf16`. -/
theorem charLenUtf16_exec (cm : CallerMemory) (c : Char)
    (hCM : validCallerMemory cm = true) :
    PureStdlibResultV2 charLenUtf16Body
      { args := [.char c], callerMem := cm }
      (.scalar (mkUint .isize (specCharLenUtf16 c.toNat))) := by
  have hInit : initStateV2 (stdlibProg charLenUtf16Body)
      { args := [.char c], callerMem := cm } =
      .ok (stdlibState cm 0 0
        [.immediate none, .immediate (some (.char c)),
         .immediate none, .immediate none]) :=
    stdlib_init_ok hCM rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
  apply pureStdlibResultV2_of_runs hInit
  apply runsV2_step (s' := stdlibState cm 0 1
    [.immediate none, .immediate (some (.char c)),
     .immediate (some (.scalar (mkUint .i32 c.toNat))), .immediate none])
  · exact stdlib_assign_local_ok rfl rfl rfl
      (evalRvalueV2_cast_char_to_uint rfl)
      (stdlib_writePlaceDestV2_local_imm (checkValV2_mkUint .i32 c.toNat) rfl rfl)
      rfl
  have h10000Lt : (0x10000 : Nat) < uintMod .i32 := by
    change 0x10000 < Nat.pow 2 32; exact Nat.le_of_ble_eq_true rfl
  have hLt := evalBinOp_u32_lt_const c.toNat 0x10000
    (char_toNat_lt_u32Mod c) h10000Lt
  apply runsV2_step (s' := stdlibState cm 0 2
    [.immediate none, .immediate (some (.char c)),
     .immediate (some (.scalar (mkUint .i32 c.toNat))),
     .immediate (some (.bool (Nat.blt c.toNat 0x10000)))])
  · exact stdlib_assign_local_ok rfl rfl rfl
      (stdlib_evalRvalueV2_binaryOp_ok (fun h => by cases h)
        (stdlib_evalPrimitiveOperandV2_copy_local rfl rfl rfl rfl)
        (u32_const_eval h10000Lt) hLt)
      rfl rfl
  unfold specCharLenUtf16
  cases h1 : Nat.blt c.toNat 0x10000 with
  | true =>
    rw [ite_true_of rfl]
    apply runsV2_step (s' := stdlibState cm 1 0
      [.immediate none, .immediate (some (.char c)),
       .immediate (some (.scalar (mkUint .i32 c.toNat))),
       .immediate (some (.bool true))])
    · exact stdlib_switchInt_bool_ok rfl rfl rfl rfl rfl rfl
    apply runsV2_step (s' := stdlibState cm 1 1
      [.immediate (some (.scalar (mkUint .isize 1))),
       .immediate (some (.char c)),
       .immediate (some (.scalar (mkUint .i32 c.toNat))),
       .immediate (some (.bool true))])
    · exact stdlib_assign_local_ok rfl rfl rfl rfl
        (stdlib_writePlaceDestV2_local_imm (checkValV2_mkUint .isize 1) rfl rfl)
        rfl
    apply runsV2_done (out := .returned ⟨.scalar (mkUint .isize 1), cm⟩)
    · exact stdlib_return_ok hCM rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    · rfl
  | false =>
    rw [ite_false_of (fun hc => by cases hc)]
    apply runsV2_step (s' := stdlibState cm 2 0
      [.immediate none, .immediate (some (.char c)),
       .immediate (some (.scalar (mkUint .i32 c.toNat))),
       .immediate (some (.bool false))])
    · exact stdlib_switchInt_bool_ok rfl rfl rfl rfl rfl rfl
    apply runsV2_step (s' := stdlibState cm 2 1
      [.immediate (some (.scalar (mkUint .isize 2))),
       .immediate (some (.char c)),
       .immediate (some (.scalar (mkUint .i32 c.toNat))),
       .immediate (some (.bool false))])
    · exact stdlib_assign_local_ok rfl rfl rfl rfl
        (stdlib_writePlaceDestV2_local_imm (checkValV2_mkUint .isize 2) rfl rfl)
        rfl
    apply runsV2_done (out := .returned ⟨.scalar (mkUint .isize 2), cm⟩)
    · exact stdlib_return_ok hCM rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    · rfl

end Anneal.Stdlib.Char

end
