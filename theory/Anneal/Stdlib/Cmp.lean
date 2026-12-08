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

namespace Anneal.Stdlib.Cmp

open Trusted.MirAst Trusted.MirSemantics Anneal.InitLemmas Anneal.MirWp
open Anneal.Stdlib

/-!
# Zero-TCB Verified `core::cmp` Contracts & MIR Models (`Anneal.Stdlib.Cmp`)

Pure specifications, algebraic laws, and Profile v2 MIR models for `core::cmp`
(`PartialEq`, `PartialOrd`, `Ord`) across unit `()`, `bool`, and all 12 signed
and unsigned scalar integer widths `(w : IntWidth) (s : Bool)`:
- Unit equality (`unitEqBody`, `unitNeBody`, zero `CoreCallOp`)
- Boolean equality, ordering comparisons, and `Ord::cmp` (`boolEqBody`,
  `boolNeBody`, `boolLtBody`, `boolLeBody`, `boolGtBody`, `boolGeBody`,
  `boolCmpBody`, zero `CoreCallOp`)
- Parameterized signed/unsigned scalar integer `PartialEq`, `PartialOrd`,
  `Ord::cmp`, `Ord::min`, `Ord::max` (`intEqBody`, `intNeBody`, `intLtBody`,
  `intLeBody`, `intGtBody`, `intGeBody`, `intCmpBody`, `intMinBody`,
  `intMaxBody`, zero `CoreCallOp`)
- Parameterized signed/unsigned `Ord::clamp` (`intClampBody`), returning the
  clamped value under `min <= max` and aborting cleanly under `--panic abort`
  via `CoreCallOp.panicAbort` when `min > max`.

Gap: these MIR bodies use `anneal::stdlib_model::cmp::*` identities and
by-value scalar/unit parameters rather than captured `&self` sysroot `core::cmp`
MIR or `&()`/`&T` Trait dispatch; bridging to sysroot capture remains
follow-up work.
-/

/-! ## Pure Specifications & Algebraic Laws -/

/-- Reverse an `OrderingVal` (`core::cmp::Ordering::reverse`). -/
@[expose] def specOrderingRev : OrderingVal → OrderingVal
  | .less => .greater
  | .equal => .equal
  | .greater => .less

/-- Pure specification of `Ord::cmp` on booleans (`false < true`). -/
@[expose] def specBoolCmp : Bool → Bool → OrderingVal
  | false, false => .equal
  | false, true => .less
  | true, false => .greater
  | true, true => .equal

/-- Pure specification of `Ord::cmp` on mathematical integers. -/
@[expose] noncomputable def specIntCmp (a b : Int) : OrderingVal :=
  cmpOrderingOfInt a b

/-- Pure specification of `Ord::min` on mathematical integers. -/
@[expose] def specIntMin (a b : Int) : Int :=
  if decide (a ≤ b) then a else b

/-- Pure specification of `Ord::max` on mathematical integers. -/
@[expose] def specIntMax (a b : Int) : Int :=
  if decide (b < a) then a else b

/-- Pure specification of `Ord::clamp(x, lo, hi)` on mathematical integers. -/
@[expose] def specIntClamp (x lo hi : Int) : Int :=
  if decide (x < lo) then lo
  else if decide (hi < x) then hi
  else x

/-- `specBoolCmp` is reflexive. -/
theorem specBoolCmp_refl (b : Bool) : specBoolCmp b b = .equal := by
  cases b <;> rfl

/-- `specBoolCmp` flips under operand swap via `specOrderingRev`. -/
theorem specBoolCmp_antisymm (a b : Bool) :
    specOrderingRev (specBoolCmp a b) = specBoolCmp b a := by
  cases a <;> cases b <;> rfl

/-- `specBoolCmp` is transitive on `.less`. -/
theorem specBoolCmp_trans_lt {a b c : Bool}
    (hab : specBoolCmp a b = .less) (hbc : specBoolCmp b c = .less) :
    specBoolCmp a c = .less := by
  cases a with
  | false =>
    cases b with
    | false => cases hab
    | true => cases c <;> cases hbc
  | true => cases b <;> cases hab

/-- `specBoolCmp` is transitive on `.equal`. -/
theorem specBoolCmp_trans_eq {a b c : Bool}
    (hab : specBoolCmp a b = .equal) (hbc : specBoolCmp b c = .equal) :
    specBoolCmp a c = .equal := by
  cases a with
  | false =>
    cases b with
    | false =>
      cases c with
      | false => rfl
      | true => cases hbc
    | true => cases hab
  | true =>
    cases b with
    | false => cases hab
    | true =>
      cases c with
      | false => cases hbc
      | true => rfl

private theorem cmp_int_le_of_lt {a b : Int} (h : a < b) : a ≤ b := by
  cases a with
  | ofNat x =>
    cases b with
    | ofNat y => exact (int_ofNat_le_iff x y).mpr (Nat.le_of_lt ((int_ofNat_lt_iff x y).mp h))
    | negSucc y => exact False.elim (int_not_ofNat_lt_negSucc x y h)
  | negSucc x =>
    cases b with
    | ofNat y => exact int_negSucc_le_ofNat x y
    | negSucc y =>
      exact (int_negSucc_le_negSucc_iff x y).mpr (Nat.le_of_lt ((int_negSucc_lt_negSucc_iff x y).mp h))

private theorem cmp_int_lt_irrefl (a : Int) : ¬ (a < a) :=
  int_not_lt_of_ge (int_le_refl a)

private theorem cmp_int_lt_trans {a b c : Int} (hab : a < b) (hbc : b < c) :
    a < c :=
  int_lt_of_lt_of_le hab (cmp_int_le_of_lt hbc)

private theorem cmp_int_le_of_not_lt {a b : Int} (h : ¬ (a < b)) : b ≤ a := by
  cases a with
  | ofNat x =>
    cases b with
    | ofNat y =>
      cases Nat.lt_or_ge x y with
      | inl hxy => exact False.elim (h ((int_ofNat_lt_iff x y).mpr hxy))
      | inr hyx => exact (int_ofNat_le_iff y x).mpr hyx
    | negSucc y => exact int_negSucc_le_ofNat y x
  | negSucc x =>
    cases b with
    | ofNat y => exact False.elim (h (int_negSucc_lt_ofNat x y))
    | negSucc y =>
      cases Nat.lt_or_ge y x with
      | inl hyx => exact False.elim (h ((int_negSucc_lt_negSucc_iff x y).mpr hyx))
      | inr hxy => exact (int_negSucc_le_negSucc_iff y x).mpr hxy

private theorem cmp_int_lt_of_not_le {a b : Int} (h : ¬ (a ≤ b)) : b < a := by
  cases a with
  | ofNat x =>
    cases b with
    | ofNat y =>
      cases Nat.lt_or_ge y x with
      | inl hyx => exact (int_ofNat_lt_iff y x).mpr hyx
      | inr hxy => exact False.elim (h ((int_ofNat_le_iff x y).mpr hxy))
    | negSucc y => exact int_negSucc_lt_ofNat y x
  | negSucc x =>
    cases b with
    | ofNat y => exact False.elim (h (int_negSucc_le_ofNat x y))
    | negSucc y =>
      cases Nat.lt_or_ge x y with
      | inl hxy => exact (int_negSucc_lt_negSucc_iff y x).mpr hxy
      | inr hyx => exact False.elim (h ((int_negSucc_le_negSucc_iff x y).mpr hyx))

private theorem cmp_int_lt_of_le_of_ne {a b : Int} (hLe : a ≤ b) (hNe : a ≠ b) :
    a < b := by
  cases h : decide (a < b) with
  | true => exact of_decide_eq_true h
  | false =>
    have hBa : b ≤ a := cmp_int_le_of_not_lt (of_decide_eq_false h)
    exact False.elim (hNe (int_le_antisymm hLe hBa))

/-- `specIntCmp` is reflexive. -/
theorem specIntCmp_refl (a : Int) : specIntCmp a a = .equal := by
  unfold specIntCmp cmpOrderingOfInt
  have hLt : decide (a < a) = false := decide_eq_false (cmp_int_lt_irrefl a)
  have hEq : decide (a = a) = true := decide_eq_true rfl
  rw [hLt, ite_false_of (fun hc => by cases hc), hEq]
  rfl

/-- `specIntCmp` flips under operand swap via `specOrderingRev`. -/
theorem specIntCmp_antisymm (a b : Int) :
    specOrderingRev (specIntCmp a b) = specIntCmp b a := by
  unfold specIntCmp cmpOrderingOfInt
  cases hAb : decide (a < b) with
  | true =>
    have hLt : a < b := of_decide_eq_true hAb
    have hBa : decide (b < a) = false :=
      decide_eq_false (fun hGt => cmp_int_lt_irrefl a (cmp_int_lt_trans hLt hGt))
    have hEq : decide (b = a) = false :=
      decide_eq_false (fun h => cmp_int_lt_irrefl a (h ▸ hLt))
    rw [hBa, hEq]
    rfl
  | false =>
    have hNlt : ¬ (a < b) := of_decide_eq_false hAb
    cases hEq : decide (a = b) with
    | true =>
      have h : a = b := of_decide_eq_true hEq
      subst h
      rw [hAb, hEq]
      rfl
    | false =>
      have hNe : a ≠ b := of_decide_eq_false hEq
      have hBa : b < a :=
        cmp_int_lt_of_le_of_ne (cmp_int_le_of_not_lt hNlt) (fun h => hNe h.symm)
      rw [decide_eq_true hBa]
      rfl

/-- `specIntCmp` is transitive on `.less`. -/
theorem specIntCmp_trans_lt {a b c : Int}
    (hab : specIntCmp a b = .less) (hbc : specIntCmp b c = .less) :
    specIntCmp a c = .less := by
  unfold specIntCmp cmpOrderingOfInt at hab hbc
  unfold specIntCmp cmpOrderingOfInt
  have h1 : a < b := by
    cases h : decide (a < b) with
    | true => exact of_decide_eq_true h
    | false =>
      rw [h, ite_false_of (fun hc => by cases hc)] at hab
      cases hEq : decide (a = b) with
      | true => rw [hEq] at hab; cases hab
      | false => rw [hEq] at hab; cases hab
  have h2 : b < c := by
    cases h : decide (b < c) with
    | true => exact of_decide_eq_true h
    | false =>
      rw [h, ite_false_of (fun hc => by cases hc)] at hbc
      cases hEq : decide (b = c) with
      | true => rw [hEq] at hbc; cases hbc
      | false => rw [hEq] at hbc; cases hbc
  rw [decide_eq_true (cmp_int_lt_trans h1 h2)]
  rfl

/-- `specIntCmp` is transitive on `.equal`. -/
theorem specIntCmp_trans_eq {a b c : Int}
    (hab : specIntCmp a b = .equal) (hbc : specIntCmp b c = .equal) :
    specIntCmp a c = .equal := by
  unfold specIntCmp cmpOrderingOfInt at hab hbc
  unfold specIntCmp cmpOrderingOfInt
  have h1 : a = b := by
    cases h : decide (a < b) with
    | true => rw [h] at hab; cases hab
    | false =>
      rw [h, ite_false_of (fun hc => by cases hc)] at hab
      cases hEq : decide (a = b) with
      | true => exact of_decide_eq_true hEq
      | false => rw [hEq] at hab; cases hab
  have h2 : b = c := by
    cases h : decide (b < c) with
    | true => rw [h] at hbc; cases hbc
    | false =>
      rw [h, ite_false_of (fun hc => by cases hc)] at hbc
      cases hEq : decide (b = c) with
      | true => exact of_decide_eq_true hEq
      | false => rw [hEq] at hbc; cases hbc
  subst h1 h2
  have hNlt : decide (a < a) = false := decide_eq_false (cmp_int_lt_irrefl a)
  rw [hNlt, ite_false_of (fun hc => by cases hc), decide_eq_true rfl]
  rfl

/-- `specIntMin a b ≤ a`. -/
theorem specIntMin_le_left (a b : Int) : specIntMin a b ≤ a := by
  unfold specIntMin
  cases h : decide (a ≤ b) with
  | true => exact int_le_refl a
  | false => exact cmp_int_le_of_lt (cmp_int_lt_of_not_le (of_decide_eq_false h))

/-- `specIntMin a b ≤ b`. -/
theorem specIntMin_le_right (a b : Int) : specIntMin a b ≤ b := by
  unfold specIntMin
  cases h : decide (a ≤ b) with
  | true => exact of_decide_eq_true h
  | false => exact int_le_refl b

/-- `specIntMin` is commutative. -/
theorem specIntMin_comm (a b : Int) : specIntMin a b = specIntMin b a := by
  unfold specIntMin
  cases hAb : decide (a ≤ b) with
  | true =>
    have hLe : a ≤ b := of_decide_eq_true hAb
    cases hBa : decide (b ≤ a) with
    | true => exact int_le_antisymm hLe (of_decide_eq_true hBa)
    | false => rfl
  | false =>
    have hLt : b < a := cmp_int_lt_of_not_le (of_decide_eq_false hAb)
    rw [decide_eq_true (cmp_int_le_of_lt hLt)]
    rfl

/-- `specIntMin` is idempotent. -/
theorem specIntMin_idem (a : Int) : specIntMin a a = a := by
  unfold specIntMin
  rw [decide_eq_true (int_le_refl a)]
  rfl

/-- `a ≤ specIntMax a b`. -/
theorem specIntMax_ge_left (a b : Int) : a ≤ specIntMax a b := by
  unfold specIntMax
  cases h : decide (b < a) with
  | true => exact int_le_refl a
  | false => exact cmp_int_le_of_not_lt (of_decide_eq_false h)

/-- `b ≤ specIntMax a b`. -/
theorem specIntMax_ge_right (a b : Int) : b ≤ specIntMax a b := by
  unfold specIntMax
  cases h : decide (b < a) with
  | true => exact cmp_int_le_of_lt (of_decide_eq_true h)
  | false => exact int_le_refl b

/-- `specIntMax` is commutative. -/
theorem specIntMax_comm (a b : Int) : specIntMax a b = specIntMax b a := by
  unfold specIntMax
  cases hBa : decide (b < a) with
  | true =>
    have hGt : b < a := of_decide_eq_true hBa
    have hAb : decide (a < b) = false :=
      decide_eq_false (fun hLt => cmp_int_lt_irrefl a (cmp_int_lt_trans hLt hGt))
    rw [hAb]
    rfl
  | false =>
    have hLe : a ≤ b := cmp_int_le_of_not_lt (of_decide_eq_false hBa)
    cases hAb : decide (a < b) with
    | true => rfl
    | false =>
      exact int_le_antisymm (cmp_int_le_of_not_lt (of_decide_eq_false hAb)) hLe

/-- `specIntMax` is idempotent. -/
theorem specIntMax_idem (a : Int) : specIntMax a a = a := by
  unfold specIntMax
  rw [decide_eq_false (cmp_int_lt_irrefl a)]
  rfl

/-- Under `lo ≤ hi`, `specIntClamp x lo hi` always lies in `[lo, hi]`. -/
theorem specIntClamp_bounds {x lo hi : Int} (hLoHi : lo ≤ hi) :
    lo ≤ specIntClamp x lo hi ∧ specIntClamp x lo hi ≤ hi := by
  unfold specIntClamp
  cases h1 : decide (x < lo) with
  | true => exact ⟨int_le_refl lo, hLoHi⟩
  | false =>
    have hGeLo : lo ≤ x := cmp_int_le_of_not_lt (of_decide_eq_false h1)
    cases h2 : decide (hi < x) with
    | true => exact ⟨hLoHi, int_le_refl hi⟩
    | false => exact ⟨hGeLo, cmp_int_le_of_not_lt (of_decide_eq_false h2)⟩

/-- When `lo ≤ x ≤ hi`, `specIntClamp x lo hi = x`. -/
theorem specIntClamp_in_range {x lo hi : Int} (hLo : lo ≤ x) (hHi : x ≤ hi) :
    specIntClamp x lo hi = x := by
  unfold specIntClamp
  rw [decide_eq_false (int_not_lt_of_ge hLo),
    decide_eq_false (int_not_lt_of_ge hHi)]
  rfl

/-- Under `lo ≤ hi`, `specIntClamp x lo hi = max(lo, min(x, hi))`. -/
theorem specIntClamp_eq_max_min {x lo hi : Int} (hLoHi : lo ≤ hi) :
    specIntClamp x lo hi = specIntMax lo (specIntMin x hi) := by
  cases h1 : decide (x < lo) with
  | true =>
    have hXLt : x < lo := of_decide_eq_true h1
    have hXLe : x ≤ hi := int_le_trans (cmp_int_le_of_lt hXLt) hLoHi
    have hL : specIntClamp x lo hi = lo := by
      unfold specIntClamp; rw [h1]; rfl
    have hMin : specIntMin x hi = x := by
      unfold specIntMin; rw [decide_eq_true hXLe]; rfl
    have hR : specIntMax lo (specIntMin x hi) = lo := by
      rw [hMin]; unfold specIntMax; rw [h1]; rfl
    rw [hL, hR]
  | false =>
    have hLoLeX : lo ≤ x := cmp_int_le_of_not_lt (of_decide_eq_false h1)
    cases h2 : decide (hi < x) with
    | true =>
      have hHiLtX : hi < x := of_decide_eq_true h2
      have hL : specIntClamp x lo hi = hi := by
        unfold specIntClamp; rw [h1, ite_false_of (fun hc => by cases hc), h2]
        rfl
      have hMin : specIntMin x hi = hi := by
        unfold specIntMin
        rw [decide_eq_false (int_not_le_of_gt hHiLtX)]
        rfl
      have hR : specIntMax lo (specIntMin x hi) = hi := by
        rw [hMin]; unfold specIntMax
        rw [decide_eq_false (int_not_lt_of_ge hLoHi)]
        rfl
      rw [hL, hR]
    | false =>
      have hXLeHi : x ≤ hi := cmp_int_le_of_not_lt (of_decide_eq_false h2)
      have hMin : specIntMin x hi = x := by
        unfold specIntMin; rw [decide_eq_true hXLeHi]; rfl
      have hR : specIntMax lo (specIntMin x hi) = x := by
        rw [hMin]; unfold specIntMax; rw [h1]; rfl
      rw [specIntClamp_in_range hLoLeX hXLeHi, hR]

/-! ## MIR Bodies -/

/-- Pure-MIR `Body` for `PartialEq::eq` on `()`.
Locals: `_0 : bool`, `_1 : ()`, `_2 : ()`. -/
@[expose] noncomputable def unitEqBody : Body :=
  { identity := "anneal::stdlib_model::cmp::unit_eq"
    argumentCount := 2
    isUnsafe := false
    isExternal := false
    abi := .rust
    locals := [.bool, .unit, .unit]
    basicBlocks := [
      { statements :=
          [.assign ⟨0, []⟩ (.use (.constant ⟨.bool, .scalar (BitVec.ofNat 128 1)⟩))]
        terminator := .return_ }
    ] }

/-- Pure-MIR `Body` for `PartialEq::ne` on `()`.
Locals: `_0 : bool`, `_1 : ()`, `_2 : ()`. -/
@[expose] noncomputable def unitNeBody : Body :=
  { identity := "anneal::stdlib_model::cmp::unit_ne"
    argumentCount := 2
    isUnsafe := false
    isExternal := false
    abi := .rust
    locals := [.bool, .unit, .unit]
    basicBlocks := [
      { statements :=
          [.assign ⟨0, []⟩ (.use (.constant ⟨.bool, .scalar (BitVec.ofNat 128 0)⟩))]
        terminator := .return_ }
    ] }

/-- Generic pure-MIR binary comparison `Body` for two `bool` inputs returning
`bool`. -/
@[expose] noncomputable def boolBinCmpBody (id : String) (op : BinOp) : Body :=
  { identity := id
    argumentCount := 2
    isUnsafe := false
    isExternal := false
    abi := .rust
    locals := [.bool, .bool, .bool]
    basicBlocks := [
      { statements := [
          .assign ⟨0, []⟩ (.binaryOp op (.copy ⟨1, []⟩) (.copy ⟨2, []⟩))
        ]
        terminator := .return_ }
    ] }

/-- Pure-MIR `Body` for `PartialEq::eq` on `bool`. -/
@[expose] noncomputable def boolEqBody : Body :=
  boolBinCmpBody "anneal::stdlib_model::cmp::bool_eq" .eq

/-- Pure-MIR `Body` for `PartialEq::ne` on `bool`. -/
@[expose] noncomputable def boolNeBody : Body :=
  boolBinCmpBody "anneal::stdlib_model::cmp::bool_ne" .ne

/-- Pure-MIR `Body` for `PartialOrd::lt` on `bool`. -/
@[expose] noncomputable def boolLtBody : Body :=
  boolBinCmpBody "anneal::stdlib_model::cmp::bool_lt" .lt

/-- Pure-MIR `Body` for `PartialOrd::le` on `bool`. -/
@[expose] noncomputable def boolLeBody : Body :=
  boolBinCmpBody "anneal::stdlib_model::cmp::bool_le" .le

/-- Pure-MIR `Body` for `PartialOrd::gt` on `bool`. -/
@[expose] noncomputable def boolGtBody : Body :=
  boolBinCmpBody "anneal::stdlib_model::cmp::bool_gt" .gt

/-- Pure-MIR `Body` for `PartialOrd::ge` on `bool`. -/
@[expose] noncomputable def boolGeBody : Body :=
  boolBinCmpBody "anneal::stdlib_model::cmp::bool_ge" .ge

/-- Pure-MIR `Body` for `Ord::cmp` on `bool` (`false < true`, widening both
arguments via `CastKind.intToInt` to `u8` before `BinOp.cmp`).
Locals: `_0 : Ordering`, `_1 : bool`, `_2 : bool`, `_3 : u8`, `_4 : u8`. -/
@[expose] noncomputable def boolCmpBody : Body :=
  { identity := "anneal::stdlib_model::cmp::bool_cmp"
    argumentCount := 2
    isUnsafe := false
    isExternal := false
    abi := .rust
    locals := [.ordering, .bool, .bool, .int .i8 false, .int .i8 false]
    basicBlocks := [
      { statements := [
          .assign ⟨3, []⟩ (.cast .intToInt (.copy ⟨1, []⟩) (.int .i8 false)),
          .assign ⟨4, []⟩ (.cast .intToInt (.copy ⟨2, []⟩) (.int .i8 false)),
          .assign ⟨0, []⟩ (.binaryOp .cmp (.copy ⟨3, []⟩) (.copy ⟨4, []⟩))
        ]
        terminator := .return_ }
    ] }

/-- Generic pure-MIR comparison `Body` for `(w, s)` integer scalars returning
`retTy`. -/
@[expose] noncomputable def intBinCmpBody (id : String) (retTy : MirTy)
    (op : BinOp) (w : IntWidth) (s : Bool) : Body :=
  { identity := id
    argumentCount := 2
    isUnsafe := false
    isExternal := false
    abi := .rust
    locals := [retTy, .int w s, .int w s]
    basicBlocks := [
      { statements := [
          .assign ⟨0, []⟩ (.binaryOp op (.copy ⟨1, []⟩) (.copy ⟨2, []⟩))
        ]
        terminator := .return_ }
    ] }

/-- Pure-MIR `Body` for `PartialEq::eq` on integer scalar `(w, s)`. -/
@[expose] noncomputable def intEqBody (w : IntWidth) (s : Bool) : Body :=
  intBinCmpBody "anneal::stdlib_model::cmp::int_eq" .bool .eq w s

/-- Pure-MIR `Body` for `PartialEq::ne` on integer scalar `(w, s)`. -/
@[expose] noncomputable def intNeBody (w : IntWidth) (s : Bool) : Body :=
  intBinCmpBody "anneal::stdlib_model::cmp::int_ne" .bool .ne w s

/-- Pure-MIR `Body` for `PartialOrd::lt` on integer scalar `(w, s)`. -/
@[expose] noncomputable def intLtBody (w : IntWidth) (s : Bool) : Body :=
  intBinCmpBody "anneal::stdlib_model::cmp::int_lt" .bool .lt w s

/-- Pure-MIR `Body` for `PartialOrd::le` on integer scalar `(w, s)`. -/
@[expose] noncomputable def intLeBody (w : IntWidth) (s : Bool) : Body :=
  intBinCmpBody "anneal::stdlib_model::cmp::int_le" .bool .le w s

/-- Pure-MIR `Body` for `PartialOrd::gt` on integer scalar `(w, s)`. -/
@[expose] noncomputable def intGtBody (w : IntWidth) (s : Bool) : Body :=
  intBinCmpBody "anneal::stdlib_model::cmp::int_gt" .bool .gt w s

/-- Pure-MIR `Body` for `PartialOrd::ge` on integer scalar `(w, s)`. -/
@[expose] noncomputable def intGeBody (w : IntWidth) (s : Bool) : Body :=
  intBinCmpBody "anneal::stdlib_model::cmp::int_ge" .bool .ge w s

/-- Pure-MIR `Body` for `Ord::cmp` on integer scalar `(w, s)`. -/
@[expose] noncomputable def intCmpBody (w : IntWidth) (s : Bool) : Body :=
  intBinCmpBody "anneal::stdlib_model::cmp::int_cmp" .ordering .cmp w s

/-- Pure-MIR `Body` for `Ord::min` on integer scalar `(w, s)`. -/
@[expose] noncomputable def intMinBody (w : IntWidth) (s : Bool) : Body :=
  { identity := "anneal::stdlib_model::cmp::int_min"
    argumentCount := 2
    isUnsafe := false
    isExternal := false
    abi := .rust
    locals := [.int w s, .int w s, .int w s, .bool]
    basicBlocks := [
      { statements := [
          .assign ⟨3, []⟩ (.binaryOp .le (.copy ⟨1, []⟩) (.copy ⟨2, []⟩))
        ]
        terminator := .switchInt (.copy ⟨3, []⟩)
          { branches := [(1, 1)], otherwise := 2 } },
      { statements := [.assign ⟨0, []⟩ (.use (.copy ⟨1, []⟩))]
        terminator := .return_ },
      { statements := [.assign ⟨0, []⟩ (.use (.copy ⟨2, []⟩))]
        terminator := .return_ }
    ] }

/-- Pure-MIR `Body` for `Ord::max` on integer scalar `(w, s)`. -/
@[expose] noncomputable def intMaxBody (w : IntWidth) (s : Bool) : Body :=
  { identity := "anneal::stdlib_model::cmp::int_max"
    argumentCount := 2
    isUnsafe := false
    isExternal := false
    abi := .rust
    locals := [.int w s, .int w s, .int w s, .bool]
    basicBlocks := [
      { statements := [
          .assign ⟨3, []⟩ (.binaryOp .lt (.copy ⟨2, []⟩) (.copy ⟨1, []⟩))
        ]
        terminator := .switchInt (.copy ⟨3, []⟩)
          { branches := [(1, 1)], otherwise := 2 } },
      { statements := [.assign ⟨0, []⟩ (.use (.copy ⟨1, []⟩))]
        terminator := .return_ },
      { statements := [.assign ⟨0, []⟩ (.use (.copy ⟨2, []⟩))]
        terminator := .return_ }
    ] }

/-- UTF-8 bytes for `"assertion failed: min <= max"` (`assert!(min <= max)` in
`core::cmp::Ord::clamp`). -/
@[expose] noncomputable def cmpClampPanicMsgBytes : List RodataByte :=
  [.init 97, .init 115, .init 115, .init 101, .init 114, .init 116, .init 105,
   .init 111, .init 110, .init 32, .init 102, .init 97, .init 105, .init 108,
   .init 101, .init 100, .init 58, .init 32, .init 109, .init 105, .init 110,
   .init 32, .init 60, .init 61, .init 32, .init 109, .init 97, .init 120]

/-- `&'static str` constant operand `"assertion failed: min <= max"`. -/
@[expose] noncomputable def cmpClampPanicMsgConst : ConstOperand :=
  ⟨.ref .shared .str, .rodataRef cmpClampPanicMsgBytes 0 0 (some 28)⟩

/-- MIR `Body` for `Ord::clamp` on integer scalar `(w, s)`, including the
`min <= max` assertion guard (`bb6` panics via `CoreCallOp.panicAbort` under
`--panic abort`). -/
@[expose] noncomputable def intClampBody (w : IntWidth) (s : Bool) : Body :=
  { identity := "anneal::stdlib_model::cmp::int_clamp"
    argumentCount := 3
    isUnsafe := false
    isExternal := false
    abi := .rust
    locals :=
      [.int w s, .int w s, .int w s, .int w s, .bool, .bool, .bool, .never]
    basicBlocks := [
      { statements := [
          .assign ⟨4, []⟩ (.binaryOp .le (.copy ⟨2, []⟩) (.copy ⟨3, []⟩))
        ]
        terminator := .switchInt (.copy ⟨4, []⟩)
          { branches := [(1, 1)], otherwise := 6 } },
      { statements := [
          .assign ⟨5, []⟩ (.binaryOp .lt (.copy ⟨1, []⟩) (.copy ⟨2, []⟩))
        ]
        terminator := .switchInt (.copy ⟨5, []⟩)
          { branches := [(1, 2)], otherwise := 3 } },
      { statements := [.assign ⟨0, []⟩ (.use (.copy ⟨2, []⟩))]
        terminator := .return_ },
      { statements := [
          .assign ⟨6, []⟩ (.binaryOp .lt (.copy ⟨3, []⟩) (.copy ⟨1, []⟩))
        ]
        terminator := .switchInt (.copy ⟨6, []⟩)
          { branches := [(1, 4)], otherwise := 5 } },
      { statements := [.assign ⟨0, []⟩ (.use (.copy ⟨3, []⟩))]
        terminator := .return_ },
      { statements := [.assign ⟨0, []⟩ (.use (.copy ⟨1, []⟩))]
        terminator := .return_ },
      { statements := []
        terminator := .coreCall .panicAbort
          [.constant cmpClampPanicMsgConst] ⟨7, []⟩ none .unreachable }
    ] }

/-! ## Operational Execution Proofs (Profile v2) -/

private theorem evalRvalueV2_use_const_bool {bodyLocals : List MirTy}
    {locals : List LocalSlot} {mem : MemoryState} (b : Bool) :
    evalRvalueV2 bodyLocals locals mem .bool
      (.use (.constant ⟨.bool, .scalar (BitVec.ofNat 128 (if b then 1 else 0))⟩)) =
      .ok (.bool b, locals, mem) := by
  unfold evalRvalueV2 evalOperandToSlotV2 evalConstLit
  dsimp only
  have hLt : (if b then 1 else 0) < uintMod .i8 := by cases b <;> decide
  have hTr : truncateBits .i8 (BitVec.ofNat 128 (if b then 1 else 0)) =
      BitVec.ofNat 128 (if b then 1 else 0) :=
    stdlib_truncateBits_ofNat_of_lt hLt
  have hNe : (truncateBits .i8 (BitVec.ofNat 128 (if b then 1 else 0)) !=
      BitVec.ofNat 128 (if b then 1 else 0)) = false := by
    rw [hTr]; exact bne_self_eq_false _
  have hLt128 : (if b then 1 else 0) < Nat.pow 2 128 := by
    cases b <;> exact Nat.le_of_ble_eq_true rfl
  have hBv : (BitVec.ofNat 128 (if b then 1 else 0)).toNat =
      if b then 1 else 0 := by
    change Nat.mod (if b then 1 else 0) (Nat.pow 2 128) = _
    exact nat_mod_eq_of_lt hLt128
  rw [hNe]
  rw [hTr, hBv]
  cases b <;> rfl

/-- Universal operational contract for `PartialEq::eq` on `()`. -/
theorem unitEq_exec (cm : CallerMemory)
    (hCM : validCallerMemory cm = true) :
    PureStdlibResultV2 unitEqBody { args := [.unit, .unit], callerMem := cm }
      (.bool true) := by
  have hInit : initStateV2 (stdlibProg unitEqBody)
      { args := [.unit, .unit], callerMem := cm } =
      .ok (stdlibState cm 0 0
        [.immediate none, .immediate (some .unit), .immediate (some .unit)]) :=
    stdlib_init_ok hCM rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
  apply pureStdlibResultV2_of_runs hInit
  apply runsV2_step (s' := stdlibState cm 0 1
    [.immediate (some (.bool true)), .immediate (some .unit),
     .immediate (some .unit)])
  · exact stdlib_assign_local_ok rfl rfl rfl
      (evalRvalueV2_use_const_bool true) rfl rfl
  apply runsV2_done (out := .returned ⟨.bool true, cm⟩)
  · exact stdlib_return_ok hCM rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
  · rfl

/-- Universal operational contract for `PartialEq::ne` on `()`. -/
theorem unitNe_exec (cm : CallerMemory)
    (hCM : validCallerMemory cm = true) :
    PureStdlibResultV2 unitNeBody { args := [.unit, .unit], callerMem := cm }
      (.bool false) := by
  have hInit : initStateV2 (stdlibProg unitNeBody)
      { args := [.unit, .unit], callerMem := cm } =
      .ok (stdlibState cm 0 0
        [.immediate none, .immediate (some .unit), .immediate (some .unit)]) :=
    stdlib_init_ok hCM rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
  apply pureStdlibResultV2_of_runs hInit
  apply runsV2_step (s' := stdlibState cm 0 1
    [.immediate (some (.bool false)), .immediate (some .unit),
     .immediate (some .unit)])
  · exact stdlib_assign_local_ok rfl rfl rfl
      (evalRvalueV2_use_const_bool false) rfl rfl
  apply runsV2_done (out := .returned ⟨.bool false, cm⟩)
  · exact stdlib_return_ok hCM rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
  · rfl

private theorem boolBinCmp_exec (cm : CallerMemory) (id : String) (op : BinOp)
    (a b res : Bool)
    (hCM : validCallerMemory cm = true)
    (hNotOff : op ≠ .offset)
    (hOp : evalBinOp op (.bool a) (.bool b) = .ok (.bool res)) :
    PureStdlibResultV2 (boolBinCmpBody id op)
      { args := [.bool a, .bool b], callerMem := cm } (.bool res) := by
  have hInit : initStateV2 (stdlibProg (boolBinCmpBody id op))
      { args := [.bool a, .bool b], callerMem := cm } =
      .ok (stdlibState cm 0 0
        [.immediate none, .immediate (some (.bool a)),
         .immediate (some (.bool b))]) :=
    stdlib_init_ok hCM rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
  apply pureStdlibResultV2_of_runs hInit
  apply runsV2_step (s' := stdlibState cm 0 1
    [.immediate (some (.bool res)), .immediate (some (.bool a)),
     .immediate (some (.bool b))])
  · exact stdlib_assign_local_ok rfl rfl rfl
      (stdlib_evalRvalueV2_binaryOp_ok hNotOff rfl rfl hOp) rfl rfl
  apply runsV2_done (out := .returned ⟨.bool res, cm⟩)
  · exact stdlib_return_ok hCM rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
  · rfl

/-- Universal operational contract for `PartialEq::eq` on `bool`. -/
theorem boolEq_exec (cm : CallerMemory) (a b : Bool)
    (hCM : validCallerMemory cm = true) :
    PureStdlibResultV2 boolEqBody
      { args := [.bool a, .bool b], callerMem := cm } (.bool (a == b)) :=
  boolBinCmp_exec cm "anneal::stdlib_model::cmp::bool_eq" .eq a b (a == b)
    hCM (fun h => by cases h) (by cases a <;> cases b <;> rfl)

/-- Universal operational contract for `PartialEq::ne` on `bool`. -/
theorem boolNe_exec (cm : CallerMemory) (a b : Bool)
    (hCM : validCallerMemory cm = true) :
    PureStdlibResultV2 boolNeBody
      { args := [.bool a, .bool b], callerMem := cm } (.bool (a != b)) :=
  boolBinCmp_exec cm "anneal::stdlib_model::cmp::bool_ne" .ne a b (a != b)
    hCM (fun h => by cases h) (by cases a <;> cases b <;> rfl)

/-- Universal operational contract for `PartialOrd::lt` on `bool`. -/
theorem boolLt_exec (cm : CallerMemory) (a b : Bool)
    (hCM : validCallerMemory cm = true) :
    PureStdlibResultV2 boolLtBody
      { args := [.bool a, .bool b], callerMem := cm } (.bool (!a && b)) :=
  boolBinCmp_exec cm "anneal::stdlib_model::cmp::bool_lt" .lt a b (!a && b)
    hCM (fun h => by cases h) (by cases a <;> cases b <;> rfl)

/-- Universal operational contract for `PartialOrd::le` on `bool`. -/
theorem boolLe_exec (cm : CallerMemory) (a b : Bool)
    (hCM : validCallerMemory cm = true) :
    PureStdlibResultV2 boolLeBody
      { args := [.bool a, .bool b], callerMem := cm } (.bool (!a || b)) :=
  boolBinCmp_exec cm "anneal::stdlib_model::cmp::bool_le" .le a b (!a || b)
    hCM (fun h => by cases h) (by cases a <;> cases b <;> rfl)

/-- Universal operational contract for `PartialOrd::gt` on `bool`. -/
theorem boolGt_exec (cm : CallerMemory) (a b : Bool)
    (hCM : validCallerMemory cm = true) :
    PureStdlibResultV2 boolGtBody
      { args := [.bool a, .bool b], callerMem := cm } (.bool (a && !b)) :=
  boolBinCmp_exec cm "anneal::stdlib_model::cmp::bool_gt" .gt a b (a && !b)
    hCM (fun h => by cases h) (by cases a <;> cases b <;> rfl)

/-- Universal operational contract for `PartialOrd::ge` on `bool`. -/
theorem boolGe_exec (cm : CallerMemory) (a b : Bool)
    (hCM : validCallerMemory cm = true) :
    PureStdlibResultV2 boolGeBody
      { args := [.bool a, .bool b], callerMem := cm } (.bool (a || !b)) :=
  boolBinCmp_exec cm "anneal::stdlib_model::cmp::bool_ge" .ge a b (a || !b)
    hCM (fun h => by cases h) (by cases a <;> cases b <;> rfl)

private theorem evalCast_bool_u8 (b : Bool) :
    evalIntToIntCast (.bool b) (.int .i8 false) =
      .ok (.scalar (mkUint .i8 (if b then 1 else 0))) := by
  cases b <;> rfl

private theorem evalBinOp_cmp_u8_const (m n : Nat)
    (hm : m < uintMod .i8) (hn : n < uintMod .i8) :
    evalBinOp .cmp (.scalar (mkUint .i8 m)) (.scalar (mkUint .i8 n)) =
      .ok (.ordering (cmpOrderingOfInt (Int.ofNat m) (Int.ofNat n))) := by
  have hNot : (!(IntWidth.beq (mkUint .i8 m).width (mkUint .i8 n).width &&
      ((mkUint .i8 m).signed == (mkUint .i8 n).signed))) = false := rfl
  have hCmp : evalBinOp .cmp (.scalar (mkUint .i8 m)) (.scalar (mkUint .i8 n)) =
      .ok (.ordering (cmpOrderingOfInt (decodeScalar (mkUint .i8 m))
        (decodeScalar (mkUint .i8 n)))) := by
    unfold evalBinOp
    dsimp only
    rw [hNot]
    rfl
  rw [hCmp, stdlib_decodeScalar_eq_uintVal rfl,
    stdlib_decodeScalar_eq_uintVal rfl,
    uintVal_mkUint, uintVal_mkUint, nat_mod_eq_of_lt hm, nat_mod_eq_of_lt hn]

private theorem evalBinOp_cmp_u8_bool (a b : Bool) :
    evalBinOp .cmp
        (.scalar (mkUint .i8 (if a then 1 else 0)))
        (.scalar (mkUint .i8 (if b then 1 else 0))) =
      .ok (.ordering (specBoolCmp a b)) := by
  cases a <;> cases b <;>
    (rw [evalBinOp_cmp_u8_const _ _ (by decide) (by decide)]; rfl)

/-- Universal operational contract for `Ord::cmp` on `bool`. -/
theorem boolCmp_exec (cm : CallerMemory) (a b : Bool)
    (hCM : validCallerMemory cm = true) :
    PureStdlibResultV2 boolCmpBody
      { args := [.bool a, .bool b], callerMem := cm }
      (.ordering (specBoolCmp a b)) := by
  let ua := mkUint .i8 (if a then 1 else 0)
  let ub := mkUint .i8 (if b then 1 else 0)
  have hInit : initStateV2 (stdlibProg boolCmpBody)
      { args := [.bool a, .bool b], callerMem := cm } =
      .ok (stdlibState cm 0 0
        [.immediate none, .immediate (some (.bool a)),
         .immediate (some (.bool b)), .immediate none, .immediate none]) :=
    stdlib_init_ok hCM rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
  apply pureStdlibResultV2_of_runs hInit
  apply runsV2_step (s' := stdlibState cm 0 1
    [.immediate none, .immediate (some (.bool a)),
     .immediate (some (.bool b)), .immediate (some (.scalar ua)),
     .immediate none])
  · exact stdlib_assign_local_ok rfl rfl rfl
      (by
        unfold evalRvalueV2
        dsimp only
        rw [show evalOperandToSlotV2 boolCmpBody.locals
            [.immediate none, .immediate (some (.bool a)),
             .immediate (some (.bool b)), .immediate none, .immediate none]
            (entryMemoryWithCaller cm) (.copy ⟨1, []⟩) =
          .ok (.bool, some (.bool a),
            [.immediate none, .immediate (some (.bool a)),
             .immediate (some (.bool b)), .immediate none, .immediate none],
            entryMemoryWithCaller cm) from rfl]
        dsimp only
        rw [evalCast_bool_u8 a]
        rfl)
      (stdlib_writePlaceDestV2_local_imm (checkValV2_mkUint .i8 _) rfl rfl) rfl
  apply runsV2_step (s' := stdlibState cm 0 2
    [.immediate none, .immediate (some (.bool a)),
     .immediate (some (.bool b)), .immediate (some (.scalar ua)),
     .immediate (some (.scalar ub))])
  · exact stdlib_assign_local_ok rfl rfl rfl
      (by
        unfold evalRvalueV2
        dsimp only
        rw [show evalOperandToSlotV2 boolCmpBody.locals
            [.immediate none, .immediate (some (.bool a)),
             .immediate (some (.bool b)), .immediate (some (.scalar ua)),
             .immediate none]
            (entryMemoryWithCaller cm) (.copy ⟨2, []⟩) =
          .ok (.bool, some (.bool b),
            [.immediate none, .immediate (some (.bool a)),
             .immediate (some (.bool b)), .immediate (some (.scalar ua)),
             .immediate none],
            entryMemoryWithCaller cm) from rfl]
        dsimp only
        rw [evalCast_bool_u8 b]
        rfl)
      (stdlib_writePlaceDestV2_local_imm (checkValV2_mkUint .i8 _) rfl rfl) rfl
  apply runsV2_step (s' := stdlibState cm 0 3
    [.immediate (some (.ordering (specBoolCmp a b))),
     .immediate (some (.bool a)), .immediate (some (.bool b)),
     .immediate (some (.scalar ua)), .immediate (some (.scalar ub))])
  · exact stdlib_assign_local_ok rfl rfl rfl
      (stdlib_evalRvalueV2_binaryOp_ok (fun h => by cases h) rfl rfl
        (evalBinOp_cmp_u8_bool a b))
      rfl rfl
  apply runsV2_done (out := .returned ⟨.ordering (specBoolCmp a b), cm⟩)
  · exact stdlib_return_ok hCM rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
  · rfl

private theorem checkValV2_scalar_int_meta {w : IntWidth} {s : Bool}
    {a : ScalarVal} (h : checkValV2 (.scalar a) (.int w s) = true) :
    a.width = w ∧ a.signed = s := by
  let ⟨_, hEq, _⟩ := checkVal_int_iff.mp h
  injection hEq with hSv
  subst hSv
  exact ⟨rfl, rfl⟩

private theorem stdlib_bool_beq_refl (b : Bool) : (b == b) = true := by
  cases b <;> rfl

private theorem int_beq_eq_decide (x y : Int) : (x == y) = decide (x = y) := by
  cases h : decide (x = y) with
  | true =>
    rw [of_decide_eq_true h]
    exact decide_eq_true rfl
  | false =>
    exact decide_eq_false (of_decide_eq_false h)

/-- Canonical signed `ScalarVal` of width `w` from two's-complement bit pattern
`n : Nat`. -/
@[expose] noncomputable def mkSint (w : IntWidth) (n : Nat) : ScalarVal :=
  ⟨w, true, truncateBits w (BitVec.ofNat 128 n)⟩

/-- `mkSint w n` always satisfies
`checkValV2 (.scalar (mkSint w n)) (.int w true) = true`. -/
theorem checkValV2_mkSint (w : IntWidth) (n : Nat) :
    checkValV2 (.scalar (mkSint w n)) (.int w true) = true := by
  change checkVal (.scalar (mkSint w n)) (.int w true) = true
  exact checkVal_int_iff.mpr
    ⟨truncateBits w (BitVec.ofNat 128 n), rfl, truncateBits_idem w _⟩

/-- `decodeScalar` of non-negative canonical signed scalar `mkSint w n`. -/
theorem decodeScalar_mkSint_of_lt_half {w : IntWidth} {n : Nat}
    (h : n < intWidthHalfModulus w) :
    decodeScalar (mkSint w n) = Int.ofNat n := by
  have hMod : n < uintMod w := Nat.lt_trans h (intWidthHalfModulus_lt_modulus w)
  have h128 : n < Nat.pow 2 128 := Nat.lt_of_lt_of_le hMod (uintMod_le_pow128 w)
  have hTr : truncateBits w (BitVec.ofNat 128 n) = BitVec.ofNat 128 n :=
    stdlib_truncateBits_ofNat_of_lt hMod
  unfold mkSint
  rw [hTr]
  have hBv : (BitVec.ofNat 128 n).toNat = n := by
    change Nat.mod n (Nat.pow 2 128) = n
    exact nat_mod_eq_of_lt h128
  rw [decodeScalar_signed_of_lt_half (by rw [hBv]; exact h), hBv]

/-- `decodeScalar` of negative canonical signed scalar `mkSint w n`. -/
theorem decodeScalar_mkSint_of_ge_half {w : IntWidth} {n : Nat}
    (hGe : intWidthHalfModulus w ≤ n) (hLt : n < uintMod w) :
    decodeScalar (mkSint w n) = Int.negSucc (uintMod w - n - 1) := by
  have h128 : n < Nat.pow 2 128 := Nat.lt_of_lt_of_le hLt (uintMod_le_pow128 w)
  have hTr : truncateBits w (BitVec.ofNat 128 n) = BitVec.ofNat 128 n :=
    stdlib_truncateBits_ofNat_of_lt hLt
  unfold mkSint
  rw [hTr]
  have hBv : (BitVec.ofNat 128 n).toNat = n := by
    change Nat.mod n (Nat.pow 2 128) = n
    exact nat_mod_eq_of_lt h128
  rw [decodeScalar_signed_of_ge_half (by rw [hBv]; exact hGe)
    (by rw [hBv]; exact hLt), hBv]

private theorem intCmp_evalBinOp {w : IntWidth} {s : Bool}
    {a b : ScalarVal} (op : BinOp)
    (haW : a.width = w) (haS : a.signed = s)
    (hbW : b.width = w) (hbS : b.signed = s) :
    evalBinOp op (.scalar a) (.scalar b) =
      match op with
      | .eq => .ok (.bool (decide (decodeScalar a = decodeScalar b)))
      | .ne => .ok (.bool (!decide (decodeScalar a = decodeScalar b)))
      | .lt => .ok (.bool (decide (decodeScalar a < decodeScalar b)))
      | .le => .ok (.bool (decide (decodeScalar a ≤ decodeScalar b)))
      | .gt => .ok (.bool (decide (decodeScalar a > decodeScalar b)))
      | .ge => .ok (.bool (decide (decodeScalar a ≥ decodeScalar b)))
      | .cmp => .ok (.ordering (cmpOrderingOfInt (decodeScalar a) (decodeScalar b)))
      | _ => evalBinOp op (.scalar a) (.scalar b) := by
  cases a with | mk wa sa ba =>
  cases b with | mk wb sb bb =>
  dsimp only at haW haS hbW hbS
  subst haW; subst haS; subst hbW; subst hbS
  have hNot : ∀ (x : IntWidth) (y : Bool),
      (!(IntWidth.beq x x && (y == y))) = false := fun x y => by
    rw [stdlib_intWidth_beq_refl x, stdlib_bool_beq_refl y]; rfl
  cases op with
  | eq =>
    unfold evalBinOp; dsimp only
    rw [hNot _ _]
    rw [int_beq_eq_decide]
    rfl
  | ne =>
    unfold evalBinOp; dsimp only
    rw [hNot _ _]
    change Except.ok (Val.bool (!(decodeScalar _ == decodeScalar _))) = _
    rw [int_beq_eq_decide]
  | lt | le | gt | ge | cmp =>
    unfold evalBinOp; dsimp only
    rw [hNot _ _]
    rfl
  | _ => rfl

private theorem intBinCmp_exec (cm : CallerMemory) (id : String)
    (retTy : MirTy) (op : BinOp) (w : IntWidth) (s : Bool)
    (a b : ScalarVal) (res : Val)
    (hCM : validCallerMemory cm = true)
    (haChk : checkValV2 (.scalar a) (.int w s) = true)
    (hbChk : checkValV2 (.scalar b) (.int w s) = true)
    (hNotOff : op ≠ .offset)
    (hOp : evalBinOp op (.scalar a) (.scalar b) = .ok res)
    (hResTy : checkValV2 res retTy = true)
    (hRetNoRaw : tyHasRawPtrV2 retTy = false)
    (hRetStay : refsStayInCallerMem cm retTy res = true)
    (hRetValid : refsValidInMem (entryMemoryWithCaller cm) retTy res = true)
    (hRetDisj : spansPairwiseDisjoint
      (valueAccessSpans (entryMemoryWithCaller cm) retTy res) = true)
    (hLocs : isSupportedV2LocalTy retTy = true)
    (hInitLocs : initLocalsLoop (intBinCmpBody id retTy op w s)
      [Val.scalar a, Val.scalar b] 0 (intBinCmpBody id retTy op w s).locals =
      [LocalSlot.immediate none, LocalSlot.immediate (some (Val.scalar a)),
       LocalSlot.immediate (some (Val.scalar b))])
    (hRetNoDyn : tyHasDynV2 retTy = false := by rfl) :
    PureStdlibResultV2 (intBinCmpBody id retTy op w s)
      { args := [.scalar a, .scalar b], callerMem := cm } res := by
  have hSupp : [retTy, .int w s, .int w s].all isSupportedV2LocalTy = true := by
    change isSupportedV2LocalTy retTy &&
      (isSupportedV2LocalTy (.int w s) &&
        (isSupportedV2LocalTy (.int w s) && true)) = true
    rw [hLocs, (by cases w <;> rfl : isSupportedV2LocalTy (.int w s) = true)]
    rfl
  have hAct : assertConditionTypesValid (intBinCmpBody id retTy op w s) = true := by
    cases w <;> rfl
  have hDiscr : discriminantTypesValidV2 (intBinCmpBody id retTy op w s) = true := by
    cases w <;> rfl
  have hCast : castTypesValid (intBinCmpBody id retTy op w s) = true := by
    cases w <;> rfl
  have hSto : storageAnnotationsInBounds (intBinCmpBody id retTy op w s) = true := rfl
  have hArgs : checkArgsMatchV2 [.scalar a, .scalar b] [.int w s, .int w s] = true := by
    change checkValV2 (.scalar a) (.int w s) &&
      (checkValV2 (.scalar b) (.int w s) && true) = true
    rw [haChk, hbChk]
    rfl
  have hNoRaw : tyListHasRawPtrV2 [.int w s, .int w s] = false := by
    cases w <;> rfl
  have hDisj : spansPairwiseDisjoint
      (valueAccessSpansList (entryMemoryWithCaller cm)
        [.int w s, .int w s] [.scalar a, .scalar b]) = true := by
    cases w <;> rfl
  have hRefs : refsValidInMemList (entryMemoryWithCaller cm)
      [.int w s, .int w s] [.scalar a, .scalar b] = true := by
    cases w <;> rfl
  have hInit : initStateV2 (stdlibProg (intBinCmpBody id retTy op w s))
      { args := [.scalar a, .scalar b], callerMem := cm } =
      .ok (stdlibState cm 0 0
        [.immediate none, .immediate (some (.scalar a)),
         .immediate (some (.scalar b))]) :=
    stdlib_init_ok hCM rfl rfl hSto hDiscr hCast hAct hSupp hArgs
      hRefs hDisj hNoRaw rfl hInitLocs
  apply pureStdlibResultV2_of_runs hInit
  apply runsV2_step (s' := stdlibState cm 0 1
    [.immediate (some res), .immediate (some (.scalar a)),
     .immediate (some (.scalar b))])
  · exact stdlib_assign_local_ok rfl rfl (by cases w <;> rfl)
      (stdlib_evalRvalueV2_binaryOp_ok hNotOff
        (stdlib_evalPrimitiveOperandV2_copy_local rfl rfl
          (by cases w <;> rfl) (by cases w <;> rfl))
        (stdlib_evalPrimitiveOperandV2_copy_local rfl rfl
          (by cases w <;> rfl) (by cases w <;> rfl))
        hOp)
      (stdlib_writePlaceDestV2_local_imm hResTy rfl rfl) rfl
  apply runsV2_done (out := .returned ⟨res, cm⟩)
  · exact stdlib_return_ok hCM rfl rfl rfl rfl rfl rfl rfl hRetStay hRetValid
      hRetDisj hRetNoRaw hRetNoDyn
  · rfl

/-- Universal operational contract for `PartialEq::eq` on integer `(w, s)`. -/
theorem intEq_exec (cm : CallerMemory) (w : IntWidth) (s : Bool)
    (a b : ScalarVal)
    (hCM : validCallerMemory cm = true)
    (haChk : checkValV2 (.scalar a) (.int w s) = true)
    (hbChk : checkValV2 (.scalar b) (.int w s) = true) :
    PureStdlibResultV2 (intEqBody w s)
      { args := [.scalar a, .scalar b], callerMem := cm }
      (.bool (decide (decodeScalar a = decodeScalar b))) := by
  let ⟨haW, haS⟩ := checkValV2_scalar_int_meta haChk
  let ⟨hbW, hbS⟩ := checkValV2_scalar_int_meta hbChk
  have hOp := intCmp_evalBinOp .eq haW haS hbW hbS
  dsimp only at hOp
  exact intBinCmp_exec cm "anneal::stdlib_model::cmp::int_eq" .bool .eq w s
    a b (.bool (decide (decodeScalar a = decodeScalar b))) hCM haChk hbChk
    (fun h => by cases h) hOp rfl rfl rfl rfl rfl rfl (by cases w <;> rfl)

/-- Universal operational contract for `PartialEq::ne` on integer `(w, s)`. -/
theorem intNe_exec (cm : CallerMemory) (w : IntWidth) (s : Bool)
    (a b : ScalarVal)
    (hCM : validCallerMemory cm = true)
    (haChk : checkValV2 (.scalar a) (.int w s) = true)
    (hbChk : checkValV2 (.scalar b) (.int w s) = true) :
    PureStdlibResultV2 (intNeBody w s)
      { args := [.scalar a, .scalar b], callerMem := cm }
      (.bool (!decide (decodeScalar a = decodeScalar b))) := by
  let ⟨haW, haS⟩ := checkValV2_scalar_int_meta haChk
  let ⟨hbW, hbS⟩ := checkValV2_scalar_int_meta hbChk
  have hOp := intCmp_evalBinOp .ne haW haS hbW hbS
  dsimp only at hOp
  exact intBinCmp_exec cm "anneal::stdlib_model::cmp::int_ne" .bool .ne w s
    a b (.bool (!decide (decodeScalar a = decodeScalar b))) hCM haChk hbChk
    (fun h => by cases h) hOp rfl rfl rfl rfl rfl rfl (by cases w <;> rfl)

/-- Universal operational contract for `PartialOrd::lt` on integer `(w, s)`. -/
theorem intLt_exec (cm : CallerMemory) (w : IntWidth) (s : Bool)
    (a b : ScalarVal)
    (hCM : validCallerMemory cm = true)
    (haChk : checkValV2 (.scalar a) (.int w s) = true)
    (hbChk : checkValV2 (.scalar b) (.int w s) = true) :
    PureStdlibResultV2 (intLtBody w s)
      { args := [.scalar a, .scalar b], callerMem := cm }
      (.bool (decide (decodeScalar a < decodeScalar b))) := by
  let ⟨haW, haS⟩ := checkValV2_scalar_int_meta haChk
  let ⟨hbW, hbS⟩ := checkValV2_scalar_int_meta hbChk
  have hOp := intCmp_evalBinOp .lt haW haS hbW hbS
  dsimp only at hOp
  exact intBinCmp_exec cm "anneal::stdlib_model::cmp::int_lt" .bool .lt w s
    a b (.bool (decide (decodeScalar a < decodeScalar b))) hCM haChk hbChk
    (fun h => by cases h) hOp rfl rfl rfl rfl rfl rfl (by cases w <;> rfl)

/-- Universal operational contract for `PartialOrd::le` on integer `(w, s)`. -/
theorem intLe_exec (cm : CallerMemory) (w : IntWidth) (s : Bool)
    (a b : ScalarVal)
    (hCM : validCallerMemory cm = true)
    (haChk : checkValV2 (.scalar a) (.int w s) = true)
    (hbChk : checkValV2 (.scalar b) (.int w s) = true) :
    PureStdlibResultV2 (intLeBody w s)
      { args := [.scalar a, .scalar b], callerMem := cm }
      (.bool (decide (decodeScalar a ≤ decodeScalar b))) := by
  let ⟨haW, haS⟩ := checkValV2_scalar_int_meta haChk
  let ⟨hbW, hbS⟩ := checkValV2_scalar_int_meta hbChk
  have hOp := intCmp_evalBinOp .le haW haS hbW hbS
  dsimp only at hOp
  exact intBinCmp_exec cm "anneal::stdlib_model::cmp::int_le" .bool .le w s
    a b (.bool (decide (decodeScalar a ≤ decodeScalar b))) hCM haChk hbChk
    (fun h => by cases h) hOp rfl rfl rfl rfl rfl rfl (by cases w <;> rfl)

/-- Universal operational contract for `PartialOrd::gt` on integer `(w, s)`. -/
theorem intGt_exec (cm : CallerMemory) (w : IntWidth) (s : Bool)
    (a b : ScalarVal)
    (hCM : validCallerMemory cm = true)
    (haChk : checkValV2 (.scalar a) (.int w s) = true)
    (hbChk : checkValV2 (.scalar b) (.int w s) = true) :
    PureStdlibResultV2 (intGtBody w s)
      { args := [.scalar a, .scalar b], callerMem := cm }
      (.bool (decide (decodeScalar a > decodeScalar b))) := by
  let ⟨haW, haS⟩ := checkValV2_scalar_int_meta haChk
  let ⟨hbW, hbS⟩ := checkValV2_scalar_int_meta hbChk
  have hOp := intCmp_evalBinOp .gt haW haS hbW hbS
  dsimp only at hOp
  exact intBinCmp_exec cm "anneal::stdlib_model::cmp::int_gt" .bool .gt w s
    a b (.bool (decide (decodeScalar a > decodeScalar b))) hCM haChk hbChk
    (fun h => by cases h) hOp rfl rfl rfl rfl rfl rfl (by cases w <;> rfl)

/-- Universal operational contract for `PartialOrd::ge` on integer `(w, s)`. -/
theorem intGe_exec (cm : CallerMemory) (w : IntWidth) (s : Bool)
    (a b : ScalarVal)
    (hCM : validCallerMemory cm = true)
    (haChk : checkValV2 (.scalar a) (.int w s) = true)
    (hbChk : checkValV2 (.scalar b) (.int w s) = true) :
    PureStdlibResultV2 (intGeBody w s)
      { args := [.scalar a, .scalar b], callerMem := cm }
      (.bool (decide (decodeScalar a ≥ decodeScalar b))) := by
  let ⟨haW, haS⟩ := checkValV2_scalar_int_meta haChk
  let ⟨hbW, hbS⟩ := checkValV2_scalar_int_meta hbChk
  have hOp := intCmp_evalBinOp .ge haW haS hbW hbS
  dsimp only at hOp
  exact intBinCmp_exec cm "anneal::stdlib_model::cmp::int_ge" .bool .ge w s
    a b (.bool (decide (decodeScalar a ≥ decodeScalar b))) hCM haChk hbChk
    (fun h => by cases h) hOp rfl rfl rfl rfl rfl rfl (by cases w <;> rfl)

/-- Universal operational contract for `Ord::cmp` on integer `(w, s)`. -/
theorem intCmp_exec (cm : CallerMemory) (w : IntWidth) (s : Bool)
    (a b : ScalarVal)
    (hCM : validCallerMemory cm = true)
    (haChk : checkValV2 (.scalar a) (.int w s) = true)
    (hbChk : checkValV2 (.scalar b) (.int w s) = true) :
    PureStdlibResultV2 (intCmpBody w s)
      { args := [.scalar a, .scalar b], callerMem := cm }
      (.ordering (specIntCmp (decodeScalar a) (decodeScalar b))) := by
  let ⟨haW, haS⟩ := checkValV2_scalar_int_meta haChk
  let ⟨hbW, hbS⟩ := checkValV2_scalar_int_meta hbChk
  have hOp := intCmp_evalBinOp .cmp haW haS hbW hbS
  dsimp only at hOp
  exact intBinCmp_exec cm "anneal::stdlib_model::cmp::int_cmp" .ordering .cmp
    w s a b (.ordering (specIntCmp (decodeScalar a) (decodeScalar b))) hCM
    haChk hbChk (fun h => by cases h) hOp rfl rfl rfl rfl rfl rfl
    (by cases w <;> rfl)

/-- Universal operational contract for `Ord::min` on scalar integer `(w, s)`.
-/
theorem intMin_exec (cm : CallerMemory) (w : IntWidth) (s : Bool)
    (a b : ScalarVal)
    (hCM : validCallerMemory cm = true)
    (haChk : checkValV2 (.scalar a) (.int w s) = true)
    (hbChk : checkValV2 (.scalar b) (.int w s) = true) :
    PureStdlibResultV2 (intMinBody w s)
      { args := [.scalar a, .scalar b], callerMem := cm }
      (.scalar (if decide (decodeScalar a ≤ decodeScalar b) then a else b)) := by
  let ⟨haW, haS⟩ := checkValV2_scalar_int_meta haChk
  let ⟨hbW, hbS⟩ := checkValV2_scalar_int_meta hbChk
  have hOp := intCmp_evalBinOp .le haW haS hbW hbS
  dsimp only at hOp
  have hArgs : checkArgsMatchV2 [.scalar a, .scalar b] [.int w s, .int w s] = true := by
    change checkValV2 (.scalar a) (.int w s) &&
      (checkValV2 (.scalar b) (.int w s) && true) = true
    rw [haChk, hbChk]; rfl
  have hInit : initStateV2 (stdlibProg (intMinBody w s))
      { args := [.scalar a, .scalar b], callerMem := cm } =
      .ok (stdlibState cm 0 0
        [.immediate none, .immediate (some (.scalar a)),
         .immediate (some (.scalar b)), .immediate none]) :=
    stdlib_init_ok hCM rfl rfl rfl rfl rfl rfl (by cases w <;> rfl) hArgs
      (by cases w <;> rfl) (by cases w <;> rfl) (by cases w <;> rfl) rfl rfl
  apply pureStdlibResultV2_of_runs hInit
  apply runsV2_step (s' := stdlibState cm 0 1
    [.immediate none, .immediate (some (.scalar a)),
     .immediate (some (.scalar b)),
     .immediate (some (.bool (decide (decodeScalar a ≤ decodeScalar b))))])
  · exact stdlib_assign_local_ok rfl rfl rfl
      (stdlib_evalRvalueV2_binaryOp_ok (fun h => by cases h)
        (stdlib_evalPrimitiveOperandV2_copy_local rfl rfl
          (by cases w <;> rfl) (by cases w <;> rfl))
        (stdlib_evalPrimitiveOperandV2_copy_local rfl rfl
          (by cases w <;> rfl) (by cases w <;> rfl))
        hOp)
      rfl rfl
  cases hC : decide (decodeScalar a ≤ decodeScalar b) with
  | true =>
    apply runsV2_step (s' := stdlibState cm 1 0
      [.immediate none, .immediate (some (.scalar a)),
       .immediate (some (.scalar b)), .immediate (some (.bool true))])
    · exact stdlib_switchInt_bool_ok rfl rfl rfl rfl rfl rfl
    apply runsV2_step (s' := stdlibState cm 1 1
      [.immediate (some (.scalar a)), .immediate (some (.scalar a)),
       .immediate (some (.scalar b)), .immediate (some (.bool true))])
    · exact stdlib_assign_local_ok rfl rfl (by cases w <;> rfl)
        (stdlib_evalRvalueV2_use_ok rfl (mirTy_int_beq_refl w s))
        (stdlib_writePlaceDestV2_local_imm haChk rfl rfl) rfl
    apply runsV2_done (out := .returned ⟨.scalar a, cm⟩)
    · exact stdlib_return_ok hCM rfl rfl rfl rfl rfl rfl rfl
        (by cases w <;> rfl) (by cases w <;> rfl) (by cases w <;> rfl)
        (by cases w <;> rfl)
    · rfl
  | false =>
    apply runsV2_step (s' := stdlibState cm 2 0
      [.immediate none, .immediate (some (.scalar a)),
       .immediate (some (.scalar b)), .immediate (some (.bool false))])
    · exact stdlib_switchInt_bool_ok rfl rfl rfl rfl rfl rfl
    apply runsV2_step (s' := stdlibState cm 2 1
      [.immediate (some (.scalar b)), .immediate (some (.scalar a)),
       .immediate (some (.scalar b)), .immediate (some (.bool false))])
    · exact stdlib_assign_local_ok rfl rfl (by cases w <;> rfl)
        (stdlib_evalRvalueV2_use_ok rfl (mirTy_int_beq_refl w s))
        (stdlib_writePlaceDestV2_local_imm hbChk rfl rfl) rfl
    apply runsV2_done (out := .returned ⟨.scalar b, cm⟩)
    · exact stdlib_return_ok hCM rfl rfl rfl rfl rfl rfl rfl
        (by cases w <;> rfl) (by cases w <;> rfl) (by cases w <;> rfl)
        (by cases w <;> rfl)
    · rfl

/-- `decodeScalar` of `intMin_exec`'s returned `ScalarVal` equals `specIntMin`
of the decoded inputs. -/
theorem intMin_decode_eq_spec (a b : ScalarVal) :
    decodeScalar (if decide (decodeScalar a ≤ decodeScalar b) then a else b) =
      specIntMin (decodeScalar a) (decodeScalar b) := by
  unfold specIntMin
  cases decide (decodeScalar a ≤ decodeScalar b) <;> rfl

/-- Spec-linked operational contract for `Ord::min`: executes cleanly, preserves
caller memory, and returns a scalar decoding to `specIntMin`. -/
theorem intMin_exec_spec (cm : CallerMemory) (w : IntWidth) (s : Bool)
    (a b : ScalarVal)
    (hCM : validCallerMemory cm = true)
    (haChk : checkValV2 (.scalar a) (.int w s) = true)
    (hbChk : checkValV2 (.scalar b) (.int w s) = true) :
    ∃ r : ScalarVal,
      PureStdlibResultV2 (intMinBody w s)
        { args := [.scalar a, .scalar b], callerMem := cm } (.scalar r) ∧
      decodeScalar r = specIntMin (decodeScalar a) (decodeScalar b) :=
  ⟨if decide (decodeScalar a ≤ decodeScalar b) then a else b,
    intMin_exec cm w s a b hCM haChk hbChk, intMin_decode_eq_spec a b⟩

/-- Universal operational contract for `Ord::max` on scalar integer `(w, s)`.
-/
theorem intMax_exec (cm : CallerMemory) (w : IntWidth) (s : Bool)
    (a b : ScalarVal)
    (hCM : validCallerMemory cm = true)
    (haChk : checkValV2 (.scalar a) (.int w s) = true)
    (hbChk : checkValV2 (.scalar b) (.int w s) = true) :
    PureStdlibResultV2 (intMaxBody w s)
      { args := [.scalar a, .scalar b], callerMem := cm }
      (.scalar (if decide (decodeScalar b < decodeScalar a) then a else b)) := by
  let ⟨haW, haS⟩ := checkValV2_scalar_int_meta haChk
  let ⟨hbW, hbS⟩ := checkValV2_scalar_int_meta hbChk
  have hOp := intCmp_evalBinOp .lt hbW hbS haW haS
  dsimp only at hOp
  have hArgs : checkArgsMatchV2 [.scalar a, .scalar b] [.int w s, .int w s] = true := by
    change checkValV2 (.scalar a) (.int w s) &&
      (checkValV2 (.scalar b) (.int w s) && true) = true
    rw [haChk, hbChk]; rfl
  have hInit : initStateV2 (stdlibProg (intMaxBody w s))
      { args := [.scalar a, .scalar b], callerMem := cm } =
      .ok (stdlibState cm 0 0
        [.immediate none, .immediate (some (.scalar a)),
         .immediate (some (.scalar b)), .immediate none]) :=
    stdlib_init_ok hCM rfl rfl rfl rfl rfl rfl (by cases w <;> rfl) hArgs
      (by cases w <;> rfl) (by cases w <;> rfl) (by cases w <;> rfl) rfl rfl
  apply pureStdlibResultV2_of_runs hInit
  apply runsV2_step (s' := stdlibState cm 0 1
    [.immediate none, .immediate (some (.scalar a)),
     .immediate (some (.scalar b)),
     .immediate (some (.bool (decide (decodeScalar b < decodeScalar a))))])
  · exact stdlib_assign_local_ok rfl rfl rfl
      (stdlib_evalRvalueV2_binaryOp_ok (fun h => by cases h)
        (stdlib_evalPrimitiveOperandV2_copy_local rfl rfl
          (by cases w <;> rfl) (by cases w <;> rfl))
        (stdlib_evalPrimitiveOperandV2_copy_local rfl rfl
          (by cases w <;> rfl) (by cases w <;> rfl))
        hOp)
      rfl rfl
  cases hC : decide (decodeScalar b < decodeScalar a) with
  | true =>
    apply runsV2_step (s' := stdlibState cm 1 0
      [.immediate none, .immediate (some (.scalar a)),
       .immediate (some (.scalar b)), .immediate (some (.bool true))])
    · exact stdlib_switchInt_bool_ok rfl rfl rfl rfl rfl rfl
    apply runsV2_step (s' := stdlibState cm 1 1
      [.immediate (some (.scalar a)), .immediate (some (.scalar a)),
       .immediate (some (.scalar b)), .immediate (some (.bool true))])
    · exact stdlib_assign_local_ok rfl rfl (by cases w <;> rfl)
        (stdlib_evalRvalueV2_use_ok rfl (mirTy_int_beq_refl w s))
        (stdlib_writePlaceDestV2_local_imm haChk rfl rfl) rfl
    apply runsV2_done (out := .returned ⟨.scalar a, cm⟩)
    · exact stdlib_return_ok hCM rfl rfl rfl rfl rfl rfl rfl
        (by cases w <;> rfl) (by cases w <;> rfl) (by cases w <;> rfl)
        (by cases w <;> rfl)
    · rfl
  | false =>
    apply runsV2_step (s' := stdlibState cm 2 0
      [.immediate none, .immediate (some (.scalar a)),
       .immediate (some (.scalar b)), .immediate (some (.bool false))])
    · exact stdlib_switchInt_bool_ok rfl rfl rfl rfl rfl rfl
    apply runsV2_step (s' := stdlibState cm 2 1
      [.immediate (some (.scalar b)), .immediate (some (.scalar a)),
       .immediate (some (.scalar b)), .immediate (some (.bool false))])
    · exact stdlib_assign_local_ok rfl rfl (by cases w <;> rfl)
        (stdlib_evalRvalueV2_use_ok rfl (mirTy_int_beq_refl w s))
        (stdlib_writePlaceDestV2_local_imm hbChk rfl rfl) rfl
    apply runsV2_done (out := .returned ⟨.scalar b, cm⟩)
    · exact stdlib_return_ok hCM rfl rfl rfl rfl rfl rfl rfl
        (by cases w <;> rfl) (by cases w <;> rfl) (by cases w <;> rfl)
        (by cases w <;> rfl)
    · rfl

/-- `decodeScalar` of `intMax_exec`'s returned `ScalarVal` equals `specIntMax`
of the decoded inputs. -/
theorem intMax_decode_eq_spec (a b : ScalarVal) :
    decodeScalar (if decide (decodeScalar b < decodeScalar a) then a else b) =
      specIntMax (decodeScalar a) (decodeScalar b) := by
  unfold specIntMax
  cases decide (decodeScalar b < decodeScalar a) <;> rfl

/-- Spec-linked operational contract for `Ord::max`: executes cleanly, preserves
caller memory, and returns a scalar decoding to `specIntMax`. -/
theorem intMax_exec_spec (cm : CallerMemory) (w : IntWidth) (s : Bool)
    (a b : ScalarVal)
    (hCM : validCallerMemory cm = true)
    (haChk : checkValV2 (.scalar a) (.int w s) = true)
    (hbChk : checkValV2 (.scalar b) (.int w s) = true) :
    ∃ r : ScalarVal,
      PureStdlibResultV2 (intMaxBody w s)
        { args := [.scalar a, .scalar b], callerMem := cm } (.scalar r) ∧
      decodeScalar r = specIntMax (decodeScalar a) (decodeScalar b) :=
  ⟨if decide (decodeScalar b < decodeScalar a) then a else b,
    intMax_exec cm w s a b hCM haChk hbChk, intMax_decode_eq_spec a b⟩

/-- `decodeScalar` of `intClamp_exec`'s returned `ScalarVal` equals
`specIntClamp` of the decoded inputs. -/
theorem intClamp_decode_eq_spec (x lo hi : ScalarVal) :
    decodeScalar
        (if decide (decodeScalar x < decodeScalar lo) then lo
         else if decide (decodeScalar hi < decodeScalar x) then hi else x) =
      specIntClamp (decodeScalar x) (decodeScalar lo) (decodeScalar hi) := by
  unfold specIntClamp
  cases decide (decodeScalar x < decodeScalar lo) <;>
    cases decide (decodeScalar hi < decodeScalar x) <;> rfl

/-- Shared panic-strategy parameterized contract for `Ord::clamp` on any
integer `(w, s)` under valid bounds `lo ≤ hi`. -/
private theorem intClamp_exec_with (ps : PanicStrategy) (hlph : Bool)
    (cm : CallerMemory) (w : IntWidth) (s : Bool) (x lo hi : ScalarVal)
    (hCM : validCallerMemory cm = true)
    (hxChk : checkValV2 (.scalar x) (.int w s) = true)
    (hloChk : checkValV2 (.scalar lo) (.int w s) = true)
    (hhiChk : checkValV2 (.scalar hi) (.int w s) = true)
    (hBounds : decodeScalar lo ≤ decodeScalar hi) :
    StdlibResultWithV2 (intClampBody w s) ps hlph
      { args := [.scalar x, .scalar lo, .scalar hi], callerMem := cm }
      (.scalar (if decide (decodeScalar x < decodeScalar lo) then lo
        else if decide (decodeScalar hi < decodeScalar x) then hi else x)) := by
  let ⟨hxW, hxS⟩ := checkValV2_scalar_int_meta hxChk
  let ⟨hloW, hloS⟩ := checkValV2_scalar_int_meta hloChk
  let ⟨hhiW, hhiS⟩ := checkValV2_scalar_int_meta hhiChk
  have hLeLoHi : evalBinOp .le (.scalar lo) (.scalar hi) = .ok (.bool true) := by
    have hOp := intCmp_evalBinOp .le hloW hloS hhiW hhiS
    dsimp only at hOp
    rw [hOp, decide_eq_true hBounds]
  have hArgs : checkArgsMatchV2 [.scalar x, .scalar lo, .scalar hi]
      [.int w s, .int w s, .int w s] = true := by
    change checkValV2 (.scalar x) (.int w s) &&
      (checkValV2 (.scalar lo) (.int w s) &&
        (checkValV2 (.scalar hi) (.int w s) && true)) = true
    rw [hxChk, hloChk, hhiChk]; rfl
  have hInit : initStateV2 (stdlibProgWith (intClampBody w s) ps hlph)
      { args := [.scalar x, .scalar lo, .scalar hi], callerMem := cm } =
      .ok (stdlibState cm 0 0
        [.immediate none, .immediate (some (.scalar x)),
         .immediate (some (.scalar lo)), .immediate (some (.scalar hi)),
         .immediate none, .immediate none, .immediate none, .immediate none]) :=
    stdlib_init_ok hCM rfl rfl rfl rfl rfl rfl (by cases w <;> rfl) hArgs
      (by cases w <;> rfl) (by cases w <;> rfl) (by cases w <;> rfl) rfl rfl
  apply stdlibResultWithV2_of_runs hInit
  apply runsV2_step (s' := stdlibState cm 0 1
    [.immediate none, .immediate (some (.scalar x)),
     .immediate (some (.scalar lo)), .immediate (some (.scalar hi)),
     .immediate (some (.bool true)), .immediate none, .immediate none,
     .immediate none])
  · exact stdlib_assign_local_ok rfl rfl rfl
      (stdlib_evalRvalueV2_binaryOp_ok (fun h => by cases h)
        (stdlib_evalPrimitiveOperandV2_copy_local rfl rfl
          (by cases w <;> rfl) (by cases w <;> rfl))
        (stdlib_evalPrimitiveOperandV2_copy_local rfl rfl
          (by cases w <;> rfl) (by cases w <;> rfl))
        hLeLoHi)
      rfl rfl
  apply runsV2_step (s' := stdlibState cm 1 0
    [.immediate none, .immediate (some (.scalar x)),
     .immediate (some (.scalar lo)), .immediate (some (.scalar hi)),
     .immediate (some (.bool true)), .immediate none, .immediate none,
     .immediate none])
  · exact stdlib_switchInt_bool_ok rfl rfl rfl rfl rfl rfl
  have hLtXLo := intCmp_evalBinOp .lt hxW hxS hloW hloS
  dsimp only at hLtXLo
  apply runsV2_step (s' := stdlibState cm 1 1
    [.immediate none, .immediate (some (.scalar x)),
     .immediate (some (.scalar lo)), .immediate (some (.scalar hi)),
     .immediate (some (.bool true)),
     .immediate (some (.bool (decide (decodeScalar x < decodeScalar lo)))),
     .immediate none, .immediate none])
  · exact stdlib_assign_local_ok rfl rfl rfl
      (stdlib_evalRvalueV2_binaryOp_ok (fun h => by cases h)
        (stdlib_evalPrimitiveOperandV2_copy_local rfl rfl
          (by cases w <;> rfl) (by cases w <;> rfl))
        (stdlib_evalPrimitiveOperandV2_copy_local rfl rfl
          (by cases w <;> rfl) (by cases w <;> rfl))
        hLtXLo)
      rfl rfl
  cases hC1 : decide (decodeScalar x < decodeScalar lo) with
  | true =>
    apply runsV2_step (s' := stdlibState cm 2 0
      [.immediate none, .immediate (some (.scalar x)),
       .immediate (some (.scalar lo)), .immediate (some (.scalar hi)),
       .immediate (some (.bool true)), .immediate (some (.bool true)),
       .immediate none, .immediate none])
    · exact stdlib_switchInt_bool_ok rfl rfl rfl rfl rfl rfl
    apply runsV2_step (s' := stdlibState cm 2 1
      [.immediate (some (.scalar lo)), .immediate (some (.scalar x)),
       .immediate (some (.scalar lo)), .immediate (some (.scalar hi)),
       .immediate (some (.bool true)), .immediate (some (.bool true)),
       .immediate none, .immediate none])
    · exact stdlib_assign_local_ok rfl rfl (by cases w <;> rfl)
        (stdlib_evalRvalueV2_use_ok rfl (mirTy_int_beq_refl w s))
        (stdlib_writePlaceDestV2_local_imm hloChk rfl rfl) rfl
    apply runsV2_done (out := .returned ⟨.scalar lo, cm⟩)
    · exact stdlib_return_ok hCM rfl rfl rfl rfl rfl rfl rfl
        (by cases w <;> rfl) (by cases w <;> rfl) (by cases w <;> rfl)
        (by cases w <;> rfl)
    · rfl
  | false =>
    apply runsV2_step (s' := stdlibState cm 3 0
      [.immediate none, .immediate (some (.scalar x)),
       .immediate (some (.scalar lo)), .immediate (some (.scalar hi)),
       .immediate (some (.bool true)), .immediate (some (.bool false)),
       .immediate none, .immediate none])
    · exact stdlib_switchInt_bool_ok rfl rfl rfl rfl rfl rfl
    have hLtHiX := intCmp_evalBinOp .lt hhiW hhiS hxW hxS
    dsimp only at hLtHiX
    apply runsV2_step (s' := stdlibState cm 3 1
      [.immediate none, .immediate (some (.scalar x)),
       .immediate (some (.scalar lo)), .immediate (some (.scalar hi)),
       .immediate (some (.bool true)), .immediate (some (.bool false)),
       .immediate (some (.bool (decide (decodeScalar hi < decodeScalar x)))),
       .immediate none])
    · exact stdlib_assign_local_ok rfl rfl rfl
        (stdlib_evalRvalueV2_binaryOp_ok (fun h => by cases h)
          (stdlib_evalPrimitiveOperandV2_copy_local rfl rfl
            (by cases w <;> rfl) (by cases w <;> rfl))
          (stdlib_evalPrimitiveOperandV2_copy_local rfl rfl
            (by cases w <;> rfl) (by cases w <;> rfl))
          hLtHiX)
        rfl rfl
    cases hC2 : decide (decodeScalar hi < decodeScalar x) with
    | true =>
      apply runsV2_step (s' := stdlibState cm 4 0
        [.immediate none, .immediate (some (.scalar x)),
         .immediate (some (.scalar lo)), .immediate (some (.scalar hi)),
         .immediate (some (.bool true)), .immediate (some (.bool false)),
         .immediate (some (.bool true)), .immediate none])
      · exact stdlib_switchInt_bool_ok rfl rfl rfl rfl rfl rfl
      apply runsV2_step (s' := stdlibState cm 4 1
        [.immediate (some (.scalar hi)), .immediate (some (.scalar x)),
         .immediate (some (.scalar lo)), .immediate (some (.scalar hi)),
         .immediate (some (.bool true)), .immediate (some (.bool false)),
         .immediate (some (.bool true)), .immediate none])
      · exact stdlib_assign_local_ok rfl rfl (by cases w <;> rfl)
          (stdlib_evalRvalueV2_use_ok rfl (mirTy_int_beq_refl w s))
          (stdlib_writePlaceDestV2_local_imm hhiChk rfl rfl) rfl
      apply runsV2_done (out := .returned ⟨.scalar hi, cm⟩)
      · exact stdlib_return_ok hCM rfl rfl rfl rfl rfl rfl rfl
          (by cases w <;> rfl) (by cases w <;> rfl) (by cases w <;> rfl)
          (by cases w <;> rfl)
      · rfl
    | false =>
      apply runsV2_step (s' := stdlibState cm 5 0
        [.immediate none, .immediate (some (.scalar x)),
         .immediate (some (.scalar lo)), .immediate (some (.scalar hi)),
         .immediate (some (.bool true)), .immediate (some (.bool false)),
         .immediate (some (.bool false)), .immediate none])
      · exact stdlib_switchInt_bool_ok rfl rfl rfl rfl rfl rfl
      apply runsV2_step (s' := stdlibState cm 5 1
        [.immediate (some (.scalar x)), .immediate (some (.scalar x)),
         .immediate (some (.scalar lo)), .immediate (some (.scalar hi)),
         .immediate (some (.bool true)), .immediate (some (.bool false)),
         .immediate (some (.bool false)), .immediate none])
      · exact stdlib_assign_local_ok rfl rfl (by cases w <;> rfl)
          (stdlib_evalRvalueV2_use_ok rfl (mirTy_int_beq_refl w s))
          (stdlib_writePlaceDestV2_local_imm hxChk rfl rfl) rfl
      apply runsV2_done (out := .returned ⟨.scalar x, cm⟩)
      · exact stdlib_return_ok hCM rfl rfl rfl rfl rfl rfl rfl
          (by cases w <;> rfl) (by cases w <;> rfl) (by cases w <;> rfl)
          (by cases w <;> rfl)
      · rfl

/-- Universal operational contract for `Ord::clamp` on any integer `(w, s)`
under valid bounds `lo ≤ hi`. -/
theorem intClamp_exec (cm : CallerMemory) (w : IntWidth) (s : Bool)
    (x lo hi : ScalarVal)
    (hCM : validCallerMemory cm = true)
    (hxChk : checkValV2 (.scalar x) (.int w s) = true)
    (hloChk : checkValV2 (.scalar lo) (.int w s) = true)
    (hhiChk : checkValV2 (.scalar hi) (.int w s) = true)
    (hBounds : decodeScalar lo ≤ decodeScalar hi) :
    PureStdlibResultV2 (intClampBody w s)
      { args := [.scalar x, .scalar lo, .scalar hi], callerMem := cm }
      (.scalar (if decide (decodeScalar x < decodeScalar lo) then lo
        else if decide (decodeScalar hi < decodeScalar x) then hi else x)) :=
  intClamp_exec_with .unwind true cm w s x lo hi hCM hxChk hloChk hhiChk hBounds

/-- Spec-linked operational contract for `Ord::clamp` under valid bounds
`lo ≤ hi`, returning a scalar decoding to `specIntClamp`. -/
theorem intClamp_exec_spec (cm : CallerMemory) (w : IntWidth) (s : Bool)
    (x lo hi : ScalarVal)
    (hCM : validCallerMemory cm = true)
    (hxChk : checkValV2 (.scalar x) (.int w s) = true)
    (hloChk : checkValV2 (.scalar lo) (.int w s) = true)
    (hhiChk : checkValV2 (.scalar hi) (.int w s) = true)
    (hBounds : decodeScalar lo ≤ decodeScalar hi) :
    ∃ r : ScalarVal,
      PureStdlibResultV2 (intClampBody w s)
        { args := [.scalar x, .scalar lo, .scalar hi], callerMem := cm }
        (.scalar r) ∧
      decodeScalar r =
        specIntClamp (decodeScalar x) (decodeScalar lo) (decodeScalar hi) :=
  ⟨if decide (decodeScalar x < decodeScalar lo) then lo
    else if decide (decodeScalar hi < decodeScalar x) then hi else x,
    intClamp_exec cm w s x lo hi hCM hxChk hloChk hhiChk hBounds,
    intClamp_decode_eq_spec x lo hi⟩

/-- `Ord::clamp` executes cleanly under `--panic abort` (`stdlibAbortProg`)
whenever `lo ≤ hi`, composing directly with `intClamp_abort_exec` on the
same `Program`. -/
theorem intClamp_exec_abort (cm : CallerMemory) (w : IntWidth) (s : Bool)
    (x lo hi : ScalarVal)
    (hCM : validCallerMemory cm = true)
    (hxChk : checkValV2 (.scalar x) (.int w s) = true)
    (hloChk : checkValV2 (.scalar lo) (.int w s) = true)
    (hhiChk : checkValV2 (.scalar hi) (.int w s) = true)
    (hBounds : decodeScalar lo ≤ decodeScalar hi) :
    PureStdlibAbortResultV2 (intClampBody w s)
      { args := [.scalar x, .scalar lo, .scalar hi], callerMem := cm }
      (.scalar (if decide (decodeScalar x < decodeScalar lo) then lo
        else if decide (decodeScalar hi < decodeScalar x) then hi else x)) :=
  intClamp_exec_with .abort false cm w s x lo hi hCM hxChk hloChk hhiChk hBounds

/-- Universal abort contract for `Ord::clamp` on any integer `(w, s)` under
`hi < lo` (`min > max`) with `--panic abort`. -/
theorem intClamp_abort_exec (cm : CallerMemory) (w : IntWidth) (s : Bool)
    (x lo hi : ScalarVal)
    (hCM : validCallerMemory cm = true)
    (hxChk : checkValV2 (.scalar x) (.int w s) = true)
    (hloChk : checkValV2 (.scalar lo) (.int w s) = true)
    (hhiChk : checkValV2 (.scalar hi) (.int w s) = true)
    (hPanic : decodeScalar hi < decodeScalar lo) :
    PureStdlibAbortV2 (intClampBody w s)
      { args := [.scalar x, .scalar lo, .scalar hi], callerMem := cm } := by
  let ⟨hloW, hloS⟩ := checkValV2_scalar_int_meta hloChk
  let ⟨hhiW, hhiS⟩ := checkValV2_scalar_int_meta hhiChk
  have hGtLoHi : evalBinOp .le (.scalar lo) (.scalar hi) = .ok (.bool false) := by
    have hOp := intCmp_evalBinOp .le hloW hloS hhiW hhiS
    dsimp only at hOp
    rw [hOp, decide_eq_false (int_not_le_of_gt hPanic)]
  have hArgs : checkArgsMatchV2 [.scalar x, .scalar lo, .scalar hi]
      [.int w s, .int w s, .int w s] = true := by
    change checkValV2 (.scalar x) (.int w s) &&
      (checkValV2 (.scalar lo) (.int w s) &&
        (checkValV2 (.scalar hi) (.int w s) && true)) = true
    rw [hxChk, hloChk, hhiChk]; rfl
  have hInit : initStateV2 (stdlibAbortProg (intClampBody w s))
      { args := [.scalar x, .scalar lo, .scalar hi], callerMem := cm } =
      .ok (stdlibState cm 0 0
        [.immediate none, .immediate (some (.scalar x)),
         .immediate (some (.scalar lo)), .immediate (some (.scalar hi)),
         .immediate none, .immediate none, .immediate none, .immediate none]) :=
    stdlib_init_ok hCM rfl rfl rfl rfl rfl rfl (by cases w <;> rfl) hArgs
      (by cases w <;> rfl) (by cases w <;> rfl) (by cases w <;> rfl) rfl rfl
  apply pureStdlibAbortV2_of_runs hInit
  apply runsV2_step (s' := stdlibState cm 0 1
    [.immediate none, .immediate (some (.scalar x)),
     .immediate (some (.scalar lo)), .immediate (some (.scalar hi)),
     .immediate (some (.bool false)), .immediate none, .immediate none,
     .immediate none])
  · exact stdlib_assign_local_ok rfl rfl rfl
      (stdlib_evalRvalueV2_binaryOp_ok (fun h => by cases h)
        (stdlib_evalPrimitiveOperandV2_copy_local rfl rfl
          (by cases w <;> rfl) (by cases w <;> rfl))
        (stdlib_evalPrimitiveOperandV2_copy_local rfl rfl
          (by cases w <;> rfl) (by cases w <;> rfl))
        hGtLoHi)
      rfl rfl
  apply runsV2_step (s' := stdlibState cm 6 0
    [.immediate none, .immediate (some (.scalar x)),
     .immediate (some (.scalar lo)), .immediate (some (.scalar hi)),
     .immediate (some (.bool false)), .immediate none, .immediate none,
     .immediate none])
  · exact stdlib_switchInt_bool_ok rfl rfl rfl rfl rfl rfl
  apply runsV2_done (out := .aborted cm)
  · exact stdlibAbort_panicAbort_rodata_ok hCM rfl rfl rfl rfl rfl
      (by cases w <;> rfl) rfl rfl rfl
  · rfl

/-- Total contract for `Ord::clamp` under `--panic abort` (`stdlibAbortProg`)
across all integer inputs `(x, lo, hi)` without preconditions on `(lo, hi)`.
-/
theorem intClamp_total_abort (cm : CallerMemory) (w : IntWidth) (s : Bool)
    (x lo hi : ScalarVal)
    (hCM : validCallerMemory cm = true)
    (hxChk : checkValV2 (.scalar x) (.int w s) = true)
    (hloChk : checkValV2 (.scalar lo) (.int w s) = true)
    (hhiChk : checkValV2 (.scalar hi) (.int w s) = true) :
    (decodeScalar lo ≤ decodeScalar hi ∧
      PureStdlibAbortResultV2 (intClampBody w s)
        { args := [.scalar x, .scalar lo, .scalar hi], callerMem := cm }
        (.scalar (if decide (decodeScalar x < decodeScalar lo) then lo
          else if decide (decodeScalar hi < decodeScalar x) then hi else x))) ∨
    (decodeScalar hi < decodeScalar lo ∧
      PureStdlibAbortV2 (intClampBody w s)
        { args := [.scalar x, .scalar lo, .scalar hi], callerMem := cm }) := by
  cases h : decide (decodeScalar lo ≤ decodeScalar hi) with
  | true =>
    have hLe : decodeScalar lo ≤ decodeScalar hi := of_decide_eq_true h
    exact Or.inl ⟨hLe,
      intClamp_exec_abort cm w s x lo hi hCM hxChk hloChk hhiChk hLe⟩
  | false =>
    have hGt : decodeScalar hi < decodeScalar lo :=
      cmp_int_lt_of_not_le (of_decide_eq_false h)
    exact Or.inr ⟨hGt,
      intClamp_abort_exec cm w s x lo hi hCM hxChk hloChk hhiChk hGt⟩

end Anneal.Stdlib.Cmp

end
