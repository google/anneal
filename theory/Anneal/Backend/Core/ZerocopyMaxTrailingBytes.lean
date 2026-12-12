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
public import Init.Data.BitVec.BasicAux
public import Init.Data.Nat.Basic
public import Init.Data.List.Basic
public import Init.Data.Option.Basic
public import Trusted
public import Trusted.MirAst
public import Trusted.MirSemantics
public import Anneal.InitLemmas
public import Anneal.NatBitwise
public import Anneal.PTree
public import Anneal.MirWp
public import Anneal.Backend.Rules
public import Anneal.Backend.CtxFact
public import Anneal.Backend.TreeCert.Data
public import Anneal.Backend.Core
public import Anneal.Backend.Core.ZerocopyRoundDown
public import Anneal.PureLift.Lens
public import Anneal.PureLift.Plan

public section

/-!
# `TrailingSliceLayout::max_trailing_bytes` & Complementary-Mask OR-to-ADD
# (`Anneal.Backend.Core.ZerocopyMaxTrailingBytes`)

Zero-TCB (`0` `trusted/` edits) Pass-1 verification targeting
`google/zerocopy` (`491825bcdbd10e1357c10658819c148da26a9cdd`)
`TrailingSliceLayout::max_trailing_bytes`
(`zerocopy/src/layout.rs:246-341`, `4035-4045`, `4529-4559`):

1. **Full `max_trailing_bytes` Equivalence, Optimality & Components
   (Section 1):**
   Across every width `sh < w` (`align = 2 ^ sh`), `size_base < 2 ^ w`,
   `size_phase < 2 ^ sh`, and `available_bytes < 2 ^ w` — covering zero and
   nonzero `size_phase`, `checked_add` overflow, and `checked_sub` underflow:
   - `max_trailing_bytes_eq_kani_spec`: proves the 6-step bitwise
     implementation (`rounded_phase`, `checked_add`, `checked_sub`,
     `round_down_to_next_multiple_of_alignment`, `initial_padding`,
     `aligned_bytes | initial_padding`, `layout.rs:283-340`) equals the Kani
     postcondition (`available_bytes.checked_sub(size_base).map(round_down)
     .and_then(|r| r.checked_sub(size_phase))`, `layout.rs:246-251`).
   - `max_trailing_bytes_iff_fits`: proves `prove_max_trailing_bytes`
     (`layout.rs:4529-4540`): when `Some max_bytes` is returned, `max_bytes <
     2 ^ w` and `t ≤ max_bytes ↔ object_size(t) ≤ available_bytes` for every
     `t : Nat`; when `None` is returned, no `t : Nat` fits.
   - `max_trailing_bytes_components`: proves
     `prove_max_trailing_bytes_components` (`layout.rs:4544-4559`): when
     `Some max_bytes` is returned, `size_base ≤ available_bytes`,
     `size_phase + max_bytes = round_down(available_bytes - size_base, align)`,
     and `size_base + (size_phase + max_bytes) ≤ available_bytes`.
2. **Standalone Zero-`CtxFact` Complementary-Mask OR-to-ADD
   (`specAlignedOrLowMaskEqAdd`, `ruleId := 37`, `.eqExact`, Section 2):**
   Extends `coreFreezeRuleSpecs` in userland without requiring any external
   `CtxFact` assumption: when `sh < w`,
   `((x &_w !(2 ^ sh - 1)) |_w (y &_w (2 ^ sh - 1))) =_w
    ((x &_w !(2 ^ sh - 1)) +_w (y &_w (2 ^ sh - 1)))`
   preserving all four `ValOutcome`s (`.ok`, `.poison`, `.trap`,
   `.immediateUB`). Proved sound and oracle-preserving (`maxTrailingRuleSpecs`,
   `ext_mir_capture_eq_gate`).
   **First-customer gap:** `ruleId := 37` cannot fire on the verbatim
   `TrailingSliceLayout::max_trailing_bytes` MIR (`layout.rs:313-339`) for two
   reasons: (a) `size_align` is a runtime value so rounding lowers to
   `BitAnd(extra, BitNot(Sub(size_align, 1)))` rather than a literal mask
   `lit(2 ^ sh - 1)`, and (b) `initial_padding = rounded_phase - size_phase` is
   a subtraction rather than `y & mask`. Firing on verbatim
   `max_trailing_bytes` requires an OR-to-ADD rule accepting a non-literal
   `BitNot(Sub(a, 1))` power-of-two mask node plus a `CtxFact` establishing
   `initial_padding < align` (extending `ZerocopyLayoutAdvance`'s `ruleId :=
   26`), in addition to `rustc-capture` of the real function body.
3. **Standalone Synthetic `Trusted.MirAst.Body` Canary (Section 3):**
   `[synthetic model]` Lowers standalone synthetic straight-line MIR
   `anneal::synthetic::complementary_mask_or_align8` (`((x & !7) | (y & 7))`)
   via `lowerMirBodyToCore .isize` to exercise `ruleId := 37` end-to-end under
   `Anneal.MirWp.Returns`. It does not represent the verbatim
   `max_trailing_bytes` body (Section 1 carries the real `layout.rs` proof).
4. **Fail-Closed Negative Controls (Section 4):**
   - Overlapping masks (`(x & !7) | (y & 15)`) fail `OR == ADD` on
     `x = 8, y = 8` (`8 ≠ 16`).
   - `specAlignedOrLowMaskEqAdd.check` rejects out-of-range shift `sh = 64` at
     `w = 64`, mismatched complementary masks (`!7` vs `& 15`), and wrong RHS
     operator (`subWrap` vs `addWrap`).
-/

namespace Anneal.Backend.Core.ZerocopyMaxTrailingBytes

open Trusted.MirAst Trusted.MirSemantics Anneal.InitLemmas Anneal.NatBitwise
open Anneal.PTree Anneal.MirWp Anneal.Backend Anneal.Backend.Core
open Anneal.Backend.Core.ZerocopyRoundDown Anneal.PureLift

@[expose] def zmtUsizeConst (n : Nat) : Operand :=
  .constant { ty := .int .isize false, lit := .scalar (BitVec.ofNat 128 n) }

/-! ## 1. `TrailingSliceLayout::max_trailing_bytes` Equivalence & Optimality -/

/-- Exact power-of-two round-down `floor(x / 2^sh) * 2^sh`. -/
@[expose] def roundDownPow2 (x sh : Nat) : Nat :=
  Nat.div x (pow2W sh) * pow2W sh

/-- Exact power-of-two round-up to the least multiple of `2^sh` at or above
`x`. -/
@[expose] def roundUpPow2 (x sh : Nat) : Nat :=
  match Nat.beq (Nat.mod x (pow2W sh)) 0 with
  | true => x
  | false => x + (pow2W sh - Nat.mod x (pow2W sh))

/-- Unbounded object-size formula (`zerocopy/src/layout.rs:271-273`):
`size_base + round_up(size_phase + trailing_bytes, 2^sh)`. -/
@[expose] def objectSizeNat (sizeBase sh sizePhase trailingBytes : Nat) : Nat :=
  sizeBase + roundUpPow2 (sizePhase + trailingBytes) sh

/-- Kani postcondition specification for
`TrailingSliceLayout::max_trailing_bytes` (`zerocopy/src/layout.rs:246-251`). -/
@[expose] def specMaxTrailingBytesKani
    (sh sizeBase sizePhase availableBytes : Nat) : Option Nat :=
  match Nat.blt availableBytes sizeBase with
  | true => none
  | false =>
    let bytes := availableBytes - sizeBase
    let rounded := roundDownPow2 bytes sh
    match Nat.blt rounded sizePhase with
    | true => none
    | false => some (rounded - sizePhase)

/-- Bitwise implementation model of `TrailingSliceLayout::max_trailing_bytes`
(`zerocopy/src/layout.rs:283-340`). -/
@[expose] def implMaxTrailingBytes
    (w sh sizeBase sizePhase availableBytes : Nat) : Option Nat :=
  let align := pow2W sh
  let roundedPhase :=
    match Nat.beq sizePhase 0 with | true => 0 | false => align
  match Nat.blt (sizeBase + roundedPhase) (pow2W w) with
  | false => none
  | true =>
    let minimumSize := sizeBase + roundedPhase
    match Nat.blt availableBytes minimumSize with
    | true => none
    | false =>
      let extraBytes := availableBytes - minimumSize
      let alignedBytes := Nat.land extraBytes (maskW w - (align - 1))
      let initialPadding := roundedPhase - sizePhase
      some (Nat.lor alignedBytes initialPadding)

private theorem zmt_mod_eq_zero_iff_exists {a m : Nat} :
    Nat.mod a m = 0 ↔ a = Nat.div a m * m := by
  constructor
  · intro h0
    have hDiv := nat_div_add_mod a m
    rw [h0, Nat.add_zero, Nat.mul_comm] at hDiv
    exact hDiv.symm
  · intro hEq
    rw [hEq]
    exact nat_mul_mod_left (Nat.div a m) m

private theorem zmt_roundDownPow2_le (x sh : Nat) :
    roundDownPow2 x sh ≤ x := by
  dsimp only [roundDownPow2]
  have hDiv := nat_div_add_mod x (pow2W sh)
  rw [Nat.mul_comm] at hDiv
  have hLe : Nat.div x (pow2W sh) * pow2W sh ≤
      Nat.div x (pow2W sh) * pow2W sh + Nat.mod x (pow2W sh) :=
    Nat.le_add_right _ _
  rw [hDiv] at hLe
  exact hLe

private theorem zmt_lt_roundDownPow2_add (x sh : Nat) :
    x < roundDownPow2 x sh + pow2W sh := by
  dsimp only [roundDownPow2]
  have hDiv := nat_div_add_mod x (pow2W sh)
  rw [Nat.mul_comm] at hDiv
  have hModLt : Nat.mod x (pow2W sh) < pow2W sh := nat_mod_lt x (pow2W_pos sh)
  have hLt := Nat.add_lt_add_left hModLt (Nat.div x (pow2W sh) * pow2W sh)
  rw [hDiv] at hLt
  exact hLt

private theorem zmt_roundDownPow2_mod (x sh : Nat) :
    Nat.mod (roundDownPow2 x sh) (pow2W sh) = 0 := by
  dsimp only [roundDownPow2]
  exact nat_mul_mod_left (Nat.div x (pow2W sh)) (pow2W sh)

private theorem zmt_roundDownPow2_unique {x sh m : Nat}
    (hMod : Nat.mod m (pow2W sh) = 0)
    (hLe : m ≤ x) (hLt : x < m + pow2W sh) :
    m = roundDownPow2 x sh := by
  have hM := (zmt_mod_eq_zero_iff_exists (a := m) (m := pow2W sh)).mp hMod
  have hD := nat_div_add_mod x (pow2W sh)
  rw [Nat.mul_comm] at hD
  have hQ1 : Nat.div m (pow2W sh) ≤ Nat.div x (pow2W sh) := by
    cases Nat.lt_or_ge (Nat.div x (pow2W sh)) (Nat.div m (pow2W sh)) with
    | inr h => exact h
    | inl hGt =>
      have hStep : Nat.div x (pow2W sh) + 1 ≤ Nat.div m (pow2W sh) := hGt
      have hMul := Nat.mul_le_mul_right (pow2W sh) hStep
      rw [Nat.add_mul, Nat.one_mul, ← hM] at hMul
      have hXlt : x < m :=
        Nat.lt_of_lt_of_le (zmt_lt_roundDownPow2_add x sh) hMul
      exact False.elim (Nat.not_lt_of_ge hLe hXlt)
  have hQ2 : Nat.div x (pow2W sh) ≤ Nat.div m (pow2W sh) := by
    cases Nat.lt_or_ge (Nat.div m (pow2W sh)) (Nat.div x (pow2W sh)) with
    | inr h => exact h
    | inl hGt =>
      have hStep : Nat.div m (pow2W sh) + 1 ≤ Nat.div x (pow2W sh) := hGt
      have hMul := Nat.mul_le_mul_right (pow2W sh) hStep
      rw [Nat.add_mul, Nat.one_mul, ← hM] at hMul
      have hGe : m + pow2W sh ≤ x :=
        Nat.le_trans hMul (zmt_roundDownPow2_le x sh)
      exact False.elim (Nat.not_lt_of_ge hGe hLt)
  have hEq : Nat.div m (pow2W sh) = Nat.div x (pow2W sh) :=
    Nat.le_antisymm hQ1 hQ2
  dsimp only [roundDownPow2]
  rw [hM, hEq]

/-- Bitwise round-down `n &&& !(2^sh - 1)` equals `roundDownPow2 n sh` for all
`sh < w` and `n < 2^w`. -/
theorem zmt_land_hiMask_eq_roundDown {w sh n : Nat} (hSh : sh < w)
    (hn : n < pow2W w) :
    Nat.land n (maskW w - (pow2W sh - 1)) = roundDownPow2 n sh := by
  have hK := round_down_kani_contract_exact hSh hn
  exact zmt_roundDownPow2_unique hK.2.1 hK.1 hK.2.2.2

private theorem zmt_mul_pow2_testBit_lt {k sh i : Nat} (hi : i < sh) :
    Nat.testBit (k * pow2W sh) i = false := by
  change Nat.testBit (k * HPow.hPow (2 : Nat) sh) i = false
  rw [← Nat.shiftLeft_eq]
  change Nat.testBit (Nat.shiftLeft k sh) i = false
  rw [testBit_shiftLeft, decide_eq_false (Nat.not_le_of_gt hi),
      Bool.false_and]

/-- **Disjoint-Bits OR = Sum (`zerocopy/src/layout.rs:335-339`):**
If `a` is a multiple of `2^sh` and `b < 2^sh`, their set bits are disjoint so
`Nat.lor a b = a + b`. -/
theorem zmt_aligned_lor_eq_add {sh a b : Nat}
    (hMod : Nat.mod a (pow2W sh) = 0) (hb : b < pow2W sh) :
    Nat.lor a b = a + b := by
  have hDisj : Nat.land a b = 0 := by
    have hA := (zmt_mod_eq_zero_iff_exists (m := pow2W sh)).mp hMod
    apply eq_of_testBit_eq
    intro i
    rw [testBit_land, zero_testBit]
    cases Nat.lt_or_ge i sh with
    | inl hLt =>
      rw [hA, zmt_mul_pow2_testBit_lt hLt, Bool.false_and]
    | inr hGe =>
      have hbPow : b < Nat.pow 2 i :=
        Nat.lt_of_lt_of_le hb (nat_two_pow_le_of_le hGe)
      rw [testBit_eq_false_of_lt hbPow, Bool.and_false]
  have h := Anneal.NatBitwise.lor_add_land a b
  rw [hDisj, Nat.add_zero] at h
  exact h

private theorem zmt_roundDownPow2_add_align (x sh : Nat) :
    roundDownPow2 (x + pow2W sh) sh = roundDownPow2 x sh + pow2W sh := by
  have hMod : Nat.mod (roundDownPow2 x sh + pow2W sh) (pow2W sh) = 0 := by
    dsimp only [roundDownPow2]
    have hMul : Nat.div x (pow2W sh) * pow2W sh + pow2W sh =
        (Nat.div x (pow2W sh) + 1) * pow2W sh := by
      rw [Nat.add_mul, Nat.one_mul]
    rw [hMul]
    exact nat_mul_mod_left _ _
  have hLe : roundDownPow2 x sh + pow2W sh ≤ x + pow2W sh :=
    Nat.add_le_add_right (zmt_roundDownPow2_le x sh) (pow2W sh)
  have hLt : x + pow2W sh < (roundDownPow2 x sh + pow2W sh) + pow2W sh :=
    Nat.add_lt_add_right (zmt_lt_roundDownPow2_add x sh) (pow2W sh)
  exact (zmt_roundDownPow2_unique hMod hLe hLt).symm

private theorem zmt_roundDownPow2_of_lt {x sh : Nat} (hx : x < pow2W sh) :
    roundDownPow2 x sh = 0 := by
  have hMod : Nat.mod 0 (pow2W sh) = 0 := Nat.zero_mod (pow2W sh)
  have hLt : x < 0 + pow2W sh := by rw [Nat.zero_add]; exact hx
  exact (zmt_roundDownPow2_unique hMod (Nat.zero_le x) hLt).symm

private theorem zmt_roundUpPow2_ge (x sh : Nat) : x ≤ roundUpPow2 x sh := by
  dsimp only [roundUpPow2]
  cases Nat.beq (Nat.mod x (pow2W sh)) 0 with
  | true => exact Nat.le_refl x
  | false => exact Nat.le_add_right x _

private theorem zmt_roundUpPow2_mod (x sh : Nat) :
    Nat.mod (roundUpPow2 x sh) (pow2W sh) = 0 := by
  dsimp only [roundUpPow2]
  cases h0 : Nat.beq (Nat.mod x (pow2W sh)) 0 with
  | true => exact nat_eq_of_beq h0
  | false =>
    have hModLt : Nat.mod x (pow2W sh) < pow2W sh :=
      nat_mod_lt x (pow2W_pos sh)
    have hDiv := nat_div_add_mod x (pow2W sh)
    have hSub : pow2W sh - Nat.mod x (pow2W sh) + Nat.mod x (pow2W sh) =
        pow2W sh :=
      Nat.sub_add_cancel (Nat.le_of_lt hModLt)
    have hSum :
        x + (pow2W sh - Nat.mod x (pow2W sh)) =
          (Nat.div x (pow2W sh) + 1) * pow2W sh := by
      have hStep :
          (pow2W sh * Nat.div x (pow2W sh) + Nat.mod x (pow2W sh)) +
              (pow2W sh - Nat.mod x (pow2W sh)) =
            pow2W sh * Nat.div x (pow2W sh) + pow2W sh := by
        rw [Nat.add_assoc, Nat.add_comm (Nat.mod x (pow2W sh)) _, hSub]
      rw [hDiv] at hStep
      rw [hStep, Nat.add_mul, Nat.one_mul, Nat.mul_comm]
    rw [hSum]
    exact nat_mul_mod_left _ _

private theorem zmt_roundUpPow2_lt_add (x sh : Nat) :
    roundUpPow2 x sh < x + pow2W sh := by
  dsimp only [roundUpPow2]
  cases h0 : Nat.beq (Nat.mod x (pow2W sh)) 0 with
  | true => exact Nat.lt_add_of_pos_right (pow2W_pos sh)
  | false =>
    have hNe : Nat.mod x (pow2W sh) ≠ 0 :=
      fun hc => by rw [hc] at h0; cases h0
    have hSubLt : pow2W sh - Nat.mod x (pow2W sh) < pow2W sh :=
      Nat.sub_lt (pow2W_pos sh) (Nat.pos_of_ne_zero hNe)
    exact Nat.add_lt_add_left hSubLt x

/-- Key equivalence from `zerocopy/src/layout.rs:327-334`: when `k` is a
multiple of `2^sh`, `roundUpPow2 x sh ≤ k ↔ x ≤ k`. -/
theorem zmt_roundUpPow2_le_iff {sh x k : Nat}
    (hMod : Nat.mod k (pow2W sh) = 0) :
    roundUpPow2 x sh ≤ k ↔ x ≤ k := by
  constructor
  · intro h
    exact Nat.le_trans (zmt_roundUpPow2_ge x sh) h
  · intro hLe
    have hK := (zmt_mod_eq_zero_iff_exists (a := k) (m := pow2W sh)).mp hMod
    have hR := (zmt_mod_eq_zero_iff_exists (a := roundUpPow2 x sh)
      (m := pow2W sh)).mp (zmt_roundUpPow2_mod x sh)
    cases Nat.lt_or_ge k (roundUpPow2 x sh) with
    | inr h => exact h
    | inl hGt =>
      have hDivGt :
          Nat.div k (pow2W sh) < Nat.div (roundUpPow2 x sh) (pow2W sh) := by
        cases Nat.lt_or_ge (Nat.div k (pow2W sh))
            (Nat.div (roundUpPow2 x sh) (pow2W sh)) with
        | inl h => exact h
        | inr hGe =>
          have hMul := Nat.mul_le_mul_right (pow2W sh) hGe
          rw [← hK, ← hR] at hMul
          exact False.elim (Nat.not_lt_of_ge hMul hGt)
      have hStep : Nat.div k (pow2W sh) + 1 ≤
          Nat.div (roundUpPow2 x sh) (pow2W sh) := hDivGt
      have hMul := Nat.mul_le_mul_right (pow2W sh) hStep
      rw [Nat.add_mul, Nat.one_mul, ← hK, ← hR] at hMul
      have hXlt : roundUpPow2 x sh < k + pow2W sh :=
        Nat.lt_of_lt_of_le (zmt_roundUpPow2_lt_add x sh)
          (Nat.add_le_add_right hLe (pow2W sh))
      exact False.elim (Nat.not_lt_of_ge hMul hXlt)

/-- Maximum multiple property: for any multiple `k` of `2^sh`,
`k ≤ x ↔ k ≤ roundDownPow2 x sh`. -/
theorem zmt_le_roundDownPow2_iff {sh x k : Nat}
    (hMod : Nat.mod k (pow2W sh) = 0) :
    k ≤ roundDownPow2 x sh ↔ k ≤ x := by
  constructor
  · intro h
    exact Nat.le_trans h (zmt_roundDownPow2_le x sh)
  · intro hLe
    have hK := (zmt_mod_eq_zero_iff_exists (a := k) (m := pow2W sh)).mp hMod
    have hD : roundDownPow2 x sh = Nat.div x (pow2W sh) * pow2W sh := rfl
    cases Nat.lt_or_ge (roundDownPow2 x sh) k with
    | inr h => exact h
    | inl hGt =>
      have hDivGt : Nat.div x (pow2W sh) < Nat.div k (pow2W sh) := by
        cases Nat.lt_or_ge (Nat.div x (pow2W sh)) (Nat.div k (pow2W sh)) with
        | inl h => exact h
        | inr hGe =>
          have hMul := Nat.mul_le_mul_right (pow2W sh) hGe
          rw [← hK, ← hD] at hMul
          exact False.elim (Nat.not_lt_of_ge hMul hGt)
      have hStep : Nat.div x (pow2W sh) + 1 ≤ Nat.div k (pow2W sh) := hDivGt
      have hMul := Nat.mul_le_mul_right (pow2W sh) hStep
      rw [Nat.add_mul, Nat.one_mul, ← hK, ← hD] at hMul
      have hXlt : x < k :=
        Nat.lt_of_lt_of_le (zmt_lt_roundDownPow2_add x sh) hMul
      exact False.elim (Nat.not_lt_of_ge hLe hXlt)

/-- **Full Implementation = Kani Specification Equivalence
(`zerocopy/src/layout.rs:246-341`):**
For every `sh < w`, `sizeBase < 2^w`, `sizePhase < 2^sh`, and
`availableBytes < 2^w`, `implMaxTrailingBytes` agrees with
`specMaxTrailingBytesKani` in all branches (including zero/nonzero phase,
`checked_add` overflow, and `checked_sub` underflow). -/
theorem max_trailing_bytes_eq_kani_spec
    {w sh sizeBase sizePhase availableBytes : Nat}
    (hSh : sh < w)
    (hBase : sizeBase < pow2W w)
    (hPhase : sizePhase < pow2W sh)
    (hAvail : availableBytes < pow2W w) :
    implMaxTrailingBytes w sh sizeBase sizePhase availableBytes =
      specMaxTrailingBytesKani sh sizeBase sizePhase availableBytes := by
  unfold implMaxTrailingBytes specMaxTrailingBytesKani
  cases hP0 : Nat.beq sizePhase 0 with
  | true =>
    have hPhaseEq : sizePhase = 0 := nat_eq_of_beq hP0
    subst hPhaseEq
    dsimp only
    rw [Nat.add_zero]
    have hBltW : Nat.blt sizeBase (pow2W w) = true := nat_blt_true hBase
    rw [hBltW]
    dsimp only
    cases hLtB : Nat.blt availableBytes sizeBase with
    | true => rfl
    | false =>
      dsimp only
      have hBlt0 : Nat.blt (roundDownPow2 (availableBytes - sizeBase) sh) 0 =
          false := nat_blt_false (Nat.zero_le _)
      rw [hBlt0]
      dsimp only
      have hExtraLt : availableBytes - sizeBase < pow2W w :=
        Nat.lt_of_le_of_lt (Nat.sub_le _ _) hAvail
      have hLand := zmt_land_hiMask_eq_roundDown hSh hExtraLt
      rw [hLand, Nat.sub_zero, Nat.sub_zero, lor_zero_right]
  | false =>
    have hPhaseNe : sizePhase ≠ 0 := fun hc => by rw [hc] at hP0; cases hP0
    have hPhasePos : 0 < sizePhase := Nat.pos_of_ne_zero hPhaseNe
    dsimp only
    cases hFitW : Nat.blt (sizeBase + pow2W sh) (pow2W w) with
    | false =>
      dsimp only
      have hSumGe : pow2W w ≤ sizeBase + pow2W sh :=
        (nat_blt_false_iff _ _).mp hFitW
      cases hLtB : Nat.blt availableBytes sizeBase with
      | true => rfl
      | false =>
        dsimp only
        have hGeB : sizeBase ≤ availableBytes :=
          (nat_blt_false_iff _ _).mp hLtB
        have hDiffLt : availableBytes - sizeBase < pow2W sh := by
          cases Nat.lt_or_ge (availableBytes - sizeBase) (pow2W sh) with
          | inl h => exact h
          | inr hGe =>
            have hSumGe2 : sizeBase + pow2W sh ≤ availableBytes := by
              have h1 := Nat.add_le_add_left hGe sizeBase
              rw [Nat.add_sub_of_le hGeB] at h1
              exact h1
            exact False.elim
              (Nat.not_lt_of_ge (Nat.le_trans hSumGe hSumGe2) hAvail)
        have hRd0 : roundDownPow2 (availableBytes - sizeBase) sh = 0 :=
          zmt_roundDownPow2_of_lt hDiffLt
        rw [hRd0, nat_blt_true hPhasePos]
    | true =>
      dsimp only
      cases hLtMin : Nat.blt availableBytes (sizeBase + pow2W sh) with
      | true =>
        dsimp only
        have hAvailLtMin : availableBytes < sizeBase + pow2W sh :=
          (nat_blt_iff _ _).mp hLtMin
        cases hLtB : Nat.blt availableBytes sizeBase with
        | true => rfl
        | false =>
          dsimp only
          have hGeB : sizeBase ≤ availableBytes :=
            (nat_blt_false_iff _ _).mp hLtB
          have hDiffLt : availableBytes - sizeBase < pow2W sh := by
            cases Nat.lt_or_ge (availableBytes - sizeBase) (pow2W sh) with
            | inl h => exact h
            | inr hGe =>
              have hSumGe2 : sizeBase + pow2W sh ≤ availableBytes := by
                have h1 := Nat.add_le_add_left hGe sizeBase
                rw [Nat.add_sub_of_le hGeB] at h1
                exact h1
              exact False.elim (Nat.not_lt_of_ge hSumGe2 hAvailLtMin)
          have hRd0 : roundDownPow2 (availableBytes - sizeBase) sh = 0 :=
            zmt_roundDownPow2_of_lt hDiffLt
          rw [hRd0, nat_blt_true hPhasePos]
      | false =>
        dsimp only
        have hAvailGeMin : sizeBase + pow2W sh ≤ availableBytes :=
          (nat_blt_false_iff _ _).mp hLtMin
        have hAvailGeBase : sizeBase ≤ availableBytes :=
          Nat.le_trans (Nat.le_add_right _ _) hAvailGeMin
        have hLtB : Nat.blt availableBytes sizeBase = false :=
          nat_blt_false hAvailGeBase
        rw [hLtB]
        dsimp only
        have hExtraRel :
            (availableBytes - (sizeBase + pow2W sh)) + pow2W sh =
              availableBytes - sizeBase := by
          have h1 : sizeBase + ((availableBytes - (sizeBase + pow2W sh)) +
              pow2W sh) = sizeBase + (availableBytes - sizeBase) := by
            rw [Nat.add_sub_of_le hAvailGeBase, Nat.add_comm
                (availableBytes - (sizeBase + pow2W sh)) (pow2W sh),
                ← Nat.add_assoc, Nat.add_sub_of_le hAvailGeMin]
          exact Nat.add_left_cancel h1
        have hRdStep :
            roundDownPow2 (availableBytes - sizeBase) sh =
              roundDownPow2 (availableBytes - (sizeBase + pow2W sh)) sh +
                pow2W sh := by
          rw [← hExtraRel]
          exact zmt_roundDownPow2_add_align _ sh
        have hRdGePhase :
            sizePhase ≤ roundDownPow2 (availableBytes - sizeBase) sh := by
          rw [hRdStep]
          exact Nat.le_trans (Nat.le_of_lt hPhase) (Nat.le_add_left _ _)
        rw [nat_blt_false hRdGePhase]
        dsimp only
        have hExtraLt : availableBytes - (sizeBase + pow2W sh) < pow2W w :=
          Nat.lt_of_le_of_lt (Nat.sub_le _ _) hAvail
        have hLand := zmt_land_hiMask_eq_roundDown hSh hExtraLt
        have hPadLt : pow2W sh - sizePhase < pow2W sh :=
          Nat.sub_lt (pow2W_pos sh) hPhasePos
        rw [hLand, zmt_aligned_lor_eq_add (zmt_roundDownPow2_mod _ sh) hPadLt,
            hRdStep]
        have hSubEq :
            roundDownPow2 (availableBytes - (sizeBase + pow2W sh)) sh +
                (pow2W sh - sizePhase) =
              roundDownPow2 (availableBytes - (sizeBase + pow2W sh)) sh +
                pow2W sh - sizePhase :=
          (Nat.add_sub_assoc (Nat.le_of_lt hPhase) _).symm
        rw [hSubEq]

/-- **`prove_max_trailing_bytes` (`zerocopy/src/layout.rs:4529-4540`):**
`implMaxTrailingBytes` returns `Some maxBytes` with `maxBytes < 2^w` iff at
least one trailing byte count fits, and in that case
`t ≤ maxBytes ↔ objectSizeNat sizeBase sh sizePhase t ≤ availableBytes`
for every `t : Nat`. When `None` is returned, no `t : Nat` fits. -/
theorem max_trailing_bytes_iff_fits
    {w sh sizeBase sizePhase availableBytes : Nat}
    (hSh : sh < w)
    (hBase : sizeBase < pow2W w)
    (hPhase : sizePhase < pow2W sh)
    (hAvail : availableBytes < pow2W w) :
    match implMaxTrailingBytes w sh sizeBase sizePhase availableBytes with
    | some maxBytes =>
      maxBytes < pow2W w ∧
      ∀ t : Nat, t ≤ maxBytes ↔
        objectSizeNat sizeBase sh sizePhase t ≤ availableBytes
    | none =>
      ∀ t : Nat,
        ¬ (objectSizeNat sizeBase sh sizePhase t ≤ availableBytes) := by
  rw [max_trailing_bytes_eq_kani_spec hSh hBase hPhase hAvail]
  unfold specMaxTrailingBytesKani
  cases hLtB : Nat.blt availableBytes sizeBase with
  | true =>
    dsimp only
    have hAvailLt : availableBytes < sizeBase := (nat_blt_iff _ _).mp hLtB
    intro t hFit
    unfold objectSizeNat at hFit
    have hBaseLe : sizeBase ≤ availableBytes :=
      Nat.le_trans (Nat.le_add_right _ _) hFit
    exact Nat.not_lt_of_ge hBaseLe hAvailLt
  | false =>
    dsimp only
    have hBaseLe : sizeBase ≤ availableBytes :=
      (nat_blt_false_iff _ _).mp hLtB
    let bytes := availableBytes - sizeBase
    let rounded := roundDownPow2 bytes sh
    cases hLtP : Nat.blt rounded sizePhase with
    | true =>
      dsimp only
      have hRdLt : rounded < sizePhase := (nat_blt_iff _ _).mp hLtP
      intro t hFit
      unfold objectSizeNat at hFit
      have hRuLe : roundUpPow2 (sizePhase + t) sh ≤ bytes := by
        have hAdd : sizeBase + roundUpPow2 (sizePhase + t) sh ≤
            sizeBase + bytes := by
          dsimp only [bytes]; rw [Nat.add_sub_of_le hBaseLe]; exact hFit
        exact Nat.le_of_add_le_add_left hAdd
      have hRuLeRd : roundUpPow2 (sizePhase + t) sh ≤ rounded :=
        (zmt_le_roundDownPow2_iff (zmt_roundUpPow2_mod _ sh)).mpr hRuLe
      have hPhaseLe : sizePhase ≤ rounded :=
        Nat.le_trans (Nat.le_trans (Nat.le_add_right sizePhase t)
          (zmt_roundUpPow2_ge _ sh)) hRuLeRd
      exact Nat.not_lt_of_ge hPhaseLe hRdLt
    | false =>
      dsimp only
      have hPhaseLeRd : sizePhase ≤ rounded :=
        (nat_blt_false_iff _ _).mp hLtP
      refine ⟨?_, ?_⟩
      · have hRdLe : rounded ≤ availableBytes :=
          Nat.le_trans (zmt_roundDownPow2_le bytes sh) (Nat.sub_le _ _)
        exact Nat.lt_of_le_of_lt (Nat.le_trans (Nat.sub_le _ _) hRdLe) hAvail
      · intro t
        unfold objectSizeNat
        constructor
        · intro hTle
          have hSumLe : sizePhase + t ≤ rounded := by
            have h1 := Nat.add_le_add_left hTle sizePhase
            rw [Nat.add_sub_of_le hPhaseLeRd] at h1
            exact h1
          have hRuLe : roundUpPow2 (sizePhase + t) sh ≤ rounded :=
            (zmt_roundUpPow2_le_iff (zmt_roundDownPow2_mod bytes sh)).mpr hSumLe
          have hRuLeB : roundUpPow2 (sizePhase + t) sh ≤ bytes :=
            Nat.le_trans hRuLe (zmt_roundDownPow2_le bytes sh)
          have hAdd := Nat.add_le_add_left hRuLeB sizeBase
          dsimp only [bytes] at hAdd
          rw [Nat.add_sub_of_le hBaseLe] at hAdd
          exact hAdd
        · intro hFit
          have hRuLeB : roundUpPow2 (sizePhase + t) sh ≤ bytes := by
            have hAdd : sizeBase + roundUpPow2 (sizePhase + t) sh ≤
                sizeBase + bytes := by
              dsimp only [bytes]; rw [Nat.add_sub_of_le hBaseLe]; exact hFit
            exact Nat.le_of_add_le_add_left hAdd
          have hRuLeRd : roundUpPow2 (sizePhase + t) sh ≤ rounded :=
            (zmt_le_roundDownPow2_iff (zmt_roundUpPow2_mod _ sh)).mpr hRuLeB
          have hSumLe : sizePhase + t ≤ rounded :=
            Nat.le_trans (zmt_roundUpPow2_ge _ sh) hRuLeRd
          have hSub := Nat.sub_le_sub_right hSumLe sizePhase
          rw [Nat.add_comm sizePhase t, Nat.add_sub_cancel] at hSub
          exact hSub

/-- **`prove_max_trailing_bytes_components`
(`zerocopy/src/layout.rs:4544-4559`):**
When `implMaxTrailingBytes` returns `Some maxBytes`:
`(1) sizeBase ≤ availableBytes`,
`(2) sizePhase + maxBytes = roundDownPow2 (availableBytes - sizeBase) sh`, and
`(3) sizeBase + (sizePhase + maxBytes) ≤ availableBytes`. -/
theorem max_trailing_bytes_components
    {w sh sizeBase sizePhase availableBytes maxBytes : Nat}
    (hSh : sh < w)
    (hBase : sizeBase < pow2W w)
    (hPhase : sizePhase < pow2W sh)
    (hAvail : availableBytes < pow2W w)
    (hRes : implMaxTrailingBytes w sh sizeBase sizePhase availableBytes =
      some maxBytes) :
    sizeBase ≤ availableBytes ∧
    sizePhase + maxBytes = roundDownPow2 (availableBytes - sizeBase) sh ∧
    sizeBase + (sizePhase + maxBytes) ≤ availableBytes := by
  rw [max_trailing_bytes_eq_kani_spec hSh hBase hPhase hAvail] at hRes
  unfold specMaxTrailingBytesKani at hRes
  cases hLtB : Nat.blt availableBytes sizeBase with
  | true => rw [hLtB] at hRes; cases hRes
  | false =>
    rw [hLtB] at hRes
    dsimp only at hRes
    have hBaseLe : sizeBase ≤ availableBytes :=
      (nat_blt_false_iff _ _).mp hLtB
    cases hLtP : Nat.blt (roundDownPow2 (availableBytes - sizeBase) sh)
        sizePhase with
    | true => rw [hLtP] at hRes; cases hRes
    | false =>
      rw [hLtP] at hRes
      injection hRes with hEq
      have hPhaseLe :
          sizePhase ≤ roundDownPow2 (availableBytes - sizeBase) sh :=
        (nat_blt_false_iff _ _).mp hLtP
      have hSum : sizePhase + maxBytes =
          roundDownPow2 (availableBytes - sizeBase) sh := by
        rw [← hEq, Nat.add_sub_of_le hPhaseLe]
      have hLeAvail : sizeBase + (sizePhase + maxBytes) ≤ availableBytes := by
        rw [hSum]
        have hAdd := Nat.add_le_add_left
          (zmt_roundDownPow2_le (availableBytes - sizeBase) sh) sizeBase
        rw [Nat.add_sub_of_le hBaseLe] at hAdd
        exact hAdd
      exact ⟨hBaseLe, hSum, hLeAvail⟩

/-- Concrete non-vacuity witnesses for `implMaxTrailingBytes` across all four
regimes (zero phase, nonzero phase, underflow, and `checked_add` overflow). -/
theorem max_trailing_bytes_concrete_canaries :
    implMaxTrailingBytes 64 3 16 0 35 = some 16 ∧
    implMaxTrailingBytes 64 3 16 5 35 = some 11 ∧
    implMaxTrailingBytes 64 3 16 5 20 = none ∧
    implMaxTrailingBytes 8 3 250 5 255 = none := by
  decide

/-! ## 2. Zero-`CtxFact` Complementary-Mask OR-to-ADD (`ruleId := 37`) -/

private theorem zmt_disjoint_mask_land_zero {w sh a b : Nat} (hSh : sh < w) :
    Nat.land (Nat.land a (maskW w - (pow2W sh - 1)))
      (Nat.land b (pow2W sh - 1)) = 0 := by
  have hMod :
      Nat.mod (Nat.land a (maskW w - (pow2W sh - 1))) (pow2W sh) = 0 := by
    have hWord : Nat.land a (maskW w - (pow2W sh - 1)) =
        Nat.land (wordW w a) (maskW w - (pow2W sh - 1)) := by
      apply eq_of_testBit_eq
      intro i
      rw [testBit_land, testBit_land]
      cases Nat.lt_or_ge i w with
      | inl hLt =>
        have hW : Nat.testBit (wordW w a) i = Nat.testBit a i := by
          dsimp only [wordW]
          change Nat.testBit (Nat.mod a (Nat.pow 2 w)) i = Nat.testBit a i
          rw [testBit_mod_two_pow, decide_eq_true hLt, Bool.true_and]
        rw [hW]
      | inr hGe =>
        have hMaskLt : maskW w - (pow2W sh - 1) < Nat.pow 2 i :=
          Nat.lt_of_le_of_lt (Nat.sub_le _ _)
            (Nat.lt_of_lt_of_le (Nat.sub_lt (pow2W_pos w) (by decide))
              (nat_two_pow_le_of_le hGe))
        rw [testBit_eq_false_of_lt hMaskLt, Bool.and_false, Bool.and_false]
    rw [hWord]
    exact (round_down_kani_contract_exact hSh (wordW_lt w a)).2.1
  have hLoLt : Nat.land b (pow2W sh - 1) < pow2W sh :=
    Nat.lt_of_le_of_lt (Anneal.NatBitwise.land_le_right b _)
      (Nat.sub_lt (pow2W_pos sh) (by decide))
  have hA := (zmt_mod_eq_zero_iff_exists (m := pow2W sh)).mp hMod
  apply eq_of_testBit_eq
  intro i
  rw [testBit_land, zero_testBit]
  cases Nat.lt_or_ge i sh with
  | inl hLt =>
    rw [hA, zmt_mul_pow2_testBit_lt hLt, Bool.false_and]
  | inr hGe =>
    have hbPow : Nat.land b (pow2W sh - 1) < Nat.pow 2 i :=
      Nat.lt_of_lt_of_le hLoLt (nat_two_pow_le_of_le hGe)
    rw [testBit_eq_false_of_lt hbPow, Bool.and_false]

private theorem zmt_disjoint_mask_lor_eq_add {w sh a b : Nat} (hSh : sh < w) :
    wordW w (Nat.lor (Nat.land a (maskW w - (pow2W sh - 1)))
      (Nat.land b (pow2W sh - 1))) =
    wordW w (Nat.land a (maskW w - (pow2W sh - 1)) +
      Nat.land b (pow2W sh - 1)) := by
  have hDisj := zmt_disjoint_mask_land_zero (a := a) (b := b) hSh
  have h := Anneal.NatBitwise.lor_add_land
    (Nat.land a (maskW w - (pow2W sh - 1))) (Nat.land b (pow2W sh - 1))
  rw [hDisj, Nat.add_zero] at h
  exact congrArg (wordW w) h

private theorem zmt_resolveFreezeOp_eq_of_nonFreeze (envFrz : Nat → Nat)
    (op : CoreOp) (hNf : OpTag.beq op.tag (.ctrl .freeze) = false) :
    resolveFreezeOp envFrz op = op := by
  cases op with
  | mk tag width srcW imm0 imm1 =>
    cases tag with
    | arith _ => rfl
    | bit _ => rfl
    | cmp _ => rfl
    | cast _ => rfl
    | ctrl c =>
      cases c with
      | var => rfl
      | lit => rfl
      | select => rfl
      | guardTrap => rfl
      | trapAlways => rfl
      | ext => rfl
      | freeze => nomatch hNf

private theorem zmt_checkCoreLit_resolve (envFrz : Nat → Nat)
    (arena : IdxTrie CoreNode) (nid w v : Nat)
    (h : checkCoreLit arena nid w v = true) :
    checkCoreLit (resolveFreezeArena envFrz arena) nid w v = true := by
  dsimp only [checkCoreLit, getCoreLitVal, resolveFreezeArena] at h
  dsimp only [checkCoreLit, getCoreLitVal, resolveFreezeArena]
  rw [idxTrieGet_map17]
  cases hG : idxTrieGet arena nid with
  | none => rw [hG] at h; nomatch h
  | some d =>
    rw [hG] at h
    dsimp only [resolveFreezeNode] at h
    dsimp only [resolveFreezeNode]
    cases hA : d.args with
    | cons _ _ => rw [hA] at h; nomatch h
    | nil =>
      rw [hA] at h
      dsimp only at h
      dsimp only
      cases hTw : (OpTag.beq d.op.tag (.ctrl .lit) && Nat.beq d.op.width w) with
      | false => rw [hTw] at h; nomatch h
      | true =>
        rw [hTw] at h
        have hTagEq : d.op.tag = .ctrl .lit :=
          opTag_eq_of_beq (bool_and_left hTw)
        have hNf : OpTag.beq d.op.tag (.ctrl .freeze) = false := by
          rw [hTagEq]; rfl
        rw [zmt_resolveFreezeOp_eq_of_nonFreeze envFrz d.op hNf, hTw]
        exact h

private theorem zmt_getCoreBinOp_resolve (envFrz : Nat → Nat)
    (arena : IdxTrie CoreNode) (nid : Nat) :
    getCoreBinOp (resolveFreezeArena envFrz arena) nid =
      match getCoreBinOp arena nid with
      | none => none
      | some (op, a0, a1) => some (resolveFreezeOp envFrz op, a0, a1) := by
  dsimp only [getCoreBinOp, resolveFreezeArena]
  rw [idxTrieGet_map17]
  cases idxTrieGet arena nid with
  | none => rfl
  | some d =>
    dsimp only [resolveFreezeNode]
    cases d.args with
    | nil => rfl
    | cons x0 r1 =>
      cases r1 with
      | nil => rfl
      | cons x1 r2 =>
        cases r2 with
        | cons _ _ => rfl
        | nil =>
          dsimp only
          cases (Nat.blt x0 nid && Nat.blt x1 nid) with
          | false => rfl
          | true => rfl

private theorem zmt_getCoreUnOp_resolve (envFrz : Nat → Nat)
    (arena : IdxTrie CoreNode) (nid : Nat) :
    getCoreUnOp (resolveFreezeArena envFrz arena) nid =
      match getCoreUnOp arena nid with
      | none => none
      | some (op, a0) => some (resolveFreezeOp envFrz op, a0) := by
  dsimp only [getCoreUnOp, resolveFreezeArena]
  rw [idxTrieGet_map17]
  cases idxTrieGet arena nid with
  | none => rfl
  | some d =>
    dsimp only [resolveFreezeNode]
    cases d.args with
    | nil => rfl
    | cons x0 r1 =>
      cases r1 with
      | cons _ _ => rfl
      | nil =>
        dsimp only
        cases Nat.blt x0 nid with
        | false => rfl
        | true => rfl

private theorem zmt_checkCoreBin1_resolve_nonFreeze (envFrz : Nat → Nat)
    (arena : IdxTrie CoreNode) (nid : Nat) (op : CoreOp) (a0 a1 : Nat)
    (hNf : OpTag.beq op.tag (.ctrl .freeze) = false)
    (h : checkCoreBin1 arena nid op a0 a1 = true) :
    checkCoreBin1 (resolveFreezeArena envFrz arena) nid op a0 a1 = true := by
  dsimp only [checkCoreBin1] at h
  dsimp only [checkCoreBin1]
  rw [zmt_getCoreBinOp_resolve]
  cases hB : getCoreBinOp arena nid with
  | none => rw [hB] at h; nomatch h
  | some b =>
    cases b with
    | mk op2 p =>
      cases p with
      | mk x0 x1 =>
        rw [hB] at h
        dsimp only at h
        dsimp only
        have hX1 := nat_eq_of_beq (bool_and_right h)
        have c1 := bool_and_left h
        have hX0 := nat_eq_of_beq (bool_and_right c1)
        have hOp := coreOp_eq_of_beq (bool_and_left c1)
        rw [hOp, hX0, hX1, zmt_resolveFreezeOp_eq_of_nonFreeze envFrz op hNf,
            coreOp_beq_refl, nat_beq_refl, nat_beq_refl]
        rfl

/-- Check whether `nid` is `BitAnd _ (BitNot (Lit (2^sh - 1)))` at width `w`. -/
@[expose] def checkHiMaskedNode (arena : IdxTrie CoreNode)
    (nid w sh : Nat) : Bool :=
  match getCoreBinOp arena nid with
  | some (op, _x, invNode) =>
    CoreOp.beq op (CoreOp.land w) &&
    match getCoreUnOp arena invNode with
    | some (opU, litNode) =>
      CoreOp.beq opU (CoreOp.bitNot w) &&
        checkCoreLit arena litNode w (pow2W sh - 1)
    | none => false
  | none => false

/-- Check whether `nid` is `BitAnd _ (Lit (2^sh - 1))` at width `w`. -/
@[expose] def checkLoMaskedNode (arena : IdxTrie CoreNode)
    (nid w sh : Nat) : Bool :=
  match getCoreBinOp arena nid with
  | some (op, _y, litNode) =>
    CoreOp.beq op (CoreOp.land w) &&
      checkCoreLit arena litNode w (pow2W sh - 1)
  | none => false

private theorem zmt_checkHiMaskedNode_resolve (envFrz : Nat → Nat)
    (arena : IdxTrie CoreNode) (nid w sh : Nat)
    (h : checkHiMaskedNode arena nid w sh = true) :
    checkHiMaskedNode (resolveFreezeArena envFrz arena) nid w sh = true := by
  dsimp only [checkHiMaskedNode] at h
  dsimp only [checkHiMaskedNode]
  rw [zmt_getCoreBinOp_resolve]
  cases hB : getCoreBinOp arena nid with
  | none => rw [hB] at h; nomatch h
  | some b =>
    cases b with
    | mk op p =>
      cases p with
      | mk x invNode =>
        rw [hB] at h
        dsimp only at h
        dsimp only
        have hOp := coreOp_eq_of_beq (bool_and_left h)
        have hRest := bool_and_right h
        rw [hOp, zmt_resolveFreezeOp_eq_of_nonFreeze envFrz (CoreOp.land w) rfl,
            coreOp_beq_refl, Bool.true_and, zmt_getCoreUnOp_resolve]
        cases hU : getCoreUnOp arena invNode with
        | none => rw [hU] at hRest; nomatch hRest
        | some u =>
          cases u with
          | mk opU litNode =>
            rw [hU] at hRest
            dsimp only at hRest
            dsimp only
            have hOpU := coreOp_eq_of_beq (bool_and_left hRest)
            have hLit := bool_and_right hRest
            rw [hOpU,
                zmt_resolveFreezeOp_eq_of_nonFreeze envFrz
                  (CoreOp.bitNot w) rfl,
                coreOp_beq_refl,
                zmt_checkCoreLit_resolve envFrz arena litNode w (pow2W sh - 1)
                  hLit]
            rfl

private theorem zmt_checkLoMaskedNode_resolve (envFrz : Nat → Nat)
    (arena : IdxTrie CoreNode) (nid w sh : Nat)
    (h : checkLoMaskedNode arena nid w sh = true) :
    checkLoMaskedNode (resolveFreezeArena envFrz arena) nid w sh = true := by
  dsimp only [checkLoMaskedNode] at h
  dsimp only [checkLoMaskedNode]
  rw [zmt_getCoreBinOp_resolve]
  cases hB : getCoreBinOp arena nid with
  | none => rw [hB] at h; nomatch h
  | some b =>
    cases b with
    | mk op p =>
      cases p with
      | mk y litNode =>
        rw [hB] at h
        dsimp only at h
        dsimp only
        have hOp := coreOp_eq_of_beq (bool_and_left h)
        have hLit := bool_and_right h
        rw [hOp, zmt_resolveFreezeOp_eq_of_nonFreeze envFrz (CoreOp.land w) rfl,
            coreOp_beq_refl,
            zmt_checkCoreLit_resolve envFrz arena litNode w (pow2W sh - 1) hLit]
        rfl

private theorem zmt_eval_hiMasked (env : Nat → Nat)
    (arena : IdxTrie CoreNode) (nid w sh : Nat) (hSh : sh < w)
    (h : checkHiMaskedNode arena nid w sh = true) :
    match evalCoreNode env arena nid with
    | .ok v => ∃ x, v = Nat.land (wordW w x) (maskW w - (pow2W sh - 1))
    | .poison => True
    | .trap _ => True
    | .immediateUB => True := by
  dsimp only [checkHiMaskedNode] at h
  cases hB : getCoreBinOp arena nid with
  | none => rw [hB] at h; nomatch h
  | some b =>
    cases b with
    | mk op p =>
      cases p with
      | mk x invNode =>
        rw [hB] at h
        dsimp only at h
        have hOp := coreOp_eq_of_beq (bool_and_left h)
        have hRest := bool_and_right h
        cases hU : getCoreUnOp arena invNode with
        | none => rw [hU] at hRest; nomatch hRest
        | some u =>
          cases u with
          | mk opU litNode =>
            rw [hU] at hRest
            dsimp only at hRest
            have hOpU := coreOp_eq_of_beq (bool_and_left hRest)
            have hLit := checkCoreLit_eval env arena (bool_and_right hRest)
            have hMaskLt : pow2W sh - 1 < pow2W w :=
              Nat.lt_of_lt_of_le (Nat.sub_lt (pow2W_pos sh) (by decide))
                (nat_two_pow_le_of_le (Nat.le_of_lt hSh))
            have hInvLt : maskW w - (pow2W sh - 1) < pow2W w :=
              Nat.lt_of_le_of_lt (Nat.sub_le _ _)
                (Nat.sub_lt (pow2W_pos w) (by decide))
            have hInvEv : evalCoreNode env arena invNode =
                .ok (maskW w - (pow2W sh - 1)) := by
              rw [getCoreUnOp_eval env arena hU, hOpU, hLit]
              dsimp only [evalCoreOp, CoreOp.bitNot, evalBitOpW, withArg1,
                evalUnaryW]
              rw [wordW_idem, wordW_of_lt hMaskLt]
            rw [getCoreBinOp_eval env arena hB, hOp, hInvEv]
            cases evalCoreNode env arena x with
            | trap _ => exact True.intro
            | immediateUB => exact True.intro
            | poison => exact True.intro
            | ok xv =>
              dsimp only [evalCoreOp, CoreOp.land, evalBitOpW, withArg2,
                evalBinaryW, ValOutcome.seq2, ValOutcome.bind]
              rw [wordW_of_lt hInvLt]
              exact ⟨xv, rfl⟩

private theorem zmt_eval_loMasked (env : Nat → Nat)
    (arena : IdxTrie CoreNode) (nid w sh : Nat) (hSh : sh < w)
    (h : checkLoMaskedNode arena nid w sh = true) :
    match evalCoreNode env arena nid with
    | .ok v => ∃ y, v = Nat.land (wordW w y) (pow2W sh - 1)
    | .poison => True
    | .trap _ => True
    | .immediateUB => True := by
  dsimp only [checkLoMaskedNode] at h
  cases hB : getCoreBinOp arena nid with
  | none => rw [hB] at h; nomatch h
  | some b =>
    cases b with
    | mk op p =>
      cases p with
      | mk y litNode =>
        rw [hB] at h
        dsimp only at h
        have hOp := coreOp_eq_of_beq (bool_and_left h)
        have hLit := checkCoreLit_eval env arena (bool_and_right h)
        have hMaskLt : pow2W sh - 1 < pow2W w :=
          Nat.lt_of_lt_of_le (Nat.sub_lt (pow2W_pos sh) (by decide))
            (nat_two_pow_le_of_le (Nat.le_of_lt hSh))
        rw [getCoreBinOp_eval env arena hB, hOp, hLit]
        cases evalCoreNode env arena y with
        | trap _ => exact True.intro
        | immediateUB => exact True.intro
        | poison => exact True.intro
        | ok yv =>
          dsimp only [evalCoreOp, CoreOp.land, evalBitOpW, withArg2,
            evalBinaryW, ValOutcome.seq2, ValOutcome.bind]
          rw [wordW_idem, wordW_of_lt hMaskLt]
          exact ⟨yv, rfl⟩

/-- **Zero-`CtxFact` Complementary-Mask OR-to-ADD (`ruleId := 37`,
`.eqExact`):**
For any shift `sh < w`, proves
`((x &_w !(2^sh - 1)) |_w (y &_w (2^sh - 1))) =_w
 ((x &_w !(2^sh - 1)) +_w (y &_w (2^sh - 1)))`
preserving all four `ValOutcome`s (`.ok`, `.poison`, `.trap`, `.immediateUB`)
with no external `CtxFact` assumption.
Witness: `w = width`, `imm0 = sh`, `n0 = hiNode`, `n1 = loNode`. -/
@[expose] def specAlignedOrLowMaskEqAdd : OpenRuleSpec CoreRuleWitness where
  ruleId := 37
  polarity := .eqExact
  check := fun arena _ _ lhs rhs cw =>
    Nat.blt cw.imm0 cw.w &&
    checkHiMaskedNode arena cw.n0 cw.w cw.imm0 &&
    checkLoMaskedNode arena cw.n1 cw.w cw.imm0 &&
    checkCoreBin1 arena lhs (CoreOp.lor cw.w) cw.n0 cw.n1 &&
    checkCoreBin1 arena rhs (CoreOp.addWrap cw.w) cw.n0 cw.n1

/-- Soundness of `specAlignedOrLowMaskEqAdd` across all four `ValOutcome`s. -/
theorem specAlignedOrLowMaskEqAdd_sound :
    OpenRuleSound CoreRuleWitness specAlignedOrLowMaskEqAdd := by
  intro env arena _ _ lhs rhs cw _ _ hChk
  dsimp only [specAlignedOrLowMaskEqAdd] at hChk
  have hRhs := checkCoreBin1_eval env arena (bool_and_right hChk)
  have c3 := bool_and_left hChk
  have hLhs := checkCoreBin1_eval env arena (bool_and_right c3)
  have c2 := bool_and_left c3
  have hLoChk := bool_and_right c2
  have c1 := bool_and_left c2
  have hHiChk := bool_and_right c1
  have hShLt := (nat_blt_iff cw.imm0 cw.w).1 (bool_and_left c1)
  have hHiEv := zmt_eval_hiMasked env arena cw.n0 cw.w cw.imm0 hShLt hHiChk
  have hLoEv := zmt_eval_loMasked env arena cw.n1 cw.w cw.imm0 hShLt hLoChk
  dsimp only [specAlignedOrLowMaskEqAdd, ValOutcome.evalRel]
  rw [hLhs, hRhs]
  cases hHi : evalCoreNode env arena cw.n0 with
  | trap _ => rfl
  | immediateUB => rfl
  | poison => rfl
  | ok hv =>
    rw [hHi] at hHiEv
    cases hHiEv with
    | intro xv hHvEq =>
      cases hLo : evalCoreNode env arena cw.n1 with
      | trap _ => rfl
      | immediateUB => rfl
      | poison => rfl
      | ok lv =>
        rw [hLo] at hLoEv
        cases hLoEv with
        | intro yv hLvEq =>
          dsimp only [evalCoreOp, CoreOp.lor, CoreOp.addWrap, evalBitOpW,
            withArg2, evalBinaryW, ValOutcome.seq2, ValOutcome.bind,
            evalArithAtomW]
          have hHiMaskLt : maskW cw.w - (pow2W cw.imm0 - 1) < pow2W cw.w :=
            Nat.lt_of_le_of_lt (Nat.sub_le _ _)
              (Nat.sub_lt (pow2W_pos cw.w) (by decide))
          have hLoMaskLt : pow2W cw.imm0 - 1 < pow2W cw.w :=
            Nat.lt_of_lt_of_le (Nat.sub_lt (pow2W_pos cw.imm0) (by decide))
              (nat_two_pow_le_of_le (Nat.le_of_lt hShLt))
          have hHvLt : hv < pow2W cw.w := by
            rw [hHvEq]
            exact Nat.lt_of_le_of_lt (Anneal.NatBitwise.land_le_right _ _)
              hHiMaskLt
          have hLvLt : lv < pow2W cw.w := by
            rw [hLvEq]
            exact Nat.lt_of_le_of_lt (Anneal.NatBitwise.land_le_right _ _)
              hLoMaskLt
          rw [wordW_of_lt hHvLt, wordW_of_lt hLvLt]
          have hLorLt : Nat.lor hv lv < pow2W cw.w := by
            have hPow : pow2W cw.w = Nat.pow 2 cw.w := rfl
            rw [hPow] at hHvLt hLvLt
            rw [hPow]
            exact Anneal.NatBitwise.lor_lt_two_pow hHvLt hLvLt
          rw [← wordW_of_lt hLorLt, hHvEq, hLvEq]
          exact congrArg ValOutcome.ok (zmt_disjoint_mask_lor_eq_add hShLt)

/-- Oracle-preservation of `specAlignedOrLowMaskEqAdd`. -/
theorem specAlignedOrLowMaskEqAdd_oraclePreserving :
    OraclePreservingSpec specAlignedOrLowMaskEqAdd := by
  intro envFrz arena _ _ lhs rhs cw h
  dsimp only [specAlignedOrLowMaskEqAdd] at h
  dsimp only [specAlignedOrLowMaskEqAdd]
  have hRhs := bool_and_right h
  have c3 := bool_and_left h
  have hLhs := bool_and_right c3
  have c2 := bool_and_left c3
  have hLo := bool_and_right c2
  have c1 := bool_and_left c2
  have hHi := bool_and_right c1
  have hSh := bool_and_left c1
  rw [hSh,
      zmt_checkHiMaskedNode_resolve envFrz arena cw.n0 cw.w cw.imm0 hHi,
      zmt_checkLoMaskedNode_resolve envFrz arena cw.n1 cw.w cw.imm0 hLo,
      zmt_checkCoreBin1_resolve_nonFreeze envFrz arena lhs (CoreOp.lor cw.w)
        cw.n0 cw.n1 rfl hLhs,
      zmt_checkCoreBin1_resolve_nonFreeze envFrz arena rhs (CoreOp.addWrap cw.w)
        cw.n0 cw.n1 rfl hRhs]
  rfl

/-- Extended 26-rule pack prepending `specAlignedOrLowMaskEqAdd`
(`ruleId := 37`) to `coreFreezeRuleSpecs` (`ruleId`s `0..24`). -/
@[expose] def maxTrailingRuleSpecs : List (OpenRuleSpec CoreRuleWitness) :=
  specAlignedOrLowMaskEqAdd :: coreFreezeRuleSpecs

theorem maxTrailingRuleSpecs_sound :
    OpenSpecsSound maxTrailingRuleSpecs :=
  ⟨specAlignedOrLowMaskEqAdd_sound, coreFreezeRulePack.sound⟩

theorem maxTrailingRuleSpecs_oraclePreserving :
    AllOraclePreserving maxTrailingRuleSpecs :=
  ⟨specAlignedOrLowMaskEqAdd_oraclePreserving,
   coreFreezeRuleSpecs_oraclePreserving⟩

/-- End-to-end MIR capture `.eqExact` gate for `maxTrailingRuleSpecs`. -/
theorem ext_mir_capture_eq_gate {W : Type}
    (specs : List (OpenRuleSpec W))
    (hSpecs : OpenSpecsSound specs)
    (hPres : AllOraclePreserving specs)
    (w : IntWidth) (body : Body)
    (lowered : LoweredMirCore) (optNodes : List CoreNode)
    (Pre : (Nat → Nat) → (Nat → Nat) → Prop)
    (cfs : List (CertifiedPureLiftFact
      (extendArenaWithOpt lowered optNodes) Pre))
    (steps : BinSeq (Nat × OpenStep W)) (optRetNode : Nat)
    (hLower : lowerMirBodyToCore w body = some lowered)
    (hBound : lowered.nextId + optNodes.length ≤ 65535)
    (hGoal : verifyOpenDagGoal specs
               (extendArenaWithOpt lowered optNodes)
               (buildCoreCtxTrie (certifiedFactList cfs))
               steps lowered.retNode optRetNode .eqExact = true)
    (env envFrz : Nat → Nat) (hPre : Pre env envFrz)
    (hAllOk : AllNodesOkBelow env envFrz (extendArenaWithOpt lowered optNodes)
                lowered.nextId) :
    ∃ v,
      evalCoreNodeWithOracle env envFrz
        (extendArenaWithOpt lowered optNodes) optRetNode = .ok v ∧
      Anneal.MirWp.Returns body (mirScalarArgs w body.argumentCount env)
        (mirScalarOfNat w v) := by
  have hExt := extendArenaWithOpt_extends lowered optNodes hBound
  let ⟨v, hSrc, hRet⟩ := lowerMirBodyToCore_returns w body lowered
    (extendArenaWithOpt lowered optNodes) hLower hExt env envFrz hAllOk
  have hEq := verifyOpenDagGoal_oracle_sound specs hSpecs hPres env envFrz
    (extendArenaWithOpt lowered optNodes)
    (buildCoreCtxTrie (certifiedFactList cfs))
    steps lowered.retNode optRetNode .eqExact
    (buildCoreCtxTrie_certified_holds cfs env envFrz hPre) hGoal
  exact ⟨v, hEq.symm.trans hSrc, hRet⟩

/-! ## 3. Standalone Synthetic `Trusted.MirAst.Body` Canary (`align = 8`) -/

/-- Standalone synthetic straight-line MIR body computing
`((x & !7) | (y & 7))` at 64-bit `usize` width
(`anneal::synthetic::complementary_mask_or_align8`) to exercise
`specAlignedOrLowMaskEqAdd` (`ruleId := 37`) end-to-end; does not model the
runtime-alignment or subtractive `initial_padding` shape of
`TrailingSliceLayout::max_trailing_bytes`.
- `_1 = x`, `_2 = y`. -/
@[expose] def complementaryMaskOrBody : Body :=
  let u := MirTy.int .isize false
  { argumentCount := 2
  , locals := [u, u, u, u, u, u]
  , identity := "anneal::synthetic::complementary_mask_or_align8"
  , basicBlocks :=
      [ { statements :=
            [ .assign ⟨3, []⟩ (.unaryOp .not (zmtUsizeConst 7))
            , .assign ⟨4, []⟩
                (.binaryOp .bitAnd (.copy ⟨1, []⟩) (.move ⟨3, []⟩))
            , .assign ⟨5, []⟩
                (.binaryOp .bitAnd (.copy ⟨2, []⟩) (zmtUsizeConst 7))
            , .assign ⟨0, []⟩
                (.binaryOp .bitOr (.move ⟨4, []⟩) (.move ⟨5, []⟩)) ]
        , terminator := .return_
        , cleanup := false } ] }

/-- Lowered `LoweredMirCore` of `complementaryMaskOrBody` (`retNode = 7`,
`nextId = 8`). -/
@[expose] def maxTrailingLowered : LoweredMirCore :=
  match lowerMirBodyToCore .isize complementaryMaskOrBody with
  | some l => l
  | none => { width := 64, arena := .leaf, nextId := 0, retNode := 0 }

theorem maxTrailingLowered_eq :
    lowerMirBodyToCore .isize complementaryMaskOrBody =
      some maxTrailingLowered :=
  rfl

/-- Appends the rewritten target node `addWrap 64 [4, 6]` (`nid = 8`). -/
@[expose] def maxTrailingOptNodes : List CoreNode :=
  [{ op := CoreOp.addWrap 64, args := [4, 6] }]

@[expose] def maxTrailingFullArena : IdxTrie CoreNode :=
  extendArenaWithOpt maxTrailingLowered maxTrailingOptNodes

/-- Single-step certificate applying `specAlignedOrLowMaskEqAdd`
(`ruleId := 37`)
with `w = 64, imm0 = 3, n0 = 4, n1 = 6`. -/
@[expose] def maxTrailingSteps : BinSeq (Nat × OpenStep CoreRuleWitness) :=
  .single (0, .applyRule 37 7 8
    { w := 64, imm0 := 3, n0 := 4, n1 := 6 })

/-- Certificate check passes with `.eqExact`, and `ruleId := 37` does not
collide with `coreFreezeRuleSpecs`. -/
theorem maxTrailing_eq_check :
    coreFreezeRuleSpecs.any (fun s => Nat.beq s.ruleId 37) = false ∧
    verifyOpenDagGoal maxTrailingRuleSpecs maxTrailingFullArena
      (buildCoreCtxTrie (certifiedFactList
        ([] : List (CertifiedPureLiftFact maxTrailingFullArena
          (fun _ _ => True)))))
      maxTrailingSteps maxTrailingLowered.retNode 8 .eqExact = true := by
  decide

private theorem zmt_allNodesOk (env envFrz : Nat → Nat) :
    AllNodesOkBelow env envFrz maxTrailingFullArena
      maxTrailingLowered.nextId
  | 0, _ => ⟨_, rfl⟩
  | 1, _ => ⟨_, rfl⟩
  | 2, _ => ⟨_, rfl⟩
  | 3, _ => ⟨_, rfl⟩
  | 4, _ => ⟨_, rfl⟩
  | 5, _ => ⟨_, rfl⟩
  | 6, _ => ⟨_, rfl⟩
  | 7, _ =>
    let ⟨_, hv4⟩ :
        ∃ v, evalCoreNodeWithOracle env envFrz maxTrailingFullArena 4 = .ok v :=
      ⟨_, rfl⟩
    let ⟨_, hv6⟩ :
        ∃ v, evalCoreNodeWithOracle env envFrz maxTrailingFullArena 6 = .ok v :=
      ⟨_, rfl⟩
    by
      rw [evalCoreNodeWithOracle_arity2 env envFrz maxTrailingFullArena 7 4 6
        (CoreOp.lor 64) rfl (by decide) (by decide), hv4, hv6]
      exact ⟨_, rfl⟩
  | n + 8, h => False.elim (Nat.not_lt_of_ge (Nat.le_add_left 8 n) h)

/-- **Standalone Synthetic MIR Equivalence (`complementaryMaskOrBody`):**
For every input environment `env` and freeze oracle `envFrz`, lowering
`complementaryMaskOrBody` via `lowerMirBodyToCore .isize` yields an arena
whose return value `((x & !7) | (y & 7))` is `.eqExact` to
`((x & !7) + (y & 7))` under `Anneal.MirWp.Returns`. -/
theorem zc_mir_complementary_mask_or_eq_add (env envFrz : Nat → Nat) :
    ∃ v,
      evalCoreNodeWithOracle env envFrz maxTrailingFullArena 8 = .ok v ∧
      Anneal.MirWp.Returns complementaryMaskOrBody
        (mirScalarArgs .isize complementaryMaskOrBody.argumentCount env)
        (mirScalarOfNat .isize v) :=
  ext_mir_capture_eq_gate maxTrailingRuleSpecs
    maxTrailingRuleSpecs_sound maxTrailingRuleSpecs_oraclePreserving
    .isize complementaryMaskOrBody maxTrailingLowered maxTrailingOptNodes
    (fun _ _ => True) [] maxTrailingSteps 8 maxTrailingLowered_eq (by decide)
    maxTrailing_eq_check.2 env envFrz True.intro (zmt_allNodesOk env envFrz)

/-! ## 4. Fail-Closed Negative Controls -/

/-- Negative control 1: overlapping masks (`(extra & !7) | (pad & 15)`) fail
`OR == ADD` on `extra = 8, pad = 8` (`8 | 8 = 8 ≠ 16 = 8 + 8`). -/
theorem zc_overlapping_mask_or_ne_add :
    wordW 64 (Nat.lor (Nat.land 8 (maskW 64 - 7)) (Nat.land 8 15)) ≠
      wordW 64 (Nat.land 8 (maskW 64 - 7) + Nat.land 8 15) := by
  decide

/-- Negative control 2: `specAlignedOrLowMaskEqAdd.check` rejects out-of-range
shift (`sh = 64` at `w = 64`), mismatched masks (`!7` paired with `& 15`), and
wrong RHS operator (`subWrap` instead of `addWrap`). -/
theorem specAlignedOrLowMaskEqAdd_fail_closed_neg :
    specAlignedOrLowMaskEqAdd.check maxTrailingFullArena .leaf .leaf 7 8
      { w := 64, imm0 := 64, n0 := 4, n1 := 6 } = false ∧
    specAlignedOrLowMaskEqAdd.check
      (idxTrieSet maxTrailingFullArena 5 { op := CoreOp.lit 64 15, args := [] })
      .leaf .leaf 7 8
      { w := 64, imm0 := 3, n0 := 4, n1 := 6 } = false ∧
    specAlignedOrLowMaskEqAdd.check
      (idxTrieSet maxTrailingFullArena 8
        { op := CoreOp.subWrap 64, args := [4, 6] })
      .leaf .leaf 7 8
      { w := 64, imm0 := 3, n0 := 4, n1 := 6 } = false := by
  decide

end Anneal.Backend.Core.ZerocopyMaxTrailingBytes

end
