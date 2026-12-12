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
# `DstLayout::requires_dynamic_padding` & Slice-DST Size Invariants
# (`Anneal.Backend.Core.ZerocopyDynamicPadding`)

Zero-TCB (`0` `trusted/` edits) Pass-1 verification proving unbounded
`[hand-transcribed model]` `Nat` invariants matching `google/zerocopy`
(`491825bcdbd10e1357c10658819c148da26a9cdd`) dynamic-padding and
trailing-slice Kani contracts/harnesses (`zerocopy/src/layout.rs:427-491`,
`1525-1558`, `4625-4659`, `4776-4812`):

1. **Unbounded `[hand-transcribed model]` Contract Proofs (Section 1):**
   Hand-transcribes the `kani::ensures` contract of
   `DstLayout::requires_dynamic_padding` (`layout.rs:1525-1531`) and the
   unbounded `Nat` slice-DST size formula rather than captured Rust MIR;
   matching the production body (`layout.rs:1546-1555`, which calls
   `size_for_elems(0)`) relies on the separate `kani_slow` proof that
   `size_for_elems` satisfies its contract. Across all widths `sh < w`
   (`align = 2 ^ sh`), `outerSh ≤ sh`, and all `Nat` element counts:
   - `requires_dynamic_padding_false_no_padding`
     (`prove_requires_dynamic_padding`, `layout.rs:4776-4812`): when
     `requiresDynamicPaddingModel` returns `false`, every element count `elems`
     satisfies `sliceDstSizeNat sizeBase sh sizePhase (elems * elemSize) =
     offset + elems * elemSize` (zero dynamic trailing padding).
   - `slice_formula_contains_trailing_slice`
     (`prove_slice_formula_contains_trailing_slice`, `layout.rs:4625-4642`):
     when `offset ≤ sizeBase + sizePhase`, every trailing byte length satisfies
     `offset + trailingSize ≤ sliceDstSizeNat sizeBase sh sizePhase
     trailingSize` (proving `offset.checked_add(trailingSize)` cannot overflow
     whenever the complete size fits in `usize`).
   - `finalized_slice_formula_is_aligned`
     (`prove_finalized_slice_formula_is_aligned`, `layout.rs:4645-4659`):
     when `outerSh ≤ sh` and `sizeBase` is a multiple of `2 ^ outerSh`, every
     computed object size is aligned to `2 ^ outerSh` (`objSize &&& (2 ^
     outerSh - 1) = 0`).
   - `size_for_elems_mono`: `e1 ≤ e2 → sliceDstSizeNat ... (e1 * elemSize) ≤
     sliceDstSizeNat ... (e2 * elemSize)`.
2. **Standalone Constant-Shift Alignment-Preserving Stride Rule
   (`specAlignedPlusShiftedMulMaskZero`, `ruleId := 38`, `.refines`,
   Section 2):**
   Extends `coreFreezeRuleSpecs` in userland: for safe `x, y, z` and `sh < w`,
   `(((x &_w !(2 ^ sh - 1)) +_w (y *_w (z <<_w sh))) &_w (2 ^ sh - 1)) ⊑ 0`.
   Proved sound and oracle-preserving (`dynPadRuleSpecs`,
   `ext_mir_capture_refines_gate`).
   **First-customer gap:** `ruleId := 38` requires literal masks `lit(2^sh - 1)`
   and an explicit constant shift `z << sh`; it cannot fire directly on
   verbatim runtime-alignment `DstLayout::requires_dynamic_padding` or
   `TrailingSliceLayout::size_for_elems` MIR (`layout.rs:427-491`, `1532-1558`),
   where alignment is a runtime `NonZeroUsize` and stride divisibility is
   checked dynamically (`elem_size % align == 0`). Matching verbatim bodies
   requires runtime divisibility `CtxFact`s plus `rustc-capture`.
3. **Standalone Synthetic `Trusted.MirAst.Body` Canary (Section 3):**
   `[synthetic model]` Lowers standalone synthetic straight-line MIR
   `anneal::synthetic::aligned_base_shifted_stride_align8` computing
   `(((init & !7) + (elems * (stride << 3))) & 7)` via
   `lowerMirBodyToCore .isize` to exercise `ruleId := 38` under
   `Anneal.MirWp.Returns ... 0`. It does not represent verbatim
   `DstLayout::requires_dynamic_padding` MIR; Section 1 proves the
   hand-transcribed `Nat` contract model above.
4. **Fail-Closed Negative Controls (Section 4):**
   - Unaligned element size (`elemSize = 3`, `align = 8`) sets
     `requiresDynamicPaddingModel = true` and yields nonzero dynamic padding at
     `elems = 1` (`16 ≠ 11`).
   - `specAlignedPlusShiftedMulMaskZero.check` rejects unsafe `trapAlways`
     inputs and out-of-range shift `sh = 64` at `w = 64`.
-/

namespace Anneal.Backend.Core.ZerocopyDynamicPadding

open Trusted.MirAst Trusted.MirSemantics Anneal.InitLemmas Anneal.NatBitwise
open Anneal.PTree Anneal.MirWp Anneal.Backend Anneal.Backend.Core
open Anneal.Backend.Core.ZerocopyRoundDown Anneal.PureLift

@[expose] def zdpUsizeConst (n : Nat) : Operand :=
  .constant { ty := .int .isize false, lit := .scalar (BitVec.ofNat 128 n) }

/-! ## 1. Dynamic Padding, Containment & Finalized Alignment Invariants -/

/-- Exact power-of-two round-up to the least multiple of `2^sh` at or above
`x`. -/
@[expose] def zdpRoundUp (x sh : Nat) : Nat :=
  match Nat.beq (Nat.mod x (pow2W sh)) 0 with
  | true => x
  | false => x + (pow2W sh - Nat.mod x (pow2W sh))

/-- Unbounded slice-DST object-size formula (`zerocopy/src/layout.rs:439-441`):
`sizeBase + round_up(sizePhase + trailingBytes, 2^sh)`. -/
@[expose] def sliceDstSizeNat
    (sizeBase sh sizePhase trailingBytes : Nat) : Nat :=
  sizeBase + zdpRoundUp (sizePhase + trailingBytes) sh

/-- Checked `usize` slice-DST size formula (`Some s` iff `s < 2^w`). -/
@[expose] def sliceDstSizeChecked
    (w sizeBase sh sizePhase trailingBytes : Nat) : Option Nat :=
  let s := sliceDstSizeNat sizeBase sh sizePhase trailingBytes
  match Nat.blt s (pow2W w) with
  | true => some s
  | false => none

/-- Hand-transcribed `Nat` model of the `kani::ensures` contract of
`DstLayout::requires_dynamic_padding` for `SizeInfo::SliceDst`
(`zerocopy/src/layout.rs:1525-1531`). Matching the production body
(`layout.rs:1546-1555`, which calls `size_for_elems(0)`) relies on the separate
`kani_slow` proof that `size_for_elems` satisfies its contract. -/
@[expose] def requiresDynamicPaddingModel
    (w offset elemSize sizeBase sh sizePhase : Nat) : Bool :=
  match sliceDstSizeChecked w sizeBase sh sizePhase 0 with
  | some initialSize =>
    !(Nat.beq initialSize offset) ||
      !(Nat.beq (Nat.mod elemSize (pow2W sh)) 0)
  | none => true

private theorem zdp_mod_eq_zero_iff {a m : Nat} :
    Nat.mod a m = 0 ↔ a = Nat.div a m * m := by
  constructor
  · intro h0
    have hDiv := nat_div_add_mod a m
    rw [h0, Nat.add_zero, Nat.mul_comm] at hDiv
    exact hDiv.symm
  · intro hEq
    rw [hEq]
    exact nat_mul_mod_left (Nat.div a m) m

private theorem zdp_roundUp_ge (x sh : Nat) : x ≤ zdpRoundUp x sh := by
  dsimp only [zdpRoundUp]
  cases Nat.beq (Nat.mod x (pow2W sh)) 0 with
  | true => exact Nat.le_refl x
  | false => exact Nat.le_add_right x _

private theorem zdp_roundUp_mod (x sh : Nat) :
    Nat.mod (zdpRoundUp x sh) (pow2W sh) = 0 := by
  dsimp only [zdpRoundUp]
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

private theorem zdp_roundUp_lt_add (x sh : Nat) :
    zdpRoundUp x sh < x + pow2W sh := by
  dsimp only [zdpRoundUp]
  cases h0 : Nat.beq (Nat.mod x (pow2W sh)) 0 with
  | true => exact Nat.lt_add_of_pos_right (pow2W_pos sh)
  | false =>
    have hNe : Nat.mod x (pow2W sh) ≠ 0 :=
      fun hc => by rw [hc] at h0; cases h0
    have hSubLt : pow2W sh - Nat.mod x (pow2W sh) < pow2W sh :=
      Nat.sub_lt (pow2W_pos sh) (Nat.pos_of_ne_zero hNe)
    exact Nat.add_lt_add_left hSubLt x

private theorem zdp_roundUp_add_mul (x k sh : Nat) :
    zdpRoundUp (x + k * pow2W sh) sh = zdpRoundUp x sh + k * pow2W sh := by
  dsimp only [zdpRoundUp]
  have hMod : Nat.mod (x + k * pow2W sh) (pow2W sh) = Nat.mod x (pow2W sh) :=
    Nat.add_mul_mod_self_right x k (pow2W sh)
  rw [hMod]
  cases Nat.beq (Nat.mod x (pow2W sh)) 0 with
  | true => rfl
  | false =>
    rw [Nat.add_assoc, Nat.add_comm (k * pow2W sh) _, ← Nat.add_assoc]

private theorem zdp_roundUp_mono {x y sh : Nat} (hLe : x ≤ y) :
    zdpRoundUp x sh ≤ zdpRoundUp y sh := by
  have hRx := (zdp_mod_eq_zero_iff (a := zdpRoundUp x sh) (m := pow2W sh)).mp
    (zdp_roundUp_mod x sh)
  have hRy := (zdp_mod_eq_zero_iff (a := zdpRoundUp y sh) (m := pow2W sh)).mp
    (zdp_roundUp_mod y sh)
  cases Nat.lt_or_ge (zdpRoundUp y sh) (zdpRoundUp x sh) with
  | inr h => exact h
  | inl hGt =>
    have hDivGt :
        Nat.div (zdpRoundUp y sh) (pow2W sh) <
          Nat.div (zdpRoundUp x sh) (pow2W sh) := by
      cases Nat.lt_or_ge (Nat.div (zdpRoundUp y sh) (pow2W sh))
          (Nat.div (zdpRoundUp x sh) (pow2W sh)) with
      | inl h => exact h
      | inr hGe =>
        have hMul := Nat.mul_le_mul_right (pow2W sh) hGe
        rw [← hRx, ← hRy] at hMul
        exact False.elim (Nat.not_lt_of_ge hMul hGt)
    have hStep : Nat.div (zdpRoundUp y sh) (pow2W sh) + 1 ≤
        Nat.div (zdpRoundUp x sh) (pow2W sh) := hDivGt
    have hMul := Nat.mul_le_mul_right (pow2W sh) hStep
    rw [Nat.add_mul, Nat.one_mul, ← hRx, ← hRy] at hMul
    have hXlt : zdpRoundUp x sh < zdpRoundUp y sh + pow2W sh :=
      Nat.lt_of_lt_of_le (zdp_roundUp_lt_add x sh)
        (Nat.add_le_add_right (Nat.le_trans hLe (zdp_roundUp_ge y sh)) _)
    exact False.elim (Nat.not_lt_of_ge hMul hXlt)

/-- **`prove_requires_dynamic_padding` (`zerocopy/src/layout.rs:4776-4812`):**
When `requiresDynamicPaddingModel` returns `false`, every element count
`elems : Nat` satisfies
`sliceDstSizeNat sizeBase sh sizePhase (elems * elemSize) =
  offset + elems * elemSize`
(zero dynamic trailing padding for every metadata). -/
theorem requires_dynamic_padding_false_no_padding
    {w offset elemSize sizeBase sh sizePhase : Nat}
    (hNoDyn :
      requiresDynamicPaddingModel w offset elemSize sizeBase sh sizePhase =
        false)
    (elems : Nat) :
    sliceDstSizeNat sizeBase sh sizePhase (elems * elemSize) =
      offset + elems * elemSize := by
  unfold requiresDynamicPaddingModel at hNoDyn
  cases hInit : sliceDstSizeChecked w sizeBase sh sizePhase 0 with
  | none => rw [hInit] at hNoDyn; cases hNoDyn
  | some initSize =>
    rw [hInit] at hNoDyn
    dsimp only at hNoDyn
    have hInitEqOffset : initSize = offset := by
      cases hB : Nat.beq initSize offset with
      | true => exact nat_eq_of_beq hB
      | false =>
        rw [hB] at hNoDyn
        cases hNoDyn
    have hStrideMod : Nat.mod elemSize (pow2W sh) = 0 := by
      cases hB1 : Nat.beq initSize offset with
      | false =>
        rw [hB1] at hNoDyn
        cases hNoDyn
      | true =>
        rw [hB1] at hNoDyn
        cases hB2 : Nat.beq (Nat.mod elemSize (pow2W sh)) 0 with
        | true => exact nat_eq_of_beq hB2
        | false =>
          rw [hB2] at hNoDyn
          cases hNoDyn
    unfold sliceDstSizeChecked at hInit
    dsimp only at hInit
    cases hFit :
        Nat.blt (sliceDstSizeNat sizeBase sh sizePhase 0) (pow2W w) with
    | false => rw [hFit] at hInit; cases hInit
    | true =>
      rw [hFit] at hInit
      injection hInit with hInitVal
      have hBaseOffset : sizeBase + zdpRoundUp sizePhase sh = offset := by
        unfold sliceDstSizeNat at hInitVal
        rw [Nat.add_zero] at hInitVal
        rw [hInitVal, hInitEqOffset]
      have hElemMul := (zdp_mod_eq_zero_iff (m := pow2W sh)).mp hStrideMod
      have hTrailMul :
          elems * elemSize =
            (elems * Nat.div elemSize (pow2W sh)) * pow2W sh := by
        have h1 : elems * (Nat.div elemSize (pow2W sh) * pow2W sh) =
            (elems * Nat.div elemSize (pow2W sh)) * pow2W sh :=
          (Nat.mul_assoc elems _ _).symm
        rw [← hElemMul] at h1
        exact h1
      unfold sliceDstSizeNat
      rw [hTrailMul, zdp_roundUp_add_mul, ← Nat.add_assoc, hBaseOffset]

/-- **`prove_slice_formula_contains_trailing_slice`
(`zerocopy/src/layout.rs:4625-4642`):**
Whenever `offset ≤ sizeBase + sizePhase`, every trailing byte length
`trailingSize` satisfies
`offset + trailingSize ≤ sliceDstSizeNat sizeBase sh sizePhase trailingSize`
(and if the object size fits in `2^w`, then `offset + trailingSize < 2^w`). -/
theorem slice_formula_contains_trailing_slice
    {sizeBase sh sizePhase offset trailingSize : Nat}
    (hMin : offset ≤ sizeBase + sizePhase) :
    offset + trailingSize ≤
      sliceDstSizeNat sizeBase sh sizePhase trailingSize := by
  unfold sliceDstSizeNat
  have h1 : offset + trailingSize ≤ sizeBase + (sizePhase + trailingSize) := by
    rw [← Nat.add_assoc]
    exact Nat.add_le_add_right hMin trailingSize
  exact Nat.le_trans h1
    (Nat.add_le_add_left
      (zdp_roundUp_ge (sizePhase + trailingSize) sh) sizeBase)

/-- **`prove_finalized_slice_formula_is_aligned`
(`zerocopy/src/layout.rs:4645-4659`):**
For any `outerSh ≤ sh` and `sizeBase` divisible by `2^outerSh`, every computed
object size is divisible by `2^outerSh` and has `objSize &&& (2^outerSh - 1) =
0`. -/
theorem finalized_slice_formula_is_aligned
    {outerSh sh sizeBase sizePhase trailingSize : Nat}
    (hOuter : outerSh ≤ sh)
    (hBaseAligned : Nat.mod sizeBase (pow2W outerSh) = 0) :
    Nat.mod (sliceDstSizeNat sizeBase sh sizePhase trailingSize)
      (pow2W outerSh) = 0 ∧
    Nat.land (sliceDstSizeNat sizeBase sh sizePhase trailingSize)
      (pow2W outerSh - 1) = 0 := by
  have hSplit : pow2W sh = pow2W outerSh * pow2W (sh - outerSh) := by
    have hSum : outerSh + (sh - outerSh) = sh := Nat.add_sub_of_le hOuter
    have hPow := nat_pow_add 2 outerSh (sh - outerSh)
    rw [hSum] at hPow
    exact hPow
  have hBaseM := (zdp_mod_eq_zero_iff (m := pow2W outerSh)).mp hBaseAligned
  have hRuM := (zdp_mod_eq_zero_iff (m := pow2W sh)).mp
    (zdp_roundUp_mod (sizePhase + trailingSize) sh)
  have hSumMul :
      sliceDstSizeNat sizeBase sh sizePhase trailingSize =
        (Nat.div sizeBase (pow2W outerSh) +
          Nat.div (zdpRoundUp (sizePhase + trailingSize) sh) (pow2W sh) *
            pow2W (sh - outerSh)) * pow2W outerSh := by
    unfold sliceDstSizeNat
    rw [Nat.add_mul, ← hBaseM]
    have hRuMul :
        Nat.div (zdpRoundUp (sizePhase + trailingSize) sh) (pow2W sh) *
            pow2W (sh - outerSh) * pow2W outerSh =
          zdpRoundUp (sizePhase + trailingSize) sh := by
      rw [Nat.mul_assoc, Nat.mul_comm (pow2W (sh - outerSh)) (pow2W outerSh),
          ← hSplit, ← hRuM]
    rw [hRuMul]
  have hMod0 :
      Nat.mod (sliceDstSizeNat sizeBase sh sizePhase trailingSize)
        (pow2W outerSh) = 0 := by
    rw [hSumMul]
    exact nat_mul_mod_left _ _
  have hLand0 :
      Nat.land (sliceDstSizeNat sizeBase sh sizePhase trailingSize)
        (pow2W outerSh - 1) = 0 := by
    have hEq := Anneal.NatBitwise.land_two_pow_sub_one_eq_mod
      (sliceDstSizeNat sizeBase sh sizePhase trailingSize) outerSh
    change Nat.land (sliceDstSizeNat sizeBase sh sizePhase trailingSize)
      (Nat.pow 2 outerSh - 1) = 0
    rw [hEq]
    exact hMod0
  exact ⟨hMod0, hLand0⟩

/-- Monotonicity of `sliceDstSizeNat` in element count (`layout.rs:444`). -/
theorem size_for_elems_mono
    {sizeBase sh sizePhase elemSize e1 e2 : Nat} (hLe : e1 ≤ e2) :
    sliceDstSizeNat sizeBase sh sizePhase (e1 * elemSize) ≤
      sliceDstSizeNat sizeBase sh sizePhase (e2 * elemSize) := by
  unfold sliceDstSizeNat
  exact Nat.add_le_add_left
    (zdp_roundUp_mono
      (Nat.add_le_add_left (Nat.mul_le_mul_right elemSize hLe) sizePhase))
    sizeBase

/-- Concrete non-vacuity canaries for `requiresDynamicPaddingModel`:
(1) `[u64]` slice at `offset = 8, align = 8, elemSize = 8` requires no dynamic
    padding;
(2) `#[repr(C, align(8))] struct { a: u8, b: [u8] }` with `align = 8,
    offset = 1, sizeBase = 0, sizePhase = 1, elemSize = 1` requires dynamic
    padding (`initSize = 8 ≠ 1`);
(3) `offset = 8, align = 8, elemSize = 3` requires dynamic padding because
    `3 % 8 ≠ 0`. -/
theorem requires_dynamic_padding_canaries :
    requiresDynamicPaddingModel 64 8 8 8 3 0 = false ∧
    requiresDynamicPaddingModel 64 1 1 0 3 1 = true ∧
    requiresDynamicPaddingModel 64 8 3 8 3 0 = true := by
  decide

/-! ## 2. Userland Rule `specAlignedPlusShiftedMulMaskZero` (`ruleId := 38`) -/

private theorem zdp_mod_wordW_of_le {w sh a : Nat} (hSh : sh ≤ w) :
    Nat.mod (wordW w a) (pow2W sh) = Nat.mod a (pow2W sh) := by
  have hSplit : pow2W w = pow2W sh * pow2W (w - sh) := by
    have hSum : sh + (w - sh) = w := Nat.add_sub_of_le hSh
    have hPow := nat_pow_add 2 sh (w - sh)
    rw [hSum] at hPow
    exact hPow
  dsimp only [wordW]
  have hDiv := nat_div_add_mod a (pow2W w)
  have hEq : a = Nat.mod a (pow2W w) +
      (Nat.div a (pow2W w) * pow2W (w - sh)) * pow2W sh := by
    have h1 : (pow2W sh * pow2W (w - sh)) * Nat.div a (pow2W w) =
        (Nat.div a (pow2W w) * pow2W (w - sh)) * pow2W sh := by
      rw [Nat.mul_comm (pow2W sh) (pow2W (w - sh)),
          Nat.mul_comm (pow2W (w - sh) * pow2W sh) (Nat.div a (pow2W w)),
          ← Nat.mul_assoc]
    rw [← hSplit] at h1
    rw [h1, Nat.add_comm] at hDiv
    exact hDiv.symm
  have hMod := Nat.add_mul_mod_self_right (Nat.mod a (pow2W w))
    (Nat.div a (pow2W w) * pow2W (w - sh)) (pow2W sh)
  rw [← hEq] at hMod
  exact hMod.symm

private theorem zdp_aligned_mul_mask_zero
    {w sh x y z : Nat} (hSh : sh < w) :
    Nat.land
      (wordW w
        (Nat.land (wordW w x) (wordW w (maskW w - wordW w (pow2W sh - 1))) +
          wordW w (wordW w y * wordW w (Nat.shiftLeft (wordW w z) sh))))
      (wordW w (pow2W sh - 1)) = 0 := by
  have hShLe : sh ≤ w := Nat.le_of_lt hSh
  have hLowLt : pow2W sh - 1 < pow2W w :=
    Nat.lt_of_lt_of_le (Nat.sub_lt (pow2W_pos sh) (by decide))
      (nat_two_pow_le_of_le hShLe)
  have hHiLt : maskW w - (pow2W sh - 1) < pow2W w :=
    Nat.lt_of_le_of_lt (Nat.sub_le _ _)
      (Nat.sub_lt (pow2W_pos w) (by decide))
  rw [wordW_of_lt hLowLt, wordW_of_lt hHiLt]
  have hModEq :
      Nat.land
        (wordW w
          (Nat.land (wordW w x) (maskW w - (pow2W sh - 1)) +
            wordW w (wordW w y * wordW w (Nat.shiftLeft (wordW w z) sh))))
        (pow2W sh - 1) =
      Nat.mod
        (wordW w
          (Nat.land (wordW w x) (maskW w - (pow2W sh - 1)) +
            wordW w (wordW w y * wordW w (Nat.shiftLeft (wordW w z) sh))))
        (pow2W sh) :=
    Anneal.NatBitwise.land_two_pow_sub_one_eq_mod _ sh
  rw [hModEq, zdp_mod_wordW_of_le hShLe]
  have hHiMod :
      Nat.mod (Nat.land (wordW w x) (maskW w - (pow2W sh - 1))) (pow2W sh) =
        0 :=
    (round_down_kani_contract_exact hSh (wordW_lt w x)).2.1
  have hShiftMod :
      Nat.mod (wordW w (Nat.shiftLeft (wordW w z) sh)) (pow2W sh) = 0 := by
    rw [zdp_mod_wordW_of_le hShLe]
    have hShMul : Nat.shiftLeft (wordW w z) sh = wordW w z * pow2W sh := by
      change Nat.shiftLeft (wordW w z) sh = wordW w z * HPow.hPow (2 : Nat) sh
      exact Nat.shiftLeft_eq (wordW w z) sh
    rw [hShMul]
    exact nat_mul_mod_left _ _
  have hShiftM := (zdp_mod_eq_zero_iff (m := pow2W sh)).mp hShiftMod
  have hProdMod :
      Nat.mod (wordW w (wordW w y * wordW w (Nat.shiftLeft (wordW w z) sh)))
        (pow2W sh) = 0 := by
    rw [zdp_mod_wordW_of_le hShLe, hShiftM, ← Nat.mul_assoc]
    exact nat_mul_mod_left _ _
  have hHiM := (zdp_mod_eq_zero_iff (m := pow2W sh)).mp hHiMod
  have hProdM := (zdp_mod_eq_zero_iff (m := pow2W sh)).mp hProdMod
  rw [hHiM, hProdM, ← Nat.add_mul]
  exact nat_mul_mod_left _ _

private theorem zdp_resolveFreezeOp_eq_of_nonFreeze (envFrz : Nat → Nat)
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

private theorem zdp_checkCoreLit_resolve (envFrz : Nat → Nat)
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
        rw [zdp_resolveFreezeOp_eq_of_nonFreeze envFrz d.op hNf, hTw]
        exact h

private theorem zdp_getCoreBinOp_resolve (envFrz : Nat → Nat)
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

private theorem zdp_checkNodeSafeOneStep_resolve (envFrz : Nat → Nat)
    (arena : IdxTrie CoreNode) (safe : IdxTrie Nat) (nid : Nat) :
    checkNodeSafeOneStep (resolveFreezeArena envFrz arena) safe nid =
      checkNodeSafeOneStep arena safe nid := by
  dsimp only [checkNodeSafeOneStep, resolveFreezeArena]
  rw [idxTrieGet_map17]
  cases idxTrieGet arena nid with
  | none => rfl
  | some d =>
    dsimp only [resolveFreezeNode]
    rw [resolveFreezeOp_tag]

private theorem zdp_isKnownSafe_resolve (envFrz : Nat → Nat)
    (arena : IdxTrie CoreNode) (safe : IdxTrie Nat) (nid : Nat)
    (h : isKnownSafe arena safe nid = true) :
    isKnownSafe (resolveFreezeArena envFrz arena) safe nid = true := by
  dsimp only [isKnownSafe] at h
  dsimp only [isKnownSafe]
  cases hS : idxTrieGet safe nid with
  | none =>
    rw [hS] at h
    rw [zdp_checkNodeSafeOneStep_resolve]
    exact h
  | some st =>
    rw [hS] at h
    dsimp only at h
    dsimp only
    cases hEq : Nat.beq st nid with
    | true => rfl
    | false =>
      rw [hEq] at h
      rw [zdp_checkNodeSafeOneStep_resolve]
      exact h

/-- Check whether `nid` is `((x & !(2^sh - 1)) + (y * (z << sh))) & (2^sh - 1)`
with all leaf operands `x, y, z` known safe in `safe`. -/
@[expose] def checkAlignedPlusShiftedMulLhs
    (arena : IdxTrie CoreNode) (safe : IdxTrie Nat)
    (lhs w sh : Nat) : Bool :=
  match getCoreBinOp arena lhs with
  | some (opOut, sumNode, maskNode) =>
    CoreOp.beq opOut (CoreOp.land w) &&
    checkCoreLit arena maskNode w (pow2W sh - 1) &&
    match getCoreBinOp arena sumNode with
    | some (opAdd, hiNode, prodNode) =>
      (CoreOp.beq opAdd (CoreOp.addWrap w) &&
        match getCoreBinOp arena hiNode with
        | some (opHi, xNode, invNode) =>
          CoreOp.beq opHi (CoreOp.land w) &&
          isKnownSafe arena safe xNode &&
          match getCoreUnOp arena invNode with
          | some (opNot, mNode) =>
            CoreOp.beq opNot (CoreOp.bitNot w) &&
            checkCoreLit arena mNode w (pow2W sh - 1)
          | none => false
        | none => false) &&
      match getCoreBinOp arena prodNode with
      | some (opMul, yNode, shNode) =>
        CoreOp.beq opMul (CoreOp.mulWrap w) &&
        isKnownSafe arena safe yNode &&
        match getCoreBinOp arena shNode with
        | some (opShl, zNode, shLit) =>
          CoreOp.beq opShl (CoreOp.shl w) &&
          isKnownSafe arena safe zNode &&
          checkCoreLit arena shLit w sh
        | none => false
      | none => false
    | none => false
  | none => false

private theorem zdp_checkAlignedPlusShiftedMulLhs_resolve
    (envFrz : Nat → Nat) (arena : IdxTrie CoreNode) (safe : IdxTrie Nat)
    (lhs w sh : Nat)
    (h : checkAlignedPlusShiftedMulLhs arena safe lhs w sh = true) :
    checkAlignedPlusShiftedMulLhs (resolveFreezeArena envFrz arena) safe
      lhs w sh = true := by
  dsimp only [checkAlignedPlusShiftedMulLhs] at h
  dsimp only [checkAlignedPlusShiftedMulLhs]
  rw [zdp_getCoreBinOp_resolve]
  cases hOut : getCoreBinOp arena lhs with
  | none => rw [hOut] at h; nomatch h
  | some pOut =>
    cases pOut with
    | mk opOut qOut =>
      cases qOut with
      | mk sumNode maskNode =>
        rw [hOut] at h
        dsimp only at h
        dsimp only
        have hSumPart := bool_and_right h
        have hOutPre := bool_and_left h
        have hMask := bool_and_right hOutPre
        have hOpOut := coreOp_eq_of_beq (bool_and_left hOutPre)
        rw [hOpOut,
            zdp_resolveFreezeOp_eq_of_nonFreeze envFrz (CoreOp.land w) rfl,
            coreOp_beq_refl,
            zdp_checkCoreLit_resolve envFrz arena maskNode w (pow2W sh - 1)
              hMask,
            Bool.true_and, Bool.true_and, zdp_getCoreBinOp_resolve]
        cases hSum : getCoreBinOp arena sumNode with
        | none => rw [hSum] at hSumPart; nomatch hSumPart
        | some pSum =>
          cases pSum with
          | mk opAdd qSum =>
            cases qSum with
            | mk hiNode prodNode =>
              rw [hSum] at hSumPart
              dsimp only at hSumPart
              dsimp only
              have hProdPart := bool_and_right hSumPart
              have hAddHi := bool_and_left hSumPart
              have hHiPart := bool_and_right hAddHi
              have hOpAdd := coreOp_eq_of_beq (bool_and_left hAddHi)
              rw [hOpAdd,
                  zdp_resolveFreezeOp_eq_of_nonFreeze envFrz
                    (CoreOp.addWrap w) rfl,
                  coreOp_beq_refl, Bool.true_and]
              have hHiRes :
                  (match getCoreBinOp (resolveFreezeArena envFrz arena) hiNode
                   with
                   | some (opHi, xNode, invNode) =>
                     CoreOp.beq opHi (CoreOp.land w) &&
                     isKnownSafe (resolveFreezeArena envFrz arena) safe xNode &&
                     match getCoreUnOp (resolveFreezeArena envFrz arena) invNode
                     with
                     | some (opNot, mNode) =>
                       CoreOp.beq opNot (CoreOp.bitNot w) &&
                       checkCoreLit (resolveFreezeArena envFrz arena) mNode w
                         (pow2W sh - 1)
                     | none => false
                   | none => false) = true := by
                rw [zdp_getCoreBinOp_resolve]
                cases hHi : getCoreBinOp arena hiNode with
                | none => rw [hHi] at hHiPart; nomatch hHiPart
                | some pHi =>
                  cases pHi with
                  | mk opHi qHi =>
                    cases qHi with
                    | mk xNode invNode =>
                      rw [hHi] at hHiPart
                      dsimp only at hHiPart
                      dsimp only
                      have hInvPart := bool_and_right hHiPart
                      have hHiPre := bool_and_left hHiPart
                      have hXSafe := bool_and_right hHiPre
                      have hOpHi := coreOp_eq_of_beq (bool_and_left hHiPre)
                      rw [hOpHi,
                          zdp_resolveFreezeOp_eq_of_nonFreeze envFrz
                            (CoreOp.land w) rfl,
                          coreOp_beq_refl,
                          zdp_isKnownSafe_resolve envFrz arena safe xNode
                            hXSafe,
                          Bool.true_and, Bool.true_and]
                      dsimp only [getCoreUnOp, resolveFreezeArena] at hInvPart
                      dsimp only [getCoreUnOp, resolveFreezeArena]
                      rw [idxTrieGet_map17]
                      cases hIG : idxTrieGet arena invNode with
                      | none => rw [hIG] at hInvPart; nomatch hInvPart
                      | some dI =>
                        rw [hIG] at hInvPart
                        dsimp only [resolveFreezeNode] at hInvPart
                        dsimp only [resolveFreezeNode]
                        cases hIA : dI.args with
                        | nil => rw [hIA] at hInvPart; nomatch hInvPart
                        | cons u0 rI =>
                          rw [hIA] at hInvPart
                          cases rI with
                          | cons _ _ => nomatch hInvPart
                          | nil =>
                            dsimp only at hInvPart
                            dsimp only
                            cases hIB : Nat.blt u0 invNode with
                            | false => rw [hIB] at hInvPart; nomatch hInvPart
                            | true =>
                              rw [hIB] at hInvPart
                              dsimp only at hInvPart
                              dsimp only
                              have hOpNot :=
                                coreOp_eq_of_beq (bool_and_left hInvPart)
                              have hMLit := bool_and_right hInvPart
                              have hLitRes :=
                                zdp_checkCoreLit_resolve envFrz arena u0 w
                                  (pow2W sh - 1) hMLit
                              dsimp only [resolveFreezeArena] at hLitRes
                              rw [hOpNot,
                                  zdp_resolveFreezeOp_eq_of_nonFreeze envFrz
                                    (CoreOp.bitNot w) rfl,
                                  coreOp_beq_refl, hLitRes]
                              rfl
              have hProdRes :
                  (match getCoreBinOp (resolveFreezeArena envFrz arena) prodNode
                   with
                   | some (opMul, yNode, shNode) =>
                     CoreOp.beq opMul (CoreOp.mulWrap w) &&
                     isKnownSafe (resolveFreezeArena envFrz arena) safe yNode &&
                     match getCoreBinOp (resolveFreezeArena envFrz arena) shNode
                     with
                     | some (opShl, zNode, shLit) =>
                       CoreOp.beq opShl (CoreOp.shl w) &&
                       isKnownSafe (resolveFreezeArena envFrz arena)
                         safe zNode &&
                       checkCoreLit (resolveFreezeArena envFrz arena) shLit w sh
                     | none => false
                   | none => false) = true := by
                rw [zdp_getCoreBinOp_resolve]
                cases hP : getCoreBinOp arena prodNode with
                | none => rw [hP] at hProdPart; nomatch hProdPart
                | some pP =>
                  cases pP with
                  | mk opMul qP =>
                    cases qP with
                    | mk yNode shNode =>
                      rw [hP] at hProdPart
                      dsimp only at hProdPart
                      dsimp only
                      have hShPart := bool_and_right hProdPart
                      have hMulPre := bool_and_left hProdPart
                      have hYSafe := bool_and_right hMulPre
                      have hOpMul := coreOp_eq_of_beq (bool_and_left hMulPre)
                      rw [hOpMul,
                          zdp_resolveFreezeOp_eq_of_nonFreeze envFrz
                            (CoreOp.mulWrap w) rfl,
                          coreOp_beq_refl,
                          zdp_isKnownSafe_resolve envFrz arena safe yNode
                            hYSafe,
                          Bool.true_and, Bool.true_and,
                          zdp_getCoreBinOp_resolve]
                      cases hShB : getCoreBinOp arena shNode with
                      | none => rw [hShB] at hShPart; nomatch hShPart
                      | some pSh =>
                        cases pSh with
                        | mk opShl qSh =>
                          cases qSh with
                          | mk zNode shLit =>
                            rw [hShB] at hShPart
                            dsimp only at hShPart
                            dsimp only
                            have hLitSh := bool_and_right hShPart
                            have hShPre := bool_and_left hShPart
                            have hZSafe := bool_and_right hShPre
                            have hOpShl :=
                              coreOp_eq_of_beq (bool_and_left hShPre)
                            rw [hOpShl,
                                zdp_resolveFreezeOp_eq_of_nonFreeze envFrz
                                  (CoreOp.shl w) rfl,
                                coreOp_beq_refl,
                                zdp_isKnownSafe_resolve envFrz arena safe zNode
                                  hZSafe,
                                zdp_checkCoreLit_resolve envFrz arena shLit w sh
                                  hLitSh]
                            rfl
              rw [hHiRes, hProdRes]
              rfl

/-- **Aligned-Base + Shifted-Stride Mask Annihilation (`ruleId := 38`,
`.refines`):**
For safe `x, y, z` and `sh < w`,
`(((x &_w !(2^sh - 1)) +_w (y *_w (z <<_w sh))) &_w (2^sh - 1)) ⊑ 0`.
Witness: `w = width`, `imm0 = sh`, `n0 = zeroLitNode`. -/
@[expose] def specAlignedPlusShiftedMulMaskZero :
    OpenRuleSpec CoreRuleWitness where
  ruleId := 38
  polarity := .refines
  check := fun arena _ safe lhs rhs cw =>
    Nat.blt cw.imm0 cw.w &&
    checkCoreLit arena cw.n0 cw.w 0 &&
    Nat.beq rhs cw.n0 &&
    checkAlignedPlusShiftedMulLhs arena safe lhs cw.w cw.imm0

private theorem zdp_lt_pow2 : ∀ n : Nat, n < pow2W n
  | 0 => Nat.zero_lt_succ 0
  | n + 1 => by
    have ih := zdp_lt_pow2 n
    have hPow : pow2W (n + 1) = pow2W n + pow2W n := by
      dsimp only [pow2W]
      change HPow.hPow (2 : Nat) (n + 1) =
        HPow.hPow (2 : Nat) n + HPow.hPow (2 : Nat) n
      rw [Nat.pow_succ, Nat.mul_two]
    rw [hPow]
    exact Nat.lt_of_lt_of_le (Nat.succ_lt_succ ih)
      (Nat.add_le_add_left (pow2W_pos n) (pow2W n))

theorem specAlignedPlusShiftedMulMaskZero_sound :
    OpenRuleSound CoreRuleWitness specAlignedPlusShiftedMulMaskZero := by
  intro env arena _ safe lhs rhs cw _ hSafe hChk
  dsimp only [specAlignedPlusShiftedMulMaskZero] at hChk
  have hLhsChk := bool_and_right hChk
  have c2 := bool_and_left hChk
  have hRhsEq := nat_eq_of_beq (bool_and_right c2)
  have c1 := bool_and_left c2
  have hLit0 := checkCoreLit_eval env arena (bool_and_right c1)
  have hShLt := (nat_blt_iff cw.imm0 cw.w).1 (bool_and_left c1)
  dsimp only [specAlignedPlusShiftedMulMaskZero, ValOutcome.evalRel]
  rw [hRhsEq, hLit0]
  dsimp only [checkAlignedPlusShiftedMulLhs] at hLhsChk
  cases hOut : getCoreBinOp arena lhs with
  | none => rw [hOut] at hLhsChk; nomatch hLhsChk
  | some pOut =>
    cases pOut with
    | mk opOut qOut =>
      cases qOut with
      | mk sumNode maskNode =>
        rw [hOut] at hLhsChk
        dsimp only at hLhsChk
        have hSumPart := bool_and_right hLhsChk
        have hOutPre := bool_and_left hLhsChk
        have hMaskEv := checkCoreLit_eval env arena (bool_and_right hOutPre)
        have hOpOut := coreOp_eq_of_beq (bool_and_left hOutPre)
        cases hSum : getCoreBinOp arena sumNode with
        | none => rw [hSum] at hSumPart; nomatch hSumPart
        | some pSum =>
          cases pSum with
          | mk opAdd qSum =>
            cases qSum with
            | mk hiNode prodNode =>
              rw [hSum] at hSumPart
              dsimp only at hSumPart
              have hProdPart := bool_and_right hSumPart
              have hAddHi := bool_and_left hSumPart
              have hHiPart := bool_and_right hAddHi
              have hOpAdd := coreOp_eq_of_beq (bool_and_left hAddHi)
              cases hHi : getCoreBinOp arena hiNode with
              | none => rw [hHi] at hHiPart; nomatch hHiPart
              | some pHi =>
                cases pHi with
                | mk opHi qHi =>
                  cases qHi with
                  | mk xNode invNode =>
                    rw [hHi] at hHiPart
                    dsimp only at hHiPart
                    have hInvPart := bool_and_right hHiPart
                    have hHiPre := bool_and_left hHiPart
                    have hXSafe := isKnownSafe_sound env arena hSafe
                      (bool_and_right hHiPre)
                    have hOpHi := coreOp_eq_of_beq (bool_and_left hHiPre)
                    cases hInv : getCoreUnOp arena invNode with
                    | none => rw [hInv] at hInvPart; nomatch hInvPart
                    | some pInv =>
                      cases pInv with
                      | mk opNot mNode =>
                        rw [hInv] at hInvPart
                        dsimp only at hInvPart
                        have hOpNot := coreOp_eq_of_beq (bool_and_left hInvPart)
                        have hMEv :=
                          checkCoreLit_eval env arena (bool_and_right hInvPart)
                        cases hP : getCoreBinOp arena prodNode with
                        | none => rw [hP] at hProdPart; nomatch hProdPart
                        | some pP =>
                          cases pP with
                          | mk opMul qP =>
                            cases qP with
                            | mk yNode shNode =>
                              rw [hP] at hProdPart
                              dsimp only at hProdPart
                              have hShPart := bool_and_right hProdPart
                              have hMulPre := bool_and_left hProdPart
                              have hYSafe := isKnownSafe_sound env arena hSafe
                                (bool_and_right hMulPre)
                              have hOpMul :=
                                coreOp_eq_of_beq (bool_and_left hMulPre)
                              cases hShB : getCoreBinOp arena shNode with
                              | none => rw [hShB] at hShPart; nomatch hShPart
                              | some pSh =>
                                cases pSh with
                                | mk opShl qSh =>
                                  cases qSh with
                                  | mk zNode shLit =>
                                    rw [hShB] at hShPart
                                    dsimp only at hShPart
                                    have hShLitEv := checkCoreLit_eval env arena
                                      (bool_and_right hShPart)
                                    have hShPre := bool_and_left hShPart
                                    have hZSafe := isKnownSafe_sound env arena
                                      hSafe (bool_and_right hShPre)
                                    have hOpShl :=
                                      coreOp_eq_of_beq (bool_and_left hShPre)
                                    rw [getCoreBinOp_eval env arena hOut,
                                        hOpOut, hMaskEv,
                                        getCoreBinOp_eval env arena hSum,
                                        hOpAdd,
                                        getCoreBinOp_eval env arena hHi,
                                        hOpHi,
                                        getCoreUnOp_eval env arena hInv,
                                        hOpNot, hMEv,
                                        getCoreBinOp_eval env arena hP,
                                        hOpMul,
                                        getCoreBinOp_eval env arena hShB,
                                        hOpShl, hShLitEv]
                                    cases hX : evalCoreNode env arena xNode with
                                    | trap _ =>
                                      rw [hX] at hXSafe; exact False.elim hXSafe
                                    | immediateUB =>
                                      rw [hX] at hXSafe; exact False.elim hXSafe
                                    | poison =>
                                      cases hY :
                                          evalCoreNode env arena yNode with
                                      | trap _ =>
                                        rw [hY] at hYSafe
                                        exact False.elim hYSafe
                                      | immediateUB =>
                                        rw [hY] at hYSafe
                                        exact False.elim hYSafe
                                      | poison =>
                                        cases hZ :
                                            evalCoreNode env arena zNode with
                                        | trap _ =>
                                          rw [hZ] at hZSafe
                                          exact False.elim hZSafe
                                        | immediateUB =>
                                          rw [hZ] at hZSafe
                                          exact False.elim hZSafe
                                        | poison => exact True.intro
                                        | ok _ => exact True.intro
                                      | ok _ =>
                                        cases hZ :
                                            evalCoreNode env arena zNode with
                                        | trap _ =>
                                          rw [hZ] at hZSafe
                                          exact False.elim hZSafe
                                        | immediateUB =>
                                          rw [hZ] at hZSafe
                                          exact False.elim hZSafe
                                        | poison => exact True.intro
                                        | ok _ => exact True.intro
                                    | ok xv =>
                                      cases hY :
                                          evalCoreNode env arena yNode with
                                      | trap _ =>
                                        rw [hY] at hYSafe
                                        exact False.elim hYSafe
                                      | immediateUB =>
                                        rw [hY] at hYSafe
                                        exact False.elim hYSafe
                                      | poison =>
                                        cases hZ :
                                            evalCoreNode env arena zNode with
                                        | trap _ =>
                                          rw [hZ] at hZSafe
                                          exact False.elim hZSafe
                                        | immediateUB =>
                                          rw [hZ] at hZSafe
                                          exact False.elim hZSafe
                                        | poison => exact True.intro
                                        | ok _ => exact True.intro
                                      | ok yv =>
                                        cases hZ :
                                            evalCoreNode env arena zNode with
                                        | trap _ =>
                                          rw [hZ] at hZSafe
                                          exact False.elim hZSafe
                                        | immediateUB =>
                                          rw [hZ] at hZSafe
                                          exact False.elim hZSafe
                                        | poison => exact True.intro
                                        | ok zv =>
                                          have hWPos : 0 < cw.w :=
                                            Nat.lt_of_le_of_lt
                                              (Nat.zero_le _) hShLt
                                          have hWNe0 :
                                              Nat.beq cw.w 0 = false := by
                                            cases hW : cw.w with
                                            | zero =>
                                              rw [hW] at hWPos
                                              exact False.elim
                                                (Nat.lt_irrefl 0 hWPos)
                                            | succ _ => rfl
                                          have hShMod :
                                              Nat.mod (wordW cw.w cw.imm0)
                                                cw.w = cw.imm0 := by
                                            have hShLtPow :
                                                cw.imm0 < pow2W cw.w :=
                                              Nat.lt_trans hShLt
                                                (zdp_lt_pow2 cw.w)
                                            rw [wordW_of_lt hShLtPow]
                                            exact nat_mod_eq_of_lt hShLt
                                          dsimp only [evalCoreOp, CoreOp.land,
                                            CoreOp.addWrap, CoreOp.mulWrap,
                                            CoreOp.bitNot, CoreOp.shl,
                                            evalBitOpW, evalArithAtomW,
                                            withArg1, withArg2, evalUnaryW,
                                            evalBinaryW, ValOutcome.seq2,
                                            ValOutcome.bind,
                                            ValOutcome.Refines]
                                          rw [ite_bool_false hWNe0]
                                          repeat rw [wordW_idem]
                                          rw [hShMod]
                                          have hHiLt :
                                              Nat.land (wordW cw.w xv)
                                                (wordW cw.w
                                                  (maskW cw.w -
                                                    wordW cw.w
                                                      (pow2W cw.imm0 - 1))) <
                                                pow2W cw.w := by
                                            have hMLt :
                                                wordW cw.w
                                                  (maskW cw.w -
                                                    wordW cw.w
                                                      (pow2W cw.imm0 - 1)) <
                                                  pow2W cw.w := wordW_lt cw.w _
                                            exact Nat.lt_of_le_of_lt
                                              (Anneal.NatBitwise.land_le_right
                                                _ _)
                                              hMLt
                                          rw [wordW_of_lt hHiLt]
                                          have hZero :=
                                            zdp_aligned_mul_mask_zero
                                              (x := xv) (y := yv) (z := zv)
                                              hShLt
                                          rw [hZero]
                                          exact (wordW_of_lt
                                            (pow2W_pos cw.w)).symm

theorem specAlignedPlusShiftedMulMaskZero_oraclePreserving :
    OraclePreservingSpec specAlignedPlusShiftedMulMaskZero := by
  intro envFrz arena _ safe lhs rhs cw h
  dsimp only [specAlignedPlusShiftedMulMaskZero] at h
  dsimp only [specAlignedPlusShiftedMulMaskZero]
  have hLhs := bool_and_right h
  have c2 := bool_and_left h
  have hRhs := bool_and_right c2
  have c1 := bool_and_left c2
  have hLit0 := bool_and_right c1
  have hSh := bool_and_left c1
  rw [hSh,
      zdp_checkCoreLit_resolve envFrz arena cw.n0 cw.w 0 hLit0,
      hRhs,
      zdp_checkAlignedPlusShiftedMulLhs_resolve envFrz arena safe lhs cw.w
        cw.imm0 hLhs]
  rfl

/-- Extended 26-rule pack prepending `specAlignedPlusShiftedMulMaskZero`
(`ruleId := 38`) to `coreFreezeRuleSpecs`. -/
@[expose] def dynPadRuleSpecs : List (OpenRuleSpec CoreRuleWitness) :=
  specAlignedPlusShiftedMulMaskZero :: coreFreezeRuleSpecs

theorem dynPadRuleSpecs_sound : OpenSpecsSound dynPadRuleSpecs :=
  ⟨specAlignedPlusShiftedMulMaskZero_sound, coreFreezeRulePack.sound⟩

theorem dynPadRuleSpecs_oraclePreserving :
    AllOraclePreserving dynPadRuleSpecs :=
  ⟨specAlignedPlusShiftedMulMaskZero_oraclePreserving,
   coreFreezeRuleSpecs_oraclePreserving⟩

/-- End-to-end MIR capture `.refines` gate for `dynPadRuleSpecs`. -/
theorem ext_mir_capture_refines_gate {W : Type}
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
               steps lowered.retNode optRetNode .refines = true)
    (env envFrz : Nat → Nat) (hPre : Pre env envFrz)
    (hAllOk : AllNodesOkBelow env envFrz (extendArenaWithOpt lowered optNodes)
                lowered.nextId)
    {v : Nat}
    (hTgt : evalCoreNodeWithOracle env envFrz
              (extendArenaWithOpt lowered optNodes) optRetNode = .ok v) :
    Anneal.MirWp.Returns body (mirScalarArgs w body.argumentCount env)
      (mirScalarOfNat w v) := by
  have hExt := extendArenaWithOpt_extends lowered optNodes hBound
  let ⟨vSrc, hSrc, hRet⟩ := lowerMirBodyToCore_returns w body lowered
    (extendArenaWithOpt lowered optNodes) hLower hExt env envFrz hAllOk
  have hRef := (verifyOpenDagGoal_oracle_sound_refines specs hSpecs hPres
    env envFrz (extendArenaWithOpt lowered optNodes)
    (buildCoreCtxTrie (certifiedFactList cfs)) steps lowered.retNode
    optRetNode (buildCoreCtxTrie_certified_holds cfs env envFrz hPre)
    hGoal).elim
  rw [hSrc, hTgt] at hRef
  dsimp only [ValOutcome.Refines] at hRef
  rw [hRef] at hRet
  exact hRet

/-! ## 3. Synthetic End-to-End `Trusted.MirAst.Body` Canary (`align = 8`) -/

/-- Synthetic straight-line MIR body computing
`(((init & !7) + (elems * (stride << 3))) & 7)` at 64-bit `usize` width
(`anneal::synthetic::aligned_base_shifted_stride_align8`):
- `_1 = init`, `_2 = elems`, `_3 = stride`. -/
@[expose] def dynPadAlignedStrideBody : Body :=
  let u := MirTy.int .isize false
  { argumentCount := 3
  , locals := [u, u, u, u, u, u, u, u, u]
  , identity := "anneal::synthetic::aligned_base_shifted_stride_align8"
  , basicBlocks :=
      [ { statements :=
            [ .assign ⟨4, []⟩ (.unaryOp .not (zdpUsizeConst 7))
            , .assign ⟨5, []⟩
                (.binaryOp .bitAnd (.copy ⟨1, []⟩) (.move ⟨4, []⟩))
            , .assign ⟨6, []⟩
                (.binaryOp .shl (.copy ⟨3, []⟩) (zdpUsizeConst 3))
            , .assign ⟨7, []⟩
                (.binaryOp .mul (.copy ⟨2, []⟩) (.move ⟨6, []⟩))
            , .assign ⟨8, []⟩
                (.binaryOp .add (.move ⟨5, []⟩) (.move ⟨7, []⟩))
            , .assign ⟨0, []⟩
                (.binaryOp .bitAnd (.move ⟨8, []⟩) (zdpUsizeConst 7)) ]
        , terminator := .return_
        , cleanup := false } ] }

/-- Lowered `LoweredMirCore` of `dynPadAlignedStrideBody` (`retNode = 11`,
`nextId = 12`). -/
@[expose] def dynPadLowered : LoweredMirCore :=
  match lowerMirBodyToCore .isize dynPadAlignedStrideBody with
  | some l => l
  | none => { width := 64, arena := .leaf, nextId := 0, retNode := 0 }

theorem dynPadLowered_eq :
    lowerMirBodyToCore .isize dynPadAlignedStrideBody = some dynPadLowered :=
  rfl

/-- Appends target literal `0` (`nid = 12`). -/
@[expose] def dynPadOptNodes : List CoreNode :=
  [{ op := CoreOp.lit 64 0, args := [] }]

@[expose] def dynPadFullArena : IdxTrie CoreNode :=
  extendArenaWithOpt dynPadLowered dynPadOptNodes

/-- Single-step certificate applying `specAlignedPlusShiftedMulMaskZero`
(`ruleId := 38`) with `w = 64, imm0 = 3, n0 = 12`. -/
@[expose] def dynPadSteps : BinSeq (Nat × OpenStep CoreRuleWitness) :=
  .single (0, .applyRule 38 11 12 { w := 64, imm0 := 3, n0 := 12 })

theorem dynPad_refines_check :
    coreFreezeRuleSpecs.any (fun s => Nat.beq s.ruleId 38) = false ∧
    verifyOpenDagGoal dynPadRuleSpecs dynPadFullArena
      (buildCoreCtxTrie (certifiedFactList
        ([] : List (CertifiedPureLiftFact dynPadFullArena
          (fun _ _ => True)))))
      dynPadSteps dynPadLowered.retNode 12 .refines = true := by
  decide

private theorem zdp_node8_ok (env envFrz : Nat → Nat) :
    ∃ v, evalCoreNodeWithOracle env envFrz dynPadFullArena 8 = .ok v := by
  have h1 : ∃ v, evalCoreNodeWithOracle env envFrz dynPadFullArena 1 = .ok v :=
    ⟨_, rfl⟩
  have h7 : ∃ v, evalCoreNodeWithOracle env envFrz dynPadFullArena 7 = .ok v :=
    ⟨_, rfl⟩
  cases h1 with
  | intro _ hv1 =>
    cases h7 with
    | intro _ hv7 =>
      rw [evalCoreNodeWithOracle_arity2 env envFrz dynPadFullArena 8 1 7
        (CoreOp.mulWrap 64) rfl (by decide) (by decide), hv1, hv7]
      exact ⟨_, rfl⟩

private theorem zdp_node9_ok (env envFrz : Nat → Nat) :
    ∃ v, evalCoreNodeWithOracle env envFrz dynPadFullArena 9 = .ok v := by
  have h5 : ∃ v, evalCoreNodeWithOracle env envFrz dynPadFullArena 5 = .ok v :=
    ⟨_, rfl⟩
  cases h5 with
  | intro _ hv5 =>
    cases zdp_node8_ok env envFrz with
    | intro _ hv8 =>
      rw [evalCoreNodeWithOracle_arity2 env envFrz dynPadFullArena 9 5 8
        (CoreOp.addWrap 64) rfl (by decide) (by decide), hv5, hv8]
      exact ⟨_, rfl⟩

private theorem zdp_allNodesOk (env envFrz : Nat → Nat) :
    AllNodesOkBelow env envFrz dynPadFullArena dynPadLowered.nextId
  | 0, _ => ⟨_, rfl⟩
  | 1, _ => ⟨_, rfl⟩
  | 2, _ => ⟨_, rfl⟩
  | 3, _ => ⟨_, rfl⟩
  | 4, _ => ⟨_, rfl⟩
  | 5, _ => ⟨_, rfl⟩
  | 6, _ => ⟨_, rfl⟩
  | 7, _ => ⟨_, rfl⟩
  | 8, _ => zdp_node8_ok env envFrz
  | 9, _ => zdp_node9_ok env envFrz
  | 10, _ => ⟨_, rfl⟩
  | 11, _ => by
    have h10 :
        ∃ v, evalCoreNodeWithOracle env envFrz dynPadFullArena 10 = .ok v :=
      ⟨_, rfl⟩
    cases zdp_node9_ok env envFrz with
    | intro _ hv9 =>
      cases h10 with
      | intro _ hv10 =>
        rw [evalCoreNodeWithOracle_arity2 env envFrz dynPadFullArena 11 9 10
          (CoreOp.land 64) rfl (by decide) (by decide), hv9, hv10]
        exact ⟨_, rfl⟩
  | n + 12, h => False.elim (Nat.not_lt_of_ge (Nat.le_add_left 12 n) h)

/-- **End-to-End Synthetic MIR Proof (`dynPadAlignedStrideBody`):**
For every input environment `env`, lowering `dynPadAlignedStrideBody` via
`lowerMirBodyToCore .isize` certifies unconditional
`Anneal.MirWp.Returns ... 0` (zero alignment residue for any aligned base plus
aligned-stride element slice). -/
theorem zc_mir_dyn_pad_aligned_stride_zero (env envFrz : Nat → Nat) :
    Anneal.MirWp.Returns dynPadAlignedStrideBody
      (mirScalarArgs .isize dynPadAlignedStrideBody.argumentCount env)
      (mirScalarOfNat .isize 0) :=
  ext_mir_capture_refines_gate dynPadRuleSpecs
    dynPadRuleSpecs_sound dynPadRuleSpecs_oraclePreserving
    .isize dynPadAlignedStrideBody dynPadLowered dynPadOptNodes
    (fun _ _ => True) [] dynPadSteps 12 dynPadLowered_eq (by decide)
    dynPad_refines_check.2 env envFrz True.intro (zdp_allNodesOk env envFrz)
    rfl

/-! ## 4. Fail-Closed Negative Controls -/

/-- Negative control 1: unaligned element stride (`elemSize = 3`, `align = 8`)
yields nonzero dynamic padding at `elems = 1` (`16 ≠ 11`) and triggers
`requiresDynamicPaddingModel = true`. -/
theorem zc_unaligned_stride_requires_dynamic_padding :
    requiresDynamicPaddingModel 64 8 3 8 3 0 = true ∧
    sliceDstSizeNat 8 3 0 (1 * 3) ≠ 8 + 1 * 3 := by
  decide

/-- Negative control 2: `specAlignedPlusShiftedMulMaskZero.check` rejects
out-of-range shift (`sh = 64` at `w = 64`, isolated on a variant arena whose
shift literal is `64` and mask literals are `maskW 64`) and unsafe `trapAlways`
inputs. -/
theorem specAlignedPlusShiftedMulMaskZero_fail_closed_neg :
    specAlignedPlusShiftedMulMaskZero.check
      (idxTrieSet
        (idxTrieSet
          (idxTrieSet dynPadFullArena 3
            { op := CoreOp.lit 64 (maskW 64), args := [] })
          6 { op := CoreOp.lit 64 64, args := [] })
        10 { op := CoreOp.lit 64 (maskW 64), args := [] })
      .leaf .leaf 11 12
      { w := 64, imm0 := 64, n0 := 12 } = false ∧
    specAlignedPlusShiftedMulMaskZero.check
      (idxTrieSet dynPadFullArena 0
        { op := CoreOp.trapAlways 64 0, args := [] })
      .leaf .leaf 11 12
      { w := 64, imm0 := 3, n0 := 12 } = false := by
  decide

end Anneal.Backend.Core.ZerocopyDynamicPadding

end
