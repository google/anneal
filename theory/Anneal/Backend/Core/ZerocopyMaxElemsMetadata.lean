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
# `max_elems_for_bytes`, `metadata_for_exact_size`, & Suffix-Start Alignment
# (`Anneal.Backend.Core.ZerocopyMaxElemsMetadata`)

Zero-TCB (`0` `trusted/` edits) Pass-1 verification proving unbounded
`[hand-transcribed model]` `Nat` theorems matching four `google/zerocopy`
(`491825bcdbd10e1357c10658819c148da26a9cdd`) layout contracts/harnesses
(`zerocopy/src/layout.rs:827-859`, `1560-1599`, `4702-4741`), plus a
standalone constant-mask `OpenRulePack` extension (`ruleId := 39`):

1. **Unbounded `[hand-transcribed model]` `zerocopy/src/layout.rs` Arithmetic
   & Maximality Proofs (Section 1):**
   Models the four pure `Nat` contracts/harnesses directly (not captured Rust
   MIR; linking the hand-transcribed models to captured `layout.rs` MIR remains
   separate):
   - `max_elems_for_bytes_exact` (`layout.rs:827-859`): across all widths `w`,
     `bytes < 2^w`, and `0 < elemSize < 2^w`, proves `(elems, used) =
     (bytes / elemSize, elems * elemSize)` never overflows `2^w` (justifying
     `const_unreachable!()` at `layout.rs:856`), satisfies `used ≤ bytes`,
     `bytes - used < elemSize`, `bytes < used + elemSize`, and maximizes
     element count (`∀ k, k * elemSize ≤ bytes ↔ k ≤ elems`).
   - `metadata_for_exact_size_maximal` (`layout.rs:1560-1599`): given
     `0 < elemSize` and a monotone object-size function `objSize` with exact
     upper-bound capacity `maxBytes` (`∀ t, t ≤ maxBytes ↔ objSize t ≤ size`),
     proves that `elems = maxBytes / elemSize` is the unique largest metadata
     achieving exact size `size` (`objSize (elems * elemSize) = size` iff some
     `e` achieves `size`, and every such `e` satisfies `e ≤ elems`).
   - `aligned_suffix_end_and_size_imply_aligned_start`
     (`layout.rs:4702-4721`): if `addr + bytesLen < 2^w`, both `addr +
     bytesLen` and `objectSize` are aligned to `2^sh`, and `objectSize ≤
     bytesLen`, then `objectStart = addr + (bytesLen - objectSize)` satisfies
     `objectStart < 2^w` (justifying `unreachable!()` at `layout.rs:4719`) and
     `objectStart &&& (2^sh - 1) = 0`.
   - `size_formula_bounds_size_offset` (`layout.rs:4726-4741`): for
     `sizeOffset = (sizeBase &&& !(2^sh - 1)) ||| sizePhase` with
     `sizePhase < 2^sh`, proves `sizeOffset + trailingSize ≤ sizeBase +
     roundUp(sizePhase + trailingSize, 2^sh)` (justifying `unreachable!()` at
     `layout.rs:4738` whenever the complete object size fits in `2^w`).
2. **Standalone Constant-Mask Suffix-Alignment Rule (`specSubAlignedMaskZero`,
   `ruleId := 39`, `.refines`, Section 2):**
   Extends `coreFreezeRuleSpecs` in userland: for safe `x, y` and `sh < w`,
   `(((x &_w !(2^sh - 1)) -_w (y &_w !(2^sh - 1))) &_w (2^sh - 1)) ⊑ 0`.
   Proved sound and oracle-preserving (`maxElemsRuleSpecs`,
   `ext_mir_capture_refines_gate`).
   **First-customer gap:** `ruleId := 39` requires literal masks `lit(2^sh - 1)`
   on both operands and cannot fire directly on verbatim runtime-alignment
   `validate_cast_and_convert_metadata` MIR (where alignment masks come from
   `Sub(align, 1)` rather than literals); matching the verbatim body requires a
   runtime power-of-two mask rule plus `rustc-capture`.
3. **Standalone Synthetic `Trusted.MirAst.Body` Canary (Section 3):**
   `[synthetic model]` Lowers standalone synthetic straight-line MIR
   `anneal::synthetic::suffix_start_aligned_8` computing
   `(((end & !7) - (obj_size & !7)) & 7)` via `lowerMirBodyToCore .isize` to
   exercise `ruleId := 39` under `Anneal.MirWp.Returns ... 0`. It does not
   represent verbatim `DstLayout::metadata_for_exact_size` or
   `validate_cast_and_convert_metadata` MIR.
4. **Fail-Closed Negative Controls (Section 4):**
   - Unaligned `objectSize = 5` with aligned `end = 16` at `align = 8` leaves
     `objectStart = 11` unaligned (`11 &&& 7 = 3 ≠ 0`).
   - `specSubAlignedMaskZero.check` rejects unsafe `trapAlways` inputs and
     out-of-range shift `sh = 64` at `w = 64`.
-/

namespace Anneal.Backend.Core.ZerocopyMaxElemsMetadata

open Trusted.MirAst Trusted.MirSemantics Anneal.InitLemmas Anneal.NatBitwise
open Anneal.PTree Anneal.MirWp Anneal.Backend Anneal.Backend.Core
open Anneal.Backend.Core.ZerocopyRoundDown Anneal.PureLift

@[expose] def zmeUsizeConst (n : Nat) : Operand :=
  .constant { ty := .int .isize false, lit := .scalar (BitVec.ofNat 128 n) }

/-! ## 1. `max_elems_for_bytes`, `metadata_for_exact_size`, & Suffix Proofs -/

/-- Pure model of `max_elems_for_bytes` (`zerocopy/src/layout.rs:844-859`). -/
@[expose] def maxElemsForBytesModel (bytes elemSize : Nat) : Nat × Nat :=
  let elems := Nat.div bytes elemSize
  (elems, elems * elemSize)

/-- Exact power-of-two round-up to the least multiple of `2^sh` at or above
`x`. -/
@[expose] def zmeRoundUp (x sh : Nat) : Nat :=
  match Nat.beq (Nat.mod x (pow2W sh)) 0 with
  | true => x
  | false => x + (pow2W sh - Nat.mod x (pow2W sh))

/-- **`max_elems_for_bytes` Kani Contract & Maximality
(`zerocopy/src/layout.rs:827-859`):**
For every `bytes < 2^w` and `0 < elemSize`, `(elems, used) =
maxElemsForBytesModel bytes elemSize` satisfies:
`(1) used < 2^w` (checked multiplication cannot overflow),
`(2) used ≤ bytes`,
`(3) bytes - used < elemSize`,
`(4) bytes < used + elemSize`, and
`(5) ∀ k, k * elemSize ≤ bytes ↔ k ≤ elems`. -/
theorem max_elems_for_bytes_exact {w bytes elemSize : Nat}
    (hBytes : bytes < pow2W w) (hElemPos : 0 < elemSize) :
    let res := maxElemsForBytesModel bytes elemSize
    res.2 < pow2W w ∧
    res.2 ≤ bytes ∧
    bytes - res.2 < elemSize ∧
    bytes < res.2 + elemSize ∧
    (∀ k : Nat, k * elemSize ≤ bytes ↔ k ≤ res.1) := by
  intro res
  have hDiv := nat_div_add_mod bytes elemSize
  rw [Nat.mul_comm] at hDiv
  have hUsedLe : res.2 ≤ bytes := by
    dsimp only [res, maxElemsForBytesModel]
    have hLe : Nat.div bytes elemSize * elemSize ≤
        Nat.div bytes elemSize * elemSize + Nat.mod bytes elemSize :=
      Nat.le_add_right _ _
    rw [hDiv] at hLe
    exact hLe
  have hUsedLtW : res.2 < pow2W w := Nat.lt_of_le_of_lt hUsedLe hBytes
  have hSubEq : bytes - res.2 = Nat.mod bytes elemSize := by
    dsimp only [res, maxElemsForBytesModel]
    have h1 := congrArg (fun z => z - Nat.div bytes elemSize * elemSize) hDiv
    rw [Nat.add_comm (Nat.div bytes elemSize * elemSize) _,
        Nat.add_sub_cancel] at h1
    exact h1.symm
  have hModLt : Nat.mod bytes elemSize < elemSize := nat_mod_lt bytes hElemPos
  have hRemLt : bytes - res.2 < elemSize := by rw [hSubEq]; exact hModLt
  have hNextGt : bytes < res.2 + elemSize := by
    dsimp only [res, maxElemsForBytesModel]
    have hLt := Nat.add_lt_add_left hModLt (Nat.div bytes elemSize * elemSize)
    rw [hDiv] at hLt
    exact hLt
  have hMax : ∀ k : Nat, k * elemSize ≤ bytes ↔ k ≤ res.1 := by
    intro k
    dsimp only [res, maxElemsForBytesModel]
    constructor
    · intro hLe
      cases Nat.lt_or_ge (Nat.div bytes elemSize) k with
      | inr h => exact h
      | inl hGt =>
        have hStep : Nat.div bytes elemSize + 1 ≤ k := hGt
        have hMul := Nat.mul_le_mul_right elemSize hStep
        rw [Nat.add_mul, Nat.one_mul] at hMul
        have hContra : bytes < k * elemSize := Nat.lt_of_lt_of_le hNextGt hMul
        exact False.elim (Nat.not_lt_of_ge hLe hContra)
    · intro hKLe
      exact Nat.le_trans (Nat.mul_le_mul_right elemSize hKLe) hUsedLe
  exact ⟨hUsedLtW, hUsedLe, hRemLt, hNextGt, hMax⟩

/-- **`DstLayout::metadata_for_exact_size` Maximality & Completeness
(`zerocopy/src/layout.rs:1560-1599`):**
Given `0 < elemSize`, a monotone object-size function `objSize : Nat → Nat`,
and an exact trailing-byte capacity `maxBytes` characterizing
`t ≤ maxBytes ↔ objSize t ≤ targetSize`, let `elems = maxBytes / elemSize`.
Then:
1. If `objSize (elems * elemSize) = targetSize`, then `elems` is the largest
   element count with exact size `targetSize`
   (`∀ e, objSize (e * elemSize) = targetSize → e ≤ elems`).
2. If `objSize (elems * elemSize) ≠ targetSize`, then no `e : Nat` satisfies
   `objSize (e * elemSize) = targetSize`. -/
theorem metadata_for_exact_size_maximal
    {objSize : Nat → Nat} {elemSize maxBytes targetSize : Nat}
    (hElemPos : 0 < elemSize)
    (hMono : ∀ a b, a ≤ b → objSize a ≤ objSize b)
    (hCap : ∀ t, t ≤ maxBytes ↔ objSize t ≤ targetSize) :
    let elems := Nat.div maxBytes elemSize
    (objSize (elems * elemSize) = targetSize →
      ∀ e : Nat, objSize (e * elemSize) = targetSize → e ≤ elems) ∧
    (objSize (elems * elemSize) ≠ targetSize →
      ∀ e : Nat, objSize (e * elemSize) ≠ targetSize) := by
  intro elems
  have hDiv := nat_div_add_mod maxBytes elemSize
  rw [Nat.mul_comm] at hDiv
  have hUsedLe : elems * elemSize ≤ maxBytes := by
    dsimp only [elems]
    have hLe : Nat.div maxBytes elemSize * elemSize ≤
        Nat.div maxBytes elemSize * elemSize + Nat.mod maxBytes elemSize :=
      Nat.le_add_right _ _
    rw [hDiv] at hLe
    exact hLe
  have hNextGt : maxBytes < elems * elemSize + elemSize := by
    dsimp only [elems]
    have hModLt := nat_mod_lt maxBytes hElemPos
    have hLt :=
      Nat.add_lt_add_left hModLt (Nat.div maxBytes elemSize * elemSize)
    rw [hDiv] at hLt
    exact hLt
  have hBound : ∀ e : Nat, objSize (e * elemSize) ≤ targetSize → e ≤ elems := by
    intro e hFit
    have hProdLe : e * elemSize ≤ maxBytes := (hCap (e * elemSize)).mpr hFit
    cases Nat.lt_or_ge elems e with
    | inr h => exact h
    | inl hGt =>
      have hStep : elems + 1 ≤ e := hGt
      have hMul := Nat.mul_le_mul_right elemSize hStep
      rw [Nat.add_mul, Nat.one_mul] at hMul
      have hContra : maxBytes < e * elemSize := Nat.lt_of_lt_of_le hNextGt hMul
      exact False.elim (Nat.not_lt_of_ge hProdLe hContra)
  constructor
  · intro _ e hEq
    exact hBound e (Nat.le_of_eq hEq)
  · intro hNe e hEq
    have hEle : e ≤ elems := hBound e (Nat.le_of_eq hEq)
    have hSizeGe : targetSize ≤ objSize (elems * elemSize) := by
      rw [← hEq]
      exact hMono _ _ (Nat.mul_le_mul_right elemSize hEle)
    have hSizeLe : objSize (elems * elemSize) ≤ targetSize :=
      (hCap (elems * elemSize)).mp hUsedLe
    exact hNe (Nat.le_antisymm hSizeLe hSizeGe)

private theorem zme_mod_eq_zero_iff {a m : Nat} :
    Nat.mod a m = 0 ↔ a = Nat.div a m * m := by
  constructor
  · intro h0
    have hDiv := nat_div_add_mod a m
    rw [h0, Nat.add_zero, Nat.mul_comm] at hDiv
    exact hDiv.symm
  · intro hEq
    rw [hEq]
    exact nat_mul_mod_left (Nat.div a m) m

private theorem zme_sub_aligned_mod_zero {a b m : Nat}
    (ha : Nat.mod a m = 0) (hb : Nat.mod b m = 0) :
    Nat.mod (a - b) m = 0 := by
  have hA := (zme_mod_eq_zero_iff (a := a) (m := m)).mp ha
  have hB := (zme_mod_eq_zero_iff (a := b) (m := m)).mp hb
  have hSub : a - b = (Nat.div a m - Nat.div b m) * m := by
    rw [Nat.sub_mul, ← hA, ← hB]
  rw [hSub]
  exact nat_mul_mod_left _ _

/-- **`prove_aligned_suffix_end_and_size_imply_aligned_start`
(`zerocopy/src/layout.rs:4702-4721`):**
If `addr + bytesLen < 2^w`, both `addr + bytesLen` and `objectSize` are aligned
to `2^sh`, and `objectSize ≤ bytesLen`, then
`objectStart = addr + (bytesLen - objectSize)` satisfies:
`(1) objectStart < 2^w` (checked addition cannot overflow),
`(2) objectStart % 2^sh = 0`, and
`(3) objectStart &&& (2^sh - 1) = 0`. -/
theorem aligned_suffix_end_and_size_imply_aligned_start
    {w sh addr bytesLen objectSize : Nat}
    (hEndLt : addr + bytesLen < pow2W w)
    (hEndAligned : Nat.land (addr + bytesLen) (pow2W sh - 1) = 0)
    (hSizeAligned : Nat.land objectSize (pow2W sh - 1) = 0)
    (hSizeLe : objectSize ≤ bytesLen) :
    let splitAt := bytesLen - objectSize
    let objectStart := addr + splitAt
    objectStart < pow2W w ∧
    Nat.mod objectStart (pow2W sh) = 0 ∧
    Nat.land objectStart (pow2W sh - 1) = 0 := by
  intro splitAt objectStart
  have hStartLt : objectStart < pow2W w :=
    Nat.lt_of_le_of_lt (Nat.add_le_add_left (Nat.sub_le _ _) addr) hEndLt
  have hStartEq : objectStart = (addr + bytesLen) - objectSize := by
    dsimp only [objectStart, splitAt]
    exact (Nat.add_sub_assoc hSizeLe addr).symm
  have hEndMod : Nat.mod (addr + bytesLen) (pow2W sh) = 0 := by
    have hEq := Anneal.NatBitwise.land_two_pow_sub_one_eq_mod
      (addr + bytesLen) sh
    change Nat.mod (addr + bytesLen) (Nat.pow 2 sh) = 0
    rw [← hEq]
    exact hEndAligned
  have hSizeMod : Nat.mod objectSize (pow2W sh) = 0 := by
    have hEq := Anneal.NatBitwise.land_two_pow_sub_one_eq_mod objectSize sh
    change Nat.mod objectSize (Nat.pow 2 sh) = 0
    rw [← hEq]
    exact hSizeAligned
  have hStartMod : Nat.mod objectStart (pow2W sh) = 0 := by
    rw [hStartEq]
    exact zme_sub_aligned_mod_zero hEndMod hSizeMod
  have hStartLand : Nat.land objectStart (pow2W sh - 1) = 0 := by
    have hEq := Anneal.NatBitwise.land_two_pow_sub_one_eq_mod objectStart sh
    change Nat.land objectStart (Nat.pow 2 sh - 1) = 0
    rw [hEq]
    exact hStartMod
  exact ⟨hStartLt, hStartMod, hStartLand⟩

private theorem zme_mul_pow2_testBit_lt {k sh i : Nat} (hi : i < sh) :
    Nat.testBit (k * pow2W sh) i = false := by
  change Nat.testBit (k * HPow.hPow (2 : Nat) sh) i = false
  rw [← Nat.shiftLeft_eq]
  change Nat.testBit (Nat.shiftLeft k sh) i = false
  rw [testBit_shiftLeft, decide_eq_false (Nat.not_le_of_gt hi),
      Bool.false_and]

private theorem zme_roundUp_ge (x sh : Nat) : x ≤ zmeRoundUp x sh := by
  dsimp only [zmeRoundUp]
  cases Nat.beq (Nat.mod x (pow2W sh)) 0 with
  | true => exact Nat.le_refl x
  | false => exact Nat.le_add_right x _

/-- **`prove_size_formula_bounds_size_offset`
(`zerocopy/src/layout.rs:4726-4741`):**
For `sizeOffset = (sizeBase &&& !(2^sh - 1)) ||| sizePhase` (`layout.rs:233`)
with `sh < w`, `sizeBase < 2^w`, and `sizePhase < 2^sh`, proves
`sizeOffset + trailingSize ≤ sizeBase + zmeRoundUp (sizePhase + trailingSize)
sh` (hence `sizeOffset.checked_add(trailingSize)` cannot overflow whenever the
complete object size fits in `2^w`). -/
theorem size_formula_bounds_size_offset
    {w sh sizeBase sizePhase trailingSize : Nat}
    (hSh : sh < w)
    (hBase : sizeBase < pow2W w)
    (hPhase : sizePhase < pow2W sh) :
    let alignedBase := Nat.land sizeBase (maskW w - (pow2W sh - 1))
    let sizeOffset := Nat.lor alignedBase sizePhase
    sizeOffset + trailingSize ≤
      sizeBase + zmeRoundUp (sizePhase + trailingSize) sh := by
  intro alignedBase sizeOffset
  have hK := round_down_kani_contract_exact hSh hBase
  have hAlignedLe : alignedBase ≤ sizeBase := hK.1
  have hAlignedMod : Nat.mod alignedBase (pow2W sh) = 0 := hK.2.1
  have hDisj : Nat.land alignedBase sizePhase = 0 := by
    have hA := (zme_mod_eq_zero_iff (m := pow2W sh)).mp hAlignedMod
    apply eq_of_testBit_eq
    intro i
    rw [testBit_land, zero_testBit]
    cases Nat.lt_or_ge i sh with
    | inl hLt =>
      rw [hA, zme_mul_pow2_testBit_lt hLt, Bool.false_and]
    | inr hGe =>
      have hpPow : sizePhase < Nat.pow 2 i :=
        Nat.lt_of_lt_of_le hPhase (nat_two_pow_le_of_le hGe)
      rw [testBit_eq_false_of_lt hpPow, Bool.and_false]
  have hOffsetEq : sizeOffset = alignedBase + sizePhase := by
    have h := Anneal.NatBitwise.lor_add_land alignedBase sizePhase
    rw [hDisj, Nat.add_zero] at h
    exact h
  rw [hOffsetEq, Nat.add_assoc]
  exact Nat.add_le_add hAlignedLe (zme_roundUp_ge (sizePhase + trailingSize) sh)

/-- Concrete non-vacuity witnesses for `maxElemsForBytesModel`. -/
theorem max_elems_concrete_canaries :
    maxElemsForBytesModel 23 6 = (3, 18) ∧
    maxElemsForBytesModel 24 6 = (4, 24) ∧
    maxElemsForBytesModel 5 6 = (0, 0) := by
  decide

/-! ## 2. Userland Rule `specSubAlignedMaskZero` (`ruleId := 39`) -/

private theorem zme_mod_wordW_of_le {w sh a : Nat} (hSh : sh ≤ w) :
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

private theorem zme_sub_aligned_mask_zero {w sh x y : Nat} (hSh : sh < w) :
    Nat.land
      (wordW w
        (Nat.land (wordW w x) (wordW w (maskW w - wordW w (pow2W sh - 1))) +
          pow2W w -
          Nat.land (wordW w y) (wordW w (maskW w - wordW w (pow2W sh - 1)))))
      (wordW w (pow2W sh - 1)) = 0 := by
  have hShLe : sh ≤ w := Nat.le_of_lt hSh
  have hLowLt : pow2W sh - 1 < pow2W w :=
    Nat.lt_of_lt_of_le (Nat.sub_lt (pow2W_pos sh) (by decide))
      (nat_two_pow_le_of_le hShLe)
  have hHiLt : maskW w - (pow2W sh - 1) < pow2W w :=
    Nat.lt_of_le_of_lt (Nat.sub_le _ _)
      (Nat.sub_lt (pow2W_pos w) (by decide))
  rw [wordW_of_lt hLowLt, wordW_of_lt hHiLt]
  let a := Nat.land (wordW w x) (maskW w - (pow2W sh - 1))
  let b := Nat.land (wordW w y) (maskW w - (pow2W sh - 1))
  have hModEq :
      Nat.land (wordW w (a + pow2W w - b)) (pow2W sh - 1) =
        Nat.mod (wordW w (a + pow2W w - b)) (pow2W sh) :=
    Anneal.NatBitwise.land_two_pow_sub_one_eq_mod _ sh
  rw [hModEq, zme_mod_wordW_of_le hShLe]
  have hAMod : Nat.mod a (pow2W sh) = 0 :=
    (round_down_kani_contract_exact hSh (wordW_lt w x)).2.1
  have hBMod : Nat.mod b (pow2W sh) = 0 :=
    (round_down_kani_contract_exact hSh (wordW_lt w y)).2.1
  have hSplit : pow2W w = pow2W (w - sh) * pow2W sh := by
    have hSum : (w - sh) + sh = w := Nat.sub_add_cancel hShLe
    have hPow := nat_pow_add 2 (w - sh) sh
    rw [hSum] at hPow
    exact hPow
  have hWMod : Nat.mod (pow2W w) (pow2W sh) = 0 := by
    rw [hSplit]
    exact nat_mul_mod_left _ _
  have hAM := (zme_mod_eq_zero_iff (m := pow2W sh)).mp hAMod
  have hWM := (zme_mod_eq_zero_iff (m := pow2W sh)).mp hWMod
  have hAPosMod : Nat.mod (a + pow2W w) (pow2W sh) = 0 := by
    rw [hAM, hWM, ← Nat.add_mul]
    exact nat_mul_mod_left _ _
  exact zme_sub_aligned_mod_zero hAPosMod hBMod

private theorem zme_resolveFreezeOp_eq_of_nonFreeze (envFrz : Nat → Nat)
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

private theorem zme_checkCoreLit_resolve (envFrz : Nat → Nat)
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
        rw [zme_resolveFreezeOp_eq_of_nonFreeze envFrz d.op hNf, hTw]
        exact h

private theorem zme_getCoreBinOp_resolve (envFrz : Nat → Nat)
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

private theorem zme_checkNodeSafeOneStep_resolve (envFrz : Nat → Nat)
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

private theorem zme_isKnownSafe_resolve (envFrz : Nat → Nat)
    (arena : IdxTrie CoreNode) (safe : IdxTrie Nat) (nid : Nat)
    (h : isKnownSafe arena safe nid = true) :
    isKnownSafe (resolveFreezeArena envFrz arena) safe nid = true := by
  dsimp only [isKnownSafe] at h
  dsimp only [isKnownSafe]
  cases hS : idxTrieGet safe nid with
  | none =>
    rw [hS] at h
    rw [zme_checkNodeSafeOneStep_resolve]
    exact h
  | some st =>
    rw [hS] at h
    dsimp only at h
    dsimp only
    cases hEq : Nat.beq st nid with
    | true => rfl
    | false =>
      rw [hEq] at h
      rw [zme_checkNodeSafeOneStep_resolve]
      exact h

/-- Check whether `nid` is `BitAnd safeX (BitNot (Lit (2^sh - 1)))` at width
`w`. -/
@[expose] def checkSafeHiMasked (arena : IdxTrie CoreNode)
    (safe : IdxTrie Nat) (nid w sh : Nat) : Bool :=
  match getCoreBinOp arena nid with
  | some (op, xNode, invNode) =>
    CoreOp.beq op (CoreOp.land w) &&
    isKnownSafe arena safe xNode &&
    match getCoreUnOp arena invNode with
    | some (opNot, mNode) =>
      CoreOp.beq opNot (CoreOp.bitNot w) &&
      checkCoreLit arena mNode w (pow2W sh - 1)
    | none => false
  | none => false

private theorem zme_checkSafeHiMasked_resolve (envFrz : Nat → Nat)
    (arena : IdxTrie CoreNode) (safe : IdxTrie Nat) (nid w sh : Nat)
    (h : checkSafeHiMasked arena safe nid w sh = true) :
    checkSafeHiMasked (resolveFreezeArena envFrz arena) safe nid w sh =
      true := by
  dsimp only [checkSafeHiMasked] at h
  dsimp only [checkSafeHiMasked]
  rw [zme_getCoreBinOp_resolve]
  cases hB : getCoreBinOp arena nid with
  | none => rw [hB] at h; nomatch h
  | some p =>
    cases p with
    | mk op q =>
      cases q with
      | mk xNode invNode =>
        rw [hB] at h
        dsimp only at h
        dsimp only
        have hInvPart := bool_and_right h
        have hPre := bool_and_left h
        have hSafe := bool_and_right hPre
        have hOp := coreOp_eq_of_beq (bool_and_left hPre)
        rw [hOp, zme_resolveFreezeOp_eq_of_nonFreeze envFrz (CoreOp.land w) rfl,
            coreOp_beq_refl,
            zme_isKnownSafe_resolve envFrz arena safe xNode hSafe,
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
                have hOpNot := coreOp_eq_of_beq (bool_and_left hInvPart)
                have hMLit := bool_and_right hInvPart
                have hLitRes :=
                  zme_checkCoreLit_resolve envFrz arena u0 w
                    (pow2W sh - 1) hMLit
                dsimp only [resolveFreezeArena] at hLitRes
                rw [hOpNot,
                    zme_resolveFreezeOp_eq_of_nonFreeze envFrz
                      (CoreOp.bitNot w) rfl,
                    coreOp_beq_refl, hLitRes]
                rfl

/-- **Aligned-Difference Mask Annihilation (`ruleId := 39`, `.refines`):**
For safe `x, y` and `sh < w`,
`(((x &_w !(2^sh - 1)) -_w (y &_w !(2^sh - 1))) &_w (2^sh - 1)) ⊑ 0`.
Witness: `w = width`, `imm0 = sh`, `n0 = zeroLitNode`. -/
@[expose] def specSubAlignedMaskZero : OpenRuleSpec CoreRuleWitness where
  ruleId := 39
  polarity := .refines
  check := fun arena _ safe lhs rhs cw =>
    Nat.blt cw.imm0 cw.w &&
    checkCoreLit arena cw.n0 cw.w 0 &&
    Nat.beq rhs cw.n0 &&
    match getCoreBinOp arena lhs with
    | some (opOut, diffNode, maskNode) =>
      CoreOp.beq opOut (CoreOp.land cw.w) &&
      checkCoreLit arena maskNode cw.w (pow2W cw.imm0 - 1) &&
      match getCoreBinOp arena diffNode with
      | some (opSub, aNode, bNode) =>
        CoreOp.beq opSub (CoreOp.subWrap cw.w) &&
        checkSafeHiMasked arena safe aNode cw.w cw.imm0 &&
        checkSafeHiMasked arena safe bNode cw.w cw.imm0
      | none => false
    | none => false

private theorem zme_eval_safeHiMasked (env : Nat → Nat)
    (arena : IdxTrie CoreNode) (safe : IdxTrie Nat)
    (hSafe : SafeTrieHolds env arena safe)
    (nid w sh : Nat) (h : checkSafeHiMasked arena safe nid w sh = true) :
    match evalCoreNode env arena nid with
    | .ok v =>
      ∃ x, v = Nat.land (wordW w x)
        (wordW w (maskW w - wordW w (pow2W sh - 1)))
    | .poison => True
    | .trap _ => False
    | .immediateUB => False := by
  dsimp only [checkSafeHiMasked] at h
  cases hB : getCoreBinOp arena nid with
  | none => rw [hB] at h; nomatch h
  | some p =>
    cases p with
    | mk op q =>
      cases q with
      | mk xNode invNode =>
        rw [hB] at h
        dsimp only at h
        have hInvPart := bool_and_right h
        have hPre := bool_and_left h
        have hXSafe := isKnownSafe_sound env arena hSafe (bool_and_right hPre)
        have hOp := coreOp_eq_of_beq (bool_and_left hPre)
        cases hInv : getCoreUnOp arena invNode with
        | none => rw [hInv] at hInvPart; nomatch hInvPart
        | some pInv =>
          cases pInv with
          | mk opNot mNode =>
            rw [hInv] at hInvPart
            dsimp only at hInvPart
            have hOpNot := coreOp_eq_of_beq (bool_and_left hInvPart)
            have hMEv := checkCoreLit_eval env arena (bool_and_right hInvPart)
            rw [getCoreBinOp_eval env arena hB, hOp,
                getCoreUnOp_eval env arena hInv, hOpNot, hMEv]
            cases hX : evalCoreNode env arena xNode with
            | trap _ => rw [hX] at hXSafe; exact False.elim hXSafe
            | immediateUB => rw [hX] at hXSafe; exact False.elim hXSafe
            | poison => exact True.intro
            | ok xv =>
              dsimp only [evalCoreOp, CoreOp.land, CoreOp.bitNot, evalBitOpW,
                withArg1, withArg2, evalUnaryW, evalBinaryW, ValOutcome.seq2,
                ValOutcome.bind]
              rw [wordW_idem]
              exact ⟨xv, rfl⟩

theorem specSubAlignedMaskZero_sound :
    OpenRuleSound CoreRuleWitness specSubAlignedMaskZero := by
  intro env arena _ safe lhs rhs cw _ hSafe hChk
  dsimp only [specSubAlignedMaskZero] at hChk
  have hLhsPart := bool_and_right hChk
  have c2 := bool_and_left hChk
  have hRhsEq := nat_eq_of_beq (bool_and_right c2)
  have c1 := bool_and_left c2
  have hLit0 := checkCoreLit_eval env arena (bool_and_right c1)
  have hShLt := (nat_blt_iff cw.imm0 cw.w).1 (bool_and_left c1)
  dsimp only [specSubAlignedMaskZero, ValOutcome.evalRel]
  rw [hRhsEq, hLit0]
  cases hOut : getCoreBinOp arena lhs with
  | none => rw [hOut] at hLhsPart; nomatch hLhsPart
  | some pOut =>
    cases pOut with
    | mk opOut qOut =>
      cases qOut with
      | mk diffNode maskNode =>
        rw [hOut] at hLhsPart
        dsimp only at hLhsPart
        have hDiffPart := bool_and_right hLhsPart
        have hOutPre := bool_and_left hLhsPart
        have hMaskEv := checkCoreLit_eval env arena (bool_and_right hOutPre)
        have hOpOut := coreOp_eq_of_beq (bool_and_left hOutPre)
        cases hDiff : getCoreBinOp arena diffNode with
        | none => rw [hDiff] at hDiffPart; nomatch hDiffPart
        | some pDiff =>
          cases pDiff with
          | mk opSub qDiff =>
            cases qDiff with
            | mk aNode bNode =>
              rw [hDiff] at hDiffPart
              dsimp only at hDiffPart
              have hBChk := bool_and_right hDiffPart
              have hSubPre := bool_and_left hDiffPart
              have hAChk := bool_and_right hSubPre
              have hOpSub := coreOp_eq_of_beq (bool_and_left hSubPre)
              have hAEv := zme_eval_safeHiMasked env arena safe hSafe aNode
                cw.w cw.imm0 hAChk
              have hBEv := zme_eval_safeHiMasked env arena safe hSafe bNode
                cw.w cw.imm0 hBChk
              rw [getCoreBinOp_eval env arena hOut, hOpOut, hMaskEv,
                  getCoreBinOp_eval env arena hDiff, hOpSub]
              cases hA : evalCoreNode env arena aNode with
              | trap _ => rw [hA] at hAEv; exact False.elim hAEv
              | immediateUB => rw [hA] at hAEv; exact False.elim hAEv
              | poison =>
                cases hB : evalCoreNode env arena bNode with
                | trap _ => rw [hB] at hBEv; exact False.elim hBEv
                | immediateUB => rw [hB] at hBEv; exact False.elim hBEv
                | poison => exact True.intro
                | ok _ => exact True.intro
              | ok av =>
                rw [hA] at hAEv
                cases hAEv with
                | intro xv hAvEq =>
                  cases hB : evalCoreNode env arena bNode with
                  | trap _ => rw [hB] at hBEv; exact False.elim hBEv
                  | immediateUB => rw [hB] at hBEv; exact False.elim hBEv
                  | poison => exact True.intro
                  | ok bv =>
                    rw [hB] at hBEv
                    cases hBEv with
                    | intro yv hBvEq =>
                      dsimp only [evalCoreOp, CoreOp.land, CoreOp.subWrap,
                        evalBitOpW, evalArithAtomW, withArg2, evalBinaryW,
                        ValOutcome.seq2, ValOutcome.bind, ValOutcome.Refines]
                      have hAvLt : av < pow2W cw.w := by
                        rw [hAvEq]
                        exact Nat.lt_of_le_of_lt
                          (Anneal.NatBitwise.land_le_right _ _)
                          (wordW_lt cw.w _)
                      have hBvLt : bv < pow2W cw.w := by
                        rw [hBvEq]
                        exact Nat.lt_of_le_of_lt
                          (Anneal.NatBitwise.land_le_right _ _)
                          (wordW_lt cw.w _)
                      rw [wordW_of_lt hAvLt, wordW_of_lt hBvLt]
                      repeat rw [wordW_idem]
                      rw [hAvEq, hBvEq]
                      have hZero :=
                        zme_sub_aligned_mask_zero (x := xv) (y := yv) hShLt
                      rw [Nat.add_comm (pow2W cw.w), hZero]
                      exact (wordW_of_lt (pow2W_pos cw.w)).symm

theorem specSubAlignedMaskZero_oraclePreserving :
    OraclePreservingSpec specSubAlignedMaskZero := by
  intro envFrz arena _ safe lhs rhs cw h
  dsimp only [specSubAlignedMaskZero] at h
  dsimp only [specSubAlignedMaskZero]
  have hLhsPart := bool_and_right h
  have c2 := bool_and_left h
  have hRhs := bool_and_right c2
  have c1 := bool_and_left c2
  have hLit0 := bool_and_right c1
  have hSh := bool_and_left c1
  rw [hSh, zme_checkCoreLit_resolve envFrz arena cw.n0 cw.w 0 hLit0, hRhs,
      Bool.true_and, Bool.true_and, Bool.true_and, zme_getCoreBinOp_resolve]
  cases hOut : getCoreBinOp arena lhs with
  | none => rw [hOut] at hLhsPart; nomatch hLhsPart
  | some pOut =>
    cases pOut with
    | mk opOut qOut =>
      cases qOut with
      | mk diffNode maskNode =>
        rw [hOut] at hLhsPart
        dsimp only at hLhsPart
        dsimp only
        have hDiffPart := bool_and_right hLhsPart
        have hOutPre := bool_and_left hLhsPart
        have hMask := bool_and_right hOutPre
        have hOpOut := coreOp_eq_of_beq (bool_and_left hOutPre)
        rw [hOpOut,
            zme_resolveFreezeOp_eq_of_nonFreeze envFrz (CoreOp.land cw.w) rfl,
            coreOp_beq_refl,
            zme_checkCoreLit_resolve envFrz arena maskNode cw.w
              (pow2W cw.imm0 - 1) hMask,
            Bool.true_and, Bool.true_and, zme_getCoreBinOp_resolve]
        cases hDiff : getCoreBinOp arena diffNode with
        | none => rw [hDiff] at hDiffPart; nomatch hDiffPart
        | some pDiff =>
          cases pDiff with
          | mk opSub qDiff =>
            cases qDiff with
            | mk aNode bNode =>
              rw [hDiff] at hDiffPart
              dsimp only at hDiffPart
              dsimp only
              have hBChk := bool_and_right hDiffPart
              have hSubPre := bool_and_left hDiffPart
              have hAChk := bool_and_right hSubPre
              have hOpSub := coreOp_eq_of_beq (bool_and_left hSubPre)
              rw [hOpSub,
                  zme_resolveFreezeOp_eq_of_nonFreeze envFrz
                    (CoreOp.subWrap cw.w) rfl,
                  coreOp_beq_refl,
                  zme_checkSafeHiMasked_resolve envFrz arena safe aNode cw.w
                    cw.imm0 hAChk,
                  zme_checkSafeHiMasked_resolve envFrz arena safe bNode cw.w
                    cw.imm0 hBChk]
              rfl

/-- Extended 26-rule pack prepending `specSubAlignedMaskZero`
(`ruleId := 39`) to `coreFreezeRuleSpecs`. -/
@[expose] def maxElemsRuleSpecs : List (OpenRuleSpec CoreRuleWitness) :=
  specSubAlignedMaskZero :: coreFreezeRuleSpecs

theorem maxElemsRuleSpecs_sound : OpenSpecsSound maxElemsRuleSpecs :=
  ⟨specSubAlignedMaskZero_sound, coreFreezeRulePack.sound⟩

theorem maxElemsRuleSpecs_oraclePreserving :
    AllOraclePreserving maxElemsRuleSpecs :=
  ⟨specSubAlignedMaskZero_oraclePreserving,
   coreFreezeRuleSpecs_oraclePreserving⟩

/-- End-to-end MIR capture `.refines` gate for `maxElemsRuleSpecs`. -/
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
`(((end_addr & !7) - (obj_size & !7)) & 7)` at 64-bit `usize` width
(`anneal::synthetic::suffix_start_aligned_8`):
- `_1 = end_addr`, `_2 = obj_size`. -/
@[expose] def suffixStartAlignedBody : Body :=
  let u := MirTy.int .isize false
  { argumentCount := 2
  , locals := [u, u, u, u, u, u, u, u]
  , identity := "anneal::synthetic::suffix_start_aligned_8"
  , basicBlocks :=
      [ { statements :=
            [ .assign ⟨3, []⟩ (.unaryOp .not (zmeUsizeConst 7))
            , .assign ⟨4, []⟩
                (.binaryOp .bitAnd (.copy ⟨1, []⟩) (.copy ⟨3, []⟩))
            , .assign ⟨5, []⟩
                (.binaryOp .bitAnd (.copy ⟨2, []⟩) (.move ⟨3, []⟩))
            , .assign ⟨6, []⟩
                (.binaryOp .sub (.move ⟨4, []⟩) (.move ⟨5, []⟩))
            , .assign ⟨0, []⟩
                (.binaryOp .bitAnd (.move ⟨6, []⟩) (zmeUsizeConst 7)) ]
        , terminator := .return_
        , cleanup := false } ] }

/-- Lowered `LoweredMirCore` of `suffixStartAlignedBody` (`retNode = 8`,
`nextId = 9`). -/
@[expose] def suffixStartLowered : LoweredMirCore :=
  match lowerMirBodyToCore .isize suffixStartAlignedBody with
  | some l => l
  | none => { width := 64, arena := .leaf, nextId := 0, retNode := 0 }

theorem suffixStartLowered_eq :
    lowerMirBodyToCore .isize suffixStartAlignedBody =
      some suffixStartLowered :=
  rfl

/-- Appends target literal `0` (`nid = 9`). -/
@[expose] def suffixStartOptNodes : List CoreNode :=
  [{ op := CoreOp.lit 64 0, args := [] }]

@[expose] def suffixStartFullArena : IdxTrie CoreNode :=
  extendArenaWithOpt suffixStartLowered suffixStartOptNodes

/-- Single-step certificate applying `specSubAlignedMaskZero`
(`ruleId := 39`) with `w = 64, imm0 = 3, n0 = 9`. -/
@[expose] def suffixStartSteps : BinSeq (Nat × OpenStep CoreRuleWitness) :=
  .single (0, .applyRule 39 8 9 { w := 64, imm0 := 3, n0 := 9 })

theorem suffixStart_refines_check :
    coreFreezeRuleSpecs.any (fun s => Nat.beq s.ruleId 39) = false ∧
    verifyOpenDagGoal maxElemsRuleSpecs suffixStartFullArena
      (buildCoreCtxTrie (certifiedFactList
        ([] : List (CertifiedPureLiftFact suffixStartFullArena
          (fun _ _ => True)))))
      suffixStartSteps suffixStartLowered.retNode 9 .refines = true := by
  decide

private theorem zme_node6_ok (env envFrz : Nat → Nat) :
    ∃ v, evalCoreNodeWithOracle env envFrz suffixStartFullArena 6 = .ok v := by
  have h4 :
      ∃ v, evalCoreNodeWithOracle env envFrz suffixStartFullArena 4 = .ok v :=
    ⟨_, rfl⟩
  have h5 :
      ∃ v, evalCoreNodeWithOracle env envFrz suffixStartFullArena 5 = .ok v :=
    ⟨_, rfl⟩
  cases h4 with
  | intro _ hv4 =>
    cases h5 with
    | intro _ hv5 =>
      rw [evalCoreNodeWithOracle_arity2 env envFrz suffixStartFullArena 6 4 5
        (CoreOp.subWrap 64) rfl (by decide) (by decide), hv4, hv5]
      exact ⟨_, rfl⟩

private theorem zme_allNodesOk (env envFrz : Nat → Nat) :
    AllNodesOkBelow env envFrz suffixStartFullArena
      suffixStartLowered.nextId
  | 0, _ => ⟨_, rfl⟩
  | 1, _ => ⟨_, rfl⟩
  | 2, _ => ⟨_, rfl⟩
  | 3, _ => ⟨_, rfl⟩
  | 4, _ => ⟨_, rfl⟩
  | 5, _ => ⟨_, rfl⟩
  | 6, _ => zme_node6_ok env envFrz
  | 7, _ => ⟨_, rfl⟩
  | 8, _ => by
    have h7 :
        ∃ v, evalCoreNodeWithOracle env envFrz suffixStartFullArena 7 = .ok v :=
      ⟨_, rfl⟩
    cases zme_node6_ok env envFrz with
    | intro _ hv6 =>
      cases h7 with
      | intro _ hv7 =>
        rw [evalCoreNodeWithOracle_arity2 env envFrz suffixStartFullArena 8 6 7
          (CoreOp.land 64) rfl (by decide) (by decide), hv6, hv7]
        exact ⟨_, rfl⟩
  | n + 9, h => False.elim (Nat.not_lt_of_ge (Nat.le_add_left 9 n) h)

/-- **End-to-End Synthetic MIR Proof (`suffixStartAlignedBody`):**
For every input environment `env`, lowering `suffixStartAlignedBody` via
`lowerMirBodyToCore .isize` certifies unconditional
`Anneal.MirWp.Returns ... 0` (difference of two 8-byte-aligned values is
8-byte-aligned). -/
theorem zc_mir_suffix_start_aligned_zero (env envFrz : Nat → Nat) :
    Anneal.MirWp.Returns suffixStartAlignedBody
      (mirScalarArgs .isize suffixStartAlignedBody.argumentCount env)
      (mirScalarOfNat .isize 0) :=
  ext_mir_capture_refines_gate maxElemsRuleSpecs
    maxElemsRuleSpecs_sound maxElemsRuleSpecs_oraclePreserving
    .isize suffixStartAlignedBody suffixStartLowered suffixStartOptNodes
    (fun _ _ => True) [] suffixStartSteps 9 suffixStartLowered_eq (by decide)
    suffixStart_refines_check.2 env envFrz True.intro
    (zme_allNodesOk env envFrz) rfl

/-! ## 4. Fail-Closed Negative Controls -/

/-- Negative control 1: unaligned `objectSize = 5` subtracted from aligned
`end = 16` at `align = 8` leaves `start = 11` unaligned (`11 &&& 7 = 3 ≠ 0`). -/
theorem zc_unaligned_size_suffix_start_not_aligned :
    Nat.land (16 - 5) 7 ≠ 0 := by
  decide

/-- Negative control 2: `specSubAlignedMaskZero.check` rejects out-of-range
shift (`sh = 64` at `w = 64`) and unsafe `trapAlways` inputs. -/
theorem specSubAlignedMaskZero_fail_closed_neg :
    specSubAlignedMaskZero.check suffixStartFullArena .leaf .leaf 8 9
      { w := 64, imm0 := 64, n0 := 9 } = false ∧
    specSubAlignedMaskZero.check
      (idxTrieSet suffixStartFullArena 0
        { op := CoreOp.trapAlways 64 0, args := [] })
      .leaf .leaf 8 9
      { w := 64, imm0 := 3, n0 := 9 } = false := by
  decide

end Anneal.Backend.Core.ZerocopyMaxElemsMetadata

end
