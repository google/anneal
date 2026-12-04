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
public import Init.SimpLemmas
public import Init.Data.Nat.Basic
public import Init.Data.Nat.Div.Basic
public import Init.Data.Int.Basic
public import Init.Data.BitVec.BasicAux
public import Init.Data.List.Basic
public import Anneal.Auto

public section

/-!
# Pass-1 Canaries for `Anneal.Auto` (`LinCert` + `BitVec.getMsbD`)

Non-bundled (`theory/bundle-manifest.json`-excluded, Pass-1-audited) canary
suite exercising `Anneal.Auto.LinCert` and `Anneal.BitVec.getMsbD` under
strictly `{propext}` (zero `Quot.sound`, zero `Classical.choice`, zero
`Lean.ofReduceBool`) on:

1. Four hand-restated arithmetic obligations modeled on `zerocopy` proofs
   (`05_layout_add_scaled_metadata`, `08_byte_slice_split_at_unchecked`, and
   `29_array_metadata_and_trailing_slice_bounds`; not auto-extracted from
   unmodified crate compilation).
2. Seven generalized systems-verification residual obligations covering linear
   offset/bounds arithmetic, saturating subtraction equivalence, modular
   alignment, signed integer range addition, and non-linear 64-bit `BitVec`
   `getMsbD` mask preservation.
3. Five extended `DivLemma` alignment and funext-free `BitVec` <->
   `Nat.testBit` bridge canaries (`16` canary theorems total across §§1-3).
-/

namespace Anneal.Auto.Canaries

open Anneal.InitLemmas
open Anneal.BitVec
open Anneal.Framework.StepWp
open Anneal.Auto.LinCert
open Anneal.Auto

/-! ## 1. Hand-Restated Obligations Modeled on `zerocopy` Proofs (`{propext}`) -/

/-- From `zerocopy/proofs/05_layout_add_scaled_metadata`:
`b + m * k < 2^64 → m * k < 2^64`. -/
theorem zc05_scaled_mul_lt (b m k : Nat) (hB : b + m * k < Nat.pow 2 64) :
    m * k < Nat.pow 2 64 := by
  refine nat_lt_of_not_le_farkas (fun hNeg => ?_)
  let env : Nat → Int := fun i =>
    match i with
    | 0 => Int.ofNat b
    | _ => Int.ofNat (m * k)
  have h0 : 0 ≤ (ILinExpr.var 0).eval env := int_nonneg_of_nat_zero_le b
  have h1 : 0 ≤ (ILinExpr.sub (.const (Int.ofNat (Nat.pow 2 64) - 1))
      (.add (.var 0) (.var 1))).eval env := by
    change 0 ≤ (Int.ofNat (Nat.pow 2 64) - 1) - (Int.ofNat b + Int.ofNat (m * k))
    rw [int_ofNat_add]
    exact int_nonneg_of_nat_lt_const hB
  have h2 : 0 ≤ (ILinExpr.sub (.var 1) (.const (Int.ofNat (Nat.pow 2 64)))).eval env := hNeg
  exact farkas_contradiction (env := env) (.cons h0 (.cons h1 (.cons h2 .nil)))
    (BoolCertCut.seal farkasCheck [
      (1, .var 0),
      (1, .sub (.const (18446744073709551616 - 1)) (.add (.var 0) (.var 1))),
      (1, .sub (.var 1) (.const 18446744073709551616))
    ] rfl)

/-- From `zerocopy/proofs/08_byte_slice_split_at_unchecked`:
`mid ≤ len → len < 2^64 → mid < 2^64`. -/
theorem zc08_split_mid_lt (mid len : Nat)
    (hLe : mid ≤ len) (hLen : len < Nat.pow 2 64) :
    mid < Nat.pow 2 64 := by
  refine nat_lt_of_not_le_farkas (fun hNeg => ?_)
  let env : Nat → Int := fun i =>
    match i with
    | 0 => Int.ofNat mid
    | _ => Int.ofNat len
  have h0 : 0 ≤ (ILinExpr.sub (.var 1) (.var 0)).eval env :=
    int_nonneg_of_nat_le hLe
  have h1 : 0 ≤ (ILinExpr.sub (.const (Int.ofNat (Nat.pow 2 64) - 1)) (.var 1)).eval env :=
    int_nonneg_of_nat_lt_const hLen
  have h2 : 0 ≤ (ILinExpr.sub (.var 0) (.const (Int.ofNat (Nat.pow 2 64)))).eval env := hNeg
  exact farkas_contradiction (env := env) (.cons h0 (.cons h1 (.cons h2 .nil)))
    (BoolCertCut.seal farkasCheck [
      (1, .sub (.var 1) (.var 0)),
      (1, .sub (.const (18446744073709551616 - 1)) (.var 1)),
      (1, .sub (.var 0) (.const 18446744073709551616))
    ] rfl)

/-- From `zerocopy/proofs/08_byte_slice_split_at_unchecked`:
`base + len ≤ total → mid ≤ len → (base + mid) + (len - mid) ≤ total`. -/
theorem zc08_split_total_bounds (base mid len total : Nat)
    (hOrig : base + len ≤ total) (hLe : mid ≤ len) :
    (base + mid) + (len - mid) ≤ total := by
  refine nat_le_of_not_lt_farkas (fun hNeg => ?_)
  let env : Nat → Int := fun i =>
    match i with
    | 0 => Int.ofNat base
    | 1 => Int.ofNat mid
    | 2 => Int.ofNat len
    | _ => Int.ofNat total
  have h0 : 0 ≤ (ILinExpr.sub (.var 3) (.add (.var 0) (.var 2))).eval env := by
    change 0 ≤ Int.ofNat total - (Int.ofNat base + Int.ofNat len)
    rw [int_ofNat_add]
    exact int_nonneg_of_nat_le hOrig
  have h1 : 0 ≤ (ILinExpr.sub
      (.sub (.add (.add (.var 0) (.var 1)) (.sub (.var 2) (.var 1))) (.var 3))
      (.const 1)).eval env := by
    change 0 ≤ (Int.ofNat base + Int.ofNat mid + (Int.ofNat len - Int.ofNat mid)) -
      Int.ofNat total - 1
    rw [int_ofNat_sub_of_le hLe, int_ofNat_add base mid, int_ofNat_add (base + mid) (len - mid)]
    exact hNeg
  exact farkas_contradiction (env := env) (.cons h0 (.cons h1 .nil))
    (BoolCertCut.seal farkasCheck [
      (1, .sub (.var 3) (.add (.var 0) (.var 2))),
      (1, .sub (.sub (.add (.add (.var 0) (.var 1)) (.sub (.var 2) (.var 1))) (.var 3)) (.const 1))
    ] rfl)

/-- From `zerocopy/proofs/29_array_metadata_and_trailing_slice_bounds`:
every `BitVec 64` has `toNat < 2^64`. -/
theorem zc29_u64_toNat_lt (b : BitVec 64) : b.toNat < Nat.pow 2 64 :=
  bv_toNat_lt b

/-! ## 2. Generalized Residual Benchmark Obligations (7 VCs; 16 total across §§1-3) -/

/-- Saturating subtraction equivalence:
`base ≤ limit → (len ≤ limit - base ↔ base + len ≤ limit)`. -/
theorem vc_sub_bounds_equiv (base len limit : Nat) (hLe : base ≤ limit) :
    (len ≤ limit - base) ↔ (base + len ≤ limit) := by
  let env : Nat → Int := fun i =>
    match i with
    | 0 => Int.ofNat base
    | 1 => Int.ofNat len
    | _ => Int.ofNat limit
  constructor
  · intro h1
    refine nat_le_of_not_lt_farkas (fun hNeg => ?_)
    have ha : 0 ≤ (ILinExpr.sub (.sub (.var 2) (.var 0)) (.var 1)).eval env := by
      change 0 ≤ Int.ofNat limit - Int.ofNat base - Int.ofNat len
      rw [int_ofNat_sub_of_le hLe]
      exact int_nonneg_of_nat_le h1
    have hb : 0 ≤ (ILinExpr.sub (.sub (.add (.var 0) (.var 1)) (.var 2)) (.const 1)).eval env := by
      change 0 ≤ (Int.ofNat base + Int.ofNat len) - Int.ofNat limit - 1
      rw [int_ofNat_add]
      exact hNeg
    exact farkas_contradiction (env := env) (.cons ha (.cons hb .nil))
      (BoolCertCut.seal farkasCheck [
        (1, .sub (.sub (.var 2) (.var 0)) (.var 1)),
        (1, .sub (.sub (.add (.var 0) (.var 1)) (.var 2)) (.const 1))
      ] rfl)
  · intro h1
    refine nat_le_of_not_lt_farkas (fun hNeg => ?_)
    have ha : 0 ≤ (ILinExpr.sub (.var 2) (.add (.var 0) (.var 1))).eval env := by
      change 0 ≤ Int.ofNat limit - (Int.ofNat base + Int.ofNat len)
      rw [int_ofNat_add]
      exact int_nonneg_of_nat_le h1
    have hb : 0 ≤ (ILinExpr.sub (.sub (.var 1) (.sub (.var 2) (.var 0))) (.const 1)).eval env := by
      change 0 ≤ Int.ofNat len - (Int.ofNat limit - Int.ofNat base) - 1
      rw [int_ofNat_sub_of_le hLe]
      exact hNeg
    exact farkas_contradiction (env := env) (.cons ha (.cons hb .nil))
      (BoolCertCut.seal farkasCheck [
        (1, .sub (.var 2) (.add (.var 0) (.var 1))),
        (1, .sub (.sub (.var 1) (.sub (.var 2) (.var 0))) (.const 1))
      ] rfl)

/-- Stride slot range: `slot < 512 → slot * 8 + 8 ≤ 4096`. -/
theorem vc_stride_slot_range (slot : Nat) (hSlot : slot < 512) :
    slot * 8 + 8 ≤ 4096 := by
  refine nat_le_of_not_lt_farkas (fun hNeg => ?_)
  let env : Nat → Int := fun _ => Int.ofNat slot
  have h0 : 0 ≤ (ILinExpr.sub (.const 511) (.var 0)).eval env :=
    int_nonneg_of_nat_lt_const hSlot
  have h1 : 0 ≤ (ILinExpr.sub (.sub (.add (.scaleNat 8 (.var 0)) (.const 8)) (.const 4096))
      (.const 1)).eval env := by
    change 0 ≤ (Int.ofNat 8 * Int.ofNat slot + Int.ofNat 8) - Int.ofNat 4096 - 1
    rw [int_ofNat_mul, Nat.mul_comm 8 slot, int_ofNat_add]
    exact hNeg
  exact farkas_contradiction (env := env) (.cons h0 (.cons h1 .nil))
    (BoolCertCut.seal farkasCheck [
      (8, .sub (.const 511) (.var 0)),
      (1, .sub (.sub (.add (.scaleNat 8 (.var 0)) (.const 8)) (.const 4096)) (.const 1))
    ] rfl)

/-- Stride slot in-bounds:
`slot < 512 → base + 4096 ≤ total → (base + slot * 8) + 8 ≤ total`. -/
theorem vc_stride_slot_inbounds (base slot total : Nat)
    (hSlot : slot < 512) (hTable : base + 4096 ≤ total) :
    (base + slot * 8) + 8 ≤ total := by
  refine nat_le_of_not_lt_farkas (fun hNeg => ?_)
  let env : Nat → Int := fun i =>
    match i with
    | 0 => Int.ofNat base
    | 1 => Int.ofNat slot
    | _ => Int.ofNat total
  have h0 : 0 ≤ (ILinExpr.sub (.const 511) (.var 1)).eval env :=
    int_nonneg_of_nat_lt_const hSlot
  have h1 : 0 ≤ (ILinExpr.sub (.var 2) (.add (.var 0) (.const 4096))).eval env := by
    change 0 ≤ Int.ofNat total - (Int.ofNat base + Int.ofNat 4096)
    rw [int_ofNat_add]
    exact int_nonneg_of_nat_le hTable
  have h2 : 0 ≤ (ILinExpr.sub (.sub (.add (.add (.var 0) (.scaleNat 8 (.var 1))) (.const 8))
      (.var 2)) (.const 1)).eval env := by
    change 0 ≤ (Int.ofNat base + Int.ofNat 8 * Int.ofNat slot + Int.ofNat 8) -
      Int.ofNat total - 1
    rw [int_ofNat_mul, Nat.mul_comm 8 slot, int_ofNat_add base (slot * 8),
      int_ofNat_add (base + slot * 8) 8]
    exact hNeg
  exact farkas_contradiction (env := env) (.cons h0 (.cons h1 (.cons h2 .nil)))
    (BoolCertCut.seal farkasCheck [
      (8, .sub (.const 511) (.var 1)),
      (1, .sub (.var 2) (.add (.var 0) (.const 4096))),
      (1, .sub (.sub (.add (.add (.var 0) (.scaleNat 8 (.var 1))) (.const 8)) (.var 2)) (.const 1))
    ] rfl)

/-- Alignment preservation:
`Nat.mod base 8 = 0 → Nat.mod (base + slot * 8) 8 = 0`. -/
theorem vc_stride_aligned (base slot : Nat) (hMod : Nat.mod base 8 = 0) :
    Nat.mod (base + slot * 8) 8 = 0 :=
  nat_add_mul_mod_eq_of_mod_eq hMod

/-- 64-bit `BitVec` `getMsbD` mask preservation (closes the non-linear
bitwise gap under `{propext}` with zero axioms):
setting bit 63 (`1 <<< 63`) and clearing bit 1 (`~~~(1 <<< 1)`) leaves
`getMsbD _ 0 = true`. -/
theorem vc_bv64_mask_msb_preserved (x : BitVec 64) :
    getMsbD (and (or x (BitVec.ofNat 64 (Nat.shiftLeft 1 63)))
      (not (BitVec.ofNat 64 (Nat.shiftLeft 1 1)))) 0 = true :=
  bv_getMsbD_or_and_not_true x
    (BitVec.ofNat 64 (Nat.shiftLeft 1 63))
    (BitVec.ofNat 64 (Nat.shiftLeft 1 1))
    (by decide) rfl rfl

/-- Fixed-record buffer bounds:
`hitIdx < count → count * 36 ≤ bufLen → hitIdx * 36 + 36 ≤ bufLen`. -/
theorem vc_record_slot_in_buf (hitIdx count bufLen : Nat)
    (hIdx : hitIdx < count) (hCap : count * 36 ≤ bufLen) :
    hitIdx * 36 + 36 ≤ bufLen := by
  refine nat_le_of_not_lt_farkas (fun hNeg => ?_)
  let env : Nat → Int := fun i =>
    match i with
    | 0 => Int.ofNat hitIdx
    | 1 => Int.ofNat count
    | _ => Int.ofNat bufLen
  have h0 : 0 ≤ (ILinExpr.sub (.sub (.var 1) (.var 0)) (.const 1)).eval env :=
    int_nonneg_of_nat_lt hIdx
  have h1 : 0 ≤ (ILinExpr.sub (.var 2) (.scaleNat 36 (.var 1))).eval env := by
    change 0 ≤ Int.ofNat bufLen - Int.ofNat 36 * Int.ofNat count
    rw [int_ofNat_mul, Nat.mul_comm 36 count]
    exact int_nonneg_of_nat_le hCap
  have h2 : 0 ≤ (ILinExpr.sub (.sub (.add (.scaleNat 36 (.var 0)) (.const 36)) (.var 2))
      (.const 1)).eval env := by
    change 0 ≤ (Int.ofNat 36 * Int.ofNat hitIdx + Int.ofNat 36) - Int.ofNat bufLen - 1
    rw [int_ofNat_mul, Nat.mul_comm 36 hitIdx, int_ofNat_add]
    exact hNeg
  exact farkas_contradiction (env := env) (.cons h0 (.cons h1 (.cons h2 .nil)))
    (BoolCertCut.seal farkasCheck [
      (36, .sub (.sub (.var 1) (.var 0)) (.const 1)),
      (1, .sub (.var 2) (.scaleNat 36 (.var 1))),
      (1, .sub (.sub (.add (.scaleNat 36 (.var 0)) (.const 36)) (.var 2)) (.const 1))
    ] rfl)

/-- Signed integer additive range bound:
`0 ≤ nbIn ≤ 2147483647 → 0 ≤ nbPend ≤ 192 → nbIn + nbPend ≤ 2147483839`. -/
theorem vc_signed_sum_range (nbIn nbPend : Int)
    (_h1 : 0 ≤ nbIn) (h2 : nbIn ≤ 2147483647)
    (_h3 : 0 ≤ nbPend) (h4 : nbPend ≤ 192) :
    nbIn + nbPend ≤ 2147483839 := by
  refine int_le_of_not_lt_farkas (fun hNeg => ?_)
  let env : Nat → Int := fun i =>
    match i with
    | 0 => nbIn
    | _ => nbPend
  have ha : 0 ≤ (ILinExpr.sub (.const 2147483647) (.var 0)).eval env :=
    int_nonneg_of_le_basic h2
  have hb : 0 ≤ (ILinExpr.sub (.const 192) (.var 1)).eval env :=
    int_nonneg_of_le_basic h4
  have hc : 0 ≤ (ILinExpr.sub (.sub (.add (.var 0) (.var 1)) (.const 2147483839))
      (.const 1)).eval env := hNeg
  exact farkas_contradiction (env := env) (.cons ha (.cons hb (.cons hc .nil)))
    (BoolCertCut.seal farkasCheck [
      (1, .sub (.const 2147483647) (.var 0)),
      (1, .sub (.const 192) (.var 1)),
      (1, .sub (.sub (.add (.var 0) (.var 1)) (.const 2147483839)) (.const 1))
    ] rfl)

/-! ## 3. Extended `DivLemma` & Funext-Free `BitVec` ↔ `Nat.testBit` Canaries (`{propext}`) -/

/-- Alignment preservation with multiplier on the left:
`Nat.mod base 8 = 0 → Nat.mod (base + 8 * slot) 8 = 0`. -/
theorem vc_pte_aligned_left (base slot : Nat) (hMod : Nat.mod base 8 = 0) :
    Nat.mod (base + 8 * slot) 8 = 0 :=
  nat_add_mul_mod_eq_of_mod_eq_left hMod

/-- Alignment preservation with strided term first:
`Nat.mod base 8 = 0 → Nat.mod (slot * 8 + base) 8 = 0`. -/
theorem vc_pte_aligned_mul_add (base slot : Nat) (hMod : Nat.mod base 8 = 0) :
    Nat.mod (slot * 8 + base) 8 = 0 :=
  nat_mul_add_mod_eq_of_mod_eq_right hMod

/-- Alignment preservation for a sum of two aligned offsets:
`Nat.mod a 4096 = 0 → Nat.mod b 4096 = 0 → Nat.mod (a + b) 4096 = 0`. -/
theorem vc_pte_aligned_sum (a b : Nat)
    (ha : Nat.mod a 4096 = 0) (hb : Nat.mod b 4096 = 0) :
    Nat.mod (a + b) 4096 = 0 :=
  nat_add_mod_eq_zero_of_mod_eq_zero ha hb

/-- 64-bit `BitVec` `getMsbD` preservation proved directly through the
funext-free `{propext}` `bv_getMsbD_eq_testBit` + `nat_testBit_land` +
`nat_testBit_lor` bridge (zero `Quot.sound`, zero `Classical.choice`). -/
theorem vc_pt_wx_bv_testbit (x : BitVec 64) :
    getMsbD (and (or x (BitVec.ofNat 64 (Nat.shiftLeft 1 63)))
      (not (BitVec.ofNat 64 (Nat.shiftLeft 1 1)))) 0 = true := by
  rw [bv_getMsbD_eq_testBit _ 0 (by decide)]
  change Nat.testBit
    (Nat.land (Nat.lor x.toNat (BitVec.ofNat 64 (Nat.shiftLeft 1 63)).toNat)
      (not (BitVec.ofNat 64 (Nat.shiftLeft 1 1))).toNat) 63 = true
  rw [nat_testBit_land, nat_testBit_lor]
  cases x.toNat.testBit 63 <;> rfl

/-- 64-bit `BitVec` `getLsbD` bit-clearing via `bv_getLsbD_and_not_false`. -/
theorem vc_bv64_mask_lsb_cleared (x : BitVec 64) :
    getLsbD (and x (not (BitVec.ofNat 64 (Nat.shiftLeft 1 1)))) 1 = false :=
  bv_getLsbD_and_not_false x (BitVec.ofNat 64 (Nat.shiftLeft 1 1))
    (by decide) rfl

end Anneal.Auto.Canaries
end
