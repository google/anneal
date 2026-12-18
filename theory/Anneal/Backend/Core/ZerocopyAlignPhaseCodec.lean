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
public import Init.Data.Nat.Div.Basic
public import Init.Data.Nat.Bitwise.Basic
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
public import Anneal.PureLift.Lens
public import Anneal.PureLift.Plan

public section

/-!
# Extensible Open-Rule Proof: `RoundingAlignAndPhase` & Element Product
# (`Anneal.Backend.Core.ZerocopyAlignPhaseCodec`)

Decoupled Pass-1 (`0`-TCB) verification targeting zerocopy's packed
`RoundingAlignAndPhase(NonZeroUsize)` bit-encoding codec and element-product
alignment preservation (`zerocopy/src/layout.rs`, matching Kani proofs
`prove_size_rounding_align_and_phase_encoding`,
`prove_size_rounding_align_and_phase_decoding`, and
`prove_element_product_preserves_alignment`):

1. **Bit-Packed Codec Bijection (`components_round_trip`,
   `decode_encode_round_trip`):**
   - `align_or_phase_eq_add`: for `sh < w` and `phase < 2 ^ sh`, proves
     `Nat.lor (2 ^ sh) phase = 2 ^ sh + phase` (disjoint bit fields) and
     `0 < Nat.lor (2 ^ sh) phase < 2 ^ w`.
   - `components_round_trip`: recovers `(sh, 2 ^ sh, phase)` from
     `w - 1 - leadingZerosFrom (Nat.lor (2 ^ sh) phase) w` and XOR
     (`prove_size_rounding_align_and_phase_decoding`).
   - `decode_encode_round_trip`: for every nonzero `0 < enc < 2 ^ w`, proves
     the decoded `(align, phase)` satisfies `align = 2 ^ sh`, `phase < align`,
     `align ≤ enc`, `enc - align < align`, and `Nat.lor align phase = enc`
     (`prove_size_rounding_align_and_phase_encoding`).
2. **Product-Alignment Closure (`specMulAlignedMaskZero`, `ruleId := 31`):**
   Certifies `(((a &_w !(2 ^ sh - 1)) *_w b) &_w (2 ^ sh - 1)) ⊑ 0` for
   `sh < w` and safe `a`, `b` (modeling bit-masked alignment preservation in the
   low-bits domain of `prove_element_product_preserves_alignment`, without
   proving the Kani `checked_mul` no-overflow bridge), with `OpenRuleSound`,
   `OraclePreservingSpec`, and `ext_mir_capture_refines_gate`.
3. **Synthetic Straight-Line MIR Model
   (`zc_mir_elem_product_aligned_8`):**
   Lowers synthetic `elemProdAligned8Body` (`((elem_size & !7) *_w elems) & 7`)
   via `lowerMirBodyToCore .isize` and proves `Anneal.MirWp.Returns ... 0`.
   Capturing verbatim `rustc` MIR for the alignment-codec helpers remains out
   of scope here.
4. **Fail-Closed Negative Controls:**
   - Unmasked `elem_size * elems` (`(elem_size *_w elems) & 7`) returns `6 ≠ 0`
     on `(3, 2)`.
   - `specMulAlignedMaskZero.check` rejects unsafe `trapAlways` operands,
     out-of-range shifts (`sh = 64` at `w = 64`), and mismatched inner/outer
     masks (`!(7)` inside `15`, counterexample `(8, 1) -> 8 ≠ 0`).
-/

namespace Anneal.Backend.Core.ZerocopyAlignPhaseCodec

open Trusted.MirAst Trusted.MirSemantics Anneal.InitLemmas Anneal.NatBitwise
open Anneal.PTree Anneal.MirWp Anneal.Backend Anneal.Backend.Core
open Anneal.PureLift

@[expose] def zapUsizeConst (n : Nat) : Operand :=
  .constant { ty := .int .isize false, lit := .scalar (BitVec.ofNat 128 n) }

/-! ## 1. `RoundingAlignAndPhase` Bit-Packing Bijection -/

theorem align_or_phase_eq_add {w sh phase : Nat} (hSh : sh < w)
    (hPhase : phase < pow2W sh) :
    Nat.lor (pow2W sh) phase = pow2W sh + phase ∧
    0 < Nat.lor (pow2W sh) phase ∧
    Nat.lor (pow2W sh) phase < pow2W w := by
  have hDisj : Nat.land (pow2W sh) phase = 0 := by
    apply eq_of_testBit_eq
    intro i
    rw [testBit_land, zero_testBit]
    change (Nat.testBit (Nat.pow 2 sh) i && Nat.testBit phase i) = false
    rw [testBit_two_pow]
    cases hEq : decide (sh = i) with
    | false => exact Bool.false_and _
    | true =>
      have hSi : sh = i := of_decide_eq_true hEq
      subst hSi
      have hPf : Nat.testBit phase sh = false :=
        testBit_eq_false_of_lt hPhase
      rw [hPf, Bool.true_and]
  have hSum : Nat.lor (pow2W sh) phase = pow2W sh + phase := by
    have hLor := Anneal.NatBitwise.lor_add_land (pow2W sh) phase
    rw [hDisj, Nat.add_zero] at hLor
    exact hLor
  have hPos : 0 < Nat.lor (pow2W sh) phase := by
    rw [hSum]
    exact Nat.lt_of_lt_of_le (pow2W_pos sh) (Nat.le_add_right _ _)
  have hLtSucc : pow2W sh + phase < pow2W (sh + 1) := by
    have hPowSucc : pow2W (sh + 1) = pow2W sh + pow2W sh := by
      change Nat.pow 2 (sh + 1) = Nat.pow 2 sh + Nat.pow 2 sh
      rw [nat_pow_succ, Nat.mul_two]
    rw [hPowSucc]
    exact Nat.add_lt_add_left hPhase (pow2W sh)
  have hBound : Nat.lor (pow2W sh) phase < pow2W w := by
    rw [hSum]
    exact Nat.lt_of_lt_of_le hLtSucc (nat_two_pow_le_of_le hSh)
  exact ⟨hSum, hPos, hBound⟩

private theorem zap_shiftRight_eq_one_of_between {k x : Nat}
    (hLo : Nat.pow 2 k ≤ x) (hHi : x < Nat.pow 2 (k + 1)) :
    Nat.shiftRight x k = 1 := by
  have hSrEq : Nat.shiftRight x k = Nat.div x (Nat.pow 2 k) :=
    Nat.shiftRight_eq_div_pow x k
  rw [hSrEq]
  have hDivMod :
      Nat.pow 2 k * Nat.div x (Nat.pow 2 k) + Nat.mod x (Nat.pow 2 k) = x :=
    Nat.div_add_mod x (Nat.pow 2 k)
  have hModLt := nat_mod_lt x (nat_two_pow_pos k)
  have hPosDiv : 0 < Nat.div x (Nat.pow 2 k) := by
    cases hD : Nat.div x (Nat.pow 2 k) with
    | zero =>
      rw [hD, Nat.mul_zero, Nat.zero_add] at hDivMod
      rw [← hDivMod] at hLo
      exact False.elim (Nat.not_le_of_gt hModLt hLo)
    | succ _ => exact Nat.zero_lt_succ _
  have hDivLt2 : Nat.div x (Nat.pow 2 k) < 2 := by
    rw [nat_pow_succ] at hHi
    exact nat_div_lt_of_lt_mul hHi
  cases hD : Nat.div x (Nat.pow 2 k) with
  | zero => rw [hD] at hPosDiv; nomatch hPosDiv
  | succ q =>
    cases q with
    | zero => rfl
    | succ q' =>
      rw [hD] at hDivLt2
      have hGe2 : 2 ≤ q' + 2 :=
        Nat.succ_le_succ (Nat.succ_le_succ (Nat.zero_le q'))
      exact False.elim (Nat.not_lt_of_ge hGe2 hDivLt2)

private theorem zap_shiftRight_eq_zero_of_lt {k x : Nat} (h : x < Nat.pow 2 k) :
    Nat.shiftRight x k = 0 := by
  have hSrEq : Nat.shiftRight x k = Nat.div x (Nat.pow 2 k) :=
    Nat.shiftRight_eq_div_pow x k
  rw [hSrEq]
  exact Nat.div_eq_of_lt h

theorem leadingZerosFrom_top_set {x k : Nat}
    (hLo : Nat.pow 2 k ≤ x) (hHi : x < Nat.pow 2 (k + 1)) :
    ∀ n : Nat, k < n → leadingZerosFrom x n = n - 1 - k
  | 0, hk => False.elim (Nat.not_lt_zero k hk)
  | n + 1, hk => by
    have hKLe : k ≤ n := Nat.le_of_lt_succ hk
    dsimp only [leadingZerosFrom]
    cases Nat.eq_or_lt_of_le hKLe with
    | inl hEq =>
      subst hEq
      have hSr := zap_shiftRight_eq_one_of_between hLo hHi
      rw [hSr]
      have hOne : Nat.beq (Nat.land 1 1) 1 = true := rfl
      rw [hOne]
      simp only [ite_true]
      rw [Nat.add_sub_cancel, Nat.sub_self]
    | inr hLt =>
      have hLePow : Nat.pow 2 (k + 1) ≤ Nat.pow 2 n :=
        nat_two_pow_le_of_le hLt
      have hXLtPow : x < Nat.pow 2 n := Nat.lt_of_lt_of_le hHi hLePow
      have hSr := zap_shiftRight_eq_zero_of_lt hXLtPow
      rw [hSr, Anneal.NatBitwise.land_zero_left]
      have hZero : ¬ (Nat.beq 0 1 = true) := by decide
      have ih := leadingZerosFrom_top_set hLo hHi n hLt
      have hPos : 1 ≤ n - k := Nat.zero_lt_sub_of_lt hLt
      have hSubEq : 1 + (n - 1 - k) = (n + 1) - 1 - k := by
        rw [Nat.add_sub_cancel, Nat.sub_sub n 1 k, Nat.add_comm 1 k,
            ← Nat.sub_sub n k 1, Nat.add_comm 1 (n - k - 1),
            Nat.sub_add_cancel hPos]
      rw [ite_false_of hZero, ih, hSubEq]

/-- **Codec Decoding Round-Trip (`prove_size_rounding_align_and_phase_decoding`,
in `zerocopy/src/layout.rs`):**
Packing `(2 ^ sh, phase)` via bitwise OR yields
`(w - 1 - leadingZerosFrom enc w) = sh`, `Nat.shiftLeft 1 sh = 2 ^ sh`, and
`Nat.xor enc (2 ^ sh) = phase`. -/
theorem components_round_trip {w sh phase : Nat} (hSh : sh < w)
    (hPhase : phase < pow2W sh) :
    let enc := Nat.lor (pow2W sh) phase
    let decSh := (w - 1) - leadingZerosFrom enc w
    let decAlign := Nat.shiftLeft 1 decSh
    let decPhase := Nat.xor enc decAlign
    decSh = sh ∧ decAlign = pow2W sh ∧ decPhase = phase := by
  intro enc decSh decAlign decPhase
  let ⟨hSum, _, _⟩ := align_or_phase_eq_add hSh hPhase
  have hLo : Nat.pow 2 sh ≤ enc := by
    dsimp only [enc]
    rw [hSum]
    exact Nat.le_add_right (pow2W sh) phase
  have hHi : enc < Nat.pow 2 (sh + 1) := by
    dsimp only [enc]
    rw [hSum]
    change pow2W sh + phase < Nat.pow 2 (sh + 1)
    rw [nat_pow_succ, Nat.mul_two]
    exact Nat.add_lt_add_left hPhase (pow2W sh)
  have hLz := leadingZerosFrom_top_set hLo hHi w hSh
  have hDecSh : decSh = sh := by
    dsimp only [decSh]
    rw [hLz]
    have hShLe : sh ≤ w - 1 := Nat.le_pred_of_lt hSh
    exact nat_sub_sub_self hShLe
  have hDecAlign : decAlign = pow2W sh := by
    dsimp only [decAlign]
    rw [hDecSh]
    have hSlEq : Nat.shiftLeft 1 sh = 1 * Nat.pow 2 sh := Nat.shiftLeft_eq 1 sh
    rw [hSlEq, Nat.one_mul]
    rfl
  have hXor : decPhase = phase := by
    dsimp only [decPhase]
    rw [hDecAlign]
    apply eq_of_testBit_eq
    intro i
    rw [testBit_xor]
    dsimp only [enc]
    rw [testBit_lor]
    change bne ((Nat.pow 2 sh).testBit i || phase.testBit i)
      ((Nat.pow 2 sh).testBit i) = phase.testBit i
    rw [testBit_two_pow]
    cases hEq : decide (sh = i) with
    | false =>
      cases phase.testBit i <;> rfl
    | true =>
      have hSi : sh = i := of_decide_eq_true hEq
      subst hSi
      change false = phase.testBit sh
      exact (testBit_eq_false_of_lt hPhase).symm
  exact ⟨hDecSh, hDecAlign, hXor⟩

private theorem zap_exists_top_bit :
    ∀ k x : Nat, 0 < x → x < Nat.pow 2 (k + 1) →
      ∃ sh : Nat, sh ≤ k ∧ Nat.pow 2 sh ≤ x ∧ x < Nat.pow 2 (sh + 1)
  | 0, x, hxPos, hxLt => by
    have h1 : x = 1 := by
      have hLt2 : x < 2 := hxLt
      cases x with
      | zero => nomatch hxPos
      | succ x' =>
        cases x' with
        | zero => rfl
        | succ k' =>
          have h2 : 2 ≤ k' + 2 :=
            Nat.succ_le_succ (Nat.succ_le_succ (Nat.zero_le _))
          exact False.elim (Nat.not_lt_of_ge h2 hLt2)
    rw [h1]
    exact ⟨0, Nat.le_refl 0, by decide, by decide⟩
  | k + 1, x, hxPos, hxLt => by
    cases Nat.lt_or_ge x (Nat.pow 2 (k + 1)) with
    | inl hSmall =>
      let ⟨sh, hLe, hLo, hHi⟩ := zap_exists_top_bit k x hxPos hSmall
      exact ⟨sh, Nat.le_succ_of_le hLe, hLo, hHi⟩
    | inr hBig =>
      exact ⟨k + 1, Nat.le_refl _, hBig, hxLt⟩

/-- **Codec Encoding Round-Trip (`prove_size_rounding_align_and_phase_encoding`,
in `zerocopy/src/layout.rs`):**
Every nonzero `0 < enc < 2 ^ w` decodes to a valid power-of-two alignment
`align = 2 ^ sh ≤ enc` and phase `phase < align` with
`Nat.lor align phase = enc` and `enc - align < align`. -/
theorem decode_encode_round_trip {w enc : Nat} (hW : 0 < w)
    (hPos : 0 < enc) (hBound : enc < pow2W w) :
    let sh := (w - 1) - leadingZerosFrom enc w
    let align := Nat.shiftLeft 1 sh
    let phase := Nat.xor enc align
    sh < w ∧ align = pow2W sh ∧ phase < align ∧
    align ≤ enc ∧ enc - align < align ∧ Nat.lor align phase = enc := by
  intro sh align phase
  have hWPred : w = (w - 1) + 1 := Eq.symm (Nat.sub_add_cancel hW)
  have hBoundPred : enc < Nat.pow 2 ((w - 1) + 1) := by
    rw [← hWPred]; exact hBound
  let ⟨top, hTopLe, hLo, hHi⟩ :=
    zap_exists_top_bit (w - 1) enc hPos hBoundPred
  have hTopLtW : top < w :=
    Nat.lt_of_le_of_lt hTopLe (Nat.sub_lt hW (by decide))
  have hLz := leadingZerosFrom_top_set hLo hHi w hTopLtW
  have hShEq : sh = top := by
    dsimp only [sh]
    rw [hLz]
    exact nat_sub_sub_self hTopLe
  have hAlignEq : align = pow2W sh := by
    dsimp only [align]
    have hSlEq : Nat.shiftLeft 1 sh = 1 * Nat.pow 2 sh := Nat.shiftLeft_eq 1 sh
    rw [hSlEq, Nat.one_mul]
    rfl
  have hAlignTop : align = Nat.pow 2 top := by
    rw [hAlignEq, hShEq]; rfl
  have hPhaseEqSub : phase = enc - align ∧ phase < align := by
    have hPow2Top : Nat.pow 2 (top + 1) = Nat.pow 2 top + Nat.pow 2 top := by
      rw [nat_pow_succ, Nat.mul_two]
    rw [hPow2Top] at hHi
    have hSubLtPow : enc - Nat.pow 2 top < Nat.pow 2 top :=
      nat_lt_of_add_lt_add_right
        (by
          rw [Nat.sub_add_cancel hLo]
          exact hHi)
    have hSubLt : enc - align < Nat.pow 2 top := by
      rw [hAlignTop]; exact hSubLtPow
    have hDisjSub : Nat.land (enc - align) (Nat.pow 2 top) = 0 := by
      apply eq_of_testBit_eq
      intro i
      rw [testBit_land, zero_testBit, testBit_two_pow]
      cases hEq : decide (top = i) with
      | false => rw [Bool.and_false]
      | true =>
        have hTi : top = i := of_decide_eq_true hEq
        subst hTi
        rw [testBit_eq_false_of_lt hSubLt, Bool.false_and]
    have hAddXor : Nat.xor (enc - align) (Nat.pow 2 top) =
        (enc - align) + Nat.pow 2 top := by
      have hLor : Nat.lor (enc - align) (Nat.pow 2 top) =
          (enc - align) + Nat.pow 2 top := by
        have h := Anneal.NatBitwise.lor_add_land (enc - align) (Nat.pow 2 top)
        rw [hDisjSub, Nat.add_zero] at h
        exact h
      rw [← hLor]
      apply eq_of_testBit_eq
      intro i
      rw [testBit_xor, testBit_lor, testBit_two_pow]
      cases hEq : decide (top = i) with
      | false =>
        cases (enc - align).testBit i <;> rfl
      | true =>
        have hTi : top = i := of_decide_eq_true hEq
        subst hTi
        rw [testBit_eq_false_of_lt hSubLt]
        rfl
    have hEncEq : (enc - align) + Nat.pow 2 top = enc := by
      rw [← hAlignTop]
      exact Nat.sub_add_cancel (by rw [hAlignTop]; exact hLo)
    have hXorEnc : Nat.xor (enc - align) (Nat.pow 2 top) = enc :=
      Eq.trans hAddXor hEncEq
    have h1 :
        Nat.xor (Nat.xor (enc - align) (Nat.pow 2 top)) (Nat.pow 2 top) =
          Nat.xor enc (Nat.pow 2 top) :=
      congrArg (fun z => Nat.xor z (Nat.pow 2 top)) hXorEnc
    rw [Anneal.NatBitwise.xor_assoc, Anneal.NatBitwise.xor_self,
        Anneal.NatBitwise.xor_zero_right] at h1
    have hPSub : phase = enc - align :=
      Eq.trans (congrArg (Nat.xor enc) hAlignTop) h1.symm
    have hSubLtAlign : enc - align < align := by
      rw [hAlignTop]
      exact hSubLtPow
    have hPLt : phase < align := by
      rw [hPSub]
      exact hSubLtAlign
    exact ⟨hPSub, hPLt⟩
  have hOrBack : Nat.lor align phase = enc := by
    have hShLtW : sh < w := by rw [hShEq]; exact hTopLtW
    have hPhaseLtPow : phase < pow2W sh := by
      rw [← hAlignEq]; exact hPhaseEqSub.2
    have hSum := (align_or_phase_eq_add hShLtW hPhaseLtPow).1
    rw [← hAlignEq] at hSum
    rw [hSum, hPhaseEqSub.1, Nat.add_comm, Nat.sub_add_cancel]
    rw [hAlignTop]; exact hLo
  have hAlignLe : align ≤ enc := by rw [hAlignTop]; exact hLo
  have hDiffLt : enc - align < align := by
    rw [← hPhaseEqSub.1]; exact hPhaseEqSub.2
  exact ⟨by rw [hShEq]; exact hTopLtW, hAlignEq, hPhaseEqSub.2,
         hAlignLe, hDiffLt, hOrBack⟩

/-! ## 2. Element-Product `OpenRuleSpec` (`specMulAlignedMaskZero`) -/

private theorem zap_hiMask_mul_mod_zero {w sh a b : Nat} (hSh : sh < w) :
    Nat.land
      (wordW w
        (Nat.land (wordW w a) (wordW w (maskW w - wordW w (pow2W sh - 1))) *
          wordW w b))
      (wordW w (pow2W sh - 1)) = 0 := by
  have hShLe : sh ≤ w := Nat.le_of_lt hSh
  have hMaskLt : pow2W sh - 1 < pow2W w :=
    Nat.lt_of_lt_of_le (Nat.sub_lt (pow2W_pos sh) (by decide))
      (nat_two_pow_le_of_le hShLe)
  have hHiMaskLt : maskW w - (pow2W sh - 1) < pow2W w :=
    Nat.lt_of_le_of_lt (Nat.sub_le _ _) (Nat.sub_lt (pow2W_pos w) (by decide))
  rw [wordW_of_lt hMaskLt, wordW_of_lt hHiMaskLt]
  have hSplit : pow2W w = pow2W sh * pow2W (w - sh) := by
    have hSum : sh + (w - sh) = w := Nat.add_sub_of_le hShLe
    have hPow := nat_pow_add 2 sh (w - sh)
    rw [hSum] at hPow
    exact hPow
  have hPowEq : pow2W sh = Nat.pow 2 sh := rfl
  rw [hPowEq, Anneal.NatBitwise.land_two_pow_sub_one_eq_mod _ sh, ← hPowEq]
  have hWordMod (z : Nat) :
      Nat.mod (wordW w z) (pow2W sh) = Nat.mod z (pow2W sh) := by
    dsimp only [wordW]
    rw [hSplit]
    exact nat_mod_mod_mul_left z (pow2W sh) (pow2W (w - sh))
  rw [hWordMod]
  have hDisj :
      Nat.land (Nat.land (wordW w a) (maskW w - (pow2W sh - 1)))
        (pow2W sh - 1) = 0 := by
    have hPosWSub : 0 < pow2W (w - sh) := pow2W_pos (w - sh)
    have hHiMul :
        maskW w - (pow2W sh - 1) = (pow2W (w - sh) - 1) * pow2W sh := by
      have hDecomp : pow2W (w - sh) = (pow2W (w - sh) - 1) + 1 :=
        Eq.symm (Nat.sub_add_cancel hPosWSub)
      have hDist : pow2W w = (pow2W (w - sh) - 1) * pow2W sh + pow2W sh := by
        rw [hSplit, Nat.mul_comm (pow2W sh) (pow2W (w - sh))]
        have hMul : ((pow2W (w - sh) - 1) + 1) * pow2W sh =
            (pow2W (w - sh) - 1) * pow2W sh + pow2W sh := by
          rw [Nat.add_mul, Nat.one_mul]
        rw [← hDecomp] at hMul
        exact hMul
      dsimp only [maskW]
      rw [hDist]
      have hAssoc :
          ((pow2W (w - sh) - 1) * pow2W sh + pow2W sh) - 1 =
            (pow2W (w - sh) - 1) * pow2W sh + (pow2W sh - 1) :=
        Nat.add_sub_assoc (pow2W_pos sh) ((pow2W (w - sh) - 1) * pow2W sh)
      rw [hAssoc, Nat.add_sub_cancel]
    apply eq_of_testBit_eq
    intro i
    rw [zero_testBit]
    cases Nat.lt_or_ge i sh with
    | inl hiSh =>
      rw [testBit_land, testBit_land, hHiMul]
      have hLowHi :
          Nat.testBit ((pow2W (w - sh) - 1) * pow2W sh) i = false := by
        change Nat.testBit ((pow2W (w - sh) - 1) * HPow.hPow (2 : Nat) sh) i =
          false
        rw [← Nat.shiftLeft_eq]
        change Nat.testBit (Nat.shiftLeft (pow2W (w - sh) - 1) sh) i = false
        rw [testBit_shiftLeft, decide_eq_false (Nat.not_le_of_gt hiSh),
            Bool.false_and]
      rw [hLowHi, Bool.and_false, Bool.false_and]
    | inr hiGeSh =>
      rw [testBit_land]
      have hLowM : Nat.testBit (pow2W sh - 1) i = false :=
        testBit_eq_false_of_lt (Nat.lt_of_lt_of_le
          (Nat.sub_lt (pow2W_pos sh) (by decide))
          (nat_two_pow_le_of_le hiGeSh))
      rw [hLowM, Bool.and_false]
  have hAMod :
      Nat.mod (Nat.land (wordW w a) (maskW w - (pow2W sh - 1))) (pow2W sh) =
        0 := by
    rw [hPowEq, ← Anneal.NatBitwise.land_two_pow_sub_one_eq_mod _ sh]
    exact hDisj
  let ha := Nat.land (wordW w a) (maskW w - (pow2W sh - 1))
  have haDecomp : ha = pow2W sh * Nat.div ha (pow2W sh) := by
    have h : pow2W sh * Nat.div ha (pow2W sh) + Nat.mod ha (pow2W sh) = ha :=
      Nat.div_add_mod ha (pow2W sh)
    rw [hAMod, Nat.add_zero] at h
    exact h.symm
  change Nat.mod (ha * wordW w b) (pow2W sh) = 0
  rw [haDecomp, Nat.mul_assoc]
  exact nat_mul_mod_right (pow2W sh) (Nat.div ha (pow2W sh) * wordW w b)

private theorem zap_bool_and_intro {a b : Bool}
    (ha : a = true) (hb : b = true) : (a && b) = true := by
  rw [ha, hb]
  rfl

/-- Structural matcher for `((a &_w !(2^sh - 1)) *_w b) &_w (2^sh - 1)`. -/
@[expose] def matchMulAlignedLhs (arena : IdxTrie CoreNode)
    (w sh lhs aId bId lowId : Nat) : Bool :=
  match getCoreBinOp arena lhs with
  | none => false
  | some (opOut, mulId, lId) =>
    CoreOp.beq opOut (CoreOp.land w) &&
    Nat.beq lId lowId &&
    (match getCoreBinOp arena mulId with
     | none => false
     | some (opMul, lhsAndId, rhsBId) =>
       CoreOp.beq opMul (CoreOp.mulWrap w) &&
       Nat.beq rhsBId bId &&
       (match getCoreBinOp arena lhsAndId with
        | none => false
        | some (opAnd, lhsAId, notId) =>
          CoreOp.beq opAnd (CoreOp.land w) &&
          Nat.beq lhsAId aId &&
          (match getCoreUnOp arena notId with
           | none => false
           | some (opNot, maskId) =>
             CoreOp.beq opNot (CoreOp.bitNot w) &&
             checkCoreLit arena maskId w (pow2W sh - 1))))

private theorem matchMulAlignedLhs_eval (env : Nat → Nat)
    (arena : IdxTrie CoreNode) {w sh lhs aId bId lowId : Nat}
    (h : matchMulAlignedLhs arena w sh lhs aId bId lowId = true) :
    evalCoreNode env arena lhs =
      evalCoreOp env (CoreOp.land w)
        [evalCoreOp env (CoreOp.mulWrap w)
           [evalCoreOp env (CoreOp.land w)
              [evalCoreNode env arena aId,
               evalCoreOp env (CoreOp.bitNot w)
                 [.ok (wordW w (pow2W sh - 1))]],
            evalCoreNode env arena bId],
         evalCoreNode env arena lowId] := by
  dsimp only [matchMulAlignedLhs] at h
  cases hOut : getCoreBinOp arena lhs with
  | none => rw [hOut] at h; nomatch h
  | some pOut =>
    cases pOut with
    | mk opOut aaOut =>
      cases aaOut with
      | mk mulId lId =>
        rw [hOut] at h
        dsimp only at h
        have hOpOut := coreOp_eq_of_beq (bool_and_left (bool_and_left h))
        have hLId := nat_eq_of_beq (bool_and_right (bool_and_left h))
        have r1 := bool_and_right h
        cases hMul : getCoreBinOp arena mulId with
        | none => rw [hMul] at r1; nomatch r1
        | some pMul =>
          cases pMul with
          | mk opMul aaMul =>
            cases aaMul with
            | mk lhsAndId rhsBId =>
              rw [hMul] at r1
              dsimp only at r1
              have hOpMul := coreOp_eq_of_beq (bool_and_left (bool_and_left r1))
              have hBId := nat_eq_of_beq (bool_and_right (bool_and_left r1))
              have r2 := bool_and_right r1
              cases hAnd : getCoreBinOp arena lhsAndId with
              | none => rw [hAnd] at r2; nomatch r2
              | some pAnd =>
                cases pAnd with
                | mk opAnd aaAnd =>
                  cases aaAnd with
                  | mk lhsAId notId =>
                    rw [hAnd] at r2
                    dsimp only at r2
                    have hOpAnd := coreOp_eq_of_beq
                      (bool_and_left (bool_and_left r2))
                    have hAId := nat_eq_of_beq
                      (bool_and_right (bool_and_left r2))
                    have r3 := bool_and_right r2
                    cases hNot : getCoreUnOp arena notId with
                    | none => rw [hNot] at r3; nomatch r3
                    | some pNot =>
                      cases pNot with
                      | mk opNot maskId =>
                        rw [hNot] at r3
                        dsimp only at r3
                        have hOpNot := coreOp_eq_of_beq (bool_and_left r3)
                        have hMask := checkCoreLit_eval env arena
                          (bool_and_right r3)
                        rw [getCoreBinOp_eval env arena hOut, hOpOut, hLId,
                            getCoreBinOp_eval env arena hMul, hOpMul, hBId,
                            getCoreBinOp_eval env arena hAnd, hOpAnd, hAId,
                            getCoreUnOp_eval env arena hNot, hOpNot, hMask]

private theorem matchMulAlignedLhs_resolve (envFrz : Nat → Nat)
    (arena : IdxTrie CoreNode) (w sh lhs aId bId lowId : Nat)
    (h : matchMulAlignedLhs arena w sh lhs aId bId lowId = true) :
    matchMulAlignedLhs (resolveFreezeArena envFrz arena)
      w sh lhs aId bId lowId = true := by
  have hLit (nid v : Nat) (hL : checkCoreLit arena nid w v = true) :
      checkCoreLit (resolveFreezeArena envFrz arena) nid w v = true := by
    dsimp only [checkCoreLit, getCoreLitVal, resolveFreezeArena] at hL
    dsimp only [checkCoreLit, getCoreLitVal, resolveFreezeArena]
    rw [idxTrieGet_map17]
    cases hG : idxTrieGet arena nid with
    | none => rw [hG] at hL; nomatch hL
    | some d =>
      rw [hG] at hL
      dsimp only [resolveFreezeNode] at hL
      dsimp only [resolveFreezeNode]
      cases hA : d.args with
      | cons _ _ => rw [hA] at hL; nomatch hL
      | nil =>
        rw [hA] at hL
        dsimp only at hL
        dsimp only
        cases hTw :
            (OpTag.beq d.op.tag (.ctrl .lit) && Nat.beq d.op.width w) with
        | false => rw [hTw] at hL; nomatch hL
        | true =>
          rw [hTw] at hL
          have hTagEq : d.op.tag = .ctrl .lit :=
            opTag_eq_of_beq (bool_and_left hTw)
          have hResOp : resolveFreezeOp envFrz d.op = d.op := by
            cases hOp : d.op with
            | mk tag _ _ _ _ =>
              rw [hOp] at hTagEq
              have hTag : tag = .ctrl .lit := hTagEq
              rw [hTag]
              rfl
          rw [hResOp, hTw]
          exact hL
  have hBin (nid : Nat) :
      getCoreBinOp (resolveFreezeArena envFrz arena) nid =
        match getCoreBinOp arena nid with
        | none => none
        | some (op, x, y) => some (resolveFreezeOp envFrz op, x, y) := by
    dsimp only [getCoreBinOp, resolveFreezeArena]
    rw [idxTrieGet_map17]
    cases idxTrieGet arena nid with
    | none => rfl
    | some d =>
      dsimp only [resolveFreezeNode]
      cases d.args with
      | nil => rfl
      | cons x r1 =>
        cases r1 with
        | nil => rfl
        | cons y r2 =>
          cases r2 with
          | nil =>
            dsimp only [getCoreBinOp]
            cases Nat.blt x nid && Nat.blt y nid <;> rfl
          | cons _ _ => rfl
  have hUn (nid : Nat) :
      getCoreUnOp (resolveFreezeArena envFrz arena) nid =
        match getCoreUnOp arena nid with
        | none => none
        | some (op, x) => some (resolveFreezeOp envFrz op, x) := by
    dsimp only [getCoreUnOp, resolveFreezeArena]
    rw [idxTrieGet_map17]
    cases idxTrieGet arena nid with
    | none => rfl
    | some d =>
      dsimp only [resolveFreezeNode]
      cases d.args with
      | nil => rfl
      | cons x r1 =>
        cases r1 with
        | nil =>
          dsimp only [getCoreUnOp]
          cases Nat.blt x nid <;> rfl
        | cons _ _ => rfl
  dsimp only [matchMulAlignedLhs] at h
  dsimp only [matchMulAlignedLhs]
  rw [hBin]
  cases hOut : getCoreBinOp arena lhs with
  | none => rw [hOut] at h; nomatch h
  | some pOut =>
    cases pOut with
    | mk opOut aaOut =>
      cases aaOut with
      | mk mulId lId =>
        rw [hOut] at h
        dsimp only at h
        have hOpOut := coreOp_eq_of_beq (bool_and_left (bool_and_left h))
        have hLId := nat_eq_of_beq (bool_and_right (bool_and_left h))
        have r1 := bool_and_right h
        have hResOut : resolveFreezeOp envFrz opOut = CoreOp.land w := by
          rw [hOpOut]; rfl
        dsimp only
        rw [hResOut, hLId, coreOp_beq_refl, nat_beq_refl, hBin]
        cases hMul : getCoreBinOp arena mulId with
        | none => rw [hMul] at r1; nomatch r1
        | some pMul =>
          cases pMul with
          | mk opMul aaMul =>
            cases aaMul with
            | mk lhsAndId rhsBId =>
              rw [hMul] at r1
              dsimp only at r1
              have hOpMul := coreOp_eq_of_beq
                (bool_and_left (bool_and_left r1))
              have hBId := nat_eq_of_beq (bool_and_right (bool_and_left r1))
              have r2 := bool_and_right r1
              have hResMul :
                  resolveFreezeOp envFrz opMul = CoreOp.mulWrap w := by
                rw [hOpMul]; rfl
              dsimp only
              rw [hResMul, hBId, coreOp_beq_refl, nat_beq_refl, hBin]
              cases hAnd : getCoreBinOp arena lhsAndId with
              | none => rw [hAnd] at r2; nomatch r2
              | some pAnd =>
                cases pAnd with
                | mk opAnd aaAnd =>
                  cases aaAnd with
                  | mk lhsAId notId =>
                    rw [hAnd] at r2
                    dsimp only at r2
                    have hOpAnd := coreOp_eq_of_beq
                      (bool_and_left (bool_and_left r2))
                    have hAId := nat_eq_of_beq
                      (bool_and_right (bool_and_left r2))
                    have r3 := bool_and_right r2
                    have hResAnd :
                        resolveFreezeOp envFrz opAnd = CoreOp.land w := by
                      rw [hOpAnd]; rfl
                    dsimp only
                    rw [hResAnd, hAId, coreOp_beq_refl, nat_beq_refl, hUn]
                    cases hNot : getCoreUnOp arena notId with
                    | none => rw [hNot] at r3; nomatch r3
                    | some pNot =>
                      cases pNot with
                      | mk opNot maskId =>
                        rw [hNot] at r3
                        dsimp only at r3
                        have hOpNot := coreOp_eq_of_beq (bool_and_left r3)
                        have hMask := hLit maskId (pow2W sh - 1)
                          (bool_and_right r3)
                        have hResNot :
                            resolveFreezeOp envFrz opNot =
                              CoreOp.bitNot w := by
                          rw [hOpNot]; rfl
                        dsimp only
                        rw [hResNot, coreOp_beq_refl, hMask]
                        rfl

/-- Userland rule (`ruleId := 31`):
`(((a &_w !(2^sh - 1)) *_w b) &_w (2^sh - 1)) ⊑ 0` for `sh < w` and safe
`a`, `b`. Models `prove_element_product_preserves_alignment` in
`zerocopy/src/layout.rs`. -/
@[expose] def specMulAlignedMaskZero : OpenRuleSpec CoreRuleWitness :=
  { ruleId := 31
  , polarity := .refines
  , check := fun arena _ safe lhs rhs cw =>
      Nat.blt cw.imm0 cw.w &&
      isKnownSafe arena safe cw.n0 &&
      isKnownSafe arena safe cw.n1 &&
      checkCoreLit arena cw.n2 cw.w (pow2W cw.imm0 - 1) &&
      matchMulAlignedLhs arena cw.w cw.imm0 lhs cw.n0 cw.n1 cw.n2 &&
      Nat.beq rhs cw.n3 &&
      checkCoreLit arena cw.n3 cw.w 0 }

theorem specMulAlignedMaskZero_sound :
    OpenRuleSound CoreRuleWitness specMulAlignedMaskZero := by
  intro env arena _ safe lhs rhs cw _ hSafe hChk
  have hLit0 := checkCoreLit_eval env arena (bool_and_right hChk)
  have c6 := bool_and_left hChk
  have hRhs := nat_eq_of_beq (bool_and_right c6)
  have c5 := bool_and_left c6
  have hLhs := matchMulAlignedLhs_eval env arena (bool_and_right c5)
  have c4 := bool_and_left c5
  have hLow := checkCoreLit_eval env arena (bool_and_right c4)
  have c3 := bool_and_left c4
  have hSb := isKnownSafe_sound env arena hSafe (bool_and_right c3)
  have c2 := bool_and_left c3
  have hSa := isKnownSafe_sound env arena hSafe (bool_and_right c2)
  have hShLt := (nat_blt_iff cw.imm0 cw.w).1 (bool_and_left c2)
  dsimp only [specMulAlignedMaskZero, ValOutcome.evalRel]
  rw [hRhs, hLit0, hLhs, hLow]
  cases hA : evalCoreNode env arena cw.n0 with
  | trap _ => rw [hA] at hSa; exact False.elim hSa
  | immediateUB => rw [hA] at hSa; exact False.elim hSa
  | poison =>
    cases hB : evalCoreNode env arena cw.n1 with
    | trap _ => rw [hB] at hSb; exact False.elim hSb
    | immediateUB => rw [hB] at hSb; exact False.elim hSb
    | poison => exact True.intro
    | ok _ => exact True.intro
  | ok va =>
    cases hB : evalCoreNode env arena cw.n1 with
    | trap _ => rw [hB] at hSb; exact False.elim hSb
    | immediateUB => rw [hB] at hSb; exact False.elim hSb
    | poison => exact True.intro
    | ok vb =>
      dsimp only [evalCoreOp, CoreOp.land, CoreOp.bitNot, CoreOp.mulWrap,
        evalBitOpW, evalArithAtomW, withArg1, withArg2,
        evalUnaryW, evalBinaryW, ValOutcome.seq2, ValOutcome.bind,
        ValOutcome.Refines]
      have hALt :
          Nat.land (wordW cw.w va)
            (wordW cw.w (maskW cw.w - wordW cw.w (pow2W cw.imm0 - 1))) <
            pow2W cw.w :=
        Nat.lt_of_le_of_lt (Anneal.NatBitwise.land_le_left _ _)
          (wordW_lt cw.w va)
      have hProdLt :
          Nat.land
            (wordW cw.w
              (Nat.land (wordW cw.w va)
                (wordW cw.w (maskW cw.w - wordW cw.w (pow2W cw.imm0 - 1))) *
                wordW cw.w vb))
            (wordW cw.w (pow2W cw.imm0 - 1)) < pow2W cw.w :=
        Nat.lt_of_le_of_lt (Anneal.NatBitwise.land_le_left _ _)
          (wordW_lt cw.w _)
      repeat rw [wordW_idem]
      rw [wordW_of_lt hALt, wordW_of_lt (pow2W_pos cw.w)]
      exact zap_hiMask_mul_mod_zero hShLt

theorem specMulAlignedMaskZero_oraclePreserving :
    OraclePreservingSpec specMulAlignedMaskZero := by
  intro envFrz arena _ safe lhs rhs cw h
  dsimp only [specMulAlignedMaskZero] at h
  dsimp only [specMulAlignedMaskZero]
  have c6 := bool_and_left h
  have c5 := bool_and_left c6
  have c4 := bool_and_left c5
  have c3 := bool_and_left c4
  have c2 := bool_and_left c3
  have hSafeRes (nid : Nat) :
      isKnownSafe (resolveFreezeArena envFrz arena) safe nid =
        isKnownSafe arena safe nid := by
    dsimp only [isKnownSafe, checkNodeSafeOneStep, resolveFreezeArena]
    cases idxTrieGet safe nid with
    | none =>
      rw [idxTrieGet_map17]
      cases idxTrieGet arena nid with
      | none => rfl
      | some d => dsimp only [resolveFreezeNode]; rw [resolveFreezeOp_tag]
    | some st =>
      dsimp only
      cases Nat.beq st nid with
      | true => rfl
      | false =>
        rw [idxTrieGet_map17]
        cases idxTrieGet arena nid with
        | none => rfl
        | some d => dsimp only [resolveFreezeNode]; rw [resolveFreezeOp_tag]
  have hLitRes (nid v : Nat) (hL : checkCoreLit arena nid cw.w v = true) :
      checkCoreLit (resolveFreezeArena envFrz arena) nid cw.w v = true := by
    dsimp only [checkCoreLit, getCoreLitVal, resolveFreezeArena] at hL
    dsimp only [checkCoreLit, getCoreLitVal, resolveFreezeArena]
    rw [idxTrieGet_map17]
    cases hG : idxTrieGet arena nid with
    | none => rw [hG] at hL; nomatch hL
    | some d =>
      rw [hG] at hL
      dsimp only [resolveFreezeNode] at hL
      dsimp only [resolveFreezeNode]
      cases hA : d.args with
      | cons _ _ => rw [hA] at hL; nomatch hL
      | nil =>
        rw [hA] at hL
        dsimp only at hL
        dsimp only
        cases hTw :
            (OpTag.beq d.op.tag (.ctrl .lit) && Nat.beq d.op.width cw.w) with
        | false => rw [hTw] at hL; nomatch hL
        | true =>
          rw [hTw] at hL
          have hTagEq : d.op.tag = .ctrl .lit :=
            opTag_eq_of_beq (bool_and_left hTw)
          have hResOp : resolveFreezeOp envFrz d.op = d.op := by
            cases hOp : d.op with
            | mk tag _ _ _ _ =>
              rw [hOp] at hTagEq
              have hTag : tag = .ctrl .lit := hTagEq
              rw [hTag]
              rfl
          rw [hResOp, hTw]
          exact hL
  refine zap_bool_and_intro
    (zap_bool_and_intro
      (zap_bool_and_intro
        (zap_bool_and_intro
          (zap_bool_and_intro
            (zap_bool_and_intro (bool_and_left c2)
              (by rw [hSafeRes]; exact bool_and_right c2))
            (by rw [hSafeRes]; exact bool_and_right c3))
          (hLitRes cw.n2 (pow2W cw.imm0 - 1) (bool_and_right c4)))
        (matchMulAlignedLhs_resolve envFrz arena cw.w cw.imm0 lhs cw.n0 cw.n1
          cw.n2 (bool_and_right c5)))
      (bool_and_right c6))
    (hLitRes cw.n3 0 (bool_and_right h))

@[expose] def alignPhaseCodecRuleSpecs :
    List (OpenRuleSpec CoreRuleWitness) :=
  specMulAlignedMaskZero :: coreFreezeRuleSpecs

theorem alignPhaseCodecRuleSpecs_sound :
    OpenSpecsSound alignPhaseCodecRuleSpecs :=
  ⟨specMulAlignedMaskZero_sound, coreFreezeRulePack.sound⟩

theorem alignPhaseCodecRuleSpecs_oraclePreserving :
    AllOraclePreserving alignPhaseCodecRuleSpecs :=
  ⟨specMulAlignedMaskZero_oraclePreserving,
   coreFreezeRuleSpecs_oraclePreserving⟩

/-- Extensible `.refines` MIR-capture gate over any sound, oracle-preserving
`OpenRuleSpec W` list. -/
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
                lowered.nextId) :
    ∃ v,
      evalCoreNodeWithOracle env envFrz
        (extendArenaWithOpt lowered optNodes) optRetNode = .ok v ∧
      Anneal.MirWp.Returns body (mirScalarArgs w body.argumentCount env)
        (mirScalarOfNat w v) := by
  have hExt := extendArenaWithOpt_extends lowered optNodes hBound
  let ⟨v, hSrc, hRet⟩ := lowerMirBodyToCore_returns w body lowered
    (extendArenaWithOpt lowered optNodes) hLower hExt env envFrz hAllOk
  have hRef := (verifyOpenDagGoal_oracle_sound_refines specs hSpecs hPres
    env envFrz (extendArenaWithOpt lowered optNodes)
    (buildCoreCtxTrie (certifiedFactList cfs)) steps lowered.retNode
    optRetNode (buildCoreCtxTrie_certified_holds cfs env envFrz hPre)
    hGoal).elim
  rw [hSrc] at hRef
  cases hTgt : evalCoreNodeWithOracle env envFrz
      (extendArenaWithOpt lowered optNodes) optRetNode with
  | ok v' =>
    rw [hTgt] at hRef
    dsimp only [ValOutcome.Refines] at hRef
    rw [← hRef]
    exact ⟨v, rfl, hRet⟩
  | trap _ => rw [hTgt] at hRef; exact False.elim hRef
  | poison => rw [hTgt] at hRef; exact False.elim hRef
  | immediateUB => rw [hTgt] at hRef; exact False.elim hRef

/-! ## 3. Synthetic MIR Model (`elem_size * elems` Alignment) -/

/-- Synthetic straight-line `Trusted.MirAst.Body` modeling
`((elem_size & !7) *_w elems) & 7 == 0` for
`prove_element_product_preserves_alignment` in `zerocopy/src/layout.rs`. Fixed
at alignment `8`; not a captured `rustc` MIR body. -/
@[expose] def elemProdAligned8Body : Body :=
  let u := MirTy.int .isize false
  { argumentCount := 2
  , locals := [u, u, u, u, u, u]
  , identity := "anneal::synthetic::elem_product_preserves_alignment_8"
  , basicBlocks :=
      [ { statements :=
            [ .assign ⟨3, []⟩ (.unaryOp .not (zapUsizeConst 7))
            , .assign ⟨4, []⟩
                (.binaryOp .bitAnd (.copy ⟨1, []⟩) (.move ⟨3, []⟩))
            , .assign ⟨5, []⟩
                (.binaryOp .mul (.move ⟨4, []⟩) (.copy ⟨2, []⟩))
            , .assign ⟨0, []⟩
                (.binaryOp .bitAnd (.move ⟨5, []⟩) (zapUsizeConst 7)) ]
        , terminator := .return_
        , cleanup := false } ] }

@[expose] def elemProdAligned8Lowered : LoweredMirCore :=
  match lowerMirBodyToCore .isize elemProdAligned8Body with
  | some l => l
  | none => { width := 64, arena := .leaf, nextId := 0, retNode := 0 }

theorem elemProdAligned8Lowered_eq :
    lowerMirBodyToCore .isize elemProdAligned8Body =
      some elemProdAligned8Lowered :=
  rfl

@[expose] def elemProdAligned8OptNodes : List CoreNode :=
  [ { op := CoreOp.lit 64 0, args := [] } ]

@[expose] def elemProdAligned8Arena : IdxTrie CoreNode :=
  extendArenaWithOpt elemProdAligned8Lowered elemProdAligned8OptNodes

@[expose] def elemProdAligned8Steps :
    BinSeq (Nat × OpenStep CoreRuleWitness) :=
  .branch
    (.single (0, .markSafe 0))
    (.branch
      (.single (1, .markSafe 1))
      (.single (2, .applyRule 31 7 8
        { w := 64, n0 := 0, n1 := 1, n2 := 6, n3 := 8, n4 := 0
        , imm0 := 3 })))

theorem elemProdAligned8_refines_check :
    verifyOpenDagGoal alignPhaseCodecRuleSpecs elemProdAligned8Arena
      (buildCoreCtxTrie (certifiedFactList
        ([] : List (CertifiedPureLiftFact elemProdAligned8Arena
          (fun _ _ => True)))))
      elemProdAligned8Steps elemProdAligned8Lowered.retNode 8
      .refines = true :=
  rfl

private theorem zap_lt_cases_9 {n : Nat} (h : n < 9) :
    n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 5 ∨ n = 6 ∨ n = 7 ∨ n = 8 := by
  cases n with
  | zero => exact Or.inl rfl
  | succ n1 => cases n1 with
    | zero => exact Or.inr (Or.inl rfl)
    | succ n2 => cases n2 with
      | zero => exact Or.inr (Or.inr (Or.inl rfl))
      | succ n3 => cases n3 with
        | zero => exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
        | succ n4 => cases n4 with
          | zero => exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
          | succ n5 => cases n5 with
            | zero =>
              exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))
            | succ n6 => cases n6 with
              | zero =>
                exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
                  (Or.inl rfl))))))
              | succ n7 => cases n7 with
                | zero =>
                  exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
                    (Or.inr (Or.inl rfl)))))))
                | succ n8 => cases n8 with
                  | zero =>
                    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
                      (Or.inr (Or.inr rfl)))))))
                  | succ k =>
                    have hGe : 9 ≤ k + 9 :=
                      Nat.succ_le_succ (Nat.succ_le_succ (Nat.succ_le_succ
                        (Nat.succ_le_succ (Nat.succ_le_succ (Nat.succ_le_succ
                          (Nat.succ_le_succ (Nat.succ_le_succ (Nat.succ_le_succ
                            (Nat.zero_le k)))))))))
                    exact False.elim (Nat.not_lt_of_ge hGe h)

private theorem elemProdAligned8_allNodesOk (env envFrz : Nat → Nat) :
    AllNodesOkBelow env envFrz elemProdAligned8Arena
      elemProdAligned8Lowered.nextId := by
  intro nid hLt
  have h3Ok :
      ∃ v, evalCoreNodeWithOracle env envFrz elemProdAligned8Arena 3 =
        .ok v :=
    ⟨_, rfl⟩
  have h4Ok :
      ∃ v, evalCoreNodeWithOracle env envFrz elemProdAligned8Arena 4 =
        .ok v :=
    let ⟨v3, hv3⟩ := h3Ok
    by
      rw [evalCoreNodeWithOracle_arity2 env envFrz elemProdAligned8Arena 4 0 3
        (CoreOp.land 64) rfl (by decide) (by decide), hv3]
      exact ⟨_, rfl⟩
  have h5Ok :
      ∃ v, evalCoreNodeWithOracle env envFrz elemProdAligned8Arena 5 =
        .ok v :=
    let ⟨v4, hv4⟩ := h4Ok
    by
      rw [evalCoreNodeWithOracle_arity2 env envFrz elemProdAligned8Arena 5 4 1
        (CoreOp.mulWrap 64) rfl (by decide) (by decide), hv4]
      exact ⟨_, rfl⟩
  have h7Ok :
      ∃ v, evalCoreNodeWithOracle env envFrz elemProdAligned8Arena 7 =
        .ok v :=
    let ⟨v5, hv5⟩ := h5Ok
    by
      rw [evalCoreNodeWithOracle_arity2 env envFrz elemProdAligned8Arena 7 5 6
        (CoreOp.land 64) rfl (by decide) (by decide), hv5]
      exact ⟨_, rfl⟩
  cases zap_lt_cases_9 (Nat.lt_trans hLt (by decide)) with
  | inl h => rw [h]; exact ⟨_, rfl⟩
  | inr r1 => cases r1 with
    | inl h => rw [h]; exact ⟨_, rfl⟩
    | inr r2 => cases r2 with
      | inl h => rw [h]; exact ⟨_, rfl⟩
      | inr r3 => cases r3 with
        | inl h => rw [h]; exact h3Ok
        | inr r4 => cases r4 with
          | inl h => rw [h]; exact h4Ok
          | inr r5 => cases r5 with
            | inl h => rw [h]; exact h5Ok
            | inr r6 => cases r6 with
              | inl h => rw [h]; exact ⟨_, rfl⟩
              | inr r7 => cases r7 with
                | inl h => rw [h]; exact h7Ok
                | inr h =>
                  have hGe8 : 8 ≤ nid := by rw [h]; decide
                  exact False.elim (Nat.not_lt_of_ge hGe8 hLt)

/-- **Synthetic MIR Product-Alignment Theorem:**
For all 64-bit `elem_size` (`env 0`) and `elems` (`env 1`),
`elemProdAligned8Body` unconditionally returns `0`
(`Anneal.MirWp.Returns ... 0`). -/
theorem zc_mir_elem_product_aligned_8 (env : Nat → Nat) :
    Anneal.MirWp.Returns elemProdAligned8Body (mirScalarArgs .isize 2 env)
      (mirScalarOfNat .isize 0) := by
  let ⟨v, hOpt, hRet⟩ := ext_mir_capture_refines_gate alignPhaseCodecRuleSpecs
    alignPhaseCodecRuleSpecs_sound alignPhaseCodecRuleSpecs_oraclePreserving
    .isize elemProdAligned8Body elemProdAligned8Lowered
    elemProdAligned8OptNodes (fun _ _ => True) [] elemProdAligned8Steps 8
    elemProdAligned8Lowered_eq (by decide) elemProdAligned8_refines_check env
    env True.intro (elemProdAligned8_allNodesOk env env)
  have hOpt' :
      evalCoreNodeWithOracle env env elemProdAligned8Arena 8 = .ok v :=
    hOpt
  have hTgt :
      evalCoreNodeWithOracle env env elemProdAligned8Arena 8 = .ok 0 :=
    rfl
  rw [hTgt] at hOpt'
  injection hOpt' with hV
  rw [← hV] at hRet
  exact hRet

/-! ## 4. Fail-Closed Negative Controls -/

/-- Counterexample MIR body omitting `& !7` (`(elem_size *_w elems) & 7`),
returning `6` on `(3, 2)`. -/
@[expose] def elemProdUnmaskedBody : Body :=
  let u := MirTy.int .isize false
  { argumentCount := 2
  , locals := [u, u, u, u]
  , identity := "anneal::canary::elem_prod_unmasked_neg"
  , basicBlocks :=
      [ { statements :=
            [ .assign ⟨3, []⟩
                (.binaryOp .mul (.copy ⟨1, []⟩) (.copy ⟨2, []⟩))
            , .assign ⟨0, []⟩
                (.binaryOp .bitAnd (.move ⟨3, []⟩) (zapUsizeConst 7)) ]
        , terminator := .return_
        , cleanup := false } ] }

theorem zc_mir_elem_prod_unmasked_counterexample :
    ¬ Anneal.MirWp.Returns elemProdUnmaskedBody
        (mirScalarArgs .isize 2 (fun i => if i = 0 then 3 else 2))
        (mirScalarOfNat .isize 0) := by
  intro h0
  have hRun :
      Anneal.MirWp.Runs elemProdUnmaskedBody 6
        [mirScalarOfNat .isize 3, mirScalarOfNat .isize 2]
        (mirScalarOfNat .isize 6) :=
    rfl
  have hArgs :
      mirScalarArgs .isize 2 (fun i => if i = 0 then 3 else 2) =
        [mirScalarOfNat .isize 3, mirScalarOfNat .isize 2] :=
    rfl
  rw [hArgs] at h0
  have h60 := Anneal.MirWp.run_result_unique hRun h0
  nomatch h60

/-- `specMulAlignedMaskZero` isolates and rejects potentially trapping
(`trapAlways`) operands when unsafe (while accepting the same DAG when marked
safe), out-of-range shifts (`sh = 64` at `w = 64`), and mismatched inner/outer
masks (inner `!7` with outer `15`, with 8-bit counterexample
`(8, 1) -> 8 ≠ 0`). -/
theorem specMulAlignedMaskZero_fail_closed_neg :
    let trapArena : IdxTrie CoreNode :=
      idxTrieSet (idxTrieSet (idxTrieSet (idxTrieSet (idxTrieSet (idxTrieSet
        (idxTrieSet (idxTrieSet (idxTrieSet .leaf
          0 { op := CoreOp.trapAlways 64 0, args := [] })
          1 { op := CoreOp.var 64 1, args := [] })
          2 { op := CoreOp.lit 64 7, args := [] })
          3 { op := CoreOp.bitNot 64, args := [2] })
          4 { op := CoreOp.land 64, args := [0, 3] })
          5 { op := CoreOp.mulWrap 64, args := [4, 1] })
          6 { op := CoreOp.lit 64 7, args := [] })
          7 { op := CoreOp.land 64, args := [5, 6] })
          8 { op := CoreOp.lit 64 0, args := [] }
    let outOfRangeArena : IdxTrie CoreNode :=
      idxTrieSet (idxTrieSet (idxTrieSet (idxTrieSet (idxTrieSet (idxTrieSet
        (idxTrieSet (idxTrieSet (idxTrieSet .leaf
          0 { op := CoreOp.var 64 0, args := [] })
          1 { op := CoreOp.var 64 1, args := [] })
          2 { op := CoreOp.lit 64 (pow2W 64 - 1), args := [] })
          3 { op := CoreOp.bitNot 64, args := [2] })
          4 { op := CoreOp.land 64, args := [0, 3] })
          5 { op := CoreOp.mulWrap 64, args := [4, 1] })
          6 { op := CoreOp.lit 64 (pow2W 64 - 1), args := [] })
          7 { op := CoreOp.land 64, args := [5, 6] })
          8 { op := CoreOp.lit 64 0, args := [] }
    let mismatchArena : IdxTrie CoreNode :=
      idxTrieSet (idxTrieSet (idxTrieSet (idxTrieSet (idxTrieSet (idxTrieSet
        (idxTrieSet (idxTrieSet (idxTrieSet .leaf
          0 { op := CoreOp.var 64 0, args := [] })
          1 { op := CoreOp.var 64 1, args := [] })
          2 { op := CoreOp.lit 64 7, args := [] })
          3 { op := CoreOp.bitNot 64, args := [2] })
          4 { op := CoreOp.land 64, args := [0, 3] })
          5 { op := CoreOp.mulWrap 64, args := [4, 1] })
          6 { op := CoreOp.lit 64 15, args := [] })
          7 { op := CoreOp.land 64, args := [5, 6] })
          8 { op := CoreOp.lit 64 0, args := [] }
    let safeBoth := idxTrieSet (idxTrieSet .leaf 0 0) 1 1
    matchMulAlignedLhs trapArena 64 3 7 0 1 6 = true ∧
    specMulAlignedMaskZero.check trapArena .leaf (idxTrieSet .leaf 1 1) 7 8
      { w := 64, n0 := 0, n1 := 1, n2 := 6, n3 := 8, n4 := 0, imm0 := 3 } =
      false ∧
    specMulAlignedMaskZero.check trapArena .leaf safeBoth 7 8
      { w := 64, n0 := 0, n1 := 1, n2 := 6, n3 := 8, n4 := 0, imm0 := 3 } =
      true ∧
    matchMulAlignedLhs outOfRangeArena 64 64 7 0 1 6 = true ∧
    specMulAlignedMaskZero.check outOfRangeArena .leaf safeBoth 7 8
      { w := 64, n0 := 0, n1 := 1, n2 := 6, n3 := 8, n4 := 0, imm0 := 64 } =
      false ∧
    matchMulAlignedLhs mismatchArena 64 4 7 0 1 6 = false ∧
    specMulAlignedMaskZero.check mismatchArena .leaf safeBoth 7 8
      { w := 64, n0 := 0, n1 := 1, n2 := 6, n3 := 8, n4 := 0, imm0 := 4 } =
      false ∧
    Nat.land (Nat.mod (Nat.land 8 (maskW 8 - 7) * 1) (pow2W 8)) 15 = 8 :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

end Anneal.Backend.Core.ZerocopyAlignPhaseCodec

end
