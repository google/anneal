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
public import Init.Data.Nat.Bitwise.Basic
public import Init.Data.List.Basic
public import Init.Data.Option.Basic
public import Trusted.MirAst
public import Trusted.MirSemantics
public import Anneal.InitLemmas
public import Anneal.NatBitwise
public import Anneal.PTree
public import Anneal.MirWp
public import Anneal.Backend.TreeCert.Data
public import Anneal.Backend.Core.ValOutcome
public import Anneal.Backend.Core.OpTag
public import Anneal.Backend.Core.OpenRulePack
public import Anneal.Backend.Core.FreezeOracle
public import Anneal.Backend.Core.PureLiftBridge
public import Anneal.Backend.Core.MirCaptureBridge
public import Anneal.Backend.Core.ZerocopyRoundDown

public section

/-!
# Runtime Power-of-Two Alignment Rules & `zerocopy` Layout Normal Form
(`Anneal.Backend.Core.ZerocopyRuntimeAlignRules`)

Zero-TCB Pass-1 theory module closing the runtime-alignment first-customer gap
across `google/zerocopy` (`491825bcdbd10e1357c10658819c148da26a9cdd`)
`zerocopy/src/layout.rs`, where alignment `align : NonZeroUsize` is a runtime
power-of-two value rather than a compile-time literal:

1. **Runtime Power-of-Two Characterization & `[hand-transcribed model]`
   Unbounded Layout Proofs (`layout.rs:4409-4458`):**
   - `nat_pow2_of_land_pred_eq_zero` / `nat_land_pred_eq_zero_of_pow2`:
     for `0 < a`, `a &&& (a - 1) = 0 ↔ ∃ k, a = 2^k` (the mathematical basis of
     `usize::is_power_of_two` and `NonZeroUsize` alignment invariants).
   - `element_product_preserves_runtime_alignment`
     (`prove_element_product_preserves_alignment`, `layout.rs:4445-4458`,
     `#[cfg(kani_slow)]`): unbounded across all bitwidths and runtime
     power-of-two `align`.
   - `trailing_slice_layout_normal_form`
     (`prove_trailing_slice_layout_normal_form`, `layout.rs:4409-4441`,
     `#[cfg(kani_slow)]`): proves `size_offset == offset` (modeling
     `round_down(size_base, align) | phase`) and the unbounded natural-number
     normal-form formula identity relating `sizeBase + rtaRoundUp(phase +
     trailing)` to `prefix + (offset + trailing + padding_needed_for(...))`;
     `size_for_elems`'s `max_trailing_bytes` path and finite-`usize`
     checked/`Option` overflow agreement are not modeled here.
2. **Runtime-Alignment `OpenRulePack` Extensions (`ruleId := 40, 41, 42`,
   `.refines`):** Uses existing `CoreFact.nonzero align` +
   `CoreFact.ltConst (align & (align - 1)) 1` (zero TCB or `CoreFact` changes)
   to witness runtime `align = 2^k` (`k < w`) and verify three runtime-mask
   rewrites where `mask = align -_w 1` and `inv = !mask`:
   - `ruleId := 40` (`specRuntimeRoundDownAddMask`):
     `(((x & inv) +_w y) & mask) ⊑ (y & mask)`.
   - `ruleId := 41` (`specRuntimeRoundDownSubMaskZero`):
     `(((a & inv) -_w (b & inv)) & mask) ⊑ 0`.
   - `ruleId := 42` (`specRuntimeRoundDownMulMaskZero`):
     `(((a & inv) *_w y) & mask) ⊑ 0`.
3. **Runtime-Alignment MIR-Capture Canaries (`[synthetic model]`) & Negative
   Controls:** Lowers straight-line `Trusted.MirAst.Body` functions taking
   `align : usize` as a live runtime argument (`_3`, no hardcoded `8` literal)
   via `lowerMirBodyToCore .isize` with `CertifiedPureLiftFact`s witnessing
   `0 < align` and `align & (align - 1) = 0`, plus fail-closed negative
   controls (including counterexamples at non-power-of-two `align = 3`).

Gap & Standalone Scope: Section 1 proves `[hand-transcribed model]` unbounded
`Nat` theorems of `layout.rs:4409-4458` (excluding `size_for_elems`'s
`max_trailing_bytes` path and finite-`usize` checked/`Option` overflow);
Section 3 exercises `[synthetic model]` straight-line MIR bodies with live
runtime `align : usize`. Verbatim `zerocopy/src/layout.rs` capture additionally
requires `rustc-capture` support for `NonZeroUsize` wrappers and `checked_*`
branching. Intentionally excluded from `Anneal.Backend.Core` umbrella so
parallel `Anneal.Backend.Core.*` PRs merge without shared-file conflicts.
-/

namespace Anneal.Backend.Core.ZerocopyRuntimeAlignRules

open Trusted.MirAst Trusted.MirSemantics
open Anneal.InitLemmas Anneal.NatBitwise Anneal.PTree Anneal.Backend
open Anneal.Backend.Core Anneal.Backend.Core.ZerocopyRoundDown

/-! ## 1. Runtime Power-of-Two Characterization & Unbounded Layout Models -/

private theorem rta_pow2_pos (k : Nat) : 0 < pow2W k :=
  pow2W_pos k

private theorem rta_pow2_succ (k : Nat) : pow2W (k + 1) = 2 * pow2W k :=
  Nat.mul_comm (Nat.pow 2 k) 2

private theorem rta_pow2_add (a : Nat) :
    ∀ b : Nat, pow2W (a + b) = pow2W a * pow2W b
  | 0 => (Nat.mul_one (pow2W a)).symm
  | b + 1 => by
    have ih := rta_pow2_add a b
    have h1 : pow2W (a + (b + 1)) = pow2W (a + b) * 2 := rfl
    have h2 : pow2W (b + 1) = pow2W b * 2 := rfl
    rw [h1, ih, h2, Nat.mul_assoc]

private theorem rta_pow2_le_of_le {a b : Nat} (h : a ≤ b) :
    pow2W a ≤ pow2W b := by
  have hEq : a + (b - a) = b := Nat.add_sub_of_le h
  have hMul := Nat.mul_le_mul_left (pow2W a) (rta_pow2_pos (b - a))
  rw [Nat.mul_one, ← rta_pow2_add, hEq] at hMul
  exact hMul

private theorem rta_mul_add_div {m : Nat} (hM : 0 < m) (q r : Nat) :
    Nat.div (m * q + r) m = q + Nat.div r m := by
  rw [Nat.add_comm, Nat.mul_comm m q]
  have h : Nat.div (r + q * m) m = Nat.div r m + q :=
    Nat.add_mul_div_right r q hM
  rw [h, Nat.add_comm]

private theorem rta_mod_mul_left_mod (n a b : Nat) :
    Nat.mod (Nat.mod n (a * b)) b = Nat.mod n b := by
  have h := Nat.div_add_mod n (a * b)
  change (a * b) * Nat.div n (a * b) + Nat.mod n (a * b) = n at h
  have h2 : Nat.mod n (a * b) + (a * Nat.div n (a * b)) * b = n := by
    rw [Nat.add_comm, Nat.mul_assoc, Nat.mul_comm (Nat.div n (a * b)) b,
        ← Nat.mul_assoc]
    exact h
  have h3 := congrArg (fun x => Nat.mod x b) h2
  have hMod :
      Nat.mod (Nat.mod n (a * b) + a * Nat.div n (a * b) * b) b =
        Nat.mod (Nat.mod n (a * b)) b :=
    Nat.add_mul_mod_self_right (Nat.mod n (a * b)) (a * Nat.div n (a * b)) b
  rw [hMod] at h3
  exact h3

private theorem rta_mod_add_of_mod_zero {x y m : Nat}
    (hx : Nat.mod x m = 0) : Nat.mod (x + y) m = Nat.mod y m := by
  have h := Nat.div_add_mod x m
  change m * Nat.div x m + Nat.mod x m = x at h
  rw [hx, Nat.add_zero, Nat.mul_comm] at h
  rw [← h, Nat.add_comm]
  exact Nat.add_mul_mod_self_right y (Nat.div x m) m

private theorem rta_mod_mul_of_mod_zero {x y m : Nat}
    (hx : Nat.mod x m = 0) : Nat.mod (x * y) m = 0 := by
  have h := Nat.div_add_mod x m
  change m * Nat.div x m + Nat.mod x m = x at h
  rw [hx, Nat.add_zero, Nat.mul_comm] at h
  rw [← h, Nat.mul_assoc, Nat.mul_comm m y, ← Nat.mul_assoc]
  exact Nat.mul_mod_left (Nat.div x m * y) m

private theorem rta_sub_add_comm {a b c : Nat} (hc : c ≤ a) :
    a + b - c = (a - c) + b := by
  have h : (a - c) + b + c = a + b := by
    rw [Nat.add_right_comm, Nat.sub_add_cancel hc]
  have h2 := congrArg (fun n => n - c) h
  rw [Nat.add_sub_cancel] at h2
  exact h2.symm

theorem nat_pow2_lt_of_lt_pow2 {w k : Nat} (h : pow2W k < pow2W w) : k < w := by
  cases Nat.lt_or_ge k w with
  | inl hLt => exact hLt
  | inr hGe =>
    exact False.elim (Nat.not_lt_of_ge (rta_pow2_le_of_le hGe) h)

private theorem rta_exists_testBit_true_aux :
    ∀ (fuel q : Nat), q < fuel → 0 < q → ∃ j, Nat.testBit q j = true
  | 0, q, hLt, _ => False.elim (Nat.not_lt_zero q hLt)
  | fuel + 1, q, hLt, hPos => by
    cases hM : Nat.mod q 2 with
    | zero =>
      have hDivPos : 0 < Nat.div q 2 := by
        have hEq := Nat.div_add_mod q 2
        change 2 * Nat.div q 2 + Nat.mod q 2 = q at hEq
        rw [hM, Nat.add_zero] at hEq
        cases hD : Nat.div q 2 with
        | zero =>
          rw [hD, Nat.mul_zero] at hEq
          rw [← hEq] at hPos
          exact False.elim (Nat.lt_irrefl 0 hPos)
        | succ d => exact Nat.zero_lt_succ d
      have hDivLtQ : Nat.div q 2 < q :=
        Nat.div_lt_self hPos (by decide)
      have hDivLtF : Nat.div q 2 < fuel :=
        Nat.lt_of_lt_of_le hDivLtQ (Nat.le_of_lt_succ hLt)
      cases rta_exists_testBit_true_aux fuel (Nat.div q 2) hDivLtF hDivPos with
      | intro j hj =>
        refine ⟨j + 1, ?_⟩
        rw [testBit_succ]
        exact hj
    | succ r =>
      refine ⟨0, ?_⟩
      rw [testBit_zero]
      have hRLt : r + 1 < 2 := by
        rw [← hM]; exact nat_mod_lt q (by decide)
      cases r with
      | zero => rw [hM]; rfl
      | succ r' =>
        exact False.elim (Nat.not_lt_of_ge
          (Nat.succ_le_succ (Nat.succ_le_succ (Nat.zero_le r'))) hRLt)

private theorem rta_div2_odd_pred (q : Nat) :
    Nat.div (2 * q) 2 = q ∧ Nat.div (2 * q + 1) 2 = q := by
  have h1 : Nat.div (2 * q) 2 = q := by
    rw [Nat.mul_comm]; exact Nat.mul_div_cancel q (by decide)
  have h2 : Nat.div (2 * q + 1) 2 = q := by
    rw [rta_mul_add_div (by decide) q 1]
    have hZ : Nat.div 1 2 = 0 := by decide
    rw [hZ, Nat.add_zero]
  exact ⟨h1, h2⟩

private theorem rta_pow2_of_land_pred_aux :
    ∀ (fuel a : Nat), a < fuel → 0 < a → Nat.land a (a - 1) = 0 →
      ∃ k, a = pow2W k
  | 0, a, hLt, _, _ => False.elim (Nat.not_lt_zero a hLt)
  | fuel + 1, a, hLt, hPos, hZ => by
    cases hM : Nat.mod a 2 with
    | zero =>
      have hEq := Nat.div_add_mod a 2
      change 2 * Nat.div a 2 + Nat.mod a 2 = a at hEq
      rw [hM, Nat.add_zero] at hEq
      let q := Nat.div a 2
      have hQPos : 0 < q := by
        cases hQ : q with
        | zero =>
          dsimp only [q] at hQ
          rw [hQ, Nat.mul_zero] at hEq
          rw [← hEq] at hPos
          exact False.elim (Nat.lt_irrefl 0 hPos)
        | succ d => exact Nat.zero_lt_succ d
      have hQLtA : q < a := Nat.div_lt_self hPos (by decide)
      have hQLtF : q < fuel :=
        Nat.lt_of_lt_of_le hQLtA (Nat.le_of_lt_succ hLt)
      have hPredDiv : Nat.div (a - 1) 2 = q - 1 := by
        cases hQ : q with
        | zero => rw [hQ] at hQPos; exact False.elim (Nat.lt_irrefl 0 hQPos)
        | succ q' =>
          have hA : a = 2 * q' + 2 := by
            rw [← hEq]; dsimp only [q] at hQ; rw [hQ]
            rw [Nat.mul_succ]
          have hP : a - 1 = 2 * q' + 1 := by
            rw [hA]; exact Nat.add_sub_cancel (2 * q' + 1) 1
          rw [hP, (rta_div2_odd_pred q').2]
          exact (Nat.add_sub_cancel q' 1).symm
      have hQLand : Nat.land q (q - 1) = 0 := by
        apply eq_of_testBit_eq
        intro j
        rw [testBit_land, zero_testBit]
        have hBit : Nat.testBit (Nat.land a (a - 1)) (j + 1) = false := by
          rw [hZ, zero_testBit]
        rw [testBit_land, testBit_succ, testBit_succ, hPredDiv] at hBit
        exact hBit
      cases rta_pow2_of_land_pred_aux fuel q hQLtF hQPos hQLand with
      | intro k hk =>
        refine ⟨k + 1, ?_⟩
        rw [← hEq, rta_pow2_succ, ← hk]
    | succ r =>
      have hRLt : r + 1 < 2 := by
        rw [← hM]; exact nat_mod_lt a (by decide)
      cases r with
      | succ r' =>
        exact False.elim (Nat.not_lt_of_ge
          (Nat.succ_le_succ (Nat.succ_le_succ (Nat.zero_le r'))) hRLt)
      | zero =>
        have hEq := Nat.div_add_mod a 2
        change 2 * Nat.div a 2 + Nat.mod a 2 = a at hEq
        rw [hM] at hEq
        let q := Nat.div a 2
        cases hQ : q with
        | zero =>
          dsimp only [q] at hQ
          rw [hQ, Nat.mul_zero, Nat.zero_add] at hEq
          exact ⟨0, hEq.symm⟩
        | succ q' =>
          have hQPos : 0 < q := by rw [hQ]; exact Nat.zero_lt_succ q'
          have hA : a = 2 * q + 1 := hEq.symm
          have hPred : a - 1 = 2 * q := by
            rw [hA]; exact Nat.add_sub_cancel (2 * q) 1
          cases rta_exists_testBit_true_aux (q + 1) q (Nat.lt_succ_self q)
              hQPos with
          | intro j hj =>
            have hBit : Nat.testBit (Nat.land a (a - 1)) (j + 1) = false := by
              rw [hZ, zero_testBit]
            rw [testBit_land, testBit_succ, testBit_succ, hPred, hA,
                (rta_div2_odd_pred q).2, (rta_div2_odd_pred q).1, hj] at hBit
            cases hBit

/-- Exact power-of-two characterization matching `usize::is_power_of_two`:
if `0 < a` and `a &&& (a - 1) = 0`, then `∃ k, a = 2^k`. -/
theorem nat_pow2_of_land_pred_eq_zero {a : Nat} (hPos : 0 < a)
    (hZ : Nat.land a (a - 1) = 0) : ∃ k, a = pow2W k :=
  rta_pow2_of_land_pred_aux (a + 1) a (Nat.lt_succ_self a) hPos hZ

/-- Converse power-of-two identity: `2^k &&& (2^k - 1) = 0` for all `k`. -/
theorem nat_land_pred_eq_zero_of_pow2 (k : Nat) :
    Nat.land (pow2W k) (pow2W k - 1) = 0 := by
  dsimp only [pow2W]
  rw [land_two_pow_sub_one_eq_mod (Nat.pow 2 k) k]
  exact Nat.mod_self (Nat.pow 2 k)

private theorem rta_subWrap_one {w a : Nat} (hPos : 0 < a) (hLt : a < pow2W w) :
    wordW w (pow2W w + a - 1) = a - 1 := by
  cases a with
  | zero => exact False.elim (Nat.lt_irrefl 0 hPos)
  | succ a' =>
    have hSum : pow2W w + (a' + 1) - 1 = a' + pow2W w := by
      rw [← Nat.add_assoc, Nat.add_sub_cancel, Nat.add_comm]
    have hA'Lt : a' < pow2W w := Nat.lt_trans (Nat.lt_succ_self a') hLt
    dsimp only [wordW]
    rw [hSum]
    have hMod : Nat.mod (a' + pow2W w) (pow2W w) = Nat.mod a' (pow2W w) :=
      Nat.add_mod_right a' (pow2W w)
    rw [hMod, nat_mod_eq_of_lt hA'Lt]
    exact (Nat.add_sub_cancel a' 1).symm

private theorem rta_invMask_eq_mul_pow2 {w k : Nat} (hK : k < w) :
    maskW w - maskW k = (pow2W (w - k) - 1) * pow2W k := by
  have hW : pow2W w = pow2W (w - k) * pow2W k := by
    have hEq : w - k + k = w := Nat.sub_add_cancel (Nat.le_of_lt hK)
    have hA := rta_pow2_add (w - k) k
    rw [hEq] at hA; exact hA
  have hKLe : pow2W k ≤ pow2W w := rta_pow2_le_of_le (Nat.le_of_lt hK)
  have hSub1 : maskW w - maskW k = pow2W w - pow2W k := by
    dsimp only [maskW]
    have h1 : 1 ≤ pow2W k := rta_pow2_pos k
    have h2 : (pow2W w - 1) - (pow2W k - 1) + (pow2W k - 1) = pow2W w - 1 :=
      Nat.sub_add_cancel (Nat.sub_le_sub_right hKLe 1)
    have h3 : (pow2W w - 1) - (pow2W k - 1) + pow2W k = pow2W w := by
      have h4 := congrArg (fun n => n + 1) h2
      rw [Nat.add_assoc, Nat.sub_add_cancel h1,
          Nat.sub_add_cancel (rta_pow2_pos w)] at h4
      exact h4
    have hCancel := congrArg (fun n => n - pow2W k) h3
    rw [Nat.add_sub_cancel] at hCancel
    exact hCancel
  rw [hSub1, hW, Nat.sub_mul, Nat.one_mul]

private theorem rta_mod_pow2_of_mod_pow2 {w k n : Nat} (hK : k < w) :
    Nat.mod (wordW w n) (pow2W k) = Nat.mod n (pow2W k) := by
  have hW : pow2W w = pow2W (w - k) * pow2W k := by
    have hEq : w - k + k = w := Nat.sub_add_cancel (Nat.le_of_lt hK)
    have hA := rta_pow2_add (w - k) k
    rw [hEq] at hA; exact hA
  dsimp only [wordW]
  rw [hW]
  exact rta_mod_mul_left_mod n (pow2W (w - k)) (pow2W k)

private theorem rta_mod_hiMasked_zero {w k : Nat} (hK : k < w) (x : Nat) :
    Nat.mod (Nat.land (wordW w x) (wordW w (maskW w - maskW k))) (pow2W k) =
      0 := by
  have hInvLt : maskW w - maskW k < pow2W w :=
    Nat.lt_of_le_of_lt (Nat.sub_le (maskW w) (maskW k))
      (Nat.sub_lt (rta_pow2_pos w) (by decide))
  rw [wordW_of_lt hInvLt]
  have hL : Nat.mod (Nat.land (wordW w x) (maskW w - maskW k)) (pow2W k) =
      Nat.land (Nat.land (wordW w x) (maskW w - maskW k)) (Nat.pow 2 k - 1) :=
    (land_two_pow_sub_one_eq_mod _ k).symm
  rw [hL, land_assoc, land_two_pow_sub_one_eq_mod _ k]
  change Nat.land (wordW w x) (Nat.mod (maskW w - maskW k) (pow2W k)) = 0
  rw [rta_invMask_eq_mul_pow2 hK]
  have hM0 : Nat.mod ((pow2W (w - k) - 1) * pow2W k) (pow2W k) = 0 :=
    Nat.mul_mod_left (pow2W (w - k) - 1) (pow2W k)
  rw [hM0, land_zero_right]

/-- Pure `Nat` soundness identity for `ruleId := 40` (`(x & !mask + y) & mask =
y & mask` for runtime power-of-two `align = 2^k`, `k < w`). -/
theorem rta_add_hiMasked_land_mask {w k : Nat} (hK : k < w) (x y : Nat) :
    Nat.land
      (wordW w (Nat.land (wordW w x) (wordW w (maskW w - maskW k)) +
        wordW w y))
      (maskW k) = Nat.land (wordW w y) (maskW k) := by
  have h1 := land_two_pow_sub_one_eq_mod
    (wordW w (Nat.land (wordW w x) (wordW w (maskW w - maskW k)) + wordW w y)) k
  have h2 := land_two_pow_sub_one_eq_mod (wordW w y) k
  change Nat.land _ (Nat.pow 2 k - 1) = Nat.land _ (Nat.pow 2 k - 1)
  rw [h1, h2]
  change Nat.mod (wordW w _) (pow2W k) = Nat.mod (wordW w y) (pow2W k)
  rw [rta_mod_pow2_of_mod_pow2 hK]
  exact rta_mod_add_of_mod_zero (rta_mod_hiMasked_zero hK x)

/-- Pure `Nat` soundness identity for `ruleId := 41` (`((a & !mask) - (b &
!mask)) & mask = 0` for runtime power-of-two `align = 2^k`, `k < w`). -/
theorem rta_sub_hiMasked_land_mask_zero {w k : Nat} (hK : k < w) (x y : Nat) :
    Nat.land
      (wordW w (pow2W w + Nat.land (wordW w x) (wordW w (maskW w - maskW k)) -
        Nat.land (wordW w y) (wordW w (maskW w - maskW k))))
      (maskW k) = 0 := by
  let a := Nat.land (wordW w x) (wordW w (maskW w - maskW k))
  let b := Nat.land (wordW w y) (wordW w (maskW w - maskW k))
  have haM : Nat.mod a (pow2W k) = 0 := rta_mod_hiMasked_zero hK x
  have hbM : Nat.mod b (pow2W k) = 0 := rta_mod_hiMasked_zero hK y
  have haEq : a = Nat.div a (pow2W k) * pow2W k := by
    have h := Nat.div_add_mod a (pow2W k)
    change pow2W k * Nat.div a (pow2W k) + Nat.mod a (pow2W k) = a at h
    rw [haM, Nat.add_zero, Nat.mul_comm] at h; exact h.symm
  have hbEq : b = Nat.div b (pow2W k) * pow2W k := by
    have h := Nat.div_add_mod b (pow2W k)
    change pow2W k * Nat.div b (pow2W k) + Nat.mod b (pow2W k) = b at h
    rw [hbM, Nat.add_zero, Nat.mul_comm] at h; exact h.symm
  have hW : pow2W w = pow2W (w - k) * pow2W k := by
    have hEq : w - k + k = w := Nat.sub_add_cancel (Nat.le_of_lt hK)
    have hA := rta_pow2_add (w - k) k
    rw [hEq] at hA; exact hA
  have hbLeW : b ≤ pow2W w :=
    Nat.le_of_lt (Nat.lt_of_le_of_lt (land_le_left _ _) (wordW_lt w y))
  have hSubAdd : pow2W w + a - b = (pow2W w - b) + a :=
    rta_sub_add_comm hbLeW
  have hSubEq : pow2W w - b = (pow2W (w - k) - Nat.div b (pow2W k)) * pow2W k :=
    by
      have h1 : pow2W w - b = pow2W (w - k) * pow2W k - Nat.div b (pow2W k) *
          pow2W k :=
        Eq.trans (congrArg (fun x => x - b) hW)
          (congrArg (fun z => pow2W (w - k) * pow2W k - z) hbEq)
      rw [h1, Nat.sub_mul]
  have hLand := land_two_pow_sub_one_eq_mod (wordW w (pow2W w + a - b)) k
  change Nat.land (wordW w (pow2W w + a - b)) (Nat.pow 2 k - 1) = 0
  rw [hLand]
  change Nat.mod (wordW w (pow2W w + a - b)) (pow2W k) = 0
  rw [rta_mod_pow2_of_mod_pow2 hK, hSubAdd, hSubEq]
  have hSum :
      (pow2W (w - k) - Nat.div b (pow2W k)) * pow2W k + a =
        ((pow2W (w - k) - Nat.div b (pow2W k)) + Nat.div a (pow2W k)) *
          pow2W k := by
    rw [Nat.add_mul]
    exact congrArg _ haEq
  rw [hSum]
  exact Nat.mul_mod_left _ (pow2W k)

/-- Pure `Nat` soundness identity for `ruleId := 42` (`((a & !mask) * y) & mask
= 0` for runtime power-of-two `align = 2^k`, `k < w`). -/
theorem rta_mul_hiMasked_land_mask_zero {w k : Nat} (hK : k < w) (x y : Nat) :
    Nat.land
      (wordW w (Nat.land (wordW w x) (wordW w (maskW w - maskW k)) *
        wordW w y))
      (maskW k) = 0 := by
  have hLand := land_two_pow_sub_one_eq_mod
    (wordW w (Nat.land (wordW w x) (wordW w (maskW w - maskW k)) * wordW w y)) k
  change Nat.land _ (Nat.pow 2 k - 1) = 0
  rw [hLand]
  change Nat.mod (wordW w _) (pow2W k) = 0
  rw [rta_mod_pow2_of_mod_pow2 hK]
  exact rta_mod_mul_of_mod_zero (rta_mod_hiMasked_zero hK x)

/-- **`[hand-transcribed model]` `prove_element_product_preserves_alignment`
(`google/zerocopy@491825bcdbd10e1357c10658819c148da26a9cdd`,
`zerocopy/src/layout.rs:4445-4458`, `#[cfg(kani_slow)]`):**
For any bitwidth `w`, any runtime power-of-two `align` (`0 < align < 2^w`,
`align & (align - 1) = 0`), any `elemSize` aligned to `align` (`elemSize &
(align - 1) = 0`), and any `elems : Nat`, both the mathematical product
`elemSize * elems` and the `w`-bit wrapping product `wordW w (elemSize *
elems)` remain aligned to `align`. -/
theorem element_product_preserves_runtime_alignment
    {w align elemSize elems : Nat}
    (hAlignPos : 0 < align) (hAlignLt : align < pow2W w)
    (hAlignPow2 : Nat.land align (align - 1) = 0)
    (hElemAligned : Nat.land elemSize (align - 1) = 0) :
    Nat.land (elemSize * elems) (align - 1) = 0 ∧
    Nat.land (wordW w (elemSize * elems)) (align - 1) = 0 := by
  cases nat_pow2_of_land_pred_eq_zero hAlignPos hAlignPow2 with
  | intro k hAk =>
    rw [hAk] at hAlignLt hElemAligned
    have hK : k < w := nat_pow2_lt_of_lt_pow2 hAlignLt
    rw [hAk]
    have hElemMod : Nat.mod elemSize (pow2W k) = 0 := by
      have h := land_two_pow_sub_one_eq_mod elemSize k
      change Nat.land elemSize (Nat.pow 2 k - 1) = 0 at hElemAligned
      rw [h] at hElemAligned
      exact hElemAligned
    have hProd : Nat.mod (elemSize * elems) (pow2W k) = 0 :=
      rta_mod_mul_of_mod_zero hElemMod
    refine ⟨?_, ?_⟩
    · change Nat.land (elemSize * elems) (Nat.pow 2 k - 1) = 0
      rw [land_two_pow_sub_one_eq_mod _ k]; exact hProd
    · change Nat.land (wordW w (elemSize * elems)) (Nat.pow 2 k - 1) = 0
      rw [land_two_pow_sub_one_eq_mod _ k]
      change Nat.mod (wordW w (elemSize * elems)) (pow2W k) = 0
      rw [rta_mod_pow2_of_mod_pow2 hK]; exact hProd

/-- Unbounded `Nat` round-up to a multiple of `2^k`. -/
@[expose] def rtaRoundUp (n k : Nat) : Nat :=
  Nat.div (n + (pow2W k - 1)) (pow2W k) * pow2W k

private theorem rta_roundUp_add_mul (q r k : Nat) :
    rtaRoundUp (q * pow2W k + r) k = q * pow2W k + rtaRoundUp r k := by
  dsimp only [rtaRoundUp]
  have hPos : 0 < pow2W k := rta_pow2_pos k
  rw [Nat.add_assoc, Nat.mul_comm q (pow2W k),
      rta_mul_add_div hPos q (r + (pow2W k - 1)), Nat.add_mul,
      Nat.mul_comm (pow2W k) q]

private theorem rta_lor_aligned_low {q p k : Nat} (hp : p < pow2W k) :
    Nat.lor (q * pow2W k) p = q * pow2W k + p := by
  have hDisj : Nat.land (q * pow2W k) p = 0 := by
    apply eq_of_testBit_eq
    intro i
    rw [testBit_land, zero_testBit]
    cases Nat.lt_or_ge i k with
    | inl hi =>
      have hMod : Nat.mod (q * pow2W k) (Nat.pow 2 k) = 0 :=
        Nat.mul_mod_left q (Nat.pow 2 k)
      have hBit : Nat.testBit (q * pow2W k) i = false := by
        have hM := testBit_mod_two_pow (q * pow2W k) k i
        rw [hMod, zero_testBit, decide_eq_true hi, Bool.true_and] at hM
        exact hM.symm
      rw [hBit, Bool.false_and]
    | inr hi =>
      have hPLt : p < pow2W i := Nat.lt_of_lt_of_le hp (rta_pow2_le_of_le hi)
      rw [testBit_eq_false_of_lt hPLt, Bool.and_false]
  have hSum := lor_add_land (q * pow2W k) p
  rw [hDisj, Nat.add_zero] at hSum
  exact hSum

/-- Unbounded `Nat` model of `util::padding_needed_for(n, 2^k)`. -/
@[expose] def rtaPaddingNeededFor (n k : Nat) : Nat :=
  Nat.mod (pow2W k - Nat.mod n (pow2W k)) (pow2W k)

/-- `rtaRoundUp n k` equals `n + rtaPaddingNeededFor n k`. -/
theorem rta_roundUp_eq_add_paddingNeededFor (n k : Nat) :
    rtaRoundUp n k = n + rtaPaddingNeededFor n k := by
  have hPos := rta_pow2_pos k
  have hDM := Nat.div_add_mod n (pow2W k)
  change pow2W k * Nat.div n (pow2W k) + Nat.mod n (pow2W k) = n at hDM
  cases hM : Nat.mod n (pow2W k) with
  | zero =>
    rw [hM, Nat.add_zero, Nat.mul_comm] at hDM
    have hZ : rtaRoundUp 0 k = 0 := by
      dsimp only [rtaRoundUp]
      have hLt : pow2W k - 1 < pow2W k := Nat.sub_lt hPos (by decide)
      have hD0 : Nat.div (pow2W k - 1) (pow2W k) = 0 := Nat.div_eq_of_lt hLt
      rw [Nat.zero_add, hD0, Nat.zero_mul]
    have hR := rta_roundUp_add_mul (Nat.div n (pow2W k)) 0 k
    rw [Nat.add_zero, hDM, hZ, Nat.add_zero] at hR
    dsimp only [rtaPaddingNeededFor]
    have hSelf : Nat.mod (pow2W k) (pow2W k) = 0 := Nat.mod_self (pow2W k)
    rw [hM, Nat.sub_zero, hSelf, Nat.add_zero]
    exact hR
  | succ r' =>
    have hRLt : r' + 1 < pow2W k := by
      rw [← hM]; exact nat_mod_lt n hPos
    have hR'Lt : r' < pow2W k := Nat.lt_trans (Nat.lt_succ_self r') hRLt
    have hSum : (r' + 1) + (pow2W k - 1) = pow2W k + r' := by
      rw [Nat.add_assoc, Nat.add_comm 1 (pow2W k - 1),
          Nat.sub_add_cancel hPos, Nat.add_comm]
    have hPadLt : pow2W k - (r' + 1) < pow2W k :=
      Nat.sub_lt hPos (Nat.zero_lt_succ r')
    have hRU : rtaRoundUp (r' + 1) k = pow2W k := by
      dsimp only [rtaRoundUp]
      have hDiv1 :
          Nat.div (pow2W k + r') (pow2W k) = 1 + Nat.div r' (pow2W k) := by
          have h := rta_mul_add_div hPos 1 r'
          rw [Nat.mul_one] at h; exact h
      have hDivR : Nat.div r' (pow2W k) = 0 := Nat.div_eq_of_lt hR'Lt
      rw [hSum, hDiv1, hDivR, Nat.add_zero, Nat.one_mul]
    have hR := rta_roundUp_add_mul (Nat.div n (pow2W k)) (r' + 1) k
    rw [hM, Nat.mul_comm] at hDM
    rw [hDM, hRU] at hR
    dsimp only [rtaPaddingNeededFor]
    rw [hM, nat_mod_eq_of_lt hPadLt, hR]
    have hEq := congrArg (fun x => x + (pow2W k - (r' + 1))) hDM
    rw [Nat.add_assoc, Nat.add_sub_of_le (Nat.le_of_lt hRLt)] at hEq
    exact hEq

/-- **`[hand-transcribed model]` `prove_trailing_slice_layout_normal_form`
(`google/zerocopy@491825bcdbd10e1357c10658819c148da26a9cdd`,
`zerocopy/src/layout.rs:4409-4441`, `#[cfg(kani_slow)]`):**
For any runtime power-of-two `align = 2^k`, `prefix < align`,
`phase = offset & (align - 1)`, `alignedOffset = offset - phase`, and
`sizeBase = alignedOffset | prefix`:
1. `sizeBase = alignedOffset + prefix` (bitwise OR is disjoint addition),
2. `round_down(sizeBase, 2^k) | phase = offset` (matching
   `TrailingSliceLayout::size_offset`),
3. `sizeBase + roundUp(phase + trailingSize, 2^k) = prefix + (offset +
   trailingSize + paddingNeededFor(offset + trailingSize, 2^k))` (unbounded
   normal-form formula identity; `size_for_elems`'s `max_trailing_bytes` path
   and finite-`usize` checked/`Option` overflow agreement are not modeled). -/
theorem trailing_slice_layout_normal_form
    {k prefixVal offset trailingSize : Nat}
    (hPref : prefixVal < pow2W k) :
    let phase := Nat.land offset (pow2W k - 1)
    let alignedOffset := offset - phase
    let sizeBase := Nat.lor alignedOffset prefixVal
    let sizeOffset :=
      Nat.lor (sizeBase - Nat.land sizeBase (pow2W k - 1)) phase
    sizeBase = alignedOffset + prefixVal ∧
    sizeOffset = offset ∧
    sizeBase + rtaRoundUp (phase + trailingSize) k =
      prefixVal +
        (offset + trailingSize +
          rtaPaddingNeededFor (offset + trailingSize) k) := by
  intro phase alignedOffset sizeBase sizeOffset
  have hPhaseMod : phase = Nat.mod offset (pow2W k) :=
    land_two_pow_sub_one_eq_mod offset k
  have hDivMod : Nat.div offset (pow2W k) * pow2W k + phase = offset := by
    rw [hPhaseMod, Nat.mul_comm]; exact Nat.div_add_mod offset (pow2W k)
  have hAligned : alignedOffset = Nat.div offset (pow2W k) * pow2W k := by
    have hSub : (Nat.div offset (pow2W k) * pow2W k + phase) - phase =
        Nat.div offset (pow2W k) * pow2W k :=
      Nat.add_sub_cancel _ phase
    rw [hDivMod] at hSub
    exact hSub
  have hOr : sizeBase = alignedOffset + prefixVal := by
    dsimp only [sizeBase]
    rw [hAligned]
    exact rta_lor_aligned_low hPref
  have hBaseMod : Nat.land sizeBase (pow2W k - 1) = prefixVal := by
    change Nat.land sizeBase (Nat.pow 2 k - 1) = prefixVal
    rw [land_two_pow_sub_one_eq_mod sizeBase k, hOr, hAligned, Nat.add_comm]
    have hM :
        Nat.mod (prefixVal + Nat.div offset (pow2W k) * pow2W k) (pow2W k) =
          Nat.mod prefixVal (pow2W k) :=
      Nat.add_mul_mod_self_right prefixVal (Nat.div offset (pow2W k)) (pow2W k)
    change Nat.mod (prefixVal + Nat.div offset (pow2W k) * pow2W k) (pow2W k) =
      prefixVal
    rw [hM, nat_mod_eq_of_lt hPref]
  have hOff : sizeOffset = offset := by
    dsimp only [sizeOffset]
    rw [hBaseMod, hOr, Nat.add_sub_cancel, hAligned]
    have hPhaseLt : phase < pow2W k := by
      rw [hPhaseMod]; exact nat_mod_lt offset (rta_pow2_pos k)
    rw [rta_lor_aligned_low hPhaseLt]
    exact hDivMod
  have hSize :
      sizeBase + rtaRoundUp (phase + trailingSize) k =
        prefixVal +
          (offset + trailingSize +
            rtaPaddingNeededFor (offset + trailingSize) k) := by
    rw [← rta_roundUp_eq_add_paddingNeededFor (offset + trailingSize) k]
    have hRhs :
        rtaRoundUp (offset + trailingSize) k =
          Nat.div offset (pow2W k) * pow2W k +
            rtaRoundUp (phase + trailingSize) k := by
      have hOffEq : offset + trailingSize =
          Nat.div offset (pow2W k) * pow2W k + (phase + trailingSize) := by
        rw [← Nat.add_assoc, hDivMod]
      rw [hOffEq]
      exact rta_roundUp_add_mul (Nat.div offset (pow2W k))
        (phase + trailingSize) k
    rw [hOr, hAligned, hRhs,
        Nat.add_comm (Nat.div offset (pow2W k) * pow2W k) prefixVal,
        Nat.add_assoc]
  exact ⟨hOr, hOff, hSize⟩

/-! ## 2. Runtime-Alignment `OpenRulePack` Extensions (`ruleId` `40..42`) -/

private theorem rta_resolveFreezeOp_eq_of_nonFreeze (envFrz : Nat → Nat)
    (op : CoreOp) (h : OpTag.beq op.tag (.ctrl .freeze) = false) :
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
      | freeze => cases h
      | guardTrap => rfl
      | trapAlways => rfl
      | ext => rfl

private theorem rta_checkCoreLit_resolve (envFrz : Nat → Nat)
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
    dsimp only at h
    dsimp only [resolveFreezeNode]
    cases hArgs : d.args with
    | cons _ _ => rw [hArgs] at h; nomatch h
    | nil =>
      rw [hArgs] at h
      dsimp only at h
      cases hC : (OpTag.beq d.op.tag (.ctrl .lit) && Nat.beq d.op.width w) with
      | false => rw [hC] at h; nomatch h
      | true =>
        rw [hC] at h
        have hTag := opTag_eq_of_beq (bool_and_left hC)
        have hNf : OpTag.beq d.op.tag (.ctrl .freeze) = false := by
          rw [hTag]; rfl
        rw [rta_resolveFreezeOp_eq_of_nonFreeze envFrz d.op hNf, hC]
        exact h

private theorem rta_checkNodeWidth_resolve (envFrz : Nat → Nat)
    (arena : IdxTrie CoreNode) (nid w : Nat)
    (h : checkNodeWidth arena nid w = true) :
    checkNodeWidth (resolveFreezeArena envFrz arena) nid w = true := by
  dsimp only [checkNodeWidth, resolveFreezeArena] at h
  dsimp only [checkNodeWidth, resolveFreezeArena]
  rw [idxTrieGet_map17]
  cases hG : idxTrieGet arena nid with
  | none => rw [hG] at h; nomatch h
  | some d =>
    rw [hG] at h
    dsimp only [resolveFreezeNode]
    rw [resolveFreezeOp_width]
    exact h

private theorem rta_getCoreUnOp_resolve (envFrz : Nat → Nat)
    (arena : IdxTrie CoreNode) (nid : Nat) :
    getCoreUnOp (resolveFreezeArena envFrz arena) nid =
      Option.map (fun p => (resolveFreezeOp envFrz p.1, p.2))
        (getCoreUnOp arena nid) := by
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

private theorem rta_getCoreBinOp_resolve (envFrz : Nat → Nat)
    (arena : IdxTrie CoreNode) (nid : Nat) :
    getCoreBinOp (resolveFreezeArena envFrz arena) nid =
      Option.map (fun p => (resolveFreezeOp envFrz p.1, p.2))
        (getCoreBinOp arena nid) := by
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

private theorem rta_checkCoreUn1_resolve (envFrz : Nat → Nat)
    (arena : IdxTrie CoreNode) (nid : Nat) (expOp : CoreOp) (x0 : Nat)
    (hNf : OpTag.beq expOp.tag (.ctrl .freeze) = false)
    (h : checkCoreUn1 arena nid expOp x0 = true) :
    checkCoreUn1 (resolveFreezeArena envFrz arena) nid expOp x0 = true := by
  dsimp only [checkCoreUn1] at h
  dsimp only [checkCoreUn1]
  rw [rta_getCoreUnOp_resolve]
  cases hU : getCoreUnOp arena nid with
  | none => rw [hU] at h; nomatch h
  | some p =>
    cases p with
    | mk op a0 =>
      rw [hU] at h
      have hOp := coreOp_eq_of_beq (bool_and_left h)
      have hA0 := bool_and_right h
      dsimp only [Option.map]
      rw [hOp, rta_resolveFreezeOp_eq_of_nonFreeze envFrz expOp hNf,
          coreOp_beq_refl, hA0]
      rfl

private theorem rta_checkCoreBin1_resolve (envFrz : Nat → Nat)
    (arena : IdxTrie CoreNode) (nid : Nat) (expOp : CoreOp) (x0 x1 : Nat)
    (hNf : OpTag.beq expOp.tag (.ctrl .freeze) = false)
    (h : checkCoreBin1 arena nid expOp x0 x1 = true) :
    checkCoreBin1 (resolveFreezeArena envFrz arena) nid expOp x0 x1 = true := by
  dsimp only [checkCoreBin1] at h
  dsimp only [checkCoreBin1]
  rw [rta_getCoreBinOp_resolve]
  cases hB : getCoreBinOp arena nid with
  | none => rw [hB] at h; nomatch h
  | some p =>
    cases p with
    | mk op aa =>
      cases aa with
      | mk a0 a1 =>
        rw [hB] at h
        have c1 := bool_and_left h
        have hOp := coreOp_eq_of_beq (bool_and_left c1)
        have hA0 := bool_and_right c1
        have hA1 := bool_and_right h
        dsimp only [Option.map]
        rw [hOp, rta_resolveFreezeOp_eq_of_nonFreeze envFrz expOp hNf,
            coreOp_beq_refl, hA0, hA1]
        rfl

private theorem rta_checkNodeSafeOneStep_resolve (envFrz : Nat → Nat)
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

private theorem rta_isKnownSafe_resolve (envFrz : Nat → Nat)
    (arena : IdxTrie CoreNode) (safe : IdxTrie Nat) (nid : Nat)
    (h : isKnownSafe arena safe nid = true) :
    isKnownSafe (resolveFreezeArena envFrz arena) safe nid = true := by
  dsimp only [isKnownSafe] at h
  dsimp only [isKnownSafe]
  cases hS : idxTrieGet safe nid with
  | none =>
    rw [hS] at h; rw [rta_checkNodeSafeOneStep_resolve]; exact h
  | some st =>
    rw [hS] at h; dsimp only at h; dsimp only
    cases hEq : Nat.beq st nid with
    | true => rfl
    | false =>
      rw [hEq] at h; rw [rta_checkNodeSafeOneStep_resolve]; exact h

/-- Shared checker verifying that `alignNode` is a safe `w`-bit runtime
power-of-two node (`w > 0`) with `lit1Node = 1`, `maskNode = align -_w 1`,
`invNode = !mask`, `andSelfNode = align & mask`, and proven context facts
`CoreFact.nonzero alignNode` (at `fNz`) and `CoreFact.ltConst andSelfNode 1`
(at `fPow2`). -/
@[expose] def checkRuntimeAlignCtx (arena : IdxTrie CoreNode)
    (ctx : IdxTrie CoreFact) (safe : IdxTrie Nat)
    (w alignNode lit1Node maskNode invNode andSelfNode fNz fPow2 : Nat) :
    Bool :=
  Nat.blt 0 w &&
  isKnownSafe arena safe alignNode &&
  checkNodeWidth arena alignNode w &&
  checkCoreLit arena lit1Node w 1 &&
  checkCoreBin1 arena maskNode (CoreOp.subWrap w) alignNode lit1Node &&
  checkCoreUn1 arena invNode (CoreOp.bitNot w) maskNode &&
  checkCoreBin1 arena andSelfNode (CoreOp.land w) alignNode maskNode &&
  (match idxTrieGet ctx fNz with
   | some (.nonzero gn) => Nat.beq gn alignNode
   | _ => false) &&
  (match idxTrieGet ctx fPow2 with
   | some (.ltConst ga gb) => Nat.beq ga andSelfNode && Nat.beq gb 1
   | _ => false)

private theorem rta_checkRuntimeAlignCtx_resolve (envFrz : Nat → Nat)
    (arena : IdxTrie CoreNode) (ctx : IdxTrie CoreFact) (safe : IdxTrie Nat)
    (w alignNode lit1Node maskNode invNode andSelfNode fNz fPow2 : Nat)
    (h : checkRuntimeAlignCtx arena ctx safe w alignNode lit1Node maskNode
      invNode andSelfNode fNz fPow2 = true) :
    checkRuntimeAlignCtx (resolveFreezeArena envFrz arena) ctx safe w
      alignNode lit1Node maskNode invNode andSelfNode fNz fPow2 = true := by
  dsimp only [checkRuntimeAlignCtx] at h
  dsimp only [checkRuntimeAlignCtx]
  have hFP2 := bool_and_right h; have c7 := bool_and_left h
  have hFNz := bool_and_right c7; have c6 := bool_and_left c7
  have hAndS := bool_and_right c6; have c5 := bool_and_left c6
  have hInv := bool_and_right c5; have c4 := bool_and_left c5
  have hMask := bool_and_right c4; have c3 := bool_and_left c4
  have hLit1 := bool_and_right c3; have c2 := bool_and_left c3
  have hWidth := bool_and_right c2; have c1 := bool_and_left c2
  have hSafeA := bool_and_right c1; have hWPos := bool_and_left c1
  rw [hWPos, rta_isKnownSafe_resolve envFrz arena safe alignNode hSafeA,
      rta_checkNodeWidth_resolve envFrz arena alignNode w hWidth,
      rta_checkCoreLit_resolve envFrz arena lit1Node w 1 hLit1,
      rta_checkCoreBin1_resolve envFrz arena maskNode (CoreOp.subWrap w)
        alignNode lit1Node rfl hMask,
      rta_checkCoreUn1_resolve envFrz arena invNode (CoreOp.bitNot w)
        maskNode rfl hInv,
      rta_checkCoreBin1_resolve envFrz arena andSelfNode (CoreOp.land w)
        alignNode maskNode rfl hAndS,
      hFNz, hFP2]
  rfl

/-- Shared soundness theorem for `checkRuntimeAlignCtx`: `alignNode` cannot
trap/UB; when `.poison`, both `maskNode` and `invNode` evaluate to `.poison`;
when `.ok av`, `av = 2^k` for some `k < w`, `maskNode = .ok (maskW k)`, and
`invNode = .ok (wordW w (maskW w - maskW k))`. -/
private theorem rta_eval_runtimeAlign (env : Nat → Nat)
    (arena : IdxTrie CoreNode) (ctx : IdxTrie CoreFact) (safe : IdxTrie Nat)
    (hCtx : CoreCtxTrieHolds env arena ctx)
    (hSafe : SafeTrieHolds env arena safe)
    {w alignNode lit1Node maskNode invNode andSelfNode fNz fPow2 : Nat}
    (h : checkRuntimeAlignCtx arena ctx safe w alignNode lit1Node maskNode
      invNode andSelfNode fNz fPow2 = true) :
    match evalCoreNode env arena alignNode with
    | .trap _ => False
    | .immediateUB => False
    | .poison =>
      evalCoreNode env arena maskNode = .poison ∧
      evalCoreNode env arena invNode = .poison
    | .ok av =>
      ∃ k, k < w ∧ av = pow2W k ∧
        evalCoreNode env arena maskNode = .ok (maskW k) ∧
        evalCoreNode env arena invNode =
          .ok (wordW w (maskW w - maskW k)) := by
  dsimp only [checkRuntimeAlignCtx] at h
  have hFP2 := bool_and_right h; have c7 := bool_and_left h
  have hFNz := bool_and_right c7; have c6 := bool_and_left c7
  have hAndSEv := checkCoreBin1_eval env arena (bool_and_right c6)
  have c5 := bool_and_left c6
  have hInvEv := checkCoreUn1_eval env arena (bool_and_right c5)
  have c4 := bool_and_left c5
  have hMaskEv := checkCoreBin1_eval env arena (bool_and_right c4)
  have c3 := bool_and_left c4
  have hLit1Ev := checkCoreLit_eval env arena (bool_and_right c3)
  have c2 := bool_and_left c3
  have hWNode := checkNodeWidth_sound (bool_and_right c2)
  have c1 := bool_and_left c2
  have hASafe := isKnownSafe_sound env arena hSafe (bool_and_right c1)
  have hWPos : 0 < w := (nat_blt_iff 0 w).1 (bool_and_left c1)
  have h1Lt : 1 < pow2W w := by
    cases w with
    | zero => exact False.elim (Nat.lt_irrefl 0 hWPos)
    | succ w' =>
      rw [rta_pow2_succ]
      have hP := rta_pow2_pos w'
      exact Nat.lt_of_lt_of_le (Nat.lt_succ_self 1)
        (Nat.mul_le_mul_left 2 hP)
  have hNzFact : CoreFactHolds env arena (.nonzero alignNode) := by
    cases hG : idxTrieGet ctx fNz with
    | none => rw [hG] at hFNz; nomatch hFNz
    | some fc =>
      rw [hG] at hFNz
      have hF := hCtx (idxToPos16 fNz) fc hG
      cases fc with
      | nonzero gn =>
        rw [nat_eq_of_beq hFNz] at hF; exact hF
      | ltPow2 _ _ => nomatch hFNz
      | ltConst _ _ => nomatch hFNz
      | geConst _ _ => nomatch hFNz
      | addNoOverflow _ _ _ => nomatch hFNz
      | subNoUnderflow _ _ => nomatch hFNz
      | mulNoOverflow _ _ _ => nomatch hFNz
  have hPow2Fact : CoreFactHolds env arena (.ltConst andSelfNode 1) := by
    cases hG : idxTrieGet ctx fPow2 with
    | none => rw [hG] at hFP2; nomatch hFP2
    | some fc =>
      rw [hG] at hFP2
      have hF := hCtx (idxToPos16 fPow2) fc hG
      cases fc with
      | ltConst ga gb =>
        rw [nat_eq_of_beq (bool_and_left hFP2),
            nat_eq_of_beq (bool_and_right hFP2)] at hF
        exact hF
      | ltPow2 _ _ => nomatch hFP2
      | geConst _ _ => nomatch hFP2
      | nonzero _ => nomatch hFP2
      | addNoOverflow _ _ _ => nomatch hFP2
      | subNoUnderflow _ _ => nomatch hFP2
      | mulNoOverflow _ _ _ => nomatch hFP2
  have hWT := evalCoreNode_wellTyped_of_width env arena hWNode
  cases hA : evalCoreNode env arena alignNode with
  | trap _ => rw [hA] at hASafe; exact False.elim hASafe
  | immediateUB => rw [hA] at hASafe; exact False.elim hASafe
  | poison =>
    rw [hA, hLit1Ev] at hMaskEv
    dsimp only [evalCoreOp, CoreOp.subWrap, evalArithAtomW, withArg2,
      evalBinaryW, ValOutcome.seq2, ValOutcome.bind] at hMaskEv
    rw [hMaskEv] at hInvEv
    exact ⟨hMaskEv, hInvEv⟩
  | ok av =>
    rw [hA] at hWT
    have hAvLt : av < pow2W w := hWT
    have hAvPos : 0 < av := hNzFact av hA
    rw [hA, hLit1Ev] at hMaskEv
    dsimp only [evalCoreOp, CoreOp.subWrap, evalArithAtomW, withArg2,
      evalBinaryW, ValOutcome.seq2, ValOutcome.bind] at hMaskEv
    rw [wordW_of_lt hAvLt, wordW_of_lt h1Lt, wordW_of_lt h1Lt,
        rta_subWrap_one hAvPos hAvLt] at hMaskEv
    rw [hA, hMaskEv] at hAndSEv
    dsimp only [evalCoreOp, CoreOp.land, evalBitOpW, withArg2, evalBinaryW,
      ValOutcome.seq2, ValOutcome.bind] at hAndSEv
    have hPredLt : av - 1 < pow2W w :=
      Nat.lt_of_le_of_lt (Nat.sub_le av 1) hAvLt
    rw [wordW_of_lt hAvLt, wordW_of_lt hPredLt] at hAndSEv
    have hLandLt1 : Nat.land av (av - 1) < 1 := hPow2Fact _ hAndSEv
    have hLandZero : Nat.land av (av - 1) = 0 :=
      Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ hLandLt1)
    cases nat_pow2_of_land_pred_eq_zero hAvPos hLandZero with
    | intro k hAk =>
      have hKLt : k < w := nat_pow2_lt_of_lt_pow2 (by rw [← hAk]; exact hAvLt)
      rw [hAk] at hMaskEv
      rw [hMaskEv] at hInvEv
      dsimp only [evalCoreOp, CoreOp.bitNot, evalBitOpW, withArg1, evalUnaryW,
        ValOutcome.bind] at hInvEv
      have hMkLt : maskW k < pow2W w := by
        dsimp only [maskW]; rw [← hAk]; exact hPredLt
      have hInvLt : maskW w - maskW k < pow2W w :=
        Nat.lt_of_le_of_lt (Nat.sub_le (maskW w) (maskW k))
          (Nat.sub_lt (rta_pow2_pos w) (by decide))
      change evalCoreNode env arena invNode =
        .ok (maskW w - wordW w (maskW k)) at hInvEv
      rw [wordW_of_lt hMkLt, ← wordW_of_lt hInvLt] at hInvEv
      exact ⟨k, hKLt, hAk, hMaskEv, hInvEv⟩

/-- Check whether `nid` is `BitAnd safeX invNode` at width `w`. -/
@[expose] def checkSafeRuntimeHiMasked (arena : IdxTrie CoreNode)
    (safe : IdxTrie Nat) (nid w invNode : Nat) : Bool :=
  match getCoreBinOp arena nid with
  | some (op, xNode, inv) =>
    CoreOp.beq op (CoreOp.land w) &&
    isKnownSafe arena safe xNode &&
    Nat.beq inv invNode
  | none => false

private theorem rta_checkSafeRuntimeHiMasked_resolve (envFrz : Nat → Nat)
    (arena : IdxTrie CoreNode) (safe : IdxTrie Nat) (nid w invNode : Nat)
    (h : checkSafeRuntimeHiMasked arena safe nid w invNode = true) :
    checkSafeRuntimeHiMasked (resolveFreezeArena envFrz arena) safe nid w
      invNode = true := by
  dsimp only [checkSafeRuntimeHiMasked] at h
  dsimp only [checkSafeRuntimeHiMasked]
  rw [rta_getCoreBinOp_resolve]
  cases hB : getCoreBinOp arena nid with
  | none => rw [hB] at h; nomatch h
  | some p =>
    cases p with
    | mk op q =>
      cases q with
      | mk xNode inv =>
        rw [hB] at h; dsimp only at h
        have hInvEq := bool_and_right h
        have hPre := bool_and_left h
        have hXSafe := bool_and_right hPre
        have hOp := coreOp_eq_of_beq (bool_and_left hPre)
        dsimp only [Option.map]
        rw [hOp, rta_resolveFreezeOp_eq_of_nonFreeze envFrz (CoreOp.land w) rfl,
            coreOp_beq_refl,
            rta_isKnownSafe_resolve envFrz arena safe xNode hXSafe, hInvEq]
        rfl

private theorem rta_eval_safeRuntimeHiMasked_poison (env : Nat → Nat)
    (arena : IdxTrie CoreNode) (safe : IdxTrie Nat)
    (hSafe : SafeTrieHolds env arena safe) {nid w invNode : Nat}
    (hChk : checkSafeRuntimeHiMasked arena safe nid w invNode = true)
    (hInvP : evalCoreNode env arena invNode = .poison) :
    evalCoreNode env arena nid = .poison := by
  dsimp only [checkSafeRuntimeHiMasked] at hChk
  cases hB : getCoreBinOp arena nid with
  | none => rw [hB] at hChk; nomatch hChk
  | some p =>
    cases p with
    | mk op q =>
      cases q with
      | mk xNode inv =>
        rw [hB] at hChk; dsimp only at hChk
        have hInvEq := nat_eq_of_beq (bool_and_right hChk)
        have hPre := bool_and_left hChk
        have hXSafe := isKnownSafe_sound env arena hSafe (bool_and_right hPre)
        have hOp := coreOp_eq_of_beq (bool_and_left hPre)
        rw [getCoreBinOp_eval env arena hB, hOp, hInvEq, hInvP]
        cases hX : evalCoreNode env arena xNode with
        | trap _ => rw [hX] at hXSafe; exact False.elim hXSafe
        | immediateUB => rw [hX] at hXSafe; exact False.elim hXSafe
        | poison => rfl
        | ok _ => rfl

private theorem rta_eval_safeRuntimeHiMasked_ok (env : Nat → Nat)
    (arena : IdxTrie CoreNode) (safe : IdxTrie Nat)
    (hSafe : SafeTrieHolds env arena safe) {nid w invNode iv : Nat}
    (hChk : checkSafeRuntimeHiMasked arena safe nid w invNode = true)
    (hInvOk : evalCoreNode env arena invNode = .ok iv) :
    match evalCoreNode env arena nid with
    | .ok v => ∃ x, v = Nat.land (wordW w x) (wordW w iv)
    | .poison => True
    | .trap _ => False
    | .immediateUB => False := by
  dsimp only [checkSafeRuntimeHiMasked] at hChk
  cases hB : getCoreBinOp arena nid with
  | none => rw [hB] at hChk; nomatch hChk
  | some p =>
    cases p with
    | mk op q =>
      cases q with
      | mk xNode inv =>
        rw [hB] at hChk; dsimp only at hChk
        have hInvEq := nat_eq_of_beq (bool_and_right hChk)
        have hPre := bool_and_left hChk
        have hXSafe := isKnownSafe_sound env arena hSafe (bool_and_right hPre)
        have hOp := coreOp_eq_of_beq (bool_and_left hPre)
        rw [getCoreBinOp_eval env arena hB, hOp, hInvEq, hInvOk]
        cases hX : evalCoreNode env arena xNode with
        | trap _ => rw [hX] at hXSafe; exact False.elim hXSafe
        | immediateUB => rw [hX] at hXSafe; exact False.elim hXSafe
        | poison => exact True.intro
        | ok xv => exact ⟨xv, rfl⟩

/-- **Runtime Round-Down Phase Preservation (`ruleId := 40`, `.refines`):**
For safe runtime power-of-two `align` (`nonzero align` at `fIdx`,
`ltConst (align & (align - 1)) 1` at `imm0`) and safe `x, y`:
`(((x &_w !(align -_w 1)) +_w y) &_w (align -_w 1)) ⊑ (y &_w (align -_w 1))`.
Witness: `w = width`, `n0 = align`, `n1 = lit1`, `n2 = mask`, `n3 = invMask`,
`n4 = andSelf`, `fIdx = fNz`, `imm0 = fPow2`. -/
@[expose] def specRuntimeRoundDownAddMask :
    OpenRuleSpec CoreRuleWitness where
  ruleId := 40
  polarity := .refines
  check := fun arena ctx safe lhs rhs cw =>
    checkRuntimeAlignCtx arena ctx safe cw.w cw.n0 cw.n1 cw.n2 cw.n3 cw.n4
      cw.fIdx cw.imm0 &&
    match getCoreBinOp arena lhs with
    | some (opOut, addNode, maskOut) =>
      CoreOp.beq opOut (CoreOp.land cw.w) &&
      Nat.beq maskOut cw.n2 &&
      match getCoreBinOp arena addNode with
      | some (opAdd, rdNode, yNode) =>
        CoreOp.beq opAdd (CoreOp.addWrap cw.w) &&
        checkSafeRuntimeHiMasked arena safe rdNode cw.w cw.n3 &&
        isKnownSafe arena safe yNode &&
        checkCoreBin1 arena rhs (CoreOp.land cw.w) yNode cw.n2
      | none => false
    | none => false

theorem specRuntimeRoundDownAddMask_sound :
    OpenRuleSound CoreRuleWitness specRuntimeRoundDownAddMask := by
  intro env arena ctx safe lhs rhs cw hCtx hSafe hChk
  dsimp only [specRuntimeRoundDownAddMask] at hChk
  have hAlignEv := rta_eval_runtimeAlign env arena ctx safe hCtx hSafe
    (bool_and_left hChk)
  have hLhsPart := bool_and_right hChk
  dsimp only [specRuntimeRoundDownAddMask, ValOutcome.evalRel]
  cases hOut : getCoreBinOp arena lhs with
  | none => rw [hOut] at hLhsPart; nomatch hLhsPart
  | some pOut =>
    cases pOut with
    | mk opOut qOut =>
      cases qOut with
      | mk addNode maskOut =>
        rw [hOut] at hLhsPart; dsimp only at hLhsPart
        have hAddPart := bool_and_right hLhsPart
        have hOutPre := bool_and_left hLhsPart
        have hMaskEq := nat_eq_of_beq (bool_and_right hOutPre)
        have hOpOut := coreOp_eq_of_beq (bool_and_left hOutPre)
        cases hAdd : getCoreBinOp arena addNode with
        | none => rw [hAdd] at hAddPart; nomatch hAddPart
        | some pAdd =>
          cases pAdd with
          | mk opAdd qAdd =>
            cases qAdd with
            | mk rdNode yNode =>
              rw [hAdd] at hAddPart; dsimp only at hAddPart
              have hRhsEv := checkCoreBin1_eval env arena
                (bool_and_right hAddPart)
              have c2 := bool_and_left hAddPart
              have hYSafe := isKnownSafe_sound env arena hSafe
                (bool_and_right c2)
              have c1 := bool_and_left c2
              have hRdChk := bool_and_right c1
              have hOpAdd := coreOp_eq_of_beq (bool_and_left c1)
              rw [getCoreBinOp_eval env arena hOut, hOpOut, hMaskEq,
                  getCoreBinOp_eval env arena hAdd, hOpAdd, hRhsEv]
              cases hA : evalCoreNode env arena cw.n0 with
              | trap _ => rw [hA] at hAlignEv; exact False.elim hAlignEv
              | immediateUB => rw [hA] at hAlignEv; exact False.elim hAlignEv
              | poison =>
                rw [hA] at hAlignEv
                have hRdP := rta_eval_safeRuntimeHiMasked_poison env arena safe
                  hSafe hRdChk hAlignEv.2
                rw [hRdP, hAlignEv.1]
                cases hY : evalCoreNode env arena yNode with
                | trap _ => rw [hY] at hYSafe; exact False.elim hYSafe
                | immediateUB => rw [hY] at hYSafe; exact False.elim hYSafe
                | poison => exact True.intro
                | ok _ => exact True.intro
              | ok av =>
                rw [hA] at hAlignEv
                cases hAlignEv with
                | intro k hRest =>
                  have hK := hRest.1
                  have hMaskOk := hRest.2.2.1
                  have hInvOk := hRest.2.2.2
                  have hRdEv := rta_eval_safeRuntimeHiMasked_ok env arena safe
                    hSafe hRdChk hInvOk
                  rw [hMaskOk]
                  cases hRd : evalCoreNode env arena rdNode with
                  | trap _ => rw [hRd] at hRdEv; exact False.elim hRdEv
                  | immediateUB => rw [hRd] at hRdEv; exact False.elim hRdEv
                  | poison =>
                    cases hY : evalCoreNode env arena yNode with
                    | trap _ => rw [hY] at hYSafe; exact False.elim hYSafe
                    | immediateUB =>
                      rw [hY] at hYSafe; exact False.elim hYSafe
                    | poison => exact True.intro
                    | ok _ => exact True.intro
                  | ok rdv =>
                    rw [hRd] at hRdEv
                    cases hRdEv with
                    | intro xv hRdvEq =>
                      cases hY : evalCoreNode env arena yNode with
                      | trap _ => rw [hY] at hYSafe; exact False.elim hYSafe
                      | immediateUB =>
                        rw [hY] at hYSafe; exact False.elim hYSafe
                      | poison => exact True.intro
                      | ok yv =>
                        dsimp only [evalCoreOp, CoreOp.land, CoreOp.addWrap,
                          evalBitOpW, evalArithAtomW, withArg2, evalBinaryW,
                          ValOutcome.seq2, ValOutcome.bind, ValOutcome.Refines]
                        have hMkLt : maskW k < pow2W cw.w :=
                          Nat.lt_of_lt_of_le
                            (Nat.sub_lt (rta_pow2_pos k) (by decide))
                            (rta_pow2_le_of_le (Nat.le_of_lt hK))
                        have hRdLt : rdv < pow2W cw.w := by
                          rw [hRdvEq]
                          exact Nat.lt_of_le_of_lt (land_le_left _ _)
                            (wordW_lt cw.w xv)
                        rw [wordW_of_lt hRdLt, wordW_of_lt hMkLt, hRdvEq,
                            wordW_idem, wordW_idem]
                        exact rta_add_hiMasked_land_mask hK xv yv

theorem specRuntimeRoundDownAddMask_oraclePreserving :
    OraclePreservingSpec specRuntimeRoundDownAddMask := by
  intro envFrz arena ctx safe lhs rhs cw h
  dsimp only [specRuntimeRoundDownAddMask] at h
  dsimp only [specRuntimeRoundDownAddMask]
  have hLhsPart := bool_and_right h
  rw [rta_checkRuntimeAlignCtx_resolve envFrz arena ctx safe cw.w cw.n0 cw.n1
        cw.n2 cw.n3 cw.n4 cw.fIdx cw.imm0 (bool_and_left h),
      Bool.true_and, rta_getCoreBinOp_resolve]
  cases hOut : getCoreBinOp arena lhs with
  | none => rw [hOut] at hLhsPart; nomatch hLhsPart
  | some pOut =>
    cases pOut with
    | mk opOut qOut =>
      cases qOut with
      | mk addNode maskOut =>
        rw [hOut] at hLhsPart; dsimp only at hLhsPart
        have hAddPart := bool_and_right hLhsPart
        have hOutPre := bool_and_left hLhsPart
        have hMaskEq := bool_and_right hOutPre
        have hOpOut := coreOp_eq_of_beq (bool_and_left hOutPre)
        dsimp only [Option.map]
        rw [hOpOut,
            rta_resolveFreezeOp_eq_of_nonFreeze envFrz (CoreOp.land cw.w) rfl,
            coreOp_beq_refl, hMaskEq, Bool.true_and, Bool.true_and,
            rta_getCoreBinOp_resolve]
        cases hAdd : getCoreBinOp arena addNode with
        | none => rw [hAdd] at hAddPart; nomatch hAddPart
        | some pAdd =>
          cases pAdd with
          | mk opAdd qAdd =>
            cases qAdd with
            | mk rdNode yNode =>
              rw [hAdd] at hAddPart; dsimp only at hAddPart
              have hRhs := bool_and_right hAddPart
              have c2 := bool_and_left hAddPart
              have hYSafe := bool_and_right c2
              have c1 := bool_and_left c2
              have hRdChk := bool_and_right c1
              have hOpAdd := coreOp_eq_of_beq (bool_and_left c1)
              dsimp only [Option.map]
              rw [hOpAdd,
                  rta_resolveFreezeOp_eq_of_nonFreeze envFrz
                    (CoreOp.addWrap cw.w) rfl,
                  coreOp_beq_refl,
                  rta_checkSafeRuntimeHiMasked_resolve envFrz arena safe rdNode
                    cw.w cw.n3 hRdChk,
                  rta_isKnownSafe_resolve envFrz arena safe yNode hYSafe,
                  rta_checkCoreBin1_resolve envFrz arena rhs (CoreOp.land cw.w)
                    yNode cw.n2 rfl hRhs]
              rfl

/-- **Runtime Aligned-Difference Mask Annihilation (`ruleId := 41`,
`.refines`):**
For safe runtime power-of-two `align` and safe `a, b`:
`(((a &_w !(align -_w 1)) -_w (b &_w !(align -_w 1))) &_w (align -_w 1)) ⊑ 0`.
Witness: `w = width`, `n0..n4 = align/lit1/mask/invMask/andSelf`,
`fIdx = fNz`, `imm0 = fPow2`, `imm1 = zeroLitNode`. -/
@[expose] def specRuntimeRoundDownSubMaskZero :
    OpenRuleSpec CoreRuleWitness where
  ruleId := 41
  polarity := .refines
  check := fun arena ctx safe lhs rhs cw =>
    checkRuntimeAlignCtx arena ctx safe cw.w cw.n0 cw.n1 cw.n2 cw.n3 cw.n4
      cw.fIdx cw.imm0 &&
    checkCoreLit arena cw.imm1 cw.w 0 &&
    Nat.beq rhs cw.imm1 &&
    match getCoreBinOp arena lhs with
    | some (opOut, diffNode, maskOut) =>
      CoreOp.beq opOut (CoreOp.land cw.w) &&
      Nat.beq maskOut cw.n2 &&
      match getCoreBinOp arena diffNode with
      | some (opSub, aNode, bNode) =>
        CoreOp.beq opSub (CoreOp.subWrap cw.w) &&
        checkSafeRuntimeHiMasked arena safe aNode cw.w cw.n3 &&
        checkSafeRuntimeHiMasked arena safe bNode cw.w cw.n3
      | none => false
    | none => false

theorem specRuntimeRoundDownSubMaskZero_sound :
    OpenRuleSound CoreRuleWitness specRuntimeRoundDownSubMaskZero := by
  intro env arena ctx safe lhs rhs cw hCtx hSafe hChk
  dsimp only [specRuntimeRoundDownSubMaskZero] at hChk
  have hLhsPart := bool_and_right hChk
  have c2 := bool_and_left hChk
  have hRhsEq := nat_eq_of_beq (bool_and_right c2)
  have c1 := bool_and_left c2
  have hLit0 := checkCoreLit_eval env arena (bool_and_right c1)
  have hAlignEv := rta_eval_runtimeAlign env arena ctx safe hCtx hSafe
    (bool_and_left c1)
  dsimp only [specRuntimeRoundDownSubMaskZero, ValOutcome.evalRel]
  rw [hRhsEq, hLit0]
  cases hOut : getCoreBinOp arena lhs with
  | none => rw [hOut] at hLhsPart; nomatch hLhsPart
  | some pOut =>
    cases pOut with
    | mk opOut qOut =>
      cases qOut with
      | mk diffNode maskOut =>
        rw [hOut] at hLhsPart; dsimp only at hLhsPart
        have hDiffPart := bool_and_right hLhsPart
        have hOutPre := bool_and_left hLhsPart
        have hMaskEq := nat_eq_of_beq (bool_and_right hOutPre)
        have hOpOut := coreOp_eq_of_beq (bool_and_left hOutPre)
        cases hDiff : getCoreBinOp arena diffNode with
        | none => rw [hDiff] at hDiffPart; nomatch hDiffPart
        | some pDiff =>
          cases pDiff with
          | mk opSub qDiff =>
            cases qDiff with
            | mk aNode bNode =>
              rw [hDiff] at hDiffPart; dsimp only at hDiffPart
              have hBChk := bool_and_right hDiffPart
              have hSubPre := bool_and_left hDiffPart
              have hAChk := bool_and_right hSubPre
              have hOpSub := coreOp_eq_of_beq (bool_and_left hSubPre)
              rw [getCoreBinOp_eval env arena hOut, hOpOut, hMaskEq,
                  getCoreBinOp_eval env arena hDiff, hOpSub]
              cases hA : evalCoreNode env arena cw.n0 with
              | trap _ => rw [hA] at hAlignEv; exact False.elim hAlignEv
              | immediateUB => rw [hA] at hAlignEv; exact False.elim hAlignEv
              | poison =>
                rw [hA] at hAlignEv
                have hAP := rta_eval_safeRuntimeHiMasked_poison env arena safe
                  hSafe hAChk hAlignEv.2
                have hBP := rta_eval_safeRuntimeHiMasked_poison env arena safe
                  hSafe hBChk hAlignEv.2
                rw [hAP, hBP, hAlignEv.1]; exact True.intro
              | ok av =>
                rw [hA] at hAlignEv
                cases hAlignEv with
                | intro k hRest =>
                  have hK := hRest.1
                  have hMaskOk := hRest.2.2.1
                  have hInvOk := hRest.2.2.2
                  have hAEv := rta_eval_safeRuntimeHiMasked_ok env arena safe
                    hSafe hAChk hInvOk
                  have hBEv := rta_eval_safeRuntimeHiMasked_ok env arena safe
                    hSafe hBChk hInvOk
                  rw [hMaskOk]
                  cases hAN : evalCoreNode env arena aNode with
                  | trap _ => rw [hAN] at hAEv; exact False.elim hAEv
                  | immediateUB => rw [hAN] at hAEv; exact False.elim hAEv
                  | poison =>
                    cases hBN : evalCoreNode env arena bNode with
                    | trap _ => rw [hBN] at hBEv; exact False.elim hBEv
                    | immediateUB => rw [hBN] at hBEv; exact False.elim hBEv
                    | poison => exact True.intro
                    | ok _ => exact True.intro
                  | ok av1 =>
                    rw [hAN] at hAEv
                    cases hAEv with
                    | intro xv hAv1Eq =>
                      cases hBN : evalCoreNode env arena bNode with
                      | trap _ => rw [hBN] at hBEv; exact False.elim hBEv
                      | immediateUB => rw [hBN] at hBEv; exact False.elim hBEv
                      | poison => exact True.intro
                      | ok bv1 =>
                        rw [hBN] at hBEv
                        cases hBEv with
                        | intro yv hBv1Eq =>
                          dsimp only [evalCoreOp, CoreOp.land, CoreOp.subWrap,
                            evalBitOpW, evalArithAtomW, withArg2, evalBinaryW,
                            ValOutcome.seq2, ValOutcome.bind,
                            ValOutcome.Refines]
                          have hMkLt : maskW k < pow2W cw.w :=
                            Nat.lt_of_lt_of_le
                              (Nat.sub_lt (rta_pow2_pos k) (by decide))
                              (rta_pow2_le_of_le (Nat.le_of_lt hK))
                          have hAv1Lt : av1 < pow2W cw.w := by
                            rw [hAv1Eq]
                            exact Nat.lt_of_le_of_lt (land_le_left _ _)
                              (wordW_lt cw.w xv)
                          have hBv1Lt : bv1 < pow2W cw.w := by
                            rw [hBv1Eq]
                            exact Nat.lt_of_le_of_lt (land_le_left _ _)
                              (wordW_lt cw.w yv)
                          rw [wordW_of_lt hAv1Lt, wordW_of_lt hBv1Lt,
                              wordW_of_lt hMkLt, hAv1Eq, hBv1Eq,
                              wordW_idem, wordW_idem,
                              rta_sub_hiMasked_land_mask_zero hK xv yv]
                          exact (wordW_of_lt (rta_pow2_pos cw.w)).symm

theorem specRuntimeRoundDownSubMaskZero_oraclePreserving :
    OraclePreservingSpec specRuntimeRoundDownSubMaskZero := by
  intro envFrz arena ctx safe lhs rhs cw h
  dsimp only [specRuntimeRoundDownSubMaskZero] at h
  dsimp only [specRuntimeRoundDownSubMaskZero]
  have hLhsPart := bool_and_right h
  have c2 := bool_and_left h
  have hRhs := bool_and_right c2
  have c1 := bool_and_left c2
  have hLit0 := bool_and_right c1
  have hAlign := bool_and_left c1
  rw [rta_checkRuntimeAlignCtx_resolve envFrz arena ctx safe cw.w cw.n0 cw.n1
        cw.n2 cw.n3 cw.n4 cw.fIdx cw.imm0 hAlign,
      rta_checkCoreLit_resolve envFrz arena cw.imm1 cw.w 0 hLit0, hRhs,
      Bool.true_and, Bool.true_and, Bool.true_and, rta_getCoreBinOp_resolve]
  cases hOut : getCoreBinOp arena lhs with
  | none => rw [hOut] at hLhsPart; nomatch hLhsPart
  | some pOut =>
    cases pOut with
    | mk opOut qOut =>
      cases qOut with
      | mk diffNode maskOut =>
        rw [hOut] at hLhsPart; dsimp only at hLhsPart
        have hDiffPart := bool_and_right hLhsPart
        have hOutPre := bool_and_left hLhsPart
        have hMaskEq := bool_and_right hOutPre
        have hOpOut := coreOp_eq_of_beq (bool_and_left hOutPre)
        dsimp only [Option.map]
        rw [hOpOut,
            rta_resolveFreezeOp_eq_of_nonFreeze envFrz (CoreOp.land cw.w) rfl,
            coreOp_beq_refl, hMaskEq, Bool.true_and, Bool.true_and,
            rta_getCoreBinOp_resolve]
        cases hDiff : getCoreBinOp arena diffNode with
        | none => rw [hDiff] at hDiffPart; nomatch hDiffPart
        | some pDiff =>
          cases pDiff with
          | mk opSub qDiff =>
            cases qDiff with
            | mk aNode bNode =>
              rw [hDiff] at hDiffPart; dsimp only at hDiffPart
              have hBChk := bool_and_right hDiffPart
              have hSubPre := bool_and_left hDiffPart
              have hAChk := bool_and_right hSubPre
              have hOpSub := coreOp_eq_of_beq (bool_and_left hSubPre)
              dsimp only [Option.map]
              rw [hOpSub,
                  rta_resolveFreezeOp_eq_of_nonFreeze envFrz
                    (CoreOp.subWrap cw.w) rfl,
                  coreOp_beq_refl,
                  rta_checkSafeRuntimeHiMasked_resolve envFrz arena safe aNode
                    cw.w cw.n3 hAChk,
                  rta_checkSafeRuntimeHiMasked_resolve envFrz arena safe bNode
                    cw.w cw.n3 hBChk]
              rfl

/-- **Runtime Element-Product Alignment (`ruleId := 42`, `.refines`):**
For safe runtime power-of-two `align` and safe `a, y`:
`(((a &_w !(align -_w 1)) *_w y) &_w (align -_w 1)) ⊑ 0`.
Witness: `w = width`, `n0..n4 = align/lit1/mask/invMask/andSelf`,
`fIdx = fNz`, `imm0 = fPow2`, `imm1 = zeroLitNode`. -/
@[expose] def specRuntimeRoundDownMulMaskZero :
    OpenRuleSpec CoreRuleWitness where
  ruleId := 42
  polarity := .refines
  check := fun arena ctx safe lhs rhs cw =>
    checkRuntimeAlignCtx arena ctx safe cw.w cw.n0 cw.n1 cw.n2 cw.n3 cw.n4
      cw.fIdx cw.imm0 &&
    checkCoreLit arena cw.imm1 cw.w 0 &&
    Nat.beq rhs cw.imm1 &&
    match getCoreBinOp arena lhs with
    | some (opOut, mulNode, maskOut) =>
      CoreOp.beq opOut (CoreOp.land cw.w) &&
      Nat.beq maskOut cw.n2 &&
      match getCoreBinOp arena mulNode with
      | some (opMul, aNode, yNode) =>
        CoreOp.beq opMul (CoreOp.mulWrap cw.w) &&
        checkSafeRuntimeHiMasked arena safe aNode cw.w cw.n3 &&
        isKnownSafe arena safe yNode
      | none => false
    | none => false

theorem specRuntimeRoundDownMulMaskZero_sound :
    OpenRuleSound CoreRuleWitness specRuntimeRoundDownMulMaskZero := by
  intro env arena ctx safe lhs rhs cw hCtx hSafe hChk
  dsimp only [specRuntimeRoundDownMulMaskZero] at hChk
  have hLhsPart := bool_and_right hChk
  have c2 := bool_and_left hChk
  have hRhsEq := nat_eq_of_beq (bool_and_right c2)
  have c1 := bool_and_left c2
  have hLit0 := checkCoreLit_eval env arena (bool_and_right c1)
  have hAlignEv := rta_eval_runtimeAlign env arena ctx safe hCtx hSafe
    (bool_and_left c1)
  dsimp only [specRuntimeRoundDownMulMaskZero, ValOutcome.evalRel]
  rw [hRhsEq, hLit0]
  cases hOut : getCoreBinOp arena lhs with
  | none => rw [hOut] at hLhsPart; nomatch hLhsPart
  | some pOut =>
    cases pOut with
    | mk opOut qOut =>
      cases qOut with
      | mk mulNode maskOut =>
        rw [hOut] at hLhsPart; dsimp only at hLhsPart
        have hMulPart := bool_and_right hLhsPart
        have hOutPre := bool_and_left hLhsPart
        have hMaskEq := nat_eq_of_beq (bool_and_right hOutPre)
        have hOpOut := coreOp_eq_of_beq (bool_and_left hOutPre)
        cases hMul : getCoreBinOp arena mulNode with
        | none => rw [hMul] at hMulPart; nomatch hMulPart
        | some pMul =>
          cases pMul with
          | mk opMul qMul =>
            cases qMul with
            | mk aNode yNode =>
              rw [hMul] at hMulPart; dsimp only at hMulPart
              have hYSafe := isKnownSafe_sound env arena hSafe
                (bool_and_right hMulPart)
              have hMulPre := bool_and_left hMulPart
              have hAChk := bool_and_right hMulPre
              have hOpMul := coreOp_eq_of_beq (bool_and_left hMulPre)
              rw [getCoreBinOp_eval env arena hOut, hOpOut, hMaskEq,
                  getCoreBinOp_eval env arena hMul, hOpMul]
              cases hA : evalCoreNode env arena cw.n0 with
              | trap _ => rw [hA] at hAlignEv; exact False.elim hAlignEv
              | immediateUB => rw [hA] at hAlignEv; exact False.elim hAlignEv
              | poison =>
                rw [hA] at hAlignEv
                have hAP := rta_eval_safeRuntimeHiMasked_poison env arena safe
                  hSafe hAChk hAlignEv.2
                rw [hAP, hAlignEv.1]
                cases hY : evalCoreNode env arena yNode with
                | trap _ => rw [hY] at hYSafe; exact False.elim hYSafe
                | immediateUB => rw [hY] at hYSafe; exact False.elim hYSafe
                | poison => exact True.intro
                | ok _ => exact True.intro
              | ok av =>
                rw [hA] at hAlignEv
                cases hAlignEv with
                | intro k hRest =>
                  have hK := hRest.1
                  have hMaskOk := hRest.2.2.1
                  have hInvOk := hRest.2.2.2
                  have hAEv := rta_eval_safeRuntimeHiMasked_ok env arena safe
                    hSafe hAChk hInvOk
                  rw [hMaskOk]
                  cases hAN : evalCoreNode env arena aNode with
                  | trap _ => rw [hAN] at hAEv; exact False.elim hAEv
                  | immediateUB => rw [hAN] at hAEv; exact False.elim hAEv
                  | poison =>
                    cases hY : evalCoreNode env arena yNode with
                    | trap _ => rw [hY] at hYSafe; exact False.elim hYSafe
                    | immediateUB =>
                      rw [hY] at hYSafe; exact False.elim hYSafe
                    | poison => exact True.intro
                    | ok _ => exact True.intro
                  | ok av1 =>
                    rw [hAN] at hAEv
                    cases hAEv with
                    | intro xv hAv1Eq =>
                      cases hY : evalCoreNode env arena yNode with
                      | trap _ => rw [hY] at hYSafe; exact False.elim hYSafe
                      | immediateUB =>
                        rw [hY] at hYSafe; exact False.elim hYSafe
                      | poison => exact True.intro
                      | ok yv =>
                        dsimp only [evalCoreOp, CoreOp.land, CoreOp.mulWrap,
                          evalBitOpW, evalArithAtomW, withArg2, evalBinaryW,
                          ValOutcome.seq2, ValOutcome.bind,
                          ValOutcome.Refines]
                        have hMkLt : maskW k < pow2W cw.w :=
                          Nat.lt_of_lt_of_le
                            (Nat.sub_lt (rta_pow2_pos k) (by decide))
                            (rta_pow2_le_of_le (Nat.le_of_lt hK))
                        have hAv1Lt : av1 < pow2W cw.w := by
                          rw [hAv1Eq]
                          exact Nat.lt_of_le_of_lt (land_le_left _ _)
                            (wordW_lt cw.w xv)
                        rw [wordW_of_lt hAv1Lt, wordW_of_lt hMkLt, hAv1Eq,
                            wordW_idem, wordW_idem,
                            rta_mul_hiMasked_land_mask_zero hK xv yv]
                        exact (wordW_of_lt (rta_pow2_pos cw.w)).symm

theorem specRuntimeRoundDownMulMaskZero_oraclePreserving :
    OraclePreservingSpec specRuntimeRoundDownMulMaskZero := by
  intro envFrz arena ctx safe lhs rhs cw h
  dsimp only [specRuntimeRoundDownMulMaskZero] at h
  dsimp only [specRuntimeRoundDownMulMaskZero]
  have hLhsPart := bool_and_right h
  have c2 := bool_and_left h
  have hRhs := bool_and_right c2
  have c1 := bool_and_left c2
  have hLit0 := bool_and_right c1
  have hAlign := bool_and_left c1
  rw [rta_checkRuntimeAlignCtx_resolve envFrz arena ctx safe cw.w cw.n0 cw.n1
        cw.n2 cw.n3 cw.n4 cw.fIdx cw.imm0 hAlign,
      rta_checkCoreLit_resolve envFrz arena cw.imm1 cw.w 0 hLit0, hRhs,
      Bool.true_and, Bool.true_and, Bool.true_and, rta_getCoreBinOp_resolve]
  cases hOut : getCoreBinOp arena lhs with
  | none => rw [hOut] at hLhsPart; nomatch hLhsPart
  | some pOut =>
    cases pOut with
    | mk opOut qOut =>
      cases qOut with
      | mk mulNode maskOut =>
        rw [hOut] at hLhsPart; dsimp only at hLhsPart
        have hMulPart := bool_and_right hLhsPart
        have hOutPre := bool_and_left hLhsPart
        have hMaskEq := bool_and_right hOutPre
        have hOpOut := coreOp_eq_of_beq (bool_and_left hOutPre)
        dsimp only [Option.map]
        rw [hOpOut,
            rta_resolveFreezeOp_eq_of_nonFreeze envFrz (CoreOp.land cw.w) rfl,
            coreOp_beq_refl, hMaskEq, Bool.true_and, Bool.true_and,
            rta_getCoreBinOp_resolve]
        cases hMul : getCoreBinOp arena mulNode with
        | none => rw [hMul] at hMulPart; nomatch hMulPart
        | some pMul =>
          cases pMul with
          | mk opMul qMul =>
            cases qMul with
            | mk aNode yNode =>
              rw [hMul] at hMulPart; dsimp only at hMulPart
              have hYSafe := bool_and_right hMulPart
              have hMulPre := bool_and_left hMulPart
              have hAChk := bool_and_right hMulPre
              have hOpMul := coreOp_eq_of_beq (bool_and_left hMulPre)
              dsimp only [Option.map]
              rw [hOpMul,
                  rta_resolveFreezeOp_eq_of_nonFreeze envFrz
                    (CoreOp.mulWrap cw.w) rfl,
                  coreOp_beq_refl,
                  rta_checkSafeRuntimeHiMasked_resolve envFrz arena safe aNode
                    cw.w cw.n3 hAChk,
                  rta_isKnownSafe_resolve envFrz arena safe yNode hYSafe]
              rfl

/-- Extended 28-rule pack prepending runtime-alignment rules `40`, `41`, `42`
to `coreFreezeRuleSpecs`. -/
@[expose] def runtimeAlignRuleSpecs : List (OpenRuleSpec CoreRuleWitness) :=
  specRuntimeRoundDownAddMask ::
  specRuntimeRoundDownSubMaskZero ::
  specRuntimeRoundDownMulMaskZero ::
  coreFreezeRuleSpecs

theorem runtimeAlignRuleSpecs_sound : OpenSpecsSound runtimeAlignRuleSpecs :=
  ⟨specRuntimeRoundDownAddMask_sound,
   specRuntimeRoundDownSubMaskZero_sound,
   specRuntimeRoundDownMulMaskZero_sound,
   coreFreezeRulePack.sound⟩

theorem runtimeAlignRuleSpecs_oraclePreserving :
    AllOraclePreserving runtimeAlignRuleSpecs :=
  ⟨specRuntimeRoundDownAddMask_oraclePreserving,
   specRuntimeRoundDownSubMaskZero_oraclePreserving,
   specRuntimeRoundDownMulMaskZero_oraclePreserving,
   coreFreezeRuleSpecs_oraclePreserving⟩

/-! ## 3. Runtime-Alignment MIR-Capture Canaries (`[synthetic model]`) -/

/-- `usize` scalar constant operand for synthetic MIR bodies. -/
@[expose] def rtaUsizeConst (n : Nat) : Operand :=
  .constant { ty := .int .isize false, lit := .scalar (BitVec.ofNat 128 n) }

/-- Runtime power-of-two precondition on the third `usize` argument
(`_3 = env 2`). -/
@[expose] def RuntimeAlignPre (env _ : Nat → Nat) : Prop :=
  0 < wordW 64 (env 2) ∧
  Nat.land (wordW 64 (env 2)) (wordW 64 (env 2) - 1) = 0

/-- `[synthetic model]` Runtime-alignment MIR body computing
`(((x & !(align - 1)) + y) & (align - 1))` with `align` as a live runtime
argument (`_1 = x`, `_2 = y`, `_3 = align`, no literal alignment constant). -/
@[expose] def runtimeRoundDownAddPhaseBody : Body :=
  let u := MirTy.int .isize false
  { argumentCount := 3
  , locals := [u, u, u, u, u, u, u, u]
  , identity := "anneal::synthetic::runtime_round_down_add_phase"
  , basicBlocks :=
      [ { statements :=
            [ .assign ⟨4, []⟩
                (.binaryOp .sub (.copy ⟨3, []⟩) (rtaUsizeConst 1))
            , .assign ⟨5, []⟩ (.unaryOp .not (.copy ⟨4, []⟩))
            , .assign ⟨6, []⟩
                (.binaryOp .bitAnd (.copy ⟨1, []⟩) (.move ⟨5, []⟩))
            , .assign ⟨7, []⟩
                (.binaryOp .add (.move ⟨6, []⟩) (.copy ⟨2, []⟩))
            , .assign ⟨0, []⟩
                (.binaryOp .bitAnd (.move ⟨7, []⟩) (.move ⟨4, []⟩)) ]
        , terminator := .return_
        , cleanup := false } ] }

/-- Lowered `LoweredMirCore` of `runtimeRoundDownAddPhaseBody` (`retNode = 8`,
`nextId = 9`). -/
@[expose] def rtaAddPhaseLowered : LoweredMirCore :=
  match lowerMirBodyToCore .isize runtimeRoundDownAddPhaseBody with
  | some l => l
  | none => { width := 64, arena := .leaf, nextId := 0, retNode := 0 }

theorem rtaAddPhaseLowered_eq :
    lowerMirBodyToCore .isize runtimeRoundDownAddPhaseBody =
      some rtaAddPhaseLowered :=
  rfl

/-- Appends witness node `nid = 9` (`align & mask`) and target `nid = 10`
(`y & mask`). -/
@[expose] def rtaAddPhaseOptNodes : List CoreNode :=
  [ { op := CoreOp.land 64, args := [2, 4] }
  , { op := CoreOp.land 64, args := [1, 4] } ]

@[expose] def rtaAddPhaseFullArena : IdxTrie CoreNode :=
  extendArenaWithOpt rtaAddPhaseLowered rtaAddPhaseOptNodes

private theorem rta_addPhase_node4 (env envFrz : Nat → Nat) :
    evalCoreNodeWithOracle env envFrz rtaAddPhaseFullArena 4 =
      .ok (wordW 64 (pow2W 64 + wordW 64 (env 2) - 1)) := by
  have h2 : evalCoreNodeWithOracle env envFrz rtaAddPhaseFullArena 2 =
      .ok (wordW 64 (env 2)) := rfl
  have h3 : evalCoreNodeWithOracle env envFrz rtaAddPhaseFullArena 3 =
      .ok 1 := rfl
  rw [evalCoreNodeWithOracle_arity2 env envFrz rtaAddPhaseFullArena 4 2 3
        (CoreOp.subWrap 64) rfl (by decide) (by decide), h2, h3]
  dsimp only [evalCoreOpWithOracle, resolveFreezeOp, evalCoreOp,
    CoreOp.subWrap, evalArithAtomW, withArg2, evalBinaryW, ValOutcome.seq2,
    ValOutcome.bind]
  rw [wordW_idem, wordW_of_lt (by decide : (1 : Nat) < pow2W 64)]

private theorem rta_addPhase_node9 (env envFrz : Nat → Nat)
    (hPre : RuntimeAlignPre env envFrz) :
    evalCoreNodeWithOracle env envFrz rtaAddPhaseFullArena 9 = .ok 0 := by
  have h2 : evalCoreNodeWithOracle env envFrz rtaAddPhaseFullArena 2 =
      .ok (wordW 64 (env 2)) := rfl
  have h4 := rta_addPhase_node4 env envFrz
  rw [rta_subWrap_one hPre.1 (wordW_lt 64 (env 2))] at h4
  rw [evalCoreNodeWithOracle_arity2 env envFrz rtaAddPhaseFullArena 9 2 4
        (CoreOp.land 64) rfl (by decide) (by decide), h2, h4]
  dsimp only [evalCoreOpWithOracle, resolveFreezeOp, evalCoreOp, CoreOp.land,
    evalBitOpW, withArg2, evalBinaryW, ValOutcome.seq2, ValOutcome.bind]
  have hPredLt : wordW 64 (env 2) - 1 < pow2W 64 :=
    Nat.lt_of_le_of_lt (Nat.sub_le _ 1) (wordW_lt 64 (env 2))
  rw [wordW_idem, wordW_of_lt hPredLt, hPre.2]

private theorem rta_addPhase_node10 (env envFrz : Nat → Nat)
    (hPre : RuntimeAlignPre env envFrz) :
    evalCoreNodeWithOracle env envFrz rtaAddPhaseFullArena 10 =
      .ok (Nat.land (wordW 64 (env 1)) (wordW 64 (env 2) - 1)) := by
  have h1 : evalCoreNodeWithOracle env envFrz rtaAddPhaseFullArena 1 =
      .ok (wordW 64 (env 1)) := rfl
  have h4 := rta_addPhase_node4 env envFrz
  rw [rta_subWrap_one hPre.1 (wordW_lt 64 (env 2))] at h4
  rw [evalCoreNodeWithOracle_arity2 env envFrz rtaAddPhaseFullArena 10 1 4
        (CoreOp.land 64) rfl (by decide) (by decide), h1, h4]
  dsimp only [evalCoreOpWithOracle, resolveFreezeOp, evalCoreOp, CoreOp.land,
    evalBitOpW, withArg2, evalBinaryW, ValOutcome.seq2, ValOutcome.bind]
  have hPredLt : wordW 64 (env 2) - 1 < pow2W 64 :=
    Nat.lt_of_le_of_lt (Nat.sub_le _ 1) (wordW_lt 64 (env 2))
  rw [wordW_idem, wordW_of_lt hPredLt]

/-- Certified `CoreFact` list witnessing runtime `0 < align` and
`align & (align - 1) = 0` for `rtaAddPhaseFullArena`. -/
@[expose] def rtaAddPhaseFacts :
    List (CertifiedPureLiftFact rtaAddPhaseFullArena RuntimeAlignPre) :=
  [ { fact := .nonzero 2
      holds := fun env envFrz hPre v hv => by
        have h2 : evalCoreNode env
            (resolveFreezeArena envFrz rtaAddPhaseFullArena) 2 =
            .ok (wordW 64 (env 2)) := rfl
        rw [h2] at hv; injection hv with hEq; rw [← hEq]; exact hPre.1 }
  , { fact := .ltConst 9 1
      holds := fun env envFrz hPre v hv => by
        have h9 := rta_addPhase_node9 env envFrz hPre
        dsimp only [evalCoreNodeWithOracle] at h9
        rw [h9] at hv; injection hv with hEq; rw [← hEq]; decide } ]

@[expose] def rtaAddPhaseSteps : BinSeq (Nat × OpenStep CoreRuleWitness) :=
  .single (0, .applyRule 40 8 10
    { w := 64, fIdx := 0, n0 := 2, n1 := 3, n2 := 4, n3 := 5, n4 := 9,
      imm0 := 1 })

theorem rtaAddPhase_refines_check :
    coreFreezeRuleSpecs.any (fun s => Nat.beq s.ruleId 40) = false ∧
    coreFreezeRuleSpecs.any (fun s => Nat.beq s.ruleId 41) = false ∧
    coreFreezeRuleSpecs.any (fun s => Nat.beq s.ruleId 42) = false ∧
    verifyOpenDagGoal runtimeAlignRuleSpecs rtaAddPhaseFullArena
      (buildCoreCtxTrie (certifiedFactList rtaAddPhaseFacts))
      rtaAddPhaseSteps rtaAddPhaseLowered.retNode 10 .refines = true := by
  decide

private theorem rta_addPhase_node5_ok (env envFrz : Nat → Nat) :
    ∃ v, evalCoreNodeWithOracle env envFrz rtaAddPhaseFullArena 5 = .ok v := by
  have h4 := rta_addPhase_node4 env envFrz
  rw [evalCoreNodeWithOracle_arity1 env envFrz rtaAddPhaseFullArena 5 4
        (CoreOp.bitNot 64) rfl (by decide), h4]
  exact ⟨_, rfl⟩

private theorem rta_addPhase_node6_ok (env envFrz : Nat → Nat) :
    ∃ v, evalCoreNodeWithOracle env envFrz rtaAddPhaseFullArena 6 = .ok v := by
  have h0 : evalCoreNodeWithOracle env envFrz rtaAddPhaseFullArena 0 =
      .ok (wordW 64 (env 0)) := rfl
  cases rta_addPhase_node5_ok env envFrz with
  | intro _ hv5 =>
    rw [evalCoreNodeWithOracle_arity2 env envFrz rtaAddPhaseFullArena 6 0 5
          (CoreOp.land 64) rfl (by decide) (by decide), h0, hv5]
    exact ⟨_, rfl⟩

private theorem rta_addPhase_node7_ok (env envFrz : Nat → Nat) :
    ∃ v, evalCoreNodeWithOracle env envFrz rtaAddPhaseFullArena 7 = .ok v := by
  have h1 : evalCoreNodeWithOracle env envFrz rtaAddPhaseFullArena 1 =
      .ok (wordW 64 (env 1)) := rfl
  cases rta_addPhase_node6_ok env envFrz with
  | intro _ hv6 =>
    rw [evalCoreNodeWithOracle_arity2 env envFrz rtaAddPhaseFullArena 7 6 1
          (CoreOp.addWrap 64) rfl (by decide) (by decide), hv6, h1]
    exact ⟨_, rfl⟩

private theorem rta_addPhase_allNodesOk (env envFrz : Nat → Nat) :
    AllNodesOkBelow env envFrz rtaAddPhaseFullArena rtaAddPhaseLowered.nextId
  | 0, _ => ⟨_, rfl⟩
  | 1, _ => ⟨_, rfl⟩
  | 2, _ => ⟨_, rfl⟩
  | 3, _ => ⟨_, rfl⟩
  | 4, _ => ⟨_, rta_addPhase_node4 env envFrz⟩
  | 5, _ => rta_addPhase_node5_ok env envFrz
  | 6, _ => rta_addPhase_node6_ok env envFrz
  | 7, _ => rta_addPhase_node7_ok env envFrz
  | 8, _ => by
    cases rta_addPhase_node7_ok env envFrz with
    | intro _ hv7 =>
      rw [evalCoreNodeWithOracle_arity2 env envFrz rtaAddPhaseFullArena 8 7 4
            (CoreOp.land 64) rfl (by decide) (by decide), hv7,
            rta_addPhase_node4 env envFrz]
      exact ⟨_, rfl⟩
  | n + 9, h => False.elim (Nat.not_lt_of_ge (Nat.le_add_left 9 n) h)

/-- **End-to-End Runtime-Alignment MIR Proof (`runtimeRoundDownAddPhaseBody`):**
For every `(x, y, align)` with runtime `0 < align < 2^64` and
`align & (align - 1) = 0`, lowering `runtimeRoundDownAddPhaseBody` via
`lowerMirBodyToCore .isize` certifies
`Anneal.MirWp.Returns ... (y & (align - 1))`. -/
theorem zc_mir_runtime_round_down_add_phase (env envFrz : Nat → Nat)
    (hPre : RuntimeAlignPre env envFrz) :
    Anneal.MirWp.Returns runtimeRoundDownAddPhaseBody
      (mirScalarArgs .isize runtimeRoundDownAddPhaseBody.argumentCount env)
      (mirScalarOfNat .isize
        (Nat.land (wordW 64 (env 1)) (wordW 64 (env 2) - 1))) := by
  have hGate := ext_mir_capture_refines_gate runtimeAlignRuleSpecs
    runtimeAlignRuleSpecs_sound runtimeAlignRuleSpecs_oraclePreserving
    .isize runtimeRoundDownAddPhaseBody rtaAddPhaseLowered rtaAddPhaseOptNodes
    RuntimeAlignPre rtaAddPhaseFacts rtaAddPhaseSteps 10
    rtaAddPhaseLowered_eq (by decide) rtaAddPhase_refines_check.2.2.2
    env envFrz hPre (rta_addPhase_allNodesOk env envFrz)
  cases hGate with
  | intro v hv =>
    have h10 := rta_addPhase_node10 env envFrz hPre
    have hvEq : ValOutcome.ok v =
        ValOutcome.ok (Nat.land (wordW 64 (env 1)) (wordW 64 (env 2) - 1)) :=
      hv.1.symm.trans h10
    injection hvEq with hEq
    rw [← hEq]
    exact hv.2

/-- `[synthetic model]` Runtime-alignment MIR body computing
`(((raw_elem & !(align - 1)) * count) & (align - 1))` with runtime
`align : usize` (`_1 = raw_elem`, `_2 = count`, `_3 = align`). -/
@[expose] def runtimeElemProductAlignedBody : Body :=
  let u := MirTy.int .isize false
  { argumentCount := 3
  , locals := [u, u, u, u, u, u, u, u]
  , identity := "anneal::synthetic::runtime_elem_product_aligned"
  , basicBlocks :=
      [ { statements :=
            [ .assign ⟨4, []⟩
                (.binaryOp .sub (.copy ⟨3, []⟩) (rtaUsizeConst 1))
            , .assign ⟨5, []⟩ (.unaryOp .not (.copy ⟨4, []⟩))
            , .assign ⟨6, []⟩
                (.binaryOp .bitAnd (.copy ⟨1, []⟩) (.move ⟨5, []⟩))
            , .assign ⟨7, []⟩
                (.binaryOp .mul (.move ⟨6, []⟩) (.copy ⟨2, []⟩))
            , .assign ⟨0, []⟩
                (.binaryOp .bitAnd (.move ⟨7, []⟩) (.move ⟨4, []⟩)) ]
        , terminator := .return_
        , cleanup := false } ] }

@[expose] def rtaElemProdLowered : LoweredMirCore :=
  match lowerMirBodyToCore .isize runtimeElemProductAlignedBody with
  | some l => l
  | none => { width := 64, arena := .leaf, nextId := 0, retNode := 0 }

theorem rtaElemProdLowered_eq :
    lowerMirBodyToCore .isize runtimeElemProductAlignedBody =
      some rtaElemProdLowered :=
  rfl

@[expose] def rtaElemProdOptNodes : List CoreNode :=
  [ { op := CoreOp.land 64, args := [2, 4] }
  , { op := CoreOp.lit 64 0, args := [] } ]

@[expose] def rtaElemProdFullArena : IdxTrie CoreNode :=
  extendArenaWithOpt rtaElemProdLowered rtaElemProdOptNodes

private theorem rta_elemProd_node4 (env envFrz : Nat → Nat) :
    evalCoreNodeWithOracle env envFrz rtaElemProdFullArena 4 =
      .ok (wordW 64 (pow2W 64 + wordW 64 (env 2) - 1)) := by
  have h2 : evalCoreNodeWithOracle env envFrz rtaElemProdFullArena 2 =
      .ok (wordW 64 (env 2)) := rfl
  have h3 : evalCoreNodeWithOracle env envFrz rtaElemProdFullArena 3 =
      .ok 1 := rfl
  rw [evalCoreNodeWithOracle_arity2 env envFrz rtaElemProdFullArena 4 2 3
        (CoreOp.subWrap 64) rfl (by decide) (by decide), h2, h3]
  dsimp only [evalCoreOpWithOracle, resolveFreezeOp, evalCoreOp,
    CoreOp.subWrap, evalArithAtomW, withArg2, evalBinaryW, ValOutcome.seq2,
    ValOutcome.bind]
  rw [wordW_idem, wordW_of_lt (by decide : (1 : Nat) < pow2W 64)]

private theorem rta_elemProd_node9 (env envFrz : Nat → Nat)
    (hPre : RuntimeAlignPre env envFrz) :
    evalCoreNodeWithOracle env envFrz rtaElemProdFullArena 9 = .ok 0 := by
  have h2 : evalCoreNodeWithOracle env envFrz rtaElemProdFullArena 2 =
      .ok (wordW 64 (env 2)) := rfl
  have h4 := rta_elemProd_node4 env envFrz
  rw [rta_subWrap_one hPre.1 (wordW_lt 64 (env 2))] at h4
  rw [evalCoreNodeWithOracle_arity2 env envFrz rtaElemProdFullArena 9 2 4
        (CoreOp.land 64) rfl (by decide) (by decide), h2, h4]
  dsimp only [evalCoreOpWithOracle, resolveFreezeOp, evalCoreOp, CoreOp.land,
    evalBitOpW, withArg2, evalBinaryW, ValOutcome.seq2, ValOutcome.bind]
  have hPredLt : wordW 64 (env 2) - 1 < pow2W 64 :=
    Nat.lt_of_le_of_lt (Nat.sub_le _ 1) (wordW_lt 64 (env 2))
  rw [wordW_idem, wordW_of_lt hPredLt, hPre.2]

@[expose] def rtaElemProdFacts :
    List (CertifiedPureLiftFact rtaElemProdFullArena RuntimeAlignPre) :=
  [ { fact := .nonzero 2
      holds := fun env envFrz hPre v hv => by
        have h2 : evalCoreNode env
            (resolveFreezeArena envFrz rtaElemProdFullArena) 2 =
            .ok (wordW 64 (env 2)) := rfl
        rw [h2] at hv; injection hv with hEq; rw [← hEq]; exact hPre.1 }
  , { fact := .ltConst 9 1
      holds := fun env envFrz hPre v hv => by
        have h9 := rta_elemProd_node9 env envFrz hPre
        dsimp only [evalCoreNodeWithOracle] at h9
        rw [h9] at hv; injection hv with hEq; rw [← hEq]; decide } ]

@[expose] def rtaElemProdSteps : BinSeq (Nat × OpenStep CoreRuleWitness) :=
  .single (0, .applyRule 42 8 10
    { w := 64, fIdx := 0, n0 := 2, n1 := 3, n2 := 4, n3 := 5, n4 := 9,
      imm0 := 1, imm1 := 10 })

theorem rtaElemProd_refines_check :
    verifyOpenDagGoal runtimeAlignRuleSpecs rtaElemProdFullArena
      (buildCoreCtxTrie (certifiedFactList rtaElemProdFacts))
      rtaElemProdSteps rtaElemProdLowered.retNode 10 .refines = true := by
  decide

private theorem rta_elemProd_node5_ok (env envFrz : Nat → Nat) :
    ∃ v, evalCoreNodeWithOracle env envFrz rtaElemProdFullArena 5 = .ok v := by
  have h4 := rta_elemProd_node4 env envFrz
  rw [evalCoreNodeWithOracle_arity1 env envFrz rtaElemProdFullArena 5 4
        (CoreOp.bitNot 64) rfl (by decide), h4]
  exact ⟨_, rfl⟩

private theorem rta_elemProd_node6_ok (env envFrz : Nat → Nat) :
    ∃ v, evalCoreNodeWithOracle env envFrz rtaElemProdFullArena 6 = .ok v := by
  have h0 : evalCoreNodeWithOracle env envFrz rtaElemProdFullArena 0 =
      .ok (wordW 64 (env 0)) := rfl
  cases rta_elemProd_node5_ok env envFrz with
  | intro _ hv5 =>
    rw [evalCoreNodeWithOracle_arity2 env envFrz rtaElemProdFullArena 6 0 5
          (CoreOp.land 64) rfl (by decide) (by decide), h0, hv5]
    exact ⟨_, rfl⟩

private theorem rta_elemProd_node7_ok (env envFrz : Nat → Nat) :
    ∃ v, evalCoreNodeWithOracle env envFrz rtaElemProdFullArena 7 = .ok v := by
  have h1 : evalCoreNodeWithOracle env envFrz rtaElemProdFullArena 1 =
      .ok (wordW 64 (env 1)) := rfl
  cases rta_elemProd_node6_ok env envFrz with
  | intro _ hv6 =>
    rw [evalCoreNodeWithOracle_arity2 env envFrz rtaElemProdFullArena 7 6 1
          (CoreOp.mulWrap 64) rfl (by decide) (by decide), hv6, h1]
    exact ⟨_, rfl⟩

private theorem rta_elemProd_allNodesOk (env envFrz : Nat → Nat) :
    AllNodesOkBelow env envFrz rtaElemProdFullArena rtaElemProdLowered.nextId
  | 0, _ => ⟨_, rfl⟩
  | 1, _ => ⟨_, rfl⟩
  | 2, _ => ⟨_, rfl⟩
  | 3, _ => ⟨_, rfl⟩
  | 4, _ => ⟨_, rta_elemProd_node4 env envFrz⟩
  | 5, _ => rta_elemProd_node5_ok env envFrz
  | 6, _ => rta_elemProd_node6_ok env envFrz
  | 7, _ => rta_elemProd_node7_ok env envFrz
  | 8, _ => by
    cases rta_elemProd_node7_ok env envFrz with
    | intro _ hv7 =>
      rw [evalCoreNodeWithOracle_arity2 env envFrz rtaElemProdFullArena 8 7 4
            (CoreOp.land 64) rfl (by decide) (by decide), hv7,
            rta_elemProd_node4 env envFrz]
      exact ⟨_, rfl⟩
  | n + 9, h => False.elim (Nat.not_lt_of_ge (Nat.le_add_left 9 n) h)

/-- **End-to-End Runtime-Alignment MIR Proof
(`runtimeElemProductAlignedBody`):**
For every `(raw_elem, count, align)` with runtime `0 < align < 2^64` and
`align & (align - 1) = 0`, lowering `runtimeElemProductAlignedBody` via
`lowerMirBodyToCore .isize` certifies `Anneal.MirWp.Returns ... 0`. -/
theorem zc_mir_runtime_elem_product_aligned (env envFrz : Nat → Nat)
    (hPre : RuntimeAlignPre env envFrz) :
    Anneal.MirWp.Returns runtimeElemProductAlignedBody
      (mirScalarArgs .isize runtimeElemProductAlignedBody.argumentCount env)
      (mirScalarOfNat .isize 0) := by
  have hGate := ext_mir_capture_refines_gate runtimeAlignRuleSpecs
    runtimeAlignRuleSpecs_sound runtimeAlignRuleSpecs_oraclePreserving
    .isize runtimeElemProductAlignedBody rtaElemProdLowered rtaElemProdOptNodes
    RuntimeAlignPre rtaElemProdFacts rtaElemProdSteps 10
    rtaElemProdLowered_eq (by decide) rtaElemProd_refines_check
    env envFrz hPre (rta_elemProd_allNodesOk env envFrz)
  cases hGate with
  | intro v hv =>
    have h10 : evalCoreNodeWithOracle env envFrz rtaElemProdFullArena 10 =
        .ok 0 := rfl
    have hvEq : ValOutcome.ok v = ValOutcome.ok 0 := hv.1.symm.trans h10
    injection hvEq with hEq
    rw [← hEq]
    exact hv.2

/-- Standalone 12-node Core arena exercising `specRuntimeRoundDownSubMaskZero`
(`ruleId := 41`) on `(((a & !(align - 1)) - (b & !(align - 1))) & (align - 1))
⊑ 0`. -/
@[expose] def rtaSubMaskArena : IdxTrie CoreNode :=
  extendArenaWithOpt
    { width := 64, arena := .leaf, nextId := 0, retNode := 0 }
    [ { op := CoreOp.var 64 0, args := [] }
    , { op := CoreOp.var 64 1, args := [] }
    , { op := CoreOp.var 64 2, args := [] }
    , { op := CoreOp.lit 64 1, args := [] }
    , { op := CoreOp.subWrap 64, args := [2, 3] }
    , { op := CoreOp.bitNot 64, args := [4] }
    , { op := CoreOp.land 64, args := [0, 5] }
    , { op := CoreOp.land 64, args := [1, 5] }
    , { op := CoreOp.subWrap 64, args := [6, 7] }
    , { op := CoreOp.land 64, args := [8, 4] }
    , { op := CoreOp.land 64, args := [2, 4] }
    , { op := CoreOp.lit 64 0, args := [] } ]

/-- Positive witness exercising `specRuntimeRoundDownSubMaskZero`
(`ruleId := 41`) inside `verifyOpenDagGoal`. -/
theorem rtaSubMask_refines_check :
    verifyOpenDagGoal runtimeAlignRuleSpecs rtaSubMaskArena
      (buildCoreCtxTrie [.nonzero 2, .ltConst 10 1])
      (.single (0, .applyRule 41 9 11
        { w := 64, fIdx := 0, n0 := 2, n1 := 3, n2 := 4, n3 := 5, n4 := 10,
          imm0 := 1, imm1 := 11 }))
      9 11 .refines = true := by
  decide

/-! ## 4. Fail-Closed Negative Controls -/

/-- Negative control 1: non-power-of-two `align = 3` (`mask = 2`) breaks all
three identities (`((1 & !2) + 1) & 2 = 2 ≠ 1 & 2 = 0`,
`((4 & !2) - (1 & !2)) & 2 = 2 ≠ 0`, and `((1 & !2) * 2) & 2 = 2 ≠ 0`),
showing the `align & (align - 1) = 0` power-of-two guard is strictly necessary.
-/
theorem rta_non_pow2_align_counterexamples :
    Nat.land (Nat.land 1 (maskW 4 - 2) + 1) 2 ≠ Nat.land 1 2 ∧
    Nat.land (Nat.land 4 (maskW 4 - 2) - Nat.land 1 (maskW 4 - 2)) 2 ≠ 0 ∧
    Nat.land (Nat.land 1 (maskW 4 - 2) * 2) 2 ≠ 0 := by
  decide

/-- Negative control 2: fail-closed checker rejections across all three rules:
(a) `ruleId := 40` rejects missing `ltConst (align & (align - 1)) 1`,
(b) `ruleId := 40` rejects missing `nonzero align`,
(c) `ruleId := 40` rejects corrupted `lit1 = 2`,
(d) `ruleId := 41` rejects missing `ltConst (align & (align - 1)) 1`, and
(e) `ruleId := 42` rejects unsafe `CoreOp.trapAlways 64 0` operand. -/
theorem runtimeAlignRules_fail_closed_neg :
    specRuntimeRoundDownAddMask.check rtaAddPhaseFullArena
      (buildCoreCtxTrie [.nonzero 2]) .leaf 8 10
      { w := 64, fIdx := 0, n0 := 2, n1 := 3, n2 := 4, n3 := 5, n4 := 9,
        imm0 := 1 } = false ∧
    specRuntimeRoundDownAddMask.check rtaAddPhaseFullArena
      (buildCoreCtxTrie [.ltConst 9 1]) .leaf 8 10
      { w := 64, fIdx := 0, n0 := 2, n1 := 3, n2 := 4, n3 := 5, n4 := 9,
        imm0 := 0 } = false ∧
    specRuntimeRoundDownAddMask.check
      (idxTrieSet rtaAddPhaseFullArena 3 { op := CoreOp.lit 64 2, args := [] })
      (buildCoreCtxTrie (certifiedFactList rtaAddPhaseFacts)) .leaf 8 10
      { w := 64, fIdx := 0, n0 := 2, n1 := 3, n2 := 4, n3 := 5, n4 := 9,
        imm0 := 1 } = false ∧
    specRuntimeRoundDownSubMaskZero.check rtaSubMaskArena
      (buildCoreCtxTrie [.nonzero 2]) .leaf 9 11
      { w := 64, fIdx := 0, n0 := 2, n1 := 3, n2 := 4, n3 := 5, n4 := 10,
        imm0 := 1, imm1 := 11 } = false ∧
    specRuntimeRoundDownMulMaskZero.check
      (idxTrieSet rtaElemProdFullArena 0
        { op := CoreOp.trapAlways 64 0, args := [] })
      (buildCoreCtxTrie (certifiedFactList rtaElemProdFacts)) .leaf 8 10
      { w := 64, fIdx := 0, n0 := 2, n1 := 3, n2 := 4, n3 := 5, n4 := 9,
        imm0 := 1, imm1 := 10 } = false := by
  decide

end Anneal.Backend.Core.ZerocopyRuntimeAlignRules

end
