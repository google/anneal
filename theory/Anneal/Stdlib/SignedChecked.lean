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
public import Anneal.Stdlib.SysrootNum

public section

namespace Anneal.Stdlib.SignedChecked

open Trusted.MirAst Trusted.MirSemantics Anneal.InitLemmas Anneal.MirWp
open Anneal.Stdlib Anneal.Stdlib.SysrootNum

/-!
# Verified Signed Checked Arithmetic (`Anneal.Stdlib.SignedChecked`)

Pure mathematical specifications, boundary overflow laws, trusted
`CoreContracts` bridges, and zero-`CoreCallOp` Profile v2 MIR models covering
checked signed arithmetic across all six widths (`i8`, `i16`, `i32`, `i64`,
`i128`, `isize`):
- `iN::checked_add` (`CoreCallOp.numCheckedAdd w true`)
- `iN::checked_sub` (`CoreCallOp.numCheckedSub w true`)
- `iN::checked_mul` (`CoreCallOp.numCheckedMul w true`)

Every MIR model lowers `overflowing_{add,sub,mul}` via primitive
`BinOp.*WithOverflow`, branches on the overflow boolean using `SwitchInt`, and
constructs `Option<iN>` via `Rvalue.aggregateOption` with zero trusted
`CoreCallOp` axioms, matching `execCoreContractOpInfallible` and
`execCoreContractOpOutcome` across all representable signed inputs.

Gap & Standalone Scope: all operational MIR bodies in this module use
synthetic `anneal::stdlib_model::signed_checked::*` identities and by-value
signatures rather than captured sysroot `core::num` MIR; automated bridging to
captured sysroot `core` bodies remains separate from this library. This
module is intentionally excluded from `Anneal.Stdlib` and
`Anneal.Stdlib.Canaries` in this PR (concrete `i8` boundary and operational
canaries are proved locally below) so parallel `Anneal.Stdlib.*` additions
merge conflict-free before a consolidated umbrella-export pass.
-/

/-! ## Pure Specifications & Boundary Laws -/

/-- Exact signed overflow flag at width `w`: `true` iff mathematical `x : Int`
lies outside `[-2^(bits-1), 2^(bits-1))`. -/
@[expose] def specSignedOverflowFlag (w : IntWidth) (x : Int) : Bool :=
  decide (x < Neg.neg (Int.ofNat (intWidthHalfModulus w)) ∨
    x ≥ Int.ofNat (intWidthHalfModulus w))

/-- Pure mathematical specification of `iN::checked_*` returning `some x` iff
`x` lies in `[-2^(bits-1), 2^(bits-1))`, and `none` otherwise. -/
@[expose] def specSignedCheckedVal (w : IntWidth) (x : Int) : Option Int :=
  if specSignedOverflowFlag w x then none else some x

/-- Encode an optional signed `Int` at width `w` as Profile v2
`Option<iN>` (`Val.optionVal`). -/
@[expose] noncomputable def optSintVal (w : IntWidth) : Option Int → Val
  | none => .optionVal none
  | some x => .optionVal (some (.scalar (encodeScalar w true x)))

private theorem sc_bool_beq_refl (b : Bool) : (b == b) = true := by
  cases b <;> rfl

private theorem sc_opt_beq_refl (w : IntWidth) :
    MirTy.beq (.option (.int w true)) (.option (.int w true)) = true := by
  cases w <;> rfl

private theorem sc_same_sint_guard_false (w : IntWidth) :
    (!(IntWidth.beq w w && (true == true))) = false := by
  rw [stdlib_intWidth_beq_refl w]
  rfl

private theorem sc_neg_half_eq_negSucc (w : IntWidth) :
    Neg.neg (Int.ofNat (intWidthHalfModulus w)) =
      Int.negSucc (intWidthHalfModulus w - 1) := by
  have hPos := intWidthHalfModulus_pos w
  cases hH : intWidthHalfModulus w with
  | zero => rw [hH] at hPos; exact False.elim (Nat.lt_irrefl 0 hPos)
  | succ k => rfl

private theorem sc_int_not_le_of_lt {a b : Int} (h : a < b) : ¬ (b ≤ a) :=
  fun hLe => int_not_lt_of_ge hLe h

private theorem sc_int_le_of_not_lt {a b : Int} (h : ¬ a < b) : b ≤ a := by
  cases a with
  | ofNat m =>
    cases b with
    | ofNat n =>
      exact (int_ofNat_le_iff n m).mpr
        (Nat.le_of_not_lt fun hLt => h ((int_ofNat_lt_iff m n).mpr hLt))
    | negSucc n => exact int_negSucc_le_ofNat n m
  | negSucc m =>
    cases b with
    | ofNat n => exact False.elim (h (int_negSucc_lt_ofNat m n))
    | negSucc n =>
      exact (int_negSucc_le_negSucc_iff n m).mpr
        (Nat.le_of_not_lt fun hLt =>
          h ((int_negSucc_lt_negSucc_iff m n).mpr hLt))

theorem specSignedOverflowFlag_eq_true_iff (w : IntWidth) (x : Int) :
    specSignedOverflowFlag w x = true ↔ ¬ scalarInBounds w true x := by
  unfold specSignedOverflowFlag scalarInBounds scalarMinInt scalarUpperBoundInt
  constructor
  · intro hFlag hIn
    have hOr : x < Neg.neg (Int.ofNat (intWidthHalfModulus w)) ∨
        Int.ofNat (intWidthHalfModulus w) ≤ x := of_decide_eq_true hFlag
    cases hOr with
    | inl hLt => exact sc_int_not_le_of_lt hLt hIn.1
    | inr hGe => exact int_not_lt_of_ge hGe hIn.2
  · intro hNotIn
    apply decide_eq_true
    cases hLo : decide (x < Neg.neg (Int.ofNat (intWidthHalfModulus w))) with
    | true => exact Or.inl (of_decide_eq_true hLo)
    | false =>
      cases hHi : decide (Int.ofNat (intWidthHalfModulus w) ≤ x) with
      | true => exact Or.inr (of_decide_eq_true hHi)
      | false =>
        have h1 : Neg.neg (Int.ofNat (intWidthHalfModulus w)) ≤ x :=
          sc_int_le_of_not_lt (of_decide_eq_false hLo)
        have h2 : x < Int.ofNat (intWidthHalfModulus w) := by
          have hNotGe := of_decide_eq_false hHi
          cases hLt : decide (x < Int.ofNat (intWidthHalfModulus w)) with
          | true => exact of_decide_eq_true hLt
          | false =>
            exact False.elim (hNotGe
              (sc_int_le_of_not_lt (of_decide_eq_false hLt)))
        exact False.elim (hNotIn ⟨h1, h2⟩)

/-- `specSignedCheckedVal w x = some x` whenever `x` is in signed bounds. -/
theorem specSignedCheckedVal_of_inBounds {w : IntWidth} {x : Int}
    (h : scalarInBounds w true x) :
    specSignedCheckedVal w x = some x := by
  have hFalse : specSignedOverflowFlag w x = false := by
    cases hF : specSignedOverflowFlag w x with
    | false => rfl
    | true =>
      exact False.elim ((specSignedOverflowFlag_eq_true_iff w x).mp hF h)
  unfold specSignedCheckedVal
  rw [hFalse]
  rfl

/-- `specSignedCheckedVal w x = none` whenever `x` lies outside signed bounds.
-/
theorem specSignedCheckedVal_of_outOfBounds {w : IntWidth} {x : Int}
    (h : ¬ scalarInBounds w true x) :
    specSignedCheckedVal w x = none := by
  have hTrue : specSignedOverflowFlag w x = true :=
    (specSignedOverflowFlag_eq_true_iff w x).mpr h
  unfold specSignedCheckedVal
  rw [hTrue]
  rfl

/-- `I_MAX.checked_add(1) = none` across all six signed widths. -/
theorem specSignedCheckedAdd_max_one (w : IntWidth) :
    specSignedCheckedVal w (scalarMaxInt w true + 1) = none := by
  apply specSignedCheckedVal_of_outOfBounds
  intro hIn
  have hGe : Int.ofNat (intWidthHalfModulus w) ≤ scalarMaxInt w true + 1 := by
    have hEq : scalarMaxInt w true + 1 =
        Int.ofNat (intWidthHalfModulus w) := by
      change Int.ofNat (intWidthHalfModulus w - 1) + Int.ofNat 1 = _
      exact congrArg Int.ofNat (Nat.sub_add_cancel (intWidthHalfModulus_pos w))
    rw [hEq]
    exact int_le_refl _
  exact int_not_lt_of_ge hGe hIn.2

/-- `I_MIN.checked_sub(1) = none` across all six signed widths. -/
theorem specSignedCheckedSub_min_one (w : IntWidth) :
    specSignedCheckedVal w (scalarMinInt w true - 1) = none := by
  apply specSignedCheckedVal_of_outOfBounds
  intro hIn
  have hMin : scalarMinInt w true - 1 =
      Int.negSucc (intWidthHalfModulus w) := by
    change Neg.neg (Int.ofNat (intWidthHalfModulus w)) - 1 = _
    rw [sc_neg_half_eq_negSucc w]
    change Int.negSucc (intWidthHalfModulus w - 1 + 1) = _
    rw [Nat.sub_add_cancel (intWidthHalfModulus_pos w)]
  have hGe : Int.negSucc (intWidthHalfModulus w - 1) ≤
      Int.negSucc (intWidthHalfModulus w) := by
    have hMin' := hIn.1
    rw [hMin] at hMin'
    change Neg.neg (Int.ofNat (intWidthHalfModulus w)) ≤
      Int.negSucc (intWidthHalfModulus w) at hMin'
    rw [sc_neg_half_eq_negSucc w] at hMin'
    exact hMin'
  have hLe := (int_negSucc_le_negSucc_iff _ _).mp hGe
  exact Nat.not_le_of_gt
    (Nat.sub_lt (intWidthHalfModulus_pos w) Nat.zero_lt_one) hLe

/-- `I_MIN.checked_mul(-1) = none` across all six signed widths. -/
theorem specSignedCheckedMul_min_neg_one (w : IntWidth) :
    specSignedCheckedVal w (scalarMinInt w true * Neg.neg 1) = none := by
  have hProd : scalarMinInt w true * Neg.neg 1 =
      Int.ofNat (intWidthHalfModulus w) := by
    change Neg.neg (Int.ofNat (intWidthHalfModulus w)) * Int.negSucc 0 = _
    rw [sc_neg_half_eq_negSucc w]
    change Int.ofNat ((intWidthHalfModulus w - 1 + 1) * (0 + 1)) = _
    rw [Nat.sub_add_cancel (intWidthHalfModulus_pos w), Nat.mul_one]
  rw [hProd]
  apply specSignedCheckedVal_of_outOfBounds
  intro hIn
  exact int_not_lt_of_ge (int_le_refl (Int.ofNat (intWidthHalfModulus w))) hIn.2

/-! ## Trusted `CoreContracts` Bridges (`s = true`) -/

private theorem sc_truncateScalarWithHostOverflow_signed (w : IntWidth)
    (v : Int) :
    truncateScalarWithHostOverflow w true v =
      .ok (encodeScalar w true v, specSignedOverflowFlag w v) := by
  unfold truncateScalarWithHostOverflow intHostOverflow
  rw [truncateScalar_signed_eq w v]
  dsimp only
  change Except.ok (encodeScalar w true v,
      ((decide (v < Neg.neg (HPow.hPow (2 : Int) 127)) ||
          decide (v ≥ HPow.hPow (2 : Int) 127)) ||
        (signExtendBits w (truncateBits w (bvOfInt 128 v)) !=
          bvToInt (bvOfInt 128 v)))) =
    Except.ok (encodeScalar w true v, specSignedOverflowFlag w v)
  rw [signed_overflow_flag_eq w v]
  rfl

private def scMath (op : BinOp) (l r : Int) : Int :=
  match op with
  | .add => l + r
  | .sub => l - r
  | _ => l * r

private theorem sc_execCheckedArith_signed (op : BinOp) (w : IntWidth)
    (lSv rSv : ScalarVal) (m : MemoryState)
    (hOp : op = .add ∨ op = .sub ∨ op = .mul) :
    execCheckedArith op w true lSv rSv m =
      .ok (optSintVal w (specSignedCheckedVal w
        (scMath op (decodeScalar lSv) (decodeScalar rSv))), m) := by
  have hStep : ∀ v : Int,
      (if specSignedOverflowFlag w v then
          (Except.ok (Val.optionVal none, m) :
            Except FaultKind (Val × MemoryState))
        else
          Except.ok
            (Val.optionVal (some (.scalar (encodeScalar w true v))), m)) =
      Except.ok (optSintVal w (specSignedCheckedVal w v), m) := by
    intro v
    unfold specSignedCheckedVal
    cases specSignedOverflowFlag w v with
    | true => rfl
    | false =>
      dsimp only [optSintVal]
      rfl
  cases hOp with
  | inl h =>
    subst h
    unfold execCheckedArith scMath
    dsimp only
    rw [sc_truncateScalarWithHostOverflow_signed w _]
    exact hStep _
  | inr hRest =>
    cases hRest with
    | inl h =>
      subst h
      unfold execCheckedArith scMath
      dsimp only
      rw [sc_truncateScalarWithHostOverflow_signed w _]
      exact hStep _
    | inr h =>
      subst h
      unfold execCheckedArith scMath
      dsimp only
      rw [sc_truncateScalarWithHostOverflow_signed w _]
      exact hStep _

/-- Bridge between trusted `CoreCallOp.numCheckedAdd w true` (`infallible`)
and `specSignedCheckedVal` across all six signed widths. -/
theorem coreCall_signedNumCheckedAdd_eq_spec {m : MemoryState} {w : IntWidth}
    (a b : ScalarVal) :
    execCoreContractOpInfallible m (.numCheckedAdd w true)
      [(.int w true, .scalar a), (.int w true, .scalar b)]
      (.option (.int w true)) =
      .ok (optSintVal w (specSignedCheckedVal w
        (decodeScalar a + decodeScalar b)), m) := by
  unfold execCoreContractOpInfallible
  dsimp only
  rw [stdlib_intWidth_beq_refl w, sc_bool_beq_refl true, sc_opt_beq_refl w,
    ite_false_of (fun hc => by cases hc)]
  exact sc_execCheckedArith_signed .add w a b m (Or.inl rfl)

/-- Bridge between trusted `CoreCallOp.numCheckedSub w true` (`infallible`)
and `specSignedCheckedVal` across all six signed widths. -/
theorem coreCall_signedNumCheckedSub_eq_spec {m : MemoryState} {w : IntWidth}
    (a b : ScalarVal) :
    execCoreContractOpInfallible m (.numCheckedSub w true)
      [(.int w true, .scalar a), (.int w true, .scalar b)]
      (.option (.int w true)) =
      .ok (optSintVal w (specSignedCheckedVal w
        (decodeScalar a - decodeScalar b)), m) := by
  unfold execCoreContractOpInfallible
  dsimp only
  rw [stdlib_intWidth_beq_refl w, sc_bool_beq_refl true, sc_opt_beq_refl w,
    ite_false_of (fun hc => by cases hc)]
  exact sc_execCheckedArith_signed .sub w a b m (Or.inr (Or.inl rfl))

/-- Bridge between trusted `CoreCallOp.numCheckedMul w true` (`infallible`)
and `specSignedCheckedVal` across all six signed widths. -/
theorem coreCall_signedNumCheckedMul_eq_spec {m : MemoryState} {w : IntWidth}
    (a b : ScalarVal) :
    execCoreContractOpInfallible m (.numCheckedMul w true)
      [(.int w true, .scalar a), (.int w true, .scalar b)]
      (.option (.int w true)) =
      .ok (optSintVal w (specSignedCheckedVal w
        (decodeScalar a * decodeScalar b)), m) := by
  unfold execCoreContractOpInfallible
  dsimp only
  rw [stdlib_intWidth_beq_refl w, sc_bool_beq_refl true, sc_opt_beq_refl w,
    ite_false_of (fun hc => by cases hc)]
  exact sc_execCheckedArith_signed .mul w a b m (Or.inr (Or.inr rfl))

/-- Outcome bridges matching `execCoreContractOpOutcome` for
`checked_{add,sub,mul}`. -/
theorem coreCall_signedNumCheckedAdd_outcome_eq_spec {m : MemoryState}
    {w : IntWidth} (a b : ScalarVal) :
    execCoreContractOpOutcome m (.numCheckedAdd w true)
      [(.int w true, .scalar a), (.int w true, .scalar b)]
      (.option (.int w true)) =
      .ok (optSintVal w (specSignedCheckedVal w
        (decodeScalar a + decodeScalar b))) m := by
  change CoreCallOutcome.ofExcept
    (execCoreContractOpInfallible m (.numCheckedAdd w true)
      [(.int w true, .scalar a), (.int w true, .scalar b)]
      (.option (.int w true))) = _
  rw [coreCall_signedNumCheckedAdd_eq_spec a b]
  rfl

theorem coreCall_signedNumCheckedSub_outcome_eq_spec {m : MemoryState}
    {w : IntWidth} (a b : ScalarVal) :
    execCoreContractOpOutcome m (.numCheckedSub w true)
      [(.int w true, .scalar a), (.int w true, .scalar b)]
      (.option (.int w true)) =
      .ok (optSintVal w (specSignedCheckedVal w
        (decodeScalar a - decodeScalar b))) m := by
  change CoreCallOutcome.ofExcept
    (execCoreContractOpInfallible m (.numCheckedSub w true)
      [(.int w true, .scalar a), (.int w true, .scalar b)]
      (.option (.int w true))) = _
  rw [coreCall_signedNumCheckedSub_eq_spec a b]
  rfl

theorem coreCall_signedNumCheckedMul_outcome_eq_spec {m : MemoryState}
    {w : IntWidth} (a b : ScalarVal) :
    execCoreContractOpOutcome m (.numCheckedMul w true)
      [(.int w true, .scalar a), (.int w true, .scalar b)]
      (.option (.int w true)) =
      .ok (optSintVal w (specSignedCheckedVal w
        (decodeScalar a * decodeScalar b))) m := by
  change CoreCallOutcome.ofExcept
    (execCoreContractOpInfallible m (.numCheckedMul w true)
      [(.int w true, .scalar a), (.int w true, .scalar b)]
      (.option (.int w true))) = _
  rw [coreCall_signedNumCheckedMul_eq_spec a b]
  rfl

/-! ## Zero-`CoreCallOp` Profile v2 MIR Bodies & Static Admission -/

/-- Shared constructor for zero-`CoreCallOp` signed checked arithmetic bodies
`iN::checked_{add,sub,mul}`. Locals: `_0 : Option<iN>`, `_1 : iN`, `_2 : iN`,
`_3 : (iN, bool)`. -/
@[expose] noncomputable def sintCheckedOpBody (id : String) (op : BinOp)
    (w : IntWidth) : Body :=
  { identity := id
    argumentCount := 2
    isUnsafe := false
    isExternal := false
    abi := .rust
    locals := [.option (.int w true), .int w true, .int w true,
      .tuple [.int w true, .bool]]
    basicBlocks := [
      -- bb0: _3 = BinOp(_1, _2); switchInt(_3.1) -> [false: 1, otherwise: 2]
      { statements := [
          .assign ⟨3, []⟩ (.binaryOp op (.copy ⟨1, []⟩) (.copy ⟨2, []⟩))
        ]
        terminator := .switchInt (.copy ⟨3, [.field 1 .bool]⟩)
          { branches := [(0, 1)], otherwise := 2 } }
      -- bb1: _0 = Some(_3.0); return
      , { statements := [
            .assign ⟨0, []⟩ (.aggregateOption 1 (.int w true)
              (some (.copy ⟨3, [.field 0 (.int w true)]⟩)))
          ]
          terminator := .return_ }
      -- bb2: _0 = None; return
      , { statements := [
            .assign ⟨0, []⟩ (.aggregateOption 0 (.int w true) none)
          ]
          terminator := .return_ }
    ] }

@[expose] noncomputable def sintCheckedAddBody (w : IntWidth) : Body :=
  sintCheckedOpBody "anneal::stdlib_model::signed_checked::checked_add"
    .addWithOverflow w

@[expose] noncomputable def sintCheckedSubBody (w : IntWidth) : Body :=
  sintCheckedOpBody "anneal::stdlib_model::signed_checked::checked_sub"
    .subWithOverflow w

@[expose] noncomputable def sintCheckedMulBody (w : IntWidth) : Body :=
  sintCheckedOpBody "anneal::stdlib_model::signed_checked::checked_mul"
    .mulWithOverflow w

theorem sintCheckedAddBody_admitted (w : IntWidth) :
    BodyStaticAdmittedV2 (stdlibProg (sintCheckedAddBody w))
      (sintCheckedAddBody w) = true := by
  cases w <;> rfl

theorem sintCheckedSubBody_admitted (w : IntWidth) :
    BodyStaticAdmittedV2 (stdlibProg (sintCheckedSubBody w))
      (sintCheckedSubBody w) = true := by
  cases w <;> rfl

theorem sintCheckedMulBody_admitted (w : IntWidth) :
    BodyStaticAdmittedV2 (stdlibProg (sintCheckedMulBody w))
      (sintCheckedMulBody w) = true := by
  cases w <;> rfl

/-! ## Operational Profile v2 Execution & `CoreContracts` Equivalence -/

private theorem sc_checkVal_sint_meta {w : IntWidth} {sv : ScalarVal}
    (h : checkVal (.scalar sv) (.int w true) = true) :
    sv.width = w ∧ sv.signed = true := by
  let ⟨bits, hEq, _⟩ := checkVal_int_iff.mp h
  injection hEq with hSv
  subst hSv
  exact ⟨rfl, rfl⟩

private def scMirMath (op : BinOp) (l r : Int) : Int :=
  match op with
  | .addWithOverflow => l + r
  | .subWithOverflow => l - r
  | _ => l * r

private theorem sc_evalWithOverflow_signed_of_res (w : IntWidth)
    (result : Int) :
    (match truncateScalar w true result with
      | Except.error k => Except.error k
      | Except.ok (val, lossy) =>
        if ((decide (result < Neg.neg (HPow.hPow (2 : Int) 127)) ||
              decide (result ≥ HPow.hPow (2 : Int) 127)) || lossy) && false
        then Except.error FaultKind.undefined
        else if true
        then Except.ok (Val.tuple [Val.scalar val,
          Val.bool ((decide (result < Neg.neg (HPow.hPow (2 : Int) 127)) ||
            decide (result ≥ HPow.hPow (2 : Int) 127)) || lossy)])
        else Except.ok (Val.scalar val)) =
      Except.ok (Val.tuple [.scalar (encodeScalar w true result),
        .bool (specSignedOverflowFlag w result)]) := by
  rw [truncateScalar_signed_eq w result]
  dsimp only
  rw [ite_bool_false (Bool.and_false _), ite_bool_true rfl,
    signed_overflow_flag_eq w result]
  rfl

private theorem sc_evalBinOp_withOverflow_signed {op : BinOp}
    (hOp : op = .addWithOverflow ∨ op = .subWithOverflow ∨
      op = .mulWithOverflow)
    {w : IntWidth} {a b : ScalarVal}
    (hA : checkVal (.scalar a) (.int w true) = true)
    (hB : checkVal (.scalar b) (.int w true) = true) :
    evalBinOp op (.scalar a) (.scalar b) =
      .ok (Val.tuple [.scalar (encodeScalar w true
          (scMirMath op (decodeScalar a) (decodeScalar b))),
        .bool (specSignedOverflowFlag w
          (scMirMath op (decodeScalar a) (decodeScalar b)))]) := by
  let ⟨haW, haS⟩ := sc_checkVal_sint_meta hA
  let ⟨hbW, hbS⟩ := sc_checkVal_sint_meta hB
  cases a with
  | mk wa sa ba =>
    cases b with
    | mk wb sb bb =>
      dsimp only at haW haS hbW hbS
      subst wa; subst wb; subst sa; subst sb
      cases hOp with
      | inl h =>
        subst h
        dsimp only [evalBinOp, scMirMath]
        rw [ite_bool_false (b := BinOp.addWithOverflow.isShift) rfl,
          ite_bool_false (sc_same_sint_guard_false w)]
        dsimp only [evalArithOp]
        rw [ite_bool_false (b := (false && _)) rfl,
          ite_bool_false (b := (true && false && _)) rfl]
        exact sc_evalWithOverflow_signed_of_res w _
      | inr hRest =>
        cases hRest with
        | inl h =>
          subst h
          dsimp only [evalBinOp, scMirMath]
          rw [ite_bool_false (b := BinOp.subWithOverflow.isShift) rfl,
            ite_bool_false (sc_same_sint_guard_false w)]
          dsimp only [evalArithOp]
          rw [ite_bool_false (b := (false && _)) rfl,
            ite_bool_false (b := (true && false && _)) rfl]
          exact sc_evalWithOverflow_signed_of_res w _
        | inr h =>
          subst h
          dsimp only [evalBinOp, scMirMath]
          rw [ite_bool_false (b := BinOp.mulWithOverflow.isShift) rfl,
            ite_bool_false (sc_same_sint_guard_false w)]
          dsimp only [evalArithOp]
          rw [ite_bool_false (b := (false && _)) rfl,
            ite_bool_false (b := (true && false && _)) rfl]
          exact sc_evalWithOverflow_signed_of_res w _

private theorem sc_init_sintCheckedOp (id : String) (op : BinOp)
    (w : IntWidth) (cm : CallerMemory) (a b : ScalarVal)
    (hCM : validCallerMemory cm = true)
    (hA : checkVal (.scalar a) (.int w true) = true)
    (hB : checkVal (.scalar b) (.int w true) = true) :
    initStateV2 (stdlibProg (sintCheckedOpBody id op w))
        { args := [.scalar a, .scalar b], callerMem := cm } =
      .ok (stdlibState cm 0 0
        [.immediate none, .immediate (some (.scalar a)),
         .immediate (some (.scalar b)), .immediate none]) := by
  have hChkArgs : checkArgsMatchV2 [.scalar a, .scalar b]
      [.int w true, .int w true] = true := by
    change (checkVal (.scalar a) (.int w true) &&
      (checkVal (.scalar b) (.int w true) && true)) = true
    rw [hA, hB]; rfl
  exact stdlib_init_ok hCM
    (by cases w <;> rfl) (by cases w <;> rfl) (by cases w <;> rfl)
    (by cases w <;> rfl) (by cases w <;> rfl) (by cases w <;> rfl)
    (by cases w <;> rfl) hChkArgs
    (by cases w <;> rfl) (by cases w <;> rfl)
    (by cases w <;> rfl) (by cases w <;> rfl) (by cases w <;> rfl)

private theorem sc_sintCheckedOp_exec (id : String) {op : BinOp}
    (hOp : op = .addWithOverflow ∨ op = .subWithOverflow ∨
      op = .mulWithOverflow)
    (w : IntWidth) (cm : CallerMemory) (a b : ScalarVal)
    (hCM : validCallerMemory cm = true)
    (hA : checkVal (.scalar a) (.int w true) = true)
    (hB : checkVal (.scalar b) (.int w true) = true) :
    PureStdlibResultV2 (sintCheckedOpBody id op w)
      { args := [.scalar a, .scalar b], callerMem := cm }
      (optSintVal w (specSignedCheckedVal w
        (scMirMath op (decodeScalar a) (decodeScalar b)))) := by
  have hNotOff : op ≠ .offset := by
    cases hOp with
    | inl h => rw [h]; exact (fun hc => by cases hc)
    | inr hRest =>
      cases hRest with
      | inl h => rw [h]; exact (fun hc => by cases hc)
      | inr h => rw [h]; exact (fun hc => by cases hc)
  apply pureStdlibResultV2_of_runs
    (sc_init_sintCheckedOp id op w cm a b hCM hA hB)
  let resMath := scMirMath op (decodeScalar a) (decodeScalar b)
  let resSv := encodeScalar w true resMath
  have hResChk : checkValV2 (.scalar resSv) (.int w true) = true :=
    checkValV2_encodeScalar w true resMath
  apply runsV2_step (s' := stdlibState cm 0 1
    [.immediate none, .immediate (some (.scalar a)),
     .immediate (some (.scalar b)),
     .immediate (some (.tuple [.scalar resSv,
       .bool (specSignedOverflowFlag w resMath)]))])
  · exact stdlib_assign_local_ok rfl rfl rfl
      (stdlib_evalRvalueV2_binaryOp_ok hNotOff
        (stdlib_evalPrimitiveOperandV2_copy_local
          rfl rfl (by cases w <;> rfl) (by cases w <;> rfl))
        (stdlib_evalPrimitiveOperandV2_copy_local
          rfl rfl (by cases w <;> rfl) (by cases w <;> rfl))
        (sc_evalBinOp_withOverflow_signed hOp hA hB))
      (stdlib_writePlaceDestV2_local_imm
        (checkValV2_tuple2 hResChk rfl) rfl rfl)
      rfl
  have hOptRefl : MirTy.beq (.option (.int w true))
      (.option (.int w true)) = true := by cases w <;> rfl
  unfold specSignedCheckedVal
  cases hOvf : specSignedOverflowFlag w resMath with
  | false =>
    have hRetEq :
        optSintVal w (if false = true then none else some resMath) =
          .optionVal (some (.scalar resSv)) := rfl
    rw [hRetEq]
    apply runsV2_step (s' := stdlibState cm 1 0
      [.immediate none, .immediate (some (.scalar a)),
       .immediate (some (.scalar b)),
       .immediate (some (.tuple [.scalar resSv, .bool false]))])
    · exact stdlib_switchInt_bool_ok rfl rfl rfl rfl (by cases w <;> rfl) rfl
    apply runsV2_step (s' := stdlibState cm 1 1
      [.immediate (some (.optionVal (some (.scalar resSv)))),
       .immediate (some (.scalar a)), .immediate (some (.scalar b)),
       .immediate (some (.tuple [.scalar resSv, .bool false]))])
    · exact stdlib_assign_local_ok
        (l1 := [.immediate none, .immediate (some (.scalar a)),
                .immediate (some (.scalar b)),
                .immediate (some (.tuple [.scalar resSv, .bool false]))])
        (v := .optionVal (some (.scalar resSv)))
        rfl rfl rfl
        (stdlib_evalRvalueV2_aggregateOption_some_ok hOptRefl
          (stdlib_evalOperandToSlotV2_copy_field rfl rfl
            (stdlib_projectValFieldV2_tuple2_fst (mirTy_int_beq_refl w true)))
          (mirTy_int_beq_refl w true) hResChk)
        (stdlib_writePlaceDestV2_local_imm (checkValV2_option_some hResChk)
          rfl rfl)
        (by cases w <;> rfl)
    apply runsV2_done (out := .returned ⟨.optionVal (some (.scalar resSv)), cm⟩)
    · exact stdlib_return_ok hCM rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
        (by cases w <;> rfl)
    · rfl
  | true =>
    dsimp only [optSintVal]
    apply runsV2_step (s' := stdlibState cm 2 0
      [.immediate none, .immediate (some (.scalar a)),
       .immediate (some (.scalar b)),
       .immediate (some (.tuple [.scalar resSv, .bool true]))])
    · exact stdlib_switchInt_bool_ok rfl rfl rfl rfl (by cases w <;> rfl) rfl
    apply runsV2_step (s' := stdlibState cm 2 1
      [.immediate (some (.optionVal none)),
       .immediate (some (.scalar a)), .immediate (some (.scalar b)),
       .immediate (some (.tuple [.scalar resSv, .bool true]))])
    · exact stdlib_assign_local_ok
        (l1 := [.immediate none, .immediate (some (.scalar a)),
                .immediate (some (.scalar b)),
                .immediate (some (.tuple [.scalar resSv, .bool true]))])
        (v := .optionVal none)
        rfl rfl rfl
        (stdlib_evalRvalueV2_aggregateOption_none_ok hOptRefl)
        (stdlib_writePlaceDestV2_local_imm rfl rfl rfl)
        rfl
    apply runsV2_done (out := .returned ⟨.optionVal none, cm⟩)
    · exact stdlib_return_ok hCM rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
        (by cases w <;> rfl)
    · rfl

private inductive ScReachesV2Head (p : Program) : State → State → Prop where
  | refl (s : State) : ScReachesV2Head p s s
  | head {s₁ s₂ s₃ : State} :
      StepV2 p s₁ (.step s₂) → ScReachesV2Head p s₂ s₃ →
      ScReachesV2Head p s₁ s₃

private theorem sc_reachesV2Head_trans {p : Program} {a b c : State}
    (h1 : ScReachesV2Head p a b) (h2 : ScReachesV2Head p b c) :
    ScReachesV2Head p a c := by
  induction h1 with
  | refl _ => exact h2
  | head hSt _ ih => exact .head hSt (ih h2)

private theorem sc_reachesV2_to_head {p : Program} {a b : State}
    (h : ReachesV2 p a b) : ScReachesV2Head p a b := by
  induction h with
  | refl => exact .refl _
  | tail _ hSt ih => exact sc_reachesV2Head_trans ih (.head hSt (.refl _))

private theorem sc_stepV2_det {p : Program} {s : State}
    {r1 r2 : StepResult State TerminalOut}
    (hNoFmt : programHasNoFmtWriteStr p = true)
    (h1 : StepV2 p s r1) (h2 : StepV2 p s r2) : r1 = r2 := by
  let ⟨c1, _, hE1⟩ := h1
  let ⟨c2, _, hE2⟩ := h2
  rw [evalStepV2Choice_eq_of_noFmt hNoFmt c1 s] at hE1
  rw [evalStepV2Choice_eq_of_noFmt hNoFmt c2 s] at hE2
  rw [← hE1, hE2]

private theorem sc_reachesV2Head_det_done {p : Program} {s0 s1 : State}
    {o1 o2 : TerminalOut}
    (hNoFmt : programHasNoFmtWriteStr p = true)
    (hR1 : ScReachesV2Head p s0 s1) :
    ∀ {s2 : State},
      StepV2 p s1 (.done o1) → ScReachesV2Head p s0 s2 →
      StepV2 p s2 (.done o2) → o1 = o2 := by
  induction hR1 with
  | refl s =>
    intro s2 hD1 hR2 hD2
    cases hR2 with
    | refl =>
      have hEq := sc_stepV2_det hNoFmt hD1 hD2
      injection hEq
    | head hSt _ =>
      have hEq := sc_stepV2_det hNoFmt hD1 hSt
      cases hEq
  | head hSt1 _ ih =>
    intro s2 hD1 hR2 hD2
    cases hR2 with
    | refl =>
      have hEq := sc_stepV2_det hNoFmt hSt1 hD2
      cases hEq
    | head hSt2 hRest2 =>
      have hEq := sc_stepV2_det hNoFmt hSt1 hSt2
      injection hEq with hMid
      subst hMid
      exact ih hD1 hRest2 hD2

private theorem sc_pureStdlibResultV2_ret_unique {b : Body} {q : Query}
    {v1 v2 : Val} (h1 : PureStdlibResultV2 b q v1)
    (h2 : PureStdlibResultV2 b q v2)
    (hNoFmt : programHasNoFmtWriteStr (stdlibProg b) = true := by rfl) :
    v1 = v2 := by
  let ⟨hWf1, hBeh1, _⟩ := h1
  let ⟨_, hBeh2, _⟩ := h2
  let ⟨⟨s0, hInit, _⟩, _⟩ := hWf1
  unfold BehaviorV2 ReachesResultV2 at hBeh1 hBeh2
  rw [hInit] at hBeh1 hBeh2
  let ⟨s1, hR1, hD1⟩ := hBeh1
  let ⟨s2, hR2, hD2⟩ := hBeh2
  have hOut : TerminalOut.returned ⟨v1, q.callerMem⟩ =
      TerminalOut.returned ⟨v2, q.callerMem⟩ :=
    sc_reachesV2Head_det_done hNoFmt (sc_reachesV2_to_head hR1) hD1
      (sc_reachesV2_to_head hR2) hD2
  injection hOut with hRet
  injection hRet

/-- `iN::checked_add` executes cleanly in Profile v2 across all six signed
widths, preserves caller memory, and returns `optSintVal w (specSignedCheckedVal
w (decodeScalar a + decodeScalar b))`. -/
theorem sintCheckedAdd_exec (w : IntWidth) (cm : CallerMemory)
    (a b : ScalarVal) (hCM : validCallerMemory cm = true)
    (hA : checkVal (.scalar a) (.int w true) = true)
    (hB : checkVal (.scalar b) (.int w true) = true) :
    PureStdlibResultV2 (sintCheckedAddBody w)
      { args := [.scalar a, .scalar b], callerMem := cm }
      (optSintVal w (specSignedCheckedVal w
        (decodeScalar a + decodeScalar b))) :=
  sc_sintCheckedOp_exec
    "anneal::stdlib_model::signed_checked::checked_add" (Or.inl rfl) w cm
    a b hCM hA hB

/-- `iN::checked_sub` executes cleanly in Profile v2 across all six signed
widths, preserves caller memory, and returns `optSintVal w (specSignedCheckedVal
w (decodeScalar a - decodeScalar b))`. -/
theorem sintCheckedSub_exec (w : IntWidth) (cm : CallerMemory)
    (a b : ScalarVal) (hCM : validCallerMemory cm = true)
    (hA : checkVal (.scalar a) (.int w true) = true)
    (hB : checkVal (.scalar b) (.int w true) = true) :
    PureStdlibResultV2 (sintCheckedSubBody w)
      { args := [.scalar a, .scalar b], callerMem := cm }
      (optSintVal w (specSignedCheckedVal w
        (decodeScalar a - decodeScalar b))) :=
  sc_sintCheckedOp_exec
    "anneal::stdlib_model::signed_checked::checked_sub" (Or.inr (Or.inl rfl)) w
    cm a b hCM hA hB

/-- `iN::checked_mul` executes cleanly in Profile v2 across all six signed
widths, preserves caller memory, and returns `optSintVal w (specSignedCheckedVal
w (decodeScalar a * decodeScalar b))`. -/
theorem sintCheckedMul_exec (w : IntWidth) (cm : CallerMemory)
    (a b : ScalarVal) (hCM : validCallerMemory cm = true)
    (hA : checkVal (.scalar a) (.int w true) = true)
    (hB : checkVal (.scalar b) (.int w true) = true) :
    PureStdlibResultV2 (sintCheckedMulBody w)
      { args := [.scalar a, .scalar b], callerMem := cm }
      (optSintVal w (specSignedCheckedVal w
        (decodeScalar a * decodeScalar b))) :=
  sc_sintCheckedOp_exec
    "anneal::stdlib_model::signed_checked::checked_mul" (Or.inr (Or.inr rfl)) w
    cm a b hCM hA hB

/-- Exact bidirectional correspondence between pure-MIR `sintCheckedAddBody` and
trusted `CoreCallOp.numCheckedAdd w true`. -/
theorem sintCheckedAdd_corresponds_to_coreCall (w : IntWidth)
    (cm : CallerMemory)
    (a b : ScalarVal) (hCM : validCallerMemory cm = true)
    (hA : checkVal (.scalar a) (.int w true) = true)
    (hB : checkVal (.scalar b) (.int w true) = true) (res : Val) :
    PureStdlibResultV2 (sintCheckedAddBody w)
        { args := [.scalar a, .scalar b], callerMem := cm } res ↔
      execCoreContractOpInfallible (entryMemoryWithCaller cm)
          (.numCheckedAdd w true)
          [(.int w true, .scalar a), (.int w true, .scalar b)]
          (.option (.int w true)) =
        .ok (res, entryMemoryWithCaller cm) := by
  have hExec := sintCheckedAdd_exec w cm a b hCM hA hB
  have hCore := coreCall_signedNumCheckedAdd_eq_spec
    (m := entryMemoryWithCaller cm) (w := w) a b
  constructor
  · intro hRes
    have hEq := sc_pureStdlibResultV2_ret_unique hExec hRes
    rw [← hEq]
    exact hCore
  · intro hEqCore
    rw [hCore] at hEqCore
    injection hEqCore with hPair
    have hVal : optSintVal w (specSignedCheckedVal w
        (decodeScalar a + decodeScalar b)) = res :=
      congrArg Prod.fst hPair
    rw [← hVal]
    exact hExec

/-- Exact bidirectional correspondence between pure-MIR `sintCheckedSubBody` and
trusted `CoreCallOp.numCheckedSub w true`. -/
theorem sintCheckedSub_corresponds_to_coreCall (w : IntWidth)
    (cm : CallerMemory)
    (a b : ScalarVal) (hCM : validCallerMemory cm = true)
    (hA : checkVal (.scalar a) (.int w true) = true)
    (hB : checkVal (.scalar b) (.int w true) = true) (res : Val) :
    PureStdlibResultV2 (sintCheckedSubBody w)
        { args := [.scalar a, .scalar b], callerMem := cm } res ↔
      execCoreContractOpInfallible (entryMemoryWithCaller cm)
          (.numCheckedSub w true)
          [(.int w true, .scalar a), (.int w true, .scalar b)]
          (.option (.int w true)) =
        .ok (res, entryMemoryWithCaller cm) := by
  have hExec := sintCheckedSub_exec w cm a b hCM hA hB
  have hCore := coreCall_signedNumCheckedSub_eq_spec
    (m := entryMemoryWithCaller cm) (w := w) a b
  constructor
  · intro hRes
    have hEq := sc_pureStdlibResultV2_ret_unique hExec hRes
    rw [← hEq]
    exact hCore
  · intro hEqCore
    rw [hCore] at hEqCore
    injection hEqCore with hPair
    have hVal : optSintVal w (specSignedCheckedVal w
        (decodeScalar a - decodeScalar b)) = res :=
      congrArg Prod.fst hPair
    rw [← hVal]
    exact hExec

/-- Exact bidirectional correspondence between pure-MIR `sintCheckedMulBody` and
trusted `CoreCallOp.numCheckedMul w true`. -/
theorem sintCheckedMul_corresponds_to_coreCall (w : IntWidth)
    (cm : CallerMemory)
    (a b : ScalarVal) (hCM : validCallerMemory cm = true)
    (hA : checkVal (.scalar a) (.int w true) = true)
    (hB : checkVal (.scalar b) (.int w true) = true) (res : Val) :
    PureStdlibResultV2 (sintCheckedMulBody w)
        { args := [.scalar a, .scalar b], callerMem := cm } res ↔
      execCoreContractOpInfallible (entryMemoryWithCaller cm)
          (.numCheckedMul w true)
          [(.int w true, .scalar a), (.int w true, .scalar b)]
          (.option (.int w true)) =
        .ok (res, entryMemoryWithCaller cm) := by
  have hExec := sintCheckedMul_exec w cm a b hCM hA hB
  have hCore := coreCall_signedNumCheckedMul_eq_spec
    (m := entryMemoryWithCaller cm) (w := w) a b
  constructor
  · intro hRes
    have hEq := sc_pureStdlibResultV2_ret_unique hExec hRes
    rw [← hEq]
    exact hCore
  · intro hEqCore
    rw [hCore] at hEqCore
    injection hEqCore with hPair
    have hVal : optSintVal w (specSignedCheckedVal w
        (decodeScalar a * decodeScalar b)) = res :=
      congrArg Prod.fst hPair
    rw [← hVal]
    exact hExec

/-! ## Local Concrete `i8` Boundary & Operational Canaries -/

/-- Concrete `i8` operational canary: `(-20i8).checked_add(5i8) = Some(-15i8)`.
-/
theorem sintCheckedAdd_i8_neg20_5_canary (cm : CallerMemory)
    (hCM : validCallerMemory cm = true) :
    PureStdlibResultV2 (sintCheckedAddBody .i8)
      { args := [.scalar (encodeScalar .i8 true (Neg.neg 20)),
                 .scalar (encodeScalar .i8 true 5)],
        callerMem := cm }
      (optSintVal .i8 (some (Neg.neg 15))) := by
  have hExec := sintCheckedAdd_exec .i8 cm
    (encodeScalar .i8 true (Neg.neg 20)) (encodeScalar .i8 true 5)
    hCM (checkValV2_encodeScalar .i8 true _)
    (checkValV2_encodeScalar .i8 true _)
  have hDec1 : decodeScalar (encodeScalar .i8 true (Neg.neg 20)) =
      Neg.neg 20 := by
    rw [decodeScalar_encodeScalar]
    apply specWrapInt_eq_self_of_inBounds
    refine ⟨?_, int_negSucc_lt_ofNat 19 128⟩
    change Int.negSucc 127 ≤ Int.negSucc 19
    exact (int_negSucc_le_negSucc_iff 127 19).mpr (Nat.le_of_ble_eq_true rfl)
  have hDec2 : decodeScalar (encodeScalar .i8 true 5) = 5 := by
    rw [decodeScalar_encodeScalar]
    apply specWrapInt_eq_self_of_inBounds
    refine ⟨?_, (int_ofNat_lt_iff 5 128).mpr (Nat.le_of_ble_eq_true rfl)⟩
    change Int.negSucc 127 ≤ Int.ofNat 5
    exact int_negSucc_le_ofNat 127 5
  rw [hDec1, hDec2] at hExec
  exact hExec

/-- Concrete `i8` overflow canary: `i8::MAX.checked_add(1) = None`. -/
theorem sintCheckedAdd_i8_max_one_canary (cm : CallerMemory)
    (hCM : validCallerMemory cm = true) :
    PureStdlibResultV2 (sintCheckedAddBody .i8)
      { args := [.scalar (encodeScalar .i8 true 127),
                 .scalar (encodeScalar .i8 true 1)],
        callerMem := cm }
      (.optionVal none) := by
  have hExec := sintCheckedAdd_exec .i8 cm
    (encodeScalar .i8 true 127) (encodeScalar .i8 true 1)
    hCM (checkValV2_encodeScalar .i8 true _)
    (checkValV2_encodeScalar .i8 true _)
  have hDec1 : decodeScalar (encodeScalar .i8 true 127) = 127 := by
    rw [decodeScalar_encodeScalar]
    exact specWrapInt_eq_self_of_inBounds (scalarInBounds_max .i8 true)
  have hDec2 : decodeScalar (encodeScalar .i8 true 1) = 1 := by
    rw [decodeScalar_encodeScalar]
    apply specWrapInt_eq_self_of_inBounds
    refine ⟨?_, (int_ofNat_lt_iff 1 128).mpr (Nat.le_of_ble_eq_true rfl)⟩
    change Int.negSucc 127 ≤ Int.ofNat 1
    exact int_negSucc_le_ofNat 127 1
  rw [hDec1, hDec2] at hExec
  exact hExec

/-- Concrete `i8` underflow canary: `i8::MIN.checked_sub(1) = None`. -/
theorem sintCheckedSub_i8_min_one_canary (cm : CallerMemory)
    (hCM : validCallerMemory cm = true) :
    PureStdlibResultV2 (sintCheckedSubBody .i8)
      { args := [.scalar (encodeScalar .i8 true (Neg.neg 128)),
                 .scalar (encodeScalar .i8 true 1)],
        callerMem := cm }
      (.optionVal none) := by
  have hExec := sintCheckedSub_exec .i8 cm
    (encodeScalar .i8 true (Neg.neg 128)) (encodeScalar .i8 true 1)
    hCM (checkValV2_encodeScalar .i8 true _)
    (checkValV2_encodeScalar .i8 true _)
  have hDec1 : decodeScalar (encodeScalar .i8 true (Neg.neg 128)) =
      Neg.neg 128 := by
    rw [decodeScalar_encodeScalar]
    exact specWrapInt_eq_self_of_inBounds (scalarInBounds_min .i8 true)
  have hDec2 : decodeScalar (encodeScalar .i8 true 1) = 1 := by
    rw [decodeScalar_encodeScalar]
    apply specWrapInt_eq_self_of_inBounds
    refine ⟨?_, (int_ofNat_lt_iff 1 128).mpr (Nat.le_of_ble_eq_true rfl)⟩
    change Int.negSucc 127 ≤ Int.ofNat 1
    exact int_negSucc_le_ofNat 127 1
  rw [hDec1, hDec2] at hExec
  exact hExec

/-- Concrete `i8` multiplication overflow canary:
`i8::MIN.checked_mul(-1) = None`. -/
theorem sintCheckedMul_i8_min_negOne_canary (cm : CallerMemory)
    (hCM : validCallerMemory cm = true) :
    PureStdlibResultV2 (sintCheckedMulBody .i8)
      { args := [.scalar (encodeScalar .i8 true (Neg.neg 128)),
                 .scalar (encodeScalar .i8 true (Neg.neg 1))],
        callerMem := cm }
      (.optionVal none) := by
  have hExec := sintCheckedMul_exec .i8 cm
    (encodeScalar .i8 true (Neg.neg 128)) (encodeScalar .i8 true (Neg.neg 1))
    hCM (checkValV2_encodeScalar .i8 true _)
    (checkValV2_encodeScalar .i8 true _)
  have hDec1 : decodeScalar (encodeScalar .i8 true (Neg.neg 128)) =
      Neg.neg 128 := by
    rw [decodeScalar_encodeScalar]
    exact specWrapInt_eq_self_of_inBounds (scalarInBounds_min .i8 true)
  have hDec2 : decodeScalar (encodeScalar .i8 true (Neg.neg 1)) =
      Neg.neg 1 := by
    rw [decodeScalar_encodeScalar]
    apply specWrapInt_eq_self_of_inBounds
    refine ⟨?_, int_negSucc_lt_ofNat 0 128⟩
    change Int.negSucc 127 ≤ Int.negSucc 0
    exact (int_negSucc_le_negSucc_iff 127 0).mpr (Nat.le_of_ble_eq_true rfl)
  rw [hDec1, hDec2] at hExec
  exact hExec

end Anneal.Stdlib.SignedChecked

end
