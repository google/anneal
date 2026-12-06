-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import Init.NotationExtra
import Init.Data.BitVec.BasicAux
import Init.Data.Int.Basic
import Init.Data.Nat.Div.Basic
import Init.Data.Nat.Bitwise.Basic
import Init.Control.Except
import Trusted
import Trusted.Correspondence
import Anneal.MirWp
import Anneal.MirCorrespondence.Codec
import Anneal.MirCorrespondence.SimHelpers
import Anneal.MirCorrespondence.ScalarEquiv
import Anneal.MirCorrespondence.EnumEquiv
import Anneal.MirCorrespondence.ValidateLocal
import Anneal.MirCorrespondence.RvalueStep.Frame
import Anneal.MirCorrespondence.RvalueStep.PrimRead

namespace Anneal.MirCorrespondence

open Trusted Trusted.MirAst Trusted.MirSemantics Trusted.Correspondence
open Miri.ABI Miri.Memory Miri.Interpreter
open RvalueStepInternal

/-!
# `ScalarOps.binary` and `ScalarOps.unary` Correspondence
(`Anneal.MirCorrespondence.RvalueStep.ScalarOps`)

Well-formedness of integer operator results and scalar binary/unary
operator simulation lemmas.
-/

/-! ## Section 4: `ScalarOps.binary` and `ScalarOps.unary` -/

private theorem scalarInt_eq_of_data_size (a b : Miri.Memory.ScalarInt)
    (hd : a.data = b.data) (hs : a.size = b.size) : a = b := by
  cases a
  cases b
  dsimp only [Miri.Memory.ScalarInt.data, Miri.Memory.ScalarInt.size] at hd hs
  subst hd; subst hs; rfl

namespace RvalueStepInternal
theorem scalarInt_toBits_miriScalar (w : IntWidth) (bits : BitVec 128) :
    (miriScalar w bits).toBits (toMiriSize w) = .ok (truncateBits w bits) :=
  miriScalar_toUInt w bits

theorem miriScalar_truncateBits (w : IntWidth) (bits : BitVec 128) :
    miriScalar w (truncateBits w bits) = miriScalar w bits := by
  apply scalarInt_eq_of_data_size
  · rw [miriScalar_data, miriScalar_data, truncateBits_idem]
  · cases w <;> rfl
end RvalueStepInternal

private def integerResultWf (w : IntWidth) :
    Except IntegerOpError IntegerResult → Prop
  | .ok (.scalar sc) => sc = miriScalar w sc.data ∧ truncateBits w sc.data = sc.data
  | .ok (.withOverflow sc _) =>
    sc = miriScalar w sc.data ∧ truncateBits w sc.data = sc.data
  | .ok _ => True
  | .error (.scalar (.invalidBool _)) => False
  | .error (.scalar (.invalidChar _)) => False
  | .error _ => True

private def truncatePairWf (w : IntWidth) :
    Except IntegerOpError (Miri.Memory.ScalarInt × Bool) → Prop
  | .ok (sc, _) => sc = miriScalar w sc.data ∧ truncateBits w sc.data = sc.data
  | .error (.scalar (.invalidBool _)) => False
  | .error (.scalar (.invalidChar _)) => False
  | .error _ => True

private theorem truncateFromUInt_wf (w : IntWidth) (x : BitVec 128) :
    truncatePairWf w ((Miri.Memory.ScalarInt.truncateFromUInt x (toMiriSize w)).mapError
      IntegerOpError.scalar) := by
  rw [truncateFromUInt_eq_miriScalar w x]
  dsimp only [Except.mapError, truncatePairWf]
  rw [miriScalar_data w x]
  exact ⟨(miriScalar_truncateBits w x).symm, truncateBits_idem w x⟩

private theorem truncateFromInt_wf (w : IntWidth) (x : Int) :
    truncatePairWf w ((Miri.Memory.ScalarInt.truncateFromInt x (toMiriSize w)).mapError
      IntegerOpError.scalar) := by
  cases h_oob : (decide (x < Neg.neg (HPow.hPow (2 : Int) (127 : Nat))) ||
      decide (x ≥ HPow.hPow (2 : Int) (127 : Nat))) with
  | true =>
    have h_eq : (Miri.Memory.ScalarInt.truncateFromInt x (toMiriSize w)).mapError
        IntegerOpError.scalar = .error (.scalar (.integerOutsideI128 x)) := by
      cases w <;> (dsimp only [Miri.Memory.ScalarInt.truncateFromInt]; rw [h_oob]; rfl)
    rw [h_eq]; exact True.intro
  | false =>
    have h_eq :
        (Miri.Memory.ScalarInt.truncateFromInt x (toMiriSize w)).mapError
            IntegerOpError.scalar =
          match Miri.Memory.ScalarInt.truncateFromUInt (BitVec.ofInt 128 x) (toMiriSize w) with
          | .ok (sc, _) =>
            match (toMiriSize w).signExtend sc.data with
            | .ok decoded => .ok (sc, decoded != x)
            | .error e => .error (.scalar (.sizeError e))
          | .error e => .error (.scalar e) := by
      cases w <;> (dsimp only [Miri.Memory.ScalarInt.truncateFromInt]; rw [h_oob]; rfl)
    rw [h_eq, truncateFromUInt_eq_miriScalar w (BitVec.ofInt 128 x)]
    dsimp only
    rw [miriScalar_data w (BitVec.ofInt 128 x), size_signExtend_eq]
    dsimp only [truncatePairWf]
    rw [miriScalar_data w (BitVec.ofInt 128 x)]
    exact ⟨(miriScalar_truncateBits w (BitVec.ofInt 128 x)).symm,
      truncateBits_idem w (BitVec.ofInt 128 x)⟩

private theorem truncate_body_wf (w : IntWidth) (s : Bool) (v : Int) :
    truncatePairWf w
      (if (toMiriIntType w s).signed then
        let wrapped := (BitVec.ofInt 128 v).toInt
        (Miri.Memory.ScalarInt.truncateFromInt wrapped (toMiriIntType w s).size).mapError
          IntegerOpError.scalar
      else
        (Miri.Memory.ScalarInt.truncateFromUInt (BitVec.ofInt 128 v)
          (toMiriIntType w s).size).mapError IntegerOpError.scalar) := by
  rw [toMiriIntType_signed, toMiriIntType_size]
  cases s with
  | true => exact truncateFromInt_wf w (BitVec.ofInt 128 v).toInt
  | false => exact truncateFromUInt_wf w (BitVec.ofInt 128 v)

private theorem shift_body_wf (op : BinOp) (w₁ w₂ : IntWidth) (s₁ s₂ : Bool)
    (l r : Int) :
    integerResultWf w₁
      (bind (((toMiriIntType w₁ s₁).size.bits).mapError
          (Function.comp IntegerOpError.scalar ScalarIntError.sizeError))
        (fun bits =>
          let amount := HMod.hMod r (Int.ofNat bits.toNat)
          let overflow := amount != r
          let result := match toMiriBinOp op with
            | .Shl | .ShlUnchecked => HShiftLeft.hShiftLeft l amount.toNat
            | _ => HShiftRight.hShiftRight l amount.toNat
          bind
            (if (toMiriIntType w₁ s₁).signed then
              let wrapped := (BitVec.ofInt 128 result).toInt
              (Miri.Memory.ScalarInt.truncateFromInt wrapped
                (toMiriIntType w₁ s₁).size).mapError IntegerOpError.scalar
            else
              (Miri.Memory.ScalarInt.truncateFromUInt (BitVec.ofInt 128 result)
                (toMiriIntType w₁ s₁).size).mapError IntegerOpError.scalar)
            (fun (value, _) =>
              if overflow && (toMiriBinOp op).isUnchecked then
                throw (IntegerOpError.undefinedBehavior
                  (.shiftOverflow (toMiriBinOp op) r (toMiriIntType w₂ s₂).signed))
              else
                pure (IntegerResult.scalar value)))) := by
  have h_bits : ∃ bits, (toMiriIntType w₁ s₁).size.bits = .ok bits := by
    cases w₁ <;> exact ⟨_, rfl⟩
  let ⟨bits, hb⟩ := h_bits
  rw [hb]
  have h_tr := truncate_body_wf w₁ s₁
    (match toMiriBinOp op with
     | .Shl | .ShlUnchecked =>
       HShiftLeft.hShiftLeft l (HMod.hMod r (Int.ofNat bits.toNat)).toNat
     | _ =>
       HShiftRight.hShiftRight l (HMod.hMod r (Int.ofNat bits.toNat)).toNat)
  have h_step :
      ∀ (tr : Except IntegerOpError (Miri.Memory.ScalarInt × Bool)),
        truncatePairWf w₁ tr →
        integerResultWf w₁
          (bind tr (fun (value, _) =>
            if ((HMod.hMod r (Int.ofNat bits.toNat) != r) && (toMiriBinOp op).isUnchecked) then
              throw (IntegerOpError.undefinedBehavior
                (.shiftOverflow (toMiriBinOp op) r (toMiriIntType w₂ s₂).signed))
            else
              pure (IntegerResult.scalar value))) := by
    intro tr htr
    cases tr with
    | error e =>
      cases e with
      | scalar se => cases se <;> exact htr
      | _ => exact True.intro
    | ok p =>
      cases ((HMod.hMod r (Int.ofNat bits.toNat) != r) && (toMiriBinOp op).isUnchecked) with
      | true => exact True.intro
      | false => exact htr
  exact h_step _ h_tr

private theorem scalarResult_body_wf (op : BinOp) (w : IntWidth) (s : Bool)
    (result : Int) :
    integerResultWf w
      (let hostOverflow := if (toMiriIntType w s).signed then
          decide (result < Neg.neg (HPow.hPow (2 : Int) (127 : Nat))) ||
            decide (result ≥ HPow.hPow (2 : Int) (127 : Nat))
        else decide (result < 0) ||
          decide (result ≥ HPow.hPow (2 : Int) (128 : Nat))
       bind
        (if (toMiriIntType w s).signed then
          let wrapped := (BitVec.ofInt 128 result).toInt
          (Miri.Memory.ScalarInt.truncateFromInt wrapped
            (toMiriIntType w s).size).mapError IntegerOpError.scalar
        else
          (Miri.Memory.ScalarInt.truncateFromUInt (BitVec.ofInt 128 result)
            (toMiriIntType w s).size).mapError IntegerOpError.scalar)
        (fun (value, lossy) =>
          if (hostOverflow || lossy) && (toMiriBinOp op).isUnchecked then
            throw (IntegerOpError.undefinedBehavior (.arithmeticOverflow (toMiriBinOp op)))
          else
            pure (if (toMiriBinOp op).isOverflowing then
              IntegerResult.withOverflow value (hostOverflow || lossy)
            else IntegerResult.scalar value))) := by
  have h_tr := truncate_body_wf w s result
  have h_step :
      ∀ (tr : Except IntegerOpError (Miri.Memory.ScalarInt × Bool)) (ho : Bool),
        truncatePairWf w tr →
        integerResultWf w
          (bind tr (fun (value, lossy) =>
            if (ho || lossy) && (toMiriBinOp op).isUnchecked then
              throw (IntegerOpError.undefinedBehavior (.arithmeticOverflow (toMiriBinOp op)))
            else
              pure (if (toMiriBinOp op).isOverflowing then
                IntegerResult.withOverflow value (ho || lossy)
              else IntegerResult.scalar value))) := by
    intro tr ho htr
    cases tr with
    | error e =>
      dsimp only [bind, Bind.bind, Except.bind]
      cases e with
      | scalar se => cases se <;> exact htr
      | _ => exact True.intro
    | ok p =>
      dsimp only [bind, Bind.bind, Except.bind, pure, Pure.pure, Except.pure]
      cases ((ho || p.2) && (toMiriBinOp op).isUnchecked) with
      | true => exact True.intro
      | false =>
        dsimp only [ite_false_eq]
        cases (toMiriBinOp op).isOverflowing with
        | true => exact htr
        | false => exact htr
  exact h_step _ _ h_tr

private theorem arith_body_wf (op : BinOp) (w : IntWidth) (s : Bool) (l r : Int) :
    integerResultWf w
      (let jp2 := fun (_ : PUnit) =>
          bind
            (match toMiriBinOp op with
             | .Add | .AddUnchecked | .AddWithOverflow => pure (l + r)
             | .Sub | .SubUnchecked | .SubWithOverflow => pure (l - r)
             | .Mul | .MulUnchecked | .MulWithOverflow => pure (l * r)
             | .Div => pure (Int.tdiv l r)
             | .Rem => pure (Int.tmod l r)
             | _ => throw (IntegerOpError.invalidBinaryOperator (toMiriBinOp op)))
            (fun result =>
              let hostOverflow := if (toMiriIntType w s).signed then
                  decide (result < Neg.neg (HPow.hPow (2 : Int) (127 : Nat))) || decide (result ≥ HPow.hPow (2 : Int) (127 : Nat))
                else decide (result < 0) || decide (result ≥ HPow.hPow (2 : Int) (128 : Nat))
              bind
                (if (toMiriIntType w s).signed then
                  let wrapped := (BitVec.ofInt 128 result).toInt
                  (Miri.Memory.ScalarInt.truncateFromInt wrapped
                    (toMiriIntType w s).size).mapError IntegerOpError.scalar
                else
                  (Miri.Memory.ScalarInt.truncateFromUInt (BitVec.ofInt 128 result)
                    (toMiriIntType w s).size).mapError IntegerOpError.scalar)
                (fun (value, lossy) =>
                  if (hostOverflow || lossy) && (toMiriBinOp op).isUnchecked then
                    throw (IntegerOpError.undefinedBehavior (.arithmeticOverflow (toMiriBinOp op)))
                  else
                    pure (if (toMiriBinOp op).isOverflowing then
                      IntegerResult.withOverflow value (hostOverflow || lossy)
                    else IntegerResult.scalar value)))
       let jp1 := fun (_ : PUnit) =>
          if (toMiriIntType w s).signed &&
              (toMiriBinOp op == Miri.MIR.BinOp.Div || toMiriBinOp op == Miri.MIR.BinOp.Rem) then
            bind (((toMiriIntType w s).size.signedIntMin).mapError
                (Function.comp IntegerOpError.scalar ScalarIntError.sizeError))
              (fun min =>
                if l == min && r == Neg.neg (1 : Int) then
                  bind (throw (IntegerOpError.undefinedBehavior
                    (if toMiriBinOp op == Miri.MIR.BinOp.Div then .divisionOverflow
                     else .remainderOverflow)) : Except IntegerOpError PUnit) jp2
                else jp2 PUnit.unit)
          else jp2 PUnit.unit
       if r == 0 then
         let jp0 := fun (_ : PUnit) =>
           if toMiriBinOp op == Miri.MIR.BinOp.Rem then
             bind (throw (IntegerOpError.undefinedBehavior .remainderByZero) :
               Except IntegerOpError PUnit) jp1
           else jp1 PUnit.unit
         if toMiriBinOp op == Miri.MIR.BinOp.Div then
           bind (throw (IntegerOpError.undefinedBehavior .divisionByZero) :
             Except IntegerOpError PUnit) jp0
         else jp0 PUnit.unit
       else jp1 PUnit.unit) := by
  have h_wrap :
      ∀ (k : PUnit → Except IntegerOpError IntegerResult),
        integerResultWf w (k PUnit.unit) →
        integerResultWf w
          (let jp1 := fun (_ : PUnit) =>
            if (toMiriIntType w s).signed &&
                (toMiriBinOp op == Miri.MIR.BinOp.Div || toMiriBinOp op == Miri.MIR.BinOp.Rem) then
              bind (((toMiriIntType w s).size.signedIntMin).mapError
                  (Function.comp IntegerOpError.scalar ScalarIntError.sizeError))
                (fun min =>
                  if l == min && r == Neg.neg (1 : Int) then
                    bind (throw (IntegerOpError.undefinedBehavior
                      (if toMiriBinOp op == Miri.MIR.BinOp.Div then .divisionOverflow
                       else .remainderOverflow)) : Except IntegerOpError PUnit) k
                  else k PUnit.unit)
            else k PUnit.unit
           if r == 0 then
             let jp0 := fun (_ : PUnit) =>
               if toMiriBinOp op == Miri.MIR.BinOp.Rem then
                 bind (throw (IntegerOpError.undefinedBehavior .remainderByZero) :
                   Except IntegerOpError PUnit) jp1
               else jp1 PUnit.unit
             if toMiriBinOp op == Miri.MIR.BinOp.Div then
               bind (throw (IntegerOpError.undefinedBehavior .divisionByZero) :
                 Except IntegerOpError PUnit) jp0
             else jp0 PUnit.unit
           else jp1 PUnit.unit) := by
    intro k hk
    have h_jp1 :
        integerResultWf w
          (if (toMiriIntType w s).signed &&
              (toMiriBinOp op == Miri.MIR.BinOp.Div || toMiriBinOp op == Miri.MIR.BinOp.Rem) then
            bind (((toMiriIntType w s).size.signedIntMin).mapError
                (Function.comp IntegerOpError.scalar ScalarIntError.sizeError))
              (fun min =>
                if l == min && r == Neg.neg (1 : Int) then
                  bind (throw (IntegerOpError.undefinedBehavior
                    (if toMiriBinOp op == Miri.MIR.BinOp.Div then .divisionOverflow
                     else .remainderOverflow)) : Except IntegerOpError PUnit) k
                else k PUnit.unit)
          else k PUnit.unit) := by
      rw [toMiriIntType_size, size_signedIntMin_eq]
      cases ((toMiriIntType w s).signed &&
          (toMiriBinOp op == Miri.MIR.BinOp.Div || toMiriBinOp op == Miri.MIR.BinOp.Rem)) with
      | false => exact hk
      | true =>
        dsimp only [ite_true_eq, Except.mapError, bind, Bind.bind, Except.bind]
        cases (l == signedMinInt w && r == Neg.neg (1 : Int)) with
        | true => exact True.intro
        | false => exact hk
    cases (r == 0) with
    | false => exact h_jp1
    | true =>
      dsimp only [ite_true_eq]
      cases h_div : (toMiriBinOp op == Miri.MIR.BinOp.Div) with
      | true => exact True.intro
      | false =>
        dsimp only [ite_false_eq]
        rw [h_div] at h_jp1
        cases h_rem : (toMiriBinOp op == Miri.MIR.BinOp.Rem) with
        | true => exact True.intro
        | false =>
          rw [h_rem] at h_jp1
          exact h_jp1
  apply h_wrap
  cases op with
  | add | addUnchecked | addWithOverflow => exact scalarResult_body_wf _ w s (l + r)
  | sub | subUnchecked | subWithOverflow => exact scalarResult_body_wf _ w s (l - r)
  | mul | mulUnchecked | mulWithOverflow => exact scalarResult_body_wf _ w s (l * r)
  | div => exact scalarResult_body_wf _ w s (Int.tdiv l r)
  | rem => exact scalarResult_body_wf _ w s (Int.tmod l r)
  | _ => exact True.intro

private theorem integerOps_binary_wf (op : BinOp) (w₁ w₂ : IntWidth)
    (s₁ s₂ : Bool) (b₁ b₂ : BitVec 128) :
    integerResultWf w₁
      (Miri.Interpreter.IntegerOps.binary (toMiriBinOp op)
        (miriIntValue ⟨w₁, s₁, b₁⟩) (miriIntValue ⟨w₂, s₂, b₂⟩)) := by
  dsimp only [Miri.Interpreter.IntegerOps.binary, bind, Bind.bind, Except.bind,
    pure, Pure.pure, Except.pure]
  rw [integerOps_decode_eq, integerOps_decode_eq]
  dsimp only
  cases op with
  | shl =>
    have h_sh : (toMiriBinOp .shl == .Shl || toMiriBinOp .shl == .ShlUnchecked ||
        toMiriBinOp .shl == .Shr || toMiriBinOp .shl == .ShrUnchecked) = true := rfl
    rw [h_sh, ite_true_eq]
    exact shift_body_wf .shl w₁ w₂ s₁ s₂ (decodeScalar ⟨w₁, s₁, b₁⟩) (decodeScalar ⟨w₂, s₂, b₂⟩)
  | shlUnchecked =>
    have h_sh : (toMiriBinOp .shlUnchecked == .Shl || toMiriBinOp .shlUnchecked == .ShlUnchecked ||
        toMiriBinOp .shlUnchecked == .Shr || toMiriBinOp .shlUnchecked == .ShrUnchecked) = true := rfl
    rw [h_sh, ite_true_eq]
    exact shift_body_wf .shlUnchecked w₁ w₂ s₁ s₂ (decodeScalar ⟨w₁, s₁, b₁⟩) (decodeScalar ⟨w₂, s₂, b₂⟩)
  | shr =>
    have h_sh : (toMiriBinOp .shr == .Shl || toMiriBinOp .shr == .ShlUnchecked ||
        toMiriBinOp .shr == .Shr || toMiriBinOp .shr == .ShrUnchecked) = true := rfl
    rw [h_sh, ite_true_eq]
    exact shift_body_wf .shr w₁ w₂ s₁ s₂ (decodeScalar ⟨w₁, s₁, b₁⟩) (decodeScalar ⟨w₂, s₂, b₂⟩)
  | shrUnchecked =>
    have h_sh : (toMiriBinOp .shrUnchecked == .Shl || toMiriBinOp .shrUnchecked == .ShlUnchecked ||
        toMiriBinOp .shrUnchecked == .Shr || toMiriBinOp .shrUnchecked == .ShrUnchecked) = true := rfl
    rw [h_sh, ite_true_eq]
    exact shift_body_wf .shrUnchecked w₁ w₂ s₁ s₂ (decodeScalar ⟨w₁, s₁, b₁⟩) (decodeScalar ⟨w₂, s₂, b₂⟩)
  | eq | ne | lt | le | gt | ge | cmp =>
    dsimp only [toMiriBinOp]
    cases ((miriIntValue ⟨w₁, s₁, b₁⟩).type != (miriIntValue ⟨w₂, s₂, b₂⟩).type) <;>
      exact True.intro
  | bitAnd | bitOr | bitXor =>
    change integerResultWf w₁ (if false = true then _ else _)
    dsimp only [ite_false_eq, toMiriBinOp]
    cases ((miriIntValue ⟨w₁, s₁, b₁⟩).type != (miriIntValue ⟨w₂, s₂, b₂⟩).type) with
    | true => exact True.intro
    | false =>
      dsimp only [ite_false_eq, miriIntValue, toMiriIntType]
      rw [miriScalar_toUInt, miriScalar_toUInt]
      dsimp only [Except.mapError, bind, Bind.bind, Except.bind]
      rw [truncateFromUInt_eq_miriScalar w₁]
      dsimp only [Except.mapError, integerResultWf]
      rw [miriScalar_data w₁]
      exact ⟨(miriScalar_truncateBits w₁ _).symm, truncateBits_idem w₁ _⟩
  | add | sub | mul | addUnchecked | subUnchecked | mulUnchecked
  | addWithOverflow | subWithOverflow | mulWithOverflow | div | rem | offset =>
    change integerResultWf w₁ (if false = true then _ else _)
    dsimp only [ite_false_eq]
    cases ((miriIntValue ⟨w₁, s₁, b₁⟩).type != (miriIntValue ⟨w₂, s₂, b₂⟩).type) with
    | true => exact True.intro
    | false =>
      dsimp only [ite_false_eq]
      exact arith_body_wf _ w₁ s₁ (decodeScalar ⟨w₁, s₁, b₁⟩) (decodeScalar ⟨w₂, s₂, b₂⟩)

private theorem integerOps_binary_scalar_wf (op : BinOp) (w₁ w₂ : IntWidth)
    (s₁ s₂ : Bool) (b₁ b₂ : BitVec 128) (sc : Miri.Memory.ScalarInt)
    (h : Miri.Interpreter.IntegerOps.binary (toMiriBinOp op)
        (miriIntValue ⟨w₁, s₁, b₁⟩) (miriIntValue ⟨w₂, s₂, b₂⟩) = .ok (.scalar sc)) :
    sc = miriScalar w₁ sc.data ∧ truncateBits w₁ sc.data = sc.data := by
  have hw := integerOps_binary_wf op w₁ w₂ s₁ s₂ b₁ b₂
  rw [h] at hw
  exact hw

private theorem integerOps_binary_overflow_wf (op : BinOp) (w₁ w₂ : IntWidth)
    (s₁ s₂ : Bool) (b₁ b₂ : BitVec 128) (sc : Miri.Memory.ScalarInt) (o : Bool)
    (h : Miri.Interpreter.IntegerOps.binary (toMiriBinOp op)
        (miriIntValue ⟨w₁, s₁, b₁⟩) (miriIntValue ⟨w₂, s₂, b₂⟩) =
      .ok (.withOverflow sc o)) :
    sc = miriScalar w₁ sc.data ∧ truncateBits w₁ sc.data = sc.data := by
  have hw := integerOps_binary_wf op w₁ w₂ s₁ s₂ b₁ b₂
  rw [h] at hw
  exact hw

private theorem integerOps_binary_no_invalidBool_invalidChar (op : BinOp)
    (w₁ w₂ : IntWidth) (s₁ s₂ : Bool) (b₁ b₂ : BitVec 128) (se : ScalarIntError)
    (h : Miri.Interpreter.IntegerOps.binary (toMiriBinOp op)
        (miriIntValue ⟨w₁, s₁, b₁⟩) (miriIntValue ⟨w₂, s₂, b₂⟩) = .error (.scalar se)) :
    (match se with | .invalidBool _ | .invalidChar _ => False | _ => True) := by
  have hw := integerOps_binary_wf op w₁ w₂ s₁ s₂ b₁ b₂
  rw [h] at hw
  cases se <;> exact hw

private def unaryResultWf (w : IntWidth) :
    Except IntegerOpError Miri.Memory.ScalarInt → Prop
  | .ok sc => sc = miriScalar w sc.data ∧ truncateBits w sc.data = sc.data
  | .error (.scalar (.invalidBool _)) => False
  | .error (.scalar (.invalidChar _)) => False
  | .error _ => True

private theorem unary_truncate_wf (w : IntWidth) (s : Bool) (result : Int) :
    unaryResultWf w
      (bind
        (if (toMiriIntType w s).signed then
          let wrapped := (BitVec.ofInt 128 result).toInt
          (Miri.Memory.ScalarInt.truncateFromInt wrapped
            (toMiriIntType w s).size).mapError IntegerOpError.scalar
        else
          (Miri.Memory.ScalarInt.truncateFromUInt (BitVec.ofInt 128 result)
            (toMiriIntType w s).size).mapError IntegerOpError.scalar)
        (fun x => pure x.1)) := by
  have h_tr := truncate_body_wf w s result
  have h_step :
      ∀ (tr : Except IntegerOpError (Miri.Memory.ScalarInt × Bool)),
        truncatePairWf w tr →
        unaryResultWf w (bind tr (fun x => pure x.1)) := by
    intro tr htr
    cases tr with
    | error e =>
      cases e with
      | scalar se => cases se <;> exact htr
      | _ => exact True.intro
    | ok p => exact htr
  exact h_step _ h_tr

private theorem integerOps_unary_wf_all (op : UnOp) (w : IntWidth) (s : Bool)
    (bits : BitVec 128) :
    unaryResultWf w
      (Miri.Interpreter.IntegerOps.unary (toMiriUnOp op) (miriIntValue ⟨w, s, bits⟩)) := by
  dsimp only [Miri.Interpreter.IntegerOps.unary, bind, Bind.bind, Except.bind,
    pure, Pure.pure, Except.pure]
  rw [integerOps_decode_eq]
  cases op with
  | ptrMetadata => exact True.intro
  | not => exact unary_truncate_wf w s (Complement.complement (decodeScalar ⟨w, s, bits⟩))
  | neg =>
    dsimp only [toMiriUnOp, miriIntValue]
    have h_sgn := toMiriIntType_signed w s
    cases s with
    | false =>
      simp only [h_sgn, Bool.false_eq_true, ite_false]
      exact True.intro
    | true =>
      simp only [h_sgn, ite_true]
      exact unary_truncate_wf w true (Neg.neg (decodeScalar ⟨w, true, bits⟩))

private theorem integerOps_unary_wf (op : UnOp) (w : IntWidth) (s : Bool)
    (bits : BitVec 128) (sc : Miri.Memory.ScalarInt)
    (h : Miri.Interpreter.IntegerOps.unary (toMiriUnOp op)
        (miriIntValue ⟨w, s, bits⟩) = .ok sc) :
    sc = miriScalar w sc.data ∧ truncateBits w sc.data = sc.data := by
  have hw := integerOps_unary_wf_all op w s bits
  rw [h] at hw
  exact hw

private theorem integerOps_unary_no_invalidBool_invalidChar (op : UnOp)
    (w : IntWidth) (s : Bool) (bits : BitVec 128) (se : ScalarIntError)
    (h : Miri.Interpreter.IntegerOps.unary (toMiriUnOp op)
        (miriIntValue ⟨w, s, bits⟩) = .error (.scalar se)) :
    (match se with | .invalidBool _ | .invalidChar _ => False | _ => True) := by
  have hw := integerOps_unary_wf_all op w s bits
  rw [h] at hw
  cases se <;> exact hw

private theorem scalarOps_classify_bool (rp : RefProg) (c : Choice)
    (st : Miri.Interpreter.MachineHooks.State Unit RefUser) :
    (Miri.Interpreter.ExecutionMachine.scalarHooks (refExecCfg rp)).classify c
        (tyIdFor rp.types .bool) st = .ok .boolean st := by
  dsimp only [Miri.Interpreter.ExecutionMachine.scalarHooks,
    Miri.Interpreter.ExecutionScalar.hooks, refExecCfg,
    Miri.Interpreter.ExecutionMachine.withValidation, refExecutionConfig,
    refScalarLeaves]
  rw [resolveTy_tyIdFor_of_aux (code := 0) rfl]

private theorem scalarOps_classify_int (rp : RefProg) (c : Choice)
    (w : IntWidth) (s : Bool)
    (st : Miri.Interpreter.MachineHooks.State Unit RefUser) :
    (Miri.Interpreter.ExecutionMachine.scalarHooks (refExecCfg rp)).classify c
        (tyIdFor rp.types (.int w s)) st = .ok (.integer (toMiriIntKind w s)) st := by
  have h_res : resolveTy rp.types (tyIdFor rp.types (.int w s)) = some (.int w s) := by
    cases w <;> cases s <;> exact resolveTy_tyIdFor_of_aux rfl
  dsimp only [Miri.Interpreter.ExecutionMachine.scalarHooks,
    Miri.Interpreter.ExecutionScalar.hooks, refExecCfg,
    Miri.Interpreter.ExecutionMachine.withValidation, refExecutionConfig,
    refScalarLeaves]
  rw [h_res]

theorem resolveTy_tyIdFor_bool (types : List MirTy) :
    resolveTy types (tyIdFor types .bool) = some .bool :=
  resolveTy_tyIdFor_of_aux (code := 0) rfl

theorem resolveTy_tyIdFor_int (types : List MirTy) (w : IntWidth) (s : Bool) :
    resolveTy types (tyIdFor types (.int w s)) = some (.int w s) := by
  cases w <;> cases s <;> exact resolveTy_tyIdFor_of_aux rfl

/-- `resolveTy` inverts `tyIdFor` whenever it succeeds. -/
theorem resolveTy_tyIdFor_some_eq {types : List MirTy} {ty t : MirTy}
    (h : resolveTy types (tyIdFor types ty) = some t) : t = ty := by
  cases h_idx : indexOfTy types ty with
  | some idx =>
    have h_ty : tyIdFor types ty = idx := by
      dsimp only [tyIdFor]; rw [h_idx]
    let ⟨h_g, _⟩ := indexOfTy_some_getElem? h_idx
    rw [h_ty] at h
    dsimp only [resolveTy] at h
    rw [h_g] at h
    injection h with h_eq
    exact h_eq.symm
  | none =>
    cases h_aux : auxTyCode ty with
    | some code =>
      rw [resolveTy_tyIdFor_of_aux h_aux] at h
      injection h with h_eq
      exact h_eq.symm
    | none =>
      have h_ty : tyIdFor types ty = types.length + 14 := by
        dsimp only [tyIdFor]; rw [h_idx, h_aux]
      rw [h_ty] at h
      dsimp only [resolveTy] at h
      have h_le : types.length ≤ types.length + 14 := Nat.le_add_right _ 14
      rw [mirGetElem?_none_of_ge h_le] at h
      have h_ble : Nat.ble types.length (types.length + 14) = true :=
        Nat.ble_eq.mpr h_le
      dsimp only at h
      rw [h_ble, ite_true_eq, Nat.add_sub_cancel_left] at h
      cases h

/-- Distinct types have distinct canonical `TyId`s when the first resolves. -/
theorem tyIdFor_beq_false_of_ne {types : List MirTy} {a b : MirTy}
    (h_a : resolveTy types (tyIdFor types a) = some a) (h_ne : a ≠ b) :
    (tyIdFor types a == tyIdFor types b) = false := by
  cases h_b : (tyIdFor types a == tyIdFor types b) with
  | false => rfl
  | true =>
    have h_eq : tyIdFor types a = tyIdFor types b := eq_of_beq h_b
    rw [h_eq] at h_a
    exact False.elim (h_ne (resolveTy_tyIdFor_some_eq h_a))

private theorem stepErrorFaultKind_integerError (err : IntegerOpError) :
    stepErrorFaultKind (Miri.Interpreter.ScalarOps.integerError err) =
      some (match err with
      | .undefinedBehavior _ => .undefined
      | .scalar (.invalidBool _) => .undefined
      | .scalar (.invalidChar _) => .undefined
      | _ => .unsupported) := by
  cases err with
  | scalar se => cases se <;> rfl
  | undefinedBehavior _ => rfl
  | asymmetricTypes _ _ => rfl
  | invalidBinaryOperator _ => rfl
  | invalidUnaryOperator _ _ => rfl

namespace RvalueStepInternal
theorem checkVal_scalar_of_trunc (w : IntWidth) (s : Bool)
    (bits : BitVec 128) (h_tr : truncateBits w bits = bits) :
    checkVal (.scalar ⟨w, s, bits⟩) (.int w s) = true := by
  have h_wf : (ScalarVal.mk w s bits).wf = true := by
    dsimp only [ScalarVal.wf]; rw [h_tr]; exact beq_self_eq_true _
  dsimp only [checkVal, Val.ty?]
  rw [h_wf, ite_true_eq]
  dsimp only [MirTy.beq]
  rw [IntWidth.beq_refl]
  cases s <;> rfl
end RvalueStepInternal

private theorem scalarOps_bool_bin_unfold (rp : RefProg) (c : Choice)
    (op : BinOp) (lb rb : Bool)
    (st : Miri.Interpreter.MachineHooks.State Unit RefUser) :
    let sc := Miri.Interpreter.ExecutionMachine.scalarHooks (refExecCfg rp)
    let lhs : RvalueImmTy Miri.Memory.Provenance :=
      ⟨.scalar (.fromBool lb), refLocalLayoutForTy rp.types .bool⟩
    let rhs : RvalueImmTy Miri.Memory.Provenance :=
      ⟨.scalar (.fromBool rb), refLocalLayoutForTy rp.types .bool⟩
    Miri.Interpreter.ScalarOps.binary sc c (toMiriBinOp op) lhs rhs st =
      match Miri.Interpreter.IntegerOps.binaryBool (toMiriBinOp op) lb rb with
      | .error e => .error (Miri.Interpreter.ScalarOps.integerError e) st
      | .ok (.boolean b) =>
        .ok ⟨.scalar (.fromBool b), refLocalLayoutForTy rp.types .bool⟩ st
      | .ok _ => .error (.invalidProgram "non-bool binaryBool") st := by
  intro sc lhs rhs
  dsimp only [Miri.Interpreter.ScalarOps.binary, bind, Bind.bind, lhs, rhs]
  change (EStateM.bind (sc.classify c (tyIdFor rp.types .bool)) _ st) = _
  rw [eStateM_bind_ok (scalarOps_classify_bool rp c st)]
  dsimp only
  change (EStateM.bind
      (if (tyIdFor rp.types .bool == tyIdFor rp.types .bool) = true then
        EStateM.pure ()
      else EStateM.throw (StepError.invalidProgram "asymmetric scalar operand types")) _ st) = _
  rw [beq_self_eq_true, ite_true_eq, eStateM_bind_pure]
  cases lb <;> cases rb <;> cases op <;> rfl

/-- Result of `ScalarOps.finish` (and the surrounding `liftResult`) on an
`IntegerOps.binary` result whose left operand has type `.int w s`. -/
private noncomputable def refIntBinRes (types : List MirTy) (w : IntWidth)
    (s : Bool) (st : Miri.Interpreter.MachineHooks.State Unit RefUser) :
    Except IntegerOpError IntegerResult →
      EStateM.Result StepError (Miri.Interpreter.MachineHooks.State Unit RefUser)
        (RvalueImmTy Miri.Memory.Provenance)
  | .error err => .error (Miri.Interpreter.ScalarOps.integerError err) st
  | .ok (.scalar sv) =>
    .ok ⟨.scalar (.fromScalarInt sv), refLocalLayoutForTy types (.int w s)⟩ st
  | .ok (.boolean b) =>
    .ok ⟨.scalar (.fromBool b), refLocalLayoutForTy types .bool⟩ st
  | .ok (.withOverflow sv o) =>
    .ok ⟨.scalarPair (.fromScalarInt sv) (.fromBool o),
      refLocalLayoutForTy types (.tuple [.int w s, .bool])⟩ st
  | .ok (.ordering o) =>
    .ok ⟨valToMiriImmediate .ordering (.ordering (refOrderingOfMiri o)),
      refLocalLayoutForTy types .ordering⟩ st

private theorem scalarHooks_overflowLayout_int (rp : RefProg) (c : Choice)
    (w : IntWidth) (s : Bool)
    (st : Miri.Interpreter.MachineHooks.State Unit RefUser) :
    (Miri.Interpreter.ExecutionMachine.scalarHooks (refExecCfg rp)).overflowLayout
        c (refLocalLayoutForTy rp.types (.int w s)) st =
      .ok (refLocalLayoutForTy rp.types (.tuple [.int w s, .bool])) st := by
  dsimp only [Miri.Interpreter.ExecutionMachine.scalarHooks,
    Miri.Interpreter.ExecutionScalar.hooks, refExecCfg,
    Miri.Interpreter.ExecutionMachine.withValidation, refExecutionConfig,
    refScalarLeaves, refLocalLayoutForTy]
  rw [resolveTy_tyIdFor_int]

private theorem scalarOps_int_bin_unfold (rp : RefProg) (c : Choice)
    (op : BinOp) (w₁ w₂ : IntWidth) (s₁ s₂ : Bool) (b₁ b₂ : BitVec 128)
    (st : Miri.Interpreter.MachineHooks.State Unit RefUser) :
    let sc := Miri.Interpreter.ExecutionMachine.scalarHooks (refExecCfg rp)
    let lhs : RvalueImmTy Miri.Memory.Provenance :=
      ⟨.scalar (.fromScalarInt (miriScalar w₁ b₁)),
        refLocalLayoutForTy rp.types (.int w₁ s₁)⟩
    let rhs : RvalueImmTy Miri.Memory.Provenance :=
      ⟨.scalar (.fromScalarInt (miriScalar w₂ b₂)),
        refLocalLayoutForTy rp.types (.int w₂ s₂)⟩
    Miri.Interpreter.ScalarOps.binary sc c (toMiriBinOp op) lhs rhs st =
      (if !(toMiriBinOp op == .Shl || toMiriBinOp op == .ShlUnchecked ||
            toMiriBinOp op == .Shr || toMiriBinOp op == .ShrUnchecked) then
          if (tyIdFor rp.types (.int w₁ s₁) ==
              tyIdFor rp.types (.int w₂ s₂)) then
            refIntBinRes rp.types w₁ s₁ st
              (Miri.Interpreter.IntegerOps.binary (toMiriBinOp op)
                (miriIntValue ⟨w₁, s₁, b₁⟩) (miriIntValue ⟨w₂, s₂, b₂⟩))
          else .error (.invalidProgram "asymmetric scalar operand types") st
        else
          refIntBinRes rp.types w₁ s₁ st
            (Miri.Interpreter.IntegerOps.binary (toMiriBinOp op)
              (miriIntValue ⟨w₁, s₁, b₁⟩) (miriIntValue ⟨w₂, s₂, b₂⟩))) := by
  intro sc lhs rhs
  dsimp only [Miri.Interpreter.ScalarOps.binary, bind, Bind.bind, lhs, rhs]
  change (EStateM.bind (sc.classify c (tyIdFor rp.types (.int w₁ s₁))) _ st) = _
  rw [eStateM_bind_ok (scalarOps_classify_int rp c w₁ s₁ st)]
  dsimp only
  change (EStateM.bind (sc.classify c (tyIdFor rp.types (.int w₂ s₂))) _ st) = _
  rw [eStateM_bind_ok (scalarOps_classify_int rp c w₂ s₂ st)]
  dsimp only
  cases w₁ <;> (
    change (EStateM.bind (EStateM.pure (miriIntValue ⟨_, s₁, b₁⟩)) _ st) = _
    rw [eStateM_bind_pure]
    cases w₂ <;> (
      change (EStateM.bind (EStateM.pure (miriIntValue ⟨_, s₂, b₂⟩)) _ st) = _
      rw [eStateM_bind_pure]
      change (if (!(toMiriBinOp op == Miri.MIR.BinOp.Shl ||
          toMiriBinOp op == Miri.MIR.BinOp.ShlUnchecked ||
          toMiriBinOp op == Miri.MIR.BinOp.Shr ||
          toMiriBinOp op == Miri.MIR.BinOp.ShrUnchecked)) = true then
            (_ : Miri.Interpreter.RvalueM
              (Miri.Interpreter.MachineHooks.State Unit RefUser)
              (RvalueImmTy Miri.Memory.Provenance))
          else _) st = _
      cases (toMiriBinOp op == Miri.MIR.BinOp.Shl ||
          toMiriBinOp op == Miri.MIR.BinOp.ShlUnchecked ||
          toMiriBinOp op == Miri.MIR.BinOp.Shr ||
          toMiriBinOp op == Miri.MIR.BinOp.ShrUnchecked) with
      | true =>
        dsimp only [Bool.not, ite_false_eq]
        cases Miri.Interpreter.IntegerOps.binary (toMiriBinOp op)
            (miriIntValue ⟨_, s₁, b₁⟩) (miriIntValue ⟨_, s₂, b₂⟩) with
        | error _ => rfl
        | ok r =>
          cases r with
          | scalar _ => rfl
          | boolean _ => rfl
          | ordering o => cases o <;> rfl
          | withOverflow sv o =>
            change EStateM.bind
              ((Miri.Interpreter.ExecutionMachine.scalarHooks
                (refExecCfg rp)).overflowLayout c
                (refLocalLayoutForTy rp.types (.int _ s₁)))
              (fun layout => EStateM.pure
                (⟨.scalarPair (.fromScalarInt sv) (.fromBool o), layout⟩ :
                  RvalueImmTy Miri.Memory.Provenance)) st = _
            rw [eStateM_bind_ok (scalarHooks_overflowLayout_int rp c _ s₁ st)]
            rfl
      | false =>
        dsimp only [Bool.not, ite_true_eq]
        change (EStateM.bind
            (if (tyIdFor rp.types (.int _ s₁) ==
                tyIdFor rp.types (.int _ s₂)) = true then
              EStateM.pure ()
            else EStateM.throw
              (StepError.invalidProgram "asymmetric scalar operand types"))
            _ st) = _
        cases (tyIdFor rp.types (.int _ s₁) ==
            tyIdFor rp.types (.int _ s₂)) with
        | false => rfl
        | true =>
          dsimp only [ite_true_eq]
          rw [eStateM_bind_pure]
          cases Miri.Interpreter.IntegerOps.binary (toMiriBinOp op)
              (miriIntValue ⟨_, s₁, b₁⟩) (miriIntValue ⟨_, s₂, b₂⟩) with
          | error _ => rfl
          | ok r =>
            cases r with
            | scalar _ => rfl
            | boolean _ => rfl
            | ordering o => cases o <;> rfl
            | withOverflow sv o =>
              change EStateM.bind
                ((Miri.Interpreter.ExecutionMachine.scalarHooks
                  (refExecCfg rp)).overflowLayout c
                  (refLocalLayoutForTy rp.types (.int _ s₁)))
                (fun layout => EStateM.pure
                  (⟨.scalarPair (.fromScalarInt sv) (.fromBool o), layout⟩ :
                    RvalueImmTy Miri.Memory.Provenance)) st = _
              rw [eStateM_bind_ok
                (scalarHooks_overflowLayout_int rp c _ s₁ st)]
              rfl))

private theorem scalarOps_classify_char (rp : RefProg) (c : Choice)
    (st : Miri.Interpreter.MachineHooks.State Unit RefUser)
    (h_res : resolveTy rp.types (tyIdFor rp.types .char) = some .char) :
    (Miri.Interpreter.ExecutionMachine.scalarHooks (refExecCfg rp)).classify c
        (tyIdFor rp.types .char) st = .ok .character st := by
  dsimp only [Miri.Interpreter.ExecutionMachine.scalarHooks,
    Miri.Interpreter.ExecutionScalar.hooks, refExecCfg,
    Miri.Interpreter.ExecutionMachine.withValidation, refExecutionConfig,
    refScalarLeaves]
  rw [h_res]

/-- Classifying a `char` or overflow-pair type either fails closed
(`.unsupported`) or yields `.character`; it never yields `.integer` or
`.boolean`. -/
private theorem scalarOps_classify_char_or_pair (rp : RefProg) (c : Choice)
    (ty : MirTy) (st : Miri.Interpreter.MachineHooks.State Unit RefUser)
    (h_ty : ty = .char ∨ ∃ w s, ty = .tuple [.int w s, .bool]) :
    (∃ e, (Miri.Interpreter.ExecutionMachine.scalarHooks (refExecCfg rp)).classify
        c (tyIdFor rp.types ty) st = .error e st ∧
        stepErrorFaultKind e = some .unsupported) ∨
      (Miri.Interpreter.ExecutionMachine.scalarHooks (refExecCfg rp)).classify c
        (tyIdFor rp.types ty) st = .ok .character st := by
  dsimp only [Miri.Interpreter.ExecutionMachine.scalarHooks,
    Miri.Interpreter.ExecutionScalar.hooks, refExecCfg,
    Miri.Interpreter.ExecutionMachine.withValidation, refExecutionConfig,
    refScalarLeaves]
  cases h_r : resolveTy rp.types (tyIdFor rp.types ty) with
  | none => exact Or.inl ⟨_, rfl, rfl⟩
  | some t =>
    have h_eq := resolveTy_tyIdFor_some_eq h_r
    subst h_eq
    cases h_ty with
    | inl hc => subst hc; exact Or.inr rfl
    | inr hp =>
      let ⟨w, s, hty⟩ := hp
      subst hty
      exact Or.inl ⟨_, rfl, rfl⟩

/-- `ScalarOps.binary` on two `char` operands. -/
private theorem scalarOps_char_bin_unfold (rp : RefProg) (c : Choice)
    (op : BinOp) (l r : Char)
    (st : Miri.Interpreter.MachineHooks.State Unit RefUser)
    (h_res : resolveTy rp.types (tyIdFor rp.types .char) = some .char) :
    let sc := Miri.Interpreter.ExecutionMachine.scalarHooks (refExecCfg rp)
    let lhs : RvalueImmTy Miri.Memory.Provenance :=
      ⟨.scalar (.fromChar l), refLocalLayoutForTy rp.types .char⟩
    let rhs : RvalueImmTy Miri.Memory.Provenance :=
      ⟨.scalar (.fromChar r), refLocalLayoutForTy rp.types .char⟩
    Miri.Interpreter.ScalarOps.binary sc c (toMiriBinOp op) lhs rhs st =
      match Miri.Interpreter.IntegerOps.binaryChar (toMiriBinOp op) l r with
      | .error err => .error (Miri.Interpreter.ScalarOps.integerError err) st
      | .ok (.boolean b) =>
        .ok ⟨.scalar (.fromBool b), refLocalLayoutForTy rp.types .bool⟩ st
      | .ok (.ordering o) =>
        .ok ⟨valToMiriImmediate .ordering (.ordering (refOrderingOfMiri o)),
          refLocalLayoutForTy rp.types .ordering⟩ st
      | .ok (.scalar sv) =>
        .ok ⟨.scalar (.fromScalarInt sv), refLocalLayoutForTy rp.types .char⟩ st
      | .ok (.withOverflow _ _) =>
        .error (.invalidProgram "overflow layout on non-integer type") st := by
  intro sc lhs rhs
  dsimp only [Miri.Interpreter.ScalarOps.binary, bind, Bind.bind, lhs, rhs]
  change (EStateM.bind (sc.classify c (tyIdFor rp.types .char)) _ st) = _
  rw [eStateM_bind_ok (scalarOps_classify_char rp c st h_res)]
  dsimp only
  change (EStateM.bind
      (if (tyIdFor rp.types .char == tyIdFor rp.types .char) = true then
        EStateM.pure ()
      else EStateM.throw
        (StepError.invalidProgram "asymmetric scalar operand types")) _ st) = _
  rw [beq_self_eq_true, ite_true_eq, eStateM_bind_pure]
  change (EStateM.bind (EStateM.pure (Miri.Memory.Scalar.fromChar
    (Prov := Miri.Memory.Provenance) l)) _ st) = _
  rw [eStateM_bind_pure]
  change (EStateM.bind (EStateM.pure (Miri.Memory.Scalar.fromChar
    (Prov := Miri.Memory.Provenance) r)) _ st) = _
  rw [eStateM_bind_pure]
  rw [scalar_toChar_fromChar, scalar_toChar_fromChar]
  change (EStateM.bind (EStateM.pure l) _ st) = _
  rw [eStateM_bind_pure]
  change (EStateM.bind (EStateM.pure r) _ st) = _
  rw [eStateM_bind_pure]
  cases Miri.Interpreter.IntegerOps.binaryChar (toMiriBinOp op) l r with
  | error _ => rfl
  | ok res =>
    cases res with
    | scalar _ => rfl
    | boolean _ => rfl
    | ordering o => cases o <;> rfl
    | withOverflow sv o =>
      change EStateM.bind
        ((Miri.Interpreter.ExecutionMachine.scalarHooks
          (refExecCfg rp)).overflowLayout c (refLocalLayoutForTy rp.types .char))
        (fun layout => EStateM.pure
          (⟨.scalarPair (.fromScalarInt sv) (.fromBool o), layout⟩ :
            RvalueImmTy Miri.Memory.Provenance)) st = _
      have h_ovl :
          (Miri.Interpreter.ExecutionMachine.scalarHooks
            (refExecCfg rp)).overflowLayout c
            (refLocalLayoutForTy rp.types .char) st =
          .error (.invalidProgram "overflow layout on non-integer type") st := by
        dsimp only [Miri.Interpreter.ExecutionMachine.scalarHooks,
          Miri.Interpreter.ExecutionScalar.hooks, refExecCfg,
          Miri.Interpreter.ExecutionMachine.withValidation, refExecutionConfig,
          refScalarLeaves, refLocalLayoutForTy]
        rw [h_res]
      rw [eStateM_bind_err h_ovl]

/-- With `evalRefMiriBinOp`'s scalar arm, the reference binary operator on two
integers is `refIntResultVal` of `IntegerOps.binary`. -/
private theorem evalRefMiriBinOp_eq_match (op : BinOp) (sv₁ sv₂ : ScalarVal) :
    evalRefBinOp op (.scalar sv₁) (.scalar sv₂) =
      refIntResultVal sv₁.width sv₁.signed
        (Miri.Interpreter.IntegerOps.binary (toMiriBinOp op)
          (miriIntValue sv₁) (miriIntValue sv₂)) := rfl

private theorem checkVal_scalar_of_trunc' (w : IntWidth) (s : Bool)
    (bits : BitVec 128) (h_tr : truncateBits w bits = bits) :
    (ScalarVal.mk w s bits).wf = true := by
  dsimp only [ScalarVal.wf]; rw [h_tr]; exact beq_self_eq_true _

private theorem checkVal_pair_of_trunc (w : IntWidth) (s : Bool)
    (bits : BitVec 128) (b : Bool) (h_tr : truncateBits w bits = bits) :
    checkVal (.tuple [.scalar ⟨w, s, bits⟩, .bool b])
      (.tuple [.int w s, .bool]) = true := by
  have h_wf := checkVal_scalar_of_trunc' w s bits h_tr
  dsimp only [checkVal, Val.ty?]
  rw [h_wf, ite_true_eq]
  dsimp only [MirTy.beq, MirTy.beqList]
  rw [IntWidth.beq_refl]
  cases s <;> rfl

/-- Result of an integer binary operator on `IntegerOps.binary`'s result
`res0`: the reference value and the `ScalarOps.binary` result agree. -/
private theorem refIntBinRes_handle (rp : RefProg) (op : BinOp)
    (w₁ w₂ : IntWidth) (s₁ s₂ : Bool) (b₁ b₂ : BitVec 128)
    (st : Miri.Interpreter.MachineHooks.State Unit RefUser)
    (res0 : Except IntegerOpError IntegerResult)
    (h_bin : Miri.Interpreter.IntegerOps.binary (toMiriBinOp op)
      (miriIntValue ⟨w₁, s₁, b₁⟩) (miriIntValue ⟨w₂, s₂, b₂⟩) = res0) :
    match refIntResultVal w₁ s₁ res0 with
    | .error k =>
      ∃ err st', refIntBinRes rp.types w₁ s₁ st res0 = .error err st' ∧
        stepErrorFaultKind err = some k
    | .ok v =>
      ∃ resTy : MirTy,
        checkVal v resTy = true ∧
        isSupportedScalarOrUnitTy resTy = true ∧
        refIntBinRes rp.types w₁ s₁ st res0 =
          .ok ⟨valToMiriImmediate resTy v, refLocalLayoutForTy rp.types resTy⟩
            st := by
  cases res0 with
  | error err =>
    cases err with
    | undefinedBehavior _ => exact ⟨_, _, rfl, rfl⟩
    | asymmetricTypes _ _ | invalidBinaryOperator _ | invalidUnaryOperator _ =>
      exact ⟨_, _, rfl, rfl⟩
    | scalar se =>
      have h_no := integerOps_binary_no_invalidBool_invalidChar op w₁ w₂ s₁ s₂
        b₁ b₂ se h_bin
      cases se with
      | invalidBool _ | invalidChar _ => exact False.elim h_no
      | _ => exact ⟨_, _, rfl, rfl⟩
  | ok r =>
    cases r with
    | boolean b => exact ⟨.bool, rfl, rfl, rfl⟩
    | ordering o => exact ⟨.ordering, rfl, rfl, rfl⟩
    | scalar sv =>
      let ⟨h_sv, h_tr⟩ := integerOps_binary_scalar_wf op w₁ w₂ s₁ s₂ b₁ b₂ sv
        h_bin
      refine ⟨.int w₁ s₁, checkVal_scalar_of_trunc w₁ s₁ sv.data h_tr, rfl, ?_⟩
      dsimp only [refIntBinRes, valToMiriImmediate]
      rw [← h_sv]
    | withOverflow sv o =>
      let ⟨h_sv, h_tr⟩ := integerOps_binary_overflow_wf op w₁ w₂ s₁ s₂ b₁ b₂
        sv o h_bin
      refine ⟨.tuple [.int w₁ s₁, .bool],
        checkVal_pair_of_trunc w₁ s₁ sv.data o h_tr, rfl, ?_⟩
      dsimp only [refIntBinRes, valToMiriImmediate]
      rw [← h_sv]

/-- `ScalarOps.binary` fails closed with an asymmetric-type error when the left
operand classifies as `boolean` or `character` and the operand types differ. -/
private theorem scalarOps_binary_asym (rp : RefProg) (c : Choice) (op : BinOp)
    (lTy rTy : MirTy) (lImm rImm : Miri.Interpreter.Immediate Miri.Memory.Provenance)
    (st : Miri.Interpreter.MachineHooks.State Unit RefUser)
    (k : Miri.Interpreter.ScalarTypeClass)
    (h_cl : (Miri.Interpreter.ExecutionMachine.scalarHooks (refExecCfg rp)).classify
      c (tyIdFor rp.types lTy) st = .ok k st)
    (h_k : k = .boolean ∨ k = .character)
    (h_ne : (tyIdFor rp.types lTy == tyIdFor rp.types rTy) = false) :
    Miri.Interpreter.ScalarOps.binary
        (Miri.Interpreter.ExecutionMachine.scalarHooks (refExecCfg rp)) c
        (toMiriBinOp op) ⟨lImm, refLocalLayoutForTy rp.types lTy⟩
        ⟨rImm, refLocalLayoutForTy rp.types rTy⟩ st =
      .error (.invalidProgram "asymmetric scalar operand types") st := by
  dsimp only [Miri.Interpreter.ScalarOps.binary, bind, Bind.bind]
  change (EStateM.bind ((Miri.Interpreter.ExecutionMachine.scalarHooks
    (refExecCfg rp)).classify c (tyIdFor rp.types lTy)) _ st) = _
  rw [eStateM_bind_ok h_cl]
  cases h_k with
  | inl hb =>
    subst hb
    change (EStateM.bind
        (if (tyIdFor rp.types lTy == tyIdFor rp.types rTy) = true then
          EStateM.pure ()
        else EStateM.throw
          (StepError.invalidProgram "asymmetric scalar operand types")) _ st) = _
    rw [h_ne]; rfl
  | inr hc =>
    subst hc
    change (EStateM.bind
        (if (tyIdFor rp.types lTy == tyIdFor rp.types rTy) = true then
          EStateM.pure ()
        else EStateM.throw
          (StepError.invalidProgram "asymmetric scalar operand types")) _ st) = _
    rw [h_ne]; rfl

theorem scalarOps_binary_ref_eq (rp : RefProg) (c : Choice) (op : BinOp)
    (lTy rTy : MirTy) (lVal rVal : Val)
    (st : Miri.Interpreter.MachineHooks.State Unit RefUser)
    (h_lcv : checkVal lVal lTy = true) (h_lpr : isPrimitiveReadableTy lTy = true)
    (h_rcv : checkVal rVal rTy = true) (h_rpr : isPrimitiveReadableTy rTy = true)
    (h_lres : resolveTy rp.types (tyIdFor rp.types lTy) = some lTy) :
    let sc := Miri.Interpreter.ExecutionMachine.scalarHooks (refExecCfg rp)
    let lhs : RvalueImmTy Miri.Memory.Provenance :=
      ⟨valToMiriImmediate lTy lVal, refLocalLayoutForTy rp.types lTy⟩
    let rhs : RvalueImmTy Miri.Memory.Provenance :=
      ⟨valToMiriImmediate rTy rVal, refLocalLayoutForTy rp.types rTy⟩
    let res := Miri.Interpreter.ScalarOps.binary sc c (toMiriBinOp op) lhs rhs st
    match evalBinOp op lVal rVal with
    | .error k =>
      ∃ err st', res = .error err st' ∧ stepErrorFaultKind err = some k
    | .ok v =>
      ∃ resTy : MirTy,
        checkVal v resTy = true ∧
        isSupportedScalarOrUnitTy resTy = true ∧
        res = .ok ⟨valToMiriImmediate resTy v, refLocalLayoutForTy rp.types resTy⟩
          st := by
  intro sc lhs rhs res
  rw [← evalRefBinOp_eq op lVal rVal]
  -- Shape of the right operand.
  have h_rshape : (∃ rb, rTy = .bool ∧ rVal = .bool rb) ∨
      (∃ w₂ s₂ b₂, rTy = .int w₂ s₂ ∧ rVal = .scalar ⟨w₂, s₂, b₂⟩ ∧
        truncateBits w₂ b₂ = b₂) ∨
      (∃ rc, rTy = .char ∧ rVal = .char rc) ∨
      (∃ w₂ s₂ b₂ bo, rTy = .tuple [.int w₂ s₂, .bool] ∧
        rVal = .tuple [.scalar ⟨w₂, s₂, b₂⟩, .bool bo]) := by
    cases isPrimitiveReadableTy_cases h_rpr with
    | inl hb =>
      subst hb
      let ⟨rb, hv⟩ := checkVal_bool_inv h_rcv
      exact Or.inl ⟨rb, rfl, hv⟩
    | inr h1 =>
      cases h1 with
      | inl hi =>
        let ⟨w₂, s₂, hty⟩ := hi
        subst hty
        let ⟨b₂, hv, htr⟩ := checkVal_int_inv h_rcv
        exact Or.inr (Or.inl ⟨w₂, s₂, b₂, rfl, hv, htr⟩)
      | inr h2 =>
        cases h2 with
        | inl hc =>
          subst hc
          let ⟨rc, hv⟩ := checkVal_char_inv h_rcv
          exact Or.inr (Or.inr (Or.inl ⟨rc, rfl, hv⟩))
        | inr hp =>
          let ⟨w₂, s₂, hty⟩ := hp
          subst hty
          let ⟨b₂, bo, hv, _⟩ := checkVal_pair_inv h_rcv
          exact Or.inr (Or.inr (Or.inr ⟨w₂, s₂, b₂, bo, rfl, hv⟩))
  cases isPrimitiveReadableTy_cases h_lpr with
  | inl hb =>
    subst hb
    let ⟨lb, hlv⟩ := checkVal_bool_inv h_lcv
    subst hlv
    cases h_rshape with
    | inl hrb =>
      let ⟨rb, hty, hv⟩ := hrb
      subst hty; subst hv
      have h_unfold := scalarOps_bool_bin_unfold rp c op lb rb st
      change (match evalRefBinOp op (.bool lb) (.bool rb) with
        | .error k => ∃ err st', res = .error err st' ∧ stepErrorFaultKind err = some k
        | .ok v =>
          ∃ resTy, checkVal v resTy = true ∧
            isSupportedScalarOrUnitTy resTy = true ∧
            res = .ok ⟨valToMiriImmediate resTy v,
              refLocalLayoutForTy rp.types resTy⟩ st)
      dsimp only [res, lhs, rhs, valToMiriImmediate]
      rw [h_unfold]
      cases op <;> cases lb <;> cases rb <;>
        first | exact ⟨.bool, rfl, rfl, rfl⟩ | exact ⟨_, _, rfl, rfl⟩
    | inr hr =>
      have h_ne : rTy ≠ .bool := by
        cases hr with
        | inl hi => let ⟨_, _, _, hty, _⟩ := hi; subst hty; intro h; cases h
        | inr h2 =>
          cases h2 with
          | inl hc => let ⟨_, hty, _⟩ := hc; subst hty; intro h; cases h
          | inr hp =>
            let ⟨_, _, _, _, hty, _⟩ := hp; subst hty; intro h; cases h
      have h_err : res =
          .error (.invalidProgram "asymmetric scalar operand types") st :=
        scalarOps_binary_asym rp c op .bool rTy _ _ st .boolean
          (scalarOps_classify_bool rp c st) (Or.inl rfl)
          (tyIdFor_beq_false_of_ne (resolveTy_tyIdFor_bool rp.types)
            (fun h => h_ne h.symm))
      have h_ev : evalRefBinOp op (.bool lb) rVal = .error .unsupported := by
        cases hr with
        | inl hi => let ⟨_, _, _, _, hv, _⟩ := hi; subst hv; rfl
        | inr h2 =>
          cases h2 with
          | inl hc => let ⟨_, _, hv⟩ := hc; subst hv; rfl
          | inr hp => let ⟨_, _, _, _, _, hv⟩ := hp; subst hv; rfl
      rw [h_ev]
      exact ⟨_, _, h_err, rfl⟩
  | inr h1 =>
    cases h1 with
    | inl hi =>
      let ⟨w₁, s₁, hty⟩ := hi
      subst hty
      let ⟨b₁, hlv, _⟩ := checkVal_int_inv h_lcv
      subst hlv
      cases h_rshape with
      | inl hrb =>
        let ⟨rb, hty, hv⟩ := hrb
        subst hty; subst hv
        have h_res_err :
            res = .error (.invalidProgram "integer binary RHS is not integral")
              st := by
          dsimp only [res, Miri.Interpreter.ScalarOps.binary, bind, Bind.bind,
            EStateM.bind, pure, Pure.pure, EStateM.pure, lhs, rhs]
          change (EStateM.bind (sc.classify c (tyIdFor rp.types (.int w₁ s₁)))
            _ st) = _
          rw [eStateM_bind_ok (scalarOps_classify_int rp c w₁ s₁ st)]
          change (EStateM.bind (sc.classify c (tyIdFor rp.types .bool)) _ st) = _
          rw [eStateM_bind_ok (scalarOps_classify_bool rp c st)]
          rfl
        exact ⟨_, _, h_res_err, rfl⟩
      | inr hr =>
        cases hr with
        | inl hri =>
          let ⟨w₂, s₂, b₂, hty, hv, _⟩ := hri
          subst hty; subst hv
          have h_same_ty :
              (tyIdFor rp.types (.int w₁ s₁) == tyIdFor rp.types (.int w₂ s₂)) =
                (IntWidth.beq w₁ w₂ && (s₁ == s₂)) := by
            cases h_b : (IntWidth.beq w₁ w₂ && (s₁ == s₂)) with
            | true =>
              have h_eq := eq_of_intWidth_beq_and_signed h_b
              rw [h_eq.1, h_eq.2]
              exact beq_self_eq_true _
            | false =>
              cases h_tid : (tyIdFor rp.types (.int w₁ s₁) ==
                  tyIdFor rp.types (.int w₂ s₂)) with
              | false => rfl
              | true =>
                have h_eq := (tyIdFor_eq_iff_of_resolve
                  (resolveTy_tyIdFor_int rp.types w₁ s₁)
                  (resolveTy_tyIdFor_int rp.types w₂ s₂)).mp (eq_of_beq h_tid)
                injection h_eq with hw hs; subst hw; subst hs
                rw [IntWidth.beq_refl, beq_self_eq_true] at h_b
                cases h_b
          have h_res_unfold := scalarOps_int_bin_unfold rp c op w₁ w₂ s₁ s₂ b₁ b₂
            st
          dsimp only [res, lhs, rhs, valToMiriImmediate]
          rw [h_res_unfold, h_same_ty]
          cases h_sh : (toMiriBinOp op == .Shl || toMiriBinOp op == .ShlUnchecked ||
              toMiriBinOp op == .Shr || toMiriBinOp op == .ShrUnchecked) with
          | true =>
            dsimp only [Bool.not, ite_false_eq]
            rw [evalRefMiriBinOp_eq_match]
            exact refIntBinRes_handle rp op w₁ w₂ s₁ s₂ b₁ b₂ st _ rfl
          | false =>
            dsimp only [Bool.not, ite_true_eq]
            cases h_eq_ty : (IntWidth.beq w₁ w₂ && (s₁ == s₂)) with
            | true =>
              dsimp only [ite_true_eq]
              rw [evalRefMiriBinOp_eq_match]
              exact refIntBinRes_handle rp op w₁ w₂ s₁ s₂ b₁ b₂ st _ rfl
            | false =>
              dsimp only [ite_false_eq]
              have h_bne := miriIntValue_type_bne_of_false w₁ w₂ s₁ s₂ b₁ b₂
                h_eq_ty
              have h_err_ev :
                  evalRefBinOp op (.scalar ⟨w₁, s₁, b₁⟩) (.scalar ⟨w₂, s₂, b₂⟩) =
                    .error .unsupported := by
                rw [evalRefMiriBinOp_eq_match]
                dsimp only [Miri.Interpreter.IntegerOps.binary, bind, Bind.bind,
                  Except.bind]
                rw [integerOps_decode_eq, integerOps_decode_eq]
                dsimp only
                rw [h_sh]
                dsimp only [ite_false_eq]
                rw [h_bne]
                rfl
              rw [h_err_ev]
              exact ⟨_, _, rfl, rfl⟩
        | inr hr2 =>
          have h_rcp : rTy = .char ∨ ∃ w s, rTy = .tuple [.int w s, .bool] := by
            cases hr2 with
            | inl hc => let ⟨_, hty, _⟩ := hc; exact Or.inl hty
            | inr hp =>
              let ⟨w₂, s₂, _, _, hty, _⟩ := hp; exact Or.inr ⟨w₂, s₂, hty⟩
          have h_ev : evalRefBinOp op (.scalar ⟨w₁, s₁, b₁⟩) rVal =
              .error .unsupported := by
            cases hr2 with
            | inl hc => let ⟨_, _, hv⟩ := hc; subst hv; rfl
            | inr hp => let ⟨_, _, _, _, _, hv⟩ := hp; subst hv; rfl
          rw [h_ev]
          cases scalarOps_classify_char_or_pair rp c rTy st h_rcp with
          | inl he =>
            let ⟨e, h_e, h_fk⟩ := he
            have h_err : res = .error e st := by
              dsimp only [res, Miri.Interpreter.ScalarOps.binary, bind,
                Bind.bind, lhs, rhs]
              change (EStateM.bind
                (sc.classify c (tyIdFor rp.types (.int w₁ s₁))) _ st) = _
              rw [eStateM_bind_ok (scalarOps_classify_int rp c w₁ s₁ st)]
              change (EStateM.bind (sc.classify c (tyIdFor rp.types rTy)) _ st) =
                _
              rw [eStateM_bind_err h_e]
            exact ⟨_, _, h_err, h_fk⟩
          | inr hch =>
            have h_err : res =
                .error (.invalidProgram "integer binary RHS is not integral")
                  st := by
              dsimp only [res, Miri.Interpreter.ScalarOps.binary, bind,
                Bind.bind, lhs, rhs]
              change (EStateM.bind
                (sc.classify c (tyIdFor rp.types (.int w₁ s₁))) _ st) = _
              rw [eStateM_bind_ok (scalarOps_classify_int rp c w₁ s₁ st)]
              change (EStateM.bind (sc.classify c (tyIdFor rp.types rTy)) _ st) =
                _
              rw [eStateM_bind_ok hch]
              rfl
            exact ⟨_, _, h_err, rfl⟩
    | inr h2 =>
      cases h2 with
      | inl hc =>
        subst hc
        let ⟨l, hlv⟩ := checkVal_char_inv h_lcv
        subst hlv
        have h_asym : ∀ (rTy' : MirTy), rTy' ≠ .char →
            Miri.Interpreter.ScalarOps.binary sc c (toMiriBinOp op)
                ⟨.scalar (.fromChar l), refLocalLayoutForTy rp.types .char⟩
                ⟨valToMiriImmediate rTy' rVal, refLocalLayoutForTy rp.types rTy'⟩
                st =
              .error (.invalidProgram "asymmetric scalar operand types") st := by
          intro rTy' h_ne
          exact scalarOps_binary_asym rp c op .char rTy' _ _ st .character
            (scalarOps_classify_char rp c st h_lres) (Or.inr rfl)
            (tyIdFor_beq_false_of_ne h_lres (fun h => h_ne h.symm))
        cases h_rshape with
        | inl hrb =>
          let ⟨rb, hty, hv⟩ := hrb
          subst hty; subst hv
          exact ⟨_, _, h_asym .bool (fun h => by cases h), rfl⟩
        | inr hr =>
          cases hr with
          | inl hri =>
            let ⟨w₂, s₂, b₂, hty, hv, _⟩ := hri
            subst hty; subst hv
            exact ⟨_, _, h_asym (.int w₂ s₂) (fun h => by cases h), rfl⟩
          | inr hr2 =>
            cases hr2 with
            | inr hrp =>
              let ⟨w₂, s₂, b₂, bo, hty, hv⟩ := hrp
              subst hty; subst hv
              exact ⟨_, _, h_asym (.tuple [.int w₂ s₂, .bool])
                (fun h => by cases h), rfl⟩
            | inl hrc =>
              let ⟨r, hty, hv⟩ := hrc
              subst hty; subst hv
              have h_unfold := scalarOps_char_bin_unfold rp c op l r st h_lres
              dsimp only [res, lhs, rhs, valToMiriImmediate]
              rw [h_unfold]
              cases op <;>
                first
                | exact ⟨.bool, rfl, rfl, rfl⟩
                | exact ⟨.ordering, rfl, rfl, rfl⟩
                | exact ⟨_, _, rfl, rfl⟩
      | inr hp =>
        let ⟨w₁, s₁, hty⟩ := hp
        subst hty
        let ⟨b₁, bo, hlv, _⟩ := checkVal_pair_inv h_lcv
        subst hlv
        have h_cl :
            sc.classify c (tyIdFor rp.types (.tuple [.int w₁ s₁, .bool])) st =
              .error (.invalidProgram "non-scalar operand type") st := by
          dsimp only [sc, Miri.Interpreter.ExecutionMachine.scalarHooks,
            Miri.Interpreter.ExecutionScalar.hooks, refExecCfg,
            Miri.Interpreter.ExecutionMachine.withValidation, refExecutionConfig,
            refScalarLeaves]
          rw [h_lres]
        have h_err : res = .error (.invalidProgram "non-scalar operand type") st := by
          dsimp only [res, Miri.Interpreter.ScalarOps.binary, bind, Bind.bind,
            lhs, rhs]
          change (EStateM.bind (sc.classify c
            (tyIdFor rp.types (.tuple [.int w₁ s₁, .bool]))) _ st) = _
          rw [eStateM_bind_err h_cl]
        have h_ev : evalRefBinOp op (.tuple [.scalar ⟨w₁, s₁, b₁⟩, .bool bo]) rVal =
            .error .unsupported := by
          cases rVal <;> rfl
        rw [h_ev]
        exact ⟨_, _, h_err, rfl⟩

private theorem scalarOps_int_un_unfold (rp : RefProg) (c : Choice)
    (op : UnOp) (w : IntWidth) (s : Bool) (bits : BitVec 128)
    (st : Miri.Interpreter.MachineHooks.State Unit RefUser) :
    let sc := Miri.Interpreter.ExecutionMachine.scalarHooks (refExecCfg rp)
    let opImm : RvalueImmTy Miri.Memory.Provenance :=
      ⟨.scalar (.fromScalarInt (miriScalar w bits)),
        refLocalLayoutForTy rp.types (.int w s)⟩
    Miri.Interpreter.ScalarOps.unary sc c (toMiriUnOp op) opImm st =
      match Miri.Interpreter.IntegerOps.unary (toMiriUnOp op)
          (miriIntValue ⟨w, s, bits⟩) with
      | .error err => .error (Miri.Interpreter.ScalarOps.integerError err) st
      | .ok scv =>
        .ok ⟨.scalar (.fromScalarInt scv),
          refLocalLayoutForTy rp.types (.int w s)⟩ st := by
  intro sc opImm
  dsimp only [Miri.Interpreter.ScalarOps.unary, bind, Bind.bind, opImm]
  change (EStateM.bind (sc.classify c (tyIdFor rp.types (.int w s))) _ st) = _
  rw [eStateM_bind_ok (scalarOps_classify_int rp c w s st)]
  dsimp only
  cases w <;> (
    change (EStateM.bind (EStateM.pure (miriIntValue ⟨_, s, bits⟩)) _ st) = _
    rw [eStateM_bind_pure]
    cases Miri.Interpreter.IntegerOps.unary (toMiriUnOp op)
        (miriIntValue ⟨_, s, bits⟩) <;> rfl)

theorem scalarOps_unary_ref_eq (rp : RefProg) (c : Choice) (op : UnOp)
    (ty : MirTy) (v : Val)
    (st : Miri.Interpreter.MachineHooks.State Unit RefUser)
    (h_cv : checkVal v ty = true) (h_pr : isPrimitiveReadableTy ty = true) :
    let sc := Miri.Interpreter.ExecutionMachine.scalarHooks (refExecCfg rp)
    let opImm : RvalueImmTy Miri.Memory.Provenance :=
      ⟨valToMiriImmediate ty v, refLocalLayoutForTy rp.types ty⟩
    let res := Miri.Interpreter.ScalarOps.unary sc c (toMiriUnOp op) opImm st
    match evalUnOp op v with
    | .error k =>
      ∃ err st', res = .error err st' ∧ stepErrorFaultKind err = some k
    | .ok u =>
      ∃ resTy : MirTy,
        checkVal u resTy = true ∧
        isSupportedScalarOrUnitTy resTy = true ∧
        res = .ok ⟨valToMiriImmediate resTy u, refLocalLayoutForTy rp.types resTy⟩
          st := by
  intro sc opImm res
  rw [← evalRefUnOp_eq op v]
  have h_other : (ty = .char ∨ ∃ w s, ty = .tuple [.int w s, .bool]) →
      evalRefUnOp op v = .error .unsupported →
      match evalRefUnOp op v with
      | .error k =>
        ∃ err st', res = .error err st' ∧ stepErrorFaultKind err = some k
      | .ok u =>
        ∃ resTy : MirTy,
          checkVal u resTy = true ∧
          isSupportedScalarOrUnitTy resTy = true ∧
          res = .ok ⟨valToMiriImmediate resTy u,
            refLocalLayoutForTy rp.types resTy⟩ st := by
    intro h_t h_ev
    rw [h_ev]
    dsimp only
    cases scalarOps_classify_char_or_pair rp c ty st h_t with
    | inl he =>
      let ⟨e, h_e, h_fk⟩ := he
      have h_err : res = .error e st := by
        dsimp only [res, Miri.Interpreter.ScalarOps.unary, bind, Bind.bind,
          opImm]
        change (EStateM.bind (sc.classify c (tyIdFor rp.types ty)) _ st) = _
        rw [eStateM_bind_err h_e]
      exact ⟨_, _, h_err, h_fk⟩
    | inr hch =>
      have h_err : res =
          .error (.invalidProgram "invalid character unary operation") st := by
        dsimp only [res, Miri.Interpreter.ScalarOps.unary, bind, Bind.bind,
          opImm]
        change (EStateM.bind (sc.classify c (tyIdFor rp.types ty)) _ st) = _
        rw [eStateM_bind_ok hch]
        rfl
      exact ⟨_, _, h_err, rfl⟩
  cases isPrimitiveReadableTy_cases h_pr with
  | inl hb =>
    subst hb
    let ⟨b, hv⟩ := checkVal_bool_inv h_cv; subst hv
    have h_unfold :
        res =
          if toMiriUnOp op != .Not then
            .error (.invalidProgram "invalid boolean unary operation") st
          else
            .ok ⟨.scalar (.fromBool (!b)), refLocalLayoutForTy rp.types .bool⟩
              st := by
      dsimp only [res, Miri.Interpreter.ScalarOps.unary, bind, Bind.bind,
        EStateM.bind, pure, Pure.pure, EStateM.pure, opImm]
      change (EStateM.bind (sc.classify c (tyIdFor rp.types .bool)) _ st) = _
      rw [eStateM_bind_ok (scalarOps_classify_bool rp c st)]
      cases b <;> cases op <;> rfl
    rw [h_unfold]
    cases op <;> cases b <;>
      first | exact ⟨.bool, rfl, rfl, rfl⟩ | exact ⟨_, _, rfl, rfl⟩
  | inr h1 =>
    cases h1 with
    | inl hi =>
      let ⟨w, s, hty⟩ := hi
      subst hty
      let ⟨bits, hv, _⟩ := checkVal_int_inv h_cv; subst hv
      have h_unfold := scalarOps_int_un_unfold rp c op w s bits st
      dsimp only [res, opImm, valToMiriImmediate]
      rw [h_unfold]
      have h_ev_int :
          evalRefUnOp op (.scalar ⟨w, s, bits⟩) =
            match Miri.Interpreter.IntegerOps.unary (toMiriUnOp op)
                (miriIntValue ⟨w, s, bits⟩) with
            | .ok scv => .ok (.scalar ⟨w, s, scv.data⟩)
            | .error (.undefinedBehavior _) => .error .undefined
            | .error _ => .error .unsupported := by
        cases op <;> rfl
      rw [h_ev_int]
      cases h_u : Miri.Interpreter.IntegerOps.unary (toMiriUnOp op)
          (miriIntValue ⟨w, s, bits⟩) with
      | error err =>
        cases err with
        | undefinedBehavior _ => exact ⟨_, _, rfl, rfl⟩
        | asymmetricTypes _ _ | invalidBinaryOperator _
        | invalidUnaryOperator _ _ =>
          exact ⟨_, _, rfl, rfl⟩
        | scalar se =>
          have h_no := integerOps_unary_no_invalidBool_invalidChar op w s bits
            se h_u
          cases se with
          | invalidBool _ | invalidChar _ => exact False.elim h_no
          | _ => exact ⟨_, _, rfl, rfl⟩
      | ok scv =>
        let ⟨h_sv, h_tr⟩ := integerOps_unary_wf op w s bits scv h_u
        refine ⟨.int w s, checkVal_scalar_of_trunc w s scv.data h_tr, rfl, ?_⟩
        dsimp only [valToMiriImmediate]
        rw [← h_sv]
    | inr h2 =>
      cases h2 with
      | inl hc =>
        subst hc
        let ⟨ch, hv⟩ := checkVal_char_inv h_cv; subst hv
        exact h_other (Or.inl rfl) (by cases op <;> rfl)
      | inr hp =>
        let ⟨w, s, hty⟩ := hp
        subst hty
        let ⟨bits, bo, hv, _⟩ := checkVal_pair_inv h_cv; subst hv
        exact h_other (Or.inr ⟨w, s, rfl⟩) (by cases op <;> rfl)

end Anneal.MirCorrespondence
