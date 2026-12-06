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
import Anneal.MirCorrespondence.RvalueStep.ScalarOps
import Anneal.MirCorrespondence.RvalueStep.Place

namespace Anneal.MirCorrespondence

open Trusted Trusted.MirAst Trusted.MirSemantics Trusted.Correspondence
open Miri.ABI Miri.Memory Miri.Interpreter
open RvalueStepInternal

/-!
# `Rvalue.cast .intToInt` Correspondence
(`Anneal.MirCorrespondence.RvalueStep.Cast`)

Cast hook rewrites and the `Rvalue.cast .intToInt` local-write
simulation lemma.
-/

/-! ### `Rvalue.cast .intToInt` -/

private theorem castHooks_takePendingMoveDeinit (rp : RefProg)
    (ctx : SimFrameCtx) (rbody : RefBody) (blockIdx : BasicBlockId) (stmtIdx : Nat)
    (bodyLocals : List MirTy) (slots : List LocalSlot) (cache : List Bool)
    (mem : Miri.Memory.MemoryState Miri.Memory.Provenance
      Miri.TreeBorrows.BorrowTree Unit)
    (ctrl : Miri.Interpreter.TerminatorMachine.Control Unit)
    (cm : CallerMemory) :
    (Miri.Interpreter.ExecutionMachine.castHooks (refExecCfg rp)
        refLimits).takePendingMoveDeinit
      (mkGenSimState rp ctx rbody blockIdx stmtIdx bodyLocals slots cache mem
        ctrl cm) =
      .ok false (mkGenSimState rp ctx rbody blockIdx stmtIdx bodyLocals slots
        cache mem ctrl cm) := rfl

private theorem castHooks_destLayout (rp : RefProg)
    (r : Miri.Interpreter.RuntimePlaceRef Miri.Memory.Provenance)
    (l : Miri.Interpreter.LocalLayout) :
    (Miri.Interpreter.ExecutionMachine.castHooks (refExecCfg rp)
        refLimits).destLayout ⟨r, l⟩ = l := rfl

private theorem refLocalLayoutForTy_ty (types : List MirTy) (ty : MirTy) :
    (refLocalLayoutForTy types ty).ty = tyIdFor types ty := rfl

private theorem castHooks_enforceValidity (rp : RefProg) (c : Choice)
    (l : Miri.Interpreter.LocalLayout)
    (st : Miri.Interpreter.MachineHooks.State Unit RefUser) :
    (Miri.Interpreter.ExecutionMachine.castHooks (refExecCfg rp)
        refLimits).enforceValidity c l st = .ok true st := rfl

private theorem castHooks_typeInfo (rp : RefProg) (c : Choice) (tid : TyId)
    (st : Miri.Interpreter.MachineHooks.State Unit RefUser) :
    (Miri.Interpreter.ExecutionMachine.castHooks (refExecCfg rp)
        refLimits).typeInfo c tid st =
      match resolveTy rp.types tid with
      | some (.int w s) => .ok (.integer (toMiriIntKind w s)) st
      | some .bool => .ok .boolean st
      | some .char => .ok .character st
      | _ => .error (.unsupported "cast type unsupported") st := rfl

private theorem castHooks_bind_typeInfo (rp : RefProg) (c : Choice)
    (tid : TyId) {α : Type}
    (f : Miri.Interpreter.CastTypeInfo →
      EStateM Miri.Interpreter.StepError
        (Miri.Interpreter.MachineHooks.State Unit RefUser) α)
    (st : Miri.Interpreter.MachineHooks.State Unit RefUser) :
    EStateM.bind ((Miri.Interpreter.ExecutionMachine.castHooks (refExecCfg rp)
        refLimits).typeInfo c tid) f st =
      match resolveTy rp.types tid with
      | some (.int w s) => f (.integer (toMiriIntKind w s)) st
      | some .bool => f .boolean st
      | some .char => f .character st
      | _ => .error (.unsupported "cast type unsupported") st := by
  dsimp only [EStateM.bind]
  rw [castHooks_typeInfo]
  cases resolveTy rp.types tid with
  | none => rfl
  | some t => cases t <;> rfl

private theorem castHooks_readImmediate (rp : RefProg) (c : Choice)
    (op : Miri.Interpreter.OpTy Miri.Memory.Provenance)
    (st : Miri.Interpreter.MachineHooks.State Unit RefUser) :
    (Miri.Interpreter.ExecutionMachine.castHooks (refExecCfg rp)
        refLimits).readImmediate c op st =
      Miri.Interpreter.PlaceMachine.readImmediate refAccessConfig op st := rfl

private theorem castHooks_writeImmediate (rp : RefProg) (c : Choice)
    (imm : Miri.Interpreter.Immediate Miri.Memory.Provenance)
    (dest : Miri.Interpreter.RuntimePlace Miri.Memory.Provenance)
    (st : Miri.Interpreter.MachineHooks.State Unit RefUser) :
    (Miri.Interpreter.ExecutionMachine.castHooks (refExecCfg rp)
        refLimits).writeImmediate c imm dest st =
      Miri.Interpreter.writePlaceImmediate
        (Miri.Interpreter.ExecutionMachine.projectionHooks
            (refExecCfg rp)).place
        c imm dest st := rfl

private theorem refLocalLayoutForTy_int_size (types : List MirTy)
    (w : IntWidth) (s : Bool) :
    (refLocalLayoutForTy types (.int w s)).layout.size = toMiriSize w := by
  cases w <;> cases s <;> rfl

private theorem toMiriIntKind_signed (w : IntWidth) (s : Bool) :
    (toMiriIntKind w s).signed = s := by
  cases w <;> cases s <;> rfl

private theorem cast_scalar_toUInt_miriScalar (w : IntWidth)
    (bits : BitVec 128) :
    (Miri.Memory.Scalar.fromScalarInt (Prov := Miri.Memory.Provenance)
      (miriScalar w bits)).toUInt (toMiriSize w) = .ok
          (truncateBits w bits) := by
  have h : (Miri.Memory.Scalar.fromScalarInt (Prov := Miri.Memory.Provenance)
      (miriScalar w bits)).toUInt (toMiriSize w) =
      ((miriScalar w bits).toBits (toMiriSize w)).mapError
        Miri.Memory.ScalarError.scalarInt := by
    cases w <;> rfl
  rw [h, scalarInt_toBits_miriScalar]
  rfl

private theorem cast_intLikeValue_uint (rp : RefProg) (c : Choice)
    (w : IntWidth) (bits : BitVec 128)
    (st : Miri.Interpreter.MachineHooks.State Unit RefUser)
    (h_res : resolveTy rp.types (tyIdFor rp.types (.int w false)) =
      some (.int w false)) :
    Miri.Interpreter.Cast.intLikeValue
        (Miri.Interpreter.ExecutionMachine.castHooks (refExecCfg rp)
            refLimits) c
        (.fromScalarInt (miriScalar w bits))
        (refLocalLayoutForTy rp.types (.int w false)) st =
      .ok (truncateBits w bits, false) st := by
  have h_sg : (refLocalLayoutForTy rp.types (.int w
      false)).layout.backendRepr.isSigned =
      .ok false := by
    cases w <;> rfl
  dsimp only [Miri.Interpreter.Cast.intLikeValue, bind, Bind.bind,
      pure, Pure.pure]
  rw [h_sg]
  dsimp only
  rw [eStateM_bind_pure, castHooks_bind_typeInfo, refLocalLayoutForTy_ty, h_res]
  dsimp only
  rw [toMiriIntKind_signed, ite_false_eq, refLocalLayoutForTy_int_size,
    cast_scalar_toUInt_miriScalar]
  rfl

private theorem cast_bv_ofNat_toNat (x : BitVec 128) :
    BitVec.ofNat 128 x.toNat = x := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ofNat]
  exact Nat.mod_eq_of_lt x.isLt

private theorem cast_bv_toNat_ofNat {n : Nat} (h : n < HPow.hPow 2 128) :
    (BitVec.ofNat 128 n).toNat = n := by
  rw [BitVec.toNat_ofNat]
  exact Nat.mod_eq_of_lt h

private theorem cast_scalar_toInt_miriScalar (w : IntWidth)
    (bits : BitVec 128) :
    (Miri.Memory.Scalar.fromScalarInt (Prov := Miri.Memory.Provenance)
      (miriScalar w bits)).toInt (toMiriSize w) =
      .ok (signExtendBits w (truncateBits w bits)) := by
  have h : (Miri.Memory.Scalar.fromScalarInt (Prov := Miri.Memory.Provenance)
      (miriScalar w bits)).toInt (toMiriSize w) =
      bind ((Miri.Memory.Scalar.fromScalarInt (Prov := Miri.Memory.Provenance)
        (miriScalar w bits)).toUInt (toMiriSize w))
        (fun b => ((toMiriSize w).signExtend b).mapError
          (Function.comp Miri.Memory.ScalarError.scalarInt
            Miri.Memory.ScalarIntError.sizeError)) := rfl
  rw [h, cast_scalar_toUInt_miriScalar]
  dsimp only [bind, Except.bind]
  rw [size_signExtend_eq]
  rfl

private theorem cast_intLikeValue_sint (rp : RefProg) (c : Choice)
    (w : IntWidth) (bits : BitVec 128)
    (st : Miri.Interpreter.MachineHooks.State Unit RefUser)
    (h_res : resolveTy rp.types (tyIdFor rp.types (.int w true)) =
      some (.int w true)) :
    Miri.Interpreter.Cast.intLikeValue
        (Miri.Interpreter.ExecutionMachine.castHooks (refExecCfg rp)
            refLimits) c
        (.fromScalarInt (miriScalar w bits))
        (refLocalLayoutForTy rp.types (.int w true)) st =
      .ok (BitVec.ofInt 128 (signExtendBits w (truncateBits w bits)),
          true) st := by
  have h_sg : (refLocalLayoutForTy rp.types (.int w
      true)).layout.backendRepr.isSigned =
      .ok true := by
    cases w <;> rfl
  dsimp only [Miri.Interpreter.Cast.intLikeValue, bind, Bind.bind,
      pure, Pure.pure]
  rw [h_sg]
  dsimp only
  rw [eStateM_bind_pure, castHooks_bind_typeInfo, refLocalLayoutForTy_ty, h_res]
  dsimp only
  rw [toMiriIntKind_signed, ite_true_eq, refLocalLayoutForTy_int_size,
    cast_scalar_toInt_miriScalar]
  rfl

private theorem cast_intLikeValue_bool (rp : RefProg) (c : Choice) (b : Bool)
    (st : Miri.Interpreter.MachineHooks.State Unit RefUser)
    (h_res : resolveTy rp.types (tyIdFor rp.types .bool) = some .bool) :
    Miri.Interpreter.Cast.intLikeValue
        (Miri.Interpreter.ExecutionMachine.castHooks (refExecCfg rp) refLimits)
        c (.fromBool b)
        (refLocalLayoutForTy rp.types .bool) st =
      .ok (BitVec.ofNat 128 (if b then 1 else 0), false) st := by
  have h_sg : (refLocalLayoutForTy rp.types .bool).layout.backendRepr.isSigned =
      .ok false := rfl
  dsimp only [Miri.Interpreter.Cast.intLikeValue, bind, Bind.bind,
      pure, Pure.pure]
  rw [h_sg]
  dsimp only
  rw [eStateM_bind_pure, castHooks_bind_typeInfo, refLocalLayoutForTy_ty, h_res]
  dsimp only
  rw [scalar_toBool_fromBool]
  cases b <;> rfl

private theorem cast_intLikeValue_char (rp : RefProg) (c : Choice) (ch : Char)
    (st : Miri.Interpreter.MachineHooks.State Unit RefUser)
    (h_res : resolveTy rp.types (tyIdFor rp.types .char) = some .char) :
    Miri.Interpreter.Cast.intLikeValue
        (Miri.Interpreter.ExecutionMachine.castHooks (refExecCfg rp) refLimits)
        c (.fromChar ch)
        (refLocalLayoutForTy rp.types .char) st =
      .ok (BitVec.ofNat 128 ch.toNat, false) st := by
  have h_sg : (refLocalLayoutForTy rp.types .char).layout.backendRepr.isSigned =
      .ok false := rfl
  dsimp only [Miri.Interpreter.Cast.intLikeValue, bind, Bind.bind,
      pure, Pure.pure]
  rw [h_sg]
  dsimp only
  rw [eStateM_bind_pure, castHooks_bind_typeInfo, refLocalLayoutForTy_ty, h_res]
  dsimp only
  rw [scalar_toChar_fromChar]
  rfl

private theorem cast_castFromIntLike_int (rp : RefProg) (c : Choice)
    (sc : Miri.Memory.Scalar Miri.Memory.Provenance)
    (src : Miri.Interpreter.LocalLayout) (n : Nat) (sg : Bool)
    (w : IntWidth) (s : Bool)
    (st : Miri.Interpreter.MachineHooks.State Unit RefUser)
    (h_res : resolveTy rp.types (tyIdFor rp.types (.int w s)) = some (.int w s))
    (h_ilv : Miri.Interpreter.Cast.intLikeValue
        (Miri.Interpreter.ExecutionMachine.castHooks (refExecCfg rp) refLimits)
        c sc src st =
      .ok (BitVec.ofNat 128 n, sg) st) :
    Miri.Interpreter.Cast.castFromIntLike
        (Miri.Interpreter.ExecutionMachine.castHooks (refExecCfg rp)
        refLimits) c sc src
        (refLocalLayoutForTy rp.types (.int w s)) st =
      .ok ⟨.scalar (.fromScalarInt (miriScalar w (BitVec.ofNat 128 n))),
        refLocalLayoutForTy rp.types (.int w s)⟩ st := by
  dsimp only [Miri.Interpreter.Cast.castFromIntLike, bind, Bind.bind, pure,
    Pure.pure]
  rw [eStateM_bind_ok h_ilv, castHooks_bind_typeInfo, refLocalLayoutForTy_ty,
    h_res]
  dsimp only
  rw [refLocalLayoutForTy_int_size, integerCast_u128_to_int]
  rfl

private theorem cast_castFromIntLike_char (rp : RefProg) (c : Choice)
    (sc : Miri.Memory.Scalar Miri.Memory.Provenance)
    (src : Miri.Interpreter.LocalLayout) (n : Nat) (sg : Bool)
    (st : Miri.Interpreter.MachineHooks.State Unit RefUser)
    (h_res : resolveTy rp.types (tyIdFor rp.types .char) = some .char)
    (h_n : n < HPow.hPow 2 128)
    (h_ilv : Miri.Interpreter.Cast.intLikeValue
        (Miri.Interpreter.ExecutionMachine.castHooks (refExecCfg rp) refLimits)
        c sc src st =
      .ok (BitVec.ofNat 128 n, sg) st) :
    Miri.Interpreter.Cast.castFromIntLike
        (Miri.Interpreter.ExecutionMachine.castHooks (refExecCfg rp)
        refLimits) c sc src
        (refLocalLayoutForTy rp.types .char) st =
      if Nat.ble n 255 then
        .ok ⟨.scalar (.fromScalarInt (Miri.Memory.ScalarInt.ofChar
            (Char.ofNat n))),
          refLocalLayoutForTy rp.types .char⟩ st
      else
        .error (.invalidProgram "integer-to-char requires a u8 value") st := by
  dsimp only [Miri.Interpreter.Cast.castFromIntLike, bind, Bind.bind, pure,
    Pure.pure]
  rw [eStateM_bind_ok h_ilv, castHooks_bind_typeInfo, refLocalLayoutForTy_ty,
    h_res]
  dsimp only
  rw [integerCast_u128_to_char, cast_bv_toNat_ofNat h_n]
  cases Nat.ble n 255 <;> rfl

/-- `Cast.cast .IntToInt` after a successful source read: the result is
fixed by the destination type. -/
private theorem cast_intToInt_core (rp : RefProg) (c : Choice)
    (st : Miri.Interpreter.MachineHooks.State Unit RefUser)
    (dref : Miri.Interpreter.RuntimePlaceRef Miri.Memory.Provenance)
    (srcTy dstTy : MirTy) (imm : Miri.Interpreter.Immediate
        Miri.Memory.Provenance)
    (sc : Miri.Memory.Scalar Miri.Memory.Provenance) (n : Nat) (sg : Bool)
    (h_take : (Miri.Interpreter.ExecutionMachine.castHooks (refExecCfg rp)
        refLimits).takePendingMoveDeinit st = .ok false st)
    (h_src_res : resolveTy rp.types (tyIdFor rp.types srcTy) = some srcTy)
    (h_dst_res : resolveTy rp.types (tyIdFor rp.types dstTy) = some dstTy)
    (h_il : isIntLikeTy srcTy = true) (h_n : n < HPow.hPow 2 128)
    (h_read : Miri.Interpreter.PlaceMachine.readImmediate refAccessConfig
        ⟨.immediate imm, refLocalLayoutForTy rp.types srcTy⟩ st =
      .ok ⟨.scalar sc, refLocalLayoutForTy rp.types srcTy⟩ st)
    (h_ilv : Miri.Interpreter.Cast.intLikeValue
        (Miri.Interpreter.ExecutionMachine.castHooks (refExecCfg rp)
        refLimits) c sc
        (refLocalLayoutForTy rp.types srcTy) st =
      .ok (BitVec.ofNat 128 n, sg) st) :
    let res := Miri.Interpreter.Cast.cast
        (Miri.Interpreter.ExecutionMachine.castHooks (refExecCfg rp) refLimits)
        c refLimits.casts
      ⟨.immediate imm, refLocalLayoutForTy rp.types srcTy⟩
      .IntToInt (tyIdFor rp.types dstTy)
      ⟨dref, refLocalLayoutForTy rp.types dstTy⟩ st
    let place :=
      (Miri.Interpreter.ExecutionMachine.projectionHooks (refExecCfg rp)).place
    match dstTy with
    | .int w s =>
      res = Miri.Interpreter.writePlaceImmediate place c
        (valToMiriImmediate (.int w s)
          (.scalar ⟨w, s, truncateBits w (BitVec.ofNat 128 n)⟩))
        ⟨dref, refLocalLayoutForTy rp.types (.int w s)⟩ st
    | .char =>
      res =
        if Nat.ble n 255 then
          Miri.Interpreter.writePlaceImmediate place c
            (valToMiriImmediate .char (.char (Char.ofNat n)))
            ⟨dref, refLocalLayoutForTy rp.types .char⟩ st
        else .error (.invalidProgram "integer-to-char requires a u8 value") st
    | _ => ∃ err st', res = .error err st' ∧
        stepErrorFaultKind err = some .unsupported := by
  intro res place
  have h_rd := (castHooks_readImmediate rp c _ st).trans h_read
  dsimp only [res, Miri.Interpreter.Cast.cast, bind, Bind.bind, pure, Pure.pure]
  rw [eStateM_bind_ok h_take, castHooks_destLayout, refLocalLayoutForTy_ty,
    beq_self_eq_true, ite_true_eq, eStateM_bind_pure, ite_false_eq,
    eStateM_bind_ok (castHooks_enforceValidity rp c _ st), ite_true_eq,
    castHooks_bind_typeInfo]
  simp only [refLocalLayoutForTy_ty]
  rw [h_src_res]
  cases srcTy with
  | int w s =>
    dsimp only
    rw [eStateM_bind_ok h_rd]
    dsimp only
    rw [castHooks_bind_typeInfo, refLocalLayoutForTy_ty, h_src_res]
    dsimp only
    rw [castHooks_bind_typeInfo, h_dst_res]
    simp only [ite_false_eq]
    cases dstTy with
    | int w' s' =>
      dsimp only
      have h1 := cast_castFromIntLike_int rp c sc _ n sg w' s' st
          h_dst_res h_ilv
      have h2 := eStateM_bind_ok (f := fun result =>
        (Miri.Interpreter.ExecutionMachine.castHooks (refExecCfg rp)
            refLimits).writeImmediate c result.imm
          ⟨dref, refLocalLayoutForTy rp.types (.int w' s')⟩) h1
      rw [castHooks_writeImmediate] at h2
      have h3 : valToMiriImmediate (.int w' s')
          (.scalar ⟨w', s', truncateBits w' (BitVec.ofNat 128 n)⟩) =
          .scalar (.fromScalarInt (miriScalar w' (BitVec.ofNat 128 n))) := by
        dsimp only [valToMiriImmediate]
        rw [miriScalar_truncateBits]
      rw [h3]
      exact h2
    | char =>
      dsimp only
      have h1 := cast_castFromIntLike_char rp c sc _ n sg st h_dst_res h_n h_ilv
      cases h_b : Nat.ble n 255 with
      | true =>
        rw [h_b, ite_true_eq] at h1
        have h2 := eStateM_bind_ok (f := fun result =>
          (Miri.Interpreter.ExecutionMachine.castHooks (refExecCfg rp)
              refLimits).writeImmediate c result.imm
            ⟨dref, refLocalLayoutForTy rp.types .char⟩) h1
        rw [castHooks_writeImmediate] at h2
        rw [ite_true_eq]
        exact h2
      | false =>
        rw [h_b, ite_false_eq] at h1
        rw [ite_false_eq]
        have h2 := eStateM_bind_err (f := fun result =>
          (Miri.Interpreter.ExecutionMachine.castHooks (refExecCfg rp)
              refLimits).writeImmediate c result.imm
            ⟨dref, refLocalLayoutForTy rp.types .char⟩) h1
        exact h2
    | bool =>
      exact ⟨.invalidProgram
        "IntToInt/IntToFloat destination type is not integer/float/char",
        st, rfl, rfl⟩
    | _ => exact ⟨.unsupported "cast type unsupported", st, rfl, rfl⟩
  | bool =>
    dsimp only
    rw [eStateM_bind_ok h_rd]
    dsimp only
    rw [castHooks_bind_typeInfo, refLocalLayoutForTy_ty, h_src_res]
    dsimp only
    rw [castHooks_bind_typeInfo, h_dst_res]
    simp only [ite_false_eq]
    cases dstTy with
    | int w' s' =>
      dsimp only
      have h1 := cast_castFromIntLike_int rp c sc _ n sg w' s' st
          h_dst_res h_ilv
      have h2 := eStateM_bind_ok (f := fun result =>
        (Miri.Interpreter.ExecutionMachine.castHooks (refExecCfg rp)
            refLimits).writeImmediate c result.imm
          ⟨dref, refLocalLayoutForTy rp.types (.int w' s')⟩) h1
      rw [castHooks_writeImmediate] at h2
      have h3 : valToMiriImmediate (.int w' s')
          (.scalar ⟨w', s', truncateBits w' (BitVec.ofNat 128 n)⟩) =
          .scalar (.fromScalarInt (miriScalar w' (BitVec.ofNat 128 n))) := by
        dsimp only [valToMiriImmediate]
        rw [miriScalar_truncateBits]
      rw [h3]
      exact h2
    | char =>
      dsimp only
      have h1 := cast_castFromIntLike_char rp c sc _ n sg st h_dst_res h_n h_ilv
      cases h_b : Nat.ble n 255 with
      | true =>
        rw [h_b, ite_true_eq] at h1
        have h2 := eStateM_bind_ok (f := fun result =>
          (Miri.Interpreter.ExecutionMachine.castHooks (refExecCfg rp)
              refLimits).writeImmediate c result.imm
            ⟨dref, refLocalLayoutForTy rp.types .char⟩) h1
        rw [castHooks_writeImmediate] at h2
        rw [ite_true_eq]
        exact h2
      | false =>
        rw [h_b, ite_false_eq] at h1
        rw [ite_false_eq]
        have h2 := eStateM_bind_err (f := fun result =>
          (Miri.Interpreter.ExecutionMachine.castHooks (refExecCfg rp)
              refLimits).writeImmediate c result.imm
            ⟨dref, refLocalLayoutForTy rp.types .char⟩) h1
        exact h2
    | bool =>
      exact ⟨.invalidProgram
        "IntToInt/IntToFloat destination type is not integer/float/char",
        st, rfl, rfl⟩
    | _ => exact ⟨.unsupported "cast type unsupported", st, rfl, rfl⟩
  | char =>
    dsimp only
    rw [eStateM_bind_ok h_rd]
    dsimp only
    simp only [castHooks_bind_typeInfo, refLocalLayoutForTy_ty, h_src_res]
    simp only [h_dst_res]
    simp only [ite_false_eq]
    cases dstTy with
    | int w' s' =>
      dsimp only
      have h1 := cast_castFromIntLike_int rp c sc _ n sg w' s' st
          h_dst_res h_ilv
      have h2 := eStateM_bind_ok (f := fun result =>
        (Miri.Interpreter.ExecutionMachine.castHooks (refExecCfg rp)
            refLimits).writeImmediate c result.imm
          ⟨dref, refLocalLayoutForTy rp.types (.int w' s')⟩) h1
      rw [castHooks_writeImmediate] at h2
      have h3 : valToMiriImmediate (.int w' s')
          (.scalar ⟨w', s', truncateBits w' (BitVec.ofNat 128 n)⟩) =
          .scalar (.fromScalarInt (miriScalar w' (BitVec.ofNat 128 n))) := by
        dsimp only [valToMiriImmediate]
        rw [miriScalar_truncateBits]
      rw [h3]
      exact h2
    | char =>
      dsimp only
      have h1 := cast_castFromIntLike_char rp c sc _ n sg st h_dst_res h_n h_ilv
      cases h_b : Nat.ble n 255 with
      | true =>
        rw [h_b, ite_true_eq] at h1
        have h2 := eStateM_bind_ok (f := fun result =>
          (Miri.Interpreter.ExecutionMachine.castHooks (refExecCfg rp)
              refLimits).writeImmediate c result.imm
            ⟨dref, refLocalLayoutForTy rp.types .char⟩) h1
        rw [castHooks_writeImmediate] at h2
        rw [ite_true_eq]
        exact h2
      | false =>
        rw [h_b, ite_false_eq] at h1
        rw [ite_false_eq]
        have h2 := eStateM_bind_err (f := fun result =>
          (Miri.Interpreter.ExecutionMachine.castHooks (refExecCfg rp)
              refLimits).writeImmediate c result.imm
            ⟨dref, refLocalLayoutForTy rp.types .char⟩) h1
        exact h2
    | bool =>
      exact ⟨.invalidProgram
        "IntToInt/IntToFloat destination type is not integer/float/char",
        st, rfl, rfl⟩
    | _ => exact ⟨.unsupported "cast type unsupported", st, rfl, rfl⟩
  | _ => cases h_il

private theorem cast_ty?_of_checkVal {v : Val} {ty : MirTy}
    (h : checkVal v ty = true) : v.ty? = some ty := by
  dsimp only [checkVal] at h
  cases h_t : v.ty? with
  | none => rw [h_t] at h; cases h
  | some t => rw [h_t] at h; rw [MirTy.eq_of_beq h]

private theorem cast_ty?_tuple {l : List Val} {t : MirTy}
    (h : (Val.tuple l).ty? = some t) : ∃ fs, t = .tuple fs := by
  cases l with
  | nil => cases h
  | cons a rest =>
    cases rest with
    | nil => cases a <;> cases h
    | cons b rest₂ =>
      cases rest₂ with
      | cons _ _ => cases a <;> cases b <;> cases h
      | nil =>
        cases a with
        | scalar sv =>
          cases b with
          | bool bb =>
            dsimp only [Val.ty?] at h
            cases h_wf : sv.wf with
            | false => rw [h_wf] at h; cases h
            | true => rw [h_wf] at h; cases h; exact ⟨_, rfl⟩
          | _ => cases h
        | _ => cases b <;> cases h

private theorem cast_ty?_enumVal {ety : EnumTy} {k : Nat} {t : MirTy}
    (h : (Val.enumVal ety k).ty? = some t) : t = .enum ety := by
  dsimp only [Val.ty?] at h
  cases h_c : (enumAdmitted ety && Nat.blt k ety.discriminants.length) with
  | false => rw [h_c] at h; cases h
  | true => rw [h_c] at h; cases h; rfl

private theorem cast_checkVal_int_inv {v : Val} {w : IntWidth} {s : Bool}
    (h : checkVal v (.int w s) = true) : ∃ bits, v = .scalar ⟨w, s, bits⟩ := by
  have h_t := cast_ty?_of_checkVal h
  cases v with
  | scalar sv =>
    cases sv with
    | mk w' s' bits =>
      dsimp only [Val.ty?] at h_t
      cases h_wf : ScalarVal.wf ⟨w', s', bits⟩ with
      | false => rw [h_wf] at h_t; cases h_t
      | true => rw [h_wf] at h_t; cases h_t; exact ⟨bits, rfl⟩
  | tuple l => let ⟨_, h_fs⟩ := cast_ty?_tuple h_t; cases h_fs
  | enumVal ety k => cases cast_ty?_enumVal h_t
  | _ => cases h_t

private theorem cast_checkVal_bool_inv {v : Val}
    (h : checkVal v .bool = true) : ∃ b, v = .bool b := by
  have h_t := cast_ty?_of_checkVal h
  cases v with
  | bool b => exact ⟨b, rfl⟩
  | scalar sv =>
    dsimp only [Val.ty?] at h_t
    cases h_wf : sv.wf with
    | false => rw [h_wf] at h_t; cases h_t
    | true => rw [h_wf] at h_t; cases h_t
  | tuple l => let ⟨_, h_fs⟩ := cast_ty?_tuple h_t; cases h_fs
  | enumVal ety k => cases cast_ty?_enumVal h_t
  | _ => cases h_t

private theorem cast_checkVal_char_inv {v : Val}
    (h : checkVal v .char = true) : ∃ ch, v = .char ch := by
  have h_t := cast_ty?_of_checkVal h
  cases v with
  | char ch => exact ⟨ch, rfl⟩
  | scalar sv =>
    dsimp only [Val.ty?] at h_t
    cases h_wf : sv.wf with
    | false => rw [h_wf] at h_t; cases h_t
    | true => rw [h_wf] at h_t; cases h_t
  | tuple l => let ⟨_, h_fs⟩ := cast_ty?_tuple h_t; cases h_fs
  | enumVal ety k => cases cast_ty?_enumVal h_t
  | _ => cases h_t

/-- `Cast.cast .IntToInt` propagates a source-read error. -/
private theorem cast_intToInt_readErr (rp : RefProg) (c : Choice)
    (st : Miri.Interpreter.MachineHooks.State Unit RefUser)
    (dref : Miri.Interpreter.RuntimePlaceRef Miri.Memory.Provenance)
    (srcTy dstTy : MirTy) (imm : Miri.Interpreter.Immediate
        Miri.Memory.Provenance)
    (e : Miri.Interpreter.StepError)
    (h_take : (Miri.Interpreter.ExecutionMachine.castHooks (refExecCfg rp)
        refLimits).takePendingMoveDeinit st = .ok false st)
    (h_src_res : resolveTy rp.types (tyIdFor rp.types srcTy) = some srcTy)
    (h_il : isIntLikeTy srcTy = true)
    (h_read : Miri.Interpreter.PlaceMachine.readImmediate refAccessConfig
        ⟨.immediate imm, refLocalLayoutForTy rp.types srcTy⟩ st = .error e st) :
    Miri.Interpreter.Cast.cast (Miri.Interpreter.ExecutionMachine.castHooks
        (refExecCfg rp) refLimits) c refLimits.casts
        ⟨.immediate imm, refLocalLayoutForTy rp.types srcTy⟩
        .IntToInt (tyIdFor rp.types dstTy)
        ⟨dref, refLocalLayoutForTy rp.types dstTy⟩ st = .error e st := by
  have h_rd := (castHooks_readImmediate rp c _ st).trans h_read
  dsimp only [Miri.Interpreter.Cast.cast, bind, Bind.bind, pure, Pure.pure]
  rw [eStateM_bind_ok h_take, castHooks_destLayout, refLocalLayoutForTy_ty,
    beq_self_eq_true, ite_true_eq, eStateM_bind_pure, ite_false_eq,
    eStateM_bind_ok (castHooks_enforceValidity rp c _ st), ite_true_eq,
    castHooks_bind_typeInfo]
  simp only [refLocalLayoutForTy_ty]
  rw [h_src_res]
  cases srcTy with
  | int w s => dsimp only; rw [eStateM_bind_err h_rd]
  | bool => dsimp only; rw [eStateM_bind_err h_rd]
  | char => dsimp only; rw [eStateM_bind_err h_rd]
  | _ => cases h_il

/-- `Cast.cast .IntToInt` rejects a source type that is not integer-like. -/
private theorem cast_intToInt_nonIntLike (rp : RefProg) (c : Choice)
    (st : Miri.Interpreter.MachineHooks.State Unit RefUser)
    (dref : Miri.Interpreter.RuntimePlaceRef Miri.Memory.Provenance)
    (srcTy dstTy : MirTy) (imm : Miri.Interpreter.Immediate
        Miri.Memory.Provenance)
    (h_take : (Miri.Interpreter.ExecutionMachine.castHooks (refExecCfg rp)
        refLimits).takePendingMoveDeinit st = .ok false st)
    (h_src_res : resolveTy rp.types (tyIdFor rp.types srcTy) = some srcTy)
    (h_il : isIntLikeTy srcTy = false) :
    ∃ err st',
      Miri.Interpreter.Cast.cast (Miri.Interpreter.ExecutionMachine.castHooks
          (refExecCfg rp) refLimits) c refLimits.casts
          ⟨.immediate imm, refLocalLayoutForTy rp.types srcTy⟩
          .IntToInt (tyIdFor rp.types dstTy)
          ⟨dref, refLocalLayoutForTy rp.types dstTy⟩ st = .error err st' ∧
        stepErrorFaultKind err = some .unsupported := by
  dsimp only [Miri.Interpreter.Cast.cast, bind, Bind.bind, pure, Pure.pure]
  rw [eStateM_bind_ok h_take, castHooks_destLayout, refLocalLayoutForTy_ty,
    beq_self_eq_true, ite_true_eq, eStateM_bind_pure, ite_false_eq,
    eStateM_bind_ok (castHooks_enforceValidity rp c _ st), ite_true_eq,
    castHooks_bind_typeInfo]
  simp only [refLocalLayoutForTy_ty]
  rw [h_src_res]
  cases srcTy with
  | int w s => cases h_il
  | bool => cases h_il
  | char => cases h_il
  | _ => exact ⟨.unsupported "cast type unsupported", st, rfl, rfl⟩

/-- Lockstep of `Cast.cast .IntToInt` with `evalIntToIntCast` + `writePlace`
once the source value `v` has been read as the scalar `sc` whose `u128`
intermediate is `intLikeBits v = some n`. -/
private theorem cast_intToInt_some (rp : RefProg) (c : Choice)
    (ctx : SimFrameCtx) (rbody : RefBody) (blockIdx : BasicBlockId) (stmtIdx : Nat)
    (bodyLocals : List MirTy) (slots : List LocalSlot) (cache : List Bool)
    (amem : MemoryState)
    (mem : Miri.Memory.MemoryState Miri.Memory.Provenance
      Miri.TreeBorrows.BorrowTree Unit)
    (ctrl : Miri.Interpreter.TerminatorMachine.Control Unit)
    (cm : CallerMemory)
    (dstId : LocalId) (srcTy dstTy : MirTy) (dstSlot : LocalSlot)
    (imm : Miri.Interpreter.Immediate Miri.Memory.Provenance)
    (sc : Miri.Memory.Scalar Miri.Memory.Provenance) (n : Nat) (sg : Bool)
    (v : Val)
    (h_dst_ty : MirSemantics.getElem? bodyLocals dstId = some dstTy)
    (h_dst_sl : MirSemantics.getElem? slots dstId = some dstSlot)
    (h_dst_c : MirSemantics.getElem? cache dstId = some true)
    (h_src_res : resolveTy rp.types (tyIdFor rp.types srcTy) = some srcTy)
    (h_dst_res : resolveTy rp.types (tyIdFor rp.types dstTy) = some dstTy)
    (h_inv : SlotsMatchTys bodyLocals slots)
    (h_il : isIntLikeTy srcTy = true) (h_n : n < HPow.hPow 2 128)
    (h_read : Miri.Interpreter.PlaceMachine.readImmediate refAccessConfig
        ⟨.immediate imm, refLocalLayoutForTy rp.types srcTy⟩
            (mkGenSimState rp ctx rbody blockIdx stmtIdx bodyLocals slots cache
            mem ctrl cm) =
      .ok ⟨.scalar sc, refLocalLayoutForTy rp.types srcTy⟩
          (mkGenSimState rp ctx rbody blockIdx stmtIdx bodyLocals slots cache
          mem ctrl cm))
    (h_ilv : Miri.Interpreter.Cast.intLikeValue
        (Miri.Interpreter.ExecutionMachine.castHooks (refExecCfg rp)
        refLimits) c sc
        (refLocalLayoutForTy rp.types srcTy)
            (mkGenSimState rp ctx rbody blockIdx stmtIdx bodyLocals slots cache
            mem ctrl cm) =
      .ok (BitVec.ofNat 128 n, sg) (mkGenSimState rp ctx rbody blockIdx stmtIdx
          bodyLocals slots cache mem ctrl cm))
    (h_ilb : intLikeBits v = some n) :
    let st := mkGenSimState rp ctx rbody blockIdx stmtIdx bodyLocals slots cache
      mem ctrl cm
    let res := Miri.Interpreter.Cast.cast
        (Miri.Interpreter.ExecutionMachine.castHooks (refExecCfg rp) refLimits)
        c refLimits.casts
      ⟨.immediate imm, refLocalLayoutForTy rp.types srcTy⟩
      .IntToInt (tyIdFor rp.types dstTy)
      ⟨.local ctx.below.size dstId none (LocalsIdentity.ofAllocationToken 0),
        refLocalLayoutForTy rp.types dstTy⟩ st
    match
      (match evalIntToIntCast v dstTy with
       | .error k => .error k
       | .ok r => writePlace slots amem dstId dstTy r :
         Except FaultKind (List LocalSlot × MemoryState)) with
    | .error k => ∃ err st', res = .error err st' ∧ stepErrorFaultKind err = some k
    | .ok (slots', _) =>
      res = .ok () (mkGenSimState rp ctx rbody blockIdx stmtIdx bodyLocals
        slots' cache mem ctrl cm) := by
  intro st res
  have h_core := cast_intToInt_core rp c st
    (.local ctx.below.size dstId none (LocalsIdentity.ofAllocationToken 0)) srcTy
        dstTy imm sc
    n sg (castHooks_takePendingMoveDeinit rp ctx rbody blockIdx stmtIdx
      bodyLocals slots cache mem ctrl cm) h_src_res h_dst_res h_il h_n h_read
    h_ilv
  dsimp only [res, evalIntToIntCast]
  rw [h_ilb]
  cases dstTy with
  | int w s =>
    dsimp only at h_core
    dsimp only
    rw [h_core]
    have h_aw := assertAndWrite_local_eq rp c ctx rbody blockIdx stmtIdx
      bodyLocals slots cache amem mem ctrl cm dstId (.int w s) (.int w s)
      (.scalar ⟨w, s, truncateBits w (BitVec.ofNat 128 n)⟩) dstSlot h_dst_ty
      h_dst_sl h_dst_c h_dst_res h_inv
      (checkVal_scalar_of_trunc w s _ (truncateBits_idem w _))
    dsimp only at h_aw
    rw [beq_self_eq_true, ite_true_eq] at h_aw
    exact h_aw
  | char =>
    dsimp only at h_core
    dsimp only
    cases h_b : Nat.ble n 255 with
    | true =>
      rw [h_b, ite_true_eq] at h_core
      dsimp only [ite_true_eq]
      rw [h_core]
      have h_aw := assertAndWrite_local_eq rp c ctx rbody blockIdx stmtIdx
        bodyLocals slots cache amem mem ctrl cm dstId .char .char
        (.char (Char.ofNat n)) dstSlot h_dst_ty h_dst_sl h_dst_c h_dst_res
        h_inv rfl
      dsimp only at h_aw
      rw [beq_self_eq_true, ite_true_eq] at h_aw
      exact h_aw
    | false =>
      rw [h_b, ite_false_eq] at h_core
      dsimp only [ite_false_eq]
      exact ⟨_, _, h_core, rfl⟩
  | _ => exact h_core

namespace RvalueStepInternal
theorem cast_intToInt_local_eq (rp : RefProg) (c : Choice)
    (ctx : SimFrameCtx) (rbody : RefBody) (blockIdx : BasicBlockId) (stmtIdx : Nat)
    (bodyLocals : List MirTy) (slots : List LocalSlot) (cache : List Bool)
    (amem : MemoryState)
    (mem : Miri.Memory.MemoryState Miri.Memory.Provenance
      Miri.TreeBorrows.BorrowTree Unit)
    (ctrl : Miri.Interpreter.TerminatorMachine.Control Unit)
    (cm : CallerMemory) (dstId : LocalId) (srcTy dstTy : MirTy)
    (optVal : Option Val) (dstSlot : LocalSlot)
    (h_dst_ty : MirSemantics.getElem? bodyLocals dstId = some dstTy)
    (h_dst_sl : MirSemantics.getElem? slots dstId = some dstSlot)
    (h_dst_c : MirSemantics.getElem? cache dstId = some true)
    (h_src_res : resolveTy rp.types (tyIdFor rp.types srcTy) = some srcTy)
    (h_dst_res : resolveTy rp.types (tyIdFor rp.types dstTy) = some dstTy)
    (h_inv : SlotsMatchTys bodyLocals slots)
    (h_sm : SlotMatchesTy srcTy (.immediate optVal)) :
    let st := mkGenSimState rp ctx rbody blockIdx stmtIdx bodyLocals slots cache
      mem ctrl cm
    let res := Miri.Interpreter.Cast.cast
      (Miri.Interpreter.ExecutionMachine.castHooks (refExecCfg rp) refLimits)
      c refLimits.casts
      ⟨.immediate (optValToMiriImm srcTy optVal), refLocalLayoutForTy
          rp.types srcTy⟩
      .IntToInt (tyIdFor rp.types dstTy)
      ⟨.local ctx.below.size dstId none (LocalsIdentity.ofAllocationToken 0),
        refLocalLayoutForTy rp.types dstTy⟩ st
    match
      (if !isIntLikeTy srcTy then .error .unsupported
       else
         match optVal with
         | none => .error .undefined
         | some v =>
           match evalIntToIntCast v dstTy with
           | .error k => .error k
           | .ok r => writePlace slots amem dstId dstTy r :
         Except FaultKind (List LocalSlot × MemoryState)) with
    | .error k => ∃ err st', res = .error err st' ∧ stepErrorFaultKind err = some k
    | .ok (slots', _) =>
      res = .ok () (mkGenSimState rp ctx rbody blockIdx stmtIdx bodyLocals
        slots' cache mem ctrl cm) := by
  intro st res
  have h_take := castHooks_takePendingMoveDeinit rp ctx rbody blockIdx stmtIdx
    bodyLocals slots cache mem ctrl cm
  have h_pmd : st.machine.pendingMoveDeinit = false := rfl
  cases h_il : isIntLikeTy srcTy with
  | false =>
    dsimp only [ite_not_false_eq]
    exact cast_intToInt_nonIntLike rp c st _ srcTy dstTy _ h_take h_src_res h_il
  | true =>
    dsimp only [ite_not_true_eq]
    cases optVal with
    | none =>
      dsimp only
      cases srcTy with
      | int w s =>
        let ⟨_, h_u⟩ := readImmediate_imm_int_uninit w s rp.types st h_pmd
        exact ⟨_, _, cast_intToInt_readErr rp c st _ _ dstTy _ _ h_take
          h_src_res h_il h_u, rfl⟩
      | bool =>
        let ⟨_, h_u⟩ := readImmediate_imm_bool_uninit rp.types st h_pmd
        exact ⟨_, _, cast_intToInt_readErr rp c st _ _ dstTy _ _ h_take
          h_src_res h_il h_u, rfl⟩
      | char =>
        let ⟨_, h_u⟩ := readImmediate_imm_char_uninit rp.types st h_pmd
        exact ⟨_, _, cast_intToInt_readErr rp c st _ _ dstTy _ _ h_take
          h_src_res h_il h_u, rfl⟩
      | _ => cases h_il
    | some v =>
      have h_cv : checkVal v srcTy = true := h_sm
      dsimp only
      cases srcTy with
      | int w s =>
        let ⟨bits, h_v⟩ := cast_checkVal_int_inv h_cv
        subst h_v
        cases s with
        | false =>
          exact cast_intToInt_some rp c ctx rbody blockIdx stmtIdx
            bodyLocals slots cache amem mem ctrl cm dstId
            (.int w false) dstTy dstSlot _ _ (truncateBits w bits).toNat false _
            h_dst_ty h_dst_sl h_dst_c h_src_res h_dst_res h_inv h_il (BitVec.isLt _)
            (readImmediate_imm_int_ok w false bits rp.types st h_pmd)
            (by
              rw [cast_bv_ofNat_toNat]
              exact cast_intLikeValue_uint rp c w bits st h_src_res)
            rfl
        | true =>
          exact cast_intToInt_some rp c ctx rbody blockIdx stmtIdx
            bodyLocals slots cache amem mem ctrl cm dstId
            (.int w true) dstTy dstSlot _ _
            (bvOfInt 128 (decodeScalar ⟨w, true, bits⟩)).toNat true _
            h_dst_ty h_dst_sl h_dst_c h_src_res h_dst_res h_inv h_il (BitVec.isLt _)
            (readImmediate_imm_int_ok w true bits rp.types st h_pmd)
            (by
              rw [cast_bv_ofNat_toNat, ← bitVec_ofInt_eq]
              exact cast_intLikeValue_sint rp c w bits st h_src_res)
            rfl
      | bool =>
        let ⟨b, h_v⟩ := cast_checkVal_bool_inv h_cv
        subst h_v
        exact cast_intToInt_some rp c ctx rbody blockIdx stmtIdx
            bodyLocals slots cache amem mem ctrl cm dstId
          .bool dstTy dstSlot _ _ (if b then 1 else 0) false _
          h_dst_ty h_dst_sl h_dst_c h_src_res h_dst_res h_inv h_il
          (by cases b <;> decide)
          (readImmediate_imm_bool_ok b rp.types st h_pmd)
          (cast_intLikeValue_bool rp c b st h_src_res) rfl
      | char =>
        let ⟨ch, h_v⟩ := cast_checkVal_char_inv h_cv
        subst h_v
        exact cast_intToInt_some rp c ctx rbody blockIdx stmtIdx
            bodyLocals slots cache amem mem ctrl cm dstId
          .char dstTy dstSlot _ _ ch.toNat false _
          h_dst_ty h_dst_sl h_dst_c h_src_res h_dst_res h_inv h_il
          (Nat.lt_trans ch.val.toBitVec.isLt (by decide))
          (readImmediate_imm_char_ok ch rp.types st h_pmd)
          (cast_intLikeValue_char rp c ch st h_src_res) rfl
      | _ => cases h_il
end RvalueStepInternal

end Anneal.MirCorrespondence
