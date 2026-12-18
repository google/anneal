-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

module

prelude
public import Anneal.MirSymExec.V2
public import Anneal.MirSymExec.V2.Canaries.Common

/-!
# Wire-Codec & Checked-Arithmetic Canaries (`Anneal.MirSymExec.V2.Canaries.CodecAndArith`)

Exercises little- and big-endian byte codec encoding/decoding, tuple/cast/shift
bit-packing, overflow-checked arithmetic with partial-tuple moves, immediate
array updates, and fail-closed unsupported-operation negative canaries
(Canaries 6–9, 17–18).
-/

public section

namespace Anneal.MirSymExec.V2.Canaries

open Trusted.MirAst Trusted.MirSemantics Anneal.InitLemmas Anneal.MirWp
open Anneal.LoopInvV2 Anneal.MirSymExec.V2

/-! ## Canary 6: Wire-Codec Header Encoder (`to_le_bytes` + `.constantIndex`) -/

@[expose] def encodeHeaderBody : Body :=
  mkCanaryBody "canary::encode_header"
    [arr12Ty, u32Ty, u32Ty, u32Ty, arr4Ty, arr4Ty, arr4Ty] 3
    [ { statements := [.storageLive 4]
        terminator := .coreCall (.intToLeBytes .i32 false) [.copy ⟨1, []⟩]
          ⟨4, []⟩ (some 1) .continue_ }
    , { statements := [.storageLive 5]
        terminator := .coreCall (.intToLeBytes .i32 false) [.copy ⟨2, []⟩]
          ⟨5, []⟩ (some 2) .continue_ }
    , { statements := [.storageLive 6]
        terminator := .coreCall (.intToLeBytes .i32 false) [.copy ⟨3, []⟩]
          ⟨6, []⟩ (some 3) .continue_ }
    , { statements :=
          [ .assign ⟨0, []⟩ (.aggregateArray u8Ty
              [ .copy ⟨4, [.constantIndex 0 4 false]⟩
              , .copy ⟨4, [.constantIndex 1 4 false]⟩
              , .copy ⟨4, [.constantIndex 2 4 false]⟩
              , .copy ⟨4, [.constantIndex 3 4 false]⟩
              , .copy ⟨5, [.constantIndex 0 4 false]⟩
              , .copy ⟨5, [.constantIndex 1 4 false]⟩
              , .copy ⟨5, [.constantIndex 2 4 false]⟩
              , .copy ⟨5, [.constantIndex 3 4 false]⟩
              , .copy ⟨6, [.constantIndex 0 4 false]⟩
              , .copy ⟨6, [.constantIndex 1 4 false]⟩
              , .copy ⟨6, [.constantIndex 2 4 false]⟩
              , .copy ⟨6, [.constantIndex 3 4 false]⟩ ])
          , .storageDead 6
          , .storageDead 5
          , .storageDead 4 ]
        terminator := .return_ } ]

@[expose] def encodeHeaderProg : Program := mkCanaryProg encodeHeaderBody

@[expose] def hdrSvT : SymValV2 := .intToBytes .little .i32 false (.arg 0)
@[expose] def hdrSvL : SymValV2 := .intToBytes .little .i32 false (.arg 1)
@[expose] def hdrSvF : SymValV2 := .intToBytes .little .i32 false (.arg 2)

@[expose] def hdrBytesSym : List SymValV2 :=
  [ .projIndex 4 0 hdrSvT, .projIndex 4 1 hdrSvT
  , .projIndex 4 2 hdrSvT, .projIndex 4 3 hdrSvT
  , .projIndex 4 0 hdrSvL, .projIndex 4 1 hdrSvL
  , .projIndex 4 2 hdrSvL, .projIndex 4 3 hdrSvL
  , .projIndex 4 0 hdrSvF, .projIndex 4 1 hdrSvF
  , .projIndex 4 2 hdrSvF, .projIndex 4 3 hdrSvF ]

private theorem canary_encode_header_tree :
    symExecTreeV2 encodeHeaderBody SymCutConfigV2.empty 20
      (initSymFrameV2 0 encodeHeaderBody) [] =
      .ok (.ret arr12Ty (.array hdrBytesSym)
        ([ .checkVal hdrSvT arr4Ty
         , .checkVal hdrSvL arr4Ty
         , .checkVal hdrSvF arr4Ty ] ++
         hdrBytesSym.map (fun b => SymObligationV2.checkVal b u8Ty) ++
         [.checkVal (.array hdrBytesSym) arr12Ty]) .entry) := rfl

private theorem byteValOf (b : UInt8) :
    checkValV2 (.scalar ⟨.i8, false, BitVec.ofNat 128 b.toNat⟩) u8Ty = true :=
  checkValV2_byte_scalar b

private theorem u32ToLeBytes_eval {args : List Val} {cm : CallerMemory}
    {k : Nat} {sv : ScalarVal}
    (hGet : Trusted.MirSemantics.getElem? args k = some (.scalar sv))
    (hW : sv.width = .i32) (hS : sv.signed = false) (hWf : sv.wf = true) :
    (SymValV2.intToBytes .little .i32 false (.arg k)).evalInMem args cm =
      some (.array ((leBytesOfNat 4 sv.bits.toNat).map
        (fun b => .scalar ⟨.i8, false, BitVec.ofNat 128 b.toNat⟩))) := by
  rw [SymValV2.evalInMem_intToBytes, SymValV2.evalInMem_arg, hGet]
  dsimp only [valIntToBytes?, encodeUInt]
  rw [hW, hS, hWf]
  rfl

private theorem u32ToLeBytes_proj {args : List Val} {cm : CallerMemory}
    {k idx : Nat} {sv : ScalarVal}
    (hEv : (SymValV2.intToBytes .little .i32 false (.arg k)).evalInMem args cm =
      some (.array ((leBytesOfNat 4 sv.bits.toNat).map
        (fun b => .scalar ⟨.i8, false, BitVec.ofNat 128 b.toNat⟩))))
    {b : UInt8}
    (hB : Trusted.MirSemantics.getElem? (leBytesOfNat 4 sv.bits.toNat) idx =
      some b) :
    (SymValV2.projIndex 4 idx
        (.intToBytes .little .i32 false (.arg k))).evalInMem args cm =
      some (.scalar ⟨.i8, false, BitVec.ofNat 128 b.toNat⟩) := by
  rw [SymValV2.evalInMem_projIndex, hEv]
  dsimp only [valProjIndex?]
  cases idx with
  | zero => cases hB; rfl
  | succ i1 =>
    cases i1 with
    | zero => cases hB; rfl
    | succ i2 =>
      cases i2 with
      | zero => cases hB; rfl
      | succ i3 =>
        cases i3 with
        | zero => cases hB; rfl
        | succ _ => cases hB

theorem canary_encode_header_verified (q : Query)
    (hValid : ValidEntryArgsV2 encodeHeaderBody q) :
    ∃ t l f : ScalarVal,
      q.args = [.scalar t, .scalar l, .scalar f] ∧
      let outBytes :=
        (leBytesOfNat 4 t.bits.toNat ++
         leBytesOfNat 4 l.bits.toNat ++
         leBytesOfNat 4 f.bits.toNat).map
          (fun b => Val.scalar ⟨.i8, false, BitVec.ofNat 128 b.toNat⟩)
      WellFormedV2 (entryProgForBody encodeHeaderProg 0) q ∧
      BehaviorV2 (entryProgForBody encodeHeaderProg 0) q
        (.returned ⟨.array outBytes, q.callerMem⟩) ∧
      SatisfiesPostV2 (entryProgForBody encodeHeaderProg 0) q
        (fun o => o = .returned ⟨.array outBytes, q.callerMem⟩) := by
  have hMatch : checkArgsMatchV2 q.args [u32Ty, u32Ty, u32Ty] = true :=
    hValid.2.1
  cases hArgs : q.args with
  | nil => rw [hArgs] at hMatch; cases hMatch
  | cons vt r1 =>
    rw [hArgs] at hMatch
    have hCt : checkValV2 vt u32Ty = true := ((Bool.and_eq_true _ _).mp hMatch).1
    have hM1 : checkArgsMatchV2 r1 [u32Ty, u32Ty] = true :=
      ((Bool.and_eq_true _ _).mp hMatch).2
    cases r1 with
    | nil => cases hM1
    | cons vl r2 =>
      have hCl : checkValV2 vl u32Ty = true := ((Bool.and_eq_true _ _).mp hM1).1
      have hM2 : checkArgsMatchV2 r2 [u32Ty] = true :=
        ((Bool.and_eq_true _ _).mp hM1).2
      let ⟨vf, hR2, hCf⟩ := checkArgsMatchV2_singleton_inv hM2
      subst hR2
      let ⟨t, hVt, hTw, hTs, hTwf⟩ := checkValV2_int_inv hCt
      let ⟨l, hVl, hLw, hLs, hLwf⟩ := checkValV2_int_inv hCl
      let ⟨f, hVf, hFw, hFs, hFwf⟩ := checkValV2_int_inv hCf
      subst hVt; subst hVl; subst hVf
      have hArgLen : ∀ k, k < encodeHeaderBody.argumentCount →
          ∃ w, Trusted.MirSemantics.getElem? q.args k = some w := by
        intro k hk
        cases k with
        | zero => rw [hArgs]; exact ⟨.scalar t, rfl⟩
        | succ k1 =>
          cases k1 with
          | zero => rw [hArgs]; exact ⟨.scalar l, rfl⟩
          | succ k2 =>
            cases k2 with
            | zero => rw [hArgs]; exact ⟨.scalar f, rfl⟩
            | succ k3 =>
              exact False.elim (Nat.not_lt_zero k3
                (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ
                  (Nat.lt_of_succ_lt_succ hk))))
      have hEvT := u32ToLeBytes_eval (args := q.args) (cm := q.callerMem)
        (k := 0) (by rw [hArgs]; rfl) hTw hTs hTwf
      have hEvL := u32ToLeBytes_eval (args := q.args) (cm := q.callerMem)
        (k := 1) (by rw [hArgs]; rfl) hLw hLs hLwf
      have hEvF := u32ToLeBytes_eval (args := q.args) (cm := q.callerMem)
        (k := 2) (by rw [hArgs]; rfl) hFw hFs hFwf
      let ⟨tb, hTb, hChkTb⟩ := checkValV2_valIntToLeBytes hCt
      let ⟨lb, hLb, hChkLb⟩ := checkValV2_valIntToLeBytes hCl
      let ⟨fb, hFb, hChkFb⟩ := checkValV2_valIntToLeBytes hCf
      have hTbEq : hdrSvT.evalInMem q.args q.callerMem = some tb := by
        rw [hdrSvT, SymValV2.evalInMem_intToBytes, SymValV2.evalInMem_arg,
          hArgs]
        exact hTb
      have hLbEq : hdrSvL.evalInMem q.args q.callerMem = some lb := by
        rw [hdrSvL, SymValV2.evalInMem_intToBytes, SymValV2.evalInMem_arg,
          hArgs]
        exact hLb
      have hFbEq : hdrSvF.evalInMem q.args q.callerMem = some fb := by
        rw [hdrSvF, SymValV2.evalInMem_intToBytes, SymValV2.evalInMem_arg,
          hArgs]
        exact hFb
      have hT0 := u32ToLeBytes_proj hEvT (idx := 0) rfl
      have hT1 := u32ToLeBytes_proj hEvT (idx := 1) rfl
      have hT2 := u32ToLeBytes_proj hEvT (idx := 2) rfl
      have hT3 := u32ToLeBytes_proj hEvT (idx := 3) rfl
      have hL0 := u32ToLeBytes_proj hEvL (idx := 0) rfl
      have hL1 := u32ToLeBytes_proj hEvL (idx := 1) rfl
      have hL2 := u32ToLeBytes_proj hEvL (idx := 2) rfl
      have hL3 := u32ToLeBytes_proj hEvL (idx := 3) rfl
      have hF0 := u32ToLeBytes_proj hEvF (idx := 0) rfl
      have hF1 := u32ToLeBytes_proj hEvF (idx := 1) rfl
      have hF2 := u32ToLeBytes_proj hEvF (idx := 2) rfl
      have hF3 := u32ToLeBytes_proj hEvF (idx := 3) rfl
      let outBytes :=
        (leBytesOfNat 4 t.bits.toNat ++
         leBytesOfNat 4 l.bits.toNat ++
         leBytesOfNat 4 f.bits.toNat).map
          (fun b => Val.scalar ⟨.i8, false, BitVec.ofNat 128 b.toNat⟩)
      have hEvArr : (SymValV2.array hdrBytesSym).evalInMem q.args q.callerMem =
          some (.array outBytes) := by
        rw [SymValV2.evalInMem_array]
        dsimp only [hdrBytesSym, hdrSvT, hdrSvL, hdrSvF, evalSymValsV2InMem,
          evalSymValsV2From, List.foldr]
        dsimp only [SymValV2.evalInMem] at hT0 hT1 hT2 hT3 hL0 hL1 hL2 hL3
        dsimp only [SymValV2.evalInMem] at hF0 hF1 hF2 hF3
        rw [hT0, hT1, hT2, hT3, hL0, hL1, hL2, hL3, hF0, hF1, hF2, hF3]
        rfl
      have hChkOut : checkValV2 (.array outBytes) arr12Ty = true := by
        dsimp only [outBytes, arr12Ty, checkValV2, checkValUniformV2, leBytesOfNat]
        change (true &&
          (checkValV2 _ u8Ty && (checkValV2 _ u8Ty &&
          (checkValV2 _ u8Ty && (checkValV2 _ u8Ty &&
          (checkValV2 _ u8Ty && (checkValV2 _ u8Ty &&
          (checkValV2 _ u8Ty && (checkValV2 _ u8Ty &&
          (checkValV2 _ u8Ty && (checkValV2 _ u8Ty &&
          (checkValV2 _ u8Ty && (checkValV2 _ u8Ty && true))))))))))))) = true
        rw [byteValOf, byteValOf, byteValOf, byteValOf,
            byteValOf, byteValOf, byteValOf, byteValOf,
            byteValOf, byteValOf, byteValOf, byteValOf]
        rfl
      have hRes := symExecV2_exact_of_tree
        (p := encodeHeaderProg) (defId := 0) (body := encodeHeaderBody) (q := q)
        (out := .returned ⟨.array outBytes, q.callerMem⟩)
        (onCutBlock := fun _ _ _ => False) (onCutCall := fun _ _ _ _ _ _ => False)
        rfl (by decide) hValid rfl hArgLen canary_encode_header_tree
        (fun _ _ _ h => False.elim h) (fun _ _ _ _ _ _ h => False.elim h)
        (SymTreeHoldsV2.ret_entry
          ⟨⟨tb, hTbEq, hChkTb⟩, ⟨lb, hLbEq, hChkLb⟩, ⟨fb, hFbEq, hChkFb⟩,
            ⟨_, hT0, byteValOf _⟩, ⟨_, hT1, byteValOf _⟩,
            ⟨_, hT2, byteValOf _⟩, ⟨_, hT3, byteValOf _⟩,
            ⟨_, hL0, byteValOf _⟩, ⟨_, hL1, byteValOf _⟩,
            ⟨_, hL2, byteValOf _⟩, ⟨_, hL3, byteValOf _⟩,
            ⟨_, hF0, byteValOf _⟩, ⟨_, hF1, byteValOf _⟩,
            ⟨_, hF2, byteValOf _⟩, ⟨_, hF3, byteValOf _⟩,
            ⟨.array outBytes, hEvArr, hChkOut⟩, trivial⟩
          hValid.1 hEvArr
          (refsValidInMem_array_int _ .i8 false 12 outBytes)
          (spansPairwiseDisjoint_array_int _ .i8 false 12 outBytes) rfl)
      exact ⟨t, l, f, rfl, hRes⟩

/-! ## Canary 7: Decoder (`from_le_bytes`, `.field`, `.cast`, `.binaryOp`) -/

@[expose] def packPairTy : MirTy := .tuple [arr2Ty, u16Ty]

@[expose] def decodePackBody : Body :=
  mkCanaryBody "canary::decode_and_pack"
    [u32Ty, packPairTy, arr2Ty, u16Ty, u32Ty, u32Ty, u32Ty] 1
    [ { statements :=
          [ .storageLive 2
          , .assign ⟨2, []⟩ (.use (.copy ⟨1, [.field 0 arr2Ty]⟩))
          , .storageLive 3 ]
        terminator := .coreCall (.intFromLeBytes .i16 false) [.move ⟨2, []⟩]
          ⟨3, []⟩ (some 1) .continue_ }
    , { statements :=
          [ .storageDead 2
          , .storageLive 4
          , .assign ⟨4, []⟩ (.cast .intToInt (.move ⟨3, []⟩) u32Ty)
          , .storageDead 3
          , .storageLive 5
          , .assign ⟨5, []⟩ (.cast .intToInt (.copy ⟨1, [.field 1 u16Ty]⟩) u32Ty)
          , .storageLive 6
          , .assign ⟨6, []⟩ (.binaryOp .shl (.move ⟨5, []⟩)
              (.constant ⟨u32Ty, .scalar (BitVec.ofNat 128 16)⟩))
          , .storageDead 5
          , .assign ⟨0, []⟩ (.binaryOp .bitOr (.move ⟨6, []⟩) (.move ⟨4, []⟩))
          , .storageDead 6
          , .storageDead 4 ]
        terminator := .return_ } ]

@[expose] def decodePackProg : Program := mkCanaryProg decodePackBody

@[expose] def dpLoArr : SymValV2 := .projField 0 (.arg 0)
@[expose] def dpLoU16 : SymValV2 := .intFromBytes .little .i16 false dpLoArr
@[expose] def dpLoU32 : SymValV2 := .intCast u32Ty dpLoU16
@[expose] def dpHiU32 : SymValV2 := .intCast u32Ty (.projField 1 (.arg 0))
@[expose] def dpShl : SymValV2 :=
  .binOp .shl dpHiU32 (.conc (.scalar ⟨.i32, false, BitVec.ofNat 128 16⟩))
@[expose] def dpOut : SymValV2 := .binOp .bitOr dpShl dpLoU32

private theorem canary_decode_pack_tree :
    symExecTreeV2 decodePackBody SymCutConfigV2.empty 24
      (initSymFrameV2 0 decodePackBody) [] =
      .ok (.ret u32Ty dpOut
        [ .checkVal dpLoArr arr2Ty
        , .checkVal dpLoU16 u16Ty
        , .checkVal dpLoU32 u32Ty
        , .checkVal dpHiU32 u32Ty
        , .checkVal dpShl u32Ty
        , .checkVal dpOut u32Ty ] .entry) := rfl

theorem canary_decode_pack_verified (q : Query)
    (hValid : ValidEntryArgsV2 decodePackBody q) :
    ∃ (arrV hiV outV : Val),
      q.args = [.tuple [arrV, hiV]] ∧
      dpOut.evalInMem q.args q.callerMem = some outV ∧
      WellFormedV2 (entryProgForBody decodePackProg 0) q ∧
      BehaviorV2 (entryProgForBody decodePackProg 0) q
        (.returned ⟨outV, q.callerMem⟩) ∧
      SatisfiesPostV2 (entryProgForBody decodePackProg 0) q
        (fun o => o = .returned ⟨outV, q.callerMem⟩) := by
  let ⟨v, hArgs, hCheck⟩ := checkArgsMatchV2_singleton_inv hValid.2.1
  let ⟨arrV, hProj0, hChkArr⟩ :=
    checkValV2_valProjField (idx := 0) (elemTy := arr2Ty) hCheck rfl
  let ⟨hiV, hProj1, hChkHi⟩ :=
    checkValV2_valProjField (idx := 1) (elemTy := u16Ty) hCheck rfl
  cases v with
  | tuple vs =>
    cases vs with
    | nil => cases hProj0
    | cons a r1 =>
      cases r1 with
      | nil => cases hProj1
      | cons b r2 =>
        cases r2 with
        | cons _ _ =>
          dsimp only [packPairTy, checkValV2, checkValV2List] at hCheck
          rw [Bool.and_eq_true] at hCheck
          have h2 := hCheck.2
          rw [Bool.and_eq_true] at h2
          cases h2.2
        | nil =>
          dsimp only [valProjField?] at hProj0 hProj1
          cases hProj0; cases hProj1
          let ⟨loU16V, hFromLe, hChkLoU16⟩ :=
            checkValV2_valIntFromLeBytes (w := .i16) (s := false) hChkArr
          let ⟨loSv, hLoEq, hLoW, hLoS, hLoWf⟩ := checkValV2_int_inv hChkLoU16
          let ⟨hiSv, hHiEq, hHiW, hHiS, hHiWf⟩ := checkValV2_int_inv hChkHi
          subst hLoEq; subst hHiEq
          have hArgLen : ∀ k, k < decodePackBody.argumentCount →
              ∃ w, Trusted.MirSemantics.getElem? q.args k = some w := by
            intro k hk
            cases k with
            | zero => rw [hArgs]; exact ⟨.tuple [arrV, .scalar hiSv], rfl⟩
            | succ k' =>
              exact False.elim (Nat.not_lt_zero k' (Nat.lt_of_succ_lt_succ hk))
          have hEv0 : dpLoArr.evalInMem q.args q.callerMem = some arrV := by
            rw [dpLoArr, SymValV2.evalInMem_projField, SymValV2.evalInMem_arg,
              hArgs]
            rfl
          have hEvLo16 : dpLoU16.evalInMem q.args q.callerMem =
              some (.scalar loSv) := by
            rw [dpLoU16, SymValV2.evalInMem_intFromBytes, hEv0]; exact hFromLe
          have hEvHi16 : (SymValV2.projField 1 (.arg 0)).evalInMem q.args
              q.callerMem = some (.scalar hiSv) := by
            rw [SymValV2.evalInMem_projField, SymValV2.evalInMem_arg, hArgs]; rfl
          let lo32Bits := truncateBits .i32 (BitVec.ofNat 128
            (truncateBits loSv.width loSv.bits).toNat)
          let hi32Bits := truncateBits .i32 (BitVec.ofNat 128
            (truncateBits hiSv.width hiSv.bits).toNat)
          have hEvLo32 : dpLoU32.evalInMem q.args q.callerMem =
              some (.scalar ⟨.i32, false, lo32Bits⟩) := by
            rw [dpLoU32, SymValV2.evalInMem_intCast, hEvLo16]
            dsimp only [valIntCast?, evalIntToIntCast, intLikeBits, u32Ty]
            rw [hLoS, ite_bool_false rfl]
          have hEvHi32 : dpHiU32.evalInMem q.args q.callerMem =
              some (.scalar ⟨.i32, false, hi32Bits⟩) := by
            rw [dpHiU32, SymValV2.evalInMem_intCast, hEvHi16]
            dsimp only [valIntCast?, evalIntToIntCast, intLikeBits, u32Ty]
            rw [hHiS, ite_bool_false rfl]
          have hChkLo32 : checkValV2 (.scalar ⟨.i32, false, lo32Bits⟩) u32Ty =
              true := by
            dsimp only [u32Ty, checkValV2, checkVal, Val.ty?]
            rw [scalarWf_truncateBits, ite_bool_true rfl]; rfl
          have hChkHi32 : checkValV2 (.scalar ⟨.i32, false, hi32Bits⟩) u32Ty =
              true := by
            dsimp only [u32Ty, checkValV2, checkVal, Val.ty?]
            rw [scalarWf_truncateBits, ite_bool_true rfl]; rfl
          let shlAmt := (intEmod (decodeScalar ⟨.i32, false, BitVec.ofNat 128 16⟩)
            (Int.ofNat IntWidth.i32.bitWidth)).toNat
          let shlBits := truncateBits .i32 (bvOfInt 128
            (intShiftLeft (decodeScalar ⟨.i32, false, hi32Bits⟩) shlAmt))
          have hEvShl : dpShl.evalInMem q.args q.callerMem =
              some (.scalar ⟨.i32, false, shlBits⟩) := by
            rw [dpShl, SymValV2.evalInMem_binOp, hEvHi32,
              SymValV2.evalInMem_conc]
            dsimp only [valBinOp?, evalBinOp, evalShiftOp, truncateScalar,
              BinOp.isShift, BinOp.isUnchecked]
            rfl
          have hChkShl : checkValV2 (.scalar ⟨.i32, false, shlBits⟩) u32Ty =
              true := by
            dsimp only [u32Ty, checkValV2, checkVal, Val.ty?]
            rw [scalarWf_truncateBits, ite_bool_true rfl]; rfl
          let outBits := truncateBits .i32 (bvOr
            (truncateBits .i32 shlBits) (truncateBits .i32 lo32Bits))
          let outV : Val := .scalar ⟨.i32, false, outBits⟩
          have hEvOut : dpOut.evalInMem q.args q.callerMem = some outV := by
            rw [dpOut, SymValV2.evalInMem_binOp, hEvShl, hEvLo32]
            dsimp only [valBinOp?, evalBinOp, BinOp.isShift, IntWidth.beq]
            rfl
          have hChkOut : checkValV2 outV u32Ty = true := by
            dsimp only [outV, u32Ty, checkValV2, checkVal, Val.ty?]
            rw [scalarWf_truncateBits, ite_bool_true rfl]; rfl
          have hRes := symExecV2_exact_of_tree
            (p := decodePackProg) (defId := 0) (body := decodePackBody) (q := q)
            (out := .returned ⟨outV, q.callerMem⟩)
            (onCutBlock := fun _ _ _ => False)
            (onCutCall := fun _ _ _ _ _ _ => False)
            rfl (by decide) hValid rfl hArgLen canary_decode_pack_tree
            (fun _ _ _ h => False.elim h) (fun _ _ _ _ _ _ h => False.elim h)
            (SymTreeHoldsV2.ret_entry
              ⟨⟨arrV, hEv0, hChkArr⟩, ⟨.scalar loSv, hEvLo16, hChkLoU16⟩,
                ⟨_, hEvLo32, hChkLo32⟩, ⟨_, hEvHi32, hChkHi32⟩,
                ⟨_, hEvShl, hChkShl⟩, ⟨outV, hEvOut, hChkOut⟩, trivial⟩
              hValid.1 hEvOut rfl rfl rfl)
          exact ⟨arrV, .scalar hiSv, outV, hArgs, hEvOut, hRes⟩
  | optionVal o => cases o <;> cases hCheck
  | boxPtr _ o => cases o <;> cases hCheck
  | bool _ | scalar _ | char _ | ordering _ | unit | enumVal _ _ | ptr _
  | slicePtr _ _ | array _ | rangeTo _ | rangeFrom _ | range _ _
  | vec _ _ _ | adtVal _ _ | bytes _
  | dynPtr _ _ | dynMeta _ => cases hCheck

/-! ## Canary 8: Checked Add (`addWithOverflow` + Partial-Tuple Moves) -/

@[expose] def addOvTy : MirTy := .tuple [u16Ty, .bool]

@[expose] def checkedAddBody : Body :=
  mkCanaryBody "canary::checked_add_u16"
    [u16Ty, u16Ty, u16Ty, addOvTy, .bool] 2
    [ { statements :=
          [ .storageLive 3
          , .assign ⟨3, []⟩ (.binaryOp .addWithOverflow (.copy ⟨1, []⟩) (.copy ⟨2, []⟩))
          , .storageLive 4
          , .assign ⟨4, []⟩ (.use (.move ⟨3, [.field 1 .bool]⟩)) ]
        terminator := .assert (.move ⟨4, []⟩) false (.overflow .add) 1 .continue_ }
    , { statements :=
          [ .storageDead 4
          , .assign ⟨0, []⟩ (.use (.move ⟨3, [.field 0 u16Ty]⟩))
          , .storageDead 3 ]
        terminator := .return_ } ]

@[expose] def checkedAddProg : Program := mkCanaryProg checkedAddBody

@[expose] def addOvSv : SymValV2 := .binOp .addWithOverflow (.arg 0) (.arg 1)

private theorem canary_checked_add_tree :
    symExecTreeV2 checkedAddBody SymCutConfigV2.empty 16
      (initSymFrameV2 0 checkedAddBody) [] =
      .ok (.assertGuard (.projField 1 addOvSv) false
        [ .checkVal addOvSv addOvTy
        , .checkVal addOvSv addOvTy
        , .checkVal (.projField 1 addOvSv) .bool ]
        (.ret u16Ty (.projField 0 addOvSv)
          [.checkVal (.projField 0 addOvSv) u16Ty] .entry)) := rfl

theorem canary_checked_add_verified (q : Query)
    (hValid : ValidEntryArgsV2 checkedAddBody q)
    (a b : ScalarVal)
    (hArgs : q.args = [.scalar a, .scalar b])
    (hNoOv : a.bits.toNat + b.bits.toNat < 65536) :
    let sumV : Val := .scalar ⟨.i16, false,
      truncateBits .i16 (BitVec.ofNat 128 (a.bits.toNat + b.bits.toNat))⟩
    WellFormedV2 (entryProgForBody checkedAddProg 0) q ∧
    BehaviorV2 (entryProgForBody checkedAddProg 0) q
      (.returned ⟨sumV, q.callerMem⟩) ∧
    SatisfiesPostV2 (entryProgForBody checkedAddProg 0) q
      (fun o => o = .returned ⟨sumV, q.callerMem⟩) := by
  have hMatch : checkArgsMatchV2 [.scalar a, .scalar b] [u16Ty, u16Ty] = true := by
    have h := hValid.2.1; rw [hArgs] at h; exact h
  have hCa : checkValV2 (.scalar a) u16Ty = true :=
    ((Bool.and_eq_true _ _).mp hMatch).1
  have hCb : checkValV2 (.scalar b) u16Ty = true :=
    ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp hMatch).2).1
  let ⟨a', hAEq, hAw, hAs, hAwf⟩ := checkValV2_int_inv hCa
  let ⟨b', hBEq, hBw, hBs, hBwf⟩ := checkValV2_int_inv hCb
  cases hAEq; cases hBEq
  have hArgLen : ∀ k, k < checkedAddBody.argumentCount →
      ∃ w, Trusted.MirSemantics.getElem? q.args k = some w := by
    intro k hk
    cases k with
    | zero => rw [hArgs]; exact ⟨.scalar a, rfl⟩
    | succ k1 =>
      cases k1 with
      | zero => rw [hArgs]; exact ⟨.scalar b, rfl⟩
      | succ k2 =>
        exact False.elim (Nat.not_lt_zero k2
          (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ hk)))
  let sumBits := truncateBits .i16 (BitVec.ofNat 128 (a.bits.toNat + b.bits.toNat))
  let sumV : Val := .scalar ⟨.i16, false, sumBits⟩
  have hTruncA : truncateBits .i16 a.bits = a.bits := by
    unfold ScalarVal.wf at hAwf; rw [hAw] at hAwf; exact eq_of_beq hAwf
  have hTruncB : truncateBits .i16 b.bits = b.bits := by
    unfold ScalarVal.wf at hBwf; rw [hBw] at hBwf; exact eq_of_beq hBwf
  have hSumLt128 : a.bits.toNat + b.bits.toNat < Nat.pow 2 128 :=
    Nat.lt_of_lt_of_le hNoOv (by decide)
  have hMod128 : (BitVec.ofNat 128 (a.bits.toNat + b.bits.toNat)).toNat =
      a.bits.toNat + b.bits.toNat :=
    Nat.mod_eq_of_lt hSumLt128
  have hTruncSum : sumBits = BitVec.ofNat 128 (a.bits.toNat + b.bits.toNat) := by
    apply truncateBits_of_toNat_lt
    rw [hMod128]
    exact hNoOv
  have hEvOv : addOvSv.evalInMem q.args q.callerMem =
      some (.tuple [sumV, .bool false]) := by
    rw [addOvSv, SymValV2.evalInMem_binOp, SymValV2.evalInMem_arg,
      SymValV2.evalInMem_arg, hArgs]
    dsimp only [Trusted.MirSemantics.getElem?, valBinOp?, evalBinOp, decodeScalar]
    rw [hAw, hBw, hAs, hBs]
    rw [ite_bool_false rfl, ite_bool_false rfl, hTruncA, hTruncB]
    have hGe0 : ¬ (Int.ofNat (a.bits.toNat + b.bits.toNat) < 0) :=
      fun h => by cases h
    have hLt128I : ¬ (Int.ofNat (a.bits.toNat + b.bits.toNat) ≥
        HPow.hPow (2 : Int) 128) := by
      intro hGe
      have hPos : 0 < Nat.pow 2 128 - (a.bits.toNat + b.bits.toNat) :=
        Nat.sub_pos_of_lt hSumLt128
      change Int.NonNeg (Int.subNatNat (a.bits.toNat + b.bits.toNat) (Nat.pow 2 128)) at hGe
      dsimp only [Int.subNatNat] at hGe
      cases hD : Nat.pow 2 128 - (a.bits.toNat + b.bits.toNat) with
      | zero => rw [hD] at hPos; exact Nat.not_lt_zero 0 hPos
      | succ k => rw [hD] at hGe; cases hGe
    have hBvNat : bvOfInt 128 (Int.ofNat (a.bits.toNat + b.bits.toNat)) =
        BitVec.ofNat 128 (a.bits.toNat + b.bits.toNat) :=
      bitVec_eq_of_toNat_eq (bvOfInt_ofNat_toNat 128 _)
    have hNeqFalse : (sumBits != BitVec.ofNat 128 (a.bits.toNat + b.bits.toNat)) =
        false := by
      rw [hTruncSum]; exact bne_self_eq_false _
    have hShift : BinOp.addWithOverflow.isShift = false := rfl
    have hTyBad : (!(IntWidth.beq .i16 .i16 && (false == false))) = false := rfl
    rw [ite_bool_false hShift, ite_bool_false hTyBad]
    dsimp only [evalArithOp, truncateScalar]
    have hDiv : (false && (Int.ofNat b.bits.toNat == 0)) = false := rfl
    have hMin : (false && false &&
        (Int.ofNat a.bits.toNat == signedMinInt .i16 &&
         Int.ofNat b.bits.toNat == Neg.neg 1)) = false := rfl
    rw [ite_bool_false hDiv, ite_bool_false hMin, ite_bool_false rfl]
    dsimp only
    have hAddInt :
        Int.ofNat a.bits.toNat + Int.ofNat b.bits.toNat =
          Int.ofNat (a.bits.toNat + b.bits.toNat) := rfl
    rw [hAddInt, hBvNat, decide_eq_false hGe0, decide_eq_false hLt128I]
    have hUnchk : BinOp.addWithOverflow.isUnchecked = false := rfl
    have hOv : BinOp.addWithOverflow.isOverflowing = true := rfl
    rw [hUnchk, Bool.and_false, ite_bool_false rfl, ite_bool_true hOv,
      ite_bool_false rfl]
    change some (Val.tuple [sumV, .bool ((false || false) ||
      (sumBits != BitVec.ofNat 128 (a.bits.toNat + b.bits.toNat)))]) =
      some (Val.tuple [sumV, .bool false])
    rw [hNeqFalse]
    rfl
  have hChkSum : checkValV2 sumV u16Ty = true := by
    dsimp only [sumV, u16Ty, checkValV2, checkVal, Val.ty?]
    rw [scalarWf_truncateBits, ite_bool_true rfl]; rfl
  have hChkOv : checkValV2 (.tuple [sumV, .bool false]) addOvTy = true := by
    dsimp only [addOvTy, checkValV2, checkValV2List]
    rw [hChkSum]; rfl
  have hEvF1 : (SymValV2.projField 1 addOvSv).evalInMem q.args q.callerMem =
      some (.bool false) := by
    rw [SymValV2.evalInMem_projField, hEvOv]; rfl
  have hEvF0 : (SymValV2.projField 0 addOvSv).evalInMem q.args q.callerMem =
      some sumV := by
    rw [SymValV2.evalInMem_projField, hEvOv]; rfl
  exact symExecV2_exact_of_tree
    (p := checkedAddProg) (defId := 0) (body := checkedAddBody) (q := q)
    (out := .returned ⟨sumV, q.callerMem⟩)
    (onCutBlock := fun _ _ _ => False) (onCutCall := fun _ _ _ _ _ _ => False)
    rfl (by decide) hValid rfl hArgLen canary_checked_add_tree
    (fun _ _ _ h => False.elim h) (fun _ _ _ _ _ _ h => False.elim h)
    ⟨⟨⟨_, hEvOv, hChkOv⟩, ⟨_, hEvOv, hChkOv⟩, ⟨.bool false, hEvF1, rfl⟩, trivial⟩,
      hEvF1,
      ⟨⟨⟨sumV, hEvF0, hChkSum⟩, trivial⟩,
        entryMemoryWithCaller q.callerMem, sumV, rfl, hEvF0, rfl, rfl,
        by rw [extractCallerMemory_entry q.callerMem hValid.1]⟩⟩

/-! ## Canary 9: Fail-Closed Negative Canaries for Unsupported Ops -/

@[expose] def badOffsetBody : Body :=
  mkCanaryBody "canary::bad_offset" [u32Ty, u32Ty] 1
    [ { statements := [.assign ⟨0, []⟩ (.binaryOp .offset (.copy ⟨1, []⟩) (.copy ⟨1, []⟩))]
        terminator := .return_ } ]

theorem canary_neg_binop_offset :
    symExecTreeV2 badOffsetBody SymCutConfigV2.empty 4
        (initSymFrameV2 0 badOffsetBody) [] =
      .error (.unsupportedStmt
        (.assign ⟨0, []⟩ (.binaryOp .offset (.copy ⟨1, []⟩) (.copy ⟨1, []⟩)))) := rfl

@[expose] def badCastBody : Body :=
  mkCanaryBody "canary::bad_cast" [u32Ty, u32Ty] 1
    [ { statements := [.assign ⟨0, []⟩ (.cast .ptrToPtr (.copy ⟨1, []⟩) u32Ty)]
        terminator := .return_ } ]

theorem canary_neg_cast_ptrToPtr :
    symExecTreeV2 badCastBody SymCutConfigV2.empty 4
        (initSymFrameV2 0 badCastBody) [] =
      .error (.unsupportedStmt
        (.assign ⟨0, []⟩ (.cast .ptrToPtr (.copy ⟨1, []⟩) u32Ty))) := rfl

@[expose] def badCastConstToMutBody : Body :=
  mkCanaryBody "canary::bad_const_to_mut"
    [.rawPtr .mut u8Ty, .rawPtr .shared u8Ty] 1
    [ { statements :=
          [.assign ⟨0, []⟩ (.cast .ptrToPtr (.copy ⟨1, []⟩) (.rawPtr .mut u8Ty))]
        terminator := .return_ } ]

theorem canary_neg_cast_constToMut :
    symExecTreeV2 badCastConstToMutBody SymCutConfigV2.empty 4
        (initSymFrameV2 0 badCastConstToMutBody) [] =
      .error (.unsupportedStmt
        (.assign ⟨0, []⟩ (.cast .ptrToPtr (.copy ⟨1, []⟩)
          (.rawPtr .mut u8Ty)))) := rfl

@[expose] def badCoreCallBody : Body :=
  mkCanaryBody "canary::bad_core_call"
    [.unit, .ref .mut (.vec u8Ty), u8Ty] 2
    [ { statements := []
        terminator := .coreCall .vecPush [.copy ⟨1, []⟩, .copy ⟨2, []⟩]
          ⟨0, []⟩ (some 1) .continue_ }
    , { statements := []
        terminator := .return_ } ]

theorem canary_neg_coreCall_vecPush :
    symExecTreeV2 badCoreCallBody SymCutConfigV2.empty 4
        (initSymFrameV2 0 badCoreCallBody) [] =
      .error (.unsupportedTerm
        (.coreCall .vecPush [.copy ⟨1, []⟩, .copy ⟨2, []⟩]
          ⟨0, []⟩ (some 1) .continue_)) := rfl

@[expose] def badIndexOobBody : Body :=
  mkCanaryBody "canary::bad_index_oob" [u8Ty, arr4Ty] 1
    [ { statements := [.assign ⟨0, []⟩ (.use (.copy ⟨1, [.constantIndex 4 4 false]⟩))]
        terminator := .return_ } ]

theorem canary_neg_constIndex_oob :
    symExecTreeV2 badIndexOobBody SymCutConfigV2.empty 4
        (initSymFrameV2 0 badIndexOobBody) [] =
      .error (.unsupportedStmt
        (.assign ⟨0, []⟩ (.use (.copy ⟨1, [.constantIndex 4 4 false]⟩)))) := rfl

@[expose] def badAssignIndexOobBody : Body :=
  mkCanaryBody "canary::bad_assign_index_oob" [arr4Ty, u8Ty] 1
    [ { statements :=
          [ .assign ⟨0, []⟩ (.aggregateArray u8Ty
              [.copy ⟨1, []⟩, .copy ⟨1, []⟩, .copy ⟨1, []⟩, .copy ⟨1, []⟩])
          , .assign ⟨0, [.constantIndex 4 4 false]⟩ (.use (.copy ⟨1, []⟩)) ]
        terminator := .return_ } ]

theorem canary_neg_assign_constIndex_oob :
    symExecTreeV2 badAssignIndexOobBody SymCutConfigV2.empty 4
        (initSymFrameV2 0 badAssignIndexOobBody) [] =
      .error (.unsupportedStmt
        (.assign ⟨0, [.constantIndex 4 4 false]⟩ (.use (.copy ⟨1, []⟩)))) := rfl

/-! ## Canary 17: Pure `intToBeBytes` / `intFromBeBytes` Round-Trip -/

@[expose] def u16BytesTy : MirTy := .array (.int .i8 false) 2

@[expose] def beBytesBody : Body :=
  mkCanaryBody "canary::be_roundtrip"
    [.int .i16 false, .int .i16 false, u16BytesTy] 1
    [ { statements := []
        terminator := .coreCall (.intToBeBytes .i16 false) [.copy ⟨1, []⟩]
          ⟨2, []⟩ (some 1) .continue_ }
    , { statements := []
        terminator := .coreCall (.intFromBeBytes .i16 false) [.copy ⟨2, []⟩]
          ⟨0, []⟩ (some 2) .continue_ }
    , { statements := []
        terminator := .return_ } ]

theorem canary_be_bytes_tree :
    symExecTreeV2 beBytesBody SymCutConfigV2.empty 8 (initSymFrameV2 0 beBytesBody) [] =
      .ok (.ret (.int .i16 false)
        (.intFromBytes .big .i16 false (.intToBytes .big .i16 false (.arg 0)))
        [ .checkVal (.intToBytes .big .i16 false (.arg 0)) u16BytesTy
        , .checkVal (.intFromBytes .big .i16 false (.intToBytes .big .i16 false (.arg 0)))
            (.int .i16 false) ] .entry) := rfl

/-! ## Canary 18: Immediate Array Element Assignments -/

@[expose] def arrayUpdateBody : Body :=
  mkCanaryBody "canary::array_update"
    [arr4Ty, u8Ty, u8Ty, u8Ty, u8Ty, .rawPtr .shared u8Ty] 5
    [ { statements :=
          [ .assign ⟨0, []⟩ (.aggregateArray u8Ty
              [.copy ⟨1, []⟩, .copy ⟨2, []⟩, .copy ⟨3, []⟩, .copy ⟨4, []⟩])
          , .assign ⟨0, [.constantIndex 0 4 false]⟩ (.use (.copy ⟨5, [.deref]⟩))
          , .assign ⟨0, [.constantIndex 3 4 true]⟩
              (.use (.copy ⟨0, [.constantIndex 2 4 false]⟩)) ]
        terminator := .return_ } ]

/-- Writes to cells 0 and 1 count from opposite ends of the array. The tree
checks the load before its result and preserves the last two cells. -/
private theorem canary_array_update_tree :
    let loaded := SymValV2.load .entry (.arg 4) u8Ty
    symExecTreeV2 arrayUpdateBody SymCutConfigV2.empty 5
        (initSymFrameV2 0 arrayUpdateBody) [] =
      .ok (.ret arr4Ty (.array [loaded, .arg 2, .arg 2, .arg 3])
        [ .checkVal (.arg 0) u8Ty, .checkVal (.arg 1) u8Ty
        , .checkVal (.arg 2) u8Ty, .checkVal (.arg 3) u8Ty
        , .checkVal (.array [.arg 0, .arg 1, .arg 2, .arg 3]) arr4Ty
        , .readable .entry (.arg 4) u8Ty, .checkVal loaded u8Ty
        , .checkVal (.arg 2) u8Ty ] .entry) := rfl

end Anneal.MirSymExec.V2.Canaries

end
