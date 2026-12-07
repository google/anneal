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

public section

namespace Anneal.Stdlib.PartialEq

open Trusted.MirAst Trusted.MirSemantics Anneal.InitLemmas Anneal.MirWp
open Anneal.Stdlib

/-!
# Zero-TCB Verified `core::cmp::PartialEq` Bridges & MIR Models (`Anneal.Stdlib.PartialEq`)

Pure specifications, algebraic laws, direct trusted `CoreCallOp` bridges, and
Profile v2 operational MIR models for the `PartialEq` surface in `CoreContracts`
and `CoreDispatchV2`:

- **Pure specs & laws:** `specOrderingEq`, `specPrimPartialEq?`, and
  `specPrimPartialNe?` across `()`, `bool`, `char`, `Ordering`, and all 12
  signed/unsigned scalar integer types (`uN`/`iN`), with reflexivity, symmetry,
  negation (`ne = !eq`), and exact agreement with `arrayValEqV2`.
- **Direct trusted `CoreCallOp` bridges:**
  - `CoreCallOp.unitPartialEq isNe` (`<() as PartialEq>::{eq, ne}`): valid `&()`
    / `&mut ()` return `.ok (.bool (!isNe), m)`; non-null provenance-free ZST
    pointers succeed; null `⟨none, 0, .isize⟩` fails closed with
    `.error .undefined`.
  - `CoreCallOp.partialEqNe ty` (`<T as PartialEq>::ne` on primitive `bool`,
    `char`, `()`, `Ordering`, and `uN`/`iN` via `loadRefPointeeV2` and
    `arrayValEqV2`): proves exact agreement with `!b` (where
    `specPrimPartialEq? ty v1 v2 = some b`, matching `specPrimPartialNe?` via
    `specPrimPartialNe_eq_not`), null-ref `.error .undefined`, and
    unsupported-type `.error .unsupported`.
  - `CoreCallOp.refIntPartialEq w s isNe` (`<&int as PartialEq>::{eq, ne}` via
    `loadRefIntV2`): proves two-level dereference success agreement as well as
    `.error .undefined` on null outer or inner pointers.
- **Operational Profile v2 models (`stdlibProg` / `PureStdlibResultV2`):**
  `unitPartialEqBody` and `primPartialEqNeBody` calling the trusted
  `CoreCallOp` contracts cleanly, returning `.bool` with caller memory
  preserved, and refuting `WellFormedV2` through entry validation
  (`initStateV2` / `refsValidInMem`) on null or dangling references.

Zero TCB files are modified. Gap: operational `Body` models use synthetic
`anneal::stdlib_model::partial_eq::*` wrappers rather than captured sysroot
`core::cmp` MIR, and operational execution of `refIntPartialEq`
(`&&uN`/`&&iN` via intra-body stack local promotion) remains at the
`CoreContracts` bridge level.
-/

/-! ## Local Helpers -/

private theorem pe_bool_beq_symm (a b : Bool) : (a == b) = (b == a) := by
  cases a <;> cases b <;> rfl

private theorem pe_char_beq_symm (a b : Char) : (a == b) = (b == a) := by
  cases h : (a == b) with
  | true =>
    have hEq : a = b := eq_of_beq h
    subst hEq
    exact h.symm
  | false =>
    cases h2 : (b == a) with
    | false => rfl
    | true =>
      have hEq : b = a := eq_of_beq h2
      subst hEq
      have hT : (b == b) = true := beq_self_eq_true b
      rw [hT] at h
      cases h

private theorem pe_int_beq_symm (a b : Int) : (a == b) = (b == a) := by
  cases h : (a == b) with
  | true =>
    have hEq : a = b := eq_of_beq h
    subst hEq
    exact h.symm
  | false =>
    cases h2 : (b == a) with
    | false => rfl
    | true =>
      have hEq : b = a := eq_of_beq h2
      subst hEq
      have hT : (b == b) = true := beq_self_eq_true b
      rw [hT] at h
      cases h

private theorem pe_evalOperandToSlotV2_copy_local {bodyLocals : List MirTy}
    {locals : List LocalSlot} {mem : MemoryState} {lid : Nat} {ty : MirTy}
    {v : Val}
    (hTy : Trusted.MirSemantics.getElem? bodyLocals lid = some ty)
    (hSlot : Trusted.MirSemantics.getElem? locals lid =
      some (.immediate (some v)))
    (hSupp : isSupportedV2LocalTy ty = true) :
    evalOperandToSlotV2 bodyLocals locals mem (.copy ⟨lid, []⟩) =
      .ok (ty, some v, locals, mem) := by
  unfold evalOperandToSlotV2 readPlaceV2
  dsimp only
  rw [hTy, hSlot]
  dsimp only
  rw [ite_bool_false (by rw [hSupp]; rfl)]
  rfl

private theorem pe_evalArgOperandsV2_copy12 {bodyLocals : List MirTy}
    {locals : List LocalSlot} {mem : MemoryState}
    {t1 t2 : MirTy} {v1 v2 : Val}
    (hT1 : Trusted.MirSemantics.getElem? bodyLocals 1 = some t1)
    (hS1 : Trusted.MirSemantics.getElem? locals 1 = some (.immediate (some v1)))
    (hSupp1 : isSupportedV2LocalTy t1 = true)
    (hT2 : Trusted.MirSemantics.getElem? bodyLocals 2 = some t2)
    (hS2 : Trusted.MirSemantics.getElem? locals 2 = some (.immediate (some v2)))
    (hSupp2 : isSupportedV2LocalTy t2 = true) :
    evalArgOperandsV2 bodyLocals locals mem [.copy ⟨1, []⟩, .copy ⟨2, []⟩] =
      .ok ([(t1, v1), (t2, v2)], locals, mem) := by
  unfold evalArgOperandsV2
  rw [pe_evalOperandToSlotV2_copy_local hT1 hS1 hSupp1]
  dsimp only
  unfold evalArgOperandsV2
  rw [pe_evalOperandToSlotV2_copy_local hT2 hS2 hSupp2]
  rfl

/-! ## Pure Specifications & Algebraic Laws -/

/-- Primitive non-array types admitted by both `specPrimPartialEq?` and
`CoreCallOp.partialEqNe`. -/
@[expose] def isPrimPartialEqTy : MirTy → Bool
  | .unit | .bool | .char | .ordering | .int _ _ => true
  | _ => false

/-- Reflexivity of `MirTy.beq` across all `isPrimPartialEqTy` types. -/
theorem isPrimPartialEqTy_beq_refl {ty : MirTy}
    (hPrim : isPrimPartialEqTy ty = true) :
    MirTy.beq ty ty = true := by
  cases ty with
  | unit | bool | char | ordering => rfl
  | int w s => exact mirTy_int_beq_refl w s
  | _ => cases hPrim

/-- Every `isPrimPartialEqTy` type is admitted by `isArrayEqElemSupported`. -/
theorem isArrayEqElemSupported_of_prim {ty : MirTy}
    (hPrim : isPrimPartialEqTy ty = true) :
    isArrayEqElemSupported ty = true := by
  cases ty with
  | unit | bool | char | ordering | int _ _ => rfl
  | _ => cases hPrim

/-- Every `&T` / `&mut T` over a primitive `PartialEq` type is a supported
Profile v2 local type. -/
theorem isSupportedV2LocalTy_ref_of_prim (m : Mutability) {ty : MirTy}
    (hPrim : isPrimPartialEqTy ty = true) :
    isSupportedV2LocalTy (.ref m ty) = true := by
  cases ty with
  | unit | bool | char | ordering => cases m <;> rfl
  | int w s => cases m <;> cases w <;> rfl
  | _ => cases hPrim

/-- Pure structural equality on `core::cmp::Ordering`. -/
@[expose] def specOrderingEq : OrderingVal → OrderingVal → Bool
  | .less, .less | .equal, .equal | .greater, .greater => true
  | _, _ => false

/-- Pure specification of `<T as PartialEq>::eq` across `()`, `bool`, `char`,
`Ordering`, and signed/unsigned scalar integers `uN`/`iN`. -/
@[expose] noncomputable def specPrimPartialEq? : MirTy → Val → Val → Option Bool
  | .unit, .unit, .unit => some true
  | .bool, .bool a, .bool b => some (a == b)
  | .char, .char a, .char b => some (a == b)
  | .ordering, .ordering a, .ordering b => some (specOrderingEq a b)
  | .int w s, .scalar a, .scalar b =>
    if IntWidth.beq a.width w && IntWidth.beq b.width w &&
        (a.signed == s) && (b.signed == s) then
      some (decodeScalar a == decodeScalar b)
    else
      none
  | _, _, _ => none

/-- Pure specification of `<T as PartialEq>::ne` across `()`, `bool`, `char`,
`Ordering`, and scalar integers `uN`/`iN`. -/
@[expose] noncomputable def specPrimPartialNe? (ty : MirTy) (v1 v2 : Val) :
    Option Bool :=
  (specPrimPartialEq? ty v1 v2).map (! ·)

/-- `specOrderingEq` is reflexive. -/
theorem specOrderingEq_refl (o : OrderingVal) : specOrderingEq o o = true := by
  cases o <;> rfl

/-- `specOrderingEq` is symmetric. -/
theorem specOrderingEq_symm (a b : OrderingVal) :
    specOrderingEq a b = specOrderingEq b a := by
  cases a <;> cases b <;> rfl

/-- `specPrimPartialNe?` returns `some (!b)` iff `specPrimPartialEq?` returns
`some b`. -/
theorem specPrimPartialNe_eq_not {ty : MirTy} {v1 v2 : Val} {b : Bool}
    (hEq : specPrimPartialEq? ty v1 v2 = some b) :
    specPrimPartialNe? ty v1 v2 = some (!b) := by
  unfold specPrimPartialNe?
  rw [hEq]
  rfl

/-- `specPrimPartialEq?` is reflexive on any value passing `checkValV2`. -/
theorem specPrimPartialEq_refl {ty : MirTy} {v : Val}
    (hPrim : isPrimPartialEqTy ty = true)
    (hChk : checkValV2 v ty = true) :
    specPrimPartialEq? ty v v = some true := by
  cases ty with
  | unit =>
    cases v with
    | unit => rfl
    | scalar _ | bool _ | char _ | ordering _ | enumVal _ _ | adtVal _ _
    | tuple _ | array _ | bytes _ | ptr _ | slicePtr _ _ | vec _ _ _
    | rangeTo _ | rangeFrom _ | range _ _ =>
      unfold checkValV2 at hChk; cases hChk
    | boxPtr _ o => cases o <;> (unfold checkValV2 at hChk; cases hChk)
    | optionVal o => cases o <;> (unfold checkValV2 at hChk; cases hChk)
  | bool =>
    cases v with
    | bool b =>
      unfold specPrimPartialEq?
      cases b <;> rfl
    | scalar _ | char _ | ordering _ | unit | enumVal _ _ | adtVal _ _
    | tuple _ | array _ | bytes _ | ptr _ | slicePtr _ _ | vec _ _ _
    | rangeTo _ | rangeFrom _ | range _ _ =>
      unfold checkValV2 at hChk; cases hChk
    | boxPtr _ o => cases o <;> (unfold checkValV2 at hChk; cases hChk)
    | optionVal o => cases o <;> (unfold checkValV2 at hChk; cases hChk)
  | char =>
    cases v with
    | char c =>
      unfold specPrimPartialEq?
      dsimp only
      rw [beq_self_eq_true c]
    | scalar _ | bool _ | ordering _ | unit | enumVal _ _ | adtVal _ _
    | tuple _ | array _ | bytes _ | ptr _ | slicePtr _ _ | vec _ _ _
    | rangeTo _ | rangeFrom _ | range _ _ =>
      unfold checkValV2 at hChk; cases hChk
    | boxPtr _ o => cases o <;> (unfold checkValV2 at hChk; cases hChk)
    | optionVal o => cases o <;> (unfold checkValV2 at hChk; cases hChk)
  | ordering =>
    cases v with
    | ordering o =>
      unfold specPrimPartialEq?
      dsimp only
      rw [specOrderingEq_refl o]
    | scalar _ | bool _ | char _ | unit | enumVal _ _ | adtVal _ _
    | tuple _ | array _ | bytes _ | ptr _ | slicePtr _ _ | vec _ _ _
    | rangeTo _ | rangeFrom _ | range _ _ =>
      unfold checkValV2 at hChk; cases hChk
    | boxPtr _ o => cases o <;> (unfold checkValV2 at hChk; cases hChk)
    | optionVal o => cases o <;> (unfold checkValV2 at hChk; cases hChk)
  | int w s =>
    cases v with
    | scalar sv =>
      have hChkS : checkVal (.scalar sv) (.int w s) = true := hChk
      let ⟨bits, hSvEq, _⟩ := checkVal_int_iff.mp hChkS
      injection hSvEq with hSv
      subst hSv
      unfold specPrimPartialEq?
      dsimp only
      rw [stdlib_intWidth_beq_refl w, beq_self_eq_true s,
        beq_self_eq_true]
      rfl
    | boxPtr _ o =>
      cases o <;> (unfold checkValV2 at hChk; cases hChk)
    | optionVal o =>
      cases o <;> (unfold checkValV2 at hChk; cases hChk)
    | _ => unfold checkValV2 at hChk; cases hChk
  | _ => cases hPrim

/-- `specPrimPartialEq?` is symmetric on every `ty`, `v1`, `v2`. -/
theorem specPrimPartialEq_symm (ty : MirTy) (v1 v2 : Val) :
    specPrimPartialEq? ty v1 v2 = specPrimPartialEq? ty v2 v1 := by
  cases ty with
  | unit =>
    cases v1 <;> cases v2 <;> rfl
  | bool =>
    cases v1 <;> cases v2 <;> first
      | rfl
      | (unfold specPrimPartialEq?; dsimp only; rw [pe_bool_beq_symm])
  | char =>
    cases v1 <;> cases v2 <;> first
      | rfl
      | (unfold specPrimPartialEq?; dsimp only; rw [pe_char_beq_symm])
  | ordering =>
    cases v1 <;> cases v2 <;> first
      | rfl
      | (unfold specPrimPartialEq?; dsimp only; rw [specOrderingEq_symm])
  | int w s =>
    cases v1 with
    | scalar a =>
      cases v2 with
      | scalar b =>
        unfold specPrimPartialEq?
        dsimp only
        cases haw : IntWidth.beq a.width w <;>
          cases hbw : IntWidth.beq b.width w <;>
          cases has : (a.signed == s) <;>
          cases hbs : (b.signed == s)
        · rfl
        · rfl
        · rfl
        · rfl
        · rfl
        · rfl
        · rfl
        · rfl
        · rfl
        · rfl
        · rfl
        · rfl
        · rfl
        · rfl
        · rfl
        · rw [pe_int_beq_symm]
      | _ => rfl
    | _ => cases v2 <;> rfl
  | nonZero _ _ | enum _ | rangeTo _ | rangeFrom _ | range _
  | slice _ | str | array _ _ | struct_ _ _ | tuple _ | option _
  | ref _ _ | rawPtr _ _ | vec _ | box _ | adtEnum _ _ | recAdt _ _
  | recSelf _ | never | unsupported => rfl

/-- Exact agreement between trusted `CoreDispatchV2.arrayValEqV2` and
`specPrimPartialEq?` across all primitive scalar/ZST/ordering types. -/
theorem arrayValEqV2_eq_specPrimPartialEq {ty : MirTy} {v1 v2 : Val} {b : Bool}
    (hSpec : specPrimPartialEq? ty v1 v2 = some b) :
    arrayValEqV2 ty v1 v2 = .ok b := by
  cases ty with
  | unit =>
    cases v1 with
    | unit =>
      cases v2 with
      | unit =>
        unfold specPrimPartialEq? at hSpec
        injection hSpec with hB
        subst hB
        rfl
      | scalar _ | bool _ | char _ | ordering _ | enumVal _ _ | adtVal _ _
      | tuple _ | array _ | bytes _ | ptr _ | slicePtr _ _ | vec _ _ _
      | rangeTo _ | rangeFrom _ | range _ _ | boxPtr _ _ | optionVal _ =>
        cases hSpec
    | scalar _ | bool _ | char _ | ordering _ | enumVal _ _ | adtVal _ _
    | tuple _ | array _ | bytes _ | ptr _ | slicePtr _ _ | vec _ _ _
    | rangeTo _ | rangeFrom _ | range _ _ | boxPtr _ _ | optionVal _ =>
      cases hSpec
  | bool =>
    cases v1 with
    | bool b1 =>
      cases v2 with
      | bool b2 =>
        unfold specPrimPartialEq? at hSpec
        injection hSpec with hB
        subst hB
        rfl
      | unit | scalar _ | char _ | ordering _ | enumVal _ _ | adtVal _ _
      | tuple _ | array _ | bytes _ | ptr _ | slicePtr _ _ | vec _ _ _
      | rangeTo _ | rangeFrom _ | range _ _ | boxPtr _ _ | optionVal _ =>
        cases hSpec
    | unit | scalar _ | char _ | ordering _ | enumVal _ _ | adtVal _ _
    | tuple _ | array _ | bytes _ | ptr _ | slicePtr _ _ | vec _ _ _
    | rangeTo _ | rangeFrom _ | range _ _ | boxPtr _ _ | optionVal _ =>
      cases hSpec
  | char =>
    cases v1 with
    | char c1 =>
      cases v2 with
      | char c2 =>
        unfold specPrimPartialEq? at hSpec
        injection hSpec with hB
        unfold arrayValEqV2 evalBinOp
        dsimp only
        have hEqInt : (Int.ofNat c1.toNat == Int.ofNat c2.toNat) = (c1 == c2) := by
          cases hC : (c1 == c2) with
          | true =>
            have hEq : c1 = c2 := eq_of_beq hC
            subst hEq
            exact beq_self_eq_true (Int.ofNat c1.toNat)
          | false =>
            cases hI : (Int.ofNat c1.toNat == Int.ofNat c2.toNat) with
            | false => rfl
            | true =>
              have hEqI := eq_of_beq hI
              injection hEqI with hToNat
              have hEqC : c1 = c2 := by
                cases c1 with
                | mk v1 hv1 =>
                  cases c2 with
                  | mk v2 hv2 =>
                    cases v1 with
                    | _ b1 =>
                      cases v2 with
                      | _ b2 =>
                        have hBv : b1 = b2 := bitVec_eq_of_toNat_eq hToNat
                        subst hBv
                        rfl
              subst hEqC
              rw [beq_self_eq_true c1] at hC
              cases hC
        rw [hEqInt, hB]
      | _ => cases hSpec
    | _ => cases hSpec
  | ordering =>
    cases v1 with
    | ordering o1 =>
      cases v2 with
      | ordering o2 =>
        unfold specPrimPartialEq? specOrderingEq at hSpec
        cases o1 <;> cases o2 <;> (injection hSpec with hB; subst hB; rfl)
      | _ => cases hSpec
    | _ => cases hSpec
  | int w s =>
    cases v1 with
    | scalar a =>
      cases v2 with
      | scalar b' =>
        unfold specPrimPartialEq? at hSpec
        dsimp only at hSpec
        cases haw : IntWidth.beq a.width w
        · rw [haw] at hSpec; cases hSpec
        · cases hbw : IntWidth.beq b'.width w
          · rw [haw, hbw] at hSpec; cases hSpec
          · cases has : (a.signed == s)
            · rw [haw, hbw, has] at hSpec; cases hSpec
            · cases hbs : (b'.signed == s)
              · rw [haw, hbw, has, hbs] at hSpec; cases hSpec
              · rw [haw, hbw, has, hbs] at hSpec
                injection hSpec with hRes
                have hAW : a.width = w := by
                  cases wa : a.width <;> cases w <;>
                    first | rfl | (rw [wa] at haw; cases haw)
                have hBW : b'.width = w := by
                  cases wb : b'.width <;> cases w <;>
                    first | rfl | (rw [wb] at hbw; cases hbw)
                have hAS : a.signed = s := eq_of_beq has
                have hBS : b'.signed = s := eq_of_beq hbs
                unfold arrayValEqV2 evalBinOp BinOp.isShift
                dsimp only
                have hGuard : (!(IntWidth.beq a.width b'.width &&
                    (a.signed == b'.signed))) = false := by
                  rw [hAW, hBW, hAS, hBS, stdlib_intWidth_beq_refl w,
                    beq_self_eq_true s]
                  rfl
                rw [ite_bool_false hGuard, ite_bool_false rfl, hRes]
      | _ => cases hSpec
    | _ => cases hSpec
  | nonZero _ _ | enum _ | rangeTo _ | rangeFrom _ | range _
  | slice _ | str | array _ _ | struct_ _ _ | tuple _ | option _
  | ref _ _ | rawPtr _ _ | vec _ | box _ | adtEnum _ _ | recAdt _ _
  | recSelf _ | never | unsupported => cases hSpec

/-! ## Trusted `CoreCallOp` Characterization Bridges -/

/-- General bridge for trusted `CoreCallOp.unitPartialEq isNe`: valid `&()` /
`&mut ()` references return `.ok (.bool (!isNe), m)`. -/
theorem coreCall_unitPartialEq_ok {m : MemoryState} {m1 m2 : Mutability}
    {isNe : Bool} {p1 p2 : PtrVal}
    (hRef1 : refValidInMem m m1 .unit (.ptr p1) = .ok ())
    (hRef2 : refValidInMem m m2 .unit (.ptr p2) = .ok ()) :
    execCoreContractOpInfallible m (.unitPartialEq isNe)
        [(.ref m1 .unit, .ptr p1), (.ref m2 .unit, .ptr p2)] .bool =
      .ok (.bool (!isNe), m) := by
  unfold execCoreContractOpInfallible
  dsimp only
  rw [ite_bool_false (show (!MirTy.beq .bool .bool) = false from rfl),
    hRef1, hRef2]

/-- `CoreCallOp.unitPartialEq isNe` on provenance-free non-null ZST pointers
succeeds unconditionally in any memory `m`. -/
theorem coreCall_unitPartialEq_zst_ok {m : MemoryState} {m1 m2 : Mutability}
    {isNe : Bool} {o1 o2 : UInt64}
    (h1 : o1.toNat ≠ 0) (h2 : o2.toNat ≠ 0) :
    execCoreContractOpInfallible m (.unitPartialEq isNe)
        [(.ref m1 .unit, .ptr ⟨none, o1, .isize⟩),
         (.ref m2 .unit, .ptr ⟨none, o2, .isize⟩)] .bool =
      .ok (.bool (!isNe), m) := by
  have hRef : ∀ (req : Mutability) {o : UInt64}, o.toNat ≠ 0 →
      refValidInMem m req .unit (.ptr ⟨none, o, .isize⟩) = .ok () := by
    intro req o hNe
    unfold refValidInMem
    dsimp only
    rw [ite_bool_false (show (!isSupportedV2PointeeTy .unit &&
      !isOwnedDataTyV2 .unit) = false from rfl)]
    have hUnitLay : layoutOfTyV2 .unit = some ⟨0, 0⟩ := rfl
    rw [hUnitLay]
    dsimp only
    have hBeqF : Nat.beq o.toNat 0 = false := by
      cases hb : Nat.beq o.toNat 0 with
      | false => rfl
      | true => exact False.elim (hNe ((nat_beq_iff o.toNat 0).mp hb))
    rw [ite_bool_false (by rw [hBeqF]; rfl)]
    have hAlnF : (!Nat.beq (Nat.mod o.toNat 1) 0) = false := by
      have hMod : Nat.mod o.toNat 1 = 0 := Nat.mod_one o.toNat
      rw [hMod]; rfl
    rw [ite_bool_false hAlnF]
    rfl
  exact coreCall_unitPartialEq_ok (hRef m1 h1) (hRef m2 h2)

/-- `CoreCallOp.unitPartialEq` faults `.error .undefined` on a null left
`&()` reference. -/
theorem coreCall_unitPartialEq_null_left_err (m : MemoryState)
    (m1 m2 : Mutability) (isNe : Bool) (p2 : PtrVal) :
    execCoreContractOpInfallible m (.unitPartialEq isNe)
        [(.ref m1 .unit, .ptr ⟨none, 0, .isize⟩), (.ref m2 .unit, .ptr p2)]
        .bool = .error .undefined :=
  rfl

/-- `CoreCallOp.unitPartialEq` faults `.error .undefined` on a valid left `&()`
paired with a null right `&()` reference. -/
theorem coreCall_unitPartialEq_null_right_err {m : MemoryState}
    {m1 m2 : Mutability} {isNe : Bool} {p1 : PtrVal}
    (hRef1 : refValidInMem m m1 .unit (.ptr p1) = .ok ()) :
    execCoreContractOpInfallible m (.unitPartialEq isNe)
        [(.ref m1 .unit, .ptr p1), (.ref m2 .unit, .ptr ⟨none, 0, .isize⟩)]
        .bool = .error .undefined := by
  unfold execCoreContractOpInfallible
  dsimp only
  rw [hRef1]
  rfl

/-- General bridge connecting trusted `CoreCallOp.partialEqNe ty` across any
primitive `PartialEq` type to `!b` when `specPrimPartialEq? ty v1 v2 = some b`.
-/
theorem coreCall_partialEqNe_eq_spec {m : MemoryState} {m1 m2 : Mutability}
    {ty : MirTy} {p1 p2 : PtrVal} {v1 v2 : Val} {b : Bool}
    (hPrim : isPrimPartialEqTy ty = true)
    (hRef1 : refValidInMem m m1 ty (.ptr p1) = .ok ())
    (hRef2 : refValidInMem m m2 ty (.ptr p2) = .ok ())
    (hLoad1 : loadRefPointeeV2 m ty p1 = .ok v1)
    (hLoad2 : loadRefPointeeV2 m ty p2 = .ok v2)
    (hSpec : specPrimPartialEq? ty v1 v2 = some b) :
    execCoreCallOp m (.partialEqNe ty)
        [(.ref m1 ty, .ptr p1), (.ref m2 ty, .ptr p2)] .bool =
      .ok (.bool (!b)) := by
  have hRefl := isPrimPartialEqTy_beq_refl hPrim
  have hSupp := isArrayEqElemSupported_of_prim hPrim
  have hCmp := arrayValEqV2_eq_specPrimPartialEq hSpec
  unfold execCoreCallOp
  dsimp only
  rw [ite_bool_false (by rw [hRefl, hSupp]; rfl), hRef1, hRef2]
  dsimp only
  rw [hLoad1, hLoad2]
  dsimp only
  rw [hCmp]

/-- Specialization of `coreCall_partialEqNe_eq_spec` for `bool`. -/
theorem coreCall_partialEqNe_bool_ok {m : MemoryState} {m1 m2 : Mutability}
    {p1 p2 : PtrVal} {b1 b2 : Bool}
    (hRef1 : refValidInMem m m1 .bool (.ptr p1) = .ok ())
    (hRef2 : refValidInMem m m2 .bool (.ptr p2) = .ok ())
    (hLoad1 : loadRefPointeeV2 m .bool p1 = .ok (.bool b1))
    (hLoad2 : loadRefPointeeV2 m .bool p2 = .ok (.bool b2)) :
    execCoreCallOp m (.partialEqNe .bool)
        [(.ref m1 .bool, .ptr p1), (.ref m2 .bool, .ptr p2)] .bool =
      .ok (.bool (!(b1 == b2))) :=
  coreCall_partialEqNe_eq_spec rfl hRef1 hRef2 hLoad1 hLoad2 rfl

/-- Specialization of `coreCall_partialEqNe_eq_spec` for `char`. -/
theorem coreCall_partialEqNe_char_ok {m : MemoryState} {m1 m2 : Mutability}
    {p1 p2 : PtrVal} {c1 c2 : Char}
    (hRef1 : refValidInMem m m1 .char (.ptr p1) = .ok ())
    (hRef2 : refValidInMem m m2 .char (.ptr p2) = .ok ())
    (hLoad1 : loadRefPointeeV2 m .char p1 = .ok (.char c1))
    (hLoad2 : loadRefPointeeV2 m .char p2 = .ok (.char c2)) :
    execCoreCallOp m (.partialEqNe .char)
        [(.ref m1 .char, .ptr p1), (.ref m2 .char, .ptr p2)] .bool =
      .ok (.bool (!(c1 == c2))) :=
  coreCall_partialEqNe_eq_spec rfl hRef1 hRef2 hLoad1 hLoad2 rfl

/-- Specialization of `coreCall_partialEqNe_eq_spec` for `()`. -/
theorem coreCall_partialEqNe_unit_ok {m : MemoryState} {m1 m2 : Mutability}
    {p1 p2 : PtrVal}
    (hRef1 : refValidInMem m m1 .unit (.ptr p1) = .ok ())
    (hRef2 : refValidInMem m m2 .unit (.ptr p2) = .ok ())
    (hLoad1 : loadRefPointeeV2 m .unit p1 = .ok .unit)
    (hLoad2 : loadRefPointeeV2 m .unit p2 = .ok .unit) :
    execCoreCallOp m (.partialEqNe .unit)
        [(.ref m1 .unit, .ptr p1), (.ref m2 .unit, .ptr p2)] .bool =
      .ok (.bool false) :=
  coreCall_partialEqNe_eq_spec rfl hRef1 hRef2 hLoad1 hLoad2 rfl

/-- Specialization of `coreCall_partialEqNe_eq_spec` for `Ordering`. -/
theorem coreCall_partialEqNe_ordering_ok {m : MemoryState} {m1 m2 : Mutability}
    {p1 p2 : PtrVal} {o1 o2 : OrderingVal}
    (hRef1 : refValidInMem m m1 .ordering (.ptr p1) = .ok ())
    (hRef2 : refValidInMem m m2 .ordering (.ptr p2) = .ok ())
    (hLoad1 : loadRefPointeeV2 m .ordering p1 = .ok (.ordering o1))
    (hLoad2 : loadRefPointeeV2 m .ordering p2 = .ok (.ordering o2)) :
    execCoreCallOp m (.partialEqNe .ordering)
        [(.ref m1 .ordering, .ptr p1), (.ref m2 .ordering, .ptr p2)] .bool =
      .ok (.bool (!(specOrderingEq o1 o2))) :=
  coreCall_partialEqNe_eq_spec rfl hRef1 hRef2 hLoad1 hLoad2 rfl

/-- Specialization of `coreCall_partialEqNe_eq_spec` for `iN`/`uN`. -/
theorem coreCall_partialEqNe_int_ok {m : MemoryState} {m1 m2 : Mutability}
    {w : IntWidth} {s : Bool} {p1 p2 : PtrVal} {sv1 sv2 : ScalarVal}
    (hW1 : sv1.width = w) (hS1 : sv1.signed = s)
    (hW2 : sv2.width = w) (hS2 : sv2.signed = s)
    (hRef1 : refValidInMem m m1 (.int w s) (.ptr p1) = .ok ())
    (hRef2 : refValidInMem m m2 (.int w s) (.ptr p2) = .ok ())
    (hLoad1 : loadRefPointeeV2 m (.int w s) p1 = .ok (.scalar sv1))
    (hLoad2 : loadRefPointeeV2 m (.int w s) p2 = .ok (.scalar sv2)) :
    execCoreCallOp m (.partialEqNe (.int w s))
        [(.ref m1 (.int w s), .ptr p1), (.ref m2 (.int w s), .ptr p2)] .bool =
      .ok (.bool (!(decodeScalar sv1 == decodeScalar sv2))) := by
  have hSpec : specPrimPartialEq? (.int w s) (.scalar sv1) (.scalar sv2) =
      some (decodeScalar sv1 == decodeScalar sv2) := by
    unfold specPrimPartialEq?
    dsimp only
    rw [hW1, hW2, hS1, hS2, stdlib_intWidth_beq_refl w, beq_self_eq_true s]
    rfl
  exact coreCall_partialEqNe_eq_spec rfl hRef1 hRef2 hLoad1 hLoad2 hSpec

private theorem pe_mirTy_beq_refl_of_arrayElem :
    ∀ (ty : MirTy), isArrayEqElemSupported ty = true →
      MirTy.beq ty ty = true
  | .bool, _ | .char, _ | .ordering, _ | .unit, _ => rfl
  | .int w s, _ => mirTy_int_beq_refl w s
  | .array e len, h => by
    unfold isArrayEqElemSupported at h
    unfold MirTy.beq
    rw [pe_mirTy_beq_refl_of_arrayElem e h, (nat_beq_iff len len).mpr rfl]
    rfl
  | .nonZero _ _, h | .enum _, h | .rangeTo _, h | .rangeFrom _, h
  | .range _, h | .slice _, h | .str, h | .struct_ _ _, h | .tuple _, h
  | .option _, h | .ref _ _, h | .rawPtr _ _, h | .vec _, h | .box _, h
  | .adtEnum _ _, h | .recAdt _ _, h | .recSelf _, h | .never, h
  | .unsupported, h => by cases h

/-- `CoreCallOp.partialEqNe` faults `.error .undefined` on a null non-ZST scalar
reference (`bool`, `char`, `Ordering`, `iN`/`uN`). -/
theorem coreCall_partialEqNe_null_left_err (m : MemoryState)
    (m1 m2 : Mutability) {ty : MirTy} (p2 : PtrVal)
    (hElem : isArrayEqElemSupported ty = true)
    (hNotZst : refValidInMem m m1 ty (.ptr ⟨none, 0, .isize⟩) =
      .error .undefined) :
    execCoreCallOp m (.partialEqNe ty)
        [(.ref m1 ty, .ptr ⟨none, 0, .isize⟩), (.ref m2 ty, .ptr p2)] .bool =
      .error .undefined := by
  have hRefl := pe_mirTy_beq_refl_of_arrayElem ty hElem
  unfold execCoreCallOp
  dsimp only
  rw [ite_bool_false (by rw [hRefl, hElem]; rfl), hNotZst]

/-- `CoreCallOp.partialEqNe` fails closed with `.error .unsupported` on any
unsupported type (such as `NonZero`, `&T`, `&str`, or `Vec`). -/
theorem coreCall_partialEqNe_unsupported (m : MemoryState)
    (m1 m2 : Mutability) {ty : MirTy} (p1 p2 : PtrVal)
    (hUnsupp : isArrayEqElemSupported ty = false) :
    execCoreCallOp m (.partialEqNe ty)
        [(.ref m1 ty, .ptr p1), (.ref m2 ty, .ptr p2)] .bool =
      .error .unsupported := by
  unfold execCoreCallOp
  dsimp only
  rw [ite_bool_true (by rw [hUnsupp]; simp)]

/-- Exact characterization of `loadRefIntV2` when outer `&(&int)` and inner
`&int` both reside in valid allocations. -/
theorem loadRefIntV2_ok_of_load {m : MemoryState} {w : IntWidth} {s : Bool}
    {p innerP : PtrVal} {outerAid innerAid : AllocId} {sv : ScalarVal}
    (hOuterRef : refValidInMem m .shared (.ref .shared (.int w s)) (.ptr p) =
      .ok ())
    (hOuterAid : p.allocId = some outerAid)
    (hOuterLoad : loadIndirectV2 m (.ref .shared (.int w s))
      ⟨outerAid, p.offsetBytes.toNat⟩ = .ok (some (.ptr innerP)))
    (hInnerAid : innerP.allocId = some innerAid)
    (hInnerLoad : loadIndirectV2 m (.int w s)
      ⟨innerAid, innerP.offsetBytes.toNat⟩ = .ok (some (.scalar sv))) :
    loadRefIntV2 m w s p = .ok (.scalar sv) := by
  unfold loadRefIntV2
  dsimp only
  rw [hOuterRef]
  dsimp only
  rw [hOuterAid]
  dsimp only
  rw [hOuterLoad]
  dsimp only
  rw [hInnerAid]
  dsimp only
  rw [hInnerLoad]

/-- `loadRefIntV2` fails with `.error .undefined` on a null outer `&&int`. -/
theorem loadRefIntV2_null_outer_err (m : MemoryState) (w : IntWidth) (s : Bool) :
    loadRefIntV2 m w s ⟨none, 0, .isize⟩ = .error .undefined := by
  unfold loadRefIntV2
  dsimp only
  have hNull : refValidInMem m .shared (.ref .shared (.int w s))
      (.ptr ⟨none, 0, .isize⟩) = .error .undefined := by
    unfold refValidInMem
    dsimp only
    rw [ite_bool_false (show (!Mutability.shared.beq .shared) = false from rfl)]
  rw [hNull]

/-- `loadRefIntV2` fails with `.error .undefined` when the outer reference is
valid (`hOuterRef`) and points to a null inner pointer `⟨none, 0, .isize⟩`. -/
theorem loadRefIntV2_null_inner_err {m : MemoryState} {w : IntWidth} {s : Bool}
    {p : PtrVal} {outerAid : AllocId}
    (hOuterRef : refValidInMem m .shared (.ref .shared (.int w s)) (.ptr p) =
      .ok ())
    (hOuterAid : p.allocId = some outerAid)
    (hOuterLoad : loadIndirectV2 m (.ref .shared (.int w s))
      ⟨outerAid, p.offsetBytes.toNat⟩ =
      .ok (some (.ptr ⟨none, 0, .isize⟩))) :
    loadRefIntV2 m w s p = .error .undefined := by
  unfold loadRefIntV2
  dsimp only
  rw [hOuterRef]
  dsimp only
  rw [hOuterAid]
  dsimp only
  rw [hOuterLoad]

/-- Bridge for trusted `CoreCallOp.refIntPartialEq w s isNe`: forwards `&&int`
comparisons to `decodeScalar sv1` vs `decodeScalar sv2`. -/
theorem coreCall_refIntPartialEq_ok {m : MemoryState} {w : IntWidth} {s : Bool}
    {isNe : Bool} {p1 p2 : PtrVal} {sv1 sv2 : ScalarVal}
    (hW1 : sv1.width = w) (hS1 : sv1.signed = s)
    (hW2 : sv2.width = w) (hS2 : sv2.signed = s)
    (hLoad1 : loadRefIntV2 m w s p1 = .ok (.scalar sv1))
    (hLoad2 : loadRefIntV2 m w s p2 = .ok (.scalar sv2)) :
    execCoreContractOpInfallible m (.refIntPartialEq w s isNe)
        [(.ref .shared (.ref .shared (.int w s)), .ptr p1),
         (.ref .shared (.ref .shared (.int w s)), .ptr p2)] .bool =
      .ok (.bool (if isNe then !(decodeScalar sv1 == decodeScalar sv2)
                  else (decodeScalar sv1 == decodeScalar sv2)), m) := by
  unfold execCoreContractOpInfallible
  dsimp only
  rw [ite_bool_false (by rw [stdlib_intWidth_beq_refl w, beq_self_eq_true s]; rfl)]
  rw [hLoad1, hLoad2]
  dsimp only
  have hSameW : IntWidth.beq sv1.width sv2.width = true := by
    rw [hW1, hW2, stdlib_intWidth_beq_refl w]
  have hSameS : (sv1.signed == sv2.signed) = true := by
    rw [hS1, hS2, beq_self_eq_true s]
  have hGuard : (!(IntWidth.beq sv1.width sv2.width &&
      (sv1.signed == sv2.signed))) = false := by
    rw [hSameW, hSameS]
    rfl
  cases isNe with
  | false =>
    rw [ite_bool_false rfl]
    unfold evalBinOp BinOp.isShift
    dsimp only
    rw [ite_bool_false hGuard]
    rfl
  | true =>
    rw [ite_bool_true rfl]
    unfold evalBinOp BinOp.isShift
    dsimp only
    rw [ite_bool_false hGuard]
    unfold bne
    rfl

/-- `CoreCallOp.refIntPartialEq` faults `.error .undefined` on a null outer
`&&int` pointer. -/
theorem coreCall_refIntPartialEq_null_outer_err (m : MemoryState) (w : IntWidth)
    (s isNe : Bool) (p2 : PtrVal) :
    execCoreContractOpInfallible m (.refIntPartialEq w s isNe)
        [(.ref .shared (.ref .shared (.int w s)), .ptr ⟨none, 0, .isize⟩),
         (.ref .shared (.ref .shared (.int w s)), .ptr p2)] .bool =
      .error .undefined := by
  unfold execCoreContractOpInfallible
  dsimp only
  rw [ite_bool_false (by rw [stdlib_intWidth_beq_refl w, beq_self_eq_true s]; rfl),
    loadRefIntV2_null_outer_err]

/-- `CoreCallOp.refIntPartialEq` faults `.error .undefined` when
`loadRefIntV2` returns `.error .undefined` on the left outer reference (e.g.,
null inner `&int`). -/
theorem coreCall_refIntPartialEq_null_inner_err {m : MemoryState} {w : IntWidth}
    {s isNe : Bool} {p1 p2 : PtrVal}
    (hErr : loadRefIntV2 m w s p1 = .error .undefined) :
    execCoreContractOpInfallible m (.refIntPartialEq w s isNe)
        [(.ref .shared (.ref .shared (.int w s)), .ptr p1),
         (.ref .shared (.ref .shared (.int w s)), .ptr p2)] .bool =
      .error .undefined := by
  unfold execCoreContractOpInfallible
  dsimp only
  rw [ite_bool_false (by rw [stdlib_intWidth_beq_refl w, beq_self_eq_true s]; rfl),
    hErr]

/-! ## Operational Profile v2 MIR Models (`stdlibProg`) -/

/-- Synthetic Profile v2 `Body` modeling `<() as PartialEq>::{eq, ne}` via
`CoreCallOp.unitPartialEq isNe`.
Locals: `_0 : bool`, `_1 : &/mut ()`, `_2 : &/mut ()`. -/
@[expose] noncomputable def unitPartialEqBody (m1 m2 : Mutability)
    (isNe : Bool) : Body :=
  { identity :=
      if isNe then "anneal::stdlib_model::partial_eq::unit_ne"
      else "anneal::stdlib_model::partial_eq::unit_eq"
    argumentCount := 2
    isUnsafe := false
    isExternal := false
    abi := .rust
    locals := [.bool, .ref m1 .unit, .ref m2 .unit]
    basicBlocks := [
      { statements := []
        terminator := .coreCall (.unitPartialEq isNe)
          [.copy ⟨1, []⟩, .copy ⟨2, []⟩] ⟨0, []⟩ (some 1) .continue_ },
      { statements := []
        terminator := .return_ }
    ] }

/-- Synthetic Profile v2 `Body` modeling `<T as PartialEq>::ne` on primitive
scalar/unit/ordering types via `CoreCallOp.partialEqNe ty`.
Locals: `_0 : bool`, `_1 : &/mut T`, `_2 : &/mut T`. -/
@[expose] noncomputable def primPartialEqNeBody (m1 m2 : Mutability)
    (ty : MirTy) : Body :=
  { identity := "anneal::stdlib_model::partial_eq::prim_ne"
    argumentCount := 2
    isUnsafe := false
    isExternal := false
    abi := .rust
    locals := [.bool, .ref m1 ty, .ref m2 ty]
    basicBlocks := [
      { statements := []
        terminator := .coreCall (.partialEqNe ty)
          [.copy ⟨1, []⟩, .copy ⟨2, []⟩] ⟨0, []⟩ (some 1) .continue_ },
      { statements := []
        terminator := .return_ }
    ] }

private theorem partialEq_twoArg_coreCall_ok
    (id : String) (m1 m2 : Mutability) (ty : MirTy) (op : CoreCallOp)
    (cm : CallerMemory) (p1 p2 : PtrVal) (retB : Bool)
    (hCM : validCallerMemory cm = true)
    (hSupp1 : isSupportedV2LocalTy (.ref m1 ty) = true)
    (hSupp2 : isSupportedV2LocalTy (.ref m2 ty) = true)
    (hChk1 : checkValV2 (.ptr p1) (.ref m1 ty) = true)
    (hChk2 : checkValV2 (.ptr p2) (.ref m2 ty) = true)
    (hRef1 : refsValidInMem (entryMemoryWithCaller cm) (.ref m1 ty)
      (.ptr p1) = true)
    (hRef2 : refsValidInMem (entryMemoryWithCaller cm) (.ref m2 ty)
      (.ptr p2) = true)
    (hDisj : spansPairwiseDisjoint (valueAccessSpansList
      (entryMemoryWithCaller cm) [.ref m1 ty, .ref m2 ty]
      [.ptr p1, .ptr p2]) = true)
    (hCall : execCoreCallOpWithMemOutcome (entryMemoryWithCaller cm) op
      [(.ref m1 ty, .ptr p1), (.ref m2 ty, .ptr p2)] .bool =
      .ok (.bool retB) (entryMemoryWithCaller cm))
    (hAdm : coreCallOperandsAdmittedV2
      [.immediate none, .immediate (some (.ptr p1)), .immediate (some (.ptr p2))]
      op [.copy ⟨1, []⟩, .copy ⟨2, []⟩] ⟨0, []⟩ = true) :
    PureStdlibResultV2
      { identity := id
        argumentCount := 2
        isUnsafe := false
        isExternal := false
        abi := .rust
        locals := [.bool, .ref m1 ty, .ref m2 ty]
        basicBlocks := [
          { statements := []
            terminator := .coreCall op [.copy ⟨1, []⟩, .copy ⟨2, []⟩]
              ⟨0, []⟩ (some 1) .continue_ },
          { statements := []
            terminator := .return_ }
        ] }
      { args := [.ptr p1, .ptr p2], callerMem := cm } (.bool retB) := by
  let body : Body := {
    identity := id
    argumentCount := 2
    isUnsafe := false
    isExternal := false
    abi := .rust
    locals := [.bool, .ref m1 ty, .ref m2 ty]
    basicBlocks := [
      { statements := []
        terminator := .coreCall op [.copy ⟨1, []⟩, .copy ⟨2, []⟩]
          ⟨0, []⟩ (some 1) .continue_ },
      { statements := []
        terminator := .return_ }
    ] }
  have hLocs : body.locals.all isSupportedV2LocalTy = true := by
    change (true && (isSupportedV2LocalTy (.ref m1 ty) &&
      (isSupportedV2LocalTy (.ref m2 ty) && true))) = true
    rw [hSupp1, hSupp2]
    rfl
  have hArgs : checkArgsMatchV2 [.ptr p1, .ptr p2]
      ((body.locals.drop 1).take body.argumentCount) = true := by
    change (checkValV2 (.ptr p1) (.ref m1 ty) &&
      (checkValV2 (.ptr p2) (.ref m2 ty) && true)) = true
    rw [hChk1, hChk2]
    rfl
  have hRefs : refsValidInMemList (entryMemoryWithCaller cm)
      ((body.locals.drop 1).take body.argumentCount) [.ptr p1, .ptr p2] =
      true := by
    change (refsValidInMem (entryMemoryWithCaller cm) (.ref m1 ty) (.ptr p1) &&
      (refsValidInMem (entryMemoryWithCaller cm) (.ref m2 ty) (.ptr p2) &&
        true)) = true
    rw [hRef1, hRef2]
    rfl
  have hInit : initStateV2 (stdlibProg body)
      { args := [.ptr p1, .ptr p2], callerMem := cm } =
      .ok (stdlibState cm 0 0
        [.immediate none, .immediate (some (.ptr p1)),
         .immediate (some (.ptr p2))]) :=
    stdlib_init_ok hCM rfl rfl rfl rfl rfl rfl hLocs hArgs hRefs hDisj
      rfl rfl rfl
  apply pureStdlibResultV2_of_runs hInit
  have hEvalArgs := pe_evalArgOperandsV2_copy12 (bodyLocals := body.locals)
    (locals := [.immediate none, .immediate (some (.ptr p1)),
      .immediate (some (.ptr p2))])
    (mem := entryMemoryWithCaller cm) rfl rfl hSupp1 rfl rfl hSupp2
  have hWr : writePlaceV2 body.locals
      [.immediate none, .immediate (some (.ptr p1)),
       .immediate (some (.ptr p2))]
      (entryMemoryWithCaller cm) ⟨0, []⟩ .bool (.bool retB) =
      .ok ([.immediate (some (.bool retB)), .immediate (some (.ptr p1)),
            .immediate (some (.ptr p2))], entryMemoryWithCaller cm) :=
    writePlaceV2_immediate_ok rfl rfl rfl
  apply runsV2_step (s' := stdlibState cm 1 0
    [.immediate (some (.bool retB)), .immediate (some (.ptr p1)),
     .immediate (some (.ptr p2))])
  · exact evalStepV2_coreCall_ok (p := stdlibProg body) (body := body)
      (callers := []) rfl rfl rfl rfl rfl rfl rfl hEvalArgs hCall hWr hAdm
  apply runsV2_done (out := .returned ⟨.bool retB, cm⟩)
  · exact stdlib_return_ok hCM rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
  · rfl

/-- `<() as PartialEq>::{eq, ne}` executes cleanly on non-null ZST
provenance-free pointers in Profile v2, preserving `cm` and returning
`.bool (!isNe)`. -/
theorem unitPartialEq_zst_exec (cm : CallerMemory) (m1 m2 : Mutability)
    (isNe : Bool) (o1 o2 : UInt64)
    (hCM : validCallerMemory cm = true)
    (h1 : o1.toNat ≠ 0) (h2 : o2.toNat ≠ 0) :
    PureStdlibResultV2 (unitPartialEqBody m1 m2 isNe)
      { args := [.ptr ⟨none, o1, .isize⟩, .ptr ⟨none, o2, .isize⟩],
        callerMem := cm }
      (.bool (!isNe)) := by
  have hUnitRef : ∀ (req : Mutability) {o : UInt64}, o.toNat ≠ 0 →
      refValidInMem (entryMemoryWithCaller cm) req .unit
        (.ptr ⟨none, o, .isize⟩) = .ok () := by
    intro req o hNe
    unfold refValidInMem
    dsimp only
    rw [ite_bool_false (show (!isSupportedV2PointeeTy .unit &&
      !isOwnedDataTyV2 .unit) = false from rfl)]
    have hUnitLay : layoutOfTyV2 .unit = some ⟨0, 0⟩ := rfl
    rw [hUnitLay]
    dsimp only
    have hBeqF : Nat.beq o.toNat 0 = false := by
      cases hb : Nat.beq o.toNat 0 with
      | false => rfl
      | true => exact False.elim (hNe ((nat_beq_iff o.toNat 0).mp hb))
    rw [ite_bool_false (by rw [hBeqF]; rfl)]
    have hAlnF : (!Nat.beq (Nat.mod o.toNat 1) 0) = false := by
      have hMod : Nat.mod o.toNat 1 = 0 := Nat.mod_one o.toNat
      rw [hMod]; rfl
    rw [ite_bool_false hAlnF]
    rfl
  have hRefValid1 : refsValidInMem (entryMemoryWithCaller cm) (.ref m1 .unit)
      (.ptr ⟨none, o1, .isize⟩) = true := by
    unfold refsValidInMem
    rw [hUnitRef m1 h1]
  have hRefValid2 : refsValidInMem (entryMemoryWithCaller cm) (.ref m2 .unit)
      (.ptr ⟨none, o2, .isize⟩) = true := by
    unfold refsValidInMem
    rw [hUnitRef m2 h2]
  have hCall : execCoreCallOpWithMemOutcome (entryMemoryWithCaller cm)
      (.unitPartialEq isNe)
      [(.ref m1 .unit, .ptr ⟨none, o1, .isize⟩),
       (.ref m2 .unit, .ptr ⟨none, o2, .isize⟩)] .bool =
      .ok (.bool (!isNe)) (entryMemoryWithCaller cm) := by
    unfold execCoreCallOpWithMemOutcome execAllocCoreCallOutcome
      execCoreCallWithMemOutcome execAllocCoreCallInfallible
      execCoreContractOpOutcome CoreCallOutcome.ofExcept
    dsimp only
    rw [coreCall_unitPartialEq_zst_ok h1 h2]
  exact partialEq_twoArg_coreCall_ok
    (if isNe then "anneal::stdlib_model::partial_eq::unit_ne"
     else "anneal::stdlib_model::partial_eq::unit_eq")
    m1 m2 .unit (.unitPartialEq isNe) cm
    ⟨none, o1, .isize⟩ ⟨none, o2, .isize⟩ (!isNe)
    hCM (by cases m1 <;> rfl) (by cases m2 <;> rfl) rfl rfl
    hRefValid1 hRefValid2 rfl hCall (by cases isNe <;> rfl)

private theorem partialEq_twoArg_badRef_not_wf
    (id : String) (m1 m2 : Mutability) (ty : MirTy) (op : CoreCallOp)
    (cm : CallerMemory) (p1 p2 : PtrVal)
    (hBad : refValidInMem (entryMemoryWithCaller cm) m1 ty (.ptr p1) =
      .error .undefined) :
    ¬ WellFormedV2
      (stdlibProg
        { identity := id
          argumentCount := 2
          isUnsafe := false
          isExternal := false
          abi := .rust
          locals := [.bool, .ref m1 ty, .ref m2 ty]
          basicBlocks := [
            { statements := []
              terminator := .coreCall op [.copy ⟨1, []⟩, .copy ⟨2, []⟩]
                ⟨0, []⟩ (some 1) .continue_ },
            { statements := []
              terminator := .return_ }
          ] })
      { args := [.ptr p1, .ptr p2], callerMem := cm } := by
  intro ⟨⟨_, hInit, _⟩, _⟩
  let body : Body := {
    identity := id
    argumentCount := 2
    isUnsafe := false
    isExternal := false
    abi := .rust
    locals := [.bool, .ref m1 ty, .ref m2 ty]
    basicBlocks := [
      { statements := []
        terminator := .coreCall op [.copy ⟨1, []⟩, .copy ⟨2, []⟩]
          ⟨0, []⟩ (some 1) .continue_ },
      { statements := []
        terminator := .return_ }
    ] }
  have hBadRef : refsValidInMemList (entryMemoryWithCaller cm)
      [.ref m1 ty, .ref m2 ty] [.ptr p1, .ptr p2] = false := by
    have hBadB : refsValidInMem (entryMemoryWithCaller cm) (.ref m1 ty)
        (.ptr p1) = false := by
      unfold refsValidInMem
      rw [hBad]
    unfold refsValidInMemList
    rw [hBadB]
    rfl
  have hHdrV2 : (!Nat.beq (stdlibProg body).pointerWidthBits 64 ||
      !Nat.beq (stdlibProg body).mirProfileVersion 2) = false := rfl
  have hExtEmp : (body.isExternal || body.basicBlocks.isEmpty) = false := rfl
  have hArgLt : (!Nat.blt body.argumentCount body.locals.length) = false := rfl
  have hSto : (!storageAnnotationsInBounds body) = false := rfl
  have hDisc : (!discriminantTypesValidV2 body) = false := rfl
  have hCast : (!castTypesValid body) = false := rfl
  have hAct : (!assertConditionTypesValid body) = false := rfl
  unfold initStateV2 at hInit
  dsimp only at hInit
  rw [ite_bool_false hHdrV2] at hInit
  dsimp only [stdlibProg, stdlibProgWith, ValidEntryArgsV2] at hInit
  cases hCM : validCallerMemory cm with
  | false => rw [hCM] at hInit; cases hInit
  | true =>
    rw [ite_bool_false (by rw [hCM]; rfl)] at hInit
    dsimp only [Trusted.MirSemantics.getElem?] at hInit
    rw [ite_bool_false hExtEmp, ite_bool_false hArgLt, ite_bool_false hSto,
      ite_bool_false hDisc, ite_bool_false hCast, ite_bool_false hAct] at hInit
    cases hLoc : body.locals.all isSupportedV2LocalTy with
    | false =>
      change (if (!body.locals.all isSupportedV2LocalTy) = true then
        Except.error FaultKind.unsupported else _) = _ at hInit
      rw [ite_bool_true (by rw [hLoc]; rfl)] at hInit
      cases hInit
    | true =>
      change (if (!body.locals.all isSupportedV2LocalTy) = true then
        Except.error FaultKind.unsupported else _) = _ at hInit
      rw [ite_bool_false (by rw [hLoc]; rfl)] at hInit
      have hArgTys : List.take 2 (List.drop 1 [MirTy.bool, MirTy.ref m1 ty, MirTy.ref m2 ty]) =
          [MirTy.ref m1 ty, MirTy.ref m2 ty] := rfl
      rw [hArgTys] at hInit
      cases hChk : checkArgsMatchV2 [.ptr p1, .ptr p2]
          [.ref m1 ty, .ref m2 ty] with
      | false =>
        rw [ite_bool_true (by rw [hChk]; rfl)] at hInit
        cases hInit
      | true =>
        rw [ite_bool_false (by rw [hChk]; rfl)] at hInit
        have hNoRaw : tyListHasRawPtrV2 [.ref m1 ty, .ref m2 ty] = false := by
          cases m1 <;> cases m2 <;> rfl
        unfold entryMemoryForArgsV2 at hInit
        rw [hNoRaw] at hInit
        dsimp only at hInit
        change (if (!refsValidInMemList (entryMemoryWithCaller cm)
            [.ref m1 ty, .ref m2 ty] [.ptr p1, .ptr p2] ||
            !spansPairwiseDisjoint (valueAccessSpansList
              (entryMemoryWithCaller cm) [.ref m1 ty, .ref m2 ty]
              [.ptr p1, .ptr p2])) = true then
            Except.error FaultKind.undefined else _) = _ at hInit
        rw [ite_bool_true (by rw [hBadRef]; rfl)] at hInit
        cases hInit

/-- Fail-closed operational UB witness for `unitPartialEqBody`: passing a null
`⟨none, 0, .isize⟩` `&()` reference fails entry validation
(`¬ ValidEntryArgsV2`), refuting `WellFormedV2`. -/
theorem unitPartialEq_null_left_not_wf (cm : CallerMemory) (m1 m2 : Mutability)
    (isNe : Bool) (p2 : PtrVal) :
    ¬ WellFormedV2 (stdlibProg (unitPartialEqBody m1 m2 isNe))
      { args := [.ptr ⟨none, 0, .isize⟩, .ptr p2], callerMem := cm } :=
  partialEq_twoArg_badRef_not_wf
    (if isNe then "anneal::stdlib_model::partial_eq::unit_ne"
     else "anneal::stdlib_model::partial_eq::unit_eq")
    m1 m2 .unit (.unitPartialEq isNe) cm ⟨none, 0, .isize⟩ p2 rfl

/-- Operational Profile v2 contract for `<T as PartialEq>::ne`
(`primPartialEqNeBody`) across all primitive scalar/unit/ordering types: runs
cleanly from valid caller-memory references, preserves `cm`, and returns
`.bool (!b)` agreeing with `specPrimPartialEq? ty v1 v2 = some b`. -/
theorem primPartialEqNe_ok_exec {m1 m2 : Mutability} {ty : MirTy}
    (cm : CallerMemory) {p1 p2 : PtrVal} {v1 v2 : Val} {b : Bool}
    (hCM : validCallerMemory cm = true)
    (hPrim : isPrimPartialEqTy ty = true)
    (hW1 : p1.width = .isize) (hW2 : p2.width = .isize)
    (hRef1 : refValidInMem (entryMemoryWithCaller cm) m1 ty (.ptr p1) = .ok ())
    (hRef2 : refValidInMem (entryMemoryWithCaller cm) m2 ty (.ptr p2) = .ok ())
    (hDisj : spansPairwiseDisjoint (valueAccessSpansList
      (entryMemoryWithCaller cm) [.ref m1 ty, .ref m2 ty]
      [.ptr p1, .ptr p2]) = true)
    (hLoad1 : loadRefPointeeV2 (entryMemoryWithCaller cm) ty p1 = .ok v1)
    (hLoad2 : loadRefPointeeV2 (entryMemoryWithCaller cm) ty p2 = .ok v2)
    (hSpec : specPrimPartialEq? ty v1 v2 = some b) :
    PureStdlibResultV2 (primPartialEqNeBody m1 m2 ty)
      { args := [.ptr p1, .ptr p2], callerMem := cm } (.bool (!b)) := by
  have hChk1 : checkValV2 (.ptr p1) (.ref m1 ty) = true := by
    cases ty with
    | unit | bool | char | ordering | int _ _ =>
      unfold checkValV2
      rw [hW1]
      rfl
    | _ => cases hPrim
  have hChk2 : checkValV2 (.ptr p2) (.ref m2 ty) = true := by
    cases ty with
    | unit | bool | char | ordering | int _ _ =>
      unfold checkValV2
      rw [hW2]
      rfl
    | _ => cases hPrim
  have hRefValid1 : refsValidInMem (entryMemoryWithCaller cm) (.ref m1 ty)
      (.ptr p1) = true := by
    unfold refsValidInMem; rw [hRef1]
  have hRefValid2 : refsValidInMem (entryMemoryWithCaller cm) (.ref m2 ty)
      (.ptr p2) = true := by
    unfold refsValidInMem; rw [hRef2]
  have hCall : execCoreCallOpWithMemOutcome (entryMemoryWithCaller cm)
      (.partialEqNe ty) [(.ref m1 ty, .ptr p1), (.ref m2 ty, .ptr p2)] .bool =
      .ok (.bool (!b)) (entryMemoryWithCaller cm) := by
    unfold execCoreCallOpWithMemOutcome execAllocCoreCallOutcome
      execCoreCallWithMemOutcome execAllocCoreCallInfallible
      execCoreContractOpOutcome CoreCallOutcome.ofExcept
    dsimp only
    rw [coreCall_partialEqNe_eq_spec hPrim hRef1 hRef2 hLoad1 hLoad2 hSpec]
  exact partialEq_twoArg_coreCall_ok
    "anneal::stdlib_model::partial_eq::prim_ne"
    m1 m2 ty (.partialEqNe ty) cm p1 p2 (!b) hCM
    (isSupportedV2LocalTy_ref_of_prim m1 hPrim)
    (isSupportedV2LocalTy_ref_of_prim m2 hPrim)
    hChk1 hChk2 hRefValid1 hRefValid2 hDisj hCall rfl

/-- Fail-closed operational UB witness for `primPartialEqNeBody`: a null left
pointer `⟨none, 0, .isize⟩` on a non-ZST primitive refutes `WellFormedV2`. -/
theorem primPartialEqNe_null_left_not_wf (cm : CallerMemory)
    (m1 m2 : Mutability) {ty : MirTy} (p2 : PtrVal)
    (hNull : refValidInMem (entryMemoryWithCaller cm) m1 ty
      (.ptr ⟨none, 0, .isize⟩) = .error .undefined) :
    ¬ WellFormedV2 (stdlibProg (primPartialEqNeBody m1 m2 ty))
      { args := [.ptr ⟨none, 0, .isize⟩, .ptr p2], callerMem := cm } :=
  partialEq_twoArg_badRef_not_wf
    "anneal::stdlib_model::partial_eq::prim_ne"
    m1 m2 ty (.partialEqNe ty) cm ⟨none, 0, .isize⟩ p2 hNull

/-- Fail-closed operational UB witness for `unitPartialEqBody`: a dangling
allocation pointer (`findAllocation aid cm.allocations = none`) fails entry
validation (`¬ ValidEntryArgsV2`), refuting `WellFormedV2`. -/
theorem unitPartialEq_dangling_not_wf (cm : CallerMemory) (m1 m2 : Mutability)
    (isNe : Bool) (aid : AllocId) (p2 : PtrVal)
    (hFind : findAllocation aid cm.allocations = none) :
    ¬ WellFormedV2 (stdlibProg (unitPartialEqBody m1 m2 isNe))
      { args := [.ptr ⟨some aid, 0, .isize⟩, .ptr p2], callerMem := cm } := by
  have hDangling : refValidInMem (entryMemoryWithCaller cm) m1 .unit
      (.ptr ⟨some aid, 0, .isize⟩) = .error .undefined := by
    unfold refValidInMem
    dsimp only
    rw [show (!isSupportedV2PointeeTy .unit && !isOwnedDataTyV2 .unit) = false from rfl]
    change (match findAllocation aid cm.allocations with
      | none => Except.error FaultKind.undefined
      | some _ => _) = _
    rw [hFind]
  exact partialEq_twoArg_badRef_not_wf
    (if isNe then "anneal::stdlib_model::partial_eq::unit_ne"
     else "anneal::stdlib_model::partial_eq::unit_eq")
    m1 m2 .unit (.unitPartialEq isNe) cm ⟨some aid, 0, .isize⟩ p2 hDangling

end Anneal.Stdlib.PartialEq

end
