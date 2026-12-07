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

namespace Anneal.Stdlib.Clone

open Trusted.MirAst Trusted.MirSemantics Anneal.InitLemmas Anneal.MirWp
open Anneal.Stdlib

/-!
# Zero-TCB Verified `core::clone::Clone` Contracts & MIR Models

Module `Anneal.Stdlib.Clone`.

Pure specifications, algebraic laws, trusted `CoreCallOp.scalarClone`
characterizations, and zero-`CoreCallOp` Profile v2 MIR models targeting
`core::clone::Clone`:
- Pure value-preserving specifications and algebraic laws for `bool`, integers,
  `char`, `Option<T>`, pairs `(T1, T2)`, and ranges (`specClone`,
  `specOptionClone`, `specPairClone`, `specRangeClone`). Note:
  `specRangeClone` is pure-spec-only with no Profile v2 MIR model.
- Characterization of trusted `CoreCallOp.scalarClone` on valid singleton
  shared-reference calls (`.ok` return path), null-provenance (`p.allocId =
  none`) and uninitialized-pointee (`loadIndirectV2 = .ok none`) `.undefined`
  faults, and non-primitive/mutability/type-mismatch `.unsupported` checks
  (omitting `loadIndirectV2` `.error` propagation and non-singleton argument
  shapes).
- Shared-reference `&T -> T` Profile v2 MIR model `cloneScalarRefBody`, proving
  valid-entry happy-path operational agreement with `CoreCallOp.scalarClone`
  on `entryMemoryWithCaller` states across primitive scalar types (`bool`,
  `char`, `u8..u128`, `i8..i128`, `usize`, `isize`).
- Zero-`CoreCallOp` by-value MIR models `clonePairBody` and `cloneOptionBody`
  executing directly through Anneal's Profile v2 MIR interpreter.

Gap:
- `cloneScalarRefBody`, `clonePairBody`, and `cloneOptionBody` use synthetic
  `anneal::stdlib_model::clone::*` identities unbridged to captured sysroot
  `core` MIR.
- There is no by-value scalar MIR model; `clonePairBody` and `cloneOptionBody`
  model unsigned integers with by-value signatures rather than Rust's `&self`
  `Clone::clone` ABI, and `loadIndirectV2` fault propagation is omitted.
- Equivalence checks cover valid-entry happy paths rather than all fault
  paths.
-/

/-! ## Pure Specifications & Algebraic Laws -/

/-- Pure specification of `Clone::clone` for value-preserving `Copy` / pure
values. -/
@[expose] def specClone {α : Type} (x : α) : α := x

/-- Pure specification of `Option::<T>::clone`. -/
@[expose] def specOptionClone (opt : Option Val) : Option Val :=
  opt.map specClone

/-- Pure specification of `Clone::clone` on 2-tuples `(T1, T2)`. -/
@[expose] def specPairClone (p : Val × Val) : Val × Val :=
  (specClone p.1, specClone p.2)

/-- Pure specification of `Range::<usize>::clone`. -/
@[expose] def specRangeClone (s e : Nat) : Nat × Nat :=
  (specClone s, specClone e)

/-- `specClone` equals the input value. -/
theorem specClone_eq {α : Type} (x : α) : specClone x = x := rfl

/-- `specClone` is idempotent. -/
theorem specClone_idem {α : Type} (x : α) :
    specClone (specClone x) = specClone x := rfl

/-- `specOptionClone` preserves `none`. -/
theorem specOptionClone_none : specOptionClone none = none := rfl

/-- `specOptionClone` preserves `some v`. -/
theorem specOptionClone_some (v : Val) :
    specOptionClone (some v) = some v := rfl

/-- `specOptionClone` equals the input `Option Val`. -/
theorem specOptionClone_eq (opt : Option Val) :
    specOptionClone opt = opt := by
  cases opt <;> rfl

/-- `specOptionClone` is idempotent. -/
theorem specOptionClone_idem (opt : Option Val) :
    specOptionClone (specOptionClone opt) = specOptionClone opt := by
  rw [specOptionClone_eq, specOptionClone_eq]

/-- `specPairClone` equals the input pair. -/
theorem specPairClone_eq (p : Val × Val) : specPairClone p = p := by
  cases p
  rfl

/-- `specPairClone` is idempotent. -/
theorem specPairClone_idem (p : Val × Val) :
    specPairClone (specPairClone p) = specPairClone p := by
  rw [specPairClone_eq, specPairClone_eq]

/-- `specRangeClone` equals `(s, e)`. -/
theorem specRangeClone_eq (s e : Nat) : specRangeClone s e = (s, e) := rfl

/-! ## Universal Bridges for Trusted `CoreCallOp.scalarClone` -/

/-- Closed primitive type predicate admitted by `CoreCallOp.scalarClone`. -/
@[expose] def isClonePrimitiveTy : MirTy → Bool
  | .bool | .char | .int _ _ => true
  | _ => false

/-- `MirTy.beq` is reflexive on primitive `Clone` types. -/
private theorem isClonePrimitiveTy_mirTy_beq_refl {ty : MirTy}
    (hPrim : isClonePrimitiveTy ty = true) :
    MirTy.beq ty ty = true := by
  cases ty with
  | bool => rfl
  | char => rfl
  | int w s => exact mirTy_int_beq_refl w s
  | _ => cases hPrim

/-- Universal operational bridge for trusted `CoreCallOp.scalarClone`: on any
primitive type `ty` (`.bool`, `.char`, `.int w s`), memory `m`, and valid
provenance-bearing shared reference `p`, `execCoreContractOpInfallible` loads
`v` via `loadIndirectV2` and leaves `m` unchanged. -/
theorem coreCall_scalarClone_eq {m : MemoryState} {ty : MirTy} {p : PtrVal}
    {aid : AllocId} {v : Val}
    (hPrim : isClonePrimitiveTy ty = true)
    (hAid : p.allocId = some aid)
    (hLoad : loadIndirectV2 m ty ⟨aid, p.offsetBytes.toNat⟩ = .ok (some v)) :
    execCoreContractOpInfallible m (.scalarClone ty)
      [(.ref .shared ty, .ptr p)] ty = .ok (v, m) := by
  unfold execCoreContractOpInfallible
  cases ty with
  | bool =>
    dsimp only
    rw [show (!true || !MirTy.bool.beq MirTy.bool || !MirTy.bool.beq MirTy.bool) = false from rfl]
    rw [ite_false_of (fun h => Bool.noConfusion h), hAid]
    dsimp only
    rw [hLoad]
  | char =>
    dsimp only
    rw [show (!true || !MirTy.char.beq MirTy.char || !MirTy.char.beq MirTy.char) = false from rfl]
    rw [ite_false_of (fun h => Bool.noConfusion h), hAid]
    dsimp only
    rw [hLoad]
  | int w s =>
    dsimp only
    rw [mirTy_int_beq_refl w s]
    rw [show (!true || !true || !true) = false from rfl]
    rw [ite_false_of (fun h => Bool.noConfusion h), hAid]
    dsimp only
    rw [hLoad]
  | _ => cases hPrim

/-- `execCoreCallWithMemOutcome` specialization for `CoreCallOp.scalarClone`.
-/
theorem coreCall_scalarClone_outcome_eq {m : MemoryState} {ty : MirTy}
    {p : PtrVal} {aid : AllocId} {v : Val}
    (hPrim : isClonePrimitiveTy ty = true)
    (hAid : p.allocId = some aid)
    (hLoad : loadIndirectV2 m ty ⟨aid, p.offsetBytes.toNat⟩ = .ok (some v)) :
    execCoreCallWithMemOutcome m (.scalarClone ty)
      [(.ref .shared ty, .ptr p)] ty = .ok v m := by
  unfold execCoreCallWithMemOutcome execCoreContractOpOutcome
  dsimp only [CoreCallOutcome.ofExcept]
  rw [coreCall_scalarClone_eq hPrim hAid hLoad]

/-- Specialization of `coreCall_scalarClone_eq` for `bool`. -/
theorem coreCall_scalarClone_bool_eq {m : MemoryState} {p : PtrVal}
    {aid : AllocId} {v : Val}
    (hAid : p.allocId = some aid)
    (hLoad : loadIndirectV2 m .bool ⟨aid, p.offsetBytes.toNat⟩ = .ok (some v)) :
    execCoreContractOpInfallible m (.scalarClone .bool)
      [(.ref .shared .bool, .ptr p)] .bool = .ok (v, m) :=
  coreCall_scalarClone_eq rfl hAid hLoad

/-- Specialization of `coreCall_scalarClone_eq` for `char`. -/
theorem coreCall_scalarClone_char_eq {m : MemoryState} {p : PtrVal}
    {aid : AllocId} {v : Val}
    (hAid : p.allocId = some aid)
    (hLoad : loadIndirectV2 m .char ⟨aid, p.offsetBytes.toNat⟩ = .ok (some v)) :
    execCoreContractOpInfallible m (.scalarClone .char)
      [(.ref .shared .char, .ptr p)] .char = .ok (v, m) :=
  coreCall_scalarClone_eq rfl hAid hLoad

/-- Specialization of `coreCall_scalarClone_eq` for integer width `(w, s)`. -/
theorem coreCall_scalarClone_int_eq {m : MemoryState} {w : IntWidth} {s : Bool}
    {p : PtrVal} {aid : AllocId} {v : Val}
    (hAid : p.allocId = some aid)
    (hLoad : loadIndirectV2 m (.int w s) ⟨aid, p.offsetBytes.toNat⟩ =
      .ok (some v)) :
    execCoreContractOpInfallible m (.scalarClone (.int w s))
      [(.ref .shared (.int w s), .ptr p)] (.int w s) = .ok (v, m) :=
  coreCall_scalarClone_eq rfl hAid hLoad

/-- `CoreCallOp.scalarClone` faults `.undefined` whenever `p.allocId = none`
on a valid primitive shared reference call. -/
theorem coreCall_scalarClone_null_undefined {m : MemoryState} {ty : MirTy}
    {p : PtrVal}
    (hPrim : isClonePrimitiveTy ty = true)
    (hNull : p.allocId = none) :
    execCoreContractOpInfallible m (.scalarClone ty)
      [(.ref .shared ty, .ptr p)] ty = .error .undefined := by
  unfold execCoreContractOpInfallible
  cases ty with
  | bool => dsimp only; rw [hNull]; rfl
  | char => dsimp only; rw [hNull]; rfl
  | int w s =>
    dsimp only
    rw [mirTy_int_beq_refl w s]
    rw [hNull]; rfl
  | _ => cases hPrim

/-- `CoreCallOp.scalarClone` faults `.undefined` whenever the pointee bytes are
uninitialized (`loadIndirectV2 = .ok none`). -/
theorem coreCall_scalarClone_uninit_undefined {m : MemoryState} {ty : MirTy}
    {p : PtrVal} {aid : AllocId}
    (hPrim : isClonePrimitiveTy ty = true)
    (hAid : p.allocId = some aid)
    (hUninit : loadIndirectV2 m ty ⟨aid, p.offsetBytes.toNat⟩ = .ok none) :
    execCoreContractOpInfallible m (.scalarClone ty)
      [(.ref .shared ty, .ptr p)] ty = .error .undefined := by
  unfold execCoreContractOpInfallible
  cases ty with
  | bool => dsimp only; rw [hAid]; dsimp only; rw [hUninit]; rfl
  | char => dsimp only; rw [hAid]; dsimp only; rw [hUninit]; rfl
  | int w s =>
    dsimp only
    rw [mirTy_int_beq_refl w s]
    rw [hAid]; dsimp only; rw [hUninit]; rfl
  | _ => cases hPrim

/-- `CoreCallOp.scalarClone` propagates memory load faults from `loadIndirectV2`
unchanged. -/
theorem coreCall_scalarClone_loadError_eq {m : MemoryState} {ty : MirTy}
    {p : PtrVal} {aid : AllocId} {k : FaultKind}
    (hPrim : isClonePrimitiveTy ty = true)
    (hAid : p.allocId = some aid)
    (hLoadErr : loadIndirectV2 m ty ⟨aid, p.offsetBytes.toNat⟩ = .error k) :
    execCoreContractOpInfallible m (.scalarClone ty)
      [(.ref .shared ty, .ptr p)] ty = .error k := by
  unfold execCoreContractOpInfallible
  cases ty with
  | bool => dsimp only; rw [hAid]; dsimp only; rw [hLoadErr]; rfl
  | char => dsimp only; rw [hAid]; dsimp only; rw [hLoadErr]; rfl
  | int w s =>
    dsimp only
    rw [mirTy_int_beq_refl w s]
    rw [hAid]; dsimp only; rw [hLoadErr]; rfl
  | _ => cases hPrim

/-- `CoreCallOp.scalarClone` fails closed `.unsupported` on non-primitive
types (`isClonePrimitiveTy ty = false`). -/
theorem coreCall_scalarClone_nonPrim_unsupported {m : MemoryState}
    {ty pt dstTy : MirTy} {p : PtrVal}
    (hNotPrim : isClonePrimitiveTy ty = false) :
    execCoreContractOpInfallible m (.scalarClone ty)
      [(.ref .shared pt, .ptr p)] dstTy = .error .unsupported := by
  unfold execCoreContractOpInfallible
  cases ty with
  | bool | char | int _ _ => cases hNotPrim
  | unit | never | ordering | enum _ | array _ _ | tuple _ | ref _ _ | rawPtr _ _
  | slice _ | str | vec _ | box _ | rangeTo _ | rangeFrom _ | range _
  | option _ | struct_ _ _ | recAdt _ _ | recSelf _ | adtEnum _ _
  | nonZero _ _ | float _ | unsupported => rfl

/-- `CoreCallOp.scalarClone` fails closed `.unsupported` on `&mut` receivers.
-/
theorem coreCall_scalarClone_mutRef_unsupported (m : MemoryState)
    (ty pt dstTy : MirTy) (p : PtrVal) :
    execCoreContractOpInfallible m (.scalarClone ty)
      [(.ref .mut pt, .ptr p)] dstTy = .error .unsupported :=
  rfl

/-- `CoreCallOp.scalarClone` fails closed `.unsupported` when the pointee or
destination type differs from `ty`. -/
theorem coreCall_scalarClone_mismatch_unsupported {m : MemoryState}
    {ty pt dstTy : MirTy} {p : PtrVal}
    (hMis : MirTy.beq ty pt = false ∨ MirTy.beq dstTy ty = false) :
    execCoreContractOpInfallible m (.scalarClone ty)
      [(.ref .shared pt, .ptr p)] dstTy = .error .unsupported := by
  unfold execCoreContractOpInfallible
  dsimp only
  cases hMis with
  | inl hPt =>
    cases ty with
    | bool =>
      dsimp only
      rw [show (!MirTy.beq .bool pt) = true from by rw [hPt]; rfl]
      rfl
    | char =>
      dsimp only
      rw [show (!MirTy.beq .char pt) = true from by rw [hPt]; rfl]
      rfl
    | int w s =>
      dsimp only
      rw [show (!MirTy.beq (.int w s) pt) = true from by rw [hPt]; rfl]
      rfl
    | unit | never | ordering | enum _ | array _ _ | tuple _ | ref _ _
    | rawPtr _ _ | slice _ | str | vec _ | box _ | rangeTo _ | rangeFrom _
    | range _ | option _ | struct_ _ _ | recAdt _ _ | recSelf _
    | adtEnum _ _ | nonZero _ _ | float _ | unsupported => rfl
  | inr hDst =>
    cases ty with
    | bool =>
      dsimp only
      rw [show (!MirTy.beq dstTy .bool) = true from by rw [hDst]; rfl]
      cases MirTy.beq .bool pt <;> rfl
    | char =>
      dsimp only
      rw [show (!MirTy.beq dstTy .char) = true from by rw [hDst]; rfl]
      cases MirTy.beq .char pt <;> rfl
    | int w s =>
      dsimp only
      rw [show (!MirTy.beq dstTy (.int w s)) = true from by rw [hDst]; rfl]
      cases MirTy.beq (.int w s) pt <;> rfl
    | unit | never | ordering | enum _ | array _ _ | tuple _ | ref _ _
    | rawPtr _ _ | slice _ | str | vec _ | box _ | rangeTo _ | rangeFrom _
    | range _ | option _ | struct_ _ _ | recAdt _ _ | recSelf _
    | adtEnum _ _ | nonZero _ _ | float _ | unsupported => rfl

/-! ## Pure-MIR `Clone::clone` Models (Zero `CoreCallOp`) -/

/-- Hand-written MIR model `Body` matching the real `fn clone(&self) -> Self`
ABI on any `Copy` primitive `ty` (`.bool`, `.char`, `.int w s`), copying
directly through `Place.deref` without any `CoreCallOp`.
Locals: `_0 : ty`, `_1 : &ty`. -/
@[expose] noncomputable def cloneScalarRefBody (ty : MirTy) : Body :=
  { identity := "anneal::stdlib_model::clone::scalar_ref"
    argumentCount := 1
    isUnsafe := false
    isExternal := false
    abi := .rust
    locals := [ty, .ref .shared ty]
    basicBlocks := [
      -- bb0: _0 = copy (*_1); return
      { statements := [
          .assign ⟨0, []⟩ (.use (.copy ⟨1, [.deref]⟩))
        ]
        terminator := .return_ }
    ] }

/-- Hand-written by-value MIR model `Body` for `Pair<T1, T2>::clone`.
Locals: `_0 : (t1, t2)`, `_1 : (t1, t2)`, `_2 : t1`, `_3 : t2`. -/
@[expose] noncomputable def clonePairBody (t1 t2 : MirTy) : Body :=
  { identity := "anneal::stdlib_model::clone::pair"
    argumentCount := 1
    isUnsafe := false
    isExternal := false
    abi := .rust
    locals := [.tuple [t1, t2], .tuple [t1, t2], t1, t2]
    basicBlocks := [
      -- bb0: _2 = copy (_1.0); _3 = copy (_1.1); _0 = (_2, _3); return
      { statements := [
          .assign ⟨2, []⟩ (.use (.copy ⟨1, [.field 0 t1]⟩)),
          .assign ⟨3, []⟩ (.use (.copy ⟨1, [.field 1 t2]⟩)),
          .assign ⟨0, []⟩ (.aggregateTuple [.copy ⟨2, []⟩, .copy ⟨3, []⟩])
        ]
        terminator := .return_ }
    ] }

/-- Hand-written by-value MIR model `Body` for `Option::<inner>::clone`.
Locals: `_0 : Option<inner>`, `_1 : Option<inner>`, `_2 : isize`,
`_3 : inner`. -/
@[expose] noncomputable def cloneOptionBody (inner : MirTy) : Body :=
  { identity := "anneal::stdlib_model::clone::option"
    argumentCount := 1
    isUnsafe := false
    isExternal := false
    abi := .rust
    locals := [.option inner, .option inner, .int .isize true, inner]
    basicBlocks := [
      -- bb0: _2 = discriminant(_1); switchInt(_2) [1: bb1, otherwise: bb2]
      { statements := [
          .assign ⟨2, []⟩ (.discriminant ⟨1, []⟩)
        ]
        terminator := .switchInt (.copy ⟨2, []⟩)
          { branches := [(1, 1)], otherwise := 2 } },
      -- bb1 (Some): _3 = copy (_1 as Some).0; _0 = Some(copy _3); return
      { statements := [
          .assign ⟨3, []⟩ (.use (.copy ⟨1, [.downcast 1, .field 0 inner]⟩)),
          .assign ⟨0, []⟩ (.aggregateOption 1 inner (some (.copy ⟨3, []⟩)))
        ]
        terminator := .return_ },
      -- bb2 (None): _0 = Option::None; return
      { statements := [
          .assign ⟨0, []⟩ (.aggregateOption 0 inner none)
        ]
        terminator := .return_ }
    ] }

private theorem cloneScalarRef_localTy_supported {ty : MirTy}
    (hPrim : isClonePrimitiveTy ty = true) :
    isSupportedV2LocalTy ty = true := by
  cases ty with
  | bool => rfl
  | char => rfl
  | int w s => cases w <;> rfl
  | _ => cases hPrim

private theorem cloneScalarRef_refTy_supported {ty : MirTy}
    (hPrim : isClonePrimitiveTy ty = true) :
    isSupportedV2LocalTy (.ref .shared ty) = true := by
  cases ty with
  | bool => rfl
  | char => rfl
  | int w s => cases w <;> cases s <;> rfl
  | _ => cases hPrim

private theorem cloneScalarRef_noRaw {ty : MirTy}
    (hPrim : isClonePrimitiveTy ty = true) :
    tyHasRawPtrV2 ty = false := by
  cases ty with
  | bool => rfl
  | char => rfl
  | int w s => cases w <;> rfl
  | _ => cases hPrim

private theorem cloneScalarRef_not_unsized {ty : MirTy}
    (hPrim : isClonePrimitiveTy ty = true) :
    isUnsizedTy ty = false := by
  cases ty with
  | bool => rfl
  | char => rfl
  | int w s => cases w <;> rfl
  | _ => cases hPrim

private theorem cloneScalarRef_layout_some {ty : MirTy}
    (hPrim : isClonePrimitiveTy ty = true) :
    ∃ lay, layoutOfTyV2 ty = some lay := by
  cases ty with
  | bool => exact ⟨_, rfl⟩
  | char => exact ⟨_, rfl⟩
  | int w s => cases w <;> exact ⟨_, rfl⟩
  | _ => cases hPrim

private theorem cloneScalarRef_refsStay {cm : CallerMemory} {ty : MirTy} {v : Val}
    (hPrim : isClonePrimitiveTy ty = true) :
    refsStayInCallerMem cm ty v = true := by
  cases ty with
  | bool => cases v <;> rfl
  | char => cases v <;> rfl
  | int w s => cases v <;> rfl
  | _ => cases hPrim

private theorem cloneScalarRef_refsValid {mem : MemoryState} {ty : MirTy}
    {v : Val} (hPrim : isClonePrimitiveTy ty = true) :
    refsValidInMem mem ty v = true := by
  cases ty with
  | bool => cases v <;> rfl
  | char => cases v <;> rfl
  | int w s => cases v <;> rfl
  | _ => cases hPrim

private theorem cloneScalarRef_spansDisj {mem : MemoryState} {ty : MirTy}
    {v : Val} (hPrim : isClonePrimitiveTy ty = true) :
    spansPairwiseDisjoint (valueAccessSpans mem ty v) = true := by
  cases ty with
  | bool => unfold valueAccessSpans refAccessSpans; cases v <;> rfl
  | char => unfold valueAccessSpans refAccessSpans; cases v <;> rfl
  | int w s => unfold valueAccessSpans refAccessSpans; cases v <;> rfl
  | _ => cases hPrim

private theorem evalRvalueV2_cloneScalarRef_ok {ty : MirTy}
    {locals : List LocalSlot} {mem : MemoryState} {pv : PtrVal} {aid : AllocId}
    {v : Val}
    (hPrim : isClonePrimitiveTy ty = true)
    (hSlot : Trusted.MirSemantics.getElem? locals 1 =
      some (.immediate (some (.ptr pv))))
    (hAid : pv.allocId = some aid)
    (hLoad : loadIndirectV2 mem ty ⟨aid, pv.offsetBytes.toNat⟩ =
      .ok (some v)) :
    evalRvalueV2 [ty, .ref .shared ty] locals mem ty
        (.use (.copy ⟨1, [.deref]⟩)) =
      .ok (v, locals, mem) := by
  let ⟨lay, hLay⟩ := cloneScalarRef_layout_some hPrim
  have hUnsized : isUnsizedTy ty = false := cloneScalarRef_not_unsized hPrim
  have hRefl : MirTy.beq ty ty = true := isClonePrimitiveTy_mirTy_beq_refl hPrim
  have hRead : readPlaceV2 [ty, .ref .shared ty] locals mem false
      ⟨1, [.deref]⟩ = .ok (ty, some v, locals, mem) := by
    unfold readPlaceV2
    dsimp only [Trusted.MirSemantics.getElem?, List.isEmpty, Bool.not_false]
    rw [hSlot]
    dsimp only
    rw [hUnsized]
    rw [ite_false_of (fun h => Bool.noConfusion h)]
    rw [hLay]
    dsimp only
    rw [hAid]
    dsimp only
    rw [hLoad]
    cases ty with
    | bool => rfl
    | char => rfl
    | int w s => rfl
    | _ => cases hPrim
  have hOp : evalOperandToSlotV2 [ty, .ref .shared ty] locals mem
      (.copy ⟨1, [.deref]⟩) = .ok (ty, some v, locals, mem) := by
    unfold evalOperandToSlotV2
    exact hRead
  exact stdlib_evalRvalueV2_use_ok hOp hRefl

/-- Universal execution theorem for `cloneScalarRefBody ty` across every
primitive `Copy` type (`bool`, `char`, integers): on any valid caller memory
`cm` containing a valid `&ty` reference pointing to initialized `v`,
`cloneScalarRefBody` returns the exact value `CoreCallOp.scalarClone` produces
and preserves caller memory. -/
theorem cloneScalarRef_exec {ty : MirTy} (cm : CallerMemory) (pv : PtrVal)
    {aid : AllocId} {v : Val}
    (hPrim : isClonePrimitiveTy ty = true)
    (hCM : validCallerMemory cm = true)
    (hPtrW : pv.width = .isize)
    (hRef : refsValidInMem (entryMemoryWithCaller cm) (.ref .shared ty)
      (.ptr pv) = true)
    (hAid : pv.allocId = some aid)
    (hLoad : loadIndirectV2 (entryMemoryWithCaller cm) ty
      ⟨aid, pv.offsetBytes.toNat⟩ = .ok (some v))
    (hChk : checkValV2 v ty = true) :
    PureStdlibResultV2 (cloneScalarRefBody ty)
      { args := [.ptr pv], callerMem := cm } v ∧
    execCoreContractOpInfallible (entryMemoryWithCaller cm) (.scalarClone ty)
      [(.ref .shared ty, .ptr pv)] ty =
      .ok (v, entryMemoryWithCaller cm) := by
  have hSupTy : isSupportedV2LocalTy ty = true :=
    cloneScalarRef_localTy_supported hPrim
  have hSupRef : isSupportedV2LocalTy (.ref .shared ty) = true :=
    cloneScalarRef_refTy_supported hPrim
  have hAllLocs : (cloneScalarRefBody ty).locals.all isSupportedV2LocalTy = true := by
    change isSupportedV2LocalTy ty &&
      (isSupportedV2LocalTy (.ref .shared ty) && true) = true
    rw [hSupTy, hSupRef]; rfl
  have hChkPtr : checkArgsMatchV2 [.ptr pv] [.ref .shared ty] = true := by
    unfold checkArgsMatchV2
    change checkValV2 (.ptr pv) (.ref .shared ty) && true = true
    have hCv2 : checkValV2 (.ptr pv) (.ref .shared ty) = true := by
      unfold checkValV2
      rw [cloneScalarRef_not_unsized hPrim, hPtrW]
      rfl
    rw [hCv2]; rfl
  have hRefs : refsValidInMemList (entryMemoryWithCaller cm) [.ref .shared ty]
      [.ptr pv] = true := by
    change refsValidInMem (entryMemoryWithCaller cm) (.ref .shared ty)
      (.ptr pv) && true = true
    rw [hRef]; rfl
  have hDisj : spansPairwiseDisjoint (valueAccessSpansList
      (entryMemoryWithCaller cm) [.ref .shared ty] [.ptr pv]) = true := by
    cases hAidPv : pv.allocId with
    | none => rw [hAidPv] at hAid; cases hAid
    | some _ =>
      cases ty with
      | bool => unfold valueAccessSpansList refAccessSpansList refAccessSpans; rw [hAidPv]; rfl
      | char => unfold valueAccessSpansList refAccessSpansList refAccessSpans; rw [hAidPv]; rfl
      | int w s =>
        cases w <;> (unfold valueAccessSpansList refAccessSpansList refAccessSpans; rw [hAidPv]; rfl)
      | _ => cases hPrim
  have hNoRawArgs : tyListHasRawPtrV2 [.ref .shared ty] = false := by
    cases ty with
    | bool => rfl
    | char => rfl
    | int w s => rfl
    | _ => cases hPrim
  have hNoRawRet : tyHasRawPtrV2 ty = false := cloneScalarRef_noRaw hPrim
  have hInit : initStateV2 (stdlibProg (cloneScalarRefBody ty))
      { args := [.ptr pv], callerMem := cm } =
      .ok (stdlibState cm 0 0
        [.immediate none, .immediate (some (.ptr pv))]) :=
    stdlib_init_ok hCM rfl rfl rfl rfl rfl rfl hAllLocs hChkPtr hRefs hDisj
      hNoRawArgs rfl (by cases ty with | bool => rfl | char => rfl | int w s => rfl | _ => cases hPrim)
  have hExec : PureStdlibResultV2 (cloneScalarRefBody ty)
      { args := [.ptr pv], callerMem := cm } v := by
    apply pureStdlibResultV2_of_runs hInit
    apply runsV2_step (s' := stdlibState cm 0 1
      [.immediate (some v), .immediate (some (.ptr pv))])
    · exact stdlib_assign_local_ok rfl rfl rfl
        (evalRvalueV2_cloneScalarRef_ok hPrim rfl hAid hLoad)
        (stdlib_writePlaceDestV2_local_imm hChk rfl rfl)
        (by cases ty with | bool => rfl | char => rfl | int w s => rfl | _ => cases hPrim)
    apply runsV2_done (out := .returned ⟨v, cm⟩)
    · exact stdlib_return_ok hCM rfl rfl rfl rfl rfl rfl rfl
        (cloneScalarRef_refsStay hPrim) (cloneScalarRef_refsValid hPrim)
        (cloneScalarRef_spansDisj hPrim) hNoRawRet
    · rfl
  exact ⟨hExec, coreCall_scalarClone_eq hPrim hAid hLoad⟩

/-- `Option::<uN>::clone` executes cleanly in Profile v2, preserves caller
memory, and returns `.optionVal (specOptionClone optV)`. -/
theorem cloneOption_exec_uint (w : IntWidth) (cm : CallerMemory)
    (optV : Option Val)
    (hCM : validCallerMemory cm = true)
    (hChkOpt : checkValV2 (.optionVal optV) (.option (.int w false)) = true) :
    PureStdlibResultV2 (cloneOptionBody (.int w false))
      { args := [.optionVal optV], callerMem := cm }
      (.optionVal (specOptionClone optV)) := by
  have hRefs : refsValidInMemList (entryMemoryWithCaller cm)
      [.option (.int w false)] [.optionVal optV] = true := by
    cases optV with
    | none => cases w <;> rfl
    | some v =>
      let ⟨sv, hvEq, _⟩ := checkValV2_int_is_scalar hChkOpt
      subst hvEq
      cases w <;> rfl
  have hSpans : spansPairwiseDisjoint (valueAccessSpansList
      (entryMemoryWithCaller cm)
      [.option (.int w false)] [.optionVal optV]) = true := by
    cases optV with
    | none => cases w <;> rfl
    | some v =>
      let ⟨sv, hvEq, _⟩ := checkValV2_int_is_scalar hChkOpt
      subst hvEq
      cases w <;> rfl
  have hChkArgs : checkArgsMatchV2 [.optionVal optV]
      [.option (.int w false)] = true := by
    unfold checkArgsMatchV2
    rw [hChkOpt]
    rfl
  have hInit : initStateV2 (stdlibProg (cloneOptionBody (.int w false)))
      { args := [.optionVal optV], callerMem := cm } =
      .ok (stdlibState cm 0 0
        [.immediate none, .immediate (some (.optionVal optV)),
         .immediate none, .immediate none]) :=
    stdlib_init_ok hCM
      (by cases w <;> rfl) (by cases w <;> rfl) (by cases w <;> rfl)
      (by cases w <;> rfl) (by cases w <;> rfl) (by cases w <;> rfl)
      (by cases w <;> rfl) hChkArgs hRefs hSpans
      (by cases w <;> rfl) (by cases w <;> rfl) (by cases w <;> rfl)
  apply pureStdlibResultV2_of_runs hInit
  cases optV with
  | none =>
    apply runsV2_step (s' := stdlibState cm 0 1
      [.immediate none, .immediate (some (.optionVal none)),
       .immediate (some (.scalar ⟨.isize, true, 0⟩)), .immediate none])
    · exact stdlib_assign_local_ok rfl rfl rfl rfl rfl rfl
    apply runsV2_step (s' := stdlibState cm 2 0
      [.immediate none, .immediate (some (.optionVal none)),
       .immediate (some (.scalar ⟨.isize, true, 0⟩)), .immediate none])
    · exact stdlib_switchInt_scalar_ok rfl rfl rfl rfl rfl rfl
    apply runsV2_step (s' := stdlibState cm 2 1
      [.immediate (some (.optionVal none)),
       .immediate (some (.optionVal none)),
       .immediate (some (.scalar ⟨.isize, true, 0⟩)), .immediate none])
    · have hRvNone : evalRvalueV2 (cloneOptionBody (.int w false)).locals
          [.immediate none, .immediate (some (.optionVal none)),
           .immediate (some (.scalar ⟨.isize, true, 0⟩)), .immediate none]
          (entryMemoryWithCaller cm) (.option (.int w false))
          (.aggregateOption 0 (.int w false) none) =
          .ok (.optionVal none,
            [.immediate none, .immediate (some (.optionVal none)),
             .immediate (some (.scalar ⟨.isize, true, 0⟩)), .immediate none],
            entryMemoryWithCaller cm) :=
        stdlib_evalRvalueV2_aggregateOption_none_ok
          (by unfold MirTy.beq; exact mirTy_beq_refl (.int w false))
      exact stdlib_assign_local_ok rfl rfl rfl hRvNone
        (stdlib_writePlaceDestV2_local_imm (by cases w <;> rfl) rfl rfl) rfl
    apply runsV2_done (out := .returned ⟨.optionVal none, cm⟩)
    · exact stdlib_return_ok hCM rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
        (by cases w <;> rfl)
    · rfl
  | some v =>
    let ⟨sv, hvEq, hChkSv⟩ := checkValV2_int_is_scalar hChkOpt
    subst hvEq
    apply runsV2_step (s' := stdlibState cm 0 1
      [.immediate none, .immediate (some (.optionVal (some (.scalar sv)))),
       .immediate (some (.scalar ⟨.isize, true, BitVec.ofNat 128 1⟩)),
       .immediate none])
    · refine stdlib_assign_local_ok rfl rfl rfl rfl ?_ rfl
      unfold writePlaceDestV2; dsimp only; rw [checkValV2_isize_one]; rfl
    apply runsV2_step (s' := stdlibState cm 1 0
      [.immediate none, .immediate (some (.optionVal (some (.scalar sv)))),
       .immediate (some (.scalar ⟨.isize, true, BitVec.ofNat 128 1⟩)),
       .immediate none])
    · exact stdlib_switchInt_scalar_ok rfl rfl rfl rfl rfl
        (evalSwitchBranches_isize_one 1 2)
    apply runsV2_step (s' := stdlibState cm 1 1
      [.immediate none, .immediate (some (.optionVal (some (.scalar sv)))),
       .immediate (some (.scalar ⟨.isize, true, BitVec.ofNat 128 1⟩)),
       .immediate (some (.scalar sv))])
    · have hOp : evalOperandToSlotV2
          (cloneOptionBody (.int w false)).locals
          [.immediate none,
           .immediate (some (.optionVal (some (.scalar sv)))),
           .immediate (some (.scalar ⟨.isize, true, BitVec.ofNat 128 1⟩)),
           .immediate none]
          (entryMemoryWithCaller cm)
          (.copy ⟨1, [.downcast 1, .field 0 (.int w false)]⟩) =
          .ok (.int w false, some (.scalar sv),
            [.immediate none,
             .immediate (some (.optionVal (some (.scalar sv)))),
             .immediate (some (.scalar ⟨.isize, true, BitVec.ofNat 128 1⟩)),
             .immediate none],
            entryMemoryWithCaller cm) := by
        cases w <;> rfl
      have hRv3 : evalRvalueV2 (cloneOptionBody (.int w false)).locals
          [.immediate none,
           .immediate (some (.optionVal (some (.scalar sv)))),
           .immediate (some (.scalar ⟨.isize, true, BitVec.ofNat 128 1⟩)),
           .immediate none]
          (entryMemoryWithCaller cm) (.int w false)
          (.use (.copy ⟨1, [.downcast 1, .field 0 (.int w false)]⟩)) =
          .ok (.scalar sv,
            [.immediate none,
             .immediate (some (.optionVal (some (.scalar sv)))),
             .immediate (some (.scalar ⟨.isize, true, BitVec.ofNat 128 1⟩)),
             .immediate none],
            entryMemoryWithCaller cm) :=
        stdlib_evalRvalueV2_use_ok hOp (mirTy_int_beq_refl w false)
      exact stdlib_assign_local_ok rfl rfl rfl hRv3
        (stdlib_writePlaceDestV2_local_imm hChkSv rfl rfl) rfl
    apply runsV2_step (s' := stdlibState cm 1 2
      [.immediate (some (.optionVal (some (.scalar sv)))),
       .immediate (some (.optionVal (some (.scalar sv)))),
       .immediate (some (.scalar ⟨.isize, true, BitVec.ofNat 128 1⟩)),
       .immediate (some (.scalar sv))])
    · have hOp3 : evalOperandToSlotV2 (cloneOptionBody (.int w false)).locals
          [.immediate none,
           .immediate (some (.optionVal (some (.scalar sv)))),
           .immediate (some (.scalar ⟨.isize, true, BitVec.ofNat 128 1⟩)),
           .immediate (some (.scalar sv))]
          (entryMemoryWithCaller cm) (.copy ⟨3, []⟩) =
          .ok (.int w false, some (.scalar sv),
            [.immediate none,
             .immediate (some (.optionVal (some (.scalar sv)))),
             .immediate (some (.scalar ⟨.isize, true, BitVec.ofNat 128 1⟩)),
             .immediate (some (.scalar sv))],
            entryMemoryWithCaller cm) := by
        unfold evalOperandToSlotV2 readPlaceV2
        have hNotSupp : (!isSupportedV2LocalTy (.int w false)) = false := by
          cases w <;> rfl
        change (if (!isSupportedV2LocalTy (MirTy.int w false)) = true then
            Except.error FaultKind.unsupported
          else Except.ok (MirTy.int w false, some (Val.scalar sv),
            [LocalSlot.immediate none,
             LocalSlot.immediate (some (Val.optionVal (some (Val.scalar sv)))),
             LocalSlot.immediate
               (some (Val.scalar ⟨IntWidth.isize, true, BitVec.ofNat 128 1⟩)),
             LocalSlot.immediate (some (Val.scalar sv))],
            entryMemoryWithCaller cm)) = _
        rw [hNotSupp, ite_false_of (fun hc => by cases hc)]
      have hRvAgg : evalRvalueV2 (cloneOptionBody (.int w false)).locals
          [.immediate none,
           .immediate (some (.optionVal (some (.scalar sv)))),
           .immediate (some (.scalar ⟨.isize, true, BitVec.ofNat 128 1⟩)),
           .immediate (some (.scalar sv))]
          (entryMemoryWithCaller cm) (.option (.int w false))
          (.aggregateOption 1 (.int w false) (some (.copy ⟨3, []⟩))) =
          .ok (.optionVal (some (.scalar sv)),
            [.immediate none,
             .immediate (some (.optionVal (some (.scalar sv)))),
             .immediate (some (.scalar ⟨.isize, true, BitVec.ofNat 128 1⟩)),
             .immediate (some (.scalar sv))],
            entryMemoryWithCaller cm) :=
        stdlib_evalRvalueV2_aggregateOption_some_ok
          (by unfold MirTy.beq; exact mirTy_int_beq_refl w false)
          hOp3
          (mirTy_int_beq_refl w false) hChkSv
      exact stdlib_assign_local_ok rfl rfl rfl hRvAgg
        (stdlib_writePlaceDestV2_local_imm (checkValV2_option_some hChkSv)
          rfl rfl)
        rfl
    apply runsV2_done (out := .returned ⟨.optionVal (some (.scalar sv)), cm⟩)
    · exact stdlib_return_ok hCM rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
        (by cases w <;> rfl)
    · rfl

/-- `(uN, uM)::clone` executes cleanly in Profile v2, preserves caller memory,
and returns `.tuple [.scalar a, .scalar b]` matching `specPairClone`. -/
theorem clonePair_exec_uint (w1 w2 : IntWidth) (cm : CallerMemory)
    (a b : ScalarVal)
    (hCM : validCallerMemory cm = true)
    (hA : checkVal (.scalar a) (.int w1 false) = true)
    (hB : checkVal (.scalar b) (.int w2 false) = true) :
    PureStdlibResultV2 (clonePairBody (.int w1 false) (.int w2 false))
      { args := [.tuple [.scalar a, .scalar b]], callerMem := cm }
      (.tuple [(specPairClone (.scalar a, .scalar b)).1,
               (specPairClone (.scalar a, .scalar b)).2]) := by
  have hChkArgs : checkArgsMatchV2 [.tuple [.scalar a, .scalar b]]
      [.tuple [.int w1 false, .int w2 false]] = true := by
    unfold checkArgsMatchV2
    rw [checkValV2_tuple2 (v1 := .scalar a) (v2 := .scalar b)
      (t1 := .int w1 false) (t2 := .int w2 false) hA hB]
    rfl
  have hInit : initStateV2
      (stdlibProg (clonePairBody (.int w1 false) (.int w2 false)))
      { args := [.tuple [.scalar a, .scalar b]], callerMem := cm } =
      .ok (stdlibState cm 0 0
        [.immediate none, .immediate (some (.tuple [.scalar a, .scalar b])),
         .immediate none, .immediate none]) :=
    stdlib_init_ok hCM rfl rfl rfl rfl rfl rfl
      (by cases w1 <;> cases w2 <;> rfl) hChkArgs
      (by cases w1 <;> cases w2 <;> rfl)
      (by cases w1 <;> cases w2 <;> rfl)
      (by cases w1 <;> cases w2 <;> rfl) rfl rfl
  apply pureStdlibResultV2_of_runs hInit
  have hProj1 : projectValFieldV2 (.tuple [.int w1 false, .int w2 false])
      (.tuple [.scalar a, .scalar b]) [.field 0 (.int w1 false)] =
      .ok (.int w1 false, .scalar a) :=
    stdlib_projectValFieldV2_tuple2_fst (mirTy_int_beq_refl w1 false)
  have hProj2 : projectValFieldV2 (.tuple [.int w1 false, .int w2 false])
      (.tuple [.scalar a, .scalar b]) [.field 1 (.int w2 false)] =
      .ok (.int w2 false, .scalar b) := by
    have hOne : projectOneElemV2 (.tuple [.int w1 false, .int w2 false])
        (.tuple [.scalar a, .scalar b]) (.field 1 (.int w2 false)) =
        (if (!MirTy.beq (.int w2 false) (.int w2 false)) = true then
          Except.error FaultKind.unsupported
         else Except.ok (.int w2 false, .scalar b)) := rfl
    have hNot : (!MirTy.beq (.int w2 false) (.int w2 false)) = false := by
      rw [mirTy_int_beq_refl w2 false]; rfl
    unfold projectValFieldV2
    rw [hOne, hNot, ite_false_of (fun hc => by cases hc)]
    rfl
  apply runsV2_step (s' := stdlibState cm 0 1
    [.immediate none, .immediate (some (.tuple [.scalar a, .scalar b])),
     .immediate (some (.scalar a)), .immediate none])
  · exact stdlib_assign_local_ok rfl rfl rfl
      (stdlib_evalRvalueV2_use_ok
        (stdlib_evalOperandToSlotV2_copy_field rfl rfl hProj1)
        (mirTy_int_beq_refl w1 false))
      (stdlib_writePlaceDestV2_local_imm hA rfl rfl)
      (by cases w1 <;> cases w2 <;> rfl)
  apply runsV2_step (s' := stdlibState cm 0 2
    [.immediate none, .immediate (some (.tuple [.scalar a, .scalar b])),
     .immediate (some (.scalar a)), .immediate (some (.scalar b))])
  · exact stdlib_assign_local_ok rfl rfl rfl
      (stdlib_evalRvalueV2_use_ok
        (stdlib_evalOperandToSlotV2_copy_field rfl rfl hProj2)
        (mirTy_int_beq_refl w2 false))
      (stdlib_writePlaceDestV2_local_imm hB rfl rfl)
      (by cases w1 <;> cases w2 <;> rfl)
  have hAgg : evalRvalueV2
      (clonePairBody (.int w1 false) (.int w2 false)).locals
      [.immediate none, .immediate (some (.tuple [.scalar a, .scalar b])),
       .immediate (some (.scalar a)), .immediate (some (.scalar b))]
      (entryMemoryWithCaller cm) (.tuple [.int w1 false, .int w2 false])
      (.aggregateTuple [.copy ⟨2, []⟩, .copy ⟨3, []⟩]) =
      .ok (.tuple [.scalar a, .scalar b],
        [.immediate none, .immediate (some (.tuple [.scalar a, .scalar b])),
         .immediate (some (.scalar a)), .immediate (some (.scalar b))],
        entryMemoryWithCaller cm) := by
    cases w1 <;> cases w2 <;> (
      change (if (!((checkVal (.scalar a) (.int _ false) &&
          (checkVal (.scalar b) (.int _ false) && true)))) = true then
        Except.error FaultKind.unsupported
        else Except.ok (Val.tuple [.scalar a, .scalar b], _, _)) = _
      rw [hA, hB]; rfl)
  apply runsV2_step (s' := stdlibState cm 0 3
    [.immediate (some (.tuple [.scalar a, .scalar b])),
     .immediate (some (.tuple [.scalar a, .scalar b])),
     .immediate (some (.scalar a)), .immediate (some (.scalar b))])
  · exact stdlib_assign_local_ok rfl rfl rfl hAgg
      (stdlib_writePlaceDestV2_local_imm (checkValV2_tuple2 hA hB) rfl rfl)
      (by cases w1 <;> cases w2 <;> rfl)
  apply runsV2_done (out := .returned ⟨.tuple [.scalar a, .scalar b], cm⟩)
  · exact stdlib_return_ok hCM rfl rfl rfl rfl rfl rfl rfl rfl
      (by cases w1 <;> cases w2 <;> rfl)
      (by cases w1 <;> cases w2 <;> rfl)
      (by cases w1 <;> cases w2 <;> rfl)
  · rfl

end Anneal.Stdlib.Clone

end
