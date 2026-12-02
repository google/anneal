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

public section

/-!
# Memory-Aware Symbolic Execution for Profile v2 (`MemAndSwitch`)

`Anneal.MirSymExec.V2` handles pure functions of entry arguments. This module
extends symbolic execution to bodies that read caller memory (including `&&T`
and raw pointers), build ranges, call read-only slice ops (`slice::len`,
`slice::is_empty`, unchecked indexing/subslicing), inspect enum discriminants,
and branch via `switchInt`, without modifying `V2.lean`.

Four orthogonal components:
1. **Guards** (`guardB`, `guardOk`, `guardSome`, `guardStep`, `guardCore`):
   recursor-form checks reducing away when their scrutinee evaluates.
2. **Memory expressions** (`SymExprV2`): embeds `SymValV2` (`eval_pure` is
   `rfl`), adds pointer loads (`.load`), and covers read-only slice calls.
3. **Guarded step function** (`symStepV2`, `symStepsV2`, `symRunV2`): handles
   local assigns, reborrows, retags, single-deref reads, non-offset binops,
   `return`, `switchInt`, and read-only slice calls, falling back to the
   trusted evaluator on indirect locals, ZST derefs, and unsupported forms.
4. **Whole-body combinators** (`symStepsV2_sound`, `symRunV2_exec`,
   `symBodyReturnsV2`, `symBodyConstV2`, `symBodyUnitV2`, `symBodyExprV2`,
   `symBodySliceRefIdV2_exec`): supports block chunking and linear-size proof
   terms via `rebuildStateV2`.
-/

namespace Anneal.MirSymExec.V2

open Trusted.MirAst Trusted.MirSemantics Anneal.MirWp Anneal.InitLemmas

/-! ## 1. Guards -/

/-- Check `b` passes and `P` holds. -/
@[expose] def guardB (b : Bool) (P : Prop) : Prop := @Bool.rec (fun _ => Prop) False P b

theorem guardB_intro {b : Bool} {P : Prop} (hb : b = true) (hp : P) :
    @Bool.rec (fun _ => Prop) False P b := by subst hb; exact hp

theorem guardB_elim {b : Bool} {P : Prop} (h : guardB b P) : b = true ∧ P := by
  cases b with | true => exact ⟨rfl, h⟩ | false => exact False.elim h

/-- Evaluation `r` yields `.ok a` and `K a` holds. -/
@[expose] def guardOk {ε α : Type} (r : Except ε α) (K : α → Prop) : Prop :=
  @Except.rec ε α (fun _ => Prop) (fun _ => False) K r

theorem guardOk_intro {ε α : Type} {r : Except ε α} {K : α → Prop} {a : α}
    (hr : r = .ok a) (hk : K a) : @Except.rec ε α (fun _ => Prop) (fun _ => False) K r := by
  subst hr; exact hk

theorem guardOk_elim {ε α : Type} {r : Except ε α} {K : α → Prop}
    (h : guardOk r K) : ∃ a, r = .ok a ∧ K a := by
  cases r with | ok a => exact ⟨a, rfl, h⟩ | error _ => exact False.elim h

/-- Lookup `o` yields `some a` and `K a` holds. -/
@[expose] def guardSome {α : Type} (o : Option α) (K : α → Prop) : Prop :=
  @Option.rec α (fun _ => Prop) False K o

theorem guardSome_intro {α : Type} {o : Option α} {K : α → Prop} {a : α}
    (ho : o = some a) (hk : K a) : @Option.rec α (fun _ => Prop) False K o := by
  subst ho; exact hk

theorem guardSome_elim {α : Type} {o : Option α} {K : α → Prop}
    (h : guardSome o K) : ∃ a, o = some a ∧ K a := by
  cases o with | some a => exact ⟨a, rfl, h⟩ | none => exact False.elim h

/-- Step result `r` does not fault: `.step s'` satisfies `next` or `.done out`
satisfies `post`. -/
@[expose] def guardStep (r : StepResult State TerminalOut)
    (next : State → Prop) (post : TerminalOut → Prop) : Prop :=
  @StepResult.rec State TerminalOut (fun _ => Prop) next post (fun _ => False) r

theorem guardStep_step {r : StepResult State TerminalOut} {next : State → Prop}
    {post : TerminalOut → Prop} {s' : State} (hr : r = .step s') (hn : next s') :
    @StepResult.rec State TerminalOut (fun _ => Prop) next post (fun _ => False) r := by
  subst hr; exact hn

theorem guardStep_done {r : StepResult State TerminalOut} {next : State → Prop}
    {post : TerminalOut → Prop} {out : TerminalOut} (hr : r = .done out) (hp : post out) :
    @StepResult.rec State TerminalOut (fun _ => Prop) next post (fun _ => False) r := by
  subst hr; exact hp

theorem guardStep_elim {r : StepResult State TerminalOut} {next : State → Prop}
    {post : TerminalOut → Prop} (h : guardStep r next post) :
    (∃ s', r = .step s' ∧ next s') ∨ (∃ out, r = .done out ∧ post out) := by
  cases r with
  | step s' => exact .inl ⟨s', rfl, h⟩
  | done out => exact .inr ⟨out, rfl, h⟩
  | fault _ => exact False.elim h

/-- Core-call outcome `r` returns `.ok v m` (not panic/fault) and `K v m`. -/
@[expose] def guardCore (r : CoreCallOutcome) (K : Val → MemoryState → Prop) : Prop :=
  @CoreCallOutcome.rec (fun _ => Prop) K False (fun _ => False) r

theorem guardCore_intro {r : CoreCallOutcome} {K : Val → MemoryState → Prop}
    {v : Val} {m : MemoryState} (hr : r = .ok v m) (hk : K v m) :
    @CoreCallOutcome.rec (fun _ => Prop) K False (fun _ => False) r := by subst hr; exact hk

theorem guardCore_elim {r : CoreCallOutcome} {K : Val → MemoryState → Prop}
    (h : guardCore r K) : ∃ v m, r = .ok v m ∧ K v m := by
  cases r with | ok v m => exact ⟨v, m, rfl, h⟩ | panicked | fault _ => exact False.elim h

/-! ## 2. Memory-Aware Expressions (`SymExprV2`) -/

/-- Expressions over entry arguments and memory: `pure` embeds `SymValV2`,
`load` reads through a pointer, and `coreCall` evaluates read-only slice ops. -/
inductive SymExprV2 where
  | pure (sv : SymValV2)
  | load (pointee : MirTy) (ptr : SymValV2)
  | coreCall (op : CoreCallOp) (args : List (MirTy × SymValV2)) (dstTy : MirTy)

inductive ReadOnlySliceKind where | coreCallOp | isEmpty (elem : MirTy)

inductive MirTyHead where
  | ref (m : Mutability) (pt : MirTy) | rawPtr (m : Mutability) (pt : MirTy)
  | slice (elem : MirTy) | enum (ety : EnumTy)

inductive ValPtrKind where | ptr (pv : PtrVal) | slicePtr (p : PtrVal) (len : UInt64)

@[expose] def mirTyHead? : MirTy → Option MirTyHead
  | .ref m pt => some (.ref m pt)
  | .rawPtr m pt => some (.rawPtr m pt)
  | .slice e => some (.slice e)
  | .enum ety => some (.enum ety)
  | .bool | .int _ _ | .unit | .never | .char | .ordering | .tuple _ | .str
  | .array _ _ | .vec _ | .box _ | .rangeTo _ | .rangeFrom _ | .range _ | .option _
  | .struct_ _ _ | .recAdt _ _ | .recSelf _ | .unsupported => none

@[expose] def valPtrKind? : Val → Option ValPtrKind
  | .ptr pv => some (.ptr pv) | .slicePtr p len => some (.slicePtr p len)
  | .scalar _ | .vec _ _ _ | .boxPtr _ _ | .rangeTo _ | .rangeFrom _ | .range _ _
  | .optionVal _ | .bool _ | .char _ | .ordering _ | .unit | .enumVal _ _ | .tuple _
  | .array _ | .bytes _ => none

@[expose] def readOnlySliceKind? : CoreCallOp → Option ReadOnlySliceKind
  | .sliceLen | .sliceGetUncheckedRangeTo | .sliceGetUncheckedRangeFrom
  | .sliceGetUncheckedRange | .sliceGetUncheckedIndex => some .coreCallOp
  | .sliceIsEmpty elem => some (.isEmpty elem)
  | .sliceIndexRange _ _ | .sliceIndexRangeFrom _ _ | .sliceSplitAt _ _ | .numIsMultipleOf _ _
  | .numNextMultipleOf _ _ | .numDivCeil _ _ | .numCheckedAdd _ _ | .numCheckedMul _ _
  | .numCheckedSub _ _ | .numCheckedShl _ _ | .numSaturatingAdd _ _ | .numWrappingShl _ _
  | .numWrappingShr _ _ | .numLeadingZeros _ _ | .numCountOnes _ _ | .numTrailingZeros _ _
  | .numNextPowerOfTwo _ _ | .numOverflowingAdd _ _ | .numOverflowingSub _ _ | .cmpMin _ _
  | .numOverflowingMul _ _ | .cmpMax _ _ | .memReplace _ | .memSizeOf _ | .optionIsSome _
  | .optionIsNone _ | .optionTake _ | .optionUnwrap _ | .defaultVal _ | .refIntPartialEq _ _ _
  | .unitPartialEq _ | .ptrAdd _ _ | .usizeUncheckedSub | .intToLeBytes _ _ | .arrayEq _ _
  | .intFromLeBytes _ _ | .panicAbort | .vecNew _ | .vecWithCapacity _ | .vecLen | .vecPush
  | .vecResize | .vecExtendFromSlice | .vecIndex | .vecIndexMut | .vecDeref | .vecDerefMut
  | .vecReserve | .boxFromVec | .boxDeref | .boxDerefMut | .boxClone | .boxNew _
  | .partialEqNe _ => none

@[expose] def asSliceRefArg? (ty : MirTy) : Option (Mutability × MirTy) :=
  match mirTyHead? ty with
  | some (.ref reqMut pt) =>
    match mirTyHead? pt with
    | some (.slice e) => some (reqMut, e)
    | some (.ref _ _) | some (.rawPtr _ _) | some (.enum _) | none => none
  | some (.rawPtr _ _) | some (.slice _) | some (.enum _) | none => none

@[expose] def asSlicePtrVal? (v : Val) : Option (PtrVal × UInt64) :=
  match valPtrKind? v with | some (.slicePtr p len) => some (p, len) | some (.ptr _) | none => none

@[expose] def asPtrVal? (v : Val) : Option PtrVal :=
  match valPtrKind? v with | some (.ptr pv) => some pv | some (.slicePtr _ _) | none => none

/-- Slice operations handled by `execCoreCallOp` without mutating memory. -/
@[expose] def isReadOnlyCoreCallOp (op : CoreCallOp) : Bool :=
  match readOnlySliceKind? op with | some .coreCallOp => true | some (.isEmpty _) | none => false

/-- Slice operations that only read memory and cannot panic (including
`slice::is_empty`). -/
@[expose] def isReadOnlySliceOp (op : CoreCallOp) : Bool :=
  match readOnlySliceKind? op with | some _ => true | none => false

/-- Evaluate a read-only slice operation without mutating memory. -/
@[expose] noncomputable def execReadOnlySliceOpV2 (mem : MemoryState)
    (op : CoreCallOp) (tvs : List (MirTy × Val)) (dstTy : MirTy) : Option Val :=
  match readOnlySliceKind? op with
  | some .coreCallOp =>
    match execCoreCallOp mem op tvs dstTy with | .ok v => some v | .error _ => none
  | some (.isEmpty elem) => match tvs with
    | [a] => match asSliceRefArg? a.1, asSlicePtrVal? a.2 with
      | some (reqMut, inElem), some (p, len) =>
        if !MirTy.beq elem inElem || !MirTy.beq dstTy .bool || !isSizedNoRefV2Ty elem then none
        else match refValidInMem mem reqMut (.slice elem) (.slicePtr p len) with
          | .ok () => some (.bool (Nat.beq len.toNat 0)) | .error _ => none
      | none, _ | some _, none => none
    | [] | _ :: _ :: _ => none
  | none => none

@[expose] noncomputable def evalTypedSymValsV2 (args : List Val) :
    List (MirTy × SymValV2) → Option (List (MirTy × Val))
  | [] => some []
  | tsv :: rest => match tsv.2.eval args with
    | none => none
    | some v => match evalTypedSymValsV2 args rest with
      | none => none | some vs => some ((tsv.1, v) :: vs)

@[expose] def concTypedValsV2 : List (MirTy × Val) → List (MirTy × SymValV2)
  | [] => [] | tv :: rest => (tv.1, .conc tv.2) :: concTypedValsV2 rest

theorem evalTypedSymValsV2_conc (args : List Val) :
    ∀ tvs : List (MirTy × Val), evalTypedSymValsV2 args (concTypedValsV2 tvs) = some tvs
  | [] => rfl
  | tv :: rest => by
    change (match evalTypedSymValsV2 args (concTypedValsV2 rest) with
      | none => none | some vs => some ((tv.1, tv.2) :: vs)) = some (tv :: rest)
    rw [evalTypedSymValsV2_conc args rest]

@[expose] noncomputable def loadDerefV2? (mem : MemoryState) (pointee : MirTy)
    (pv : Val) : Option Val :=
  match asPtrVal? pv with
  | none => none
  | some pv => match pv.allocId with
    | none => none
    | some aid => match loadIndirectV2 mem pointee ⟨aid, pv.offsetBytes.toNat⟩ with
      | .ok (some v) => some v | .ok none | .error _ => none

/-- Evaluate `SymExprV2` under `(args, mem)`. `SymExprV2.pure` agrees with
`SymValV2.eval` by definition (`eval_pure`). -/
@[expose] noncomputable def SymExprV2.eval (args : List Val)
    (mem : MemoryState) : SymExprV2 → Option Val
  | .pure sv => sv.eval args
  | .load pointee ptr =>
    match ptr.eval args with | some pv => loadDerefV2? mem pointee pv | none => none
  | .coreCall op targs dstTy =>
    match evalTypedSymValsV2 args targs with
    | some tvs => execReadOnlySliceOpV2 mem op tvs dstTy | none => none

theorem SymExprV2.eval_pure (args : List Val) (mem : MemoryState) (sv : SymValV2) :
    (SymExprV2.pure sv).eval args mem = sv.eval args := rfl

theorem SymExprV2.eval_load_of {args : List Val} {mem : MemoryState} {pointee : MirTy}
    {ptr : SymValV2} {aid : AllocId} {off : UInt64} {w : IntWidth} {v : Val}
    (hPtr : ptr.eval args = some (.ptr ⟨some aid, off, w⟩))
    (h : loadIndirectV2 mem pointee ⟨aid, off.toNat⟩ = .ok (some v)) :
    (SymExprV2.load pointee ptr).eval args mem = some v := by
  change (match ptr.eval args with
    | some pv => loadDerefV2? mem pointee pv | none => none) = some v
  rw [hPtr]
  change (match loadIndirectV2 mem pointee ⟨aid, off.toNat⟩ with
    | .ok (some v) => some v | .ok none | .error _ => none) = some v; rw [h]

theorem SymExprV2.eval_load {args : List Val} {mem : MemoryState} {pointee : MirTy}
    {aid : AllocId} {off : UInt64} {w : IntWidth} {v : Val}
    (h : loadIndirectV2 mem pointee ⟨aid, off.toNat⟩ = .ok (some v)) :
    (SymExprV2.load pointee (.conc (.ptr ⟨some aid, off, w⟩))).eval args mem =
      some v := SymExprV2.eval_load_of rfl h

theorem SymExprV2.eval_coreCall_of {args : List Val} {mem : MemoryState} {op : CoreCallOp}
    {targs : List (MirTy × SymValV2)} {tvs : List (MirTy × Val)} {dstTy : MirTy} {v : Val}
    (hOp : isReadOnlyCoreCallOp op = true) (hArgs : evalTypedSymValsV2 args targs = some tvs)
    (h : execCoreCallOp mem op tvs dstTy = .ok v) :
    (SymExprV2.coreCall op targs dstTy).eval args mem = some v := by
  change (match evalTypedSymValsV2 args targs with
    | some tvs => execReadOnlySliceOpV2 mem op tvs dstTy | none => none) = some v
  rw [hArgs]
  cases op <;> first | (dsimp only [execReadOnlySliceOpV2, readOnlySliceKind?]; rw [h]) | cases hOp

theorem SymExprV2.eval_coreCall {args : List Val} {mem : MemoryState} {op : CoreCallOp}
    {tvs : List (MirTy × Val)} {dstTy : MirTy} {v : Val}
    (hOp : isReadOnlyCoreCallOp op = true) (h : execCoreCallOp mem op tvs dstTy = .ok v) :
    (SymExprV2.coreCall op (concTypedValsV2 tvs) dstTy).eval args mem = some v :=
  SymExprV2.eval_coreCall_of hOp (evalTypedSymValsV2_conc args tvs) h

theorem SymExprV2.eval_sliceIsEmpty {args : List Val} {mem : MemoryState} {reqMut : Mutability}
    {elem : MirTy} {p : PtrVal} {len : UInt64}
    (hElem : (MirTy.beq elem elem && isSizedNoRefV2Ty elem) = true)
    (hRef : refValidInMem mem reqMut (.slice elem) (.slicePtr p len) = .ok ()) :
    (SymExprV2.coreCall (.sliceIsEmpty elem)
        (concTypedValsV2 [(.ref reqMut (.slice elem), .slicePtr p len)])
        .bool).eval args mem = some (.bool (Nat.beq len.toNat 0)) := by
  change execReadOnlySliceOpV2 mem (.sliceIsEmpty elem)
      [(.ref reqMut (.slice elem), .slicePtr p len)] .bool = _
  dsimp only [execReadOnlySliceOpV2, readOnlySliceKind?, mirTyHead?, asSliceRefArg?, valPtrKind?,
    asSlicePtrVal?]
  rw [bool_and_left hElem, bool_and_right hElem, hRef]; rfl

private theorem loadDerefV2?_inv {mem : MemoryState} {pointee : MirTy}
    {pv v : Val} (h : loadDerefV2? mem pointee pv = some v) :
    ∃ aid off w, pv = .ptr ⟨some aid, off, w⟩ ∧
      loadIndirectV2 mem pointee ⟨aid, off.toNat⟩ = .ok (some v) := by
  cases pv with
  | ptr p => cases p with | mk a off w => cases a with
    | none => cases h
    | some aid =>
      refine ⟨aid, off, w, rfl, ?_⟩
      unfold loadDerefV2? at h; dsimp only [asPtrVal?, valPtrKind?] at h
      cases hL : loadIndirectV2 mem pointee ⟨aid, off.toNat⟩ with
      | error _ => rw [hL] at h; cases h
      | ok o => cases o with
        | none => rw [hL] at h; cases h | some _ => rw [hL] at h; cases h; rfl
  | _ => cases h

/-- Every successful read-only slice evaluation matches
`execCoreCallOpWithMemOutcome` in unchanged memory. -/
theorem execCoreCallOpWithMemOutcome_of_readOnlySliceOp {mem : MemoryState}
    {op : CoreCallOp} {tvs : List (MirTy × Val)} {dstTy : MirTy} {res : Val}
    (h : execReadOnlySliceOpV2 mem op tvs dstTy = some res) :
    execCoreCallOpWithMemOutcome mem op tvs dstTy = .ok res mem := by
  cases op with
  | sliceIsEmpty elem =>
    dsimp only [execReadOnlySliceOpV2, readOnlySliceKind?] at h
    cases tvs with
    | nil => cases h
    | cons a rest => cases rest with
      | cons _ _ => dsimp only at h; cases h
      | nil => cases a with | mk aTy aVal =>
        dsimp only at h; cases aTy with
        | ref reqMut pt => cases pt with
          | slice inElem => cases aVal with
            | slicePtr p len =>
              dsimp only [asSliceRefArg?, mirTyHead?, asSlicePtrVal?, valPtrKind?] at h
              cases hBad : (!MirTy.beq elem inElem || !MirTy.beq dstTy .bool ||
                  !isSizedNoRefV2Ty elem) with
              | true => rw [hBad] at h; cases h
              | false =>
                rw [hBad] at h
                cases hRef : refValidInMem mem reqMut (.slice elem) (.slicePtr p len) with
                | error _ => rw [hRef] at h; cases h
                | ok u =>
                  cases u; rw [hRef] at h; cases h
                  dsimp only [execCoreCallOpWithMemOutcome, execAllocCoreCallOutcome,
                    execAllocCoreCallInfallible, execCoreCallWithMemOutcome,
                    execCoreContractOpOutcome, execCoreContractOpInfallible]
                  rw [hBad, hRef]; rfl
            | _ =>
              dsimp only [asSliceRefArg?, mirTyHead?, asSlicePtrVal?, valPtrKind?] at h; cases h
          | _ => dsimp only [asSliceRefArg?, mirTyHead?, asSlicePtrVal?, valPtrKind?] at h; cases h
        | _ => dsimp only [asSliceRefArg?, mirTyHead?, asSlicePtrVal?, valPtrKind?] at h; cases h
  | sliceLen | sliceGetUncheckedRangeTo | sliceGetUncheckedRangeFrom
  | sliceGetUncheckedRange | sliceGetUncheckedIndex =>
    dsimp only [execReadOnlySliceOpV2, readOnlySliceKind?] at h
    cases hE : execCoreCallOp mem _ tvs dstTy with
    | error _ => rw [hE] at h; cases h
    | ok v =>
      rw [hE] at h; cases h
      dsimp only [execCoreCallOpWithMemOutcome, execAllocCoreCallOutcome,
        execAllocCoreCallInfallible, execCoreCallWithMemOutcome]; rw [hE]
  | _ => dsimp only [execReadOnlySliceOpV2, readOnlySliceKind?] at h; cases h

/-! ## 3. Fallback-Safe Guarded Step Function -/

@[expose] def asPtrOrRefPointee? (ty : MirTy) : Option MirTy :=
  match mirTyHead? ty with
  | some (.ref _ pt) | some (.rawPtr _ pt) => some pt
  | some (.slice _) | some (.enum _) | none => none

@[expose] def asRefTyMutPointee? (ty : MirTy) : Option (Mutability × MirTy) :=
  match mirTyHead? ty with
  | some (.ref m pt) => some (m, pt)
  | some (.rawPtr _ _) | some (.slice _) | some (.enum _) | none => none

@[expose] def asEnumTy? (ty : MirTy) : Option EnumTy :=
  match mirTyHead? ty with
  | some (.enum ety) => some ety
  | some (.ref _ _) | some (.rawPtr _ _) | some (.slice _) | none => none

@[expose] def isImmOrPartialSlot : Option LocalSlot → Bool
  | some (.immediate _) | some (.partialTuple _) => true
  | some .dead | some (.indirect _) | none => false

/-- Fast-path target for single-deref reborrow `&(*_src)` / `&mut (*_src)`;
returns `none` for indirect/raw/uninit slots so `symRvalueV2` falls back. -/
@[expose] noncomputable def refReborrowTarget? (bodyLocals : List MirTy)
    (locals : List LocalSlot) (place : Place) : Option (Mutability × MirTy × Val) :=
  if isSingleDerefProj place.projection then
    match Trusted.MirSemantics.getElem? bodyLocals place.localId with
    | none => none
    | some sty => match asRefTyMutPointee? sty with
      | none => none
      | some (srcMut, pt) => match Trusted.MirSemantics.getElem? locals place.localId with
        | some (.immediate (some v)) => some (srcMut, pt, v)
        | some (.immediate none) | some .dead | some (.indirect _)
        | some (.partialTuple _) | none => none
  else none

/-- Fast-path target for single-deref non-ZST read `*_src` through an immediate
reference or raw pointer; returns `none` for indirect locals or ZST pointees so
`symRvalueV2` falls back cleanly. -/
@[expose] noncomputable def derefReadTarget? (bodyLocals : List MirTy)
    (locals : List LocalSlot) (place : Place) : Option (MirTy × Val) :=
  if isSingleDerefProj place.projection then
    match Trusted.MirSemantics.getElem? bodyLocals place.localId with
    | none => none
    | some sty => match Trusted.MirSemantics.getElem? locals place.localId with
      | some (.immediate (some pv)) => match asPtrOrRefPointee? sty with
        | none => none
        | some pt => match isUnsizedTy pt, layoutOfTyV2 pt with
          | false, some lay => if Nat.blt 0 lay.size then some (pt, pv) else none
          | true, _ | _, none => none
      | some (.immediate none) | some .dead | some (.indirect _)
      | some (.partialTuple _) | none => none
  else none

/-- Fast-path target for an immediate `return` value in local `_0`. -/
@[expose] noncomputable def immReturnTarget? (bodyLocals : List MirTy)
    (locals : List LocalSlot) : Option (MirTy × Val) :=
  match Trusted.MirSemantics.getElem? bodyLocals 0 with
  | none => none
  | some retTy => match Trusted.MirSemantics.getElem? locals 0 with
    | some (.immediate (some v)) => some (retTy, v)
    | some (.immediate none) | some .dead | some (.indirect _)
    | some (.partialTuple _) | none => none

private theorem bool_not_true {b : Bool} (h : (!b) = true) : b = false := by
  cases b with | false => rfl | true => cases h

private theorem isSingleDerefProj_eq {proj : List ProjectionElem}
    (h : isSingleDerefProj proj = true) : proj = [.deref] := by
  cases proj with
  | nil => cases h
  | cons e rest => cases rest with
    | cons _ _ => cases h | nil => cases e <;> first | rfl | cases h

private theorem isImmOrPartialSlot_inv {o : Option LocalSlot}
    (h : isImmOrPartialSlot o = true) :
    ∃ old, o = some old ∧
      ((∃ ov, old = .immediate ov) ∨ (∃ fs, old = .partialTuple fs)) := by
  cases o with
  | none => cases h
  | some sl => cases sl with
    | immediate ov => exact ⟨_, rfl, .inl ⟨ov, rfl⟩⟩
    | partialTuple fs => exact ⟨_, rfl, .inr ⟨fs, rfl⟩⟩
    | dead | indirect _ => cases h

private theorem refReborrowTarget?_inv {bodyLocals : List MirTy}
    {locals : List LocalSlot} {place : Place} {srcMut : Mutability}
    {pt : MirTy} {v : Val}
    (h : refReborrowTarget? bodyLocals locals place = some (srcMut, pt, v)) :
    place.projection = [.deref] ∧
      Trusted.MirSemantics.getElem? bodyLocals place.localId = some (.ref srcMut pt) ∧
      Trusted.MirSemantics.getElem? locals place.localId = some (.immediate (some v)) := by
  unfold refReborrowTarget? at h
  cases hD : isSingleDerefProj place.projection with
  | false => rw [hD] at h; cases h
  | true =>
    rw [hD] at h
    cases hTy : Trusted.MirSemantics.getElem? bodyLocals place.localId with
    | none => rw [hTy] at h; cases h
    | some sty =>
      rw [hTy] at h
      cases sty with
      | ref _ _ =>
        dsimp only [asRefTyMutPointee?, mirTyHead?] at h
        cases hSl : Trusted.MirSemantics.getElem? locals place.localId with
        | none => rw [hSl] at h; cases h
        | some sl =>
          rw [hSl] at h
          cases sl with
          | immediate ov => cases ov with
            | none => cases h
            | some _ =>
              injection h with hE; cases hE; exact ⟨isSingleDerefProj_eq hD, rfl, rfl⟩
          | _ => cases h
      | _ => dsimp only [asRefTyMutPointee?, mirTyHead?] at h; cases h

private theorem derefReadTarget?_read {bodyLocals : List MirTy}
    {locals : List LocalSlot} {mem : MemoryState} {place : Place}
    {pt : MirTy} {pv v : Val}
    (hTgt : derefReadTarget? bodyLocals locals place = some (pt, pv))
    (hEval : (SymExprV2.load pt (.conc pv)).eval [] mem = some v)
    (hRefChk : match asRefTy? pt with
      | some _ => refsValidInMem mem pt v = true | none => True) :
    place.projection = [.deref] ∧
      readPlaceV2 bodyLocals locals mem false place = .ok (pt, some v, locals, mem) := by
  unfold derefReadTarget? at hTgt
  cases hD : isSingleDerefProj place.projection with
  | false => rw [hD] at hTgt; cases hTgt
  | true =>
    rw [hD] at hTgt; have hProj := isSingleDerefProj_eq hD
    cases hTy : Trusted.MirSemantics.getElem? bodyLocals place.localId with
    | none => rw [hTy] at hTgt; cases hTgt
    | some sty =>
      rw [hTy] at hTgt
      cases hSl : Trusted.MirSemantics.getElem? locals place.localId with
      | none => rw [hSl] at hTgt; cases hTgt
      | some sl =>
        rw [hSl] at hTgt
        cases sl with
        | immediate ov => cases ov with
          | none => cases hTgt
          | some _ =>
            dsimp only at hTgt
            cases hPtr : asPtrOrRefPointee? sty with
            | none => rw [hPtr] at hTgt; cases hTgt
            | some pt' =>
              rw [hPtr] at hTgt; dsimp only at hTgt
              cases hU : isUnsizedTy pt' with
              | true => rw [hU] at hTgt; cases hTgt
              | false =>
                rw [hU] at hTgt
                cases hLay : layoutOfTyV2 pt' with
                | none => rw [hLay] at hTgt; cases hTgt
                | some lay =>
                  rw [hLay] at hTgt; dsimp only at hTgt
                  cases hPos : Nat.blt 0 lay.size with
                  | false => rw [hPos] at hTgt; cases hTgt
                  | true =>
                    rw [hPos] at hTgt; injection hTgt with hEq; cases hEq
                    let ⟨aid, off, w, hPv, hLoad⟩ := loadDerefV2?_inv hEval
                    subst hPv; refine ⟨hProj, ?_⟩
                    cases place with | mk lid proj =>
                      dsimp only at hProj hTy hSl; subst hProj
                      cases sty <;> first
                        | (cases hPtr; unfold readPlaceV2; rw [hTy, hSl]; dsimp only
                           rw [ite_bool_false rfl,
                             ite_bool_false (b := !([] : List ProjectionElem).isEmpty) rfl,
                             ite_bool_false (b := isUnsizedTy pt) hU, hLay]
                           dsimp only; rw [hLoad]
                           cases pt with
                           | ref _ _ =>
                             dsimp only [asRefTy?] at hRefChk; dsimp only; rw [hRefChk]; rfl
                           | _ => rfl)
                        | cases hPtr
        | _ => cases hTgt

private theorem immReturnTarget?_inv {bodyLocals : List MirTy}
    {locals : List LocalSlot} {retTy : MirTy} {v : Val}
    (h : immReturnTarget? bodyLocals locals = some (retTy, v)) :
    Trusted.MirSemantics.getElem? bodyLocals 0 = some retTy ∧
      Trusted.MirSemantics.getElem? locals 0 = some (.immediate (some v)) := by
  unfold immReturnTarget? at h
  cases hTy : Trusted.MirSemantics.getElem? bodyLocals 0 with
  | none => rw [hTy] at h; cases h
  | some _ =>
    rw [hTy] at h
    cases hSl : Trusted.MirSemantics.getElem? locals 0 with
    | none => rw [hSl] at h; cases h
    | some sl =>
      rw [hSl] at h
      cases sl with
      | immediate ov => cases ov with
        | none => cases h | some _ => injection h with hE; cases hE; exact ⟨rfl, rfl⟩
      | _ => cases h

/-- Store a checked value into local `lid`: fast-paths immediate and partially
moved tuple slots and falls back to `writePlaceDestV2` for indirect locals. -/
@[expose] noncomputable def symWriteLocalV2 (locals : List LocalSlot)
    (mem : MemoryState) (lid : LocalId) (ty : MirTy) (v : Val)
    (K : List LocalSlot → MemoryState → Prop) : Prop :=
  match isImmOrPartialSlot (Trusted.MirSemantics.getElem? locals lid) with
  | true =>
    guardB (checkValV2 v ty)
      (guardSome (Trusted.MirSemantics.setElem? locals lid
        (.immediate (some v))) (fun l2 => K l2 mem))
  | false =>
    guardOk (writePlaceDestV2 locals mem (.local lid) ty v) (fun r =>
      match r with | (l2, m2) => K l2 m2)

private theorem writePlaceDestV2_local_live {locals l2 : List LocalSlot}
    {mem m2 : MemoryState} {lid : LocalId} {ty : MirTy} {v : Val}
    (h : writePlaceDestV2 locals mem (.local lid) ty v = .ok (l2, m2)) :
    ∃ old, Trusted.MirSemantics.getElem? locals lid = some old ∧
      ((∃ ov, old = .immediate ov) ∨ (∃ fs, old = .partialTuple fs) ∨
        (∃ mp, old = .indirect mp)) := by
  unfold writePlaceDestV2 at h
  cases hC : (!checkValV2 v ty) with
  | true => rw [hC] at h; cases h
  | false =>
    rw [hC] at h; dsimp only at h
    cases hSl : Trusted.MirSemantics.getElem? locals lid with
    | none => rw [hSl] at h; cases h
    | some sl =>
      rw [hSl] at h
      cases sl with
      | dead => cases h
      | immediate ov => exact ⟨_, rfl, .inl ⟨ov, rfl⟩⟩
      | partialTuple fs => exact ⟨_, rfl, .inr (.inl ⟨fs, rfl⟩)⟩
      | indirect mp => exact ⟨_, rfl, .inr (.inr ⟨mp, rfl⟩)⟩

private theorem symWriteLocalV2_sound {locals : List LocalSlot}
    {mem : MemoryState} {lid : LocalId} {ty : MirTy} {v : Val}
    {K : List LocalSlot → MemoryState → Prop}
    (h : symWriteLocalV2 locals mem lid ty v K) :
    ∃ l2 m2, writePlaceDestV2 locals mem (.local lid) ty v = .ok (l2, m2) ∧
      (∃ old, Trusted.MirSemantics.getElem? locals lid = some old ∧
        ((∃ ov, old = .immediate ov) ∨ (∃ fs, old = .partialTuple fs) ∨
          (∃ mp, old = .indirect mp))) ∧
      K l2 m2 := by
  dsimp only [symWriteLocalV2] at h
  cases hKnd : isImmOrPartialSlot (Trusted.MirSemantics.getElem? locals lid) with
  | true =>
    rw [hKnd] at h
    let ⟨hChk, h1⟩ := guardB_elim h; let ⟨l2, hSet, hK⟩ := guardSome_elim h1
    let ⟨old, hOld, hKind⟩ := isImmOrPartialSlot_inv hKnd
    have hW := writePlaceDestV2_immOrPartial_ok (mem := mem) hChk hOld hKind hSet
    exact ⟨l2, mem, hW, writePlaceDestV2_local_live hW, hK⟩
  | false =>
    rw [hKnd] at h; let ⟨(l2, m2), hW, hK⟩ := guardOk_elim h
    exact ⟨l2, m2, hW, writePlaceDestV2_local_live hW, hK⟩

/-- Evaluate an rvalue with canonical guards for reborrows, retags, single
dereference reads and enum discriminants (including `&&T` pointees), and
non-offset binary ops; indirect locals, ZST derefs, non-enum discriminants, and
all other forms fall back to `evalRvalueV2`. -/
@[expose] noncomputable def symRvalueV2 (bodyLocals : List MirTy)
    (locals : List LocalSlot) (mem : MemoryState) (dstTy : MirTy) (rv : Rvalue)
    (K : Val → List LocalSlot → MemoryState → Prop) : Prop :=
  let generic : Prop :=
    guardOk (evalRvalueV2 bodyLocals locals mem dstTy rv) (fun r =>
      match r with | (v, l1, m1) => K v l1 m1)
  match rv with
  | .ref reqMut place =>
    match refReborrowTarget? bodyLocals locals place with
    | some (srcMut, pt, v) =>
      guardB (MirTy.beq dstTy (.ref reqMut pt) &&
          !(Mutability.beq srcMut .shared && Mutability.beq reqMut .mut))
        (guardOk (refValidInMem mem reqMut pt v) (fun _ => K v locals mem))
    | none => generic
  | .useRetag op =>
    guardOk (evalOperandToSlotV2 bodyLocals locals mem op) (fun r =>
      match r with
      | (srcTy, optVal, l1, m1) =>
        guardB (MirTy.beq srcTy dstTy) (guardSome optVal (fun v =>
          guardB (refsValidInMem m1 srcTy v) (K v l1 m1))))
  | .use (.copy place) =>
    match derefReadTarget? bodyLocals locals place with
    | some (pt, pv) =>
      guardSome ((SymExprV2.load pt (.conc pv)).eval [] mem) (fun v =>
        let after := guardB (MirTy.beq pt dstTy) (K v locals mem)
        match asRefTy? pt with
        | some _ => guardB (refsValidInMem mem pt v) after | none => after)
    | none => generic
  | .use (.move _) | .use (.constant _) => generic
  | .discriminant place =>
    match derefReadTarget? bodyLocals locals place with
    | some (pt, pv) =>
      match asEnumTy? pt with
      | some ety =>
        guardSome ((SymExprV2.load (.enum ety) (.conc pv)).eval [] mem) (fun v =>
          guardB (MirTy.beq dstTy (.int ety.discrWidth ety.discrSigned))
            (guardOk (evalDiscriminantOfVal ety (some v) locals mem) (fun r =>
              match r with | (d, l1, m1) => K d l1 m1)))
      | none => generic
    | none => generic
  | .binaryOp op lhs rhs =>
    match isNotOffsetBinOp op with
    | false => generic
    | true =>
      guardOk (evalPrimitiveOperandV2 bodyLocals locals mem lhs) (fun (lv, l1, m1) =>
        guardOk (evalPrimitiveOperandV2 bodyLocals l1 m1 rhs) (fun (rv, l2, m2) =>
          guardSome ((SymExprV2.pure (.binOp op (.conc lv) (.conc rv))).eval [] mem)
            (fun res => K res l2 m2)))
  | .unaryOp _ _ | .cast _ _ _ | .addressOf _ _ | .fakeAddressOf _ | .aggregateTuple _
  | .aggregateArray _ _ | .repeat_ _ _ _ | .aggregateRangeTo _ _ | .aggregateRangeFrom _ _
  | .aggregateRange _ _ _ | .aggregateOption _ _ _ | .aggregateStruct _ _ | .aggregateOrdering _
  | .unsupported => generic

private theorem symRvalueV2_generic {bodyLocals : List MirTy}
    {locals : List LocalSlot} {mem : MemoryState} {dstTy : MirTy} {rv : Rvalue}
    {K : Val → List LocalSlot → MemoryState → Prop}
    (h : guardOk (evalRvalueV2 bodyLocals locals mem dstTy rv) (fun (v, l1, m1) => K v l1 m1)) :
    ∃ v l1 m1, evalRvalueV2 bodyLocals locals mem dstTy rv = .ok (v, l1, m1) ∧ K v l1 m1 :=
  let ⟨(v, l1, m1), hr, hk⟩ := guardOk_elim h; ⟨v, l1, m1, hr, hk⟩

private theorem evalRvalueV2_binaryOp_ok {bodyLocals : List MirTy}
    {l l1 l2 : List LocalSlot} {m m1 m2 : MemoryState} {dstTy : MirTy}
    {op : BinOp} {lhs rhs : Operand} {lv rv res : Val}
    (hOp : isNotOffsetBinOp op = true)
    (hL : evalPrimitiveOperandV2 bodyLocals l m lhs = .ok (lv, l1, m1))
    (hR : evalPrimitiveOperandV2 bodyLocals l1 m1 rhs = .ok (rv, l2, m2))
    (hB : evalBinOp op lv rv = .ok res) :
    evalRvalueV2 bodyLocals l m dstTy (.binaryOp op lhs rhs) = .ok (res, l2, m2) := by
  cases op <;> first
    | (dsimp only [evalRvalueV2]; rw [hL]; dsimp only; rw [hR]; dsimp only; rw [hB])
    | cases hOp

private theorem symRvalueV2_sound {bodyLocals : List MirTy}
    {locals : List LocalSlot} {mem : MemoryState} {dstTy : MirTy} {rv : Rvalue}
    {K : Val → List LocalSlot → MemoryState → Prop}
    (h : symRvalueV2 bodyLocals locals mem dstTy rv K) :
    ∃ v l1 m1, evalRvalueV2 bodyLocals locals mem dstTy rv = .ok (v, l1, m1) ∧ K v l1 m1 := by
  cases rv with
  | ref reqMut place =>
    dsimp only [symRvalueV2] at h
    cases hTgt : refReborrowTarget? bodyLocals locals place with
    | none => rw [hTgt] at h; exact symRvalueV2_generic h
    | some t => cases t with | mk srcMut rest => cases rest with | mk pt v =>
      rw [hTgt] at h
      let ⟨hProj, hTy, hSl⟩ := refReborrowTarget?_inv hTgt
      let ⟨hStatic, h1⟩ := guardB_elim h; let ⟨_, hValid, hK⟩ := guardOk_elim h1
      have hDst := mirTy_beq_sound _ _ (bool_and_left hStatic); subst hDst
      cases place with | mk src proj =>
        dsimp only at hProj hTy hSl; subst hProj
        exact ⟨v, locals, mem, evalRvalueV2_ref_deref_ok hTy hSl
          (bool_not_true (bool_and_right hStatic)) hValid, hK⟩
  | useRetag op =>
    let ⟨(srcTy, optVal, l1, m1), hOp, h1⟩ := guardOk_elim h
    let ⟨hEq, h2⟩ := guardB_elim h1; let ⟨v, hV, h3⟩ := guardSome_elim h2
    let ⟨hRefs, hK⟩ := guardB_elim h3; subst hV
    refine ⟨v, l1, m1, ?_, hK⟩
    dsimp only [evalRvalueV2]; rw [hOp]; dsimp only
    rw [ite_bool_false (by rw [hEq]; rfl), ite_bool_false (by rw [hRefs]; rfl)]
  | use op => cases op with
    | copy place =>
      dsimp only [symRvalueV2] at h
      cases hTgt : derefReadTarget? bodyLocals locals place with
      | none => rw [hTgt] at h; exact symRvalueV2_generic h
      | some t => cases t with | mk pt pv =>
        rw [hTgt] at h; let ⟨v, hEval, hRest⟩ := guardSome_elim h
        have hStep : readPlaceV2 bodyLocals locals mem false place =
            .ok (pt, some v, locals, mem) ∧ guardB (MirTy.beq pt dstTy) (K v locals mem) := by
          cases hAs : asRefTy? pt with
          | none =>
            rw [hAs] at hRest
            exact ⟨(derefReadTarget?_read hTgt hEval (by rw [hAs]; exact True.intro)).2, hRest⟩
          | some _ =>
            rw [hAs] at hRest; let ⟨hRV, hAfter⟩ := guardB_elim hRest
            exact ⟨(derefReadTarget?_read hTgt hEval (by rw [hAs]; exact hRV)).2, hAfter⟩
        let ⟨hRead, hAfter⟩ := hStep; let ⟨hEq, hK⟩ := guardB_elim hAfter
        refine ⟨v, locals, mem, ?_, hK⟩
        dsimp only [evalRvalueV2, evalOperandToSlotV2]; rw [hRead]; dsimp only
        rw [ite_bool_false (by rw [hEq]; rfl)]
    | move _ | constant _ => exact symRvalueV2_generic h
  | discriminant place =>
    dsimp only [symRvalueV2] at h
    cases hTgt : derefReadTarget? bodyLocals locals place with
    | none => rw [hTgt] at h; exact symRvalueV2_generic h
    | some t => cases t with | mk pt pv =>
      rw [hTgt] at h
      cases pt with
      | enum ety =>
        dsimp only [asEnumTy?, mirTyHead?] at h
        let ⟨v, hEval, h1⟩ := guardSome_elim h; let ⟨hEq, h2⟩ := guardB_elim h1
        let ⟨(d, l1, m1), hDiscr, hK⟩ := guardOk_elim h2
        let ⟨hProj, hRead⟩ := derefReadTarget?_read hTgt hEval trivial
        refine ⟨d, l1, m1, ?_, hK⟩
        dsimp only [evalRvalueV2]
        have hNE : (!place.projection.isEmpty) = true := by rw [hProj]; rfl
        rw [ite_bool_true hNE, hRead]; dsimp only
        rw [ite_bool_false (by rw [hEq]; rfl)]; exact hDiscr
      | _ => dsimp only [asEnumTy?, mirTyHead?] at h; exact symRvalueV2_generic h
  | binaryOp op lhs rhs =>
    dsimp only [symRvalueV2] at h
    cases hOp : isNotOffsetBinOp op with
    | false => rw [hOp] at h; exact symRvalueV2_generic h
    | true =>
      rw [hOp] at h; let ⟨(lv, l1, m1), hL, h1⟩ := guardOk_elim h
      let ⟨(rv, l2, m2), hR, h2⟩ := guardOk_elim h1; let ⟨res, hRes, hK⟩ := guardSome_elim h2
      have hBin : evalBinOp op lv rv = .ok res := by
        change valBinOp? op lv rv = some res at hRes; unfold valBinOp? at hRes
        cases hE : evalBinOp op lv rv with
        | error _ => rw [hE] at hRes; cases hRes | ok _ => rw [hE] at hRes; cases hRes; rfl
      exact ⟨res, l2, m2, evalRvalueV2_binaryOp_ok hOp hL hR hBin, hK⟩
  | unaryOp _ _ | cast _ _ _ | addressOf _ _ | fakeAddressOf _
  | aggregateTuple _ | aggregateArray _ _ | repeat_ _ _ _
  | aggregateRangeTo _ _ | aggregateRangeFrom _ _ | aggregateRange _ _ _
  | aggregateOption _ _ _ | aggregateStruct _ _ | aggregateOrdering _
  | unsupported => exact symRvalueV2_generic h

@[expose] noncomputable def symAssignV2 (bodyLocals : List MirTy)
    (locals : List LocalSlot) (mem : MemoryState) (lid : LocalId) (rv : Rvalue)
    (K : List LocalSlot → MemoryState → Prop) : Prop :=
  guardSome (Trusted.MirSemantics.getElem? bodyLocals lid) (fun ty =>
    symRvalueV2 bodyLocals locals mem ty rv (fun v l1 m1 =>
      symWriteLocalV2 l1 m1 lid ty v (fun l2 m2 =>
        guardOk (checkAssignCopyHazardV2 bodyLocals locals mem (.local lid)
          ty rv) (fun _ => K l2 m2))))

/-- The four dynamic checks of a Profile v2 `return` of `v : retTy`. -/
@[expose] noncomputable def symReturnChecksV2 (cm : CallerMemory)
    (mem : MemoryState) (retTy : MirTy) (v : Val) (P : Prop) : Prop :=
  guardB (!hasEscapingRodataPtr cm mem retTy v)
    (guardB (refsStayInCallerMem cm retTy v)
      (guardB (refsValidInMem mem retTy v)
        (guardB (spansPairwiseDisjoint (valueAccessSpans mem retTy v)) P)))

private theorem anyRodataAllocId_of_allocations_eq {cm : CallerMemory}
    {mem : MemoryState} (hAllocs : mem.allocations = cm.allocations) :
    ∀ ids : List AllocId, anyRodataAllocId cm mem ids = false
  | [] => rfl
  | aid :: rest => by
    have hH : isRodataAllocId cm mem aid = false := by
      unfold isRodataAllocId; rw [hAllocs]
      cases findAllocation aid cm.allocations <;> rfl
    unfold anyRodataAllocId
    rw [hH, anyRodataAllocId_of_allocations_eq hAllocs rest]; rfl

theorem hasEscapingRodataPtr_of_allocations_eq {cm : CallerMemory}
    {mem : MemoryState} (hAllocs : mem.allocations = cm.allocations)
    (ty : MirTy) (v : Val) : hasEscapingRodataPtr cm mem ty v = false :=
  anyRodataAllocId_of_allocations_eq hAllocs (ptrOrRefAllocIds ty v)

/-- Discharge `symReturnChecksV2` in any memory whose allocations equal
`cm.allocations` (including `entryMemoryForArgsV2` with raw pointers). -/
theorem symReturnChecksV2_of_allocations_eq {cm : CallerMemory}
    {mem : MemoryState} {retTy : MirTy} {v : Val} {P : Prop}
    (hAllocs : mem.allocations = cm.allocations)
    (hEntryValid : refsValidInMem (entryMemoryWithCaller cm) retTy v = true)
    (hValid : refsValidInMem mem retTy v = true)
    (hDisj : spansPairwiseDisjoint (valueAccessSpans mem retTy v) = true)
    (hP : P) : symReturnChecksV2 cm mem retTy v P :=
  guardB_intro (by rw [hasEscapingRodataPtr_of_allocations_eq hAllocs]; rfl)
    (guardB_intro (refsStayInCallerMem_of_entry_refsValid cm retTy v hEntryValid)
      (guardB_intro hValid (guardB_intro hDisj hP)))

theorem symReturnChecksV2_entry {cm : CallerMemory} {retTy : MirTy} {v : Val}
    {P : Prop}
    (hValid : refsValidInMem (entryMemoryWithCaller cm) retTy v = true)
    (hDisj : spansPairwiseDisjoint
      (valueAccessSpans (entryMemoryWithCaller cm) retTy v) = true)
    (hP : P) : symReturnChecksV2 cm (entryMemoryWithCaller cm) retTy v P :=
  symReturnChecksV2_of_allocations_eq rfl hValid hValid hDisj hP

/-- Branch target selected by `switchInt` for integer, bool, or char values. -/
@[expose] noncomputable def switchTargetV2 (dv : Val)
    (targets : SwitchTargets) : Except FaultKind BasicBlockId :=
  match dv with
  | .scalar sv => evalSwitchBranches sv.width sv.bits targets.otherwise targets.branches
  | .bool b => evalBoolSwitchBranches b targets.otherwise targets.branches
  | .char c => evalCharSwitchBranches c targets.otherwise targets.branches
  | .ptr _ | .slicePtr _ _ | .vec _ _ _ | .boxPtr _ _ | .rangeTo _
  | .rangeFrom _ | .range _ _ | .optionVal _ | .ordering _ | .unit
  | .enumVal _ _ | .tuple _ | .array _ | .bytes _ => .error .unsupported

/-- Run a core call: read-only slice ops (including `slice::is_empty`) evaluate
via `SymExprV2.coreCall`; every other op uses `guardCore`. -/
@[expose] noncomputable def symCoreCallV2 (mem : MemoryState) (op : CoreCallOp)
    (tvs : List (MirTy × Val)) (dstTy : MirTy)
    (K : Val → MemoryState → Prop) : Prop :=
  match isReadOnlySliceOp op with
  | true =>
    guardSome ((SymExprV2.coreCall op (concTypedValsV2 tvs) dstTy).eval [] mem)
      (fun res => K res mem)
  | false => guardCore (execCoreCallOpWithMemOutcome mem op tvs dstTy) K

@[expose] noncomputable def symTermV2 (p : Program) (post : TerminalOut → Prop)
    (next : State → Prop) (body : Body) (bb : BasicBlock) (defId b i : Nat)
    (locals : List LocalSlot) (cm : CallerMemory) (m : MemoryState) : Prop :=
  let generic : Prop :=
    guardStep (evalTerminatorV2 body bb (frameV2 defId b i locals) m cm
      p.panicStrategy p.hasLocalPanicHandler p.overflowChecks) next post
  let viaStep : Prop :=
    guardStep (evalStepV2 p (stateV2 (frameV2 defId b i locals) cm m)) next post
  match bb.terminator with
  | .return_ =>
    match bb.cleanup with
    | true => False
    | false =>
      match immReturnTarget? body.locals locals with
      | some (retTy, v) =>
        symReturnChecksV2 cm m retTy v
          (post (.returned ⟨v, extractReturnMemoryV2 cm m locals⟩))
      | none => generic
  | .switchInt discr targets =>
    guardOk (evalPrimitiveOperandV2 body.locals locals m discr) (fun (dv, l1, m1) =>
      guardOk (switchTargetV2 dv targets) (fun target =>
        next (stateV2 (frameV2 defId target 0 l1) cm m1)))
  | .coreCall op cargs dst optTarget _ =>
    match dst.projection, optTarget with
    | [], some target =>
      guardSome (Trusted.MirSemantics.getElem? body.locals dst.localId) (fun dstTy =>
        guardOk (evalArgOperandsV2 body.locals locals m cargs) (fun (tvs, l1, m1) =>
          symCoreCallV2 m1 op tvs dstTy (fun res m2 =>
            symWriteLocalV2 l1 m2 dst.localId dstTy res (fun l2 m3 =>
              next (stateV2 (frameV2 defId target 0 l2) cm m3)))))
    | _ :: _, _ | _, none => generic
  | .call _ _ _ _ _ | .callNe _ _ _ _ _ => viaStep
  | .goto _ | .unreachable | .unwindResume | .assert _ _ _ _ _
  | .sysrootCall _ _ _ _ _ | .drop _ _ _ | .unsupported => generic

@[expose] noncomputable def symStepV2 (p : Program) (post : TerminalOut → Prop)
    (next : State → Prop) (s : State) : Prop :=
  match s with
  | ⟨[⟨defId, b, i, locals, none, none, none⟩], cm, m⟩ =>
    guardSome (Trusted.MirSemantics.getElem? p.bodies defId) (fun body =>
      guardSome (Trusted.MirSemantics.getElem? body.basicBlocks b) (fun bb =>
        match Trusted.MirSemantics.getElem? bb.statements i with
        | some stmt =>
          let generic : Prop :=
            guardStep (evalStatementV2 body (frameV2 defId b i locals) m cm stmt) next post
          match stmt with
          | .assign dst rv => match dst.projection with
            | [] => symAssignV2 body.locals locals m dst.localId rv (fun l2 m2 =>
                next (stateV2 (frameV2 defId b (i + 1) l2) cm m2))
            | _ :: _ => generic
          | .storageLive _ | .storageDead _ | .nop | .unsupported => generic
        | none =>
          guardB (Nat.beq i bb.statements.length)
            (symTermV2 p post next body bb defId b i locals cm m)))
  | ⟨[⟨_, _, _, _, some _, _, _⟩], _, _⟩ | ⟨[⟨_, _, _, _, none, some _, _⟩], _, _⟩
  | ⟨[⟨_, _, _, _, none, none, some _⟩], _, _⟩ | ⟨[], _, _⟩ | ⟨_ :: _ :: _, _, _⟩ =>
    guardStep (evalStepV2 p s) next post

private theorem symCoreCallV2_sound {mem : MemoryState} {op : CoreCallOp}
    {tvs : List (MirTy × Val)} {dstTy : MirTy}
    {K : Val → MemoryState → Prop} (h : symCoreCallV2 mem op tvs dstTy K) :
    ∃ res m2, execCoreCallOpWithMemOutcome mem op tvs dstTy = .ok res m2 ∧
      K res m2 := by
  dsimp only [symCoreCallV2] at h
  cases hRO : isReadOnlySliceOp op with
  | false => rw [hRO] at h; exact guardCore_elim h
  | true =>
    rw [hRO] at h
    let ⟨res, hRes, hK⟩ := guardSome_elim h
    have hExec : execReadOnlySliceOpV2 mem op tvs dstTy = some res := by
      change (match evalTypedSymValsV2 [] (concTypedValsV2 tvs) with
        | some tvs => execReadOnlySliceOpV2 mem op tvs dstTy | none => none) =
        some res at hRes
      rw [evalTypedSymValsV2_conc] at hRes; exact hRes
    exact ⟨res, mem, execCoreCallOpWithMemOutcome_of_readOnlySliceOp hExec, hK⟩

private theorem evalTerminatorV2_switchInt_eq {body : Body} {bb : BasicBlock}
    {frame : FrameState} {mem m1 : MemoryState} {cm : CallerMemory}
    {ps : PanicStrategy} {hl oc : Bool} {discr : Operand}
    {targets : SwitchTargets} {dv : Val} {l1 : List LocalSlot}
    {target : BasicBlockId}
    (hTerm : bb.terminator = .switchInt discr targets)
    (hOp : evalPrimitiveOperandV2 body.locals frame.locals mem discr =
      .ok (dv, l1, m1))
    (hTgt : switchTargetV2 dv targets = .ok target) :
    evalTerminatorV2 body bb frame mem cm ps hl oc =
      jumpToBlock { frame with locals := l1 } m1 cm target := by
  unfold evalTerminatorV2; rw [hTerm]; dsimp only; rw [hOp]
  cases dv <;> first
    | cases hTgt
    | (dsimp only [switchTargetV2] at hTgt; dsimp only; rw [hTgt])

private theorem guardStep_of_eq {p : Program} {s : State}
    {r : StepResult State TerminalOut} {next : State → Prop}
    {post : TerminalOut → Prop} (hEq : evalStepV2 p s = r)
    (h : guardStep r next post) :
    (∃ s', evalStepV2 p s = .step s' ∧ next s') ∨
      (∃ out, evalStepV2 p s = .done out ∧ post out) := by
  rw [hEq]; exact guardStep_elim h

private theorem symTermV2_sound {p : Program} {post : TerminalOut → Prop}
    {next : State → Prop} {body : Body} {bb : BasicBlock} {defId : DefId}
    {b i : Nat} {locals : List LocalSlot} {cm : CallerMemory} {m : MemoryState}
    (hBody : Trusted.MirSemantics.getElem? p.bodies defId = some body)
    (hBB : Trusted.MirSemantics.getElem? body.basicBlocks b = some bb)
    (hStmt : Trusted.MirSemantics.getElem? bb.statements i = none)
    (hEnd : Nat.beq i bb.statements.length = true)
    (h : symTermV2 p post next body bb defId b i locals cm m) :
    (∃ s', evalStepV2 p (stateV2 (frameV2 defId b i locals) cm m) = .step s' ∧ next s') ∨
      (∃ out, evalStepV2 p (stateV2 (frameV2 defId b i locals) cm m) = .done out ∧ post out) := by
  dsimp only [symTermV2] at h
  cases hTerm : bb.terminator with
  | return_ =>
    rw [hTerm] at h; dsimp only at h
    have hEq := evalStepV2_term (p := p) (locals := locals) (cm := cm) (m := m)
      hBody hBB hStmt hEnd (by rw [hTerm]; rfl)
    cases hCl : bb.cleanup with
    | true => rw [hCl] at h; exact False.elim h
    | false =>
      rw [hCl] at h; dsimp only at h
      cases hTgt : immReturnTarget? body.locals locals with
      | none => rw [hTgt] at h; exact guardStep_of_eq hEq h
      | some t => cases t with | mk retTy v =>
        rw [hTgt] at h; let ⟨hRetTy, hSl⟩ := immReturnTarget?_inv hTgt
        let ⟨hNoRo, h1⟩ := guardB_elim h; let ⟨hStay, h2⟩ := guardB_elim h1
        let ⟨hValid, h3⟩ := guardB_elim h2; let ⟨hDisj, hPost⟩ := guardB_elim h3
        refine .inr ⟨_, ?_, hPost⟩; rw [hEq]
        exact evalTerminatorV2_return_ok_of_noRodata hTerm hCl hRetTy hSl
          (bool_not_true hNoRo) hStay hValid hDisj
  | switchInt discr targets =>
    rw [hTerm] at h; let ⟨(dv, l1, m1), hOp, h1⟩ := guardOk_elim h
    let ⟨target, hTgt, hNext⟩ := guardOk_elim h1; refine .inl ⟨_, ?_, hNext⟩
    rw [evalStepV2_term hBody hBB hStmt hEnd (by rw [hTerm]; rfl)]
    exact evalTerminatorV2_switchInt_eq hTerm hOp hTgt
  | coreCall op cargs dst optTarget uw =>
    rw [hTerm] at h; dsimp only at h
    have hEq := evalStepV2_term (p := p) (locals := locals) (cm := cm) (m := m)
      hBody hBB hStmt hEnd (by rw [hTerm]; rfl)
    cases dst with | mk dl dproj => cases dproj with
      | cons _ _ => exact guardStep_of_eq hEq h
      | nil => cases optTarget with
        | none => exact guardStep_of_eq hEq h
        | some target =>
          dsimp only at h; let ⟨dstTy, hDstTy, h1⟩ := guardSome_elim h
          let ⟨(tvs, l1, m1), hArgs, h2⟩ := guardOk_elim h1
          let ⟨res, m2, hExec, h3⟩ := symCoreCallV2_sound h2
          let ⟨l2, m3, hW, ⟨old, hOld, hLive⟩, hNext⟩ := symWriteLocalV2_sound h3
          refine .inl ⟨_, ?_, hNext⟩
          rw [hEq]; unfold evalTerminatorV2; rw [hTerm]; dsimp only
          rw [hDstTy]; dsimp only; rw [hArgs]; dsimp only; rw [hOld, hExec]; dsimp only
          unfold writePlaceV2; rw [resolvePlaceDestV2_local_ok]; dsimp only; rw [hW]
          cases hLive with
          | inl hI => let ⟨_, hE⟩ := hI; subst hE; rfl
          | inr hR => cases hR with
            | inl hP => let ⟨_, hE⟩ := hP; subst hE; rfl
            | inr hM => let ⟨_, hE⟩ := hM; subst hE; rfl
  | call _ _ _ _ _ | callNe _ _ _ _ _ => rw [hTerm] at h; exact guardStep_elim h
  | goto _ | unreachable | unwindResume | assert _ _ _ _ _
  | sysrootCall _ _ _ _ _ | drop _ _ _ | unsupported =>
    rw [hTerm] at h
    exact guardStep_of_eq (evalStepV2_term hBody hBB hStmt hEnd (by rw [hTerm]; rfl)) h

private theorem symStepV2_single_sound {p : Program} {post : TerminalOut → Prop}
    {next : State → Prop} {defId : DefId} {b i : Nat} {locals : List LocalSlot}
    {cm : CallerMemory} {m : MemoryState}
    (h : symStepV2 p post next (stateV2 (frameV2 defId b i locals) cm m)) :
    (∃ s', evalStepV2 p (stateV2 (frameV2 defId b i locals) cm m) = .step s' ∧ next s') ∨
      (∃ out, evalStepV2 p (stateV2 (frameV2 defId b i locals) cm m) = .done out ∧ post out) := by
  let ⟨body, hBody, h1⟩ := guardSome_elim h; let ⟨bb, hBB, h2⟩ := guardSome_elim h1
  cases hStmt : Trusted.MirSemantics.getElem? bb.statements i with
  | none =>
    rw [hStmt] at h2; let ⟨hEnd, h3⟩ := guardB_elim h2
    exact symTermV2_sound hBody hBB hStmt hEnd h3
  | some stmt =>
    rw [hStmt] at h2
    have hEq := evalStepV2_stmt (p := p) (locals := locals) (cm := cm) (m := m) hBody hBB hStmt
    cases stmt with
    | assign dst rv => cases dst with | mk lid proj => cases proj with
      | cons _ _ => exact guardStep_of_eq hEq h2
      | nil =>
        dsimp only at h2; let ⟨ty, hTy, h3⟩ := guardSome_elim h2
        let ⟨v, l1, m1, hRv, h4⟩ := symRvalueV2_sound h3
        let ⟨l2, m2, hW, _, h5⟩ := symWriteLocalV2_sound h4
        let ⟨_, hHaz, hNext⟩ := guardOk_elim h5; refine .inl ⟨_, ?_, hNext⟩
        have hPlaceTy : placeStaticTyV2 body.locals ⟨lid, []⟩ = some ty := by
          unfold placeStaticTyV2; rw [hTy]
        exact evalStepV2_assign_local hBody hBB hStmt hPlaceTy hRv hW hHaz
    | storageLive _ | storageDead _ | nop | unsupported => exact guardStep_of_eq hEq h2

/-- Soundness of one guarded step: `evalStepV2` takes the same step or
finishes with an outcome satisfying `post`. -/
theorem symStepV2_sound {p : Program} {post : TerminalOut → Prop}
    {next : State → Prop} {s : State} (h : symStepV2 p post next s) :
    (∃ s', evalStepV2 p s = .step s' ∧ next s') ∨
      (∃ out, evalStepV2 p s = .done out ∧ post out) := by
  cases s with
  | mk frames cm m =>
    cases frames with
    | nil => exact guardStep_elim h
    | cons f rest =>
      cases f with
      | mk defId b i locals so rd rt =>
        cases rest <;> cases so <;> cases rd <;> cases rt <;> first
          | exact guardStep_elim h | exact symStepV2_single_sound h

/-! ## 4. Composable Runs and Whole-Body Combinators

`rebuildStateV2` rebuilds the statement index and locals spine before every
step so stored guard proof terms stay linear in one state size. -/

inductive RebuiltV2 (α : Type) where | mk (val : α)

@[expose] def rebuildNatV2 : Nat → RebuiltV2 Nat
  | 0 => .mk 0 | n + 1 => match rebuildNatV2 n with | .mk n' => .mk (Nat.succ n')

@[expose] def rebuildOptV2 {α : Type} : Option α → RebuiltV2 (Option α)
  | none => .mk none | some a => .mk (some a)

@[expose] def rebuildLocalsV2 : List LocalSlot → RebuiltV2 (List LocalSlot)
  | [] => .mk [] | sl :: r => match rebuildLocalsV2 r with | .mk r' => .mk (sl :: r')

@[expose] def rebuildFramesV2 : List FrameState → RebuiltV2 (List FrameState)
  | [] => .mk []
  | ⟨d0, b0, i0, l0, so0, rd0, rt0⟩ :: rest =>
    match rebuildNatV2 d0, rebuildNatV2 b0, rebuildNatV2 i0, rebuildLocalsV2 l0,
      rebuildOptV2 so0, rebuildOptV2 rd0, rebuildOptV2 rt0, rebuildFramesV2 rest with
    | .mk d, .mk b, .mk i, .mk l, .mk so, .mk rd, .mk rt, .mk r' =>
      .mk (⟨d, b, i, l, so, rd, rt⟩ :: r')

@[expose] def rebuildStateV2 : State → RebuiltV2 State
  | ⟨frames, cm, m⟩ => match rebuildFramesV2 frames with | .mk fs => .mk ⟨fs, cm, m⟩

private theorem rebuildNatV2_eq : ∀ n : Nat, rebuildNatV2 n = .mk n
  | 0 => rfl
  | n + 1 => by
    change (match rebuildNatV2 n with | .mk n' => RebuiltV2.mk (Nat.succ n')) = _
    rw [rebuildNatV2_eq n]

private theorem rebuildOptV2_eq {α : Type} (o : Option α) : rebuildOptV2 o = .mk o := by
  cases o <;> rfl

private theorem rebuildLocalsV2_eq : ∀ l : List LocalSlot, rebuildLocalsV2 l = .mk l
  | [] => rfl
  | sl :: r => by
    change (match rebuildLocalsV2 r with | .mk r' => RebuiltV2.mk (sl :: r')) = _
    rw [rebuildLocalsV2_eq r]

private theorem rebuildFramesV2_eq : ∀ fs : List FrameState, rebuildFramesV2 fs = .mk fs
  | [] => rfl
  | ⟨d0, b0, i0, l0, so0, rd0, rt0⟩ :: rest => by
    change (match rebuildNatV2 d0, rebuildNatV2 b0, rebuildNatV2 i0, rebuildLocalsV2 l0,
        rebuildOptV2 so0, rebuildOptV2 rd0, rebuildOptV2 rt0, rebuildFramesV2 rest with
      | .mk d, .mk b, .mk i, .mk l, .mk so, .mk rd, .mk rt, .mk r' =>
        RebuiltV2.mk (FrameState.mk d b i l so rd rt :: r')) = _
    rw [rebuildNatV2_eq, rebuildNatV2_eq, rebuildNatV2_eq, rebuildLocalsV2_eq,
      rebuildOptV2_eq, rebuildOptV2_eq, rebuildOptV2_eq, rebuildFramesV2_eq rest]

theorem rebuildStateV2_eq (s : State) : rebuildStateV2 s = .mk s := by
  cases s with | mk frames cm m =>
    change (match rebuildFramesV2 frames with | .mk fs => RebuiltV2.mk (State.mk fs cm m)) = _
    rw [rebuildFramesV2_eq]

/-- Run up to `k` guarded steps from `s`, handing any surviving state to `cont`
and any earlier terminal outcome to `post`. -/
@[expose] noncomputable def symStepsV2 (p : Program) (post : TerminalOut → Prop)
    (cont : State → Prop) (k : Nat) (s : State) : Prop :=
  @Nat.rec (fun _ => State → Prop) cont
    (fun _ ih st => @RebuiltV2.rec State (fun _ => Prop)
      (fun st' => symStepV2 p post ih st') (rebuildStateV2 st)) k s

/-- Run at most `fuel` guarded steps from `s`; every leaf satisfies `post`. -/
@[expose] noncomputable def symRunV2 (p : Program) (post : TerminalOut → Prop)
    (fuel : Nat) (s : State) : Prop := symStepsV2 p post (fun _ => False) fuel s

private theorem symStepsV2_step_unfold {p : Program} {post : TerminalOut → Prop}
    {cont : State → Prop} {k : Nat} {s : State}
    (h : symStepsV2 p post cont (k + 1) s) :
    symStepV2 p post (symStepsV2 p post cont k) s := by
  change @RebuiltV2.rec State (fun _ => Prop)
    (fun st' => symStepV2 p post (symStepsV2 p post cont k) st') (rebuildStateV2 s) at h
  rw [rebuildStateV2_eq] at h; exact h

theorem symStepsV2_execOutcome {p : Program} {post post' : TerminalOut → Prop}
    {cont : State → Prop} {k2 : Nat} (hImp : ∀ o, post o → post' o)
    (hCont : ∀ s', cont s' → execOutcomeStateV2 p post' (fun _ => False) k2 s') :
    ∀ (k1 : Nat) (s : State), symStepsV2 p post cont k1 s →
      execOutcomeStateV2 p post' (fun _ => False) (k1 + k2) s
  | 0, s, h => by rw [Nat.zero_add]; exact hCont s h
  | k1 + 1, s, h => by
    rw [Nat.succ_add]
    exact match symStepV2_sound (symStepsV2_step_unfold h) with
      | .inl ⟨s', hS, hN⟩ =>
        execOutcomeStateV2_step hS (symStepsV2_execOutcome hImp hCont k1 s' hN)
      | .inr ⟨out, hD, hP⟩ => execOutcomeStateV2_done hD (hImp out hP)

/-- Chunked soundness: splits long runs at any intermediate predicate `cont`. -/
theorem symStepsV2_sound {p : Program} {post post' : TerminalOut → Prop}
    {cont : State → Prop} (hImp : ∀ o, post o → post' o)
    (hCont : ∀ s', cont s' → RunsV2 p post' s') :
    ∀ (k : Nat) (s : State), symStepsV2 p post cont k s → RunsV2 p post' s
  | 0, _, h => hCont _ h
  | k + 1, _, h =>
    match symStepV2_sound (symStepsV2_step_unfold h) with
    | .inl ⟨s', hS, hN⟩ => runsV2_step hS (symStepsV2_sound hImp hCont k s' hN)
    | .inr ⟨out, hD, hP⟩ => runsV2_done hD (hImp out hP)

theorem symRunV2_execOutcome {p : Program} {post post' : TerminalOut → Prop}
    (hImp : ∀ o, post o → post' o) (fuel : Nat) (s : State)
    (h : symRunV2 p post fuel s) : execOutcomeStateV2 p post' (fun _ => False) fuel s := by
  have hE := symStepsV2_execOutcome (k2 := 0) hImp (fun _ hF => False.elim hF) fuel s h
  rw [Nat.add_zero] at hE; exact hE

theorem symRunV2_sound {p : Program} {post post' : TerminalOut → Prop}
    (hImp : ∀ o, post o → post' o) (fuel : Nat) (s : State)
    (h : symRunV2 p post fuel s) : RunsV2 p post' s :=
  ⟨fuel, symRunV2_execOutcome hImp fuel s h⟩

@[expose] noncomputable def entryStateV2 (defId : DefId) (body : Body) (q : Query) : State :=
  stateV2 (frameV2 defId 0 0 (initLocalsLoop body q.args 0 body.locals)) q.callerMem
    (entryMemoryForArgsV2 q.callerMem ((body.locals.drop 1).take body.argumentCount) q.args)

@[expose] noncomputable def SymReturnsV2 (p : Program) (defId : DefId)
    (body : Body) (fuel : Nat) (q : Query) (ret : Val) : Prop :=
  symRunV2 (entryProgForBody p defId)
    (fun o => ∃ locals, o = .returned
      ⟨ret, extractReturnMemoryV2 q.callerMem (entryStateV2 defId body q).mem locals⟩)
    fuel (entryStateV2 defId body q)

/-- Exact-fuel `execProgV2` result on one valid entry. -/
theorem symRunV2_exec {p : Program} {defId : DefId} {body : Body}
    {q : Query} {ret : Val} {fuel : Nat}
    (hBody : Trusted.MirSemantics.getElem? p.bodies defId = some body)
    (hAdm : BodyStaticAdmittedV2 p body = true) (hValid : ValidEntryArgsV2 body q)
    (hRun : SymReturnsV2 p defId body fuel q ret) :
    execProgV2 (entryProgForBody p defId) fuel q (fun o => o = .returned ⟨ret, q.callerMem⟩) := by
  let ctx : BodyCtx := ⟨p, defId, body⟩
  have hInit : initStateV2 (entryProgForBody p defId) q = .ok (entryStateV2 defId body q) :=
    ctx.initStateV2_ok_frameV2_forArgs hBody hAdm hValid
  unfold execProgV2; rw [hInit]
  exact symRunV2_execOutcome (fun o hO => by
    let ⟨locals, hEq⟩ := hO; rw [hEq]
    exact congrArg (fun cm => TerminalOut.returned ⟨ret, cm⟩)
      (extractReturnMemoryV2_entryForArgs _ _ _ _ hValid.1)) fuel _ hRun

/-- Whole-body result on one valid entry. -/
theorem symRunV2_returns {p : Program} {defId : DefId} {body : Body}
    {q : Query} {ret : Val} {fuel : Nat}
    (hBody : Trusted.MirSemantics.getElem? p.bodies defId = some body)
    (hAdm : BodyStaticAdmittedV2 p body = true) (hValid : ValidEntryArgsV2 body q)
    (hRun : SymReturnsV2 p defId body fuel q ret) :
    WellFormedV2 (entryProgForBody p defId) q ∧
      BehaviorV2 (entryProgForBody p defId) q (.returned ⟨ret, q.callerMem⟩) ∧
      SatisfiesPostV2 (entryProgForBody p defId) q (fun o => o = .returned ⟨ret, q.callerMem⟩) := by
  let ⟨hWf, hBeh, _, hPost⟩ := spec_and_behaviorV2_of_exec_eq (symRunV2_exec hBody hAdm hValid hRun)
  exact ⟨hWf, hBeh, hPost _ rfl⟩

/-- Whole-body exact-return specification paired with `BodyVerifiedV2`. -/
@[expose] def BodyReturnsExactV2 (p : Program) (defId : DefId) (body : Body)
    (safety : Query → Prop) (ret : Query → Val) : Prop :=
  BodyVerifiedV2 p defId body safety ∧
    ∀ q, ValidEntryArgsV2 body q →
      BehaviorV2 (entryProgForBody p defId) q (.returned ⟨ret q, q.callerMem⟩) ∧
      SatisfiesPostV2 (entryProgForBody p defId) q (fun o => o = .returned ⟨ret q, q.callerMem⟩)

/-- Whole-body result on every valid entry returning `ret q`. -/
theorem symBodyReturnsV2 {p : Program} {defId : DefId} {body : Body}
    {safety : Query → Prop} {fuel : Nat} {ret : Query → Val}
    (hBody : Trusted.MirSemantics.getElem? p.bodies defId = some body)
    (hAdm : BodyStaticAdmittedV2 p body = true)
    (hRun : ∀ q, ValidEntryArgsV2 body q → SymReturnsV2 p defId body fuel q (ret q)) :
    BodyReturnsExactV2 p defId body safety ret :=
  ⟨⟨hBody, hAdm, fun q hV _ => (symRunV2_returns hBody hAdm hV (hRun q hV)).1⟩,
    fun q hV => (symRunV2_returns hBody hAdm hV (hRun q hV)).2⟩

/-- Constant-returning body combinator. -/
theorem symBodyConstV2 {p : Program} {defId : DefId} {body : Body} {safety : Query → Prop}
    {fuel : Nat} {val : Val} (hBody : Trusted.MirSemantics.getElem? p.bodies defId = some body)
    (hAdm : BodyStaticAdmittedV2 p body = true)
    (hRun : ∀ q, ValidEntryArgsV2 body q → SymReturnsV2 p defId body fuel q val) :
    BodyReturnsExactV2 p defId body safety (fun _ => val) := symBodyReturnsV2 hBody hAdm hRun

/-- Unit-returning body combinator. -/
theorem symBodyUnitV2 {p : Program} {defId : DefId} {body : Body} {safety : Query → Prop}
    {fuel : Nat} (hBody : Trusted.MirSemantics.getElem? p.bodies defId = some body)
    (hAdm : BodyStaticAdmittedV2 p body = true)
    (hRun : ∀ q, ValidEntryArgsV2 body q → SymReturnsV2 p defId body fuel q .unit) :
    BodyReturnsExactV2 p defId body safety (fun _ => .unit) := symBodyConstV2 hBody hAdm hRun

/-- Expression-lifted body combinator (`PureLift.MirBridge` style). -/
theorem symBodyExprV2 {p : Program} {defId : DefId} {body : Body}
    {safety : Query → Prop} {fuel : Nat} (expr : SymExprV2)
    (hBody : Trusted.MirSemantics.getElem? p.bodies defId = some body)
    (hAdm : BodyStaticAdmittedV2 p body = true)
    (hRun : ∀ q, ValidEntryArgsV2 body q →
      ∃ v, expr.eval q.args (entryStateV2 defId body q).mem = some v ∧
        SymReturnsV2 p defId body fuel q v) :
    BodyVerifiedV2 p defId body safety ∧ ∀ q, ValidEntryArgsV2 body q →
      ∃ v, expr.eval q.args (entryStateV2 defId body q).mem = some v ∧
        BehaviorV2 (entryProgForBody p defId) q (.returned ⟨v, q.callerMem⟩) ∧
        SatisfiesPostV2 (entryProgForBody p defId) q (fun o => o = .returned ⟨v, q.callerMem⟩) := by
  refine ⟨⟨hBody, hAdm, fun q hV _ => ?_⟩, fun q hV => ?_⟩
  · let ⟨_, _, hR⟩ := hRun q hV; exact (symRunV2_returns hBody hAdm hV hR).1
  · let ⟨v, hE, hR⟩ := hRun q hV; let ⟨_, hB, hP⟩ := symRunV2_returns hBody hAdm hV hR
    exact ⟨v, hE, hB, hP⟩

/-- Single byte-slice reference identity/reborrow combinator giving exact-fuel
`execProgV2` on every valid entry. -/
theorem symBodySliceRefIdV2_exec {p : Program} {defId : DefId} {body : Body}
    {reqMut : Mutability} {fuel : Nat}
    (hBody : Trusted.MirSemantics.getElem? p.bodies defId = some body)
    (hAdm : BodyStaticAdmittedV2 p body = true)
    (hParams : (body.locals.drop 1).take body.argumentCount =
      [.ref reqMut (.slice (.int .i8 false))])
    (hRun : ∀ (aid : Option AllocId) (off len : UInt64) (cm : CallerMemory),
      refValidInMem (entryMemoryWithCaller cm) reqMut (.slice (.int .i8 false))
        (.slicePtr ⟨aid, off, .isize⟩ len) = .ok () →
      SymReturnsV2 p defId body fuel ⟨[.slicePtr ⟨aid, off, .isize⟩ len], cm⟩
        (.slicePtr ⟨aid, off, .isize⟩ len))
    (q : Query) (hValid : ValidEntryArgsV2 body q) :
    ∃ ptr len, q.args = [.slicePtr ptr len] ∧
      execProgV2 (entryProgForBody p defId) fuel q
        (fun o => o = .returned ⟨.slicePtr ptr len, q.callerMem⟩) := by
  let ⟨aid, off, len, hArgs, _, hRef⟩ := validEntryArgsV2_slice_u8_inv hParams hValid
  cases q with | mk args cm =>
    dsimp only at hArgs; subst hArgs
    exact ⟨_, _, rfl, symRunV2_exec hBody hAdm hValid (hRun aid off len cm hRef)⟩

/-! ## 5. Self-Test Canaries -/

namespace MemAndSwitchCanaries

@[expose] def mkCanaryProg (id : String) (isUnsafe : Bool) (argCount : Nat)
    (locals : List MirTy) (bbs : List BasicBlock) : Program :=
  { pointerWidthBits := 64, mirProfileVersion := 2, scope := .unit
    bodies := [{
      identity := id, isUnsafe := isUnsafe, argumentCount := argCount
      locals := locals, basicBlocks := bbs }] }

@[expose] def triEnum : EnumTy :=
  { id := 7, discrWidth := .isize, discrSigned := true
    tagRepr := .scalar .i8 false, discriminants := [0, 1, 2] }

@[expose] def retU8 (n : BitVec 128) : BasicBlock :=
  { statements := [.assign ⟨0, []⟩ (.use (.constant ⟨.int .i8 false, .scalar n⟩))]
    terminator := .return_ }

/-- `fn classify(x: &Tri) -> u8 { match *x { A => 10, B => 20, C => 30 } }`. -/
@[expose] def classifyProg : Program :=
  mkCanaryProg "canary::classify" false 1
    [.int .i8 false, .ref .shared (.enum triEnum), .int .isize true]
    [ { statements := [.assign ⟨2, []⟩ (.discriminant ⟨1, [.deref]⟩)]
        terminator := .switchInt (.move ⟨2, []⟩)
          ⟨[(BitVec.ofNat 128 0, 1), (BitVec.ofNat 128 1, 2)], 3⟩ }
    , retU8 10, retU8 20, retU8 30 ]

/-- Positive: `classify` takes the branch matching `*x`. -/
theorem classify_branches (cm : CallerMemory) (m : MemoryState) (aid : AllocId)
    (off : UInt64) (i : Nat) (hi : i = 0 ∨ i = 1 ∨ i = 2)
    (hLoad : loadIndirectV2 m (.enum triEnum) ⟨aid, off.toNat⟩ =
      .ok (some (.enumVal triEnum i))) :
    RunsV2 classifyProg (fun o => ∃ l, o = .returned
      ⟨.scalar ⟨.i8, false, BitVec.ofNat 128 (10 * (i + 1))⟩, extractReturnMemoryV2 cm m l⟩)
      (stateV2 (frameV2 0 0 0 [.immediate none,
        .immediate (some (.ptr ⟨some aid, off, .isize⟩)), .immediate none]) cm m) := by
  cases hi with
  | inl h =>
    subst h; exact symRunV2_sound (fun _ h => h) 4 _
      (guardSome_intro (SymExprV2.eval_load hLoad) ⟨_, rfl⟩)
  | inr h => cases h with
    | inl h =>
      subst h; exact symRunV2_sound (fun _ h => h) 4 _
        (guardSome_intro (SymExprV2.eval_load hLoad) ⟨_, rfl⟩)
    | inr h =>
      subst h; exact symRunV2_sound (fun _ h => h) 4 _
        (guardSome_intro (SymExprV2.eval_load hLoad) ⟨_, rfl⟩)

/-- Negative: no-provenance pointer fails `SymExprV2.load` and `symRunV2`. -/
theorem load_no_provenance_rejected (cm : CallerMemory) (m : MemoryState)
    (off : UInt64) (post : TerminalOut → Prop) :
    (SymExprV2.load (.enum triEnum) (.conc (.ptr ⟨none, off, .isize⟩))).eval [] m = none ∧
      ¬ symRunV2 classifyProg post 4 (stateV2 (frameV2 0 0 0 [.immediate none,
        .immediate (some (.ptr ⟨none, off, .isize⟩)), .immediate none]) cm m) := ⟨rfl, fun h => h⟩

/-- `fn deref_twice(pp: &&u8) -> u8 { **pp }`: `.ref` and scalar deref. -/
@[expose] def derefTwiceProg : Program :=
  mkCanaryProg "canary::deref_twice" false 1
    [.int .i8 false, .ref .shared (.ref .shared (.int .i8 false)), .ref .shared (.int .i8 false)]
    [{ statements := [.assign ⟨2, []⟩ (.use (.copy ⟨1, [.deref]⟩)),
         .assign ⟨0, []⟩ (.use (.copy ⟨2, [.deref]⟩))], terminator := .return_ }]

/-- Positive: dereferencing `&&u8` checks inner `&u8`, then loads `u8`. -/
theorem deref_ref_and_scalar (cm : CallerMemory) (m : MemoryState)
    (aOuter aInner : AllocId) (oOuter oInner : UInt64) (b : BitVec 128)
    (hOuter : loadIndirectV2 m (.ref .shared (.int .i8 false))
        ⟨aOuter, oOuter.toNat⟩ = .ok (some (.ptr ⟨some aInner, oInner, .isize⟩)))
    (hInnerRef : refsValidInMem m (.ref .shared (.int .i8 false))
        (.ptr ⟨some aInner, oInner, .isize⟩) = true)
    (hInner : loadIndirectV2 m (.int .i8 false) ⟨aInner, oInner.toNat⟩ =
      .ok (some (.scalar ⟨.i8, false, b⟩)))
    (hChk : checkValV2 (.scalar ⟨.i8, false, b⟩) (.int .i8 false) = true) :
    RunsV2 derefTwiceProg (fun o => ∃ l, o = .returned
      ⟨.scalar ⟨.i8, false, b⟩, extractReturnMemoryV2 cm m l⟩)
      (stateV2 (frameV2 0 0 0 [.immediate none,
        .immediate (some (.ptr ⟨some aOuter, oOuter, .isize⟩)), .immediate none]) cm m) :=
  symRunV2_sound (fun _ h => h) 3 _
    (guardSome_intro (SymExprV2.eval_load hOuter) (guardB_intro hInnerRef
      (guardSome_intro (SymExprV2.eval_load hInner) (guardB_intro hChk ⟨_, rfl⟩))))

@[expose] def bytesMem : CallerMemory :=
  ⟨[{ allocId := 1, alignLog2 := 0, mutability := .shared
      bytes := [.init 1, .init 2, .init 3, .init 4] }]⟩

@[expose] def u8SliceRef : MirTy := .ref .shared (.slice (.int .i8 false))

/-- `fn slice_ops(s: &[u8], n: usize) -> u8`: exercises `rangeTo`, `rangeFrom`,
`get_unchecked(..n)`, `len`, `is_empty`, `get_unchecked(1..)`, and
`get_unchecked(0)` via `SymExprV2.coreCall`, then loads the byte. -/
@[expose] def sliceOpsProg : Program :=
  mkCanaryProg "canary::slice_ops" true 2
    [.int .i8 false, u8SliceRef, .int .isize false, .rangeTo (.int .isize false), u8SliceRef,
      .int .isize false, .bool, .rangeFrom (.int .isize false), u8SliceRef,
      .ref .shared (.int .i8 false)]
    [ { statements := [.assign ⟨3, []⟩ (.aggregateRangeTo (.int .isize false) (.copy ⟨2, []⟩))]
        terminator := .coreCall .sliceGetUncheckedRangeTo [.copy ⟨1, []⟩, .move ⟨3, []⟩]
          ⟨4, []⟩ (some 1) .continue_ }
    , { statements := []
        terminator := .coreCall .sliceLen [.copy ⟨4, []⟩] ⟨5, []⟩ (some 2) .continue_ }
    , { statements := []
        terminator := .coreCall (.sliceIsEmpty (.int .i8 false)) [.copy ⟨4, []⟩]
          ⟨6, []⟩ (some 3) .continue_ }
    , { statements := [.assign ⟨7, []⟩ (.aggregateRangeFrom (.int .isize false)
          (.constant ⟨.int .isize false, .scalar (BitVec.ofNat 128 1)⟩))]
        terminator := .coreCall .sliceGetUncheckedRangeFrom [.move ⟨4, []⟩, .move ⟨7, []⟩]
          ⟨8, []⟩ (some 4) .continue_ }
    , { statements := [], terminator := .coreCall .sliceGetUncheckedIndex
          [.move ⟨8, []⟩, .constant ⟨.int .isize false, .scalar (BitVec.ofNat 128 0)⟩]
          ⟨9, []⟩ (some 5) .continue_ }
    , { statements := [.assign ⟨0, []⟩ (.use (.copy ⟨9, [.deref]⟩))], terminator := .return_ } ]

@[expose] noncomputable def sliceOpsState (n : Nat) : State :=
  stateV2 (frameV2 0 0 0 [.immediate none,
    .immediate (some (.slicePtr ⟨some 1, 0, .isize⟩ 4)),
    .immediate (some (.scalar ⟨.isize, false, BitVec.ofNat 128 n⟩)),
    .immediate none, .immediate none, .immediate none, .immediate none,
    .immediate none, .immediate none, .immediate none])
    bytesMem (entryMemoryWithCaller bytesMem)

/-- Positive: `slice_ops(&[1,2,3,4], 3)` runs all five read-only slice ops and
loads byte `2`, chunked via `symStepsV2_sound`. -/
theorem slice_ops_in_bounds_and_chunked :
    RunsV2 sliceOpsProg (fun o => ∃ l, o = .returned ⟨.scalar ⟨.i8, false, BitVec.ofNat 128 2⟩,
      extractReturnMemoryV2 bytesMem (entryMemoryWithCaller bytesMem) l⟩) (sliceOpsState 3) :=
  symStepsV2_sound (fun _ h => h) (fun s' hC => symRunV2_sound (fun _ h => h) 6 s' hC) 4 _ ⟨_, rfl⟩

/-- Negative: out-of-bounds `get_unchecked(..5)` on a 4-byte slice fails. -/
theorem slice_out_of_bounds_rejected (post : TerminalOut → Prop) :
    ¬ symRunV2 sliceOpsProg post 10 (sliceOpsState 5) := fun h => h

@[expose] def badReborrowProg : Program :=
  mkCanaryProg "canary::bad_reborrow" true 1 [.ref .mut (.slice (.int .i8 false)), u8SliceRef]
    [{ statements := [.assign ⟨0, []⟩ (.ref .mut ⟨1, [.deref]⟩)], terminator := .return_ }]

/-- Negative: reborrowing `&mut (*x)` from `x : &[u8]` fails closed. -/
theorem shared_to_mut_reborrow_rejected (cm : CallerMemory) (m : MemoryState)
    (v : Val) (post : TerminalOut → Prop) :
    ¬ symRunV2 badReborrowProg post 2
      (stateV2 (frameV2 0 0 0 [.immediate none, .immediate (some v)]) cm m) := fun h => h

end MemAndSwitchCanaries

end Anneal.MirSymExec.V2

end
