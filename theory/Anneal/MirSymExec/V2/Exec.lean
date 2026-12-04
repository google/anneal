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
public import Init.Data.List.Basic
public import Init.Control.Except
public import Trusted.MirAst
public import Trusted.MirSemantics
public import Anneal.InitLemmas
public import Anneal.MirWp
public import Anneal.MirWp.V2Memory
public import Anneal.MirSymExec.V2.BinTreeLocals
public import Anneal.MirSymExec.V2.MemLaws
public import Anneal.MirSymExec.V2.Values

public section

/-!
# Stage A — Kernel-Reducible Profile v2 Symbolic Executor (`Anneal.MirSymExec.V2.Exec`)

Pass-1 (`0` `._unsafe_rec`, `0` `_sparseCasesOn`, `0` `AST_REC`,
`{propext}`-only) syntax-directed symbolic executor (`symExecTreeV2`) over
`BinTree` locals/CFG tables and `SymMemV2` memory terms:

1. **`O(log N)` Frame & CFG Indexing:** Converts `body.locals` and
   `body.basicBlocks` into balanced `BinTree`s once at entry and executes all
   local slot reads/writes via `binTreeGet?` / `binTreeSet?`.
2. **Memory Derefs, Slices & Pointers:** Supports `[.deref]`,
   `[.deref, .constantIndex ...]`, and `[.deref, .index ...]` reads and stores
   (`SymMemV2.store`, `SymValV2.load`), `.cast .ptrToPtr` (refusing
   `*const -> *mut`), `.fakeAddressOf`, `.addressOf [.deref]`,
   `.unaryOp .ptrMetadata`, `.coreCall .ptrAdd`, `.coreCall .sliceLen`, and
   `.coreCall .memSizeOf`, failing closed on promoted `.indirect` slots or
   unprovable aliasing.
3. **Structs, Discriminants & Multi-Branch Switches:** Supports
   `.aggregateStruct`, `.constant .zeroSized` ZST structs/units/enums, struct
   `.field` copy projections (refusing `.move` of `.struct_` `.field`),
   `.discriminant`,
   integer `.switchInt` -> `.splitInt`, `.sysrootCall`, and cutpoint entry
   stepping `symExecFromCutStepV2`.
-/

namespace Anneal.MirSymExec.V2

open Trusted.MirAst Trusted.MirSemantics Anneal.InitLemmas Anneal.MirWp Anneal.SccSharding

/-! ## 1. Pure AST & Type Inspection Helpers (`0` `_sparseCasesOn`) -/

@[expose] def natElem (x : Nat) (xs : List Nat) : Bool :=
  xs.foldr (fun y acc => Nat.beq x y || acc) false

@[expose] def natPairElem (b k : Nat) (xs : List (Nat × Nat)) : Bool :=
  xs.foldr (fun y acc => (Nat.beq b y.1 && Nat.beq k y.2) || acc) false

@[expose] def isCutSiteV2 (cuts : SymCutConfigV2) (b k : Nat) : Bool :=
  (Nat.beq k 0 && natElem b cuts.cutBlocks) || natPairElem b k cuts.cutSites

/-- Total list element lookup matching `Trusted.MirSemantics.getElem?`. -/
@[expose] noncomputable def symGetElem? {α : Type} : List α → Nat → Option α
  | [], _ => none
  | x :: _, 0 => some x
  | _ :: xs, n + 1 => symGetElem? xs n

/-- Total list element update matching `Trusted.MirSemantics.setElem?`. -/
@[expose] noncomputable def symSetElem? {α : Type} :
    List α → Nat → α → Option (List α)
  | [], _, _ => none
  | _ :: xs, 0, v => some (v :: xs)
  | x :: xs, n + 1, v =>
    match symSetElem? xs n v with
    | some xs' => some (x :: xs')
    | none => none

/-- `MirTy` structural equality (`Trusted.MirAst.MirTy.beq`). -/
@[expose] noncomputable def symMirTyEq (a b : MirTy) : Bool :=
  MirTy.beq a b

@[expose] def isDerefProj : ProjectionElem → Bool
  | .deref => true
  | .field _ _ => false
  | .constantIndex _ _ _ => false
  | .downcast _ => false
  | .index _ => false
  | .unsupported => false

@[expose] def isSingleDerefProj : List ProjectionElem → Bool
  | [] => false
  | p :: rest =>
    match rest with
    | [] => isDerefProj p
    | _ :: _ => false

@[expose] def isStaticFieldOrIndexProj : ProjectionElem → Bool
  | .field _ _ => true
  | .constantIndex _ _ _ => true
  | .deref => false
  | .downcast _ => false
  | .index _ => false
  | .unsupported => false

@[expose] def isNotOffsetBinOp : BinOp → Bool
  | .add => true
  | .addUnchecked => true
  | .addWithOverflow => true
  | .sub => true
  | .subUnchecked => true
  | .subWithOverflow => true
  | .mul => true
  | .mulUnchecked => true
  | .mulWithOverflow => true
  | .div => true
  | .rem => true
  | .bitXor => true
  | .bitAnd => true
  | .bitOr => true
  | .shl => true
  | .shlUnchecked => true
  | .shr => true
  | .shrUnchecked => true
  | .eq => true
  | .lt => true
  | .le => true
  | .ne => true
  | .ge => true
  | .gt => true
  | .cmp => true
  | .offset => false

@[expose] def asIntTy? : MirTy → Option (IntWidth × Bool)
  | .int w s => some (w, s)
  | .bool => none
  | .unit => none
  | .never => none
  | .char => none
  | .ordering => none
  | .enum _ => none
  | .tuple _ => none
  | .ref _ _ => none
  | .rawPtr _ _ => none
  | .slice _ => none
  | .str => none
  | .array _ _ => none
  | .vec _ => none
  | .box _ => none
  | .rangeTo _ => none
  | .rangeFrom _ => none
  | .range _ => none
  | .option _ => none
  | .struct_ _ _ => none
  | .recAdt _ _ => none
  | .recSelf _ => none
  | .nonZero _ _ => none
  | .adtEnum _ _ => none
  | .unsupported => none

@[expose] def isCharTy : MirTy → Bool
  | .char => true
  | .bool => false
  | .int _ _ => false
  | .unit => false
  | .never => false
  | .ordering => false
  | .enum _ => false
  | .tuple _ => false
  | .ref _ _ => false
  | .rawPtr _ _ => false
  | .slice _ => false
  | .str => false
  | .array _ _ => false
  | .vec _ => false
  | .box _ => false
  | .rangeTo _ => false
  | .rangeFrom _ => false
  | .range _ => false
  | .option _ => false
  | .struct_ _ _ => false
  | .recAdt _ _ => false
  | .recSelf _ => false
  | .nonZero _ _ => false
  | .adtEnum _ _ => false
  | .unsupported => false

@[expose] def isIntCastTargetTy : MirTy → Bool
  | .int _ _ => true
  | .char => true
  | .bool => false
  | .unit => false
  | .never => false
  | .ordering => false
  | .enum _ => false
  | .tuple _ => false
  | .ref _ _ => false
  | .rawPtr _ _ => false
  | .slice _ => false
  | .str => false
  | .array _ _ => false
  | .vec _ => false
  | .box _ => false
  | .rangeTo _ => false
  | .rangeFrom _ => false
  | .range _ => false
  | .option _ => false
  | .struct_ _ _ => false
  | .recAdt _ _ => false
  | .recSelf _ => false
  | .nonZero _ _ => false
  | .adtEnum _ _ => false
  | .unsupported => false

@[expose] def asTupleFields? : MirTy → Option (List MirTy)
  | .tuple fs => some fs
  | .bool => none
  | .int _ _ => none
  | .unit => none
  | .never => none
  | .char => none
  | .ordering => none
  | .enum _ => none
  | .ref _ _ => none
  | .rawPtr _ _ => none
  | .slice _ => none
  | .str => none
  | .array _ _ => none
  | .vec _ => none
  | .box _ => none
  | .rangeTo _ => none
  | .rangeFrom _ => none
  | .range _ => none
  | .option _ => none
  | .struct_ _ _ => none
  | .recAdt _ _ => none
  | .recSelf _ => none
  | .nonZero _ _ => none
  | .adtEnum _ _ => none
  | .unsupported => none

@[expose] noncomputable def asStructFields? : MirTy → Option (List MirTy)
  | .struct_ _ fs => some fs
  | .recAdt id defn =>
    match unfoldRecV2 id defn with
    | .struct_ _ fs => some fs
    | .bool | .int _ _ | .unit | .never | .char | .ordering | .enum _
    | .tuple _ | .ref _ _ | .rawPtr _ _ | .slice _ | .str | .array _ _
    | .vec _ | .box _ | .rangeTo _ | .rangeFrom _ | .range _ | .option _
    | .recAdt _ _ | .recSelf _ | .nonZero _ _ | .adtEnum _ _ | .unsupported => none
  | .bool | .int _ _ | .unit | .never | .char | .ordering | .enum _
  | .tuple _ | .ref _ _ | .rawPtr _ _ | .slice _ | .str | .array _ _
  | .vec _ | .box _ | .rangeTo _ | .rangeFrom _ | .range _ | .option _
  | .recSelf _ | .nonZero _ _ | .adtEnum _ _ | .unsupported => none

@[expose] noncomputable def asTupleOrStructFields? : MirTy → Option (List MirTy)
  | .tuple fs => some fs
  | .struct_ _ fs => some fs
  | .recAdt id defn =>
    match unfoldRecV2 id defn with
    | .struct_ _ fs => some fs
    | .bool | .int _ _ | .unit | .never | .char | .ordering | .enum _
    | .tuple _ | .ref _ _ | .rawPtr _ _ | .slice _ | .str | .array _ _
    | .vec _ | .box _ | .rangeTo _ | .rangeFrom _ | .range _ | .option _
    | .recAdt _ _ | .recSelf _ | .nonZero _ _ | .adtEnum _ _ | .unsupported => none
  | .bool => none
  | .int _ _ => none
  | .unit => none
  | .never => none
  | .char => none
  | .ordering => none
  | .enum _ => none
  | .ref _ _ => none
  | .rawPtr _ _ => none
  | .slice _ => none
  | .str => none
  | .array _ _ => none
  | .vec _ => none
  | .box _ => none
  | .rangeTo _ => none
  | .rangeFrom _ => none
  | .range _ => none
  | .option _ => none
  | .recSelf _ => none
  | .nonZero _ _ => none
  | .adtEnum _ _ => none
  | .unsupported => none

/-- Append obligation lists while keeping `appendObs acc [] = acc`
definitionally. -/
@[expose] def appendObs (a b : List SymObligationV2) :
    List SymObligationV2 :=
  match b with
  | [] => a
  | _ :: _ => a ++ b

@[expose] def asRefTy? : MirTy → Option (Mutability × MirTy)
  | .ref m pt => some (m, pt)
  | .bool => none
  | .int _ _ => none
  | .unit => none
  | .never => none
  | .char => none
  | .ordering => none
  | .enum _ => none
  | .tuple _ => none
  | .rawPtr _ _ => none
  | .slice _ => none
  | .str => none
  | .array _ _ => none
  | .vec _ => none
  | .box _ => none
  | .rangeTo _ => none
  | .rangeFrom _ => none
  | .range _ => none
  | .option _ => none
  | .struct_ _ _ => none
  | .recAdt _ _ => none
  | .recSelf _ => none
  | .nonZero _ _ => none
  | .adtEnum _ _ => none
  | .unsupported => none

@[expose] def asPtrOrRefTy? : MirTy → Option (Bool × Mutability × MirTy)
  | .ref m pt => some (true, m, pt)
  | .rawPtr m pt => some (false, m, pt)
  | .bool => none
  | .int _ _ => none
  | .unit => none
  | .never => none
  | .char => none
  | .ordering => none
  | .enum _ => none
  | .tuple _ => none
  | .slice _ => none
  | .str => none
  | .array _ _ => none
  | .vec _ => none
  | .box _ => none
  | .rangeTo _ => none
  | .rangeFrom _ => none
  | .range _ => none
  | .option _ => none
  | .struct_ _ _ => none
  | .recAdt _ _ => none
  | .recSelf _ => none
  | .nonZero _ _ => none
  | .adtEnum _ _ => none
  | .unsupported => none

@[expose] def asRawPtrTy? : MirTy → Option (Mutability × MirTy)
  | .rawPtr m pt => some (m, pt)
  | .ref _ _ => none
  | .bool => none
  | .int _ _ => none
  | .unit => none
  | .never => none
  | .char => none
  | .ordering => none
  | .enum _ => none
  | .tuple _ => none
  | .slice _ => none
  | .str => none
  | .array _ _ => none
  | .vec _ => none
  | .box _ => none
  | .rangeTo _ => none
  | .rangeFrom _ => none
  | .range _ => none
  | .option _ => none
  | .struct_ _ _ => none
  | .recAdt _ _ => none
  | .recSelf _ => none
  | .nonZero _ _ => none
  | .adtEnum _ _ => none
  | .unsupported => none

@[expose] def asSliceTy? : MirTy → Option MirTy
  | .slice elem => some elem
  | .bool | .int _ _ | .unit | .never | .char | .ordering | .enum _
  | .tuple _ | .ref _ _ | .rawPtr _ _ | .str | .array _ _ | .vec _ | .box _
  | .rangeTo _ | .rangeFrom _ | .range _ | .option _ | .struct_ _ _
  | .recAdt _ _ | .recSelf _ | .nonZero _ _ | .adtEnum _ _ | .unsupported => none

@[expose] def isBoolTy : MirTy → Bool
  | .bool => true
  | .int _ _ => false
  | .unit => false
  | .never => false
  | .char => false
  | .ordering => false
  | .enum _ => false
  | .tuple _ => false
  | .ref _ _ => false
  | .rawPtr _ _ => false
  | .slice _ => false
  | .str => false
  | .array _ _ => false
  | .vec _ => false
  | .box _ => false
  | .rangeTo _ => false
  | .rangeFrom _ => false
  | .range _ => false
  | .option _ => false
  | .struct_ _ _ => false
  | .recAdt _ _ => false
  | .recSelf _ => false
  | .nonZero _ _ => false
  | .adtEnum _ _ => false
  | .unsupported => false

@[expose] def asTupleOrUnitTy? : MirTy → Option (Option (List MirTy))
  | .unit => some none
  | .tuple fs => some (some fs)
  | .bool => none
  | .int _ _ => none
  | .never => none
  | .char => none
  | .ordering => none
  | .enum _ => none
  | .ref _ _ => none
  | .rawPtr _ _ => none
  | .slice _ => none
  | .str => none
  | .array _ _ => none
  | .vec _ => none
  | .box _ => none
  | .rangeTo _ => none
  | .rangeFrom _ => none
  | .range _ => none
  | .option _ => none
  | .struct_ _ _ => none
  | .recAdt _ _ => none
  | .recSelf _ => none
  | .nonZero _ _ => none
  | .adtEnum _ _ => none
  | .unsupported => none

@[expose] def asArrayTy? : MirTy → Option (MirTy × Nat)
  | .array e n => some (e, n)
  | .bool => none
  | .int _ _ => none
  | .unit => none
  | .never => none
  | .char => none
  | .ordering => none
  | .enum _ => none
  | .tuple _ => none
  | .ref _ _ => none
  | .rawPtr _ _ => none
  | .slice _ => none
  | .str => none
  | .vec _ => none
  | .box _ => none
  | .rangeTo _ => none
  | .rangeFrom _ => none
  | .range _ => none
  | .option _ => none
  | .struct_ _ _ => none
  | .recAdt _ _ => none
  | .recSelf _ => none
  | .nonZero _ _ => none
  | .adtEnum _ _ => none
  | .unsupported => none

@[expose] noncomputable def enumZeroSizedDiscrConst? : MirTy → Option Val
  | .enum ety =>
    if !enumAdmitted ety then none
    else
      match ety.tagRepr, Trusted.MirSemantics.getElem? ety.discriminants 0 with
      | .zeroSized, some disc =>
        some (.scalar ⟨ety.discrWidth, ety.discrSigned,
          truncateBits ety.discrWidth (BitVec.ofNat 128 disc)⟩)
      | .zeroSized, none | .scalar _ _, _ => none
  | .bool | .int _ _ | .unit | .never | .char | .ordering
  | .tuple _ | .ref _ _ | .rawPtr _ _ | .slice _ | .str | .array _ _ | .vec _
  | .box _ | .rangeTo _ | .rangeFrom _ | .range _ | .option _ | .struct_ _ _
  | .recAdt _ _ | .recSelf _ | .nonZero _ _ | .adtEnum _ _ | .unsupported => none

@[expose] def isZstCopyReprV2 : CopyReprV2 → Bool
  | .zst _ => true
  | .scalar _ | .scalarPair _ | .memoryCopy => false

/-- Expected discriminant integer type for `.discriminant` on `srcTy` (`0`
`_sparseCasesOn`). -/
@[expose] noncomputable def symDiscrTargetTy? : MirTy → Option MirTy
  | .enum ety => some (.int ety.discrWidth ety.discrSigned)
  | .ordering => some (.int .i8 true)
  | .option _ => some (.int .isize true)
  | .adtEnum l _ => some (.int l.discrWidth l.discrSigned)
  | .recAdt _ inner =>
    match inner with
    | .adtEnum l _ => some (.int l.discrWidth l.discrSigned)
    | .bool | .int _ _ | .unit | .never | .char | .str | .ordering
    | .enum _ | .tuple _ | .ref _ _ | .rawPtr _ _ | .slice _ | .array _ _
    | .vec _ | .box _ | .rangeTo _ | .rangeFrom _ | .range _ | .option _
    | .struct_ _ _ | .recAdt _ _ | .recSelf _ | .nonZero _ _ | .unsupported => none
  | .bool | .int _ _ | .unit | .never | .char | .str
  | .tuple _ | .ref _ _ | .rawPtr _ _ | .slice _ | .array _ _ | .vec _
  | .box _ | .rangeTo _ | .rangeFrom _ | .range _ | .struct_ _ _
  | .recSelf _ | .nonZero _ _ | .unsupported => none

/-- Build the post-move optional symbolic field value matching
`liveUninitSlot elemTy` (`0` `_sparseCasesOn`). -/
@[expose] noncomputable def movedFieldSym? (elemTy : MirTy) :
    Option SymValV2 :=
  match liveUninitSlot elemTy with
  | .immediate optV =>
    match optV with
    | some v => some (.conc v)
    | none => none
  | .dead => none
  | .indirect _ => none
  | .partialTuple _ => none
  | .movedEnumDiscr _ => none

/-- Construct a symbolic field projection, simplifying directly when `sv` is a
symbolic `.tuple` or `.structVal` (`0` `_sparseCasesOn`). -/
@[expose] noncomputable def mkProjField (idx : Nat) :
    SymValV2 → Option SymValV2
  | .tuple svs => symGetElem? svs idx
  | .structVal _ svs => symGetElem? svs idx
  | .arg k => some (.projField idx (.arg k))
  | .conc v => some (.projField idx (.conc v))
  | .boolNot x => some (.projField idx (.boolNot x))
  | .unOp op x => some (.projField idx (.unOp op x))
  | .binOp op l r => some (.projField idx (.binOp op l r))
  | .intCast t x => some (.projField idx (.intCast t x))
  | .projField j x => some (.projField idx (.projField j x))
  | .projIndex n j x => some (.projField idx (.projIndex n j x))
  | .intToBytes e w s x => some (.projField idx (.intToBytes e w s x))
  | .intFromBytes e w s x => some (.projField idx (.intFromBytes e w s x))
  | .array svs => some (.projField idx (.array svs))
  | .ptrAdd m et p c => some (.projField idx (.ptrAdd m et p c))
  | .load m p pt => some (.projField idx (.load m p pt))
  | .ptrToPtr s c x => some (.projField idx (.ptrToPtr s c x))
  | .sliceLen x => some (.projField idx (.sliceLen x))
  | .sliceConstElemPtr m e s o ml fe =>
    some (.projField idx (.sliceConstElemPtr m e s o ml fe))
  | .sliceDynElemPtr m e s i => some (.projField idx (.sliceDynElemPtr m e s i))
  | .discriminant s d x => some (.projField idx (.discriminant s d x))

/-- Construct a symbolic array element projection, simplifying directly when
`sv` is a symbolic `.array` of length `len` (`0` `_sparseCasesOn`). -/
@[expose] noncomputable def mkProjIndex (len idx : Nat) :
    SymValV2 → Option SymValV2
  | .array svs =>
    if Nat.beq svs.length len then symGetElem? svs idx else none
  | .arg k => some (.projIndex len idx (.arg k))
  | .conc v => some (.projIndex len idx (.conc v))
  | .boolNot x => some (.projIndex len idx (.boolNot x))
  | .unOp op x => some (.projIndex len idx (.unOp op x))
  | .binOp op l r => some (.projIndex len idx (.binOp op l r))
  | .intCast t x => some (.projIndex len idx (.intCast t x))
  | .projField j x => some (.projIndex len idx (.projField j x))
  | .projIndex n j x => some (.projIndex len idx (.projIndex n j x))
  | .intToBytes e w s x => some (.projIndex len idx (.intToBytes e w s x))
  | .intFromBytes e w s x => some (.projIndex len idx (.intFromBytes e w s x))
  | .tuple svs => some (.projIndex len idx (.tuple svs))
  | .structVal st svs => some (.projIndex len idx (.structVal st svs))
  | .ptrAdd m et p c => some (.projIndex len idx (.ptrAdd m et p c))
  | .load m p pt => some (.projIndex len idx (.load m p pt))
  | .ptrToPtr s c x => some (.projIndex len idx (.ptrToPtr s c x))
  | .sliceLen x => some (.projIndex len idx (.sliceLen x))
  | .sliceConstElemPtr m e s o ml fe =>
    some (.projIndex len idx (.sliceConstElemPtr m e s o ml fe))
  | .sliceDynElemPtr m e s i => some (.projIndex len idx (.sliceDynElemPtr m e s i))
  | .discriminant s d x => some (.projIndex len idx (.discriminant s d x))

/-- Build `n` optional `.projField` slots starting at `start` for splitting an
opaque tuple `SymValV2` into a `.partialTuple` slot. -/
@[expose] noncomputable def mkProjFieldSlots (sv : SymValV2) :
    Nat → Nat → List (Option SymValV2)
  | _, 0 => []
  | start, n + 1 =>
    some (.projField start sv) :: mkProjFieldSlots sv (start + 1) n

/-- Check whether `sv` is a structural `.tuple svs` (`0` `_sparseCasesOn`). -/
@[expose] def asSymTuple? : SymValV2 → Option (List SymValV2)
  | .tuple svs => some svs
  | .structVal _ _ => none
  | .arg _ => none
  | .conc _ => none
  | .boolNot _ => none
  | .unOp _ _ => none
  | .binOp _ _ _ => none
  | .intCast _ _ => none
  | .projField _ _ => none
  | .projIndex _ _ _ => none
  | .intToBytes _ _ _ _ => none
  | .intFromBytes _ _ _ _ => none
  | .array _ => none
  | .ptrAdd _ _ _ _ => none
  | .load _ _ _ => none
  | .ptrToPtr _ _ _ => none
  | .sliceLen _ => none
  | .sliceConstElemPtr _ _ _ _ _ _ => none
  | .sliceDynElemPtr _ _ _ _ => none
  | .discriminant _ _ _ => none

/-- Project a symbolic value through a static `.field`/`.constantIndex` chain
matching `projectValFieldV2`. -/
@[expose] noncomputable def symProjectValV2 (ty : MirTy) (sv : SymValV2) :
    List ProjectionElem → Option (MirTy × SymValV2)
  | [] => some (ty, sv)
  | .field idx fTy :: rest =>
    match asTupleOrStructFields? ty with
    | none => none
    | some fs =>
      match symGetElem? fs idx with
      | none => none
      | some elemTy =>
        if symMirTyEq elemTy fTy then
          match mkProjField idx sv with
          | some elemSv => symProjectValV2 elemTy elemSv rest
          | none => none
        else none
  | .constantIndex off minLen fromEnd :: rest =>
    match asArrayTy? ty with
    | none => none
    | some (elemTy, len) =>
      match constantIndexOffset len off minLen fromEnd with
      | .ok idx =>
        match mkProjIndex len idx sv with
        | some elemSv => symProjectValV2 elemTy elemSv rest
        | none => none
      | .error _ => none
  | .deref :: _ => none
  | .downcast _ :: _ => none
  | .index _ :: _ => none
  | .unsupported :: _ => none

@[expose] noncomputable def symIntBinOpRetTy? (lw : IntWidth) (ls : Bool)
    (rw : IntWidth) (rs : Bool) : BinOp → Option MirTy
  | .shl => some (.int lw ls)
  | .shlUnchecked => some (.int lw ls)
  | .shr => some (.int lw ls)
  | .shrUnchecked => some (.int lw ls)
  | .add => if IntWidth.beq lw rw && (ls == rs) then some (.int lw ls) else none
  | .addUnchecked =>
    if IntWidth.beq lw rw && (ls == rs) then some (.int lw ls) else none
  | .sub => if IntWidth.beq lw rw && (ls == rs) then some (.int lw ls) else none
  | .subUnchecked =>
    if IntWidth.beq lw rw && (ls == rs) then some (.int lw ls) else none
  | .mul => if IntWidth.beq lw rw && (ls == rs) then some (.int lw ls) else none
  | .mulUnchecked =>
    if IntWidth.beq lw rw && (ls == rs) then some (.int lw ls) else none
  | .div => if IntWidth.beq lw rw && (ls == rs) then some (.int lw ls) else none
  | .rem => if IntWidth.beq lw rw && (ls == rs) then some (.int lw ls) else none
  | .bitXor =>
    if IntWidth.beq lw rw && (ls == rs) then some (.int lw ls) else none
  | .bitAnd =>
    if IntWidth.beq lw rw && (ls == rs) then some (.int lw ls) else none
  | .bitOr =>
    if IntWidth.beq lw rw && (ls == rs) then some (.int lw ls) else none
  | .addWithOverflow =>
    if IntWidth.beq lw rw && (ls == rs) then
      some (.tuple [.int lw ls, .bool])
    else none
  | .subWithOverflow =>
    if IntWidth.beq lw rw && (ls == rs) then
      some (.tuple [.int lw ls, .bool])
    else none
  | .mulWithOverflow =>
    if IntWidth.beq lw rw && (ls == rs) then
      some (.tuple [.int lw ls, .bool])
    else none
  | .eq => if IntWidth.beq lw rw && (ls == rs) then some .bool else none
  | .lt => if IntWidth.beq lw rw && (ls == rs) then some .bool else none
  | .le => if IntWidth.beq lw rw && (ls == rs) then some .bool else none
  | .ne => if IntWidth.beq lw rw && (ls == rs) then some .bool else none
  | .ge => if IntWidth.beq lw rw && (ls == rs) then some .bool else none
  | .gt => if IntWidth.beq lw rw && (ls == rs) then some .bool else none
  | .cmp => if IntWidth.beq lw rw && (ls == rs) then some .ordering else none
  | .offset => none

@[expose] noncomputable def symBoolBinOpRetTy? : BinOp → Option MirTy
  | .eq => some .bool
  | .ne => some .bool
  | .lt => some .bool
  | .le => some .bool
  | .gt => some .bool
  | .ge => some .bool
  | .bitAnd => some .bool
  | .bitOr => some .bool
  | .bitXor => some .bool
  | .add => none
  | .addUnchecked => none
  | .addWithOverflow => none
  | .sub => none
  | .subUnchecked => none
  | .subWithOverflow => none
  | .mul => none
  | .mulUnchecked => none
  | .mulWithOverflow => none
  | .div => none
  | .rem => none
  | .shl => none
  | .shlUnchecked => none
  | .shr => none
  | .shrUnchecked => none
  | .cmp => none
  | .offset => none

@[expose] noncomputable def symCharBinOpRetTy? : BinOp → Option MirTy
  | .eq => some .bool
  | .ne => some .bool
  | .lt => some .bool
  | .le => some .bool
  | .gt => some .bool
  | .ge => some .bool
  | .cmp => some .ordering
  | .add => none
  | .addUnchecked => none
  | .addWithOverflow => none
  | .sub => none
  | .subUnchecked => none
  | .subWithOverflow => none
  | .mul => none
  | .mulUnchecked => none
  | .mulWithOverflow => none
  | .div => none
  | .rem => none
  | .bitXor => none
  | .bitAnd => none
  | .bitOr => none
  | .shl => none
  | .shlUnchecked => none
  | .shr => none
  | .shrUnchecked => none
  | .offset => none

/-- Compute the static result `MirTy` of a supported non-offset `BinOp` (`0`
`_sparseCasesOn`). -/
@[expose] noncomputable def symBinOpRetTy? (op : BinOp) (lTy rTy : MirTy) :
    Option MirTy :=
  match asIntTy? lTy with
  | some (lw, ls) =>
    match asIntTy? rTy with
    | some (rw, rs) => symIntBinOpRetTy? lw ls rw rs op
    | none => none
  | none =>
    if isBoolTy lTy && isBoolTy rTy then
      symBoolBinOpRetTy? op
    else if isCharTy lTy && isCharTy rTy then
      symCharBinOpRetTy? op
    else none

/-- Check argument and destination types for `int::to_{le,be,ne}_bytes`. -/
@[expose] noncomputable def symEvalIntToBytesArg? (w : IntWidth) (s : Bool)
    (typedArgs : List (MirTy × SymValV2)) (dstTy : MirTy) :
    Option SymValV2 :=
  match typedArgs with
  | [(argTy, argSv)] =>
    match asIntTy? argTy with
    | some (argW, argS) =>
      if IntWidth.beq w argW && (s == argS) &&
          symMirTyEq dstTy (.array (.int .i8 false) w.byteSize) then
        some argSv
      else none
    | none => none
  | [] | _ :: _ :: _ => none

/-- Check argument and destination types for `int::from_{le,be,ne}_bytes`. -/
@[expose] noncomputable def symEvalIntFromBytesArg? (w : IntWidth) (s : Bool)
    (typedArgs : List (MirTy × SymValV2)) (dstTy : MirTy) :
    Option SymValV2 :=
  match typedArgs with
  | [(argTy, argSv)] =>
    match asArrayTy? argTy with
    | some (elemTy, len) =>
      if symMirTyEq elemTy (.int .i8 false) && Nat.beq len w.byteSize &&
          symMirTyEq dstTy (.int w s) then
        some argSv
      else none
    | none => none
  | [] | _ :: _ :: _ => none

/-- Evaluate a supported `CoreCallOp` symbolically against `mem`, returning
`(result, sideObligations)` (`0` `_sparseCasesOn`). -/
@[expose] noncomputable def symEvalCoreCallV2 (mem : SymMemV2)
    (op : CoreCallOp) (typedArgs : List (MirTy × SymValV2)) (dstTy : MirTy) :
    Option (SymValV2 × List SymObligationV2) :=
  match op with
  | .intToLeBytes w s =>
    match symEvalIntToBytesArg? w s typedArgs dstTy with
    | some argSv => some (.intToBytes .little w s argSv, [])
    | none => none
  | .intFromLeBytes w s =>
    match symEvalIntFromBytesArg? w s typedArgs dstTy with
    | some argSv => some (.intFromBytes .little w s argSv, [])
    | none => none
  | .intToBeBytes w s =>
    match symEvalIntToBytesArg? w s typedArgs dstTy with
    | some argSv => some (.intToBytes .big w s argSv, [])
    | none => none
  | .intFromBeBytes w s =>
    match symEvalIntFromBytesArg? w s typedArgs dstTy with
    | some argSv => some (.intFromBytes .big w s argSv, [])
    | none => none
  | .intToNeBytes w s =>
    match symEvalIntToBytesArg? w s typedArgs dstTy with
    | some argSv => some (.intToBytes profileV2TargetEndian w s argSv, [])
    | none => none
  | .intFromNeBytes w s =>
    match symEvalIntFromBytesArg? w s typedArgs dstTy with
    | some argSv => some (.intFromBytes profileV2TargetEndian w s argSv, [])
    | none => none
  | .sliceLen =>
    match typedArgs with
    | [(argTy, argSv)] =>
      match asRefTy? argTy with
      | some (reqMut, pt) =>
        match asSliceTy? pt with
        | some elem =>
          if symMirTyEq dstTy (.int .isize false) then
            some (.sliceLen argSv, [.reborrowValid mem reqMut (.slice elem) argSv])
          else none
        | none => none
      | none => none
    | [] | _ :: _ :: _ => none
  | .ptrAdd reqMut pointee =>
    match typedArgs with
    | [(ptrTy, ptrSv), (cntTy, cntSv)] =>
      match asRawPtrTy? ptrTy with
      | some (argMut, argPt) =>
        if Mutability.beq reqMut argMut && symMirTyEq pointee argPt &&
            symMirTyEq dstTy (.rawPtr reqMut pointee) && !isUnsizedTy pointee &&
            (layoutOfTyV2 pointee).isSome then
          match asIntTy? cntTy with
          | some (.isize, false) =>
            some (.ptrAdd mem pointee ptrSv cntSv,
              [.ptrAddInBounds mem pointee ptrSv cntSv])
          | some (.isize, true) | some (.i8, _) | some (.i16, _)
          | some (.i32, _) | some (.i64, _) | some (.i128, _) | none => none
        else none
      | none => none
    | [] | [_] | _ :: _ :: _ :: _ => none
  | .memSizeOf ty =>
    match typedArgs with
    | [] =>
      if symMirTyEq dstTy (.int .isize false) && !isUnsizedTy ty &&
          isSupportedV2LocalTy ty then
        match layoutOfTyV2 ty with
        | none => none
        | some lay =>
          if Nat.blt lay.size isizeMaxBytes then
            some (.conc (.scalar ⟨.isize, false,
              truncateBits .isize (BitVec.ofNat 128 lay.size)⟩), [])
          else none
      else none
    | _ :: _ => none
  | .sliceGetUncheckedRangeTo | .sliceGetUncheckedRangeFrom
  | .sliceGetUncheckedRange | .sliceGetUncheckedIndex | .sliceIndexRange _ _
  | .sliceIndexRangeFrom _ _ | .sliceIsEmpty _ | .sliceSplitAt _ _
  | .numIsMultipleOf _ _ | .numNextMultipleOf _ _ | .numDivCeil _ _
  | .numCheckedAdd _ _ | .numCheckedMul _ _ | .numCheckedSub _ _
  | .numCheckedShl _ _ | .numSaturatingAdd _ _ | .numWrappingShl _ _
  | .numWrappingShr _ _ | .numLeadingZeros _ _ | .numCountOnes _ _
  | .numTrailingZeros _ _ | .numNextPowerOfTwo _ _ | .numOverflowingAdd _ _
  | .numOverflowingSub _ _ | .numOverflowingMul _ _ | .cmpMin _ _ | .cmpMax _ _
  | .memReplace _ | .memZeroed _ | .memSizeOfVal _ | .strAsBytes | .ptrCast _
  | .optionIsSome _ | .optionIsNone _
  | .optionTake _ | .optionUnwrap _ | .tryBranchResult _ _
  | .tryBranchOption _ | .fromResidualResult _ _ | .fromResidualOption _
  | .defaultVal _ | .refIntPartialEq _ _ _
  | .unitPartialEq _ | .scalarClone _
  | .ptrIsNull _ _ | .ptrIsAligned _ _ | .ptrReadUnaligned _ _
  | .ptrWriteUnaligned _ | .ptrCopyNonoverlapping _ _
  | .ptrCopyFromNonoverlapping _ | .usizeUncheckedSub | .arrayEq _ _
  | .panicAbort | .vecNew _ | .vecWithCapacity _ | .vecLen | .vecPush
  | .vecResize | .vecExtendFromSlice | .vecIndex | .vecIndexMut | .vecDeref
  | .vecDerefMut | .vecReserve | .boxFromVec | .boxDeref | .boxDerefMut
  | .boxClone | .boxNew _ | .partialEqNe _
  | .numIsPowerOfTwo _ | .nonZeroGet _ _ | .nonZeroNew _ _
  | .nonZeroNewUnchecked _ _ => none

@[expose] def asFieldProj? : ProjectionElem → Option (FieldIdx × MirTy)
  | .field idx fTy => some (idx, fTy)
  | .deref => none
  | .constantIndex _ _ _ => none
  | .downcast _ => none
  | .index _ => none
  | .unsupported => none

@[expose] noncomputable def symMirTyListEq : List MirTy → List MirTy → Bool
  | [] => fun ys =>
    match ys with
    | [] => true
    | _ :: _ => false
  | t1 :: r1 => fun ys =>
    match ys with
    | [] => false
    | t2 :: r2 => symMirTyEq t1 t2 && symMirTyListEq r1 r2

@[expose] def isImmediateSlot : SymSlotV2 → Bool
  | .uninit _ | .val _ | .partialTuple _ => true
  | .dead => false

/-- Check whether `evalConstLit` / empty-decode evaluates `.constant c` cleanly
(`0` `_sparseCasesOn`). -/
@[expose] noncomputable def evalSymConstV2 (c : ConstOperand) : Option Val :=
  match c.lit with
  | .scalar bits =>
    match evalConstLitV2 c.ty (.scalar bits) with
    | .ok v => some v
    | .error _ => none
  | .zeroSized =>
    match c.ty with
    | .struct_ l fs =>
      match decodeValV2 profileV2TargetEndian (.struct_ l fs) [] with
      | .ok (some v) => some v
      | .ok none | .error _ => none
    | .adtEnum l vs =>
      match decodeValV2 profileV2TargetEndian (.adtEnum l vs) [] with
      | .ok (some v) => some v
      | .ok none | .error _ => none
    | .bool | .int _ _ | .unit | .never | .char | .str | .ordering
    | .enum _ | .tuple _ | .ref _ _ | .rawPtr _ _ | .slice _ | .array _ _
    | .vec _ | .box _ | .rangeTo _ | .rangeFrom _ | .range _ | .option _
    | .recAdt _ _ | .recSelf _ | .nonZero _ _ | .unsupported =>
      match evalConstLit c.ty .zeroSized with
      | .ok v => some v
      | .error _ => none
  | .rodataBytes bytes =>
    if !isSupportedV2DataTy c.ty then none
    else
      match decodeValV2 profileV2TargetEndian c.ty
          (bytes.map rodataByteToAllocByte) with
      | .ok (some v) => some v
      | .ok none | .error _ => none
  | .rodataRef _ _ _ _ => none

/-! ## 2. Symbolic Operand & Rvalue Evaluators (`BinTree` + `SymMemV2`) -/

/-- Resolve a dereference place `p.projection = .deref :: rest` into its
effective pointee address `SymValV2` and pointee type, returning
`some (ptrSv, elemTy, isSliceElem, obs)`. Supports `[.deref]`,
`[.deref, .constantIndex ...]`, and `[.deref, .index idxLid]`. -/
@[expose] noncomputable def symResolveDerefPlaceV2 (localsT : BinTree MirTy)
    (slotsT : BinTree SymSlotV2) (mem : SymMemV2) (p : Place) :
    Option (SymValV2 × MirTy × Bool × List SymObligationV2) :=
  match p.projection with
  | [] => none
  | hd :: rest =>
    match hd with
    | .deref =>
      match binTreeGet? localsT p.localId with
      | none => none
      | some baseTy =>
        match binTreeGet? slotsT p.localId with
        | some (.val ptrSv) =>
          match asPtrOrRefTy? baseTy with
          | none => none
          | some (_, _, pt) =>
            match rest with
            | [] =>
              if !isUnsizedTy pt && (layoutOfTyV2 pt).isSome then
                some (ptrSv, pt, false, [])
              else none
            | elemProj :: tail =>
              match tail with
              | _ :: _ => none
              | [] =>
                match asSliceTy? pt with
                | none => none
                | some elemTy =>
                  if isUnsizedTy elemTy || isRefTy elemTy ||
                      (layoutOfTyV2 elemTy).isNone then
                    none
                  else
                    match elemProj with
                    | .constantIndex off minLen fromEnd =>
                      let elemPtr :=
                        SymValV2.sliceConstElemPtr mem elemTy ptrSv off minLen fromEnd
                      some (elemPtr, elemTy, true,
                        [.sliceConstElemValid mem elemTy ptrSv off minLen fromEnd])
                    | .index idxLid =>
                      match binTreeGet? localsT idxLid with
                      | none => none
                      | some idxTy =>
                        match idxTy with
                        | .int iw is =>
                          match iw with
                          | .isize =>
                            match is with
                            | true => none
                            | false =>
                              match binTreeGet? slotsT idxLid with
                              | some (.val idxSv) =>
                                let elemPtr := SymValV2.sliceDynElemPtr mem elemTy ptrSv idxSv
                                some (elemPtr, elemTy, true,
                                  [.sliceDynElemValid mem elemTy ptrSv idxSv])
                              | none | some .dead | some (.uninit _)
                              | some (.partialTuple _) => none
                          | .i8 | .i16 | .i32 | .i64 | .i128 => none
                        | .bool | .unit | .never | .char | .str | .ordering
                        | .enum _ | .tuple _ | .ref _ _ | .rawPtr _ _ | .slice _
                        | .array _ _ | .vec _ | .box _ | .rangeTo _ | .rangeFrom _
                        | .range _ | .option _ | .struct_ _ _ | .recAdt _ _
                        | .recSelf _ | .nonZero _ _ | .adtEnum _ _ | .unsupported => none
                    | .deref | .field _ _ | .downcast _ | .unsupported => none
        | none | some .dead | some (.uninit _) | some (.partialTuple _) => none
    | .field _ _ | .constantIndex _ _ _ | .downcast _ | .index _ | .unsupported => none

/-- Evaluate a single operand symbolically on `BinTree` locals + `SymMemV2`
memory (`0` `._unsafe_rec`, `0` `_sparseCasesOn`). -/
@[expose] noncomputable def symEvalOperandWithTreesV2
    (localsT : BinTree MirTy) (slotsT : BinTree SymSlotV2) (mem : SymMemV2) :
    Operand → Option (MirTy × SymValV2 × BinTree SymSlotV2 × List SymObligationV2)
  | .constant c =>
    match evalSymConstV2 c with
    | some v => some (c.ty, .conc v, slotsT, [])
    | none => none
  | .copy p =>
    match p.projection with
    | [] =>
      match binTreeGet? localsT p.localId with
      | none => none
      | some ty =>
        match binTreeGet? slotsT p.localId with
        | some (.val sv) =>
          if isSupportedV2LocalTy ty then some (ty, sv, slotsT, []) else none
        | none | some .dead | some (.uninit _) | some (.partialTuple _) => none
    | proj :: rest =>
      match proj with
      | .deref =>
        match symResolveDerefPlaceV2 localsT slotsT mem ⟨p.localId, .deref :: rest⟩ with
        | none => none
        | some (ptrSv, pt, _, ptrObs) =>
          some (pt, .load mem ptrSv pt, slotsT,
            appendObs ptrObs [.readable mem ptrSv pt])
      | .field _ _ | .constantIndex _ _ _ | .downcast _ | .index _ | .unsupported =>
        match binTreeGet? localsT p.localId with
        | none => none
        | some baseTy =>
          match binTreeGet? slotsT p.localId with
          | some (.val sv0) =>
            match symProjectValV2 baseTy sv0 (proj :: rest) with
            | some (leafTy, leafSv) => some (leafTy, leafSv, slotsT, [])
            | none => none
          | some (.partialTuple fs) =>
            match asFieldProj? proj with
            | none => none
            | some (idx, fTy) =>
              match rest with
              | _ :: _ => none
              | [] =>
                match asTupleFields? baseTy with
                | none => none
                | some ts =>
                  match symGetElem? ts idx with
                  | none => none
                  | some elemTy =>
                    match symGetElem? fs idx with
                    | some (some elemSv) =>
                      if symMirTyEq elemTy fTy then
                        some (elemTy, elemSv, slotsT, [])
                      else none
                    | none | some none => none
          | none | some .dead | some (.uninit _) => none
  | .move p =>
    match p.projection with
    | [] =>
      match binTreeGet? localsT p.localId with
      | none => none
      | some ty =>
        match binTreeGet? slotsT p.localId with
        | some (.val sv) =>
          if isSupportedV2LocalTy ty then
            match binTreeSet? slotsT p.localId (.uninit ty) with
            | some slots1 => some (ty, sv, slots1, [])
            | none => none
          else none
        | none | some .dead | some (.uninit _) | some (.partialTuple _) => none
    | proj :: rest =>
      match asFieldProj? proj with
      | none => none
      | some (idx, fTy) =>
        match rest with
        | _ :: _ => none
        | [] =>
          match binTreeGet? localsT p.localId with
          | none => none
          | some baseTy =>
            match asTupleFields? baseTy with
            | none => none
            | some ts =>
              match symGetElem? ts idx with
              | none => none
              | some elemTy =>
                if !symMirTyEq elemTy fTy then none
                else
                  match binTreeGet? slotsT p.localId with
                  | some (.partialTuple fs) =>
                    match symGetElem? fs idx with
                    | some (some elemSv) =>
                      match symSetElem? fs idx (movedFieldSym? elemTy) with
                      | none => none
                      | some fs' =>
                        let nextSl : SymSlotV2 :=
                          if fs'.all Option.isNone then .uninit baseTy
                          else .partialTuple fs'
                        match binTreeSet? slotsT p.localId nextSl with
                        | some slots1 => some (elemTy, elemSv, slots1, [])
                        | none => none
                    | none | some none => none
                  | some (.val sv0) =>
                    let (fs0, opObs) :
                        List (Option SymValV2) × List SymObligationV2 :=
                      match asSymTuple? sv0 with
                      | some svs =>
                        if Nat.beq svs.length ts.length then
                          (svs.map some, [])
                        else
                          (mkProjFieldSlots sv0 0 ts.length,
                            [.checkVal sv0 baseTy])
                      | none =>
                        (mkProjFieldSlots sv0 0 ts.length,
                          [.checkVal sv0 baseTy])
                    match symGetElem? fs0 idx with
                    | some (some elemSv) =>
                      match symSetElem? fs0 idx (movedFieldSym? elemTy) with
                      | none => none
                      | some fs' =>
                        let nextSl : SymSlotV2 :=
                          if fs'.all Option.isNone then .uninit baseTy
                          else .partialTuple fs'
                        match binTreeSet? slotsT p.localId nextSl with
                        | some slots1 => some (elemTy, elemSv, slots1, opObs)
                        | none => none
                    | none | some none => none
                  | none | some .dead | some (.uninit _) => none

/-- Evaluate a list of operands left-to-right symbolically against `BinTree`
locals and `SymMemV2`. -/
@[expose] noncomputable def symEvalOperandsWithTreesV2 (localsT : BinTree MirTy)
    (mem : SymMemV2) :
    BinTree SymSlotV2 → List Operand →
      Option (List (MirTy × SymValV2) × BinTree SymSlotV2 × List SymObligationV2)
  | slotsT, [] => some ([], slotsT, [])
  | slotsT, op :: rest =>
    match symEvalOperandWithTreesV2 localsT slotsT mem op with
    | none => none
    | some (ty, sv, slots1, obs1) =>
      match symEvalOperandsWithTreesV2 localsT mem slots1 rest with
      | none => none
      | some (more, slots2, obs2) =>
        some ((ty, sv) :: more, slots2, appendObs obs1 obs2)

/-- Check `ptrToPtr` cast validity (`evalPtrToPtrCastV2`, refusing
`*const T as *mut T` and mismatched slice/sized casts; `0` `_sparseCasesOn`). -/
@[expose] noncomputable def symPtrToPtrAllowedV2 (srcTy castTy : MirTy) : Bool :=
  match asRawPtrTy? castTy with
  | none => false
  | some (castMut, castPt) =>
    if isConstRawPtrTy srcTy && Mutability.beq castMut .mut then
      false
    else
      match asRawPtrTy? srcTy with
      | none => false
      | some (_, srcPt) =>
        if !isUnsizedTy srcPt && !isUnsizedTy castPt then true
        else
          match asSliceTy? srcPt with
          | none => false
          | some srcElem =>
            match asSliceTy? castPt with
            | none => false
            | some castElem => MirTy.beq srcElem castElem

/-- Evaluate a supported Profile v2 `Rvalue` symbolically (`0` `._unsafe_rec`,
`0` `_sparseCasesOn`). -/
@[expose] noncomputable def symEvalRvalueWithTreesV2 (localsT : BinTree MirTy)
    (slotsT : BinTree SymSlotV2) (mem : SymMemV2) (dstTy : MirTy) :
    Rvalue → Option (SymValV2 × BinTree SymSlotV2 × List SymObligationV2)
  | .use opnd =>
    match symEvalOperandWithTreesV2 localsT slotsT mem opnd with
    | some (srcTy, sv, slots1, opObs) =>
      if symMirTyEq srcTy dstTy then some (sv, slots1, opObs) else none
    | none => none
  | .useRetag opnd =>
    match symEvalOperandWithTreesV2 localsT slotsT mem opnd with
    | some (srcTy, sv, slots1, opObs) =>
      if symMirTyEq srcTy dstTy then
        some (sv, slots1, appendObs opObs [.refsValid sv srcTy mem])
      else none
    | none => none
  | .ref reqMut p =>
    if isSingleDerefProj p.projection then
      match asRefTy? dstTy with
      | none => none
      | some (dstMut, dstPt) =>
        match binTreeGet? localsT p.localId with
        | none => none
        | some sty =>
          match binTreeGet? slotsT p.localId with
          | some (.val sv) =>
            match asRefTy? sty with
            | none => none
            | some (srcMut, srcPt) =>
              if Mutability.beq reqMut dstMut && symMirTyEq srcPt dstPt &&
                  !(Mutability.beq srcMut .shared &&
                    Mutability.beq reqMut .mut) then
                some (sv, slotsT, [.reborrowValid mem reqMut dstPt sv])
              else none
          | none | some .dead | some (.uninit _) | some (.partialTuple _) => none
    else none
  | .addressOf reqMut p =>
    if isSingleDerefProj p.projection then
      match asRawPtrTy? dstTy with
      | none => none
      | some (dstMut, dstPt) =>
        match binTreeGet? localsT p.localId with
        | none => none
        | some sty =>
          match binTreeGet? slotsT p.localId with
          | some (.val sv) =>
            match asRawPtrTy? sty with
            | none => none
            | some (srcMut, srcPt) =>
              if Mutability.beq reqMut dstMut && symMirTyEq srcPt dstPt &&
                  !(Mutability.beq srcMut .shared &&
                    Mutability.beq reqMut .mut) then
                some (sv, slotsT, [])
              else none
          | none | some .dead | some (.uninit _) | some (.partialTuple _) => none
    else none
  | .fakeAddressOf p =>
    if isSingleDerefProj p.projection then
      match binTreeGet? localsT p.localId with
      | none => none
      | some baseTy =>
        match binTreeGet? slotsT p.localId with
        | some (.val sv) =>
          match asPtrOrRefTy? baseTy with
          | some (isRef, srcMut, pt) =>
            if !isOverflowPairTy pt && symMirTyEq dstTy (.rawPtr .shared pt) then
              some (sv, slotsT,
                if isRef then [.reborrowValid mem srcMut pt sv] else [])
            else none
          | none => none
        | none | some .dead | some (.uninit _) | some (.partialTuple _) => none
    else none
  | .unaryOp uop opnd =>
    match uop with
    | .not =>
      if isBoolTy dstTy then
        match symEvalOperandWithTreesV2 localsT slotsT mem opnd with
        | none => none
        | some (srcTy, sv, slots1, opObs) =>
          if isBoolTy srcTy then
            some (.boolNot sv, slots1, appendObs opObs [.checkVal sv .bool])
          else none
      else
        match asIntTy? dstTy with
        | none => none
        | some (dw, ds) =>
          match symEvalOperandWithTreesV2 localsT slotsT mem opnd with
          | none => none
          | some (srcTy, sv, slots1, opObs) =>
            if symMirTyEq srcTy (.int dw ds) then
              some (.unOp .not sv, slots1, opObs)
            else none
    | .neg =>
      match asIntTy? dstTy with
      | none => none
      | some (dw, ds) =>
        if !ds then none
        else
          match symEvalOperandWithTreesV2 localsT slotsT mem opnd with
          | none => none
          | some (srcTy, sv, slots1, opObs) =>
            if symMirTyEq srcTy (.int dw ds) then
              some (.unOp .neg sv, slots1, opObs)
            else none
    | .ptrMetadata =>
      match symEvalOperandWithTreesV2 localsT slotsT mem opnd with
      | none => none
      | some (srcTy, sv, slots1, opObs) =>
        match srcTy with
        | .ref srcMut pt =>
          match pt with
          | .slice elem =>
            if symMirTyEq dstTy (.int .isize false) then
              some (.sliceLen sv, slots1,
                appendObs opObs [.reborrowValid mem srcMut (.slice elem) sv])
            else none
          | .str =>
            match srcMut with
            | .shared =>
              if symMirTyEq dstTy (.int .isize false) then
                some (.sliceLen sv, slots1,
                  appendObs opObs [.reborrowValid mem .shared .str sv])
              else none
            | .mut => none
          | .bool | .int _ _ | .unit | .never | .char | .ordering
          | .enum _ | .tuple _ | .ref _ _ | .rawPtr _ _ | .array _ _
          | .vec _ | .box _ | .rangeTo _ | .rangeFrom _ | .range _
          | .option _ | .struct_ _ _ | .recAdt _ _ | .recSelf _ | .nonZero _ _
          | .adtEnum _ _ | .unsupported =>
            if !isUnsizedTy pt && symMirTyEq dstTy .unit then
              some (.conc .unit, slots1,
                appendObs opObs [.reborrowValid mem srcMut pt sv])
            else none
        | .rawPtr _ pt =>
          match pt with
          | .slice _ =>
            if symMirTyEq dstTy (.int .isize false) then
              some (.sliceLen sv, slots1, appendObs opObs [.checkVal sv srcTy])
            else none
          | .bool | .int _ _ | .unit | .never | .char | .str | .ordering
          | .enum _ | .tuple _ | .ref _ _ | .rawPtr _ _ | .array _ _
          | .vec _ | .box _ | .rangeTo _ | .rangeFrom _ | .range _
          | .option _ | .struct_ _ _ | .recAdt _ _ | .recSelf _ | .nonZero _ _
          | .adtEnum _ _ | .unsupported =>
            if !isUnsizedTy pt && symMirTyEq dstTy .unit then
              some (.conc .unit, slots1, appendObs opObs [.checkVal sv srcTy])
            else none
        | .bool | .int _ _ | .unit | .never | .char | .str
        | .ordering | .enum _ | .tuple _ | .slice _ | .array _ _ | .vec _
        | .box _ | .rangeTo _ | .rangeFrom _ | .range _ | .option _
        | .struct_ _ _ | .recAdt _ _ | .recSelf _ | .nonZero _ _ | .adtEnum _ _
        | .unsupported => none
  | .binaryOp op lhs rhs =>
    if isNotOffsetBinOp op then
      match symEvalOperandWithTreesV2 localsT slotsT mem lhs with
      | none => none
      | some (lTy, lSv, slots1, obs1) =>
        if isPrimitiveReadableTy lTy then
          match symEvalOperandWithTreesV2 localsT slots1 mem rhs with
          | none => none
          | some (rTy, rSv, slots2, obs2) =>
            if isPrimitiveReadableTy rTy then
              match symBinOpRetTy? op lTy rTy with
              | none => none
              | some resTy =>
                if symMirTyEq resTy dstTy then
                  some (.binOp op lSv rSv, slots2, appendObs obs1 obs2)
                else none
            else none
        else none
    else none
  | .cast kind opnd castTy =>
    match kind with
    | .intToInt =>
      if symMirTyEq dstTy castTy && isIntCastTargetTy castTy then
        match symEvalOperandWithTreesV2 localsT slotsT mem opnd with
        | none => none
        | some (srcTy, sv, slots1, opObs) =>
          if isIntLikeTy srcTy then
            some (.intCast castTy sv, slots1, opObs)
          else none
      else none
    | .ptrToPtr =>
      if symMirTyEq dstTy castTy then
        match symEvalOperandWithTreesV2 localsT slotsT mem opnd with
        | none => none
        | some (srcTy, sv, slots1, opObs) =>
          if symPtrToPtrAllowedV2 srcTy castTy then
            some (.ptrToPtr srcTy castTy sv, slots1,
              appendObs opObs [.checkVal sv srcTy])
          else none
      else none
    | .intToPtr | .unsize | .boxAsRef | .unsupported => none
  | .discriminant place =>
    match place.projection with
    | [] =>
      match binTreeGet? localsT place.localId with
      | none => none
      | some srcTy =>
        match binTreeGet? slotsT place.localId with
        | none => none
        | some slot =>
          match symDiscrTargetTy? srcTy with
          | none => none
          | some expDst =>
            if !symMirTyEq dstTy expDst then none
            else
              match slot with
              | .val sv => some (.discriminant srcTy dstTy sv, slotsT, [])
              | .uninit ut =>
                if symMirTyEq ut srcTy then
                  match enumZeroSizedDiscrConst? srcTy with
                  | some v => some (.conc v, slotsT, [])
                  | none => none
                else none
              | .dead | .partialTuple _ => none
    | hd :: tl =>
      match hd with
      | .deref =>
        match tl with
        | [] =>
          match symResolveDerefPlaceV2 localsT slotsT mem place with
          | none => none
          | some (ptrSv, srcTy, _, ptrObs) =>
            match symDiscrTargetTy? srcTy with
            | none => none
            | some expDst =>
              if !symMirTyEq dstTy expDst then none
              else
                let loaded := SymValV2.load mem ptrSv srcTy
                some (.discriminant srcTy dstTy loaded, slotsT,
                  appendObs ptrObs [.readable mem ptrSv srcTy])
        | _ :: _ => none
      | .field _ _ | .constantIndex _ _ _ | .downcast _ | .index _
      | .unsupported => none
  | .aggregateTuple fields =>
    match asTupleOrUnitTy? dstTy with
    | none => none
    | some none =>
      if fields.isEmpty then some (.conc .unit, slotsT, []) else none
    | some (some fieldTys) =>
      match symEvalOperandsWithTreesV2 localsT mem slotsT fields with
      | some (typedSvs, slots1, opsObs) =>
        let tys := typedSvs.map Prod.fst
        let svs := typedSvs.map Prod.snd
        if symMirTyListEq tys fieldTys then
          let obs := typedSvs.map
            (fun (p : MirTy × SymValV2) => SymObligationV2.checkVal p.2 p.1)
          some (.tuple svs, slots1, appendObs opsObs obs)
        else none
      | none => none
  | .aggregateStruct structTy fields =>
    if !symMirTyEq dstTy structTy then none
    else
      match asStructFields? structTy with
      | none => none
      | some fieldTys =>
        match symEvalOperandsWithTreesV2 localsT mem slotsT fields with
        | some (typedSvs, slots1, opsObs) =>
          let tys := typedSvs.map Prod.fst
          let svs := typedSvs.map Prod.snd
          if symMirTyListEq tys fieldTys then
            let obs := typedSvs.map
              (fun (p : MirTy × SymValV2) => SymObligationV2.checkVal p.2 p.1)
            some (.structVal structTy svs, slots1, appendObs opsObs obs)
          else none
        | none => none
  | .aggregateArray elemTy elems =>
    match asArrayTy? dstTy with
    | none => none
    | some (dstElem, dstLen) =>
      if symMirTyEq elemTy dstElem && Nat.beq elems.length dstLen then
        match symEvalOperandsWithTreesV2 localsT mem slotsT elems with
        | some (typedSvs, slots1, opsObs) =>
          if typedSvs.all (fun p => symMirTyEq p.1 dstElem) then
            let svs := typedSvs.map Prod.snd
            let obs := typedSvs.map
              (fun (p : MirTy × SymValV2) =>
                SymObligationV2.checkVal p.2 dstElem)
            some (.array svs, slots1, appendObs opsObs obs)
          else none
        | none => none
      else none
  | .repeat_ _ _ _ => none
  | .aggregateRangeTo _ _ => none
  | .aggregateRangeFrom _ _ => none
  | .aggregateRange _ _ _ => none
  | .aggregateOption _ _ _ => none
  | .aggregateAdtEnum _ _ _ => none
  | .aggregateOrdering _ => none
  | .unsupported => none

/-! ## 3. Copy-Hazard Safety Checks for Local & Deref Destinations -/

/-- True if `p` names an immediate slot with either an empty projection or a
static `.field`/`.constantIndex` projection path that normalizes under
`normalizeImmProjPathV2`. -/
@[expose] noncomputable def symPlaceImmOk (localsT : BinTree MirTy)
    (slotsT : BinTree SymSlotV2) (p : Place) : Bool :=
  match binTreeGet? localsT p.localId with
  | none => false
  | some baseTy =>
    match binTreeGet? slotsT p.localId with
    | none => false
    | some sl =>
      isImmediateSlot sl &&
        match p.projection with
        | [] => true
        | _ :: _ =>
          p.projection.all isStaticFieldOrIndexProj &&
            (normalizeImmProjPathV2 baseTy p.projection).isSome

/-- True if operand `op` reads any immediate local (without `.deref`) or a
constant (`srcPlaceCopySpanV2` is `none` or `.immPath`, disjoint from every
`.memRange`). -/
@[expose] noncomputable def symOperandIsConstOrImm (localsT : BinTree MirTy)
    (slotsT : BinTree SymSlotV2) : Operand → Bool
  | .constant _ => true
  | .copy p => symPlaceImmOk localsT slotsT p
  | .move p => symPlaceImmOk localsT slotsT p

/-- Check that operand `op` in an aggregate rvalue written to immediate local
`dstLid` has a resolved `CopyPlaceSpanV2` disjoint from `.immPath dstLid`:
admits constants, distinct immediate locals, and `.deref` operands whose pointer
and index locals differ from `dstLid`. -/
@[expose] noncomputable def symAggOperandSafeForLocal (localsT : BinTree MirTy)
    (slotsT : BinTree SymSlotV2) (dstLid : LocalId) : Operand → Bool
  | .constant _ => true
  | .copy p =>
    !Nat.beq dstLid p.localId &&
      match binTreeGet? localsT p.localId with
      | none => false
      | some baseTy =>
        match binTreeGet? slotsT p.localId with
        | none => false
        | some sl =>
          if !isImmediateSlot sl then false
          else
            match p.projection with
            | [] => true
            | hd :: rest =>
              match hd with
              | .deref =>
                match asPtrOrRefTy? baseTy with
                | none => false
                | some (_, _, pt) =>
                  match rest with
                  | [] =>
                    !isUnsizedTy pt &&
                      match layoutOfTyV2 pt with
                      | some lay => Nat.blt 0 lay.size
                      | none => false
                  | elemProj :: tail =>
                    match tail with
                    | _ :: _ => false
                    | [] =>
                      match asSliceTy? pt with
                      | none => false
                      | some elemTy =>
                        if isUnsizedTy elemTy || isRefTy elemTy ||
                            (layoutOfTyV2 elemTy).isNone then
                          false
                        else
                          match elemProj with
                          | .constantIndex _ _ _ => true
                          | .index idxLid =>
                            !Nat.beq dstLid idxLid &&
                              match binTreeGet? localsT idxLid with
                              | none => false
                              | some idxTy =>
                                match idxTy with
                                | .int iw is =>
                                  match iw with
                                  | .isize =>
                                    match is with
                                    | true => false
                                    | false =>
                                      match binTreeGet? slotsT idxLid with
                                      | some (.val _) => true
                                      | none | some .dead | some (.uninit _)
                                      | some (.partialTuple _) => false
                                  | .i8 | .i16 | .i32 | .i64 | .i128 => false
                                | .bool | .unit | .never | .char | .str
                                | .ordering | .enum _ | .tuple _ | .ref _ _
                                | .rawPtr _ _ | .slice _ | .array _ _ | .vec _
                                | .box _ | .rangeTo _ | .rangeFrom _ | .range _
                                | .option _ | .struct_ _ _ | .recAdt _ _
                                | .recSelf _ | .nonZero _ _ | .adtEnum _ _ | .unsupported =>
                                  false
                          | .deref | .field _ _ | .downcast _ | .unsupported =>
                            false
              | .field _ _ | .constantIndex _ _ _ | .downcast _ | .index _
              | .unsupported =>
                p.projection.all isStaticFieldOrIndexProj &&
                  (normalizeImmProjPathV2 baseTy p.projection).isSome
  | .move p =>
    !Nat.beq dstLid p.localId &&
      match binTreeGet? localsT p.localId with
      | none => false
      | some baseTy =>
        match binTreeGet? slotsT p.localId with
        | none => false
        | some sl =>
          isImmediateSlot sl &&
            match p.projection with
            | [] => true
            | _ :: _ =>
              p.projection.all isStaticFieldOrIndexProj &&
                (normalizeImmProjPathV2 baseTy p.projection).isSome

/-- Check `checkAssignCopyHazardV2` guaranteed safe on immediate local
`.local dstLid`. -/
@[expose] noncomputable def symAssignHazardSafe (localsT : BinTree MirTy)
    (slotsT : BinTree SymSlotV2) (dstLid : LocalId) (dstTy : MirTy) :
    Rvalue → Bool
  | .use op =>
    !isMemoryCopyReprTyV2 dstTy ||
      symAggOperandSafeForLocal localsT slotsT dstLid op
  | .useRetag op =>
    !isMemoryCopyReprTyV2 dstTy ||
      symAggOperandSafeForLocal localsT slotsT dstLid op
  | .ref _ p => isSingleDerefProj p.projection
  | .addressOf _ p => isSingleDerefProj p.projection
  | .fakeAddressOf p => isSingleDerefProj p.projection
  | .unaryOp _ _ => true
  | .binaryOp op _ _ => isNotOffsetBinOp op
  | .cast kind _ _ =>
    match kind with
    | .intToInt | .ptrToPtr => true
    | .intToPtr | .unsize | .boxAsRef | .unsupported => false
  | .discriminant p => p.projection.isEmpty || isSingleDerefProj p.projection
  | .aggregateTuple fields =>
    isZstCopyReprV2 (copyReprOfTyV2 dstTy) ||
      fields.all (symAggOperandSafeForLocal localsT slotsT dstLid)
  | .aggregateStruct structTy fields =>
    symMirTyEq dstTy structTy && (asStructFields? structTy).isSome &&
      (isZstCopyReprV2 (copyReprOfTyV2 dstTy) ||
        fields.all (symAggOperandSafeForLocal localsT slotsT dstLid))
  | .aggregateArray _ fields =>
    isZstCopyReprV2 (copyReprOfTyV2 dstTy) ||
      fields.all (symAggOperandSafeForLocal localsT slotsT dstLid)
  | .repeat_ _ _ _ => false
  | .aggregateRangeTo _ _ => false
  | .aggregateRangeFrom _ _ => false
  | .aggregateRange _ _ _ => false
  | .aggregateOption _ _ _ => false
  | .aggregateAdtEnum _ _ _ => false
  | .aggregateOrdering _ => false
  | .unsupported => false

/-- Return `true` when `dstTy` has a known layout with positive byte size
(`0 < lay.size`), ensuring `writeMemPtrV2` establishes provenance
(`allocId = some`) for `destCopySpanV2` checks. -/
@[expose] noncomputable def symDstPosSizeForDeref (dstTy : MirTy) : Bool :=
  match layoutOfTyV2 dstTy with
  | some lay => Nat.blt 0 lay.size
  | none => false

/-- Check `checkAssignCopyHazardV2` when writing into memory place
`(dstPtrSv, dstTy)`. Returns `some obs` when guaranteed safe (with optional
`.nonOverlapping` obligation for `*p = *q` `memoryCopy` copies), or `none`
fail-closed. -/
@[expose] noncomputable def symDerefAssignHazardObs (localsT : BinTree MirTy)
    (slotsT : BinTree SymSlotV2) (mem : SymMemV2)
    (dstPtrSv : SymValV2) (dstTy : MirTy) :
    Rvalue → Option (List SymObligationV2)
  | .use (.constant _) | .useRetag (.constant _)
  | .binaryOp _ _ _ | .unaryOp _ _ | .cast _ _ _ | .discriminant _
  | .ref _ _ | .addressOf _ _ | .fakeAddressOf _ => some []
  | .use (.copy src) | .use (.move src)
  | .useRetag (.copy src) | .useRetag (.move src) =>
    if !isMemoryCopyReprTyV2 dstTy then
      some []
    else if symOperandIsConstOrImm localsT slotsT (.copy src) then
      if symDstPosSizeForDeref dstTy then some [] else none
    else
      match symResolveDerefPlaceV2 localsT slotsT mem src with
      | some (srcPtrSv, srcTy, _, _) =>
        some [.nonOverlapping mem dstPtrSv dstTy srcPtrSv srcTy]
      | none => none
  | .aggregateTuple fields =>
    if (isZstCopyReprV2 (copyReprOfTyV2 dstTy) || symDstPosSizeForDeref dstTy) &&
        fields.all (symOperandIsConstOrImm localsT slotsT) then
      some []
    else none
  | .aggregateStruct _ fields =>
    if (isZstCopyReprV2 (copyReprOfTyV2 dstTy) || symDstPosSizeForDeref dstTy) &&
        fields.all (symOperandIsConstOrImm localsT slotsT) then
      some []
    else none
  | .aggregateArray _ elems =>
    if (isZstCopyReprV2 (copyReprOfTyV2 dstTy) || symDstPosSizeForDeref dstTy) &&
        elems.all (symOperandIsConstOrImm localsT slotsT) then
      some []
    else none
  | .repeat_ _ _ _ | .aggregateRangeTo _ _ | .aggregateRangeFrom _ _
  | .aggregateRange _ _ _ | .aggregateOption _ _ _ | .aggregateAdtEnum _ _ _
  | .aggregateOrdering _ | .unsupported => none

/-! ## 4. Stage A Step & Symbolic Tree Builder (`symExecTreeV2`) -/

/-- Step a single Profile v2 statement symbolically using pre-built `BinTree`
body types (`0` `._unsafe_rec`, `0` `_sparseCasesOn`). -/
@[expose] noncomputable def symStepStmtWithTreesV2 (localsT : BinTree MirTy)
    (f : SymFrameV2) (stmt : StatementKind) :
    Except SymErrV2 (SymFrameV2 × List SymObligationV2) :=
  match stmt with
  | .nop => .ok ({ f with stmtIdx := f.stmtIdx + 1 }, [])
  | .storageLive lid =>
    match binTreeGet? localsT lid with
    | none => .error (.invalidLocal lid)
    | some ty =>
      match binTreeGet? f.locals lid with
      | none => .error (.invalidLocal lid)
      | some _ =>
        match binTreeSet? f.locals lid (.uninit ty) with
        | some locals1 =>
          .ok ({ f with stmtIdx := f.stmtIdx + 1, locals := locals1 }, [])
        | none => .error (.invalidLocal lid)
  | .storageDead lid =>
    if Nat.beq lid 0 then
      .error (.invalidLocal lid)
    else
      match binTreeGet? f.locals lid with
      | some _ =>
        match binTreeSet? f.locals lid .dead with
        | some locals1 =>
          .ok ({ f with stmtIdx := f.stmtIdx + 1, locals := locals1 }, [])
        | none => .error (.invalidLocal lid)
      | none => .error (.invalidLocal lid)
  | .assign dst rv =>
    match dst.projection with
    | [] =>
      let lid := dst.localId
      match binTreeGet? f.locals lid with
      | none => .error (.invalidLocal lid)
      | some dstSlot =>
        match binTreeGet? localsT lid with
        | none => .error (.invalidLocal lid)
        | some dstTy =>
          if !isImmediateSlot dstSlot ||
              !symAssignHazardSafe localsT f.locals lid dstTy rv then
            .error (.unsupportedStmt stmt)
          else
            match symEvalRvalueWithTreesV2 localsT f.locals f.mem dstTy rv with
            | none => .error (.unsupportedStmt stmt)
            | some (sv, locals1, rvObs) =>
              match binTreeGet? locals1 lid with
              | some slot =>
                if isImmediateSlot slot then
                  match binTreeSet? locals1 lid (.val sv) with
                  | some locals2 =>
                    .ok ({ f with stmtIdx := f.stmtIdx + 1, locals := locals2 },
                      appendObs rvObs [SymObligationV2.checkVal sv dstTy])
                  | none => .error (.invalidLocal lid)
                else .error (.invalidLocal lid)
              | none => .error (.invalidLocal lid)
    | hd :: _ =>
      match hd with
      | .deref =>
        match binTreeGet? localsT dst.localId with
        | none => .error (.unsupportedStmt stmt)
        | some baseTy =>
          match binTreeGet? f.locals dst.localId with
          | some (.val _) =>
            match asPtrOrRefTy? baseTy with
            | none => .error (.unsupportedStmt stmt)
            | some (_, ptrMut, _) =>
              if !Mutability.beq ptrMut .mut then
                .error (.unsupportedStmt stmt)
              else
                match symResolveDerefPlaceV2 localsT f.locals f.mem dst with
                | none => .error (.unsupportedStmt stmt)
                | some (ptrSv, dstPtTy, isSliceElem, ptrObs) =>
                  if isSliceElem then
                    match layoutOfTyV2 dstPtTy with
                    | none => .error (.unsupportedStmt stmt)
                    | some elemLay =>
                      if Nat.beq elemLay.size 0 then
                        .error (.unsupportedStmt stmt)
                      else
                        match symDerefAssignHazardObs localsT f.locals f.mem
                            ptrSv dstPtTy rv with
                        | none => .error (.unsupportedStmt stmt)
                        | some hazObs =>
                          match symEvalRvalueWithTreesV2 localsT f.locals f.mem
                              dstPtTy rv with
                          | none => .error (.unsupportedStmt stmt)
                          | some (sv, locals1, rvObs) =>
                            let nextMem := SymMemV2.store f.mem ptrSv dstPtTy sv
                            let writeOb := SymObligationV2.writable f.mem ptrSv dstPtTy sv
                            .ok ({ f with
                                stmtIdx := f.stmtIdx + 1
                                locals := locals1
                                mem := nextMem },
                              appendObs ptrObs (appendObs hazObs
                                (appendObs rvObs [writeOb])))
                  else
                    match symDerefAssignHazardObs localsT f.locals f.mem
                        ptrSv dstPtTy rv with
                    | none => .error (.unsupportedStmt stmt)
                    | some hazObs =>
                      match symEvalRvalueWithTreesV2 localsT f.locals f.mem
                          dstPtTy rv with
                      | none => .error (.unsupportedStmt stmt)
                      | some (sv, locals1, rvObs) =>
                        let nextMem := SymMemV2.store f.mem ptrSv dstPtTy sv
                        let writeOb := SymObligationV2.writable f.mem ptrSv dstPtTy sv
                        .ok ({ f with
                            stmtIdx := f.stmtIdx + 1
                            locals := locals1
                            mem := nextMem },
                          appendObs ptrObs (appendObs hazObs
                            (appendObs rvObs [writeOb])))
          | none | some .dead | some (.uninit _) | some (.partialTuple _) =>
            .error (.unsupportedStmt stmt)
      | .field _ _ | .constantIndex _ _ _ | .downcast _ | .index _
      | .unsupported => .error (.unsupportedStmt stmt)
  | .placeMention _ => .error (.unsupportedStmt stmt)
  | .unsupported => .error (.unsupportedStmt stmt)

/-- Validate statically that every branch case constant in an integer
`SwitchTargets` fits cleanly inside `IntWidth` `w`. -/
@[expose] noncomputable def switchCaseBitsValid (w : IntWidth) :
    List (BitVec 128 × BasicBlockId) → Bool
  | [] => true
  | (caseBits, _) :: rest =>
    (truncateBits w caseBits == caseBits) && switchCaseBitsValid w rest

/-- Execute a list of switch branch targets symbolically at fuel `fuel`,
producing a `SymSwitchBranchesV2` AST node. -/
@[expose] noncomputable def symExecSwitchBranchesV2
    (execRec : SymFrameV2 → List SymObligationV2 → Except SymErrV2 SymTreeV2)
    (f : SymFrameV2) (slots1 : BinTree SymSlotV2) (otherwise : BasicBlockId) :
    List (BitVec 128 × BasicBlockId) → Except SymErrV2 SymSwitchBranchesV2
  | [] =>
    match execRec ⟨f.defId, otherwise, 0, slots1, f.mem⟩ [] with
    | .ok tOther => .ok (.nil tOther)
    | .error e => .error e
  | (caseBits, tgt) :: rest =>
    match execRec ⟨f.defId, tgt, 0, slots1, f.mem⟩ [] with
    | .error e => .error e
    | .ok tr =>
      match symExecSwitchBranchesV2 execRec f slots1 otherwise rest with
      | .error e => .error e
      | .ok trRest => .ok (.cons caseBits tr trRest)

/-- Execute a single Profile v2 terminator starting from frame `f` (`bypassCut`
is handled by the caller `symExecTreeV2WithTrees`). -/
@[expose] noncomputable def symStepTermWithTreesV2 (body : Body)
    (localsT : BinTree MirTy) (_blocksT : BinTree BasicBlock)
    (cuts : SymCutConfigV2) (bb : BasicBlock) (f : SymFrameV2)
    (accObs : List SymObligationV2)
    (execNext : SymFrameV2 → List SymObligationV2 → Except SymErrV2 SymTreeV2) :
    Except SymErrV2 SymTreeV2 :=
  match bb.terminator with
  | .goto target =>
    execNext { f with blockIdx := target, stmtIdx := 0 } accObs
  | .return_ =>
    if bb.cleanup then
      .error .cleanupReturn
    else
      match binTreeGet? localsT 0 with
      | none => .error (.invalidLocal 0)
      | some retTy =>
        if !refsTrackedByValidV2 retTy then
          .error (.invalidLocal 0)
        else
          match binTreeGet? f.locals 0 with
          | none => .error (.invalidLocal 0)
          | some sl =>
            match sl with
            | .val retSv => .ok (.ret retTy retSv accObs f.mem)
            | .dead => .error (.invalidLocal 0)
            | .uninit _ => .error (.invalidLocal 0)
            | .partialTuple _ => .error (.invalidLocal 0)
  | .switchInt discr targets =>
    match symEvalOperandWithTreesV2 localsT f.locals f.mem discr with
    | none => .error (.unsupportedTerm bb.terminator)
    | some (dTy, discrSv, slots1, opObs) =>
      if isBoolTy dTy then
        match evalBoolSwitchBranches false targets.otherwise targets.branches with
        | .error _ => .error (.unsupportedTerm bb.terminator)
        | .ok tgtF =>
          match evalBoolSwitchBranches true targets.otherwise targets.branches with
          | .error _ => .error (.unsupportedTerm bb.terminator)
          | .ok tgtT =>
            let fF : SymFrameV2 := ⟨f.defId, tgtF, 0, slots1, f.mem⟩
            let fT : SymFrameV2 := ⟨f.defId, tgtT, 0, slots1, f.mem⟩
            match execNext fF [] with
            | .error e => .error e
            | .ok tF =>
              match execNext fT [] with
              | .error e => .error e
              | .ok tT =>
                .ok (.splitBool discrSv (appendObs accObs opObs) tF tT)
      else
        match asIntTy? dTy with
        | none => .error (.unsupportedTerm bb.terminator)
        | some (w, s) =>
          if !switchCaseBitsValid w targets.branches then
            .error (.unsupportedTerm bb.terminator)
          else
            match symExecSwitchBranchesV2 execNext f slots1 targets.otherwise
                targets.branches with
            | .error e => .error e
            | .ok branchesTree =>
              -- No `.checkVal discrSv (.int w s)` obligation:
              -- `SymTreeHoldsV2` at `.splitInt` already requires `discrSv` to
              -- evaluate to a well-formed scalar of width `w` and signedness
              -- `s`.
              .ok (.splitInt w s discrSv (appendObs accObs opObs)
                branchesTree)
  | .assert cond expected _ target _ =>
    match symEvalOperandWithTreesV2 localsT f.locals f.mem cond with
    | none => .error (.unsupportedTerm bb.terminator)
    | some (cTy, condSv, slots1, opObs) =>
      if isBoolTy cTy then
        let fNext : SymFrameV2 := ⟨f.defId, target, 0, slots1, f.mem⟩
        match execNext fNext [] with
        | .ok tNext =>
          .ok (.assertGuard condSv expected (appendObs accObs opObs) tNext)
        | .error e => .error e
      else .error (.unsupportedTerm bb.terminator)
  | .call callee args dst optTgt _ =>
    match dst.projection with
    | _ :: _ => .error (.unsupportedTerm bb.terminator)
    | [] =>
      match optTgt with
      | none => .error (.unsupportedTerm bb.terminator)
      | some target =>
        if natElem callee cuts.cutCalls then
          match symEvalOperandsWithTreesV2 localsT f.mem f.locals args with
          | some (typedArgs, _, argsObs) =>
            .ok (.cutCall callee (typedArgs.map Prod.snd)
              dst.localId target f (appendObs accObs argsObs))
          | none => .error (.unsupportedTerm bb.terminator)
        else .error (.unsupportedTerm bb.terminator)
  | .coreCall op args dst optTgt uw =>
    match dst.projection with
    | _ :: _ => .error (.unsupportedTerm (.coreCall op args dst optTgt uw))
    | [] =>
      match optTgt with
      | none => .error (.unsupportedTerm (.coreCall op args dst optTgt uw))
      | some target =>
        match binTreeGet? localsT dst.localId with
        | none => .error (.invalidLocal dst.localId)
        | some dstTy =>
          match symEvalOperandsWithTreesV2 localsT f.mem f.locals args with
          | none => .error (.unsupportedTerm (.coreCall op args dst optTgt uw))
          | some (typedArgs, slots1, argsObs) =>
            match binTreeGet? slots1 dst.localId with
            | none => .error (.invalidLocal dst.localId)
            | some dstSl =>
              if !isImmediateSlot dstSl then
                .error (.invalidLocal dst.localId)
              else
                match symEvalCoreCallV2 f.mem op typedArgs dstTy with
                | none => .error (.unsupportedTerm (.coreCall op args dst optTgt uw))
                | some (resSv, callObs) =>
                  match binTreeSet? slots1 dst.localId (.val resSv) with
                  | none => .error (.invalidLocal dst.localId)
                  | some slots2 =>
                    execNext ⟨f.defId, target, 0, slots2, f.mem⟩
                      (appendObs accObs
                        (appendObs argsObs
                          (appendObs callObs [.checkVal resSv dstTy])))
  | .sysrootCall op args dst optTgt uw =>
    match dst.projection with
    | _ :: _ => .error (.unsupportedTerm (.sysrootCall op args dst optTgt uw))
    | [] =>
      match optTgt with
      | none => .error (.unsupportedTerm (.sysrootCall op args dst optTgt uw))
      | some target =>
        if !callTargetAdmitted body bb (sysrootNumBody op) args dst
            (some target) uw then
          .error (.unsupportedTerm (.sysrootCall op args dst optTgt uw))
        else
          let expectedTy : MirTy := .int op.width op.signed
          match binTreeGet? localsT dst.localId with
          | none => .error (.invalidLocal dst.localId)
          | some dstTy =>
            if !symMirTyEq dstTy expectedTy then
              .error (.unsupportedTerm (.sysrootCall op args dst optTgt uw))
            else
              match symEvalOperandsWithTreesV2 localsT f.mem f.locals args with
              | none =>
                .error (.unsupportedTerm (.sysrootCall op args dst optTgt uw))
              | some (typedArgs, slots1, argsObs) =>
                match typedArgs with
                | [] =>
                  .error (.unsupportedTerm (.sysrootCall op args dst optTgt uw))
                | p1 :: tail1 =>
                  match tail1 with
                  | [] =>
                    .error (.unsupportedTerm (.sysrootCall op args dst optTgt uw))
                  | p2 :: tail2 =>
                    match tail2 with
                    | _ :: _ =>
                      .error (.unsupportedTerm (.sysrootCall op args dst optTgt uw))
                    | [] =>
                      let (t1, sv1) := p1
                      let (t2, sv2) := p2
                      if !symMirTyEq t1 expectedTy || !symMirTyEq t2 expectedTy then
                        .error (.unsupportedTerm (.sysrootCall op args dst optTgt uw))
                      else
                        match binTreeGet? slots1 dst.localId with
                        | none => .error (.invalidLocal dst.localId)
                        | some dstSl =>
                          if !isImmediateSlot dstSl then
                            .error (.invalidLocal dst.localId)
                          else
                            let resSv : SymValV2 :=
                              .binOp (sysrootNumBinOp op.kind) sv1 sv2
                            match binTreeSet? slots1 dst.localId (.val resSv) with
                            | none => .error (.invalidLocal dst.localId)
                            | some slots2 =>
                              execNext ⟨f.defId, target, 0, slots2, f.mem⟩
                                (appendObs accObs
                                  (appendObs argsObs [.checkVal resSv expectedTy]))
  | .unreachable => .error (.unsupportedTerm .unreachable)
  | .unwindResume => .error (.unsupportedTerm .unwindResume)
  | .callNe eqC args dst tgt uw =>
    .error (.unsupportedTerm (.callNe eqC args dst tgt uw))
  | .callVia via c args dst tgt uw =>
    .error (.unsupportedTerm (.callVia via c args dst tgt uw))
  | .drop p tgt uw => .error (.unsupportedTerm (.drop p tgt uw))
  | .unsupported => .error (.unsupportedTerm .unsupported)

/-- Core recursive `SymTreeV2` executor with pre-indexed `BinTree` locals &
basic blocks and an optional `bypassCut` flag for stepping out of cutpoints. -/
@[expose] noncomputable def symExecTreeV2WithTrees (body : Body)
    (localsT : BinTree MirTy) (blocksT : BinTree BasicBlock)
    (cuts : SymCutConfigV2) :
    Bool → Nat → SymFrameV2 → List SymObligationV2 →
      Except SymErrV2 SymTreeV2
  | _, 0, _, _ => .error .outOfFuel
  | bypassCut, fuel + 1, f, accObs =>
    if !bypassCut && isCutSiteV2 cuts f.blockIdx f.stmtIdx then
      .ok (.cutBlock f.blockIdx f accObs)
    else
      match binTreeGet? blocksT f.blockIdx with
      | none => .error (.missingBlock f.blockIdx)
      | some bb =>
        match symGetElem? bb.statements f.stmtIdx with
        | some stmt =>
          match symStepStmtWithTreesV2 localsT f stmt with
          | .error e => .error e
          | .ok (f', stepObs) =>
            symExecTreeV2WithTrees body localsT blocksT cuts false fuel f'
              (appendObs accObs stepObs)
        | none =>
          if !Nat.beq f.stmtIdx bb.statements.length then
            .error (.missingBlock f.blockIdx)
          else
            symStepTermWithTreesV2 body localsT blocksT cuts bb f accObs
              (symExecTreeV2WithTrees body localsT blocksT cuts false fuel)

/-- Execute a Profile v2 body symbolically from frame `f` up to `fuel` steps,
building a first-order `SymTreeV2` with modular cutpoints (`0` `._unsafe_rec`).
-/
@[expose] noncomputable def symExecTreeV2 (body : Body) (cuts : SymCutConfigV2)
    (fuel : Nat) (f : SymFrameV2) (accObs : List SymObligationV2) :
    Except SymErrV2 SymTreeV2 :=
  symExecTreeV2WithTrees body (binTreeOfList body.locals)
    (binTreeOfList body.basicBlocks) cuts false fuel f accObs

/-- Step out of a modular cutpoint `f` (`bypassCut = true` on step 0) and then
run `symExecTreeV2` up to `fuel` additional steps until reaching the next
cutpoint or return. Designed for per-iteration `Anneal.LoopInvV2` proofs. -/
@[expose] noncomputable def symExecFromCutStepV2 (body : Body)
    (cuts : SymCutConfigV2) (fuel : Nat) (f : SymFrameV2)
    (accObs : List SymObligationV2) : Except SymErrV2 SymTreeV2 :=
  symExecTreeV2WithTrees body (binTreeOfList body.locals)
    (binTreeOfList body.basicBlocks) cuts true (fuel + 1) f accObs

end Anneal.MirSymExec.V2

end
