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
public import Anneal.Stdlib.Result

public section

namespace Anneal.Stdlib.Try

open Trusted.MirAst Trusted.MirSemantics Anneal.InitLemmas Anneal.MirWp
open Anneal.Stdlib Anneal.Stdlib.Result

/-!
# Zero-TCB Verified `Try`, `FromResidual`, and `Option` Unwrap/Take
  (`Anneal.Stdlib.Try`)

Pure specifications, algebraic laws, zero-`CoreCallOp` (and `panicAbort` for
`Option::unwrap`) Profile v2 MIR models, and `CoreContracts` characterizations
and spec bridges for:
- `<Option<uN> as core::ops::Try>::branch`
- `<Option<uN> as core::ops::FromResidual<Option<Infallible>>>::from_residual`
- `<Result<uN, uN> as core::ops::Try>::branch`
- `<Result<uN, uN> as core::ops::FromResidual<Result<Infallible, uN>>>`
  (`from_residual`)
- `core::option::Option::<uN>::unwrap` (clean return on `Some`, clean abort
  under `--panic abort` on `None` via `CoreCallOp.panicAbort`)
- `core::option::Option::<uN>::take` (value-level `(old, None)` MIR model plus
  `CoreContracts` characterization connecting `CoreCallOp.optionTake` to
  `execMemReplace`)
- `tryParseHeaderU8Body`: a zero-`CoreCallOp` `zerocopy`-style fallible byte
  header parser (`&[u8], u8 -> Option<u8>`) exercising `?`-operator
  `ControlFlow` residual desugaring over a live byte slice.

Every non-panicking MIR body executes directly through Anneal's Profile v2
interpreter using only `Rvalue.discriminant`, `TerminatorKind.switchInt`,
`ProjectionElem.downcast`, `ProjectionElem.field`, `Rvalue.aggregateAdtEnum`,
`Rvalue.aggregateOption`, `Rvalue.aggregateTuple`,
`Rvalue.unaryOp .ptrMetadata`,
`Rvalue.binaryOp`, `Rvalue.use`, and `TerminatorKind.return_` — zero trusted
`CoreCallOp` axioms.

Gap: these bodies use `anneal::stdlib_model::try_ops::*` identities and
monomorphic by-value signatures (`Option<uN>`, `Result<uN, uN>`, and value-level
`(Option<uN>, Option<uN>)` for `Option::take`); automated bridging from captured
sysroot `core` MIR (`&mut Option<T>` ABIs and generic `Try`/`FromResidual` trait
dispatch) is not yet implemented.
-/

/-! ## Pure Specifications & Algebraic Laws -/

/-- Pure two-branch specification of `core::ops::ControlFlow<B, C>`:
`continue_ c` for normal continuation and `break_ b` for early exit. -/
inductive SpecControlFlow (B C : Type) where
  | continue_ (val : C)
  | break_ (residual : B)

/-- Pure specification of `<Option<T> as Try>::branch`. -/
@[expose] def specTryBranchOption : Option Val → SpecControlFlow Unit Val
  | some v => .continue_ v
  | none => .break_ ()

/-- Pure specification of
`<Option<T> as FromResidual<Option<Infallible>>>::from_residual`. -/
@[expose] def specFromResidualOption : Unit → Option Val
  | () => none

/-- Pure specification of `<Result<T, E> as Try>::branch` over variant index
(`0 = Ok`, `1 = Err`) and payload value. -/
@[expose] def specTryBranchResult (variant : Nat) (payload : Val) :
    SpecControlFlow Val Val :=
  if Nat.beq variant 0 then .continue_ payload else .break_ payload

/-- Pure specification of
`<Result<T, E> as FromResidual<Result<Infallible, E>>>::from_residual`:
maps residual error `e` to `Err(e)` (variant `1`, payload `e`). -/
@[expose] def specFromResidualResult (err : Val) : Nat × Val :=
  (1, err)

/-- Pure `?`-operator bind composition for `Option` built directly from
`specTryBranchOption` and `specFromResidualOption`. -/
@[expose] def specTryBindOption (opt : Option Val) (k : Val → Option Val) :
    Option Val :=
  match specTryBranchOption opt with
  | .continue_ v => k v
  | .break_ r => specFromResidualOption r

/-- Pure `?`-operator bind composition for `Result` (encoded as
`(variant, payload)`)
built directly from `specTryBranchResult` and `specFromResidualResult`. -/
@[expose] def specTryBindResult (res : Nat × Val) (k : Val → Nat × Val) :
    Nat × Val :=
  match specTryBranchResult res.1 res.2 with
  | .continue_ v => k v
  | .break_ e => specFromResidualResult e

/-- Pure total specification of `Option::unwrap`: `some v` yields `some v`,
and `none` yields `none` (corresponding to panic in operational semantics). -/
@[expose] def specOptionUnwrap : Option Val → Option Val
  | some v => some v
  | none => none

/-- Pure value-level specification of `Option::take`: returns
`(returned_old, new_slot)` where `new_slot = none`. -/
@[expose] def specOptionTake (opt : Option Val) : Option Val × Option Val :=
  (opt, none)

/-- `Try`/`FromResidual` round-trip law for `Option`: branching on
`from_residual(())` always breaks with `()`. -/
theorem specTryBranchOption_fromResidualOption :
    specTryBranchOption (specFromResidualOption ()) = .break_ () := rfl

/-- `<Option as Try>::branch` on `Some(v)` continues with `v`. -/
theorem specTryBranchOption_some (v : Val) :
    specTryBranchOption (some v) = .continue_ v := rfl

/-- `<Option as Try>::branch` on `None` breaks with `()`. -/
theorem specTryBranchOption_none :
    specTryBranchOption none = .break_ () := rfl

/-- `Try`/`FromResidual` round-trip law for `Result`: branching on
`from_residual(e)` always breaks with `e`. -/
theorem specTryBranchResult_fromResidualResult (e : Val) :
    let r := specFromResidualResult e
    specTryBranchResult r.1 r.2 = .break_ e := rfl

/-- `<Result as Try>::branch` on `Ok(v)` (`variant = 0`) continues with `v`. -/
theorem specTryBranchResult_ok (v : Val) :
    specTryBranchResult 0 v = .continue_ v := rfl

/-- `<Result as Try>::branch` on `Err(e)` (`variant = 1`) breaks with `e`. -/
theorem specTryBranchResult_err (e : Val) :
    specTryBranchResult 1 e = .break_ e := rfl

/-- `Option` `?`-propagation short-circuits on `None`. -/
theorem specTryBindOption_none (k : Val → Option Val) :
    specTryBindOption none k = none := rfl

/-- `Option` `?`-propagation forwards `Some(v)` to `k v`. -/
theorem specTryBindOption_some (v : Val) (k : Val → Option Val) :
    specTryBindOption (some v) k = k v := rfl

/-- `Option` `?`-propagation right identity (`x?` returned as `Some`). -/
theorem specTryBindOption_right_id (opt : Option Val) :
    specTryBindOption opt some = opt := by
  cases opt <;> rfl

/-- `Option` `?`-propagation is associative across chained fallible steps. -/
theorem specTryBindOption_assoc (opt : Option Val)
    (f g : Val → Option Val) :
    specTryBindOption (specTryBindOption opt f) g =
      specTryBindOption opt (fun x => specTryBindOption (f x) g) := by
  cases opt <;> rfl

/-- `Result` `?`-propagation short-circuits on `Err(e)` (`variant = 1`). -/
theorem specTryBindResult_err (e : Val) (k : Val → Nat × Val) :
    specTryBindResult (1, e) k = (1, e) := rfl

/-- `Result` `?`-propagation forwards `Ok(v)` (`variant = 0`) to `k v`. -/
theorem specTryBindResult_ok (v : Val) (k : Val → Nat × Val) :
    specTryBindResult (0, v) k = k v := rfl

/-- `Result` `?`-propagation is associative on valid `Result` variants
(`0 = Ok`, `1 = Err`). -/
theorem specTryBindResult_assoc {vi : Nat} (p : Val)
    (hVi : vi = 0 ∨ vi = 1) (f g : Val → Nat × Val) :
    specTryBindResult (specTryBindResult (vi, p) f) g =
      specTryBindResult (vi, p) (fun x => specTryBindResult (f x) g) := by
  cases hVi with
  | inl h0 => subst h0; rfl
  | inr h1 => subst h1; rfl

/-- `Option::take` returns the previous value in the first component and leaves
`None` in the second component. -/
theorem specOptionTake_components (opt : Option Val) :
    (specOptionTake opt).1 = opt ∧ (specOptionTake opt).2 = none :=
  ⟨rfl, rfl⟩

/-- `Option::take` is idempotent on the replaced slot: a second `take` always
returns `(None, None)`. -/
theorem specOptionTake_idem (opt : Option Val) :
    specOptionTake (specOptionTake opt).2 = (none, none) := rfl

/-- `Option::unwrap` succeeds iff the value is `Some`. -/
theorem specOptionUnwrap_isSome_iff (opt : Option Val) :
    (specOptionUnwrap opt).isSome = opt.isSome := by
  cases opt <;> rfl

/-! ## Value Encodings & Canonical `ControlFlow` / Residual ADT Layouts -/

/-- Encode `SpecControlFlow Unit Val` into the Profile v2 `Val` of
`ControlFlow<Option<Infallible>, T>`:
`Continue(v) ↦ .adtVal 0 (.tuple [v])`,
`Break(None) ↦ .adtVal 1 (.tuple [.adtVal 0 (.tuple [])])`. -/
@[expose] def controlFlowOptionVal : SpecControlFlow Unit Val → Val
  | .continue_ v => .adtVal 0 (.tuple [v])
  | .break_ () => .adtVal 1 (.tuple [.adtVal 0 (.tuple [])])

/-- Encode `SpecControlFlow Val Val` into the Profile v2 `Val` of
`ControlFlow<Result<Infallible, E>, T>`:
`Continue(v) ↦ .adtVal 0 (.tuple [v])`,
`Break(Err(e)) ↦ .adtVal 1 (.tuple [.adtVal 1 (.tuple [e])])`. -/
@[expose] def controlFlowResultVal : SpecControlFlow Val Val → Val
  | .continue_ v => .adtVal 0 (.tuple [v])
  | .break_ e => .adtVal 1 (.tuple [.adtVal 1 (.tuple [e])])

/-- Synthetic `.single`-encoded `AdtEnumLayout` for `Option<Infallible>`
(the `Try::Residual` of `Option<T>`): variant `0` (`None`, inhabited) has zero
fields; variant `1` (`Some(!)`, uninhabited) carries `.never`. -/
@[expose] noncomputable def optionResidualLayout : AdtEnumLayout :=
  { id := 7101
    size := 0
    alignLog2 := 0
    discrWidth := .isize
    discrSigned := true
    discriminants := [0, 1]
    tagOffset := 0
    tagWidth := .i8
    tagSigned := false
    tagValidStart := 0
    tagValidEnd := 0
    encoding := .single }

/-- Variant structs `[None, Some(!)]` for `optionResidualTy`. -/
@[expose] noncomputable def optionResidualVariants : List MirTy :=
  [MirTy.struct_ { id := 7102, size := 0, alignLog2 := 0, fieldOffsets := [] } [],
   MirTy.struct_ { id := 7103, size := 0, alignLog2 := 0, fieldOffsets := [0] } [.never]]

/-- Canonical `MirTy` for `Option<Infallible>` satisfying
`adtOptionResidualV2`. -/
@[expose] noncomputable def optionResidualTy : MirTy :=
  .adtEnum optionResidualLayout optionResidualVariants

/-- Synthetic `.single`-encoded `AdtEnumLayout` for `Result<Infallible, uN>`
(the `Try::Residual` of `Result<T, uN>`): variant `0` (`Ok(!)`, uninhabited)
carries `.never`; variant `1` (`Err(uN)`, inhabited) carries `.int w false`. -/
@[expose] noncomputable def resultResidualUintLayout (w : IntWidth) :
    AdtEnumLayout :=
  { id := 7104
    size := w.byteSize
    alignLog2 := uintAlignLog2 w
    discrWidth := .isize
    discrSigned := true
    discriminants := [0, 1]
    tagOffset := 0
    tagWidth := .i8
    tagSigned := false
    tagValidStart := 1
    tagValidEnd := 1
    encoding := .single }

/-- Variant structs `[Ok(!), Err(uN)]` for `resultResidualUintTy w`. -/
@[expose] noncomputable def resultResidualUintVariants (w : IntWidth) :
    List MirTy :=
  let sz := w.byteSize
  let al := uintAlignLog2 w
  [MirTy.struct_ { id := 7105, size := sz, alignLog2 := al, fieldOffsets := [0] }
      [.never],
   MirTy.struct_ { id := 7106, size := sz, alignLog2 := al, fieldOffsets := [0] }
      [.int w false]]

/-- Canonical `MirTy` for `Result<Infallible, uN>` satisfying
`adtResultResidualV2 (.int w false)`. -/
@[expose] noncomputable def resultResidualUintTy (w : IntWidth) : MirTy :=
  .adtEnum (resultResidualUintLayout w) (resultResidualUintVariants w)

/-- Synthetic direct-tagged `AdtEnumLayout` for
`ControlFlow<Option<Infallible>, uN>`. -/
@[expose] noncomputable def controlFlowOptionUintLayout (w : IntWidth) :
    AdtEnumLayout :=
  { id := 7107
    size := w.byteSize + w.byteSize
    alignLog2 := uintAlignLog2 w
    discrWidth := .isize
    discrSigned := true
    discriminants := [0, 1]
    tagOffset := 0
    tagWidth := .i8
    tagSigned := false
    tagValidStart := 0
    tagValidEnd := 1
    encoding := .direct }

/-- Variant structs `[Continue(uN), Break(Option<Infallible>)]` for
`controlFlowOptionUintTy w`. -/
@[expose] noncomputable def controlFlowOptionUintVariants (w : IntWidth) :
    List MirTy :=
  let sz := w.byteSize + w.byteSize
  let al := uintAlignLog2 w
  let contStruct := MirTy.struct_
    { id := 7108, size := sz, alignLog2 := al, fieldOffsets := [w.byteSize] }
    [.int w false]
  let brkStruct := MirTy.struct_
    { id := 7109, size := sz, alignLog2 := al, fieldOffsets := [w.byteSize] }
    [optionResidualTy]
  [contStruct, brkStruct]

/-- Canonical `MirTy` for `ControlFlow<Option<Infallible>, uN>` satisfying
`adtControlFlowV2 (.int w false) adtOptionResidualV2`. -/
@[expose] noncomputable def controlFlowOptionUintTy (w : IntWidth) : MirTy :=
  .adtEnum (controlFlowOptionUintLayout w) (controlFlowOptionUintVariants w)

/-- Synthetic direct-tagged `AdtEnumLayout` for
`ControlFlow<Result<Infallible, uN>, uN>`. -/
@[expose] noncomputable def controlFlowResultUintLayout (w : IntWidth) :
    AdtEnumLayout :=
  { id := 7110
    size := w.byteSize + w.byteSize
    alignLog2 := uintAlignLog2 w
    discrWidth := .isize
    discrSigned := true
    discriminants := [0, 1]
    tagOffset := 0
    tagWidth := .i8
    tagSigned := false
    tagValidStart := 0
    tagValidEnd := 1
    encoding := .direct }

/-- Variant structs `[Continue(uN), Break(Result<Infallible, uN>)]` for
`controlFlowResultUintTy w`. -/
@[expose] noncomputable def controlFlowResultUintVariants (w : IntWidth) :
    List MirTy :=
  let sz := w.byteSize + w.byteSize
  let al := uintAlignLog2 w
  let contStruct := MirTy.struct_
    { id := 7111, size := sz, alignLog2 := al, fieldOffsets := [w.byteSize] }
    [.int w false]
  let brkStruct := MirTy.struct_
    { id := 7112, size := sz, alignLog2 := al, fieldOffsets := [w.byteSize] }
    [resultResidualUintTy w]
  [contStruct, brkStruct]

/-- Canonical `MirTy` for `ControlFlow<Result<Infallible, uN>, uN>` satisfying
`adtControlFlowV2 (.int w false) (adtResultResidualV2 (.int w false))`. -/
@[expose] noncomputable def controlFlowResultUintTy (w : IntWidth) : MirTy :=
  .adtEnum (controlFlowResultUintLayout w) (controlFlowResultUintVariants w)

/-- `optionResidualTy` satisfies `adtOptionResidualV2`. -/
theorem optionResidualTy_shape :
    adtOptionResidualV2 optionResidualTy = true := rfl

/-- `resultResidualUintTy w` satisfies `adtResultResidualV2 (.int w false)`. -/
theorem resultResidualUintTy_shape (w : IntWidth) :
    adtResultResidualV2 (.int w false) (resultResidualUintTy w) = true := by
  cases w <;> rfl

/-- `controlFlowOptionUintTy w` satisfies `adtControlFlowV2`. -/
theorem controlFlowOptionUintTy_shape (w : IntWidth) :
    adtControlFlowV2 (.int w false) adtOptionResidualV2
      (controlFlowOptionUintTy w) = true := by
  cases w <;> rfl

/-- `controlFlowResultUintTy w` satisfies `adtControlFlowV2`. -/
theorem controlFlowResultUintTy_shape (w : IntWidth) :
    adtControlFlowV2 (.int w false) (adtResultResidualV2 (.int w false))
      (controlFlowResultUintTy w) = true := by
  cases w <;> rfl

/-- `optionResidualTy` has a valid zero-sized Profile v2 layout `⟨0, 0⟩`. -/
theorem optionResidualTy_layout :
    layoutOfTyV2 optionResidualTy = some ⟨0, 0⟩ := rfl

/-- `resultResidualUintTy w` has valid Profile v2 layout
`⟨w.byteSize, uintAlignLog2 w⟩`. -/
theorem resultResidualUintTy_layout (w : IntWidth) :
    layoutOfTyV2 (resultResidualUintTy w) =
      some ⟨w.byteSize, uintAlignLog2 w⟩ := by
  cases w <;> rfl

/-- `controlFlowOptionUintTy w` has valid Profile v2 layout
`⟨w.byteSize + w.byteSize, uintAlignLog2 w⟩`. -/
theorem controlFlowOptionUintTy_layout (w : IntWidth) :
    layoutOfTyV2 (controlFlowOptionUintTy w) =
      some ⟨w.byteSize + w.byteSize, uintAlignLog2 w⟩ := by
  cases w <;> rfl

/-- `controlFlowResultUintTy w` has valid Profile v2 layout
`⟨w.byteSize + w.byteSize, uintAlignLog2 w⟩`. -/
theorem controlFlowResultUintTy_layout (w : IntWidth) :
    layoutOfTyV2 (controlFlowResultUintTy w) =
      some ⟨w.byteSize + w.byteSize, uintAlignLog2 w⟩ := by
  cases w <;> rfl

/-! ## Pure-MIR Bodies (Zero `CoreCallOp` Except `panicAbort`) -/

/-- Hand-written MIR model `Body` for `<Option<uN> as Try>::branch`.
Locals: `_0 : ControlFlow<Option<Infallible>, uN>`, `_1 : Option<uN>`,
`_2 : isize`, `_3 : uN`, `_4 : Option<Infallible>`. -/
@[expose] noncomputable def tryBranchOptionBody (w : IntWidth) : Body :=
  { identity := "anneal::stdlib_model::try_ops::try_branch_option"
    argumentCount := 1
    isUnsafe := false
    isExternal := false
    abi := .rust
    locals := [controlFlowOptionUintTy w, .option (.int w false),
      .int .isize true, .int w false, optionResidualTy]
    basicBlocks := [
      -- bb0: _2 = discriminant(_1); switchInt(_2) [1: bb1, otherwise: bb2]
      { statements := [.assign ⟨2, []⟩ (.discriminant ⟨1, []⟩)]
        terminator := .switchInt (.copy ⟨2, []⟩)
          { branches := [(1, 1)], otherwise := 2 } },
      -- bb1 (Some): _3 = copy ((_1 as Some).0); _0 = Continue(_3); return
      { statements := [
          .assign ⟨3, []⟩
            (.use (.copy ⟨1, [.downcast 1, .field 0 (.int w false)]⟩)),
          .assign ⟨0, []⟩
            (.aggregateAdtEnum (controlFlowOptionUintTy w) 0 [.copy ⟨3, []⟩])
        ]
        terminator := .return_ },
      -- bb2 (None): _4 = Option::<Infallible>::None; _0 = Break(_4); return
      { statements := [
          .assign ⟨4, []⟩ (.aggregateAdtEnum optionResidualTy 0 []),
          .assign ⟨0, []⟩
            (.aggregateAdtEnum (controlFlowOptionUintTy w) 1 [.copy ⟨4, []⟩])
        ]
        terminator := .return_ }
    ] }

/-- Hand-written MIR model `Body` for
`<Option<uN> as FromResidual<Option<Infallible>>>::from_residual`.
Locals: `_0 : Option<uN>`, `_1 : Option<Infallible>`, `_2 : isize`. -/
@[expose] noncomputable def fromResidualOptionBody (w : IntWidth) : Body :=
  { identity := "anneal::stdlib_model::try_ops::from_residual_option"
    argumentCount := 1
    isUnsafe := false
    isExternal := false
    abi := .rust
    locals := [.option (.int w false), optionResidualTy, .int .isize true]
    basicBlocks := [
      -- bb0: _2 = discriminant(_1); switchInt(_2) [0: bb1, otherwise: bb1]
      { statements := [.assign ⟨2, []⟩ (.discriminant ⟨1, []⟩)]
        terminator := .switchInt (.copy ⟨2, []⟩)
          { branches := [(0, 1)], otherwise := 1 } },
      -- bb1 (None): _0 = Option::<uN>::None; return
      { statements := [
          .assign ⟨0, []⟩ (.aggregateOption 0 (.int w false) none)
        ]
        terminator := .return_ }
    ] }

/-- Hand-written MIR model `Body` for `<Result<uN, uN> as Try>::branch`.
Locals: `_0 : ControlFlow<Result<Infallible, uN>, uN>`, `_1 : Result<uN, uN>`,
`_2 : isize`, `_3 : uN`, `_4 : Result<Infallible, uN>`. -/
@[expose] noncomputable def tryBranchResultBody (w : IntWidth) : Body :=
  { identity := "anneal::stdlib_model::try_ops::try_branch_result"
    argumentCount := 1
    isUnsafe := false
    isExternal := false
    abi := .rust
    locals := [controlFlowResultUintTy w, resultUintTy w,
      .int .isize true, .int w false, resultResidualUintTy w]
    basicBlocks := [
      -- bb0: _2 = discriminant(_1); switchInt(_2) [0: bb1, otherwise: bb2]
      { statements := [.assign ⟨2, []⟩ (.discriminant ⟨1, []⟩)]
        terminator := .switchInt (.copy ⟨2, []⟩)
          { branches := [(0, 1)], otherwise := 2 } },
      -- bb1 (Ok): _3 = copy ((_1 as Ok).0); _0 = Continue(_3); return
      { statements := [
          .assign ⟨3, []⟩
            (.use (.copy ⟨1, [.downcast 0, .field 0 (.int w false)]⟩)),
          .assign ⟨0, []⟩
            (.aggregateAdtEnum (controlFlowResultUintTy w) 0 [.copy ⟨3, []⟩])
        ]
        terminator := .return_ },
      -- bb2 (Err): _3 = ((_1 as Err).0); _4 = Err(_3); _0 = Break(_4); return
      { statements := [
          .assign ⟨3, []⟩
            (.use (.copy ⟨1, [.downcast 1, .field 0 (.int w false)]⟩)),
          .assign ⟨4, []⟩
            (.aggregateAdtEnum (resultResidualUintTy w) 1 [.copy ⟨3, []⟩]),
          .assign ⟨0, []⟩
            (.aggregateAdtEnum (controlFlowResultUintTy w) 1 [.copy ⟨4, []⟩])
        ]
        terminator := .return_ }
    ] }

/-- Hand-written MIR model `Body` for
`<Result<uN, uN> as FromResidual<Result<Infallible, uN>>>::from_residual`.
Locals: `_0 : Result<uN, uN>`, `_1 : Result<Infallible, uN>`, `_2 : uN`. -/
@[expose] noncomputable def fromResidualResultBody (w : IntWidth) : Body :=
  { identity := "anneal::stdlib_model::try_ops::from_residual_result"
    argumentCount := 1
    isUnsafe := false
    isExternal := false
    abi := .rust
    locals := [resultUintTy w, resultResidualUintTy w, .int w false]
    basicBlocks := [
      -- bb0: _2 = copy ((_1 as Err).0); _0 = Result::Err(_2); return
      { statements := [
          .assign ⟨2, []⟩
            (.use (.copy ⟨1, [.downcast 1, .field 0 (.int w false)]⟩)),
          .assign ⟨0, []⟩
            (.aggregateAdtEnum (resultUintTy w) 1 [.copy ⟨2, []⟩])
        ]
        terminator := .return_ }
    ] }

/-- UTF-8 bytes for `"called Option::unwrap on a None value"` (length 37,
valid UTF-8 panic message for `optionUnwrapBody`'s `bb2` `panicAbort`). -/
@[expose] noncomputable def optionUnwrapPanicMsgBytes : List RodataByte :=
  [.init 99, .init 97, .init 108, .init 108, .init 101, .init 100, .init 32,
   .init 79, .init 112, .init 116, .init 105, .init 111, .init 110, .init 58,
   .init 58, .init 117, .init 110, .init 119, .init 114, .init 97, .init 112,
   .init 32, .init 111, .init 110, .init 32, .init 97, .init 32, .init 78,
   .init 111, .init 110, .init 101, .init 32, .init 118, .init 97, .init 108,
   .init 117, .init 101]

/-- `&'static str` constant operand for `optionUnwrapBody`'s `bb2`
`CoreCallOp.panicAbort` terminator. -/
@[expose] noncomputable def optionUnwrapPanicMsgConst : ConstOperand :=
  ⟨.ref .shared .str, .rodataRef optionUnwrapPanicMsgBytes 0 0 (some 37)⟩

/-- Hand-written MIR model `Body` for `Option::<uN>::unwrap`: returns the
payload on `Some(v)` and invokes `CoreCallOp.panicAbort` on `None`.
Locals: `_0 : uN`, `_1 : Option<uN>`, `_2 : isize`, `_3 : never`. -/
@[expose] noncomputable def optionUnwrapBody (w : IntWidth) : Body :=
  { identity := "anneal::stdlib_model::try_ops::option_unwrap"
    argumentCount := 1
    isUnsafe := false
    isExternal := false
    abi := .rust
    locals := [.int w false, .option (.int w false), .int .isize true, .never]
    basicBlocks := [
      -- bb0: _2 = discriminant(_1); switchInt(_2) [1: bb1, otherwise: bb2]
      { statements := [.assign ⟨2, []⟩ (.discriminant ⟨1, []⟩)]
        terminator := .switchInt (.copy ⟨2, []⟩)
          { branches := [(1, 1)], otherwise := 2 } },
      -- bb1 (Some): _0 = copy ((_1 as Some).0); return
      { statements := [
          .assign ⟨0, []⟩
            (.use (.copy ⟨1, [.downcast 1, .field 0 (.int w false)]⟩))
        ]
        terminator := .return_ },
      -- bb2 (None): panicAbort("called Option::unwrap on a None value")
      { statements := []
        terminator := .coreCall .panicAbort [.constant optionUnwrapPanicMsgConst]
          ⟨3, []⟩ none .terminate }
    ] }

/-- Pure value-level MIR `Body` for `Option::<uN>::take`:
`opt ↦ (opt, None)` (returning `(returned_old, new_slot)`).
Locals: `_0 : (Option<uN>, Option<uN>)`, `_1 : Option<uN>`,
`_2 : Option<uN>`. -/
@[expose] noncomputable def optionTakeBody (w : IntWidth) : Body :=
  { identity := "anneal::stdlib_model::try_ops::option_take"
    argumentCount := 1
    isUnsafe := false
    isExternal := false
    abi := .rust
    locals := [.tuple [.option (.int w false), .option (.int w false)],
      .option (.int w false), .option (.int w false)]
    basicBlocks := [
      -- bb0: _2 = None; _0 = (_1, _2); return
      { statements := [
          .assign ⟨2, []⟩ (.aggregateOption 0 (.int w false) none),
          .assign ⟨0, []⟩ (.aggregateTuple [.copy ⟨1, []⟩, .copy ⟨2, []⟩])
        ]
        terminator := .return_ }
    ] }

/-- Zero-`CoreCallOp` `zerocopy`-style fallible byte header parser modeling
`?`-operator `ControlFlow` desugaring over a live `&[u8]` slice:
given `(bytes: &[u8], expected_magic: u8) -> Option<u8>`, checks
`bytes.len() >= 2` and `bytes[0] == expected_magic`, constructs an intermediate
`ControlFlow<Option<Infallible>, u8>` holding `Continue(bytes[1])` or
`Break(None)`, and branches on its discriminant to return `Some(bytes[1])` or
`None`.
Locals: `_0 : Option<u8>`, `_1 : &[u8]`, `_2 : u8` (`expected_magic`),
`_3 : usize` (`len`), `_4 : bool` (`len < 2`), `_5 : u8` (`bytes[0]`),
`_6 : bool` (`bytes[0] == expected_magic`), `_7 : u8` (`bytes[1]`),
`_8 : Option<Infallible>`, `_9 : ControlFlow<Option<Infallible>, u8>`,
`_10 : isize` (`discriminant(_9)`), `_11 : u8` (`(_9 as Continue).0`). -/
@[expose] noncomputable def tryParseHeaderU8Body : Body :=
  { identity := "anneal::stdlib_model::try_ops::try_parse_header_u8"
    argumentCount := 2
    isUnsafe := false
    isExternal := false
    abi := .rust
    locals := [
      .option (.int .i8 false),
      .ref .shared (.slice (.int .i8 false)),
      .int .i8 false,
      .int .isize false,
      .bool,
      .int .i8 false,
      .bool,
      .int .i8 false,
      optionResidualTy,
      controlFlowOptionUintTy .i8,
      .int .isize true,
      .int .i8 false
    ]
    basicBlocks := [
      -- bb0: _3 = ptrMetadata(_1); _4 = lt(_3, 2); switchInt(_4) [1: bb3, _: 1]
      { statements := [
          .assign ⟨3, []⟩ (.unaryOp .ptrMetadata (.copy ⟨1, []⟩)),
          .assign ⟨4, []⟩
            (.binaryOp .lt (.copy ⟨3, []⟩)
              (.constant ⟨.int .isize false, .scalar (BitVec.ofNat 128 2)⟩))
        ]
        terminator := .switchInt (.copy ⟨4, []⟩)
          { branches := [(1, 3)], otherwise := 1 } },
      -- bb1 (len >= 2): _5 = (*_1)[0]; _6 = (_5 == _2); switchInt(_6) [1:2,_:3]
      { statements := [
          .assign ⟨5, []⟩
            (.use (.copy ⟨1, [.deref, .constantIndex 0 1 false]⟩)),
          .assign ⟨6, []⟩ (.binaryOp .eq (.copy ⟨5, []⟩) (.copy ⟨2, []⟩))
        ]
        terminator := .switchInt (.copy ⟨6, []⟩)
          { branches := [(1, 2)], otherwise := 3 } },
      -- bb2 (magic ok): _7 = (*_1)[1]; _9 = Continue(_7); goto bb4
      { statements := [
          .assign ⟨7, []⟩
            (.use (.copy ⟨1, [.deref, .constantIndex 1 2 false]⟩)),
          .assign ⟨9, []⟩
            (.aggregateAdtEnum (controlFlowOptionUintTy .i8) 0 [.copy ⟨7, []⟩])
        ]
        terminator := .goto 4 },
      -- bb3 (fail): _8 = None; _9 = Break(_8); goto bb4
      { statements := [
          .assign ⟨8, []⟩ (.aggregateAdtEnum optionResidualTy 0 []),
          .assign ⟨9, []⟩
            (.aggregateAdtEnum (controlFlowOptionUintTy .i8) 1 [.copy ⟨8, []⟩])
        ]
        terminator := .goto 4 },
      -- bb4 (? desugar): _10 = discriminant(_9); switchInt(_10) [0: bb5, _: 6]
      { statements := [.assign ⟨10, []⟩ (.discriminant ⟨9, []⟩)]
        terminator := .switchInt (.copy ⟨10, []⟩)
          { branches := [(0, 5)], otherwise := 6 } },
      -- bb5 (Continue): _11 = (_9 as Continue).0; _0 = Some(_11); return
      { statements := [
          .assign ⟨11, []⟩
            (.use (.copy ⟨9, [.downcast 0, .field 0 (.int .i8 false)]⟩)),
          .assign ⟨0, []⟩
            (.aggregateOption 1 (.int .i8 false) (some (.copy ⟨11, []⟩)))
        ]
        terminator := .return_ },
      -- bb6 (Break): _0 = None; return
      { statements := [
          .assign ⟨0, []⟩ (.aggregateOption 0 (.int .i8 false) none)
        ]
        terminator := .return_ }
    ] }

/-! ## Operational Execution Proofs (Profile v2) -/

private theorem checkValV2_optionResidual_none :
    checkValV2 (.adtVal 0 (.tuple [])) optionResidualTy = true := rfl

private theorem checkValV2_resultResidual_err (w : IntWidth) (sv : ScalarVal)
    (hChk : checkVal (.scalar sv) (.int w false) = true) :
    checkValV2 (.adtVal 1 (.tuple [.scalar sv])) (resultResidualUintTy w) = true := by
  cases w <;> (
    change checkVal (.scalar sv) (.int _ false) && true = true
    rw [hChk]; rfl)

private theorem checkValV2_cfOption_cont (w : IntWidth) (sv : ScalarVal)
    (hChk : checkVal (.scalar sv) (.int w false) = true) :
    checkValV2 (.adtVal 0 (.tuple [.scalar sv]))
      (controlFlowOptionUintTy w) = true := by
  cases w <;> (
    change checkVal (.scalar sv) (.int _ false) && true = true
    rw [hChk]; rfl)

private theorem checkValV2_cfOption_brk (w : IntWidth) :
    checkValV2 (.adtVal 1 (.tuple [.adtVal 0 (.tuple [])]))
      (controlFlowOptionUintTy w) = true := by
  cases w <;> rfl

private theorem checkValV2_cfResult_cont (w : IntWidth) (sv : ScalarVal)
    (hChk : checkVal (.scalar sv) (.int w false) = true) :
    checkValV2 (.adtVal 0 (.tuple [.scalar sv]))
      (controlFlowResultUintTy w) = true := by
  cases w <;> (
    change checkVal (.scalar sv) (.int _ false) && true = true
    rw [hChk]; rfl)

private theorem checkValV2_cfResult_brk (w : IntWidth) (sv : ScalarVal)
    (hChk : checkVal (.scalar sv) (.int w false) = true) :
    checkValV2 (.adtVal 1 (.tuple [.adtVal 1 (.tuple [.scalar sv])]))
      (controlFlowResultUintTy w) = true := by
  cases w <;> (
    change (checkVal (.scalar sv) (.int _ false) && true) && true = true
    rw [hChk]; rfl)

private theorem checkValV2_result_err (w : IntWidth) (sv : ScalarVal)
    (hChk : checkVal (.scalar sv) (.int w false) = true) :
    checkValV2 (.adtVal 1 (.tuple [.scalar sv])) (resultUintTy w) = true := by
  cases w <;> (
    change checkVal (.scalar sv) (.int _ false) && true = true
    rw [hChk]; rfl)

private theorem truncateBits_isize_one_try :
    truncateBits .isize (BitVec.ofNat 128 1) = BitVec.ofNat 128 1 :=
  stdlib_truncateBits_ofNat_of_lt (by
    change 1 < Nat.pow 2 64
    exact Nat.le_of_ble_eq_true rfl)

private theorem evalRvalueV2_discriminant_result_err_try (w : IntWidth)
    (bodyLocals : List MirTy) (l : List LocalSlot) (cm : CallerMemory)
    (sv : ScalarVal)
    (hTy : Trusted.MirSemantics.getElem? bodyLocals 1 = some (resultUintTy w))
    (hSlot : Trusted.MirSemantics.getElem? l 1 =
      some (.immediate (some (.adtVal 1 (.tuple [.scalar sv]))))) :
    evalRvalueV2 bodyLocals l (entryMemoryWithCaller cm) (.int .isize true)
        (.discriminant ⟨1, []⟩) =
      .ok (.scalar ⟨.isize, true, BitVec.ofNat 128 1⟩, l,
        entryMemoryWithCaller cm) := by
  unfold evalRvalueV2
  dsimp only
  rw [hTy, hSlot]
  dsimp only [resultUintTy, evalAdtDiscriminantOfVal, resultUintLayout,
    Trusted.MirSemantics.getElem?, MirTy.beq, IntWidth.beq]
  exact congrArg (fun b => Except.ok (Val.scalar ⟨.isize, true, b⟩, l,
    entryMemoryWithCaller cm)) truncateBits_isize_one_try

private theorem evalRvalueV2_discriminant_cfOpt_brk_u8
    (bodyLocals : List MirTy) (l : List LocalSlot) (cm : CallerMemory)
    (hTy : Trusted.MirSemantics.getElem? bodyLocals 9 =
      some (controlFlowOptionUintTy .i8))
    (hSlot : Trusted.MirSemantics.getElem? l 9 =
      some (.immediate (some (.adtVal 1 (.tuple [.adtVal 0 (.tuple [])]))))) :
    evalRvalueV2 bodyLocals l (entryMemoryWithCaller cm) (.int .isize true)
        (.discriminant ⟨9, []⟩) =
      .ok (.scalar ⟨.isize, true, BitVec.ofNat 128 1⟩, l,
        entryMemoryWithCaller cm) := by
  unfold evalRvalueV2
  dsimp only
  rw [hTy, hSlot]
  dsimp only [controlFlowOptionUintTy, evalAdtDiscriminantOfVal,
    controlFlowOptionUintLayout, Trusted.MirSemantics.getElem?, MirTy.beq,
    IntWidth.beq]
  exact congrArg (fun b => Except.ok (Val.scalar ⟨.isize, true, b⟩, l,
    entryMemoryWithCaller cm)) truncateBits_isize_one_try

private theorem evalRvalueV2_use_option_some_field (w : IntWidth)
    (bodyLocals : List MirTy) (l : List LocalSlot) (cm : CallerMemory)
    (sv : ScalarVal)
    (hTy : Trusted.MirSemantics.getElem? bodyLocals 1 =
      some (.option (.int w false)))
    (hSlot : Trusted.MirSemantics.getElem? l 1 =
      some (.immediate (some (.optionVal (some (.scalar sv)))))) :
    evalRvalueV2 bodyLocals l (entryMemoryWithCaller cm) (.int w false)
        (.use (.copy ⟨1, [.downcast 1, .field 0 (.int w false)]⟩)) =
      .ok (.scalar sv, l, entryMemoryWithCaller cm) := by
  cases w <;> (
    unfold evalRvalueV2 evalOperandToSlotV2 readPlaceV2
    dsimp only
    rw [hTy, hSlot]
    rfl)

private theorem evalRvalueV2_use_result_ok_field (w : IntWidth)
    (bodyLocals : List MirTy) (l : List LocalSlot) (cm : CallerMemory)
    (sv : ScalarVal)
    (hTy : Trusted.MirSemantics.getElem? bodyLocals 1 = some (resultUintTy w))
    (hSlot : Trusted.MirSemantics.getElem? l 1 =
      some (.immediate (some (.adtVal 0 (.tuple [.scalar sv]))))) :
    evalRvalueV2 bodyLocals l (entryMemoryWithCaller cm) (.int w false)
        (.use (.copy ⟨1, [.downcast 0, .field 0 (.int w false)]⟩)) =
      .ok (.scalar sv, l, entryMemoryWithCaller cm) := by
  cases w <;> (
    unfold evalRvalueV2 evalOperandToSlotV2 readPlaceV2
    dsimp only
    rw [hTy, hSlot]
    rfl)

private theorem evalRvalueV2_use_result_err_field (w : IntWidth)
    (bodyLocals : List MirTy) (l : List LocalSlot) (cm : CallerMemory)
    (sv : ScalarVal)
    (hTy : Trusted.MirSemantics.getElem? bodyLocals 1 = some (resultUintTy w))
    (hSlot : Trusted.MirSemantics.getElem? l 1 =
      some (.immediate (some (.adtVal 1 (.tuple [.scalar sv]))))) :
    evalRvalueV2 bodyLocals l (entryMemoryWithCaller cm) (.int w false)
        (.use (.copy ⟨1, [.downcast 1, .field 0 (.int w false)]⟩)) =
      .ok (.scalar sv, l, entryMemoryWithCaller cm) := by
  cases w <;> (
    unfold evalRvalueV2 evalOperandToSlotV2 readPlaceV2
    dsimp only
    rw [hTy, hSlot]
    rfl)

private theorem evalRvalueV2_use_resultResidual_err_field (w : IntWidth)
    (bodyLocals : List MirTy) (l : List LocalSlot) (cm : CallerMemory)
    (sv : ScalarVal)
    (hTy : Trusted.MirSemantics.getElem? bodyLocals 1 =
      some (resultResidualUintTy w))
    (hSlot : Trusted.MirSemantics.getElem? l 1 =
      some (.immediate (some (.adtVal 1 (.tuple [.scalar sv]))))) :
    evalRvalueV2 bodyLocals l (entryMemoryWithCaller cm) (.int w false)
        (.use (.copy ⟨1, [.downcast 1, .field 0 (.int w false)]⟩)) =
      .ok (.scalar sv, l, entryMemoryWithCaller cm) := by
  cases w <;> (
    unfold evalRvalueV2 evalOperandToSlotV2 readPlaceV2
    dsimp only
    rw [hTy, hSlot]
    rfl)

private theorem evalRvalueV2_aggregateAdtEnum_singleton
    {bodyLocals : List MirTy} {locals : List LocalSlot} {mem : MemoryState}
    {enumTy fTy : MirTy} {vs : List MirTy} {sl : StructLayout} {lay : LayoutData}
    {vi lid : Nat} {v : Val}
    (hVars : adtVariantsV2 enumTy = some vs)
    (hLay : layoutOfTyV2 enumTy = some lay)
    (hGet : Trusted.MirSemantics.getElem? vs vi = some (.struct_ sl [fTy]))
    (hEqEnum : MirTy.beq enumTy enumTy = true)
    (hTy : Trusted.MirSemantics.getElem? bodyLocals lid = some fTy)
    (hSlot : Trusted.MirSemantics.getElem? locals lid = some (.immediate (some v)))
    (hSupp : isSupportedV2LocalTy fTy = true)
    (hEqF : MirTy.beq fTy fTy = true)
    (hChk : checkValV2 v fTy = true) :
    evalRvalueV2 bodyLocals locals mem enumTy
        (.aggregateAdtEnum enumTy vi [.copy ⟨lid, []⟩]) =
      .ok (.adtVal vi (.tuple [v]), locals, mem) := by
  unfold evalRvalueV2
  dsimp only
  rw [hVars, hLay]
  dsimp only
  rw [hGet]
  dsimp only
  have hNotEnum : (!MirTy.beq enumTy enumTy) = false := by rw [hEqEnum]; rfl
  rw [hNotEnum, ite_false_of (fun hc => by cases hc)]
  unfold evalArgOperandsV2 evalOperandToSlotV2 readPlaceV2
  dsimp only
  rw [hTy, hSlot]
  dsimp only
  have hNotSupp : (!isSupportedV2LocalTy fTy) = false := by rw [hSupp]; rfl
  rw [hNotSupp, ite_false_of (fun hc => by cases hc),
    ite_false_of (fun hc => by cases hc)]
  dsimp only [evalArgOperandsV2]
  have hNotBad : (!typedArgsMatchV2 [(fTy, v)] [fTy] ||
      !checkValV2List (argValues [(fTy, v)]) [fTy]) = false := by
    dsimp only [argValues, typedArgsMatchV2, checkValV2List]
    rw [hEqF, hChk]; rfl
  rw [hNotBad]
  rfl

private theorem evalRvalueV2_agg_cfOption_cont (w : IntWidth)
    (bodyLocals : List MirTy) (l : List LocalSlot) (cm : CallerMemory)
    (sv : ScalarVal)
    (hTy : Trusted.MirSemantics.getElem? bodyLocals 3 = some (.int w false))
    (hSlot : Trusted.MirSemantics.getElem? l 3 = some (.immediate (some (.scalar sv))))
    (hChk : checkVal (.scalar sv) (.int w false) = true) :
    evalRvalueV2 bodyLocals l (entryMemoryWithCaller cm)
        (controlFlowOptionUintTy w)
        (.aggregateAdtEnum (controlFlowOptionUintTy w) 0 [.copy ⟨3, []⟩]) =
      .ok (.adtVal 0 (.tuple [.scalar sv]), l, entryMemoryWithCaller cm) :=
  evalRvalueV2_aggregateAdtEnum_singleton rfl (controlFlowOptionUintTy_layout w)
    rfl (mirTy_beq_refl _) hTy hSlot (by cases w <;> rfl) (mirTy_int_beq_refl w false) hChk

private theorem evalRvalueV2_agg_cfOption_brk (w : IntWidth)
    (bodyLocals : List MirTy) (l : List LocalSlot) (cm : CallerMemory)
    (hTy : Trusted.MirSemantics.getElem? bodyLocals 4 = some optionResidualTy)
    (hSlot : Trusted.MirSemantics.getElem? l 4 =
      some (.immediate (some (.adtVal 0 (.tuple []))))) :
    evalRvalueV2 bodyLocals l (entryMemoryWithCaller cm)
        (controlFlowOptionUintTy w)
        (.aggregateAdtEnum (controlFlowOptionUintTy w) 1 [.copy ⟨4, []⟩]) =
      .ok (.adtVal 1 (.tuple [.adtVal 0 (.tuple [])]), l,
        entryMemoryWithCaller cm) :=
  evalRvalueV2_aggregateAdtEnum_singleton rfl (controlFlowOptionUintTy_layout w)
    rfl (mirTy_beq_refl _) hTy hSlot rfl (mirTy_beq_refl _)
    checkValV2_optionResidual_none

private theorem evalRvalueV2_agg_cfResult_cont (w : IntWidth)
    (bodyLocals : List MirTy) (l : List LocalSlot) (cm : CallerMemory)
    (sv : ScalarVal)
    (hTy : Trusted.MirSemantics.getElem? bodyLocals 3 = some (.int w false))
    (hSlot : Trusted.MirSemantics.getElem? l 3 = some (.immediate (some (.scalar sv))))
    (hChk : checkVal (.scalar sv) (.int w false) = true) :
    evalRvalueV2 bodyLocals l (entryMemoryWithCaller cm)
        (controlFlowResultUintTy w)
        (.aggregateAdtEnum (controlFlowResultUintTy w) 0 [.copy ⟨3, []⟩]) =
      .ok (.adtVal 0 (.tuple [.scalar sv]), l, entryMemoryWithCaller cm) :=
  evalRvalueV2_aggregateAdtEnum_singleton rfl (controlFlowResultUintTy_layout w)
    rfl (mirTy_beq_refl _) hTy hSlot (by cases w <;> rfl) (mirTy_int_beq_refl w false) hChk

private theorem evalRvalueV2_agg_resultResidual_err (w : IntWidth)
    (bodyLocals : List MirTy) (l : List LocalSlot) (cm : CallerMemory)
    (sv : ScalarVal)
    (hTy : Trusted.MirSemantics.getElem? bodyLocals 3 = some (.int w false))
    (hSlot : Trusted.MirSemantics.getElem? l 3 = some (.immediate (some (.scalar sv))))
    (hChk : checkVal (.scalar sv) (.int w false) = true) :
    evalRvalueV2 bodyLocals l (entryMemoryWithCaller cm)
        (resultResidualUintTy w)
        (.aggregateAdtEnum (resultResidualUintTy w) 1 [.copy ⟨3, []⟩]) =
      .ok (.adtVal 1 (.tuple [.scalar sv]), l, entryMemoryWithCaller cm) :=
  evalRvalueV2_aggregateAdtEnum_singleton rfl (resultResidualUintTy_layout w)
    rfl (mirTy_beq_refl _) hTy hSlot (by cases w <;> rfl) (mirTy_int_beq_refl w false) hChk

private theorem evalRvalueV2_agg_cfResult_brk (w : IntWidth)
    (bodyLocals : List MirTy) (l : List LocalSlot) (cm : CallerMemory)
    (sv : ScalarVal)
    (hTy : Trusted.MirSemantics.getElem? bodyLocals 4 =
      some (resultResidualUintTy w))
    (hSlot : Trusted.MirSemantics.getElem? l 4 =
      some (.immediate (some (.adtVal 1 (.tuple [.scalar sv])))))
    (hChk : checkVal (.scalar sv) (.int w false) = true) :
    evalRvalueV2 bodyLocals l (entryMemoryWithCaller cm)
        (controlFlowResultUintTy w)
        (.aggregateAdtEnum (controlFlowResultUintTy w) 1 [.copy ⟨4, []⟩]) =
      .ok (.adtVal 1 (.tuple [.adtVal 1 (.tuple [.scalar sv])]), l,
        entryMemoryWithCaller cm) :=
  evalRvalueV2_aggregateAdtEnum_singleton rfl (controlFlowResultUintTy_layout w)
    rfl (mirTy_beq_refl _) hTy hSlot (by cases w <;> rfl) (mirTy_beq_refl _)
    (checkValV2_resultResidual_err w sv hChk)

private theorem evalRvalueV2_agg_result_err (w : IntWidth)
    (bodyLocals : List MirTy) (l : List LocalSlot) (cm : CallerMemory)
    (sv : ScalarVal)
    (hTy : Trusted.MirSemantics.getElem? bodyLocals 2 = some (.int w false))
    (hSlot : Trusted.MirSemantics.getElem? l 2 = some (.immediate (some (.scalar sv))))
    (hChk : checkVal (.scalar sv) (.int w false) = true) :
    evalRvalueV2 bodyLocals l (entryMemoryWithCaller cm)
        (resultUintTy w)
        (.aggregateAdtEnum (resultUintTy w) 1 [.copy ⟨2, []⟩]) =
      .ok (.adtVal 1 (.tuple [.scalar sv]), l, entryMemoryWithCaller cm) :=
  evalRvalueV2_aggregateAdtEnum_singleton rfl
    (lay := ⟨w.byteSize + w.byteSize, uintAlignLog2 w⟩)
    (by cases w <;> rfl) rfl (mirTy_beq_refl _) hTy hSlot
    (by cases w <;> rfl) (mirTy_int_beq_refl w false) hChk

private theorem init_tryBranchOption (w : IntWidth) (cm : CallerMemory)
    (optV : Option Val)
    (hCM : validCallerMemory cm = true)
    (hChk : checkValV2 (.optionVal optV) (.option (.int w false)) = true) :
    initStateV2 (stdlibProg (tryBranchOptionBody w))
      { args := [.optionVal optV], callerMem := cm } =
    .ok (stdlibState cm 0 0
      [.immediate none, .immediate (some (.optionVal optV)),
       .immediate none, .immediate none, .immediate none]) := by
  have hRefs : refsValidInMemList (entryMemoryWithCaller cm)
      [.option (.int w false)] [.optionVal optV] = true := by
    cases optV with
    | none => cases w <;> rfl
    | some v =>
      let ⟨sv, hvEq, _⟩ := checkValV2_int_is_scalar hChk
      subst hvEq
      cases w <;> rfl
  have hSpans : spansPairwiseDisjoint (valueAccessSpansList
      (entryMemoryWithCaller cm) [.option (.int w false)]
      [.optionVal optV]) = true := by
    cases optV with
    | none => cases w <;> rfl
    | some v =>
      let ⟨sv, hvEq, _⟩ := checkValV2_int_is_scalar hChk
      subst hvEq
      cases w <;> rfl
  have hChkArgs : checkArgsMatchV2 [.optionVal optV]
      [.option (.int w false)] = true := by
    unfold checkArgsMatchV2; rw [hChk]; rfl
  exact stdlib_init_ok hCM
    (by cases w <;> rfl) (by cases w <;> rfl) (by cases w <;> rfl)
    (by cases w <;> rfl) (by cases w <;> rfl) (by cases w <;> rfl)
    (by cases w <;> rfl) hChkArgs hRefs hSpans
    (by cases w <;> rfl) (by cases w <;> rfl) (by cases w <;> rfl)

/-- `<Option<uN> as Try>::branch` executes cleanly in Profile v2, preserves
caller memory, and returns `controlFlowOptionVal (specTryBranchOption optV)`. -/
theorem tryBranchOption_exec (w : IntWidth) (cm : CallerMemory)
    (optV : Option Val)
    (hCM : validCallerMemory cm = true)
    (hChk : checkValV2 (.optionVal optV) (.option (.int w false)) = true) :
    PureStdlibResultV2 (tryBranchOptionBody w)
      { args := [.optionVal optV], callerMem := cm }
      (controlFlowOptionVal (specTryBranchOption optV)) := by
  have hInit := init_tryBranchOption w cm optV hCM hChk
  apply pureStdlibResultV2_of_runs hInit
  cases optV with
  | none =>
    apply runsV2_step (s' := stdlibState cm 0 1
      [.immediate none, .immediate (some (.optionVal none)),
       .immediate (some (.scalar ⟨.isize, true, 0⟩)),
       .immediate none, .immediate none])
    · exact stdlib_assign_local_ok rfl rfl rfl rfl rfl rfl
    apply runsV2_step (s' := stdlibState cm 2 0
      [.immediate none, .immediate (some (.optionVal none)),
       .immediate (some (.scalar ⟨.isize, true, 0⟩)),
       .immediate none, .immediate none])
    · exact stdlib_switchInt_scalar_ok rfl rfl rfl rfl rfl rfl
    apply runsV2_step (s' := stdlibState cm 2 1
      [.immediate none, .immediate (some (.optionVal none)),
       .immediate (some (.scalar ⟨.isize, true, 0⟩)),
       .immediate none, .immediate (some (.adtVal 0 (.tuple [])))])
    · exact stdlib_assign_local_ok rfl rfl rfl rfl rfl rfl
    apply runsV2_step (s' := stdlibState cm 2 2
      [.immediate (some (.adtVal 1 (.tuple [.adtVal 0 (.tuple [])]))),
       .immediate (some (.optionVal none)),
       .immediate (some (.scalar ⟨.isize, true, 0⟩)),
       .immediate none, .immediate (some (.adtVal 0 (.tuple [])))])
    · exact stdlib_assign_local_ok rfl rfl rfl
        (evalRvalueV2_agg_cfOption_brk w _ _ cm rfl rfl)
        (stdlib_writePlaceDestV2_local_imm (checkValV2_cfOption_brk w) rfl rfl)
        (by cases w <;> rfl)
    apply runsV2_done
        (out := .returned ⟨.adtVal 1 (.tuple [.adtVal 0 (.tuple [])]), cm⟩)
    · exact stdlib_return_ok hCM rfl rfl rfl rfl rfl rfl rfl
        (by cases w <;> rfl) (by cases w <;> rfl) (by cases w <;> rfl)
        (by cases w <;> rfl)
    · rfl
  | some v =>
    let ⟨sv, hvEq, hSv⟩ := checkValV2_int_is_scalar hChk
    subst hvEq
    apply runsV2_step (s' := stdlibState cm 0 1
      [.immediate none, .immediate (some (.optionVal (some (.scalar sv)))),
       .immediate (some (.scalar ⟨.isize, true, BitVec.ofNat 128 1⟩)),
       .immediate none, .immediate none])
    · refine stdlib_assign_local_ok rfl rfl rfl rfl ?_ rfl
      unfold writePlaceDestV2; dsimp only; rw [checkValV2_isize_one]; rfl
    apply runsV2_step (s' := stdlibState cm 1 0
      [.immediate none, .immediate (some (.optionVal (some (.scalar sv)))),
       .immediate (some (.scalar ⟨.isize, true, BitVec.ofNat 128 1⟩)),
       .immediate none, .immediate none])
    · exact stdlib_switchInt_scalar_ok rfl rfl rfl rfl rfl
        (evalSwitchBranches_isize_one 1 2)
    apply runsV2_step (s' := stdlibState cm 1 1
      [.immediate none, .immediate (some (.optionVal (some (.scalar sv)))),
       .immediate (some (.scalar ⟨.isize, true, BitVec.ofNat 128 1⟩)),
       .immediate (some (.scalar sv)), .immediate none])
    · exact stdlib_assign_local_ok rfl rfl rfl
        (evalRvalueV2_use_option_some_field w _ _ cm sv rfl rfl)
        (stdlib_writePlaceDestV2_local_imm hSv rfl rfl)
        rfl
    apply runsV2_step (s' := stdlibState cm 1 2
      [.immediate (some (.adtVal 0 (.tuple [.scalar sv]))),
       .immediate (some (.optionVal (some (.scalar sv)))),
       .immediate (some (.scalar ⟨.isize, true, BitVec.ofNat 128 1⟩)),
       .immediate (some (.scalar sv)), .immediate none])
    · exact stdlib_assign_local_ok rfl rfl rfl
        (evalRvalueV2_agg_cfOption_cont w _ _ cm sv rfl rfl hSv)
        (stdlib_writePlaceDestV2_local_imm
          (checkValV2_cfOption_cont w sv hSv) rfl rfl)
        (by cases w <;> rfl)
    apply runsV2_done (out := .returned ⟨.adtVal 0 (.tuple [.scalar sv]), cm⟩)
    · exact stdlib_return_ok hCM rfl rfl rfl rfl rfl rfl rfl
        (by cases w <;> rfl) (by cases w <;> rfl) (by cases w <;> rfl)
        (by cases w <;> rfl)
    · rfl

/-- `<Option<uN> as FromResidual<Option<Infallible>>>::from_residual` executes
cleanly in Profile v2, preserves caller memory, and returns `Option::None`. -/
theorem fromResidualOption_exec (w : IntWidth) (cm : CallerMemory)
    (hCM : validCallerMemory cm = true) :
    PureStdlibResultV2 (fromResidualOptionBody w)
      { args := [.adtVal 0 (.tuple [])], callerMem := cm }
      (.optionVal (specFromResidualOption ())) := by
  have hInit : initStateV2 (stdlibProg (fromResidualOptionBody w))
      { args := [.adtVal 0 (.tuple [])], callerMem := cm } =
      .ok (stdlibState cm 0 0
        [.immediate none, .immediate (some (.adtVal 0 (.tuple []))),
         .immediate none]) :=
    stdlib_init_ok hCM
      (by cases w <;> rfl) (by cases w <;> rfl) (by cases w <;> rfl)
      (by cases w <;> rfl) (by cases w <;> rfl) (by cases w <;> rfl)
      (by cases w <;> rfl) (by cases w <;> rfl)
      (by cases w <;> rfl) (by cases w <;> rfl)
      (by cases w <;> rfl) (by cases w <;> rfl) (by cases w <;> rfl)
  apply pureStdlibResultV2_of_runs hInit
  apply runsV2_step (s' := stdlibState cm 0 1
    [.immediate none, .immediate (some (.adtVal 0 (.tuple []))),
     .immediate (some (.scalar ⟨.isize, true, 0⟩))])
  · exact stdlib_assign_local_ok rfl rfl rfl rfl rfl rfl
  apply runsV2_step (s' := stdlibState cm 1 0
    [.immediate none, .immediate (some (.adtVal 0 (.tuple []))),
     .immediate (some (.scalar ⟨.isize, true, 0⟩))])
  · exact stdlib_switchInt_scalar_ok rfl rfl rfl rfl rfl rfl
  apply runsV2_step (s' := stdlibState cm 1 1
    [.immediate (some (.optionVal none)),
     .immediate (some (.adtVal 0 (.tuple []))),
     .immediate (some (.scalar ⟨.isize, true, 0⟩))])
  · exact stdlib_assign_local_ok rfl rfl rfl
      (stdlib_evalRvalueV2_aggregateOption_none_ok (by cases w <;> rfl))
      rfl rfl
  apply runsV2_done (out := .returned ⟨.optionVal none, cm⟩)
  · exact stdlib_return_ok hCM rfl rfl rfl rfl rfl rfl rfl
      (by cases w <;> rfl) (by cases w <;> rfl) (by cases w <;> rfl)
      (by cases w <;> rfl)
  · rfl

private theorem init_tryBranchResult (w : IntWidth) (cm : CallerMemory)
    (vi : Nat) (sv : ScalarVal)
    (hCM : validCallerMemory cm = true)
    (hVi : vi = 0 ∨ vi = 1)
    (hChk : checkVal (.scalar sv) (.int w false) = true) :
    initStateV2 (stdlibProg (tryBranchResultBody w))
      { args := [.adtVal vi (.tuple [.scalar sv])], callerMem := cm } =
    .ok (stdlibState cm 0 0
      [.immediate none,
       .immediate (some (.adtVal vi (.tuple [.scalar sv]))),
       .immediate none, .immediate none, .immediate none]) := by
  cases hVi with
  | inl h0 =>
    subst h0
    have hChkArgs : checkArgsMatchV2 [.adtVal 0 (.tuple [.scalar sv])]
        [resultUintTy w] = true := by
      cases w <;> (
        change (checkVal (.scalar sv) (.int _ false) && true) && true = true
        rw [hChk]; rfl)
    exact stdlib_init_ok hCM
      (by cases w <;> rfl) (by cases w <;> rfl) (by cases w <;> rfl)
      (by cases w <;> rfl) (by cases w <;> rfl) (by cases w <;> rfl)
      (by cases w <;> rfl) hChkArgs
      (by cases w <;> rfl) (by cases w <;> rfl)
      (by cases w <;> rfl) (by cases w <;> rfl) (by cases w <;> rfl)
  | inr h1 =>
    subst h1
    have hChkArgs : checkArgsMatchV2 [.adtVal 1 (.tuple [.scalar sv])]
        [resultUintTy w] = true := by
      cases w <;> (
        change (checkVal (.scalar sv) (.int _ false) && true) && true = true
        rw [hChk]; rfl)
    exact stdlib_init_ok hCM
      (by cases w <;> rfl) (by cases w <;> rfl) (by cases w <;> rfl)
      (by cases w <;> rfl) (by cases w <;> rfl) (by cases w <;> rfl)
      (by cases w <;> rfl) hChkArgs
      (by cases w <;> rfl) (by cases w <;> rfl)
      (by cases w <;> rfl) (by cases w <;> rfl) (by cases w <;> rfl)

/-- `<Result<uN, uN> as Try>::branch` executes cleanly in Profile v2, preserves
caller memory, and returns
`controlFlowResultVal (specTryBranchResult vi (.scalar sv))`. -/
theorem tryBranchResult_exec (w : IntWidth) (cm : CallerMemory)
    (vi : Nat) (sv : ScalarVal)
    (hCM : validCallerMemory cm = true)
    (hVi : vi = 0 ∨ vi = 1)
    (hChk : checkVal (.scalar sv) (.int w false) = true) :
    PureStdlibResultV2 (tryBranchResultBody w)
      { args := [.adtVal vi (.tuple [.scalar sv])], callerMem := cm }
      (controlFlowResultVal (specTryBranchResult vi (.scalar sv))) := by
  have hInit := init_tryBranchResult w cm vi sv hCM hVi hChk
  apply pureStdlibResultV2_of_runs hInit
  cases hVi with
  | inl h0 =>
    subst h0
    apply runsV2_step (s' := stdlibState cm 0 1
      [.immediate none,
       .immediate (some (.adtVal 0 (.tuple [.scalar sv]))),
       .immediate (some (.scalar ⟨.isize, true, 0⟩)),
       .immediate none, .immediate none])
    · exact stdlib_assign_local_ok rfl rfl rfl rfl rfl rfl
    apply runsV2_step (s' := stdlibState cm 1 0
      [.immediate none,
       .immediate (some (.adtVal 0 (.tuple [.scalar sv]))),
       .immediate (some (.scalar ⟨.isize, true, 0⟩)),
       .immediate none, .immediate none])
    · exact stdlib_switchInt_scalar_ok rfl rfl rfl rfl rfl rfl
    apply runsV2_step (s' := stdlibState cm 1 1
      [.immediate none,
       .immediate (some (.adtVal 0 (.tuple [.scalar sv]))),
       .immediate (some (.scalar ⟨.isize, true, 0⟩)),
       .immediate (some (.scalar sv)), .immediate none])
    · exact stdlib_assign_local_ok rfl rfl rfl
        (evalRvalueV2_use_result_ok_field w _ _ cm sv rfl rfl)
        (stdlib_writePlaceDestV2_local_imm hChk rfl rfl)
        rfl
    apply runsV2_step (s' := stdlibState cm 1 2
      [.immediate (some (.adtVal 0 (.tuple [.scalar sv]))),
       .immediate (some (.adtVal 0 (.tuple [.scalar sv]))),
       .immediate (some (.scalar ⟨.isize, true, 0⟩)),
       .immediate (some (.scalar sv)), .immediate none])
    · exact stdlib_assign_local_ok rfl rfl rfl
        (evalRvalueV2_agg_cfResult_cont w _ _ cm sv rfl rfl hChk)
        (stdlib_writePlaceDestV2_local_imm
          (checkValV2_cfResult_cont w sv hChk) rfl rfl)
        (by cases w <;> rfl)
    apply runsV2_done (out := .returned ⟨.adtVal 0 (.tuple [.scalar sv]), cm⟩)
    · exact stdlib_return_ok hCM rfl rfl rfl rfl rfl rfl rfl
        (by cases w <;> rfl) (by cases w <;> rfl) (by cases w <;> rfl)
        (by cases w <;> rfl)
    · rfl
  | inr h1 =>
    subst h1
    apply runsV2_step (s' := stdlibState cm 0 1
      [.immediate none,
       .immediate (some (.adtVal 1 (.tuple [.scalar sv]))),
       .immediate (some (.scalar ⟨.isize, true, BitVec.ofNat 128 1⟩)),
       .immediate none, .immediate none])
    · exact stdlib_assign_local_ok rfl rfl rfl
        (evalRvalueV2_discriminant_result_err_try w _ _ cm sv rfl rfl)
        (stdlib_writePlaceDestV2_local_imm checkValV2_isize_one rfl rfl)
        rfl
    apply runsV2_step (s' := stdlibState cm 2 0
      [.immediate none,
       .immediate (some (.adtVal 1 (.tuple [.scalar sv]))),
       .immediate (some (.scalar ⟨.isize, true, BitVec.ofNat 128 1⟩)),
       .immediate none, .immediate none])
    · exact stdlib_switchInt_scalar_ok rfl rfl rfl rfl rfl
        (evalSwitchBranches_isize_one_ne_zero 1 2)
    apply runsV2_step (s' := stdlibState cm 2 1
      [.immediate none,
       .immediate (some (.adtVal 1 (.tuple [.scalar sv]))),
       .immediate (some (.scalar ⟨.isize, true, BitVec.ofNat 128 1⟩)),
       .immediate (some (.scalar sv)), .immediate none])
    · exact stdlib_assign_local_ok rfl rfl rfl
        (evalRvalueV2_use_result_err_field w _ _ cm sv rfl rfl)
        (stdlib_writePlaceDestV2_local_imm hChk rfl rfl)
        rfl
    apply runsV2_step (s' := stdlibState cm 2 2
      [.immediate none,
       .immediate (some (.adtVal 1 (.tuple [.scalar sv]))),
       .immediate (some (.scalar ⟨.isize, true, BitVec.ofNat 128 1⟩)),
       .immediate (some (.scalar sv)),
       .immediate (some (.adtVal 1 (.tuple [.scalar sv])))])
    · exact stdlib_assign_local_ok rfl rfl rfl
        (evalRvalueV2_agg_resultResidual_err w _ _ cm sv rfl rfl hChk)
        (stdlib_writePlaceDestV2_local_imm
          (checkValV2_resultResidual_err w sv hChk) rfl rfl)
        (by cases w <;> rfl)
    apply runsV2_step (s' := stdlibState cm 2 3
      [.immediate (some (.adtVal 1 (.tuple [.adtVal 1 (.tuple [.scalar sv])]))),
       .immediate (some (.adtVal 1 (.tuple [.scalar sv]))),
       .immediate (some (.scalar ⟨.isize, true, BitVec.ofNat 128 1⟩)),
       .immediate (some (.scalar sv)),
       .immediate (some (.adtVal 1 (.tuple [.scalar sv])))])
    · exact stdlib_assign_local_ok rfl rfl rfl
        (evalRvalueV2_agg_cfResult_brk w _ _ cm sv rfl rfl hChk)
        (stdlib_writePlaceDestV2_local_imm
          (checkValV2_cfResult_brk w sv hChk) rfl rfl)
        (by cases w <;> rfl)
    apply runsV2_done
        (out := .returned ⟨.adtVal 1 (.tuple [.adtVal 1 (.tuple [.scalar sv])]), cm⟩)
    · exact stdlib_return_ok hCM rfl rfl rfl rfl rfl rfl rfl
        (by cases w <;> rfl) (by cases w <;> rfl) (by cases w <;> rfl)
        (by cases w <;> rfl)
    · rfl

/-- `<Result<uN, uN> as FromResidual<Result<Infallible, uN>>>::from_residual`
executes cleanly in Profile v2, preserves caller memory, and returns
`Result::Err(sv)`. -/
theorem fromResidualResult_exec (w : IntWidth) (cm : CallerMemory)
    (sv : ScalarVal)
    (hCM : validCallerMemory cm = true)
    (hChk : checkVal (.scalar sv) (.int w false) = true) :
    PureStdlibResultV2 (fromResidualResultBody w)
      { args := [.adtVal 1 (.tuple [.scalar sv])], callerMem := cm }
      (.adtVal 1 (.tuple [.scalar sv])) := by
  have hChkArgs : checkArgsMatchV2 [.adtVal 1 (.tuple [.scalar sv])]
      [resultResidualUintTy w] = true := by
    cases w <;> (
      change (checkVal (.scalar sv) (.int _ false) && true) && true = true
      rw [hChk]; rfl)
  have hInit : initStateV2 (stdlibProg (fromResidualResultBody w))
      { args := [.adtVal 1 (.tuple [.scalar sv])], callerMem := cm } =
      .ok (stdlibState cm 0 0
        [.immediate none,
         .immediate (some (.adtVal 1 (.tuple [.scalar sv]))),
         .immediate none]) :=
    stdlib_init_ok hCM
      (by cases w <;> rfl) (by cases w <;> rfl) (by cases w <;> rfl)
      (by cases w <;> rfl) (by cases w <;> rfl) (by cases w <;> rfl)
      (by cases w <;> rfl) hChkArgs
      (by cases w <;> rfl) (by cases w <;> rfl)
      (by cases w <;> rfl) (by cases w <;> rfl) (by cases w <;> rfl)
  apply pureStdlibResultV2_of_runs hInit
  apply runsV2_step (s' := stdlibState cm 0 1
    [.immediate none,
     .immediate (some (.adtVal 1 (.tuple [.scalar sv]))),
     .immediate (some (.scalar sv))])
  · exact stdlib_assign_local_ok rfl rfl rfl
      (evalRvalueV2_use_resultResidual_err_field w _ _ cm sv rfl rfl)
      (stdlib_writePlaceDestV2_local_imm hChk rfl rfl)
      rfl
  apply runsV2_step (s' := stdlibState cm 0 2
    [.immediate (some (.adtVal 1 (.tuple [.scalar sv]))),
     .immediate (some (.adtVal 1 (.tuple [.scalar sv]))),
     .immediate (some (.scalar sv))])
  · exact stdlib_assign_local_ok rfl rfl rfl
      (evalRvalueV2_agg_result_err w _ _ cm sv rfl rfl hChk)
      (stdlib_writePlaceDestV2_local_imm
        (checkValV2_result_err w sv hChk) rfl rfl)
      (by cases w <;> rfl)
  apply runsV2_done (out := .returned ⟨.adtVal 1 (.tuple [.scalar sv]), cm⟩)
  · exact stdlib_return_ok hCM rfl rfl rfl rfl rfl rfl rfl
      (by cases w <;> rfl) (by cases w <;> rfl) (by cases w <;> rfl)
      (by cases w <;> rfl)
  · rfl

private theorem init_optionUnwrap (w : IntWidth) (ps : PanicStrategy)
    (hlph : Bool) (cm : CallerMemory) (optV : Option Val)
    (hCM : validCallerMemory cm = true)
    (hChk : checkValV2 (.optionVal optV) (.option (.int w false)) = true) :
    initStateV2 (stdlibProgWith (optionUnwrapBody w) ps hlph)
      { args := [.optionVal optV], callerMem := cm } =
    .ok (stdlibState cm 0 0
      [.immediate none, .immediate (some (.optionVal optV)),
       .immediate none, .immediate none]) := by
  have hRefs : refsValidInMemList (entryMemoryWithCaller cm)
      [.option (.int w false)] [.optionVal optV] = true := by
    cases optV with
    | none => cases w <;> rfl
    | some v =>
      let ⟨sv, hvEq, _⟩ := checkValV2_int_is_scalar hChk
      subst hvEq
      cases w <;> rfl
  have hSpans : spansPairwiseDisjoint (valueAccessSpansList
      (entryMemoryWithCaller cm) [.option (.int w false)]
      [.optionVal optV]) = true := by
    cases optV with
    | none => cases w <;> rfl
    | some v =>
      let ⟨sv, hvEq, _⟩ := checkValV2_int_is_scalar hChk
      subst hvEq
      cases w <;> rfl
  have hChkArgs : checkArgsMatchV2 [.optionVal optV]
      [.option (.int w false)] = true := by
    unfold checkArgsMatchV2; rw [hChk]; rfl
  exact stdlib_init_ok hCM
    (by cases w <;> rfl) (by cases w <;> rfl) (by cases w <;> rfl)
    (by cases w <;> rfl) (by cases w <;> rfl) (by cases w <;> rfl)
    (by cases w <;> rfl) hChkArgs hRefs hSpans
    (by cases w <;> rfl) (by cases w <;> rfl) (by cases w <;> rfl)

private theorem optionUnwrap_exec_some_with (w : IntWidth)
    (ps : PanicStrategy) (hlph : Bool) (cm : CallerMemory) (sv : ScalarVal)
    (hCM : validCallerMemory cm = true)
    (hChk : checkVal (.scalar sv) (.int w false) = true) :
    StdlibResultWithV2 (optionUnwrapBody w) ps hlph
      { args := [.optionVal (some (.scalar sv))], callerMem := cm }
      (.scalar sv) := by
  have hInit := init_optionUnwrap w ps hlph cm (some (.scalar sv)) hCM hChk
  apply stdlibResultWithV2_of_runs hInit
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
    [.immediate (some (.scalar sv)),
     .immediate (some (.optionVal (some (.scalar sv)))),
     .immediate (some (.scalar ⟨.isize, true, BitVec.ofNat 128 1⟩)),
     .immediate none])
  · exact stdlib_assign_local_ok rfl rfl rfl
      (evalRvalueV2_use_option_some_field w _ _ cm sv rfl rfl)
      (stdlib_writePlaceDestV2_local_imm hChk rfl rfl)
      rfl
  apply runsV2_done (out := .returned ⟨.scalar sv, cm⟩)
  · exact stdlib_return_ok hCM rfl rfl rfl rfl rfl rfl rfl
      (by cases w <;> rfl) (by cases w <;> rfl) (by cases w <;> rfl)
      (by cases w <;> rfl)
  · rfl

/-- `Option::<uN>::unwrap` on `Some(sv)` executes cleanly in Profile v2,
preserves caller memory, and returns `sv`. -/
theorem optionUnwrap_exec_some (w : IntWidth) (cm : CallerMemory)
    (sv : ScalarVal)
    (hCM : validCallerMemory cm = true)
    (hChk : checkVal (.scalar sv) (.int w false) = true) :
    PureStdlibResultV2 (optionUnwrapBody w)
      { args := [.optionVal (some (.scalar sv))], callerMem := cm }
      (.scalar sv) :=
  optionUnwrap_exec_some_with w .unwind true cm sv hCM hChk

/-- `Option::<uN>::unwrap` on `Some(sv)` executes cleanly under
`--panic abort` (`stdlibAbortProg`) and returns `sv`. -/
theorem optionUnwrap_exec_some_abort (w : IntWidth) (cm : CallerMemory)
    (sv : ScalarVal)
    (hCM : validCallerMemory cm = true)
    (hChk : checkVal (.scalar sv) (.int w false) = true) :
    PureStdlibAbortResultV2 (optionUnwrapBody w)
      { args := [.optionVal (some (.scalar sv))], callerMem := cm }
      (.scalar sv) :=
  optionUnwrap_exec_some_with w .abort false cm sv hCM hChk

/-- `Option::<uN>::unwrap` on `None` aborts cleanly under `--panic abort`
(`stdlibAbortProg`) with unchanged caller memory. -/
theorem optionUnwrap_aborts_on_none (w : IntWidth) (cm : CallerMemory)
    (hCM : validCallerMemory cm = true) :
    PureStdlibAbortV2 (optionUnwrapBody w)
      { args := [.optionVal none], callerMem := cm } := by
  have hInit := init_optionUnwrap w .abort false cm none hCM rfl
  apply pureStdlibAbortV2_of_runs hInit
  apply runsV2_step (s' := stdlibState cm 0 1
    [.immediate none, .immediate (some (.optionVal none)),
     .immediate (some (.scalar ⟨.isize, true, 0⟩)),
     .immediate none])
  · exact stdlib_assign_local_ok rfl rfl rfl rfl rfl rfl
  apply runsV2_step (s' := stdlibState cm 2 0
    [.immediate none, .immediate (some (.optionVal none)),
     .immediate (some (.scalar ⟨.isize, true, 0⟩)),
     .immediate none])
  · exact stdlib_switchInt_scalar_ok rfl rfl rfl rfl rfl rfl
  apply runsV2_done (out := .aborted cm)
  · exact stdlibAbort_panicAbort_rodata_ok hCM rfl rfl rfl rfl rfl rfl rfl
      rfl rfl
  · rfl

/-- Pure value-level `Option::<uN>::take` executes cleanly in Profile v2,
preserves caller memory, and returns `(optV, None)` matching
`specOptionTake`. -/
theorem optionTake_exec (w : IntWidth) (cm : CallerMemory)
    (optV : Option Val)
    (hCM : validCallerMemory cm = true)
    (hChk : checkValV2 (.optionVal optV) (.option (.int w false)) = true) :
    PureStdlibResultV2 (optionTakeBody w)
      { args := [.optionVal optV], callerMem := cm }
      (.tuple [.optionVal (specOptionTake optV).1,
        .optionVal (specOptionTake optV).2]) := by
  have hRefs : refsValidInMemList (entryMemoryWithCaller cm)
      [.option (.int w false)] [.optionVal optV] = true := by
    cases optV with
    | none => cases w <;> rfl
    | some v =>
      let ⟨sv, hvEq, _⟩ := checkValV2_int_is_scalar hChk
      subst hvEq
      cases w <;> rfl
  have hSpans : spansPairwiseDisjoint (valueAccessSpansList
      (entryMemoryWithCaller cm) [.option (.int w false)]
      [.optionVal optV]) = true := by
    cases optV with
    | none => cases w <;> rfl
    | some v =>
      let ⟨sv, hvEq, _⟩ := checkValV2_int_is_scalar hChk
      subst hvEq
      cases w <;> rfl
  have hChkArgs : checkArgsMatchV2 [.optionVal optV]
      [.option (.int w false)] = true := by
    unfold checkArgsMatchV2; rw [hChk]; rfl
  have hInit : initStateV2 (stdlibProg (optionTakeBody w))
      { args := [.optionVal optV], callerMem := cm } =
      .ok (stdlibState cm 0 0
        [.immediate none, .immediate (some (.optionVal optV)),
         .immediate none]) :=
    stdlib_init_ok hCM
      (by cases w <;> rfl) (by cases w <;> rfl) (by cases w <;> rfl)
      (by cases w <;> rfl) (by cases w <;> rfl) (by cases w <;> rfl)
      (by cases w <;> rfl) hChkArgs hRefs hSpans
      (by cases w <;> rfl) (by cases w <;> rfl) (by cases w <;> rfl)
  apply pureStdlibResultV2_of_runs hInit
  apply runsV2_step (s' := stdlibState cm 0 1
    [.immediate none, .immediate (some (.optionVal optV)),
     .immediate (some (.optionVal none))])
  · exact stdlib_assign_local_ok rfl rfl rfl
      (stdlib_evalRvalueV2_aggregateOption_none_ok (by cases w <;> rfl))
      rfl rfl
  have hEvalTup : evalRvalueV2 (optionTakeBody w).locals
      [.immediate none, .immediate (some (.optionVal optV)),
       .immediate (some (.optionVal none))]
      (entryMemoryWithCaller cm)
      (.tuple [.option (.int w false), .option (.int w false)])
      (.aggregateTuple [.copy ⟨1, []⟩, .copy ⟨2, []⟩]) =
      .ok (.tuple [.optionVal optV, .optionVal none],
        [.immediate none, .immediate (some (.optionVal optV)),
         .immediate (some (.optionVal none))],
        entryMemoryWithCaller cm) := by
    cases w <;> (
      change (if (!(checkValV2 (.optionVal optV) (.option (.int _ false)) &&
          (true && true))) = true then
        Except.error FaultKind.unsupported
      else Except.ok (Val.tuple [.optionVal optV, .optionVal none], _, _)) = _
      rw [hChk]; rfl)
  have hChkTup : checkValV2 (.tuple [.optionVal optV, .optionVal none])
      (.tuple [.option (.int w false), .option (.int w false)]) = true :=
    checkValV2_tuple2 hChk rfl
  apply runsV2_step (s' := stdlibState cm 0 2
    [.immediate (some (.tuple [.optionVal optV, .optionVal none])),
     .immediate (some (.optionVal optV)),
     .immediate (some (.optionVal none))])
  · exact stdlib_assign_local_ok rfl rfl rfl hEvalTup
      (stdlib_writePlaceDestV2_local_imm hChkTup rfl rfl) (by cases w <;> rfl)
  have hStay : refsStayInCallerMem cm
      (.tuple [.option (.int w false), .option (.int w false)])
      (.tuple [.optionVal optV, .optionVal none]) = true := by
    cases optV with
    | none => cases w <;> rfl
    | some v =>
      let ⟨sv, hvEq, _⟩ := checkValV2_int_is_scalar hChk
      subst hvEq
      cases w <;> rfl
  have hValid : refsValidInMem (entryMemoryWithCaller cm)
      (.tuple [.option (.int w false), .option (.int w false)])
      (.tuple [.optionVal optV, .optionVal none]) = true := by
    cases optV with
    | none => cases w <;> rfl
    | some v =>
      let ⟨sv, hvEq, _⟩ := checkValV2_int_is_scalar hChk
      subst hvEq
      cases w <;> rfl
  have hDisjRet : spansPairwiseDisjoint (valueAccessSpans
      (entryMemoryWithCaller cm)
      (.tuple [.option (.int w false), .option (.int w false)])
      (.tuple [.optionVal optV, .optionVal none])) = true := by
    cases optV with
    | none => cases w <;> rfl
    | some v =>
      let ⟨sv, hvEq, _⟩ := checkValV2_int_is_scalar hChk
      subst hvEq
      cases w <;> rfl
  apply runsV2_done
      (out := .returned ⟨.tuple [.optionVal optV, .optionVal none], cm⟩)
  · exact stdlib_return_ok hCM rfl rfl rfl rfl rfl rfl rfl
      hStay hValid hDisjRet (by cases w <;> rfl)
  · rfl

/-! ## `zerocopy`-Style Fallible Header-Parse `?` Execution Proofs -/

private theorem evalRvalueV2_ptrMetadata_slice_u8
    {bodyLocals : List MirTy} {locals : List LocalSlot} {mem : MemoryState}
    {lid : Nat} {p : PtrVal} {len : UInt64}
    (hTy : Trusted.MirSemantics.getElem? bodyLocals lid =
      some (.ref .shared (.slice (.int .i8 false))))
    (hSlot : Trusted.MirSemantics.getElem? locals lid =
      some (.immediate (some (.slicePtr p len))))
    (hRef : refValidInMem mem .shared (.slice (.int .i8 false))
      (.slicePtr p len) = .ok ()) :
    evalRvalueV2 bodyLocals locals mem (.int .isize false)
        (.unaryOp .ptrMetadata (.copy ⟨lid, []⟩)) =
      .ok (.scalar (mkUint .isize len.toNat), locals, mem) := by
  unfold evalRvalueV2 evalOperandToSlotV2 readPlaceV2
  dsimp only
  rw [hTy, hSlot]
  dsimp only
  have hNotSupp : (!isSupportedV2LocalTy (.ref .shared (.slice (.int .i8 false)))) = false := rfl
  rw [hNotSupp, ite_false_of (fun hc => by cases hc),
    ite_false_of (fun hc => by cases hc)]
  dsimp only
  rw [hRef]
  rfl

private theorem evalBinOp_lt_usize_two (len : UInt64) :
    evalBinOp .lt (.scalar (mkUint .isize len.toNat))
        (.scalar ⟨.isize, false, BitVec.ofNat 128 2⟩) =
      .ok (.bool (Nat.blt len.toNat 2)) := by
  have hLenLt : len.toNat < uintMod .isize := len.toBitVec.isLt
  have h2Lt : (2 : Nat) < uintMod .isize := by
    change 2 < Nat.pow 2 64; exact Nat.le_of_ble_eq_true rfl
  unfold evalBinOp decodeScalar mkUint
  dsimp only
  rw [truncateBits_idem, truncateBits_ofNat_toNat, nat_mod_eq_of_lt hLenLt]
  have hTwo : (truncateBits .isize (BitVec.ofNat 128 2)).toNat = 2 := by
    rw [truncateBits_ofNat_toNat, nat_mod_eq_of_lt h2Lt]
  rw [hTwo]
  change Except.ok (Val.bool (decide (Int.ofNat len.toNat < Int.ofNat 2))) =
    Except.ok (Val.bool (Nat.blt len.toNat 2))
  cases h : Nat.blt len.toNat 2 with
  | true =>
    rw [decide_eq_true ((int_ofNat_lt_iff _ _).mpr ((nat_blt_iff _ _).mp h))]
  | false =>
    have hNot : ¬ (Int.ofNat len.toNat < Int.ofNat 2) := fun hi => by
      have ht := (nat_blt_iff _ _).mpr ((int_ofNat_lt_iff _ _).mp hi)
      rw [h] at ht; cases ht
    rw [decide_eq_false hNot]

private theorem evalPrimitiveOperandV2_const_usize_two
    {bodyLocals : List MirTy} {locals : List LocalSlot} {mem : MemoryState} :
    evalPrimitiveOperandV2 bodyLocals locals mem
        (.constant ⟨.int .isize false, .scalar (BitVec.ofNat 128 2)⟩) =
      .ok (.scalar ⟨.isize, false, BitVec.ofNat 128 2⟩, locals, mem) := by
  have h2Lt : (2 : Nat) < uintMod .isize := by
    change 2 < Nat.pow 2 64; exact Nat.le_of_ble_eq_true rfl
  have hTr : truncateBits .isize (BitVec.ofNat 128 2) = BitVec.ofNat 128 2 :=
    stdlib_truncateBits_ofNat_of_lt h2Lt
  have hBne : (truncateBits .isize (BitVec.ofNat 128 2) !=
      BitVec.ofNat 128 2) = false := by
    rw [hTr]; unfold bne; rw [beq_self_eq_true]; rfl
  unfold evalPrimitiveOperandV2 evalOperandToSlotV2 evalConstLit
  dsimp only
  rw [hBne, hTr]
  rfl

private theorem evalRvalueV2_read_u8_slice_constIdx
    {bodyLocals : List MirTy} {locals : List LocalSlot} {mem : MemoryState}
    {p : PtrVal} {len : UInt64} {off minLen idx : Nat}
    {aid : AllocId} {a : Allocation} {b : UInt8}
    (hTy : Trusted.MirSemantics.getElem? bodyLocals 1 =
      some (.ref .shared (.slice (.int .i8 false))))
    (hSlot : Trusted.MirSemantics.getElem? locals 1 =
      some (.immediate (some (.slicePtr p len))))
    (hOff : constantIndexOffset len.toNat off minLen false = .ok idx)
    (hAid : p.allocId = some aid)
    (hFind : findAllocation aid mem.allocations = some a)
    (hLive : a.live = true)
    (hInB : isInBounds a (p.offsetBytes.toNat + idx) 1 = true)
    (hByte : Trusted.MirSemantics.getElem? a.bytes
      (p.offsetBytes.toNat + idx) = some (.init b)) :
    evalRvalueV2 bodyLocals locals mem (.int .i8 false)
        (.use (.copy ⟨1, [.deref, .constantIndex off minLen false]⟩)) =
      .ok (.scalar (mkUint .i8 b.toNat), locals, mem) := by
  have hAlign : isAligned a (p.offsetBytes.toNat + idx) 0 = true := by
    unfold isAligned
    rw [Nat.ble_eq_true_of_le (Nat.zero_le a.alignLog2),
      show Nat.pow 2 0 = 1 from rfl]
    have hMod : Nat.mod (p.offsetBytes.toNat + idx) 1 = 0 :=
      Nat.eq_zero_of_le_zero
        (Nat.le_of_lt_succ (nat_mod_lt (p.offsetBytes.toNat + idx) (Nat.zero_lt_succ 0)))
    rw [hMod]
    rfl
  have hAddr : sliceElemAddrV2 mem (.int .i8 false) p len.toNat
      [.constantIndex off minLen false] =
      .ok (MirTy.int .i8 false, aid, p.offsetBytes.toNat + idx) := by
    change (match constantIndexOffset len.toNat off minLen false with
      | Except.error k => Except.error k
      | Except.ok i =>
        match p.allocId with
        | none => Except.error FaultKind.unsupported
        | some aid' =>
          match findAllocation aid' mem.allocations with
          | none => Except.error FaultKind.undefined
          | some a' =>
            if (!a'.live || !isInBounds a' (p.offsetBytes.toNat + i * 1) 1 ||
                !isAligned a' (p.offsetBytes.toNat + i * 1) 0) = true then
              Except.error FaultKind.undefined
            else
              Except.ok (MirTy.int .i8 false, aid',
                p.offsetBytes.toNat + i * 1 + 0)) = _
    rw [hOff]
    dsimp only
    rw [hAid]
    dsimp only
    rw [hFind]
    dsimp only
    rw [Nat.mul_one, Nat.add_zero, hLive, hInB, hAlign]
    rfl
  have hLoad : loadIndirectV2 mem (.int .i8 false)
      ⟨aid, p.offsetBytes.toNat + idx⟩ =
      .ok (some (.scalar (mkUint .i8 b.toNat))) := by
    have hDropTake : ((a.bytes.drop (p.offsetBytes.toNat + idx)).take 1) =
        [.init b] := by
      have hGo : ∀ (xs : List AllocByte) (n : Nat),
          Trusted.MirSemantics.getElem? xs n = some (.init b) →
          (xs.drop n).take 1 = [.init b] := by
        intro xs n
        induction xs generalizing n with
        | nil => intro hg; cases n <;> cases hg
        | cons x rest ih =>
          cases n with
          | zero =>
            intro hg
            injection hg with hEq
            subst hEq; rfl
          | succ k =>
            intro hg
            exact ih k hg
      exact hGo a.bytes (p.offsetBytes.toNat + idx) hByte
    have hRead : readBytes mem ⟨aid, p.offsetBytes.toNat + idx⟩ 1 0 =
        .ok [.init b] := by
      unfold readBytes
      rw [hFind]
      dsimp only
      rw [hLive, hInB, hAlign, hDropTake]
      rfl
    have hDec : decodeValV2 profileV2TargetEndian (.int .i8 false) [.init b] =
        .ok (some (.scalar (mkUint .i8 b.toNat))) := by
      have hBLt : b.toNat < uintMod .i8 := by
        change b.toNat < 256; exact b.toBitVec.isLt
      have hTr : truncateBits .i8 (BitVec.ofNat 128 b.toNat) =
          BitVec.ofNat 128 b.toNat := stdlib_truncateBits_ofNat_of_lt hBLt
      have hBne : (truncateBits .i8 (BitVec.ofNat 128 b.toNat) !=
          BitVec.ofNat 128 b.toNat) = false := by
        rw [hTr]; unfold bne; rw [beq_self_eq_true]; rfl
      have hDecU : decodeUInt .little [b] = b.toNat := by
        change b.toNat + 256 * 0 = b.toNat
        rw [Nat.mul_zero, Nat.add_zero]
      change (match evalConstLit (.int .i8 false)
          (.scalar (BitVec.ofNat 128 (decodeUInt .little [b]))) with
        | Except.ok v => Except.ok (some v)
        | Except.error k => Except.error k) = _
      rw [hDecU]
      change (match (if (truncateBits .i8 (BitVec.ofNat 128 b.toNat) !=
            BitVec.ofNat 128 b.toNat) = true then Except.error FaultKind.unsupported
          else Except.ok (Val.scalar ⟨.i8, false,
            truncateBits .i8 (BitVec.ofNat 128 b.toNat)⟩)) with
        | Except.ok v => Except.ok (some v)
        | Except.error k => Except.error k) = _
      rw [hBne, ite_false_of (fun hc => by cases hc)]
      rfl
    change (match readBytes mem ⟨aid, p.offsetBytes.toNat + idx⟩ 1 0 with
      | Except.error k => Except.error k
      | Except.ok bytes =>
        decodeValV2 profileV2TargetEndian (.int .i8 false) bytes) = _
    rw [hRead]
    dsimp only
    rw [hDec]
  unfold evalRvalueV2 evalOperandToSlotV2 readPlaceV2
  dsimp only
  rw [hTy, hSlot]
  dsimp only [resolveIndexProjsV2, consResolvedProjV2, readDerefProjectedV2]
  have hNe : (![ProjectionElem.constantIndex off minLen false].isEmpty) = true := rfl
  have hUns : isUnsizedTy (.slice (.int .i8 false)) = true := rfl
  rw [ite_false_of (fun hc => by cases hc), hNe, ite_true_of rfl, hUns,
    ite_true_of rfl]
  dsimp only [readDerefSliceV2]
  rw [hAddr]
  dsimp only
  rw [hLoad]
  rfl

private theorem evalBinOp_eq_u8_val (a b : UInt8) :
    evalBinOp .eq (.scalar (mkUint .i8 a.toNat)) (.scalar (mkUint .i8 b.toNat)) =
      .ok (.bool (a == b)) := by
  have hALt : a.toNat < uintMod .i8 := by change a.toNat < 256; exact a.toBitVec.isLt
  have hBLt : b.toNat < uintMod .i8 := by change b.toNat < 256; exact b.toBitVec.isLt
  unfold evalBinOp decodeScalar mkUint
  dsimp only
  rw [truncateBits_idem, truncateBits_ofNat_toNat, nat_mod_eq_of_lt hALt,
    truncateBits_idem, truncateBits_ofNat_toNat, nat_mod_eq_of_lt hBLt]
  change Except.ok (Val.bool (decide (Int.ofNat a.toNat = Int.ofNat b.toNat))) =
    Except.ok (Val.bool (a == b))
  cases h : (a == b) with
  | true =>
    have hEq : a = b := eq_of_beq h
    subst hEq
    rw [decide_eq_true rfl]
  | false =>
    have hNe : ¬ (Int.ofNat a.toNat = Int.ofNat b.toNat) := fun hInt => by
      have hNat : a.toNat = b.toNat := Int.ofNat.inj hInt
      cases a with
      | ofBitVec ab =>
        cases b with
        | ofBitVec bb =>
          have hBv : ab = bb := bitVec_eq_of_toNat_eq hNat
          subst hBv
          have hT : (UInt8.ofBitVec ab == UInt8.ofBitVec ab) = true :=
            beq_self_eq_true _
          rw [h] at hT; cases hT
    rw [decide_eq_false hNe]

private theorem init_tryParseHeaderU8 (cm : CallerMemory) (p : PtrVal)
    (len : UInt64) (magic : UInt8)
    (hCM : validCallerMemory cm = true) (hPtrW : p.width = .isize)
    (hRef : refValidInMem (entryMemoryWithCaller cm) .shared
      (.slice (.int .i8 false)) (.slicePtr p len) = .ok ())
    (hDisj : spansPairwiseDisjoint
      (valueAccessSpansList (entryMemoryWithCaller cm)
        [.ref .shared (.slice (.int .i8 false)), .int .i8 false]
        [.slicePtr p len, .scalar (mkUint .i8 magic.toNat)]) = true) :
    initStateV2 (stdlibProg tryParseHeaderU8Body)
      { args := [.slicePtr p len, .scalar (mkUint .i8 magic.toNat)],
        callerMem := cm } =
    .ok (stdlibState cm 0 0
      [.immediate none, .immediate (some (.slicePtr p len)),
       .immediate (some (.scalar (mkUint .i8 magic.toNat))),
       .immediate none, .immediate none, .immediate none, .immediate none,
       .immediate none, .immediate none, .immediate none, .immediate none,
       .immediate none]) := by
  have hChkArgs : checkArgsMatchV2
      [.slicePtr p len, .scalar (mkUint .i8 magic.toNat)]
      [.ref .shared (.slice (.int .i8 false)), .int .i8 false] = true := by
    unfold checkArgsMatchV2
    dsimp only [checkValV2]
    rw [hPtrW]
    have hM : checkVal (.scalar (mkUint .i8 magic.toNat)) (.int .i8 false) = true :=
      checkValV2_mkUint .i8 magic.toNat
    change true && (checkVal (.scalar (mkUint .i8 magic.toNat)) (.int .i8 false) && true) = true
    rw [hM]; rfl
  have hRefs : refsValidInMemList (entryMemoryWithCaller cm)
      [.ref .shared (.slice (.int .i8 false)), .int .i8 false]
      [.slicePtr p len, .scalar (mkUint .i8 magic.toNat)] = true := by
    unfold refsValidInMemList refsValidInMem
    rw [hRef]; rfl
  exact stdlib_init_ok hCM rfl rfl rfl rfl rfl rfl rfl hChkArgs hRefs hDisj
    rfl rfl rfl

/-- `tryParseHeaderU8Body` on a short slice (`len < 2`) breaks via
`ControlFlow::Break(None)` and returns `Option::None`. -/
theorem tryParseHeaderU8_exec_short (cm : CallerMemory) (p : PtrVal)
    (len : UInt64) (magic : UInt8)
    (hCM : validCallerMemory cm = true) (hPtrW : p.width = .isize)
    (hRef : refValidInMem (entryMemoryWithCaller cm) .shared
      (.slice (.int .i8 false)) (.slicePtr p len) = .ok ())
    (hDisj : spansPairwiseDisjoint
      (valueAccessSpansList (entryMemoryWithCaller cm)
        [.ref .shared (.slice (.int .i8 false)), .int .i8 false]
        [.slicePtr p len, .scalar (mkUint .i8 magic.toNat)]) = true)
    (hShort : len.toNat < 2) :
    PureStdlibResultV2 tryParseHeaderU8Body
      { args := [.slicePtr p len, .scalar (mkUint .i8 magic.toNat)],
        callerMem := cm }
      (.optionVal none) := by
  have hInit := init_tryParseHeaderU8 cm p len magic hCM hPtrW hRef hDisj
  apply pureStdlibResultV2_of_runs hInit
  have hLt := evalBinOp_lt_usize_two len
  rw [(nat_blt_iff _ _).mpr hShort] at hLt
  apply runsV2_step (s' := stdlibState cm 0 1
    [.immediate none, .immediate (some (.slicePtr p len)),
     .immediate (some (.scalar (mkUint .i8 magic.toNat))),
     .immediate (some (.scalar (mkUint .isize len.toNat))),
     .immediate none, .immediate none, .immediate none, .immediate none,
     .immediate none, .immediate none, .immediate none, .immediate none])
  · exact stdlib_assign_local_ok rfl rfl rfl
      (evalRvalueV2_ptrMetadata_slice_u8 rfl rfl hRef)
      (stdlib_writePlaceDestV2_local_imm (checkValV2_mkUint .isize len.toNat) rfl rfl)
      rfl
  apply runsV2_step (s' := stdlibState cm 0 2
    [.immediate none, .immediate (some (.slicePtr p len)),
     .immediate (some (.scalar (mkUint .i8 magic.toNat))),
     .immediate (some (.scalar (mkUint .isize len.toNat))),
     .immediate (some (.bool true)), .immediate none, .immediate none,
     .immediate none, .immediate none, .immediate none, .immediate none,
     .immediate none])
  · exact stdlib_assign_local_ok rfl rfl rfl
      (stdlib_evalRvalueV2_binaryOp_ok (fun h => by cases h)
        (stdlib_evalPrimitiveOperandV2_copy_local rfl rfl rfl rfl)
        evalPrimitiveOperandV2_const_usize_two hLt)
      rfl rfl
  apply runsV2_step (s' := stdlibState cm 3 0
    [.immediate none, .immediate (some (.slicePtr p len)),
     .immediate (some (.scalar (mkUint .i8 magic.toNat))),
     .immediate (some (.scalar (mkUint .isize len.toNat))),
     .immediate (some (.bool true)), .immediate none, .immediate none,
     .immediate none, .immediate none, .immediate none, .immediate none,
     .immediate none])
  · exact stdlib_switchInt_bool_ok rfl rfl rfl rfl
      (stdlib_evalPrimitiveOperandV2_copy_local rfl rfl rfl rfl) rfl
  apply runsV2_step (s' := stdlibState cm 3 1
    [.immediate none, .immediate (some (.slicePtr p len)),
     .immediate (some (.scalar (mkUint .i8 magic.toNat))),
     .immediate (some (.scalar (mkUint .isize len.toNat))),
     .immediate (some (.bool true)), .immediate none, .immediate none,
     .immediate none, .immediate (some (.adtVal 0 (.tuple []))),
     .immediate none, .immediate none, .immediate none])
  · exact stdlib_assign_local_ok rfl rfl rfl rfl rfl rfl
  apply runsV2_step (s' := stdlibState cm 3 2
    [.immediate none, .immediate (some (.slicePtr p len)),
     .immediate (some (.scalar (mkUint .i8 magic.toNat))),
     .immediate (some (.scalar (mkUint .isize len.toNat))),
     .immediate (some (.bool true)), .immediate none, .immediate none,
     .immediate none, .immediate (some (.adtVal 0 (.tuple []))),
     .immediate (some (.adtVal 1 (.tuple [.adtVal 0 (.tuple [])]))),
     .immediate none, .immediate none])
  · exact stdlib_assign_local_ok rfl rfl rfl rfl rfl rfl
  apply runsV2_step (s' := stdlibState cm 4 0
    [.immediate none, .immediate (some (.slicePtr p len)),
     .immediate (some (.scalar (mkUint .i8 magic.toNat))),
     .immediate (some (.scalar (mkUint .isize len.toNat))),
     .immediate (some (.bool true)), .immediate none, .immediate none,
     .immediate none, .immediate (some (.adtVal 0 (.tuple []))),
     .immediate (some (.adtVal 1 (.tuple [.adtVal 0 (.tuple [])]))),
     .immediate none, .immediate none])
  · exact evalStepV2_goto (p := stdlibProg tryParseHeaderU8Body)
      (body := tryParseHeaderU8Body) rfl rfl rfl rfl rfl
  apply runsV2_step (s' := stdlibState cm 4 1
    [.immediate none, .immediate (some (.slicePtr p len)),
     .immediate (some (.scalar (mkUint .i8 magic.toNat))),
     .immediate (some (.scalar (mkUint .isize len.toNat))),
     .immediate (some (.bool true)), .immediate none, .immediate none,
     .immediate none, .immediate (some (.adtVal 0 (.tuple []))),
     .immediate (some (.adtVal 1 (.tuple [.adtVal 0 (.tuple [])]))),
     .immediate (some (.scalar ⟨.isize, true, BitVec.ofNat 128 1⟩)),
     .immediate none])
  · exact stdlib_assign_local_ok rfl rfl rfl
      (evalRvalueV2_discriminant_cfOpt_brk_u8 _ _ cm rfl rfl)
      (stdlib_writePlaceDestV2_local_imm checkValV2_isize_one rfl rfl)
      rfl
  apply runsV2_step (s' := stdlibState cm 6 0
    [.immediate none, .immediate (some (.slicePtr p len)),
     .immediate (some (.scalar (mkUint .i8 magic.toNat))),
     .immediate (some (.scalar (mkUint .isize len.toNat))),
     .immediate (some (.bool true)), .immediate none, .immediate none,
     .immediate none, .immediate (some (.adtVal 0 (.tuple []))),
     .immediate (some (.adtVal 1 (.tuple [.adtVal 0 (.tuple [])]))),
     .immediate (some (.scalar ⟨.isize, true, BitVec.ofNat 128 1⟩)),
     .immediate none])
  · exact stdlib_switchInt_scalar_ok rfl rfl rfl rfl rfl
      (evalSwitchBranches_isize_one_ne_zero 5 6)
  apply runsV2_step (s' := stdlibState cm 6 1
    [.immediate (some (.optionVal none)),
     .immediate (some (.slicePtr p len)),
     .immediate (some (.scalar (mkUint .i8 magic.toNat))),
     .immediate (some (.scalar (mkUint .isize len.toNat))),
     .immediate (some (.bool true)), .immediate none, .immediate none,
     .immediate none, .immediate (some (.adtVal 0 (.tuple []))),
     .immediate (some (.adtVal 1 (.tuple [.adtVal 0 (.tuple [])]))),
     .immediate (some (.scalar ⟨.isize, true, BitVec.ofNat 128 1⟩)),
     .immediate none])
  · exact stdlib_assign_local_ok rfl rfl rfl
      (stdlib_evalRvalueV2_aggregateOption_none_ok rfl) rfl rfl
  apply runsV2_done (out := .returned ⟨.optionVal none, cm⟩)
  · exact stdlib_return_ok hCM rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
  · rfl

/-- `tryParseHeaderU8Body` on a slice of length `>= 2` whose first byte differs
from `magic` breaks via `ControlFlow::Break(None)` and returns
`Option::None`. -/
theorem tryParseHeaderU8_exec_bad_magic (cm : CallerMemory) (p : PtrVal)
    (len : UInt64) (magic b0 : UInt8) (aid : AllocId) (a : Allocation)
    (hCM : validCallerMemory cm = true) (hPtrW : p.width = .isize)
    (hRef : refValidInMem (entryMemoryWithCaller cm) .shared
      (.slice (.int .i8 false)) (.slicePtr p len) = .ok ())
    (hDisj : spansPairwiseDisjoint
      (valueAccessSpansList (entryMemoryWithCaller cm)
        [.ref .shared (.slice (.int .i8 false)), .int .i8 false]
        [.slicePtr p len, .scalar (mkUint .i8 magic.toNat)]) = true)
    (hGe2 : 2 ≤ len.toNat)
    (hAid : p.allocId = some aid)
    (hFind : findAllocation aid (entryMemoryWithCaller cm).allocations = some a)
    (hLive : a.live = true)
    (hInB0 : isInBounds a (p.offsetBytes.toNat + 0) 1 = true)
    (hByte0 : Trusted.MirSemantics.getElem? a.bytes
      (p.offsetBytes.toNat + 0) = some (.init b0))
    (hNe : (b0 == magic) = false) :
    PureStdlibResultV2 tryParseHeaderU8Body
      { args := [.slicePtr p len, .scalar (mkUint .i8 magic.toNat)],
        callerMem := cm }
      (.optionVal none) := by
  have hInit := init_tryParseHeaderU8 cm p len magic hCM hPtrW hRef hDisj
  apply pureStdlibResultV2_of_runs hInit
  have hLt := evalBinOp_lt_usize_two len
  rw [(nat_blt_false_iff _ _).mpr hGe2] at hLt
  have hOff0 : constantIndexOffset len.toNat 0 1 false = .ok 0 := by
    unfold constantIndexOffset
    have h1Le : 1 ≤ len.toNat := Nat.le_trans (by decide) hGe2
    have h0Lt : 0 < len.toNat := Nat.lt_of_lt_of_le (by decide) hGe2
    rw [Nat.ble_eq_true_of_le h1Le, (nat_blt_iff 0 len.toNat).mpr h0Lt]
    rfl
  have hEq0 := evalBinOp_eq_u8_val b0 magic
  rw [hNe] at hEq0
  apply runsV2_step (s' := stdlibState cm 0 1
    [.immediate none, .immediate (some (.slicePtr p len)),
     .immediate (some (.scalar (mkUint .i8 magic.toNat))),
     .immediate (some (.scalar (mkUint .isize len.toNat))),
     .immediate none, .immediate none, .immediate none, .immediate none,
     .immediate none, .immediate none, .immediate none, .immediate none])
  · exact stdlib_assign_local_ok rfl rfl rfl
      (evalRvalueV2_ptrMetadata_slice_u8 rfl rfl hRef)
      (stdlib_writePlaceDestV2_local_imm (checkValV2_mkUint .isize len.toNat) rfl rfl)
      rfl
  apply runsV2_step (s' := stdlibState cm 0 2
    [.immediate none, .immediate (some (.slicePtr p len)),
     .immediate (some (.scalar (mkUint .i8 magic.toNat))),
     .immediate (some (.scalar (mkUint .isize len.toNat))),
     .immediate (some (.bool false)), .immediate none, .immediate none,
     .immediate none, .immediate none, .immediate none, .immediate none,
     .immediate none])
  · exact stdlib_assign_local_ok rfl rfl rfl
      (stdlib_evalRvalueV2_binaryOp_ok (fun h => by cases h)
        (stdlib_evalPrimitiveOperandV2_copy_local rfl rfl rfl rfl)
        evalPrimitiveOperandV2_const_usize_two hLt)
      rfl rfl
  apply runsV2_step (s' := stdlibState cm 1 0
    [.immediate none, .immediate (some (.slicePtr p len)),
     .immediate (some (.scalar (mkUint .i8 magic.toNat))),
     .immediate (some (.scalar (mkUint .isize len.toNat))),
     .immediate (some (.bool false)), .immediate none, .immediate none,
     .immediate none, .immediate none, .immediate none, .immediate none,
     .immediate none])
  · exact stdlib_switchInt_bool_ok rfl rfl rfl rfl
      (stdlib_evalPrimitiveOperandV2_copy_local rfl rfl rfl rfl) rfl
  apply runsV2_step (s' := stdlibState cm 1 1
    [.immediate none, .immediate (some (.slicePtr p len)),
     .immediate (some (.scalar (mkUint .i8 magic.toNat))),
     .immediate (some (.scalar (mkUint .isize len.toNat))),
     .immediate (some (.bool false)),
     .immediate (some (.scalar (mkUint .i8 b0.toNat))),
     .immediate none, .immediate none, .immediate none, .immediate none,
     .immediate none, .immediate none])
  · exact stdlib_assign_local_ok rfl rfl rfl
      (evalRvalueV2_read_u8_slice_constIdx rfl rfl hOff0 hAid hFind hLive
        hInB0 hByte0)
      (stdlib_writePlaceDestV2_local_imm (checkValV2_mkUint .i8 b0.toNat) rfl rfl)
      rfl
  apply runsV2_step (s' := stdlibState cm 1 2
    [.immediate none, .immediate (some (.slicePtr p len)),
     .immediate (some (.scalar (mkUint .i8 magic.toNat))),
     .immediate (some (.scalar (mkUint .isize len.toNat))),
     .immediate (some (.bool false)),
     .immediate (some (.scalar (mkUint .i8 b0.toNat))),
     .immediate (some (.bool false)), .immediate none, .immediate none,
     .immediate none, .immediate none, .immediate none])
  · exact stdlib_assign_local_ok rfl rfl rfl
      (stdlib_evalRvalueV2_binaryOp_ok (fun h => by cases h)
        (stdlib_evalPrimitiveOperandV2_copy_local rfl rfl rfl rfl)
        (stdlib_evalPrimitiveOperandV2_copy_local rfl rfl rfl rfl) hEq0)
      rfl rfl
  apply runsV2_step (s' := stdlibState cm 3 0
    [.immediate none, .immediate (some (.slicePtr p len)),
     .immediate (some (.scalar (mkUint .i8 magic.toNat))),
     .immediate (some (.scalar (mkUint .isize len.toNat))),
     .immediate (some (.bool false)),
     .immediate (some (.scalar (mkUint .i8 b0.toNat))),
     .immediate (some (.bool false)), .immediate none, .immediate none,
     .immediate none, .immediate none, .immediate none])
  · exact stdlib_switchInt_bool_ok rfl rfl rfl rfl
      (stdlib_evalPrimitiveOperandV2_copy_local rfl rfl rfl rfl) rfl
  apply runsV2_step (s' := stdlibState cm 3 1
    [.immediate none, .immediate (some (.slicePtr p len)),
     .immediate (some (.scalar (mkUint .i8 magic.toNat))),
     .immediate (some (.scalar (mkUint .isize len.toNat))),
     .immediate (some (.bool false)),
     .immediate (some (.scalar (mkUint .i8 b0.toNat))),
     .immediate (some (.bool false)), .immediate none,
     .immediate (some (.adtVal 0 (.tuple []))),
     .immediate none, .immediate none, .immediate none])
  · exact stdlib_assign_local_ok rfl rfl rfl rfl rfl rfl
  apply runsV2_step (s' := stdlibState cm 3 2
    [.immediate none, .immediate (some (.slicePtr p len)),
     .immediate (some (.scalar (mkUint .i8 magic.toNat))),
     .immediate (some (.scalar (mkUint .isize len.toNat))),
     .immediate (some (.bool false)),
     .immediate (some (.scalar (mkUint .i8 b0.toNat))),
     .immediate (some (.bool false)), .immediate none,
     .immediate (some (.adtVal 0 (.tuple []))),
     .immediate (some (.adtVal 1 (.tuple [.adtVal 0 (.tuple [])]))),
     .immediate none, .immediate none])
  · exact stdlib_assign_local_ok rfl rfl rfl rfl rfl rfl
  apply runsV2_step (s' := stdlibState cm 4 0
    [.immediate none, .immediate (some (.slicePtr p len)),
     .immediate (some (.scalar (mkUint .i8 magic.toNat))),
     .immediate (some (.scalar (mkUint .isize len.toNat))),
     .immediate (some (.bool false)),
     .immediate (some (.scalar (mkUint .i8 b0.toNat))),
     .immediate (some (.bool false)), .immediate none,
     .immediate (some (.adtVal 0 (.tuple []))),
     .immediate (some (.adtVal 1 (.tuple [.adtVal 0 (.tuple [])]))),
     .immediate none, .immediate none])
  · exact evalStepV2_goto (p := stdlibProg tryParseHeaderU8Body)
      (body := tryParseHeaderU8Body) rfl rfl rfl rfl rfl
  apply runsV2_step (s' := stdlibState cm 4 1
    [.immediate none, .immediate (some (.slicePtr p len)),
     .immediate (some (.scalar (mkUint .i8 magic.toNat))),
     .immediate (some (.scalar (mkUint .isize len.toNat))),
     .immediate (some (.bool false)),
     .immediate (some (.scalar (mkUint .i8 b0.toNat))),
     .immediate (some (.bool false)), .immediate none,
     .immediate (some (.adtVal 0 (.tuple []))),
     .immediate (some (.adtVal 1 (.tuple [.adtVal 0 (.tuple [])]))),
     .immediate (some (.scalar ⟨.isize, true, BitVec.ofNat 128 1⟩)),
     .immediate none])
  · exact stdlib_assign_local_ok rfl rfl rfl
      (evalRvalueV2_discriminant_cfOpt_brk_u8 _ _ cm rfl rfl)
      (stdlib_writePlaceDestV2_local_imm checkValV2_isize_one rfl rfl)
      rfl
  apply runsV2_step (s' := stdlibState cm 6 0
    [.immediate none, .immediate (some (.slicePtr p len)),
     .immediate (some (.scalar (mkUint .i8 magic.toNat))),
     .immediate (some (.scalar (mkUint .isize len.toNat))),
     .immediate (some (.bool false)),
     .immediate (some (.scalar (mkUint .i8 b0.toNat))),
     .immediate (some (.bool false)), .immediate none,
     .immediate (some (.adtVal 0 (.tuple []))),
     .immediate (some (.adtVal 1 (.tuple [.adtVal 0 (.tuple [])]))),
     .immediate (some (.scalar ⟨.isize, true, BitVec.ofNat 128 1⟩)),
     .immediate none])
  · exact stdlib_switchInt_scalar_ok rfl rfl rfl rfl rfl
      (evalSwitchBranches_isize_one_ne_zero 5 6)
  apply runsV2_step (s' := stdlibState cm 6 1
    [.immediate (some (.optionVal none)),
     .immediate (some (.slicePtr p len)),
     .immediate (some (.scalar (mkUint .i8 magic.toNat))),
     .immediate (some (.scalar (mkUint .isize len.toNat))),
     .immediate (some (.bool false)),
     .immediate (some (.scalar (mkUint .i8 b0.toNat))),
     .immediate (some (.bool false)), .immediate none,
     .immediate (some (.adtVal 0 (.tuple []))),
     .immediate (some (.adtVal 1 (.tuple [.adtVal 0 (.tuple [])]))),
     .immediate (some (.scalar ⟨.isize, true, BitVec.ofNat 128 1⟩)),
     .immediate none])
  · exact stdlib_assign_local_ok rfl rfl rfl
      (stdlib_evalRvalueV2_aggregateOption_none_ok rfl) rfl rfl
  apply runsV2_done (out := .returned ⟨.optionVal none, cm⟩)
  · exact stdlib_return_ok hCM rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
  · rfl

/-- `tryParseHeaderU8Body` on a slice of length `>= 2` whose first byte matches
`magic` continues via `ControlFlow::Continue(b1)` and returns `Some(b1)`. -/
theorem tryParseHeaderU8_exec_ok (cm : CallerMemory) (p : PtrVal)
    (len : UInt64) (magic b1 : UInt8) (aid : AllocId) (a : Allocation)
    (hCM : validCallerMemory cm = true) (hPtrW : p.width = .isize)
    (hRef : refValidInMem (entryMemoryWithCaller cm) .shared
      (.slice (.int .i8 false)) (.slicePtr p len) = .ok ())
    (hDisj : spansPairwiseDisjoint
      (valueAccessSpansList (entryMemoryWithCaller cm)
        [.ref .shared (.slice (.int .i8 false)), .int .i8 false]
        [.slicePtr p len, .scalar (mkUint .i8 magic.toNat)]) = true)
    (hGe2 : 2 ≤ len.toNat)
    (hAid : p.allocId = some aid)
    (hFind : findAllocation aid (entryMemoryWithCaller cm).allocations = some a)
    (hLive : a.live = true)
    (hInB0 : isInBounds a (p.offsetBytes.toNat + 0) 1 = true)
    (hByte0 : Trusted.MirSemantics.getElem? a.bytes
      (p.offsetBytes.toNat + 0) = some (.init magic))
    (hInB1 : isInBounds a (p.offsetBytes.toNat + 1) 1 = true)
    (hByte1 : Trusted.MirSemantics.getElem? a.bytes
      (p.offsetBytes.toNat + 1) = some (.init b1)) :
    PureStdlibResultV2 tryParseHeaderU8Body
      { args := [.slicePtr p len, .scalar (mkUint .i8 magic.toNat)],
        callerMem := cm }
      (.optionVal (some (.scalar (mkUint .i8 b1.toNat)))) := by
  have hInit := init_tryParseHeaderU8 cm p len magic hCM hPtrW hRef hDisj
  apply pureStdlibResultV2_of_runs hInit
  have hLt := evalBinOp_lt_usize_two len
  rw [(nat_blt_false_iff _ _).mpr hGe2] at hLt
  have hOff0 : constantIndexOffset len.toNat 0 1 false = .ok 0 := by
    unfold constantIndexOffset
    have h1Le : 1 ≤ len.toNat := Nat.le_trans (by decide) hGe2
    have h0Lt : 0 < len.toNat := Nat.lt_of_lt_of_le (by decide) hGe2
    rw [Nat.ble_eq_true_of_le h1Le, (nat_blt_iff 0 len.toNat).mpr h0Lt]
    rfl
  have hOff1 : constantIndexOffset len.toNat 1 2 false = .ok 1 := by
    unfold constantIndexOffset
    have h1Lt : 1 < len.toNat := Nat.lt_of_lt_of_le (by decide) hGe2
    rw [Nat.ble_eq_true_of_le hGe2, (nat_blt_iff 1 len.toNat).mpr h1Lt]
    rfl
  have hEq0 := evalBinOp_eq_u8_val magic magic
  rw [beq_self_eq_true magic] at hEq0
  have hAggCont : evalRvalueV2 tryParseHeaderU8Body.locals
      [.immediate none, .immediate (some (.slicePtr p len)),
       .immediate (some (.scalar (mkUint .i8 magic.toNat))),
       .immediate (some (.scalar (mkUint .isize len.toNat))),
       .immediate (some (.bool false)),
       .immediate (some (.scalar (mkUint .i8 magic.toNat))),
       .immediate (some (.bool true)),
       .immediate (some (.scalar (mkUint .i8 b1.toNat))),
       .immediate none, .immediate none, .immediate none, .immediate none]
      (entryMemoryWithCaller cm) (controlFlowOptionUintTy .i8)
      (.aggregateAdtEnum (controlFlowOptionUintTy .i8) 0 [.copy ⟨7, []⟩]) =
      .ok (.adtVal 0 (.tuple [.scalar (mkUint .i8 b1.toNat)]),
        [.immediate none, .immediate (some (.slicePtr p len)),
         .immediate (some (.scalar (mkUint .i8 magic.toNat))),
         .immediate (some (.scalar (mkUint .isize len.toNat))),
         .immediate (some (.bool false)),
         .immediate (some (.scalar (mkUint .i8 magic.toNat))),
         .immediate (some (.bool true)),
         .immediate (some (.scalar (mkUint .i8 b1.toNat))),
         .immediate none, .immediate none, .immediate none, .immediate none],
        entryMemoryWithCaller cm) :=
    evalRvalueV2_aggregateAdtEnum_singleton rfl (controlFlowOptionUintTy_layout .i8)
      rfl (mirTy_beq_refl _) rfl rfl rfl (mirTy_int_beq_refl .i8 false)
      (checkValV2_mkUint .i8 b1.toNat)
  apply runsV2_step (s' := stdlibState cm 0 1
    [.immediate none, .immediate (some (.slicePtr p len)),
     .immediate (some (.scalar (mkUint .i8 magic.toNat))),
     .immediate (some (.scalar (mkUint .isize len.toNat))),
     .immediate none, .immediate none, .immediate none, .immediate none,
     .immediate none, .immediate none, .immediate none, .immediate none])
  · exact stdlib_assign_local_ok rfl rfl rfl
      (evalRvalueV2_ptrMetadata_slice_u8 rfl rfl hRef)
      (stdlib_writePlaceDestV2_local_imm (checkValV2_mkUint .isize len.toNat) rfl rfl)
      rfl
  apply runsV2_step (s' := stdlibState cm 0 2
    [.immediate none, .immediate (some (.slicePtr p len)),
     .immediate (some (.scalar (mkUint .i8 magic.toNat))),
     .immediate (some (.scalar (mkUint .isize len.toNat))),
     .immediate (some (.bool false)), .immediate none, .immediate none,
     .immediate none, .immediate none, .immediate none, .immediate none,
     .immediate none])
  · exact stdlib_assign_local_ok rfl rfl rfl
      (stdlib_evalRvalueV2_binaryOp_ok (fun h => by cases h)
        (stdlib_evalPrimitiveOperandV2_copy_local rfl rfl rfl rfl)
        evalPrimitiveOperandV2_const_usize_two hLt)
      rfl rfl
  apply runsV2_step (s' := stdlibState cm 1 0
    [.immediate none, .immediate (some (.slicePtr p len)),
     .immediate (some (.scalar (mkUint .i8 magic.toNat))),
     .immediate (some (.scalar (mkUint .isize len.toNat))),
     .immediate (some (.bool false)), .immediate none, .immediate none,
     .immediate none, .immediate none, .immediate none, .immediate none,
     .immediate none])
  · exact stdlib_switchInt_bool_ok rfl rfl rfl rfl
      (stdlib_evalPrimitiveOperandV2_copy_local rfl rfl rfl rfl) rfl
  apply runsV2_step (s' := stdlibState cm 1 1
    [.immediate none, .immediate (some (.slicePtr p len)),
     .immediate (some (.scalar (mkUint .i8 magic.toNat))),
     .immediate (some (.scalar (mkUint .isize len.toNat))),
     .immediate (some (.bool false)),
     .immediate (some (.scalar (mkUint .i8 magic.toNat))),
     .immediate none, .immediate none, .immediate none, .immediate none,
     .immediate none, .immediate none])
  · exact stdlib_assign_local_ok rfl rfl rfl
      (evalRvalueV2_read_u8_slice_constIdx rfl rfl hOff0 hAid hFind hLive
        hInB0 hByte0)
      (stdlib_writePlaceDestV2_local_imm (checkValV2_mkUint .i8 magic.toNat) rfl rfl)
      rfl
  apply runsV2_step (s' := stdlibState cm 1 2
    [.immediate none, .immediate (some (.slicePtr p len)),
     .immediate (some (.scalar (mkUint .i8 magic.toNat))),
     .immediate (some (.scalar (mkUint .isize len.toNat))),
     .immediate (some (.bool false)),
     .immediate (some (.scalar (mkUint .i8 magic.toNat))),
     .immediate (some (.bool true)), .immediate none, .immediate none,
     .immediate none, .immediate none, .immediate none])
  · exact stdlib_assign_local_ok rfl rfl rfl
      (stdlib_evalRvalueV2_binaryOp_ok (fun h => by cases h)
        (stdlib_evalPrimitiveOperandV2_copy_local rfl rfl rfl rfl)
        (stdlib_evalPrimitiveOperandV2_copy_local rfl rfl rfl rfl) hEq0)
      rfl rfl
  apply runsV2_step (s' := stdlibState cm 2 0
    [.immediate none, .immediate (some (.slicePtr p len)),
     .immediate (some (.scalar (mkUint .i8 magic.toNat))),
     .immediate (some (.scalar (mkUint .isize len.toNat))),
     .immediate (some (.bool false)),
     .immediate (some (.scalar (mkUint .i8 magic.toNat))),
     .immediate (some (.bool true)), .immediate none, .immediate none,
     .immediate none, .immediate none, .immediate none])
  · exact stdlib_switchInt_bool_ok rfl rfl rfl rfl
      (stdlib_evalPrimitiveOperandV2_copy_local rfl rfl rfl rfl) rfl
  apply runsV2_step (s' := stdlibState cm 2 1
    [.immediate none, .immediate (some (.slicePtr p len)),
     .immediate (some (.scalar (mkUint .i8 magic.toNat))),
     .immediate (some (.scalar (mkUint .isize len.toNat))),
     .immediate (some (.bool false)),
     .immediate (some (.scalar (mkUint .i8 magic.toNat))),
     .immediate (some (.bool true)),
     .immediate (some (.scalar (mkUint .i8 b1.toNat))),
     .immediate none, .immediate none, .immediate none, .immediate none])
  · exact stdlib_assign_local_ok rfl rfl rfl
      (evalRvalueV2_read_u8_slice_constIdx rfl rfl hOff1 hAid hFind hLive
        hInB1 hByte1)
      (stdlib_writePlaceDestV2_local_imm (checkValV2_mkUint .i8 b1.toNat) rfl rfl)
      rfl
  apply runsV2_step (s' := stdlibState cm 2 2
    [.immediate none, .immediate (some (.slicePtr p len)),
     .immediate (some (.scalar (mkUint .i8 magic.toNat))),
     .immediate (some (.scalar (mkUint .isize len.toNat))),
     .immediate (some (.bool false)),
     .immediate (some (.scalar (mkUint .i8 magic.toNat))),
     .immediate (some (.bool true)),
     .immediate (some (.scalar (mkUint .i8 b1.toNat))),
     .immediate none,
     .immediate (some (.adtVal 0 (.tuple [.scalar (mkUint .i8 b1.toNat)]))),
     .immediate none, .immediate none])
  · exact stdlib_assign_local_ok rfl rfl rfl hAggCont
      (stdlib_writePlaceDestV2_local_imm
        (checkValV2_cfOption_cont .i8 (mkUint .i8 b1.toNat)
          (checkValV2_mkUint .i8 b1.toNat)) rfl rfl)
      rfl
  apply runsV2_step (s' := stdlibState cm 4 0
    [.immediate none, .immediate (some (.slicePtr p len)),
     .immediate (some (.scalar (mkUint .i8 magic.toNat))),
     .immediate (some (.scalar (mkUint .isize len.toNat))),
     .immediate (some (.bool false)),
     .immediate (some (.scalar (mkUint .i8 magic.toNat))),
     .immediate (some (.bool true)),
     .immediate (some (.scalar (mkUint .i8 b1.toNat))),
     .immediate none,
     .immediate (some (.adtVal 0 (.tuple [.scalar (mkUint .i8 b1.toNat)]))),
     .immediate none, .immediate none])
  · exact evalStepV2_goto (p := stdlibProg tryParseHeaderU8Body)
      (body := tryParseHeaderU8Body) rfl rfl rfl rfl rfl
  apply runsV2_step (s' := stdlibState cm 4 1
    [.immediate none, .immediate (some (.slicePtr p len)),
     .immediate (some (.scalar (mkUint .i8 magic.toNat))),
     .immediate (some (.scalar (mkUint .isize len.toNat))),
     .immediate (some (.bool false)),
     .immediate (some (.scalar (mkUint .i8 magic.toNat))),
     .immediate (some (.bool true)),
     .immediate (some (.scalar (mkUint .i8 b1.toNat))),
     .immediate none,
     .immediate (some (.adtVal 0 (.tuple [.scalar (mkUint .i8 b1.toNat)]))),
     .immediate (some (.scalar ⟨.isize, true, 0⟩)),
     .immediate none])
  · exact stdlib_assign_local_ok rfl rfl rfl rfl rfl rfl
  apply runsV2_step (s' := stdlibState cm 5 0
    [.immediate none, .immediate (some (.slicePtr p len)),
     .immediate (some (.scalar (mkUint .i8 magic.toNat))),
     .immediate (some (.scalar (mkUint .isize len.toNat))),
     .immediate (some (.bool false)),
     .immediate (some (.scalar (mkUint .i8 magic.toNat))),
     .immediate (some (.bool true)),
     .immediate (some (.scalar (mkUint .i8 b1.toNat))),
     .immediate none,
     .immediate (some (.adtVal 0 (.tuple [.scalar (mkUint .i8 b1.toNat)]))),
     .immediate (some (.scalar ⟨.isize, true, 0⟩)),
     .immediate none])
  · exact stdlib_switchInt_scalar_ok rfl rfl rfl rfl rfl rfl
  apply runsV2_step (s' := stdlibState cm 5 1
    [.immediate none, .immediate (some (.slicePtr p len)),
     .immediate (some (.scalar (mkUint .i8 magic.toNat))),
     .immediate (some (.scalar (mkUint .isize len.toNat))),
     .immediate (some (.bool false)),
     .immediate (some (.scalar (mkUint .i8 magic.toNat))),
     .immediate (some (.bool true)),
     .immediate (some (.scalar (mkUint .i8 b1.toNat))),
     .immediate none,
     .immediate (some (.adtVal 0 (.tuple [.scalar (mkUint .i8 b1.toNat)]))),
     .immediate (some (.scalar ⟨.isize, true, 0⟩)),
     .immediate (some (.scalar (mkUint .i8 b1.toNat)))])
  · exact stdlib_assign_local_ok rfl rfl rfl rfl
      (stdlib_writePlaceDestV2_local_imm (checkValV2_mkUint .i8 b1.toNat) rfl rfl)
      rfl
  apply runsV2_step (s' := stdlibState cm 5 2
    [.immediate (some (.optionVal (some (.scalar (mkUint .i8 b1.toNat))))),
     .immediate (some (.slicePtr p len)),
     .immediate (some (.scalar (mkUint .i8 magic.toNat))),
     .immediate (some (.scalar (mkUint .isize len.toNat))),
     .immediate (some (.bool false)),
     .immediate (some (.scalar (mkUint .i8 magic.toNat))),
     .immediate (some (.bool true)),
     .immediate (some (.scalar (mkUint .i8 b1.toNat))),
     .immediate none,
     .immediate (some (.adtVal 0 (.tuple [.scalar (mkUint .i8 b1.toNat)]))),
     .immediate (some (.scalar ⟨.isize, true, 0⟩)),
     .immediate (some (.scalar (mkUint .i8 b1.toNat)))])
  · exact stdlib_assign_local_ok rfl rfl rfl
      (stdlib_evalRvalueV2_aggregateOption_some_ok rfl rfl rfl
        (checkValV2_mkUint .i8 b1.toNat))
      (stdlib_writePlaceDestV2_local_imm
        (checkValV2_option_some (checkValV2_mkUint .i8 b1.toNat)) rfl rfl)
      rfl
  apply runsV2_done
      (out := .returned ⟨.optionVal (some (.scalar (mkUint .i8 b1.toNat))), cm⟩)
  · exact stdlib_return_ok hCM rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
  · rfl

/-! ## `CoreContracts` Characterizations & Spec Bridges -/

/-- Bridge between trusted `CoreCallOp.tryBranchOption` on `MirTy.option` and
`specTryBranchOption`: returns `controlFlowOptionVal (specTryBranchOption optV)`
with unchanged memory `m`. -/
theorem coreCall_tryBranchOption_eq_spec {m : MemoryState} {inner dstTy : MirTy}
    {optV : Option Val}
    (hDst : adtControlFlowV2 inner adtOptionResidualV2 dstTy = true)
    (hValid : ∀ v, optV = some v → tryPayloadValidV2 m inner v = true)
    (hNoDyn : tyHasDynV2 inner = false := by rfl) :
    execCoreContractOpInfallible m (.tryBranchOption inner)
      [(.option inner, .optionVal optV)] dstTy =
      .ok (controlFlowOptionVal (specTryBranchOption optV), m) := by
  unfold execCoreContractOpInfallible
  dsimp only
  rw [mirTy_beq_refl inner, hDst, hNoDyn]
  cases optV with
  | none => rfl
  | some v =>
    have hV := hValid v rfl
    change (if (!tryPayloadValidV2 m inner v) = true then
        Except.error FaultKind.undefined
      else Except.ok (Val.adtVal 0 (Val.tuple [v]), m)) = _
    rw [hV]
    rfl

/-- Bridge between trusted `CoreCallOp.fromResidualOption` targeting
`MirTy.option` and `specFromResidualOption`: returns `Option::None` with
unchanged memory `m`. -/
theorem coreCall_fromResidualOption_eq_spec {m : MemoryState}
    {inner resTy : MirTy}
    (hRes : adtOptionResidualV2 resTy = true) :
    execCoreContractOpInfallible m (.fromResidualOption inner)
      [(resTy, .adtVal 0 (.tuple []))] (.option inner) =
      .ok (.optionVal (specFromResidualOption ()), m) := by
  change (if (!adtOptionResidualV2 resTy) = true then
      Except.error FaultKind.unsupported
    else if MirTy.beq inner inner = true then
      Except.ok (Val.optionVal none, m)
    else Except.error FaultKind.unsupported) = _
  rw [hRes, mirTy_beq_refl inner]
  rfl

/-- Bridge between trusted `CoreCallOp.tryBranchResult` and
`specTryBranchResult`: returns `controlFlowResultVal (specTryBranchResult vi v)`
with unchanged memory `m` on valid `Ok`/`Err` variants. -/
theorem coreCall_tryBranchResult_eq_spec {m : MemoryState}
    {ok err dstTy : MirTy} {l : AdtEnumLayout} {vs : List MirTy}
    {vi : Nat} {v : Val}
    (hShape : adtResultShapeV2 ok err vs = true)
    (hDst : adtControlFlowV2 ok (adtResultResidualV2 err) dstTy = true)
    (hVi : vi = 0 ∨ vi = 1)
    (hValid : (vi = 0 → tryPayloadValidV2 m ok v = true) ∧
      (vi = 1 → tryPayloadValidV2 m err v = true)) :
    execCoreContractOpInfallible m (.tryBranchResult ok err)
      [(.adtEnum l vs, .adtVal vi (.tuple [v]))] dstTy =
      .ok (controlFlowResultVal (specTryBranchResult vi v), m) := by
  unfold execCoreContractOpInfallible
  dsimp only
  rw [hShape, hDst]
  cases hVi with
  | inl h0 =>
    subst h0
    have hV := hValid.1 rfl
    change (if (!tryPayloadValidV2 m ok v) = true then
        Except.error FaultKind.undefined
      else Except.ok (Val.adtVal 0 (Val.tuple [v]), m)) = _
    rw [hV]
    rfl
  | inr h1 =>
    subst h1
    have hV := hValid.2 rfl
    change (if (!tryPayloadValidV2 m err v) = true then
        Except.error FaultKind.undefined
      else Except.ok (Val.adtVal 1 (Val.tuple [Val.adtVal 1 (Val.tuple [v])]), m)) = _
    rw [hV]
    rfl

/-- Bridge between trusted `CoreCallOp.fromResidualResult` and
`specFromResidualResult`: returns `Result::Err(e)` with unchanged memory `m`. -/
theorem coreCall_fromResidualResult_eq_spec {m : MemoryState}
    {ok err resTy : MirTy} {l : AdtEnumLayout} {vs : List MirTy} {e : Val}
    (hRes : adtResultResidualV2 err resTy = true)
    (hShape : adtResultShapeV2 ok err vs = true)
    (hValid : tryPayloadValidV2 m err e = true) :
    execCoreContractOpInfallible m (.fromResidualResult ok err)
      [(resTy, .adtVal 1 (.tuple [e]))] (.adtEnum l vs) =
      .ok (.adtVal (specFromResidualResult e).1
        (.tuple [(specFromResidualResult e).2]), m) := by
  change (if (!adtResultResidualV2 err resTy) = true then
      Except.error FaultKind.unsupported
    else if (!adtResultShapeV2 ok err vs) = true then
      Except.error FaultKind.unsupported
    else if (!tryPayloadValidV2 m err e) = true then
      Except.error FaultKind.undefined
    else Except.ok (Val.adtVal 1 (Val.tuple [e]), m)) = _
  rw [hRes, hShape, hValid]
  rfl

/-- Bridge between trusted `CoreCallOp.optionUnwrap` and `specOptionUnwrap` on
`Some(v)`: returns `.ok v m` when `refsValidInMem m inner v = true`. -/
theorem coreCall_optionUnwrap_some_eq_spec {m : MemoryState} {inner : MirTy}
    {v : Val}
    (hRef : refsValidInMem m inner v = true) :
    execCoreContractOpOutcome m (.optionUnwrap inner)
      [(.option inner, .optionVal (some v))] inner =
      .ok v m := by
  unfold execCoreContractOpOutcome
  dsimp only
  rw [mirTy_beq_refl inner, hRef]
  rfl

/-- Bridge between trusted `CoreCallOp.optionUnwrap` and `specOptionUnwrap` on
`None` (`specOptionUnwrap none = none`): returns `.panicked`. -/
theorem coreCall_optionUnwrap_none_panics {m : MemoryState} {inner : MirTy} :
    execCoreContractOpOutcome m (.optionUnwrap inner)
      [(.option inner, .optionVal none)] inner =
      .panicked := by
  unfold execCoreContractOpOutcome
  dsimp only
  rw [mirTy_beq_refl inner]
  rfl

/-- Characterization of trusted `CoreCallOp.optionTake`: exact reduction to
`execMemReplace m (.option inner) p (.optionVal none)`. -/
theorem coreCall_optionTake_eq_memReplace {m : MemoryState} {inner : MirTy}
    {p : PtrVal} :
    execCoreContractOpInfallible m (.optionTake inner)
      [(.ref .mut (.option inner), .ptr p)] (.option inner) =
      execMemReplace m (.option inner) p (.optionVal none) := by
  unfold execCoreContractOpInfallible
  dsimp only
  rw [mirTy_beq_refl inner, mirTy_beq_refl (.option inner)]
  rfl

end Anneal.Stdlib.Try

end
