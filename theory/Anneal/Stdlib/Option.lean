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

namespace Anneal.Stdlib.Option

open Trusted.MirAst Trusted.MirSemantics Anneal.InitLemmas Anneal.MirWp
open Anneal.Stdlib

/-!
# Zero-TCB Verified `core::option::Option` MIR Models (`Anneal.Stdlib.Option`)

Hand-written by-value Profile v2 MIR models and kernel-checked operational
contracts for:
- `Option::is_some`
- `Option::is_none`
- `Option::unwrap_or`

Every body executes directly through Anneal's existing MIR interpreter using
only `Rvalue.discriminant`, `TerminatorKind.switchInt`,
`ProjectionElem.downcast`, `ProjectionElem.field`, `Rvalue.use`, and
`TerminatorKind.return_` — zero trusted `CoreCallOp` axioms.

Gap: these bodies use non-core `anneal::stdlib_model::option::*` identities and
by-value signatures (`Option<T>` instead of `&self` for `is_some`/`is_none`);
bridging them to captured sysroot `core` MIR is not yet implemented.
-/

/-! ## Pure Specifications & Algebraic Laws -/

/-- Pure specification of `Option::is_some` over `Option Val`. -/
@[expose] def specOptionIsSome : Option Val → Bool
  | none => false
  | some _ => true

/-- Pure specification of `Option::is_none` over `Option Val`. -/
@[expose] def specOptionIsNone : Option Val → Bool
  | none => true
  | some _ => false

/-- Pure specification of `Option::unwrap_or` over `Option Val`. -/
@[expose] def specOptionUnwrapOr (opt : Option Val) (default : Val) : Val :=
  match opt with
  | none => default
  | some v => v

/-- `is_none` is the exact boolean negation of `is_some`. -/
theorem specOptionIsNone_eq_not_isSome (opt : Option Val) :
    specOptionIsNone opt = !specOptionIsSome opt := by
  cases opt <;> rfl

/-- `is_some` is the exact boolean negation of `is_none`. -/
theorem specOptionIsSome_eq_not_isNone (opt : Option Val) :
    specOptionIsSome opt = !specOptionIsNone opt := by
  cases opt <;> rfl

/-- `unwrap_or` on `some v` returns `v`. -/
theorem specOptionUnwrapOr_some (v d : Val) :
    specOptionUnwrapOr (some v) d = v := rfl

/-- `unwrap_or` on `none` returns `d`. -/
theorem specOptionUnwrapOr_none (d : Val) :
    specOptionUnwrapOr none d = d := rfl

/-- `specOptionIsSome` agrees with Lean's `Option.isSome`. -/
theorem specOptionIsSome_eq_isSome (opt : Option Val) :
    specOptionIsSome opt = opt.isSome := by
  cases opt <;> rfl

/-- `specOptionIsNone` agrees with Lean's `Option.isNone`. -/
theorem specOptionIsNone_eq_isNone (opt : Option Val) :
    specOptionIsNone opt = opt.isNone := by
  cases opt <;> rfl

/-! ## Pure-MIR Bodies (Zero `CoreCallOp`) -/

/-- Hand-written MIR model `Body` for `Option::<inner>::is_some` (by-value
monomorphic model using `Rvalue.discriminant` + `SwitchInt`).
Locals: `_0 : bool`, `_1 : Option<inner>`, `_2 : isize`. -/
@[expose] noncomputable def optionIsSomeBody (inner : MirTy) : Body :=
  { identity := "anneal::stdlib_model::option::is_some"
    argumentCount := 1
    isUnsafe := false
    isExternal := false
    abi := .rust
    locals := [.bool, .option inner, .int .isize true]
    basicBlocks := [
      -- bb0: _2 = discriminant(_1); switchInt(_2) [1: bb1, otherwise: bb2]
      { statements := [
          .assign ⟨2, []⟩ (.discriminant ⟨1, []⟩)
        ]
        terminator := .switchInt (.copy ⟨2, []⟩)
          { branches := [(1, 1)], otherwise := 2 } },
      -- bb1 (Some): _0 = const true; return
      { statements := [
          .assign ⟨0, []⟩ (.use (.constant ⟨.bool, .scalar 1⟩))
        ]
        terminator := .return_ },
      -- bb2 (None): _0 = const false; return
      { statements := [
          .assign ⟨0, []⟩ (.use (.constant ⟨.bool, .scalar 0⟩))
        ]
        terminator := .return_ }
    ] }

/-- Hand-written MIR model `Body` for `Option::<inner>::is_none` (by-value
monomorphic model taking `Option<inner>` by value rather than `&self`, using
`Rvalue.discriminant` + `SwitchInt`).
Locals: `_0 : bool`, `_1 : Option<inner>`, `_2 : isize`. -/
@[expose] noncomputable def optionIsNoneBody (inner : MirTy) : Body :=
  { identity := "anneal::stdlib_model::option::is_none"
    argumentCount := 1
    isUnsafe := false
    isExternal := false
    abi := .rust
    locals := [.bool, .option inner, .int .isize true]
    basicBlocks := [
      -- bb0: _2 = discriminant(_1); switchInt(_2) [0: bb1, otherwise: bb2]
      { statements := [
          .assign ⟨2, []⟩ (.discriminant ⟨1, []⟩)
        ]
        terminator := .switchInt (.copy ⟨2, []⟩)
          { branches := [(0, 1)], otherwise := 2 } },
      -- bb1 (None): _0 = const true; return
      { statements := [
          .assign ⟨0, []⟩ (.use (.constant ⟨.bool, .scalar 1⟩))
        ]
        terminator := .return_ },
      -- bb2 (Some): _0 = const false; return
      { statements := [
          .assign ⟨0, []⟩ (.use (.constant ⟨.bool, .scalar 0⟩))
        ]
        terminator := .return_ }
    ] }

/-- Pure-MIR `Body` for `core::option::Option::<inner>::unwrap_or`.
Locals: `_0 : inner`, `_1 : Option<inner>`, `_2 : inner`, `_3 : isize`. -/
@[expose] noncomputable def optionUnwrapOrBody (inner : MirTy) : Body :=
  { identity := "anneal::stdlib_model::option::unwrap_or"
    argumentCount := 2
    isUnsafe := false
    isExternal := false
    abi := .rust
    locals := [inner, .option inner, inner, .int .isize true]
    basicBlocks := [
      -- bb0: _3 = discriminant(_1); switchInt(_3) [1: bb1, otherwise: bb2]
      { statements := [
          .assign ⟨3, []⟩ (.discriminant ⟨1, []⟩)
        ]
        terminator := .switchInt (.copy ⟨3, []⟩)
          { branches := [(1, 1)], otherwise := 2 } },
      -- bb1 (Some): _0 = copy ((_1 as Some).0); return
      { statements := [
          .assign ⟨0, []⟩
            (.use (.copy ⟨1, [.downcast 1, .field 0 inner]⟩))
        ]
        terminator := .return_ },
      -- bb2 (None): _0 = copy _2; return
      { statements := [
          .assign ⟨0, []⟩ (.use (.copy ⟨2, []⟩))
        ]
        terminator := .return_ }
    ] }

/-! ## Operational Execution Proofs (Profile v2) -/

private theorem init_optionIsSome_uint (w : IntWidth) (cm : CallerMemory)
    (optV : Option Val)
    (hCM : validCallerMemory cm = true)
    (hChk : checkValV2 (.optionVal optV) (.option (.int w false)) = true) :
    initStateV2 (stdlibProg (optionIsSomeBody (.int w false)))
      { args := [.optionVal optV], callerMem := cm } =
    .ok (stdlibState cm 0 0
      [.immediate none, .immediate (some (.optionVal optV)),
       .immediate none]) := by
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
    unfold checkArgsMatchV2
    rw [hChk]
    rfl
  exact stdlib_init_ok hCM
    (by cases w <;> rfl) (by cases w <;> rfl) (by cases w <;> rfl)
    (by cases w <;> rfl) (by cases w <;> rfl) (by cases w <;> rfl)
    (by cases w <;> rfl) hChkArgs hRefs hSpans
    (by cases w <;> rfl) (by cases w <;> rfl) (by cases w <;> rfl)

/-- `Option::<uN>::is_some` executes cleanly in Profile v2, preserves caller
memory, and returns `specOptionIsSome optV`. -/
theorem optionIsSome_exec_uint (w : IntWidth) (cm : CallerMemory)
    (optV : Option Val)
    (hCM : validCallerMemory cm = true)
    (hChk : checkValV2 (.optionVal optV) (.option (.int w false)) = true) :
    PureStdlibResultV2 (optionIsSomeBody (.int w false))
      { args := [.optionVal optV], callerMem := cm }
      (.bool (specOptionIsSome optV)) := by
  have hInit := init_optionIsSome_uint w cm optV hCM hChk
  apply pureStdlibResultV2_of_runs hInit
  cases optV with
  | none =>
    apply runsV2_step (s' := stdlibState cm 0 1
      [.immediate none, .immediate (some (.optionVal none)),
       .immediate (some (.scalar ⟨.isize, true, 0⟩))])
    · exact stdlib_assign_local_ok rfl rfl rfl rfl rfl rfl
    apply runsV2_step (s' := stdlibState cm 2 0
      [.immediate none, .immediate (some (.optionVal none)),
       .immediate (some (.scalar ⟨.isize, true, 0⟩))])
    · exact stdlib_switchInt_scalar_ok rfl rfl rfl rfl rfl rfl
    apply runsV2_step (s' := stdlibState cm 2 1
      [.immediate (some (.bool false)), .immediate (some (.optionVal none)),
       .immediate (some (.scalar ⟨.isize, true, 0⟩))])
    · exact stdlib_assign_local_ok rfl rfl rfl rfl rfl rfl
    apply runsV2_done (out := .returned ⟨.bool false, cm⟩)
    · exact stdlib_return_ok hCM rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    · rfl
  | some v =>
    apply runsV2_step (s' := stdlibState cm 0 1
      [.immediate none, .immediate (some (.optionVal (some v))),
       .immediate (some (.scalar ⟨.isize, true, BitVec.ofNat 128 1⟩))])
    · refine stdlib_assign_local_ok rfl rfl rfl rfl ?_ rfl
      unfold writePlaceDestV2; dsimp only; rw [checkValV2_isize_one]; rfl
    apply runsV2_step (s' := stdlibState cm 1 0
      [.immediate none, .immediate (some (.optionVal (some v))),
       .immediate (some (.scalar ⟨.isize, true, BitVec.ofNat 128 1⟩))])
    · exact stdlib_switchInt_scalar_ok rfl rfl rfl rfl rfl
        (evalSwitchBranches_isize_one 1 2)
    apply runsV2_step (s' := stdlibState cm 1 1
      [.immediate (some (.bool true)), .immediate (some (.optionVal (some v))),
       .immediate (some (.scalar ⟨.isize, true, BitVec.ofNat 128 1⟩))])
    · exact stdlib_assign_local_ok rfl rfl rfl rfl rfl rfl
    apply runsV2_done (out := .returned ⟨.bool true, cm⟩)
    · exact stdlib_return_ok hCM rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    · rfl

private theorem init_optionIsNone_uint (w : IntWidth) (cm : CallerMemory)
    (optV : Option Val)
    (hCM : validCallerMemory cm = true)
    (hChk : checkValV2 (.optionVal optV) (.option (.int w false)) = true) :
    initStateV2 (stdlibProg (optionIsNoneBody (.int w false)))
      { args := [.optionVal optV], callerMem := cm } =
    .ok (stdlibState cm 0 0
      [.immediate none, .immediate (some (.optionVal optV)),
       .immediate none]) := by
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

/-- `Option::<uN>::is_none` executes cleanly in Profile v2, preserves caller
memory, and returns `specOptionIsNone optV`. -/
theorem optionIsNone_exec_uint (w : IntWidth) (cm : CallerMemory)
    (optV : Option Val)
    (hCM : validCallerMemory cm = true)
    (hChk : checkValV2 (.optionVal optV) (.option (.int w false)) = true) :
    PureStdlibResultV2 (optionIsNoneBody (.int w false))
      { args := [.optionVal optV], callerMem := cm }
      (.bool (specOptionIsNone optV)) := by
  have hInit := init_optionIsNone_uint w cm optV hCM hChk
  apply pureStdlibResultV2_of_runs hInit
  cases optV with
  | none =>
    apply runsV2_step (s' := stdlibState cm 0 1
      [.immediate none, .immediate (some (.optionVal none)),
       .immediate (some (.scalar ⟨.isize, true, 0⟩))])
    · exact stdlib_assign_local_ok rfl rfl rfl rfl rfl rfl
    apply runsV2_step (s' := stdlibState cm 1 0
      [.immediate none, .immediate (some (.optionVal none)),
       .immediate (some (.scalar ⟨.isize, true, 0⟩))])
    · exact stdlib_switchInt_scalar_ok rfl rfl rfl rfl rfl rfl
    apply runsV2_step (s' := stdlibState cm 1 1
      [.immediate (some (.bool true)), .immediate (some (.optionVal none)),
       .immediate (some (.scalar ⟨.isize, true, 0⟩))])
    · exact stdlib_assign_local_ok rfl rfl rfl rfl rfl rfl
    apply runsV2_done (out := .returned ⟨.bool true, cm⟩)
    · exact stdlib_return_ok hCM rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    · rfl
  | some v =>
    apply runsV2_step (s' := stdlibState cm 0 1
      [.immediate none, .immediate (some (.optionVal (some v))),
       .immediate (some (.scalar ⟨.isize, true, BitVec.ofNat 128 1⟩))])
    · refine stdlib_assign_local_ok rfl rfl rfl rfl ?_ rfl
      unfold writePlaceDestV2; dsimp only; rw [checkValV2_isize_one]; rfl
    apply runsV2_step (s' := stdlibState cm 2 0
      [.immediate none, .immediate (some (.optionVal (some v))),
       .immediate (some (.scalar ⟨.isize, true, BitVec.ofNat 128 1⟩))])
    · exact stdlib_switchInt_scalar_ok rfl rfl rfl rfl rfl
        (evalSwitchBranches_isize_one_ne_zero 1 2)
    apply runsV2_step (s' := stdlibState cm 2 1
      [.immediate (some (.bool false)), .immediate (some (.optionVal (some v))),
       .immediate (some (.scalar ⟨.isize, true, BitVec.ofNat 128 1⟩))])
    · exact stdlib_assign_local_ok rfl rfl rfl rfl rfl rfl
    apply runsV2_done (out := .returned ⟨.bool false, cm⟩)
    · exact stdlib_return_ok hCM rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    · rfl

private theorem init_optionUnwrapOr_uint (w : IntWidth) (cm : CallerMemory)
    (optV : Option Val) (defSv : ScalarVal)
    (hCM : validCallerMemory cm = true)
    (hChkOpt : checkValV2 (.optionVal optV) (.option (.int w false)) = true)
    (hChkDef : checkVal (.scalar defSv) (.int w false) = true) :
    initStateV2 (stdlibProg (optionUnwrapOrBody (.int w false)))
      { args := [.optionVal optV, .scalar defSv], callerMem := cm } =
    .ok (stdlibState cm 0 0
      [.immediate none, .immediate (some (.optionVal optV)),
       .immediate (some (.scalar defSv)), .immediate none]) := by
  have hRefs : refsValidInMemList (entryMemoryWithCaller cm)
      [.option (.int w false), .int w false]
      [.optionVal optV, .scalar defSv] = true := by
    cases optV with
    | none => cases w <;> rfl
    | some v =>
      let ⟨sv, hvEq, _⟩ := checkValV2_int_is_scalar hChkOpt
      subst hvEq
      cases w <;> rfl
  have hSpans : spansPairwiseDisjoint (valueAccessSpansList
      (entryMemoryWithCaller cm)
      [.option (.int w false), .int w false]
      [.optionVal optV, .scalar defSv]) = true := by
    cases optV with
    | none => cases w <;> rfl
    | some v =>
      let ⟨sv, hvEq, _⟩ := checkValV2_int_is_scalar hChkOpt
      subst hvEq
      cases w <;> rfl
  have hChkDefV2 : checkValV2 (.scalar defSv) (.int w false) = true := hChkDef
  have hChkArgs : checkArgsMatchV2 [.optionVal optV, .scalar defSv]
      [.option (.int w false), .int w false] = true := by
    unfold checkArgsMatchV2
    rw [hChkOpt]
    unfold checkArgsMatchV2
    rw [hChkDefV2]
    rfl
  exact stdlib_init_ok hCM
    (by cases w <;> rfl) (by cases w <;> rfl) (by cases w <;> rfl)
    (by cases w <;> rfl) (by cases w <;> rfl) (by cases w <;> rfl)
    (by cases w <;> rfl) hChkArgs hRefs hSpans
    (by cases w <;> rfl) (by cases w <;> rfl) (by cases w <;> rfl)

/-- `Option::<uN>::unwrap_or` executes cleanly in Profile v2, preserves caller
memory, and returns `specOptionUnwrapOr optV (.scalar defSv)`. -/
theorem optionUnwrapOr_exec_uint (w : IntWidth) (cm : CallerMemory)
    (optV : Option Val) (defSv : ScalarVal)
    (hCM : validCallerMemory cm = true)
    (hChkOpt : checkValV2 (.optionVal optV) (.option (.int w false)) = true)
    (hChkDef : checkVal (.scalar defSv) (.int w false) = true) :
    PureStdlibResultV2 (optionUnwrapOrBody (.int w false))
      { args := [.optionVal optV, .scalar defSv], callerMem := cm }
      (specOptionUnwrapOr optV (.scalar defSv)) := by
  have hInit := init_optionUnwrapOr_uint w cm optV defSv hCM hChkOpt hChkDef
  apply pureStdlibResultV2_of_runs hInit
  cases optV with
  | none =>
    apply runsV2_step (s' := stdlibState cm 0 1
      [.immediate none, .immediate (some (.optionVal none)),
       .immediate (some (.scalar defSv)),
       .immediate (some (.scalar ⟨.isize, true, 0⟩))])
    · exact stdlib_assign_local_ok rfl rfl rfl rfl rfl rfl
    apply runsV2_step (s' := stdlibState cm 2 0
      [.immediate none, .immediate (some (.optionVal none)),
       .immediate (some (.scalar defSv)),
       .immediate (some (.scalar ⟨.isize, true, 0⟩))])
    · exact stdlib_switchInt_scalar_ok rfl rfl rfl rfl rfl rfl
    apply runsV2_step (s' := stdlibState cm 2 1
      [.immediate (some (.scalar defSv)), .immediate (some (.optionVal none)),
       .immediate (some (.scalar defSv)),
       .immediate (some (.scalar ⟨.isize, true, 0⟩))])
    · refine stdlib_assign_local_ok rfl rfl rfl (by cases w <;> rfl) ?_ rfl
      unfold writePlaceDestV2
      dsimp only
      change (if !checkVal (.scalar defSv) (.int w false) = true then _ else _) = _
      rw [hChkDef]
      rfl
    apply runsV2_done (out := .returned ⟨.scalar defSv, cm⟩)
    · exact stdlib_return_ok hCM rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
        (by cases w <;> rfl)
    · rfl
  | some v =>
    let ⟨sv, hvEq, hChkSv⟩ := checkValV2_int_is_scalar hChkOpt
    subst hvEq
    apply runsV2_step (s' := stdlibState cm 0 1
      [.immediate none, .immediate (some (.optionVal (some (.scalar sv)))),
       .immediate (some (.scalar defSv)),
       .immediate (some (.scalar ⟨.isize, true, BitVec.ofNat 128 1⟩))])
    · refine stdlib_assign_local_ok rfl rfl rfl rfl ?_ rfl
      unfold writePlaceDestV2; dsimp only; rw [checkValV2_isize_one]; rfl
    apply runsV2_step (s' := stdlibState cm 1 0
      [.immediate none, .immediate (some (.optionVal (some (.scalar sv)))),
       .immediate (some (.scalar defSv)),
       .immediate (some (.scalar ⟨.isize, true, BitVec.ofNat 128 1⟩))])
    · exact stdlib_switchInt_scalar_ok rfl rfl rfl rfl rfl
        (evalSwitchBranches_isize_one 1 2)
    apply runsV2_step (s' := stdlibState cm 1 1
      [.immediate (some (.scalar sv)),
       .immediate (some (.optionVal (some (.scalar sv)))),
       .immediate (some (.scalar defSv)),
       .immediate (some (.scalar ⟨.isize, true, BitVec.ofNat 128 1⟩))])
    · refine stdlib_assign_local_ok rfl rfl rfl (by cases w <;> rfl) ?_ rfl
      unfold writePlaceDestV2
      dsimp only
      change (if !checkVal (.scalar sv) (.int w false) = true then _ else _) = _
      rw [hChkSv]
      rfl
    apply runsV2_done (out := .returned ⟨.scalar sv, cm⟩)
    · exact stdlib_return_ok hCM rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
        (by cases w <;> rfl)
    · rfl

/-- Equivalence with trusted `CoreCallOp.optionIsSome`: whenever
`loadOptionRefV2` returns `optV`, `CoreCallOp.optionIsSome` returns
`specOptionIsSome optV`. -/
theorem coreCall_optionIsSome_eq_spec {m : MemoryState} {reqMut : Mutability}
    {inner : MirTy} {p : PtrVal} {optV : Option Val}
    (hLoad : loadOptionRefV2 m reqMut inner p = .ok optV) :
    execCoreContractOpInfallible m (.optionIsSome inner)
      [(.ref reqMut (.option inner), .ptr p)] .bool =
      .ok (.bool (specOptionIsSome optV), m) := by
  unfold execCoreContractOpInfallible
  dsimp only
  rw [mirTy_beq_refl inner]
  change (if (!true || !true) = true then Except.error FaultKind.unsupported
    else match loadOptionRefV2 m reqMut inner p with
      | Except.error k => Except.error k
      | Except.ok v => Except.ok (Val.bool v.isSome, m)) = _
  rw [hLoad]
  dsimp only
  rw [← specOptionIsSome_eq_isSome optV]
  rfl

/-- Equivalence with trusted `CoreCallOp.optionIsNone`: whenever
`loadOptionRefV2` returns `optV`, `CoreCallOp.optionIsNone` returns
`specOptionIsNone optV`. -/
theorem coreCall_optionIsNone_eq_spec {m : MemoryState} {reqMut : Mutability}
    {inner : MirTy} {p : PtrVal} {optV : Option Val}
    (hLoad : loadOptionRefV2 m reqMut inner p = .ok optV) :
    execCoreContractOpInfallible m (.optionIsNone inner)
      [(.ref reqMut (.option inner), .ptr p)] .bool =
      .ok (.bool (specOptionIsNone optV), m) := by
  unfold execCoreContractOpInfallible
  dsimp only
  rw [mirTy_beq_refl inner]
  change (if (!true || !true) = true then Except.error FaultKind.unsupported
    else match loadOptionRefV2 m reqMut inner p with
      | Except.error k => Except.error k
      | Except.ok v => Except.ok (Val.bool v.isNone, m)) = _
  rw [hLoad]
  dsimp only
  rw [← specOptionIsNone_eq_isNone optV]
  rfl

end Anneal.Stdlib.Option

end
