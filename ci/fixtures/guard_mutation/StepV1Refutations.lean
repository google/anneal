-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import Init.NotationExtra
import GuardRefuteWf

/-!
# Guard Refutations for `Trusted.MirSemantics.Step.V1Core`
-/

namespace GuardMutation

open Trusted.MirAst Trusted.MirSemantics

/-- Program reading a dead `.unit` local via `Operand.copy`. Using `.unit`
ensures the weakened mutant returns a type-compatible `Val.unit` rather than
failing a downstream type check. -/
noncomputable def progCopyDeadLocal : Program :=
  mkSingleBlockProg 0 [.unit, .unit]
    [.storageLive 1, .storageDead 1, .assign ⟨0, []⟩ (.use (.copy ⟨1, []⟩))]

/-- Guard `step_copy_dead_local`: `Operand.copy` on a `.dead` local faults
with `.undefined`. -/
theorem refute_step_copy_dead_local :
    ReachesResult progCopyDeadLocal queryEmpty (.fault .undefined) ∧
    ¬ WellFormed progCopyDeadLocal queryEmpty :=
  refutes_wf_of_execFault (fuel := 3) rfl

/-- Program reading a dead `.unit` local via `Operand.move`. -/
noncomputable def progMoveDeadLocal : Program :=
  mkSingleBlockProg 0 [.unit, .unit]
    [.storageLive 1, .storageDead 1, .assign ⟨0, []⟩ (.use (.move ⟨1, []⟩))]

/-- Guard `step_move_dead_local`: `Operand.move` on a `.dead` local faults
with `.undefined`. -/
theorem refute_step_move_dead_local :
    ReachesResult progMoveDeadLocal queryEmpty (.fault .undefined) ∧
    ¬ WellFormed progMoveDeadLocal queryEmpty :=
  refutes_wf_of_execFault (fuel := 3) rfl

/-- Program moving out of `_1 : u32` and then reading `_1` again without
re-initialization. -/
noncomputable def progUseAfterMove : Program :=
  mkSingleBlockProg 1 [u32Ty, u32Ty]
    [.assign ⟨0, []⟩ (.use (.move ⟨1, []⟩)),
     .assign ⟨0, []⟩ (.use (.copy ⟨1, []⟩))]

/-- Guard `step_move_deinit_immediate`: moving out of an immediate non-ZST
local deinitializes it so a second read faults with `.undefined`. -/
theorem refute_step_move_deinit_immediate :
    ReachesResult progUseAfterMove { args := [u32Val 7] } (.fault .undefined) ∧
    ¬ WellFormed progUseAfterMove { args := [u32Val 7] } :=
  refutes_wf_of_execFault (fuel := 2) rfl

/-- Guard `step_move_deinit_indirect`: moving out of an `.indirect` non-ZST
local marks its memory bytes uninitialized so a subsequent read faults with
`.undefined`. -/
theorem refute_step_move_deinit_indirect :
    (match initState progUseAfterMove { args := [u32Val 7] } with
     | .ok s₀ =>
       match forceAllocation progUseAfterMove s₀ 1 with
       | .ok (s₁, _) =>
         match evalStep progUseAfterMove 0 s₁ with
         | .step s₂ =>
           evalStep progUseAfterMove 0 s₂ = .fault .undefined
         | _ => False
       | .error _ => False
     | .error _ => False) :=
  rfl

/-- Program applying `UnOp.not` to an uninitialized `bool` local. -/
noncomputable def progPrimUninitRead : Program :=
  mkSingleBlockProg 0 [.bool, .bool]
    [.storageLive 1, .assign ⟨0, []⟩ (.unaryOp .not (.copy ⟨1, []⟩))]

/-- Guard `step_prim_uninit_read`: `evalPrimitiveOperand` on an uninitialized
local faults with `.undefined`. -/
theorem refute_step_prim_uninit_read :
    ReachesResult progPrimUninitRead queryEmpty (.fault .undefined) ∧
    ¬ WellFormed progPrimUninitRead queryEmpty :=
  refutes_wf_of_execFault (fuel := 2) rfl

/-- Program reading `Rvalue.discriminant` of an uninitialized scalar-tagged
enum local. -/
noncomputable def progDiscrUninitEnum : Program :=
  mkSingleBlockProg 0 [u8Ty, .enum reprU8EnumTy]
    [.storageLive 1, .assign ⟨0, []⟩ (.discriminant ⟨1, []⟩)]

/-- Guard `step_discriminant_uninit_enum`: `evalDiscriminantOfVal` on an
uninitialized scalar-tagged enum faults with `.undefined`. -/
theorem refute_step_discriminant_uninit_enum :
    ReachesResult progDiscrUninitEnum queryEmpty (.fault .undefined) ∧
    ¬ WellFormed progDiscrUninitEnum queryEmpty :=
  refutes_wf_of_execFault (fuel := 2) rfl

/-- Program reading `Rvalue.discriminant` of an uninitialized `Ordering`
local. -/
noncomputable def progDiscrUninitOrdering : Program :=
  mkSingleBlockProg 0 [i8Ty, .ordering]
    [.storageLive 1, .assign ⟨0, []⟩ (.discriminant ⟨1, []⟩)]

/-- Guard `step_discriminant_uninit_ordering`: `evalOrderingDiscriminantOfVal`
on an uninitialized `Ordering` faults with `.undefined`. -/
theorem refute_step_discriminant_uninit_ordering :
    ReachesResult progDiscrUninitOrdering queryEmpty (.fault .undefined) ∧
    ¬ WellFormed progDiscrUninitOrdering queryEmpty :=
  refutes_wf_of_execFault (fuel := 2) rfl

/-- Program copying an uninitialized `bool` local into `_0 : bool`. -/
noncomputable def progUseUninitRead : Program :=
  mkSingleBlockProg 0 [.bool, .bool]
    [.storageLive 1, .assign ⟨0, []⟩ (.use (.copy ⟨1, []⟩))]

/-- Guard `step_use_uninit_read`: `evalRvalue .use` on an uninitialized local
faults with `.undefined`. -/
theorem refute_step_use_uninit_read :
    ReachesResult progUseUninitRead queryEmpty (.fault .undefined) ∧
    ¬ WellFormed progUseUninitRead queryEmpty :=
  refutes_wf_of_execFault (fuel := 2) rfl

/-- Program casting an uninitialized `u8` local to `u32`. -/
noncomputable def progCastUninitRead : Program :=
  mkSingleBlockProg 0 [u32Ty, u8Ty]
    [.storageLive 1, .assign ⟨0, []⟩ (.cast .intToInt (.copy ⟨1, []⟩) u32Ty)]

/-- Guard `step_cast_uninit_read`: `evalRvalue (.cast .intToInt)` on an
uninitialized source local faults with `.undefined`. -/
theorem refute_step_cast_uninit_read :
    ReachesResult progCastUninitRead queryEmpty (.fault .undefined) ∧
    ¬ WellFormed progCastUninitRead queryEmpty :=
  refutes_wf_of_execFault (fuel := 2) rfl

/-- Program reading `Rvalue.discriminant` from a `.dead` `Ordering` local. -/
noncomputable def progDiscrDeadLocal : Program :=
  mkSingleBlockProg 0 [i8Ty, .ordering]
    [.storageLive 1, .storageDead 1, .assign ⟨0, []⟩ (.discriminant ⟨1, []⟩)]

/-- Guard `step_discriminant_dead_local`: `evalRvalue .discriminant` on a
`.dead` local faults with `.undefined`. -/
theorem refute_step_discriminant_dead_local :
    ReachesResult progDiscrDeadLocal queryEmpty (.fault .undefined) ∧
    ¬ WellFormed progDiscrDeadLocal queryEmpty :=
  refutes_wf_of_execFault (fuel := 3) rfl

/-- Program writing a constant into a `.dead` local. -/
noncomputable def progWriteDeadLocal : Program :=
  mkSingleBlockProg 0 [.unit, u32Ty]
    [.storageLive 1, .storageDead 1,
     .assign ⟨1, []⟩ (.use (.constant ⟨u32Ty, .scalar (BitVec.ofNat 128 1)⟩))]

/-- Guard `step_write_dead_local`: `writePlace` on a `.dead` destination local
faults with `.undefined`. -/
theorem refute_step_write_dead_local :
    ReachesResult progWriteDeadLocal queryEmpty (.fault .undefined) ∧
    ¬ WellFormed progWriteDeadLocal queryEmpty :=
  refutes_wf_of_execFault (fuel := 3) rfl

/-- Program returning immediately with an uninitialized `_0 : u32`. -/
noncomputable def progReturnUninit : Program :=
  mkSingleBlockProg 0 [u32Ty] [] .return_

/-- Guard `step_return_uninit_or_dead`: `TerminatorKind.return_` with an
uninitialized immediate `_0` faults with `.undefined`. -/
theorem refute_step_return_uninit_or_dead :
    ReachesResult progReturnUninit queryEmpty (.fault .undefined) ∧
    ¬ WellFormed progReturnUninit queryEmpty :=
  refutes_wf_of_execFault (fuel := 1) rfl

/-- Guard `step_return_indirect_uninit`: `TerminatorKind.return_` with an
uninitialized `.indirect` `_0` faults with `.undefined`. -/
theorem refute_step_return_indirect_uninit :
    (match initState progReturnUninit queryEmpty with
     | .ok s₀ =>
       match forceAllocation progReturnUninit s₀ 0 with
       | .ok (s₁, _) =>
         evalStep progReturnUninit 0 s₁ = .fault .undefined
       | .error _ => False
     | .error _ => False) :=
  rfl

/-- Program executing `TerminatorKind.unreachable`. -/
noncomputable def progUnreachable : Program :=
  mkSingleBlockProg 0 [.unit] [] .unreachable

/-- Guard `step_unreachable_terminator`: `TerminatorKind.unreachable` faults
with `.undefined`. -/
theorem refute_step_unreachable_terminator :
    ReachesResult progUnreachable queryEmpty (.fault .undefined) ∧
    ¬ WellFormed progUnreachable queryEmpty :=
  refutes_wf_of_execFault (fuel := 1) rfl

/-- Guard `step_assert_optional_overflow_unsupported`: under `--panic abort`
and without `overflowChecks`, optional overflow checks (`.overflow .add` and
`.overflowNeg`) stay `.fault .unsupported` rather than aborting cleanly,
because codegen elides them when overflow checks are off. -/
theorem refute_step_assert_optional_overflow_unsupported :
    evalAssertFailure (.overflow .add) .abort .unreachable
        queryEmpty.callerMem false = .fault .unsupported ∧
      evalAssertFailure .overflowNeg .abort .unreachable
        queryEmpty.callerMem false = .fault .unsupported :=
  ⟨rfl, rfl⟩

/-- Guard `step_assert_checked_overflow_local_handler_unsupported`: with
`overflowChecks` but a crate-local `#[panic_handler]`, a failed checked overflow
assertion stays `.fault .unsupported` even under `--panic abort`. -/
theorem refute_step_assert_checked_overflow_local_handler_unsupported :
    evalAssertFailure (.overflow .add) .abort .unreachable
        queryEmpty.callerMem true true = .fault .unsupported ∧
      evalAssertFailure .overflowNeg .abort .unreachable
        queryEmpty.callerMem true true = .fault .unsupported :=
  ⟨rfl, rfl⟩

/-- Guard `step_assert_local_panic_handler_unsupported`: when a crate defines a
crate-local `#[panic_handler]` (`hasLocalPanicHandler = true`), failing safe
assertions stay `.fault .unsupported` even under `--panic abort`. -/
theorem refute_step_assert_local_panic_handler_unsupported :
    evalAssertFailure .divByZero .abort .unreachable
        queryEmpty.callerMem true = .fault .unsupported ∧
      evalAssertFailure .boundsCheck .abort .continue_
        queryEmpty.callerMem true = .fault .unsupported :=
  ⟨rfl, rfl⟩

/-- Profile v2 program under `--panic abort` whose `.nullPtrDeref` assertion
fails despite no local panic handler. -/
noncomputable def progAssertNullDerefV2 : Program := {
  scope := .unit
  pointerWidthBits := 64
  mirProfileVersion := 2
  panicStrategy := .abort
  hasLocalPanicHandler := false
  bodies := [{
    argumentCount := 0
    locals := [.unit]
    basicBlocks := [{
      statements := []
      terminator :=
        .assert (.constant ⟨.bool, .scalar (BitVec.ofNat 128 0)⟩) true
          .nullPtrDeref 0 .unreachable
    }]
    isUnsafe := false
    identity := "guard_mutation::assert_null_deref_v2"
  }]
}

/-- Guard `step_assert_ptr_deref_undefined`: `.nullPtrDeref` and
`.misalignedPtrDeref` assertions fail closed with `.unsupported` (never
`.undefined`), even under `--panic abort` with no crate-local panic handler. -/
theorem refute_step_assert_ptr_deref_undefined :
    evalAssertFailure .nullPtrDeref .abort .unreachable
        queryEmpty.callerMem false = .fault .unsupported ∧
      evalAssertFailure .misalignedPtrDeref .abort .unreachable
          queryEmpty.callerMem false = .fault .unsupported ∧
      ReachesResultV2 progAssertNullDerefV2 queryEmpty (.fault .unsupported) ∧
      ¬ WellFormedV2 progAssertNullDerefV2 queryEmpty := by
  have hReach :
      ReachesResultV2 progAssertNullDerefV2 queryEmpty (.fault .unsupported) :=
    ⟨_, ReachesV2.refl _, ⟨0, rfl, rfl⟩⟩
  exact ⟨rfl, rfl, hReach, fun hWf => hWf.2 .unsupported hReach⟩

/-- Two-block Profile v1 program executing `TerminatorKind.assert`
on `_1 : bool` with `expected = true`, `msg = .divByZero`, and target
block `1` (which returns `_0 : ()`). -/
noncomputable def progAssertFailedV1 : Program := {
  scope := .unit
  pointerWidthBits := 64
  mirProfileVersion := 1
  bodies := [{
    argumentCount := 1
    locals := [.unit, .bool]
    basicBlocks := [
      { statements := []
        terminator :=
          .assert (.copy ⟨1, []⟩) true .divByZero 1 .continue_ },
      { statements := []
        terminator := .return_ }
    ]
  }]
}

/-- Guard `step_assert_v1_failure_faults`: a failing Profile v1
`TerminatorKind.assert` (`b != expected`) faults rather than jumping to
`target`. -/
theorem refute_step_assert_v1_failure_faults :
    ReachesResult progAssertFailedV1 { args := [.bool false] }
        (.fault .unsupported) ∧
    ¬ WellFormed progAssertFailedV1 { args := [.bool false] } :=
  refutes_wf_of_execFault (fuel := 1) rfl

/-- Guard `step_assert_v1_non_bool_unsupported`: Profile v1 `evalTerminator`
refuses non-`.bool` `.assert` condition operands as `.fault .unsupported`. -/
theorem refute_step_assert_v1_non_bool_unsupported :
    let body : Body := {
      argumentCount := 1
      locals := [.unit, u8Ty]
      basicBlocks := []
    }
    let bb : BasicBlock := {
      statements := []
      terminator := .assert (.copy ⟨1, []⟩) true .divByZero 1 .continue_
    }
    let frame : FrameState := {
      defId := 0
      blockIdx := 0
      stmtIdx := 0
      locals := [.immediate (some .unit),
        .immediate (some (scalarNatVal .i8 false 2))]
    }
    (match evalTerminator body bb frame emptyMemory { allocations := [] } with
     | .fault .unsupported => True
     | _ => False) :=
  trivial

/-- Guard `step_v2_core_panic_local_handler_unsupported`: diverging
`core::panicking::*` calls stay `.fault .unsupported` when
`hasLocalPanicHandler = true`, even under `--panic abort`. -/
theorem refute_step_v2_core_panic_local_handler_unsupported :
    evalCorePanicAbort .abort .unreachable queryEmpty.callerMem true =
      .fault .unsupported ∧
    evalCorePanicAbort .abort .continue_ queryEmpty.callerMem true =
      .fault .unsupported :=
  ⟨rfl, rfl⟩

/-- Guard `step_v2_core_panic_unwind_unsupported`: diverging
`core::panicking::*` calls stay `.fault .unsupported` under `--panic unwind`. -/
theorem refute_step_v2_core_panic_unwind_unsupported :
    evalCorePanicAbort .unwind .continue_ queryEmpty.callerMem false =
      .fault .unsupported ∧
    evalCorePanicAbort .unwind .unreachable queryEmpty.callerMem false =
      .fault .unsupported :=
  ⟨rfl, rfl⟩

/-- Program copying from a projected place `_1.0`. -/
noncomputable def progCopyProjected : Program :=
  mkSingleBlockProg 1 [u32Ty, u32Ty]
    [.assign ⟨0, []⟩ (.use (.copy ⟨1, [.field 0 u32Ty]⟩))]

/-- Guard `step_copy_imm_reject_projection`: `Operand.copy` on an immediate
local with a non-empty projection faults with `.unsupported`. -/
theorem refute_step_copy_imm_reject_projection :
    ReachesResult progCopyProjected { args := [u32Val 7] }
      (.fault .unsupported) ∧
    ¬ WellFormed progCopyProjected { args := [u32Val 7] } :=
  refutes_wf_of_execFault (fuel := 1) rfl

/-- Guard `step_copy_indirect_reject_projection`: `Operand.copy` on an
`.indirect` local with a non-empty projection faults with `.unsupported`. -/
theorem refute_step_copy_indirect_reject_projection :
    (match initState progCopyProjected { args := [u32Val 7] } with
     | .ok s₀ =>
       match forceAllocation progCopyProjected s₀ 1 with
       | .ok (s₁, _) =>
         evalStep progCopyProjected 0 s₁ = .fault .unsupported
       | .error _ => False
     | .error _ => False) :=
  rfl

/-- Program copying `_1 : bool` into `_0 : u32` (type mismatch), used to test
that `evalOperandToSlot`'s static `tyOk` check precedes indirect byte decoding.
-/
noncomputable def progCopyBoolToU32 : Program :=
  mkSingleBlockProg 1 [u32Ty, .bool]
    [.assign ⟨0, []⟩ (.use (.copy ⟨1, []⟩))]

/-- Guard `step_copy_indirect_tyok_before_load`: copying an `.indirect` `bool`
local whose memory holds invalid byte `2` into a `u32` destination faults
`.unsupported` (static type check) rather than `.undefined` (byte decode). -/
theorem refute_step_copy_indirect_tyok_before_load :
    (match initState progCopyBoolToU32 { args := [.bool false] } with
     | .ok s₀ =>
       match forceAllocation progCopyBoolToU32 s₀ 1 with
       | .ok (s₁, mplace) =>
         match writeBytes s₁.mem mplace 0 [.init 2 none] with
         | .ok memBad =>
           evalStep progCopyBoolToU32 0 { s₁ with mem := memBad } =
             .fault .unsupported
         | .error _ => False
       | .error _ => False
     | .error _ => False) :=
  rfl

/-- Program moving from a projected place `_1.0`. -/
noncomputable def progMoveProjected : Program :=
  mkSingleBlockProg 1 [u32Ty, u32Ty]
    [.assign ⟨0, []⟩ (.use (.move ⟨1, [.field 0 u32Ty]⟩))]

/-- Guard `step_move_imm_reject_projection`: `Operand.move` on an immediate
local with a non-empty projection faults with `.unsupported`. -/
theorem refute_step_move_imm_reject_projection :
    ReachesResult progMoveProjected { args := [u32Val 7] }
      (.fault .unsupported) ∧
    ¬ WellFormed progMoveProjected { args := [u32Val 7] } :=
  refutes_wf_of_execFault (fuel := 1) rfl

/-- Guard `step_move_indirect_reject_projection`: `Operand.move` on an
`.indirect` local with a non-empty projection faults with `.unsupported`. -/
theorem refute_step_move_indirect_reject_projection :
    (match initState progMoveProjected { args := [u32Val 7] } with
     | .ok s₀ =>
       match forceAllocation progMoveProjected s₀ 1 with
       | .ok (s₁, _) =>
         evalStep progMoveProjected 0 s₁ = .fault .unsupported
       | .error _ => False
     | .error _ => False) :=
  rfl

/-- Program moving `_1 : bool` into `_0 : u32` (type mismatch). -/
noncomputable def progMoveBoolToU32 : Program :=
  mkSingleBlockProg 1 [u32Ty, .bool]
    [.assign ⟨0, []⟩ (.use (.move ⟨1, []⟩))]

/-- Guard `step_move_indirect_tyok_before_load`: moving an `.indirect` `bool`
local whose memory holds invalid byte `2` into a `u32` destination faults
`.unsupported` (static type check) rather than `.undefined` (byte decode). -/
theorem refute_step_move_indirect_tyok_before_load :
    (match initState progMoveBoolToU32 { args := [.bool false] } with
     | .ok s₀ =>
       match forceAllocation progMoveBoolToU32 s₀ 1 with
       | .ok (s₁, mplace) =>
         match writeBytes s₁.mem mplace 0 [.init 2 none] with
         | .ok memBad =>
           evalStep progMoveBoolToU32 0 { s₁ with mem := memBad } =
             .fault .unsupported
         | .error _ => False
       | .error _ => False
     | .error _ => False) :=
  rfl

/-- Program executing `switchInt` on a non-primitive-readable `.ordering`
local with an empty branch table (jumping to `bb1` return if not rejected). -/
noncomputable def progSwitchOrderingEmpty : Program where
  scope := .unit
  pointerWidthBits := 64
  mirProfileVersion := 1
  bodies := [{
    argumentCount := 1
    locals := [.unit, .ordering]
    basicBlocks := [
      { statements := []
        terminator := .switchInt (.copy ⟨1, []⟩) ⟨[], 1⟩ },
      { statements := []
        terminator := .return_ }
    ]
  }]

/-- Guard `step_prim_operand_requires_primitive_ty`: `evalPrimitiveOperand`
rejects non-primitive-readable `.ordering` in `switchInt` with `.unsupported`.
-/
theorem refute_step_prim_operand_requires_primitive_ty :
    ReachesResult progSwitchOrderingEmpty { args := [.ordering .equal] }
      (.fault .unsupported) ∧
    ¬ WellFormed progSwitchOrderingEmpty { args := [.ordering .equal] } :=
  refutes_wf_of_execFault (fuel := 1) rfl

/-- Program copying an uninitialized `u8` local `_1` into `_0 : u32`. -/
noncomputable def progUseUninitTypeMismatch : Program :=
  mkSingleBlockProg 0 [u32Ty, u8Ty]
    [.storageLive 1, .assign ⟨0, []⟩ (.use (.copy ⟨1, []⟩))]

/-- Guard `step_use_type_mismatch`: `evalRvalue .use` rejects mismatched
source/destination types (`u8` into `u32`) with `.unsupported` before
uninitialized `.undefined`. -/
theorem refute_step_use_type_mismatch :
    ReachesResult progUseUninitTypeMismatch queryEmpty (.fault .unsupported) ∧
    ¬ WellFormed progUseUninitTypeMismatch queryEmpty :=
  refutes_wf_of_execFault (fuel := 2) rfl

/-- Program casting an uninitialized `.ordering` local `_1` to `u8` via
`CastKind.intToInt`. -/
noncomputable def progCastNonIntLikeSrc : Program :=
  mkSingleBlockProg 0 [u8Ty, .ordering]
    [.storageLive 1, .assign ⟨0, []⟩ (.cast .intToInt (.copy ⟨1, []⟩) u8Ty)]

/-- Guard `step_cast_requires_intlike_src`: `evalRvalue (.cast .intToInt)`
rejects non-integer-like `.ordering` source with `.unsupported` before
uninitialized `.undefined`. -/
theorem refute_step_cast_requires_intlike_src :
    ReachesResult progCastNonIntLikeSrc queryEmpty (.fault .unsupported) ∧
    ¬ WellFormed progCastNonIntLikeSrc queryEmpty :=
  refutes_wf_of_execFault (fuel := 2) rfl

/-- Program reading `Rvalue.discriminant` on a projected enum place `_1.0`. -/
noncomputable def progDiscrProjected : Program :=
  mkSingleBlockProg 1 [u8Ty, .enum reprU8EnumTy]
    [.assign ⟨0, []⟩ (.discriminant ⟨1, [.field 0 u8Ty]⟩)]

/-- Guard `step_discriminant_imm_reject_projection`: `evalRvalue .discriminant`
rejects a projected immediate place with `.unsupported`. -/
theorem refute_step_discriminant_imm_reject_projection :
    ReachesResult progDiscrProjected { args := [.enumVal reprU8EnumTy 0] }
      (.fault .unsupported) ∧
    ¬ WellFormed progDiscrProjected { args := [.enumVal reprU8EnumTy 0] } :=
  refutes_wf_of_execFault (fuel := 1) rfl

/-- Guard `step_discriminant_indirect_reject_projection`:
`evalRvalue .discriminant` rejects a projected `.indirect` place with
`.unsupported`. -/
theorem refute_step_discriminant_indirect_reject_projection :
    (match initState progDiscrProjected { args := [.enumVal reprU8EnumTy 0] } with
     | .ok s₀ =>
       match forceAllocation progDiscrProjected s₀ 1 with
       | .ok (s₁, _) =>
         evalStep progDiscrProjected 0 s₁ = .fault .unsupported
       | .error _ => False
     | .error _ => False) :=
  rfl

/-- Program assigning the `.bool` result of `BinOp.eq` into a `u8` destination
`_0`. -/
noncomputable def progWritePlaceTypeMismatch : Program :=
  mkSingleBlockProg 2 [u8Ty, u32Ty, u32Ty]
    [.assign ⟨0, []⟩ (.binaryOp .eq (.copy ⟨1, []⟩) (.copy ⟨2, []⟩))]

/-- Guard `step_write_place_check_val`: `writePlace` rejects writing a `.bool`
value into a `u8` destination with `.unsupported`. -/
theorem refute_step_write_place_check_val :
    ReachesResult progWritePlaceTypeMismatch { args := [u32Val 1, u32Val 1] }
      (.fault .unsupported) ∧
    ¬ WellFormed progWritePlaceTypeMismatch { args := [u32Val 1, u32Val 1] } :=
  refutes_wf_of_execFault (fuel := 1) rfl

/-- Program executing `StorageDead 1` on a `u32` parameter `_1`. -/
noncomputable def progStorageDeadArg : Program :=
  mkSingleBlockProg 1 [.unit, u32Ty] [.storageDead 1] .return_

/-- Guard `step_deallocate_local_indirect`: `deallocateLocal` deallocates the
stack allocation of an `.indirect` local on `StorageDead`, so reading its old
`MemPlace` faults with `.undefined`. -/
theorem refute_step_deallocate_local_indirect :
    (match initState progStorageDeadArg { args := [u32Val 7] } with
     | .ok s₀ =>
       match forceAllocation progStorageDeadArg s₀ 1 with
       | .ok (s₁, mplace) =>
         match evalStep progStorageDeadArg 0 s₁ with
         | .step s₂ =>
           readBytes s₂.mem mplace 4 2 = .error .undefined
         | _ => False
       | .error _ => False
     | .error _ => False) :=
  rfl

/-- Program re-executing `StorageLive 1` on an already-initialized `u32`
parameter `_1` and then reading `_1`. -/
noncomputable def progStorageLiveReinit : Program :=
  mkSingleBlockProg 1 [u32Ty, u32Ty]
    [.storageLive 1, .assign ⟨0, []⟩ (.use (.copy ⟨1, []⟩))]

/-- Guard `step_storage_live_reinits_local`: `StorageLive` resets an
already-live non-ZST local to uninitialized so reading it faults `.undefined`.
-/
theorem refute_step_storage_live_reinits_local :
    ReachesResult progStorageLiveReinit { args := [u32Val 7] }
      (.fault .undefined) ∧
    ¬ WellFormed progStorageLiveReinit { args := [u32Val 7] } :=
  refutes_wf_of_execFault (fuel := 2) rfl

/-- Program executing `StorageDead 0; StorageLive 0; _0 = 7u8; return` on the
return place `_0` (accepted if `StorageDead 0` is not refused). -/
noncomputable def progStorageDeadRet : Program :=
  mkSingleBlockProg 0 [u8Ty]
    [.storageDead 0, .storageLive 0,
     .assign ⟨0, []⟩ (.use (.constant ⟨u8Ty, .scalar (BitVec.ofNat 128 7)⟩))]
    .return_

/-- Guard `step_storage_dead_return_place`: `StorageDead 0` faults with
`.unsupported` even when followed by `StorageLive 0` and initialization. -/
theorem refute_step_storage_dead_return_place :
    ReachesResult progStorageDeadRet queryEmpty (.fault .unsupported) ∧
    ¬ WellFormed progStorageDeadRet queryEmpty :=
  refutes_wf_of_execFault (fuel := 1) rfl

/-- Program writing to a projected destination place `_0.0`. -/
noncomputable def progAssignDstProjected : Program :=
  mkSingleBlockProg 1 [u32Ty, u32Ty]
    [.assign ⟨0, [.field 0 u32Ty]⟩ (.use (.copy ⟨1, []⟩))]

/-- Guard `step_assign_reject_dst_projection`: `evalStatement .assign` rejects
a non-empty destination projection with `.unsupported`. -/
theorem refute_step_assign_reject_dst_projection :
    ReachesResult progAssignDstProjected { args := [u32Val 7] }
      (.fault .unsupported) ∧
    ¬ WellFormed progAssignDstProjected { args := [u32Val 7] } :=
  refutes_wf_of_execFault (fuel := 1) rfl

/-- Program executing `StatementKind.unsupported`. -/
noncomputable def progUnsupportedStmt : Program :=
  mkSingleBlockProg 0 [.unit] [.unsupported] .return_

/-- Guard `step_statement_unsupported_faults`: `StatementKind.unsupported`
faults with `.unsupported`. -/
theorem refute_step_statement_unsupported_faults :
    ReachesResult progUnsupportedStmt queryEmpty (.fault .unsupported) ∧
    ¬ WellFormed progUnsupportedStmt queryEmpty :=
  refutes_wf_of_execFault (fuel := 1) rfl

/-- Program executing `switchInt` on `u8` with an overflowing case `256`. -/
noncomputable def progSwitchIntOverflow : Program where
  scope := .unit
  pointerWidthBits := 64
  mirProfileVersion := 1
  bodies := [{
    argumentCount := 1
    locals := [.unit, u8Ty]
    basicBlocks := [
      { statements := []
        terminator := .switchInt (.copy ⟨1, []⟩)
          ⟨[(BitVec.ofNat 128 256, 1)], 1⟩ },
      { statements := []
        terminator := .return_ }
    ]
  }]

/-- Guard `step_switch_int_case_overflow`: `evalSwitchBranches` rejects a `u8`
case value `256` overflowing 8 bits with `.unsupported`. -/
theorem refute_step_switch_int_case_overflow :
    ReachesResult progSwitchIntOverflow { args := [u8Val 0] }
      (.fault .unsupported) ∧
    ¬ WellFormed progSwitchIntOverflow { args := [u8Val 0] } :=
  refutes_wf_of_execFault (fuel := 1) rfl

/-- Program executing `switchInt` on `bool` with invalid case `2`. -/
noncomputable def progSwitchBoolInvalidCase : Program where
  scope := .unit
  pointerWidthBits := 64
  mirProfileVersion := 1
  bodies := [{
    argumentCount := 1
    locals := [.unit, .bool]
    basicBlocks := [
      { statements := []
        terminator := .switchInt (.copy ⟨1, []⟩)
          ⟨[(BitVec.ofNat 128 2, 1)], 1⟩ },
      { statements := []
        terminator := .return_ }
    ]
  }]

/-- Guard `step_switch_bool_invalid_case`: `evalBoolSwitchBranches` propagates
invalid bool case `2` as `.fault .undefined` rather than falling through. -/
theorem refute_step_switch_bool_invalid_case :
    ReachesResult progSwitchBoolInvalidCase { args := [.bool false] }
      (.fault .undefined) ∧
    ¬ WellFormed progSwitchBoolInvalidCase { args := [.bool false] } :=
  refutes_wf_of_execFault (fuel := 1) rfl

/-- Program executing `switchInt` on `char` with surrogate case `0xD800`. -/
noncomputable def progSwitchCharInvalidCase : Program where
  scope := .unit
  pointerWidthBits := 64
  mirProfileVersion := 1
  bodies := [{
    argumentCount := 1
    locals := [.unit, .char]
    basicBlocks := [
      { statements := []
        terminator := .switchInt (.copy ⟨1, []⟩)
          ⟨[(BitVec.ofNat 128 0xd800, 1)], 1⟩ },
      { statements := []
        terminator := .return_ }
    ]
  }]

/-- Guard `step_switch_char_invalid_case`: `evalCharSwitchBranches` propagates
surrogate char case `0xD800` as `.fault .undefined` rather than falling
through. -/
theorem refute_step_switch_char_invalid_case :
    ReachesResult progSwitchCharInvalidCase { args := [.char 'a'] }
      (.fault .undefined) ∧
    ¬ WellFormed progSwitchCharInvalidCase { args := [.char 'a'] } :=
  refutes_wf_of_execFault (fuel := 1) rfl

/-- Program whose `bb0` is a cleanup unwind block (`cleanup := true`) with a
`TerminatorKind.return_` terminator. -/
noncomputable def progReturnInCleanupBlock : Program where
  scope := .unit
  pointerWidthBits := 64
  mirProfileVersion := 1
  bodies := [{
    argumentCount := 0
    locals := [.unit]
    basicBlocks := [{ statements := [], terminator := .return_, cleanup := true }]
  }]

/-- Guard `step_return_in_cleanup_block`: returning from a `cleanup := true`
basic block faults with `.unsupported`. -/
theorem refute_step_return_in_cleanup_block :
    ReachesResult progReturnInCleanupBlock queryEmpty (.fault .unsupported) ∧
    ¬ WellFormed progReturnInCleanupBlock queryEmpty :=
  refutes_wf_of_execFault (fuel := 1) rfl

/-- Program executing `switchInt` on an overflow pair `(u32, bool)` with a
non-empty branch list. -/
noncomputable def progSwitchOverflowPairBranches : Program where
  scope := .unit
  pointerWidthBits := 64
  mirProfileVersion := 1
  bodies := [{
    argumentCount := 1
    locals := [.unit, .tuple [u32Ty, .bool]]
    basicBlocks := [
      { statements := []
        terminator := .switchInt (.copy ⟨1, []⟩)
          ⟨[(BitVec.ofNat 128 0, 1)], 1⟩ },
      { statements := []
        terminator := .return_ }
    ]
  }]

/-- Guard `step_switch_overflow_pair_nonempty_branches`: `switchInt` on an
overflow pair with non-empty branches faults with `.unsupported`. -/
theorem refute_step_switch_overflow_pair_nonempty_branches :
    ReachesResult progSwitchOverflowPairBranches
      { args := [.tuple [u32Val 0, .bool false]] } (.fault .unsupported) ∧
    ¬ WellFormed progSwitchOverflowPairBranches
      { args := [.tuple [u32Val 0, .bool false]] } :=
  refutes_wf_of_execFault (fuel := 1) rfl

/-- Guard `step_unsupported_terminators_fault`: `.unwindResume`, `.coreCall`,
`.call`, and `.unsupported` terminators all fault with `.unsupported`. -/
theorem refute_step_unsupported_terminators_fault :
    (ReachesResult (mkSingleBlockProg 0 [.unit] [] .unwindResume) queryEmpty
      (.fault .unsupported) ∧
     ¬ WellFormed (mkSingleBlockProg 0 [.unit] [] .unwindResume) queryEmpty) ∧
    (ReachesResult
      (mkSingleBlockProg 0 [.unit] []
        (.coreCall .sliceLen [] ⟨0, []⟩ none .continue_))
      queryEmpty (.fault .unsupported) ∧
     ¬ WellFormed
      (mkSingleBlockProg 0 [.unit] []
        (.coreCall .sliceLen [] ⟨0, []⟩ none .continue_))
      queryEmpty) ∧
    (ReachesResult
      (mkSingleBlockProg 0 [.unit] [] (.call 0 [] ⟨0, []⟩ none .continue_))
      queryEmpty (.fault .unsupported) ∧
     ¬ WellFormed
      (mkSingleBlockProg 0 [.unit] [] (.call 0 [] ⟨0, []⟩ none .continue_))
      queryEmpty) ∧
    (ReachesResult (mkSingleBlockProg 0 [.unit] [] .unsupported) queryEmpty
      (.fault .unsupported) ∧
     ¬ WellFormed (mkSingleBlockProg 0 [.unit] [] .unsupported) queryEmpty) :=
  ⟨refutes_wf_of_execFault (fuel := 1) rfl,
   refutes_wf_of_execFault (fuel := 1) rfl,
   refutes_wf_of_execFault (fuel := 1) rfl,
   refutes_wf_of_execFault (fuel := 1) rfl⟩

/-- Program reading an out-of-bounds local `_7` via `Operand.copy`. -/
noncomputable def progOperandCopyOob : Program :=
  mkSingleBlockProg 0 [.unit] [.assign ⟨0, []⟩ (.use (.copy ⟨7, []⟩))]

/-- Guard `step_operand_copy_oob_local`: `evalOperandToSlot` `.copy` catch-all
rejects an out-of-bounds local index with `.unsupported`. -/
theorem refute_step_operand_copy_oob_local :
    ReachesResult progOperandCopyOob queryEmpty (.fault .unsupported) ∧
    ¬ WellFormed progOperandCopyOob queryEmpty :=
  refutes_wf_of_execFault (fuel := 1) rfl

/-- Program reading an out-of-bounds local `_7` via `Operand.move`. -/
noncomputable def progOperandMoveOob : Program :=
  mkSingleBlockProg 0 [.unit] [.assign ⟨0, []⟩ (.use (.move ⟨7, []⟩))]

/-- Guard `step_operand_move_oob_local`: `evalOperandToSlot` `.move` catch-all
rejects an out-of-bounds local index with `.unsupported`. -/
theorem refute_step_operand_move_oob_local :
    ReachesResult progOperandMoveOob queryEmpty (.fault .unsupported) ∧
    ¬ WellFormed progOperandMoveOob queryEmpty :=
  refutes_wf_of_execFault (fuel := 1) rfl

/-- Program computing `Rvalue.discriminant` on a non-enum `u32` local `_1`. -/
noncomputable def progDiscrNonEnumSrc : Program :=
  mkSingleBlockProg 1 [u8Ty, u32Ty] [.assign ⟨0, []⟩ (.discriminant ⟨1, []⟩)]

/-- Guard `step_discriminant_non_enum_src`: `evalRvalue .discriminant` rejects
non-enum, non-`Ordering` source locals (`u32`) with `.unsupported`. -/
theorem refute_step_discriminant_non_enum_src :
    ReachesResult progDiscrNonEnumSrc { args := [u32Val 5] }
      (.fault .unsupported) ∧
    ¬ WellFormed progDiscrNonEnumSrc { args := [u32Val 5] } :=
  refutes_wf_of_execFault (fuel := 1) rfl

/-- Guard `step_rvalue_catchall_unsupported`: `evalRvalue` catch-all rejects
unmodeled `.ref`, `.addressOf`, `.cast .unsupported`, and `.unsupported`
rvalues with `.unsupported`. -/
theorem refute_step_rvalue_catchall_unsupported :
    (ReachesResult
      (mkSingleBlockProg 0 [.unit] [.assign ⟨0, []⟩ (.ref .shared ⟨0, []⟩)])
      queryEmpty (.fault .unsupported) ∧
     ¬ WellFormed
      (mkSingleBlockProg 0 [.unit] [.assign ⟨0, []⟩ (.ref .shared ⟨0, []⟩)])
      queryEmpty) ∧
    (ReachesResult
      (mkSingleBlockProg 0 [.unit] [.assign ⟨0, []⟩ (.addressOf .mut ⟨0, []⟩)])
      queryEmpty (.fault .unsupported) ∧
     ¬ WellFormed
      (mkSingleBlockProg 0 [.unit] [.assign ⟨0, []⟩ (.addressOf .mut ⟨0, []⟩)])
      queryEmpty) ∧
    (ReachesResult
      (mkSingleBlockProg 0 [.unit]
        [.assign ⟨0, []⟩
          (.cast .unsupported
            (.constant ⟨u8Ty, .scalar (BitVec.ofNat 128 1)⟩) .unit)])
      queryEmpty (.fault .unsupported) ∧
     ¬ WellFormed
      (mkSingleBlockProg 0 [.unit]
        [.assign ⟨0, []⟩
          (.cast .unsupported
            (.constant ⟨u8Ty, .scalar (BitVec.ofNat 128 1)⟩) .unit)])
      queryEmpty) ∧
    (ReachesResult
      (mkSingleBlockProg 0 [.unit] [.assign ⟨0, []⟩ .unsupported])
      queryEmpty (.fault .unsupported) ∧
     ¬ WellFormed
      (mkSingleBlockProg 0 [.unit] [.assign ⟨0, []⟩ .unsupported])
      queryEmpty) :=
  ⟨refutes_wf_of_execFault (fuel := 1) rfl,
   refutes_wf_of_execFault (fuel := 1) rfl,
   refutes_wf_of_execFault (fuel := 1) rfl,
   refutes_wf_of_execFault (fuel := 1) rfl⟩

/-- Program assigning to an out-of-bounds destination local `_9`. -/
noncomputable def progAssignOobDst : Program :=
  mkSingleBlockProg 0 [.unit]
    [.assign ⟨9, []⟩ (.use (.constant ⟨u8Ty, .scalar (BitVec.ofNat 128 1)⟩))]

/-- Guard `step_assign_oob_dst`: `evalStatement .assign` rejects an
out-of-bounds `dst.localId` (`none`) with `.unsupported`. -/
theorem refute_step_assign_oob_dst :
    ReachesResult progAssignOobDst queryEmpty (.fault .unsupported) ∧
    ¬ WellFormed progAssignOobDst queryEmpty :=
  refutes_wf_of_execFault (fuel := 1) rfl

/-- A `u16` value. -/
noncomputable def seU16 (n : Nat) : Val := .scalar ⟨.i16, false, BitVec.ofNat 128 n⟩

/-- A `u32` value. -/
noncomputable def seU32 (n : Nat) : Val := .scalar ⟨.i32, false, BitVec.ofNat 128 n⟩

/-- `enum E { A(u32), B(u16), C(u32) }` with a direct `u16` tag at 0. -/
noncomputable def seETy : MirTy :=
  .adtEnum ⟨1, 8, 2, .isize, true, [0, 1, 2], 0, .i16, false, 0, 2, .direct⟩
    [.struct_ ⟨11, 8, 2, [4]⟩ [.int .i32 false],
     .struct_ ⟨12, 8, 2, [2]⟩ [.int .i16 false],
     .struct_ ⟨13, 8, 2, [4]⟩ [.int .i32 false]]

/-- The live allocation `aid`, aligned to `2^align`, holding `v : ty`. -/
private noncomputable def dcAlloc (aid : AllocId) (align : Nat) (ty : MirTy)
    (v : Val) : Allocation := {
  allocId := aid
  alignLog2 := align
  mutability := .mut
  bytes :=
    match encodeValV2 profileV2TargetEndian ty v with
    | .ok bs => bs
    | .error _ => []
}

/-- Allocation 1 holds `E::B(4)`, aligned to 4. -/
noncomputable def seMem : MemoryState := {
  allocations := [dcAlloc 1 2 seETy (.adtVal 1 (.tuple [seU16 4]))]
  nextAllocId := 2
}

/-- The local types `[isize, E, &E]`. -/
noncomputable def seTys : List MirTy :=
  [.int .isize true, seETy, .ref .shared seETy]

/-- Locals whose `_1 : E` holds `v` and whose `_2 : &E` points at
allocation 1. -/
noncomputable def seLocals (v : Option Val) : List LocalSlot :=
  [.immediate none, .immediate v, .immediate (some (.ptr ⟨some 1, 0, .isize⟩))]

/-- Guards `step_v2_adt_discriminant_uninit` and
`step_v2_adt_discriminant_ty`: `discriminant(x)` of a payload enum is the
held variant's discriminant at its discriminant type, an uninitialized
value is `.undefined`, and any other destination type is unsupported. -/
theorem refute_step_v2_adt_discriminant :
    evalRvalueV2 seTys (seLocals (some (.adtVal 2 (.tuple [seU32 9])))) seMem
        (.int .isize true) (.discriminant ⟨1, []⟩) =
      .ok (.scalar ⟨.isize, true, BitVec.ofNat 128 2⟩,
        seLocals (some (.adtVal 2 (.tuple [seU32 9]))), seMem) ∧
    evalRvalueV2 seTys (seLocals none) seMem (.int .isize true)
        (.discriminant ⟨1, []⟩) = .error .undefined ∧
    evalRvalueV2 seTys (seLocals (some (.adtVal 2 (.tuple [seU32 9])))) seMem
        (.int .i16 false) (.discriminant ⟨1, []⟩) = .error .unsupported :=
  ⟨rfl, rfl, rfl⟩

/-- Checked-arithmetic `(u8, bool)` result pair. -/
private noncomputable def overflowPairU8 : MirTy :=
  .tuple [.int .i8 false, .bool]

/-- `buggy_add_u8(x: u8) -> u8 { x + 1 }` as captured under
`-Coverflow-checks=yes --panic abort` (hence the `.unreachable` unwind
action). -/
noncomputable def bodyOverflowAddV2 : Body := {
  argumentCount := 1
  locals := [.int .i8 false, .int .i8 false, .int .i8 false, overflowPairU8]
  basicBlocks := [
    { statements := [
        .storageLive 2,
        .assign ⟨2, []⟩ (.use (.copy ⟨1, []⟩)),
        .assign ⟨3, []⟩ (.binaryOp .addWithOverflow (.copy ⟨2, []⟩)
          (.constant ⟨.int .i8 false, .scalar (BitVec.ofNat 128 1)⟩))
      ]
      terminator := .assert (.move ⟨3, [.field 1 .bool]⟩) false
        (.overflow .add) 1 .unreachable },
    { statements := [
        .assign ⟨0, []⟩ (.use (.move ⟨3, [.field 0 (.int .i8 false)]⟩)),
        .storageDead 2
      ]
      terminator := .return_ }
  ]
  isUnsafe := false
  identity := "guard_mutation::overflow_add_v2"
}

/-- Profile v2 program wrapping `bodyOverflowAddV2`, with overflow checks and
the default `.unwind` panic strategy, under which a failed overflow assert
faults rather than aborting. -/
noncomputable def progOverflowAddV2 : Program := {
  scope := .unit
  pointerWidthBits := 64
  mirProfileVersion := 2
  bodies := [bodyOverflowAddV2]
  overflowChecks := true
}

/-- `progOverflowAddV2` called with `x = 254`. -/
noncomputable def queryOverflowAdd254 : Query :=
  { args := [.scalar ⟨.i8, false, BitVec.ofNat 128 254⟩] }

/-- Entry state of `progOverflowAddV2` on `queryOverflowAdd254`. -/
noncomputable def overflowAdd254S0 : State :=
  match initStateV2 progOverflowAddV2 queryOverflowAdd254 with
  | .ok s => s
  | .error _ => { frames := [], mem := MemoryState.empty }

/-- Successor of `s` under `progOverflowAddV2` (or `s` itself when the step
does not continue). -/
noncomputable def overflowAdd254Next (s : State) : State :=
  match evalStepV2 progOverflowAddV2 s with
  | .step s' => s'
  | _ => s

noncomputable def overflowAdd254S1 : State :=
  overflowAdd254Next overflowAdd254S0

noncomputable def overflowAdd254S2 : State :=
  overflowAdd254Next overflowAdd254S1

noncomputable def overflowAdd254S3 : State :=
  overflowAdd254Next overflowAdd254S2

noncomputable def overflowAdd254S4 : State :=
  overflowAdd254Next overflowAdd254S3

noncomputable def overflowAdd254S5 : State :=
  overflowAdd254Next overflowAdd254S4

noncomputable def overflowAdd254S6 : State :=
  overflowAdd254Next overflowAdd254S5

/-- Terminal output of the final step from `overflowAdd254S6`. -/
noncomputable def overflowAdd254Out : Out :=
  match evalStepV2 progOverflowAddV2 overflowAdd254S6 with
  | .done (.returned out) => out
  | _ => ⟨.unit, ⟨[]⟩⟩

theorem overflowAdd254_init :
    initStateV2 progOverflowAddV2 queryOverflowAdd254 = .ok overflowAdd254S0 :=
  rfl

theorem overflowAdd254_step1 :
    StepV2 progOverflowAddV2 overflowAdd254S0 (.step overflowAdd254S1) :=
  ⟨0, rfl, rfl⟩

theorem overflowAdd254_step2 :
    StepV2 progOverflowAddV2 overflowAdd254S1 (.step overflowAdd254S2) :=
  ⟨0, rfl, rfl⟩

theorem overflowAdd254_step3 :
    StepV2 progOverflowAddV2 overflowAdd254S2 (.step overflowAdd254S3) :=
  ⟨0, rfl, rfl⟩

theorem overflowAdd254_step4 :
    StepV2 progOverflowAddV2 overflowAdd254S3 (.step overflowAdd254S4) :=
  ⟨0, rfl, rfl⟩

theorem overflowAdd254_step5 :
    StepV2 progOverflowAddV2 overflowAdd254S4 (.step overflowAdd254S5) :=
  ⟨0, rfl, rfl⟩

theorem overflowAdd254_step6 :
    StepV2 progOverflowAddV2 overflowAdd254S5 (.step overflowAdd254S6) :=
  ⟨0, rfl, rfl⟩

theorem overflowAdd254_done :
    StepV2 progOverflowAddV2 overflowAdd254S6
      (.done (.returned overflowAdd254Out)) :=
  ⟨0, rfl, rfl⟩

theorem overflowAdd254_ret :
    overflowAdd254Out.ret = .scalar ⟨.i8, false, BitVec.ofNat 128 255⟩ :=
  rfl

/-- Anti-overreach canary: `progOverflowAddV2` with `x = 254` passes its
overflow assert and returns `255`. -/
theorem positive_step_v2_overflow_assert_passes :
    ∃ out : Out,
      ReachesResultV2 progOverflowAddV2
        { args := [.scalar ⟨.i8, false, BitVec.ofNat 128 254⟩] }
        (.done (.returned out)) ∧
      out.ret = .scalar ⟨.i8, false, BitVec.ofNat 128 255⟩ := by
  refine ⟨overflowAdd254Out, ?_, overflowAdd254_ret⟩
  change ReachesResultV2 progOverflowAddV2 queryOverflowAdd254 _
  unfold ReachesResultV2
  rw [overflowAdd254_init]
  exact ⟨_,
    ReachesV2.tail (ReachesV2.tail (ReachesV2.tail (ReachesV2.tail
      (ReachesV2.tail (ReachesV2.tail (ReachesV2.refl _)
        overflowAdd254_step1) overflowAdd254_step2) overflowAdd254_step3)
      overflowAdd254_step4) overflowAdd254_step5) overflowAdd254_step6,
    overflowAdd254_done⟩

/-- Anti-overreach canary for the two guards above: with `overflowChecks`, no
crate-local `#[panic_handler]`, and `--panic abort`, a failed checked overflow
assertion aborts with the caller memory, while under `--panic unwind` it still
faults. -/
theorem positive_step_assert_checked_overflow_aborts :
    evalAssertFailure (.overflow .add) .abort .unreachable
        queryEmpty.callerMem false true =
      .done (.aborted queryEmpty.callerMem) ∧
      evalAssertFailure .overflowNeg .abort .continue_
        queryEmpty.callerMem false true =
        .done (.aborted queryEmpty.callerMem) ∧
      evalAssertFailure (.overflow .shl) .unwind .unreachable
        queryEmpty.callerMem false true = .fault .unsupported :=
  ⟨rfl, rfl, rfl⟩

end GuardMutation
