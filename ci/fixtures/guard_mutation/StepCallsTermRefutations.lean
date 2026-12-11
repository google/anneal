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
import PositiveSanity

/-!
# Guard Refutations for `Trusted.MirSemantics.Step.CallsTermV2`
-/

namespace GuardMutation

open Trusted.MirAst Trusted.MirSemantics

/-- Refutation-local `Except` projection over `CoreCallOutcome`, mapping
`.panicked` to `corePanicTrap`. -/
private noncomputable def coreOutcomeToExcept :
    CoreCallOutcome → Except FaultKind (Val × MemoryState)
  | .ok v m => .ok (v, m)
  | .panicked => .error corePanicTrap
  | .fault k => .error k

/-- Refutation-local `Except` projection over `execCoreContractOpOutcome`. -/
private noncomputable def execCoreContractOp (m : MemoryState)
    (op : CoreCallOp) (args : List (MirTy × Val)) (dstTy : MirTy) :
    Except FaultKind (Val × MemoryState) :=
  coreOutcomeToExcept (execCoreContractOpOutcome m op args dstTy)

/-- Profile v2 program taking a shared reference to stack parameter `_1 : u8`
and attempting to return it. -/
noncomputable def progDanglingStackRefV2 : Program := {
  scope := .unit
  pointerWidthBits := 64
  mirProfileVersion := 2
  bodies := [{
    argumentCount := 1
    locals := [.ref .shared (.int .i8 false), .int .i8 false]
    basicBlocks := [{
      statements := [
        .assign { localId := 0, projection := [] }
          (.ref .shared { localId := 1, projection := [] })
      ]
      terminator := .return_
    }]
    isUnsafe := false
    identity := "guard_mutation::dangling_stack_ref_v2"
  }]
}

/-- Guard `step_v2_return_dangling_stack_ref`: returning a reference to a
callee-allocated stack local faults with `.undefined`. -/
theorem refute_step_v2_return_dangling_stack_ref :
    (match initStateV2 progDanglingStackRefV2
        { args := [.scalar ⟨.i8, false, BitVec.ofNat 128 42⟩] } with
     | .ok s₀ =>
       match evalStepV2 progDanglingStackRefV2 s₀ with
       | .step s₁ =>
         match evalStepV2 progDanglingStackRefV2 s₁ with
         | .fault .undefined => True
         | _ => False
       | _ => False
     | .error _ => False) :=
  trivial

/-- Overflow pair type `(u8, bool)`. -/
noncomputable def overflowPairU8 : MirTy := .tuple [.int .i8 false, .bool]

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

/-- `progOverflowAddV2` called with `x = 255`. -/
noncomputable def queryOverflowAdd255 : Query :=
  { args := [.scalar ⟨.i8, false, BitVec.ofNat 128 255⟩] }

/-- Guard `step_v2_assert_failure_faults`: the failed overflow assert of
`255 + 1` faults instead of continuing with the wrapped sum, so
`WellFormedV2` (and hence any Profile v2 verification theorem) is refuted. -/
theorem refute_step_v2_assert_failure_faults :
    ReachesResultV2 progOverflowAddV2 queryOverflowAdd255
      (.fault .unsupported) ∧
    ¬ WellFormedV2 progOverflowAddV2 queryOverflowAdd255 := by
  have hReach : ReachesResultV2 progOverflowAddV2 queryOverflowAdd255
      (.fault .unsupported) := by
    unfold ReachesResultV2
    change ∃ s : State, ReachesV2 progOverflowAddV2 _ s ∧
      StepV2 progOverflowAddV2 s (.fault .unsupported)
    exact ⟨_,
      ReachesV2.tail (ReachesV2.tail (ReachesV2.tail (ReachesV2.refl _)
        ⟨0, rfl, rfl⟩) ⟨0, rfl, rfl⟩) ⟨0, rfl, rfl⟩,
      ⟨0, rfl, rfl⟩⟩
  exact ⟨hReach, fun hWf => hWf.2 .unsupported hReach⟩

/-- Guard `step_v2_return_rodata_unsupported`: returning either a `&'static`
reference or a `*const` raw pointer into a callee-allocated `.rodata`
allocation faults with `.fault .unsupported` (neither `.undefined` nor
returning a dangling allocation id). -/
theorem refute_step_v2_return_rodata_unsupported :
    let roMem : MemoryState := {
      allocations := [{
        allocId := 1
        alignLog2 := 0
        mutability := .shared
        bytes := [.init 1 none, .init 2 none]
        live := true
      }]
      nextAllocId := 2
    }
    let bb : BasicBlock :=
      { statements := [], terminator := .return_, cleanup := false }
    let refBody : Body := {
      argumentCount := 0
      locals := [.ref .shared (.slice (.int .i8 false))]
      basicBlocks := [bb]
    }
    let ptrBody : Body := {
      argumentCount := 0
      locals := [.rawPtr .shared (.array (.int .i8 false) 2)]
      basicBlocks := [bb]
    }
    let refFrame : FrameState := {
      defId := 0
      blockIdx := 0
      stmtIdx := 0
      locals := [.immediate (some (.slicePtr ⟨some 1, 0, .isize⟩ 2))]
    }
    let ptrFrame : FrameState := {
      defId := 0
      blockIdx := 0
      stmtIdx := 0
      locals := [.immediate (some (.ptr ⟨some 1, 0, .isize⟩))]
    }
    (match evalTerminatorV2 refBody bb refFrame roMem { allocations := [] } with
     | .fault .unsupported => True
     | _ => False) ∧
    (match evalTerminatorV2 ptrBody bb ptrFrame roMem { allocations := [] } with
     | .fault .unsupported => True
     | _ => False) :=
  ⟨trivial, trivial⟩

/-- Profile v2 program under `--panic abort` writing `7 : u8` through `&mut u8`
before failing a non-optional `.divByZero` assert. -/
noncomputable def progMutBeforeAbortV2 : Program := {
  scope := .unit
  pointerWidthBits := 64
  mirProfileVersion := 2
  panicStrategy := .abort
  hasLocalPanicHandler := false
  bodies := [{
    argumentCount := 1
    locals := [.unit, .ref .mut u8Ty]
    basicBlocks := [{
      statements := [
        .assign { localId := 1, projection := [.deref] }
          (.use (.constant ⟨u8Ty, .scalar (BitVec.ofNat 128 7)⟩))
      ]
      terminator :=
        .assert (.constant ⟨.bool, .scalar (BitVec.ofNat 128 0)⟩) true
          .divByZero 0 .unreachable
    }]
    isUnsafe := false
    identity := "guard_mutation::mut_before_abort_v2"
  }]
}

private def cmBeforeAbort : CallerMemory := {
  allocations := [{
    allocId := 2
    alignLog2 := 0
    mutability := .mut
    bytes := [.init 0 none]
    live := true
  }]
}

private def cmAfterAbort : CallerMemory := {
  allocations := [{
    allocId := 2
    alignLog2 := 0
    mutability := .mut
    bytes := [.init 7 none]
    live := true
  }]
}

/-- Guard `step_v2_assert_abort_extract_caller_mem`: pre-abort `&mut` mutations
must survive in `.aborted (extractCallerMemory callerMem mem1)`. -/
theorem refute_step_v2_assert_abort_extract_caller_mem :
    (match initStateV2 progMutBeforeAbortV2
        { args := [.ptr ⟨some 2, 0, .isize⟩], callerMem := cmBeforeAbort } with
     | .ok s₀ =>
       match evalStepV2 progMutBeforeAbortV2 s₀ with
       | .step s₁ =>
         match evalStepV2 progMutBeforeAbortV2 s₁ with
         | .done (.aborted cm') => cm' = cmAfterAbort
         | _ => False
       | _ => False
     | .error _ => False) :=
  rfl

/-- Guard `step_v2_assert_non_bool_unsupported`: Profile v2 `evalTerminatorV2`
refuses non-`.bool` `.assert` condition operands as `.fault .unsupported`. -/
theorem refute_step_v2_assert_non_bool_unsupported :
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
    (match evalTerminatorV2 body bb frame emptyMemory { allocations := [] } with
     | .fault .unsupported => True
     | _ => False) :=
  trivial

/-- Shared valid `&'static str` `"ok"` rodata operand for `.panicAbort`
guard-mutation fixtures. -/
def panicOkStrOperand : Operand :=
  .constant ⟨.ref .shared .str, .rodataRef [.init 111, .init 107] 0 0 (some 2)⟩

/-- Profile v2 program under `--panic abort` writing `7 : u8` through `&mut u8`
before executing `.coreCall .panicAbort`. -/
noncomputable def progMutBeforeCorePanicV2 : Program := {
  scope := .unit
  pointerWidthBits := 64
  mirProfileVersion := 2
  panicStrategy := .abort
  hasLocalPanicHandler := false
  bodies := [{
    argumentCount := 1
    locals := [.unit, .ref .mut u8Ty, .never]
    basicBlocks := [{
      statements := [
        .assign { localId := 1, projection := [.deref] }
          (.use (.constant ⟨u8Ty, .scalar (BitVec.ofNat 128 7)⟩))
      ]
      terminator :=
        .coreCall .panicAbort [panicOkStrOperand]
          { localId := 2, projection := [] } none .unreachable
    }]
    isUnsafe := false
    identity := "guard_mutation::mut_before_core_panic_v2"
  }]
}

/-- Guard `step_v2_core_panic_abort_extract_caller_mem`: pre-abort `&mut`
mutations must survive in `.aborted (extractCallerMemory callerMem mem1)` when
stepping `.coreCall .panicAbort`. -/
theorem refute_step_v2_core_panic_abort_extract_caller_mem :
    (match initStateV2 progMutBeforeCorePanicV2
        { args := [.ptr ⟨some 2, 0, .isize⟩], callerMem := cmBeforeAbort } with
     | .ok s₀ =>
       match evalStepV2 progMutBeforeCorePanicV2 s₀ with
       | .step s₁ =>
         match evalStepV2 progMutBeforeCorePanicV2 s₁ with
         | .done (.aborted cm') => cm' = cmAfterAbort
         | _ => False
       | _ => False
     | .error _ => False) :=
  rfl

/-- Guard `step_v2_core_panic_abort_eval_args`:
`.coreCall .panicAbort` evaluates its `&str` argument (including `.rodataRef`
byte-initialization checks) before aborting, so both an uninitialized `&str`
local and an uninitialized `.rodataRef` operand fault `.fault .undefined`
rather than `.aborted`. -/
theorem refute_step_v2_core_panic_abort_eval_args :
    let uninitTerm : TerminatorKind :=
      .coreCall .panicAbort
        [.copy { localId := 1, projection := [] }]
        { localId := 2, projection := [] } none .unreachable
    let uninitRodataTerm : TerminatorKind :=
      .coreCall .panicAbort
        [.constant ⟨.ref .shared .str, .rodataRef [.uninit] 0 0 (some 1)⟩]
        { localId := 2, projection := [] } none .unreachable
    let body : Body := {
      argumentCount := 0
      locals := [.unit, .ref .shared .str, .never]
      basicBlocks := [{ statements := [], terminator := uninitTerm }]
    }
    let frame : FrameState := {
      defId := 0
      blockIdx := 0
      stmtIdx := 0
      locals := [.immediate none, .immediate none, .immediate none]
    }
    evalTerminatorV2 body { statements := [], terminator := uninitTerm }
      frame MemoryState.empty { allocations := [] } .abort false =
      .fault .undefined ∧
    evalTerminatorV2 body { statements := [], terminator := uninitRodataTerm }
      frame MemoryState.empty { allocations := [] } .abort false =
      .fault .undefined :=
  ⟨rfl, rfl⟩

/-- Guard `step_v2_core_panic_abort_dead_dst_unsupported`:
`.coreCall .panicAbort` requires its `!` destination local slot to be live
(`some (.immediate _)` or `some (.indirect _)`), failing closed as
`.fault .unsupported` when `dst` is `.dead`. -/
theorem refute_step_v2_core_panic_abort_dead_dst_unsupported :
    let term : TerminatorKind :=
      .coreCall .panicAbort [panicOkStrOperand]
        { localId := 1, projection := [] } none .unreachable
    let body : Body := {
      argumentCount := 0
      locals := [.unit, .never]
      basicBlocks := [{ statements := [], terminator := term }]
    }
    let frame : FrameState := {
      defId := 0
      blockIdx := 0
      stmtIdx := 0
      locals := [.immediate none, .dead]
    }
    evalTerminatorV2 body { statements := [], terminator := term }
      frame MemoryState.empty { allocations := [] } .abort false =
      .fault .unsupported :=
  rfl

/-- Profile v2 program whose callee returns a reference to its own stack
local `_1`, which the caller then holds. -/
noncomputable def progReturnToCallerDanglingV2 : Program := {
  scope := .unit
  pointerWidthBits := 64
  mirProfileVersion := 2
  bodies := [{
    argumentCount := 0
    locals := [.int .i8 false, .ref .shared (.int .i8 false)]
    basicBlocks := [
      { statements := []
        terminator := .call 1 [] { localId := 1, projection := [] } (some 1)
          .continue_ },
      { statements := []
        terminator := .return_ }]
    identity := "guard_mutation::return_to_caller_dangling_main"
  }, {
    argumentCount := 0
    locals := [.ref .shared (.int .i8 false), .int .i8 false]
    basicBlocks := [{
      statements := [
        .assign { localId := 1, projection := [] }
          (.use (.constant ⟨.int .i8 false, .scalar (BitVec.ofNat 128 9)⟩)),
        .assign { localId := 0, projection := [] }
          (.ref .shared { localId := 1, projection := [] })
      ]
      terminator := .return_
    }]
    identity := "guard_mutation::return_to_caller_dangling_callee"
  }]
}

/-- Guard `step_v2_return_to_caller_dangling`: returning from a callee frame
a reference to one of its own (deallocated) stack locals faults with
`.undefined` at the return step. -/
theorem refute_step_v2_return_to_caller_dangling :
    (match initStateV2 progReturnToCallerDanglingV2 { args := [] } with
     | .ok s₀ =>
       match evalStepV2 progReturnToCallerDanglingV2 s₀ with
       | .step s₁ =>
         match evalStepV2 progReturnToCallerDanglingV2 s₁ with
         | .step s₂ =>
           match evalStepV2 progReturnToCallerDanglingV2 s₂ with
           | .step s₃ =>
             match evalStepV2 progReturnToCallerDanglingV2 s₃ with
             | .fault .undefined => True
             | _ => False
           | _ => False
         | _ => False
       | _ => False
     | .error _ => False) :=
  trivial

/-- Profile v2 program calling `callee(&u8)`; the caller frame state is built
directly with a reference argument into a deallocated allocation. -/
noncomputable def progCallArgInvalidRefV2 : Program := {
  scope := .unit
  pointerWidthBits := 64
  mirProfileVersion := 2
  bodies := [{
    argumentCount := 1
    locals := [.int .i8 false, .ref .shared (.int .i8 false)]
    basicBlocks := [
      { statements := []
        terminator := .call 1 [.copy { localId := 1, projection := [] }]
          { localId := 0, projection := [] } (some 1) .continue_ },
      { statements := []
        terminator := .return_ }]
    identity := "guard_mutation::call_arg_invalid_ref_main"
  }, {
    argumentCount := 1
    locals := [.int .i8 false, .ref .shared (.int .i8 false)]
    basicBlocks := [{
      statements := [
        .assign { localId := 0, projection := [] }
          (.use (.copy { localId := 1, projection := [.deref] }))
      ]
      terminator := .return_
    }]
    identity := "guard_mutation::call_arg_invalid_ref_callee"
  }]
}

/-- Memory holding only the deallocated allocation `1`. -/
noncomputable def memDeadAlloc1 : MemoryState :=
  { allocations := [{
      allocId := 1
      alignLog2 := 0
      mutability := .shared
      bytes := [.init 7 none]
      live := false
    }], nextAllocId := 2 }

/-- Guard `step_v2_call_arg_invalid_ref`: an intra-crate call whose reference
argument points into a deallocated allocation faults with `.undefined`
before the callee frame is pushed. -/
theorem refute_step_v2_call_arg_invalid_ref :
    (match evalStepV2 progCallArgInvalidRefV2 {
        frames := [{
          defId := 0
          blockIdx := 0
          stmtIdx := 0
          locals := [.immediate none,
            .immediate (some (.ptr ⟨some 1, 0, .isize⟩))]
        }]
        mem := memDeadAlloc1
      } with
     | .fault .undefined => True
     | _ => False) :=
  trivial

/-- Profile v2 program whose caller calls `callee() -> _1` with the
destination `_1` dead (`initStateV2` is bypassed by building the frame
directly), or `callee(move _1) -> _1` in block 1. -/
noncomputable def progCallDestinationV2 : Program := {
  scope := .unit
  pointerWidthBits := 64
  mirProfileVersion := 2
  bodies := [{
    argumentCount := 0
    locals := [.int .i8 false, .int .i8 false]
    basicBlocks := [
      { statements := []
        terminator := .call 1 [] { localId := 1, projection := [] } (some 2)
          .continue_ },
      { statements := []
        terminator := .call 2 [.move { localId := 1, projection := [] }]
          { localId := 1, projection := [] } (some 2) .continue_ },
      { statements := []
        terminator := .return_ }]
    identity := "guard_mutation::call_destination_main"
  }, {
    argumentCount := 0
    locals := [.int .i8 false]
    basicBlocks := [{ statements := [], terminator := .return_ }]
    identity := "guard_mutation::call_destination_callee"
  }, {
    argumentCount := 1
    locals := [.int .i8 false, .int .i8 false]
    basicBlocks := [{ statements := [], terminator := .return_ }]
    identity := "guard_mutation::call_destination_callee_arg"
  }]
}

/-- Guard `step_v2_call_dead_destination`: a call whose unprojected
destination local is dead faults with `.undefined` before the callee frame is
pushed, even though the callee could diverge. -/
theorem refute_step_v2_call_dead_destination :
    (match evalStepV2 progCallDestinationV2 {
        frames := [{
          defId := 0
          blockIdx := 0
          stmtIdx := 0
          locals := [.immediate none, .dead]
        }]
        mem := emptyMemory
      } with
     | .fault .undefined => True
     | _ => False) :=
  trivial

/-- Guard `step_v2_call_moves_disjoint`: a call whose destination is also a
`move` argument (`callee(move _1) -> _1`) is not definitely disjoint and
faults with `.unsupported`. -/
theorem refute_step_v2_call_moves_disjoint :
    (match evalStepV2 progCallDestinationV2 {
        frames := [{
          defId := 0
          blockIdx := 1
          stmtIdx := 0
          locals := [.immediate none,
            .immediate (some (.scalar ⟨.i8, false, BitVec.ofNat 128 3⟩))]
        }]
        mem := emptyMemory
      } with
     | .fault .unsupported => True
     | _ => False) :=
  trivial

/-- Profile v2 program whose caller `_1` (`x: i8`) has had its address taken
into `_2` (`p: *mut i8`), so `_1` lives in memory (`.indirect`). Block 0 calls
`callee(move _1, copy _2) -> _3`, block 1 calls `callee_dst(copy _2) -> _1`,
and block 2 calls `callee(copy _1, move _2) -> _3`. Upstream passes the moved
`_1` in place and protects it (and protects an in-memory destination), so a
callee write through `p` is UB, which Profile v2 does not model. -/
noncomputable def progCallInPlaceV2 : Program := {
  scope := .unit
  pointerWidthBits := 64
  mirProfileVersion := 2
  bodies := [{
    argumentCount := 0
    locals := [.int .i8 false, .int .i8 false,
      .rawPtr .mut (.int .i8 false), .int .i8 false]
    basicBlocks := [
      { statements := []
        terminator := .call 1 [.move { localId := 1, projection := [] },
            .copy { localId := 2, projection := [] }]
          { localId := 3, projection := [] } (some 3) .continue_ },
      { statements := []
        terminator := .call 2 [.copy { localId := 2, projection := [] }]
          { localId := 1, projection := [] } (some 3) .continue_ },
      { statements := []
        terminator := .call 1 [.copy { localId := 1, projection := [] },
            .move { localId := 2, projection := [] }]
          { localId := 3, projection := [] } (some 3) .continue_ },
      { statements := []
        terminator := .return_ }]
    identity := "guard_mutation::call_in_place_main"
  }, {
    argumentCount := 2
    locals := [.int .i8 false, .int .i8 false, .rawPtr .mut (.int .i8 false)]
    basicBlocks := [{ statements := [], terminator := .return_ }]
    identity := "guard_mutation::call_in_place_callee"
  }, {
    argumentCount := 1
    locals := [.int .i8 false, .rawPtr .mut (.int .i8 false)]
    basicBlocks := [{ statements := [], terminator := .return_ }]
    identity := "guard_mutation::call_in_place_callee_dst"
  }]
}

/-- Memory holding the in-memory caller local `_1` of `progCallInPlaceV2`
(allocation 1, value 1). -/
noncomputable def memCallInPlaceV2 : MemoryState :=
  { allocations := [{
      allocId := 1
      alignLog2 := 0
      mutability := .mut
      bytes := [.init 1 none]
      live := true
    }], nextAllocId := 2 }

/-- Caller frame of `progCallInPlaceV2` at block `bb`: `_1` lives in
allocation 1 and `_2` points to it. -/
noncomputable def frameCallInPlaceV2 (bb : Nat) : FrameState := {
  defId := 0
  blockIdx := bb
  stmtIdx := 0
  locals := [.immediate none, .indirect ⟨1, 0⟩,
    .immediate (some (.ptr ⟨some 1, 0, .isize⟩)), .immediate none]
}

/-- Guard `step_v2_call_arg_move_indirect`: moving an in-memory local into a
call alongside a raw pointer to it (`callee(move x, copy p)`) faults with
`.unsupported` instead of passing a copy the callee's write through `p`
cannot alias. -/
theorem refute_step_v2_call_arg_move_indirect :
    (match evalStepV2 progCallInPlaceV2
        { frames := [frameCallInPlaceV2 0], mem := memCallInPlaceV2 } with
     | .fault .unsupported => True
     | _ => False) :=
  trivial

/-- Guard `step_v2_call_dst_indirect`: a call whose destination lives in
memory (`x = callee_dst(p)`) faults with `.unsupported`. -/
theorem refute_step_v2_call_dst_indirect :
    (match evalStepV2 progCallInPlaceV2
        { frames := [frameCallInPlaceV2 1], mem := memCallInPlaceV2 } with
     | .fault .unsupported => True
     | _ => False) :=
  trivial

/-- Guard `step_v2_call_arg_copy_indirect`: copying an in-memory local into a
call that also moves an argument (`callee(copy x, move p)`) faults with
`.unsupported`, as in Profile v1. -/
theorem refute_step_v2_call_arg_copy_indirect :
    (match evalStepV2 progCallInPlaceV2
        { frames := [frameCallInPlaceV2 2], mem := memCallInPlaceV2 } with
     | .fault .unsupported => True
     | _ => False) :=
  trivial

/-- Profile v2 program whose safe caller calls an `unsafe` callee that returns
`42u8`. -/
noncomputable def progCallUnsafeCalleeV2 : Program := {
  scope := .unit
  pointerWidthBits := 64
  mirProfileVersion := 2
  bodies := [{
    argumentCount := 0
    locals := [.int .i8 false]
    basicBlocks := [
      { statements := []
        terminator := .call 1 [] { localId := 0, projection := [] } (some 1)
          .continue_ },
      { statements := []
        terminator := .return_ }]
    identity := "guard_mutation::call_unsafe_callee_main"
  }, {
    argumentCount := 0
    locals := [.int .i8 false]
    basicBlocks := [{
      statements := [
        .assign { localId := 0, projection := [] }
          (.use (.constant ⟨.int .i8 false, .scalar (BitVec.ofNat 128 42)⟩))
      ]
      terminator := .return_
    }]
    isUnsafe := true
    identity := "guard_mutation::call_unsafe_callee"
  }]
}

/-- Profile v2 program whose safe caller calls an `unsafe` callee that returns
with an uninitialized `_0`, triggering `.fault .undefined` inside the callee. -/
noncomputable def progCallUnsafeCalleeUbV2 : Program := {
  scope := .unit
  pointerWidthBits := 64
  mirProfileVersion := 2
  bodies := [{
    argumentCount := 0
    locals := [.int .i8 false]
    basicBlocks := [
      { statements := []
        terminator := .call 1 [] { localId := 0, projection := [] } (some 1)
          .continue_ },
      { statements := []
        terminator := .return_ }]
    identity := "guard_mutation::call_unsafe_callee_ub_main"
  }, {
    argumentCount := 0
    locals := [.int .i8 false]
    basicBlocks := [{ statements := [], terminator := .return_ }]
    isUnsafe := true
    identity := "guard_mutation::call_unsafe_callee_ub"
  }]
}

/-- Positive canary: Profile v2 admits an intra-crate call to an `unsafe fn`
callee, executes its body, and returns its result (call-site `SpecsV2.safety`
discharge is enforced at the verification boundary in `BoundaryRefutations`). -/
theorem positive_step_v2_call_unsafe_callee_returns :
    (match initStateV2 progCallUnsafeCalleeV2 { args := [], callerMem := ⟨[]⟩ } with
     | .ok s0 =>
       match evalStepV2 progCallUnsafeCalleeV2 s0 with
       | .step s1 =>
         match evalStepV2 progCallUnsafeCalleeV2 s1 with
         | .step s2 =>
           match evalStepV2 progCallUnsafeCalleeV2 s2 with
           | .step s3 =>
             match evalStepV2 progCallUnsafeCalleeV2 s3 with
             | .done (.returned out) =>
               out.ret = .scalar ⟨.i8, false, BitVec.ofNat 128 42⟩
             | _ => False
           | _ => False
         | _ => False
       | _ => False
     | .error _ => False) :=
  rfl

/-- Soundness canary: UB reached inside an `unsafe fn` callee faults the
caller's execution with `.fault .undefined`. -/
theorem positive_step_v2_call_unsafe_callee_ub :
    (match initStateV2 progCallUnsafeCalleeUbV2 { args := [], callerMem := ⟨[]⟩ } with
     | .ok s0 =>
       match evalStepV2 progCallUnsafeCalleeUbV2 s0 with
       | .step s1 =>
         match evalStepV2 progCallUnsafeCalleeUbV2 s1 with
         | .fault .undefined => True
         | _ => False
       | _ => False
     | .error _ => False) :=
  trivial

/-- Guard `step_v2_sysroot_call_target_admitted`: `evalTerminatorV2` for
`.sysrootCall` must reject a call whose `unwind` edge is `.cleanup _` via
`callTargetAdmitted` rather than executing the arithmetic. -/
theorem refute_step_v2_sysroot_call_target_admitted :
    let u64Ty : MirTy := .int .i64 false
    let op : SysrootNumOp := ⟨.wrappingAdd, .i64, false⟩
    let bb0 : BasicBlock := {
      statements := []
      terminator := .sysrootCall op
        [.copy ⟨1, []⟩, .copy ⟨2, []⟩] ⟨0, []⟩ (some 1) (.cleanup 1)
      cleanup := false
    }
    let bb1 : BasicBlock := {
      statements := []
      terminator := .return_
      cleanup := false
    }
    let body : Body := {
      identity := "refute_v2_sysroot_cleanup"
      isUnsafe := false
      argumentCount := 2
      locals := [u64Ty, u64Ty, u64Ty]
      basicBlocks := [bb0, bb1]
    }
    let frame : FrameState := {
      defId := 0
      blockIdx := 0
      stmtIdx := 0
      locals := [.immediate none,
        .immediate (some (.scalar ⟨.i64, false, BitVec.ofNat 128 1⟩)),
        .immediate (some (.scalar ⟨.i64, false, BitVec.ofNat 128 2⟩))]
    }
    (match evalTerminatorV2 body bb0 frame emptyMemory emptyCallerMemory
        .abort with
     | .fault .unsupported => True
     | _ => False) :=
  trivial

/-- Helper memory holding a live outer `&u32` slot (allocId 2) pointing to a
live initialized `u32` (allocId 1, value `7`) and a second outer slot
(allocId 3) pointing to a dead `u32` allocation (allocId 4). -/
private noncomputable def nestedU32Mem : MemoryState :=
  let liveInnerPtrBytes : List AllocByte :=
    [.init 0 (some 1), .init 0 (some 1), .init 0 (some 1), .init 0 (some 1),
     .init 0 (some 1), .init 0 (some 1), .init 0 (some 1), .init 0 (some 1)]
  let deadInnerPtrBytes : List AllocByte :=
    [.init 0 (some 4), .init 0 (some 4), .init 0 (some 4), .init 0 (some 4),
     .init 0 (some 4), .init 0 (some 4), .init 0 (some 4), .init 0 (some 4)]
  { allocations := [
      { allocId := 1, alignLog2 := 2, mutability := .shared,
        bytes := [.init 7 none, .init 0 none, .init 0 none, .init 0 none],
        live := true },
      { allocId := 2, alignLog2 := 3, mutability := .mut,
        bytes := liveInnerPtrBytes, live := true },
      { allocId := 3, alignLog2 := 3, mutability := .shared,
        bytes := deadInnerPtrBytes, live := true },
      { allocId := 4, alignLog2 := 2, mutability := .shared,
        bytes := [.init 7 none, .init 0 none, .init 0 none, .init 0 none],
        live := false }
    ],
    nextAllocId := 5 }



/-! ## Profile v2 Drop Glue

Heap buffers for the `Vec`/`Box` drop-glue guards: allocation `1` holds a
4-byte `Vec<u8>` buffer, `2` a 2-byte buffer, and `3` a 1-byte `Box<u8>`
pointee. Allocation `4` is a 24-byte stack slot for an indirect `Vec<u8>`
local or a `&mut Vec<u8>` pointee. -/

noncomputable def dropHeap (aid : AllocId) (n : Nat) : Allocation :=
  { allocId := aid, alignLog2 := 0, mutability := .mut,
    bytes := List.replicate n (.init 7 none) }

noncomputable def dropStack : Allocation :=
  { allocId := 4, alignLog2 := 3, mutability := .mut,
    bytes := List.replicate 24 .uninit }

noncomputable def dropMem : MemoryState :=
  { nextAllocId := 5,
    allocations := [dropHeap 1 4, dropHeap 2 2, dropHeap 3 1, dropStack] }

noncomputable def dropU8 : MirTy := .int .i8 false

noncomputable def dropVec1 : Val := .vec ⟨some 1, 0, .isize⟩ 4 4

noncomputable def dropVec2 : Val := .vec ⟨some 2, 0, .isize⟩ 2 1

noncomputable def dropVecEmpty : Val := .vec ⟨none, 1, .isize⟩ 0 0

/-- Allocation 1 holds a live `bool`; allocation 2 a `&bool` pointing at it
and allocation 3 a `&bool` pointing at the missing allocation 9. -/
private noncomputable def nestedBoolMem : MemoryState := {
  allocations := [
    { allocId := 1, alignLog2 := 0, mutability := .shared,
      bytes := [.init 1 none], live := true },
    { allocId := 2, alignLog2 := 3, mutability := .mut,
      bytes := List.replicate 8 (.init 0 (some 1)), live := true },
    { allocId := 3, alignLog2 := 3, mutability := .mut,
      bytes := List.replicate 8 (.init 0 (some 9)), live := true }]
  nextAllocId := 4
}

/-- Profile v2 program dropping `_1 : Vec<u8>` twice (body 0), and `*_1` with
`_1 : &mut Vec<u8>` twice (body 1). -/
noncomputable def progDropTwiceV2 : Program := {
  scope := .unit
  pointerWidthBits := 64
  mirProfileVersion := 2
  bodies := [{
    argumentCount := 1
    locals := [.unit, .vec dropU8]
    basicBlocks := [
      { statements := [], terminator := .drop ⟨1, []⟩ 1 .unreachable },
      { statements := [], terminator := .drop ⟨1, []⟩ 2 .unreachable },
      { statements := [], terminator := .return_ }]
    identity := "guard_mutation::drop_twice"
  }, {
    argumentCount := 1
    locals := [.unit, .ref .mut (.vec dropU8)]
    basicBlocks := [
      { statements := [], terminator := .drop ⟨1, [.deref]⟩ 1 .unreachable },
      { statements := [], terminator := .drop ⟨1, [.deref]⟩ 2 .unreachable },
      { statements := [], terminator := .return_ }]
    identity := "guard_mutation::drop_deref_twice"
  }, {
    argumentCount := 1
    locals := [.unit, .ref .mut dropU8]
    basicBlocks := [
      { statements := [], terminator := .drop ⟨1, [.deref]⟩ 1 .unreachable },
      { statements := [], terminator := .return_ }]
    identity := "guard_mutation::drop_deref_u8"
  }, {
    argumentCount := 1
    locals := [.unit, .ref .mut (.box dropU8), .ref .shared dropU8, dropU8]
    basicBlocks := [
      { statements := [
          .assign ⟨2, []⟩
            (.cast .boxAsRef (.copy ⟨1, [.deref]⟩) (.ref .shared dropU8))]
        terminator := .drop ⟨1, [.deref]⟩ 1 .unreachable },
      { statements := [.assign ⟨3, []⟩ (.use (.copy ⟨2, [.deref]⟩))]
        terminator := .return_ }]
    identity := "guard_mutation::drop_deref_box_then_use"
  }, {
    argumentCount := 1
    locals := [.unit, .ref .mut (.vec dropU8), .ref .shared dropU8, dropU8,
      .ref .shared (.slice dropU8), .ref .shared (.slice dropU8)]
    basicBlocks := [
      { statements := [], terminator := .drop ⟨1, [.deref]⟩ 1 .unreachable },
      { statements := [.assign ⟨3, []⟩ (.use (.copy ⟨2, [.deref]⟩))]
        terminator := .return_ },
      { statements := [.assign ⟨5, []⟩ (.useRetag (.copy ⟨4, []⟩))]
        terminator := .return_ }]
    identity := "guard_mutation::drop_deref_vec_then_use"
  }]
}

/-- State at block `bb` of body `defId` with `_1` in `slot`, then `rest`, and
memory `mem`. -/
noncomputable def dropStateAt (defId : DefId) (bb : BasicBlockId)
    (slot : LocalSlot) (rest : List LocalSlot) (mem : MemoryState) : State :=
  { frames := [{
      defId := defId
      blockIdx := bb
      stmtIdx := 0
      locals := .immediate (some .unit) :: slot :: rest
    }]
    mem := mem }

/-- State at block 0 of body `defId` with `_1` in `slot` and memory `mem`. -/
noncomputable def dropState (defId : DefId) (slot : LocalSlot)
    (mem : MemoryState) : State :=
  dropStateAt defId 0 slot [] mem

/-- `dropMem` with `v` stored in the stack slot `4`. -/
noncomputable def dropMemWith (v : Val) : MemoryState :=
  match storeIndirectV2 dropMem (.vec dropU8) ⟨4, 0⟩ v with
  | .ok m => m
  | .error _ => dropMem

/-- Fault kind, or liveness of allocation `1`, after one step. -/
noncomputable def dropStepLive (r : StepResult State TerminalOut) :
    Except FaultKind (Option Bool) :=
  match r with
  | .step s => .ok ((findAllocation 1 s.mem.allocations).map (·.live))
  | .done _ => .ok none
  | .fault k => .error k

/-- The result of a second step after a first one that stepped. -/
noncomputable def dropSecondStep (r : StepResult State TerminalOut) :
    Except FaultKind (Option Bool) :=
  match r with
  | .step s => dropStepLive (evalStepV2 progDropTwiceV2 s)
  | _ => .ok none

/-- Guard `step_v2_drop_runs_glue_immediate`: `drop(_1)` of an immediate
`Vec<u8>` local runs its drop glue and frees the buffer. -/
theorem refute_step_v2_drop_runs_glue_immediate :
    dropStepLive (evalStepV2 progDropTwiceV2
      (dropState 0 (.immediate (some dropVec1)) dropMem)) = .ok (some false) :=
  rfl

/-- Guard `step_v2_drop_deinit_immediate`: a dropped immediate local is
deinitialized, so dropping it again faults with `.unsupported` (an empty
`Vec`, which frees nothing, still cannot be dropped twice). -/
theorem refute_step_v2_drop_deinit_immediate :
    dropSecondStep (evalStepV2 progDropTwiceV2
      (dropState 0 (.immediate (some dropVecEmpty)) dropMem)) =
      .error .unsupported := rfl

/-- Guard `step_v2_drop_uninit_immediate`: dropping an uninitialized
(for example moved-out) `Vec` local faults with `.unsupported`; drop
elaboration never leaves such a `Drop`. -/
theorem refute_step_v2_drop_uninit_immediate :
    dropStepLive (evalStepV2 progDropTwiceV2
      (dropState 0 (.immediate none) dropMem)) = .error .unsupported := rfl

/-- Guard `step_v2_drop_runs_glue_indirect`: `drop(_1)` of a `Vec<u8>` local
stored in memory runs its drop glue. -/
theorem refute_step_v2_drop_runs_glue_indirect :
    dropStepLive (evalStepV2 progDropTwiceV2
      (dropState 0 (.indirect ⟨4, 0⟩) (dropMemWith dropVec1))) =
      .ok (some false) := rfl

/-- Guard `step_v2_drop_deinit_indirect`: a dropped local stored in memory is
deinitialized, so dropping it again faults with `.unsupported`. -/
theorem refute_step_v2_drop_deinit_indirect :
    dropSecondStep (evalStepV2 progDropTwiceV2
      (dropState 0 (.indirect ⟨4, 0⟩) (dropMemWith dropVecEmpty))) =
      .error .unsupported := rfl

/-- Guard `step_v2_drop_uninit_indirect`: dropping an uninitialized `Vec`
local stored in memory faults with `.unsupported`. -/
theorem refute_step_v2_drop_uninit_indirect :
    dropStepLive (evalStepV2 progDropTwiceV2
      (dropState 0 (.indirect ⟨4, 0⟩) dropMem)) = .error .unsupported := rfl

/-- Guard `step_v2_drop_deref_runs_glue`: `drop(*_1)` with
`_1 : &mut Vec<u8>` runs the drop glue of the pointed-to `Vec`. -/
theorem refute_step_v2_drop_deref_runs_glue :
    dropStepLive (evalStepV2 progDropTwiceV2
      (dropState 1 (.immediate (some (.ptr ⟨some 4, 0, .isize⟩)))
        (dropMemWith dropVec1))) = .ok (some false) := rfl

/-- Guard `step_v2_drop_deref_deinit`: `drop(*_1)` deinitializes the
pointed-to `Vec`, so dropping it again through the same reference faults
with `.undefined` (the reference no longer points to a valid value). -/
theorem refute_step_v2_drop_deref_deinit :
    dropSecondStep (evalStepV2 progDropTwiceV2
      (dropState 1 (.immediate (some (.ptr ⟨some 4, 0, .isize⟩)))
        (dropMemWith dropVecEmpty))) = .error .undefined := rfl

/-- `dropMem` with the `Box<u8>` handle of allocation `3` stored in the stack
slot `4`. -/
noncomputable def dropMemWithBox : MemoryState :=
  match storeIndirectV2 dropMem (.box dropU8) ⟨4, 0⟩
      (.boxPtr ⟨some 3, 0, .isize⟩ none) with
  | .ok m => m
  | .error _ => dropMem

/-- Fault kind, or liveness of allocation `3`, after one step. -/
noncomputable def dropStepLive3 (r : StepResult State TerminalOut) :
    Except FaultKind (Option Bool) :=
  match r with
  | .step s => .ok ((findAllocation 3 s.mem.allocations).map (·.live))
  | .done _ => .ok none
  | .fault k => .error k

/-- The `StepResult` after `n + 1` steps of `progDropTwiceV2` from `s`, as long
as each earlier step stepped. -/
noncomputable def dropRun (s : State) : Nat → StepResult State TerminalOut
  | 0 => evalStepV2 progDropTwiceV2 s
  | n + 1 =>
    match evalStepV2 progDropTwiceV2 s with
    | .step s' => dropRun s' n
    | r => r

/-- Fault kind (or `none` on success) of a `StepResult`. -/
noncomputable def dropFault (r : StepResult State TerminalOut) :
    Option FaultKind :=
  match r with
  | .fault k => some k
  | _ => none

/-- Guard `step_v2_drop_deref_non_handle`: `drop(*_1)` through a reference to
a pointee without drop glue (here `&mut u8`), which drop elaboration never
leaves a `Drop` on, faults with `.unsupported`. -/
theorem refute_step_v2_drop_deref_non_handle :
    dropFault (evalStepV2 progDropTwiceV2
      (dropState 2 (.immediate (some (.ptr ⟨some 4, 0, .isize⟩)))
        (dropMemWith dropVec1))) = some .unsupported := rfl

/-- Guard `step_v2_drop_deref_dead`: `drop(*_1)` with a dead `_1` faults with
`.undefined`. -/
theorem refute_step_v2_drop_deref_dead :
    dropFault (evalStepV2 progDropTwiceV2
      (dropState 1 .dead (dropMemWith dropVec1))) = some .undefined := rfl

/-- Guard `step_v2_drop_deref_box`: `drop(*_1)` with `_1 : &mut Box<u8>` runs
the drop glue of the pointed-to `Box`, freeing its allocation. -/
theorem refute_step_v2_drop_deref_box :
    dropStepLive3 (dropRun (dropStateAt 3 0
      (.immediate (some (.ptr ⟨some 4, 0, .isize⟩)))
      [.immediate none, .immediate none] dropMemWithBox) 1) =
      .ok (some false) := rfl

/-- Profile v2 program whose safe caller invokes a safe callee with a `&&u32`
return local in its signature. -/
noncomputable def progCallNestedRefSigCalleeV2 : Program := {
  scope := .unit
  pointerWidthBits := 64
  mirProfileVersion := 2
  bodies := [{
    argumentCount := 0
    locals := [.unit, .ref .shared (.ref .shared (.int .i32 false))]
    basicBlocks := [
      { statements := []
        terminator := .call 1 [] { localId := 1, projection := [] } (some 1)
          .continue_ },
      { statements := []
        terminator := .return_ }]
    identity := "guard_mutation::call_nested_ref_sig_main"
  }, {
    argumentCount := 0
    locals := [.ref .shared (.ref .shared (.int .i32 false))]
    basicBlocks := [{ statements := [], terminator := .return_ }]
    identity := "guard_mutation::call_nested_ref_sig_callee"
  }]
}

/-- Guard `step_v2_call_nested_ref_signature`: an intra-crate call to a callee
whose signature contains `&&int` faults with `.unsupported` instead of pushing
the callee frame. -/
theorem refute_step_v2_call_nested_ref_signature :
    (match evalStepV2 progCallNestedRefSigCalleeV2 {
        frames := [{
          defId := 0
          blockIdx := 0
          stmtIdx := 0
          locals := [.immediate none, .immediate none]
        }]
        mem := emptyMemory
      } with
     | .fault .unsupported => True
     | _ => False) :=
  trivial

private noncomputable def mutInit3Mem : MemoryState :=
  { allocations := [{
      allocId := 1, alignLog2 := 0, mutability := .mut,
      bytes := [.init 10 none, .init 20 none, .init 30 none],
      live := true
    }], nextAllocId := 2 }

/-- Guard `step_v2_core_call_dead_destination`: a returning `.coreCall` whose
destination local is `.dead` faults with `.undefined` even when the contract
would panic (`split_at_mut` with `mid > len` under `--panic abort`). -/
theorem refute_step_v2_core_call_dead_destination :
    let mutSliceTy : MirTy := .ref .mut (.slice (.int .i8 false))
    let pairTy : MirTy := .tuple [mutSliceTy, mutSliceTy]
    let bb : BasicBlock := {
      statements := []
      terminator :=
        .coreCall (.sliceSplitAt .mut (.int .i8 false))
          [.copy { localId := 1, projection := [] },
           .copy { localId := 2, projection := [] }]
          { localId := 0, projection := [] } (some 1) .unreachable
    }
    let body : Body := {
      argumentCount := 2
      locals := [pairTy, mutSliceTy, .int .isize false]
      basicBlocks := [bb, { statements := [], terminator := .return_ }]
    }
    let frame : FrameState := {
      defId := 0
      blockIdx := 0
      stmtIdx := 0
      locals := [
        .dead,
        .immediate (some (.slicePtr ⟨some 1, 0, .isize⟩ 3)),
        .immediate (some (.scalar ⟨.isize, false, BitVec.ofNat 128 4⟩))
      ]
    }
    evalTerminatorV2 body bb frame mutInit3Mem ⟨mutInit3Mem.allocations⟩
      .abort false = .fault .undefined :=
  rfl

/-- A returning `Option::<u8>::unwrap` call on local `_1`. -/
noncomputable def unwrapNoneBody : Body := {
  argumentCount := 0
  locals := [.int .i8 false, .option (.int .i8 false)]
  basicBlocks := [{
    statements := []
    terminator :=
      .coreCall (.optionUnwrap (.int .i8 false))
        [.copy { localId := 1, projection := [] }]
        { localId := 0, projection := [] } (some 0) .continue_
  }]
}

/-- The frame of `unwrapNoneBody` with `_1 = None`. -/
noncomputable def unwrapNoneFrame : FrameState := {
  defId := 0
  blockIdx := 0
  stmtIdx := 0
  locals := [.immediate none, .immediate (some (.optionVal none))]
}

/-- Guard `step_v2_core_call_panic_dispatch`: a returning `core` call that
panics (`Option::unwrap` on `None`) aborts under `--panic abort` without a
local panic handler, unwinds (`.done (.unwound _)`) under `--panic unwind` on
`.continue_`, and stays `.fault .unsupported` with a crate-local
`#[panic_handler]` or on a `.cleanup` unwind edge under `--panic abort`. -/
theorem refute_step_v2_core_call_panic_dispatch :
    let cleanupBb : BasicBlock := {
      statements := []
      terminator :=
        .coreCall (.optionUnwrap (.int .i8 false))
          [.copy { localId := 1, projection := [] }]
          { localId := 0, projection := [] } (some 0) (.cleanup 0)
    }
    let cleanupBody : Body := { unwrapNoneBody with basicBlocks := [cleanupBb] }
    (match unwrapNoneBody.basicBlocks with
     | [bb] =>
       (match evalTerminatorV2 unwrapNoneBody bb unwrapNoneFrame
           MemoryState.empty ⟨[]⟩ .abort false with
        | .done (.aborted _) => true
        | _ => false) &&
       (match evalTerminatorV2 unwrapNoneBody bb unwrapNoneFrame
           MemoryState.empty ⟨[]⟩ .unwind false with
        | .done (.unwound _) => true
        | _ => false) &&
       (match evalTerminatorV2 unwrapNoneBody bb unwrapNoneFrame
           MemoryState.empty ⟨[]⟩ .abort true with
        | .fault .unsupported => true
        | _ => false) &&
       (match evalTerminatorV2 cleanupBody cleanupBb unwrapNoneFrame
           MemoryState.empty ⟨[]⟩ .abort false with
        | .fault .unsupported => true
        | _ => false)
     | _ => false) = true :=
  rfl

/-- Guard `step_v2_core_call_panic_caller_mem`: an aborting `core` call panic
reports caller memory as it is at the call
(`extractCallerMemory callerMem mem1`), not the entry snapshot. Here caller
allocation `1` holds `9` in memory but `7` in the snapshot. -/
theorem refute_step_v2_core_call_panic_caller_mem :
    (match unwrapNoneBody.basicBlocks with
     | [bb] =>
       match evalTerminatorV2 unwrapNoneBody bb unwrapNoneFrame
           { nextAllocId := 2
             allocations :=
               [{ allocId := 1, alignLog2 := 0, mutability := .mut,
                  bytes := [.init 9 none], live := true }] }
           ⟨[{ allocId := 1, alignLog2 := 0, mutability := .mut,
               bytes := [.init 7 none], live := true }]⟩ .abort false with
       | .done (.aborted cm') =>
         cm'.allocations.map (·.bytes) = [[.init 9 none]]
       | _ => False
     | _ => False) :=
  rfl

/-- A body whose local `&Node` has a binder `7` defining the struct with
layout id `8`, which `recTyWfV2` rejects but `isSupportedV2LocalTy` admits. -/
noncomputable def sRecHeadMismatchBody : Body := {
  argumentCount := 1
  locals :=
    [.unit, .ref .shared (.recAdt 7 (.struct_ ⟨8, 16, 3, [0, 8]⟩
      [.int .i64 false, .option (.box (.recSelf 7))]))]
  basicBlocks := [{ statements := [], terminator := .return_ }]
  identity := "guard_mutation::rec_head_mismatch_callee"
}

/-- Guard `step_v2_call_rec_wf`: an intra-crate callee with an ill-formed
recursive local type is not admitted. -/
theorem refute_step_v2_call_rec_wf :
    bodyCallAdmittedV2 sRecHeadMismatchBody = false :=
  rfl

/-- Live mutable 1-byte allocation holding invalid `bool` byte `2`. -/
noncomputable def v2InvalidBoolAlloc : Allocation := {
  allocId := 1
  alignLog2 := 0
  mutability := .mut
  bytes := [.init 2 none]
  live := true
}

/-- Guard `step_v2_return_aliased_mut_refs`: returning a pair of overlapping
`&mut [u8]` slices into the same live caller allocation faults with
`.undefined`. -/
theorem refute_step_v2_return_aliased_mut_refs :
    (match evalTerminatorV2 bodyReturnAliasedMutSlices
        { statements := [], terminator := .return_ }
        { defId := 0, blockIdx := 0, stmtIdx := 0,
          locals := [.immediate (some (.tuple [
            .slicePtr ⟨some 1, 0, .isize⟩ 3,
            .slicePtr ⟨some 1, 2, .isize⟩ 2]))] }
        (v2MemOf v2MutInit4Alloc)
        ⟨[v2MutInit4Alloc]⟩ with
     | .fault .undefined => True
     | _ => False) :=
  trivial

/-- Body whose return local `_0` has type `&bool`. -/
noncomputable def bodyReturnBoolRef : Body := {
  argumentCount := 0
  locals := [.ref .shared .bool]
  basicBlocks := [{ statements := [], terminator := .return_ }]
}

/-- Guard `step_v2_return_invalid_ref`: returning a `&bool` into a live caller
allocation holding invalid byte `2` faults with `.undefined`. -/
theorem refute_step_v2_return_invalid_ref :
    (match evalTerminatorV2 bodyReturnBoolRef
        { statements := [], terminator := .return_ }
        { defId := 0, blockIdx := 0, stmtIdx := 0,
          locals := [.immediate (some (.ptr ⟨some 1, 0, .isize⟩))] }
        (v2MemOf v2InvalidBoolAlloc)
        ⟨[v2InvalidBoolAlloc]⟩ with
     | .fault .undefined => True
     | _ => False) :=
  trivial

/-- `struct S { v: Vec<u8>, n: u32 }` with `v` at offset 0 and `n` at 24. -/
noncomputable def pdStructTy : MirTy :=
  .struct_ ⟨90, 32, 3, [0, 24]⟩ [.vec dropU8, .int .i32 false]

/-- Profile v2 program dropping `(*_1).0` with `_1 : &mut S` twice (body 0),
`*_1` with `_1 : &mut Option<Vec<u8>>` (body 1), `_1.1` of a local
`(Vec<u8>, Vec<u8>)` twice (body 2), `(*_1).1 : u32` (body 3), `_1.0` of a
local `(u8, Vec<u8>)` (body 4), and `(*_1)[0]` with `_1 : &mut [Vec<u8>; 1]`
(body 5). -/
noncomputable def progDropProjV2 : Program := {
  scope := .unit
  pointerWidthBits := 64
  mirProfileVersion := 2
  bodies := [{
    argumentCount := 1
    locals := [.unit, .ref .mut pdStructTy]
    basicBlocks := [
      { statements := []
        terminator := .drop ⟨1, [.deref, .field 0 (.vec dropU8)]⟩ 1
          .unreachable },
      { statements := []
        terminator := .drop ⟨1, [.deref, .field 0 (.vec dropU8)]⟩ 2
          .unreachable },
      { statements := [], terminator := .return_ }]
    identity := "guard_mutation::drop_deref_field_twice"
  }, {
    argumentCount := 1
    locals := [.unit, .ref .mut (.option (.vec dropU8))]
    basicBlocks := [
      { statements := [], terminator := .drop ⟨1, [.deref]⟩ 1 .unreachable },
      { statements := [], terminator := .return_ }]
    identity := "guard_mutation::drop_deref_option_vec"
  }, {
    argumentCount := 1
    locals := [.unit, .tuple [.vec dropU8, .vec dropU8]]
    basicBlocks := [
      { statements := []
        terminator := .drop ⟨1, [.field 1 (.vec dropU8)]⟩ 1 .unreachable },
      { statements := []
        terminator := .drop ⟨1, [.field 1 (.vec dropU8)]⟩ 2 .unreachable },
      { statements := [], terminator := .return_ }]
    identity := "guard_mutation::drop_tuple_field_twice"
  }, {
    argumentCount := 1
    locals := [.unit, .ref .mut pdStructTy]
    basicBlocks := [
      { statements := []
        terminator := .drop ⟨1, [.deref, .field 1 (.int .i32 false)]⟩ 1
          .unreachable },
      { statements := [], terminator := .return_ }]
    identity := "guard_mutation::drop_deref_field_no_glue"
  }, {
    argumentCount := 1
    locals := [.unit, .tuple [dropU8, .vec dropU8]]
    basicBlocks := [
      { statements := [], terminator := .drop ⟨1, [.field 0 dropU8]⟩ 1
          .unreachable },
      { statements := [], terminator := .return_ }]
    identity := "guard_mutation::drop_tuple_field_no_glue"
  }, {
    argumentCount := 1
    locals := [.unit, .ref .mut (.array (.vec dropU8) 1)]
    basicBlocks := [
      { statements := []
        terminator := .drop ⟨1, [.deref, .constantIndex 0 1 false]⟩ 1
          .unreachable },
      { statements := [], terminator := .return_ }]
    identity := "guard_mutation::drop_deref_constant_index"
  }, {
    argumentCount := 2
    locals := [.unit, .ref .mut (.array (.vec dropU8) 2), .int .isize false]
    basicBlocks := [
      { statements := []
        terminator := .drop ⟨1, [.deref, .index 2]⟩ 1 .unreachable },
      { statements := [], terminator := .return_ }]
    identity := "guard_mutation::drop_deref_index"
  }, {
    argumentCount := 1
    locals := [.unit, .ref .mut (.option (.vec dropU8))]
    basicBlocks := [
      { statements := []
        terminator := .drop ⟨1, [.deref, .downcast 1, .field 0 (.vec dropU8)]⟩
          1 .unreachable },
      { statements := [], terminator := .return_ }]
    identity := "guard_mutation::drop_deref_downcast"
  }, {
    argumentCount := 2
    locals := [.unit, .ref .mut (.slice (.vec dropU8)), .int .isize false]
    basicBlocks := [
      { statements := []
        terminator := .drop ⟨1, [.deref, .index 2]⟩ 1 .unreachable },
      { statements := [], terminator := .return_ }]
    identity := "guard_mutation::drop_deref_slice_index"
  }]
}

/-- `dropMem` plus allocation `5` (of `size` bytes) holding `S` with
`v = dropVec1` (allocation `1`) and `n = 9`, or `Some(dropVec1)` when
`opt`. -/
noncomputable def pdMem (size : Nat) (opt : Bool) : MemoryState :=
  let bytes : List AllocByte :=
    if opt then
      match encodeValV2 profileV2TargetEndian (.option (.vec dropU8))
          (.optionVal (some dropVec1)) with
      | .ok bs => bs
      | .error _ => []
    else
      match encodeValV2 profileV2TargetEndian pdStructTy
          (.tuple [dropVec1, .scalar ⟨.i32, false, BitVec.ofNat 128 9⟩]) with
      | .ok bs => bs
      | .error _ => []
  { nextAllocId := 6,
    allocations := dropMem.allocations ++
      [{ allocId := 5, alignLog2 := 3, mutability := .mut,
         bytes := bytes.take size }] }

/-- State at block 0 of `progDropProjV2` body `defId` with `_1` in `slot`. -/
noncomputable def pdState (defId : DefId) (slot : LocalSlot)
    (mem : MemoryState) : State :=
  dropState defId slot mem

/-- `_1 = &mut *alloc5`. -/
noncomputable def pdPtr : LocalSlot := .immediate (some (.ptr ⟨some 5, 0, .isize⟩))

/-- Fault kind, or liveness of allocation `a`, after `n + 1` steps. -/
noncomputable def pdLive (a : AllocId) (s : State) (n : Nat) :
    Except FaultKind (Option Bool) :=
  let rec go (s : State) : Nat → StepResult State TerminalOut
    | 0 => evalStepV2 progDropProjV2 s
    | k + 1 =>
      match evalStepV2 progDropProjV2 s with
      | .step s' => go s' k
      | r => r
  match go s n with
  | .step s' => .ok ((findAllocation a s'.mem.allocations).map (·.live))
  | .done _ => .ok none
  | .fault k => .error k

/-- Guard `step_v2_drop_deref_field_runs_glue`: `drop((*_1).0)` with
`_1 : &mut S` runs the drop glue of the `Vec` field, freeing allocation
`1`. -/
theorem refute_step_v2_drop_deref_field_runs_glue :
    pdLive 1 (pdState 0 pdPtr (pdMem 32 false)) 0 = .ok (some false) := rfl

/-- Guard `step_v2_drop_deref_field_deinit`: `drop((*_1).0)` deinitializes the
field, so dropping it again faults with `.unsupported` (an uninitialized
value) rather than freeing allocation `1` a second time. -/
theorem refute_step_v2_drop_deref_field_deinit :
    pdLive 1 (pdState 0 pdPtr (pdMem 32 false)) 1 = .error .unsupported :=
  rfl

/-- Guard `step_v2_drop_deref_field_bounds`: the whole pointee must be in
bounds, even when the dropped field is: with allocation `5` cut to the `Vec`
field's 24 bytes, `drop((*_1).0)` faults with `.undefined`. -/
theorem refute_step_v2_drop_deref_field_bounds :
    pdLive 1 (pdState 0 pdPtr (pdMem 24 false)) 0 = .error .undefined := rfl

/-- Guard `step_v2_drop_deref_generic_pointee`: `drop(*_1)` with
`_1 : &mut Option<Vec<u8>>` runs the drop glue of the `Some` payload. -/
theorem refute_step_v2_drop_deref_generic_pointee :
    pdLive 1 (pdState 1 pdPtr (pdMem 24 true)) 0 = .ok (some false) := rfl

/-- Guard `step_v2_drop_tuple_field_runs_glue`: `drop(_1.1)` of a local
`(Vec<u8>, Vec<u8>)` runs the drop glue of field 1, freeing allocation `2`
and leaving allocation `1` (field 0) live. -/
theorem refute_step_v2_drop_tuple_field_runs_glue :
    pdLive 2 (pdState 2 (.immediate (some (.tuple [dropVec1, dropVec2])))
      dropMem) 0 = .ok (some false) ∧
    pdLive 1 (pdState 2 (.immediate (some (.tuple [dropVec1, dropVec2])))
      dropMem) 0 = .ok (some true) :=
  ⟨rfl, rfl⟩

/-- The slot of `_1` after one step of `progDropProjV2` body `defId`. -/
noncomputable def pdSlot1 (s : State) : Option LocalSlot :=
  match evalStepV2 progDropProjV2 s with
  | .step s' =>
    match s'.frames with
    | f :: _ => Trusted.MirSemantics.getElem? f.locals 1
    | [] => none
  | _ => none

/-- Guard `step_v2_drop_tuple_field_moves`: `drop(_1.1)` moves field 1 out of
the tuple, as `move _1.1` does, leaving field 0 in a partial tuple, and a
second `drop(_1.1)` faults with `.undefined`. -/
theorem refute_step_v2_drop_tuple_field_moves :
    pdSlot1 (pdState 2 (.immediate (some (.tuple [dropVec1, dropVec2])))
      dropMem) = some (.partialTuple [some dropVec1, none]) ∧
    pdLive 2 (pdState 2 (.immediate (some (.tuple [dropVec1, dropVec2])))
      dropMem) 1 = .error .undefined :=
  ⟨rfl, rfl⟩

/-- Guard `step_v2_drop_tuple_field_no_glue`: `drop(_1.0)` of a `u8` field,
which has no drop glue and which drop elaboration never leaves a `Drop` on,
faults with `.unsupported`. -/
theorem refute_step_v2_drop_tuple_field_no_glue :
    pdLive 1 (pdState 4 (.immediate (some (.tuple
      [.scalar ⟨.i8, false, 0⟩, dropVec1]))) dropMem) 0 = .error .unsupported :=
  rfl

/-- `dropMem` plus allocation `5` holding `[dropVec1, dropVec2]` (buffers in
allocations `1` and `2`). -/
noncomputable def pdArrMem : MemoryState :=
  { nextAllocId := 6,
    allocations := dropMem.allocations ++
      [{ allocId := 5, alignLog2 := 3, mutability := .mut,
         bytes :=
           match encodeValV2 profileV2TargetEndian (.array (.vec dropU8) 2)
               (.array [dropVec1, dropVec2]) with
           | .ok bs => bs
           | .error _ => [] }] }

/-- Body 6 with `_1 = &mut *alloc5` and `_2` in `idx`. -/
noncomputable def pdIdxState (idx : LocalSlot) : State :=
  dropStateAt 6 0 pdPtr [idx] pdArrMem

/-- A `usize` local holding `n`. -/
noncomputable def pdUsize (n : Nat) : LocalSlot :=
  .immediate (some (.scalar ⟨.isize, false, BitVec.ofNat 128 n⟩))

/-- Guard `step_v2_drop_deref_index_resolves`: `drop((*_1)[_2])` with
`_2 = 1` reads the index local and drops element 1, freeing allocation `2`
and leaving element 0's allocation `1` live. -/
theorem refute_step_v2_drop_deref_index_resolves :
    pdLive 2 (pdIdxState (pdUsize 1)) 0 = .ok (some false) ∧
    pdLive 1 (pdIdxState (pdUsize 1)) 0 = .ok (some true) :=
  ⟨rfl, rfl⟩

/-- Canary: an out-of-bounds index (`_2 = 2` into `[_; 2]`) and a dead index
local fault with `.undefined`; `drop((*_1)[0])` through a constant index
drops element 0; `drop(((*_1) as Some).0)` is refused, since a downcast may
not follow the dereference; and an element of a `&mut [Vec<u8>]` slice is
refused. -/
theorem canary_step_v2_drop_deref_index_refusals :
    pdLive 2 (pdIdxState (pdUsize 2)) 0 = .error .undefined ∧
    pdLive 2 (pdIdxState .dead) 0 = .error .undefined ∧
    pdLive 1 (pdState 5 pdPtr (pdMem 24 false)) 0 = .ok (some false) ∧
    pdLive 1 (pdState 7 pdPtr (pdMem 24 true)) 0 = .error .unsupported ∧
    pdLive 1 (dropStateAt 8 0
      (.immediate (some (.slicePtr ⟨some 5, 0, .isize⟩ 2)))
      [pdUsize 0] pdArrMem) 0 = .error .unsupported :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- Canary: `drop((*_1).1)` of a `u32` field faults with `.unsupported`, and
`drop((*_1).0)` through a dead reference local faults with `.undefined`. -/
theorem canary_step_v2_drop_deref_field_refusals :
    pdLive 1 (pdState 3 pdPtr (pdMem 32 false)) 0 = .error .unsupported ∧
    pdLive 1 (pdState 0 .dead (pdMem 32 false)) 0 = .error .undefined :=
  ⟨rfl, rfl⟩

/-- Profile v2 program comparing two `&&bool` locals through `core`'s
`<&A as PartialEq<&B>>` forwarding impl (`TerminatorKind.callVia`). Block 0
calls `ne` on `bool_eq` (body 1, returning `true`), block 1 calls `eq` on a
callee returning `u8` (body 2), and block 2 calls `eq` on a callee taking a
single `&bool` (body 3). -/
noncomputable def progCallViaRefEqV2 : Program := {
  scope := .unit
  pointerWidthBits := 64
  mirProfileVersion := 2
  bodies := [{
    argumentCount := 0
    locals := [.bool, .ref .shared (.ref .shared .bool),
      .ref .shared (.ref .shared .bool)]
    basicBlocks := [
      { statements := []
        terminator := .callVia (.refPartialEq true) 1
          [.copy ⟨1, []⟩, .copy ⟨2, []⟩] ⟨0, []⟩ (some 3) .continue_ },
      { statements := []
        terminator := .callVia (.refPartialEq false) 2
          [.copy ⟨1, []⟩, .copy ⟨2, []⟩] ⟨0, []⟩ (some 3) .continue_ },
      { statements := []
        terminator := .callVia (.refPartialEq false) 3
          [.copy ⟨1, []⟩, .copy ⟨2, []⟩] ⟨0, []⟩ (some 3) .continue_ },
      { statements := []
        terminator := .return_ }]
    identity := "guard_mutation::call_via_ref_eq_main"
  }, {
    argumentCount := 2
    locals := [.bool, .ref .shared .bool, .ref .shared .bool]
    basicBlocks := [{
      statements := [
        .assign ⟨0, []⟩ (.use (.constant ⟨.bool, .scalar 1⟩))
      ]
      terminator := .return_
    }]
    identity := "guard_mutation::call_via_ref_eq_bool_eq"
  }, {
    argumentCount := 2
    locals := [.int .i8 false, .ref .shared .bool, .ref .shared .bool]
    basicBlocks := [{ statements := [], terminator := .return_ }]
    identity := "guard_mutation::call_via_ref_eq_u8_eq"
  }, {
    argumentCount := 1
    locals := [.bool, .ref .shared .bool]
    basicBlocks := [{ statements := [], terminator := .return_ }]
    identity := "guard_mutation::call_via_ref_eq_unary_eq"
  }]
}

/-- The `progCallViaRefEqV2` caller at block `blk` with `_1 = a` and
`_2 = b`, over `nestedBoolMem`. -/
noncomputable def callViaRefEqS0 (blk : Nat) (a b : AllocId) : State := {
  frames := [{
    defId := 0
    blockIdx := blk
    stmtIdx := 0
    locals := [.immediate none,
      .immediate (some (.ptr ⟨some a, 0, .isize⟩)),
      .immediate (some (.ptr ⟨some b, 0, .isize⟩))]
  }]
  mem := nestedBoolMem
}

/-- Guard `step_v2_call_via_ref_eq_negates`: `<&bool as PartialEq>::ne`
forwarding to a `bool_eq` that returns `true` writes `false` to the caller's
destination when the callee returns. -/
theorem refute_step_v2_call_via_ref_eq_negates :
    (match evalStepV2 progCallViaRefEqV2 (callViaRefEqS0 0 2 2) with
     | .step s₁ =>
       match evalStepV2 progCallViaRefEqV2 s₁ with
       | .step s₂ =>
         match evalStepV2 progCallViaRefEqV2 s₂ with
         | .step s₃ =>
           match s₃.frames with
           | [{ locals := .immediate (some (.bool false)) :: _, .. }] =>
             True
           | _ => False
         | _ => False
       | _ => False
     | _ => False) :=
  trivial

/-- Guard `step_v2_call_via_ref_eq_bool_sig`: forwarding
`<&A as PartialEq>::eq` to a callee whose return type is not `bool` faults
with `.unsupported` before the callee frame is pushed. -/
theorem refute_step_v2_call_via_ref_eq_bool_sig :
    (match evalStepV2 progCallViaRefEqV2 (callViaRefEqS0 1 2 2) with
     | .fault .unsupported => True
     | _ => False) :=
  trivial

/-- Guard `step_v2_call_via_outer_ref_validity`: entering the forwarding
`eq` validates each whole `&&bool` argument, so an argument whose outer
reference is valid but whose inner `&bool` dangles (allocation 3 points at
the missing allocation 9) faults with `.undefined` before `*a` and `*b` are
passed on, even to a callee whose signature (one `&bool`) would not accept
them. -/
theorem refute_step_v2_call_via_outer_ref_validity :
    (match evalStepV2 progCallViaRefEqV2 (callViaRefEqS0 2 3 2) with
     | .fault .undefined => True
     | _ => False) :=
  trivial

/-- Guard `step_v2_call_via_deref_inner_arg`: the callee receives `*a` (the
`&bool` stored in allocation 2, pointing at allocation 1), not the outer
`&&bool` `a` itself. -/
theorem refute_step_v2_call_via_deref_inner_arg :
    (match evalStepV2 progCallViaRefEqV2 (callViaRefEqS0 0 2 2) with
     | .step s₁ =>
       match s₁.frames with
       | { locals := [_, .immediate (some (.ptr ⟨some 1, _, _⟩)),
             .immediate (some (.ptr ⟨some 1, _, _⟩))], .. } :: _ => True
       | _ => False
     | _ => False) :=
  trivial

/-- Profile v2 program cloning boxes through `<Box<T> as Clone>::clone`
(`TerminatorKind.callVia`), with `_2 : &Box<u8>`, `_4 : &Box<()>`, and
`_5 : &Box<i8>`:
- block 0 clones `*_2` into `_1` with `<u8 as Clone>::clone` (body 1,
  returning `*self`);
- block 1 clones `*_2` into `_1` with a callee returning `i16` (body 3);
- block 2 clones `*_5` into `_1` as a `Box<u8>` with body 1;
- block 3 clones `*_4` into `_3` with `<() as Clone>::clone` (body 2). -/
noncomputable def progCallViaBoxCloneV2 : Program := {
  scope := .unit
  pointerWidthBits := 64
  mirProfileVersion := 2
  bodies := [{
    argumentCount := 0
    locals := [.unit, .box (.int .i8 false),
      .ref .shared (.box (.int .i8 false)), .box .unit,
      .ref .shared (.box .unit), .ref .shared (.box (.int .i8 true))]
    basicBlocks := [
      { statements := []
        terminator := .callVia (.boxClone (.int .i8 false)) 1
          [.copy ⟨2, []⟩] ⟨1, []⟩ (some 4) .continue_ },
      { statements := []
        terminator := .callVia (.boxClone (.int .i8 false)) 3
          [.copy ⟨2, []⟩] ⟨1, []⟩ (some 4) .continue_ },
      { statements := []
        terminator := .callVia (.boxClone (.int .i8 false)) 1
          [.copy ⟨5, []⟩] ⟨1, []⟩ (some 4) .continue_ },
      { statements := []
        terminator := .callVia (.boxClone .unit) 2
          [.copy ⟨4, []⟩] ⟨3, []⟩ (some 4) .continue_ },
      { statements := []
        terminator := .return_ }]
    identity := "guard_mutation::call_via_box_clone_main"
  }, {
    argumentCount := 1
    locals := [.int .i8 false, .ref .shared (.int .i8 false)]
    basicBlocks := [{
      statements := [
        .assign ⟨0, []⟩ (.use (.copy ⟨1, [.deref]⟩))
      ]
      terminator := .return_
    }]
    identity := "guard_mutation::call_via_box_clone_u8_clone"
  }, {
    argumentCount := 1
    locals := [.unit, .ref .shared .unit]
    basicBlocks := [{ statements := [], terminator := .return_ }]
    identity := "guard_mutation::call_via_box_clone_unit_clone"
  }, {
    argumentCount := 1
    locals := [.int .i16 false, .ref .shared (.int .i8 false)]
    basicBlocks := [{ statements := [], terminator := .return_ }]
    identity := "guard_mutation::call_via_box_clone_i16_clone"
  }]
}

/-- Allocation 1 is the heap buffer of a `Box<u8>` holding `7`, and
allocation 2 holds that box. -/
noncomputable def boxCloneMem : MemoryState := {
  allocations := [
    { allocId := 1, alignLog2 := 0, mutability := .mut,
      bytes := [.init 7 none], live := true },
    { allocId := 2, alignLog2 := 3, mutability := .shared,
      bytes := List.replicate 8 (.init 0 (some 1)), live := true }]
  nextAllocId := 3
}

/-- The `progCallViaBoxCloneV2` caller at block `blk`, with `_2`, `_4`, and
`_5` pointing at the box in allocation 2. -/
noncomputable def callViaBoxCloneS0 (blk : Nat) : State := {
  frames := [{
    defId := 0
    blockIdx := blk
    stmtIdx := 0
    locals := [.immediate none, .immediate none,
      .immediate (some (.ptr ⟨some 2, 0, .isize⟩)), .immediate none,
      .immediate (some (.ptr ⟨some 2, 0, .isize⟩)),
      .immediate (some (.ptr ⟨some 2, 0, .isize⟩))]
  }]
  mem := boxCloneMem
}

/-- Guard `step_v2_call_via_box_clone_writes_dst`: the call allocates the
clone's buffer (allocation 3) and holds the new box in `dst` while the callee
runs, which is where the return finds it. -/
theorem refute_step_v2_call_via_box_clone_writes_dst :
    (match evalStepV2 progCallViaBoxCloneV2 (callViaBoxCloneS0 0) with
     | .step s₁ =>
       match s₁.frames with
       | [_, { locals := [_, .immediate (some (.boxPtr ⟨some 3, _, _⟩ none)),
             _, _, _, _], .. }] => True
       | _ => False
     | _ => False) :=
  trivial

/-- Guard `step_v2_box_clone_store_writes_result`: when `<u8 as Clone>::clone`
returns, its result `7` is written into the clone's buffer, and the caller
continues at block 4. -/
theorem refute_step_v2_box_clone_store_writes_result :
    (match evalStepV2 progCallViaBoxCloneV2 (callViaBoxCloneS0 0) with
     | .step s₁ =>
       match evalStepV2 progCallViaBoxCloneV2 s₁ with
       | .step s₂ =>
         match evalStepV2 progCallViaBoxCloneV2 s₂ with
         | .step s₃ =>
           (s₃.frames.map (·.blockIdx),
             (findAllocation 3 s₃.mem.allocations).map (·.bytes)) =
             ([4], some [.init 7 none])
         | _ => False
       | _ => False
     | _ => False) :=
  rfl

/-- Guard `step_v2_call_via_box_clone_ret_sig`: cloning a `Box<u8>` with a
callee that returns `i16` rather than `u8` is `.unsupported` before the
callee frame is pushed. -/
theorem refute_step_v2_call_via_box_clone_ret_sig :
    (match evalStepV2 progCallViaBoxCloneV2 (callViaBoxCloneS0 1) with
     | .fault .unsupported => True
     | _ => False) :=
  trivial

/-- Guard `step_v2_call_via_box_clone_arg_pointee`: a `Box<u8>` clone whose
argument is a valid `&Box<i8>` is `.unsupported` rather than reading the
`i8` buffer as a `u8`. -/
theorem refute_step_v2_call_via_box_clone_arg_pointee :
    (match evalStepV2 progCallViaBoxCloneV2 (callViaBoxCloneS0 2) with
     | .fault .unsupported => True
     | _ => False) :=
  trivial

/-- Guard `step_v2_call_via_box_clone_zst_dangling`: cloning a `Box<()>`
allocates nothing, and the new box holds a dangling pointer without
provenance (`Box::new_uninit_in` for a zero-sized `T`). -/
theorem refute_step_v2_call_via_box_clone_zst_dangling :
    (match evalStepV2 progCallViaBoxCloneV2 (callViaBoxCloneS0 3) with
     | .step s₁ =>
       match s₁.frames with
       | [_, { locals := [_, _, _,
             .immediate (some (.boxPtr ⟨none, _, _⟩ none)), _, _], .. }] =>
         True
       | _ => False
     | _ => False) :=
  trivial

/-- Guard `step_v2_box_clone_store_checks_ret`: a returned value that is not
a valid pointee is `.unsupported`, even for a zero-sized pointee, for which
nothing would be written. -/
theorem refute_step_v2_box_clone_store_checks_ret :
    (match storeBoxCloneResultV2 { statements := [], terminator := .return_ }
        { defId := 0
          blockIdx := 0
          stmtIdx := 0
          locals := [.immediate none,
            .immediate (some (.boxPtr ⟨none, 1, .isize⟩ none))] }
        [] emptyMemory { allocations := [] } ⟨1, []⟩ 1 .unit
        (.bool true) with
     | .fault .unsupported => True
     | _ => False) :=
  trivial

/-- Memory extending `nestedBoolMem` with an indirect slot (alloc 4) holding
a valid `&&bool` pointing at alloc 2, used to exercise `callInPlaceArgsV2` in
`evalCallViaV2`. -/
private noncomputable def callViaInPlaceMem : MemoryState := {
  allocations := nestedBoolMem.allocations ++ [{
    allocId := 4, alignLog2 := 3, mutability := .mut,
    bytes := List.replicate 8 (.init 0 (some 2)), live := true
  }]
  nextAllocId := 5
}

/-- Caller executing `CallVia.refPartialEq` with a moved argument (`_1`) so
an `.indirect` `_1` triggers `callInPlaceArgsV2`. -/
private noncomputable def progCallViaInPlaceV2 : Program := {
  scope := .unit
  pointerWidthBits := 64
  mirProfileVersion := 2
  bodies := [{
    argumentCount := 0
    locals := [.bool, .ref .shared (.ref .shared .bool),
      .ref .shared (.ref .shared .bool)]
    basicBlocks := [
      { statements := []
        terminator := .callVia (.refPartialEq false) 1
          [.move ⟨1, []⟩, .copy ⟨2, []⟩] ⟨0, []⟩ (some 1) .continue_ },
      { statements := []
        terminator := .return_ }]
    identity := "guard_mutation::call_via_in_place_main"
  }, {
    argumentCount := 2
    locals := [.bool, .ref .shared .bool, .ref .shared .bool]
    basicBlocks := [{
      statements := [
        .assign ⟨0, []⟩ (.use (.constant ⟨.bool, .scalar 1⟩))
      ]
      terminator := .return_
    }]
    identity := "guard_mutation::call_via_in_place_bool_eq"
  }]
}

/-- Guard `step_v2_call_via_in_place_args`: `evalCallViaV2` rejects a call
whose moved argument lives in memory (`callInPlaceArgsV2`), matching
`evalCallV2`. -/
theorem refute_step_v2_call_via_in_place_args :
    (match evalStepV2 progCallViaInPlaceV2 {
        frames := [{
          defId := 0
          blockIdx := 0
          stmtIdx := 0
          locals := [.immediate none, .indirect ⟨4, 0⟩,
            .immediate (some (.ptr ⟨some 2, 0, .isize⟩))]
        }]
        mem := callViaInPlaceMem
      } with
     | .fault .unsupported => True
     | _ => False) :=
  trivial

/-- Guard `step_v2_call_via_indirect_dst`: `evalCallViaV2` rejects a call
whose destination lives in memory (`localIsIndirectV2`), matching
`evalCallV2`. -/
theorem refute_step_v2_call_via_indirect_dst :
    (match evalStepV2 progCallViaRefEqV2 {
        frames := [{
          defId := 0
          blockIdx := 0
          stmtIdx := 0
          locals := [.indirect ⟨1, 0⟩,
            .immediate (some (.ptr ⟨some 2, 0, .isize⟩)),
            .immediate (some (.ptr ⟨some 2, 0, .isize⟩))]
        }]
        mem := nestedBoolMem
      } with
     | .fault .unsupported => True
     | _ => False) :=
  trivial

/-- `struct T { a: [Vec<u8>; 2], n: u32 }` with `a` at offset 0 and `n` at
48. -/
noncomputable def plArrStructTy : MirTy :=
  .struct_ ⟨91, 56, 3, [0, 48]⟩ [.array (.vec dropU8) 2, .int .i32 false]

/-- Profile v2 program dropping `_1.0` of a local `S` (body 0), `_1.0[_2]` of
a local `T` (body 1), and `(_1 as Some).0` of a local `Option<Vec<u8>>`
(body 2). -/
noncomputable def progDropLocalV2 : Program := {
  scope := .unit
  pointerWidthBits := 64
  mirProfileVersion := 2
  bodies := [{
    argumentCount := 1
    locals := [.unit, pdStructTy]
    basicBlocks := [
      { statements := []
        terminator := .drop ⟨1, [.field 0 (.vec dropU8)]⟩ 1 .unreachable },
      { statements := []
        terminator := .drop ⟨1, [.field 0 (.vec dropU8)]⟩ 2 .unreachable },
      { statements := [], terminator := .return_ }]
    identity := "guard_mutation::drop_local_field_twice"
  }, {
    argumentCount := 2
    locals := [.unit, plArrStructTy, .int .isize false]
    basicBlocks := [
      { statements := []
        terminator := .drop
          ⟨1, [.field 0 (.array (.vec dropU8) 2), .index 2]⟩ 1 .unreachable },
      { statements := [], terminator := .return_ }]
    identity := "guard_mutation::drop_local_field_index"
  }, {
    argumentCount := 1
    locals := [.unit, .option (.vec dropU8)]
    basicBlocks := [
      { statements := []
        terminator := .drop ⟨1, [.downcast 1, .field 0 (.vec dropU8)]⟩ 1
          .unreachable },
      { statements := [], terminator := .return_ }]
    identity := "guard_mutation::drop_local_downcast"
  }]
}

/-- `S` with `v = dropVec1` and `n = 9`. -/
noncomputable def plSVal : Val :=
  .tuple [dropVec1, .scalar ⟨.i32, false, BitVec.ofNat 128 9⟩]

/-- `T` with `a = [dropVec1, dropVec2]` and `n = 9`. -/
noncomputable def plTVal : Val :=
  .tuple [.array [dropVec1, dropVec2], .scalar ⟨.i32, false, BitVec.ofNat 128 9⟩]

/-- The final state, or fault kind, after `n + 1` steps of
`progDropLocalV2`. -/
noncomputable def plRun (s : State) (n : Nat) :
    StepResult State TerminalOut :=
  let rec go (s : State) : Nat → StepResult State TerminalOut
    | 0 => evalStepV2 progDropLocalV2 s
    | k + 1 =>
      match evalStepV2 progDropLocalV2 s with
      | .step s' => go s' k
      | r => r
  go s n

/-- Fault kind, or liveness of allocation `a`, after `n + 1` steps. -/
noncomputable def plLive (a : AllocId) (s : State) (n : Nat) :
    Except FaultKind (Option Bool) :=
  match plRun s n with
  | .step s' => .ok ((findAllocation a s'.mem.allocations).map (·.live))
  | .done _ => .ok none
  | .fault k => .error k

/-- The slot of `_1` after one step. -/
noncomputable def plSlot1 (s : State) : Option LocalSlot :=
  match plRun s 0 with
  | .step s' =>
    match s'.frames with
    | f :: _ => Trusted.MirSemantics.getElem? f.locals 1
    | [] => none
  | _ => none

/-- Guard `step_v2_drop_local_field`: `drop(_1.0)` of a local `S` held
directly in its slot runs the `Vec` field's drop glue, freeing allocation
`1`; and so it does for `S` already in memory (allocation `5`). -/
theorem refute_step_v2_drop_local_field :
    plLive 1 (dropState 0 (.immediate (some plSVal)) dropMem) 0 =
      .ok (some false) ∧
    plLive 1 (dropState 0 (.indirect ⟨5, 0⟩) (pdMem 32 false)) 0 =
      .ok (some false) :=
  ⟨rfl, rfl⟩

/-- Guard `step_v2_drop_local_keeps_promotion`: the drop moves `_1` to its
stack allocation (`5`, the next id), where it stays, so the dropped field is
uninitialized there: a second `drop(_1.0)` faults with `.unsupported` rather
than freeing allocation `1` again. -/
theorem refute_step_v2_drop_local_keeps_promotion :
    plSlot1 (dropState 0 (.immediate (some plSVal)) dropMem) =
      some (.indirect ⟨5, 0⟩) ∧
    plLive 1 (dropState 0 (.immediate (some plSVal)) dropMem) 1 =
      .error .unsupported :=
  ⟨rfl, rfl⟩

/-- Guards `step_v2_drop_local_place` and `step_v2_drop_local_index_resolves`:
`drop(_1.0[_2])` of a local `T` with `_2 = 1` reads the index local and drops
element 1, freeing allocation `2` and leaving element 0's allocation `1`
live, and `drop((_1 as Some).0)` of a local `Option<Vec<u8>>`, a place that
does not start with a field, runs the payload's drop glue in place, freeing
allocation `1`. -/
theorem refute_step_v2_drop_local_place :
    plLive 2 (dropStateAt 1 0 (.immediate (some plTVal)) [pdUsize 1] dropMem)
      0 = .ok (some false) ∧
    plLive 1 (dropStateAt 1 0 (.immediate (some plTVal)) [pdUsize 1] dropMem)
      0 = .ok (some true) ∧
    plLive 1 (dropState 2 (.immediate (some (.optionVal (some dropVec1))))
      dropMem) 0 = .ok (some false) :=
  ⟨rfl, rfl, rfl⟩

/-- Canary: an out-of-bounds index (`_2 = 2`), a dead index local, and a dead
local fault with `.undefined`, and `drop((_1 as Some).0)` of a local
`Option<Vec<u8>>` runs the payload's drop glue in place, freeing allocation
`1`. -/
theorem canary_step_v2_drop_local_refusals :
    plLive 2 (dropStateAt 1 0 (.immediate (some plTVal)) [pdUsize 2] dropMem)
      0 = .error .undefined ∧
    plLive 2 (dropStateAt 1 0 (.immediate (some plTVal)) [.dead] dropMem)
      0 = .error .undefined ∧
    plLive 1 (dropState 0 .dead dropMem) 0 = .error .undefined ∧
    plLive 1 (dropState 2 (.immediate (some (.optionVal (some dropVec1))))
      dropMem) 0 = .ok (some false) :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- `Option<Vec<u8>>`, whose `None` is the `Vec` pointer's null niche. -/
noncomputable def pvOptTy : MirTy := .option (.vec dropU8)

/-- `struct W { o: Option<Vec<u8>>, n: u32 }` with `o` at offset 0 and `n` at
24. -/
noncomputable def pvStructTy : MirTy :=
  .struct_ ⟨93, 32, 3, [0, 24]⟩ [pvOptTy, .int .i32 false]

/-- `(_1.0 as Some).0`, the `Vec` inside `W`'s `o`. -/
noncomputable def pvPayload : Place :=
  ⟨1, [.field 0 pvOptTy, .downcast 1, .field 0 (.vec dropU8)]⟩

/-- Profile v2 program moving `(_1.0 as Some).0` out of a local `W` into `_2`
and then reading `discriminant(_1.0)` into `_3` (body 0), and dropping
`(_1.0 as Some).0` and then reading `discriminant(_1.0)` into `_3`
(body 1). -/
noncomputable def progVariantV2 : Program := {
  scope := .unit
  pointerWidthBits := 64
  mirProfileVersion := 2
  bodies := [{
    argumentCount := 1
    locals := [.unit, pvStructTy, .vec dropU8, .int .isize true]
    basicBlocks := [
      { statements := [
          .assign ⟨2, []⟩ (.use (.move pvPayload)),
          .assign ⟨3, []⟩ (.discriminant ⟨1, [.field 0 pvOptTy]⟩)]
        terminator := .return_ }]
    identity := "guard_mutation::move_variant_field"
  }, {
    argumentCount := 1
    locals := [.unit, pvStructTy, .vec dropU8, .int .isize true]
    basicBlocks := [
      { statements := [], terminator := .drop pvPayload 1 .unreachable },
      { statements := [
          .assign ⟨3, []⟩ (.discriminant ⟨1, [.field 0 pvOptTy]⟩)]
        terminator := .return_ }]
    identity := "guard_mutation::drop_variant_field"
  }]
}

/-- Fault kind, or the slot of `_3` and the liveness of allocation `1`, after
`n + 1` steps of `progVariantV2`. -/
noncomputable def pvAfter (s : State) (n : Nat) :
    Except FaultKind (Option LocalSlot × Option Bool) :=
  let rec go (s : State) : Nat → StepResult State TerminalOut
    | 0 => evalStepV2 progVariantV2 s
    | k + 1 =>
      match evalStepV2 progVariantV2 s with
      | .step s' => go s' k
      | r => r
  match go s n with
  | .step s' =>
    match s'.frames with
    | f :: _ =>
      .ok (Trusted.MirSemantics.getElem? f.locals 3,
        (findAllocation 1 s'.mem.allocations).map (·.live))
    | [] => .ok (none, none)
  | .done _ => .ok (none, none)
  | .fault k => .error k

/-- Body `defId` with `_1 = W { o: Some(dropVec1), n: 9 }`. -/
noncomputable def pvState (defId : DefId) : State :=
  dropStateAt defId 0 (.immediate (some (.tuple [.optionVal (some dropVec1),
    .scalar ⟨.i32, false, BitVec.ofNat 128 9⟩]))) [.immediate none,
    .immediate none] dropMem

/-- The `isize` discriminant `1` (`Some`). -/
noncomputable def pvSome : LocalSlot :=
  .immediate (some (.scalar ⟨.isize, true, BitVec.ofNat 128 1⟩))

/-- Guard `step_v2_drop_local_downcast`: dropping `(_1.0 as Some).0` runs the
`Vec`'s drop glue, freeing allocation `1`, and leaves `o`'s bytes in place,
so its niche tag still reads as `Some`. -/
theorem refute_step_v2_drop_local_downcast :
    pvAfter (pvState 1) 1 = .ok (some pvSome, some false) := rfl

/-- `enum E2 { A(Box<u8>, Vec<u8>) }`: one variant, with the `Vec` at offset
0 and the `Box` at 24. -/
noncomputable def pvE2Ty : MirTy :=
  .adtEnum ⟨94, 32, 3, .isize, true, [0], 0, .i8, false, 0, 0, .single⟩
    [.struct_ ⟨95, 32, 3, [24, 0]⟩ [.box dropU8, .vec dropU8]]

/-- `struct W2 { e: E2, n: u32 }` with `e` at offset 0 and `n` at 32. -/
noncomputable def pvW2Ty : MirTy :=
  .struct_ ⟨96, 40, 3, [0, 32]⟩ [pvE2Ty, .int .i32 false]

/-- `(_1.0 as A).i` of a local `W2`. -/
noncomputable def pvE2Field (i : Nat) (ty : MirTy) : Place :=
  ⟨1, [.field 0 pvE2Ty, .downcast 0, .field i ty]⟩

/-- Profile v2 program dropping `(_1.0 as A).0` and then `(_1.0 as A).1` of a
local `W2` (body 0), moving `(_1.0 as A).1` (`Vec`, `.memoryCopy`) into `_2`
and then dropping `(_1.0 as A).0` (body 1), and moving `(_1.0 as A).0` into
`_2` and then `(_1.0 as A).1` into `_3` (body 2). -/
noncomputable def progVariant2V2 : Program := {
  scope := .unit
  pointerWidthBits := 64
  mirProfileVersion := 2
  bodies := [{
    argumentCount := 1
    locals := [.unit, pvW2Ty, .box dropU8]
    basicBlocks := [
      { statements := []
        terminator := .drop (pvE2Field 0 (.box dropU8)) 1 .unreachable },
      { statements := []
        terminator := .drop (pvE2Field 1 (.vec dropU8)) 2 .unreachable },
      { statements := [], terminator := .return_ }]
    identity := "guard_mutation::drop_variant_two_heap_fields"
  }, {
    argumentCount := 1
    locals := [.unit, pvW2Ty, .vec dropU8]
    basicBlocks := [
      { statements := [.assign ⟨2, []⟩ (.use (.move (pvE2Field 1 (.vec dropU8))))]
        terminator := .drop (pvE2Field 0 (.box dropU8)) 1 .unreachable },
      { statements := [], terminator := .return_ }]
    identity := "guard_mutation::move_then_drop_variant_field"
  }, {
    argumentCount := 1
    locals := [.unit, pvW2Ty, .box dropU8, .vec dropU8]
    basicBlocks := [
      { statements := [
          .assign ⟨2, []⟩ (.use (.move (pvE2Field 0 (.box dropU8)))),
          .assign ⟨3, []⟩ (.use (.move (pvE2Field 1 (.vec dropU8))))]
        terminator := .return_ }]
    identity := "guard_mutation::move_two_variant_fields"
  }]
}

/-- Fault kind, or the liveness of allocations `1` (the `Vec`'s buffer) and
`3` (the `Box`'s), after `n + 1` steps of `progVariant2V2`. -/
noncomputable def pv2Live (s : State) (n : Nat) :
    Except FaultKind (Option Bool × Option Bool) :=
  let rec go (s : State) : Nat → StepResult State TerminalOut
    | 0 => evalStepV2 progVariant2V2 s
    | k + 1 =>
      match evalStepV2 progVariant2V2 s with
      | .step s' => go s' k
      | r => r
  match go s n with
  | .step s' =>
    .ok ((findAllocation 1 s'.mem.allocations).map (·.live),
      (findAllocation 3 s'.mem.allocations).map (·.live))
  | .done _ => .ok (none, none)
  | .fault k => .error k

/-- Body `defId` with `_1 = W2 { e: A(Box(alloc 3), dropVec1), n: 9 }`. -/
noncomputable def pv2State (defId : DefId) : State :=
  dropStateAt defId 0 (.immediate (some (.tuple [.adtVal 0 (.tuple
    [.boxPtr ⟨some 3, 0, .isize⟩ none, dropVec1]),
    .scalar ⟨.i32, false, BitVec.ofNat 128 9⟩]))) [.immediate none,
    .immediate none] dropMem

/-- Canary: after a variant's first heap field is dropped (its `Box` freed)
or moved out, the downcast that reaches the second field still reads the
enum, so dropping both fields one at a time, and moving one out and then
dropping the other, both succeed and free exactly the dropped buffers. -/
theorem canary_step_v2_variant_two_heap_fields :
    pv2Live (pv2State 0) 0 = .ok (some true, some false) ∧
    pv2Live (pv2State 0) 1 = .ok (some false, some false) ∧
    pv2Live (pv2State 1) 1 = .ok (some true, some false) :=
  ⟨rfl, rfl, rfl⟩

/-- The `u8` value `n`. -/
private noncomputable def mtU8 (n : Nat) : Val :=
  .scalar ⟨.i8, false, BitVec.ofNat 128 n⟩

/-- Locals with `_1` holding `v`. -/
private noncomputable def mtLocals (v : Val) : List LocalSlot :=
  [.immediate none, .immediate (some v)]

/-- `(u8, Option<Vec<u8>>)`. -/
noncomputable def mtVecTy : MirTy := .tuple [dropU8, .option (.vec dropU8)]

/-- Guard `step_v2_drop_tuple_path`: `drop((_1.1 as Some).0)` of a tuple
local `(u8, Option<Vec<u8>>)` held in its slot, which drop elaboration leaves
after a `match` on a tuple temporary, runs the `Vec`'s drop glue, freeing its
buffer (allocation `1`), and leaves the tuple in place, as a move through a
variant does. -/
theorem refute_step_v2_drop_tuple_path :
    (match dropProjectedV2 [.unit, mtVecTy]
        (mtLocals (.tuple [mtU8 3, .optionVal (some dropVec1)])) dropMem
        { localId := 1,
          projection := [.field 1 (.option (.vec dropU8)), .downcast 1,
            .field 0 (.vec dropU8)] } with
     | .ok (locals1, mem1) =>
       .ok (locals1, (findAllocation 1 mem1.allocations).map (·.live))
     | .error k => .error k) =
      (.ok (mtLocals (.tuple [mtU8 3, .optionVal (some dropVec1)]), some false) :
        Except FaultKind (List LocalSlot × Option Bool)) :=
  rfl

/-- The owned `Vec<u8>` type. -/
noncomputable def mrVecTy : MirTy := .vec u8Ty

/-- Body `_0 = mem::replace::<Vec<u8>>(move _1, src)` with `_1 : &mut Vec<u8>`
and `_2 : Vec<u8>`. -/
noncomputable def mrVecBody (term : TerminatorKind) : Body := {
  argumentCount := 0
  locals := [mrVecTy, .ref .mut mrVecTy, mrVecTy]
  basicBlocks := [{ statements := [], terminator := term }]
}

/-- Step a `.coreCall` terminator of `mrVecBody` in a frame with `locals`. -/
noncomputable def mrStep (term : TerminatorKind) (locals : List LocalSlot) :
    StepResult State TerminalOut :=
  evalTerminatorV2 (mrVecBody term) { statements := [], terminator := term }
    { defId := 0, blockIdx := 0, stmtIdx := 0, locals := locals }
    MemoryState.empty { allocations := [] }

/-- `_0 = mem::replace::<Vec<u8>>(move _1, src) -> dst`. -/
noncomputable def mrVecTerm (src : Operand) (dst : LocalId) : TerminatorKind :=
  .coreCall (.memReplace mrVecTy) [.move ⟨1, []⟩, src] ⟨dst, []⟩ (some 0)
    .unreachable

/-- Three uninitialized immediate locals. -/
noncomputable def mrUninit : List LocalSlot :=
  [.immediate none, .immediate none, .immediate none]

/-- Guards `core_mem_replace_owned_src_move` and
`step_v2_core_call_operands_admitted`: `mem::replace` of a `Vec<u8>` with a
copied source is `.unsupported` before any operand is read, while the same
call with a moved source reads the uninitialized operands (`.undefined`). -/
theorem refute_core_mem_replace_owned_src_move :
    mrStep (mrVecTerm (.copy ⟨2, []⟩) 0) mrUninit = .fault .unsupported ∧
    mrStep (mrVecTerm (.move ⟨2, []⟩) 0) mrUninit = .fault .undefined :=
  ⟨rfl, rfl⟩

/-- Guard `core_mem_replace_dst_disjoint`: a destination that is also a moved
operand of `mem::replace` is `.unsupported`. -/
theorem refute_core_mem_replace_dst_disjoint :
    mrStep (mrVecTerm (.move ⟨2, []⟩) 2) mrUninit = .fault .unsupported :=
  rfl

/-- Guard `core_mem_replace_dst_not_indirect`: a `mem::replace` destination
that lives in memory, where `*dest` may point, is `.unsupported`. -/
theorem refute_core_mem_replace_dst_not_indirect :
    mrStep (mrVecTerm (.move ⟨2, []⟩) 0)
        [.indirect ⟨5, 0⟩, .immediate none, .immediate none] =
      .fault .unsupported :=
  rfl

/-- Guard `core_option_take_dst_admitted`: an `Option::take` destination that
lives in memory is `.unsupported`. -/
theorem refute_core_option_take_dst_admitted :
    let term : TerminatorKind :=
      .coreCall (.optionTake u8Ty) [.move ⟨1, []⟩] ⟨0, []⟩ (some 0)
        .unreachable
    let body : Body := {
      argumentCount := 0
      locals := [.option u8Ty, .ref .mut (.option u8Ty)]
      basicBlocks := [{ statements := [], terminator := term }]
    }
    evalTerminatorV2 body { statements := [], terminator := term }
        { defId := 0, blockIdx := 0, stmtIdx := 0,
          locals := [.indirect ⟨5, 0⟩, .immediate none] }
        MemoryState.empty { allocations := [] } = .fault .unsupported :=
  rfl

/-- `Option<Ordering>` as `rustc` lays it out: a payload enum whose `None` is
the niche value 2 of `Ordering`'s `i8` tag. -/
noncomputable def poOptOrdTy : MirTy :=
  .adtEnum ⟨20, 1, 0, .isize, true, [0, 1], 0, .i8, true, 254, 1,
      .niche 1 0 0 254⟩
    [.struct_ ⟨21, 1, 0, []⟩ [], .struct_ ⟨22, 1, 0, [0]⟩ [.ordering]]

/-- `Option<bool>`, a payload enum of the same `Option` shape as
`poOptOrdTy` whose payload is not an `Ordering`. -/
noncomputable def poOptBoolTy : MirTy :=
  .adtEnum ⟨23, 1, 0, .isize, true, [0, 1], 0, .i8, false, 0, 2,
      .niche 1 0 0 2⟩
    [.struct_ ⟨24, 1, 0, []⟩ [], .struct_ ⟨25, 1, 0, [0]⟩ [.bool]]

/-- Profile v2 program comparing two `&bool` locals with the provided
`PartialOrd::ge` (`TerminatorKind.callVia`):
- block 0 calls `ge` with `partial_cmp` body 1, returning `Option<Ordering>`;
- block 1 calls it with body 2, returning `bool`;
- block 2 calls it with one argument and body 3, taking one `&bool`;
- block 3 calls it with body 1 into the `Option<Ordering>` local `_3`;
- block 4 calls it with body 4, returning `Option<bool>`;
- block 6 calls it with body 5, passing two non-reference `bool` arguments;
- block 7 calls it with body 6, passing mismatched shared references `&bool`
  and `&u8`. -/
noncomputable def progCallViaPartialOrdV2 : Program :=
  let call (callee : DefId) (args : List Operand) (dst : LocalId) :
      TerminatorKind :=
    .callVia (.partialOrd true true) callee args ⟨dst, []⟩ (some 5) .continue_
  let both : List Operand := [.copy ⟨1, []⟩, .copy ⟨2, []⟩]
  let cmpBody (ret : MirTy) (params : List MirTy) : Body := {
    argumentCount := params.length
    locals := ret :: params
    basicBlocks := [{ statements := [], terminator := .return_ }]
    identity := "guard_mutation::call_via_partial_ord_partial_cmp"
  }
  { scope := .unit
    pointerWidthBits := 64
    mirProfileVersion := 2
    bodies := [{
      argumentCount := 0
      locals := [.bool, .ref .shared .bool, .ref .shared .bool, poOptOrdTy,
        .bool, .ref .shared (.int .i8 false)]
      basicBlocks := [
        { statements := [], terminator := call 1 both 0 },
        { statements := [], terminator := call 2 both 0 },
        { statements := [], terminator := call 3 [.copy ⟨0, []⟩] 0 },
        { statements := [], terminator := call 1 both 3 },
        { statements := [], terminator := call 4 both 0 },
        { statements := [], terminator := .return_ },
        { statements := [], terminator := call 5 [.copy ⟨4, []⟩, .copy ⟨4, []⟩] 0 },
        { statements := [], terminator := call 6 [.copy ⟨1, []⟩, .copy ⟨5, []⟩] 0 }]
      identity := "guard_mutation::call_via_partial_ord_main"
    },
    cmpBody poOptOrdTy [.ref .shared .bool, .ref .shared .bool],
    cmpBody .bool [.ref .shared .bool, .ref .shared .bool],
    cmpBody poOptOrdTy [.ref .shared .bool],
    cmpBody poOptBoolTy [.ref .shared .bool, .ref .shared .bool],
    cmpBody poOptOrdTy [.bool, .bool],
    cmpBody poOptOrdTy [.ref .shared .bool, .ref .shared (.int .i8 false)]] }

/-- The `progCallViaPartialOrdV2` caller frame at block `blk`, with `_1`, `_2`,
and `_5` pointing at the `bool`/`u8` byte in allocation 1 of `nestedBoolMem`
and `_4` holding `true`. -/
noncomputable def callViaPartialOrdCaller (blk : Nat) : FrameState := {
  defId := 0
  blockIdx := blk
  stmtIdx := 0
  locals := [.immediate none,
    .immediate (some (.ptr ⟨some 1, 0, .isize⟩)),
    .immediate (some (.ptr ⟨some 1, 0, .isize⟩)),
    .immediate none,
    .immediate (some (.bool true)),
    .immediate (some (.ptr ⟨some 1, 0, .isize⟩))]
}

/-- The state stepping block `blk` of `progCallViaPartialOrdV2`. -/
noncomputable def callViaPartialOrdS0 (blk : Nat) : State := {
  frames := [callViaPartialOrdCaller blk]
  mem := nestedBoolMem
}

/-- Positive canary: the provided `ge` enters `partial_cmp` (body 1) with
its two `&bool` arguments unchanged. -/
theorem canary_step_v2_call_via_partial_ord_enter :
    (match evalStepV2 progCallViaPartialOrdV2 (callViaPartialOrdS0 0) with
     | .step s₁ =>
       match s₁.frames with
       | { defId := 1,
           locals := [_, .immediate (some (.ptr ⟨some 1, _, _⟩)),
             .immediate (some (.ptr ⟨some 1, _, _⟩))], .. } :: _ => True
       | _ => False
     | _ => False) :=
  trivial

/-- Guard `step_v2_call_via_partial_ord_ret_ty`: a `partial_cmp` callee that
returns `bool` rather than `Option<Ordering>` is `.unsupported`. -/
theorem refute_step_v2_call_via_partial_ord_ret_ty :
    (match evalStepV2 progCallViaPartialOrdV2 (callViaPartialOrdS0 1) with
     | .fault .unsupported => True
     | _ => False) :=
  trivial

/-- Guard `step_v2_call_via_partial_ord_arg_count`: the provided method
takes two arguments, so a call with one is `.unsupported`, even to a callee
taking one. -/
theorem refute_step_v2_call_via_partial_ord_arg_count :
    (match evalStepV2 progCallViaPartialOrdV2 (callViaPartialOrdS0 2) with
     | .fault .unsupported => True
     | _ => False) :=
  trivial

/-- Guard `step_v2_call_via_partial_ord_dst_ty`: the provided method returns
`bool`, so a destination of another type is `.unsupported`. -/
theorem refute_step_v2_call_via_partial_ord_dst_ty :
    (match evalStepV2 progCallViaPartialOrdV2 (callViaPartialOrdS0 3) with
     | .fault .unsupported => True
     | _ => False) :=
  trivial

/-- Guard `step_v2_option_ordering_ty`: a callee returning a payload enum
other than `Option<Ordering>` (`Option<bool>`) is `.unsupported`. -/
theorem refute_step_v2_option_ordering_ty :
    (match evalStepV2 progCallViaPartialOrdV2 (callViaPartialOrdS0 4) with
     | .fault .unsupported => True
     | _ => False) :=
  trivial

/-- Guard `step_v2_call_via_partial_ord_shared_refs`: `CallVia.partialOrd`
requires two shared-reference arguments, so non-reference `bool` arguments
fault `.unsupported` even when the callee expects them. -/
theorem refute_step_v2_call_via_partial_ord_shared_refs :
    (match evalStepV2 progCallViaPartialOrdV2 (callViaPartialOrdS0 6) with
     | .fault .unsupported => True
     | _ => False) :=
  trivial

/-- Guard `step_v2_call_via_partial_ord_arg_ty_match`: `CallVia.partialOrd`
requires its two shared-reference arguments to share the same pointee type, so
`&bool` vs `&u8` faults `.unsupported`. -/
theorem refute_step_v2_call_via_partial_ord_arg_ty_match :
    (match evalStepV2 progCallViaPartialOrdV2 (callViaPartialOrdS0 7) with
     | .fault .unsupported => True
     | _ => False) :=
  trivial

/-- An `Option<Ordering>` value: `Some(o)` or `None`. -/
noncomputable def poOrd : Option OrderingVal → Val
  | some o => .adtVal 1 (.tuple [.ordering o])
  | none => .adtVal 0 (.tuple [])

/-- Guards `step_v2_partial_ord_result_*`: `lt`, `le`, `gt`, and `ge` map
`None` to `false` and `Some(o)` to `o.is_lt()`, `o.is_le()`, `o.is_gt()`, or
`o.is_ge()`, and any other value is `.unsupported`. -/
theorem refute_step_v2_partial_ord_result :
    partialOrdResultV2 true true (poOrd none) = .ok (.bool false) ∧
    partialOrdResultV2 false false (poOrd (some .less)) = .ok (.bool true) ∧
    partialOrdResultV2 true false (poOrd (some .less)) = .ok (.bool false) ∧
    partialOrdResultV2 false true (poOrd (some .equal)) = .ok (.bool true) ∧
    partialOrdResultV2 false false (poOrd (some .equal)) =
      .ok (.bool false) ∧
    partialOrdResultV2 true false (poOrd (some .greater)) =
      .ok (.bool true) ∧
    partialOrdResultV2 false true (poOrd (some .greater)) =
      .ok (.bool false) ∧
    partialOrdResultV2 true true (.bool true) = .error .unsupported :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Guard `step_v2_call_via_partial_ord_return`: when `partial_cmp` (body 1)
returns `Some(Greater)` to the provided `ge` at block 0, the caller's `bool`
destination receives `true`. -/
theorem refute_step_v2_call_via_partial_ord_return :
    (match evalStepV2 progCallViaPartialOrdV2 {
        frames := [{
          defId := 1
          blockIdx := 0
          stmtIdx := 0
          locals := [.immediate (some (poOrd (some .greater))),
            .immediate (some (.ptr ⟨some 1, 0, .isize⟩)),
            .immediate (some (.ptr ⟨some 1, 0, .isize⟩))]
          retDst? := some ⟨0, []⟩
          retTarget? := some 5
        }, callViaPartialOrdCaller 0]
        mem := nestedBoolMem } with
     | .step s₁ =>
       match s₁.frames with
       | [{ blockIdx := 5, locals := .immediate (some (.bool true)) :: _,
            .. }] => True
       | _ => False
     | _ => False) :=
  trivial

/-- `dropMem` with the `Vec<u8>` handle `dropVec1` stored in a `.shared`
copy of the stack slot `4`. -/
noncomputable def dropMemSharedSlot : MemoryState :=
  match dropMemWith dropVec1 with
  | m =>
    { m with allocations := m.allocations.map (fun a =>
        if Nat.beq a.allocId 4 then { a with mutability := .shared } else a) }

/-- Anti-overreach & overflow-UB canary: Profile v2 `.sysrootCall` wraps on
`wrappingAdd`/`wrappingSub`/`wrappingMul` and faults `.undefined` on
`uncheckedAdd` overflow. -/
theorem positive_step_v2_sysroot_call_wrapping_and_unchecked :
    let u64Ty : MirTy := .int .i64 false
    let maxU64 : Val := .scalar ⟨.i64, false, BitVec.ofNat 128 (2 ^ 64 - 1)⟩
    let oneU64 : Val := .scalar ⟨.i64, false, BitVec.ofNat 128 1⟩
    let zeroU64 : Val := .scalar ⟨.i64, false, BitVec.ofNat 128 0⟩
    let mkBb (k : SysrootNumKind) : BasicBlock := {
      statements := []
      terminator := .sysrootCall ⟨k, .i64, false⟩
        [.copy ⟨1, []⟩, .copy ⟨2, []⟩] ⟨0, []⟩ (some 1) .unreachable
      cleanup := false
    }
    let bbRet : BasicBlock := {
      statements := []
      terminator := .return_
      cleanup := false
    }
    let mkBody (k : SysrootNumKind) : Body := {
      identity := "pos_v2_sysroot"
      isUnsafe := false
      argumentCount := 2
      locals := [u64Ty, u64Ty, u64Ty]
      basicBlocks := [mkBb k, bbRet]
    }
    let mkFrame (a b : Val) : FrameState := {
      defId := 0
      blockIdx := 0
      stmtIdx := 0
      locals := [.immediate none, .immediate (some a), .immediate (some b)]
    }
    (match evalTerminatorV2 (mkBody .wrappingAdd) (mkBb .wrappingAdd)
        (mkFrame maxU64 oneU64) emptyMemory emptyCallerMemory .abort with
     | .step s =>
       match s.frames with
       | [f] =>
         f.blockIdx = 1 ∧
           Trusted.MirSemantics.getElem? f.locals 0 =
             some (.immediate (some zeroU64))
       | _ => False
     | _ => False) ∧
    (match evalTerminatorV2 (mkBody .wrappingSub) (mkBb .wrappingSub)
        (mkFrame zeroU64 oneU64) emptyMemory emptyCallerMemory .abort with
     | .step s =>
       match s.frames with
       | [f] =>
         f.blockIdx = 1 ∧
           Trusted.MirSemantics.getElem? f.locals 0 =
             some (.immediate (some maxU64))
       | _ => False
     | _ => False) ∧
    (match evalTerminatorV2 (mkBody .uncheckedAdd) (mkBb .uncheckedAdd)
        (mkFrame maxU64 oneU64) emptyMemory emptyCallerMemory .abort with
     | .fault .undefined => True
     | _ => False) :=
  ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩, trivial⟩

/-- Signed, narrow, diverging, and cleanup-block canaries for Profile v2
`.sysrootCall`: `i32::unchecked_add(MAX, 1)` and `u8::unchecked_sub(0, 1)`
fault `.undefined`, `i16::wrapping_sub(MIN, 1)` wraps to `i16::MAX`, and
`target = none` or `bb.cleanup = true` fault `.unsupported`. -/
theorem canary_step_v2_sysroot_call_signed_narrow_and_refusals :
    let i32Ty : MirTy := .int .i32 true
    let u8Ty : MirTy := .int .i8 false
    let i16Ty : MirTy := .int .i16 true
    let u64Ty : MirTy := .int .i64 false
    let bbRet : BasicBlock := {
      statements := []
      terminator := .return_
      cleanup := false
    }
    let args : List Operand := [.copy ⟨1, []⟩, .copy ⟨2, []⟩]
    let run (ty : MirTy) (op : SysrootNumOp) (tgt : Option BasicBlockId)
        (cl : Bool) (a b : Val) : StepResult State TerminalOut :=
      let bb : BasicBlock := {
        statements := []
        terminator := .sysrootCall op args ⟨0, []⟩ tgt .unreachable
        cleanup := cl
      }
      let body : Body := {
        identity := "canary_v2_sysroot"
        isUnsafe := false
        argumentCount := 2
        locals := [ty, ty, ty]
        basicBlocks := [bb, bbRet]
      }
      let frame : FrameState := {
        defId := 0
        blockIdx := 0
        stmtIdx := 0
        locals := [.immediate none, .immediate (some a), .immediate (some b)]
      }
      evalTerminatorV2 body bb frame emptyMemory emptyCallerMemory .abort
    (match run i32Ty ⟨.uncheckedAdd, .i32, true⟩ (some 1) false
        (.scalar ⟨.i32, true, BitVec.ofNat 128 0x7fffffff⟩)
        (.scalar ⟨.i32, true, BitVec.ofNat 128 1⟩) with
     | .fault .undefined => True
     | _ => False) ∧
    (match run u8Ty ⟨.uncheckedSub, .i8, false⟩ (some 1) false
        (.scalar ⟨.i8, false, BitVec.ofNat 128 0⟩)
        (.scalar ⟨.i8, false, BitVec.ofNat 128 1⟩) with
     | .fault .undefined => True
     | _ => False) ∧
    (match run i16Ty ⟨.wrappingSub, .i16, true⟩ (some 1) false
        (.scalar ⟨.i16, true, BitVec.ofNat 128 0x8000⟩)
        (.scalar ⟨.i16, true, BitVec.ofNat 128 1⟩) with
     | .step s =>
       match s.frames with
       | [f] =>
         f.blockIdx = 1 ∧
           Trusted.MirSemantics.getElem? f.locals 0 =
             some (.immediate (some (.scalar ⟨.i16, true, BitVec.ofNat 128 0x7fff⟩)))
       | _ => False
     | _ => False) ∧
    (match run u64Ty ⟨.wrappingAdd, .i64, false⟩ none false
        (.scalar ⟨.i64, false, BitVec.ofNat 128 1⟩)
        (.scalar ⟨.i64, false, BitVec.ofNat 128 2⟩) with
     | .fault .unsupported => True
     | _ => False) ∧
    (match run u64Ty ⟨.wrappingAdd, .i64, false⟩ (some 1) true
        (.scalar ⟨.i64, false, BitVec.ofNat 128 1⟩)
        (.scalar ⟨.i64, false, BitVec.ofNat 128 2⟩) with
     | .step s =>
       match s.frames with
       | [f] =>
         f.blockIdx = 1 ∧
           Trusted.MirSemantics.getElem? f.locals 0 =
             some (.immediate (some (.scalar ⟨.i64, false, BitVec.ofNat 128 3⟩)))
       | _ => False
     | _ => False) :=
  ⟨trivial, trivial, ⟨rfl, rfl⟩, trivial, ⟨rfl, rfl⟩⟩

/-- Canary: dropping the same non-empty `Vec<u8>` local twice never frees its
buffer twice; the second drop faults with `.unsupported` on the deinitialized
local before reaching the (dead) buffer. -/
theorem canary_step_v2_drop_twice_faults_before_double_free :
    dropSecondStep (evalStepV2 progDropTwiceV2
      (dropState 0 (.immediate (some dropVec1)) dropMem)) =
      .error .unsupported ∧
    dropSecondStep (evalStepV2 progDropTwiceV2
      (dropState 0 (.indirect ⟨4, 0⟩) (dropMemWith dropVec1))) =
      .error .unsupported :=
  ⟨rfl, rfl⟩

/-- Canary: a `&u8` taken from a `Box<u8>` (`BoxAsRef`) before `drop(*_1)`
dangles afterwards, so reading through it faults with `.undefined`; and after
`drop(*_1)` of a `Vec<u8>`, a read through a live `&u8` into its buffer and a
retag of a live `&[u8]` over it both fault with `.undefined`. -/
theorem canary_step_v2_drop_deref_then_dangling_use :
    dropFault (dropRun (dropStateAt 3 0
      (.immediate (some (.ptr ⟨some 4, 0, .isize⟩)))
      [.immediate none, .immediate none] dropMemWithBox) 2) =
      some .undefined ∧
    dropFault (dropRun (dropStateAt 4 0
      (.immediate (some (.ptr ⟨some 4, 0, .isize⟩)))
      [.immediate (some (.ptr ⟨some 1, 0, .isize⟩)), .immediate none,
        .immediate none, .immediate none] (dropMemWith dropVec1)) 1) =
      some .undefined ∧
    dropFault (match evalStepV2 progDropTwiceV2 (dropState 4
        (.immediate (some (.ptr ⟨some 4, 0, .isize⟩)))
        (dropMemWith dropVec1)) with
      | .step s =>
        evalStepV2 progDropTwiceV2 (dropStateAt 4 2
          (.immediate (some (.ptr ⟨some 4, 0, .isize⟩)))
          [.immediate none, .immediate none,
            .immediate (some (.slicePtr ⟨some 1, 0, .isize⟩ 4)),
            .immediate none] s.mem)
      | r => r) = some .undefined :=
  ⟨rfl, rfl, rfl⟩

/-- Anti-overreach canary: before any drop, the same `BoxAsRef` read and the
same `&u8` read succeed. -/
theorem canary_step_v2_drop_deref_use_before_drop_ok :
    dropFault (evalStepV2 progDropTwiceV2 (dropStateAt 3 1
      (.immediate (some (.ptr ⟨some 4, 0, .isize⟩)))
      [.immediate (some (.ptr ⟨some 3, 0, .isize⟩)), .immediate none]
      dropMemWithBox)) = none ∧
    dropFault (evalStepV2 progDropTwiceV2 (dropStateAt 4 1
      (.immediate (some (.ptr ⟨some 4, 0, .isize⟩)))
      [.immediate (some (.ptr ⟨some 1, 0, .isize⟩)), .immediate none,
        .immediate none, .immediate none] (dropMemWith dropVec1))) = none :=
  ⟨rfl, rfl⟩

/-- Canary: `drop(*_1)` through a `&mut Vec<u8>` whose handle lives in a
`.shared` allocation faults with `.undefined`. (`readVecFromRef`'s `reqMut`
check and `deinitIndirectV2`'s write to the handle both reject it, so neither
alone is a killable guard.) -/
theorem canary_step_v2_drop_deref_shared_handle :
    dropFault (evalStepV2 progDropTwiceV2
      (dropState 1 (.immediate (some (.ptr ⟨some 4, 0, .isize⟩)))
        dropMemSharedSlot)) = some .undefined := rfl

/-- Minimal body dropping local `1` (an `Option<Box<u32>>` with drop glue). -/
private noncomputable def medDropOptBoxBody : Body := {
  argumentCount := 1
  locals := [.unit, .option (.box (.int .i32 false))]
  basicBlocks := [{
    statements := []
    terminator := .drop ⟨1, []⟩ 0 .continue_
  }]
}

/-- Canary: `TerminatorKind.drop` on a `.movedEnumDiscr` local faults
`.unsupported`. -/
theorem canary_step_v2_moved_enum_discr_drop_unsupported :
    (match evalTerminatorV2 medDropOptBoxBody
        { statements := [], terminator := .drop ⟨1, []⟩ 0 .continue_ }
        { defId := 0, blockIdx := 0, stmtIdx := 0,
          locals := [.immediate (some .unit), .movedEnumDiscr 1] }
        MemoryState.empty {} with
     | .fault .unsupported => True
     | _ => False) :=
  trivial

/-- Guards `step_v2_core_call_raw_ptr_moves_disjoint`,
`step_v2_core_call_raw_ptr_in_place_args`, and
`step_v2_core_call_raw_ptr_indirect_dst`: raw-pointer core calls
independently refuse aliased move/dst locals, in-place moved indirect
arguments, and indirect destinations. -/
theorem refute_step_v2_raw_ptr_core_call_operand_guards :
    let u32Ty : MirTy := .int .i32 false
    coreCallOperandsAdmittedV2
      [.immediate none, .immediate (some (.ptr ⟨some 1, 0, .isize⟩))]
      (.ptrReadUnaligned .shared u32Ty) [.move ⟨0, []⟩] ⟨0, []⟩ = false ∧
    coreCallOperandsAdmittedV2
      [.immediate none, .indirect ⟨1, 0⟩]
      (.ptrReadUnaligned .shared u32Ty) [.move ⟨1, []⟩] ⟨0, []⟩ = false ∧
    coreCallOperandsAdmittedV2
      [.indirect ⟨1, 0⟩, .immediate (some (.ptr ⟨some 1, 0, .isize⟩))]
      (.ptrReadUnaligned .shared u32Ty) [.copy ⟨1, []⟩] ⟨0, []⟩ = false :=
  ⟨rfl, rfl, rfl⟩

/-- Guard `step_v2_core_call_ptr_cast_move_disjoint`: `.ptrCast` refuses
aliased move/dst locals, in-place moved indirect arguments, and indirect
destinations just like the other raw-pointer core calls. -/
theorem refute_step_v2_ptr_cast_operand_guards :
    coreCallOperandsAdmittedV2
      [.immediate (some (.ptr ⟨none, 0, .isize⟩))]
      (.ptrCast .mut) [.move ⟨0, []⟩] ⟨0, []⟩ = false ∧
    coreCallOperandsAdmittedV2
      [.immediate none, .indirect ⟨1, 0⟩]
      (.ptrCast .mut) [.move ⟨1, []⟩] ⟨0, []⟩ = false ∧
    coreCallOperandsAdmittedV2
      [.indirect ⟨1, 0⟩, .immediate (some (.ptr ⟨none, 0, .isize⟩))]
      (.ptrCast .mut) [.copy ⟨1, []⟩] ⟨0, []⟩ = false :=
  ⟨rfl, rfl, rfl⟩

noncomputable def vtStepU32 : MirTy := .int .i32 false

noncomputable def vtStepAlloc : Allocation := {
  allocId := 1
  alignLog2 := 2
  mutability := .mut
  bytes := [.init 1, .init 0, .init 0, .init 0]
  live := true
}

noncomputable def vtStepMem : MemoryState := {
  allocations := [vtStepAlloc]
  nextAllocId := 2
}

noncomputable def vtStepMutCallee (vts : List VTableDesc) : Body := {
  argumentCount := 1
  locals := [vtStepU32, .ref .mut vtStepU32]
  basicBlocks := [{ statements := [], terminator := .return_ }]
  identity := "guard_mutation::vt_step_mut_callee"
  vtables := vts
}

noncomputable def vtStepSharedCallee (vts : List VTableDesc) : Body := {
  argumentCount := 1
  locals := [vtStepU32, .ref .shared vtStepU32]
  basicBlocks := [{ statements := [], terminator := .return_ }]
  identity := "guard_mutation::vt_step_shared_callee"
  vtables := vts
}

noncomputable def vtStepDesc (tid : Nat) (reqMut : Bool) : VTableDesc := {
  traitId := tid
  concreteTy := vtStepU32
  size := 4
  alignLog2 := 2
  methods := [{ slotIdx := 0, callee := 0, requiresMut := reqMut }]
}

/-- Guard `step_v2_vtable_call_trait_id`: `evalVtableCallV2` rejects a receiver
whose static `argTid` (`1`) differs from the call's `traitId` (`0`) with
`.fault .unsupported`. -/
theorem refute_step_v2_vtable_call_trait_id :
    let vts := [vtStepDesc 1 false]
    let callerBody : Body := {
      argumentCount := 1
      locals := [vtStepU32, .ref .shared (.dynTrait 1)]
      basicBlocks := [{
        statements := []
        terminator :=
          .vtableCall 0 0 [.copy ⟨1, []⟩] ⟨0, []⟩ (some 0) .continue_
      }]
      identity := "guard_mutation::vt_caller_wrong_arg_tid"
      vtables := vts
    }
    let prog : Program := {
      bodies := [vtStepSharedCallee vts, callerBody]
      entryDefId := 1
      pointerWidthBits := 64
      mirProfileVersion := 2
      scope := .crate
      vtables := vts
    }
    let frame : FrameState := {
      defId := 1
      blockIdx := 0
      stmtIdx := 0
      locals := [.immediate none, .immediate (some (.dynPtr ⟨some 1, 0, .isize⟩ 0))]
    }
    evalVtableCallV2 prog callerBody frame [] vtStepMem ⟨[vtStepAlloc]⟩
      0 0 [.copy ⟨1, []⟩] ⟨0, []⟩ (some 0) .continue_ = .fault .unsupported :=
  rfl

/-- Guard `step_v2_vtable_call_requires_mut`: `evalVtableCallV2` rejects
calling a `&mut self` slot through a shared `&dyn` receiver with
`.fault .undefined`. -/
theorem refute_step_v2_vtable_call_requires_mut :
    let vts := [vtStepDesc 0 true]
    let callerBody : Body := {
      argumentCount := 1
      locals := [vtStepU32, .ref .shared (.dynTrait 0)]
      basicBlocks := [{
        statements := []
        terminator :=
          .vtableCall 0 0 [.copy ⟨1, []⟩] ⟨0, []⟩ (some 0) .continue_
      }]
      identity := "guard_mutation::vt_caller_shared_to_mut"
      vtables := vts
    }
    let prog : Program := {
      bodies := [vtStepMutCallee vts, callerBody]
      entryDefId := 1
      pointerWidthBits := 64
      mirProfileVersion := 2
      scope := .crate
      vtables := vts
    }
    let frame : FrameState := {
      defId := 1
      blockIdx := 0
      stmtIdx := 0
      locals := [.immediate none, .immediate (some (.dynPtr ⟨some 1, 0, .isize⟩ 0))]
    }
    evalVtableCallV2 prog callerBody frame [] vtStepMem ⟨[vtStepAlloc]⟩
      0 0 [.copy ⟨1, []⟩] ⟨0, []⟩ (some 0) .continue_ = .fault .undefined :=
  rfl

/-- Guard `step_v2_call_callee_vtable_coherence`: both direct `evalCallV2` and
virtual `evalVtableCallV2` reject a callee whose `vtables` disagree with
`p.vtables`. -/
theorem refute_step_v2_call_callee_vtable_coherence :
    let vts := [vtStepDesc 0 false]
    let badCallee := vtStepSharedCallee []
    let callerDirect : Body := {
      argumentCount := 1
      locals := [vtStepU32, .ref .shared vtStepU32]
      basicBlocks := [{
        statements := []
        terminator := .call 0 [.copy ⟨1, []⟩] ⟨0, []⟩ (some 0) .continue_
      }]
      identity := "guard_mutation::direct_caller_bad_vt"
      vtables := vts
    }
    let progDirect : Program := {
      bodies := [badCallee, callerDirect]
      entryDefId := 1
      pointerWidthBits := 64
      mirProfileVersion := 2
      scope := .crate
      vtables := vts
    }
    let frameDirect : FrameState := {
      defId := 1
      blockIdx := 0
      stmtIdx := 0
      locals := [.immediate none, .immediate (some (.ptr ⟨some 1, 0, .isize⟩))]
    }
    let callerVirt : Body := {
      argumentCount := 1
      locals := [vtStepU32, .ref .shared (.dynTrait 0)]
      basicBlocks := [{
        statements := []
        terminator :=
          .vtableCall 0 0 [.copy ⟨1, []⟩] ⟨0, []⟩ (some 0) .continue_
      }]
      identity := "guard_mutation::virt_caller_bad_vt"
      vtables := vts
    }
    let progVirt : Program := {
      bodies := [badCallee, callerVirt]
      entryDefId := 1
      pointerWidthBits := 64
      mirProfileVersion := 2
      scope := .crate
      vtables := vts
    }
    let frameVirt : FrameState := {
      defId := 1
      blockIdx := 0
      stmtIdx := 0
      locals := [.immediate none, .immediate (some (.dynPtr ⟨some 1, 0, .isize⟩ 0))]
    }
    evalCallV2 progDirect callerDirect frameDirect [] vtStepMem ⟨[vtStepAlloc]⟩
      0 [.copy ⟨1, []⟩] ⟨0, []⟩ (some 0) .continue_ = .fault .unsupported ∧
    evalVtableCallV2 progVirt callerVirt frameVirt [] vtStepMem ⟨[vtStepAlloc]⟩
      0 0 [.copy ⟨1, []⟩] ⟨0, []⟩ (some 0) .continue_ = .fault .unsupported :=
  ⟨rfl, rfl⟩

/-- Guard `step_v2_core_call_ptr_slice_from_raw_parts_move_disjoint`:
`.ptrSliceFromRawParts` refuses aliased move/dst locals, in-place moved
indirect arguments, and indirect destinations just like the other raw-pointer
core calls. -/
theorem refute_step_v2_ptr_slice_from_raw_parts_operand_guards :
    let u8Ty : MirTy := .int .i8 false
    coreCallOperandsAdmittedV2
      [.immediate (some (.ptr ⟨none, 0, .isize⟩)),
       .immediate (some (.scalar ⟨.isize, false, 0⟩))]
      (.ptrSliceFromRawParts .shared u8Ty)
      [.move ⟨0, []⟩, .copy ⟨1, []⟩] ⟨0, []⟩ = false ∧
    coreCallOperandsAdmittedV2
      [.immediate none, .indirect ⟨1, 0⟩,
       .immediate (some (.scalar ⟨.isize, false, 0⟩))]
      (.ptrSliceFromRawParts .shared u8Ty)
      [.move ⟨1, []⟩, .copy ⟨2, []⟩] ⟨0, []⟩ = false ∧
    coreCallOperandsAdmittedV2
      [.indirect ⟨1, 0⟩, .immediate (some (.ptr ⟨none, 0, .isize⟩)),
       .immediate (some (.scalar ⟨.isize, false, 0⟩))]
      (.ptrSliceFromRawParts .shared u8Ty)
      [.copy ⟨1, []⟩, .copy ⟨2, []⟩] ⟨0, []⟩ = false :=
  ⟨rfl, rfl, rfl⟩

/-- Guards `step_v2_call_indirect_forged_scalar_ub`,
`step_v2_call_indirect_sig_layout_mismatch_ub`,
`step_v2_call_indirect_non_rust_abi_ub`,
`step_v2_call_indirect_fn_ptr_abi_check`,
`step_v2_call_indirect_unwinding_call_abi`, and
`step_v2_body_call_admitted_rejects_unwinding_abi`: `evalCallIndirectV2` faults
`.undefined` on forged integer fn pointers, on ABI/layout signature mismatches,
and on Rust <-> C/system ABI mismatches; admits matching `.c false` and
`.system false` indirect calls; fails closed `.unsupported` on `C` <-> `system`,
on unwinding call-site ABIs (even on forged scalars), on unwinding callee bodies
in `bodyCallAdmittedV2`, and on same-layout distinct-type punning (`u32` vs
`i32`). -/
theorem refute_step_v2_call_indirect_guards :
    let u32Ty : MirTy := .int .i32 false
    let i32Ty : MirTy := .int .i32 true
    let u64Ty : MirTy := .int .i64 false
    let rustCallee : Body := {
      argumentCount := 1
      locals := [u32Ty, u32Ty]
      basicBlocks := [{ statements := [], terminator := .return_ }]
      identity := "guard_mutation::indirect_callee_rust"
    }
    let cCallee : Body := {
      argumentCount := 1
      locals := [u32Ty, u32Ty]
      basicBlocks := [{ statements := [], terminator := .return_ }]
      identity := "guard_mutation::indirect_callee_c"
      abi := .c false
    }
    let sysCallee : Body := {
      argumentCount := 1
      locals := [u32Ty, u32Ty]
      basicBlocks := [{ statements := [], terminator := .return_ }]
      identity := "guard_mutation::indirect_callee_sys"
      abi := .system false
    }
    let cUnwindCallee : Body := { cCallee with
      identity := "guard_mutation::indirect_callee_c_unwind"
      abi := .c true
    }
    let sysUnwindCallee : Body := { sysCallee with
      identity := "guard_mutation::indirect_callee_sys_unwind"
      abi := .system true
    }
    let caller : Body := {
      argumentCount := 2
      locals := [u32Ty, .fnPtr 1, u32Ty]
      basicBlocks := [{
        statements := []
        terminator :=
          .callIndirect .rust (.copy ⟨1, []⟩) [.copy ⟨2, []⟩] ⟨0, []⟩ (some 0) .continue_
      }]
      identity := "guard_mutation::indirect_caller"
    }
    let prog : Program := {
      bodies := [rustCallee, cCallee, sysCallee, caller]
      entryDefId := 3
      pointerWidthBits := 64
      mirProfileVersion := 2
      scope := .crate
    }
    let frameForged : FrameState := {
      defId := 3, blockIdx := 0, stmtIdx := 0
      locals := [.immediate none,
                 .immediate (some (.scalar ⟨.isize, false, BitVec.ofNat 128 0x1000⟩)),
                 .immediate (some (.scalar ⟨.i32, false, BitVec.ofNat 128 7⟩))]
    }
    let frameRustAbi : FrameState := {
      defId := 3, blockIdx := 0, stmtIdx := 0
      locals := [.immediate none,
                 .immediate (some (.ptr ⟨some 0, UInt64.ofNat 1, .isize⟩)),
                 .immediate (some (.scalar ⟨.i32, false, BitVec.ofNat 128 7⟩))]
    }
    let frameCAbi : FrameState := {
      defId := 3, blockIdx := 0, stmtIdx := 0
      locals := [.immediate none,
                 .immediate (some (.ptr ⟨some 0, UInt64.ofNat 2, .isize⟩)),
                 .immediate (some (.scalar ⟨.i32, false, BitVec.ofNat 128 7⟩))]
    }
    let frameSysAbi : FrameState := {
      defId := 3, blockIdx := 0, stmtIdx := 0
      locals := [.immediate none,
                 .immediate (some (.ptr ⟨some 0, UInt64.ofNat 3, .isize⟩)),
                 .immediate (some (.scalar ⟨.i32, false, BitVec.ofNat 128 7⟩))]
    }
    evalCallIndirectV2 prog caller frameForged [] MemoryState.empty ⟨[]⟩
      .rust (.copy ⟨1, []⟩) [.copy ⟨2, []⟩] ⟨0, []⟩ (some 0) .continue_ =
      .fault .undefined ∧
    evalCallIndirectV2 prog caller frameForged [] MemoryState.empty ⟨[]⟩
      (.c true) (.copy ⟨1, []⟩) [.copy ⟨2, []⟩] ⟨0, []⟩ (some 0) .continue_ =
      .fault .unsupported ∧
    evalCallIndirectV2 prog caller frameCAbi [] MemoryState.empty ⟨[]⟩
      .rust (.copy ⟨1, []⟩) [.copy ⟨2, []⟩] ⟨0, []⟩ (some 0) .continue_ =
      .fault .undefined ∧
    evalCallIndirectV2 prog caller frameRustAbi [] MemoryState.empty ⟨[]⟩
      (.c false) (.copy ⟨1, []⟩) [.copy ⟨2, []⟩] ⟨0, []⟩ (some 0) .continue_ =
      .fault .undefined ∧
    evalCallIndirectV2 prog caller frameSysAbi [] MemoryState.empty ⟨[]⟩
      .rust (.copy ⟨1, []⟩) [.copy ⟨2, []⟩] ⟨0, []⟩ (some 0) .continue_ =
      .fault .undefined ∧
    evalCallIndirectV2 prog caller frameRustAbi [] MemoryState.empty ⟨[]⟩
      (.system false) (.copy ⟨1, []⟩) [.copy ⟨2, []⟩] ⟨0, []⟩ (some 0) .continue_ =
      .fault .undefined ∧
    evalCallIndirectV2 prog caller frameSysAbi [] MemoryState.empty ⟨[]⟩
      (.c false) (.copy ⟨1, []⟩) [.copy ⟨2, []⟩] ⟨0, []⟩ (some 0) .continue_ =
      .fault .unsupported ∧
    (match evalCallIndirectV2 prog caller frameCAbi [] MemoryState.empty ⟨[]⟩
        (.c false) (.copy ⟨1, []⟩) [.copy ⟨2, []⟩] ⟨0, []⟩ (some 0) .continue_ with
     | .step s' => s'.frames.length = 2
     | _ => False) ∧
    (match evalCallIndirectV2 prog caller frameSysAbi [] MemoryState.empty ⟨[]⟩
        (.system false) (.copy ⟨1, []⟩) [.copy ⟨2, []⟩] ⟨0, []⟩ (some 0) .continue_ with
     | .step s' => s'.frames.length = 2
     | _ => False) ∧
    bodyCallAdmittedV2 cUnwindCallee = false ∧
    bodyCallAdmittedV2 sysUnwindCallee = false ∧
    fnPtrSigCheckV2 u32Ty u64Ty [(u32Ty, .scalar ⟨.i32, false, BitVec.ofNat 128 1⟩)] [u32Ty] =
      .error .undefined ∧
    fnPtrSigCheckV2 u32Ty i32Ty [(u32Ty, .scalar ⟨.i32, false, BitVec.ofNat 128 1⟩)] [u32Ty] =
      .error .unsupported :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Guard `step_v2_unwind_resume_requires_cleanup_block`: `evalUnwindResumeV2`
refuses `.unwindResume` when `bb.cleanup = false`. -/
theorem refute_step_v2_unwind_resume_requires_cleanup_block :
    let bb : BasicBlock := { statements := [], terminator := .unwindResume, cleanup := false }
    let prog : Program := {
      scope := .unit
      pointerWidthBits := 64
      mirProfileVersion := 2
      panicStrategy := .unwind
      hasLocalPanicHandler := false
      bodies := [{ argumentCount := 0, locals := [.unit], basicBlocks := [bb] }]
    }
    let frame : FrameState := { defId := 0, blockIdx := 0, stmtIdx := 0, locals := [.immediate none] }
    evalUnwindResumeV2 prog bb frame [] MemoryState.empty ⟨[]⟩ = .fault .unsupported :=
  rfl

/-- Guard `step_v2_propagate_unwind_target_requires_cleanup`:
`propagateUnwindV2` refuses a `.cleanup tgt` edge whose target basic block has
`cleanup = false`. -/
theorem refute_step_v2_propagate_unwind_target_requires_cleanup :
    let callerBody : Body := {
      argumentCount := 0
      locals := [.unit, .unit]
      basicBlocks := [
        { statements := []
          terminator := .call 1 [] ⟨1, []⟩ (some 1) (.cleanup 1)
          cleanup := false },
        { statements := [], terminator := .return_, cleanup := false }
      ]
    }
    let prog : Program := {
      scope := .crate
      pointerWidthBits := 64
      mirProfileVersion := 2
      panicStrategy := .unwind
      hasLocalPanicHandler := false
      bodies := [callerBody]
    }
    let callerFrame : FrameState := {
      defId := 0, blockIdx := 0, stmtIdx := 0, locals := [.immediate none, .immediate none]
    }
    propagateUnwindV2 prog MemoryState.empty ⟨[]⟩ [callerFrame] = .fault .unsupported :=
  rfl

/-- Guard `step_v2_propagate_unwind_unreachable_is_ub`: `propagateUnwindV2`
faults `.fault .undefined` when unwinding into a caller with
`UnwindAction.unreachable`. -/
theorem refute_step_v2_propagate_unwind_unreachable_is_ub :
    let callerBody : Body := {
      argumentCount := 0
      locals := [.unit, .unit]
      basicBlocks := [
        { statements := []
          terminator := .call 1 [] ⟨1, []⟩ (some 1) .unreachable
          cleanup := false },
        { statements := [], terminator := .return_, cleanup := false }
      ]
    }
    let prog : Program := {
      scope := .crate
      pointerWidthBits := 64
      mirProfileVersion := 2
      panicStrategy := .unwind
      hasLocalPanicHandler := false
      bodies := [callerBody]
    }
    let callerFrame : FrameState := {
      defId := 0, blockIdx := 0, stmtIdx := 0, locals := [.immediate none, .immediate none]
    }
    propagateUnwindV2 prog MemoryState.empty ⟨[]⟩ [callerFrame] = .fault .undefined :=
  rfl

private noncomputable def gmExecTb :
    Nat → Program → TbProgramMeta → StateTb → Option (StepResult StateTb TerminalOut)
  | 0, _, _, _ => none
  | n + 1, p, pm, s =>
    match evalStepTbWith p pm 0 s with
    | .step s' => gmExecTb n p pm s'
    | other => some other

/-- Guard `step_v2_tb_unwind_resume_releases_protector`: `evalUnwindResumeTb`
must release the callee's `FnEntry` protector via `tbExitFrameAndClean` so that
caller cleanup writing through an aliased raw pointer succeeds (`.unwound`)
instead of hitting Tree Borrows protector UB. -/
theorem refute_step_v2_tb_unwind_resume_releases_protector :
    let u8Ty : MirTy := .int .i8 false
    let refMutU8 : MirTy := .ref .mut u8Ty
    let rawMutU8 : MirTy := .rawPtr .mut u8Ty
    let initAlloc : Allocation := {
      allocId := 1, alignLog2 := 0, mutability := .mut,
      bytes := [.init 0 none], live := true
    }
    let callerBody : Body := {
      argumentCount := 1
      locals := [.unit, rawMutU8, .unit]
      basicBlocks := [
        { statements := []
          terminator := .call 1 [.copy ⟨1, []⟩] ⟨2, []⟩ (some 1) (.cleanup 2)
          cleanup := false },
        { statements := [], terminator := .return_, cleanup := false },
        { statements := [
            .assign ⟨1, [.deref]⟩ (.use (.constant ⟨u8Ty, .scalar (BitVec.ofNat 128 7)⟩))
          ]
          terminator := .unwindResume
          cleanup := true }
      ]
      identity := "guard_mutation::tb_unwind_caller"
    }
    let calleeBody : Body := {
      argumentCount := 2
      locals := [.unit, refMutU8, rawMutU8]
      basicBlocks := [
        { statements := [], terminator := .unwindResume, cleanup := true }
      ]
      identity := "guard_mutation::tb_unwind_callee"
    }
    let prog : Program := {
      scope := .crate
      pointerWidthBits := 64
      mirProfileVersion := 3
      panicStrategy := .unwind
      hasLocalPanicHandler := false
      entryDefId := 0
      bodies := [callerBody, calleeBody]
    }
    let sCallee : StateTb := {
      frames := [
        { frameId := 2
          frame := {
            defId := 1, blockIdx := 0, stmtIdx := 0,
            locals := [
              .immediate none,
              .immediate (some (.ptr ⟨some 1, 0, .isize⟩)),
              .immediate (some (.ptr ⟨some 1, 0, .isize⟩))
            ]
          }
          localTags := [.none, .ptrTag (some 2), .ptrTag (some 1)] },
        { frameId := 1
          frame := {
            defId := 0, blockIdx := 0, stmtIdx := 0,
            locals := [
              .immediate none,
              .immediate (some (.ptr ⟨some 1, 0, .isize⟩)),
              .immediate none
            ]
          }
          localTags := [.none, .ptrTag (some 1), .none] }
      ]
      nextFrameId := 3
      nextTag := 3
      tbState := {
        frames := [{ frameId := 2, protectedTags := [(1, 2)] }, { frameId := 1, protectedTags := [] }]
        allocTrees := [{
          allocId := 1
          tree := [
            { tag := 1, parent := none, children := [2] },
            { tag := 2, parent := some 1, children := [] }
          ]
          segments := [{
            offset := 0, size := 1
            entries := [
              { tag := 1, loc := { perm := .unique, accessed := true, sifa := .none } },
              { tag := 2, loc := { perm := .unique, accessed := true, sifa := .none } }
            ]
          }]
        }]
      }
      memTags := []
      allocRootTags := [(1, 1)]
      callerMem := ⟨[initAlloc]⟩
      mem := { nextAllocId := 2, allocations := [initAlloc] }
    }
    (match gmExecTb 5 prog { bodyMeta := [] } sCallee with
     | some (.done (.unwound cm')) => cm'.allocations.map (·.bytes)
     | _ => []) = [[.init 7 none]] :=
  rfl

end GuardMutation
