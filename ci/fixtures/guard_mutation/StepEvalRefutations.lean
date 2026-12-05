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
# Guard Refutations for `Trusted.MirSemantics.Step.EvalStep`
-/

namespace GuardMutation

open Trusted.MirAst Trusted.MirSemantics

/-- Program whose local `_1` starts `.dead` because it has a `StorageLive`
annotation in the body. -/
noncomputable def progDeadLocalForForceAlloc : Program :=
  mkSingleBlockProg 0 [.unit, u32Ty] [.storageLive 1] .return_

/-- Guard `step_force_alloc_dead_local`: `forceAllocation` on a `.dead` local
faults with `.undefined`. -/
theorem refute_step_force_alloc_dead_local :
    (match initState progDeadLocalForForceAlloc queryEmpty with
     | .ok s₀ =>
       match forceAllocation progDeadLocalForForceAlloc s₀ 1 with
       | .error .undefined => True
       | _ => False
     | .error _ => False) :=
  trivial

/-- Two-frame program calling a `u32`-returning helper whose `_0` remains
uninitialized on `.return_`. -/
noncomputable def progNonRootRetUninit : Program where
  scope := .unit
  pointerWidthBits := 64
  mirProfileVersion := 1
  bodies := [
    {
      identity := "entry"
      argumentCount := 0
      locals := [u32Ty]
      basicBlocks := [
        {
          statements := []
          terminator := .call 1 [] ⟨0, []⟩ (some 1) .continue_
        },
        {
          statements := []
          terminator := .return_
        }
      ]
    },
    {
      identity := "callee"
      argumentCount := 0
      locals := [u32Ty]
      basicBlocks := [{ statements := [], terminator := .return_ }]
    }
  ]

/-- Guard `step_nonroot_return_uninit_or_dead`: `evalNonRootReturn` faults
with `.undefined` when a callee executes `.return_` with an uninitialized or
dead `_0`. -/
theorem refute_step_nonroot_return_uninit_or_dead :
    ReachesResult progNonRootRetUninit queryEmpty (.fault .undefined) ∧
    ¬ WellFormed progNonRootRetUninit queryEmpty :=
  refutes_wf_of_execFault (fuel := 3) rfl

/-- Two-frame program executing a diverging `.call` (`target := none`) whose
callee returns normally. -/
noncomputable def progNonRootRetNoneTarget : Program where
  scope := .unit
  pointerWidthBits := 64
  mirProfileVersion := 1
  bodies := [
    {
      identity := "entry"
      argumentCount := 0
      locals := [u32Ty]
      basicBlocks := [
        {
          statements := []
          terminator := .call 1 [] ⟨0, []⟩ none .continue_
        }
      ]
    },
    {
      identity := "callee"
      argumentCount := 0
      locals := [u32Ty]
      basicBlocks := [
        {
          statements := [
            .assign ⟨0, []⟩
              (.use (.constant ⟨u32Ty, .scalar (BitVec.ofNat 128 42)⟩))
          ]
          terminator := .return_
        }
      ]
    }
  ]

/-- Guard `step_nonroot_return_none_target`: `evalNonRootReturn` faults with
`.undefined` when a callee returns from a call whose caller supplied
`target := none`. -/
theorem refute_step_nonroot_return_none_target :
    ReachesResult progNonRootRetNoneTarget queryEmpty (.fault .undefined) ∧
    ¬ WellFormed progNonRootRetNoneTarget queryEmpty :=
  refutes_wf_of_execFault (fuel := 3) rfl

/-- Guard `step_nonroot_return_indirect_local`: `evalNonRootReturn` fails
closed with `.unsupported` when the popped callee frame still holds an
`.indirect` stack allocation, rather than leaking it. -/
theorem refute_step_nonroot_return_indirect_local :
    evalNonRootReturn progNonRootRetUninit
      { identity := "callee", argumentCount := 0, locals := [u32Ty],
        basicBlocks := [{ statements := [], terminator := .return_ }] }
      { statements := [], terminator := .return_ }
      { defId := 1, blockIdx := 0, stmtIdx := 0,
        locals := [.immediate (some (.scalar ⟨.i32, false, BitVec.ofNat 128 7⟩)),
          .indirect ⟨1, 0⟩],
        retDst? := some ⟨0, []⟩, retTarget? := some 1 }
      { defId := 0, blockIdx := 0, stmtIdx := 0, locals := [.immediate none] }
      [] entryMemory ⟨[]⟩ = .fault .unsupported :=
  rfl

/-- Program whose `bb0` jumps to an out-of-bounds basic block index `99`. -/
noncomputable def progGotoOobBlock : Program :=
  mkSingleBlockProg 0 [.unit] [] (.goto 99)

/-- Guard `step_oob_block_idx_faults`: `evalStep` faults with `.unsupported`
when `frame.blockIdx` is out of bounds. -/
theorem refute_step_oob_block_idx_faults :
    ReachesResult progGotoOobBlock queryEmpty (.fault .unsupported) ∧
    ¬ WellFormed progGotoOobBlock queryEmpty :=
  refutes_wf_of_execFault (fuel := 2) rfl

end GuardMutation
