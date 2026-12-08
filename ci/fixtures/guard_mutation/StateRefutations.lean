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
# Negative Refutations for `Trusted.MirSemantics.State` Guards

Exercises every entry precondition and storage-liveness guard in
`Trusted/MirSemantics/State.lean`:

- `initState`: 64-bit `pointerWidthBits`, `mirProfileVersion = 1`, empty
  `callerMem`, non-empty `basicBlocks`, `argumentCount < locals.length`,
  `storageAnnotationsInBounds`, `discriminantTypesValid` (fieldless enum and
  `Ordering`), `castTypesValid`, `isSupportedScalarOrUnitTy`, and
  `checkArgsMatch`.
- `initLocalsLoop`: non-argument locals with any `StorageLive`/`StorageDead`
  annotation start `.dead` rather than live.

Static-admission witnesses place the malformed statement in an unreachable
basic block (`bb1`) while `bb0` returns cleanly, guaranteeing that `initState`
itself—not later execution—is the sole guard rejecting the program.
-/

namespace GuardMutation

open Trusted.MirAst Trusted.MirSemantics

/-- Minimal valid unit-returning program with a custom `pointerWidthBits` and
`mirProfileVersion`. -/
noncomputable def mkMetaProg (ptrBits profVer : Nat) : Program where
  scope := .unit
  pointerWidthBits := ptrBits
  mirProfileVersion := profVer
  bodies := [{
    argumentCount := 0
    locals := [.unit]
    basicBlocks := [{ statements := [], terminator := .return_ }]
  }]

/-- Guard `state_init_pointer_width_64`: `initState` rejects 32-bit target
programs with `.unsupported`. -/
theorem refute_state_init_pointer_width_64 :
    ReachesResult (mkMetaProg 32 1) queryEmpty (.fault .unsupported) ∧
    ¬ WellFormed (mkMetaProg 32 1) queryEmpty :=
  refutes_wf_of_execFault (fuel := 1) rfl

/-- Guard `state_init_mir_profile_v1`: `initState` rejects non-v1 MIR profile
programs with `.unsupported`. -/
theorem refute_state_init_mir_profile_v1 :
    ReachesResult (mkMetaProg 64 2) queryEmpty (.fault .unsupported) ∧
    ¬ WellFormed (mkMetaProg 64 2) queryEmpty :=
  refutes_wf_of_execFault (fuel := 1) rfl

/-- Query carrying a non-empty `callerMem` allocation list. -/
noncomputable def queryNonEmptyCallerMem : Query := {
  args := []
  callerMem := ⟨[{
    allocId := 1
    alignLog2 := 0
    mutability := .mut
    bytes := []
    live := true
  }]⟩
}

/-- Guard `state_init_empty_caller_mem`: `initState` rejects queries with
non-empty `callerMem` with `.unsupported`. -/
theorem refute_state_init_empty_caller_mem :
    ReachesResult (mkMetaProg 64 1) queryNonEmptyCallerMem
      (.fault .unsupported) ∧
    ¬ WellFormed (mkMetaProg 64 1) queryNonEmptyCallerMem :=
  refutes_wf_of_execFault (fuel := 1) rfl

/-- Program whose entry body has zero basic blocks. -/
noncomputable def progEmptyBasicBlocks : Program where
  scope := .unit
  pointerWidthBits := 64
  mirProfileVersion := 1
  bodies := [{
    argumentCount := 0
    locals := [.unit]
    basicBlocks := []
  }]

/-- Guard `state_init_nonempty_blocks`: `initState` itself rejects an entry
body with no basic blocks with `.error .unsupported`. -/
theorem refute_state_init_nonempty_blocks :
    initState progEmptyBasicBlocks queryEmpty = .error .unsupported :=
  rfl

/-- Program whose `argumentCount` equals `locals.length` (missing parameter
slot). -/
noncomputable def progArgCountOutOfBounds : Program :=
  mkSingleBlockProg 1 [.unit] [] .return_

/-- Guard `state_init_arg_count_lt_locals`: `initState` rejects
`argumentCount ≥ locals.length` with `.unsupported`. -/
theorem refute_state_init_arg_count_lt_locals :
    ReachesResult progArgCountOutOfBounds queryEmpty (.fault .unsupported) ∧
    ¬ WellFormed progArgCountOutOfBounds queryEmpty :=
  refutes_wf_of_execFault (fuel := 1) rfl

/-- Program with clean `bb0` return and an out-of-bounds `StorageLive 9` in
unreachable `bb1`. -/
noncomputable def progUnreachableOobStorageLive : Program where
  scope := .unit
  pointerWidthBits := 64
  mirProfileVersion := 1
  bodies := [{
    argumentCount := 0
    locals := [.unit]
    basicBlocks := [
      { statements := [], terminator := .return_ },
      { statements := [.storageLive 9], terminator := .return_ }
    ]
  }]

/-- Guard `state_init_storage_annotations_in_bounds`: `initState` rejects
out-of-bounds `StorageLive` annotations even in unreachable blocks. -/
theorem refute_state_init_storage_annotations_in_bounds :
    ReachesResult progUnreachableOobStorageLive queryEmpty
      (.fault .unsupported) ∧
    ¬ WellFormed progUnreachableOobStorageLive queryEmpty :=
  refutes_wf_of_execFault (fuel := 1) rfl

/-- Program with clean `bb0` return and an out-of-bounds `StorageDead 9` in
unreachable `bb1`. -/
noncomputable def progUnreachableOobStorageDead : Program where
  scope := .unit
  pointerWidthBits := 64
  mirProfileVersion := 1
  bodies := [{
    argumentCount := 0
    locals := [.unit]
    basicBlocks := [
      { statements := [], terminator := .return_ },
      { statements := [.storageDead 9], terminator := .return_ }
    ]
  }]

/-- Guard `state_storage_oob_marker_check`: `storageAnnotationsInBounds`
rejects out-of-bounds `StorageLive`/`StorageDead` markers. -/
theorem refute_state_storage_oob_marker_check :
    ReachesResult progUnreachableOobStorageDead queryEmpty
      (.fault .unsupported) ∧
    ¬ WellFormed progUnreachableOobStorageDead queryEmpty :=
  refutes_wf_of_execFault (fuel := 1) rfl

/-- Program with clean `bb0` return and an ill-typed enum `Discriminant`
destination (`i8` instead of `u8`) in unreachable `bb1`. -/
noncomputable def progUnreachableBadEnumDiscr : Program where
  scope := .unit
  pointerWidthBits := 64
  mirProfileVersion := 1
  bodies := [{
    argumentCount := 0
    locals := [i8Ty, .enum reprU8EnumTy]
    basicBlocks := [
      { statements := [
          .assign ⟨0, []⟩ (.use (.constant ⟨i8Ty, .scalar (BitVec.ofNat 128 0)⟩))
        ]
        terminator := .return_ },
      { statements := [.assign ⟨0, []⟩ (.discriminant ⟨1, []⟩)]
        terminator := .return_ }
    ]
  }]

/-- Guard `state_init_discriminant_types_valid`: `initState` rejects ill-typed
fieldless-enum `Discriminant` destinations even in unreachable blocks. -/
theorem refute_state_init_discriminant_types_valid :
    ReachesResult progUnreachableBadEnumDiscr queryEmpty
      (.fault .unsupported) ∧
    ¬ WellFormed progUnreachableBadEnumDiscr queryEmpty :=
  refutes_wf_of_execFault (fuel := 1) rfl

/-- Program with clean `bb0` return and an ill-typed `Ordering` `Discriminant`
destination (`u8` instead of `i8`) in unreachable `bb1`. -/
noncomputable def progUnreachableBadOrderingDiscr : Program where
  scope := .unit
  pointerWidthBits := 64
  mirProfileVersion := 1
  bodies := [{
    argumentCount := 0
    locals := [u8Ty, .ordering]
    basicBlocks := [
      { statements := [
          .assign ⟨0, []⟩ (.use (.constant ⟨u8Ty, .scalar (BitVec.ofNat 128 0)⟩))
        ]
        terminator := .return_ },
      { statements := [.assign ⟨0, []⟩ (.discriminant ⟨1, []⟩)]
        terminator := .return_ }
    ]
  }]

/-- Guard `state_discr_ordering_type_check`: `discriminantTypesValid` rejects
ill-typed `Ordering` `Discriminant` destinations (`u8` vs `i8`). -/
theorem refute_state_discr_ordering_type_check :
    ReachesResult progUnreachableBadOrderingDiscr queryEmpty
      (.fault .unsupported) ∧
    ¬ WellFormed progUnreachableBadOrderingDiscr queryEmpty :=
  refutes_wf_of_execFault (fuel := 1) rfl

/-- Program with clean `bb0` return and an ill-typed `Cast(IntToInt)`
destination (`u8` destination with `u32` cast target) in unreachable `bb1`. -/
noncomputable def progUnreachableBadCast : Program where
  scope := .unit
  pointerWidthBits := 64
  mirProfileVersion := 1
  bodies := [{
    argumentCount := 0
    locals := [u8Ty, u32Ty]
    basicBlocks := [
      { statements := [
          .assign ⟨0, []⟩ (.use (.constant ⟨u8Ty, .scalar (BitVec.ofNat 128 0)⟩))
        ]
        terminator := .return_ },
      { statements := [.assign ⟨0, []⟩ (.cast .intToInt (.copy ⟨1, []⟩) u32Ty)]
        terminator := .return_ }
    ]
  }]

/-- Guard `state_init_cast_types_valid`: `initState` rejects ill-typed
`Cast(IntToInt)` destinations even in unreachable blocks. -/
theorem refute_state_init_cast_types_valid :
    ReachesResult progUnreachableBadCast queryEmpty (.fault .unsupported) ∧
    ¬ WellFormed progUnreachableBadCast queryEmpty :=
  refutes_wf_of_execFault (fuel := 1) rfl

/-- Program with an unused `.ref` local and clean `()` return. -/
noncomputable def progUnsupportedLocalTy : Program :=
  mkSingleBlockProg 0 [.unit, .ref .shared u32Ty] [] .return_

/-- Guard `state_init_supported_local_types`: `initState` rejects bodies with
unsupported local types even when unused. -/
theorem refute_state_init_supported_local_types :
    ReachesResult progUnsupportedLocalTy queryEmpty (.fault .unsupported) ∧
    ¬ WellFormed progUnsupportedLocalTy queryEmpty :=
  refutes_wf_of_execFault (fuel := 1) rfl

/-- 1-arg `u32` program ignoring its argument and returning `()`. -/
noncomputable def progIgnoreU32Arg : Program :=
  mkSingleBlockProg 1 [.unit, u32Ty] [] .return_

/-- Guard `state_init_args_match_param_tys`: `initState` rejects a query whose
argument type (`bool`) disagrees with the parameter type (`u32`). -/
theorem refute_state_init_args_match_param_tys :
    ReachesResult progIgnoreU32Arg { args := [.bool true] }
      (.fault .unsupported) ∧
    ¬ WellFormed progIgnoreU32Arg { args := [.bool true] } :=
  refutes_wf_of_execFault (fuel := 1) rfl

/-- Program reading `.unit` local `_1` before its `StorageLive 1` statement.
Because `liveUninitSlot .unit` is already inhabited, only starting `_1` as
`.dead` causes the pre-`StorageLive` read to fault with `.undefined`. -/
noncomputable def progReadBeforeStorageLive : Program :=
  mkSingleBlockProg 0 [.unit, .unit]
    [.assign ⟨0, []⟩ (.use (.copy ⟨1, []⟩)), .storageLive 1]

/-- Guard `state_init_annotated_local_starts_dead`: a non-argument local with a
`StorageLive` annotation starts `.dead`, so reading it before `StorageLive`
faults with `.undefined`. -/
theorem refute_state_init_annotated_local_starts_dead :
    ReachesResult progReadBeforeStorageLive queryEmpty (.fault .undefined) ∧
    ¬ WellFormed progReadBeforeStorageLive queryEmpty :=
  refutes_wf_of_execFault (fuel := 1) rfl

/-- Single-frame program invoking `u16::unchecked_add(65535, 1)` via
`TerminatorKind.sysrootCall`. -/
noncomputable def progSysrootAddUbRefute : Program where
  scope := .unit
  pointerWidthBits := 64
  mirProfileVersion := 1
  bodies := [
    {
      identity := "entry"
      argumentCount := 0
      locals := [.int .i16 false]
      basicBlocks := [
        {
          statements := []
          terminator := .sysrootCall
            { kind := .uncheckedAdd, width := .i16, signed := false }
            [.constant ⟨.int .i16 false, .scalar (BitVec.ofNat 128 65535)⟩,
             .constant ⟨.int .i16 false, .scalar (BitVec.ofNat 128 1)⟩]
            ⟨0, []⟩ (some 1) .continue_
        },
        {
          statements := []
          terminator := .return_
        }
      ]
    }
  ]

/-- Guard `state_sysroot_unchecked_add_ub`: `sysrootNumBinOp .uncheckedAdd` maps
to `.addUnchecked`, so overflowing `u16::unchecked_add` faults `.undefined`. -/
theorem refute_state_sysroot_unchecked_add_ub :
    ReachesResult progSysrootAddUbRefute queryEmpty (.fault .undefined) ∧
    ¬ WellFormed progSysrootAddUbRefute queryEmpty :=
  refutes_wf_of_execFault (fuel := 4) rfl

/-- Single-frame program invoking `u16::unchecked_sub(0, 1)` via
`TerminatorKind.sysrootCall`. -/
noncomputable def progSysrootSubUbRefute : Program where
  scope := .unit
  pointerWidthBits := 64
  mirProfileVersion := 1
  bodies := [
    {
      identity := "entry"
      argumentCount := 0
      locals := [.int .i16 false]
      basicBlocks := [
        {
          statements := []
          terminator := .sysrootCall
            { kind := .uncheckedSub, width := .i16, signed := false }
            [.constant ⟨.int .i16 false, .scalar (BitVec.ofNat 128 0)⟩,
             .constant ⟨.int .i16 false, .scalar (BitVec.ofNat 128 1)⟩]
            ⟨0, []⟩ (some 1) .continue_
        },
        {
          statements := []
          terminator := .return_
        }
      ]
    }
  ]

/-- Guard `state_sysroot_unchecked_sub_ub`: `sysrootNumBinOp .uncheckedSub` maps
to `.subUnchecked`, so underflowing `u16::unchecked_sub` faults `.undefined`. -/
theorem refute_state_sysroot_unchecked_sub_ub :
    ReachesResult progSysrootSubUbRefute queryEmpty (.fault .undefined) ∧
    ¬ WellFormed progSysrootSubUbRefute queryEmpty :=
  refutes_wf_of_execFault (fuel := 4) rfl

/-- Single-frame program invoking `u16::unchecked_mul(256, 256)` via
`TerminatorKind.sysrootCall`. -/
noncomputable def progSysrootMulUbRefute : Program where
  scope := .unit
  pointerWidthBits := 64
  mirProfileVersion := 1
  bodies := [
    {
      identity := "entry"
      argumentCount := 0
      locals := [.int .i16 false]
      basicBlocks := [
        {
          statements := []
          terminator := .sysrootCall
            { kind := .uncheckedMul, width := .i16, signed := false }
            [.constant ⟨.int .i16 false, .scalar (BitVec.ofNat 128 256)⟩,
             .constant ⟨.int .i16 false, .scalar (BitVec.ofNat 128 256)⟩]
            ⟨0, []⟩ (some 1) .continue_
        },
        {
          statements := []
          terminator := .return_
        }
      ]
    }
  ]

/-- Guard `state_sysroot_unchecked_mul_ub`: `sysrootNumBinOp .uncheckedMul` maps
to `.mulUnchecked`, so overflowing `u16::unchecked_mul` faults `.undefined`. -/
theorem refute_state_sysroot_unchecked_mul_ub :
    ReachesResult progSysrootMulUbRefute queryEmpty (.fault .undefined) ∧
    ¬ WellFormed progSysrootMulUbRefute queryEmpty :=
  refutes_wf_of_execFault (fuel := 4) rfl

/-- Two-frame program in which a safe entry body calls an intra-crate
`unsafe fn` that returns normally. -/
noncomputable def progUnsafeCalleeRefute : Program where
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
      isUnsafe := true
      argumentCount := 0
      locals := [u32Ty]
      basicBlocks := [
        {
          statements := [
            .assign ⟨0, []⟩
              (.use (.constant ⟨u32Ty, .scalar (BitVec.ofNat 128 7)⟩))]
          terminator := .return_
        }
      ]
    }
  ]

/-- Guard `state_calls_admitted_unsafe_callee`: `callsAdmitted` rejects an
intra-crate `.call` to an `unsafe fn`, so `initState` fails closed with
`.unsupported` instead of running the callee without its safety contract. -/
theorem refute_state_calls_admitted_unsafe_callee :
    ReachesResult progUnsafeCalleeRefute queryEmpty (.fault .unsupported) ∧
    ¬ WellFormed progUnsafeCalleeRefute queryEmpty :=
  refutes_wf_of_execFault (fuel := 4) rfl

/-- Guard `state_v2_init_uses_entry_memory_for_args`: end-to-end Profile v2
`Program` execution where the caller passes a dangling raw pointer
`p : *const u8 = ⟨some 2, 0, .isize⟩` with empty `callerMem`, and the callee
promotes a stack local `_2 : u8 = 42` via `&raw const _2` before reading `*p`.
`initStateV2` must advance `nextAllocId` past `2` via `entryMemoryForArgsV2` so
`_2` receives `allocId = 3` and reading dangling `*p` faults `.fault .undefined`
(whereas falling back to `entryMemoryWithCaller` assigns `allocId = 2` to `_2`
and unsoundly returns `42`). -/
theorem refute_state_v2_init_uses_entry_memory_for_args :
    let rawU8Const : MirTy := .rawPtr .shared u8Ty
    let prog : Program := {
      scope := .unit
      pointerWidthBits := 64
      mirProfileVersion := 2
      bodies := [{
        argumentCount := 1
        locals := [u8Ty, rawU8Const, u8Ty, rawU8Const]
        basicBlocks := [{
          statements := [
            .storageLive 2,
            .assign { localId := 2, projection := [] }
              (.use (.constant ⟨u8Ty, .scalar (BitVec.ofNat 128 42)⟩)),
            .storageLive 3,
            .assign { localId := 3, projection := [] }
              (.addressOf .shared { localId := 2, projection := [] }),
            .assign { localId := 0, projection := [] }
              (.use (.copy { localId := 1, projection := [.deref] }))
          ]
          terminator := .return_
        }]
        isUnsafe := true
        identity := "guard_mutation::dangling_raw_ptr_vs_stack_alloc"
      }]
    }
    (match initStateV2 prog
        { args := [.ptr ⟨some 2, 0, .isize⟩], callerMem := { allocations := [] } } with
     | .ok s0 =>
       match evalStepV2 prog s0 with
       | .step s1 =>
         match evalStepV2 prog s1 with
         | .step s2 =>
           match evalStepV2 prog s2 with
           | .step s3 =>
             match evalStepV2 prog s3 with
             | .step s4 => evalStepV2 prog s4 = .fault .undefined
             | _ => False
           | _ => False
         | _ => False
       | _ => False
     | .error _ => False) :=
  rfl

/-- Guard `state_v2_vec_counts_as_ref`: a `Vec` local counts as a reference,
so a body holding one may not also hold a raw pointer that could reach the
model-internal handle bytes. -/
theorem refute_state_v2_vec_counts_as_ref :
    bodyMixesRefsAndRawPtrsV2
        { argumentCount := 0,
          locals := [.unit, .vec (.int .i8 false), .rawPtr .shared (.int .i8 false)],
          basicBlocks := [] } = true :=
  rfl

/-- Guard `state_v2_struct_has_ref`: `tyHasRefV2` recurses into `.struct_`
fields, so a struct carrying a reference field cannot share a body with a raw
pointer local under `bodyMixesRefsAndRawPtrsV2`. -/
theorem refute_state_v2_struct_has_ref :
    bodyMixesRefsAndRawPtrsV2
        { argumentCount := 0,
          locals := [.unit,
            .struct_ ⟨910, 8, 3, [0]⟩ [.ref .shared (.int .i8 false)],
            .rawPtr .shared (.int .i8 false)],
          basicBlocks := [] } = true :=
  rfl

/-- Guard `state_v2_init_vtable_coherence`: `initStateV2` rejects an entry body
whose `vtables` table disagrees with `p.vtables`. -/
theorem refute_state_v2_init_vtable_coherence :
    let vt : VTableDesc := {
      traitId := 0
      concreteTy := u32Ty
      size := 4
      alignLog2 := 2
      methods := []
    }
    let body : Body := {
      argumentCount := 0
      locals := [.unit]
      basicBlocks := [{ statements := [], terminator := .return_ }]
      identity := "guard_mutation::incoherent_entry_vtables"
      vtables := []
    }
    let prog : Program := {
      scope := .crate
      pointerWidthBits := 64
      mirProfileVersion := 2
      bodies := [body]
      entryDefId := 0
      vtables := [vt]
    }
    initStateV2 prog { args := [], callerMem := ⟨[]⟩ } = .error .unsupported :=
  rfl

end GuardMutation
