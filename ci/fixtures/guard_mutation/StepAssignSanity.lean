-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import Init.NotationExtra
import Trusted.MirAst
import Trusted.MirModel
import Trusted.MirSemantics.Step.AssignV2

/-!
# Leaf Positive Sanity Check for `Trusted.MirSemantics.Step.AssignV2`

Holds positive anti-overreach canaries and shared helpers for
`StepAssignRefutations.lean` without importing `Boundary.lean` or
`GuardRefuteBase.lean`.
-/

namespace GuardMutation

open Trusted.MirAst Trusted.MirSemantics

/-- Empty `MemoryState` alias for leaf fixtures. -/
noncomputable def emptyMemory : MemoryState := MemoryState.empty

/-- Live mutable 4-byte allocation holding initialized `0` bytes. -/
noncomputable def v2MutInit4Alloc : Allocation := {
  allocId := 1
  alignLog2 := 2
  mutability := .mut
  bytes := [.init 0 none, .init 0 none, .init 0 none, .init 0 none]
  live := true
}

/-- Wrap a single allocation in a `MemoryState`. -/
noncomputable def v2MemOf (a : Allocation) : MemoryState :=
  { nextAllocId := 2, allocations := [a] }

/-- Construct an `isize` scalar `Val` from its two's-complement bit pattern. -/
noncomputable def v2IsizeBits (bits : Nat) : Val :=
  .scalar ⟨.isize, true, BitVec.ofNat 128 bits⟩

/-- Construct a `usize` scalar `Val`. -/
noncomputable def v2UsizeVal (n : Nat) : Val :=
  .scalar ⟨.isize, false, BitVec.ofNat 128 n⟩

/-- Pure AST type aliases (no `Boundary.lean` dependency). -/
noncomputable def u8Ty : MirTy := .int .i8 false
noncomputable def u32Ty : MirTy := .int .i32 false

/-- Anti-overreach positive canary for `Trusted.MirSemantics.Step.AssignV2`:
valid immediate local assignment continues to succeed under every single-guard
mutant of `AssignV2`. -/
theorem step_assign_sanity_basic :
    let body : Body := { argumentCount := 0, locals := [.unit, u8Ty], basicBlocks := [] }
    let frame : FrameState := { defId := 0, blockIdx := 0, stmtIdx := 0, locals := [.immediate none, .immediate none] }
    match evalStatementV2 body frame MemoryState.empty { allocations := [] }
        (.assign { localId := 1, projection := [] }
          (.use (.constant { ty := u8Ty, lit := .scalar 42 }))) with
    | .step _ => True
    | _ => False :=
  trivial

/-- Anti-overreach canary for zero-size raw-pointer dereference stores and
reads (`writePlaceV2` / `readPlaceV2`): `*mut ()` into a dead `.shared`
allocation succeeds consistently with `Memory.lean`. -/
theorem positive_step_v2_zst_raw_ptr_write_and_read :
    (match writePlaceV2
        [.unit, .rawPtr .mut .unit]
        [.immediate (some .unit), .immediate (some (.ptr ⟨some 1, 0, .isize⟩))]
        { allocations := [{
            allocId := 1
            alignLog2 := 0
            mutability := .shared
            bytes := [.init 0 none]
            live := false
          }], nextAllocId := 2 }
        { localId := 1, projection := [.deref] }
        .unit
        .unit with
     | .ok _ => True
     | .error _ => False) ∧
    (match readPlaceV2
        [.unit, .rawPtr .mut .unit]
        [.immediate (some .unit), .immediate (some (.ptr ⟨some 1, 0, .isize⟩))]
        { allocations := [{
            allocId := 1
            alignLog2 := 0
            mutability := .shared
            bytes := [.init 0 none]
            live := false
          }], nextAllocId := 2 }
        false
        { localId := 1, projection := [.deref] } with
     | .ok (.unit, some .unit, _, _) => True
     | _ => False) :=
  ⟨trivial, trivial⟩

/-- Anti-overreach positive canary for `writePlaceV2` / `writePlaceDestV2`
`.derefProjected` and `.derefSlice` arms on read-only allocations: storing a
zero-sized `()` value through a projected ZST field of a non-zero struct, a ZST
field of a ZST struct, a ZST array element, a ZST slice element, or a ZST field
of a non-zero slice element into a live `.shared` allocation succeeds without
modifying memory. -/
theorem positive_step_v2_write_deref_projected_and_slice_readonly_zst :
    let u8Ty : MirTy := .int .i8 false
    let mixedStructTy : MirTy := .struct_ ⟨102, 1, 0, [0, 1]⟩ [u8Ty, .unit]
    let zstStructTy : MirTy := .struct_ ⟨103, 0, 0, [0]⟩ [.unit]
    let zstArrTy : MirTy := .array .unit 2
    let p1 : PtrVal := ⟨some 1, 0, .isize⟩
    let shared1Mem : MemoryState := {
      allocations := [{
        allocId := 1, alignLog2 := 0, mutability := .shared,
        bytes := [.init 0 none], live := true
      }]
      nextAllocId := 2
    }
    let shared0Mem : MemoryState := {
      allocations := [{
        allocId := 1, alignLog2 := 0, mutability := .shared,
        bytes := [], live := true
      }]
      nextAllocId := 2
    }
    let ptrLocs : List LocalSlot := [.immediate (some .unit), .immediate (some (.ptr p1))]
    let slice2Locs : List LocalSlot :=
      [.immediate (some .unit), .immediate (some (.slicePtr p1 2))]
    let slice1Locs : List LocalSlot :=
      [.immediate (some .unit), .immediate (some (.slicePtr p1 1))]
    -- 1. `.derefProjected` ZST field of a non-zero struct in `.shared`
    --    succeeds.
    resolvePlaceDestV2 [.unit, .ref .mut mixedStructTy] ptrLocs shared1Mem
        { localId := 1, projection := [.deref, .field 1 .unit] } .unit =
      .ok (.derefProjected mixedStructTy ⟨1, 0⟩ .unit 1 p1) ∧
    writePlaceV2 [.unit, .ref .mut mixedStructTy] ptrLocs shared1Mem
        { localId := 1, projection := [.deref, .field 1 .unit] } .unit .unit =
      .ok (ptrLocs, shared1Mem) ∧
    -- 2. `.derefProjected` ZST field of a ZST struct in 0-byte `.shared`
    --    succeeds.
    resolvePlaceDestV2 [.unit, .ref .mut zstStructTy] ptrLocs shared0Mem
        { localId := 1, projection := [.deref, .field 0 .unit] } .unit =
      .ok (.derefProjected zstStructTy ⟨0, 0⟩ .unit 0 p1) ∧
    writePlaceV2 [.unit, .ref .mut zstStructTy] ptrLocs shared0Mem
        { localId := 1, projection := [.deref, .field 0 .unit] } .unit .unit =
      .ok (ptrLocs, shared0Mem) ∧
    -- 3. `.derefProjected` ZST array element in 0-byte `.shared` succeeds.
    resolvePlaceDestV2 [.unit, .ref .mut zstArrTy] ptrLocs shared0Mem
        { localId := 1, projection := [.deref, .constantIndex 1 2 false] } .unit =
      .ok (.derefProjected zstArrTy ⟨0, 0⟩ .unit 0 p1) ∧
    writePlaceV2 [.unit, .ref .mut zstArrTy] ptrLocs shared0Mem
        { localId := 1, projection := [.deref, .constantIndex 1 2 false] } .unit .unit =
      .ok (ptrLocs, shared0Mem) ∧
    -- 4. `.derefSlice` ZST slice element in 0-byte `.shared` succeeds.
    resolvePlaceDestV2 [.unit, .ref .mut (.slice .unit)] slice2Locs shared0Mem
        { localId := 1, projection := [.deref, .constantIndex 1 2 false] } .unit =
      .ok (.derefSlice .unit 1 0) ∧
    writePlaceV2 [.unit, .ref .mut (.slice .unit)] slice2Locs shared0Mem
        { localId := 1, projection := [.deref, .constantIndex 1 2 false] } .unit .unit =
      .ok (slice2Locs, shared0Mem) ∧
    -- 5. `.derefSlice` ZST field of a non-zero slice element in `.shared`
    --    succeeds.
    resolvePlaceDestV2 [.unit, .ref .mut (.slice mixedStructTy)] slice1Locs shared1Mem
        { localId := 1, projection := [.deref, .constantIndex 0 1 false, .field 1 .unit] } .unit =
      .ok (.derefSlice .unit 1 1) ∧
    writePlaceV2 [.unit, .ref .mut (.slice mixedStructTy)] slice1Locs shared1Mem
        { localId := 1, projection := [.deref, .constantIndex 0 1 false, .field 1 .unit] }
        .unit .unit =
      .ok (slice1Locs, shared1Mem) :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩


/-- Admitted zero-sized single-variant fieldless enum (`enum One { A }`). -/
noncomputable def zstOneEnumTy : EnumTy := {
  id := 7
  discrWidth := .isize
  discrSigned := true
  tagRepr := .zeroSized
  discriminants := [0]
}


/-- Anti-overreach canary for provenance-free zero-size reference
dereferences: reading and writing `*r` for `r : &mut One` holding an aligned,
non-null address without provenance succeeds, consistently with
`refValidInMem` admitting such references at entry. -/
theorem positive_step_v2_zst_enum_no_provenance_deref :
    (match readPlaceV2
        [.unit, .ref .mut (.enum zstOneEnumTy)]
        [.immediate (some .unit), .immediate (some (.ptr ⟨none, 1, .isize⟩))]
        MemoryState.empty
        false
        { localId := 1, projection := [.deref] } with
     | .ok (_, some (.enumVal _ 0), _, _) => True
     | _ => False) ∧
    (match writePlaceV2
        [.unit, .ref .mut (.enum zstOneEnumTy)]
        [.immediate (some .unit), .immediate (some (.ptr ⟨none, 1, .isize⟩))]
        MemoryState.empty
        { localId := 1, projection := [.deref] }
        (.enum zstOneEnumTy)
        (.enumVal zstOneEnumTy 0) with
     | .ok _ => True
     | .error _ => False) :=
  ⟨trivial, trivial⟩

end GuardMutation
