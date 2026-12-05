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
import Trusted.MirSemantics.Step.PlacesV2

/-!
# Leaf Positive Sanity Check for `Trusted.MirSemantics.Step.PlacesV2`

Holds positive anti-overreach canaries and shared helpers for
`StepPlacesRefutations.lean` without importing `Boundary.lean` or
`GuardRefuteBase.lean`.
-/

namespace GuardMutation

open Trusted.MirAst Trusted.MirSemantics

/-- Empty `MemoryState` alias for leaf fixtures. -/
noncomputable def emptyMemory : MemoryState := MemoryState.empty
noncomputable def u8Ty : MirTy := .int .i8 false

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

/-- Anti-overreach positive canary for `Trusted.MirSemantics.Step.PlacesV2`:
valid pointer offset and valid local read continue to succeed under every
single-guard mutant of `PlacesV2`. -/
theorem step_places_sanity_basic :
    let a : Allocation := {
      allocId := 1, alignLog2 := 0, mutability := .mut,
      bytes := [.init 10 none, .init 20 none], live := true
    }
    let m : MemoryState := { nextAllocId := 2, allocations := [a] }
    evalPtrOffsetV2 m 1 ⟨some 1, 0, .isize⟩ (v2IsizeBits 1) = .ok (.ptr ⟨some 1, 1, .isize⟩) ∧
    readPlaceV2 [.unit, .int .i8 false]
      [.immediate none, .immediate (some (.scalar ⟨.i8, false, 7⟩))]
      m false { localId := 1, projection := [] } =
      .ok (.int .i8 false, some (.scalar ⟨.i8, false, 7⟩),
           [.immediate none, .immediate (some (.scalar ⟨.i8, false, 7⟩))], m) :=
  ⟨rfl, rfl⟩

/-- Live immutable (`.shared`) 4-byte allocation holding initialized bytes. -/
noncomputable def v2SharedInit4Alloc : Allocation :=
  { v2MutInit4Alloc with mutability := .shared }

/-- Live mutable 1-byte allocation holding an uninitialized byte. -/
noncomputable def v2MutUninit1Alloc : Allocation := {
  allocId := 1
  alignLog2 := 0
  mutability := .mut
  bytes := [.uninit]
  live := true
}

/-- Live mutable 1-byte allocation holding invalid `bool` byte `2`. -/
noncomputable def v2InvalidBoolAlloc : Allocation := {
  allocId := 1
  alignLog2 := 0
  mutability := .mut
  bytes := [.init 2 none]
  live := true
}

/-- Deallocated (`live = false`) 4-byte allocation with id `1`. -/
noncomputable def v2DeadAlloc : Allocation :=
  { v2MutInit4Alloc with live := false }

-- ---------------------------------------------------------------------------
-- Trusted/MirSemantics/Bytes.lean Profile v2 guards
-- ---------------------------------------------------------------------------

/-- Admitted zero-sized single-variant fieldless enum (`enum One { A }`). -/
noncomputable def zstOneEnumTy : EnumTy := {
  id := 7
  discrWidth := .isize
  discrSigned := true
  tagRepr := .zeroSized
  discriminants := [0]
}


/-- Overflow pair type `(u8, bool)`. -/
noncomputable def overflowPairU8 : MirTy := .tuple [.int .i8 false, .bool]

/-- Local slots after `move (_1.1)`: field 0 still holds `7_u8`. -/
noncomputable def partialPairLocals : List LocalSlot :=
  [.immediate (some .unit),
    .partialTuple [some (.scalar ⟨.i8, false, BitVec.ofNat 128 7⟩), none]]

/-- Anti-overreach canary: moving field 1 and then field 0 out of an
initialized overflow pair returns both values, leaves field 0 readable in
between, and restores the uninitialized `.immediate none` slot once both
fields are moved. -/
theorem positive_step_v2_partial_tuple_moves :
    readPlaceV2 [.unit, overflowPairU8]
        [.immediate (some .unit),
          .immediate (some (.tuple
            [.scalar ⟨.i8, false, BitVec.ofNat 128 7⟩, .bool false]))]
        MemoryState.empty true
        { localId := 1, projection := [.field 1 .bool] } =
      .ok (.bool, some (.bool false), partialPairLocals, MemoryState.empty) ∧
    readPlaceV2 [.unit, overflowPairU8] partialPairLocals
        MemoryState.empty false
        { localId := 1, projection := [.field 0 (.int .i8 false)] } =
      .ok (.int .i8 false, some (.scalar ⟨.i8, false, BitVec.ofNat 128 7⟩),
        partialPairLocals, MemoryState.empty) ∧
    readPlaceV2 [.unit, overflowPairU8] partialPairLocals
        MemoryState.empty true
        { localId := 1, projection := [.field 0 (.int .i8 false)] } =
      .ok (.int .i8 false, some (.scalar ⟨.i8, false, BitVec.ofNat 128 7⟩),
        [.immediate (some .unit), .immediate none], MemoryState.empty) :=
  ⟨rfl, rfl, rfl⟩

/-- A padding-free stand-in for `MemoryId`, a `struct Node` with fields
`tag: u64`, `id: u64`, and `parent: Option<Box<Node>>` (layout id `7`, fields
at `[16, 0, 8]`), closed. -/
noncomputable def sRecTy : MirTy :=
  .recAdt 7 (.struct_ ⟨7, 24, 3, [16, 0, 8]⟩
    [.int .i64 false, .int .i64 false, .option (.box (.recSelf 7))])

/-- Anti-overreach canary: the `parent` field of a node has the closed type
`Option<Box<Node>>`, at byte offset 8, and the `id` field is the `u64` at
offset 0. -/
theorem positive_step_v2_rec_projections :
    stepProjectedTyV2 sRecTy [.field 2 (.option (.box sRecTy))] =
      some (.option (.box sRecTy)) ∧
    projectMemoryLayoutV2 sRecTy [.field 2 (.option (.box sRecTy))] =
      .ok (.option (.box sRecTy), 8) ∧
    projectMemoryLayoutV2 sRecTy [.field 1 (.int .i64 false)] =
      .ok (.int .i64 false, 0) :=
  ⟨rfl, rfl, rfl⟩

end GuardMutation
