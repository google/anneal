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
import Trusted.MirSemantics.CoreContracts

/-!
# Leaf Positive Sanity Check for `Trusted.MirSemantics.CoreContracts`

Holds positive anti-overreach canaries and shared helpers for
`CoreContractsRefutations.lean` without importing `Boundary.lean` or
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
noncomputable def u32Ty : MirTy := .int .i32 false
noncomputable def u128Ty : MirTy := .int .i128 false
noncomputable def i128Ty : MirTy := .int .i128 true

/-- Refutation-local `Except` projection over `CoreCallOutcome`, mapping
`.panicked` to `corePanicTrap`. -/
noncomputable def coreOutcomeToExcept :
    CoreCallOutcome → Except FaultKind (Val × MemoryState)
  | .ok v m => .ok (v, m)
  | .panicked => .error corePanicTrap
  | .fault k => .error k

/-- Refutation-local `Except` projection over `execCoreContractOpOutcome`. -/
noncomputable def execCoreContractOp (m : MemoryState)
    (op : CoreCallOp) (args : List (MirTy × Val)) (dstTy : MirTy) :
    Except FaultKind (Val × MemoryState) :=
  coreOutcomeToExcept (execCoreContractOpOutcome m op args dstTy)

/-- Read-only 2-byte allocation with id `1` holding initialized bytes, for
the `get_unchecked` input-mutability refutations. -/
noncomputable def sharedInit2Mem : MemoryState :=
  { allocations := [{
      allocId := 1
      alignLog2 := 0
      mutability := .shared
      bytes := [.init 0 none, .init 0 none]
      live := true
    }], nextAllocId := 2 }

/-- Anti-overreach canary: the same `Index::index` and `split_at` calls on a
`&[u8]` input over the `.shared` allocation succeed. -/
theorem positive_core_contracts_slice_shared_input :
    (match execCoreContractOp sharedInit2Mem
        (.sliceIndexRange .shared (.int .i8 false))
        [(.ref .shared (.slice (.int .i8 false)),
            .slicePtr ⟨some 1, 0, .isize⟩ 2),
          (.range (.int .isize false), .range 0 1)]
        (.ref .shared (.slice (.int .i8 false))) with
     | .ok _ => True
     | .error _ => False) ∧
    (match execCoreContractOp sharedInit2Mem
        (.sliceSplitAt .shared (.int .i8 false))
        [(.ref .shared (.slice (.int .i8 false)),
            .slicePtr ⟨some 1, 0, .isize⟩ 2),
          (.int .isize false, .scalar ⟨.isize, false, 1⟩)]
        (.tuple [.ref .shared (.slice (.int .i8 false)),
          .ref .shared (.slice (.int .i8 false))]) with
     | .ok _ => True
     | .error _ => False) :=
  ⟨trivial, trivial⟩

/-- Anti-overreach canary: in-bounds 128-bit checked, saturating, and
overflowing arithmetic succeed without false overflow. -/
theorem positive_core_contracts_i128_in_bounds :
    let u128Ty : MirTy := .int .i128 false
    let u128MaxMinus1 : ScalarVal :=
      ⟨.i128, false, BitVec.ofNat 128 340282366920938463463374607431768211454⟩
    let u128Max : ScalarVal :=
      ⟨.i128, false, BitVec.ofNat 128 340282366920938463463374607431768211455⟩
    let u128One : ScalarVal := ⟨.i128, false, 1⟩
    let u128Two : ScalarVal := ⟨.i128, false, 2⟩
    let u128Three : ScalarVal := ⟨.i128, false, 3⟩
    execCoreContractOp MemoryState.empty (.numCheckedAdd .i128 false)
      [(u128Ty, .scalar u128One), (u128Ty, .scalar u128Two)]
      (.option u128Ty) =
      .ok (.optionVal (some (.scalar u128Three)), MemoryState.empty) ∧
    execCoreContractOp MemoryState.empty (.numSaturatingAdd .i128 false)
      [(u128Ty, .scalar u128MaxMinus1), (u128Ty, .scalar u128One)] u128Ty =
      .ok (.scalar u128Max, MemoryState.empty) ∧
    execCoreContractOp MemoryState.empty (.numOverflowingAdd .i128 false)
      [(u128Ty, .scalar u128One), (u128Ty, .scalar u128Two)]
      (.tuple [u128Ty, .bool]) =
      .ok (.tuple [.scalar u128Three, .bool false], MemoryState.empty) :=
  ⟨rfl, rfl, rfl⟩

/-- Read-only 4-byte allocation holding 2 initialized `u16` elements for the
`get_unchecked` element-stride refutations. -/
noncomputable def sharedInitU16x2Mem : MemoryState :=
  { allocations := [{
      allocId := 1
      alignLog2 := 1
      mutability := .shared
      bytes := [.init 1 none, .init 0 none, .init 2 none, .init 0 none]
      live := true
    }], nextAllocId := 2 }


end GuardMutation
