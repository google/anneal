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
public import Init.Data.BitVec.BasicAux
public import Init.Data.Nat.Basic
public import Init.Data.List.Basic
public import Init.Control.Except
public import Trusted
public import Trusted.MirAst
public import Trusted.MirModel
public import Trusted.MirSemantics
public import Trusted.Framework
public import Trusted.Framework.Instances

public section

namespace Anneal.Core.DynTraitCanaries

open Trusted.MirAst
open Trusted.MirSemantics
open Trusted.Framework

/-!
# Trait-Object & VTable Safety Canaries (`Anneal.Core.DynTraitCanaries`)

Pass-1 positive and negative semantic controls exercising symbolic `VTableDesc`
validation, `evalVtableCallV2` receiver/trait/mutability enforcement,
non-forged `MirTy.dynMetadata` decoding, conservative `SharedReadWrite` retag
classification (`RetagPermV2.sharedReadWrite`), and dynamic
`core::mem::{size_of_val, align_of_val}` over heterogeneous trait impls.
-/

@[expose] def u32Ty : MirTy := .int .i32 false
@[expose] def u64Ty : MirTy := .int .i64 false
@[expose] def usizeTy : MirTy := .int .isize false

@[expose] def smallStruct : MirTy :=
  .struct_ { id := 1, size := 4, alignLog2 := 2, fieldOffsets := [0] } [u32Ty]

@[expose] def largeStruct : MirTy :=
  .struct_ { id := 2, size := 16, alignLog2 := 3, fieldOffsets := [0, 4, 8] }
    [u32Ty, u32Ty, u64Ty]

@[expose] def smallAlloc : Allocation := {
  allocId := 1
  alignLog2 := 2
  mutability := .mut
  bytes := [.init 1, .init 0, .init 0, .init 0]
  live := true
}

@[expose] def largeAlloc : Allocation := {
  allocId := 2
  alignLog2 := 3
  mutability := .mut
  bytes := [
    .init 1, .init 0, .init 0, .init 0,
    .init 2, .init 0, .init 0, .init 0,
    .init 3, .init 0, .init 0, .init 0,
    .init 0, .init 0, .init 0, .init 0
  ]
  live := true
}

@[expose] def testMem : MemoryState := {
  allocations := [smallAlloc, largeAlloc]
  nextAllocId := 3
}

@[expose] def dummyMutCallee : Body := {
  argumentCount := 1
  locals := [u32Ty, .ref .mut smallStruct]
  basicBlocks := [{
    statements := []
    terminator := .return_
  }]
  isUnsafe := false
  identity := "dyn_trait_canaries::mut_method"
  isExternal := false
  abi := .rust
}

@[expose] def vtSmall : VTableDesc := {
  traitId := 0
  concreteTy := smallStruct
  size := 4
  alignLog2 := 2
  methods := [{ slotIdx := 0, callee := 0, requiresMut := true }]
}

@[expose] def vtLarge : VTableDesc := {
  traitId := 0
  concreteTy := largeStruct
  size := 16
  alignLog2 := 3
  methods := []
}

@[expose] def vtOtherTrait : VTableDesc := {
  traitId := 1
  concreteTy := smallStruct
  size := 4
  alignLog2 := 2
  methods := []
}

@[expose] def vtablesTwo : List VTableDesc := [vtSmall, vtLarge]
@[expose] def vtablesTwoTraits : List VTableDesc := [vtSmall, vtOtherTrait]

@[expose] def ptrSmall : PtrVal := ⟨some 1, 0, .isize⟩
@[expose] def ptrLarge : PtrVal := ⟨some 2, 0, .isize⟩

/-- Out-of-bounds `vtId` fails closed with `.error .undefined`. -/
theorem neg_oob_vtable_ref_invalid :
    refValidInMemWithVTables [vtSmall] testMem .shared (.dynTrait 0)
      (.dynPtr ptrSmall 1) = .error .undefined := rfl

/-- Mismatched `vt.traitId` (`1 ≠ 0`) fails closed with `.error .undefined`. -/
theorem neg_wrong_trait_vtable_ref_invalid :
    refValidInMemWithVTables vtablesTwoTraits testMem .shared (.dynTrait 0)
      (.dynPtr ptrSmall 1) = .error .undefined := rfl

/-- Calling a `&mut self` vtable slot through a shared `&dyn Trait` receiver
fails closed with `.fault .undefined`. -/
theorem neg_shared_dyn_cannot_call_mut_slot :
    let callerBody : Body := {
      argumentCount := 1
      locals := [u32Ty, .ref .shared (.dynTrait 0)]
      basicBlocks := [{
        statements := []
        terminator :=
          .vtableCall 0 0 [.copy ⟨1, []⟩] ⟨0, []⟩ (some 0) .continue_
      }]
      identity := "dyn_trait_canaries::caller"
      vtables := [vtSmall]
    }
    let prog : Program := {
      bodies := [dummyMutCallee, callerBody]
      entryDefId := 1
      pointerWidthBits := 64
      mirProfileVersion := 2
      scope := .crate
      vtables := [vtSmall]
    }
    let frame : FrameState := {
      defId := 1
      blockIdx := 0
      stmtIdx := 0
      locals := [.immediate none, .immediate (some (.dynPtr ptrSmall 0))]
    }
    evalVtableCallV2 prog callerBody frame [] testMem ⟨[smallAlloc]⟩
      0 0 [.copy ⟨1, []⟩] ⟨0, []⟩ (some 0) .continue_ = .fault .undefined :=
  rfl

/-- Calling a vtable slot on a receiver whose `vt.traitId` does not match the
call's `traitId` fails closed with `.fault .undefined`. -/
theorem neg_wrong_trait_vtable_call_faults :
    let callerBody : Body := {
      argumentCount := 1
      locals := [u32Ty, .ref .shared (.dynTrait 0)]
      basicBlocks := [{
        statements := []
        terminator :=
          .vtableCall 0 0 [.copy ⟨1, []⟩] ⟨0, []⟩ (some 0) .continue_
      }]
      identity := "dyn_trait_canaries::caller_wrong_trait"
      vtables := vtablesTwoTraits
    }
    let prog : Program := {
      bodies := [dummyMutCallee, callerBody]
      entryDefId := 1
      pointerWidthBits := 64
      mirProfileVersion := 2
      scope := .crate
      vtables := vtablesTwoTraits
    }
    let frame : FrameState := {
      defId := 1
      blockIdx := 0
      stmtIdx := 0
      locals := [.immediate none, .immediate (some (.dynPtr ptrSmall 1))]
    }
    evalVtableCallV2 prog callerBody frame [] testMem ⟨[smallAlloc]⟩
      0 0 [.copy ⟨1, []⟩] ⟨0, []⟩ (some 0) .continue_ = .fault .undefined :=
  rfl

/-- Provenance-free forged `DynMetadata` bytes (`prov = none`) are rejected by
`decodeValV2` as `.ok none`. -/
theorem neg_forged_zero_dyn_metadata_rejected :
    let zeroBytes : List AllocByte :=
      [.init 0 none, .init 0 none, .init 0 none, .init 0 none,
       .init 0 none, .init 0 none, .init 0 none, .init 0 none]
    decodeValV2 profileV2TargetEndian (.dynMetadata 0) zeroBytes = .ok none :=
  rfl

/-- Overlapping `&mut S` and `&dyn Trait` on the same allocation are rejected
by `spansPairwiseDisjoint` (`= false`). -/
theorem neg_overlapping_mut_and_shared_dyn_rejected :
    spansPairwiseDisjoint
      (valueAccessSpansListWithVTables vtablesTwo testMem
        [.ref .mut smallStruct, .ref .shared (.dynTrait 0)]
        [.ptr ptrSmall, .dynPtr ptrSmall 0]) = false := rfl

/-- Two overlapping shared `&dyn Trait` references on the same allocation are
admitted by `spansPairwiseDisjoint` (`= true`). -/
theorem pos_overlapping_shared_dyn_admitted :
    spansPairwiseDisjoint
      (valueAccessSpansListWithVTables vtablesTwo testMem
        [.ref .shared (.dynTrait 0), .ref .shared (.dynTrait 0)]
        [.dynPtr ptrSmall 0, .dynPtr ptrSmall 0]) = true := rfl

/-- Retag permission classification: `&dyn Trait` classifies as
`.sharedReadWrite` (preserving the seam so future Tree Borrows retags do not
assume `Frozen` across a trait-object boundary), `&mut dyn Trait` as `.unique`,
and shared concrete `UnsafeCell`-free pointees as `.frozen`. -/
theorem conservative_shared_dyn_retag_classification :
    retagPermOfRefV2 .shared (.dynTrait 0) = .sharedReadWrite ∧
    retagPermOfRefV2 .mut (.dynTrait 0) = .unique ∧
    retagPermOfRefV2 .shared smallStruct = .frozen := ⟨rfl, rfl, rfl⟩

/-- Wide trait-object references (`&dyn Trait` and `&mut dyn Trait`) are
inhabited under `isInhabitedV2Ty`, matching `&str` and `&[T]`. -/
theorem pos_dyn_ref_inhabited :
    isInhabitedV2Ty (.ref .shared (.dynTrait 0)) = true ∧
    isInhabitedV2Ty (.ref .mut (.dynTrait 0)) = true ∧
    isInhabitedV2Ty (.dynTrait 0) = false := ⟨rfl, rfl, rfl⟩

/-- Direct calls (`evalCallV2`) reject a callee whose `vtables` disagree with
`p.vtables`. -/
theorem neg_direct_call_incoherent_vtables_rejected :
    let callerBody : Body := {
      argumentCount := 0
      locals := [u32Ty]
      basicBlocks := [{
        statements := []
        terminator := .call 0 [] ⟨0, []⟩ (some 0) .continue_
      }]
      identity := "dyn_trait_canaries::direct_caller"
      vtables := [vtSmall]
    }
    let mismatchedCallee : Body := {
      argumentCount := 0
      locals := [u32Ty]
      basicBlocks := [{ statements := [], terminator := .return_ }]
      identity := "dyn_trait_canaries::direct_callee"
      vtables := [vtLarge]
    }
    let prog : Program := {
      bodies := [mismatchedCallee, callerBody]
      entryDefId := 1
      pointerWidthBits := 64
      mirProfileVersion := 2
      scope := .crate
      vtables := [vtSmall]
    }
    let frame : FrameState := {
      defId := 1
      blockIdx := 0
      stmtIdx := 0
      locals := [.immediate none]
    }
    evalCallV2 prog callerBody frame [] testMem ⟨[smallAlloc]⟩
      0 [] ⟨0, []⟩ (some 0) .continue_ = .fault .unsupported := rfl

/-- Dynamic `size_of_val` and `align_of_val` return `(4, 4)` for `smallStruct`
and `(16, 8)` for `largeStruct`. -/
theorem pos_dynamic_size_and_align_of_val :
    execCoreContractOpWithVTablesOutcome vtablesTwo testMem
      (.memSizeOfVal (.dynTrait 0))
      [(.ref .shared (.dynTrait 0), .dynPtr ptrSmall 0)]
      usizeTy =
      .ok (.scalar ⟨.isize, false, truncateBits .isize (BitVec.ofNat 128 4)⟩)
        testMem ∧
    execCoreContractOpWithVTablesOutcome vtablesTwo testMem
      (.memAlignOfVal (.dynTrait 0))
      [(.ref .shared (.dynTrait 0), .dynPtr ptrLarge 1)]
      usizeTy =
      .ok (.scalar ⟨.isize, false, truncateBits .isize (BitVec.ofNat 128 8)⟩)
        testMem := ⟨rfl, rfl⟩

/-- Vtable-quantified `size_of_val` refutes a false fixed-size claim (`= 4`)
across heterogeneous `{4 B, 16 B}` concrete trait impls. -/
theorem neg_universal_size_of_val_four_refuted :
    ¬ (∀ (vtId : Nat) (p : PtrVal),
        refValidInMemWithVTables vtablesTwo testMem .shared (.dynTrait 0)
          (.dynPtr p vtId) = .ok () →
        execCoreContractOpWithVTablesOutcome vtablesTwo testMem
          (.memSizeOfVal (.dynTrait 0))
          [(.ref .shared (.dynTrait 0), .dynPtr p vtId)]
          usizeTy =
          .ok (.scalar ⟨.isize, false, truncateBits .isize (BitVec.ofNat 128 4)⟩)
            testMem) := by
  intro hAll
  have h1 := hAll 1 ptrLarge rfl
  cases h1

/-- Immutable `.shared` allocation for testing `&mut dyn Trait` rejection on
read-only memory. -/
@[expose] def roSmallAlloc : Allocation := {
  allocId := 1
  alignLog2 := 2
  mutability := .shared
  bytes := [.init 1, .init 0, .init 0, .init 0]
  live := true
}

@[expose] def roMem : MemoryState := {
  allocations := [roSmallAlloc]
  nextAllocId := 2
}

/-- `ValidMirReturnValV2` accepts a valid `&dyn Trait` return value using
`body.vtables` instead of failing with `.unsupported`. -/
theorem pos_valid_mir_return_val_v2_dyn :
    let body : Body := {
      argumentCount := 1
      locals := [.ref .shared (.dynTrait 0), .ref .shared (.dynTrait 0)]
      basicBlocks := [{ statements := [], terminator := .return_ }]
      identity := "dyn_trait_canaries::ret_dyn"
      vtables := [vtSmall]
    }
    ValidMirReturnValV2 body (.dynPtr ptrSmall 0) ⟨[smallAlloc]⟩ :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- `mirProfileV2RequiredGaps` discloses the closed-world local vtable
assumption whenever a body uses `dyn Trait` / `vtables`. -/
theorem pos_profile_v2_gaps_disclose_closed_world_dyn :
    let body : Body := {
      argumentCount := 1
      locals := [u32Ty, .ref .shared (.dynTrait 0)]
      basicBlocks := [{ statements := [], terminator := .return_ }]
      identity := "dyn_trait_canaries::closed_world_gap"
      vtables := [vtSmall]
    }
    mirProfileV2RequiredGaps body =
      [.unverifiedDownstream "closed_world_dyn_vtables",
       .callerMemoryThreadIsolation "mir_profile_v2"] :=
  rfl

/-- `CoreCallOp.optionUnwrap` succeeds on `Some(&dyn Trait)` with a valid
trait-object pointer and faults `.undefined` on an invalid `vtId`. -/
theorem pos_and_neg_option_unwrap_dyn_ref :
    let dynRefTy : MirTy := .ref .shared (.dynTrait 0)
    execCoreCallOpWithVTablesOutcome [vtSmall] testMem
      (.optionUnwrap dynRefTy)
      [(.option dynRefTy, .optionVal (some (.dynPtr ptrSmall 0)))]
      dynRefTy = .ok (.dynPtr ptrSmall 0) testMem ∧
    execCoreCallOpWithVTablesOutcome [vtSmall] testMem
      (.optionUnwrap dynRefTy)
      [(.option dynRefTy, .optionVal (some (.dynPtr ptrSmall 1)))]
      dynRefTy = .fault .undefined :=
  ⟨rfl, rfl⟩

/-- `.cast .unsize` from `&mut dyn Trait` to `&dyn Trait` rejects an invalid
`&mut dyn Trait` pointing at a non-ZST `.shared` allocation. -/
theorem neg_unsize_mut_dyn_to_shared_dyn_rejects_shared_alloc :
    evalRvalueV2
      [.ref .shared (.dynTrait 0), .ref .mut (.dynTrait 0)]
      [.immediate none, .immediate (some (.dynPtr ptrSmall 0))]
      roMem
      (.ref .shared (.dynTrait 0))
      (.cast .unsize (.copy ⟨1, []⟩) (.ref .shared (.dynTrait 0)))
      [vtSmall] = .error .undefined :=
  rfl

/-- `sizeAndAlignOfValWithVTables` validates at `argMut`, rejecting an invalid
`&mut dyn Trait` pointing at a non-ZST `.shared` allocation. -/
theorem neg_size_of_val_mut_dyn_on_shared_alloc_rejected :
    execCoreContractOpWithVTablesOutcome [vtSmall] roMem
      (.memSizeOfVal (.dynTrait 0))
      [(.ref .mut (.dynTrait 0), .dynPtr ptrSmall 0)]
      usizeTy = .fault .undefined :=
  rfl

/-- `programVTablesAdmittedV2` rejects duplicate `(traitId, concreteTy)` keys
across `p.vtables`. -/
theorem neg_duplicate_vtable_key_rejected :
    let body : Body := {
      argumentCount := 0
      locals := [.unit]
      basicBlocks := [{ statements := [], terminator := .return_ }]
      identity := "dyn_trait_canaries::dup_vt"
      vtables := [vtSmall, vtSmall]
    }
    let prog : Program := {
      bodies := [body]
      entryDefId := 0
      pointerWidthBits := 64
      mirProfileVersion := 2
      scope := .crate
      vtables := [vtSmall, vtSmall]
    }
    programVTablesAdmittedV2 prog body = false :=
  rfl

/-- `checkValV2` enforces `vtId < 2^64` on `.dynPtr` (`&dyn` / `*const dyn`)
and `.dynMeta`, matching `encodeValV2`. -/
theorem neg_check_val_v2_rejects_huge_vt_id :
    checkValV2 (.dynPtr ptrSmall (Nat.pow 2 64))
      (.ref .shared (.dynTrait 0)) = false ∧
    checkValV2 (.dynPtr ptrSmall (Nat.pow 2 64))
      (.rawPtr .shared (.dynTrait 0)) = false ∧
    checkValV2 (.dynMeta (Nat.pow 2 64)) (.dynMetadata 0) = false ∧
    checkValV2 (.dynMeta 0) (.dynMetadata 0) = true :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- `refsValidInMemWithVTables` validates vtable existence and `traitId` for
`*const/*mut dyn Trait` and `DynMetadata<dyn Trait>` (preventing forged `vtId`
entry arguments from triggering false UB on `UnOp.ptrMetadata`). -/
theorem pos_and_neg_raw_dyn_and_metadata_vtable_valid :
    refsValidInMemWithVTables [vtSmall] testMem
      (.rawPtr .shared (.dynTrait 0)) (.dynPtr ptrSmall 0) = true ∧
    refsValidInMemWithVTables [vtSmall] testMem
      (.rawPtr .shared (.dynTrait 0)) (.dynPtr ptrSmall 1) = false ∧
    refsValidInMemWithVTables vtablesTwoTraits testMem
      (.rawPtr .shared (.dynTrait 0)) (.dynPtr ptrSmall 1) = false ∧
    refsValidInMemWithVTables [vtSmall] testMem
      (.dynMetadata 0) (.dynMeta 0) = true ∧
    refsValidInMemWithVTables [vtSmall] testMem
      (.dynMetadata 0) (.dynMeta 1) = false ∧
    refsValidInMemWithVTables vtablesTwoTraits testMem
      (.dynMetadata 0) (.dynMeta 1) = false :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- `nestedOwnedRefDynSpansV2` recurses through `.adtEnum` / `.adtVal` payloads
consistently with `refAccessSpansWithVTables` and
`refsValidInMemWithVTables`, collecting the non-empty nested `Box<u64>` heap
span reachable through `&dyn Trait`. -/
theorem pos_nested_owned_ref_dyn_spans_walks_adt_enum :
    let adtLay : AdtEnumLayout := {
      id := 77
      size := 16
      alignLog2 := 3
      discrWidth := .i8
      discrSigned := false
      discriminants := [0]
      tagOffset := 0
      tagWidth := .i8
      tagSigned := false
      tagValidStart := 0
      tagValidEnd := 0
      encoding := .single
    }
    let boxAlloc : Allocation := {
      allocId := 1
      alignLog2 := 3
      mutability := .mut
      bytes := List.replicate 8 (.init 0 (some 2))
      live := true
    }
    let heapAlloc : Allocation := {
      allocId := 2
      alignLog2 := 3
      mutability := .mut
      bytes := List.replicate 8 (.init 42 none)
      live := true
    }
    let boxMem : MemoryState := {
      allocations := [boxAlloc, heapAlloc]
      nextAllocId := 3
    }
    let vtBox : VTableDesc := {
      traitId := 0
      concreteTy := .box u64Ty
      size := 8
      alignLog2 := 3
      methods := []
    }
    let enumTy : MirTy := .adtEnum adtLay [.ref .shared (.dynTrait 0)]
    nestedOwnedRefDynSpansV2 [vtBox] boxMem enumTy
      (.adtVal 0 (.dynPtr ⟨some 1, 0, .isize⟩ 0)) = [(false, 2, 0, 8)] :=
  rfl

end Anneal.Core.DynTraitCanaries
