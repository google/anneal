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
public import Init.SimpLemmas
public import Init.Control.Except
public import Trusted.MirAst
public import Trusted.MirModel
public import Trusted.MirSemantics
public import Trusted.Framework
public import Trusted.Framework.Instances
public import Trusted.Framework.Bridge
public import Anneal.MirWp.TbFraming

public section

/-!
# D3-A + D3-B Join Canaries (`Anneal.MiriTreeBorrows.D3JoinCanaries`)

Pass-1 positive and negative semantic controls verifying the integration of
`D3-B` (`VTableDesc`, `RetagPermV2.sharedReadWrite`, `&dyn Trait`,
`DynMetadata`, `TerminatorKind.vtableCall`) into `D3-A` (`MirProfileV3Tb`
Ring-0 Tree Borrows):

1. **Static admission, `closed_world_dyn_vtables` gap disclosure, and entry
   validation:** `MirProfileV3Tb` admits coherent `&dyn Trait` + raw-pointer
   programs, discloses `.unverifiedDownstream "closed_world_dyn_vtables"`, and
   rejects incoherent `vtables`, missing trait descriptors, or raw-pointer +
   heap-owning vtable combinations.
2. **`RetagPermV2.sharedReadWrite` -> Tree Borrows `.cell` on `&dyn Trait`:**
   Under zero-meta `MirProfileV3Tb` (`{ bodyMeta := [] }`), `&dyn Trait` retags
   as `.cell` (`SharedReadWrite`) over `[off, off + vt.size)`, permitting
   interior writes through derived/aliased raw pointers while trapping UB if
   overridden with `isFreeze := true, isDynTrait := true`.
3. **Dynamic `VTableDesc.size` reborrow precision:** The same `&mut dyn Trait`
   program succeeds when `vtSmall.size = 4` leaves adjacent offset `[4, 8)`
   unprotected, and traps `.fault .undefined` when `vtLarge.size = 8` covers
   offset `[4, 8)`.
4. **`vtableCall` `FnEntry` protectors & release:** `evalVtableCallTb` pushes a
   fresh protector frame protecting concrete `self`, rejecting foreign writes
   during `&self` calls and foreign reads during `&mut self` calls, releasing
   the protector on `evalReturnToCallerTb`, and rejecting `&mut self` dispatch
   on `&dyn Trait`.
5. **Unsize coercion, `PtrMetadata`, `size_of_val`, `align_of_val`, and
   indirect stack round-trip (`tbValBytesProvOk`):** End-to-end unsize
   `&mut S -> &mut dyn Trait`, virtual mutation, dynamic layout queries, and
   `BehaviorTbWith` adequacy lifting.
-/

namespace Anneal.MiriTreeBorrows.D3JoinCanaries

open Trusted.MirAst
open Trusted.MirSemantics
open Trusted.Framework
open Anneal.MirWp

@[expose] def u32Ty : MirTy := .int .i32 false
@[expose] def usizeTy : MirTy := .int .isize false

@[expose] def smallStruct : MirTy :=
  .struct_ { id := 1, size := 4, alignLog2 := 2, fieldOffsets := [0] } [u32Ty]

@[expose] def largeStruct : MirTy :=
  .struct_ { id := 2, size := 8, alignLog2 := 2, fieldOffsets := [0, 4] } [u32Ty, u32Ty]

@[expose] def u32Val (n : Nat) : Val :=
  .scalar ⟨.i32, false, BitVec.ofNat 128 n⟩

@[expose] def usizeVal (n : Nat) : Val :=
  .scalar ⟨.isize, false, BitVec.ofNat 128 n⟩

@[expose] def u32LeBytes (b0 : UInt8) : List AllocByte :=
  [ AllocByte.init b0 none,
    AllocByte.init 0 none,
    AllocByte.init 0 none,
    AllocByte.init 0 none ]

/-- Concrete `<SmallStruct as Trait>::get(&self) -> u32`. -/
@[expose] def smallGetBody (vts : List VTableDesc) : Body :=
  { argumentCount := 1
    isUnsafe := false
    identity := "d3join::small_get"
    locals := [u32Ty, .ref .shared smallStruct]
    basicBlocks := [{
      statements := [
        .assign ⟨0, []⟩ (.use (.copy ⟨1, [.deref, .field 0 u32Ty]⟩))
      ]
      terminator := .return_
    }]
    vtables := vts }

/-- Concrete `<SmallStruct as Trait>::set(&mut self, val: u32) -> u32`. -/
@[expose] def smallSetBody (vts : List VTableDesc) : Body :=
  { argumentCount := 2
    isUnsafe := false
    identity := "d3join::small_set"
    locals := [u32Ty, .ref .mut smallStruct, u32Ty]
    basicBlocks := [{
      statements := [
        .assign ⟨1, [.deref, .field 0 u32Ty]⟩ (.use (.copy ⟨2, []⟩)),
        .assign ⟨0, []⟩ (.use (.copy ⟨1, [.deref, .field 0 u32Ty]⟩))
      ]
      terminator := .return_
    }]
    vtables := vts }

/-- Concrete `<SmallStruct as Trait>::shared_alias_write(&self, raw: *mut u32)`:
writes through `raw` while `self: &SmallStruct` is protected (`.frozen`),
triggering `.protectedDisabled` UB when `raw` aliases `self`. -/
@[expose] def smallSharedAliasWriteBody (vts : List VTableDesc) : Body :=
  { argumentCount := 2
    isUnsafe := false
    identity := "d3join::small_shared_alias_write"
    locals := [u32Ty, .ref .shared smallStruct, .rawPtr .mut u32Ty]
    basicBlocks := [{
      statements := [
        .assign ⟨2, [.deref]⟩ (.use (.constant ⟨u32Ty, .scalar 99⟩)),
        .assign ⟨0, []⟩ (.use (.copy ⟨1, [.deref, .field 0 u32Ty]⟩))
      ]
      terminator := .return_
    }]
    vtables := vts }

/-- Concrete `<SmallStruct as Trait>::mut_alias_read(&mut self, raw)`:
reads through `raw` while `self: &mut SmallStruct` is protected (`.unique`),
triggering `.protectedDisabled` UB when `raw` aliases `self`. -/
@[expose] def smallMutAliasReadBody (vts : List VTableDesc) : Body :=
  { argumentCount := 2
    isUnsafe := false
    identity := "d3join::small_mut_alias_read"
    locals := [u32Ty, .ref .mut smallStruct, .rawPtr .shared u32Ty]
    basicBlocks := [{
      statements := [
        .assign ⟨0, []⟩ (.use (.copy ⟨2, [.deref]⟩))
      ]
      terminator := .return_
    }]
    vtables := vts }

/-- Concrete `<LargeStruct as Trait>::get(&self) -> u32`. -/
@[expose] def largeGetBody (vts : List VTableDesc) : Body :=
  { argumentCount := 1
    isUnsafe := false
    identity := "d3join::large_get"
    locals := [u32Ty, .ref .shared largeStruct]
    basicBlocks := [{
      statements := [
        .assign ⟨0, []⟩ (.use (.copy ⟨1, [.deref, .field 0 u32Ty]⟩))
      ]
      terminator := .return_
    }]
    vtables := vts }

@[expose] def vtSmall : VTableDesc :=
  { traitId := 0
    concreteTy := smallStruct
    size := 4
    alignLog2 := 2
    methods := [
      { slotIdx := 0, callee := 0, requiresMut := false },
      { slotIdx := 1, callee := 1, requiresMut := true },
      { slotIdx := 2, callee := 2, requiresMut := false },
      { slotIdx := 3, callee := 3, requiresMut := true }
    ] }

@[expose] def vtLarge : VTableDesc :=
  { traitId := 0
    concreteTy := largeStruct
    size := 8
    alignLog2 := 2
    methods := [
      { slotIdx := 0, callee := 4, requiresMut := false }
    ] }

@[expose] def joinVTables : List VTableDesc := [vtSmall, vtLarge]

@[expose] def smallAlloc42 : Allocation :=
  { allocId := 1
    alignLog2 := 2
    mutability := .mut
    bytes := u32LeBytes 42
    live := true }

@[expose] def smallAlloc123 : Allocation :=
  { smallAlloc42 with bytes := u32LeBytes 123 }

@[expose] def smallAlloc99 : Allocation :=
  { smallAlloc42 with bytes := u32LeBytes 99 }

@[expose] def twoU32Alloc : Allocation :=
  { allocId := 1
    alignLog2 := 2
    mutability := .mut
    bytes := u32LeBytes 10 ++ u32LeBytes 20
    live := true }

@[expose] def twoU32Alloc77 : Allocation :=
  { twoU32Alloc with bytes := u32LeBytes 10 ++ u32LeBytes 77 }

-- ============================================================================
-- 1. Static Admission, Gap Disclosure & Entry Validation
-- ============================================================================

/-- Entry body taking `&dyn Trait`, deriving `*mut u32` via `&raw const (*d)`
and `PtrToPtr`, writing `123`, and dispatching `vtableCall` slot 0 (`get`). -/
@[expose] def srwInteriorWriteEntryBody : Body :=
  { argumentCount := 1
    isUnsafe := true
    identity := "d3join::srw_interior_write"
    locals := [u32Ty, .ref .shared (.dynTrait 0), .rawPtr .shared (.dynTrait 0), .rawPtr .mut u32Ty]
    basicBlocks := [
      { statements := [
          .assign ⟨2, []⟩ (.addressOf .shared ⟨1, [.deref]⟩),
          .assign ⟨3, []⟩ (.cast .ptrToPtr (.copy ⟨2, []⟩) (.rawPtr .mut u32Ty)),
          .assign ⟨3, [.deref]⟩ (.use (.constant ⟨u32Ty, .scalar 123⟩))
        ]
        terminator := .vtableCall 0 0 [.copy ⟨1, []⟩] ⟨0, []⟩ (some 1) .continue_ },
      { statements := []
        terminator := .return_ }
    ]
    vtables := joinVTables }

@[expose] def mkJoinProg (entryBody : Body) : Program :=
  { scope := .unit
    pointerWidthBits := 64
    mirProfileVersion := 3
    entryDefId := 5
    bodies := [
      smallGetBody joinVTables,
      smallSetBody joinVTables,
      smallSharedAliasWriteBody joinVTables,
      smallMutAliasReadBody joinVTables,
      largeGetBody joinVTables,
      entryBody
    ]
    vtables := joinVTables }

@[expose] def srwInteriorWriteProg : Program := mkJoinProg srwInteriorWriteEntryBody

theorem canary_d3join_admission_and_gaps :
    MirProfileV3Tb.programAdmitted srwInteriorWriteProg = true ∧
    MirProfileV3Tb.bodyAdmitted srwInteriorWriteProg srwInteriorWriteEntryBody = true ∧
    MirProfileV3Tb.requiredGaps srwInteriorWriteEntryBody =
      [.unverifiedDownstream "closed_world_dyn_vtables",
       .callerMemoryThreadIsolation "mir_profile_v3_tb",
       .callerRawPtrAliasing "mir_profile_v3_tb"] ∧
    MirProfileV3Tb.bodyAdmitted srwInteriorWriteProg
      { srwInteriorWriteEntryBody with vtables := [] } = false ∧
    MirProfileV3Tb.bodyAdmitted
      { srwInteriorWriteProg with
        vtables := [{ traitId := 0, concreteTy := .box u32Ty, size := 8, alignLog2 := 3, methods := [] }] }
      { srwInteriorWriteEntryBody with
        vtables := [{ traitId := 0, concreteTy := .box u32Ty, size := 8, alignLog2 := 3, methods := [] }] } = false :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩

-- ============================================================================
-- 2. RetagPermV2.sharedReadWrite -> Tree Borrows .cell on &dyn Trait
-- ============================================================================

private theorem runProgramTbWith_fault_reaches (p : Program)
    (progMeta : TbProgramMeta) (q : Query) (fuel : Nat) (kf : FaultKind)
    (hNotUnsupported : kf ≠ .unsupported)
    (hRun : runProgramTbWith p progMeta q fuel = .fault kf) :
    ReachesResultTbWith p progMeta q (.fault kf) := by
  unfold runProgramTbWith at hRun
  unfold ReachesResultTbWith
  cases hInit : initStateTbWith p progMeta q with
  | error e =>
    rw [hInit] at hRun
    cases hRun
    rfl
  | ok s0 =>
    rw [hInit] at hRun
    exact runStepsLoopTb_fault_reaches p progMeta fuel s0 kf hNotUnsupported hRun

@[expose] def srwQuery : Query :=
  { args := [.dynPtr ⟨some 1, 0, .isize⟩ 0]
    callerMem := ⟨[smallAlloc42]⟩ }

private def srwS0 : StateTb :=
  { frames := [{
      frameId := 1
      frame := {
        defId := 5, blockIdx := 0, stmtIdx := 0
        locals := [
          .immediate none,
          .immediate (some (.dynPtr ⟨some 1, 0, .isize⟩ 0)),
          .immediate none,
          .immediate none
        ]
      }
      localTags := [.none, .ptrTag (some 2), .none, .none]
    }]
    nextFrameId := 2
    nextTag := 3
    tbState := {
      frames := [{ frameId := 1, protectedTags := [(1, 2)] }]
      allocTrees := [{
        allocId := 1
        tree := [
          { tag := 1, parent := none, children := [2] },
          { tag := 2, parent := some 1, children := [] }
        ]
        segments := [{
          offset := 0, size := 4
          entries := [
            { tag := 1, loc := { perm := .unique, accessed := true, sifa := .none } },
            { tag := 2, loc := { perm := .cell, accessed := false, sifa := .write } }
          ]
        }]
      }]
    }
    memTags := []
    allocRootTags := [(1, 1)]
    callerMem := ⟨[smallAlloc42]⟩
    mem := { nextAllocId := 2, allocations := [smallAlloc42] } }

private def srwS3 : StateTb :=
  { srwS0 with
    frames := [{
      frameId := 1
      frame := {
        defId := 5, blockIdx := 0, stmtIdx := 3
        locals := [
          .immediate none,
          .immediate (some (.dynPtr ⟨some 1, 0, .isize⟩ 0)),
          .immediate (some (.dynPtr ⟨some 1, 0, .isize⟩ 0)),
          .immediate (some (.ptr ⟨some 1, 0, .isize⟩))
        ]
      }
      localTags := [.none, .ptrTag (some 2), .ptrTag (some 2), .ptrTag (some 2)]
    }]
    tbState := {
      frames := [{ frameId := 1, protectedTags := [(1, 2)] }]
      allocTrees := [{
        allocId := 1
        tree := [
          { tag := 1, parent := none, children := [2] },
          { tag := 2, parent := some 1, children := [] }
        ]
        segments := [{
          offset := 0, size := 4
          entries := [
            { tag := 1, loc := { perm := .unique, accessed := true, sifa := .none } },
            { tag := 2, loc := { perm := .cell, accessed := true, sifa := .none } }
          ]
        }]
      }]
    }
    mem := { nextAllocId := 2, allocations := [smallAlloc123] } }

private theorem srw_init :
    initStateTbWith srwInteriorWriteProg { bodyMeta := [] } srwQuery = .ok srwS0 := rfl

private theorem srw_step03 :
    runNStepsTb srwInteriorWriteProg { bodyMeta := [] } 3 srwS0 = some srwS3 := rfl

private theorem srw_step3_done :
    runStepsLoopTb srwInteriorWriteProg { bodyMeta := [] } 10 srwS3 =
      .done (.returned ⟨u32Val 123, ⟨[smallAlloc123]⟩⟩) := rfl

/-- Negative control: overriding `&dyn Trait` with
`isFreeze := true, isDynTrait := true` freezes the tag and traps
`.fault .undefined` on the exact same interior write (before `vtableCall`). -/
private theorem srw_dyn_frozen_override_ub :
    runProgramTbWith srwInteriorWriteProg
      { bodyMeta := [(5, { localFacts := [(1, { isFreeze := true, isDynTrait := true })] })] }
      srwQuery 10 = .fault .undefined := rfl

theorem canary_d3join_srw_behavior :
    BehaviorTbWith srwInteriorWriteProg { bodyMeta := [] } srwQuery
      (.returned ⟨u32Val 123, ⟨[smallAlloc123]⟩⟩) ∧
    ReachesResultTbWith srwInteriorWriteProg
      { bodyMeta := [(5, { localFacts := [(1, { isFreeze := true, isDynTrait := true })] })] }
      srwQuery (.fault .undefined) := by
  refine ⟨?_, runProgramTbWith_fault_reaches srwInteriorWriteProg
      { bodyMeta := [(5, { localFacts := [(1, { isFreeze := true, isDynTrait := true })] })] }
      srwQuery 10 .undefined (by intro h; cases h) srw_dyn_frozen_override_ub⟩
  unfold BehaviorTbWith ReachesResultTbWith
  rw [srw_init]
  cases runStepsLoopTb_done_reaches srwInteriorWriteProg { bodyMeta := [] } 10 srwS3 _ srw_step3_done with
  | intro sEnd hPair =>
    cases hPair with
    | intro hReachEnd hLast =>
      have h03 := runNStepsTb_reaches srwInteriorWriteProg { bodyMeta := [] } 3 srwS0 srwS3 srw_step03
      exact ⟨sEnd, reachesTbWith_trans h03 hReachEnd, hLast⟩

-- ============================================================================
-- 3. VTableDesc.size Precision: Disjoint [4, 8) Succeeds on vtSmall (size=4),
--    Overlapping [4, 8) Traps UB on vtLarge (size=8)
-- ============================================================================

/-- Entry body `(d: &mut dyn Trait, adj: *mut u32) -> u32`: writes `*adj = 77`,
then dispatches `d.get()` (`vtableCall` slot 0). -/
@[expose] def vtSizePrecisionEntryBody : Body :=
  { argumentCount := 2
    isUnsafe := true
    identity := "d3join::vtable_size_precision"
    locals := [u32Ty, .ref .mut (.dynTrait 0), .rawPtr .mut u32Ty]
    basicBlocks := [
      { statements := [
          .assign ⟨2, [.deref]⟩ (.use (.constant ⟨u32Ty, .scalar 77⟩))
        ]
        terminator := .vtableCall 0 0 [.copy ⟨1, []⟩] ⟨0, []⟩ (some 1) .continue_ },
      { statements := []
        terminator := .return_ }
    ]
    vtables := joinVTables }

@[expose] def vtSizePrecisionProg : Program := mkJoinProg vtSizePrecisionEntryBody

@[expose] def vtSizeQuery (vtId : Nat) : Query :=
  { args := [.dynPtr ⟨some 1, 0, .isize⟩ vtId, .ptr ⟨some 1, 4, .isize⟩]
    callerMem := ⟨[twoU32Alloc]⟩ }

private def vtSizeSmallS0 : StateTb :=
  { frames := [{
      frameId := 1
      frame := {
        defId := 5, blockIdx := 0, stmtIdx := 0
        locals := [
          .immediate none,
          .immediate (some (.dynPtr ⟨some 1, 0, .isize⟩ 0)),
          .immediate (some (.ptr ⟨some 1, 4, .isize⟩))
        ]
      }
      localTags := [.none, .ptrTag (some 2), .ptrTag (some 1)]
    }]
    nextFrameId := 2
    nextTag := 3
    tbState := {
      frames := [{ frameId := 1, protectedTags := [(1, 2)] }]
      allocTrees := [{
        allocId := 1
        tree := [
          { tag := 1, parent := none, children := [2] },
          { tag := 2, parent := some 1, children := [] }
        ]
        segments := [
          { offset := 0, size := 4
            entries := [
              { tag := 1, loc := { perm := .unique, accessed := true, sifa := .none } },
              { tag := 2, loc := { perm := .unique, accessed := true, sifa := .none } }
            ] },
          { offset := 4, size := 4
            entries := [
              { tag := 1, loc := { perm := .unique, accessed := true, sifa := .none } },
              { tag := 2, loc := { perm := .reservedFrz false, accessed := false, sifa := .none } }
            ] }
        ]
      }]
    }
    memTags := []
    allocRootTags := [(1, 1)]
    callerMem := ⟨[twoU32Alloc]⟩
    mem := { nextAllocId := 2, allocations := [twoU32Alloc] } }

private def vtSizeSmallS1 : StateTb :=
  { vtSizeSmallS0 with
    frames := [{
      frameId := 1
      frame := {
        defId := 5, blockIdx := 0, stmtIdx := 1
        locals := [
          .immediate none,
          .immediate (some (.dynPtr ⟨some 1, 0, .isize⟩ 0)),
          .immediate (some (.ptr ⟨some 1, 4, .isize⟩))
        ]
      }
      localTags := [.none, .ptrTag (some 2), .ptrTag (some 1)]
    }]
    tbState := {
      frames := [{ frameId := 1, protectedTags := [(1, 2)] }]
      allocTrees := [{
        allocId := 1
        tree := [
          { tag := 1, parent := none, children := [2] },
          { tag := 2, parent := some 1, children := [] }
        ]
        segments := [
          { offset := 0, size := 4
            entries := [
              { tag := 1, loc := { perm := .unique, accessed := true, sifa := .none } },
              { tag := 2, loc := { perm := .unique, accessed := true, sifa := .none } }
            ] },
          { offset := 4, size := 4
            entries := [
              { tag := 1, loc := { perm := .unique, accessed := true, sifa := .none } },
              { tag := 2, loc := { perm := .disabled, accessed := false, sifa := .write } }
            ] }
        ]
      }]
    }
    mem := { nextAllocId := 2, allocations := [twoU32Alloc77] } }

private theorem vtSize_small_init :
    initStateTbWith vtSizePrecisionProg { bodyMeta := [] } (vtSizeQuery 0) =
      .ok vtSizeSmallS0 := rfl

private theorem vtSize_small_step01 :
    runNStepsTb vtSizePrecisionProg { bodyMeta := [] } 1 vtSizeSmallS0 =
      some vtSizeSmallS1 := rfl

private theorem vtSize_small_step1_done :
    runStepsLoopTb vtSizePrecisionProg { bodyMeta := [] } 10 vtSizeSmallS1 =
      .done (.returned ⟨u32Val 10, ⟨[twoU32Alloc77]⟩⟩) := rfl

/-- `vtLarge` (`size = 8`): offset 4 lies inside `[0, 8)`, so writing `*adj`
disables `d`'s protected `.unique` tag and traps `.fault .undefined` at step 1.
-/
private theorem vtSize_large_overlap_ub :
    runProgramTbWith vtSizePrecisionProg { bodyMeta := [] } (vtSizeQuery 1) 5 =
      .fault .undefined := rfl

theorem canary_d3join_vtable_size_precision :
    BehaviorTbWith vtSizePrecisionProg { bodyMeta := [] } (vtSizeQuery 0)
      (.returned ⟨u32Val 10, ⟨[twoU32Alloc77]⟩⟩) ∧
    ReachesResultTbWith vtSizePrecisionProg { bodyMeta := [] } (vtSizeQuery 1)
      (.fault .undefined) := by
  refine ⟨?_, runProgramTbWith_fault_reaches vtSizePrecisionProg { bodyMeta := [] }
      (vtSizeQuery 1) 5 .undefined (by intro h; cases h) vtSize_large_overlap_ub⟩
  unfold BehaviorTbWith ReachesResultTbWith
  rw [vtSize_small_init]
  cases runStepsLoopTb_done_reaches vtSizePrecisionProg { bodyMeta := [] } 10 vtSizeSmallS1 _ vtSize_small_step1_done with
  | intro sEnd hPair =>
    cases hPair with
    | intro hReachEnd hLast =>
      have h01 := runNStepsTb_reaches vtSizePrecisionProg { bodyMeta := [] } 1 vtSizeSmallS0 vtSizeSmallS1 vtSize_small_step01
      exact ⟨sEnd, reachesTbWith_trans h01 hReachEnd, hLast⟩

-- ============================================================================
-- 4. vtableCall FnEntry Protectors & Release
-- ============================================================================

/-- Calls slot 2 (`shared_alias_write(&self, raw)`) on `d: &dyn Trait` with
aliased `raw: *mut u32`: writing `*raw` while concrete `self: &SmallStruct` is
protected by `calleeFid` traps `.fault .undefined`. -/
@[expose] def vtableSharedProtectorUbProg : Program :=
  mkJoinProg {
    argumentCount := 2
    isUnsafe := true
    identity := "d3join::vtable_shared_protector_ub"
    locals := [u32Ty, .ref .shared (.dynTrait 0), .rawPtr .mut u32Ty]
    basicBlocks := [
      { statements := []
        terminator := .vtableCall 0 2 [.copy ⟨1, []⟩, .copy ⟨2, []⟩] ⟨0, []⟩ (some 1) .continue_ },
      { statements := []
        terminator := .return_ }
    ]
    vtables := joinVTables
  }

/-- Calls slot 0 (`get(&self)`) on `d: &dyn Trait`, returns (releasing
`calleeFid`'s `.frozen` protector on concrete `self`), then writes `*raw = 99`
while caller's `d` remains `.cell` (`SharedReadWrite`): succeeds! -/
@[expose] def vtableProtectorReleaseOkProg : Program :=
  mkJoinProg {
    argumentCount := 2
    isUnsafe := true
    identity := "d3join::vtable_protector_release_ok"
    locals := [u32Ty, .ref .shared (.dynTrait 0), .rawPtr .mut u32Ty]
    basicBlocks := [
      { statements := []
        terminator := .vtableCall 0 0 [.copy ⟨1, []⟩] ⟨0, []⟩ (some 1) .continue_ },
      { statements := [
          .assign ⟨2, [.deref]⟩ (.use (.constant ⟨u32Ty, .scalar 99⟩))
        ]
        terminator := .return_ }
    ]
    vtables := joinVTables
  }

/-- Calls slot 3 (`mut_alias_read(&mut self, raw)`) on `d: &mut dyn Trait`
with aliased `raw: *const u32`: reading `*raw` while concrete
`self: &mut SmallStruct` is protected (`.unique`) traps `.fault .undefined`. -/
@[expose] def vtableMutProtectorUbProg : Program :=
  mkJoinProg {
    argumentCount := 2
    isUnsafe := true
    identity := "d3join::vtable_mut_protector_ub"
    locals := [u32Ty, .ref .mut (.dynTrait 0), .rawPtr .shared u32Ty]
    basicBlocks := [
      { statements := []
        terminator := .vtableCall 0 3 [.copy ⟨1, []⟩, .copy ⟨2, []⟩] ⟨0, []⟩ (some 1) .continue_ },
      { statements := []
        terminator := .return_ }
    ]
    vtables := joinVTables
  }

/-- Negative control: calling `&mut self` slot 1 (`set`) through shared
`&dyn Trait` traps `.fault .undefined`. -/
@[expose] def vtableSharedCallsMutSlotUbProg : Program :=
  mkJoinProg {
    argumentCount := 1
    isUnsafe := false
    identity := "d3join::vtable_shared_calls_mut_slot_ub"
    locals := [u32Ty, .ref .shared (.dynTrait 0)]
    basicBlocks := [
      { statements := []
        terminator := .vtableCall 0 1
          [.copy ⟨1, []⟩, .constant ⟨u32Ty, .scalar 5⟩] ⟨0, []⟩ (some 1) .continue_ },
      { statements := []
        terminator := .return_ }
    ]
    vtables := joinVTables
  }

@[expose] def aliasSmallQuery : Query :=
  { args := [.dynPtr ⟨some 1, 0, .isize⟩ 0, .ptr ⟨some 1, 0, .isize⟩]
    callerMem := ⟨[smallAlloc42]⟩ }

private def aliasSharedS0 : StateTb :=
  { frames := [{
      frameId := 1
      frame := {
        defId := 5, blockIdx := 0, stmtIdx := 0
        locals := [
          .immediate none,
          .immediate (some (.dynPtr ⟨some 1, 0, .isize⟩ 0)),
          .immediate (some (.ptr ⟨some 1, 0, .isize⟩))
        ]
      }
      localTags := [.none, .ptrTag (some 2), .ptrTag (some 1)]
    }]
    nextFrameId := 2
    nextTag := 3
    tbState := {
      frames := [{ frameId := 1, protectedTags := [(1, 2)] }]
      allocTrees := [{
        allocId := 1
        tree := [
          { tag := 1, parent := none, children := [2] },
          { tag := 2, parent := some 1, children := [] }
        ]
        segments := [{
          offset := 0, size := 4
          entries := [
            { tag := 1, loc := { perm := .unique, accessed := true, sifa := .none } },
            { tag := 2, loc := { perm := .cell, accessed := false, sifa := .write } }
          ]
        }]
      }]
    }
    memTags := []
    allocRootTags := [(1, 1)]
    callerMem := ⟨[smallAlloc42]⟩
    mem := { nextAllocId := 2, allocations := [smallAlloc42] } }

private def aliasMutS0 : StateTb :=
  { aliasSharedS0 with
    tbState := {
      frames := [{ frameId := 1, protectedTags := [(1, 2)] }]
      allocTrees := [{
        allocId := 1
        tree := [
          { tag := 1, parent := none, children := [2] },
          { tag := 2, parent := some 1, children := [] }
        ]
        segments := [{
          offset := 0, size := 4
          entries := [
            { tag := 1, loc := { perm := .unique, accessed := true, sifa := .none } },
            { tag := 2, loc := { perm := .unique, accessed := true, sifa := .none } }
          ]
        }]
      }]
    } }

private theorem vtable_shared_prot_init :
    initStateTbWith vtableSharedProtectorUbProg { bodyMeta := [] } aliasSmallQuery =
      .ok aliasSharedS0 := rfl

private theorem vtable_shared_prot_ub :
    runStepsLoopTb vtableSharedProtectorUbProg { bodyMeta := [] } 5 aliasSharedS0 =
      .fault .undefined := rfl

private theorem vtable_release_init :
    initStateTbWith vtableProtectorReleaseOkProg { bodyMeta := [] } aliasSmallQuery =
      .ok aliasSharedS0 := rfl

private theorem vtable_release_done :
    runStepsLoopTb vtableProtectorReleaseOkProg { bodyMeta := [] } 10 aliasSharedS0 =
      .done (.returned ⟨u32Val 42, ⟨[smallAlloc99]⟩⟩) := rfl

private theorem vtable_mut_prot_init :
    initStateTbWith vtableMutProtectorUbProg { bodyMeta := [] } aliasSmallQuery =
      .ok aliasMutS0 := rfl

private theorem vtable_mut_prot_ub :
    runStepsLoopTb vtableMutProtectorUbProg { bodyMeta := [] } 5 aliasMutS0 =
      .fault .undefined := rfl

private theorem vtable_shared_calls_mut_slot_ub :
    runProgramTbWith vtableSharedCallsMutSlotUbProg { bodyMeta := [] } srwQuery 5 =
      .fault .undefined := rfl

theorem canary_d3join_vtable_call_protectors :
    ReachesResultTbWith vtableSharedProtectorUbProg { bodyMeta := [] } aliasSmallQuery
      (.fault .undefined) ∧
    BehaviorTbWith vtableProtectorReleaseOkProg { bodyMeta := [] } aliasSmallQuery
      (.returned ⟨u32Val 42, ⟨[smallAlloc99]⟩⟩) ∧
    ReachesResultTbWith vtableMutProtectorUbProg { bodyMeta := [] } aliasSmallQuery
      (.fault .undefined) ∧
    ReachesResultTbWith vtableSharedCallsMutSlotUbProg { bodyMeta := [] } srwQuery
      (.fault .undefined) := by
  refine ⟨?_, ?_, ?_, runProgramTbWith_fault_reaches vtableSharedCallsMutSlotUbProg { bodyMeta := [] }
      srwQuery 5 .undefined (by intro h; cases h) vtable_shared_calls_mut_slot_ub⟩
  · unfold ReachesResultTbWith
    rw [vtable_shared_prot_init]
    exact runStepsLoopTb_fault_reaches vtableSharedProtectorUbProg { bodyMeta := [] } 5
      aliasSharedS0 .undefined (by intro h; cases h) vtable_shared_prot_ub
  · unfold BehaviorTbWith ReachesResultTbWith
    rw [vtable_release_init]
    exact runStepsLoopTb_done_reaches vtableProtectorReleaseOkProg { bodyMeta := [] } 10
      aliasSharedS0 _ vtable_release_done
  · unfold ReachesResultTbWith
    rw [vtable_mut_prot_init]
    exact runStepsLoopTb_fault_reaches vtableMutProtectorUbProg { bodyMeta := [] } 5
      aliasMutS0 .undefined (by intro h; cases h) vtable_mut_prot_ub

-- ============================================================================
-- 5. Unsize, vtableCall Mutation, PtrMetadata, size_of_val, align_of_val,
--    and Indirect Stack Round-Trip
-- ============================================================================

/-- Unsize `&mut SmallStruct -> &mut dyn Trait` + virtual mutation `set(55)`
via `vtableCall` slot 1. -/
@[expose] def unsizeVtableMutProg : Program :=
  mkJoinProg {
    argumentCount := 0
    isUnsafe := false
    identity := "d3join::unsize_vtable_mut"
    locals := [u32Ty, smallStruct, .ref .mut smallStruct, .ref .mut (.dynTrait 0)]
    basicBlocks := [
      { statements := [
          .assign ⟨1, []⟩ (.aggregateStruct smallStruct [.constant ⟨u32Ty, .scalar 7⟩]),
          .assign ⟨2, []⟩ (.ref .mut ⟨1, []⟩),
          .assign ⟨3, []⟩ (.cast .unsize (.copy ⟨2, []⟩) (.ref .mut (.dynTrait 0)))
        ]
        terminator := .vtableCall 0 1
          [.copy ⟨3, []⟩, .constant ⟨u32Ty, .scalar 55⟩] ⟨0, []⟩ (some 1) .continue_ },
      { statements := []
        terminator := .return_ }
    ]
    vtables := joinVTables
  }

/-- Dynamic `size_of_val` (`4`) + `align_of_val` (`4`) + `PtrMetadata` on
`&dyn Trait` under Tree Borrows (exercising transient `FnEntry` retags and
metadata extraction). -/
@[expose] def metaAndSizeOfValProg : Program :=
  mkJoinProg {
    argumentCount := 1
    isUnsafe := false
    identity := "d3join::meta_and_size_of_val"
    locals := [
      .tuple [usizeTy, .dynMetadata 0], -- _0
      .ref .shared (.dynTrait 0),       -- _1
      usizeTy,                          -- _2 (size_of_val)
      usizeTy,                          -- _3 (align_of_val)
      .dynMetadata 0,                   -- _4 (PtrMetadata)
      usizeTy                           -- _5 (size + align)
    ]
    basicBlocks := [
      { statements := [
          .assign ⟨4, []⟩ (.unaryOp .ptrMetadata (.copy ⟨1, []⟩))
        ]
        terminator := .coreCall (.memSizeOfVal (.dynTrait 0))
          [.copy ⟨1, []⟩] ⟨2, []⟩ (some 1) .continue_ },
      { statements := []
        terminator := .coreCall (.memAlignOfVal (.dynTrait 0))
          [.copy ⟨1, []⟩] ⟨3, []⟩ (some 2) .continue_ },
      { statements := [
          .assign ⟨5, []⟩ (.binaryOp .add (.copy ⟨2, []⟩) (.copy ⟨3, []⟩)),
          .assign ⟨0, []⟩ (.aggregateTuple [.copy ⟨5, []⟩, .copy ⟨4, []⟩])
        ]
        terminator := .return_ }
    ]
    vtables := joinVTables
  }

private def unsizeS0 : StateTb :=
  { frames := [{
      frameId := 1
      frame := {
        defId := 5, blockIdx := 0, stmtIdx := 0
        locals := [.immediate none, .immediate none, .immediate none, .immediate none]
      }
      localTags := [.none, .none, .none, .none]
    }]
    nextFrameId := 2
    nextTag := 1
    tbState := { frames := [{ frameId := 1, protectedTags := [] }], allocTrees := [] }
    memTags := []
    allocRootTags := []
    callerMem := ⟨[]⟩
    mem := { nextAllocId := 2, allocations := [] } }

private def unsizeS1 : StateTb :=
  { unsizeS0 with
    frames := [{
      frameId := 1
      frame := {
        defId := 5, blockIdx := 0, stmtIdx := 1
        locals := [.immediate none, .immediate (some (.tuple [u32Val 7])), .immediate none, .immediate none]
      }
      localTags := [.none, .seq [.none], .none, .none]
    }] }

private def unsizeS2 : StateTb :=
  { frames := [{
      frameId := 1
      frame := {
        defId := 5, blockIdx := 0, stmtIdx := 2
        locals := [
          .immediate none,
          .indirect ⟨2, 0⟩,
          .immediate (some (.ptr ⟨some 2, 0, .isize⟩)),
          .immediate none
        ]
      }
      localTags := [.none, .none, .ptrTag (some 2), .none]
    }]
    nextFrameId := 2
    nextTag := 3
    tbState := {
      frames := [{ frameId := 1, protectedTags := [] }]
      allocTrees := [{
        allocId := 2
        tree := [
          { tag := 1, parent := none, children := [2] },
          { tag := 2, parent := some 1, children := [] }
        ]
        segments := [{
          offset := 0, size := 4
          entries := [
            { tag := 1, loc := { perm := .unique, accessed := true, sifa := .none } },
            { tag := 2, loc := { perm := .reservedFrz false, accessed := true, sifa := .read } }
          ]
        }]
      }]
    }
    memTags := []
    allocRootTags := [(2, 1)]
    callerMem := ⟨[]⟩
    mem := {
      nextAllocId := 3
      allocations := [{
        allocId := 2, alignLog2 := 2, mutability := .mut,
        bytes := u32LeBytes 7, live := true
      }]
    } }

private def unsizeS3 : StateTb :=
  { frames := [{
      frameId := 1
      frame := {
        defId := 5, blockIdx := 0, stmtIdx := 3
        locals := [
          .immediate none,
          .indirect ⟨2, 0⟩,
          .immediate (some (.ptr ⟨some 2, 0, .isize⟩)),
          .immediate (some (.dynPtr ⟨some 2, 0, .isize⟩ 0))
        ]
      }
      localTags := [.none, .none, .ptrTag (some 2), .ptrTag (some 3)]
    }]
    nextFrameId := 2
    nextTag := 4
    tbState := {
      frames := [{ frameId := 1, protectedTags := [] }]
      allocTrees := [{
        allocId := 2
        tree := [
          { tag := 1, parent := none, children := [2] },
          { tag := 2, parent := some 1, children := [3] },
          { tag := 3, parent := some 2, children := [] }
        ]
        segments := [{
          offset := 0, size := 4
          entries := [
            { tag := 1, loc := { perm := .unique, accessed := true, sifa := .none } },
            { tag := 2, loc := { perm := .reservedFrz false, accessed := true, sifa := .none } },
            { tag := 3, loc := { perm := .reservedFrz false, accessed := true, sifa := .read } }
          ]
        }]
      }]
    }
    memTags := []
    allocRootTags := [(2, 1)]
    callerMem := ⟨[]⟩
    mem := {
      nextAllocId := 3
      allocations := [{
        allocId := 2, alignLog2 := 2, mutability := .mut,
        bytes := u32LeBytes 7, live := true
      }]
    } }

private theorem unsize_init :
    initStateTbWith unsizeVtableMutProg { bodyMeta := [] } { args := [], callerMem := ⟨[]⟩ } =
      .ok unsizeS0 := rfl

private theorem unsize_step01 :
    runNStepsTb unsizeVtableMutProg { bodyMeta := [] } 1 unsizeS0 = some unsizeS1 := rfl

private theorem unsize_step12 :
    runNStepsTb unsizeVtableMutProg { bodyMeta := [] } 1 unsizeS1 = some unsizeS2 := rfl

private theorem unsize_step23 :
    runNStepsTb unsizeVtableMutProg { bodyMeta := [] } 1 unsizeS2 = some unsizeS3 := rfl

private theorem unsize_step3_done :
    runStepsLoopTb unsizeVtableMutProg { bodyMeta := [] } 10 unsizeS3 =
      .done (.returned ⟨u32Val 55, ⟨[]⟩⟩) := rfl

private def metaS0 : StateTb :=
  { srwS0 with
    frames := [{
      frameId := 1
      frame := {
        defId := 5, blockIdx := 0, stmtIdx := 0
        locals := [
          .immediate none,
          .immediate (some (.dynPtr ⟨some 1, 0, .isize⟩ 0)),
          .immediate none,
          .immediate none,
          .immediate none,
          .immediate none
        ]
      }
      localTags := [.none, .ptrTag (some 2), .none, .none, .none, .none]
    }] }

private def metaS2 : StateTb :=
  { srwS0 with
    frames := [{
      frameId := 1
      frame := {
        defId := 5, blockIdx := 1, stmtIdx := 0
        locals := [
          .immediate none,
          .immediate (some (.dynPtr ⟨some 1, 0, .isize⟩ 0)),
          .immediate (some (usizeVal 4)),
          .immediate none,
          .immediate (some (.dynMeta 0)),
          .immediate none
        ]
      }
      localTags := [.none, .ptrTag (some 2), .none, .none, .none, .none]
    }]
    nextFrameId := 3
    nextTag := 4
    tbState := {
      frames := [{ frameId := 1, protectedTags := [(1, 2)] }]
      allocTrees := [{
        allocId := 1
        tree := [
          { tag := 1, parent := none, children := [2] },
          { tag := 2, parent := some 1, children := [3] },
          { tag := 3, parent := some 2, children := [] }
        ]
        segments := [{
          offset := 0, size := 4
          entries := [
            { tag := 1, loc := { perm := .unique, accessed := true, sifa := .none } },
            { tag := 2, loc := { perm := .cell, accessed := false, sifa := .write } },
            { tag := 3, loc := { perm := .cell, accessed := false, sifa := .write } }
          ]
        }]
      }]
    } }

private theorem meta_init :
    initStateTbWith metaAndSizeOfValProg { bodyMeta := [] } srwQuery = .ok metaS0 := rfl

private theorem meta_step02 :
    runNStepsTb metaAndSizeOfValProg { bodyMeta := [] } 2 metaS0 = some metaS2 := rfl

private theorem meta_step2_done :
    runStepsLoopTb metaAndSizeOfValProg { bodyMeta := [] } 10 metaS2 =
      .done (.returned ⟨.tuple [usizeVal 8, .dynMeta 0], ⟨[smallAlloc42]⟩⟩) := rfl

theorem canary_d3join_unsize_meta_and_prov :
    BehaviorTbWith unsizeVtableMutProg { bodyMeta := [] } { args := [], callerMem := ⟨[]⟩ }
      (.returned ⟨u32Val 55, ⟨[]⟩⟩) ∧
    BehaviorTbWith metaAndSizeOfValProg { bodyMeta := [] } srwQuery
      (.returned ⟨.tuple [usizeVal 8, .dynMeta 0], ⟨[smallAlloc42]⟩⟩) ∧
    (match encodeValV2 .little (.dynMetadata 0) (.dynMeta 0) with
     | .ok bs => tbValBytesProvOk bs (.dynMeta 0) (.dynMetadata 0)
     | .error _ => false) = true ∧
    (match encodeValV2 .little (.ref .shared (.dynTrait 0)) (.dynPtr ⟨some 1, 0, .isize⟩ 0) with
     | .ok bs => tbValBytesProvOk bs (.dynPtr ⟨some 1, 0, .isize⟩ 0) (.ref .shared (.dynTrait 0))
     | .error _ => false) = true := by
  refine ⟨?_, ?_, rfl, rfl⟩
  · exact runProgramTbWith_chunked4_behavior unsizeVtableMutProg { bodyMeta := [] }
      { args := [], callerMem := ⟨[]⟩ } 1 1 1 10 _
      unsizeS0 unsizeS1 unsizeS2 unsizeS3
      unsize_init unsize_step01 unsize_step12 unsize_step23 unsize_step3_done
  · unfold BehaviorTbWith ReachesResultTbWith
    rw [meta_init]
    cases runStepsLoopTb_done_reaches metaAndSizeOfValProg { bodyMeta := [] } 10 metaS2 _ meta_step2_done with
    | intro sEnd hPair =>
      cases hPair with
      | intro hReachEnd hLast =>
        have h02 := runNStepsTb_reaches metaAndSizeOfValProg { bodyMeta := [] } 2 metaS0 metaS2 meta_step02
        exact ⟨sEnd, reachesTbWith_trans h02 hReachEnd, hLast⟩

end Anneal.MiriTreeBorrows.D3JoinCanaries

end
