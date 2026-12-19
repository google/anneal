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
public import Init.SimpLemmas
public import Init.Data.Nat.Basic
public import Init.Data.List.Basic
public import Init.Control.Except
public import Trusted.MirAst
public import Trusted.MirModel
public import Trusted.MirSemantics
public import Trusted.Concurrency

public section

namespace Anneal.WeakMem.ThreadSpawnScopeProof

open Trusted.MirAst Trusted.MirSemantics Trusted.Concurrency

/-!
# Thread Spawn, Join, and Scoped Threads Proof Suite (`T3b`)

Standalone `0-CO` kernel-checked proof and negative-mutant suite for
`Trusted.Concurrency`'s `std::thread::{spawn, scope}` and `JoinHandle::join`
lockstep `(MoView, sHb, HbClock)` transfer across both Profile v2
(`ConcurrentState`) and Profile v3 Tree Borrows (`ConcurrentStateTb`).

Zero `sorry`, zero banned tactics, zero `._unsafe_rec`, standard axioms only.
-/

/-! ## 1. Structural Lockstep Transfer Invariants -/

/-- Spawning transfers `(moCur, sHbCur, hbCur)` in exact lockstep into the
child thread's current, acquire, and release views and ticks the child's own
`hbCur` coordinate. -/
theorem threadSpawnChildThread_lockstep (parent : ConcThreadState)
    (childTid : ThreadId) (childFrames : List FrameState) :
    let ch := threadSpawnChildThread parent childTid childFrames
    ch.tid = childTid ∧
    ch.frames = childFrames ∧
    ch.moCur = parent.moCur ∧
    ch.moAcq = parent.moCur ∧
    ch.moRel = parent.moCur ∧
    ch.sHbCur = parent.sHbCur ∧
    ch.sHbAcq = parent.sHbCur ∧
    ch.sHbRel = parent.sHbCur ∧
    ch.hbClocks.hbCur = hbTick parent.hbClocks.hbCur childTid ∧
    ch.hbClocks.hbFenceAcq = parent.hbClocks.hbCur ∧
    ch.hbClocks.hbFenceRel = parent.hbClocks.hbCur ∧
    ch.status = .active :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Joining merges `(moCur, sHbCur, hbCur)` in exact lockstep into the
joiner's current and acquire views/clocks and ticks `joiner.tid`. -/
theorem threadJoinParentThread_lockstep (joiner child : ConcThreadState) :
    let j' := threadJoinParentThread joiner child
    j'.moCur = moViewJoin joiner.moCur child.moCur ∧
    j'.moAcq = moViewJoin joiner.moAcq child.moCur ∧
    j'.sHbCur = moViewJoin joiner.sHbCur child.sHbCur ∧
    j'.sHbAcq = moViewJoin joiner.sHbAcq child.sHbCur ∧
    j'.hbClocks.hbCur =
      hbTick (hbJoin joiner.hbClocks.hbCur child.hbClocks.hbCur) joiner.tid ∧
    j'.hbClocks.hbFenceAcq =
      hbJoin joiner.hbClocks.hbFenceAcq child.hbClocks.hbCur :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Tree Borrows spawn transfer commutes with `ConcThreadStateTb.toV2`. -/
theorem threadSpawnChildThreadTb_toV2 (parent : ConcThreadStateTb)
    (childTid : ThreadId) (childFrames : List FrameTb) :
    (threadSpawnChildThreadTb parent childTid childFrames).toV2 =
      threadSpawnChildThread parent.toV2 childTid
        (childFrames.map (fun f => f.frame)) :=
  rfl

/-- Tree Borrows join transfer commutes with `ConcThreadStateTb.toV2` while
preserving `joiner.frames` and `joiner.waitEpisodeDepth`. -/
theorem threadJoinParentThreadTb_toV2 (joiner child : ConcThreadStateTb) :
    (threadJoinParentThreadTb joiner child).toV2 =
      threadJoinParentThread joiner.toV2 child.toV2 ∧
    (threadJoinParentThreadTb joiner child).frames = joiner.frames ∧
    (threadJoinParentThreadTb joiner child).waitEpisodeDepth =
      joiner.waitEpisodeDepth :=
  ⟨rfl, rfl, rfl⟩

/-! ## 2. Shared Fixtures for V2 Spawn / Join / Scope Witnesses -/

@[expose] def u32Bytes (b0 : UInt8) : List AllocByte :=
  [.init b0 none, .init 0 none, .init 0 none, .init 0 none]

@[expose] def tView1 : DenseTime := .pos .mid
@[expose] def tView2 : DenseTime := .pos (.right .mid)

@[expose] def sharedAlloc8 : Allocation :=
  { allocId := 1
    alignLog2 := 2
    mutability := .mut
    bytes := u32Bytes 0 ++ u32Bytes 0
    live := true }

@[expose] def baseMemV2 : MemoryState :=
  { nextAllocId := 2, allocations := [sharedAlloc8] }

@[expose] noncomputable def baseExtraV2 : AllocConcExtra :=
  AllocConcExtra.emptyFor 1

@[expose] def normalOut : TerminalOut :=
  .returned { ret := .unit, callerMem := ⟨[]⟩ }

@[expose] noncomputable def parentThreadInitV2 : ConcThreadState :=
  { initConcThreadState 0 [] with
    moCur := [((1, 4), tView1)]
    sHbCur := [((1, 4), tView1)] }

@[expose] noncomputable def baseStateV2 : ConcurrentState :=
  { mem := baseMemV2
    callerMem := ⟨[]⟩
    concExtras := [baseExtraV2]
    threads := [parentThreadInitV2]
    sGlobalSc := []
    futexTable := [] }

/-! ## 3. Positive Lockstep Witnesses (V2) -/

@[expose] noncomputable def exAfterParentWrite7 : AllocConcExtra :=
  match applyNaWriteRange 0 parentThreadInitV2.hbClocks.hbCur 0 4
      baseExtraV2 with
  | .ok ex => ex
  | .error _ => baseExtraV2

@[expose] noncomputable def stateAfterParentWrite7 : ConcurrentState :=
  { baseStateV2 with
    mem := updateAllocBytes baseMemV2 1 0 (u32Bytes 7)
    concExtras := [exAfterParentWrite7] }

@[expose] noncomputable def spawnedAfterWrite7 :
    ConcurrentState × ThreadLifecycleMeta × ThreadId :=
  match evalThreadSpawnV2 stateAfterParentWrite7 emptyThreadLifecycleMeta
      0 [] with
  | some (.step r) => r
  | _ => (stateAfterParentWrite7, emptyThreadLifecycleMeta, 0)

@[expose] noncomputable def childAfterSpawn1 : ConcThreadState :=
  match listGet? spawnedAfterWrite7.1.threads 1 with
  | some ch => ch
  | none => initConcThreadState 1 []

@[expose] noncomputable def exAfterChildRead7 : AllocConcExtra :=
  match applyNaReadRange 1 childAfterSpawn1.hbClocks.hbCur 0 4
      (getExtra spawnedAfterWrite7.1.concExtras 1) with
  | .ok ex => ex
  | .error _ => baseExtraV2

/-- Parent writes non-atomic `x = 7`, spawns child via `evalThreadSpawnV2`,
and child performs a race-free non-atomic read of `x` (`Except.ok`) while
inheriting parent's `(MoView, sHb)` in lockstep. -/
theorem spawn_parent_write_visible_to_child :
    applyNaWriteRange 0 parentThreadInitV2.hbClocks.hbCur 0 4 baseExtraV2 =
      .ok exAfterParentWrite7 ∧
    evalThreadSpawnV2 stateAfterParentWrite7 emptyThreadLifecycleMeta 0 [] =
      some (.step spawnedAfterWrite7) ∧
    spawnedAfterWrite7.2.2 = 1 ∧
    listGet? spawnedAfterWrite7.1.threads 1 = some childAfterSpawn1 ∧
    childAfterSpawn1.moCur = parentThreadInitV2.moCur ∧
    childAfterSpawn1.sHbCur = parentThreadInitV2.sHbCur ∧
    applyNaReadRange 1 childAfterSpawn1.hbClocks.hbCur 0 4
      (getExtra spawnedAfterWrite7.1.concExtras 1) =
      .ok exAfterChildRead7 :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

@[expose] noncomputable def exAfterChildWrite42 : AllocConcExtra :=
  match applyNaWriteRange 1 childAfterSpawn1.hbClocks.hbCur 0 4
      (getExtra spawnedAfterWrite7.1.concExtras 1) with
  | .ok ex => ex
  | .error _ => baseExtraV2

@[expose] noncomputable def childDone42 : ConcThreadState :=
  tickThreadHb
    { childAfterSpawn1 with
      moCur := moViewSet childAfterSpawn1.moCur (1, 4) tView2
      sHbCur := moViewSet childAfterSpawn1.sHbCur (1, 4) tView2
      status := .finished normalOut }

@[expose] noncomputable def stateChildDone42 : ConcurrentState :=
  { spawnedAfterWrite7.1 with
    mem := updateAllocBytes spawnedAfterWrite7.1.mem 1 0 (u32Bytes 42)
    concExtras := [exAfterChildWrite42]
    threads := listSet spawnedAfterWrite7.1.threads 1 childDone42 }

@[expose] noncomputable def joinedAfterWrite42 :
    ConcurrentState × ThreadLifecycleMeta × TerminalOut :=
  match evalThreadJoinV2 stateChildDone42 spawnedAfterWrite7.2.1 0 1 with
  | some (.step r) => r
  | _ => (stateChildDone42, spawnedAfterWrite7.2.1, normalOut)

@[expose] noncomputable def parentAfterJoin42 : ConcThreadState :=
  match listGet? joinedAfterWrite42.1.threads 0 with
  | some p => p
  | none => parentThreadInitV2

@[expose] noncomputable def exAfterParentRead42 : AllocConcExtra :=
  match applyNaReadRange 0 parentAfterJoin42.hbClocks.hbCur 0 4
      (getExtra joinedAfterWrite42.1.concExtras 1) with
  | .ok ex => ex
  | .error _ => baseExtraV2

/-- Child writes non-atomic `x = 42` and finishes, parent joins via
`evalThreadJoinV2`, inherits child's `(MoView, sHb, HbClock)` in lockstep,
and reads `x` race-free (`Except.ok`). -/
theorem join_child_write_visible_to_parent :
    applyNaWriteRange 1 childAfterSpawn1.hbClocks.hbCur 0 4
      (getExtra spawnedAfterWrite7.1.concExtras 1) =
      .ok exAfterChildWrite42 ∧
    evalThreadJoinV2 stateChildDone42 spawnedAfterWrite7.2.1 0 1 =
      some (.step joinedAfterWrite42) ∧
    joinedAfterWrite42.2.2 = normalOut ∧
    listGet? joinedAfterWrite42.1.threads 0 = some parentAfterJoin42 ∧
    moViewGet parentAfterJoin42.moCur (1, 4) = tView2 ∧
    moViewGet parentAfterJoin42.sHbCur (1, 4) = tView2 ∧
    applyNaReadRange 0 parentAfterJoin42.hbClocks.hbCur 0 4
      (getExtra joinedAfterWrite42.1.concExtras 1) =
      .ok exAfterParentRead42 :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

@[expose] noncomputable def scopeEntered :
    ConcurrentState × ThreadLifecycleMeta × ScopeId :=
  match evalScopeEnterV2 baseStateV2 emptyThreadLifecycleMeta 0 with
  | some (.step r) => r
  | _ => (baseStateV2, emptyThreadLifecycleMeta, 0)

@[expose] noncomputable def scopeSpawned1 :
    ConcurrentState × ThreadLifecycleMeta × ThreadId :=
  match evalScopeSpawnV2 scopeEntered.1 scopeEntered.2.1 0
      scopeEntered.2.2 [] with
  | some (.step r) => r
  | _ => (scopeEntered.1, scopeEntered.2.1, 0)

@[expose] noncomputable def scopeSpawned2 :
    ConcurrentState × ThreadLifecycleMeta × ThreadId :=
  match evalScopeSpawnV2 scopeSpawned1.1 scopeSpawned1.2.1 0
      scopeEntered.2.2 [] with
  | some (.step r) => r
  | _ => (scopeSpawned1.1, scopeSpawned1.2.1, 0)

@[expose] noncomputable def scopeChild1 : ConcThreadState :=
  match listGet? scopeSpawned2.1.threads 1 with
  | some c => c
  | none => initConcThreadState 1 []

@[expose] noncomputable def scopeChild2 : ConcThreadState :=
  match listGet? scopeSpawned2.1.threads 2 with
  | some c => c
  | none => initConcThreadState 2 []

@[expose] noncomputable def exScopeChild1Write : AllocConcExtra :=
  match applyNaWriteRange 1 scopeChild1.hbClocks.hbCur 0 4
      (getExtra scopeSpawned2.1.concExtras 1) with
  | .ok ex => ex
  | .error _ => baseExtraV2

@[expose] noncomputable def exScopeChild2Write : AllocConcExtra :=
  match applyNaWriteRange 2 scopeChild2.hbClocks.hbCur 4 4
      exScopeChild1Write with
  | .ok ex => ex
  | .error _ => baseExtraV2

@[expose] noncomputable def scopeChild1Done : ConcThreadState :=
  tickThreadHb { scopeChild1 with status := .finished normalOut }

@[expose] noncomputable def scopeChild2Done : ConcThreadState :=
  tickThreadHb { scopeChild2 with status := .finished normalOut }

@[expose] noncomputable def stateScopeOneDone : ConcurrentState :=
  { scopeSpawned2.1 with
    mem := updateAllocBytes scopeSpawned2.1.mem 1 0 (u32Bytes 11)
    concExtras := [exScopeChild1Write]
    threads := listSet scopeSpawned2.1.threads 1 scopeChild1Done }

@[expose] noncomputable def stateScopeBothDone : ConcurrentState :=
  { stateScopeOneDone with
    mem := updateAllocBytes stateScopeOneDone.mem 1 4 (u32Bytes 22)
    concExtras := [exScopeChild2Write]
    threads := listSet stateScopeOneDone.threads 2 scopeChild2Done }

@[expose] noncomputable def scopeExited :
    ConcurrentState × ThreadLifecycleMeta :=
  match evalScopeExitV2 stateScopeBothDone scopeSpawned2.2.1 0
      scopeEntered.2.2 with
  | some (.step r) => r
  | _ => (stateScopeBothDone, scopeSpawned2.2.1)

@[expose] noncomputable def parentAfterScopeExit : ConcThreadState :=
  match listGet? scopeExited.1.threads 0 with
  | some p => p
  | none => parentThreadInitV2

@[expose] noncomputable def exAfterParentReadOff0 : AllocConcExtra :=
  match applyNaReadRange 0 parentAfterScopeExit.hbClocks.hbCur 0 4
      (getExtra scopeExited.1.concExtras 1) with
  | .ok ex => ex
  | .error _ => baseExtraV2

@[expose] noncomputable def exAfterParentReadOff4 : AllocConcExtra :=
  match applyNaReadRange 0 parentAfterScopeExit.hbClocks.hbCur 4 4
      exAfterParentReadOff0 with
  | .ok ex => ex
  | .error _ => baseExtraV2

/-- Parent enters scope, spawns two children writing disjoint cells at
`off 0` and `off 4`, waits for both to finish, exits scope via
`evalScopeExitV2` (auto-joining both in lockstep), and reads both cells
race-free (`Except.ok`). -/
theorem scope_auto_joins_two_children_before_exit :
    evalScopeEnterV2 baseStateV2 emptyThreadLifecycleMeta 0 =
      some (.step scopeEntered) ∧
    evalScopeSpawnV2 scopeEntered.1 scopeEntered.2.1 0 scopeEntered.2.2 [] =
      some (.step scopeSpawned1) ∧
    evalScopeSpawnV2 scopeSpawned1.1 scopeSpawned1.2.1 0 scopeEntered.2.2 [] =
      some (.step scopeSpawned2) ∧
    applyNaWriteRange 1 scopeChild1.hbClocks.hbCur 0 4
      (getExtra scopeSpawned2.1.concExtras 1) = .ok exScopeChild1Write ∧
    applyNaWriteRange 2 scopeChild2.hbClocks.hbCur 4 4 exScopeChild1Write =
      .ok exScopeChild2Write ∧
    evalScopeExitV2 stateScopeBothDone scopeSpawned2.2.1 0 scopeEntered.2.2 =
      some (.step scopeExited) ∧
    scopeExited.2.joinedTids = [1, 2] ∧
    listGet? scopeExited.1.threads 0 = some parentAfterScopeExit ∧
    applyNaReadRange 0 parentAfterScopeExit.hbClocks.hbCur 0 4
      (getExtra scopeExited.1.concExtras 1) = .ok exAfterParentReadOff0 ∧
    applyNaReadRange 0 parentAfterScopeExit.hbClocks.hbCur 4 4
      exAfterParentReadOff0 = .ok exAfterParentReadOff4 :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- `evalScopeExitV2` returns `none` (blocked) whenever any unjoined scoped
child is still `.active`. -/
theorem scope_exit_blocks_while_child_active :
    evalScopeExitV2 scopeSpawned1.1 scopeSpawned1.2.1 0 scopeEntered.2.2 =
      none ∧
    evalScopeExitV2 stateScopeOneDone scopeSpawned2.2.1 0 scopeEntered.2.2 =
      none :=
  ⟨rfl, rfl⟩

/-! ## 4. Tree Borrows Scoped-Thread `FnExit` Protector Witness (`V3Tb`) -/

@[expose] def tyU32 : MirTy := .int .i32 false
@[expose] def tyMutU32 : MirTy := .ref .mut tyU32

@[expose] def tbParentBody : Body :=
  { argumentCount := 1
    locals := [.unit, tyMutU32]
    basicBlocks := [{ statements := [], terminator := .return_ }]
    identity := "tb_scope_parent" }

@[expose] def tbChildBody : Body :=
  { argumentCount := 1
    locals := [.unit, tyMutU32]
    basicBlocks :=
      [{ statements :=
           [.assign { localId := 1, projection := [.deref] }
             (.use (.constant
               { ty := tyU32, lit := .scalar (BitVec.ofNat 128 42) }))]
         terminator := .return_ }]
    identity := "tb_scope_child" }

@[expose] def tbScopeProg : Program :=
  { bodies := [tbParentBody, tbChildBody]
    entryDefId := 0
    pointerWidthBits := 64
    mirProfileVersion := 3
    scope := .crate }

@[expose] def tbEmptyMeta : TbProgramMeta := { bodyMeta := [] }

@[expose] def tbCellAlloc : Allocation :=
  { allocId := 1
    alignLog2 := 2
    mutability := .mut
    bytes := u32Bytes 0
    live := true }

@[expose] def tbMem0 : MemoryState :=
  { nextAllocId := 2, allocations := [tbCellAlloc] }

@[expose] def tbPtrVal : Val :=
  .ptr { allocId := some 1, offsetBytes := 0 }

@[expose] def tbParentFrame : FrameTb :=
  { frameId := 1
    frame :=
      { defId := 0
        blockIdx := 0
        stmtIdx := 0
        locals := [.immediate (some .unit), .immediate (some tbPtrVal)] }
    localTags := [.none, .ptrTag (some 1)] }

@[expose] def tbChildFrame : FrameTb :=
  { frameId := 2
    frame :=
      { defId := 1
        blockIdx := 0
        stmtIdx := 0
        locals := [.immediate (some .unit), .immediate (some tbPtrVal)] }
    localTags := [.none, .ptrTag (some 1)] }

@[expose] def tbProtectedState0 : MiriTbState :=
  { frames := [{ frameId := 1, protectedTags := [(1, 1)] }]
    allocTrees :=
      [{ allocId := 1
         tree :=
           [{ tag := 0, parent := none, children := [1] },
            { tag := 1, parent := some 0, children := [] }]
         segments :=
           [{ offset := 0
              size := 4
              entries :=
                [{ tag := 0, loc := miriNewAccessed .unique .none },
                 { tag := 1, loc := miriNewAccessed .unique .none }] }] }] }

@[expose] noncomputable def tbConcState0 : ConcurrentStateTb :=
  { mem := tbMem0
    callerMem := ⟨[tbCellAlloc]⟩
    tbState := tbProtectedState0
    nextFrameId := 2
    nextTag := 2
    memTags := []
    allocRootTags := [(1, 0)]
    exposedTags := []
    concExtras := [baseExtraV2]
    threads := [initConcThreadStateTb 0 [tbParentFrame]]
    sGlobalSc := []
    futexTable := [] }

@[expose] noncomputable def tbScopeEntered :
    ConcurrentStateTb × ThreadLifecycleMeta × ScopeId :=
  match evalScopeEnterV3Tb tbConcState0 emptyThreadLifecycleMeta 0 with
  | some (.step r) => r
  | _ => (tbConcState0, emptyThreadLifecycleMeta, 0)

@[expose] noncomputable def tbScopeSpawned :
    ConcurrentStateTb × ThreadLifecycleMeta × ThreadId :=
  match evalScopeSpawnV3Tb tbScopeEntered.1 tbScopeEntered.2.1 0
      tbScopeEntered.2.2 [tbChildFrame] with
  | some (.step r) => r
  | _ => (tbScopeEntered.1, tbScopeEntered.2.1, 0)

@[expose] noncomputable def tbAfterChildWrite : ConcurrentStateTb :=
  match evalConcStepV3Tb tbScopeProg tbEmptyMeta ⟨1, .stepNormal⟩
      tbScopeSpawned.1 with
  | .step s' => s'
  | _ => tbScopeSpawned.1

@[expose] noncomputable def tbAfterChildReturn : ConcurrentStateTb :=
  match evalConcStepV3Tb tbScopeProg tbEmptyMeta ⟨1, .stepNormal⟩
      tbAfterChildWrite with
  | .step s' => s'
  | _ => tbAfterChildWrite

@[expose] noncomputable def tbAfterScopeExit :
    ConcurrentStateTb × ThreadLifecycleMeta :=
  match evalScopeExitV3Tb tbAfterChildReturn tbScopeSpawned.2.1 0
      tbScopeEntered.2.2 with
  | some (.step r) => r
  | _ => (tbAfterChildReturn, tbScopeSpawned.2.1)

@[expose] noncomputable def tbAfterParentFnExit : ConcurrentStateTb :=
  match evalConcStepV3Tb tbScopeProg tbEmptyMeta ⟨0, .stepNormal⟩
      tbAfterScopeExit.1 with
  | .step s' => s'
  | _ => tbAfterScopeExit.1

@[expose] def tbCellAllocWritten42 : Allocation :=
  { tbCellAlloc with bytes := u32Bytes 42 }

@[expose] def tbOutWritten42 : TerminalOut :=
  .returned { ret := .unit, callerMem := ⟨[tbCellAllocWritten42]⟩ }

/-- Under `evalScopeEnterV3Tb` / `evalScopeSpawnV3Tb` / `evalScopeExitV3Tb`
and `evalConcStepV3Tb`, parent holds a Tree Borrows `FnEntry` protector on
`&mut u32`, scoped child writes `*x = 42` and finishes, `scopeExit` joins the
child into the parent in lockstep, and parent's `FnExit` protector release
(`tbExitCallFrameAccesses` + `miriExitCallFrame`) succeeds with zero UB. -/
theorem scope_tb_fn_exit_protector_ok :
    evalScopeEnterV3Tb tbConcState0 emptyThreadLifecycleMeta 0 =
      some (.step tbScopeEntered) ∧
    evalScopeSpawnV3Tb tbScopeEntered.1 tbScopeEntered.2.1 0
      tbScopeEntered.2.2 [tbChildFrame] = some (.step tbScopeSpawned) ∧
    evalConcStepV3Tb tbScopeProg tbEmptyMeta ⟨1, .stepNormal⟩
      tbScopeSpawned.1 = .step tbAfterChildWrite ∧
    (findAllocation 1 tbAfterChildWrite.mem.allocations).map
      (fun a => a.bytes) = some (u32Bytes 42) ∧
    evalConcStepV3Tb tbScopeProg tbEmptyMeta ⟨1, .stepNormal⟩
      tbAfterChildWrite = .step tbAfterChildReturn ∧
    (listGet? tbAfterChildReturn.threads 1).map (fun t => t.status) =
      some (.finished tbOutWritten42) ∧
    evalScopeExitV3Tb tbAfterChildReturn tbScopeSpawned.2.1 0
      tbScopeEntered.2.2 = some (.step tbAfterScopeExit) ∧
    evalConcStepV3Tb tbScopeProg tbEmptyMeta ⟨0, .stepNormal⟩
      tbAfterScopeExit.1 = .step tbAfterParentFnExit ∧
    (listGet? tbAfterParentFnExit.threads 0).map (fun t => t.status) =
      some (.finished tbOutWritten42) ∧
    tbAfterParentFnExit.tbState.frames = [] :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-! ## 5. Negative Mutant Witnesses (Fail-Closed Soundness) -/

@[expose] noncomputable def parentAfterSpawn1 : ConcThreadState :=
  match listGet? spawnedAfterWrite7.1.threads 0 with
  | some p => p
  | none => parentThreadInitV2

@[expose] noncomputable def exAfterPostSpawnParentWrite : AllocConcExtra :=
  match applyNaWriteRange 0 parentAfterSpawn1.hbClocks.hbCur 0 4
      (getExtra spawnedAfterWrite7.1.concExtras 1) with
  | .ok ex => ex
  | .error _ => baseExtraV2

/-- Parent spawns child, then writes `x` after parent's spawn `hbTick`;
child's unsynchronized non-atomic read and write both fault `.undefined`. -/
theorem spawn_post_spawn_parent_write_races_with_child :
    listGet? spawnedAfterWrite7.1.threads 0 = some parentAfterSpawn1 ∧
    applyNaWriteRange 0 parentAfterSpawn1.hbClocks.hbCur 0 4
      (getExtra spawnedAfterWrite7.1.concExtras 1) =
      .ok exAfterPostSpawnParentWrite ∧
    applyNaReadRange 1 childAfterSpawn1.hbClocks.hbCur 0 4
      exAfterPostSpawnParentWrite = .error .undefined ∧
    applyNaWriteRange 1 childAfterSpawn1.hbClocks.hbCur 0 4
      exAfterPostSpawnParentWrite = .error .undefined :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- Child writes `x` and finishes; without `evalThreadJoinV2`, parent's
non-atomic read and write of `x` both fault `.undefined`. -/
theorem unjoined_child_write_races_with_parent :
    listGet? stateChildDone42.threads 0 = some parentAfterSpawn1 ∧
    applyNaReadRange 0 parentAfterSpawn1.hbClocks.hbCur 0 4
      (getExtra stateChildDone42.concExtras 1) = .error .undefined ∧
    applyNaWriteRange 0 parentAfterSpawn1.hbClocks.hbCur 0 4
      (getExtra stateChildDone42.concExtras 1) = .error .undefined :=
  ⟨rfl, rfl, rfl⟩

/-- Self-join (`joinerTid = childTid`) fails closed with `.fault .undefined`.
-/
theorem self_join_faults_undefined :
    evalThreadJoinV2 stateChildDone42 spawnedAfterWrite7.2.1 0 0 =
      some (.fault .undefined) ∧
    evalThreadJoinV3Tb tbAfterChildReturn tbScopeSpawned.2.1 0 0 =
      some (.fault .undefined) :=
  ⟨rfl, rfl⟩

/-- Joining an already-joined `childTid` fails closed with
`.fault .undefined` (both after explicit join and after `scopeExit`). -/
theorem double_join_faults_undefined :
    evalThreadJoinV2 joinedAfterWrite42.1 joinedAfterWrite42.2.1 0 1 =
      some (.fault .undefined) ∧
    evalThreadJoinV2 scopeExited.1 scopeExited.2 0 1 =
      some (.fault .undefined) ∧
    evalThreadJoinV3Tb tbAfterScopeExit.1 tbAfterScopeExit.2 0 1 =
      some (.fault .undefined) :=
  ⟨rfl, rfl, rfl⟩

/-- Negative Tree Borrows mutant: child writes the protected cell and
finishes, and parent attempts `FnExit` protector release WITHOUT running
`evalScopeExitV3Tb` -> `evalConcStepV3Tb` fails closed with
`.fault .undefined`. -/
theorem scope_tb_unjoined_child_races_fn_exit :
    evalConcStepV3Tb tbScopeProg tbEmptyMeta ⟨0, .stepNormal⟩
      tbAfterChildReturn = .fault .undefined :=
  rfl

/-- Additional fail-closed lifecycle guards: exiting an already-closed scope
or spawning into another thread's scope faults `.undefined`, and unified
`tryConcLifecycleStepV2` / `tryConcLifecycleStepV3Tb` reflect the same
semantics. -/
theorem scope_closed_and_foreign_owner_fault_undefined :
    evalScopeExitV2 scopeExited.1 scopeExited.2 0 scopeEntered.2.2 =
      some (.fault .undefined) ∧
    evalScopeSpawnV2 scopeSpawned1.1 scopeSpawned1.2.1 1 scopeEntered.2.2 [] =
      some (.fault .undefined) ∧
    tryConcLifecycleStepV2 tbScopeProg
      { state := stateChildDone42, lifecycle := spawnedAfterWrite7.2.1 }
      ⟨0, .join 0⟩ = some (.fault .undefined) ∧
    tryConcLifecycleStepV3Tb tbScopeProg tbEmptyMeta
      { state := tbAfterChildReturn, lifecycle := tbScopeSpawned.2.1 }
      ⟨0, .core .stepNormal⟩ = some (.fault .undefined) :=
  ⟨rfl, rfl, rfl, rfl⟩

end Anneal.WeakMem.ThreadSpawnScopeProof

end
