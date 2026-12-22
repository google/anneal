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
public import Init.Data.Nat.Basic
public import Init.Data.List.Basic
public import Init.SimpLemmas
public import Trusted.MirAst
public import Trusted.MirModel
public import Trusted.MirSemantics.Memory
public import Trusted.MirSemantics.TreeBorrows
public import Anneal.MiriTreeBorrows.Model

public section

/-!
# Miri Reborrow Pipeline & Protector Release (`Anneal.MiriTreeBorrows.Retag`)

`0`-TCB theory bridge re-exporting Ring-0 `Trusted.MirSemantics.TreeBorrows`
reborrow/protector pipeline functions, supplying theory-only test wrappers
(`miriReborrowTag`, `miriRegisterFnEntryArg`, `miriReleaseTagListReverse`)
kept out of Ring-0 to preserve 100% TCB reachability, and proving universal
zero-axiom (`[]`) retag, protector, and frame-exit laws matching
`vendor/lean-miri/Miri/TreeBorrows/`.
-/

namespace Anneal.MiriTreeBorrows

open Trusted.MirAst Trusted.MirSemantics

export Trusted.MirSemantics (
  miriFindAllocation miriIsAllocLiveIn miriWeakenSegmentAncestors miriFindFrame?
  miriCheckFrameOpt miriBeginFrame miriRegisterProtectorOpt miriInitAllocTree
  MiriPreparedSpan miriNormalizeFreezeSpans miriPrepareInsideSpans
  miriSplitSegmentsAll miriMinInsideOutsideSifa miriSelectChildLocForSeg
  miriRunInsideParentAccesses miriReborrowPrepared miriIsProtectedOpt
  miriReborrowTagRanged miriReleaseOneProtector miriReleaseTagListForward
  miriEndCall miriExitCallFrame MiriProtectorKind miriProtectorKindOfBox
  miriStrongProtectedTagsOnAlloc miriCheckProtectedDealloc miriDeallocate
)

/-- Returns `true` iff `allocId` exists in `mem` with `live = true`. -/
@[expose] def miriIsAllocLive (allocId : AllocId) (mem : MemoryState) : Bool :=
  miriIsAllocLiveIn allocId mem.allocations

/-- Uniform-freeze child tag reborrow wrapper (`RetagPipeline.lean:199-320`). -/
@[expose] def miriReborrowTag (mem : MemoryState) (st : MiriTbState)
    (frameIdOpt : Option Nat) (allocId : AllocId) (newTag parentTag : Nat)
    (insidePerm outsidePerm : MiriPerm) (off size : Nat) :
    MiriTbResult MiriTbState :=
  match miriInitialInsideLoc newTag insidePerm (miriIsProtectedOpt frameIdOpt) with
  | .error err => .err st err
  | .ok insideLoc =>
    match miriInitialOutsideLoc newTag outsidePerm (miriIsProtectedOpt frameIdOpt) with
    | .error err => .err st err
    | .ok outsideLoc =>
      let spans : List MiriPreparedSpan :=
        match Nat.beq size 0 with
        | true => [{ absOff := off, size := 0, perm := insidePerm, loc := insideLoc }]
        | false => [{ absOff := off, size := size, perm := insidePerm, loc := insideLoc }]
      miriReborrowPrepared mem st frameIdOpt .strong allocId newTag parentTag spans
        outsideLoc size

/-- `RetagMode.FnEntry` uniform-freeze reborrow wrapper using
`miriSelectRetagPerm` (`RetagPolicy.lean:52-92`). -/
@[expose] def miriRegisterFnEntryArg (mem : MemoryState) (st : MiriTbState)
    (frameId : Nat) (allocId : AllocId) (newTag parentTag : Nat)
    (refKind : MiriRefKind) (frozen implicitWrites : Bool)
    (off size : Nat) : MiriTbResult MiriTbState :=
  let inPerm := miriSelectRetagPerm refKind true frozen true implicitWrites
  let outPerm := miriSelectRetagPerm refKind false frozen true implicitWrites
  miriReborrowTag mem st (some frameId) allocId newTag parentTag inPerm outPerm
    off size

/-- Reversed-order release comparator (`tags.reverse`) for canary contrasts. -/
@[expose] def miriReleaseTagListReverse (mem : MemoryState) (st : MiriTbState)
    (tags : List (AllocId × Nat)) : MiriTbResult MiriTbState :=
  miriReleaseTagListForward mem st tags.reverse

/-- Universal rejection of protected `.reservedIM` inside range (`[]`). -/
theorem miriReborrowTag_rejects_protected_reservedIM (mem : MemoryState)
    (st : MiriTbState) (fid : Nat) (allocId : AllocId)
    (newTag parentTag off size : Nat) (outsidePerm : MiriPerm) :
    miriReborrowTag mem st (some fid) allocId newTag parentTag .reservedIM
      outsidePerm off size =
      .err st (.impossibleProtectedReservedIM newTag) :=
  rfl

/-- Universal rejection of `.unique` (write-associated) reborrow on a live
`.shared` allocation (`[]`, matching `RetagPipeline.lean:210-211`). The
error state retains the protector registered for `frameIdOpt`
(`RetagPipeline.lean:290-294`). -/
theorem miriReborrowTag_rejects_write_on_readonly_alloc (mem : MemoryState)
    (st : MiriTbState) (frameIdOpt : Option Nat) (allocId : AllocId)
    (newTag parentTag off size : Nat) (outsidePerm : MiriPerm)
    (a : Allocation) (atree : MiriAllocTree) (pnd : MiriTopoNode)
    (outLoc : MiriLocState)
    (hOut : miriInitialOutsideLoc newTag outsidePerm
      (miriIsProtectedOpt frameIdOpt) = .ok outLoc)
    (hFrame : miriCheckFrameOpt frameIdOpt st.frames = .ok ())
    (hAlloc : miriFindAllocation allocId mem.allocations = some a)
    (hLive : a.live = true)
    (hTree : miriFindAllocTree? allocId st.allocTrees = some atree)
    (hFresh : miriFindTopoNode? newTag atree.tree = none)
    (hParent : miriFindTopoNode? parentTag atree.tree = some pnd)
    (hSize : Nat.beq size 0 = false)
    (hMut : a.mutability = .shared) :
    miriReborrowTag mem st frameIdOpt allocId newTag parentTag .unique
      outsidePerm off size =
      .err (miriRegisterProtectorOpt st frameIdOpt .strong allocId newTag)
        (.writeToReadOnly allocId) := by
  unfold miriReborrowTag
  dsimp only [miriInitialInsideLoc, miriPermIsInitial, miriStrongestSifa,
    miriAssociatedAccess, miriNewAccessed]
  rw [hOut]
  dsimp only
  rw [hSize]
  dsimp only
  unfold miriReborrowPrepared
  rw [hFrame]
  dsimp only [miriIsAllocLiveIn]
  rw [hAlloc]
  dsimp only
  rw [hLive]
  dsimp only
  rw [hTree]
  dsimp only
  rw [hFresh]
  dsimp only
  rw [hParent]
  dsimp only
  rw [hMut]
  unfold miriRunInsideParentAccesses
  rw [hSize]
  dsimp only [miriAssociatedAccess, miriKindIsRead]
  rfl

/-- Universal protector retention on allocation failure (`[]`, matching
`RetagPipeline.lean:290-298`). -/
theorem miriReborrowTag_dead_alloc_retains_protector (mem : MemoryState)
    (st : MiriTbState) (fid : Nat) (allocId : AllocId)
    (newTag parentTag off size : Nat) (insidePerm outsidePerm : MiriPerm)
    (inLoc outLoc : MiriLocState)
    (hIn : miriInitialInsideLoc newTag insidePerm true = .ok inLoc)
    (hOut : miriInitialOutsideLoc newTag outsidePerm true = .ok outLoc)
    (hFrame : miriCheckFrameOpt (some fid) st.frames = .ok ())
    (hDead : miriIsAllocLive allocId mem = false) :
    miriReborrowTag mem st (some fid) allocId newTag parentTag insidePerm
      outsidePerm off size =
      .err (miriRegisterProtectorOpt st (some fid) .strong allocId newTag)
        (.deadOrMissingAlloc allocId) := by
  unfold miriReborrowTag
  dsimp only [miriIsProtectedOpt]
  rw [hIn]
  dsimp only
  rw [hOut]
  dsimp only
  unfold miriReborrowPrepared
  rw [hFrame]
  dsimp only
  have hDead' : miriIsAllocLiveIn allocId mem.allocations = false := hDead
  rw [hDead']

/-- Universal duplicate-frame rejection (`[]`). -/
theorem miriBeginFrame_rejects_duplicate (st : MiriTbState) (frameId : Nat)
    (frame : MiriFrameProtectors)
    (hDup : miriFindFrame? frameId st.frames = some frame) :
    miriBeginFrame st frameId = .err st (.duplicateFrame frameId) := by
  unfold miriBeginFrame
  rw [hDup]

/-- Uniform-freeze contract of `miriRegisterFnEntryArg` (`[]`). -/
theorem miriRegisterFnEntryArg_uniform_freeze (mem : MemoryState)
    (st : MiriTbState) (frameId : Nat) (allocId : AllocId)
    (newTag parentTag : Nat) (refKind : MiriRefKind)
    (frozen implicitWrites : Bool) (off size : Nat) :
    miriRegisterFnEntryArg mem st frameId allocId newTag parentTag refKind
      frozen implicitWrites off size =
      miriReborrowTag mem st (some frameId) allocId newTag parentTag
        (miriSelectRetagPerm refKind true frozen true implicitWrites)
        (miriSelectRetagPerm refKind false frozen true implicitWrites)
        off size :=
  rfl

/-- Universal dead-allocation skip in `miriExitCallFrame` (`[]`). -/
theorem miriExitCallFrame_skips_dead_alloc (mem : MemoryState)
    (st : MiriTbState) (frameId : Nat) (allocId : AllocId) (tag : Nat)
    (a : Allocation)
    (hFrame : miriFindFrame? frameId st.frames =
      some { frameId := frameId, protectedTags := [(allocId, tag)] })
    (hAlloc : miriFindAllocation allocId mem.allocations = some a)
    (hDead : a.live = false) :
    miriExitCallFrame mem st frameId = .ok (miriEndCall st frameId) := by
  unfold miriExitCallFrame
  rw [hFrame]
  dsimp only [miriReleaseTagListForward, List.foldl]
  rw [hAlloc]
  dsimp only
  rw [hDead]
  rfl

/-- Universal failure propagation in `miriExitCallFrame` (`[]`). -/
theorem miriExitCallFrame_preserves_failure_without_endCall (mem : MemoryState)
    (st partialSt : MiriTbState) (frameId : Nat)
    (frame : MiriFrameProtectors) (err : MiriTbError)
    (hFrame : miriFindFrame? frameId st.frames = some frame)
    (hFail : miriReleaseTagListForward mem st frame.protectedTags =
      .err partialSt err) :
    miriExitCallFrame mem st frameId = .err partialSt err := by
  unfold miriExitCallFrame
  rw [hFrame]
  dsimp only
  rw [hFail]

end Anneal.MiriTreeBorrows

end
