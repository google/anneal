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
public import Init.Control.Except
public import Trusted.MirAst
public import Trusted.MirModel
public import Trusted.MirSemantics.TreeBorrows

public section

/-!
# Miri Tree Borrows Permission Model (`Anneal.MiriTreeBorrows.Model`)

`0`-TCB theory bridge re-exporting Ring-0 `Trusted.MirSemantics.TreeBorrows`
definitions under `Anneal.MiriTreeBorrows` and proving universal zero-axiom
(`[]`) laws matching `vendor/lean-miri/Miri/TreeBorrows/`.
-/

namespace Anneal.MiriTreeBorrows

open Trusted.MirAst

export Trusted.MirSemantics (
  natFold miriNatListMem MiriPerm MiriAccessKind MiriRelatedness MiriSifa
  MiriRefKind MiriRetagMode MiriFreezeSpan MiriTypeFacts MiriVisitMode
  MiriPermOutcome MiriTbError MiriTbResult miriPermIsDisabled miriPermIsFrozen
  miriPermIsUnique miriPermIsInitial miriKindIsRead miriRelIsForeign
  miriIsVisitChildren miriAssociatedAccess miriSifaRank miriSifaFromForeign
  miriSifaCanSkipForeign miriSifaRecordNew miriSifaEnsureNoStrongerThan
  miriStrongestSifa miriChildReadPerm miriForeignReadPerm miriChildWritePerm
  miriForeignWritePerm miriPerformPermAccess MiriLocState miriNewNonAccessed
  miriNewAccessed miriSelectRetagPerm miriShouldRetag miriInitialInsideLoc
  miriInitialOutsideLoc miriSkipIfKnownNoop miriPerformLocAccess MiriTopoNode
  MiriTagEntry MiriSegment MiriTraversalEvent MiriFrameProtectors MiriAllocTree
  MiriTbState miriFindTopoNode? miriChildrenOfTag miriInsertChildTopo
  miriAncestorPath filterOutOpt miriInitialForeignRoots miriSkippedForeignNodes
  miriForeignPostorder miriTraverseSegmentEvents miriFindTagEntry?
  miriUpsertTagEntry miriProtectedTagsOnAlloc miriProcessSegmentEvents
  miriTreeHasMultipleRoots miriPerformSegmentAccess miriSplitOneSegment
  miriSplitSegmentsAt miriSegmentOverlaps miriRangeIsCovered miriFindAllocTree?
  miriReplaceAllocTree miriUpsertAllocTree miriPerformRangedAccess
)

/-- Universal `.cell` invariance (`[]`): `.cell` remains `.cell` on every
`(kind, rel, isProtected)` transition. -/
theorem miriCell_all_accesses_preserve_cell (kind : MiriAccessKind)
    (rel : MiriRelatedness) (isProtected : Bool) :
    miriPerformPermAccess kind rel .cell isProtected = .transition .cell := by
  cases kind <;> cases rel <;> rfl

/-- Universal pre-error SIFA commit on a forbidden local `.write` access to
`.frozen` (`[]`, matching `NormalTree.lean:77-93`). -/
theorem miriPerformLocAccess_local_forbidden_resets_sifa (tag : Nat)
    (acc : Bool) (sifa : MiriSifa) (isProt : Bool) :
    miriPerformLocAccess tag ⟨.frozen, acc, sifa⟩ .write .localAccess isProt =
      .err ⟨.frozen, acc, .none⟩ (.childAccessForbidden tag .frozen) :=
  rfl

/-- Universal rejection of lazy `.unique` outside-range location states (`[]`,
matching `TreeState.lean:693-694`). -/
theorem miriInitialOutsideLoc_rejects_lazy_unique (tag : Nat)
    (isProtected : Bool) :
    miriInitialOutsideLoc tag .unique isProtected =
      .error (.invalidLazyState tag) := by
  cases isProtected <;> rfl

/-- Universal local-before-foreign short-circuiting (`[]`): when the accessed
tag itself fails locally, `miriPerformSegmentAccess` halts with that local error
without modifying any other tag's entry. -/
theorem miriPerformSegmentAccess_local_short_circuits_before_foreign
    (tree : List MiriTopoNode) (prot : List Nat) (tag : Nat)
    (kind : MiriAccessKind) (mode : MiriVisitMode) (seg : MiriSegment)
    (nd : MiriTopoNode) (selfEntry : MiriTagEntry) (nextLoc : MiriLocState)
    (err : MiriTbError)
    (hTopo : miriFindTopoNode? tag tree = some nd)
    (hSelf : miriFindTagEntry? tag seg.entries = some selfEntry)
    (hFail : miriPerformLocAccess tag selfEntry.loc kind .localAccess
      (miriNatListMem tag prot) = .err nextLoc err) :
    miriPerformSegmentAccess tree prot tag kind mode seg =
      .err
        { offset := seg.offset
          size := seg.size
          entries :=
            miriUpsertTagEntry { tag := tag, loc := nextLoc } seg.entries }
        err := by
  unfold miriPerformSegmentAccess
  rw [hTopo, hSelf]
  dsimp only
  rw [hFail]

end Anneal.MiriTreeBorrows

end
