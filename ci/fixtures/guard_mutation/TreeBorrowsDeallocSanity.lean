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
import Trusted.MirSemantics.Memory
import Trusted.MirSemantics.TreeBorrows

/-!
# Positive Tree Borrows Deallocation Sanity Check for Guard-Mutation CI

Confirms that a function may still deallocate a `Box` argument through the
argument's own tag (its protector is weak), and that ending the call afterwards
skips the dead allocation, on every single-guard mutant of the deallocation
protector guards in `Trusted/MirSemantics/TreeBorrows.lean`.
-/

namespace GuardMutation

open Trusted.MirAst Trusted.MirSemantics

/-- Live 16-byte mutable allocation `1`, and the same allocation after it has
been deallocated. -/
def gmTbDeallocMem (live : Bool) : MemoryState :=
  { nextAllocId := 2
    allocations :=
      [{ allocId := 1
         alignLog2 := 2
         mutability := .mut
         bytes := List.replicate 16 (AllocByte.init 0x11 none)
         live := live }] }

/-- Root tag `0` over `[0, 16)` of allocation `1` after a `Box` argument's
function-entry retag (frame `1`, new tag `1`). -/
def gmTbBoxArgEntry : MiriTbState :=
  let st0 : MiriTbState :=
    { frames := [{ frameId := 1, protectedTags := [] }]
      allocTrees := (miriInitAllocTree { frames := [], allocTrees := [] } 1 0 16).allocTrees }
  match miriReborrowTagRanged (gmTbDeallocMem true) st0 (some 1) 1 1 0 .mutable true
      .fnEntry false { isFreeze := true } 0 16 with
  | .ok pair => pair.1
  | .err pair _ => pair.1

theorem positive_sanity_tb_box_dealloc_while_weak_protected :
    (match miriDeallocate gmTbBoxArgEntry 1 1 0 16 with
     | .ok st =>
       match miriExitCallFrame (gmTbDeallocMem false) st 1 with
       | .ok _ => true
       | .err _ _ => false
     | .err _ _ => false) = true :=
  rfl

end GuardMutation
