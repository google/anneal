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
# Negative Refutations for `Trusted.MirSemantics.TreeBorrows` Soundness Guards

Exercises key Tree Borrows permission, protector, and frame-lifecycle guards
directly against `Trusted.MirSemantics.TreeBorrows`:

- `miriChildWritePerm`: `.frozen` child write faults UB; conflicted protected
  `.reservedFrz true` child write faults UB.
- `miriForeignReadPerm`: foreign read on a protected `.unique` tag transitions
  to `.disabled` rather than `.frozen`.
- `miriBeginFrame`: duplicate `frameId` fails closed with `.duplicateFrame`.
- `miriDeallocate`: deallocating through a strongly protected `&mut`
  function argument's tag is UB (`.protectedDealloc`), however the strong
  protector would be lost: by the scan, the strong-tag filter, the protector
  kind chosen at function entry, the weak-tag registration, or skipping the
  scan after the write.
-/

namespace GuardMutation

open Trusted.MirAst Trusted.MirSemantics

/-- Guard `tb_child_write_frozen_ub`: writing through a `.frozen` tag must
produce `.undefinedBehavior`. -/
theorem refute_tb_child_write_frozen_ub :
    miriChildWritePerm .frozen false = .undefinedBehavior :=
  rfl

/-- Guard `tb_child_write_conflicted_protected_ub`: writing through a
conflicted protected `.reservedFrz true` tag must produce `.undefinedBehavior`.
-/
theorem refute_tb_child_write_conflicted_protected_ub :
    miriChildWritePerm (.reservedFrz true) true = .undefinedBehavior :=
  rfl

/-- Guard `tb_foreign_read_unique_protected_disables`: a foreign read on a
protected `.unique` tag must disable it (`.transition .disabled`), not merely
freeze it. -/
theorem refute_tb_foreign_read_unique_protected_disables :
    miriForeignReadPerm .unique true = .transition .disabled :=
  rfl

/-- Guard `tb_begin_frame_rejects_duplicate`: opening a frame id already
present in `st.frames` must fail closed with `.duplicateFrame`. -/
theorem refute_tb_begin_frame_rejects_duplicate :
    miriBeginFrame
        { frames := [{ frameId := 1, protectedTags := [] }], allocTrees := [] }
        1 =
      .err { frames := [{ frameId := 1, protectedTags := [] }], allocTrees := [] }
        (.duplicateFrame 1) :=
  rfl

/-- Live 16-byte mutable allocation `1`. -/
def gmTbMem16 : MemoryState :=
  { nextAllocId := 2
    allocations :=
      [{ allocId := 1
         alignLog2 := 2
         mutability := .mut
         bytes := List.replicate 16 (AllocByte.init 0x11 none)
         live := true }] }

/-- Root tag `0` over `[0, 16)` of allocation `1`, plus empty protector frame
`1`. -/
def gmTbFrame1 : MiriTbState :=
  { frames := [{ frameId := 1, protectedTags := [] }]
    allocTrees := (miriInitAllocTree { frames := [], allocTrees := [] } 1 0 16).allocTrees }

/-- Function-entry retag (frame `1`, new tag `1`) of a `Box` argument when
`isBox` and of a `&mut` argument otherwise, covering all of allocation `1`. -/
def gmTbFnEntryArg (isBox : Bool) : MiriTbState :=
  match miriReborrowTagRanged gmTbMem16 gmTbFrame1 (some 1) 1 1 0 .mutable isBox
      .fnEntry false { isFreeze := true } 0 16 with
  | .ok pair => pair.1
  | .err pair _ => pair.1

/-- `true` iff `r` failed with `.protectedDealloc`. -/
def gmTbIsProtectedDealloc (r : MiriTbResult MiriTbState) : Bool :=
  match r with
  | .ok _ => false
  | .err _ e =>
    match e with
    | .protectedDealloc _ => true
    | _ => false

/-- Guard `tb_dealloc_strong_protector_scan`: the deallocation scan must
report an accessed, strongly protected tag. -/
theorem refute_tb_dealloc_strong_protector_scan :
    gmTbIsProtectedDealloc (miriDeallocate (gmTbFnEntryArg false) 1 1 0 16) = true :=
  rfl

/-- Guard `tb_dealloc_strong_tags_exclude_only_weak`: only tags registered as
weak may be dropped from the strongly protected set. -/
theorem refute_tb_dealloc_strong_tags_exclude_only_weak :
    gmTbIsProtectedDealloc (miriDeallocate (gmTbFnEntryArg false) 1 1 0 16) = true :=
  rfl

/-- Guard `tb_fn_entry_ref_strong_protector`: a function-entry retag of a
reference (not a `Box`) must install a strong protector. -/
theorem refute_tb_fn_entry_ref_strong_protector :
    gmTbIsProtectedDealloc (miriDeallocate (gmTbFnEntryArg false) 1 1 0 16) = true :=
  rfl

/-- Guard `tb_register_strong_protector_not_weak`: registering a strong
protector must not also record the tag as weak. -/
theorem refute_tb_register_strong_protector_not_weak :
    gmTbIsProtectedDealloc (miriDeallocate (gmTbFnEntryArg false) 1 1 0 16) = true :=
  rfl

/-- Guard `tb_dealloc_runs_protector_scan`: `miriDeallocate` must run the
strong-protector scan after its `.write` access succeeds. -/
theorem refute_tb_dealloc_runs_protector_scan :
    gmTbIsProtectedDealloc (miriDeallocate (gmTbFnEntryArg false) 1 1 0 16) = true :=
  rfl

end GuardMutation
