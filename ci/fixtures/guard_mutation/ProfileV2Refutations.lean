-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import Init.NotationExtra
import GuardRefuteBase
import PositiveSanity

/-!
# Profile v2 Bytes and State Guard Refutations

Holds Profile v2 `Bytes` and `State` refutations (Step-cluster refutations
were relocated to dedicated `Step*Refutations.lean` leaf modules).
-/

namespace GuardMutation

open Trusted.MirAst Trusted.MirSemantics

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

/-- Guard `bytes_v2_span_disjoint_overlap`: overlapping mutable spans fail
`spansPairwiseDisjoint`. -/
theorem refute_bytes_v2_span_disjoint_overlap :
    spansPairwiseDisjoint [(true, 1, 0, 2), (true, 1, 1, 2)] = false :=
  rfl

/-- Guard `bytes_v2_span_disjoint_mut_vs_shared`: a mutable span overlapping a
shared span in the same allocation fails `spansPairwiseDisjoint` (enforcing
`!(m1 || m2)`, not `!(m1 && m2)`). -/
theorem refute_bytes_v2_span_disjoint_mut_vs_shared :
    spansPairwiseDisjoint [(true, 1, 0, 2), (false, 1, 1, 2)] = false :=
  rfl

/-- Guard `bytes_v2_ref_valid_null_zst`: a provenance-free null thin reference
`&()` faults with `.undefined` even though `()` is zero-sized. -/
theorem refute_bytes_v2_ref_valid_null_zst :
    refValidInMem MemoryState.empty .shared .unit
      (.ptr ⟨none, 0, .isize⟩) = .error .undefined :=
  rfl

/-- Guard `bytes_v2_ref_valid_readonly_mut`: a thin `&mut u8` pointing into a
`.shared` allocation faults with `.undefined`. -/
theorem refute_bytes_v2_ref_valid_readonly_mut :
    refValidInMem (v2MemOf v2SharedInit4Alloc) .mut u8Ty
      (.ptr ⟨some 1, 0, .isize⟩) = .error .undefined :=
  rfl

/-- Guard `bytes_v2_ref_valid_readonly_zst`: a zero-sized thin `&mut ()`
pointing into a `.shared` `.rodata` allocation succeeds (`lay.size == 0`). -/
theorem refute_bytes_v2_ref_valid_readonly_zst :
    refValidInMem (v2MemOf v2SharedInit4Alloc) .mut .unit
      (.ptr ⟨some 1, 0, .isize⟩) = .ok () :=
  rfl

/-- Guard `bytes_v2_ref_valid_uninit_pointee`: a thin `&u8` pointing to an
uninitialized byte faults with `.undefined`. -/
theorem refute_bytes_v2_ref_valid_uninit_pointee :
    refValidInMem (v2MemOf v2MutUninit1Alloc) .shared u8Ty
      (.ptr ⟨some 1, 0, .isize⟩) = .error .undefined :=
  rfl

-- ---------------------------------------------------------------------------
-- Trusted/MirSemantics/State.lean Profile v2 guards
-- ---------------------------------------------------------------------------

/-- Minimal Profile v2 program taking two `&mut u8` arguments and returning
`()`. -/
noncomputable def progTwoMutRefsV2 : Program := {
  scope := .unit
  pointerWidthBits := 64
  mirProfileVersion := 2
  bodies := [{
    argumentCount := 2
    locals := [.unit, .ref .mut u8Ty, .ref .mut u8Ty]
    basicBlocks := [{ statements := [], terminator := .return_ }]
    isUnsafe := false
    identity := "guard_mutation::two_mut_refs_v2"
  }]
}

/-- Minimal Profile v2 program taking one `&u8` argument and returning `()`. -/
noncomputable def progOneRefV2 : Program := {
  scope := .unit
  pointerWidthBits := 64
  mirProfileVersion := 2
  bodies := [{
    argumentCount := 1
    locals := [.unit, .ref .shared u8Ty]
    basicBlocks := [{ statements := [], terminator := .return_ }]
    isUnsafe := false
    identity := "guard_mutation::one_ref_v2"
  }]
}

/-- Guard `state_v2_init_invalid_entry_ref`: `initStateV2` rejects an entry
reference pointing to uninitialized memory with `.error .undefined`. -/
theorem refute_state_v2_init_invalid_entry_ref :
    (match initStateV2 progOneRefV2
        { args := [.ptr ⟨some 1, 0, .isize⟩],
          callerMem := ⟨[v2MutUninit1Alloc]⟩ } with
     | .error .undefined => True
     | _ => False) :=
  trivial

/-- Guard `state_v2_init_aliased_entry_refs`: `initStateV2` rejects two
overlapping `&mut u8` entry arguments with `.error .undefined`. -/
theorem refute_state_v2_init_aliased_entry_refs :
    (match initStateV2 progTwoMutRefsV2
        { args := [.ptr ⟨some 1, 0, .isize⟩, .ptr ⟨some 1, 0, .isize⟩],
          callerMem := ⟨[v2MutInit4Alloc]⟩ } with
     | .error .undefined => True
     | _ => False) :=
  trivial

/-- Minimal unsafe Profile v2 program taking one `&u8` argument and returning
`()`. -/
noncomputable def progOneRefUnsafeV2 : Program := {
  scope := .unit
  pointerWidthBits := 64
  mirProfileVersion := 2
  bodies := [{
    argumentCount := 1
    locals := [.unit, .ref .shared u8Ty]
    basicBlocks := [{ statements := [], terminator := .return_ }]
    isUnsafe := true
    identity := "guard_mutation::one_ref_unsafe_v2"
  }]
}

/-- Guard `state_v2_init_unsafe_checks_entry_refs`: `initStateV2` enforces
`refsValidInMemList` on `&u8` entry arguments even when `body.isUnsafe = true`.
-/
theorem refute_state_v2_init_unsafe_invalid_entry_ref :
    (match initStateV2 progOneRefUnsafeV2
        { args := [.ptr ⟨some 1, 0, .isize⟩],
          callerMem := ⟨[v2MutUninit1Alloc]⟩ } with
     | .error .undefined => True
     | _ => False) :=
  trivial

-- ---------------------------------------------------------------------------
-- Trusted/MirSemantics/Bytes.lean Profile v2 array-element layout guard
-- ---------------------------------------------------------------------------

/-- Guard `bytes_v2_array_elem_layout`: `encodeValV2` refuses an array whose
element type has no `layoutOfTyV2`, matching `decodeValV2`, which needs that
layout to split the bytes. Every element type `encodeValV2` accepts now has a
layout (`layoutOfArrayV2` lays out `Option` of plain data, so
`[[Option<bool>; 2]; 1]` encodes to the niche tags `2` (`None`) and `1`
(`Some(true)`)), so the guard is refuted by proving the refusal for every
layout-free element type directly from the check. -/
theorem refute_bytes_v2_array_elem_layout :
    (∀ (endian : TargetEndian) (elem : MirTy) (len : Nat) (vs : List Val),
      layoutOfTyV2 elem = none →
      encodeValV2 endian (.array elem len) (.array vs) = .error .unsupported) ∧
    encodeValV2 profileV2TargetEndian (.array (.array (.option .bool) 2) 1)
        (.array [.array [.optionVal none, .optionVal (some (.bool true))]]) =
      .ok [AllocByte.init 2 none, AllocByte.init 1 none] :=
  ⟨fun endian elem len vs h => (by
    rw [encodeValV2]
    cases checkValV2 (.array vs) (.array elem len) with
    | false => rfl
    | true =>
      revert h
      cases layoutOfTyV2 elem with
      | none => intro _; rfl
      | some _ => intro h; nomatch h),
   rfl⟩

end GuardMutation
