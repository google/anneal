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

@[expose] public section
namespace Experimental.IsaGenericLiveJit.IsaCore

/-- Stratified semantic family tag (bounded family count keeps top-level
dispatch compact). -/
inductive FamilyId where
  | baseAlu
  | controlFlow
  | memLoadStore
  | atomics
  | simd128
  | vector
  | crypto
  | privTraps
  | system
  deriving DecidableEq

/-- Verification Safety Profile tier used by gate admission. -/
inductive VspTier where
  | vsp0
  | vsp1
  | vsp2
  | banned
  deriving DecidableEq

/-- Flat `O(1)` instruction metadata record indexed independently of semantic
AST size. -/
structure OpDesc where
  opcodeId : UInt16
  family : FamilyId
  vspTier : VspTier
  ctSafe : Bool
  hasUndefFlags : Bool
  isBranch : Bool
  isMem : Bool
  isLockable : Bool
  deriving DecidableEq

/-- Default fail-closed banned descriptor for out-of-bounds table lookups. -/
def OpDesc.bannedDefault : OpDesc :=
  { opcodeId := 0, family := .system, vspTier := .banned, ctSafe := false,
    hasUndefFlags := true, isBranch := false, isMem := false, isLockable := false }

/-- Coherence invariant binding the flat `OpDesc` table to stratified semantic
families. -/
def DescCoherent {Insn : Type}
    (familyOf : Insn → FamilyId) (descOf : Insn → OpDesc) : Prop :=
  ∀ i, (descOf i).family = familyOf i

end Experimental.IsaGenericLiveJit.IsaCore
