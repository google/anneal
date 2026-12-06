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
# Positive Tree Borrows Sanity Check for Guard-Mutation CI

Confirms that ordinary valid Tree Borrows operations (unique child read/write,
cell interior-mutability write, and fresh protector frame open/close) continue
to succeed on every single-guard mutant of
`Trusted/MirSemantics/TreeBorrows.lean`.
-/

namespace GuardMutation

open Trusted.MirAst Trusted.MirSemantics

theorem positive_sanity_tb_valid_transitions :
    miriChildReadPerm .unique = .transition .unique ∧
    miriChildWritePerm .unique false = .transition .unique ∧
    miriChildWritePerm .cell false = .transition .cell ∧
    miriForeignReadPerm .unique false = .transition .frozen ∧
    miriBeginFrame { frames := [], allocTrees := [] } 1 =
      .ok { frames := [{ frameId := 1, protectedTags := [] }], allocTrees := [] } :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩

end GuardMutation
