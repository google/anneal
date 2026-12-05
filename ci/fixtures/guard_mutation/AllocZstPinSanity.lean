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
import Trusted.MirSemantics.AllocContracts

/-!
# Leaf Positive Sanity Check for `alloc_vec_grow_zst_pin`

Verifies non-ZST `vecGrowCap` and `Vec::with_capacity` anti-overreach
properties for the `alloc_vec_grow_zst_pin` mutant without asserting the ZST
pin itself (which `AllocContractsSanity.alloc_sanity_capacity` preserves for
all other `AllocContracts` and heap-buffer `Bytes` guards).
-/

namespace GuardMutation

open Trusted.MirAst Trusted.MirSemantics

theorem alloc_zst_pin_sanity_capacity :
    vecGrowCap 1 0 1 = some 8 ∧
    vecGrowCap 1 (Nat.pow 2 61) (Nat.pow 2 62 + 2) =
      some (Nat.pow 2 62 + 2) ∧
    (match evalVecWithCapacityOutcome MemoryState.empty (.int .i8 false) 4 with
     | .ok (.vec _ 4 0) _ => true
     | _ => false) = true :=
  ⟨rfl, rfl, rfl⟩

end GuardMutation
