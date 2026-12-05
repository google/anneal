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
import AllocZstPinSanity

/-!
# Leaf Guard Refutation for `alloc_vec_grow_zst_pin`

Kept separate from `AllocRefutations.lean` (which imports `AllocContractsSanity`
including the positive ZST capacity pin assertion) so mutating the ZST capacity
pin compiles `AllocZstPinSanity` cleanly and fails strictly inside
`refute_alloc_vec_grow_zst_pin`.
-/

namespace GuardMutation

open Trusted.MirAst Trusted.MirSemantics

/-- Guard `alloc_vec_grow_zst_pin`: growing a ZST `Vec` pins its capacity to
`isize::MAX` and never reaches `2^63`, the `None` niche of `Option<Vec<T>>`;
a minimum capacity of `2^63` faults instead. -/
theorem refute_alloc_vec_grow_zst_pin :
    vecGrowCap 0 0 5 = some (Nat.pow 2 63 - 1) ∧
      vecGrowCap 0 0 (Nat.pow 2 63) = none :=
  ⟨rfl, rfl⟩

end GuardMutation
