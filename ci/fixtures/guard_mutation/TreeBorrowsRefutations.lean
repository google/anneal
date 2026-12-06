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

end GuardMutation
