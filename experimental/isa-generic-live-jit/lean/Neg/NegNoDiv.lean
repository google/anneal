-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

/- Negative control (MUST FAIL at `noDiv`): a partial-correctness source that
admits `.diverged` with `fuelOf := 0` cannot certify the always-UB `zeros`
image. -/

import Experimental.IsaGenericLiveJit.RiscvStencil

namespace Experimental.IsaGenericLiveJit.Neg
open Anneal.Backend Experimental.IsaGenericLiveJit.Generic
open Experimental.IsaGenericLiveJit.Riscv Experimental.IsaGenericLiveJit.RiscvStencil

abbrev rv64f0 : PatchableIsa := { rv64 with fuelOf := fun _ => 0 }

def badNoDiv : CertifiedStencil rv64f0 where
  cfiCfg := ()
  templateBytes := zeros
  slots := []
  sideCond _ := true
  sourceSem _ _ o := o = .diverged
  entryPre _ q := q.1.pc = 0
  slotsValid := rfl
  headerValid := rfl
  antiVacuity := ⟨[], zeros, q0, rfl, rfl, rfl, rfl, fun h => nomatch (h : ExecOutcome.faultUB = .diverged)⟩
  noDiv := fun _ _ _ h => nomatch (h : ExecOutcome.diverged = .diverged)
  refines := by
    intro p bytes _ hInst
    rcases p with _ | ⟨_, _⟩
    · cases hInst
      refine ⟨rfl, rfl, ?_⟩
      intro q _ _
      exact ⟨fun h => nomatch (h : ExecOutcome.faultUB = .diverged), fun _ h => h⟩
    · cases hInst

end Experimental.IsaGenericLiveJit.Neg
