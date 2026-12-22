-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

/- Negative control (MUST FAIL at `antiVacuity`): unsatisfiable
`entryPre := False` cannot sneak an always-UB `zeros` image past strengthened
`antiVacuity`. -/

import Experimental.IsaGenericLiveJit.RiscvStencil

namespace Experimental.IsaGenericLiveJit.Neg
open Experimental.IsaGenericLiveJit.Generic
open Experimental.IsaGenericLiveJit.Riscv Experimental.IsaGenericLiveJit.RiscvStencil

def badVacEntry : CertifiedStencil rv64 where
  cfiCfg := ()
  templateBytes := zeros
  slots := []
  sideCond _ := true
  sourceSem _ := sourceSem3 15 7 3
  entryPre _ _ := False
  slotsValid := rfl
  headerValid := rfl
  antiVacuity := ⟨[], zeros, q0, rfl, rfl, rfl, rfl, fun ⟨_, h, _, _⟩ => nomatch h⟩
  noDiv _ _ h := h.elim
  refines := by
    intro p bytes _ hInst
    rcases p with _ | ⟨_, _⟩
    · cases hInst
      exact ⟨rfl, rfl, fun _ h => h.elim⟩
    · cases hInst

end Experimental.IsaGenericLiveJit.Neg
