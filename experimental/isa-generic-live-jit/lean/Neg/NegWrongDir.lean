-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

/- Negative control (MUST FAIL at `refines`): replaying the reversed-direction
vacuous UB step against the source-first `refines` field is rejected. -/

import Experimental.IsaGenericLiveJit.RiscvStencil

namespace Experimental.IsaGenericLiveJit.Neg
open Experimental.IsaGenericLiveJit.Generic
open Experimental.IsaGenericLiveJit.Riscv Experimental.IsaGenericLiveJit.RiscvStencil

def badWrongDir : CertifiedStencil rv64 where
  cfiCfg := ()
  templateBytes := zeros
  slots := []
  sideCond _ := true
  sourceSem _ := sourceSem3 15 7 3
  entryPre := entryPre
  slotsValid := rfl
  headerValid := rfl
  antiVacuity := ⟨[], zeros, q0, rfl, rfl, rfl, rfl, fun ⟨_, h, _, _⟩ => nomatch h⟩
  noDiv _ _ _ := fun ⟨_, h, _, _⟩ => nomatch h
  refines := by
    intro p bytes _ hInst
    rcases p with _ | ⟨_, _⟩
    · cases hInst
      refine ⟨rfl, rfl, ?_⟩
      intro q _ hNoUb
      exact absurd (zeros_imageSem_ub q) hNoUb
    · cases hInst

end Experimental.IsaGenericLiveJit.Neg
