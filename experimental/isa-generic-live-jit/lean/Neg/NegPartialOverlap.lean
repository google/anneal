-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

/- Negative control (MUST FAIL at `slotsValid`): strict partial overlap under
2-byte alignment (passes alignment and bounds; fails only disjointness). -/

import Experimental.IsaGenericLiveJit.RiscvStencil

namespace Experimental.IsaGenericLiveJit.Neg
open Experimental.IsaGenericLiveJit.Generic
open Experimental.IsaGenericLiveJit.Riscv Experimental.IsaGenericLiveJit.RiscvStencil

def badPartialOverlap (hDummy : False) : CertifiedStencil rv64Align2 where
  cfiCfg := ()
  templateBytes := template
  slots := [⟨0, .imm12⟩, ⟨2, .imm12⟩]
  sideCond := sideCond
  sourceSem := sourceSem
  entryPre := entryPre
  slotsValid := by decide
  headerValid := rfl
  antiVacuity := hDummy.elim
  noDiv := zcStencil.noDiv
  refines := fun _ _ _ _ => hDummy.elim

end Experimental.IsaGenericLiveJit.Neg
