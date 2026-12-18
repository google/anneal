-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

/- Negative control (MUST FAIL at `slotsValid`): aligned overlapping slots
(passes alignment and bounds; fails strictly on pairwise disjointness). -/

import Experimental.IsaGenericLiveJit.RiscvStencil

namespace Experimental.IsaGenericLiveJit.Neg
open Experimental.IsaGenericLiveJit.Generic
open Experimental.IsaGenericLiveJit.Riscv Experimental.IsaGenericLiveJit.RiscvStencil

def badOverlap (hDummy : False) : CertifiedStencil rv64 :=
  { zcStencil with
    slots := [⟨0, .imm12⟩, ⟨0, .imm12⟩]
    slotsValid := by decide
    antiVacuity := hDummy.elim
    refines := fun _ _ _ _ => hDummy.elim }

end Experimental.IsaGenericLiveJit.Neg
