-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

/- Negative control (MUST FAIL at `slotsValid`): out-of-bounds slot offset. -/

import Experimental.IsaGenericLiveJit.RiscvStencil

namespace Experimental.IsaGenericLiveJit.Neg
open Experimental.IsaGenericLiveJit.Generic Experimental.IsaGenericLiveJit.Riscv Experimental.IsaGenericLiveJit.RiscvStencil

def badOutOfBounds (hDummy : False) : CertifiedStencil rv64 :=
  { zcStencil with
    slots := [⟨24, .imm12⟩]
    slotsValid := by decide
    antiVacuity := hDummy.elim
    refines := fun _ _ _ _ => hDummy.elim }

end Experimental.IsaGenericLiveJit.Neg
