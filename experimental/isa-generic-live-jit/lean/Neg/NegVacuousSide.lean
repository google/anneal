-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

/- Negative control (MUST FAIL at `antiVacuity`): everywhere-false
`sideCond`. -/

import Experimental.IsaGenericLiveJit.RiscvStencil

namespace Experimental.IsaGenericLiveJit.Neg
open Experimental.IsaGenericLiveJit.Generic
open Experimental.IsaGenericLiveJit.Riscv Experimental.IsaGenericLiveJit.RiscvStencil

def badVacSide : CertifiedStencil rv64 :=
  { zcStencil with
    sideCond := fun _ => false
    antiVacuity := ⟨[15, 7, 3], imageOf 15 7 3, q0, rfl, rfl, rfl, rfl, fun ⟨_, h, _, _⟩ => nomatch h⟩
    refines := fun _ _ h => nomatch h }

end Experimental.IsaGenericLiveJit.Neg
