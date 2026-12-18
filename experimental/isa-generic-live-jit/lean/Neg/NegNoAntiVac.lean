-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

/- Negative control (MUST FAIL): `antiVacuity` field omitted. -/

import Experimental.IsaGenericLiveJit.RiscvStencil

namespace Experimental.IsaGenericLiveJit.Neg
open Experimental.IsaGenericLiveJit.Generic Experimental.IsaGenericLiveJit.Riscv Experimental.IsaGenericLiveJit.RiscvStencil

def badNoAntiVac : CertifiedStencil rv64 where
  cfiCfg := ()
  templateBytes := template
  slots := slots
  sideCond := sideCond
  sourceSem := sourceSem
  entryPre := entryPre
  slotsValid := by decide
  headerValid := rfl
  noDiv := zcStencil.noDiv
  refines := zcStencil.refines

end Experimental.IsaGenericLiveJit.Neg
