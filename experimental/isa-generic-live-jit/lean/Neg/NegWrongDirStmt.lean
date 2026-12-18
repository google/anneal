-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

/- Negative control (MUST FAIL at `refines`): the reversed-direction statement
`rev` compiles for the always-UB `zeros` image, but plugging it into the
source-first `CertifiedStencil.refines` field is rejected. -/

import Experimental.IsaGenericLiveJit.RiscvStencil

namespace Experimental.IsaGenericLiveJit.Neg
open Anneal.Backend Experimental.IsaGenericLiveJit.Generic
open Experimental.IsaGenericLiveJit.Riscv Experimental.IsaGenericLiveJit.RiscvStencil

theorem rev (p : List Nat) :
    SemRefinesUnder (entryPre p) (rv64.imageSem zeros) (sourceSem3 15 7 3) :=
  fun q _ hNoUb => absurd (zeros_imageSem_ub q) hNoUb

def badRev (hHdr : False) : CertifiedStencil rv64 where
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
  refines := fun p _ _ _ => ⟨hHdr.elim, hHdr.elim, rev p⟩

end Experimental.IsaGenericLiveJit.Neg
