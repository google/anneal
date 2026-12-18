-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

/- Negative control (MUST FAIL at `antiVacuity`): a stencil whose patched
bytes violate `cfiHeader` cannot satisfy `antiVacuity`. -/

import Experimental.IsaGenericLiveJit.RiscvStencil

namespace Experimental.IsaGenericLiveJit.Neg
open Experimental.IsaGenericLiveJit.Generic
open Experimental.IsaGenericLiveJit.Riscv Experimental.IsaGenericLiveJit.RiscvStencil

abbrev rv64StrictHdr : PatchableIsa :=
  { rv64 with
    cfiHeader := fun _ bs =>
      match bs with
      | [] => false
      | _ :: t0 => match t0 with
        | [] => false
        | _ :: t1 => match t1 with
          | [] => false
          | b2 :: _ => Nat.beq b2.toNat 0x05 }

def badCfiClobber (hRef : False) : CertifiedStencil rv64StrictHdr where
  cfiCfg := ()
  templateBytes := template
  slots := slots
  sideCond := sideCond
  sourceSem := sourceSem
  entryPre := entryPre
  slotsValid := by decide
  headerValid := rfl
  antiVacuity := ⟨[15, 7, 3], imageOf 15 7 3, q0, rfl, rfl, rfl, rfl, fun ⟨_, h, _, _⟩ => nomatch h⟩
  noDiv := zcStencil.noDiv
  refines := fun _ _ _ _ => hRef.elim

end Experimental.IsaGenericLiveJit.Neg
