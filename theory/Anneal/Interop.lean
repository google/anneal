-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

module
prelude
public import Init.Core
public import Init.NotationExtra
public import Init.Data.Nat.Basic
public import Init.Data.List.Basic
public import Init.Data.Option.Basic
public import Anneal.Interop.ProtocolIR
public import Anneal.Interop.AssuranceAlgebra
public import Anneal.Interop.ProvenanceGuard

public section

/-!
# External Interop Theory Umbrella (`Anneal.Interop`)

Zero-TCB Pass-1 theory umbrella exporting the protocol refinement and
inductive-invariant upgrade spine (`Anneal.Interop.ProtocolIR`), the four-axis
assurance algebra and non-laundering theorems
(`Anneal.Interop.AssuranceAlgebra`), and the provenance-bound anti-laundering
guard (`Anneal.Interop.ProvenanceGuard`).
-/

end
