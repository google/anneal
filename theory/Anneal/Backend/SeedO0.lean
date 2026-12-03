-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

module
prelude
public import Anneal.Backend.SeedO0.Core
public import Anneal.Backend.SeedO0.Lower
public import Anneal.Backend.SeedO0.Fallback

/-!
# Zero-TCB Verified `-O0` Fallback Lowerer (`Anneal.Backend.SeedO0`)

Umbrella module re-exporting:
- `Anneal.Backend.SeedO0.Core`: 64-bit `-O0` SSA source IR and stack-slot
  machine target IR with fuel-bounded total evaluators.
- `Anneal.Backend.SeedO0.Lower`: total `-O0` lowerer (`lowerO0Prog`) and exact
  lockstep simulation theorem (`lowerO0Prog_preserves_eval`).
- `Anneal.Backend.SeedO0.Fallback`: generic `compileWithFallback` translation-
  validation combinator, fuel-insensitive `O0MachConvergesEquivSsa`, and
  unconditional soundness proofs (`compileWithFallback_always_sound`,
  `compileO0WithFallback_always_equiv_ssa`,
  `compileO0ConvergentWithFallback_always_sound`).

Positive and negative verification controls live in the decoupled standalone
module `Anneal.Backend.SeedO0.Canaries` (audited directly by Pass-1
`anneal-audit` per Decision D1-A).
-/
