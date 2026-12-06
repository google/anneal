-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import Anneal.MirCorrespondence.RvalueStep.Frame
import Anneal.MirCorrespondence.RvalueStep.Operand
import Anneal.MirCorrespondence.RvalueStep.PrimRead
import Anneal.MirCorrespondence.RvalueStep.ScalarOps
import Anneal.MirCorrespondence.RvalueStep.Discriminant
import Anneal.MirCorrespondence.RvalueStep.Place
import Anneal.MirCorrespondence.RvalueStep.Cast
import Anneal.MirCorrespondence.RvalueStep.EvalRvalue

/-!
# Operand and Rvalue Step Simulation (`Anneal.MirCorrespondence.RvalueStep`)

Re-export facade over the eight acyclic `Anneal.MirCorrespondence.RvalueStep.*`
submodules (`Frame`, `Operand`, `PrimRead`, `ScalarOps`,
`Discriminant`, `Place`, `Cast`, `EvalRvalue`), preserving all exported
`Anneal.MirCorrespondence.*` declaration names and types verbatim.

Together they prove per-operand, primitive-read, scalar-operator,
discriminant-read, local-write, and `evalRvalueIntoPlace` step equivalence
between $M_{\text{anneal}}$ (`Trusted.MirSemantics`) and real
`Miri.Interpreter.ExecutionMachine` (`Trusted.Correspondence`) over
`ExecutionMachine.withValidation (refExecutionConfig rp) refLimits`.
-/
