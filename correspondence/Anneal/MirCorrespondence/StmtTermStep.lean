-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import Anneal.MirCorrespondence.StmtTermStep.Helpers
import Anneal.MirCorrespondence.StmtTermStep.Statement
import Anneal.MirCorrespondence.StmtTermStep.Return
import Anneal.MirCorrespondence.StmtTermStep.Terminator
import Anneal.MirCorrespondence.StmtTermStep.CallPush
import Anneal.MirCorrespondence.StmtTermStep.CallArgs
import Anneal.MirCorrespondence.StmtTermStep.CallFrame
import Anneal.MirCorrespondence.StmtTermStep.EvalStep

/-!
# Statement, Terminator, and `ExecutionMachine.step` Simulation
(`Anneal.MirCorrespondence.StmtTermStep`)

Re-export facade over the eight acyclic
`Anneal.MirCorrespondence.StmtTermStep.*` submodules (`Helpers`, `Statement`,
`Return`, `Terminator`, `CallPush`, `CallArgs`, `CallFrame`, `EvalStep`),
preserving all exported `Anneal.MirCorrespondence.*` theorem names and types
verbatim.
-/
