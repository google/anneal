-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

module
prelude
public import Anneal.Backend.Core.ValOutcome
public import Anneal.Backend.Core.OpTag
public import Anneal.Backend.Core.OpenRulePack
public import Anneal.Backend.Core.DomSubsume
public import Anneal.Backend.Core.FreezeOracle
public import Anneal.Backend.Core.PureLiftBridge
public import Anneal.Backend.Core.MirCaptureBridge

/-!
# Generalized Checked Translation-Validation Core (`Anneal.Backend.Core`)

Pass-1 (`0`-TCB) theory modules generalizing `Anneal.Backend` across arbitrary
bit-widths, four-point execution outcomes, extensible open rule packs, and
dominator-scoped context subsumption:

- `Anneal.Backend.Core.ValOutcome`: `TrapCode`, four-point `ValOutcome α`
  (`.ok`, `.trap`, `.poison`, `.immediateUB`), strict vs. non-strict `bind`,
  `Refines` and two-polarity `evalRel`, monotonicity lemmas, and lattice
  non-monotonicity separation controls.
- `Anneal.Backend.Core.OpTag`: bounded sub-16-constructor opcode subfamilies
  (`ArithOp`, `BitOp`, `CmpPred`, `CastOp`, `CtrlOp`), width-parameterized
  `CoreOp`, zero-wildcard total `encodeTag` / `decodeTag?` bijections, total
  evaluator `evalCoreOp`, congruence lemmas, and `SsaOp` embedding.
- `Anneal.Backend.Core.OpenRulePack`: open rule pack (`OpenRulePack W` with
  `OpenRulePack.append`), pure rule table `coreRuleSpecs`, topological
  DAG evaluator with `IdxTrie Nat` collision-free safety tracking, and bridge
  into `Anneal.Backend.TreeCert`.
- `Anneal.Backend.Core.DomSubsume`: width-parameterized contextual guards
  (`CoreGuard`), fact subsumption (`factSubsumesFact`), bounded-depth dominator
  tree certificates (`DomTreeCert`), `StepWp.BoolCertCut` DAG checkers for
  both `CoreNode` and `TreeCert` arenas (`domSubsumeCutCheck`,
  `treeDomSubsumeCutCheck`), and `Hybrid.CertifiedGate` wrappers.
- `Anneal.Backend.Core.FreezeOracle`: `CoreRefinesProp` WHNF shield,
  `FreezeId`-tagged demonic oracle semantics (`evalCoreOpWithOracle`,
  `evalCoreNodeWithOracle`), tag freshening (`freshenCoreArenaFreeze`),
  single-def commitment, trap-hoisted 2-point `PoisonOr` arena invariant
  (`AllNodesTrapFree`), 25-rule `coreFreezeRulePack` universal oracle
  soundness (`verifyCoreFreezeGoal_sound`), and mechanized correlation
  counterexamples.
- `Anneal.Backend.Core.PureLiftBridge`: decoupled `Anneal.PureLift` ->
  `CoreFact` / `CoreCandidateFact` bridge (`CertifiedPureLiftFact`,
  `HoldsFnSpec` export combinators, `pureLift_contextual_eq_promotion`, and
  `pureLift_nondet_no_pre_makes_eq`) with zero edits to `Anneal.PureLift`.
- `Anneal.Backend.Core.MirCaptureBridge`: fail-closed straight-line MIR-to-Core
  lowering (`lowerMirBodyToCore`) for single-block unsigned integer
  `Trusted.MirAst.Body` functions, lockstep simulation soundness into
  `Anneal.MirWp.Returns` (`lowerMirBodyToCore_returns`), and two-polarity
  capture-to-gate integration (`mir_capture_eq_gate`,
  `mir_capture_refines_gate`).
-/
