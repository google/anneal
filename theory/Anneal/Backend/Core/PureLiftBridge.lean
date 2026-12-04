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
public import Anneal.InitLemmas
public import Anneal.PTree
public import Anneal.Backend.Rules
public import Anneal.Backend.CtxFact
public import Anneal.Backend.TreeCert.Data
public import Anneal.Backend.Core.ValOutcome
public import Anneal.Backend.Core.OpTag
public import Anneal.Backend.Core.OpenRulePack
public import Anneal.Backend.Core.FreezeOracle
public import Anneal.PureLift.Lens

public section

/-!
# Decoupled `PureLift` -> `CertifiedPureLiftFact` Bridge
# (`Anneal.Backend.Core.PureLiftBridge`)

Zero-TCB Pass-1 bridge (`0` edits to `Anneal.PureLift`, `0` `._unsafe_rec`,
`0` `_sparseCasesOn`, axioms `<= {propext}`) keeping `Anneal.PureLift` strictly
as a Pass-1 functional verification substrate and exporting `TrustTier.proven`
invariants into `Anneal.Backend.Core` without putting `PureLift.MirBridge`
`hSim` on direct MIR-to-Core lowering's critical path:

1. **`CertifiedPureLiftFact`:** Pairs a computable `CoreFact` with its Pass-1
   soundness proof under an entry precondition `Pre env envFrz`, exporting
   strictly `.proven` `CoreCandidateFact`s (`extractCoreProvenFacts` retains
   all certified facts and discards `.fuzz` / `.sorryStub` entries).
2. **`HoldsFnSpec` Export Combinators:** Lift proved `Anneal.PureLift`
   postconditions (`HoldsFnSpec (out : EvalOutcome (FuncOut Val)) post`) into
   certified `CoreFact`s (`ltPow2`, `nonzero`, `addNoOverflow`,
   `subNoUnderflow`, `mulNoOverflow`, with arbitrary `CoreFact`s supported via
   `certifiedFactOfPureLiftSpec`).
3. **Contextual Equality Promotion (`pureLift_contextual_eq_promotion`):**
   Promotes guarded `.eqExact` `coreFreezeRuleSpecs` rewrites discharged by
   certified `PureLift` facts into pointwise exact equality (`=`) across all
   reachable states `(env, envFrz)` satisfying `Pre`.
4. **Irreducible Nondeterminism Boundary (`pureLift_nondet_no_pre_makes_eq`):**
   Proves no satisfiable input precondition converts nondeterministic
   `FreezeId` poison evaluation into a single deterministic equality across
   all oracles `envFrz`.
-/

namespace Anneal.Backend.Core

open Anneal.InitLemmas Anneal.PTree Anneal.Backend Anneal.PureLift

/-! ## 1. `CertifiedPureLiftFact` & Proven-Only Candidate Export -/

/-- A `CoreFact` bundled with a Pass-1 proof that it holds on `arena` under
every `(env, envFrz)` satisfying `Pre env envFrz`. -/
structure CertifiedPureLiftFact (arena : IdxTrie CoreNode)
    (Pre : (Nat → Nat) → (Nat → Nat) → Prop) where
  fact  : CoreFact
  holds : ∀ env envFrz, Pre env envFrz →
    CoreFactHolds env (resolveFreezeArena envFrz arena) fact

/-- Export a `CertifiedPureLiftFact` strictly as a `TrustTier.proven`
`CoreCandidateFact`. -/
@[expose] def CertifiedPureLiftFact.toCoreCandidate
    {arena : IdxTrie CoreNode} {Pre : (Nat → Nat) → (Nat → Nat) → Prop}
    (cf : CertifiedPureLiftFact arena Pre) : CoreCandidateFact :=
  ⟨.proven, cf.fact⟩

/-- Export a list of `CertifiedPureLiftFact`s strictly as `.proven`
`CoreCandidateFact`s (`List.map`, `0` `._unsafe_rec`). -/
@[expose] def exportPureLiftCandidates
    {arena : IdxTrie CoreNode} {Pre : (Nat → Nat) → (Nat → Nat) → Prop}
    (cfs : List (CertifiedPureLiftFact arena Pre)) : List CoreCandidateFact :=
  List.map CertifiedPureLiftFact.toCoreCandidate cfs

/-- Extract the underlying computable `CoreFact` list from certified facts. -/
@[expose] def certifiedFactList
    {arena : IdxTrie CoreNode} {Pre : (Nat → Nat) → (Nat → Nat) → Prop}
    (cfs : List (CertifiedPureLiftFact arena Pre)) : List CoreFact :=
  List.map CertifiedPureLiftFact.fact cfs

/-- `extractCoreProvenFacts` retains 100% of exported `CertifiedPureLiftFact`s
while filtering any untrusted `.fuzz`/`.sorryStub` candidates appended to the
candidate stream. -/
theorem extractCoreProvenFacts_exportPureLift
    {arena : IdxTrie CoreNode} {Pre : (Nat → Nat) → (Nat → Nat) → Prop} :
    ∀ (cfs : List (CertifiedPureLiftFact arena Pre)),
      extractCoreProvenFacts (exportPureLiftCandidates cfs) =
        certifiedFactList cfs
  | .nil => rfl
  | .cons cf rest => by
    dsimp only [exportPureLiftCandidates, certifiedFactList,
      extractCoreProvenFacts, List.map, List.foldr,
      CertifiedPureLiftFact.toCoreCandidate]
    exact congrArg (cf.fact :: ·)
      (extractCoreProvenFacts_exportPureLift rest)

theorem extractCoreProvenFacts_drops_fuzz_and_sorry
    (f : CoreFact) (rest : List CoreCandidateFact) :
    extractCoreProvenFacts (⟨.fuzz, f⟩ :: rest) =
      extractCoreProvenFacts rest ∧
    extractCoreProvenFacts (⟨.sorryStub, f⟩ :: rest) =
      extractCoreProvenFacts rest :=
  ⟨rfl, rfl⟩

/-- Every fact in `certifiedFactList cfs` satisfies `AllCoreFactsHold` under
`Pre env envFrz`. -/
theorem allCoreFactsHold_of_certified
    {arena : IdxTrie CoreNode} {Pre : (Nat → Nat) → (Nat → Nat) → Prop}
    (env envFrz : Nat → Nat) (hPre : Pre env envFrz) :
    ∀ (cfs : List (CertifiedPureLiftFact arena Pre)),
      AllCoreFactsHold env (resolveFreezeArena envFrz arena)
        (certifiedFactList cfs)
  | .nil => True.intro
  | .cons cf rest =>
    ⟨cf.holds env envFrz hPre,
     allCoreFactsHold_of_certified env envFrz hPre rest⟩

/-- Building a `CoreFact` trie from certified `PureLift` facts yields a sound
`CoreCtxTrieHolds` context for every `(env, envFrz)` satisfying `Pre`. -/
theorem buildCoreCtxTrie_certified_holds
    {arena : IdxTrie CoreNode} {Pre : (Nat → Nat) → (Nat → Nat) → Prop}
    (cfs : List (CertifiedPureLiftFact arena Pre))
    (env envFrz : Nat → Nat) (hPre : Pre env envFrz) :
    CoreCtxTrieHolds env (resolveFreezeArena envFrz arena)
      (buildCoreCtxTrie (certifiedFactList cfs)) :=
  buildCoreCtxTrieAux_holds env (resolveFreezeArena envFrz arena)
    (certifiedFactList cfs) 0 .leaf
    (allCoreFactsHold_of_certified env envFrz hPre cfs)
    (coreCtxLeaf_holds env (resolveFreezeArena envFrz arena))

/-! ## 2. Exporting `Anneal.PureLift.HoldsFnSpec` Postconditions to `CoreFact` -/

/-- Lift a `PureLift` functional specification proof
`HoldsFnSpec (out env) post` into a `CertifiedPureLiftFact` once `post` entails
`CoreFactHolds` on `arena`. Accepts any `EvalOutcome (FuncOut Val)` producer
(such as `Anneal.PureLift.evalFnValue`) without putting `MirBridge` `hSim` on
direct MIR-to-Core lowering's critical path. -/
@[expose] def certifiedFactOfPureLiftSpec {Val : Type}
    (arena : IdxTrie CoreNode)
    (Pre : (Nat → Nat) → (Nat → Nat) → Prop)
    (evalOut : (Nat → Nat) → EvalOutcome (FuncOut Val))
    (post : FuncOut Val → Prop)
    (fact : CoreFact)
    (hSpec : ∀ env envFrz, Pre env envFrz → HoldsFnSpec (evalOut env) post)
    (hEntail : ∀ env envFrz res, Pre env envFrz →
      evalOut env = .ok res → post res →
      CoreFactHolds env (resolveFreezeArena envFrz arena) fact) :
    CertifiedPureLiftFact arena Pre where
  fact := fact
  holds := fun env envFrz hPre => by
    have hS := hSpec env envFrz hPre
    cases hEv : evalOut env with
    | fail =>
      rw [hEv] at hS
      exact False.elim hS
    | ok res =>
      rw [hEv] at hS
      exact hEntail env envFrz res hPre hEv hS

/-- Direct helper for `CoreFact.ltPow2 nid exp` discharged by a `PureLift`
functional proof. -/
@[expose] def certifiedLtPow2OfPureLift {Val : Type}
    (arena : IdxTrie CoreNode)
    (Pre : (Nat → Nat) → (Nat → Nat) → Prop)
    (evalOut : (Nat → Nat) → EvalOutcome (FuncOut Val))
    (post : FuncOut Val → Prop) (nid exp : Nat)
    (hSpec : ∀ env envFrz, Pre env envFrz → HoldsFnSpec (evalOut env) post)
    (hEntail : ∀ env envFrz res v, Pre env envFrz →
      evalOut env = .ok res → post res →
      evalCoreNodeWithOracle env envFrz arena nid = .ok v → v < pow2W exp) :
    CertifiedPureLiftFact arena Pre :=
  certifiedFactOfPureLiftSpec arena Pre evalOut post (.ltPow2 nid exp) hSpec
    (fun env envFrz res hPre hEv hPost v hv =>
      hEntail env envFrz res v hPre hEv hPost hv)

/-- Direct helper for `CoreFact.nonzero nid` discharged by a `PureLift`
functional proof (for example, `NonZeroUsize` alignment invariants). -/
@[expose] def certifiedNonzeroOfPureLift {Val : Type}
    (arena : IdxTrie CoreNode)
    (Pre : (Nat → Nat) → (Nat → Nat) → Prop)
    (evalOut : (Nat → Nat) → EvalOutcome (FuncOut Val))
    (post : FuncOut Val → Prop) (nid : Nat)
    (hSpec : ∀ env envFrz, Pre env envFrz → HoldsFnSpec (evalOut env) post)
    (hEntail : ∀ env envFrz res v, Pre env envFrz →
      evalOut env = .ok res → post res →
      evalCoreNodeWithOracle env envFrz arena nid = .ok v → 0 < v) :
    CertifiedPureLiftFact arena Pre :=
  certifiedFactOfPureLiftSpec arena Pre evalOut post (.nonzero nid) hSpec
    (fun env envFrz res hPre hEv hPost v hv =>
      hEntail env envFrz res v hPre hEv hPost hv)

/-- Direct helper for `CoreFact.subNoUnderflow lid rid` discharged by a
`PureLift` functional proof (for example, `1 ≤ align` in `padding_needed_for`
or `mid ≤ len` in `split_at_unchecked`). -/
@[expose] def certifiedSubNoUnderflowOfPureLift {Val : Type}
    (arena : IdxTrie CoreNode)
    (Pre : (Nat → Nat) → (Nat → Nat) → Prop)
    (evalOut : (Nat → Nat) → EvalOutcome (FuncOut Val))
    (post : FuncOut Val → Prop) (lid rid : Nat)
    (hSpec : ∀ env envFrz, Pre env envFrz → HoldsFnSpec (evalOut env) post)
    (hEntail : ∀ env envFrz res a b, Pre env envFrz →
      evalOut env = .ok res → post res →
      evalCoreNodeWithOracle env envFrz arena lid = .ok a →
      evalCoreNodeWithOracle env envFrz arena rid = .ok b → b ≤ a) :
    CertifiedPureLiftFact arena Pre :=
  certifiedFactOfPureLiftSpec arena Pre evalOut post (.subNoUnderflow lid rid)
    hSpec
    (fun env envFrz res hPre hEv hPost a b ha hb =>
      hEntail env envFrz res a b hPre hEv hPost ha hb)

/-- Direct helper for `CoreFact.addNoOverflow w lid rid` discharged by a
`PureLift` functional proof. -/
@[expose] def certifiedAddNoOverflowOfPureLift {Val : Type}
    (arena : IdxTrie CoreNode)
    (Pre : (Nat → Nat) → (Nat → Nat) → Prop)
    (evalOut : (Nat → Nat) → EvalOutcome (FuncOut Val))
    (post : FuncOut Val → Prop) (w lid rid : Nat)
    (hSpec : ∀ env envFrz, Pre env envFrz → HoldsFnSpec (evalOut env) post)
    (hEntail : ∀ env envFrz res a b, Pre env envFrz →
      evalOut env = .ok res → post res →
      evalCoreNodeWithOracle env envFrz arena lid = .ok a →
      evalCoreNodeWithOracle env envFrz arena rid = .ok b → a + b < pow2W w) :
    CertifiedPureLiftFact arena Pre :=
  certifiedFactOfPureLiftSpec arena Pre evalOut post (.addNoOverflow w lid rid)
    hSpec
    (fun env envFrz res hPre hEv hPost a b ha hb =>
      hEntail env envFrz res a b hPre hEv hPost ha hb)

/-- Direct helper for `CoreFact.mulNoOverflow w lid rid` discharged by a
`PureLift` functional proof (for example, `elems * elem_size < 2^w` in
`from_elem_count`). -/
@[expose] def certifiedMulNoOverflowOfPureLift {Val : Type}
    (arena : IdxTrie CoreNode)
    (Pre : (Nat → Nat) → (Nat → Nat) → Prop)
    (evalOut : (Nat → Nat) → EvalOutcome (FuncOut Val))
    (post : FuncOut Val → Prop) (w lid rid : Nat)
    (hSpec : ∀ env envFrz, Pre env envFrz → HoldsFnSpec (evalOut env) post)
    (hEntail : ∀ env envFrz res a b, Pre env envFrz →
      evalOut env = .ok res → post res →
      evalCoreNodeWithOracle env envFrz arena lid = .ok a →
      evalCoreNodeWithOracle env envFrz arena rid = .ok b → a * b < pow2W w) :
    CertifiedPureLiftFact arena Pre :=
  certifiedFactOfPureLiftSpec arena Pre evalOut post (.mulNoOverflow w lid rid)
    hSpec
    (fun env envFrz res hPre hEv hPost a b ha hb =>
      hEntail env envFrz res a b hPre hEv hPost ha hb)

/-! ## 3. Contextual Equality Promotion & Nondeterminism Boundary -/

/-- **Contextual Equality Promotion (`PureLift` + `coreFreezeRuleSpecs`):**
Under entry precondition `Pre` discharging certified `PureLift` facts `cfs`,
an `.eqExact` certificate checked by `verifyOpenDagGoal coreFreezeRuleSpecs`
establishes **pointwise exact equality (`=`)** between `lhsId` and `rhsId`
across all `(env, envFrz)` satisfying `Pre`. -/
theorem pureLift_contextual_eq_promotion
    {arena : IdxTrie CoreNode} {Pre : (Nat → Nat) → (Nat → Nat) → Prop}
    (cfs : List (CertifiedPureLiftFact arena Pre))
    (steps : BinSeq (Nat × OpenStep CoreRuleWitness))
    (lhsId rhsId : Nat)
    (hGoal : verifyOpenDagGoal coreFreezeRuleSpecs arena
               (buildCoreCtxTrie (certifiedFactList cfs))
               steps lhsId rhsId .eqExact = true) :
    ∀ env envFrz, Pre env envFrz →
      evalCoreNodeWithOracle env envFrz arena lhsId =
        evalCoreNodeWithOracle env envFrz arena rhsId := by
  intro env envFrz hPre
  exact verifyCoreFreezeGoal_sound env envFrz arena
    (buildCoreCtxTrie (certifiedFactList cfs)) steps lhsId rhsId .eqExact
    (buildCoreCtxTrie_certified_holds cfs env envFrz hPre) hGoal

/-- Shielded `.refines` companion returning `CoreRefinesProp` when certified
`PureLift` facts combine with directional poison-erasing or `insertFreeze`
steps. -/
theorem pureLift_contextual_refines_promotion
    {arena : IdxTrie CoreNode} {Pre : (Nat → Nat) → (Nat → Nat) → Prop}
    (cfs : List (CertifiedPureLiftFact arena Pre))
    (steps : BinSeq (Nat × OpenStep CoreRuleWitness))
    (lhsId rhsId : Nat)
    (hGoal : verifyOpenDagGoal coreFreezeRuleSpecs arena
               (buildCoreCtxTrie (certifiedFactList cfs))
               steps lhsId rhsId .refines = true) :
    ∀ env envFrz, Pre env envFrz →
      CoreRefinesProp
        (evalCoreNodeWithOracle env envFrz arena lhsId)
        (evalCoreNodeWithOracle env envFrz arena rhsId) := by
  intro env envFrz hPre
  exact verifyCoreFreezeGoal_sound_refines env envFrz arena
    (buildCoreCtxTrie (certifiedFactList cfs)) steps lhsId rhsId
    (buildCoreCtxTrie_certified_holds cfs env envFrz hPre) hGoal

/-- **Irreducible Nondeterminism Boundary:** No satisfiable value precondition
`P : (Nat → Nat) → Prop` converts distinct `FreezeId` poison evaluations into
exact equality across all demonic freeze oracles `envFrz`. -/
theorem pureLift_nondet_no_pre_makes_eq (P : (Nat → Nat) → Prop)
    (hSat : Exists fun env => P env) :
    ¬ (∀ env envFrz, P env →
        evalCoreOpWithOracle env envFrz (CoreOp.freezeTagged 64 0) [.poison] =
          evalCoreOpWithOracle env envFrz (CoreOp.freezeTagged 64 1) [.poison]) := by
  intro hAll
  cases hSat with
  | intro env hP =>
    exact distinct_freeze_tags_not_eq env (hAll env splitFreezeOracle hP)

end Anneal.Backend.Core

end
