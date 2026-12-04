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
public import Init.Data.Nat.Div.Basic
public import Init.Data.Nat.Bitwise.Basic
public import Init.Data.List.Basic
public import Init.Data.Option.Basic
public import Anneal.InitLemmas
public import Anneal.NatBitwise
public import Anneal.PTree
public import Anneal.Backend.Rules
public import Anneal.Backend.CtxFact
public import Anneal.Backend.CongruenceDagCtx
public import Anneal.Backend.TreeCert.Data
public import Anneal.Backend.TreeCert
public import Anneal.Backend.Core.ValOutcome
public import Anneal.Backend.Core.OpTag

public section

/-!
# Open Rewrite Rule Pack & Log-Depth DAG Checker
# (`Anneal.Backend.Core.OpenRulePack`)

Extends `Anneal.Backend.TreeCert`'s `O(log N + log S)` trie/sequence certificate
architecture to arbitrary-width `CoreOp` expressions over four-point
`ValOutcome Nat`:

1. **`CoreNode` & Topological `evalCoreNode`:** Evaluates `IdxTrie CoreNode`
   along strictly decreasing child edges (`child < nid`, up to arity `3` for
   `select`), preserving `WellTypedAt` and prefix agreement, and embedding
   `Anneal.Backend.TreeCert`'s 64-bit `IdxTrie DagNode` via
   `coreArenaOfDagArena`.
2. **`CoreFact` & `O(1)` Safe-Node Tracking:** Extends `CtxFact` with explicit
   width-parameterized `addNoOverflow`, `mulNoOverflow`, `geConst`, `ltConst`,
   and `nonzero` hypotheses plus `SafeTrieHolds` (`IdxTrie Nat`) ensuring
   two-point monotone/commutative rewrites never cross `.trap` or `.immediateUB`
   children.
3. **Open Extensible Rule Packs (`OpenRuleSpec` / `OpenRulePack`):** Unifies
   bidirectional (`RelKind.eqExact`) and directional (`RelKind.refines`) rules
   behind a pure kernel-reducible `specs : List (OpenRuleSpec W)` separate from
   `Prop` soundness proofs so `BoolCertCut.seal` reduces without proof-term
   overhead.
4. **Log-Depth Checker (`verifyOpenDagGoal`) & `TreeCert` Bridge:** Reuses
   `Anneal.Backend.{IdxTrie,BinSeq}` (`SPARSE=0`, `0` `._unsafe_rec`)
   and proves `verifyTreeDagGoal_to_valOutcome_sound`.
-/

namespace Anneal.Backend.Core

open Anneal.InitLemmas Anneal.PTree Anneal.Backend

/-! ## 1. `CoreNode`, `evalCoreNode`, and `TreeCert` Arena Embedding -/

/-- Expression DAG node pairing a width-parameterized `CoreOp` with child node
indices. -/
structure CoreNode where
  op   : CoreOp
  args : List Nat

/-- Lift a 64-bit `Anneal.Backend.DagNode` identically into a `CoreNode`. -/
@[expose] def CoreNode.ofDagNode (d : DagNode) : CoreNode :=
  { op := CoreOp.ofSsaOp d.op, args := d.args }

/-- Fuel-bounded topological evaluator over `IdxTrie CoreNode` (`0`
`._unsafe_rec`, arity `0..3` zero-wildcard). -/
@[expose] def evalCoreNodeFuel (env : Nat → Nat) (arena : IdxTrie CoreNode)
    (fuel0 : Nat) : Nat → ValOutcome Nat :=
  @Nat.rec (fun _ => Nat → ValOutcome Nat)
    (fun _ => .poison)
    (fun _ ih nid =>
      match idxTrieGet arena nid with
      | none => .poison
      | some d =>
        match d.args with
        | .nil => evalCoreOp env d.op []
        | .cons a0 r1 =>
          match r1 with
          | .nil =>
            match Nat.blt a0 nid with
            | true => evalCoreOp env d.op [ih a0]
            | false => .poison
          | .cons a1 r2 =>
            match r2 with
            | .nil =>
              match Nat.blt a0 nid && Nat.blt a1 nid with
              | true => evalCoreOp env d.op [ih a0, ih a1]
              | false => .poison
            | .cons a2 r3 =>
              match r3 with
              | .nil =>
                match Nat.blt a0 nid && Nat.blt a1 nid && Nat.blt a2 nid with
                | true => evalCoreOp env d.op [ih a0, ih a1, ih a2]
                | false => .poison
              | .cons _ _ => .poison)
    fuel0

theorem evalCoreNodeFuel_step (env : Nat → Nat) (arena : IdxTrie CoreNode)
    (f nid : Nat) :
    evalCoreNodeFuel env arena (f + 1) nid =
      match idxTrieGet arena nid with
      | none => .poison
      | some d =>
        match d.args with
        | .nil => evalCoreOp env d.op []
        | .cons a0 r1 =>
          match r1 with
          | .nil =>
            match Nat.blt a0 nid with
            | true => evalCoreOp env d.op [evalCoreNodeFuel env arena f a0]
            | false => .poison
          | .cons a1 r2 =>
            match r2 with
            | .nil =>
              match Nat.blt a0 nid && Nat.blt a1 nid with
              | true =>
                evalCoreOp env d.op
                  [evalCoreNodeFuel env arena f a0,
                   evalCoreNodeFuel env arena f a1]
              | false => .poison
            | .cons a2 r3 =>
              match r3 with
              | .nil =>
                match Nat.blt a0 nid && Nat.blt a1 nid && Nat.blt a2 nid with
                | true =>
                  evalCoreOp env d.op
                    [evalCoreNodeFuel env arena f a0,
                     evalCoreNodeFuel env arena f a1,
                     evalCoreNodeFuel env arena f a2]
                | false => .poison
              | .cons _ _ => .poison :=
  rfl

theorem evalCoreNodeFuel_irrel (env : Nat → Nat) (arena : IdxTrie CoreNode) :
    ∀ (f1 f2 nid : Nat), nid < f1 → nid < f2 →
      evalCoreNodeFuel env arena f1 nid = evalCoreNodeFuel env arena f2 nid :=
  @Nat.rec
    (fun f1 => ∀ (f2 nid : Nat), nid < f1 → nid < f2 →
      evalCoreNodeFuel env arena f1 nid = evalCoreNodeFuel env arena f2 nid)
    (fun _ _ h1 _ => absurd h1 (Nat.not_lt_zero _))
    (fun f1' ih f2 nid h1 h2 =>
      match f2 with
      | 0 => absurd h2 (Nat.not_lt_zero _)
      | f2' + 1 => by
        rw [evalCoreNodeFuel_step, evalCoreNodeFuel_step]
        cases idxTrieGet arena nid with
        | none => rfl
        | some d =>
          dsimp only
          cases d.args with
          | nil => rfl
          | cons a0 r1 =>
            dsimp only
            cases r1 with
            | nil =>
              dsimp only
              cases h0 : Nat.blt a0 nid with
              | false => rfl
              | true =>
                have ha0 : a0 < nid := (nat_blt_iff a0 nid).1 h0
                dsimp only
                rw [ih f2' a0
                      (Nat.lt_of_lt_of_le ha0 (Nat.le_of_lt_succ h1))
                      (Nat.lt_of_lt_of_le ha0 (Nat.le_of_lt_succ h2))]
            | cons a1 r2 =>
              dsimp only
              cases r2 with
              | nil =>
                dsimp only
                cases h01 : (Nat.blt a0 nid && Nat.blt a1 nid) with
                | false => rfl
                | true =>
                  have ha0 := (nat_blt_iff a0 nid).1 (bool_and_left h01)
                  have ha1 := (nat_blt_iff a1 nid).1 (bool_and_right h01)
                  dsimp only
                  rw [ih f2' a0
                        (Nat.lt_of_lt_of_le ha0 (Nat.le_of_lt_succ h1))
                        (Nat.lt_of_lt_of_le ha0 (Nat.le_of_lt_succ h2)),
                      ih f2' a1
                        (Nat.lt_of_lt_of_le ha1 (Nat.le_of_lt_succ h1))
                        (Nat.lt_of_lt_of_le ha1 (Nat.le_of_lt_succ h2))]
              | cons a2 r3 =>
                dsimp only
                cases r3 with
                | cons _ _ => rfl
                | nil =>
                  dsimp only
                  cases h012 :
                    (Nat.blt a0 nid && Nat.blt a1 nid && Nat.blt a2 nid) with
                  | false => rfl
                  | true =>
                    have h01 := bool_and_left h012
                    have ha0 := (nat_blt_iff a0 nid).1 (bool_and_left h01)
                    have ha1 := (nat_blt_iff a1 nid).1 (bool_and_right h01)
                    have ha2 := (nat_blt_iff a2 nid).1 (bool_and_right h012)
                    dsimp only
                    rw [ih f2' a0
                          (Nat.lt_of_lt_of_le ha0 (Nat.le_of_lt_succ h1))
                          (Nat.lt_of_lt_of_le ha0 (Nat.le_of_lt_succ h2)),
                        ih f2' a1
                          (Nat.lt_of_lt_of_le ha1 (Nat.le_of_lt_succ h1))
                          (Nat.lt_of_lt_of_le ha1 (Nat.le_of_lt_succ h2)),
                        ih f2' a2
                          (Nat.lt_of_lt_of_le ha2 (Nat.le_of_lt_succ h1))
                          (Nat.lt_of_lt_of_le ha2 (Nat.le_of_lt_succ h2))])

/-- Denotational value of `CoreNode` `nid` in `arena`. -/
@[expose] def evalCoreNode (env : Nat → Nat) (arena : IdxTrie CoreNode)
    (nid : Nat) : ValOutcome Nat :=
  evalCoreNodeFuel env arena (nid + 1) nid

/-- Width of node `nid` in `arena` (`0` if absent). -/
@[expose] def coreNodeWidth (arena : IdxTrie CoreNode) (nid : Nat) : Nat :=
  match idxTrieGet arena nid with
  | none => 0
  | some d => d.op.width

theorem evalCoreNode_wellTyped (env : Nat → Nat) (arena : IdxTrie CoreNode)
    (nid : Nat) :
    WellTypedAt (coreNodeWidth arena nid) (evalCoreNode env arena nid) := by
  dsimp only [evalCoreNode, coreNodeWidth]; rw [evalCoreNodeFuel_step]
  cases hG : idxTrieGet arena nid with
  | none => exact True.intro
  | some d =>
    dsimp only
    cases d.args with
    | nil => exact evalCoreOp_wellTyped env d.op []
    | cons a0 r1 =>
      dsimp only
      cases r1 with
      | nil =>
        dsimp only
        cases Nat.blt a0 nid with
        | false => exact True.intro
        | true => exact evalCoreOp_wellTyped env d.op _
      | cons a1 r2 =>
        dsimp only
        cases r2 with
        | nil =>
          dsimp only
          cases Nat.blt a0 nid && Nat.blt a1 nid with
          | false => exact True.intro
          | true => exact evalCoreOp_wellTyped env d.op _
        | cons a2 r3 =>
          dsimp only
          cases r3 with
          | cons _ _ => exact True.intro
          | nil =>
            dsimp only
            cases Nat.blt a0 nid && Nat.blt a1 nid && Nat.blt a2 nid with
            | false => exact True.intro
            | true => exact evalCoreOp_wellTyped env d.op _

theorem evalCoreNode_wellTyped_of_width (env : Nat → Nat)
    (arena : IdxTrie CoreNode) {nid w : Nat}
    (hW : coreNodeWidth arena nid = w) :
    WellTypedAt w (evalCoreNode env arena nid) := by
  rw [← hW]
  exact evalCoreNode_wellTyped env arena nid

private theorem evalCoreNodeFuel_prefix_eq (env : Nat → Nat)
    (a1 a2 : IdxTrie CoreNode) {bound : Nat}
    (hAgree : ∀ k, k < bound → idxTrieGet a1 k = idxTrieGet a2 k) :
    ∀ (f nid : Nat), nid < bound →
      evalCoreNodeFuel env a1 f nid = evalCoreNodeFuel env a2 f nid :=
  @Nat.rec
    (fun f => ∀ nid, nid < bound →
      evalCoreNodeFuel env a1 f nid = evalCoreNodeFuel env a2 f nid)
    (fun _ _ => rfl)
    (fun f' ih nid hBnd => by
      rw [evalCoreNodeFuel_step, evalCoreNodeFuel_step, hAgree nid hBnd]
      cases idxTrieGet a2 nid with
      | none => rfl
      | some d =>
        dsimp only
        cases d.args with
        | nil => rfl
        | cons a0 r1 =>
          dsimp only
          cases r1 with
          | nil =>
            dsimp only
            cases h0 : Nat.blt a0 nid with
            | false => rfl
            | true =>
              dsimp only
              rw [ih a0 (Nat.lt_trans ((nat_blt_iff a0 nid).1 h0) hBnd)]
          | cons a1 r2 =>
            dsimp only
            cases r2 with
            | nil =>
              dsimp only
              cases h01 : (Nat.blt a0 nid && Nat.blt a1 nid) with
              | false => rfl
              | true =>
                dsimp only
                rw [ih a0 (Nat.lt_trans
                      ((nat_blt_iff a0 nid).1 (bool_and_left h01)) hBnd),
                    ih a1 (Nat.lt_trans
                      ((nat_blt_iff a1 nid).1 (bool_and_right h01)) hBnd)]
            | cons a2 r3 =>
              dsimp only
              cases r3 with
              | cons _ _ => rfl
              | nil =>
                dsimp only
                cases h012 :
                  (Nat.blt a0 nid && Nat.blt a1 nid && Nat.blt a2 nid) with
                | false => rfl
                | true =>
                  have h01 := bool_and_left h012
                  dsimp only
                  rw [ih a0 (Nat.lt_trans
                        ((nat_blt_iff a0 nid).1 (bool_and_left h01)) hBnd),
                      ih a1 (Nat.lt_trans
                        ((nat_blt_iff a1 nid).1 (bool_and_right h01)) hBnd),
                      ih a2 (Nat.lt_trans
                        ((nat_blt_iff a2 nid).1 (bool_and_right h012)) hBnd)])

theorem evalCoreNode_prefix_eq (env : Nat → Nat) (a1 a2 : IdxTrie CoreNode)
    {bound nid : Nat}
    (hAgree : ∀ k, k < bound → idxTrieGet a1 k = idxTrieGet a2 k)
    (hLt : nid < bound) :
    evalCoreNode env a1 nid = evalCoreNode env a2 nid :=
  evalCoreNodeFuel_prefix_eq env a1 a2 hAgree (nid + 1) nid hLt

/-- Fuel-bounded `IdxTrie` map (`0` `._unsafe_rec`, depth `16` via `fuel = 17`).
-/
@[expose] def mapIdxTrieFuel {α β : Type} (f : α → β) (fuel0 : Nat) :
    IdxTrie α → IdxTrie β :=
  @Nat.rec (fun _ => IdxTrie α → IdxTrie β)
    (fun _ => .leaf)
    (fun _ ih t =>
      match t with
      | .leaf => .leaf
      | .node l v r => .node (ih l) (Option.map f v) (ih r))
    fuel0

private theorem mapIdxTrieFuel_step {α β : Type} (f : α → β) (fuel : Nat)
    (t : IdxTrie α) :
    mapIdxTrieFuel f (fuel + 1) t =
      match t with
      | .leaf => .leaf
      | .node l v r =>
        .node (mapIdxTrieFuel f fuel l) (Option.map f v)
          (mapIdxTrieFuel f fuel r) :=
  rfl

private theorem rawTreeGetFuel_mapIdxTrieFuel {α β : Type} (f : α → β) :
    ∀ (fuel : Nat) (t : IdxTrie α) (p : Pos),
      rawTreeGetFuel fuel (mapIdxTrieFuel f fuel t) p =
        Option.map f (rawTreeGetFuel fuel t p)
  | 0, _, _ => rfl
  | fuel' + 1, t, p => by
    rw [mapIdxTrieFuel_step]
    cases t with
    | leaf => rfl
    | node l v r =>
      cases p with
      | xH => rfl
      | xO p' => exact rawTreeGetFuel_mapIdxTrieFuel f fuel' l p'
      | xI p' => exact rawTreeGetFuel_mapIdxTrieFuel f fuel' r p'

/-- Embed a `TreeCert` `IdxTrie DagNode` identically into an `IdxTrie CoreNode`
at width `64`. -/
@[expose] def coreArenaOfDagArena (arena : IdxTrie DagNode) : IdxTrie CoreNode :=
  mapIdxTrieFuel CoreNode.ofDagNode 17 arena

theorem idxTrieGet_coreArenaOfDagArena (arena : IdxTrie DagNode) (nid : Nat) :
    idxTrieGet (coreArenaOfDagArena arena) nid =
      Option.map CoreNode.ofDagNode (idxTrieGet arena nid) :=
  rawTreeGetFuel_mapIdxTrieFuel CoreNode.ofDagNode 17 arena (idxToPos16 nid)

private theorem evalCoreOp_ofSsaOp_arity3 (env : Nat → Nat) (op : SsaOp)
    (x y z : ValOutcome Nat) :
    evalCoreOp env (CoreOp.ofSsaOp op) [x, y, z] = .poison := by
  cases op <;> rfl

private theorem evalCoreNodeFuel_of_treeArena (env : Nat → Nat)
    (arena : IdxTrie DagNode) :
    ∀ (fuel nid : Nat),
      evalCoreNodeFuel env (coreArenaOfDagArena arena) fuel nid =
        ValOutcome.ofPoisonOr (evalTreeNodeFuel env arena fuel nid)
  | 0, _ => rfl
  | fuel' + 1, nid => by
    rw [evalCoreNodeFuel_step, evalTreeNodeFuel_step,
        idxTrieGet_coreArenaOfDagArena]
    cases idxTrieGet arena nid with
    | none => rfl
    | some d =>
      dsimp only [Option.map, CoreNode.ofDagNode]
      cases d.args with
      | nil => exact evalCoreOp_ofSsaOp env d.op []
      | cons a0 r1 =>
        dsimp only
        cases r1 with
        | nil =>
          dsimp only
          cases Nat.blt a0 nid with
          | false => rfl
          | true =>
            dsimp only
            rw [evalCoreNodeFuel_of_treeArena env arena fuel' a0]
            exact evalCoreOp_ofSsaOp env d.op
              [evalTreeNodeFuel env arena fuel' a0]
        | cons a1 r2 =>
          dsimp only
          cases r2 with
          | nil =>
            dsimp only
            cases Nat.blt a0 nid && Nat.blt a1 nid with
            | false => rfl
            | true =>
              dsimp only
              rw [evalCoreNodeFuel_of_treeArena env arena fuel' a0,
                  evalCoreNodeFuel_of_treeArena env arena fuel' a1]
              exact evalCoreOp_ofSsaOp env d.op
                [evalTreeNodeFuel env arena fuel' a0,
                 evalTreeNodeFuel env arena fuel' a1]
          | cons a2 r3 =>
            dsimp only
            cases r3 with
            | cons _ _ => rfl
            | nil =>
              dsimp only
              cases Nat.blt a0 nid && Nat.blt a1 nid && Nat.blt a2 nid with
              | false => rfl
              | true =>
                exact evalCoreOp_ofSsaOp_arity3 env d.op _ _ _

/-- Exact embedding theorem connecting `evalCoreNode` over
`coreArenaOfDagArena` to `TreeCert`'s `evalTreeNode`. -/
theorem evalCoreNode_of_treeArena (env : Nat → Nat) (arena : IdxTrie DagNode)
    (nid : Nat) :
    evalCoreNode env (coreArenaOfDagArena arena) nid =
      ValOutcome.ofPoisonOr (evalTreeNode env arena nid) :=
  evalCoreNodeFuel_of_treeArena env arena (nid + 1) nid

/-! ### Composable `CoreNode` Matchers -/

@[expose] def getCoreLitVal (arena : IdxTrie CoreNode) (nid expW : Nat) :
    Option Nat :=
  match idxTrieGet arena nid with
  | none => none
  | some d =>
    match d.args with
    | .cons _ _ => none
    | .nil =>
      match OpTag.beq d.op.tag (.ctrl .lit) && Nat.beq d.op.width expW with
      | true => some d.op.imm0
      | false => none

@[expose] def getCoreLitAnyW (arena : IdxTrie CoreNode) (nid : Nat) :
    Option (Nat × Nat) :=
  match idxTrieGet arena nid with
  | none => none
  | some d =>
    match d.args with
    | .cons _ _ => none
    | .nil =>
      match OpTag.beq d.op.tag (.ctrl .lit) with
      | true => some (d.op.width, d.op.imm0)
      | false => none

@[expose] def getCoreUnOp (arena : IdxTrie CoreNode) (nid : Nat) :
    Option (CoreOp × Nat) :=
  match idxTrieGet arena nid with
  | none => none
  | some d =>
    match d.args with
    | .nil => none
    | .cons a0 r1 =>
      match r1 with
      | .cons _ _ => none
      | .nil =>
        match Nat.blt a0 nid with
        | true => some (d.op, a0)
        | false => none

@[expose] def getCoreBinOp (arena : IdxTrie CoreNode) (nid : Nat) :
    Option (CoreOp × Nat × Nat) :=
  match idxTrieGet arena nid with
  | none => none
  | some d =>
    match d.args with
    | .nil => none
    | .cons a0 r1 =>
      match r1 with
      | .nil => none
      | .cons a1 r2 =>
        match r2 with
        | .cons _ _ => none
        | .nil =>
          match Nat.blt a0 nid && Nat.blt a1 nid with
          | true => some (d.op, a0, a1)
          | false => none

@[expose] def getCoreTerOp (arena : IdxTrie CoreNode) (nid : Nat) :
    Option (CoreOp × Nat × Nat × Nat) :=
  match idxTrieGet arena nid with
  | none => none
  | some d =>
    match d.args with
    | .nil => none
    | .cons a0 r1 =>
      match r1 with
      | .nil => none
      | .cons a1 r2 =>
        match r2 with
        | .nil => none
        | .cons a2 r3 =>
          match r3 with
          | .cons _ _ => none
          | .nil =>
            match Nat.blt a0 nid && Nat.blt a1 nid && Nat.blt a2 nid with
            | true => some (d.op, a0, a1, a2)
            | false => none

theorem getCoreLitVal_eval (env : Nat → Nat) (arena : IdxTrie CoreNode)
    {nid expW v : Nat} (h : getCoreLitVal arena nid expW = some v) :
    evalCoreNode env arena nid = .ok (wordW expW v) := by
  dsimp only [getCoreLitVal] at h
  cases hG : idxTrieGet arena nid with
  | none => rw [hG] at h; nomatch h
  | some d =>
    rw [hG] at h
    dsimp only [evalCoreNode]; rw [evalCoreNodeFuel_step, hG]
    cases d with
    | mk dOp dArgs =>
      cases dArgs with
      | cons _ _ => nomatch h
      | nil =>
        dsimp only at h
        cases hC :
          (OpTag.beq dOp.tag (.ctrl .lit) && Nat.beq dOp.width expW) with
        | false => rw [hC] at h; nomatch h
        | true =>
          rw [hC] at h
          injection h with hV
          have hT := opTag_eq_of_beq (bool_and_left hC)
          have hW := nat_eq_of_beq (bool_and_right hC)
          dsimp only [evalCoreOp]
          rw [hT]
          dsimp only [withArg0]
          rw [hW, hV]

theorem getCoreUnOp_eval (env : Nat → Nat) (arena : IdxTrie CoreNode)
    {nid a0 : Nat} {op : CoreOp}
    (h : getCoreUnOp arena nid = some (op, a0)) :
    evalCoreNode env arena nid =
      evalCoreOp env op [evalCoreNode env arena a0] := by
  dsimp only [getCoreUnOp] at h
  cases hG : idxTrieGet arena nid with
  | none => rw [hG] at h; nomatch h
  | some d =>
    rw [hG] at h
    dsimp only [evalCoreNode]; rw [evalCoreNodeFuel_step, hG]
    cases d with
    | mk dOp dArgs =>
      cases dArgs with
      | nil => nomatch h
      | cons c0 rest =>
        cases rest with
        | cons _ _ => nomatch h
        | nil =>
          dsimp only at h
          dsimp only
          cases hLt : Nat.blt c0 nid with
          | false => rw [hLt] at h; nomatch h
          | true =>
            rw [hLt] at h; injection h with hp; injection hp with hOp hC0
            dsimp only; rw [hOp, hC0]
            have ha0 : a0 < nid := by
              rw [← hC0]; exact (nat_blt_iff c0 nid).1 hLt
            rw [evalCoreNodeFuel_irrel env arena nid (a0 + 1) a0 ha0
                  (Nat.lt_succ_self a0)]

theorem getCoreBinOp_eval (env : Nat → Nat) (arena : IdxTrie CoreNode)
    {nid a0 a1 : Nat} {op : CoreOp}
    (h : getCoreBinOp arena nid = some (op, a0, a1)) :
    evalCoreNode env arena nid =
      evalCoreOp env op [evalCoreNode env arena a0, evalCoreNode env arena a1] := by
  dsimp only [getCoreBinOp] at h
  cases hG : idxTrieGet arena nid with
  | none => rw [hG] at h; nomatch h
  | some d =>
    rw [hG] at h
    dsimp only [evalCoreNode]; rw [evalCoreNodeFuel_step, hG]
    cases d with
    | mk dOp dArgs =>
      cases dArgs with
      | nil => nomatch h
      | cons c0 r1 =>
        cases r1 with
        | nil => nomatch h
        | cons c1 r2 =>
          cases r2 with
          | cons _ _ => nomatch h
          | nil =>
            dsimp only at h
            dsimp only
            cases hLt : (Nat.blt c0 nid && Nat.blt c1 nid) with
            | false => rw [hLt] at h; nomatch h
            | true =>
              rw [hLt] at h; injection h with hp; injection hp with hOp hPair
              injection hPair with hC0 hC1
              dsimp only; rw [hOp, hC0, hC1]
              have ha0 : a0 < nid := by
                rw [← hC0]; exact (nat_blt_iff c0 nid).1 (bool_and_left hLt)
              have ha1 : a1 < nid := by
                rw [← hC1]; exact (nat_blt_iff c1 nid).1 (bool_and_right hLt)
              rw [evalCoreNodeFuel_irrel env arena nid (a0 + 1) a0 ha0
                    (Nat.lt_succ_self a0),
                  evalCoreNodeFuel_irrel env arena nid (a1 + 1) a1 ha1
                    (Nat.lt_succ_self a1)]

theorem getCoreTerOp_eval (env : Nat → Nat) (arena : IdxTrie CoreNode)
    {nid a0 a1 a2 : Nat} {op : CoreOp}
    (h : getCoreTerOp arena nid = some (op, a0, a1, a2)) :
    evalCoreNode env arena nid =
      evalCoreOp env op
        [evalCoreNode env arena a0,
         evalCoreNode env arena a1,
         evalCoreNode env arena a2] := by
  dsimp only [getCoreTerOp] at h
  cases hG : idxTrieGet arena nid with
  | none => rw [hG] at h; nomatch h
  | some d =>
    rw [hG] at h
    dsimp only [evalCoreNode]; rw [evalCoreNodeFuel_step, hG]
    cases d with
    | mk dOp dArgs =>
      cases dArgs with
      | nil => nomatch h
      | cons c0 r1 =>
        cases r1 with
        | nil => nomatch h
        | cons c1 r2 =>
          cases r2 with
          | nil => nomatch h
          | cons c2 r3 =>
            cases r3 with
            | cons _ _ => nomatch h
            | nil =>
              dsimp only at h
              dsimp only
              cases hLt :
                (Nat.blt c0 nid && Nat.blt c1 nid && Nat.blt c2 nid) with
              | false => rw [hLt] at h; nomatch h
              | true =>
                rw [hLt] at h; injection h with hp; injection hp with hOp h1
                injection h1 with hC0 h2; injection h2 with hC1 hC2
                dsimp only; rw [hOp, hC0, hC1, hC2]
                have h01 := bool_and_left hLt
                have ha0 : a0 < nid := by
                  rw [← hC0]; exact (nat_blt_iff c0 nid).1 (bool_and_left h01)
                have ha1 : a1 < nid := by
                  rw [← hC1]; exact (nat_blt_iff c1 nid).1 (bool_and_right h01)
                have ha2 : a2 < nid := by
                  rw [← hC2]; exact (nat_blt_iff c2 nid).1 (bool_and_right hLt)
                rw [evalCoreNodeFuel_irrel env arena nid (a0 + 1) a0 ha0
                      (Nat.lt_succ_self a0),
                    evalCoreNodeFuel_irrel env arena nid (a1 + 1) a1 ha1
                      (Nat.lt_succ_self a1),
                    evalCoreNodeFuel_irrel env arena nid (a2 + 1) a2 ha2
                      (Nat.lt_succ_self a2)]

@[expose] def checkNodeWidth (arena : IdxTrie CoreNode) (nid expW : Nat) : Bool :=
  match idxTrieGet arena nid with
  | none => false
  | some d => Nat.beq d.op.width expW

theorem checkNodeWidth_sound {arena : IdxTrie CoreNode} {nid expW : Nat}
    (h : checkNodeWidth arena nid expW = true) :
    coreNodeWidth arena nid = expW := by
  dsimp only [checkNodeWidth] at h
  dsimp only [coreNodeWidth]
  cases hG : idxTrieGet arena nid with
  | none => rw [hG] at h; nomatch h
  | some d => rw [hG] at h; exact nat_eq_of_beq h

@[expose] def checkCoreLit (arena : IdxTrie CoreNode) (nid expW v : Nat) :
    Bool :=
  match getCoreLitVal arena nid expW with
  | none => false
  | some imm => Nat.beq imm v

@[expose] def checkCoreUn1 (arena : IdxTrie CoreNode) (nid : Nat)
    (expOp : CoreOp) (x0 : Nat) : Bool :=
  match getCoreUnOp arena nid with
  | none => false
  | some (op, a0) => CoreOp.beq op expOp && Nat.beq a0 x0

@[expose] def checkCoreBin1 (arena : IdxTrie CoreNode) (nid : Nat)
    (expOp : CoreOp) (x0 x1 : Nat) : Bool :=
  match getCoreBinOp arena nid with
  | none => false
  | some (op, a0, a1) =>
    CoreOp.beq op expOp && Nat.beq a0 x0 && Nat.beq a1 x1

@[expose] def checkCoreTer1 (arena : IdxTrie CoreNode) (nid : Nat)
    (expOp : CoreOp) (x0 x1 x2 : Nat) : Bool :=
  match getCoreTerOp arena nid with
  | none => false
  | some (op, a0, a1, a2) =>
    CoreOp.beq op expOp &&
    Nat.beq a0 x0 && Nat.beq a1 x1 && Nat.beq a2 x2

theorem checkCoreLit_eval (env : Nat → Nat) (arena : IdxTrie CoreNode)
    {nid expW v : Nat} (h : checkCoreLit arena nid expW v = true) :
    evalCoreNode env arena nid = .ok (wordW expW v) := by
  dsimp only [checkCoreLit] at h
  cases hL : getCoreLitVal arena nid expW with
  | none => rw [hL] at h; nomatch h
  | some imm =>
    rw [hL] at h
    rw [getCoreLitVal_eval env arena hL, nat_eq_of_beq h]

theorem checkCoreUn1_eval (env : Nat → Nat) (arena : IdxTrie CoreNode)
    {nid x0 : Nat} {expOp : CoreOp}
    (h : checkCoreUn1 arena nid expOp x0 = true) :
    evalCoreNode env arena nid =
      evalCoreOp env expOp [evalCoreNode env arena x0] := by
  dsimp only [checkCoreUn1] at h
  cases hU : getCoreUnOp arena nid with
  | none => rw [hU] at h; nomatch h
  | some p =>
    cases p with
    | mk op a0 =>
      rw [hU] at h
      rw [getCoreUnOp_eval env arena hU,
          coreOp_eq_of_beq (bool_and_left h),
          nat_eq_of_beq (bool_and_right h)]

theorem checkCoreBin1_eval (env : Nat → Nat) (arena : IdxTrie CoreNode)
    {nid x0 x1 : Nat} {expOp : CoreOp}
    (h : checkCoreBin1 arena nid expOp x0 x1 = true) :
    evalCoreNode env arena nid =
      evalCoreOp env expOp
        [evalCoreNode env arena x0, evalCoreNode env arena x1] := by
  dsimp only [checkCoreBin1] at h
  cases hB : getCoreBinOp arena nid with
  | none => rw [hB] at h; nomatch h
  | some p =>
    cases p with
    | mk op aa =>
      cases aa with
      | mk a0 a1 =>
        rw [hB] at h
        have c1 := bool_and_left h
        rw [getCoreBinOp_eval env arena hB,
            coreOp_eq_of_beq (bool_and_left c1),
            nat_eq_of_beq (bool_and_right c1),
            nat_eq_of_beq (bool_and_right h)]

theorem checkCoreTer1_eval (env : Nat → Nat) (arena : IdxTrie CoreNode)
    {nid x0 x1 x2 : Nat} {expOp : CoreOp}
    (h : checkCoreTer1 arena nid expOp x0 x1 x2 = true) :
    evalCoreNode env arena nid =
      evalCoreOp env expOp
        [evalCoreNode env arena x0,
         evalCoreNode env arena x1,
         evalCoreNode env arena x2] := by
  dsimp only [checkCoreTer1] at h
  cases hT : getCoreTerOp arena nid with
  | none => rw [hT] at h; nomatch h
  | some p =>
    cases p with
    | mk op aa =>
      cases aa with
      | mk a0 aa1 =>
        cases aa1 with
        | mk a1 a2 =>
          rw [hT] at h
          have c2 := bool_and_left h
          have c1 := bool_and_left c2
          rw [getCoreTerOp_eval env arena hT,
              coreOp_eq_of_beq (bool_and_left c1),
              nat_eq_of_beq (bool_and_right c1),
              nat_eq_of_beq (bool_and_right c2),
              nat_eq_of_beq (bool_and_right h)]

/-! ## 2. Width-Parameterized Context Facts (`CoreFact`) & Safe-Node Trie -/

/-- Width-parameterized context fact proven at block/dominator entry. -/
inductive CoreFact where
  | ltPow2 (nid exp : Nat)
  | ltConst (nid bound : Nat)
  | geConst (nid bound : Nat)
  | nonzero (nid : Nat)
  | addNoOverflow (w lid rid : Nat)
  | subNoUnderflow (lid rid : Nat)
  | mulNoOverflow (w lid rid : Nat)

/-- Embed a 64-bit `Anneal.Backend.CtxFact` identically into `CoreFact`. -/
@[expose] def CoreFact.ofCtxFact64 : CtxFact → CoreFact
  | .ltPow2 nid exp => .ltPow2 nid exp
  | .addNoOverflow lid rid => .addNoOverflow 64 lid rid
  | .subNoUnderflow lid rid => .subNoUnderflow lid rid

@[expose] def CoreFact.tag : CoreFact → Nat
  | .ltPow2 _ _ => 0
  | .geConst _ _ => 1
  | .nonzero _ => 2
  | .addNoOverflow _ _ _ => 3
  | .subNoUnderflow _ _ => 4
  | .mulNoOverflow _ _ _ => 5
  | .ltConst _ _ => 6

@[expose] def CoreFact.arg0 : CoreFact → Nat
  | .ltPow2 a _ => a
  | .ltConst a _ => a
  | .geConst a _ => a
  | .nonzero a => a
  | .addNoOverflow a _ _ => a
  | .subNoUnderflow a _ => a
  | .mulNoOverflow a _ _ => a

@[expose] def CoreFact.arg1 : CoreFact → Nat
  | .ltPow2 _ b => b
  | .ltConst _ b => b
  | .geConst _ b => b
  | .nonzero _ => 0
  | .addNoOverflow _ b _ => b
  | .subNoUnderflow _ b => b
  | .mulNoOverflow _ b _ => b

@[expose] def CoreFact.arg2 : CoreFact → Nat
  | .ltPow2 _ _ => 0
  | .ltConst _ _ => 0
  | .geConst _ _ => 0
  | .nonzero _ => 0
  | .addNoOverflow _ _ c => c
  | .subNoUnderflow _ _ => 0
  | .mulNoOverflow _ _ c => c

@[expose] def CoreFact.beq (a b : CoreFact) : Bool :=
  Nat.beq a.tag b.tag && Nat.beq a.arg0 b.arg0 &&
  Nat.beq a.arg1 b.arg1 && Nat.beq a.arg2 b.arg2

theorem coreFact_beq_refl (f : CoreFact) : CoreFact.beq f f = true := by
  cases f with
  | nonzero a =>
    dsimp only [CoreFact.beq, CoreFact.tag, CoreFact.arg0, CoreFact.arg1,
      CoreFact.arg2]
    rw [nat_beq_refl a]; rfl
  | ltPow2 a b =>
    dsimp only [CoreFact.beq, CoreFact.tag, CoreFact.arg0, CoreFact.arg1,
      CoreFact.arg2]
    rw [nat_beq_refl a, nat_beq_refl b]; rfl
  | ltConst a b =>
    dsimp only [CoreFact.beq, CoreFact.tag, CoreFact.arg0, CoreFact.arg1,
      CoreFact.arg2]
    rw [nat_beq_refl a, nat_beq_refl b]; rfl
  | geConst a b =>
    dsimp only [CoreFact.beq, CoreFact.tag, CoreFact.arg0, CoreFact.arg1,
      CoreFact.arg2]
    rw [nat_beq_refl a, nat_beq_refl b]; rfl
  | subNoUnderflow a b =>
    dsimp only [CoreFact.beq, CoreFact.tag, CoreFact.arg0, CoreFact.arg1,
      CoreFact.arg2]
    rw [nat_beq_refl a, nat_beq_refl b]; rfl
  | addNoOverflow a b c =>
    dsimp only [CoreFact.beq, CoreFact.tag, CoreFact.arg0, CoreFact.arg1,
      CoreFact.arg2]
    rw [nat_beq_refl a, nat_beq_refl b, nat_beq_refl c]; rfl
  | mulNoOverflow a b c =>
    dsimp only [CoreFact.beq, CoreFact.tag, CoreFact.arg0, CoreFact.arg1,
      CoreFact.arg2]
    rw [nat_beq_refl a, nat_beq_refl b, nat_beq_refl c]; rfl

theorem coreFact_eq_of_beq {a b : CoreFact} (h : CoreFact.beq a b = true) :
    a = b := by
  have h2 := bool_and_right h
  have c2 := bool_and_left h
  have h1 := bool_and_right c2
  have c1 := bool_and_left c2
  have h0 := bool_and_right c1
  have hTag := nat_eq_of_beq (bool_and_left c1)
  have hA0 := nat_eq_of_beq h0
  have hA1 := nat_eq_of_beq h1
  have hA2 := nat_eq_of_beq h2
  cases a with
  | ltPow2 _ _ =>
    cases b with
    | ltPow2 _ _ =>
      dsimp only [CoreFact.arg0] at hA0; dsimp only [CoreFact.arg1] at hA1
      rw [hA0, hA1]
    | ltConst _ _ => cases hTag
    | geConst _ _ => cases hTag
    | nonzero _ => cases hTag
    | addNoOverflow _ _ _ => cases hTag
    | subNoUnderflow _ _ => cases hTag
    | mulNoOverflow _ _ _ => cases hTag
  | ltConst _ _ =>
    cases b with
    | ltPow2 _ _ => cases hTag
    | ltConst _ _ =>
      dsimp only [CoreFact.arg0] at hA0; dsimp only [CoreFact.arg1] at hA1
      rw [hA0, hA1]
    | geConst _ _ => cases hTag
    | nonzero _ => cases hTag
    | addNoOverflow _ _ _ => cases hTag
    | subNoUnderflow _ _ => cases hTag
    | mulNoOverflow _ _ _ => cases hTag
  | geConst _ _ =>
    cases b with
    | ltPow2 _ _ => cases hTag
    | ltConst _ _ => cases hTag
    | geConst _ _ =>
      dsimp only [CoreFact.arg0] at hA0; dsimp only [CoreFact.arg1] at hA1
      rw [hA0, hA1]
    | nonzero _ => cases hTag
    | addNoOverflow _ _ _ => cases hTag
    | subNoUnderflow _ _ => cases hTag
    | mulNoOverflow _ _ _ => cases hTag
  | nonzero _ =>
    cases b with
    | ltPow2 _ _ => cases hTag
    | ltConst _ _ => cases hTag
    | geConst _ _ => cases hTag
    | nonzero _ =>
      dsimp only [CoreFact.arg0] at hA0; rw [hA0]
    | addNoOverflow _ _ _ => cases hTag
    | subNoUnderflow _ _ => cases hTag
    | mulNoOverflow _ _ _ => cases hTag
  | addNoOverflow _ _ _ =>
    cases b with
    | ltPow2 _ _ => cases hTag
    | ltConst _ _ => cases hTag
    | geConst _ _ => cases hTag
    | nonzero _ => cases hTag
    | addNoOverflow _ _ _ =>
      dsimp only [CoreFact.arg0] at hA0; dsimp only [CoreFact.arg1] at hA1
      dsimp only [CoreFact.arg2] at hA2
      rw [hA0, hA1, hA2]
    | subNoUnderflow _ _ => cases hTag
    | mulNoOverflow _ _ _ => cases hTag
  | subNoUnderflow _ _ =>
    cases b with
    | ltPow2 _ _ => cases hTag
    | ltConst _ _ => cases hTag
    | geConst _ _ => cases hTag
    | nonzero _ => cases hTag
    | addNoOverflow _ _ _ => cases hTag
    | subNoUnderflow _ _ =>
      dsimp only [CoreFact.arg0] at hA0; dsimp only [CoreFact.arg1] at hA1
      rw [hA0, hA1]
    | mulNoOverflow _ _ _ => cases hTag
  | mulNoOverflow _ _ _ =>
    cases b with
    | ltPow2 _ _ => cases hTag
    | ltConst _ _ => cases hTag
    | geConst _ _ => cases hTag
    | nonzero _ => cases hTag
    | addNoOverflow _ _ _ => cases hTag
    | subNoUnderflow _ _ => cases hTag
    | mulNoOverflow _ _ _ =>
      dsimp only [CoreFact.arg0] at hA0; dsimp only [CoreFact.arg1] at hA1
      dsimp only [CoreFact.arg2] at hA2
      rw [hA0, hA1, hA2]

/-- Semantic satisfaction of a `CoreFact` at environment `env` in `arena`. -/
@[expose] def CoreFactHolds (env : Nat → Nat) (arena : IdxTrie CoreNode) :
    CoreFact → Prop
  | .ltPow2 nid exp =>
    ∀ v, evalCoreNode env arena nid = .ok v → v < pow2W exp
  | .ltConst nid bound =>
    ∀ v, evalCoreNode env arena nid = .ok v → v < bound
  | .geConst nid bound =>
    ∀ v, evalCoreNode env arena nid = .ok v → bound ≤ v
  | .nonzero nid =>
    ∀ v, evalCoreNode env arena nid = .ok v → 0 < v
  | .addNoOverflow w lid rid =>
    ∀ a b, evalCoreNode env arena lid = .ok a →
      evalCoreNode env arena rid = .ok b → a + b < pow2W w
  | .subNoUnderflow lid rid =>
    ∀ a b, evalCoreNode env arena lid = .ok a →
      evalCoreNode env arena rid = .ok b → b ≤ a
  | .mulNoOverflow w lid rid =>
    ∀ a b, evalCoreNode env arena lid = .ok a →
      evalCoreNode env arena rid = .ok b → a * b < pow2W w

/-- Satisfaction of every `CoreFact` stored in `ctx : IdxTrie CoreFact`. -/
@[expose] def CoreCtxTrieHolds (env : Nat → Nat) (arena : IdxTrie CoreNode)
    (ctx : IdxTrie CoreFact) : Prop :=
  ∀ p f, rawTreeGetFuel 17 ctx p = some f → CoreFactHolds env arena f

theorem coreCtxLeaf_holds (env : Nat → Nat) (arena : IdxTrie CoreNode) :
    CoreCtxTrieHolds env arena .leaf :=
  fun p _ h => by rw [rawTreeGetFuel_leaf 17 p] at h; nomatch h

/-- `CandidateFact` generalization carrying `TrustTier` and `CoreFact`. -/
structure CoreCandidateFact where
  tier : TrustTier
  fact : CoreFact

/-- Filter `CoreCandidateFact`s keeping only `TrustTier.proven`. -/
@[expose] noncomputable def extractCoreProvenFacts (cs : List CoreCandidateFact) :
    List CoreFact :=
  List.foldr
    (fun c acc =>
      match c.tier with
      | .proven => c.fact :: acc
      | .fuzz => acc
      | .sorryStub => acc)
    [] cs

@[expose] def AllCoreFactsHold (env : Nat → Nat) (arena : IdxTrie CoreNode)
    (fs : List CoreFact) : Prop :=
  List.foldr (fun f ih => CoreFactHolds env arena f ∧ ih) True fs

@[expose] def checkCoreFactBounded (bound : Nat) : CoreFact → Bool
  | .ltPow2 nid _ => Nat.blt nid bound
  | .ltConst nid _ => Nat.blt nid bound
  | .geConst nid _ => Nat.blt nid bound
  | .nonzero nid => Nat.blt nid bound
  | .addNoOverflow _ lid rid => Nat.blt lid bound && Nat.blt rid bound
  | .subNoUnderflow lid rid => Nat.blt lid bound && Nat.blt rid bound
  | .mulNoOverflow _ lid rid => Nat.blt lid bound && Nat.blt rid bound

@[expose] noncomputable def checkAllCoreFactsBounded (bound : Nat) (cs : List CoreFact) :
    Bool :=
  List.foldr (fun f acc => checkCoreFactBounded bound f && acc) true cs

@[expose] noncomputable def buildCoreCtxTrieAux (cs0 : List CoreFact) (idx0 : Nat)
    (t0 : IdxTrie CoreFact) : IdxTrie CoreFact :=
  List.foldr (fun f ih idx t => ih (idx + 1) (idxTrieSet t idx f))
    (fun _ t => t) cs0 idx0 t0

@[expose] noncomputable def buildCoreCtxTrie (cs : List CoreFact) : IdxTrie CoreFact :=
  buildCoreCtxTrieAux cs 0 .leaf

theorem coreFactHolds_agree (env : Nat → Nat) (a1 a2 : IdxTrie CoreNode)
    {bound : Nat}
    (hAgree : ∀ k, k < bound → idxTrieGet a1 k = idxTrieGet a2 k) :
    ∀ {f : CoreFact},
      checkCoreFactBounded bound f = true →
      CoreFactHolds env a1 f →
      CoreFactHolds env a2 f
  | .ltPow2 nid _, hB, hH => by
    intro v hv
    rw [← evalCoreNode_prefix_eq env a1 a2 hAgree ((nat_blt_iff nid bound).1 hB)]
      at hv
    exact hH v hv
  | .ltConst nid _, hB, hH => by
    intro v hv
    rw [← evalCoreNode_prefix_eq env a1 a2 hAgree ((nat_blt_iff nid bound).1 hB)]
      at hv
    exact hH v hv
  | .geConst nid _, hB, hH => by
    intro v hv
    rw [← evalCoreNode_prefix_eq env a1 a2 hAgree ((nat_blt_iff nid bound).1 hB)]
      at hv
    exact hH v hv
  | .nonzero nid, hB, hH => by
    intro v hv
    rw [← evalCoreNode_prefix_eq env a1 a2 hAgree ((nat_blt_iff nid bound).1 hB)]
      at hv
    exact hH v hv
  | .addNoOverflow _ lid rid, hB, hH => by
    intro a b ha hb
    rw [← evalCoreNode_prefix_eq env a1 a2 hAgree
          ((nat_blt_iff lid bound).1 (bool_and_left hB))] at ha
    rw [← evalCoreNode_prefix_eq env a1 a2 hAgree
          ((nat_blt_iff rid bound).1 (bool_and_right hB))] at hb
    exact hH a b ha hb
  | .subNoUnderflow lid rid, hB, hH => by
    intro a b ha hb
    rw [← evalCoreNode_prefix_eq env a1 a2 hAgree
          ((nat_blt_iff lid bound).1 (bool_and_left hB))] at ha
    rw [← evalCoreNode_prefix_eq env a1 a2 hAgree
          ((nat_blt_iff rid bound).1 (bool_and_right hB))] at hb
    exact hH a b ha hb
  | .mulNoOverflow _ lid rid, hB, hH => by
    intro a b ha hb
    rw [← evalCoreNode_prefix_eq env a1 a2 hAgree
          ((nat_blt_iff lid bound).1 (bool_and_left hB))] at ha
    rw [← evalCoreNode_prefix_eq env a1 a2 hAgree
          ((nat_blt_iff rid bound).1 (bool_and_right hB))] at hb
    exact hH a b ha hb

theorem allCoreFactsHold_agree (env : Nat → Nat) (a1 a2 : IdxTrie CoreNode)
    {bound : Nat}
    (hAgree : ∀ k, k < bound → idxTrieGet a1 k = idxTrieGet a2 k) :
    ∀ (cs : List CoreFact),
      checkAllCoreFactsBounded bound cs = true →
      AllCoreFactsHold env a1 cs →
      AllCoreFactsHold env a2 cs
  | [], _, _ => True.intro
  | _ :: fs, hB, hAll =>
    ⟨coreFactHolds_agree env a1 a2 hAgree (bool_and_left hB) hAll.1,
     allCoreFactsHold_agree env a1 a2 hAgree fs (bool_and_right hB) hAll.2⟩

theorem buildCoreCtxTrieAux_holds (env : Nat → Nat) (arena : IdxTrie CoreNode) :
    ∀ (cs : List CoreFact) (idx : Nat) (t : IdxTrie CoreFact),
      AllCoreFactsHold env arena cs →
      CoreCtxTrieHolds env arena t →
      CoreCtxTrieHolds env arena (buildCoreCtxTrieAux cs idx t)
  | [], _, _, _, hT => hT
  | f :: fs, idx, t, hAll, hT => by
    have hT' : CoreCtxTrieHolds env arena (idxTrieSet t idx f) :=
      fun p c hGet => by
        cases rawTreeGetFuel_set_cases 17 t (idxToPos16 idx) p f c hGet with
        | inl hEq => rw [hEq]; exact hAll.1
        | inr hOld => exact hT p c hOld
    exact buildCoreCtxTrieAux_holds env arena fs (idx + 1)
      (idxTrieSet t idx f) hAll.2 hT'

/-- Soundness invariant on the `O(log N)` safe-node trie (`IdxTrie Nat`): every
entry `some nid` guarantees node `nid` evaluates without `.trap` or
`.immediateUB` (using `some nid` avoids any `idxToPos16` hash collision
assumption). -/
@[expose] def SafeTrieHolds (env : Nat → Nat) (arena : IdxTrie CoreNode)
    (safe : IdxTrie Nat) : Prop :=
  ∀ p nid, rawTreeGetFuel 17 safe p = some nid →
    (evalCoreNode env arena nid).NoTrapOrUB

theorem safeLeaf_holds (env : Nat → Nat) (arena : IdxTrie CoreNode) :
    SafeTrieHolds env arena .leaf := by
  intro p _ h
  rw [rawTreeGetFuel_leaf 17 p] at h
  nomatch h

theorem safeIdx_of_trie {env : Nat → Nat} {arena : IdxTrie CoreNode}
    {safe : IdxTrie Nat} (hS : SafeTrieHolds env arena safe) {nid : Nat}
    (hG : idxTrieGet safe nid = some nid) :
    (evalCoreNode env arena nid).NoTrapOrUB :=
  hS (idxToPos16 nid) nid hG

@[expose] def checkSafeSlot (safe : IdxTrie Nat) (nid child : Nat) : Bool :=
  match Nat.blt child nid with
  | false => true
  | true =>
    match idxTrieGet safe child with
    | none => false
    | some stored => Nat.beq stored child

/-- Check in `O(log N)` that node `nid` introduces no trap/UB given `safe`
already holds for its topological children (`a_i < nid`). -/
@[expose] def checkNodeSafeOneStep (arena : IdxTrie CoreNode)
    (safe : IdxTrie Nat) (nid : Nat) : Bool :=
  match idxTrieGet arena nid with
  | none => true
  | some d =>
    d.op.tag.isTrapFree &&
    match d.args with
    | .nil => true
    | .cons a0 r1 =>
      match r1 with
      | .nil => checkSafeSlot safe nid a0
      | .cons a1 r2 =>
        match r2 with
        | .nil => checkSafeSlot safe nid a0 && checkSafeSlot safe nid a1
        | .cons a2 r3 =>
          match r3 with
          | .nil =>
            checkSafeSlot safe nid a0 &&
            checkSafeSlot safe nid a1 &&
            checkSafeSlot safe nid a2
          | .cons _ _ => true

@[expose] def isKnownSafe (arena : IdxTrie CoreNode) (safe : IdxTrie Nat)
    (nid : Nat) : Bool :=
  match idxTrieGet safe nid with
  | some stored =>
    match Nat.beq stored nid with
    | true => true
    | false => checkNodeSafeOneStep arena safe nid
  | none => checkNodeSafeOneStep arena safe nid

theorem checkNodeSafeOneStep_sound (env : Nat → Nat) (arena : IdxTrie CoreNode)
    {safe : IdxTrie Nat} (hS : SafeTrieHolds env arena safe) {nid : Nat}
    (hChk : checkNodeSafeOneStep arena safe nid = true) :
    (evalCoreNode env arena nid).NoTrapOrUB := by
  dsimp only [checkNodeSafeOneStep] at hChk
  dsimp only [evalCoreNode]; rw [evalCoreNodeFuel_step]
  cases hG : idxTrieGet arena nid with
  | none => exact True.intro
  | some d =>
    rw [hG] at hChk
    have hTf := bool_and_left hChk
    have hKids := bool_and_right hChk
    dsimp only
    revert hKids
    cases d.args with
    | nil => intro _; exact evalCoreOp_noTrapOrUB env d.op hTf [] True.intro
    | cons a0 r1 =>
      dsimp only
      cases r1 with
      | nil =>
        dsimp only
        cases hLt0 : Nat.blt a0 nid with
        | false => intro _; exact True.intro
        | true =>
          intro hK0
          dsimp only [checkSafeSlot] at hK0
          rw [hLt0] at hK0
          cases hS0 : idxTrieGet safe a0 with
          | none => rw [hS0] at hK0; nomatch hK0
          | some st0 =>
            rw [hS0] at hK0
            rw [nat_eq_of_beq hK0] at hS0
            have ha0 := safeIdx_of_trie hS hS0
            rw [evalCoreNodeFuel_irrel env arena nid (a0 + 1) a0
                  ((nat_blt_iff a0 nid).1 hLt0) (Nat.lt_succ_self a0)]
            exact evalCoreOp_noTrapOrUB env d.op hTf _ ⟨ha0, True.intro⟩
      | cons a1 r2 =>
        dsimp only
        cases r2 with
        | nil =>
          dsimp only
          cases hLt01 : (Nat.blt a0 nid && Nat.blt a1 nid) with
          | false => intro _; exact True.intro
          | true =>
            intro hK01
            have hLt0 := bool_and_left hLt01
            have hLt1 := bool_and_right hLt01
            have hK0 := bool_and_left hK01
            have hK1 := bool_and_right hK01
            dsimp only [checkSafeSlot] at hK0 hK1
            rw [hLt0] at hK0; rw [hLt1] at hK1
            cases hS0 : idxTrieGet safe a0 with
            | none => rw [hS0] at hK0; nomatch hK0
            | some st0 =>
              rw [hS0] at hK0; rw [nat_eq_of_beq hK0] at hS0
              cases hS1 : idxTrieGet safe a1 with
              | none => rw [hS1] at hK1; nomatch hK1
              | some st1 =>
                rw [hS1] at hK1; rw [nat_eq_of_beq hK1] at hS1
                have ha0 := safeIdx_of_trie hS hS0
                have ha1 := safeIdx_of_trie hS hS1
                rw [evalCoreNodeFuel_irrel env arena nid (a0 + 1) a0
                      ((nat_blt_iff a0 nid).1 hLt0) (Nat.lt_succ_self a0),
                    evalCoreNodeFuel_irrel env arena nid (a1 + 1) a1
                      ((nat_blt_iff a1 nid).1 hLt1) (Nat.lt_succ_self a1)]
                exact evalCoreOp_noTrapOrUB env d.op hTf _
                  ⟨ha0, ha1, True.intro⟩
        | cons a2 r3 =>
          dsimp only
          cases r3 with
          | cons _ _ =>
            intro _
            cases d.op.tag with
            | arith _ => exact True.intro
            | bit b => cases b <;> exact True.intro
            | cmp _ => exact True.intro
            | cast _ => exact True.intro
            | ctrl c => cases c <;> exact True.intro
          | nil =>
            dsimp only
            cases hLt012 :
              (Nat.blt a0 nid && Nat.blt a1 nid && Nat.blt a2 nid) with
            | false => intro _; exact True.intro
            | true =>
              intro hK012
              have hLt01 := bool_and_left hLt012
              have hLt0 := bool_and_left hLt01
              have hLt1 := bool_and_right hLt01
              have hLt2 := bool_and_right hLt012
              have hK01 := bool_and_left hK012
              have hK0 := bool_and_left hK01
              have hK1 := bool_and_right hK01
              have hK2 := bool_and_right hK012
              dsimp only [checkSafeSlot] at hK0 hK1 hK2
              rw [hLt0] at hK0; rw [hLt1] at hK1; rw [hLt2] at hK2
              cases hS0 : idxTrieGet safe a0 with
              | none => rw [hS0] at hK0; nomatch hK0
              | some st0 =>
                rw [hS0] at hK0; rw [nat_eq_of_beq hK0] at hS0
                cases hS1 : idxTrieGet safe a1 with
                | none => rw [hS1] at hK1; nomatch hK1
                | some st1 =>
                  rw [hS1] at hK1; rw [nat_eq_of_beq hK1] at hS1
                  cases hS2 : idxTrieGet safe a2 with
                  | none => rw [hS2] at hK2; nomatch hK2
                  | some st2 =>
                    rw [hS2] at hK2; rw [nat_eq_of_beq hK2] at hS2
                    have ha0 := safeIdx_of_trie hS hS0
                    have ha1 := safeIdx_of_trie hS hS1
                    have ha2 := safeIdx_of_trie hS hS2
                    rw [evalCoreNodeFuel_irrel env arena nid (a0 + 1) a0
                          ((nat_blt_iff a0 nid).1 hLt0) (Nat.lt_succ_self a0),
                        evalCoreNodeFuel_irrel env arena nid (a1 + 1) a1
                          ((nat_blt_iff a1 nid).1 hLt1) (Nat.lt_succ_self a1),
                        evalCoreNodeFuel_irrel env arena nid (a2 + 1) a2
                          ((nat_blt_iff a2 nid).1 hLt2) (Nat.lt_succ_self a2)]
                    exact evalCoreOp_noTrapOrUB env d.op hTf _
                      ⟨ha0, ha1, ha2, True.intro⟩

theorem isKnownSafe_sound (env : Nat → Nat) (arena : IdxTrie CoreNode)
    {safe : IdxTrie Nat} (hS : SafeTrieHolds env arena safe) {nid : Nat}
    (hK : isKnownSafe arena safe nid = true) :
    (evalCoreNode env arena nid).NoTrapOrUB := by
  dsimp only [isKnownSafe] at hK
  cases hG : idxTrieGet safe nid with
  | none =>
    rw [hG] at hK
    exact checkNodeSafeOneStep_sound env arena hS hK
  | some st =>
    rw [hG] at hK
    dsimp only at hK
    cases hEq : Nat.beq st nid with
    | true =>
      rw [nat_eq_of_beq hEq] at hG
      exact safeIdx_of_trie hS hG
    | false =>
      rw [hEq] at hK
      exact checkNodeSafeOneStep_sound env arena hS hK

@[expose] def autoUpdateSafe (arena : IdxTrie CoreNode) (safe : IdxTrie Nat)
    (nid : Nat) : IdxTrie Nat :=
  match isKnownSafe arena safe nid with
  | true => idxTrieSet safe nid nid
  | false => safe

theorem autoUpdateSafe_holds (env : Nat → Nat) (arena : IdxTrie CoreNode)
    {safe : IdxTrie Nat} (hS : SafeTrieHolds env arena safe) (nid : Nat) :
    SafeTrieHolds env arena (autoUpdateSafe arena safe nid) := by
  dsimp only [autoUpdateSafe]
  cases hK : isKnownSafe arena safe nid with
  | false => exact hS
  | true =>
    intro p c hGet
    cases rawTreeGetFuel_set_cases 17 safe (idxToPos16 nid) p nid c hGet with
    | inl hEq => rw [hEq]; exact isKnownSafe_sound env arena hS hK
    | inr hOld => exact hS p c hOld

/-! ## 3. Open Extensible Rule Packs (`OpenRuleSpec` / `OpenRulePack`) -/

/-- Pure computable rule specification (no `Prop` fields) unifying both
bidirectional (`RelKind.eqExact`) and directional (`RelKind.refines`) rules
over `ValOutcome Nat`. -/
structure OpenRuleSpec (W : Type) where
  ruleId   : Nat
  polarity : RelKind
  check    : IdxTrie CoreNode → IdxTrie CoreFact → IdxTrie Nat →
             Nat → Nat → W → Bool

/-- Soundness obligation for one `OpenRuleSpec`. -/
@[expose] def OpenRuleSound (W : Type) (spec : OpenRuleSpec W) : Prop :=
  ∀ (env : Nat → Nat) (arena : IdxTrie CoreNode)
    (ctx : IdxTrie CoreFact) (safe : IdxTrie Nat)
    (lhs rhs : Nat) (w : W),
    CoreCtxTrieHolds env arena ctx →
    SafeTrieHolds env arena safe →
    spec.check arena ctx safe lhs rhs w = true →
    ValOutcome.evalRel spec.polarity
      (evalCoreNode env arena lhs) (evalCoreNode env arena rhs)

/-- Conjunction of `OpenRuleSound` across a list of `OpenRuleSpec`s. -/
@[expose] def OpenSpecsSound {W : Type} (specs : List (OpenRuleSpec W)) :
    Prop :=
  List.foldr (fun s ih => OpenRuleSound W s ∧ ih) True specs

theorem openSpecsSound_append {W : Type} :
    ∀ {s1 s2 : List (OpenRuleSpec W)},
      OpenSpecsSound s1 → OpenSpecsSound s2 → OpenSpecsSound (s1 ++ s2)
  | [], _, _, h2 => h2
  | _ :: _rest, _s2, h1, h2 =>
    ⟨h1.1, openSpecsSound_append h1.2 h2⟩

/-- Bundled open rewrite rule pack pairing a computable spec list with its
soundness proof. -/
structure OpenRulePack (W : Type) where
  specs : List (OpenRuleSpec W)
  sound : OpenSpecsSound specs

/-- Compose two `OpenRulePack`s (`p1 ++ p2`), preserving soundness. -/
@[expose] def OpenRulePack.append {W : Type}
    (p1 p2 : OpenRulePack W) : OpenRulePack W where
  specs := p1.specs ++ p2.specs
  sound := openSpecsSound_append p1.sound p2.sound

/-- Look up and run `ruleId` in `specs` (`List.foldr`, `0` `._unsafe_rec`). -/
@[expose] noncomputable def checkOpenRuleById {W : Type}
    (specs : List (OpenRuleSpec W)) (arena : IdxTrie CoreNode)
    (ctx : IdxTrie CoreFact) (safe : IdxTrie Nat)
    (ruleId lhs rhs : Nat) (w : W) : Option RelKind :=
  List.foldr
    (fun r acc =>
      match Nat.beq r.ruleId ruleId with
      | true =>
        match r.check arena ctx safe lhs rhs w with
        | true => some r.polarity
        | false => none
      | false => acc)
    none specs

theorem checkOpenRuleById_sound {W : Type} :
    ∀ (specs : List (OpenRuleSpec W)),
      OpenSpecsSound specs →
      ∀ (env : Nat → Nat) (arena : IdxTrie CoreNode)
        (ctx : IdxTrie CoreFact) (safe : IdxTrie Nat)
        (ruleId lhs rhs : Nat) (w : W) (rel : RelKind),
        CoreCtxTrieHolds env arena ctx →
        SafeTrieHolds env arena safe →
        checkOpenRuleById specs arena ctx safe ruleId lhs rhs w = some rel →
        ValOutcome.evalRel rel
          (evalCoreNode env arena lhs) (evalCoreNode env arena rhs)
  | [], _, _, _, _, _, _, _, _, _, _, _, _, h => by nomatch h
  | r :: rs, hS, env, arena, ctx, safe, ruleId, lhs, rhs, w, rel, hCtx, hSafe,
      hOk => by
    dsimp only [checkOpenRuleById, List.foldr] at hOk
    cases hId : Nat.beq r.ruleId ruleId with
    | false =>
      rw [hId] at hOk
      exact checkOpenRuleById_sound rs hS.2 env arena ctx safe ruleId lhs rhs w
        rel hCtx hSafe hOk
    | true =>
      rw [hId] at hOk
      dsimp only at hOk
      cases hChk : r.check arena ctx safe lhs rhs w with
      | false => rw [hChk] at hOk; nomatch hOk
      | true =>
        rw [hChk] at hOk
        injection hOk with hPol
        rw [← hPol]
        exact hS.1 env arena ctx safe lhs rhs w hCtx hSafe hChk

/-! ## 4. Width-Parameterized Core Rule Library (`CoreRuleWitness`) -/

/-- Witness payload shared across all 21 core rules (zero wildcards). -/
structure CoreRuleWitness where
  w    : Nat := 64
  fIdx : Nat := 0
  n0   : Nat := 0
  n1   : Nat := 0
  n2   : Nat := 0
  n3   : Nat := 0
  n4   : Nat := 0
  imm0 : Nat := 0
  imm1 : Nat := 0

/-! ### Arithmetic & Bitwise Soundness Lemmas Across All Widths -/

private theorem nat_two_pow_gt_self : ∀ n : Nat, n < Nat.pow 2 n
  | 0 => Nat.zero_lt_succ 0
  | n + 1 => by
    have ih := nat_two_pow_gt_self n
    have hPos := nat_two_pow_pos n
    rw [nat_pow_succ, Nat.mul_two]
    exact Nat.lt_of_lt_of_le (Nat.add_lt_add_right ih _)
      (Nat.add_le_add_left hPos _)

private theorem nat_pow_add_split (sh w : Nat) (h : sh ≤ w) :
    pow2W w = pow2W sh * pow2W (w - sh) := by
  have hSum : sh + (w - sh) = w := Nat.add_sub_of_le h
  have hPow := nat_pow_add 2 sh (w - sh)
  rw [hSum] at hPow
  exact hPow

private theorem wordW_shl_eq {w a sh : Nat} (hSh : sh < w) :
    wordW w (Nat.shiftLeft (wordW w a)
      (if Nat.beq w 0 then 0 else Nat.mod (wordW w sh) w)) =
      wordW w (wordW w a * pow2W sh) := by
  have hWPos : 0 < w := Nat.lt_of_le_of_lt (Nat.zero_le sh) hSh
  have hNe0 : Nat.beq w 0 = false := by
    cases hB : Nat.beq w 0 with
    | false => rfl
    | true =>
      have h0 := nat_eq_of_beq hB
      rw [h0] at hWPos
      nomatch hWPos
  have hShLtW : sh < pow2W w :=
    Nat.lt_trans hSh (nat_two_pow_gt_self w)
  have hMod : Nat.mod (wordW w sh) w = sh := by
    rw [wordW_of_lt hShLtW]
    exact nat_mod_eq_of_lt hSh
  have hSl :
      Nat.shiftLeft (wordW w a) sh = wordW w a * Nat.pow 2 sh :=
    Nat.shiftLeft_eq _ _
  have hIfFalse :
      (if false = true then 0 else Nat.mod (wordW w sh) w) =
        Nat.mod (wordW w sh) w :=
    rfl
  rw [hNe0, hIfFalse, hMod, hSl]
  rfl

private theorem wordW_not_sub_one_eq_neg {w v : Nat} (hv : v < pow2W w) :
    maskW w - wordW w (pow2W w + v - 1) = wordW w (pow2W w + 0 - v) := by
  cases w with
  | zero =>
    have hv0 : v = 0 :=
      Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ hv)
    rw [hv0]
    rfl
  | succ w' =>
    have hMPos : 0 < pow2W (w' + 1) := pow2W_pos (w' + 1)
    cases v with
    | zero =>
      change maskW (w' + 1) - wordW (w' + 1) (pow2W (w' + 1) - 1) =
        wordW (w' + 1) (pow2W (w' + 1))
      have hSubLt : pow2W (w' + 1) - 1 < pow2W (w' + 1) :=
        Nat.sub_lt hMPos (by decide)
      rw [wordW_of_lt hSubLt]
      dsimp only [maskW]
      rw [Nat.sub_self, wordW]
      exact Eq.symm (Nat.mod_self (pow2W (w' + 1)))
    | succ v' =>
      have hSubCancel :
          pow2W (w' + 1) + (v' + 1) - 1 = pow2W (w' + 1) + v' := by
        rw [← Nat.add_assoc]
        rfl
      rw [hSubCancel]
      have hV'Lt : v' < pow2W (w' + 1) :=
        Nat.lt_trans (Nat.lt_succ_self v') hv
      have hModAdd :
          wordW (w' + 1) (pow2W (w' + 1) + v') = v' := by
        dsimp only [wordW]
        have h1 : pow2W (w' + 1) * 1 + v' = pow2W (w' + 1) + v' := by
          rw [Nat.mul_one]
        rw [← h1, nat_mul_add_mod_self_left]
        exact nat_mod_eq_of_lt hV'Lt
      rw [hModAdd]
      change maskW (w' + 1) - v' =
        wordW (w' + 1) (pow2W (w' + 1) - (v' + 1))
      have hRhsLt : pow2W (w' + 1) - (v' + 1) < pow2W (w' + 1) :=
        Nat.sub_lt hMPos (Nat.zero_lt_succ v')
      rw [wordW_of_lt hRhsLt]
      dsimp only [maskW]
      rw [Nat.sub_sub, Nat.add_comm 1 v']

private theorem mod_k_of_mod_km {k d a : Nat} :
    Nat.mod (Nat.mod a (k * d)) k = Nat.mod a k :=
  nat_mod_mod_mul_left a k d

private theorem core_neg_shl_mask_zero {w sh v : Nat} (hSh : sh < w) :
    Nat.land
      (wordW w (pow2W w + 0 -
        wordW w (Nat.shiftLeft (wordW w v)
          (if Nat.beq w 0 then 0 else Nat.mod (wordW w sh) w))))
      (wordW w (pow2W sh - 1)) = 0 := by
  have hShLe : sh ≤ w := Nat.le_of_lt hSh
  have hSplit := nat_pow_add_split sh w hShLe
  have hPowLt : pow2W sh - 1 < pow2W w := by
    have hKPos : 0 < pow2W sh := pow2W_pos sh
    exact Nat.lt_of_lt_of_le (Nat.sub_lt hKPos (by decide))
      (nat_two_pow_le_of_le hShLe)
  rw [wordW_of_lt hPowLt, wordW_shl_eq hSh]
  have hLand :
      Nat.land
        (wordW w (pow2W w + 0 - wordW w (wordW w v * pow2W sh)))
        (pow2W sh - 1) =
      Nat.mod
        (wordW w (pow2W w + 0 - wordW w (wordW w v * pow2W sh)))
        (pow2W sh) :=
    Anneal.NatBitwise.land_two_pow_sub_one_eq_mod _ sh
  rw [hLand]
  dsimp only [wordW]
  rw [hSplit, mod_k_of_mod_km, Nat.add_zero]
  let m := pow2W sh
  let d := pow2W (w - sh)
  let s := Nat.mod (Nat.mod v (m * d) * m) (m * d)
  change Nat.mod (m * d - s) m = 0
  have hsMod : Nat.mod s m = 0 := by
    dsimp only [s]
    rw [mod_k_of_mod_km]
    exact Nat.mul_mod_left _ m
  have hsDiv : m * Nat.div s m = s := by
    have hd := nat_div_add_mod s m
    rw [hsMod, Nat.add_zero] at hd
    exact hd
  rw [← hsDiv, ← Nat.mul_sub_left_distrib m d (Nat.div s m)]
  exact Nat.mul_mod_right m (d - Nat.div s m)

private theorem core_shr_shr_add {w v k1 k2 : Nat} (hSum : k1 + k2 < w) :
    Nat.shiftRight
      (wordW w
        (Nat.shiftRight (wordW w v)
          (if Nat.beq w 0 then 0 else Nat.mod (wordW w k1) w)))
      (if Nat.beq w 0 then 0 else Nat.mod (wordW w k2) w) =
      Nat.shiftRight (wordW w v)
        (if Nat.beq w 0 then 0 else Nat.mod (wordW w (k1 + k2)) w) := by
  have hWPos : 0 < w := Nat.lt_of_le_of_lt (Nat.zero_le _) hSum
  have hNe0 : Nat.beq w 0 = false := by
    cases hB : Nat.beq w 0 with
    | false => rfl
    | true =>
      have h0 := nat_eq_of_beq hB
      rw [h0] at hWPos
      nomatch hWPos
  have hk1Lt : k1 < w :=
    Nat.lt_of_le_of_lt (Nat.le_add_right k1 k2) hSum
  have hk2Lt : k2 < w :=
    Nat.lt_of_le_of_lt (Nat.le_add_left k2 k1) hSum
  have hk1W : k1 < pow2W w := Nat.lt_trans hk1Lt (nat_two_pow_gt_self w)
  have hk2W : k2 < pow2W w := Nat.lt_trans hk2Lt (nat_two_pow_gt_self w)
  have hkSumW : k1 + k2 < pow2W w :=
    Nat.lt_trans hSum (nat_two_pow_gt_self w)
  have hIfFalse : ∀ x : Nat, (if false = true then 0 else x) = x := fun _ => rfl
  rw [hNe0, hIfFalse, hIfFalse, hIfFalse,
      wordW_of_lt hk1W, wordW_of_lt hk2W, wordW_of_lt hkSumW,
      nat_mod_eq_of_lt hk1Lt, nat_mod_eq_of_lt hk2Lt, nat_mod_eq_of_lt hSum]
  have hSr1Lt : Nat.shiftRight (wordW w v) k1 < pow2W w :=
    nat_shiftRight_lt (wordW_lt w v)
  rw [wordW_of_lt hSr1Lt]
  have e1 :
      Nat.shiftRight (wordW w v) k1 = Nat.div (wordW w v) (Nat.pow 2 k1) :=
    Nat.shiftRight_eq_div_pow _ _
  have e2 :
      Nat.shiftRight (Nat.shiftRight (wordW w v) k1) k2 =
        Nat.div (Nat.shiftRight (wordW w v) k1) (Nat.pow 2 k2) :=
    Nat.shiftRight_eq_div_pow _ _
  have e3 :
      Nat.shiftRight (wordW w v) (k1 + k2) =
        Nat.div (wordW w v) (Nat.pow 2 (k1 + k2)) :=
    Nat.shiftRight_eq_div_pow _ _
  have hDivDiv :
      Nat.div (Nat.div (wordW w v) (Nat.pow 2 k1)) (Nat.pow 2 k2) =
        Nat.div (wordW w v) (Nat.pow 2 k1 * Nat.pow 2 k2) :=
    Nat.div_div_eq_div_mul _ _ _
  rw [e2, e1, e3, hDivDiv, ← nat_pow_add]

/-! ### Individual Rule Specifications & Soundness Proofs -/

@[expose] def specAddZero : OpenRuleSpec CoreRuleWitness where
  ruleId := 0
  polarity := .eqExact
  check := fun arena _ _ lhs rhs cw =>
    checkCoreBin1 arena lhs (CoreOp.addWrap cw.w) cw.n0 cw.n1 &&
    checkCoreLit arena cw.n1 cw.w 0 &&
    checkNodeWidth arena cw.n0 cw.w &&
    Nat.beq rhs cw.n0

theorem specAddZero_sound : OpenRuleSound CoreRuleWitness specAddZero := by
  intro env arena _ _ lhs rhs cw _ _ hChk
  have hRhs := nat_eq_of_beq (bool_and_right hChk)
  have c2 := bool_and_left hChk
  have hW := checkNodeWidth_sound (bool_and_right c2)
  have c1 := bool_and_left c2
  have hLit := checkCoreLit_eval env arena (bool_and_right c1)
  have hBin := checkCoreBin1_eval env arena (bool_and_left c1)
  dsimp only [specAddZero, ValOutcome.evalRel, CoreOp.addWrap]
  rw [hRhs, hBin, hLit]
  have hWt := evalCoreNode_wellTyped_of_width env arena hW
  cases hX : evalCoreNode env arena cw.n0 with
  | poison => rfl
  | trap _ => rfl
  | immediateUB => rfl
  | ok v =>
    rw [hX] at hWt
    dsimp only [evalCoreOp, CoreOp.addWrap, withArg2, evalBinaryW,
      ValOutcome.seq2, ValOutcome.bind, evalArithAtomW]
    rw [wordW_idem, wordW_of_lt (pow2W_pos cw.w), wordW_of_lt hWt,
        Nat.add_zero, wordW_of_lt hWt]

@[expose] def specAddZeroLeft : OpenRuleSpec CoreRuleWitness where
  ruleId := 1
  polarity := .eqExact
  check := fun arena _ _ lhs rhs cw =>
    checkCoreBin1 arena lhs (CoreOp.addWrap cw.w) cw.n0 cw.n1 &&
    checkCoreLit arena cw.n0 cw.w 0 &&
    checkNodeWidth arena cw.n1 cw.w &&
    Nat.beq rhs cw.n1

theorem specAddZeroLeft_sound :
    OpenRuleSound CoreRuleWitness specAddZeroLeft := by
  intro env arena _ _ lhs rhs cw _ _ hChk
  have hRhs := nat_eq_of_beq (bool_and_right hChk)
  have c2 := bool_and_left hChk
  have hW := checkNodeWidth_sound (bool_and_right c2)
  have c1 := bool_and_left c2
  have hLit := checkCoreLit_eval env arena (bool_and_right c1)
  have hBin := checkCoreBin1_eval env arena (bool_and_left c1)
  dsimp only [specAddZeroLeft, ValOutcome.evalRel, CoreOp.addWrap]
  rw [hRhs, hBin, hLit]
  have hWt := evalCoreNode_wellTyped_of_width env arena hW
  cases hX : evalCoreNode env arena cw.n1 with
  | poison => rfl
  | trap _ => rfl
  | immediateUB => rfl
  | ok v =>
    rw [hX] at hWt
    dsimp only [evalCoreOp, CoreOp.addWrap, withArg2, evalBinaryW,
      ValOutcome.seq2, ValOutcome.bind, evalArithAtomW]
    rw [wordW_idem, wordW_of_lt (pow2W_pos cw.w), wordW_of_lt hWt,
        Nat.zero_add, wordW_of_lt hWt]

@[expose] def specSubZero : OpenRuleSpec CoreRuleWitness where
  ruleId := 2
  polarity := .eqExact
  check := fun arena _ _ lhs rhs cw =>
    checkCoreBin1 arena lhs (CoreOp.subWrap cw.w) cw.n0 cw.n1 &&
    checkCoreLit arena cw.n1 cw.w 0 &&
    checkNodeWidth arena cw.n0 cw.w &&
    Nat.beq rhs cw.n0

theorem specSubZero_sound : OpenRuleSound CoreRuleWitness specSubZero := by
  intro env arena _ _ lhs rhs cw _ _ hChk
  have hRhs := nat_eq_of_beq (bool_and_right hChk)
  have c2 := bool_and_left hChk
  have hW := checkNodeWidth_sound (bool_and_right c2)
  have c1 := bool_and_left c2
  have hLit := checkCoreLit_eval env arena (bool_and_right c1)
  have hBin := checkCoreBin1_eval env arena (bool_and_left c1)
  dsimp only [specSubZero, ValOutcome.evalRel, CoreOp.subWrap]
  rw [hRhs, hBin, hLit]
  have hWt := evalCoreNode_wellTyped_of_width env arena hW
  cases hX : evalCoreNode env arena cw.n0 with
  | poison => rfl
  | trap _ => rfl
  | immediateUB => rfl
  | ok v =>
    rw [hX] at hWt
    dsimp only [evalCoreOp, CoreOp.subWrap, withArg2, evalBinaryW,
      ValOutcome.seq2, ValOutcome.bind, evalArithAtomW]
    rw [wordW_idem, wordW_of_lt (pow2W_pos cw.w), wordW_of_lt hWt, Nat.sub_zero]
    dsimp only [wordW]
    have h1 : pow2W cw.w * 1 + v = pow2W cw.w + v := by rw [Nat.mul_one]
    rw [← h1, nat_mul_add_mod_self_left]
    exact congrArg ValOutcome.ok (nat_mod_eq_of_lt hWt)

@[expose] def specMulOne : OpenRuleSpec CoreRuleWitness where
  ruleId := 3
  polarity := .eqExact
  check := fun arena _ _ lhs rhs cw =>
    checkCoreBin1 arena lhs (CoreOp.mulWrap cw.w) cw.n0 cw.n1 &&
    checkCoreLit arena cw.n1 cw.w 1 &&
    checkNodeWidth arena cw.n0 cw.w &&
    Nat.beq rhs cw.n0

theorem specMulOne_sound : OpenRuleSound CoreRuleWitness specMulOne := by
  intro env arena _ _ lhs rhs cw _ _ hChk
  have hRhs := nat_eq_of_beq (bool_and_right hChk)
  have c2 := bool_and_left hChk
  have hW := checkNodeWidth_sound (bool_and_right c2)
  have c1 := bool_and_left c2
  have hLit := checkCoreLit_eval env arena (bool_and_right c1)
  have hBin := checkCoreBin1_eval env arena (bool_and_left c1)
  dsimp only [specMulOne, ValOutcome.evalRel, CoreOp.mulWrap]
  rw [hRhs, hBin, hLit]
  have hWt := evalCoreNode_wellTyped_of_width env arena hW
  cases hX : evalCoreNode env arena cw.n0 with
  | poison => rfl
  | trap _ => rfl
  | immediateUB => rfl
  | ok v =>
    rw [hX] at hWt
    dsimp only [evalCoreOp, CoreOp.mulWrap, withArg2, evalBinaryW,
      ValOutcome.seq2, ValOutcome.bind, evalArithAtomW]
    rw [wordW_idem]
    cases hWz : cw.w with
    | zero =>
      rw [hWz] at hWt
      have hv0 : v = 0 :=
        Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ hWt)
      rw [hv0]
      rfl
    | succ w' =>
      have h1Lt : 1 < pow2W (w' + 1) :=
        nat_two_pow_lt_of_lt (Nat.succ_pos w')
      rw [hWz] at hWt
      rw [wordW_of_lt h1Lt, wordW_of_lt hWt, Nat.mul_one, wordW_of_lt hWt]

@[expose] def specAndAllOnes : OpenRuleSpec CoreRuleWitness where
  ruleId := 4
  polarity := .eqExact
  check := fun arena _ _ lhs rhs cw =>
    checkCoreBin1 arena lhs (CoreOp.land cw.w) cw.n0 cw.n1 &&
    checkCoreLit arena cw.n1 cw.w (maskW cw.w) &&
    checkNodeWidth arena cw.n0 cw.w &&
    Nat.beq rhs cw.n0

theorem specAndAllOnes_sound :
    OpenRuleSound CoreRuleWitness specAndAllOnes := by
  intro env arena _ _ lhs rhs cw _ _ hChk
  have hRhs := nat_eq_of_beq (bool_and_right hChk)
  have c2 := bool_and_left hChk
  have hW := checkNodeWidth_sound (bool_and_right c2)
  have c1 := bool_and_left c2
  have hLit := checkCoreLit_eval env arena (bool_and_right c1)
  have hBin := checkCoreBin1_eval env arena (bool_and_left c1)
  dsimp only [specAndAllOnes, ValOutcome.evalRel, CoreOp.land]
  rw [hRhs, hBin, hLit]
  have hWt := evalCoreNode_wellTyped_of_width env arena hW
  cases hX : evalCoreNode env arena cw.n0 with
  | poison => rfl
  | trap _ => rfl
  | immediateUB => rfl
  | ok v =>
    rw [hX] at hWt
    dsimp only [evalCoreOp, CoreOp.land, evalBitOpW, withArg2, evalBinaryW,
      ValOutcome.seq2, ValOutcome.bind]
    rw [wordW_idem, wordW_of_lt (maskW_lt cw.w), wordW_of_lt hWt]
    dsimp only [maskW]
    have hLand :
        Nat.land v (pow2W cw.w - 1) = Nat.mod v (pow2W cw.w) :=
      Anneal.NatBitwise.land_two_pow_sub_one_eq_mod v cw.w
    rw [hLand, nat_mod_eq_of_lt hWt]

private theorem seq2_comm_of_noTrapOrUB {f : Nat → Nat → ValOutcome Nat}
    (hSym : ∀ a b, f a b = f b a)
    {x y : ValOutcome Nat} (hx : x.NoTrapOrUB) (hy : y.NoTrapOrUB) :
    ValOutcome.seq2 x y f = ValOutcome.seq2 y x f := by
  cases x with
  | trap _ => exact False.elim hx
  | immediateUB => exact False.elim hx
  | poison =>
    cases y with
    | trap _ => exact False.elim hy
    | immediateUB => exact False.elim hy
    | poison => rfl
    | ok _ => rfl
  | ok a =>
    cases y with
    | trap _ => exact False.elim hy
    | immediateUB => exact False.elim hy
    | poison => rfl
    | ok b =>
      dsimp only [ValOutcome.seq2, ValOutcome.bind]
      exact hSym a b

@[expose] def specAddComm : OpenRuleSpec CoreRuleWitness where
  ruleId := 5
  polarity := .eqExact
  check := fun arena _ safe lhs rhs cw =>
    checkCoreBin1 arena lhs (CoreOp.addWrap cw.w) cw.n0 cw.n1 &&
    checkCoreBin1 arena rhs (CoreOp.addWrap cw.w) cw.n1 cw.n0 &&
    isKnownSafe arena safe cw.n0 &&
    isKnownSafe arena safe cw.n1

theorem specAddComm_sound : OpenRuleSound CoreRuleWitness specAddComm := by
  intro env arena _ safe lhs rhs cw _ hSafe hChk
  have hS1 := isKnownSafe_sound env arena hSafe (bool_and_right hChk)
  have c2 := bool_and_left hChk
  have hS0 := isKnownSafe_sound env arena hSafe (bool_and_right c2)
  have c1 := bool_and_left c2
  have hL := checkCoreBin1_eval env arena (bool_and_left c1)
  have hR := checkCoreBin1_eval env arena (bool_and_right c1)
  dsimp only [specAddComm, ValOutcome.evalRel, CoreOp.addWrap]
  rw [hL, hR]
  dsimp only [evalCoreOp, CoreOp.addWrap, withArg2, evalBinaryW, evalArithAtomW]
  exact seq2_comm_of_noTrapOrUB
    (fun a b => congrArg (fun z => ValOutcome.ok (wordW cw.w z))
      (Nat.add_comm (wordW cw.w a) (wordW cw.w b)))
    hS0 hS1

@[expose] def specAndComm : OpenRuleSpec CoreRuleWitness where
  ruleId := 6
  polarity := .eqExact
  check := fun arena _ safe lhs rhs cw =>
    checkCoreBin1 arena lhs (CoreOp.land cw.w) cw.n0 cw.n1 &&
    checkCoreBin1 arena rhs (CoreOp.land cw.w) cw.n1 cw.n0 &&
    isKnownSafe arena safe cw.n0 &&
    isKnownSafe arena safe cw.n1

theorem specAndComm_sound : OpenRuleSound CoreRuleWitness specAndComm := by
  intro env arena _ safe lhs rhs cw _ hSafe hChk
  have hS1 := isKnownSafe_sound env arena hSafe (bool_and_right hChk)
  have c2 := bool_and_left hChk
  have hS0 := isKnownSafe_sound env arena hSafe (bool_and_right c2)
  have c1 := bool_and_left c2
  have hL := checkCoreBin1_eval env arena (bool_and_left c1)
  have hR := checkCoreBin1_eval env arena (bool_and_right c1)
  dsimp only [specAndComm, ValOutcome.evalRel, CoreOp.land]
  rw [hL, hR]
  dsimp only [evalCoreOp, CoreOp.land, evalBitOpW, withArg2, evalBinaryW]
  exact seq2_comm_of_noTrapOrUB
    (fun a b => congrArg ValOutcome.ok
      (Anneal.NatBitwise.land_comm (wordW cw.w a) (wordW cw.w b)))
    hS0 hS1

@[expose] def specMulComm : OpenRuleSpec CoreRuleWitness where
  ruleId := 7
  polarity := .eqExact
  check := fun arena _ safe lhs rhs cw =>
    checkCoreBin1 arena lhs (CoreOp.mulWrap cw.w) cw.n0 cw.n1 &&
    checkCoreBin1 arena rhs (CoreOp.mulWrap cw.w) cw.n1 cw.n0 &&
    isKnownSafe arena safe cw.n0 &&
    isKnownSafe arena safe cw.n1

theorem specMulComm_sound : OpenRuleSound CoreRuleWitness specMulComm := by
  intro env arena _ safe lhs rhs cw _ hSafe hChk
  have hS1 := isKnownSafe_sound env arena hSafe (bool_and_right hChk)
  have c2 := bool_and_left hChk
  have hS0 := isKnownSafe_sound env arena hSafe (bool_and_right c2)
  have c1 := bool_and_left c2
  have hL := checkCoreBin1_eval env arena (bool_and_left c1)
  have hR := checkCoreBin1_eval env arena (bool_and_right c1)
  dsimp only [specMulComm, ValOutcome.evalRel, CoreOp.mulWrap]
  rw [hL, hR]
  dsimp only [evalCoreOp, CoreOp.mulWrap, withArg2, evalBinaryW, evalArithAtomW]
  exact seq2_comm_of_noTrapOrUB
    (fun a b => congrArg (fun z => ValOutcome.ok (wordW cw.w z))
      (Nat.mul_comm (wordW cw.w a) (wordW cw.w b)))
    hS0 hS1

@[expose] def specMulPow2ToShl : OpenRuleSpec CoreRuleWitness where
  ruleId := 8
  polarity := .eqExact
  check := fun arena _ _ lhs rhs cw =>
    checkCoreBin1 arena lhs (CoreOp.mulWrap cw.w) cw.n0 cw.n1 &&
    checkCoreBin1 arena rhs (CoreOp.shl cw.w) cw.n0 cw.n2 &&
    Nat.blt cw.imm0 cw.w &&
    checkCoreLit arena cw.n1 cw.w (pow2W cw.imm0) &&
    checkCoreLit arena cw.n2 cw.w cw.imm0

theorem specMulPow2ToShl_sound :
    OpenRuleSound CoreRuleWitness specMulPow2ToShl := by
  intro env arena _ _ lhs rhs cw _ _ hChk
  have hLit2 := checkCoreLit_eval env arena (bool_and_right hChk)
  have c3 := bool_and_left hChk
  have hLit1 := checkCoreLit_eval env arena (bool_and_right c3)
  have c2 := bool_and_left c3
  have hSh := (nat_blt_iff cw.imm0 cw.w).1 (bool_and_right c2)
  have c1 := bool_and_left c2
  have hL := checkCoreBin1_eval env arena (bool_and_left c1)
  have hR := checkCoreBin1_eval env arena (bool_and_right c1)
  dsimp only [specMulPow2ToShl, ValOutcome.evalRel, CoreOp.mulWrap,
    CoreOp.shl]
  rw [hL, hR, hLit1, hLit2]
  have hPowLt : pow2W cw.imm0 < pow2W cw.w := nat_two_pow_lt_of_lt hSh
  cases evalCoreNode env arena cw.n0 with
  | poison => rfl
  | trap _ => rfl
  | immediateUB => rfl
  | ok v =>
    dsimp only [evalCoreOp, CoreOp.mulWrap, CoreOp.shl, evalBitOpW, withArg2,
      evalBinaryW, ValOutcome.seq2, ValOutcome.bind, evalArithAtomW]
    repeat rw [wordW_idem]
    rw [wordW_of_lt hPowLt]
    exact congrArg ValOutcome.ok (wordW_shl_eq hSh).symm

@[expose] def specShrShrAdd : OpenRuleSpec CoreRuleWitness where
  ruleId := 9
  polarity := .eqExact
  check := fun arena _ _ lhs rhs cw =>
    checkCoreBin1 arena cw.n1 (CoreOp.lshr cw.w) cw.n0 cw.n2 &&
    checkCoreBin1 arena lhs (CoreOp.lshr cw.w) cw.n1 cw.n3 &&
    checkCoreBin1 arena rhs (CoreOp.lshr cw.w) cw.n0 cw.n4 &&
    Nat.blt (cw.imm0 + cw.imm1) cw.w &&
    checkCoreLit arena cw.n2 cw.w cw.imm0 &&
    checkCoreLit arena cw.n3 cw.w cw.imm1 &&
    checkCoreLit arena cw.n4 cw.w (cw.imm0 + cw.imm1)

theorem specShrShrAdd_sound :
    OpenRuleSound CoreRuleWitness specShrShrAdd := by
  intro env arena _ _ lhs rhs cw _ _ hChk
  have hLitSum := checkCoreLit_eval env arena (bool_and_right hChk)
  have c5 := bool_and_left hChk
  have hLit3 := checkCoreLit_eval env arena (bool_and_right c5)
  have c4 := bool_and_left c5
  have hLit2 := checkCoreLit_eval env arena (bool_and_right c4)
  have c3 := bool_and_left c4
  have hSumLt := (nat_blt_iff (cw.imm0 + cw.imm1) cw.w).1 (bool_and_right c3)
  have c2 := bool_and_left c3
  have hR := checkCoreBin1_eval env arena (bool_and_right c2)
  have c1 := bool_and_left c2
  have hL := checkCoreBin1_eval env arena (bool_and_right c1)
  have hIn := checkCoreBin1_eval env arena (bool_and_left c1)
  dsimp only [specShrShrAdd, ValOutcome.evalRel, CoreOp.lshr]
  rw [hL, hIn, hR, hLit2, hLit3, hLitSum]
  cases evalCoreNode env arena cw.n0 with
  | poison => rfl
  | trap _ => rfl
  | immediateUB => rfl
  | ok v =>
    dsimp only [evalCoreOp, CoreOp.lshr, evalBitOpW, withArg2, evalBinaryW,
      ValOutcome.seq2, ValOutcome.bind]
    rw [wordW_idem, wordW_idem, wordW_idem]
    exact congrArg ValOutcome.ok (core_shr_shr_add hSumLt)

@[expose] def specNotSubOneToNeg : OpenRuleSpec CoreRuleWitness where
  ruleId := 10
  polarity := .eqExact
  check := fun arena _ _ lhs rhs cw =>
    checkCoreBin1 arena cw.n1 (CoreOp.subWrap cw.w) cw.n0 cw.n2 &&
    checkCoreUn1 arena lhs (CoreOp.bitNot cw.w) cw.n1 &&
    checkCoreBin1 arena rhs (CoreOp.subWrap cw.w) cw.n3 cw.n0 &&
    checkCoreLit arena cw.n2 cw.w 1 &&
    checkCoreLit arena cw.n3 cw.w 0

theorem specNotSubOneToNeg_sound :
    OpenRuleSound CoreRuleWitness specNotSubOneToNeg := by
  intro env arena _ _ lhs rhs cw _ _ hChk
  have hLit0 := checkCoreLit_eval env arena (bool_and_right hChk)
  have c3 := bool_and_left hChk
  have hLit1 := checkCoreLit_eval env arena (bool_and_right c3)
  have c2 := bool_and_left c3
  have hR := checkCoreBin1_eval env arena (bool_and_right c2)
  have c1 := bool_and_left c2
  have hL := checkCoreUn1_eval env arena (bool_and_right c1)
  have hSub := checkCoreBin1_eval env arena (bool_and_left c1)
  dsimp only [specNotSubOneToNeg, ValOutcome.evalRel, CoreOp.bitNot,
    CoreOp.subWrap]
  rw [hL, hSub, hR, hLit1, hLit0]
  cases evalCoreNode env arena cw.n0 with
  | poison => rfl
  | trap _ => rfl
  | immediateUB => rfl
  | ok v =>
    dsimp only [evalCoreOp, CoreOp.bitNot, CoreOp.subWrap, evalBitOpW,
      withArg1, withArg2, evalUnaryW, evalBinaryW, ValOutcome.seq2,
      ValOutcome.bind, evalArithAtomW]
    repeat rw [wordW_idem]
    rw [wordW_of_lt (pow2W_pos cw.w)]
    cases hWz : cw.w with
    | zero =>
      have hW0 : ∀ k, wordW 0 k = 0 := fun k => by
        dsimp only [wordW, pow2W]; exact Nat.mod_one k
      repeat rw [hW0 _]
      rfl
    | succ w' =>
      have h1Lt : 1 < pow2W (w' + 1) := nat_two_pow_lt_of_lt (Nat.succ_pos w')
      rw [wordW_of_lt h1Lt]
      exact congrArg ValOutcome.ok
        (wordW_not_sub_one_eq_neg (wordW_lt (w' + 1) v))

@[expose] def specMaskPow2Elide : OpenRuleSpec CoreRuleWitness where
  ruleId := 11
  polarity := .eqExact
  check := fun arena ctx _ lhs rhs cw =>
    match idxTrieGet ctx cw.fIdx with
    | none => false
    | some fc =>
      match fc with
      | .ltPow2 gid fExp =>
        Nat.ble cw.imm0 cw.w &&
        Nat.beq fExp cw.imm0 &&
        Nat.beq gid cw.n0 &&
        checkCoreBin1 arena lhs (CoreOp.land cw.w) cw.n0 cw.n1 &&
        checkCoreLit arena cw.n1 cw.w (pow2W cw.imm0 - 1) &&
        checkNodeWidth arena cw.n0 cw.w &&
        Nat.beq rhs cw.n0
      | .ltConst _ _ => false
      | .geConst _ _ => false
      | .nonzero _ => false
      | .addNoOverflow _ _ _ => false
      | .subNoUnderflow _ _ => false
      | .mulNoOverflow _ _ _ => false

theorem specMaskPow2Elide_sound :
    OpenRuleSound CoreRuleWitness specMaskPow2Elide := by
  intro env arena ctx _ lhs rhs cw hCtx _ hChk
  dsimp only [specMaskPow2Elide] at hChk
  cases hG : idxTrieGet ctx cw.fIdx with
  | none => rw [hG] at hChk; nomatch hChk
  | some fc =>
    rw [hG] at hChk
    have hFact := hCtx (idxToPos16 cw.fIdx) fc hG
    cases fc with
    | ltConst _ _ => nomatch hChk
    | geConst _ _ => nomatch hChk
    | nonzero _ => nomatch hChk
    | addNoOverflow _ _ _ => nomatch hChk
    | subNoUnderflow _ _ => nomatch hChk
    | mulNoOverflow _ _ _ => nomatch hChk
    | ltPow2 gid fExp =>
      dsimp only at hChk
      have hRhs := nat_eq_of_beq (bool_and_right hChk)
      have c5 := bool_and_left hChk
      have hW := checkNodeWidth_sound (bool_and_right c5)
      have c4 := bool_and_left c5
      have hLit := checkCoreLit_eval env arena (bool_and_right c4)
      have c3 := bool_and_left c4
      have hBin := checkCoreBin1_eval env arena (bool_and_right c3)
      have c2 := bool_and_left c3
      have hGid := nat_eq_of_beq (bool_and_right c2)
      have c1 := bool_and_left c2
      have hExpEq := nat_eq_of_beq (bool_and_right c1)
      have hExpLe := (nat_ble_iff cw.imm0 cw.w).1 (bool_and_left c1)
      dsimp only [CoreFactHolds] at hFact
      rw [hGid, hExpEq] at hFact
      dsimp only [specMaskPow2Elide, ValOutcome.evalRel, CoreOp.land]
      rw [hRhs, hBin, hLit]
      have hWt := evalCoreNode_wellTyped_of_width env arena hW
      cases hX : evalCoreNode env arena cw.n0 with
      | poison => rfl
      | trap _ => rfl
      | immediateUB => rfl
      | ok v =>
        rw [hX] at hWt
        have hvLtExp : v < pow2W cw.imm0 := hFact v hX
        have hMaskLt : pow2W cw.imm0 - 1 < pow2W cw.w :=
          Nat.lt_of_lt_of_le (Nat.sub_lt (pow2W_pos cw.imm0) (by decide))
            (nat_two_pow_le_of_le hExpLe)
        dsimp only [evalCoreOp, CoreOp.land, evalBitOpW, withArg2, evalBinaryW,
          ValOutcome.seq2, ValOutcome.bind]
        rw [wordW_idem, wordW_of_lt hMaskLt, wordW_of_lt hWt]
        have hLand :
            Nat.land v (pow2W cw.imm0 - 1) = Nat.mod v (pow2W cw.imm0) :=
          Anneal.NatBitwise.land_two_pow_sub_one_eq_mod v cw.imm0
        rw [hLand, nat_mod_eq_of_lt hvLtExp]

@[expose] def specPromoteAddNuw : OpenRuleSpec CoreRuleWitness where
  ruleId := 12
  polarity := .eqExact
  check := fun arena ctx _ lhs rhs cw =>
    match idxTrieGet ctx cw.fIdx with
    | none => false
    | some fc =>
      match fc with
      | .addNoOverflow gw ga gb =>
        Nat.beq gw cw.w && Nat.beq ga cw.n0 && Nat.beq gb cw.n1 &&
        checkNodeWidth arena cw.n0 cw.w &&
        checkNodeWidth arena cw.n1 cw.w &&
        checkCoreBin1 arena lhs (CoreOp.addWrap cw.w) cw.n0 cw.n1 &&
        checkCoreBin1 arena rhs (CoreOp.addNuw cw.w) cw.n0 cw.n1
      | .ltPow2 _ _ => false
      | .ltConst _ _ => false
      | .geConst _ _ => false
      | .nonzero _ => false
      | .subNoUnderflow _ _ => false
      | .mulNoOverflow _ _ _ => false

theorem specPromoteAddNuw_sound :
    OpenRuleSound CoreRuleWitness specPromoteAddNuw := by
  intro env arena ctx _ lhs rhs cw hCtx _ hChk
  dsimp only [specPromoteAddNuw] at hChk
  cases hG : idxTrieGet ctx cw.fIdx with
  | none => rw [hG] at hChk; nomatch hChk
  | some fc =>
    rw [hG] at hChk
    have hFact := hCtx (idxToPos16 cw.fIdx) fc hG
    cases fc with
    | ltPow2 _ _ => nomatch hChk
    | ltConst _ _ => nomatch hChk
    | geConst _ _ => nomatch hChk
    | nonzero _ => nomatch hChk
    | subNoUnderflow _ _ => nomatch hChk
    | mulNoOverflow _ _ _ => nomatch hChk
    | addNoOverflow gw ga gb =>
      dsimp only at hChk
      have hR := checkCoreBin1_eval env arena (bool_and_right hChk)
      have c5 := bool_and_left hChk
      have hL := checkCoreBin1_eval env arena (bool_and_right c5)
      have c4 := bool_and_left c5
      have hW1 := checkNodeWidth_sound (bool_and_right c4)
      have c3 := bool_and_left c4
      have hW0 := checkNodeWidth_sound (bool_and_right c3)
      have c2 := bool_and_left c3
      have hGb := nat_eq_of_beq (bool_and_right c2)
      have c1 := bool_and_left c2
      have hGa := nat_eq_of_beq (bool_and_right c1)
      have hGw := nat_eq_of_beq (bool_and_left c1)
      dsimp only [CoreFactHolds] at hFact
      rw [hGw, hGa, hGb] at hFact
      dsimp only [specPromoteAddNuw, ValOutcome.evalRel, CoreOp.addWrap,
        CoreOp.addNuw]
      rw [hL, hR]
      have hWt0 := evalCoreNode_wellTyped_of_width env arena hW0
      have hWt1 := evalCoreNode_wellTyped_of_width env arena hW1
      cases hA : evalCoreNode env arena cw.n0 with
      | poison => rfl
      | trap _ => rfl
      | immediateUB => rfl
      | ok a =>
        rw [hA] at hWt0
        cases hB : evalCoreNode env arena cw.n1 with
        | poison => rfl
        | trap _ => rfl
        | immediateUB => rfl
        | ok b =>
          rw [hB] at hWt1
          have hSum := hFact a b hA hB
          dsimp only [evalCoreOp, CoreOp.addWrap, CoreOp.addNuw, withArg2,
            evalBinaryW, ValOutcome.seq2, ValOutcome.bind, evalArithAtomW]
          rw [wordW_of_lt hWt0, wordW_of_lt hWt1, wordW_of_lt hSum,
              (nat_blt_iff (a + b) (pow2W cw.w)).2 hSum]

@[expose] def specPromoteSubNuw : OpenRuleSpec CoreRuleWitness where
  ruleId := 13
  polarity := .eqExact
  check := fun arena ctx _ lhs rhs cw =>
    match idxTrieGet ctx cw.fIdx with
    | none => false
    | some fc =>
      match fc with
      | .subNoUnderflow ga gb =>
        Nat.beq ga cw.n0 && Nat.beq gb cw.n1 &&
        checkNodeWidth arena cw.n0 cw.w &&
        checkNodeWidth arena cw.n1 cw.w &&
        checkCoreBin1 arena lhs (CoreOp.subWrap cw.w) cw.n0 cw.n1 &&
        checkCoreBin1 arena rhs (CoreOp.subNuw cw.w) cw.n0 cw.n1
      | .ltPow2 _ _ => false
      | .ltConst _ _ => false
      | .geConst _ _ => false
      | .nonzero _ => false
      | .addNoOverflow _ _ _ => false
      | .mulNoOverflow _ _ _ => false

theorem specPromoteSubNuw_sound :
    OpenRuleSound CoreRuleWitness specPromoteSubNuw := by
  intro env arena ctx _ lhs rhs cw hCtx _ hChk
  dsimp only [specPromoteSubNuw] at hChk
  cases hG : idxTrieGet ctx cw.fIdx with
  | none => rw [hG] at hChk; nomatch hChk
  | some fc =>
    rw [hG] at hChk
    have hFact := hCtx (idxToPos16 cw.fIdx) fc hG
    cases fc with
    | ltPow2 _ _ => nomatch hChk
    | ltConst _ _ => nomatch hChk
    | geConst _ _ => nomatch hChk
    | nonzero _ => nomatch hChk
    | addNoOverflow _ _ _ => nomatch hChk
    | mulNoOverflow _ _ _ => nomatch hChk
    | subNoUnderflow ga gb =>
      dsimp only at hChk
      have hR := checkCoreBin1_eval env arena (bool_and_right hChk)
      have c4 := bool_and_left hChk
      have hL := checkCoreBin1_eval env arena (bool_and_right c4)
      have c3 := bool_and_left c4
      have hW1 := checkNodeWidth_sound (bool_and_right c3)
      have c2 := bool_and_left c3
      have hW0 := checkNodeWidth_sound (bool_and_right c2)
      have c1 := bool_and_left c2
      have hGb := nat_eq_of_beq (bool_and_right c1)
      have hGa := nat_eq_of_beq (bool_and_left c1)
      dsimp only [CoreFactHolds] at hFact
      rw [hGa, hGb] at hFact
      dsimp only [specPromoteSubNuw, ValOutcome.evalRel, CoreOp.subWrap,
        CoreOp.subNuw]
      rw [hL, hR]
      have hWt0 := evalCoreNode_wellTyped_of_width env arena hW0
      have hWt1 := evalCoreNode_wellTyped_of_width env arena hW1
      cases hA : evalCoreNode env arena cw.n0 with
      | poison => rfl
      | trap _ => rfl
      | immediateUB => rfl
      | ok a =>
        rw [hA] at hWt0
        cases hB : evalCoreNode env arena cw.n1 with
        | poison => rfl
        | trap _ => rfl
        | immediateUB => rfl
        | ok b =>
          rw [hB] at hWt1
          have hLe := hFact a b hA hB
          dsimp only [evalCoreOp, CoreOp.subWrap, CoreOp.subNuw, withArg2,
            evalBinaryW, ValOutcome.seq2, ValOutcome.bind, evalArithAtomW]
          rw [wordW_of_lt hWt0, wordW_of_lt hWt1,
              (nat_ble_iff b a).2 hLe]
          have hDiffLt : a - b < pow2W cw.w :=
            Nat.lt_of_le_of_lt (Nat.sub_le a b) hWt0
          have hSubEq : pow2W cw.w + a - b = pow2W cw.w + (a - b) :=
            Nat.add_sub_assoc hLe (pow2W cw.w)
          rw [hSubEq]
          dsimp only [wordW]
          have h1 : pow2W cw.w * 1 + (a - b) = pow2W cw.w + (a - b) := by
            rw [Nat.mul_one]
          rw [← h1, nat_mul_add_mod_self_left, nat_mod_eq_of_lt hDiffLt]

@[expose] def specPromoteMulNuw : OpenRuleSpec CoreRuleWitness where
  ruleId := 14
  polarity := .eqExact
  check := fun arena ctx _ lhs rhs cw =>
    match idxTrieGet ctx cw.fIdx with
    | none => false
    | some fc =>
      match fc with
      | .mulNoOverflow gw ga gb =>
        Nat.beq gw cw.w && Nat.beq ga cw.n0 && Nat.beq gb cw.n1 &&
        checkNodeWidth arena cw.n0 cw.w &&
        checkNodeWidth arena cw.n1 cw.w &&
        checkCoreBin1 arena lhs (CoreOp.mulWrap cw.w) cw.n0 cw.n1 &&
        checkCoreBin1 arena rhs (CoreOp.mulNuw cw.w) cw.n0 cw.n1
      | .ltPow2 _ _ => false
      | .ltConst _ _ => false
      | .geConst _ _ => false
      | .nonzero _ => false
      | .addNoOverflow _ _ _ => false
      | .subNoUnderflow _ _ => false

theorem specPromoteMulNuw_sound :
    OpenRuleSound CoreRuleWitness specPromoteMulNuw := by
  intro env arena ctx _ lhs rhs cw hCtx _ hChk
  dsimp only [specPromoteMulNuw] at hChk
  cases hG : idxTrieGet ctx cw.fIdx with
  | none => rw [hG] at hChk; nomatch hChk
  | some fc =>
    rw [hG] at hChk
    have hFact := hCtx (idxToPos16 cw.fIdx) fc hG
    cases fc with
    | ltPow2 _ _ => nomatch hChk
    | ltConst _ _ => nomatch hChk
    | geConst _ _ => nomatch hChk
    | nonzero _ => nomatch hChk
    | addNoOverflow _ _ _ => nomatch hChk
    | subNoUnderflow _ _ => nomatch hChk
    | mulNoOverflow gw ga gb =>
      dsimp only at hChk
      have hR := checkCoreBin1_eval env arena (bool_and_right hChk)
      have c5 := bool_and_left hChk
      have hL := checkCoreBin1_eval env arena (bool_and_right c5)
      have c4 := bool_and_left c5
      have hW1 := checkNodeWidth_sound (bool_and_right c4)
      have c3 := bool_and_left c4
      have hW0 := checkNodeWidth_sound (bool_and_right c3)
      have c2 := bool_and_left c3
      have hGb := nat_eq_of_beq (bool_and_right c2)
      have c1 := bool_and_left c2
      have hGa := nat_eq_of_beq (bool_and_right c1)
      have hGw := nat_eq_of_beq (bool_and_left c1)
      dsimp only [CoreFactHolds] at hFact
      rw [hGw, hGa, hGb] at hFact
      dsimp only [specPromoteMulNuw, ValOutcome.evalRel, CoreOp.mulWrap,
        CoreOp.mulNuw]
      rw [hL, hR]
      have hWt0 := evalCoreNode_wellTyped_of_width env arena hW0
      have hWt1 := evalCoreNode_wellTyped_of_width env arena hW1
      cases hA : evalCoreNode env arena cw.n0 with
      | poison => rfl
      | trap _ => rfl
      | immediateUB => rfl
      | ok a =>
        rw [hA] at hWt0
        cases hB : evalCoreNode env arena cw.n1 with
        | poison => rfl
        | trap _ => rfl
        | immediateUB => rfl
        | ok b =>
          rw [hB] at hWt1
          have hProd := hFact a b hA hB
          dsimp only [evalCoreOp, CoreOp.mulWrap, CoreOp.mulNuw, withArg2,
            evalBinaryW, ValOutcome.seq2, ValOutcome.bind, evalArithAtomW]
          rw [wordW_of_lt hWt0, wordW_of_lt hWt1, wordW_of_lt hProd,
              (nat_blt_iff (a * b) (pow2W cw.w)).2 hProd]

@[expose] def specLandZero : OpenRuleSpec CoreRuleWitness where
  ruleId := 15
  polarity := .refines
  check := fun arena _ safe lhs rhs cw =>
    checkCoreBin1 arena lhs (CoreOp.land cw.w) cw.n0 cw.n1 &&
    checkCoreLit arena cw.n1 cw.w 0 &&
    isKnownSafe arena safe cw.n0 &&
    Nat.beq rhs cw.n1

theorem specLandZero_sound : OpenRuleSound CoreRuleWitness specLandZero := by
  intro env arena _ safe lhs rhs cw _ hSafe hChk
  have hRhs := nat_eq_of_beq (bool_and_right hChk)
  have c2 := bool_and_left hChk
  have hSx := isKnownSafe_sound env arena hSafe (bool_and_right c2)
  have c1 := bool_and_left c2
  have hLit := checkCoreLit_eval env arena (bool_and_right c1)
  have hBin := checkCoreBin1_eval env arena (bool_and_left c1)
  dsimp only [specLandZero, ValOutcome.evalRel, CoreOp.land]
  rw [hRhs, hBin, hLit]
  cases hX : evalCoreNode env arena cw.n0 with
  | trap _ => rw [hX] at hSx; exact False.elim hSx
  | immediateUB => rw [hX] at hSx; exact False.elim hSx
  | poison => exact True.intro
  | ok v =>
    dsimp only [evalCoreOp, CoreOp.land, evalBitOpW, withArg2, evalBinaryW,
      ValOutcome.seq2, ValOutcome.bind, ValOutcome.Refines]
    rw [wordW_idem, wordW_of_lt (pow2W_pos cw.w), Anneal.NatBitwise.land_zero_right]

@[expose] def specMulZero : OpenRuleSpec CoreRuleWitness where
  ruleId := 16
  polarity := .refines
  check := fun arena _ safe lhs rhs cw =>
    checkCoreBin1 arena lhs (CoreOp.mulWrap cw.w) cw.n0 cw.n1 &&
    checkCoreLit arena cw.n1 cw.w 0 &&
    isKnownSafe arena safe cw.n0 &&
    Nat.beq rhs cw.n1

theorem specMulZero_sound : OpenRuleSound CoreRuleWitness specMulZero := by
  intro env arena _ safe lhs rhs cw _ hSafe hChk
  have hRhs := nat_eq_of_beq (bool_and_right hChk)
  have c2 := bool_and_left hChk
  have hSx := isKnownSafe_sound env arena hSafe (bool_and_right c2)
  have c1 := bool_and_left c2
  have hLit := checkCoreLit_eval env arena (bool_and_right c1)
  have hBin := checkCoreBin1_eval env arena (bool_and_left c1)
  dsimp only [specMulZero, ValOutcome.evalRel, CoreOp.mulWrap]
  rw [hRhs, hBin, hLit]
  cases hX : evalCoreNode env arena cw.n0 with
  | trap _ => rw [hX] at hSx; exact False.elim hSx
  | immediateUB => rw [hX] at hSx; exact False.elim hSx
  | poison => exact True.intro
  | ok v =>
    dsimp only [evalCoreOp, CoreOp.mulWrap, withArg2, evalBinaryW,
      ValOutcome.seq2, ValOutcome.bind, evalArithAtomW, ValOutcome.Refines]
    rw [wordW_idem, wordW_of_lt (pow2W_pos cw.w), Nat.mul_zero]
    exact nat_mod_eq_of_lt (pow2W_pos cw.w)

@[expose] def specDropAddNuw : OpenRuleSpec CoreRuleWitness where
  ruleId := 17
  polarity := .refines
  check := fun arena _ _ lhs rhs cw =>
    checkCoreBin1 arena lhs (CoreOp.addNuw cw.w) cw.n0 cw.n1 &&
    checkCoreBin1 arena rhs (CoreOp.addWrap cw.w) cw.n0 cw.n1

theorem specDropAddNuw_sound :
    OpenRuleSound CoreRuleWitness specDropAddNuw := by
  intro env arena _ _ lhs rhs cw _ _ hChk
  have hL := checkCoreBin1_eval env arena (bool_and_left hChk)
  have hR := checkCoreBin1_eval env arena (bool_and_right hChk)
  dsimp only [specDropAddNuw, ValOutcome.evalRel, CoreOp.addNuw,
    CoreOp.addWrap]
  rw [hL, hR]
  cases evalCoreNode env arena cw.n0 with
  | trap _ => exact ValOutcome.refines_refl _
  | immediateUB => exact True.intro
  | poison =>
    cases evalCoreNode env arena cw.n1 <;> exact ValOutcome.refines_refl _
  | ok a =>
    cases evalCoreNode env arena cw.n1 with
    | trap _ => exact ValOutcome.refines_refl _
    | immediateUB => exact True.intro
    | poison => exact True.intro
    | ok b =>
      dsimp only [evalCoreOp, CoreOp.addNuw, CoreOp.addWrap, withArg2,
        evalBinaryW, ValOutcome.seq2, ValOutcome.bind, evalArithAtomW]
      cases hLt : Nat.blt (wordW cw.w a + wordW cw.w b) (pow2W cw.w) with
      | false => dsimp only [ValOutcome.Refines]
      | true =>
        dsimp only [ValOutcome.Refines]
        rw [wordW_of_lt ((nat_blt_iff _ _).1 hLt)]

@[expose] def specDropSubNuw : OpenRuleSpec CoreRuleWitness where
  ruleId := 18
  polarity := .refines
  check := fun arena _ _ lhs rhs cw =>
    checkCoreBin1 arena lhs (CoreOp.subNuw cw.w) cw.n0 cw.n1 &&
    checkCoreBin1 arena rhs (CoreOp.subWrap cw.w) cw.n0 cw.n1

theorem specDropSubNuw_sound :
    OpenRuleSound CoreRuleWitness specDropSubNuw := by
  intro env arena _ _ lhs rhs cw _ _ hChk
  have hL := checkCoreBin1_eval env arena (bool_and_left hChk)
  have hR := checkCoreBin1_eval env arena (bool_and_right hChk)
  dsimp only [specDropSubNuw, ValOutcome.evalRel, CoreOp.subNuw,
    CoreOp.subWrap]
  rw [hL, hR]
  cases evalCoreNode env arena cw.n0 with
  | trap _ => exact ValOutcome.refines_refl _
  | immediateUB => exact True.intro
  | poison =>
    cases evalCoreNode env arena cw.n1 <;> exact ValOutcome.refines_refl _
  | ok a =>
    cases evalCoreNode env arena cw.n1 with
    | trap _ => exact ValOutcome.refines_refl _
    | immediateUB => exact True.intro
    | poison => exact True.intro
    | ok b =>
      dsimp only [evalCoreOp, CoreOp.subNuw, CoreOp.subWrap, withArg2,
        evalBinaryW, ValOutcome.seq2, ValOutcome.bind, evalArithAtomW]
      cases hLeB : Nat.ble (wordW cw.w b) (wordW cw.w a) with
      | false => dsimp only [ValOutcome.Refines]
      | true =>
        have hLe := (nat_ble_iff _ _).1 hLeB
        have hWt0 := wordW_lt cw.w a
        have hDiffLt : wordW cw.w a - wordW cw.w b < pow2W cw.w :=
          Nat.lt_of_le_of_lt (Nat.sub_le _ _) hWt0
        have hSubEq :
            pow2W cw.w + wordW cw.w a - wordW cw.w b =
              pow2W cw.w + (wordW cw.w a - wordW cw.w b) :=
          Nat.add_sub_assoc hLe (pow2W cw.w)
        dsimp only [ValOutcome.Refines]
        rw [hSubEq]
        dsimp only [wordW] at hDiffLt
        dsimp only [wordW]
        have h1 :
            pow2W cw.w * 1 + (Nat.mod a (pow2W cw.w) - Nat.mod b (pow2W cw.w)) =
              pow2W cw.w + (Nat.mod a (pow2W cw.w) - Nat.mod b (pow2W cw.w)) := by
          rw [Nat.mul_one]
        rw [← h1, nat_mul_add_mod_self_left, nat_mod_eq_of_lt hDiffLt]

@[expose] def specDropMulNuw : OpenRuleSpec CoreRuleWitness where
  ruleId := 19
  polarity := .refines
  check := fun arena _ _ lhs rhs cw =>
    checkCoreBin1 arena lhs (CoreOp.mulNuw cw.w) cw.n0 cw.n1 &&
    checkCoreBin1 arena rhs (CoreOp.mulWrap cw.w) cw.n0 cw.n1

theorem specDropMulNuw_sound :
    OpenRuleSound CoreRuleWitness specDropMulNuw := by
  intro env arena _ _ lhs rhs cw _ _ hChk
  have hL := checkCoreBin1_eval env arena (bool_and_left hChk)
  have hR := checkCoreBin1_eval env arena (bool_and_right hChk)
  dsimp only [specDropMulNuw, ValOutcome.evalRel, CoreOp.mulNuw,
    CoreOp.mulWrap]
  rw [hL, hR]
  cases evalCoreNode env arena cw.n0 with
  | trap _ => exact ValOutcome.refines_refl _
  | immediateUB => exact True.intro
  | poison =>
    cases evalCoreNode env arena cw.n1 <;> exact ValOutcome.refines_refl _
  | ok a =>
    cases evalCoreNode env arena cw.n1 with
    | trap _ => exact ValOutcome.refines_refl _
    | immediateUB => exact True.intro
    | poison => exact True.intro
    | ok b =>
      dsimp only [evalCoreOp, CoreOp.mulNuw, CoreOp.mulWrap, withArg2,
        evalBinaryW, ValOutcome.seq2, ValOutcome.bind, evalArithAtomW]
      cases hLt : Nat.blt (wordW cw.w a * wordW cw.w b) (pow2W cw.w) with
      | false => dsimp only [ValOutcome.Refines]
      | true =>
        dsimp only [ValOutcome.Refines]
        rw [wordW_of_lt ((nat_blt_iff _ _).1 hLt)]

/-- Generalized width-parametric alignment mask annihilation:
`((0 -_w (x <<<_w sh)) &_w (2 ^ sh - 1)) ⊑ 0` for `sh < w` and safe `x`.
Witness fields: `n0 = x`, `n1 = shId`, `n2 = zeroId`, `n3 = maskId`,
`n4 = shlId`, `fIdx = negId`, `imm0 = sh`. -/
@[expose] def specNegShlMaskZero : OpenRuleSpec CoreRuleWitness where
  ruleId := 20
  polarity := .refines
  check := fun arena _ safe lhs rhs cw =>
    Nat.blt cw.imm0 cw.w &&
    isKnownSafe arena safe cw.n0 &&
    checkCoreLit arena cw.n1 cw.w cw.imm0 &&
    checkCoreLit arena cw.n2 cw.w 0 &&
    checkCoreLit arena cw.n3 cw.w (pow2W cw.imm0 - 1) &&
    checkCoreBin1 arena cw.n4 (CoreOp.shl cw.w) cw.n0 cw.n1 &&
    checkCoreBin1 arena cw.fIdx (CoreOp.subWrap cw.w) cw.n2 cw.n4 &&
    checkCoreBin1 arena lhs (CoreOp.land cw.w) cw.fIdx cw.n3 &&
    Nat.beq rhs cw.n2

theorem specNegShlMaskZero_sound :
    OpenRuleSound CoreRuleWitness specNegShlMaskZero := by
  intro env arena _ safe lhs rhs cw _ hSafe hChk
  have hRhs := nat_eq_of_beq (bool_and_right hChk)
  have c7 := bool_and_left hChk
  have hLhs := checkCoreBin1_eval env arena (bool_and_right c7)
  have c6 := bool_and_left c7
  have hNeg := checkCoreBin1_eval env arena (bool_and_right c6)
  have c5 := bool_and_left c6
  have hShl := checkCoreBin1_eval env arena (bool_and_right c5)
  have c4 := bool_and_left c5
  have hLitMask := checkCoreLit_eval env arena (bool_and_right c4)
  have c3 := bool_and_left c4
  have hLit0 := checkCoreLit_eval env arena (bool_and_right c3)
  have c2 := bool_and_left c3
  have hLitSh := checkCoreLit_eval env arena (bool_and_right c2)
  have c1 := bool_and_left c2
  have hSx := isKnownSafe_sound env arena hSafe (bool_and_right c1)
  have hShLt := (nat_blt_iff cw.imm0 cw.w).1 (bool_and_left c1)
  dsimp only [specNegShlMaskZero, ValOutcome.evalRel, CoreOp.land,
    CoreOp.subWrap, CoreOp.shl]
  rw [hRhs, hLhs, hNeg, hShl, hLit0, hLitMask, hLitSh]
  cases hX : evalCoreNode env arena cw.n0 with
  | trap _ => rw [hX] at hSx; exact False.elim hSx
  | immediateUB => rw [hX] at hSx; exact False.elim hSx
  | poison => exact True.intro
  | ok v =>
    dsimp only [evalCoreOp, CoreOp.land, CoreOp.subWrap, CoreOp.shl,
      evalBitOpW, withArg2, evalBinaryW, ValOutcome.seq2, ValOutcome.bind,
      evalArithAtomW, ValOutcome.Refines]
    repeat rw [wordW_idem]
    rw [wordW_of_lt (pow2W_pos cw.w)]
    exact core_neg_shl_mask_zero hShLt

/-- Pure computable default spec list (`21` width-parameterized rules, zero
`Prop` fields). -/
@[expose] def coreRuleSpecs : List (OpenRuleSpec CoreRuleWitness) :=
  [ specAddZero,
    specAddZeroLeft,
    specSubZero,
    specMulOne,
    specAndAllOnes,
    specAddComm,
    specAndComm,
    specMulComm,
    specMulPow2ToShl,
    specShrShrAdd,
    specNotSubOneToNeg,
    specMaskPow2Elide,
    specPromoteAddNuw,
    specPromoteSubNuw,
    specPromoteMulNuw,
    specLandZero,
    specMulZero,
    specDropAddNuw,
    specDropSubNuw,
    specDropMulNuw,
    specNegShlMaskZero ]

/-- Verified default `OpenRulePack CoreRuleWitness`. -/
@[expose] def coreDefaultRulePack : OpenRulePack CoreRuleWitness where
  specs := coreRuleSpecs
  sound :=
    ⟨specAddZero_sound,
     specAddZeroLeft_sound,
     specSubZero_sound,
     specMulOne_sound,
     specAndAllOnes_sound,
     specAddComm_sound,
     specAndComm_sound,
     specMulComm_sound,
     specMulPow2ToShl_sound,
     specShrShrAdd_sound,
     specNotSubOneToNeg_sound,
     specMaskPow2Elide_sound,
     specPromoteAddNuw_sound,
     specPromoteSubNuw_sound,
     specPromoteMulNuw_sound,
     specLandZero_sound,
     specMulZero_sound,
     specDropAddNuw_sound,
     specDropSubNuw_sound,
     specDropMulNuw_sound,
     specNegShlMaskZero_sound,
     True.intro⟩

/-! ## 5. Log-Depth Open DAG Checker (`verifyOpenDagGoal`) & Bridge -/

structure OpenClaim where
  rel : RelKind
  lhs : Nat
  rhs : Nat

structure OpenCheckState where
  prv     : IdxTrie OpenClaim
  safe    : IdxTrie Nat
  lastOpt : Option OpenClaim

inductive OpenStep (W : Type) where
  | refl (nid : Nat)
  | symm (pIdx : Nat)
  | trans (p1 p2 : Nat)
  | congUn (lhs rhs p0 : Nat)
  | congBin (lhs rhs p0 p1 : Nat)
  | congTer (lhs rhs p0 p1 p2 : Nat)
  | markSafe (nid : Nat)
  | applyRule (ruleId lhs rhs : Nat) (witness : W)

@[expose] def OpenClaimHolds (env : Nat → Nat) (arena : IdxTrie CoreNode)
    (cl : OpenClaim) : Prop :=
  ValOutcome.evalRel cl.rel
    (evalCoreNode env arena cl.lhs)
    (evalCoreNode env arena cl.rhs)

@[expose] def OpenCheckStateInv (env : Nat → Nat) (arena : IdxTrie CoreNode)
    (st : OpenCheckState) : Prop :=
  (∀ p cl, rawTreeGetFuel 17 st.prv p = some cl → OpenClaimHolds env arena cl) ∧
  SafeTrieHolds env arena st.safe ∧
  (∀ cl, st.lastOpt = some cl → OpenClaimHolds env arena cl)

@[expose] noncomputable def checkOpenStep {W : Type} (specs : List (OpenRuleSpec W))
    (arena : IdxTrie CoreNode) (ctx : IdxTrie CoreFact)
    (st : OpenCheckState) (slot : Nat) (step : OpenStep W) :
    Option OpenCheckState :=
  match step with
  | .refl nid =>
    let cl : OpenClaim := ⟨.eqExact, nid, nid⟩
    some ⟨idxTrieSet st.prv slot cl, autoUpdateSafe arena st.safe nid, some cl⟩
  | .symm pIdx =>
    match idxTrieGet st.prv pIdx with
    | none => none
    | some cp =>
      match cp.rel with
      | .refines => none
      | .eqExact =>
        let cl : OpenClaim := ⟨.eqExact, cp.rhs, cp.lhs⟩
        some ⟨idxTrieSet st.prv slot cl, autoUpdateSafe arena st.safe cp.lhs,
              some cl⟩
  | .trans p1 p2 =>
    match idxTrieGet st.prv p1 with
    | none => none
    | some c1 =>
      match idxTrieGet st.prv p2 with
      | none => none
      | some c2 =>
        match Nat.beq c1.rhs c2.lhs with
        | false => none
        | true =>
          let cl : OpenClaim :=
            ⟨RelKind.join c1.rel c2.rel, c1.lhs, c2.rhs⟩
          some ⟨idxTrieSet st.prv slot cl, autoUpdateSafe arena st.safe c2.rhs,
                some cl⟩
  | .congUn lhs rhs p0 =>
    match getCoreUnOp arena lhs with
    | none => none
    | some (op1, a0) =>
      match idxTrieGet st.prv p0 with
      | none => none
      | some c0 =>
        match checkCoreUn1 arena rhs op1 c0.rhs && Nat.beq c0.lhs a0 with
        | false => none
        | true =>
          match c0.rel with
          | .eqExact =>
            let cl : OpenClaim := ⟨.eqExact, lhs, rhs⟩
            some ⟨idxTrieSet st.prv slot cl, autoUpdateSafe arena st.safe rhs,
                  some cl⟩
          | .refines =>
            match op1.tag.isPoisonMonotone && op1.tag.isTrapFree &&
                  isKnownSafe arena st.safe c0.rhs with
            | false => none
            | true =>
              let cl : OpenClaim := ⟨.refines, lhs, rhs⟩
              some ⟨idxTrieSet st.prv slot cl, autoUpdateSafe arena st.safe rhs,
                    some cl⟩
  | .congBin lhs rhs p0 p1 =>
    match getCoreBinOp arena lhs with
    | none => none
    | some (op1, a0, a1) =>
      match idxTrieGet st.prv p0 with
      | none => none
      | some c0 =>
        match idxTrieGet st.prv p1 with
        | none => none
        | some c1 =>
          match checkCoreBin1 arena rhs op1 c0.rhs c1.rhs &&
                Nat.beq c0.lhs a0 && Nat.beq c1.lhs a1 with
          | false => none
          | true =>
            match RelKind.join c0.rel c1.rel with
            | .eqExact =>
              let cl : OpenClaim := ⟨.eqExact, lhs, rhs⟩
              some ⟨idxTrieSet st.prv slot cl, autoUpdateSafe arena st.safe rhs,
                    some cl⟩
            | .refines =>
              match op1.tag.isPoisonMonotone && op1.tag.isTrapFree &&
                    isKnownSafe arena st.safe c0.rhs &&
                    isKnownSafe arena st.safe c1.rhs with
              | false => none
              | true =>
                let cl : OpenClaim := ⟨.refines, lhs, rhs⟩
                some ⟨idxTrieSet st.prv slot cl,
                      autoUpdateSafe arena st.safe rhs, some cl⟩
  | .congTer lhs rhs p0 p1 p2 =>
    match getCoreTerOp arena lhs with
    | none => none
    | some (op1, a0, a1, a2) =>
      match idxTrieGet st.prv p0 with
      | none => none
      | some c0 =>
        match idxTrieGet st.prv p1 with
        | none => none
        | some c1 =>
          match idxTrieGet st.prv p2 with
          | none => none
          | some c2 =>
            match checkCoreTer1 arena rhs op1 c0.rhs c1.rhs c2.rhs &&
                  Nat.beq c0.lhs a0 && Nat.beq c1.lhs a1 &&
                  Nat.beq c2.lhs a2 with
            | false => none
            | true =>
              match RelKind.join c0.rel (RelKind.join c1.rel c2.rel) with
              | .eqExact =>
                let cl : OpenClaim := ⟨.eqExact, lhs, rhs⟩
                some ⟨idxTrieSet st.prv slot cl,
                      autoUpdateSafe arena st.safe rhs, some cl⟩
              | .refines =>
                match op1.tag.isPoisonMonotone && op1.tag.isTrapFree &&
                      isKnownSafe arena st.safe c0.rhs &&
                      isKnownSafe arena st.safe c1.rhs &&
                      isKnownSafe arena st.safe c2.rhs with
                | false => none
                | true =>
                  let cl : OpenClaim := ⟨.refines, lhs, rhs⟩
                  some ⟨idxTrieSet st.prv slot cl,
                        autoUpdateSafe arena st.safe rhs, some cl⟩
  | .markSafe nid =>
    match checkNodeSafeOneStep arena st.safe nid with
    | false => none
    | true => some ⟨st.prv, idxTrieSet st.safe nid nid, st.lastOpt⟩
  | .applyRule ruleId lhs rhs witness =>
    match checkOpenRuleById specs arena ctx st.safe ruleId lhs rhs witness with
    | none => none
    | some pol =>
      let cl : OpenClaim := ⟨pol, lhs, rhs⟩
      some ⟨idxTrieSet st.prv slot cl, autoUpdateSafe arena st.safe rhs, some cl⟩

/-- Verify a balanced `BinSeq (Nat × OpenStep W)` certificate against `specs`,
`arena`, and `ctx` in `O(log S)` stack depth. -/
@[expose] noncomputable def verifyOpenDagGoal {W : Type} (specs : List (OpenRuleSpec W))
    (arena : IdxTrie CoreNode) (ctx : IdxTrie CoreFact)
    (steps : BinSeq (Nat × OpenStep W))
    (lhsId rhsId : Nat) (reqRel : RelKind) : Bool :=
  match
    binSeqFoldOpt
      (fun st item => checkOpenStep specs arena ctx st item.1 item.2)
      steps ⟨.leaf, .leaf, none⟩
  with
  | none => false
  | some stOut =>
    match stOut.lastOpt with
    | none => false
    | some cl =>
      Nat.beq cl.lhs lhsId && Nat.beq cl.rhs rhsId &&
      RelKind.satisfies cl.rel reqRel

private theorem relKind_join_eqExact_left {r1 r2 : RelKind}
    (h : RelKind.join r1 r2 = .eqExact) : r1 = .eqExact := by
  cases r1 with
  | eqExact => rfl
  | refines => cases r2 <;> nomatch h

private theorem relKind_join_eqExact_right {r1 r2 : RelKind}
    (h : RelKind.join r1 r2 = .eqExact) : r2 = .eqExact := by
  cases r1 with
  | refines => cases r2 <;> nomatch h
  | eqExact =>
    cases r2 with
    | eqExact => rfl
    | refines => nomatch h

private theorem openCheckStateInv_pushClaim (env : Nat → Nat)
    (arena : IdxTrie CoreNode) {st : OpenCheckState}
    (hInv : OpenCheckStateInv env arena st) (slot : Nat) (cl : OpenClaim)
    (hCl : OpenClaimHolds env arena cl) (safeTarget : Nat) :
    OpenCheckStateInv env arena
      ⟨idxTrieSet st.prv slot cl, autoUpdateSafe arena st.safe safeTarget,
       some cl⟩ :=
  ⟨fun p c hGet => by
    cases rawTreeGetFuel_set_cases 17 st.prv (idxToPos16 slot) p cl c hGet with
    | inl hEq => rw [hEq]; exact hCl
    | inr hOld => exact hInv.1 p c hOld,
   autoUpdateSafe_holds env arena hInv.2.1 safeTarget,
   fun c hSome => by injection hSome with hEq; rw [← hEq]; exact hCl⟩

theorem checkOpenStep_sound {W : Type} (specs : List (OpenRuleSpec W))
    (hSpecs : OpenSpecsSound specs) (env : Nat → Nat)
    (arena : IdxTrie CoreNode) (ctx : IdxTrie CoreFact)
    (hCtx : CoreCtxTrieHolds env arena ctx) {st st' : OpenCheckState}
    (hInv : OpenCheckStateInv env arena st) (slot : Nat) (step : OpenStep W)
    (hOk : checkOpenStep specs arena ctx st slot step = some st') :
    OpenCheckStateInv env arena st' := by
  revert hOk
  cases step with
  | refl nid =>
    intro h; injection h with hStEq; rw [← hStEq]
    exact openCheckStateInv_pushClaim env arena hInv slot ⟨.eqExact, nid, nid⟩
      rfl nid
  | symm pIdx =>
    dsimp only [checkOpenStep]
    cases hP : idxTrieGet st.prv pIdx with
    | none => intro h; nomatch h
    | some cp =>
      dsimp only
      have hCp := hInv.1 (idxToPos16 pIdx) cp hP
      cases hR : cp.rel with
      | refines => intro h; nomatch h
      | eqExact =>
        dsimp only
        intro h; injection h with hStEq; rw [← hStEq]
        dsimp only [OpenClaimHolds] at hCp
        rw [hR] at hCp
        exact openCheckStateInv_pushClaim env arena hInv slot
          ⟨.eqExact, cp.rhs, cp.lhs⟩ (ValOutcome.evalRel_symm hCp) cp.lhs
  | trans p1 p2 =>
    dsimp only [checkOpenStep]
    cases hP1 : idxTrieGet st.prv p1 with
    | none => intro h; nomatch h
    | some c1 =>
      dsimp only
      cases hP2 : idxTrieGet st.prv p2 with
      | none => intro h; nomatch h
      | some c2 =>
        dsimp only
        cases hM : Nat.beq c1.rhs c2.lhs with
        | false => intro h; nomatch h
        | true =>
          dsimp only; intro h; injection h with hStEq; rw [← hStEq]
          have h1 := hInv.1 (idxToPos16 p1) c1 hP1
          have h2 := hInv.1 (idxToPos16 p2) c2 hP2
          dsimp only [OpenClaimHolds] at h1 h2
          rw [nat_eq_of_beq hM] at h1
          exact openCheckStateInv_pushClaim env arena hInv slot
            ⟨RelKind.join c1.rel c2.rel, c1.lhs, c2.rhs⟩
            (ValOutcome.evalRel_trans h1 h2) c2.rhs
  | congUn lhs rhs p0 =>
    dsimp only [checkOpenStep]
    cases hU1 : getCoreUnOp arena lhs with
    | none => intro h; nomatch h
    | some u1 =>
      cases u1 with
      | mk op1 a0 =>
        dsimp only
        cases hP0 : idxTrieGet st.prv p0 with
        | none => intro h; nomatch h
        | some c0 =>
          dsimp only
          cases hChk : (checkCoreUn1 arena rhs op1 c0.rhs &&
                        Nat.beq c0.lhs a0) with
          | false => intro h; nomatch h
          | true =>
            dsimp only
            have hRhs := checkCoreUn1_eval env arena (bool_and_left hChk)
            have hc0 := hInv.1 (idxToPos16 p0) c0 hP0
            dsimp only [OpenClaimHolds] at hc0
            rw [nat_eq_of_beq (bool_and_right hChk)] at hc0
            cases hR0 : c0.rel with
            | eqExact =>
              rw [hR0] at hc0; dsimp only
              intro h; injection h with hStEq; rw [← hStEq]
              have hCl : OpenClaimHolds env arena ⟨.eqExact, lhs, rhs⟩ := by
                dsimp only [OpenClaimHolds]
                rw [getCoreUnOp_eval env arena hU1, hRhs]
                exact evalCoreOp_cong_eqExact env op1 (congrArg (· :: []) hc0)
              exact openCheckStateInv_pushClaim env arena hInv slot
                ⟨.eqExact, lhs, rhs⟩ hCl rhs
            | refines =>
              rw [hR0] at hc0; dsimp only
              cases hCond :
                (op1.tag.isPoisonMonotone && op1.tag.isTrapFree &&
                 isKnownSafe arena st.safe c0.rhs) with
              | false => intro h; nomatch h
              | true =>
                dsimp only; intro h; injection h with hStEq; rw [← hStEq]
                have hS0 :=
                  isKnownSafe_sound env arena hInv.2.1 (bool_and_right hCond)
                have cM := bool_and_left hCond
                have hMono := bool_and_left cM
                have hTf := bool_and_right cM
                have hCl : OpenClaimHolds env arena ⟨.refines, lhs, rhs⟩ := by
                  dsimp only [OpenClaimHolds, ValOutcome.evalRel]
                  rw [getCoreUnOp_eval env arena hU1, hRhs]
                  exact evalCoreOp_cong_refines env op1 hMono hTf
                    ⟨hc0, rfl⟩ ⟨hS0, True.intro⟩
                exact openCheckStateInv_pushClaim env arena hInv slot
                  ⟨.refines, lhs, rhs⟩ hCl rhs
  | congBin lhs rhs p0 p1 =>
    dsimp only [checkOpenStep]
    cases hB1 : getCoreBinOp arena lhs with
    | none => intro h; nomatch h
    | some u1 =>
      cases u1 with
      | mk op1 aa =>
        cases aa with
        | mk a0 a1 =>
          dsimp only
          cases hP0 : idxTrieGet st.prv p0 with
          | none => intro h; nomatch h
          | some c0 =>
            dsimp only
            cases hP1 : idxTrieGet st.prv p1 with
            | none => intro h; nomatch h
            | some c1 =>
              dsimp only
              cases hChk :
                (checkCoreBin1 arena rhs op1 c0.rhs c1.rhs &&
                 Nat.beq c0.lhs a0 && Nat.beq c1.lhs a1) with
              | false => intro h; nomatch h
              | true =>
                dsimp only
                have ha1 := nat_eq_of_beq (bool_and_right hChk)
                have q1 := bool_and_left hChk
                have ha0 := nat_eq_of_beq (bool_and_right q1)
                have hRhs := checkCoreBin1_eval env arena (bool_and_left q1)
                have hc0 := hInv.1 (idxToPos16 p0) c0 hP0
                have hc1 := hInv.1 (idxToPos16 p1) c1 hP1
                dsimp only [OpenClaimHolds] at hc0 hc1
                rw [ha0] at hc0; rw [ha1] at hc1
                cases hJ : RelKind.join c0.rel c1.rel with
                | eqExact =>
                  dsimp only; intro h; injection h with hStEq; rw [← hStEq]
                  have hR0 := relKind_join_eqExact_left hJ
                  have hR1 := relKind_join_eqExact_right hJ
                  rw [hR0] at hc0; rw [hR1] at hc1
                  have hCl : OpenClaimHolds env arena ⟨.eqExact, lhs, rhs⟩ := by
                    dsimp only [OpenClaimHolds, ValOutcome.evalRel]
                    rw [getCoreBinOp_eval env arena hB1, hRhs, hc0, hc1]
                  exact openCheckStateInv_pushClaim env arena hInv slot
                    ⟨.eqExact, lhs, rhs⟩ hCl rhs
                | refines =>
                  dsimp only
                  cases hCond :
                    (op1.tag.isPoisonMonotone && op1.tag.isTrapFree &&
                     isKnownSafe arena st.safe c0.rhs &&
                     isKnownSafe arena st.safe c1.rhs) with
                  | false => intro h; nomatch h
                  | true =>
                    dsimp only; intro h; injection h with hStEq; rw [← hStEq]
                    have hS1 :=
                      isKnownSafe_sound env arena hInv.2.1 (bool_and_right hCond)
                    have c2 := bool_and_left hCond
                    have hS0 :=
                      isKnownSafe_sound env arena hInv.2.1 (bool_and_right c2)
                    have cM := bool_and_left c2
                    have hMono := bool_and_left cM
                    have hTf := bool_and_right cM
                    have hCl :
                        OpenClaimHolds env arena ⟨.refines, lhs, rhs⟩ := by
                      dsimp only [OpenClaimHolds, ValOutcome.evalRel]
                      rw [getCoreBinOp_eval env arena hB1, hRhs]
                      exact evalCoreOp_cong_refines env op1 hMono hTf
                        ⟨ValOutcome.evalRel_upgrade (r2 := .refines)
                           (by cases c0.rel <;> rfl) hc0,
                         ValOutcome.evalRel_upgrade (r2 := .refines)
                           (by cases c1.rel <;> rfl) hc1, rfl⟩
                        ⟨hS0, hS1, True.intro⟩
                    exact openCheckStateInv_pushClaim env arena hInv slot
                      ⟨.refines, lhs, rhs⟩ hCl rhs
  | congTer lhs rhs p0 p1 p2 =>
    dsimp only [checkOpenStep]
    cases hT1 : getCoreTerOp arena lhs with
    | none => intro h; nomatch h
    | some u1 =>
      cases u1 with
      | mk op1 aa =>
        cases aa with
        | mk a0 aa1 =>
          cases aa1 with
          | mk a1 a2 =>
            dsimp only
            cases hP0 : idxTrieGet st.prv p0 with
            | none => intro h; nomatch h
            | some c0 =>
              dsimp only
              cases hP1 : idxTrieGet st.prv p1 with
              | none => intro h; nomatch h
              | some c1 =>
                dsimp only
                cases hP2 : idxTrieGet st.prv p2 with
                | none => intro h; nomatch h
                | some c2 =>
                  dsimp only
                  cases hChk :
                    (checkCoreTer1 arena rhs op1 c0.rhs c1.rhs c2.rhs &&
                     Nat.beq c0.lhs a0 && Nat.beq c1.lhs a1 &&
                     Nat.beq c2.lhs a2) with
                  | false => intro h; nomatch h
                  | true =>
                    dsimp only
                    have ha2 := nat_eq_of_beq (bool_and_right hChk)
                    have q2 := bool_and_left hChk
                    have ha1 := nat_eq_of_beq (bool_and_right q2)
                    have q1 := bool_and_left q2
                    have ha0 := nat_eq_of_beq (bool_and_right q1)
                    have hRhs := checkCoreTer1_eval env arena (bool_and_left q1)
                    have hc0 := hInv.1 (idxToPos16 p0) c0 hP0
                    have hc1 := hInv.1 (idxToPos16 p1) c1 hP1
                    have hc2 := hInv.1 (idxToPos16 p2) c2 hP2
                    dsimp only [OpenClaimHolds] at hc0 hc1 hc2
                    rw [ha0] at hc0; rw [ha1] at hc1; rw [ha2] at hc2
                    cases hJ :
                      RelKind.join c0.rel (RelKind.join c1.rel c2.rel) with
                    | eqExact =>
                      dsimp only; intro h; injection h with hStEq; rw [← hStEq]
                      have hR0 := relKind_join_eqExact_left hJ
                      have hJ12 := relKind_join_eqExact_right hJ
                      have hR1 := relKind_join_eqExact_left hJ12
                      have hR2 := relKind_join_eqExact_right hJ12
                      rw [hR0] at hc0; rw [hR1] at hc1; rw [hR2] at hc2
                      have hCl :
                          OpenClaimHolds env arena ⟨.eqExact, lhs, rhs⟩ := by
                        dsimp only [OpenClaimHolds, ValOutcome.evalRel]
                        rw [getCoreTerOp_eval env arena hT1, hRhs, hc0, hc1, hc2]
                      exact openCheckStateInv_pushClaim env arena hInv slot
                        ⟨.eqExact, lhs, rhs⟩ hCl rhs
                    | refines =>
                      dsimp only
                      cases hCond :
                        (op1.tag.isPoisonMonotone && op1.tag.isTrapFree &&
                         isKnownSafe arena st.safe c0.rhs &&
                         isKnownSafe arena st.safe c1.rhs &&
                         isKnownSafe arena st.safe c2.rhs) with
                      | false => intro h; nomatch h
                      | true =>
                        dsimp only; intro h; injection h with hStEq; rw [← hStEq]
                        have hS2 :=
                          isKnownSafe_sound env arena hInv.2.1
                            (bool_and_right hCond)
                        have c3 := bool_and_left hCond
                        have hS1 :=
                          isKnownSafe_sound env arena hInv.2.1
                            (bool_and_right c3)
                        have c2b := bool_and_left c3
                        have hS0 :=
                          isKnownSafe_sound env arena hInv.2.1
                            (bool_and_right c2b)
                        have cM := bool_and_left c2b
                        have hMono := bool_and_left cM
                        have hTf := bool_and_right cM
                        have hCl :
                            OpenClaimHolds env arena ⟨.refines, lhs, rhs⟩ := by
                          dsimp only [OpenClaimHolds, ValOutcome.evalRel]
                          rw [getCoreTerOp_eval env arena hT1, hRhs]
                          exact evalCoreOp_cong_refines env op1 hMono hTf
                            ⟨ValOutcome.evalRel_upgrade (r2 := .refines)
                               (by cases c0.rel <;> rfl) hc0,
                             ValOutcome.evalRel_upgrade (r2 := .refines)
                               (by cases c1.rel <;> rfl) hc1,
                             ValOutcome.evalRel_upgrade (r2 := .refines)
                               (by cases c2.rel <;> rfl) hc2, rfl⟩
                            ⟨hS0, hS1, hS2, True.intro⟩
                        exact openCheckStateInv_pushClaim env arena hInv slot
                          ⟨.refines, lhs, rhs⟩ hCl rhs
  | markSafe nid =>
    dsimp only [checkOpenStep]
    cases hS : checkNodeSafeOneStep arena st.safe nid with
    | false => intro h; nomatch h
    | true =>
      dsimp only; intro h; injection h with hStEq; rw [← hStEq]
      refine ⟨hInv.1, fun p c hGet => ?_, hInv.2.2⟩
      cases rawTreeGetFuel_set_cases 17 st.safe (idxToPos16 nid) p nid c hGet with
      | inl hEq => rw [hEq]; exact checkNodeSafeOneStep_sound env arena hInv.2.1 hS
      | inr hOld => exact hInv.2.1 p c hOld
  | applyRule ruleId lhs rhs witness =>
    dsimp only [checkOpenStep]
    cases hR :
      checkOpenRuleById specs arena ctx st.safe ruleId lhs rhs witness with
    | none => intro h; nomatch h
    | some pol =>
      dsimp only; intro h; injection h with hStEq; rw [← hStEq]
      have hCl :=
        checkOpenRuleById_sound specs hSpecs env arena ctx st.safe ruleId lhs rhs
          witness pol hCtx hInv.2.1 hR
      exact openCheckStateInv_pushClaim env arena hInv slot ⟨pol, lhs, rhs⟩
        hCl rhs

/-- Master soundness theorem for `verifyOpenDagGoal`. -/
theorem verifyOpenDagGoal_sound {W : Type} (specs : List (OpenRuleSpec W))
    (hSpecs : OpenSpecsSound specs) (env : Nat → Nat)
    (arena : IdxTrie CoreNode) (ctx : IdxTrie CoreFact)
    (steps : BinSeq (Nat × OpenStep W)) (lhsId rhsId : Nat)
    (reqRel : RelKind) (hCtx : CoreCtxTrieHolds env arena ctx)
    (hGoal : verifyOpenDagGoal specs arena ctx steps lhsId rhsId reqRel = true) :
    ValOutcome.evalRel reqRel
      (evalCoreNode env arena lhsId)
      (evalCoreNode env arena rhsId) := by
  dsimp only [verifyOpenDagGoal] at hGoal
  have hStepInv :
      ∀ (st : OpenCheckState) (item : Nat × OpenStep W) (st' : OpenCheckState),
        OpenCheckStateInv env arena st →
        checkOpenStep specs arena ctx st item.1 item.2 = some st' →
        OpenCheckStateInv env arena st' :=
    fun st item st' hI hS =>
      checkOpenStep_sound specs hSpecs env arena ctx hCtx hI item.1 item.2 hS
  have hInit : OpenCheckStateInv env arena ⟨.leaf, .leaf, none⟩ :=
    ⟨(fun p _ h => by rw [rawTreeGetFuel_leaf 17 p] at h; nomatch h),
     safeLeaf_holds env arena,
     (fun _ h => by nomatch h)⟩
  cases hFold :
    binSeqFoldOpt
      (fun st item => checkOpenStep specs arena ctx st item.1 item.2)
      steps ⟨.leaf, .leaf, none⟩ with
  | none => rw [hFold] at hGoal; nomatch hGoal
  | some stOut =>
    rw [hFold] at hGoal
    dsimp only at hGoal
    have hOut := binSeqFoldOptFuel_inv hStepInv 17 steps ⟨.leaf, .leaf, none⟩
      stOut hInit hFold
    cases hLast : stOut.lastOpt with
    | none => rw [hLast] at hGoal; nomatch hGoal
    | some cl =>
      rw [hLast] at hGoal
      dsimp only at hGoal
      have hSat := bool_and_right hGoal
      have c1 := bool_and_left hGoal
      have hCl := hOut.2.2 cl hLast
      dsimp only [OpenClaimHolds] at hCl
      rw [nat_eq_of_beq (bool_and_left c1),
          nat_eq_of_beq (bool_and_right c1)] at hCl
      exact ValOutcome.evalRel_upgrade hSat hCl

/-- Direct `.refines` corollary of `verifyOpenDagGoal_sound`. -/
theorem verifyOpenDagGoal_sound_refines {W : Type}
    (specs : List (OpenRuleSpec W)) (hSpecs : OpenSpecsSound specs)
    (env : Nat → Nat) (arena : IdxTrie CoreNode) (ctx : IdxTrie CoreFact)
    (steps : BinSeq (Nat × OpenStep W)) (lhsId rhsId : Nat)
    (hCtx : CoreCtxTrieHolds env arena ctx)
    (hGoal : verifyOpenDagGoal specs arena ctx steps lhsId rhsId .refines = true) :
    ValOutcome.Refines
      (evalCoreNode env arena lhsId)
      (evalCoreNode env arena rhsId) :=
  verifyOpenDagGoal_sound specs hSpecs env arena ctx steps lhsId rhsId
    .refines hCtx hGoal

/-- Bridge soundness theorem lifting a verified `TreeCert` DAG certificate into
four-point `ValOutcome.evalRel` over `coreArenaOfDagArena`. -/
theorem verifyTreeDagGoal_to_valOutcome_sound (env : Nat → Nat)
    (arena : IdxTrie DagNode) (ctx : IdxTrie CtxFact)
    (steps : BinSeq (Nat × TreeStep)) (lhsId rhsId : Nat)
    (reqRel : RelKind) (hCtx : TreeCtxTrieHolds env arena ctx)
    (hGoal : verifyTreeDagGoal arena ctx steps lhsId rhsId reqRel = true) :
    ValOutcome.evalRel reqRel
      (evalCoreNode env (coreArenaOfDagArena arena) lhsId)
      (evalCoreNode env (coreArenaOfDagArena arena) rhsId) := by
  have hTree :=
    verifyTreeDagGoal_sound env arena ctx steps lhsId rhsId reqRel hCtx hGoal
  rw [evalCoreNode_of_treeArena, evalCoreNode_of_treeArena]
  exact (ValOutcome.ofPoisonOr_evalRel_iff reqRel _ _).2 hTree

end Anneal.Backend.Core

end
