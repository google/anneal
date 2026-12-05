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
public import Init.Data.List.Basic
public import Init.Data.Option.Basic
public import Trusted.Framework
public import Anneal.InitLemmas
public import Anneal.PTree
public import Anneal.Framework.StepWp
public import Anneal.Hybrid
public import Anneal.Backend.Rules
public import Anneal.Backend.CtxFact
public import Anneal.Backend.CongruenceDagCtx
public import Anneal.Backend.PassRefines
public import Anneal.Backend.TreeCert.Data
public import Anneal.Backend.TreeCert
public import Anneal.Backend.Core.ValOutcome
public import Anneal.Backend.Core.OpTag
public import Anneal.Backend.Core.OpenRulePack

public section

/-!
# Dominator-Scoped Guard Subsumption & `BoolCertCut` Gates
# (`Anneal.Backend.Core.DomSubsume`)

Builds CFG-dominator context propagation and `StepWp.BoolCertCut`-sealed
verification gates on top of `Anneal.Backend.Core.OpenRulePack` and
`Anneal.Backend.TreeCert`:

1. **Width-Parameterized Guards (`CoreGuard`) & Subsumption:** Strictly
   evaluating guards (`bindStrict`, turning `.poison` into `.immediateUB`),
   converting satisfied guards (`guardToFact_sound`),
   and discharging downstream guards via `factSubsumesFact` + `SafeTrieHolds`
   (ensuring no deterministic `.trap` on guard operands is silently elided).
2. **Certified Dominator Tree (`DomTreeCert`) & Path Soundness:** Validates
   acyclic strict-rank `idom` certificates (`checkRange16`) and edge dominance
   (`dominates (idom v) u` for every CFG edge `u -> v`), proving
   `checkDomTree_path_sound` by structural induction on arbitrary cyclic CFG
   paths (`ValidRevPath`).
3. **Dominator-Scoped Verification Gates (`domSubsumeGate` /
   `treeDomSubsumeGate`):** Combines CFG reachability, dominator
   inheritance, and `O(log N + log S)` DAG receipts (`BoolCertCut`).
-/

namespace Anneal.Backend.Core

open Trusted.Framework Anneal.InitLemmas Anneal.PTree Anneal.Hybrid
open Anneal.Backend

/-! ## 1. Width-Parameterized `CoreGuard`, `guardToFact`, & Subsumption -/

/-- Runtime guard condition at explicit bitwidth `w` evaluated via observing
`ValOutcome.bindStrict`. -/
inductive CoreGuard where
  | addNoOverflow (w lid rid : Nat)
  | subNoUnderflow (lid rid : Nat)
  | mulNoOverflow (w lid rid : Nat)
  | shiftLtWidth (w amtId : Nat)
  | ltPow2 (nid exp : Nat)
  | nonzero (nid : Nat)

/-- Embed a 64-bit `Anneal.Backend.GuardCond` into `CoreGuard`. -/
@[expose] def CoreGuard.ofGuardCond64 : GuardCond → CoreGuard
  | .addNoOverflow lid rid => .addNoOverflow 64 lid rid
  | .subNoUnderflow lid rid => .subNoUnderflow lid rid
  | .shiftLt64 amtId => .shiftLtWidth 64 amtId
  | .ltPow2 nid exp => .ltPow2 nid exp

@[expose] def CoreGuard.tag : CoreGuard → Nat
  | .addNoOverflow _ _ _ => 0
  | .subNoUnderflow _ _ => 1
  | .mulNoOverflow _ _ _ => 2
  | .shiftLtWidth _ _ => 3
  | .ltPow2 _ _ => 4
  | .nonzero _ => 5

@[expose] def CoreGuard.arg0 : CoreGuard → Nat
  | .addNoOverflow w _ _ => w
  | .subNoUnderflow l _ => l
  | .mulNoOverflow w _ _ => w
  | .shiftLtWidth w _ => w
  | .ltPow2 n _ => n
  | .nonzero n => n

@[expose] def CoreGuard.arg1 : CoreGuard → Nat
  | .addNoOverflow _ l _ => l
  | .subNoUnderflow _ r => r
  | .mulNoOverflow _ l _ => l
  | .shiftLtWidth _ a => a
  | .ltPow2 _ e => e
  | .nonzero _ => 0

@[expose] def CoreGuard.arg2 : CoreGuard → Nat
  | .addNoOverflow _ _ r => r
  | .subNoUnderflow _ _ => 0
  | .mulNoOverflow _ _ r => r
  | .shiftLtWidth _ _ => 0
  | .ltPow2 _ _ => 0
  | .nonzero _ => 0

@[expose] def CoreGuard.beq (a b : CoreGuard) : Bool :=
  Nat.beq a.tag b.tag && Nat.beq a.arg0 b.arg0 &&
  Nat.beq a.arg1 b.arg1 && Nat.beq a.arg2 b.arg2

theorem coreGuard_beq_refl (g : CoreGuard) : CoreGuard.beq g g = true := by
  cases g with
  | nonzero a =>
    dsimp only [CoreGuard.beq, CoreGuard.tag, CoreGuard.arg0, CoreGuard.arg1,
      CoreGuard.arg2]
    rw [nat_beq_refl a]; rfl
  | subNoUnderflow a b =>
    dsimp only [CoreGuard.beq, CoreGuard.tag, CoreGuard.arg0, CoreGuard.arg1,
      CoreGuard.arg2]
    rw [nat_beq_refl a, nat_beq_refl b]; rfl
  | shiftLtWidth a b =>
    dsimp only [CoreGuard.beq, CoreGuard.tag, CoreGuard.arg0, CoreGuard.arg1,
      CoreGuard.arg2]
    rw [nat_beq_refl a, nat_beq_refl b]; rfl
  | ltPow2 a b =>
    dsimp only [CoreGuard.beq, CoreGuard.tag, CoreGuard.arg0, CoreGuard.arg1,
      CoreGuard.arg2]
    rw [nat_beq_refl a, nat_beq_refl b]; rfl
  | addNoOverflow a b c =>
    dsimp only [CoreGuard.beq, CoreGuard.tag, CoreGuard.arg0, CoreGuard.arg1,
      CoreGuard.arg2]
    rw [nat_beq_refl a, nat_beq_refl b, nat_beq_refl c]; rfl
  | mulNoOverflow a b c =>
    dsimp only [CoreGuard.beq, CoreGuard.tag, CoreGuard.arg0, CoreGuard.arg1,
      CoreGuard.arg2]
    rw [nat_beq_refl a, nat_beq_refl b, nat_beq_refl c]; rfl

theorem coreGuard_eq_of_beq {a b : CoreGuard} (h : CoreGuard.beq a b = true) :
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
  | addNoOverflow _ _ _ =>
    cases b with
    | addNoOverflow _ _ _ =>
      dsimp only [CoreGuard.arg0] at hA0; dsimp only [CoreGuard.arg1] at hA1
      dsimp only [CoreGuard.arg2] at hA2
      rw [hA0, hA1, hA2]
    | subNoUnderflow _ _ => cases hTag
    | mulNoOverflow _ _ _ => cases hTag
    | shiftLtWidth _ _ => cases hTag
    | ltPow2 _ _ => cases hTag
    | nonzero _ => cases hTag
  | subNoUnderflow _ _ =>
    cases b with
    | addNoOverflow _ _ _ => cases hTag
    | subNoUnderflow _ _ =>
      dsimp only [CoreGuard.arg0] at hA0; dsimp only [CoreGuard.arg1] at hA1
      rw [hA0, hA1]
    | mulNoOverflow _ _ _ => cases hTag
    | shiftLtWidth _ _ => cases hTag
    | ltPow2 _ _ => cases hTag
    | nonzero _ => cases hTag
  | mulNoOverflow _ _ _ =>
    cases b with
    | addNoOverflow _ _ _ => cases hTag
    | subNoUnderflow _ _ => cases hTag
    | mulNoOverflow _ _ _ =>
      dsimp only [CoreGuard.arg0] at hA0; dsimp only [CoreGuard.arg1] at hA1
      dsimp only [CoreGuard.arg2] at hA2
      rw [hA0, hA1, hA2]
    | shiftLtWidth _ _ => cases hTag
    | ltPow2 _ _ => cases hTag
    | nonzero _ => cases hTag
  | shiftLtWidth _ _ =>
    cases b with
    | addNoOverflow _ _ _ => cases hTag
    | subNoUnderflow _ _ => cases hTag
    | mulNoOverflow _ _ _ => cases hTag
    | shiftLtWidth _ _ =>
      dsimp only [CoreGuard.arg0] at hA0; dsimp only [CoreGuard.arg1] at hA1
      rw [hA0, hA1]
    | ltPow2 _ _ => cases hTag
    | nonzero _ => cases hTag
  | ltPow2 _ _ =>
    cases b with
    | addNoOverflow _ _ _ => cases hTag
    | subNoUnderflow _ _ => cases hTag
    | mulNoOverflow _ _ _ => cases hTag
    | shiftLtWidth _ _ => cases hTag
    | ltPow2 _ _ =>
      dsimp only [CoreGuard.arg0] at hA0; dsimp only [CoreGuard.arg1] at hA1
      rw [hA0, hA1]
    | nonzero _ => cases hTag
  | nonzero _ =>
    cases b with
    | addNoOverflow _ _ _ => cases hTag
    | subNoUnderflow _ _ => cases hTag
    | mulNoOverflow _ _ _ => cases hTag
    | shiftLtWidth _ _ => cases hTag
    | ltPow2 _ _ => cases hTag
    | nonzero _ =>
      dsimp only [CoreGuard.arg0] at hA0; rw [hA0]

@[expose] noncomputable def coreGuardListBeq (xs0 ys0 : List CoreGuard) : Bool :=
  List.foldr
    (fun x ih ys =>
      match ys with
      | .nil => false
      | .cons y ys' => CoreGuard.beq x y && ih ys')
    (fun ys =>
      match ys with
      | .nil => true
      | .cons _ _ => false)
    xs0 ys0

theorem eq_of_coreGuardListBeq :
    ∀ (xs ys : List CoreGuard), coreGuardListBeq xs ys = true → xs = ys
  | [], [], _ => rfl
  | [], _ :: _, h => by nomatch h
  | _ :: _, [], h => by nomatch h
  | x :: xs, y :: ys, h => by
    dsimp only [coreGuardListBeq, List.foldr] at h
    rw [coreGuard_eq_of_beq (bool_and_left h),
        eq_of_coreGuardListBeq xs ys (bool_and_right h)]

/-- Evaluate one `CoreGuard` strictly against `arena` (`bindStrict`). -/
@[expose] def evalCoreGuard (env : Nat → Nat) (arena : IdxTrie CoreNode) :
    CoreGuard → ValOutcome Bool
  | .addNoOverflow w lid rid =>
    (evalCoreNode env arena lid).bindStrict fun a =>
      (evalCoreNode env arena rid).bindStrict fun b =>
        .ok (Nat.blt (a + b) (pow2W w))
  | .subNoUnderflow lid rid =>
    (evalCoreNode env arena lid).bindStrict fun a =>
      (evalCoreNode env arena rid).bindStrict fun b =>
        .ok (Nat.ble b a)
  | .mulNoOverflow w lid rid =>
    (evalCoreNode env arena lid).bindStrict fun a =>
      (evalCoreNode env arena rid).bindStrict fun b =>
        .ok (Nat.blt (a * b) (pow2W w))
  | .shiftLtWidth w amtId =>
    (evalCoreNode env arena amtId).bindStrict fun a =>
      .ok (Nat.blt a w)
  | .ltPow2 nid exp =>
    (evalCoreNode env arena nid).bindStrict fun v =>
      .ok (Nat.blt v (pow2W exp))
  | .nonzero nid =>
    (evalCoreNode env arena nid).bindStrict fun v =>
      .ok (Nat.blt 0 v)

/-- Evaluate a list of `CoreGuard`s sequentially left-to-right; any failure
yields `.trap .assertFail` while `.poison` yields `.immediateUB`. -/
@[expose] noncomputable def evalCoreGuards (env : Nat → Nat) (arena : IdxTrie CoreNode)
    (gs : List CoreGuard) : ValOutcome Unit :=
  List.foldr
    (fun g ih =>
      (evalCoreGuard env arena g).bindStrict fun ok =>
        if ok then ih else .trap .assertFail)
    (.ok ())
    gs

/-- Extract a `CoreFact` implied whenever a `CoreGuard` succeeds (`.ok true`).
-/
@[expose] def guardToFact : CoreGuard → Option CoreFact
  | .addNoOverflow w lid rid => some (.addNoOverflow w lid rid)
  | .subNoUnderflow lid rid => some (.subNoUnderflow lid rid)
  | .mulNoOverflow w lid rid => some (.mulNoOverflow w lid rid)
  | .shiftLtWidth w amtId => some (.ltConst amtId w)
  | .ltPow2 nid exp => some (.ltPow2 nid exp)
  | .nonzero nid => some (.nonzero nid)

theorem guardToFact_sound (env : Nat → Nat) (arena : IdxTrie CoreNode) :
    ∀ {g : CoreGuard} {f : CoreFact},
      guardToFact g = some f →
      evalCoreGuard env arena g = .ok true →
      CoreFactHolds env arena f
  | .addNoOverflow w lid rid, _, hF, hEv => by
    dsimp only [guardToFact] at hF
    injection hF with hEq; rw [← hEq]
    intro a b ha hb
    dsimp only [evalCoreGuard] at hEv
    rw [ha] at hEv
    dsimp only [ValOutcome.bindStrict] at hEv
    rw [hb] at hEv
    dsimp only [ValOutcome.bindStrict] at hEv
    injection hEv with hB
    exact (nat_blt_iff (a + b) (pow2W w)).1 hB
  | .subNoUnderflow lid rid, _, hF, hEv => by
    dsimp only [guardToFact] at hF
    injection hF with hEq; rw [← hEq]
    intro a b ha hb
    dsimp only [evalCoreGuard] at hEv
    rw [ha] at hEv
    dsimp only [ValOutcome.bindStrict] at hEv
    rw [hb] at hEv
    dsimp only [ValOutcome.bindStrict] at hEv
    injection hEv with hB
    exact (nat_ble_iff b a).1 hB
  | .mulNoOverflow w lid rid, _, hF, hEv => by
    dsimp only [guardToFact] at hF
    injection hF with hEq; rw [← hEq]
    intro a b ha hb
    dsimp only [evalCoreGuard] at hEv
    rw [ha] at hEv
    dsimp only [ValOutcome.bindStrict] at hEv
    rw [hb] at hEv
    dsimp only [ValOutcome.bindStrict] at hEv
    injection hEv with hB
    exact (nat_blt_iff (a * b) (pow2W w)).1 hB
  | .shiftLtWidth w amtId, _, hF, hEv => by
    dsimp only [guardToFact] at hF
    injection hF with hEq; rw [← hEq]
    intro v hv
    dsimp only [evalCoreGuard] at hEv
    rw [hv] at hEv
    dsimp only [ValOutcome.bindStrict] at hEv
    injection hEv with hB
    exact (nat_blt_iff v w).1 hB
  | .ltPow2 nid exp, _, hF, hEv => by
    dsimp only [guardToFact] at hF
    injection hF with hEq; rw [← hEq]
    intro v hv
    dsimp only [evalCoreGuard] at hEv
    rw [hv] at hEv
    dsimp only [ValOutcome.bindStrict] at hEv
    injection hEv with hB
    exact (nat_blt_iff v (pow2W exp)).1 hB
  | .nonzero nid, _, hF, hEv => by
    dsimp only [guardToFact] at hF
    injection hF with hEq; rw [← hEq]
    intro v hv
    dsimp only [evalCoreGuard] at hEv
    rw [hv] at hEv
    dsimp only [ValOutcome.bindStrict] at hEv
    injection hEv with hB
    exact (nat_blt_iff 0 v).1 hB

/-- Collect all `CoreFact`s implied by a list of satisfied `CoreGuard`s. -/
@[expose] noncomputable def guardsToFacts (gs : List CoreGuard) : List CoreFact :=
  List.foldr
    (fun g acc =>
      match guardToFact g with
      | none => acc
      | some f => f :: acc)
    [] gs

private theorem evalCoreGuards_ok_implies_head_tail {env : Nat → Nat}
    {arena : IdxTrie CoreNode} {g : CoreGuard} {gs : List CoreGuard}
    (hOk : evalCoreGuards env arena (g :: gs) = .ok ()) :
    evalCoreGuard env arena g = .ok true ∧
    evalCoreGuards env arena gs = .ok () := by
  dsimp only [evalCoreGuards, List.foldr] at hOk
  cases hG : evalCoreGuard env arena g with
  | trap _ => rw [hG] at hOk; nomatch hOk
  | poison => rw [hG] at hOk; nomatch hOk
  | immediateUB => rw [hG] at hOk; nomatch hOk
  | ok b =>
    rw [hG] at hOk
    dsimp only [ValOutcome.bindStrict] at hOk
    cases b with
    | false => nomatch hOk
    | true => exact ⟨rfl, hOk⟩

theorem guardsToFacts_sound (env : Nat → Nat) (arena : IdxTrie CoreNode) :
    ∀ (gs : List CoreGuard),
      evalCoreGuards env arena gs = .ok () →
      AllCoreFactsHold env arena (guardsToFacts gs)
  | [], _ => True.intro
  | g :: gs, hOk => by
    have ⟨hG, hRest⟩ := evalCoreGuards_ok_implies_head_tail hOk
    have hTail := guardsToFacts_sound env arena gs hRest
    dsimp only [guardsToFacts, List.foldr]
    cases hF : guardToFact g with
    | none => exact hTail
    | some f => exact ⟨guardToFact_sound env arena hF hG, hTail⟩

/-! ### Cross-Fact & Guard Subsumption (`factSubsumesFact`) -/

@[expose] def factSubsumesFact (f req : CoreFact) : Bool :=
  match req with
  | .ltPow2 nid maxExp =>
    match f with
    | .ltPow2 fnid k => Nat.beq fnid nid && Nat.ble k maxExp
    | .ltConst fnid bound => Nat.beq fnid nid && Nat.ble bound (pow2W maxExp)
    | .geConst _ _ => false
    | .nonzero _ => false
    | .addNoOverflow _ _ _ => false
    | .subNoUnderflow _ _ => false
    | .mulNoOverflow _ _ _ => false
  | .ltConst nid bound =>
    match f with
    | .ltConst fnid fb => Nat.beq fnid nid && Nat.ble fb bound
    | .ltPow2 fnid exp => Nat.beq fnid nid && Nat.ble (pow2W exp) bound
    | .geConst _ _ => false
    | .nonzero _ => false
    | .addNoOverflow _ _ _ => false
    | .subNoUnderflow _ _ => false
    | .mulNoOverflow _ _ _ => false
  | .geConst nid bound =>
    match f with
    | .geConst fnid b => Nat.beq fnid nid && Nat.ble bound b
    | .nonzero fnid => Nat.beq fnid nid && Nat.ble bound 1
    | .ltPow2 _ _ => false
    | .ltConst _ _ => false
    | .addNoOverflow _ _ _ => false
    | .subNoUnderflow _ _ => false
    | .mulNoOverflow _ _ _ => false
  | .nonzero nid =>
    match f with
    | .nonzero fnid => Nat.beq fnid nid
    | .geConst fnid b => Nat.beq fnid nid && Nat.ble 1 b
    | .ltPow2 _ _ => false
    | .ltConst _ _ => false
    | .addNoOverflow _ _ _ => false
    | .subNoUnderflow _ _ => false
    | .mulNoOverflow _ _ _ => false
  | .addNoOverflow w lid rid =>
    match f with
    | .addNoOverflow gw gl gr =>
      Nat.beq gl lid && Nat.beq gr rid && Nat.ble gw w
    | .ltPow2 _ _ => false
    | .ltConst _ _ => false
    | .geConst _ _ => false
    | .nonzero _ => false
    | .subNoUnderflow _ _ => false
    | .mulNoOverflow _ _ _ => false
  | .subNoUnderflow lid rid =>
    match f with
    | .subNoUnderflow gl gr => Nat.beq gl lid && Nat.beq gr rid
    | .ltPow2 _ _ => false
    | .ltConst _ _ => false
    | .geConst _ _ => false
    | .nonzero _ => false
    | .addNoOverflow _ _ _ => false
    | .mulNoOverflow _ _ _ => false
  | .mulNoOverflow w lid rid =>
    match f with
    | .mulNoOverflow gw gl gr =>
      Nat.beq gl lid && Nat.beq gr rid && Nat.ble gw w
    | .ltPow2 _ _ => false
    | .ltConst _ _ => false
    | .geConst _ _ => false
    | .nonzero _ => false
    | .addNoOverflow _ _ _ => false
    | .subNoUnderflow _ _ => false

theorem factSubsumesFact_sound (env : Nat → Nat) (arena : IdxTrie CoreNode) :
    ∀ {f req : CoreFact},
      CoreFactHolds env arena f →
      factSubsumesFact f req = true →
      CoreFactHolds env arena req
  | f, .ltPow2 nid maxExp, hF, hSub => by
    cases f with
    | geConst _ _ => nomatch hSub
    | nonzero _ => nomatch hSub
    | addNoOverflow _ _ _ => nomatch hSub
    | subNoUnderflow _ _ => nomatch hSub
    | mulNoOverflow _ _ _ => nomatch hSub
    | ltPow2 fnid k =>
      dsimp only [factSubsumesFact] at hSub
      have hId := nat_eq_of_beq (bool_and_left hSub)
      have hLe := (nat_ble_iff k maxExp).1 (bool_and_right hSub)
      rw [hId] at hF
      intro v hv
      exact Nat.lt_of_lt_of_le (hF v hv) (nat_two_pow_le_of_le hLe)
    | ltConst fnid bound =>
      dsimp only [factSubsumesFact] at hSub
      have hId := nat_eq_of_beq (bool_and_left hSub)
      have hLe := (nat_ble_iff bound (pow2W maxExp)).1 (bool_and_right hSub)
      rw [hId] at hF
      intro v hv
      exact Nat.lt_of_lt_of_le (hF v hv) hLe
  | f, .ltConst nid bound, hF, hSub => by
    cases f with
    | geConst _ _ => nomatch hSub
    | nonzero _ => nomatch hSub
    | addNoOverflow _ _ _ => nomatch hSub
    | subNoUnderflow _ _ => nomatch hSub
    | mulNoOverflow _ _ _ => nomatch hSub
    | ltConst fnid fb =>
      dsimp only [factSubsumesFact] at hSub
      have hId := nat_eq_of_beq (bool_and_left hSub)
      have hLe := (nat_ble_iff fb bound).1 (bool_and_right hSub)
      rw [hId] at hF
      intro v hv
      exact Nat.lt_of_lt_of_le (hF v hv) hLe
    | ltPow2 fnid exp =>
      dsimp only [factSubsumesFact] at hSub
      have hId := nat_eq_of_beq (bool_and_left hSub)
      have hLe := (nat_ble_iff (pow2W exp) bound).1 (bool_and_right hSub)
      rw [hId] at hF
      intro v hv
      exact Nat.lt_of_lt_of_le (hF v hv) hLe
  | f, .geConst nid bound, hF, hSub => by
    cases f with
    | ltPow2 _ _ => nomatch hSub
    | ltConst _ _ => nomatch hSub
    | addNoOverflow _ _ _ => nomatch hSub
    | subNoUnderflow _ _ => nomatch hSub
    | mulNoOverflow _ _ _ => nomatch hSub
    | geConst fnid b =>
      dsimp only [factSubsumesFact] at hSub
      have hId := nat_eq_of_beq (bool_and_left hSub)
      have hLe := (nat_ble_iff bound b).1 (bool_and_right hSub)
      rw [hId] at hF
      intro v hv
      exact Nat.le_trans hLe (hF v hv)
    | nonzero fnid =>
      dsimp only [factSubsumesFact] at hSub
      have hId := nat_eq_of_beq (bool_and_left hSub)
      have hLe := (nat_ble_iff bound 1).1 (bool_and_right hSub)
      rw [hId] at hF
      intro v hv
      exact Nat.le_trans hLe (hF v hv)
  | f, .nonzero nid, hF, hSub => by
    cases f with
    | ltPow2 _ _ => nomatch hSub
    | ltConst _ _ => nomatch hSub
    | addNoOverflow _ _ _ => nomatch hSub
    | subNoUnderflow _ _ => nomatch hSub
    | mulNoOverflow _ _ _ => nomatch hSub
    | nonzero fnid =>
      dsimp only [factSubsumesFact] at hSub
      have hId := nat_eq_of_beq hSub
      rw [hId] at hF
      exact hF
    | geConst fnid b =>
      dsimp only [factSubsumesFact] at hSub
      have hId := nat_eq_of_beq (bool_and_left hSub)
      have hLe := (nat_ble_iff 1 b).1 (bool_and_right hSub)
      rw [hId] at hF
      intro v hv
      exact Nat.lt_of_lt_of_le (Nat.zero_lt_succ 0) (Nat.le_trans hLe (hF v hv))
  | f, .addNoOverflow w lid rid, hF, hSub => by
    cases f with
    | ltPow2 _ _ => nomatch hSub
    | ltConst _ _ => nomatch hSub
    | geConst _ _ => nomatch hSub
    | nonzero _ => nomatch hSub
    | subNoUnderflow _ _ => nomatch hSub
    | mulNoOverflow _ _ _ => nomatch hSub
    | addNoOverflow gw gl gr =>
      dsimp only [factSubsumesFact] at hSub
      have hLe := (nat_ble_iff gw w).1 (bool_and_right hSub)
      have c1 := bool_and_left hSub
      have hL := nat_eq_of_beq (bool_and_left c1)
      have hR := nat_eq_of_beq (bool_and_right c1)
      rw [hL, hR] at hF
      intro a b ha hb
      exact Nat.lt_of_lt_of_le (hF a b ha hb) (nat_two_pow_le_of_le hLe)
  | f, .subNoUnderflow lid rid, hF, hSub => by
    cases f with
    | ltPow2 _ _ => nomatch hSub
    | ltConst _ _ => nomatch hSub
    | geConst _ _ => nomatch hSub
    | nonzero _ => nomatch hSub
    | addNoOverflow _ _ _ => nomatch hSub
    | mulNoOverflow _ _ _ => nomatch hSub
    | subNoUnderflow gl gr =>
      dsimp only [factSubsumesFact] at hSub
      have hL := nat_eq_of_beq (bool_and_left hSub)
      have hR := nat_eq_of_beq (bool_and_right hSub)
      rw [hL, hR] at hF
      exact hF
  | f, .mulNoOverflow w lid rid, hF, hSub => by
    cases f with
    | ltPow2 _ _ => nomatch hSub
    | ltConst _ _ => nomatch hSub
    | geConst _ _ => nomatch hSub
    | nonzero _ => nomatch hSub
    | addNoOverflow _ _ _ => nomatch hSub
    | subNoUnderflow _ _ => nomatch hSub
    | mulNoOverflow gw gl gr =>
      dsimp only [factSubsumesFact] at hSub
      have hLe := (nat_ble_iff gw w).1 (bool_and_right hSub)
      have c1 := bool_and_left hSub
      have hL := nat_eq_of_beq (bool_and_left c1)
      have hR := nat_eq_of_beq (bool_and_right c1)
      rw [hL, hR] at hF
      intro a b ha hb
      exact Nat.lt_of_lt_of_le (hF a b ha hb) (nat_two_pow_le_of_le hLe)

@[expose] def checkLitLe1AnyW (arena : IdxTrie CoreNode) (nid : Nat) : Bool :=
  match getCoreLitAnyW arena nid with
  | none => false
  | some p => Nat.ble (wordW p.1 p.2) 1

theorem checkLitLe1AnyW_eval (env : Nat → Nat) (arena : IdxTrie CoreNode)
    {nid : Nat} (h : checkLitLe1AnyW arena nid = true) :
    ∃ v, evalCoreNode env arena nid = .ok v ∧ v ≤ 1 := by
  dsimp only [checkLitLe1AnyW] at h
  cases hG : getCoreLitAnyW arena nid with
  | none => rw [hG] at h; nomatch h
  | some p =>
    rw [hG] at h
    cases p with
    | mk pw pi =>
      dsimp only [getCoreLitAnyW] at hG
      cases hN : idxTrieGet arena nid with
      | none => rw [hN] at hG; nomatch hG
      | some d =>
        rw [hN] at hG
        cases d with
        | mk dOp dArgs =>
          cases dArgs with
          | cons _ _ => nomatch hG
          | nil =>
            dsimp only at hG
            cases hTag : OpTag.beq dOp.tag (.ctrl .lit) with
            | false => rw [hTag] at hG; nomatch hG
            | true =>
              rw [hTag] at hG
              injection hG with hpEq
              have hPw : dOp.width = pw := congrArg Prod.fst hpEq
              have hPi : dOp.imm0 = pi := congrArg Prod.snd hpEq
              refine ⟨wordW pw pi, ?_, (nat_ble_iff (wordW pw pi) 1).1 h⟩
              dsimp only [evalCoreNode]; rw [evalCoreNodeFuel_step, hN]
              dsimp only [evalCoreOp]
              rw [opTag_eq_of_beq hTag]
              dsimp only [withArg0]
              rw [hPw, hPi]

/-- Guard operand safety: every operand referenced by `g` satisfies
`ValOutcome.NoTrapOrUB`, guaranteeing eliding `g` cannot drop a deterministic
`.trap` on an unused operand. -/
@[expose] def CoreGuardOperandsSafe (env : Nat → Nat) (arena : IdxTrie CoreNode) :
    CoreGuard → Prop
  | .addNoOverflow _ lid rid =>
    (evalCoreNode env arena lid).NoTrapOrUB ∧
    (evalCoreNode env arena rid).NoTrapOrUB
  | .subNoUnderflow lid rid =>
    (evalCoreNode env arena lid).NoTrapOrUB ∧
    (evalCoreNode env arena rid).NoTrapOrUB
  | .mulNoOverflow _ lid rid =>
    (evalCoreNode env arena lid).NoTrapOrUB ∧
    (evalCoreNode env arena rid).NoTrapOrUB
  | .shiftLtWidth _ amtId => (evalCoreNode env arena amtId).NoTrapOrUB
  | .ltPow2 nid _ => (evalCoreNode env arena nid).NoTrapOrUB
  | .nonzero nid => (evalCoreNode env arena nid).NoTrapOrUB

@[expose] def checkGuardOperandsSafe (arena : IdxTrie CoreNode)
    (safe : IdxTrie Nat) : CoreGuard → Bool
  | .addNoOverflow _ lid rid =>
    isKnownSafe arena safe lid && isKnownSafe arena safe rid
  | .subNoUnderflow lid rid =>
    isKnownSafe arena safe lid && isKnownSafe arena safe rid
  | .mulNoOverflow _ lid rid =>
    isKnownSafe arena safe lid && isKnownSafe arena safe rid
  | .shiftLtWidth _ amtId => isKnownSafe arena safe amtId
  | .ltPow2 nid _ => isKnownSafe arena safe nid
  | .nonzero nid => isKnownSafe arena safe nid

theorem checkGuardOperandsSafe_sound (env : Nat → Nat)
    (arena : IdxTrie CoreNode) {safe : IdxTrie Nat}
    (hS : SafeTrieHolds env arena safe) :
    ∀ {g : CoreGuard},
      checkGuardOperandsSafe arena safe g = true →
      CoreGuardOperandsSafe env arena g
  | .addNoOverflow _ _lid _rid, h =>
    ⟨isKnownSafe_sound env arena hS (bool_and_left h),
     isKnownSafe_sound env arena hS (bool_and_right h)⟩
  | .subNoUnderflow _lid _rid, h =>
    ⟨isKnownSafe_sound env arena hS (bool_and_left h),
     isKnownSafe_sound env arena hS (bool_and_right h)⟩
  | .mulNoOverflow _ _lid _rid, h =>
    ⟨isKnownSafe_sound env arena hS (bool_and_left h),
     isKnownSafe_sound env arena hS (bool_and_right h)⟩
  | .shiftLtWidth _ _amtId, h => isKnownSafe_sound env arena hS h
  | .ltPow2 _nid _, h => isKnownSafe_sound env arena hS h
  | .nonzero _nid, h => isKnownSafe_sound env arena hS h

/-- Check whether one `CoreFact` discharges a `CoreGuard`, including deriving
`subNoUnderflow lid rid` from `nonzero lid` / `geConst lid >= 1` when `rid`
is literal `<= 1`, and `shiftLtWidth w amtId` from `ltConst amtId b` (`b <= w`)
or `ltPow2 amtId exp` (`2 ^ exp <= w`). -/
@[expose] def checkGuardSubsumedByFact (arena : IdxTrie CoreNode)
    (f : CoreFact) (g : CoreGuard) : Bool :=
  match g with
  | .addNoOverflow w lid rid => factSubsumesFact f (.addNoOverflow w lid rid)
  | .subNoUnderflow lid rid =>
    factSubsumesFact f (.subNoUnderflow lid rid) ||
    (checkLitLe1AnyW arena rid && factSubsumesFact f (.nonzero lid))
  | .mulNoOverflow w lid rid => factSubsumesFact f (.mulNoOverflow w lid rid)
  | .shiftLtWidth w amtId => factSubsumesFact f (.ltConst amtId w)
  | .ltPow2 nid exp => factSubsumesFact f (.ltPow2 nid exp)
  | .nonzero nid => factSubsumesFact f (.nonzero nid)

theorem checkGuardSubsumedByFact_sound (env : Nat → Nat)
    (arena : IdxTrie CoreNode) {f : CoreFact} {g : CoreGuard}
    (hF : CoreFactHolds env arena f)
    (hOpSafe : CoreGuardOperandsSafe env arena g)
    (hSub : checkGuardSubsumedByFact arena f g = true) :
    evalCoreGuard env arena g = .ok true ∨
    evalCoreGuard env arena g = .immediateUB := by
  cases g with
  | addNoOverflow w lid rid =>
    dsimp only [checkGuardSubsumedByFact] at hSub
    dsimp only [CoreGuardOperandsSafe] at hOpSafe
    have hReq := factSubsumesFact_sound env arena hF hSub
    dsimp only [evalCoreGuard]
    cases hL : evalCoreNode env arena lid with
    | trap _ => rw [hL] at hOpSafe; exact False.elim hOpSafe.1
    | immediateUB => rw [hL] at hOpSafe; exact False.elim hOpSafe.1
    | poison => exact Or.inr rfl
    | ok a =>
      cases hR : evalCoreNode env arena rid with
      | trap _ => rw [hR] at hOpSafe; exact False.elim hOpSafe.2
      | immediateUB => rw [hR] at hOpSafe; exact False.elim hOpSafe.2
      | poison => exact Or.inr rfl
      | ok b =>
        dsimp only [ValOutcome.bindStrict]
        rw [(nat_blt_iff (a + b) (pow2W w)).2 (hReq a b hL hR)]
        exact Or.inl rfl
  | subNoUnderflow lid rid =>
    dsimp only [CoreGuardOperandsSafe] at hOpSafe
    dsimp only [evalCoreGuard]
    cases hL : evalCoreNode env arena lid with
    | trap _ => rw [hL] at hOpSafe; exact False.elim hOpSafe.1
    | immediateUB => rw [hL] at hOpSafe; exact False.elim hOpSafe.1
    | poison => exact Or.inr rfl
    | ok a =>
      cases hR : evalCoreNode env arena rid with
      | trap _ => rw [hR] at hOpSafe; exact False.elim hOpSafe.2
      | immediateUB => rw [hR] at hOpSafe; exact False.elim hOpSafe.2
      | poison => exact Or.inr rfl
      | ok b =>
        dsimp only [ValOutcome.bindStrict]
        dsimp only [checkGuardSubsumedByFact] at hSub
        cases hDirect : factSubsumesFact f (.subNoUnderflow lid rid) with
        | true =>
          have hReq := factSubsumesFact_sound env arena hF hDirect
          rw [(nat_ble_iff b a).2 (hReq a b hL hR)]
          exact Or.inl rfl
        | false =>
          rw [hDirect, Bool.false_or] at hSub
          have ⟨v, hv, hLe1⟩ :=
            checkLitLe1AnyW_eval env arena (bool_and_left hSub)
          have hNz := factSubsumesFact_sound env arena hF (bool_and_right hSub)
          rw [hR] at hv
          injection hv with hBv
          have haPos : 0 < a := hNz a hL
          have hbLeA : b ≤ a := by
            rw [hBv]
            exact Nat.le_trans hLe1 haPos
          rw [(nat_ble_iff b a).2 hbLeA]
          exact Or.inl rfl
  | mulNoOverflow w lid rid =>
    dsimp only [checkGuardSubsumedByFact] at hSub
    dsimp only [CoreGuardOperandsSafe] at hOpSafe
    have hReq := factSubsumesFact_sound env arena hF hSub
    dsimp only [evalCoreGuard]
    cases hL : evalCoreNode env arena lid with
    | trap _ => rw [hL] at hOpSafe; exact False.elim hOpSafe.1
    | immediateUB => rw [hL] at hOpSafe; exact False.elim hOpSafe.1
    | poison => exact Or.inr rfl
    | ok a =>
      cases hR : evalCoreNode env arena rid with
      | trap _ => rw [hR] at hOpSafe; exact False.elim hOpSafe.2
      | immediateUB => rw [hR] at hOpSafe; exact False.elim hOpSafe.2
      | poison => exact Or.inr rfl
      | ok b =>
        dsimp only [ValOutcome.bindStrict]
        rw [(nat_blt_iff (a * b) (pow2W w)).2 (hReq a b hL hR)]
        exact Or.inl rfl
  | shiftLtWidth w amtId =>
    dsimp only [checkGuardSubsumedByFact] at hSub
    dsimp only [CoreGuardOperandsSafe] at hOpSafe
    have hReq := factSubsumesFact_sound env arena hF hSub
    dsimp only [evalCoreGuard]
    cases hA : evalCoreNode env arena amtId with
    | trap _ => rw [hA] at hOpSafe; exact False.elim hOpSafe
    | immediateUB => rw [hA] at hOpSafe; exact False.elim hOpSafe
    | poison => exact Or.inr rfl
    | ok a =>
      dsimp only [ValOutcome.bindStrict]
      rw [(nat_blt_iff a w).2 (hReq a hA)]
      exact Or.inl rfl
  | ltPow2 nid exp =>
    dsimp only [checkGuardSubsumedByFact] at hSub
    dsimp only [CoreGuardOperandsSafe] at hOpSafe
    have hReq := factSubsumesFact_sound env arena hF hSub
    dsimp only [evalCoreGuard]
    cases hN : evalCoreNode env arena nid with
    | trap _ => rw [hN] at hOpSafe; exact False.elim hOpSafe
    | immediateUB => rw [hN] at hOpSafe; exact False.elim hOpSafe
    | poison => exact Or.inr rfl
    | ok v =>
      dsimp only [ValOutcome.bindStrict]
      rw [(nat_blt_iff v (pow2W exp)).2 (hReq v hN)]
      exact Or.inl rfl
  | nonzero nid =>
    dsimp only [checkGuardSubsumedByFact] at hSub
    dsimp only [CoreGuardOperandsSafe] at hOpSafe
    have hReq := factSubsumesFact_sound env arena hF hSub
    dsimp only [evalCoreGuard]
    cases hN : evalCoreNode env arena nid with
    | trap _ => rw [hN] at hOpSafe; exact False.elim hOpSafe
    | immediateUB => rw [hN] at hOpSafe; exact False.elim hOpSafe
    | poison => exact Or.inr rfl
    | ok v =>
      dsimp only [ValOutcome.bindStrict]
      rw [(nat_blt_iff 0 v).2 (hReq v hN)]
      exact Or.inl rfl

@[expose] noncomputable def checkGuardSubsumed (arena : IdxTrie CoreNode) (safe : IdxTrie Nat)
    (fs : List CoreFact) (g : CoreGuard) : Bool :=
  checkGuardOperandsSafe arena safe g &&
  List.foldr (fun f acc => checkGuardSubsumedByFact arena f g || acc) false fs

@[expose] noncomputable def checkGuardsSubsumed (arena : IdxTrie CoreNode)
    (safe : IdxTrie Nat) (fs : List CoreFact) (gs : List CoreGuard) : Bool :=
  List.foldr (fun g acc => checkGuardSubsumed arena safe fs g && acc) true gs

private theorem checkGuardSubsumedAux_sound (env : Nat → Nat)
    (arena : IdxTrie CoreNode) (g : CoreGuard)
    (hOpSafe : CoreGuardOperandsSafe env arena g) :
    ∀ (fs : List CoreFact),
      AllCoreFactsHold env arena fs →
      List.foldr (fun f acc => checkGuardSubsumedByFact arena f g || acc)
        false fs = true →
      evalCoreGuard env arena g = .ok true ∨
      evalCoreGuard env arena g = .immediateUB
  | [], _, h => nomatch h
  | f :: fs, hAll, hChk => by
    dsimp only [List.foldr] at hChk
    cases hHit : checkGuardSubsumedByFact arena f g with
    | true =>
      exact checkGuardSubsumedByFact_sound env arena hAll.1 hOpSafe hHit
    | false =>
      rw [hHit, Bool.false_or] at hChk
      exact checkGuardSubsumedAux_sound env arena g hOpSafe fs hAll.2 hChk

theorem checkGuardsSubsumed_sound (env : Nat → Nat) (arena : IdxTrie CoreNode)
    {safe : IdxTrie Nat} (hS : SafeTrieHolds env arena safe)
    (fs : List CoreFact) (hAll : AllCoreFactsHold env arena fs) :
    ∀ (gs : List CoreGuard),
      checkGuardsSubsumed arena safe fs gs = true →
      evalCoreGuards env arena gs = .ok () ∨
      evalCoreGuards env arena gs = .immediateUB
  | [], _ => Or.inl rfl
  | g :: gs, hChk => by
    dsimp only [checkGuardsSubsumed, List.foldr] at hChk
    have hHead := bool_and_left hChk
    have hTail := bool_and_right hChk
    have hOpSafe := checkGuardOperandsSafe_sound env arena hS (bool_and_left hHead)
    have hG := checkGuardSubsumedAux_sound env arena g hOpSafe fs hAll
      (bool_and_right hHead)
    have hRest := checkGuardsSubsumed_sound env arena hS fs hAll gs hTail
    dsimp only [evalCoreGuards, List.foldr]
    cases hG with
    | inr hUb => rw [hUb]; exact Or.inr rfl
    | inl hOk => rw [hOk]; exact hRest

/-- Update `safe` over a list of node IDs (`List.foldl`, `0` `._unsafe_rec`). -/
@[expose] def markSafeList (arena : IdxTrie CoreNode) (ids : List Nat)
    (safe0 : IdxTrie Nat) : IdxTrie Nat :=
  List.foldl (fun s nid => autoUpdateSafe arena s nid) safe0 ids

private theorem markSafeListAux_holds (env : Nat → Nat)
    (arena : IdxTrie CoreNode) :
    ∀ (ids : List Nat) (s0 : IdxTrie Nat),
      SafeTrieHolds env arena s0 →
      SafeTrieHolds env arena (List.foldl (fun s nid => autoUpdateSafe arena s nid) s0 ids)
  | [], _, hS => hS
  | nid :: rest, s0, hS =>
    markSafeListAux_holds env arena rest (autoUpdateSafe arena s0 nid)
      (autoUpdateSafe_holds env arena hS nid)

theorem markSafeList_holds (env : Nat → Nat) (arena : IdxTrie CoreNode)
    (ids : List Nat) :
    SafeTrieHolds env arena (markSafeList arena ids .leaf) :=
  markSafeListAux_holds env arena ids .leaf (safeLeaf_holds env arena)

/-! ## 2. Certified Dominator Tree (`DomTreeCert`) & Path Soundness -/

/-- Dominator tree + CFG successor certificate over blocks `0 .. numBlocks - 1`.
-/
structure DomTreeCert where
  entry     : Nat
  numBlocks : Nat
  idom      : IdxTrie Nat
  rank      : IdxTrie Nat
  succs     : IdxTrie (List Nat)

@[expose] noncomputable def natMem (x : Nat) (xs : List Nat) : Bool :=
  List.foldr (fun y acc => Nat.beq x y || acc) false xs

@[expose] noncomputable def hasCfgEdge (succs : IdxTrie (List Nat)) (u v : Nat) : Bool :=
  match idxTrieGet succs u with
  | none => false
  | some vs => natMem v vs

/-- Reverse-chronological path from `entry` ending at block `b`. -/
inductive ValidRevPath (entry : Nat) (succs : IdxTrie (List Nat)) :
    Nat → List Nat → Prop where
  | base : ValidRevPath entry succs entry [entry]
  | step {u v : Nat} {ps : List Nat} :
    ValidRevPath entry succs u ps →
    hasCfgEdge succs u v = true →
    ValidRevPath entry succs v (v :: ps)

/-- Walk `idom` up to `fuel0` steps to decide whether `target` dominates `cur`.
-/
@[expose] def walkDomCheck (idom : IdxTrie Nat) (target fuel0 cur : Nat) : Bool :=
  @Nat.rec (fun _ => Nat → Bool)
    (fun c => Nat.beq c target)
    (fun _ ih c =>
      match Nat.beq c target with
      | true => true
      | false =>
        match idxTrieGet idom c with
        | none => false
        | some p =>
          match Nat.beq p c with
          | true => false
          | false => ih p)
    fuel0 cur

/-- Certified dominance relation `dominates dt d b` (`d` dominates `b`). -/
@[expose] def dominates (dt : DomTreeCert) (d b : Nat) : Bool :=
  walkDomCheck dt.idom d dt.numBlocks b

@[expose] def checkDomNode (dt : DomTreeCert) (u : Nat) : Bool :=
  match idxTrieGet dt.rank u with
  | none => false
  | some ru =>
    Nat.blt ru dt.numBlocks &&
    match Nat.beq u dt.entry with
    | true =>
      Nat.beq ru 0 &&
      match idxTrieGet dt.idom u with
      | none => false
      | some pu => Nat.beq pu u
    | false =>
      match idxTrieGet dt.idom u with
      | none => false
      | some pu =>
        Nat.blt pu dt.numBlocks &&
        match idxTrieGet dt.rank pu with
        | none => false
        | some rp => Nat.blt rp ru

@[expose] noncomputable def checkDomEdgesFrom (dt : DomTreeCert) (u : Nat) : Bool :=
  match idxTrieGet dt.succs u with
  | none => true
  | some vs =>
    List.foldr
      (fun v acc =>
        Nat.blt v dt.numBlocks &&
        match idxTrieGet dt.idom v with
        | none => false
        | some pv => dominates dt pv u && acc)
      true vs

/-- Verify a `DomTreeCert` in `O(log numBlocks)` stack depth (`checkRange16`).
-/
@[expose] noncomputable def checkDomTree (dt : DomTreeCert) : Bool :=
  Nat.blt dt.entry dt.numBlocks &&
  checkRange16 (fun u => checkDomNode dt u && checkDomEdgesFrom dt u)
    dt.numBlocks

private theorem walkDomCheck_refl (idom : IdxTrie Nat) :
    ∀ (f target : Nat), walkDomCheck idom target f target = true
  | 0, target => nat_beq_refl target
  | _ + 1, target => by
    change (match Nat.beq target target with | true => true | false => _) = true
    rw [nat_beq_refl target]

private theorem walkDomCheck_mono_fuel (idom : IdxTrie Nat) (target : Nat) :
    ∀ (f1 f2 cur : Nat),
      f1 ≤ f2 →
      walkDomCheck idom target f1 cur = true →
      walkDomCheck idom target f2 cur = true
  | 0, f2, cur, _, h => by
    have hEq := nat_eq_of_beq h
    rw [hEq]
    exact walkDomCheck_refl idom f2 target
  | f1' + 1, 0, _, hLe, _ => absurd hLe (Nat.not_succ_le_zero f1')
  | f1' + 1, f2' + 1, cur, hLe, h => by
    change (match Nat.beq cur target with | true => true | false => _) = true at h
    change (match Nat.beq cur target with | true => true | false => _) = true
    cases hEq : Nat.beq cur target with
    | true => rfl
    | false =>
      rw [hEq] at h
      dsimp only at h
      dsimp only
      cases hId : idxTrieGet idom cur with
      | none => rw [hId] at h; nomatch h
      | some p =>
        rw [hId] at h
        dsimp only at h
        dsimp only
        cases hSelf : Nat.beq p cur with
        | true => rw [hSelf] at h; nomatch h
        | false =>
          rw [hSelf] at h
          exact walkDomCheck_mono_fuel idom target f1' f2' p
            (Nat.le_of_succ_le_succ hLe) h

private theorem walkDomCheck_compose (idom : IdxTrie Nat) (a b : Nat) :
    ∀ (f2 f1 c : Nat),
      walkDomCheck idom a f1 b = true →
      walkDomCheck idom b f2 c = true →
      walkDomCheck idom a (f1 + f2) c = true
  | 0, f1, c, hab, hbc => by
    rw [nat_eq_of_beq hbc, Nat.add_zero]
    exact hab
  | f2' + 1, f1, c, hab, hbc => by
    change (match Nat.beq c b with | true => true | false => _) = true at hbc
    cases hEq : Nat.beq c b with
    | true =>
      rw [nat_eq_of_beq hEq]
      exact walkDomCheck_mono_fuel idom a f1 (f1 + (f2' + 1)) b
        (Nat.le_add_right f1 (f2' + 1)) hab
    | false =>
      rw [hEq] at hbc
      dsimp only at hbc
      cases hId : idxTrieGet idom c with
      | none => rw [hId] at hbc; nomatch hbc
      | some p =>
        rw [hId] at hbc
        dsimp only at hbc
        cases hSelf : Nat.beq p c with
        | true => rw [hSelf] at hbc; nomatch hbc
        | false =>
          rw [hSelf] at hbc
          have ih := walkDomCheck_compose idom a b f2' f1 p hab hbc
          have hSucc : f1 + (f2' + 1) = (f1 + f2') + 1 :=
            Eq.symm (Nat.add_assoc f1 f2' 1)
          rw [hSucc]
          change (match Nat.beq c a with | true => true | false => _) = true
          cases hCa : Nat.beq c a with
          | true => rfl
          | false =>
            dsimp only
            rw [hId]
            dsimp only
            rw [hSelf]
            exact ih

private theorem checkDomTree_node {dt : DomTreeCert} (hDt : checkDomTree dt = true)
    {u : Nat} (hu : u < dt.numBlocks) :
    checkDomNode dt u = true :=
  bool_and_left (checkRange16_sound _ (bool_and_right hDt) u hu)

private theorem checkMemEdgeAux (dt : DomTreeCert) (u v : Nat) :
    ∀ (vs : List Nat),
      natMem v vs = true →
      List.foldr
        (fun w acc =>
          Nat.blt w dt.numBlocks &&
          match idxTrieGet dt.idom w with
          | none => false
          | some pw => dominates dt pw u && acc)
        true vs = true →
      v < dt.numBlocks ∧
      ∃ pv, idxTrieGet dt.idom v = some pv ∧ dominates dt pv u = true
  | [], hM, _ => by nomatch hM
  | w :: ws, hM, hF => by
    dsimp only [natMem, List.foldr] at hM
    dsimp only [List.foldr] at hF
    have hwLt := (nat_blt_iff w dt.numBlocks).1 (bool_and_left hF)
    have hwRest := bool_and_right hF
    cases hIdW : idxTrieGet dt.idom w with
    | none => rw [hIdW] at hwRest; nomatch hwRest
    | some pw =>
      rw [hIdW] at hwRest
      have hDomW := bool_and_left hwRest
      have hTail := bool_and_right hwRest
      cases hEq : Nat.beq v w with
      | true =>
        rw [nat_eq_of_beq hEq]
        exact ⟨hwLt, pw, hIdW, hDomW⟩
      | false =>
        rw [hEq, Bool.false_or] at hM
        exact checkMemEdgeAux dt u v ws hM hTail

private theorem checkDomTree_edge {dt : DomTreeCert} (hDt : checkDomTree dt = true)
    {u v : Nat} (hu : u < dt.numBlocks) (hEdge : hasCfgEdge dt.succs u v = true) :
    v < dt.numBlocks ∧
    ∃ pv, idxTrieGet dt.idom v = some pv ∧ dominates dt pv u = true := by
  have hEdges := bool_and_right (checkRange16_sound _ (bool_and_right hDt) u hu)
  dsimp only [hasCfgEdge] at hEdge
  dsimp only [checkDomEdgesFrom] at hEdges
  cases hS : idxTrieGet dt.succs u with
  | none => rw [hS] at hEdge; nomatch hEdge
  | some vs =>
    rw [hS] at hEdge hEdges
    exact checkMemEdgeAux dt u v vs hEdge hEdges

private theorem walkDomCheck_entry_eq {dt : DomTreeCert}
    (hDt : checkDomTree dt = true) (d : Nat) :
    ∀ (f : Nat), walkDomCheck dt.idom d f dt.entry = true → d = dt.entry
  | 0, h => Eq.symm (nat_eq_of_beq h)
  | _ + 1, h => by
    change (match Nat.beq dt.entry d with | true => true | false => _) = true at h
    cases hEq : Nat.beq dt.entry d with
    | true => exact Eq.symm (nat_eq_of_beq hEq)
    | false =>
      rw [hEq] at h
      dsimp only at h
      have hNode := checkDomTree_node hDt ((nat_blt_iff _ _).1 (bool_and_left hDt))
      dsimp only [checkDomNode] at hNode
      cases hRk : idxTrieGet dt.rank dt.entry with
      | none => rw [hRk] at hNode; nomatch hNode
      | some ru =>
        rw [hRk] at hNode
        have hRest := bool_and_right hNode
        rw [nat_beq_refl dt.entry] at hRest
        dsimp only at hRest
        have hIdPart := bool_and_right hRest
        cases hId : idxTrieGet dt.idom dt.entry with
        | none => rw [hId] at hIdPart; nomatch hIdPart
        | some pu =>
          rw [hId] at hIdPart h
          dsimp only at h
          rw [nat_eq_of_beq hIdPart, nat_beq_refl dt.entry] at h
          nomatch h

private theorem walkDomCheck_of_rank_bound (dt : DomTreeCert)
    (hDt : checkDomTree dt = true) (target : Nat) :
    ∀ (k u ru fuel : Nat),
      u < dt.numBlocks →
      idxTrieGet dt.rank u = some ru →
      ru ≤ k →
      walkDomCheck dt.idom target fuel u = true →
      walkDomCheck dt.idom target k u = true
  | 0, u, ru, fuel, hu, hRu, hLe0, hWalk => by
    have hRu0 : ru = 0 := Nat.eq_zero_of_le_zero hLe0
    have hNode := checkDomTree_node hDt hu
    dsimp only [checkDomNode] at hNode
    rw [hRu] at hNode
    have hRest := bool_and_right hNode
    cases hEnt : Nat.beq u dt.entry with
    | true =>
      rw [nat_eq_of_beq hEnt] at hWalk
      rw [nat_eq_of_beq hEnt]
      rw [walkDomCheck_entry_eq hDt target fuel hWalk]
      exact walkDomCheck_refl dt.idom 0 dt.entry
    | false =>
      rw [hEnt] at hRest
      dsimp only at hRest
      cases hId : idxTrieGet dt.idom u with
      | none => rw [hId] at hRest; nomatch hRest
      | some pu =>
        rw [hId] at hRest
        have hRkPart := bool_and_right hRest
        cases hRkP : idxTrieGet dt.rank pu with
        | none => rw [hRkP] at hRkPart; nomatch hRkPart
        | some rp =>
          rw [hRkP] at hRkPart
          have hLt : rp < ru := (nat_blt_iff rp ru).1 hRkPart
          rw [hRu0] at hLt
          nomatch hLt
  | k' + 1, u, ru, fuel, hu, hRu, hLe, hWalk => by
    change (match Nat.beq u target with | true => true | false => _) = true
    cases hEq : Nat.beq u target with
    | true => rfl
    | false =>
      dsimp only
      have hNode := checkDomTree_node hDt hu
      dsimp only [checkDomNode] at hNode
      rw [hRu] at hNode
      have hRest := bool_and_right hNode
      cases hEnt : Nat.beq u dt.entry with
      | true =>
        rw [nat_eq_of_beq hEnt] at hWalk hEq
        rw [walkDomCheck_entry_eq hDt target fuel hWalk, nat_beq_refl dt.entry]
          at hEq
        nomatch hEq
      | false =>
        rw [hEnt] at hRest
        dsimp only at hRest
        cases hId : idxTrieGet dt.idom u with
        | none => rw [hId] at hRest; nomatch hRest
        | some pu =>
          rw [hId] at hRest
          have hPuLt := (nat_blt_iff pu dt.numBlocks).1 (bool_and_left hRest)
          have hRkPart := bool_and_right hRest
          cases hRkP : idxTrieGet dt.rank pu with
          | none => rw [hRkP] at hRkPart; nomatch hRkPart
          | some rp =>
            rw [hRkP] at hRkPart
            have hRpLt : rp < ru := (nat_blt_iff rp ru).1 hRkPart
            have hNeSelf : Nat.beq pu u = false := by
              cases hS : Nat.beq pu u with
              | false => rfl
              | true =>
                rw [nat_eq_of_beq hS, hRu] at hRkP
                injection hRkP with hEqR
                rw [hEqR] at hRpLt
                exact absurd hRpLt (Nat.lt_irrefl rp)
            dsimp only
            rw [hNeSelf]
            cases fuel with
            | zero =>
              have hUt := nat_eq_of_beq hWalk
              rw [hUt, nat_beq_refl target] at hEq
              nomatch hEq
            | succ f' =>
              change (match Nat.beq u target with | true => true | false => _) = true at hWalk
              rw [hEq] at hWalk
              dsimp only at hWalk
              rw [hId] at hWalk
              dsimp only at hWalk
              rw [hNeSelf] at hWalk
              exact walkDomCheck_of_rank_bound dt hDt target k' pu rp f'
                hPuLt hRkP (Nat.le_of_lt_succ (Nat.lt_of_lt_of_le hRpLt hLe))
                hWalk

theorem dominates_trans {dt : DomTreeCert} (hDt : checkDomTree dt = true)
    {a b c : Nat} (hc : c < dt.numBlocks)
    (hab : dominates dt a b = true) (hbc : dominates dt b c = true) :
    dominates dt a c = true := by
  have hNode := checkDomTree_node hDt hc
  dsimp only [checkDomNode] at hNode
  cases hRk : idxTrieGet dt.rank c with
  | none => rw [hRk] at hNode; nomatch hNode
  | some rc =>
    rw [hRk] at hNode
    have hRcLt := (nat_blt_iff rc dt.numBlocks).1 (bool_and_left hNode)
    have hComp :=
      walkDomCheck_compose dt.idom a b dt.numBlocks dt.numBlocks c hab hbc
    exact walkDomCheck_of_rank_bound dt hDt a dt.numBlocks c rc
      (dt.numBlocks + dt.numBlocks) hc hRk (Nat.le_of_lt hRcLt) hComp

theorem dominates_step_pred {dt : DomTreeCert} (hDt : checkDomTree dt = true)
    {d b pv : Nat} (hNe : Nat.beq d b = false)
    (hId : idxTrieGet dt.idom b = some pv)
    (hDom : dominates dt d b = true) :
    dominates dt d pv = true := by
  cases hNum : dt.numBlocks with
  | zero =>
    have hEnt := (nat_blt_iff dt.entry dt.numBlocks).1 (bool_and_left hDt)
    rw [hNum] at hEnt
    nomatch hEnt
  | succ f' =>
    dsimp only [dominates] at hDom
    dsimp only [dominates]
    rw [hNum] at hDom
    rw [hNum]
    have hTmp : walkDomCheck dt.idom d (f' + 1) b = true := hDom
    change (match Nat.beq b d with | true => true | false => _) = true at hTmp
    have hNe' : Nat.beq b d = false := by
      cases hBd : Nat.beq b d with
      | false => rfl
      | true => rw [nat_eq_of_beq hBd, nat_beq_refl d] at hNe; nomatch hNe
    rw [hNe'] at hTmp
    dsimp only at hTmp
    rw [hId] at hTmp
    dsimp only at hTmp
    cases hSelf : Nat.beq pv b with
    | true => rw [hSelf] at hTmp; nomatch hTmp
    | false =>
      rw [hSelf] at hTmp
      exact walkDomCheck_mono_fuel dt.idom d f' (f' + 1) pv (Nat.le_succ f') hTmp

theorem validRevPath_bounded {dt : DomTreeCert} (hDt : checkDomTree dt = true) :
    ∀ {b : Nat} {ps : List Nat},
      ValidRevPath dt.entry dt.succs b ps → b < dt.numBlocks
  | _, _, .base => (nat_blt_iff dt.entry dt.numBlocks).1 (bool_and_left hDt)
  | _, _, .step hPrev hEdge =>
    (checkDomTree_edge hDt (validRevPath_bounded hDt hPrev) hEdge).1

/-- Soundness of `DomTreeCert`: if `checkDomTree dt = true`, then for every
CFG path `ps` starting at `dt.entry` and reaching `b`, every dominator `d`
with `dominates dt d b = true` lies on `ps`. Moreover, every strict dominator
`d ≠ b` lies strictly in the predecessor prefix `prev` when `ps = b :: prev`. -/
theorem checkDomTree_path_sound {dt : DomTreeCert}
    (hDt : checkDomTree dt = true) :
    ∀ {b : Nat} {ps : List Nat},
      ValidRevPath dt.entry dt.succs b ps →
      ∀ (d : Nat), dominates dt d b = true → natMem d ps = true
  | _, _, .base, d, hDom => by
    have hEq := walkDomCheck_entry_eq hDt d dt.numBlocks hDom
    rw [hEq]
    dsimp only [natMem, List.foldr]
    rw [nat_beq_refl dt.entry]
    rfl
  | _, _, .step (u := u) (v := v) (ps := ps) hPrev hEdge, d, hDom => by
    dsimp only [natMem, List.foldr]
    cases hEq : Nat.beq d v with
    | true => rfl
    | false =>
      have huLt := validRevPath_bounded hDt hPrev
      have ⟨_, pv, hIdV, hDomPvU⟩ := checkDomTree_edge hDt huLt hEdge
      have hDomDPv := dominates_step_pred hDt hEq hIdV hDom
      have hDomDU := dominates_trans hDt huLt hDomDPv hDomPvU
      have hPrevMem := checkDomTree_path_sound hDt hPrev d hDomDU
      dsimp only [natMem] at hPrevMem
      rw [hPrevMem, Bool.or_true]

theorem checkDomTree_strictDom_in_tail {dt : DomTreeCert}
    (hDt : checkDomTree dt = true) :
    ∀ {b : Nat} {ps : List Nat},
      ValidRevPath dt.entry dt.succs b ps →
      ∀ (d : Nat), d ≠ b → dominates dt d b = true →
      match ps with
      | [] => False
      | _ :: prev => natMem d prev = true
  | _, _, .base, d, hNe, hDom => by
    have hEq := walkDomCheck_entry_eq hDt d dt.numBlocks hDom
    exact absurd hEq hNe
  | _, _, .step (u := u) (v := v) (ps := ps) hPrev hEdge, d, hNe, hDom => by
    have hMem := checkDomTree_path_sound hDt (.step hPrev hEdge) d hDom
    dsimp only [natMem, List.foldr] at hMem
    cases hEq : Nat.beq d v with
    | true => exact absurd (nat_eq_of_beq hEq) hNe
    | false =>
      rw [hEq, Bool.false_or] at hMem
      exact hMem

/-! ## 3. Dominator-Scoped Verification Gates & `BoolCertCut` Soundness -/

/-- CFG + shared SSA arena pairing `DomTreeCert`, block guards, and block-local
candidate facts. -/
structure DomCfg where
  dt          : DomTreeCert
  arena       : IdxTrie CoreNode
  nodeBound   : Nat
  blockGuards : IdxTrie (List CoreGuard)
  blockFacts  : IdxTrie (List CoreCandidateFact)

@[expose] def getBlockGuards (cfg : DomCfg) (bid : Nat) : List CoreGuard :=
  match idxTrieGet cfg.blockGuards bid with
  | none => []
  | some gs => gs

@[expose] def getBlockFacts (cfg : DomCfg) (bid : Nat) :
    List CoreCandidateFact :=
  match idxTrieGet cfg.blockFacts bid with
  | none => []
  | some fs => fs

structure DomBlockIn where
  cfg       : DomCfg
  targetBid : Nat
  srcRetId  : Nat

structure DomBlockOut where
  guardsOut : List CoreGuard
  arenaOut  : IdxTrie CoreNode
  retId     : Nat

structure DomBlockWitness (W : Type) where
  domAncestors : List Nat
  safeNodes    : List Nat
  dagSteps     : BinSeq (Nat × OpenStep W)

@[expose] def revPathTail : List Nat → List Nat
  | [] => []
  | _ :: prev => prev

/-- Prefix blocks executed along `revPath` prior to entering `src.targetBid`
already discharged their guards and hold their proven facts, and `src.targetBid`
holds its own proven entry facts. -/
@[expose] def DomEntryPre (src : DomBlockIn)
    (q : List Nat × (Nat → Nat)) : Prop :=
  ValidRevPath src.cfg.dt.entry src.cfg.dt.succs src.targetBid q.1 ∧
  (∀ u, natMem u (revPathTail q.1) = true →
    evalCoreGuards q.2 src.cfg.arena (getBlockGuards src.cfg u) = .ok () ∧
    AllCoreFactsHold q.2 src.cfg.arena
      (extractCoreProvenFacts (getBlockFacts src.cfg u))) ∧
  AllCoreFactsHold q.2 src.cfg.arena
    (extractCoreProvenFacts (getBlockFacts src.cfg src.targetBid))

/-- Operational block semantics executing `guards` sequentially strictly before
`retId`. -/
@[expose] def evalCoreBlockWithGuards (guards : List CoreGuard)
    (arena : IdxTrie CoreNode) (retId : Nat) (env : Nat → Nat)
    (out : ExecOutcome Nat Unit) : Prop :=
  ValOutcome.toExecOutcome
    ((evalCoreGuards env arena guards).bind (fun _ => evalCoreNode env arena retId))
    out

@[expose] def evalDomSourceBlock (src : DomBlockIn)
    (q : List Nat × (Nat → Nat)) (out : ExecOutcome Nat Unit) : Prop :=
  evalCoreBlockWithGuards (getBlockGuards src.cfg src.targetBid)
    src.cfg.arena src.srcRetId q.2 out

@[expose] def evalDomCompiledBlock (outUnit : DomBlockOut)
    (q : List Nat × (Nat → Nat)) (out : ExecOutcome Nat Unit) : Prop :=
  evalCoreBlockWithGuards outUnit.guardsOut outUnit.arenaOut outUnit.retId q.2
    out

@[expose] noncomputable def checkStrictDoms (dt : DomTreeCert) (bid : Nat)
    (ancs : List Nat) : Bool :=
  List.foldr
    (fun d acc =>
      Nat.blt d dt.numBlocks && !Nat.beq d bid && dominates dt d bid && acc)
    true ancs

@[expose] noncomputable def collectDomFacts (cfg : DomCfg) (bid : Nat)
    (ancs : List Nat) : List CoreFact :=
  extractCoreProvenFacts (getBlockFacts cfg bid) ++
  List.foldr
    (fun d acc =>
      extractCoreProvenFacts (getBlockFacts cfg d) ++
      guardsToFacts (getBlockGuards cfg d) ++ acc)
    [] ancs

private theorem allCoreFactsHold_append {env : Nat → Nat}
    {arena : IdxTrie CoreNode} :
    ∀ {fs1 fs2 : List CoreFact},
      AllCoreFactsHold env arena fs1 →
      AllCoreFactsHold env arena fs2 →
      AllCoreFactsHold env arena (fs1 ++ fs2)
  | [], _, _, h2 => h2
  | _ :: _, _, h1, h2 => ⟨h1.1, allCoreFactsHold_append h1.2 h2⟩

private theorem dropPrefixCoreFacts (env : Nat → Nat) (arena : IdxTrie CoreNode)
    (fs0 : List CoreFact) :
    ∀ (p : List CoreFact),
      AllCoreFactsHold env arena (p ++ fs0) →
      AllCoreFactsHold env arena fs0
  | [], h => h
  | _ :: ps, h => dropPrefixCoreFacts env arena fs0 ps h.2

private theorem collectDomFacts_sound (src : DomBlockIn)
    (hDt : checkDomTree src.cfg.dt = true)
    (q : List Nat × (Nat → Nat)) (hPre : DomEntryPre src q) :
    ∀ (ancs : List Nat),
      checkStrictDoms src.cfg.dt src.targetBid ancs = true →
      AllCoreFactsHold q.2 src.cfg.arena
        (collectDomFacts src.cfg src.targetBid ancs)
  | [], _ => by
    dsimp only [collectDomFacts, List.foldr]
    rw [List.append_nil]
    exact hPre.2.2
  | d :: ds, hChk => by
    dsimp only [checkStrictDoms, List.foldr] at hChk
    have hTail := collectDomFacts_sound src hDt q hPre ds (bool_and_right hChk)
    have hHead := bool_and_left hChk
    have hDom := bool_and_right hHead
    have hNeB := bool_and_right (bool_and_left hHead)
    have hNe : d ≠ src.targetBid := by
      intro hEq
      rw [hEq, nat_beq_refl src.targetBid] at hNeB
      nomatch hNeB
    have hInTail := checkDomTree_strictDom_in_tail hDt hPre.1 d hNe hDom
    have hMemTail : natMem d (revPathTail q.1) = true := by
      cases hQ : q.1 with
      | nil => rw [hQ] at hInTail; exact False.elim hInTail
      | cons _ _ => rw [hQ] at hInTail; exact hInTail
    have ⟨hGuardsD, hFactsD⟩ := hPre.2.1 d hMemTail
    have hGdsToF := guardsToFacts_sound q.2 src.cfg.arena _ hGuardsD
    dsimp only [collectDomFacts] at hTail
    dsimp only [collectDomFacts]
    dsimp only [List.foldr]
    exact allCoreFactsHold_append hPre.2.2
      (allCoreFactsHold_append (allCoreFactsHold_append hFactsD hGdsToF)
        (dropPrefixCoreFacts q.2 src.cfg.arena _ _ hTail))

@[expose] noncomputable def optCoreNodeBeq (o1 o2 : Option CoreNode) : Bool :=
  match o1 with
  | none =>
    match o2 with
    | none => true
    | some _ => false
  | some d1 =>
    match o2 with
    | none => false
    | some d2 => CoreOp.beq d1.op d2.op && natListBeq d1.args d2.args

private theorem eq_of_optCoreNodeBeq {o1 o2 : Option CoreNode}
    (h : optCoreNodeBeq o1 o2 = true) : o1 = o2 := by
  cases o1 with
  | none => cases o2 with | none => rfl | some _ => nomatch h
  | some d1 =>
    cases o2 with
    | none => nomatch h
    | some d2 =>
      cases d1 with
      | mk op1 args1 =>
        cases d2 with
        | mk op2 args2 =>
          dsimp only [optCoreNodeBeq] at h
          rw [coreOp_eq_of_beq (bool_and_left h),
              eq_of_natListBeq (bool_and_right h)]

@[expose] def checkCoreGuardBounded (bound : Nat) : CoreGuard → Bool
  | .addNoOverflow _ lid rid => Nat.blt lid bound && Nat.blt rid bound
  | .subNoUnderflow lid rid => Nat.blt lid bound && Nat.blt rid bound
  | .mulNoOverflow _ lid rid => Nat.blt lid bound && Nat.blt rid bound
  | .shiftLtWidth _ amtId => Nat.blt amtId bound
  | .ltPow2 nid _ => Nat.blt nid bound
  | .nonzero nid => Nat.blt nid bound

@[expose] noncomputable def checkCoreGuardsBounded (bound : Nat) (gs : List CoreGuard) :
    Bool :=
  List.foldr (fun g acc => checkCoreGuardBounded bound g && acc) true gs

private theorem evalCoreGuard_prefix_eq (env : Nat → Nat)
    (a1 a2 : IdxTrie CoreNode) {bound : Nat}
    (hAgree : ∀ k, k < bound → idxTrieGet a1 k = idxTrieGet a2 k) :
    ∀ {g : CoreGuard},
      checkCoreGuardBounded bound g = true →
      evalCoreGuard env a1 g = evalCoreGuard env a2 g
  | .addNoOverflow w lid rid, hB => by
    dsimp only [evalCoreGuard]
    rw [evalCoreNode_prefix_eq env a1 a2 hAgree
          ((nat_blt_iff lid bound).1 (bool_and_left hB)),
        evalCoreNode_prefix_eq env a1 a2 hAgree
          ((nat_blt_iff rid bound).1 (bool_and_right hB))]
  | .subNoUnderflow lid rid, hB => by
    dsimp only [evalCoreGuard]
    rw [evalCoreNode_prefix_eq env a1 a2 hAgree
          ((nat_blt_iff lid bound).1 (bool_and_left hB)),
        evalCoreNode_prefix_eq env a1 a2 hAgree
          ((nat_blt_iff rid bound).1 (bool_and_right hB))]
  | .mulNoOverflow w lid rid, hB => by
    dsimp only [evalCoreGuard]
    rw [evalCoreNode_prefix_eq env a1 a2 hAgree
          ((nat_blt_iff lid bound).1 (bool_and_left hB)),
        evalCoreNode_prefix_eq env a1 a2 hAgree
          ((nat_blt_iff rid bound).1 (bool_and_right hB))]
  | .shiftLtWidth w amtId, hB => by
    dsimp only [evalCoreGuard]
    rw [evalCoreNode_prefix_eq env a1 a2 hAgree
          ((nat_blt_iff amtId bound).1 hB)]
  | .ltPow2 nid exp, hB => by
    dsimp only [evalCoreGuard]
    rw [evalCoreNode_prefix_eq env a1 a2 hAgree
          ((nat_blt_iff nid bound).1 hB)]
  | .nonzero nid, hB => by
    dsimp only [evalCoreGuard]
    rw [evalCoreNode_prefix_eq env a1 a2 hAgree
          ((nat_blt_iff nid bound).1 hB)]

private theorem evalCoreGuards_prefix_eq (env : Nat → Nat)
    (a1 a2 : IdxTrie CoreNode) {bound : Nat}
    (hAgree : ∀ k, k < bound → idxTrieGet a1 k = idxTrieGet a2 k) :
    ∀ (gs : List CoreGuard),
      checkCoreGuardsBounded bound gs = true →
      evalCoreGuards env a1 gs = evalCoreGuards env a2 gs
  | [], _ => rfl
  | g :: gs, hB => by
    have hTail := evalCoreGuards_prefix_eq env a1 a2 hAgree gs (bool_and_right hB)
    dsimp only [evalCoreGuards, List.foldr] at hTail
    dsimp only [evalCoreGuards, List.foldr]
    rw [evalCoreGuard_prefix_eq env a1 a2 hAgree (bool_and_left hB), hTail]

/-- Pure kernel-reducible check underlying `domSubsumeGate` (zero `Prop`
arguments, fast under `BoolCertCut.seal _ _ rfl`). -/
@[expose] noncomputable def domSubsumeCheck {W : Type} (specs : List (OpenRuleSpec W))
    (src : DomBlockIn) (out : DomBlockOut) (w : DomBlockWitness W) : Bool :=
  let facts := collectDomFacts src.cfg src.targetBid w.domAncestors
  let safe := markSafeList out.arenaOut w.safeNodes .leaf
  let blockGds := getBlockGuards src.cfg src.targetBid
  checkDomTree src.cfg.dt &&
  Nat.blt src.targetBid src.cfg.dt.numBlocks &&
  checkStrictDoms src.cfg.dt src.targetBid w.domAncestors &&
  coreGuardListBeq out.guardsOut [] &&
  Nat.blt src.srcRetId src.cfg.nodeBound &&
  checkRange16
    (fun k => optCoreNodeBeq (idxTrieGet out.arenaOut k)
                             (idxTrieGet src.cfg.arena k))
    src.cfg.nodeBound &&
  checkAllCoreFactsBounded src.cfg.nodeBound facts &&
  checkCoreGuardsBounded src.cfg.nodeBound blockGds &&
  checkGuardsSubsumed out.arenaOut safe facts blockGds &&
  verifyOpenDagGoal specs out.arenaOut (buildCoreCtxTrie facts)
    w.dagSteps src.srcRetId out.retId .refines

@[expose] def domBlockWitnessSize {W : Type} (w : DomBlockWitness W) : Nat :=
  w.domAncestors.length + w.safeNodes.length + binSeqSize w.dagSteps

/-- `CertifiedGate` proving dominator-scoped guard elision + open-pack DAG
optimization (`SemRefinesUnder (DomEntryPre src)`). -/
@[expose] noncomputable def domSubsumeGate {W : Type} (specs : List (OpenRuleSpec W))
    (hSpecs : OpenSpecsSound specs) (maxStepsPerNode : Nat) :
    CertifiedGate DomBlockIn DomBlockOut (DomBlockWitness W)
      (fun _ => True)
      (fun src out =>
        SemRefinesUnder (DomEntryPre src)
          (evalDomSourceBlock src)
          (evalDomCompiledBlock out)) where
  maxWitness := fun src => maxStepsPerNode * (src.cfg.nodeBound + 1)
  wSize := domBlockWitnessSize
  check := domSubsumeCheck specs
  sound := by
    intro src out w _ _ hChk
    dsimp only [domSubsumeCheck] at hChk
    have hDag := bool_and_right hChk; have c8 := bool_and_left hChk
    have hGds := bool_and_right c8; have c7 := bool_and_left c8
    have hGdsBnd := bool_and_right c7; have c6 := bool_and_left c7
    have hBnd := bool_and_right c6; have c5 := bool_and_left c6
    have hRng := bool_and_right c5; have c4 := bool_and_left c5
    have hRetLt := (nat_blt_iff _ _).1 (bool_and_right c4)
    have c3 := bool_and_left c4
    have hEmptyG := eq_of_coreGuardListBeq out.guardsOut [] (bool_and_right c3)
    have c2 := bool_and_left c3
    have hAnc := bool_and_right c2
    have c1 := bool_and_left c2
    have hDt := bool_and_left c1
    have hAgree : ∀ k, k < src.cfg.nodeBound →
        idxTrieGet out.arenaOut k = idxTrieGet src.cfg.arena k :=
      fun k hk => eq_of_optCoreNodeBeq (checkRange16_sound _ hRng k hk)
    intro q hPre hNoUbSrc
    have hFactsSrc := collectDomFacts_sound src hDt q hPre w.domAncestors hAnc
    have hFactsOut :=
      allCoreFactsHold_agree q.2 src.cfg.arena out.arenaOut
        (fun k hk => (hAgree k hk).symm) _ hBnd hFactsSrc
    have hCtxTrie :=
      buildCoreCtxTrieAux_holds q.2 out.arenaOut _ 0 .leaf hFactsOut
        (coreCtxLeaf_holds q.2 out.arenaOut)
    have hRef :=
      verifyOpenDagGoal_sound specs hSpecs q.2 out.arenaOut
        (buildCoreCtxTrie (collectDomFacts src.cfg src.targetBid w.domAncestors))
        w.dagSteps src.srcRetId out.retId .refines hCtxTrie hDag
    dsimp only [ValOutcome.evalRel] at hRef
    rw [evalCoreNode_prefix_eq q.2 out.arenaOut src.cfg.arena hAgree hRetLt]
      at hRef
    have hSafe := markSafeList_holds q.2 out.arenaOut w.safeNodes
    have hGdsSrcEq :=
      evalCoreGuards_prefix_eq q.2 out.arenaOut src.cfg.arena hAgree
        (getBlockGuards src.cfg src.targetBid) hGdsBnd
    have hGdsRes :=
      checkGuardsSubsumed_sound q.2 out.arenaOut hSafe _ hFactsOut _ hGds
    cases hGdsRes with
    | inr hGdsUb =>
      rw [hGdsSrcEq] at hGdsUb
      exact False.elim (hNoUbSrc (by
        dsimp only [evalDomSourceBlock, evalCoreBlockWithGuards]
        rw [hGdsUb]; rfl))
    | inl hGdsOk =>
      rw [hGdsSrcEq] at hGdsOk
      have hSem :=
        ValOutcome.semRefines_of_refines (Q := Unit) (fun _ => hRef)
          () True.intro (fun hUb => hNoUbSrc (by
            dsimp only [evalDomSourceBlock, evalCoreBlockWithGuards]
            rw [hGdsOk]
            exact hUb))
      refine ⟨fun hUbTgt => hSem.1 ?_, fun res hResTgt => ?_⟩
      · dsimp only [evalDomCompiledBlock, evalCoreBlockWithGuards] at hUbTgt
        rw [hEmptyG] at hUbTgt
        exact hUbTgt
      · dsimp only [evalDomCompiledBlock, evalCoreBlockWithGuards] at hResTgt
        rw [hEmptyG] at hResTgt
        have hS := hSem.2 res hResTgt
        dsimp only [evalDomSourceBlock, evalCoreBlockWithGuards]
        rw [hGdsOk]
        exact hS

/-- Proof-free bounded cut predicate for `StepWp.BoolCertCut.seal _ _ rfl`. -/
@[expose] noncomputable def domSubsumeCutCheck {W : Type} (specs : List (OpenRuleSpec W))
    (maxStepsPerNode : Nat)
    (p : DomBlockIn × DomBlockOut × DomBlockWitness W) : Bool :=
  Nat.ble (domBlockWitnessSize p.2.2)
    (maxStepsPerNode * (p.1.cfg.nodeBound + 1)) &&
  domSubsumeCheck specs p.1 p.2.1 p.2.2

/-- Soundness theorem for `StepWp.BoolCertCut`-sealed dominator-scoped DAG
certificates over `OpenRulePack`. -/
theorem domSubsume_boolCertCut_sound {W : Type}
    (specs : List (OpenRuleSpec W)) (hSpecs : OpenSpecsSound specs)
    (maxStepsPerNode : Nat)
    {src : DomBlockIn} {out : DomBlockOut} {w : DomBlockWitness W}
    (hCut : Anneal.Framework.StepWp.BoolCertCut
      (domSubsumeCutCheck specs maxStepsPerNode) (src, out, w)) :
    SemRefinesUnder (DomEntryPre src)
      (evalDomSourceBlock src) (evalDomCompiledBlock out) := by
  have h0 := Anneal.Framework.StepWp.BoolCertCut.unseal hCut
  dsimp only [domSubsumeCutCheck] at h0
  exact (domSubsumeGate specs hSpecs maxStepsPerNode).sound src out w
    True.intro (Nat.le_of_ble_eq_true (bool_and_left h0)) (bool_and_right h0)

/-! ### 3.1 `TreeCert` + Dominator Bridge (`treeDomSubsumeGate`) -/

/-- Convert a 64-bit `Anneal.Backend.GuardCond` into a `CtxFact` when satisfied
at entry to a dominating block. -/
@[expose] def guardCondToCtxFact64 : GuardCond → CtxFact
  | .addNoOverflow lid rid => .addNoOverflow lid rid
  | .subNoUnderflow lid rid => .subNoUnderflow lid rid
  | .shiftLt64 amtId => .ltPow2 amtId 6
  | .ltPow2 nid exp => .ltPow2 nid exp

@[expose] noncomputable def guardCondsToCtxFacts64 (gs : List GuardCond) : List CtxFact :=
  List.foldr (fun g acc => guardCondToCtxFact64 g :: acc) [] gs

/-- 64-bit `TreeCert`-native CFG pairing `DomTreeCert` with `IdxTrie DagNode`,
64-bit `GuardCond`s, and `CandidateFact`s. -/
structure TreeDomCfg where
  dt          : DomTreeCert
  arena       : IdxTrie DagNode
  srcBound    : Nat
  blockGuards : IdxTrie (List GuardCond)
  blockFacts  : IdxTrie (List CandidateFact)

@[expose] def getTreeDomGuards (cfg : TreeDomCfg) (bid : Nat) :
    List GuardCond :=
  match idxTrieGet cfg.blockGuards bid with
  | none => []
  | some gs => gs

@[expose] def getTreeDomFacts (cfg : TreeDomCfg) (bid : Nat) :
    List CandidateFact :=
  match idxTrieGet cfg.blockFacts bid with
  | none => []
  | some fs => fs

structure TreeDomBlockIn where
  cfg       : TreeDomCfg
  targetBid : Nat
  srcRetId  : Nat

structure TreeDomWitness where
  domAncestors : List Nat
  treeSteps    : BinSeq (Nat × TreeStep)

@[expose] def TreeDomEntryPre (src : TreeDomBlockIn)
    (q : List Nat × (Nat → Nat)) : Prop :=
  ValidRevPath src.cfg.dt.entry src.cfg.dt.succs src.targetBid q.1 ∧
  (∀ u, natMem u (revPathTail q.1) = true →
    evalGuards (valsOfPrefix q.2 src.cfg.arena src.cfg.srcBound)
      (getTreeDomGuards src.cfg u) = some true ∧
    AllCtxFactsHold (valsOfPrefix q.2 src.cfg.arena src.cfg.srcBound)
      (extractProvenFacts (getTreeDomFacts src.cfg u))) ∧
  AllCtxFactsHold (valsOfPrefix q.2 src.cfg.arena src.cfg.srcBound)
    (extractProvenFacts (getTreeDomFacts src.cfg src.targetBid))

@[expose] def evalTreeDomSourceBlock (src : TreeDomBlockIn)
    (q : List Nat × (Nat → Nat)) (out : ExecOutcome Nat Unit) : Prop :=
  evalTreeBlockWithGuards (getTreeDomGuards src.cfg src.targetBid)
    src.cfg.arena src.cfg.srcBound src.srcRetId q.2 out

@[expose] def evalTreeDomCompiledBlock (srcBound : Nat)
    (u : TreeCompiledBlockUnit) (q : List Nat × (Nat → Nat))
    (out : ExecOutcome Nat Unit) : Prop :=
  evalTreeBlockWithGuards u.guardsOut u.arenaOut srcBound u.retId q.2 out

@[expose] noncomputable def collectTreeDomCtxFacts (cfg : TreeDomCfg) (bid : Nat)
    (ancs : List Nat) : List CtxFact :=
  extractProvenFacts (getTreeDomFacts cfg bid) ++
  List.foldr
    (fun d acc =>
      extractProvenFacts (getTreeDomFacts cfg d) ++
      guardCondsToCtxFacts64 (getTreeDomGuards cfg d) ++ acc)
    [] ancs

private theorem evalGuards_ok_implies_facts (vals : List (PoisonOr Nat)) :
    ∀ (gs : List GuardCond),
      evalGuards vals gs = some true →
      AllCtxFactsHold vals (guardCondsToCtxFacts64 gs)
  | [], _ => fun _ _ h => by nomatch h
  | g :: gs, hEv => by
    dsimp only [evalGuards, List.foldr] at hEv
    cases hG : evalGuard vals g with
    | none => rw [hG] at hEv; nomatch hEv
    | some b =>
      rw [hG] at hEv
      cases b with
      | false => nomatch hEv
      | true =>
        have hTail := evalGuards_ok_implies_facts vals gs hEv
        have hHead : CtxFactHolds vals (guardCondToCtxFact64 g) := by
          cases g with
          | addNoOverflow lid rid =>
            dsimp only [evalGuard] at hG
            cases hL : listNthOpt vals lid with
            | none => rw [hL] at hG; nomatch hG
            | some pl =>
              rw [hL] at hG
              cases pl with
              | poison => nomatch hG
              | val a =>
                cases hR : listNthOpt vals rid with
                | none => rw [hR] at hG; nomatch hG
                | some pr =>
                  rw [hR] at hG
                  cases pr with
                  | poison => nomatch hG
                  | val b =>
                    injection hG with hBt
                    intro a' b' ha' hb'
                    rw [hL] at ha'; injection ha' with hPa; injection hPa with hEa
                    rw [hR] at hb'; injection hb' with hPb; injection hPb with hEb
                    rw [← hEa, ← hEb]
                    exact (nat_blt_iff (a + b) u64Mod).1 hBt
          | subNoUnderflow lid rid =>
            dsimp only [evalGuard] at hG
            cases hL : listNthOpt vals lid with
            | none => rw [hL] at hG; nomatch hG
            | some pl =>
              rw [hL] at hG
              cases pl with
              | poison => nomatch hG
              | val a =>
                cases hR : listNthOpt vals rid with
                | none => rw [hR] at hG; nomatch hG
                | some pr =>
                  rw [hR] at hG
                  cases pr with
                  | poison => nomatch hG
                  | val b =>
                    injection hG with hBt
                    intro a' b' ha' hb'
                    rw [hL] at ha'; injection ha' with hPa; injection hPa with hEa
                    rw [hR] at hb'; injection hb' with hPb; injection hPb with hEb
                    rw [← hEa, ← hEb]
                    exact (nat_ble_iff b a).1 hBt
          | shiftLt64 amtId =>
            dsimp only [evalGuard] at hG
            cases hL : listNthOpt vals amtId with
            | none => rw [hL] at hG; nomatch hG
            | some pl =>
              rw [hL] at hG
              cases pl with
              | poison => nomatch hG
              | val a =>
                injection hG with hBt
                intro v' hv'
                rw [hL] at hv'; injection hv' with hPv; injection hPv with hEv'
                rw [← hEv']
                exact (nat_blt_iff a 64).1 hBt
          | ltPow2 nid exp =>
            dsimp only [evalGuard] at hG
            cases hL : listNthOpt vals nid with
            | none => rw [hL] at hG; nomatch hG
            | some pl =>
              rw [hL] at hG
              cases pl with
              | poison => nomatch hG
              | val a =>
                injection hG with hBt
                intro v' hv'
                rw [hL] at hv'; injection hv' with hPv; injection hPv with hEv'
                rw [← hEv']
                exact (nat_blt_iff a (Nat.pow 2 exp)).1 hBt
        intro idx f hNth
        cases idx with
        | zero =>
          dsimp only [guardCondsToCtxFacts64, List.foldr, listNthOpt] at hNth
          injection hNth with hEq; rw [← hEq]; exact hHead
        | succ k =>
          dsimp only [guardCondsToCtxFacts64, List.foldr, listNthOpt] at hNth
          exact hTail k f hNth

private theorem allCtxFactsHold_append_vals (vals : List (PoisonOr Nat)) :
    ∀ {fs1 fs2 : List CtxFact},
      AllCtxFactsHold vals fs1 →
      AllCtxFactsHold vals fs2 →
      AllCtxFactsHold vals (fs1 ++ fs2)
  | [], _, _, h2 => fun i f hi => h2 i f hi
  | _ :: xs, fs2, h1, h2 => fun idx f hi => by
    cases idx with
    | zero =>
      dsimp only [listNthOpt] at hi
      injection hi with hEq; rw [← hEq]
      exact h1 0 _ rfl
    | succ k =>
      dsimp only [listNthOpt] at hi
      exact allCtxFactsHold_append_vals vals
        (fun j fc hj => h1 (j + 1) fc hj) h2 k f hi

private theorem dropPrefixCtxFacts (vals : List (PoisonOr Nat)) (fs0 : List CtxFact) :
    ∀ (p : List CtxFact),
      AllCtxFactsHold vals (p ++ fs0) →
      AllCtxFactsHold vals fs0
  | [], h => h
  | _ :: ps, h => dropPrefixCtxFacts vals fs0 ps (fun i fc hi => h (i + 1) fc hi)

private theorem collectTreeDomCtxFacts_sound (src : TreeDomBlockIn)
    (hDt : checkDomTree src.cfg.dt = true)
    (q : List Nat × (Nat → Nat)) (hPre : TreeDomEntryPre src q) :
    ∀ (ancs : List Nat),
      checkStrictDoms src.cfg.dt src.targetBid ancs = true →
      AllCtxFactsHold (valsOfPrefix q.2 src.cfg.arena src.cfg.srcBound)
        (collectTreeDomCtxFacts src.cfg src.targetBid ancs)
  | [], _ => by
    dsimp only [collectTreeDomCtxFacts, List.foldr]
    rw [List.append_nil]
    exact hPre.2.2
  | d :: ds, hChk => by
    dsimp only [checkStrictDoms, List.foldr] at hChk
    have hTail :=
      collectTreeDomCtxFacts_sound src hDt q hPre ds (bool_and_right hChk)
    have hHead := bool_and_left hChk
    have hDom := bool_and_right hHead
    have hNeB := bool_and_right (bool_and_left hHead)
    have hNe : d ≠ src.targetBid := by
      intro hEq; rw [hEq, nat_beq_refl src.targetBid] at hNeB; nomatch hNeB
    have hInTail := checkDomTree_strictDom_in_tail hDt hPre.1 d hNe hDom
    have hMemTail : natMem d (revPathTail q.1) = true := by
      cases hQ : q.1 with
      | nil => rw [hQ] at hInTail; exact False.elim hInTail
      | cons _ _ => rw [hQ] at hInTail; exact hInTail
    have ⟨hGdsD, hFactsD⟩ := hPre.2.1 d hMemTail
    have hGdsToF := evalGuards_ok_implies_facts _ _ hGdsD
    dsimp only [collectTreeDomCtxFacts] at hTail
    dsimp only [collectTreeDomCtxFacts]
    dsimp only [List.foldr]
    exact allCtxFactsHold_append_vals _ hPre.2.2
      (allCtxFactsHold_append_vals _
        (allCtxFactsHold_append_vals _ hFactsD hGdsToF)
        (dropPrefixCtxFacts (valsOfPrefix q.2 src.cfg.arena src.cfg.srcBound) _ _ hTail))

@[expose] noncomputable def optDagNodeBeqDom (o1 o2 : Option DagNode) : Bool :=
  match o1 with
  | none =>
    match o2 with
    | none => true
    | some _ => false
  | some d1 =>
    match o2 with
    | none => false
    | some d2 => SsaOp.beq d1.op d2.op && natListBeq d1.args d2.args

private theorem eq_of_optDagNodeBeqDom {o1 o2 : Option DagNode}
    (h : optDagNodeBeqDom o1 o2 = true) : o1 = o2 := by
  cases o1 with
  | none => cases o2 with | none => rfl | some _ => nomatch h
  | some d1 =>
    cases o2 with
    | none => nomatch h
    | some d2 =>
      cases d1 with
      | mk op1 args1 =>
        cases d2 with
        | mk op2 args2 =>
          dsimp only [optDagNodeBeqDom] at h
          rw [ssaOp_eq_of_beq (bool_and_left h),
              eq_of_natListBeq (bool_and_right h)]

@[expose] noncomputable def treeDomSubsumeCheck (src : TreeDomBlockIn)
    (out : TreeCompiledBlockUnit) (w : TreeDomWitness) : Bool :=
  let ctxList := collectTreeDomCtxFacts src.cfg src.targetBid w.domAncestors
  checkDomTree src.cfg.dt &&
  Nat.blt src.targetBid src.cfg.dt.numBlocks &&
  checkStrictDoms src.cfg.dt src.targetBid w.domAncestors &&
  guardListBeq out.guardsOut [] &&
  Nat.blt src.srcRetId src.cfg.srcBound &&
  checkRange16
    (fun k => optDagNodeBeqDom (idxTrieGet out.arenaOut k)
                               (idxTrieGet src.cfg.arena k))
    src.cfg.srcBound &&
  checkAllCtxFactsBounded src.cfg.srcBound ctxList &&
  checkGuardsDischarged (getTreeDomGuards src.cfg src.targetBid) ctxList &&
  verifyTreeDagGoal out.arenaOut (buildCtxTrie ctxList) w.treeSteps
    src.srcRetId out.retId .refines

@[expose] def treeDomWitnessSize (w : TreeDomWitness) : Nat :=
  w.domAncestors.length + binSeqSize w.treeSteps

private theorem treeDom_valsOfPrefixAux_eq_of_agree (env : Nat → Nat)
    (a1 a2 : IdxTrie DagNode) {bound : Nat}
    (hAgree : ∀ k, k < bound → idxTrieGet a1 k = idxTrieGet a2 k) :
    ∀ (n base : Nat), base + n ≤ bound →
      valsOfPrefixAux env a1 n base = valsOfPrefixAux env a2 n base
  | 0, _, _ => rfl
  | m + 1, base, hLe => by
    have hRestLe : (base + 1) + m ≤ bound := by
      rw [Nat.add_assoc, Nat.add_comm 1 m]; exact hLe
    have hBaseLt : base < bound :=
      Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right (Nat.succ_pos m)) hLe
    have hHead := evalTreeNode_prefix_eq env a1 a2 hAgree hBaseLt
    have hTail := treeDom_valsOfPrefixAux_eq_of_agree env a1 a2 hAgree m
      (base + 1) hRestLe
    dsimp only [valsOfPrefixAux] at hTail
    dsimp only [valsOfPrefixAux]
    rw [hHead]
    exact congrArg (evalTreeNode env a2 base :: ·) hTail

private theorem treeDom_ctxFact_of_prefix (env : Nat → Nat)
    (arena : IdxTrie DagNode) {bound : Nat} {f : CtxFact}
    (hBnd : checkCtxFactBounded bound f = true)
    (hVal : CtxFactHolds (valsOfPrefix env arena bound) f) :
    TreeCtxFactHolds env arena f := by
  cases f with
  | ltPow2 nid _ =>
    have hLt := (nat_blt_iff nid bound).1 hBnd
    intro v hv
    have hNth := listNthOpt_valsOfPrefix env arena hLt
    rw [hv] at hNth; exact hVal v hNth
  | addNoOverflow lid rid =>
    have hL := (nat_blt_iff lid bound).1 (bool_and_left hBnd)
    have hR := (nat_blt_iff rid bound).1 (bool_and_right hBnd)
    intro a b ha hb
    have hNL := listNthOpt_valsOfPrefix env arena hL
    have hNR := listNthOpt_valsOfPrefix env arena hR
    rw [ha] at hNL; rw [hb] at hNR; exact hVal a b hNL hNR
  | subNoUnderflow lid rid =>
    have hL := (nat_blt_iff lid bound).1 (bool_and_left hBnd)
    have hR := (nat_blt_iff rid bound).1 (bool_and_right hBnd)
    intro a b ha hb
    have hNL := listNthOpt_valsOfPrefix env arena hL
    have hNR := listNthOpt_valsOfPrefix env arena hR
    rw [ha] at hNL; rw [hb] at hNR; exact hVal a b hNL hNR

private theorem treeDom_buildCtxTrieAux_holds (env : Nat → Nat)
    (arena : IdxTrie DagNode) (bound : Nat) :
    ∀ (cs : List CtxFact) (idx : Nat) (t : IdxTrie CtxFact),
      AllCtxFactsHold (valsOfPrefix env arena bound) cs →
      checkAllCtxFactsBounded bound cs = true →
      TreeCtxTrieHolds env arena t →
      TreeCtxTrieHolds env arena (buildCtxTrieAux cs idx t)
  | [], _, _, _, _, hT => hT
  | f :: fs, idx, t, hAll, hBnd, hT => by
    have hF : TreeCtxFactHolds env arena f :=
      treeDom_ctxFact_of_prefix env arena (bool_and_left hBnd) (hAll 0 f rfl)
    have hT' : TreeCtxTrieHolds env arena (idxTrieSet t idx f) :=
      fun p c hGet => by
        cases rawTreeGetFuel_set_cases 17 t (idxToPos16 idx) p f c hGet with
        | inl hEq => rw [hEq]; exact hF
        | inr hOld => exact hT p c hOld
    exact treeDom_buildCtxTrieAux_holds env arena bound fs (idx + 1)
      (idxTrieSet t idx f) (fun i fc hi => hAll (i + 1) fc hi)
      (bool_and_right hBnd) hT'

/-- `CertifiedGate` bridging `TreeCert` (`IdxTrie DagNode`, `BinSeq TreeStep`)
with `DomTreeCert` dominator guard/fact subsumption. -/
@[expose] noncomputable def treeDomSubsumeGate (maxStepsPerNode : Nat) :
    CertifiedGate TreeDomBlockIn TreeCompiledBlockUnit TreeDomWitness
      (fun _ => True)
      (fun src out =>
        SemRefinesUnder (TreeDomEntryPre src)
          (evalTreeDomSourceBlock src)
          (evalTreeDomCompiledBlock src.cfg.srcBound out)) where
  maxWitness := fun src => maxStepsPerNode * (src.cfg.srcBound + 1)
  wSize := treeDomWitnessSize
  check := treeDomSubsumeCheck
  sound := by
    intro src out w _ _ hChk
    dsimp only [treeDomSubsumeCheck] at hChk
    have hDag := bool_and_right hChk; have c7 := bool_and_left hChk
    have hGds := bool_and_right c7; have c6 := bool_and_left c7
    have hBnd := bool_and_right c6; have c5 := bool_and_left c6
    have hRng := bool_and_right c5; have c4 := bool_and_left c5
    have hRetLt := (nat_blt_iff _ _).1 (bool_and_right c4)
    have c3 := bool_and_left c4
    have hEmptyG := eq_of_guardListBeq out.guardsOut [] (bool_and_right c3)
    have c2 := bool_and_left c3
    have hAnc := bool_and_right c2
    have c1 := bool_and_left c2
    have hDt := bool_and_left c1
    have hAgree : ∀ k, k < src.cfg.srcBound →
        idxTrieGet out.arenaOut k = idxTrieGet src.cfg.arena k :=
      fun k hk => eq_of_optDagNodeBeqDom (checkRange16_sound _ hRng k hk)
    intro q hPre hNoUbSrc
    have hCtx := collectTreeDomCtxFacts_sound src hDt q hPre w.domAncestors hAnc
    have hTreeUnit :
        SemRefinesUnder
          (fun env =>
            AllCtxFactsHold (valsOfPrefix env src.cfg.arena src.cfg.srcBound)
              (collectTreeDomCtxFacts src.cfg src.targetBid w.domAncestors))
          (evalTreeBlockWithGuards (getTreeDomGuards src.cfg src.targetBid)
            src.cfg.arena src.cfg.srcBound src.srcRetId)
          (evalTreeBlockWithGuards out.guardsOut out.arenaOut
            src.cfg.srcBound out.retId) := by
      intro env hCtxEnv hNoUbEnv
      have hNotFalse :=
        checkGuardsDischarged_ne_false _ _ hCtxEnv
          (getTreeDomGuards src.cfg src.targetBid) hGds
      have hValsEq :
          valsOfPrefix env out.arenaOut src.cfg.srcBound =
            valsOfPrefix env src.cfg.arena src.cfg.srcBound :=
        treeDom_valsOfPrefixAux_eq_of_agree env out.arenaOut src.cfg.arena hAgree
          src.cfg.srcBound 0 (by rw [Nat.zero_add]; exact Nat.le_refl _)
      cases hEvG :
          evalGuards (valsOfPrefix env src.cfg.arena src.cfg.srcBound)
            (getTreeDomGuards src.cfg src.targetBid) with
      | none =>
        exact False.elim (hNoUbEnv (by
          dsimp only [evalTreeBlockWithGuards]; rw [hEvG]))
      | some b =>
        cases b with
        | false => exact False.elim (hNotFalse hEvG)
        | true =>
          have hOutCtxAll :
              AllCtxFactsHold
                (valsOfPrefix env out.arenaOut src.cfg.srcBound)
                (collectTreeDomCtxFacts src.cfg src.targetBid w.domAncestors) := by
            rw [hValsEq]; exact hCtxEnv
          have hCtxTrie :=
            treeDom_buildCtxTrieAux_holds env out.arenaOut src.cfg.srcBound
              (collectTreeDomCtxFacts src.cfg src.targetBid w.domAncestors)
              0 .leaf hOutCtxAll hBnd (treeCtxLeaf_holds env out.arenaOut)
          have hRef :=
            verifyTreeDagGoal_sound env out.arenaOut _ w.treeSteps
              src.srcRetId out.retId .refines hCtxTrie hDag
          rw [evalTreeNode_prefix_eq env out.arenaOut src.cfg.arena hAgree hRetLt]
            at hRef
          cases hSrcVal : evalTreeNode env src.cfg.arena src.srcRetId with
          | poison =>
            exact False.elim (hNoUbEnv (by
              dsimp only [evalTreeBlockWithGuards]; rw [hEvG, hSrcVal]))
          | val vs =>
            rw [hSrcVal] at hRef
            cases hOptVal : evalTreeNode env out.arenaOut out.retId with
            | poison => rw [hOptVal] at hRef; exact False.elim hRef
            | val vo =>
              rw [hOptVal] at hRef
              have hVsVo : vs = vo := hRef
              refine ⟨fun hUbTgt => ?_, fun res hResTgt => ?_⟩
              · dsimp only [evalTreeBlockWithGuards] at hUbTgt
                rw [hEmptyG] at hUbTgt
                dsimp only [evalGuards, List.foldr] at hUbTgt
                rw [hOptVal] at hUbTgt; nomatch hUbTgt
              · dsimp only [evalTreeBlockWithGuards] at hResTgt
                rw [hEmptyG] at hResTgt
                dsimp only [evalGuards, List.foldr] at hResTgt
                rw [hOptVal] at hResTgt
                dsimp only [evalTreeBlockWithGuards]
                rw [hEvG, hSrcVal, hVsVo]; exact hResTgt
    exact hTreeUnit q.2 hCtx hNoUbSrc

@[expose] noncomputable def treeDomSubsumeCutCheck (maxStepsPerNode : Nat)
    (p : TreeDomBlockIn × TreeCompiledBlockUnit × TreeDomWitness) : Bool :=
  Nat.ble (treeDomWitnessSize p.2.2)
    (maxStepsPerNode * (p.1.cfg.srcBound + 1)) &&
  treeDomSubsumeCheck p.1 p.2.1 p.2.2

theorem treeDomSubsume_boolCertCut_sound (maxStepsPerNode : Nat)
    {src : TreeDomBlockIn} {out : TreeCompiledBlockUnit}
    {w : TreeDomWitness}
    (hCut : Anneal.Framework.StepWp.BoolCertCut
      (treeDomSubsumeCutCheck maxStepsPerNode) (src, out, w)) :
    SemRefinesUnder (TreeDomEntryPre src)
      (evalTreeDomSourceBlock src)
      (evalTreeDomCompiledBlock src.cfg.srcBound out) := by
  have h0 := Anneal.Framework.StepWp.BoolCertCut.unseal hCut
  dsimp only [treeDomSubsumeCutCheck] at h0
  exact (treeDomSubsumeGate maxStepsPerNode).sound src out w True.intro
    (Nat.le_of_ble_eq_true (bool_and_left h0)) (bool_and_right h0)

end Anneal.Backend.Core

end
