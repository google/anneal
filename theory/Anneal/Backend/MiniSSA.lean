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
public import Trusted.MirModel
public import Anneal.InitLemmas
public import Anneal.NatBitwise
public import Anneal.PTree
public import Anneal.Framework.StepWp
public import Anneal.Hybrid
public import Anneal.Backend.Rules
public import Anneal.Backend.CtxFact
public import Anneal.Backend.CongruenceDagCtx
public import Anneal.Backend.PassRefines
public import Anneal.Backend.Core

public section

/-!
# Width-Parameterized Multi-Block SSA CFG (`Anneal.Backend.MiniSSA`)

Pass-1 (`0`-TCB, `0` `._unsafe_rec`, `SPARSE=0`) width-parameterized SSA CFG
semantics and refinement calculus over `Anneal.Backend.Core`:

1. **SSA Types, Registers, & Instructions (`SsaTy`, `SsaParam`, `SsaInst`,
   `SsaTerm`, `SsaBlock`, `SsaFunc`):** Block-parameterized multi-block CFG IR
   with explicit per-value bitwidths, `CoreOp` operations, and sequential
   `CoreGuard` assertions.
2. **4-Point Operational Step Semantics (`ssaStep`, `evalSsaCfgFuel`,
   `evalSsaCfg`, `SsaRefinesUnder`):** Maps directly into
   `Trusted.MirSemantics.StepResult` (`.step` / `.done` / `.fault`) and
   `ExecOutcome Nat Unit` (`.returned` / `.aborted` / `.faultUB` / `.diverged`),
   preserving `.ok` / `.trap` / `.poison` / `.immediateUB` distinctions and
   width well-typedness (`execSsaInsts_wellTyped`).
3. **Dominator-Tree Block-Reachability Invariant (`checkSsaDomTree`,
   `SsaPathReached`, `ssaPathReached_entry`, `ssaPathReached_step`,
   `ssaPathReached_strictDom`):** Single-step inductive block-reachability
   invariant over `curBid` with existentially quantified predecessor arguments,
   establishing via `@Nat.rec` that any reachable CFG block `curBid` has a
   valid CFG path `ValidRevPath` from `fn.entry` and that every strict
   dominator in `DomTreeCert` executed cleanly on that path.
4. **CFG Refinement & `Core.DomSubsume` Bridge (`ssa_cfg_invariant_refines`,
   `execSsaInst_guard_elide_refines`, `checkSsaInstsCoreWindow_sound`,
   `checkSsaBlockCoreRet_sound`, `ssaCfg_domSubsumeCut_sound`):** Lifts both
   arbitrary block-simulation invariants and sealed
   `DomSubsume.domSubsumeCutCheck` (`BoolCertCut`) block certificates to full
   multi-block CFG `SemRefinesUnder` theorems.
-/

namespace Anneal.Backend.MiniSSA

open Trusted.MirSemantics Anneal.InitLemmas Anneal.NatBitwise Anneal.PTree
open Anneal.Framework.StepWp Anneal.Hybrid Anneal.Backend Anneal.Backend.Core

/-! ## 1. Width-Parameterized SSA Types, Parameters, and Register Files -/

/-- Explicit integer scalar type with arbitrary bitwidth `width` and signedness
annotation. -/
structure SsaTy where
  width  : Nat := 64
  signed : Bool := false

/-- Block formal parameter `(reg, ty)`. -/
structure SsaParam where
  reg : Nat
  ty  : SsaTy

@[expose] def boolEq (a b : Bool) : Bool :=
  match a with
  | true => b
  | false =>
    match b with
    | true => false
    | false => true

theorem eq_of_boolEq {a b : Bool} (h : boolEq a b = true) : a = b := by
  cases a with
  | true =>
    cases b with
    | true => rfl
    | false => nomatch h
  | false =>
    cases b with
    | true => nomatch h
    | false => rfl

@[expose] def SsaTy.beq (a b : SsaTy) : Bool :=
  Nat.beq a.width b.width && boolEq a.signed b.signed

theorem ssaTy_eq_of_beq {a b : SsaTy} (h : SsaTy.beq a b = true) : a = b := by
  cases a with
  | mk wa sa =>
    cases b with
    | mk wb sb =>
      dsimp only [SsaTy.beq] at h
      rw [nat_eq_of_beq (bool_and_left h), eq_of_boolEq (bool_and_right h)]

@[expose] def SsaParam.beq (a b : SsaParam) : Bool :=
  Nat.beq a.reg b.reg && SsaTy.beq a.ty b.ty

theorem ssaParam_eq_of_beq {a b : SsaParam} (h : SsaParam.beq a b = true) :
    a = b := by
  cases a with
  | mk ra ta =>
    cases b with
    | mk rb tb =>
      dsimp only [SsaParam.beq] at h
      rw [nat_eq_of_beq (bool_and_left h), ssaTy_eq_of_beq (bool_and_right h)]

@[expose] noncomputable def ssaParamListBeq (xs0 ys0 : List SsaParam) : Bool :=
  List.foldr
    (fun x ih ys =>
      match ys with
      | .nil => false
      | .cons y ys' => SsaParam.beq x y && ih ys')
    (fun ys =>
      match ys with
      | .nil => true
      | .cons _ _ => false)
    xs0 ys0

theorem eq_of_ssaParamListBeq :
    ∀ (xs ys : List SsaParam), ssaParamListBeq xs ys = true → xs = ys
  | [], [], _ => rfl
  | [], _ :: _, h => by nomatch h
  | _ :: _, [], h => by nomatch h
  | x :: xs, y :: ys, h => by
    dsimp only [ssaParamListBeq, List.foldr] at h
    rw [ssaParam_eq_of_beq (bool_and_left h),
        eq_of_ssaParamListBeq xs ys (bool_and_right h)]

/-- Look up SSA register `reg`, yielding `.poison` when undefined. -/
@[expose] def getSsaReg (locals : IdxTrie (ValOutcome Nat)) (reg : Nat) :
    ValOutcome Nat :=
  match idxTrieGet locals reg with
  | none => .poison
  | some v => v

/-- Look up an argument register list left-to-right (`List.foldr`). -/
@[expose] noncomputable def lookupSsaRegs (locals : IdxTrie (ValOutcome Nat))
    (regs : List Nat) : List (ValOutcome Nat) :=
  List.foldr (fun r acc => getSsaReg locals r :: acc) [] regs

/-- Bind formal block parameters against incoming block arguments (`none` on
arity mismatch; `List.foldr`, `0` `._unsafe_rec`, `0` wildcards). -/
@[expose] noncomputable def bindBlockParams (params : List SsaParam)
    (args : List (ValOutcome Nat)) : Option (IdxTrie (ValOutcome Nat)) :=
  List.foldr
    (fun p ih remaining =>
      match remaining with
      | .nil => none
      | .cons v vs =>
        match ih vs with
        | none => none
        | some m => some (idxTrieSet m p.reg v))
    (fun remaining =>
      match remaining with
      | .nil => some .leaf
      | .cons _ _ => none)
    params args

/-- Register-file invariant: every defined register holds `.ok _` or `.poison`
(never `.trap _` or `.immediateUB`). -/
@[expose] def LocalsNoTrapOrUB (locals : IdxTrie (ValOutcome Nat)) : Prop :=
  ∀ r v, idxTrieGet locals r = some v → v.NoTrapOrUB

/-- Incoming argument-list predicate asserting every element is `.ok _` or
`.poison`. -/
@[expose] def SsaArgsNoTrapOrUB (args : List (ValOutcome Nat)) : Prop :=
  List.foldr (fun v acc => v.NoTrapOrUB ∧ acc) True args

theorem getSsaReg_noTrapOrUB {locals : IdxTrie (ValOutcome Nat)}
    (hL : LocalsNoTrapOrUB locals) (r : Nat) :
    (getSsaReg locals r).NoTrapOrUB := by
  dsimp only [getSsaReg]
  cases hG : idxTrieGet locals r with
  | none => exact True.intro
  | some v => exact hL r v hG

theorem bindBlockParams_noTrapOrUB :
    ∀ (params : List SsaParam) (args : List (ValOutcome Nat))
      {locals : IdxTrie (ValOutcome Nat)},
      SsaArgsNoTrapOrUB args →
      bindBlockParams params args = some locals →
      LocalsNoTrapOrUB locals
  | [], [], _, _, hBind => by
    dsimp only [bindBlockParams, List.foldr] at hBind
    injection hBind with hLeaf
    rw [← hLeaf]
    intro r v hG
    dsimp only [idxTrieGet, rawTreeGetFuel] at hG
    nomatch hG
  | [], _ :: _, _, _, hBind => by
    dsimp only [bindBlockParams, List.foldr] at hBind
    nomatch hBind
  | _ :: _, [], _, _, hBind => by
    dsimp only [bindBlockParams, List.foldr] at hBind
    nomatch hBind
  | p :: ps, v :: vs, locals, hArgs, hBind => by
    dsimp only [SsaArgsNoTrapOrUB, List.foldr] at hArgs
    dsimp only [bindBlockParams, List.foldr] at hBind
    cases hTail : bindBlockParams ps vs with
    | none =>
      dsimp only [bindBlockParams] at hTail
      rw [hTail] at hBind
      nomatch hBind
    | some m =>
      have hm := bindBlockParams_noTrapOrUB ps vs hArgs.2 hTail
      dsimp only [bindBlockParams] at hTail
      rw [hTail] at hBind
      injection hBind with hSet
      rw [← hSet]
      intro r q hG
      dsimp only [idxTrieGet, idxTrieSet] at hG
      cases rawTreeGetFuel_set_cases 17 m (idxToPos16 p.reg) (idxToPos16 r) v q hG with
      | inl hHit => rw [hHit]; exact hArgs.1
      | inr hOld => exact hm r q hOld

/-! ## 2. SSA Instructions, Terminators, Blocks, and Step Semantics -/

/-- SSA basic-block instruction (`2` constructors, `0` wildcards):
- `op dst ty coreOp args`: evaluates `coreOp` at `coreOp.width` on `args`
  (with `SsaInstsWidthMatch` enforcing `coreOp.width = ty.width`), aborting
  immediately on `.trap` / `.immediateUB` and writing `.ok` / `.poison` to
  `dst`.
- `guard cond`: strict `CoreGuard` assertion (`evalSsaGuard`). -/
inductive SsaInst where
  | op    (dst : Nat) (ty : SsaTy) (op : CoreOp) (args : List Nat)
  | guard (cond : CoreGuard)

/-- SSA basic-block terminator (`3` constructors, `0` wildcards). -/
inductive SsaTerm where
  | ret  (reg : Nat)
  | jump (target : Nat) (args : List Nat)
  | brIf (condReg : Nat) (thenTarget : Nat) (thenArgs : List Nat)
         (elseTarget : Nat) (elseArgs : List Nat)

/-- Single SSA basic block pairing typed parameters, sequential instructions,
and a terminator. -/
structure SsaBlock where
  params : List SsaParam
  insts  : List SsaInst
  term   : SsaTerm

/-- Complete multi-block SSA CFG function. -/
structure SsaFunc where
  entry     : Nat
  numBlocks : Nat
  blocks    : IdxTrie SsaBlock

/-- Evaluate one `CoreGuard` strictly against SSA register map `locals`. -/
@[expose] def evalSsaGuard (locals : IdxTrie (ValOutcome Nat)) :
    CoreGuard → ValOutcome Bool
  | .addNoOverflow w lid rid =>
    (getSsaReg locals lid).bindStrict fun a =>
      (getSsaReg locals rid).bindStrict fun b =>
        .ok (Nat.blt (a + b) (pow2W w))
  | .subNoUnderflow lid rid =>
    (getSsaReg locals lid).bindStrict fun a =>
      (getSsaReg locals rid).bindStrict fun b =>
        .ok (Nat.ble b a)
  | .mulNoOverflow w lid rid =>
    (getSsaReg locals lid).bindStrict fun a =>
      (getSsaReg locals rid).bindStrict fun b =>
        .ok (Nat.blt (a * b) (pow2W w))
  | .shiftLtWidth w amtId =>
    (getSsaReg locals amtId).bindStrict fun a =>
      .ok (Nat.blt a w)
  | .ltPow2 nid exp =>
    (getSsaReg locals nid).bindStrict fun v =>
      .ok (Nat.blt v (pow2W exp))
  | .nonzero nid =>
    (getSsaReg locals nid).bindStrict fun v =>
      .ok (Nat.blt 0 v)

/-- Execute one `CoreGuard` over `locals`, converting `.ok false` to
`.trap .assertFail`, `.poison` to `.immediateUB`, and preserving `.trap`. -/
@[expose] def execSsaGuard (locals : IdxTrie (ValOutcome Nat))
    (g : CoreGuard) : ValOutcome Unit :=
  (evalSsaGuard locals g).bindStrict fun okFlag =>
    match okFlag with
    | true => .ok ()
    | false => .trap .assertFail

/-- Execute one `SsaInst` over `(env, locals)`. Traps and UB halt immediately
while `.ok` and `.poison` are recorded in `locals[dst]`. -/
@[expose] noncomputable def execSsaInst (env : Nat → Nat) (inst : SsaInst)
    (locals : IdxTrie (ValOutcome Nat)) :
    ValOutcome (IdxTrie (ValOutcome Nat)) :=
  match inst with
  | .op dst _ op args =>
    match evalCoreOp env op (lookupSsaRegs locals args) with
    | .ok n => .ok (idxTrieSet locals dst (.ok n))
    | .poison => .ok (idxTrieSet locals dst .poison)
    | .trap c => .trap c
    | .immediateUB => .immediateUB
  | .guard g =>
    (execSsaGuard locals g).bind fun _ => .ok locals

/-- Execute an instruction list left-to-right via `List.foldr` (`0`
`._unsafe_rec`, `0` wildcards). -/
@[expose] noncomputable def execSsaInsts (env : Nat → Nat) (insts : List SsaInst)
    (locals0 : IdxTrie (ValOutcome Nat)) :
    ValOutcome (IdxTrie (ValOutcome Nat)) :=
  List.foldr
    (fun inst ih locals => (execSsaInst env inst locals).bind ih)
    (fun locals => .ok locals)
    insts locals0

theorem execSsaInsts_nil (env : Nat → Nat) (locals : IdxTrie (ValOutcome Nat)) :
    execSsaInsts env [] locals = .ok locals :=
  rfl

theorem execSsaInsts_cons (env : Nat → Nat) (i : SsaInst)
    (rest : List SsaInst) (locals : IdxTrie (ValOutcome Nat)) :
    execSsaInsts env (i :: rest) locals =
      (execSsaInst env i locals).bind (execSsaInsts env rest) :=
  rfl

theorem execSsaInsts_append (env : Nat → Nat) :
    ∀ (xs ys : List SsaInst) (locals : IdxTrie (ValOutcome Nat)),
      execSsaInsts env (xs ++ ys) locals =
        (execSsaInsts env xs locals).bind (execSsaInsts env ys)
  | [], ys, locals => rfl
  | x :: xs, ys, locals => by
    dsimp only [List.cons_append]
    rw [execSsaInsts_cons, execSsaInsts_cons]
    cases hX : execSsaInst env x locals with
    | trap _ => rfl
    | poison => rfl
    | immediateUB => rfl
    | ok l1 => exact execSsaInsts_append env xs ys l1

theorem execSsaInst_noTrapOrUB (env : Nat → Nat) :
    ∀ (inst : SsaInst) {locals locals' : IdxTrie (ValOutcome Nat)},
      LocalsNoTrapOrUB locals →
      execSsaInst env inst locals = .ok locals' →
      LocalsNoTrapOrUB locals'
  | .op dst _ op args, locals, locals', hL, hEx => by
    dsimp only [execSsaInst] at hEx
    cases hEv : evalCoreOp env op (lookupSsaRegs locals args) with
    | trap _ => rw [hEv] at hEx; nomatch hEx
    | immediateUB => rw [hEv] at hEx; nomatch hEx
    | ok n =>
      rw [hEv] at hEx
      injection hEx with hEq
      rw [← hEq]
      intro r v hG
      dsimp only [idxTrieGet, idxTrieSet] at hG
      cases rawTreeGetFuel_set_cases 17 locals (idxToPos16 dst) (idxToPos16 r) (.ok n) v hG with
      | inl hHit => rw [hHit]; exact True.intro
      | inr hOld => exact hL r v hOld
    | poison =>
      rw [hEv] at hEx
      injection hEx with hEq
      rw [← hEq]
      intro r v hG
      dsimp only [idxTrieGet, idxTrieSet] at hG
      cases rawTreeGetFuel_set_cases 17 locals (idxToPos16 dst) (idxToPos16 r) .poison v hG with
      | inl hHit => rw [hHit]; exact True.intro
      | inr hOld => exact hL r v hOld
  | .guard g, locals, locals', hL, hEx => by
    dsimp only [execSsaInst, execSsaGuard] at hEx
    cases hEv : evalSsaGuard locals g with
    | trap _ => rw [hEv] at hEx; nomatch hEx
    | poison => rw [hEv] at hEx; nomatch hEx
    | immediateUB => rw [hEv] at hEx; nomatch hEx
    | ok b =>
      rw [hEv] at hEx
      cases b with
      | false => nomatch hEx
      | true =>
        injection hEx with hEq
        rw [← hEq]
        exact hL

theorem execSsaInsts_noTrapOrUB (env : Nat → Nat) :
    ∀ (insts : List SsaInst) {locals locals' : IdxTrie (ValOutcome Nat)},
      LocalsNoTrapOrUB locals →
      execSsaInsts env insts locals = .ok locals' →
      LocalsNoTrapOrUB locals'
  | [], _, _, hL, hEx => by
    rw [execSsaInsts_nil] at hEx
    injection hEx with hEq
    rw [← hEq]
    exact hL
  | i :: rest, locals, locals', hL, hEx => by
    rw [execSsaInsts_cons] at hEx
    cases hStep : execSsaInst env i locals with
    | trap _ => rw [hStep] at hEx; nomatch hEx
    | poison => rw [hStep] at hEx; nomatch hEx
    | immediateUB => rw [hStep] at hEx; nomatch hEx
    | ok l1 =>
      rw [hStep] at hEx
      exact execSsaInsts_noTrapOrUB env rest
        (execSsaInst_noTrapOrUB env i hL hStep) hEx

/-- Evaluate an `SsaTerm` into `Trusted.MirSemantics.StepResult`. -/
@[expose] noncomputable def evalSsaTerm (locals : IdxTrie (ValOutcome Nat)) :
    SsaTerm → StepResult (Nat × List (ValOutcome Nat)) (ValOutcome Nat)
  | .ret r => .done (getSsaReg locals r)
  | .jump target args => .step (target, lookupSsaRegs locals args)
  | .brIf condReg th thArgs el elArgs =>
    match getSsaReg locals condReg with
    | .ok v =>
      match Nat.beq (wordW 1 v) 0 with
      | true => .step (el, lookupSsaRegs locals elArgs)
      | false => .step (th, lookupSsaRegs locals thArgs)
    | .trap c => .done (.trap c)
    | .poison => .done .immediateUB
    | .immediateUB => .done .immediateUB

/-- Execute one complete basic-block step of `SsaFunc`. -/
@[expose] noncomputable def ssaStep (fn : SsaFunc) (env : Nat → Nat)
    (st : Nat × List (ValOutcome Nat)) :
    StepResult (Nat × List (ValOutcome Nat)) (ValOutcome Nat) :=
  match idxTrieGet fn.blocks st.1 with
  | none => .done .immediateUB
  | some blk =>
    match bindBlockParams blk.params st.2 with
    | none => .done .immediateUB
    | some locals0 =>
      match execSsaInsts env blk.insts locals0 with
      | .ok locals1 => evalSsaTerm locals1 blk.term
      | .trap c => .done (.trap c)
      | .poison => .done .immediateUB
      | .immediateUB => .done .immediateUB

/-- Fuel-bounded CFG runner (`@Nat.rec`, `none` means fuel exhausted). -/
@[expose] noncomputable def evalSsaCfgFuel (fn : SsaFunc) (env : Nat → Nat) (fuel : Nat)
    (st : Nat × List (ValOutcome Nat)) : Option (ValOutcome Nat) :=
  @Nat.rec (fun _ => (Nat × List (ValOutcome Nat)) → Option (ValOutcome Nat))
    (fun _ => none)
    (fun _ ih cur =>
      match ssaStep fn env cur with
      | .step nextSt => ih nextSt
      | .done out => some out
      | .fault _ => some .immediateUB)
    fuel st

theorem evalSsaCfgFuel_zero (fn : SsaFunc) (env : Nat → Nat)
    (st : Nat × List (ValOutcome Nat)) :
    evalSsaCfgFuel fn env 0 st = none :=
  rfl

theorem evalSsaCfgFuel_succ (fn : SsaFunc) (env : Nat → Nat) (f : Nat)
    (st : Nat × List (ValOutcome Nat)) :
    evalSsaCfgFuel fn env (f + 1) st =
      match ssaStep fn env st with
      | .step nextSt => evalSsaCfgFuel fn env f nextSt
      | .done out => some out
      | .fault _ => some .immediateUB :=
  rfl

/-- Project `Option (ValOutcome Nat)` to `ExecOutcome Nat Unit`, mapping
fuel exhaustion (`none`) to `.diverged`. -/
@[expose] def ssaToExecOutcome :
    Option (ValOutcome Nat) → ExecOutcome Nat Unit → Prop
  | none, out => out = .diverged
  | some v, out => ValOutcome.toExecOutcome v out

/-- Denotational CFG semantics at fuel `fuel` from `(fn.entry, q.1)` under
free-variable environment `q.2`. -/
@[expose] def evalSsaCfg (fn : SsaFunc) (fuel : Nat)
    (q : List (ValOutcome Nat) × (Nat → Nat)) (out : ExecOutcome Nat Unit) :
    Prop :=
  ssaToExecOutcome (evalSsaCfgFuel fn q.2 fuel (fn.entry, q.1)) out

/-- Conditional CFG refinement (`src ⊒_EntryPre tgt` at fuel `fuel`). -/
@[expose] def SsaRefinesUnder
    (EntryPre : (List (ValOutcome Nat) × (Nat → Nat)) → Prop)
    (src tgt : SsaFunc) (fuel : Nat) : Prop :=
  SemRefinesUnder EntryPre (evalSsaCfg src fuel) (evalSsaCfg tgt fuel)

/-- Unconditional CFG refinement (`EntryPre := True`). -/
@[expose] def SsaRefines (src tgt : SsaFunc) (fuel : Nat) : Prop :=
  SsaRefinesUnder (fun _ => True) src tgt fuel

theorem ssaRefinesUnder_refl (EntryPre : (List (ValOutcome Nat) × (Nat → Nat)) → Prop)
    (fn : SsaFunc) (fuel : Nat) :
    SsaRefinesUnder EntryPre fn fn fuel :=
  semRefinesUnder_refl EntryPre (evalSsaCfg fn fuel)

theorem ssaRefinesUnder_trans
    {EntryPre : (List (ValOutcome Nat) × (Nat → Nat)) → Prop}
    {f1 f2 f3 : SsaFunc} {fuel : Nat}
    (h12 : SsaRefinesUnder EntryPre f1 f2 fuel)
    (h23 : SsaRefinesUnder EntryPre f2 f3 fuel) :
    SsaRefinesUnder EntryPre f1 f3 fuel :=
  semRefinesUnder_trans h12 h23

/-- `ExecOutcome`-quotiented step-outcome refinement relation (collapsing
top-level `.poison` to `.faultUB` and erasing `TrapCode` across `.trap`
outcomes so it matches `ssaToExecOutcome` / `ValOutcome.toExecOutcome`). -/
@[expose] def OptOutcomeRefines :
    Option (ValOutcome Nat) → Option (ValOutcome Nat) → Prop
  | none, none => True
  | none, some _ => False
  | some a, b =>
    match a with
    | .poison => True
    | .immediateUB => True
    | .ok va =>
      match b with
      | none => False
      | some vb => ValOutcome.Refines (.ok va) vb
    | .trap _ =>
      match b with
      | none => False
      | some vb =>
        match vb with
        | .trap _ => True
        | .ok _ => False
        | .poison => False
        | .immediateUB => False

theorem ssaToExecOutcome_of_optRefines {a b : Option (ValOutcome Nat)}
    (h : OptOutcomeRefines a b) (hNoUbA : ¬ ssaToExecOutcome a .faultUB) :
    (¬ ssaToExecOutcome b .faultUB) ∧
    (∀ out, ssaToExecOutcome b out → ssaToExecOutcome a out) := by
  cases a with
  | none =>
    cases b with
    | none =>
      refine ⟨hNoUbA, fun _ ho => ho⟩
    | some _ => exact False.elim h
  | some va =>
    cases va with
    | poison =>
      exact False.elim (hNoUbA rfl)
    | immediateUB =>
      exact False.elim (hNoUbA rfl)
    | ok v1 =>
      cases b with
      | none => exact False.elim h
      | some vb =>
        dsimp only [OptOutcomeRefines] at h
        exact ValOutcome.semRefines_of_refines (Q := Unit) (fun _ => h) ()
          True.intro hNoUbA
    | trap _ =>
      cases b with
      | none => exact False.elim h
      | some vb =>
        dsimp only [OptOutcomeRefines] at h
        cases vb with
        | ok _ => exact False.elim h
        | poison => exact False.elim h
        | immediateUB => exact False.elim h
        | trap _ =>
          refine ⟨(fun hUb => by cases hUb), (fun _ ho => ho)⟩

/-! ## 3. Width Well-Typedness Preservation Across Instructions -/

theorem rawTreeGetFuel_set_ne {α : Type} :
    ∀ (fuel : Nat) (t : IdxTrie α) (pIns pQ : Pos) (val : α),
      pQ ≠ pIns →
      rawTreeGetFuel fuel (rawTreeSetFuel fuel t pIns val) pQ =
        rawTreeGetFuel fuel t pQ
  | 0, _, _, _, _, _ => rfl
  | _ + 1, .leaf, .xH, .xH, _, hNe => absurd rfl hNe
  | f + 1, .leaf, .xH, .xO q', _, _ => by
    change rawTreeGetFuel f .leaf q' = none; exact rawTreeGetFuel_leaf f q'
  | f + 1, .leaf, .xH, .xI q', _, _ => by
    change rawTreeGetFuel f .leaf q' = none; exact rawTreeGetFuel_leaf f q'
  | _ + 1, .leaf, .xO _, .xH, _, _ => rfl
  | f + 1, .leaf, .xO p', .xO q', val, hNe => by
    rw [rawTreeGetFuel_leaf]
    change rawTreeGetFuel f (rawTreeSetFuel f .leaf p' val) q' = none
    rw [rawTreeGetFuel_set_ne f .leaf p' q' val (fun h => hNe (congrArg Pos.xO h)),
        rawTreeGetFuel_leaf]
  | f + 1, .leaf, .xO _, .xI q', _, _ => by
    change rawTreeGetFuel f .leaf q' = none; exact rawTreeGetFuel_leaf f q'
  | _ + 1, .leaf, .xI _, .xH, _, _ => rfl
  | f + 1, .leaf, .xI _, .xO q', _, _ => by
    change rawTreeGetFuel f .leaf q' = none; exact rawTreeGetFuel_leaf f q'
  | f + 1, .leaf, .xI p', .xI q', val, hNe => by
    rw [rawTreeGetFuel_leaf]
    change rawTreeGetFuel f (rawTreeSetFuel f .leaf p' val) q' = none
    rw [rawTreeGetFuel_set_ne f .leaf p' q' val (fun h => hNe (congrArg Pos.xI h)),
        rawTreeGetFuel_leaf]
  | _ + 1, .node _ _ _, .xH, .xH, _, hNe => absurd rfl hNe
  | _ + 1, .node _ _ _, .xH, .xO _, _, _ => rfl
  | _ + 1, .node _ _ _, .xH, .xI _, _, _ => rfl
  | _ + 1, .node _ _ _, .xO _, .xH, _, _ => rfl
  | f + 1, .node l _ _, .xO p', .xO q', val, hNe =>
    rawTreeGetFuel_set_ne f l p' q' val (fun h => hNe (congrArg Pos.xO h))
  | _ + 1, .node _ _ _, .xO _, .xI _, _, _ => rfl
  | _ + 1, .node _ _ _, .xI _, .xH, _, _ => rfl
  | _ + 1, .node _ _ _, .xI _, .xO _, _, _ => rfl
  | f + 1, .node _ _ r, .xI p', .xI q', val, hNe =>
    rawTreeGetFuel_set_ne f r p' q' val (fun h => hNe (congrArg Pos.xI h))

theorem idxToPos16_inj {a b : Nat} (ha : a < 65535) (hb : b < 65535)
    (hEq : idxToPos16 a = idxToPos16 b) : a = b := by
  have hPow : ptreePow2 16 = 65536 := by decide
  have haLt : a + 1 < ptreePow2 16 := by rw [hPow]; exact Nat.succ_lt_succ ha
  have hbLt : b + 1 < ptreePow2 16 := by rw [hPow]; exact Nat.succ_lt_succ hb
  dsimp only [idxToPos16] at hEq
  rw [natToPosAt_eq_natToPos haLt, natToPosAt_eq_natToPos hbLt] at hEq
  have hPos := congrArg posToNat hEq
  rw [posToNat_natToPos a, posToNat_natToPos b] at hPos
  exact Nat.succ.inj hPos

theorem idxToPos16_ne_of_lt {a b : Nat} (ha : a < b) (hb : b < 65535) :
    idxToPos16 a ≠ idxToPos16 b :=
  fun hEq => Nat.ne_of_lt ha (idxToPos16_inj (Nat.lt_trans ha hb) hb hEq)

/-- Well-typed register file invariant over all valid 16-bit trie indices
`r < 65535`. -/
@[expose] def SsaLocalsWellTyped (wMap : Nat → Nat)
    (locals : IdxTrie (ValOutcome Nat)) : Prop :=
  ∀ r, r < 65535 → ∀ v, idxTrieGet locals r = some v → WellTypedAt (wMap r) v

/-- Check that every `.op` in `insts` targets a bounded register `dst < 65535`
and a `CoreOp` whose explicit width equals both `ty.width` and `wMap dst`
(`List.foldr`, `0` `._unsafe_rec`). -/
@[expose] def SsaInstsWidthMatch (wMap : Nat → Nat) (insts : List SsaInst) :
    Prop :=
  List.foldr
    (fun inst acc =>
      (match inst with
       | .guard _ => True
       | .op dst ty op _ =>
         dst < 65535 ∧ op.width = wMap dst ∧ ty.width = wMap dst) ∧ acc)
    True insts

theorem execSsaInst_wellTyped (env : Nat → Nat) (wMap : Nat → Nat) :
    ∀ (inst : SsaInst) {locals locals' : IdxTrie (ValOutcome Nat)},
      (match inst with
       | .op dst ty op _ =>
         dst < 65535 ∧ op.width = wMap dst ∧ ty.width = wMap dst
       | .guard _ => True) →
      SsaLocalsWellTyped wMap locals →
      execSsaInst env inst locals = .ok locals' →
      SsaLocalsWellTyped wMap locals'
  | .guard g, locals, locals', _, hWt, hEx => by
    dsimp only [execSsaInst, execSsaGuard] at hEx
    cases hEv : evalSsaGuard locals g with
    | trap _ => rw [hEv] at hEx; nomatch hEx
    | poison => rw [hEv] at hEx; nomatch hEx
    | immediateUB => rw [hEv] at hEx; nomatch hEx
    | ok b =>
      rw [hEv] at hEx
      cases b with
      | false => nomatch hEx
      | true =>
        injection hEx with hEq
        rw [← hEq]
        exact hWt
  | .op dst ty op args, locals, locals', hMatch, hWt, hEx => by
    dsimp only at hMatch
    dsimp only [execSsaInst] at hEx
    have hOpWt := evalCoreOp_wellTyped env op (lookupSsaRegs locals args)
    cases hEv : evalCoreOp env op (lookupSsaRegs locals args) with
    | trap _ => rw [hEv] at hEx; nomatch hEx
    | immediateUB => rw [hEv] at hEx; nomatch hEx
    | poison =>
      rw [hEv] at hEx
      injection hEx with hEq
      rw [← hEq]
      intro r hr65 v hG
      cases hEqR : Nat.beq r dst with
      | true =>
        rw [nat_eq_of_beq hEqR, idxTrieGet_set_same] at hG
        injection hG with hV
        rw [← hV]
        exact True.intro
      | false =>
        have hNePos : idxToPos16 r ≠ idxToPos16 dst := by
          intro hP
          have hRD := idxToPos16_inj hr65 hMatch.1 hP
          rw [hRD, nat_beq_refl dst] at hEqR
          nomatch hEqR
        dsimp only [idxTrieGet, idxTrieSet] at hG
        rw [rawTreeGetFuel_set_ne 17 locals (idxToPos16 dst) (idxToPos16 r)
              .poison hNePos] at hG
        exact hWt r hr65 v hG
    | ok n =>
      rw [hEv] at hEx hOpWt
      injection hEx with hEq
      rw [← hEq]
      intro r hr65 v hG
      cases hEqR : Nat.beq r dst with
      | true =>
        have hRD := nat_eq_of_beq hEqR
        rw [hRD, idxTrieGet_set_same] at hG
        injection hG with hV
        rw [← hV]
        dsimp only [WellTypedAt]
        rw [hRD, ← hMatch.2.1]
        exact hOpWt
      | false =>
        have hNePos : idxToPos16 r ≠ idxToPos16 dst := by
          intro hP
          have hRD := idxToPos16_inj hr65 hMatch.1 hP
          rw [hRD, nat_beq_refl dst] at hEqR
          nomatch hEqR
        dsimp only [idxTrieGet, idxTrieSet] at hG
        rw [rawTreeGetFuel_set_ne 17 locals (idxToPos16 dst) (idxToPos16 r)
              (.ok n) hNePos] at hG
        exact hWt r hr65 v hG

theorem execSsaInsts_wellTyped (env : Nat → Nat) (wMap : Nat → Nat) :
    ∀ (insts : List SsaInst) {locals locals' : IdxTrie (ValOutcome Nat)},
      SsaInstsWidthMatch wMap insts →
      SsaLocalsWellTyped wMap locals →
      execSsaInsts env insts locals = .ok locals' →
      SsaLocalsWellTyped wMap locals'
  | [], _, _, _, hWt, hEx => by
    rw [execSsaInsts_nil] at hEx
    injection hEx with hEq
    rw [← hEq]
    exact hWt
  | .guard g :: rest, locals, locals', hMatch, hWt, hEx => by
    dsimp only [SsaInstsWidthMatch, List.foldr] at hMatch
    rw [execSsaInsts_cons] at hEx
    cases hStep : execSsaInst env (.guard g) locals with
    | trap _ => rw [hStep] at hEx; nomatch hEx
    | poison => rw [hStep] at hEx; nomatch hEx
    | immediateUB => rw [hStep] at hEx; nomatch hEx
    | ok l1 =>
      rw [hStep] at hEx
      exact execSsaInsts_wellTyped env wMap rest hMatch.2
        (execSsaInst_wellTyped env wMap (.guard g) True.intro hWt hStep) hEx
  | .op dst ty op args :: rest, locals, locals', hMatch, hWt, hEx => by
    dsimp only [SsaInstsWidthMatch, List.foldr] at hMatch
    rw [execSsaInsts_cons] at hEx
    cases hStep : execSsaInst env (.op dst ty op args) locals with
    | trap _ => rw [hStep] at hEx; nomatch hEx
    | poison => rw [hStep] at hEx; nomatch hEx
    | immediateUB => rw [hStep] at hEx; nomatch hEx
    | ok l1 =>
      rw [hStep] at hEx
      exact execSsaInsts_wellTyped env wMap rest hMatch.2
        (execSsaInst_wellTyped env wMap (.op dst ty op args)
          hMatch.1 hWt hStep)
        hEx

/-! ## 4. Dominator-Tree CFG Trace Invariant & Simulation Calculus -/

@[expose] def ssaTermSuccs : SsaTerm → List Nat
  | .ret _ => []
  | .jump target _ => [target]
  | .brIf _ th _ el _ => [th, el]

@[expose] noncomputable def checkSsaBlockEdges (dt : DomTreeCert) (u : Nat)
    (b : SsaBlock) : Bool :=
  List.foldr
    (fun v acc => Nat.blt v dt.numBlocks && hasCfgEdge dt.succs u v && acc)
    true (ssaTermSuccs b.term)

/-- Kernel-reducible certificate ensuring `fn` agrees structurally with `dt` and
that `checkDomTree dt = true`. -/
@[expose] noncomputable def checkSsaDomTree (fn : SsaFunc) (dt : DomTreeCert) : Bool :=
  Nat.beq fn.entry dt.entry &&
  Nat.beq fn.numBlocks dt.numBlocks &&
  checkDomTree dt &&
  checkRange16
    (fun u =>
      match idxTrieGet fn.blocks u with
      | none => false
      | some b => checkSsaBlockEdges dt u b)
    dt.numBlocks

private theorem ssaStep_succ_hasCfgEdge {fn : SsaFunc} {dt : DomTreeCert}
    (hAgree : checkSsaDomTree fn dt = true) (env : Nat → Nat)
    {u v : Nat} {args nextArgs : List (ValOutcome Nat)}
    (hu : u < dt.numBlocks)
    (hStep : ssaStep fn env (u, args) = .step (v, nextArgs)) :
    v < dt.numBlocks ∧ hasCfgEdge dt.succs u v = true := by
  have hRng := bool_and_right hAgree
  have hBlkChk := checkRange16_sound _ hRng u hu
  dsimp only [ssaStep] at hStep
  cases hB : idxTrieGet fn.blocks u with
  | none => rw [hB] at hStep; nomatch hStep
  | some blk =>
    rw [hB] at hBlkChk hStep
    dsimp only [checkSsaBlockEdges] at hBlkChk
    dsimp only at hStep
    cases hBind : bindBlockParams blk.params args with
    | none => rw [hBind] at hStep; nomatch hStep
    | some locals0 =>
      rw [hBind] at hStep
      dsimp only at hStep
      cases hEx : execSsaInsts env blk.insts locals0 with
      | trap _ => rw [hEx] at hStep; nomatch hStep
      | poison => rw [hEx] at hStep; nomatch hStep
      | immediateUB => rw [hEx] at hStep; nomatch hStep
      | ok locals1 =>
        rw [hEx] at hStep
        cases hTerm : blk.term with
        | ret _ =>
          rw [hTerm] at hStep
          dsimp only [evalSsaTerm] at hStep
          nomatch hStep
        | jump target jArgs =>
          rw [hTerm] at hStep hBlkChk
          dsimp only [evalSsaTerm] at hStep
          injection hStep with hStEq
          have hv : v = target := congrArg Prod.fst (Eq.symm hStEq)
          dsimp only [ssaTermSuccs, List.foldr] at hBlkChk
          rw [hv]
          exact ⟨(nat_blt_iff _ _).1 (bool_and_left (bool_and_left hBlkChk)),
                 bool_and_right (bool_and_left hBlkChk)⟩
        | brIf condReg th thArgs el elArgs =>
          rw [hTerm] at hStep hBlkChk
          dsimp only [evalSsaTerm] at hStep
          dsimp only [ssaTermSuccs, List.foldr] at hBlkChk
          have hThBnd := (nat_blt_iff th dt.numBlocks).1
            (bool_and_left (bool_and_left hBlkChk))
          have hThEdge := bool_and_right (bool_and_left hBlkChk)
          have hElBnd := (nat_blt_iff el dt.numBlocks).1
            (bool_and_left (bool_and_left (bool_and_right hBlkChk)))
          have hElEdge := bool_and_right (bool_and_left (bool_and_right hBlkChk))
          cases hCond : getSsaReg locals1 condReg with
          | trap _ => rw [hCond] at hStep; nomatch hStep
          | poison => rw [hCond] at hStep; nomatch hStep
          | immediateUB => rw [hCond] at hStep; nomatch hStep
          | ok cv =>
            rw [hCond] at hStep
            dsimp only at hStep
            cases hZ : Nat.beq (wordW 1 cv) 0 with
            | true =>
              rw [hZ] at hStep
              dsimp only at hStep
              injection hStep with hStEq
              have hv : v = el := congrArg Prod.fst (Eq.symm hStEq)
              rw [hv]; exact ⟨hElBnd, hElEdge⟩
            | false =>
              rw [hZ] at hStep
              dsimp only at hStep
              injection hStep with hStEq
              have hv : v = th := congrArg Prod.fst (Eq.symm hStEq)
              rw [hv]; exact ⟨hThBnd, hThEdge⟩

private theorem validRevPath_head {e : Nat} {s : IdxTrie (List Nat)} :
    ∀ {u : Nat} {ps : List Nat},
      ValidRevPath e s u ps → ∃ ps', ps = u :: ps'
  | _, _, .base => ⟨[], rfl⟩
  | _, _, .step _ _ => ⟨_, rfl⟩

/-- Execution-trace predicate along `ValidRevPath`: every predecessor block in
`revPathTail ps` executed `ssaStep` to `.step _`. -/
@[expose] def SsaPathReached (fn : SsaFunc) (dt : DomTreeCert)
    (env : Nat → Nat) (curBid : Nat) : Prop :=
  ∃ ps : List Nat,
    ValidRevPath dt.entry dt.succs curBid ps ∧
    ∀ u, natMem u (revPathTail ps) = true →
      ∃ uArgs nextSt, ssaStep fn env (u, uArgs) = .step nextSt

theorem ssaPathReached_entry {fn : SsaFunc} {dt : DomTreeCert}
    (hAgree : checkSsaDomTree fn dt = true) (env : Nat → Nat) :
    SsaPathReached fn dt env fn.entry := by
  have hEnt := nat_eq_of_beq (bool_and_left (bool_and_left (bool_and_left hAgree)))
  rw [hEnt]
  refine ⟨[dt.entry], .base, fun u hu => ?_⟩
  dsimp only [revPathTail, natMem, List.foldr] at hu
  nomatch hu

theorem ssaPathReached_step {fn : SsaFunc} {dt : DomTreeCert}
    (hAgree : checkSsaDomTree fn dt = true) (env : Nat → Nat)
    {u v : Nat} {args nextArgs : List (ValOutcome Nat)}
    (hReach : SsaPathReached fn dt env u)
    (hStep : ssaStep fn env (u, args) = .step (v, nextArgs)) :
    SsaPathReached fn dt env v := by
  have hDt := bool_and_right (bool_and_left hAgree)
  have ⟨ps, hValid, hPreds⟩ := hReach
  have huLt := validRevPath_bounded hDt hValid
  have ⟨_, hEdge⟩ := ssaStep_succ_hasCfgEdge hAgree env huLt hStep
  have ⟨ps', hPs⟩ := validRevPath_head hValid
  refine ⟨v :: ps, .step hValid hEdge, fun w hw => ?_⟩
  dsimp only [revPathTail] at hw
  rw [hPs] at hw hPreds
  dsimp only [natMem, List.foldr] at hw
  cases hEq : Nat.beq w u with
  | true =>
    rw [nat_eq_of_beq hEq]
    exact ⟨args, (v, nextArgs), hStep⟩
  | false =>
    rw [hEq, Bool.false_or] at hw
    exact hPreds w hw

/-- Strict dominators of a reached block `curBid` lie in `revPathTail` and have
executed cleanly to `.step _`. -/
theorem ssaPathReached_strictDom {fn : SsaFunc} {dt : DomTreeCert}
    (hAgree : checkSsaDomTree fn dt = true) {env : Nat → Nat}
    {curBid : Nat} (hReach : SsaPathReached fn dt env curBid)
    {d : Nat} (hNe : d ≠ curBid) (hDom : dominates dt d curBid = true) :
    ∃ dArgs nextSt, ssaStep fn env (d, dArgs) = .step nextSt := by
  have hDt := bool_and_right (bool_and_left hAgree)
  have ⟨ps, hValid, hPreds⟩ := hReach
  have hInTail := checkDomTree_strictDom_in_tail hDt hValid d hNe hDom
  cases hPs : ps with
  | nil => rw [hPs] at hInTail; exact False.elim hInTail
  | cons p ps' =>
    rw [hPs] at hInTail hPreds
    exact hPreds d hInTail

/-- `ExecOutcome`-quotiented per-block step refinement conditioned on block
invariant `Inv` (allowing top-level `.poison` to refine any target step and
erasing `TrapCode` equality across `.trap` outcomes to match
`ValOutcome.toExecOutcome`). -/
@[expose] def SsaBlockStepRefines (Inv : Nat → List (ValOutcome Nat) → (Nat → Nat) → Prop)
    (src tgt : SsaFunc) : Prop :=
  ∀ bid args env, Inv bid args env →
    match ssaStep src env (bid, args) with
    | .done (.trap _) =>
      ∃ c2, ssaStep tgt env (bid, args) = .done (.trap c2)
    | .done (.ok v) =>
      ssaStep tgt env (bid, args) = .done (.ok v)
    | .done .poison => True
    | .done .immediateUB => True
    | .fault _ => True
    | .step st' =>
      ssaStep tgt env (bid, args) = .step st' ∧
      Inv st'.1 st'.2 env

theorem ssaCfgFuel_refines_of_blockStep
    (Inv : Nat → List (ValOutcome Nat) → (Nat → Nat) → Prop)
    (src tgt : SsaFunc) (hStepRef : SsaBlockStepRefines Inv src tgt) :
    ∀ (fuel : Nat) (bid : Nat) (args : List (ValOutcome Nat)) (env : Nat → Nat),
      Inv bid args env →
      OptOutcomeRefines
        (evalSsaCfgFuel src env fuel (bid, args))
        (evalSsaCfgFuel tgt env fuel (bid, args))
  | 0, _, _, _, _ => True.intro
  | fuel + 1, bid, args, env, hInv => by
    rw [evalSsaCfgFuel_succ, evalSsaCfgFuel_succ]
    have hBlk := hStepRef bid args env hInv
    cases hSrc : ssaStep src env (bid, args) with
    | fault _ => exact True.intro
    | done outSrc =>
      rw [hSrc] at hBlk
      cases outSrc with
      | poison => exact True.intro
      | immediateUB => exact True.intro
      | trap _ =>
        dsimp only at hBlk
        have ⟨c2, hTgt⟩ := hBlk
        rw [hTgt]
        dsimp only
        dsimp only [OptOutcomeRefines]
      | ok v =>
        dsimp only at hBlk
        rw [hBlk]
        dsimp only
        dsimp only [OptOutcomeRefines, ValOutcome.Refines]
    | step st' =>
      rw [hSrc] at hBlk
      dsimp only at hBlk
      rw [hBlk.1]
      exact ssaCfgFuel_refines_of_blockStep Inv src tgt hStepRef fuel
        st'.1 st'.2 env hBlk.2

/-- General multi-block CFG simulation soundness theorem: lifting any invariant
and per-block step refinement (`SsaBlockStepRefines Inv src tgt`) to full CFG
`SsaRefinesUnder`. -/
theorem ssa_cfg_invariant_refines
    (EntryPre : (List (ValOutcome Nat) × (Nat → Nat)) → Prop)
    (Inv : Nat → List (ValOutcome Nat) → (Nat → Nat) → Prop)
    (src tgt : SsaFunc) (fuel : Nat)
    (hEntryEq : src.entry = tgt.entry)
    (hInit : ∀ q, EntryPre q → Inv src.entry q.1 q.2)
    (hStepRef : SsaBlockStepRefines Inv src tgt) :
    SsaRefinesUnder EntryPre src tgt fuel := by
  intro q hPre hNoUbSrc
  dsimp only [evalSsaCfg] at hNoUbSrc
  dsimp only [evalSsaCfg]
  rw [← hEntryEq]
  exact ssaToExecOutcome_of_optRefines
    (ssaCfgFuel_refines_of_blockStep Inv src tgt hStepRef
      fuel src.entry q.1 q.2 (hInit q hPre))
    hNoUbSrc

/-! ## 5. Dominator-Scoped Guard Elision Directly Inside `MiniSSA` -/

/-- Register-level semantic fact corresponding to `CoreFact` over `locals`. -/
@[expose] def SsaFactHolds (locals : IdxTrie (ValOutcome Nat)) :
    CoreFact → Prop
  | .ltPow2 nid exp => ∀ v, getSsaReg locals nid = .ok v → v < pow2W exp
  | .ltConst nid bound => ∀ v, getSsaReg locals nid = .ok v → v < bound
  | .geConst nid bound => ∀ v, getSsaReg locals nid = .ok v → bound ≤ v
  | .nonzero nid => ∀ v, getSsaReg locals nid = .ok v → 0 < v
  | .addNoOverflow w lid rid =>
    ∀ a b, getSsaReg locals lid = .ok a → getSsaReg locals rid = .ok b →
      a + b < pow2W w
  | .subNoUnderflow lid rid =>
    ∀ a b, getSsaReg locals lid = .ok a → getSsaReg locals rid = .ok b → b ≤ a
  | .mulNoOverflow w lid rid =>
    ∀ a b, getSsaReg locals lid = .ok a → getSsaReg locals rid = .ok b →
      a * b < pow2W w

/-- Every operand register referenced by `g` currently holds `.ok _`. -/
@[expose] def SsaGuardRegsDefined (locals : IdxTrie (ValOutcome Nat)) :
    CoreGuard → Prop
  | .addNoOverflow _ lid rid =>
    (∃ a, getSsaReg locals lid = .ok a) ∧
    (∃ b, getSsaReg locals rid = .ok b)
  | .subNoUnderflow lid rid =>
    (∃ a, getSsaReg locals lid = .ok a) ∧
    (∃ b, getSsaReg locals rid = .ok b)
  | .mulNoOverflow _ lid rid =>
    (∃ a, getSsaReg locals lid = .ok a) ∧
    (∃ b, getSsaReg locals rid = .ok b)
  | .shiftLtWidth _ amtId => ∃ a, getSsaReg locals amtId = .ok a
  | .ltPow2 nid _ => ∃ v, getSsaReg locals nid = .ok v
  | .nonzero nid => ∃ v, getSsaReg locals nid = .ok v

theorem evalSsaGuard_ok_true_sound (locals : IdxTrie (ValOutcome Nat))
    {g : CoreGuard} (hOk : evalSsaGuard locals g = .ok true) :
    SsaGuardRegsDefined locals g ∧
    ∀ f, guardToFact g = some f → SsaFactHolds locals f := by
  cases g with
  | addNoOverflow w lid rid =>
    dsimp only [evalSsaGuard] at hOk
    cases hL : getSsaReg locals lid with
    | trap _ => rw [hL] at hOk; nomatch hOk
    | poison => rw [hL] at hOk; nomatch hOk
    | immediateUB => rw [hL] at hOk; nomatch hOk
    | ok a =>
      rw [hL] at hOk
      cases hR : getSsaReg locals rid with
      | trap _ => rw [hR] at hOk; nomatch hOk
      | poison => rw [hR] at hOk; nomatch hOk
      | immediateUB => rw [hR] at hOk; nomatch hOk
      | ok b =>
        rw [hR] at hOk
        dsimp only [ValOutcome.bindStrict] at hOk
        injection hOk with hB
        refine ⟨⟨⟨a, hL⟩, ⟨b, hR⟩⟩, fun f hf => ?_⟩
        dsimp only [guardToFact] at hf
        injection hf with hfEq; rw [← hfEq]
        intro a' b' ha hb
        rw [hL] at ha; rw [hR] at hb
        injection ha with haEq; injection hb with hbEq
        rw [← haEq, ← hbEq]
        exact (nat_blt_iff (a + b) (pow2W w)).1 hB
  | subNoUnderflow lid rid =>
    dsimp only [evalSsaGuard] at hOk
    cases hL : getSsaReg locals lid with
    | trap _ => rw [hL] at hOk; nomatch hOk
    | poison => rw [hL] at hOk; nomatch hOk
    | immediateUB => rw [hL] at hOk; nomatch hOk
    | ok a =>
      rw [hL] at hOk
      cases hR : getSsaReg locals rid with
      | trap _ => rw [hR] at hOk; nomatch hOk
      | poison => rw [hR] at hOk; nomatch hOk
      | immediateUB => rw [hR] at hOk; nomatch hOk
      | ok b =>
        rw [hR] at hOk
        dsimp only [ValOutcome.bindStrict] at hOk
        injection hOk with hB
        refine ⟨⟨⟨a, hL⟩, ⟨b, hR⟩⟩, fun f hf => ?_⟩
        dsimp only [guardToFact] at hf
        injection hf with hfEq; rw [← hfEq]
        intro a' b' ha hb
        rw [hL] at ha; rw [hR] at hb
        injection ha with haEq; injection hb with hbEq
        rw [← haEq, ← hbEq]
        exact (nat_ble_iff b a).1 hB
  | mulNoOverflow w lid rid =>
    dsimp only [evalSsaGuard] at hOk
    cases hL : getSsaReg locals lid with
    | trap _ => rw [hL] at hOk; nomatch hOk
    | poison => rw [hL] at hOk; nomatch hOk
    | immediateUB => rw [hL] at hOk; nomatch hOk
    | ok a =>
      rw [hL] at hOk
      cases hR : getSsaReg locals rid with
      | trap _ => rw [hR] at hOk; nomatch hOk
      | poison => rw [hR] at hOk; nomatch hOk
      | immediateUB => rw [hR] at hOk; nomatch hOk
      | ok b =>
        rw [hR] at hOk
        dsimp only [ValOutcome.bindStrict] at hOk
        injection hOk with hB
        refine ⟨⟨⟨a, hL⟩, ⟨b, hR⟩⟩, fun f hf => ?_⟩
        dsimp only [guardToFact] at hf
        injection hf with hfEq; rw [← hfEq]
        intro a' b' ha hb
        rw [hL] at ha; rw [hR] at hb
        injection ha with haEq; injection hb with hbEq
        rw [← haEq, ← hbEq]
        exact (nat_blt_iff (a * b) (pow2W w)).1 hB
  | shiftLtWidth w amtId =>
    dsimp only [evalSsaGuard] at hOk
    cases hL : getSsaReg locals amtId with
    | trap _ => rw [hL] at hOk; nomatch hOk
    | poison => rw [hL] at hOk; nomatch hOk
    | immediateUB => rw [hL] at hOk; nomatch hOk
    | ok a =>
      rw [hL] at hOk
      dsimp only [ValOutcome.bindStrict] at hOk
      injection hOk with hB
      have hLt : a < w := (nat_blt_iff a w).1 hB
      refine ⟨⟨a, hL⟩, fun f hf => ?_⟩
      dsimp only [guardToFact] at hf
      injection hf with hfEq; rw [← hfEq]
      intro v hv
      rw [hL] at hv; injection hv with hEq; rw [← hEq]
      exact hLt
  | ltPow2 nid exp =>
    dsimp only [evalSsaGuard] at hOk
    cases hL : getSsaReg locals nid with
    | trap _ => rw [hL] at hOk; nomatch hOk
    | poison => rw [hL] at hOk; nomatch hOk
    | immediateUB => rw [hL] at hOk; nomatch hOk
    | ok a =>
      rw [hL] at hOk
      dsimp only [ValOutcome.bindStrict] at hOk
      injection hOk with hB
      refine ⟨⟨a, hL⟩, fun f hf => ?_⟩
      dsimp only [guardToFact] at hf
      injection hf with hfEq; rw [← hfEq]
      intro v hv
      rw [hL] at hv; injection hv with hEq; rw [← hEq]
      exact (nat_blt_iff a (pow2W exp)).1 hB
  | nonzero nid =>
    dsimp only [evalSsaGuard] at hOk
    cases hL : getSsaReg locals nid with
    | trap _ => rw [hL] at hOk; nomatch hOk
    | poison => rw [hL] at hOk; nomatch hOk
    | immediateUB => rw [hL] at hOk; nomatch hOk
    | ok a =>
      rw [hL] at hOk
      dsimp only [ValOutcome.bindStrict] at hOk
      injection hOk with hB
      refine ⟨⟨a, hL⟩, fun f hf => ?_⟩
      dsimp only [guardToFact] at hf
      injection hf with hfEq; rw [← hfEq]
      intro v hv
      rw [hL] at hv; injection hv with hEq; rw [← hEq]
      exact (nat_blt_iff 0 a).1 hB

theorem ssaFactSubsumes_sound (locals : IdxTrie (ValOutcome Nat))
    {f g : CoreFact} (hF : SsaFactHolds locals f)
    (hSub : factSubsumesFact f g = true) :
    SsaFactHolds locals g := by
  cases g with
  | ltPow2 nid exp =>
    cases f with
    | geConst _ _ => nomatch hSub
    | nonzero _ => nomatch hSub
    | addNoOverflow _ _ _ => nomatch hSub
    | subNoUnderflow _ _ => nomatch hSub
    | mulNoOverflow _ _ _ => nomatch hSub
    | ltPow2 fnid fexp =>
      dsimp only [factSubsumesFact] at hSub
      have hId := nat_eq_of_beq (bool_and_left hSub)
      have hLe := (nat_ble_iff fexp exp).1 (bool_and_right hSub)
      rw [hId] at hF
      intro v hv
      exact Nat.lt_of_lt_of_le (hF v hv) (nat_two_pow_le_of_le hLe)
    | ltConst fnid fb =>
      dsimp only [factSubsumesFact] at hSub
      have hId := nat_eq_of_beq (bool_and_left hSub)
      have hLe := (nat_ble_iff fb (pow2W exp)).1 (bool_and_right hSub)
      rw [hId] at hF
      intro v hv
      exact Nat.lt_of_lt_of_le (hF v hv) hLe
  | ltConst nid bound =>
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
    | ltPow2 fnid fexp =>
      dsimp only [factSubsumesFact] at hSub
      have hId := nat_eq_of_beq (bool_and_left hSub)
      have hLe := (nat_ble_iff (pow2W fexp) bound).1 (bool_and_right hSub)
      rw [hId] at hF
      intro v hv
      exact Nat.lt_of_lt_of_le (hF v hv) hLe
  | geConst nid bound =>
    cases f with
    | ltPow2 _ _ => nomatch hSub
    | ltConst _ _ => nomatch hSub
    | addNoOverflow _ _ _ => nomatch hSub
    | subNoUnderflow _ _ => nomatch hSub
    | mulNoOverflow _ _ _ => nomatch hSub
    | nonzero fnid =>
      dsimp only [factSubsumesFact] at hSub
      have hId := nat_eq_of_beq (bool_and_left hSub)
      have hLe := (nat_ble_iff bound 1).1 (bool_and_right hSub)
      rw [hId] at hF
      intro v hv
      exact Nat.le_trans hLe (hF v hv)
    | geConst fnid fb =>
      dsimp only [factSubsumesFact] at hSub
      have hId := nat_eq_of_beq (bool_and_left hSub)
      have hLe := (nat_ble_iff bound fb).1 (bool_and_right hSub)
      rw [hId] at hF
      intro v hv
      exact Nat.le_trans hLe (hF v hv)
  | nonzero nid =>
    cases f with
    | ltPow2 _ _ => nomatch hSub
    | ltConst _ _ => nomatch hSub
    | addNoOverflow _ _ _ => nomatch hSub
    | subNoUnderflow _ _ => nomatch hSub
    | mulNoOverflow _ _ _ => nomatch hSub
    | nonzero fnid =>
      dsimp only [factSubsumesFact] at hSub
      rw [nat_eq_of_beq hSub] at hF; exact hF
    | geConst fnid fb =>
      dsimp only [factSubsumesFact] at hSub
      have hId := nat_eq_of_beq (bool_and_left hSub)
      have hLe := (nat_ble_iff 1 fb).1 (bool_and_right hSub)
      rw [hId] at hF
      intro v hv
      exact Nat.lt_of_lt_of_le (Nat.zero_lt_succ 0) (Nat.le_trans hLe (hF v hv))
  | addNoOverflow w lid rid =>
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
      rw [nat_eq_of_beq (bool_and_left c1),
          nat_eq_of_beq (bool_and_right c1)] at hF
      intro a b ha hb
      exact Nat.lt_of_lt_of_le (hF a b ha hb) (nat_two_pow_le_of_le hLe)
  | subNoUnderflow lid rid =>
    cases f with
    | ltPow2 _ _ => nomatch hSub
    | ltConst _ _ => nomatch hSub
    | geConst _ _ => nomatch hSub
    | nonzero _ => nomatch hSub
    | addNoOverflow _ _ _ => nomatch hSub
    | mulNoOverflow _ _ _ => nomatch hSub
    | subNoUnderflow gl gr =>
      dsimp only [factSubsumesFact] at hSub
      rw [nat_eq_of_beq (bool_and_left hSub),
          nat_eq_of_beq (bool_and_right hSub)] at hF
      exact hF
  | mulNoOverflow w lid rid =>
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
      rw [nat_eq_of_beq (bool_and_left c1),
          nat_eq_of_beq (bool_and_right c1)] at hF
      intro a b ha hb
      exact Nat.lt_of_lt_of_le (hF a b ha hb) (nat_two_pow_le_of_le hLe)

/-- Check whether `CoreFact` `f` discharges `CoreGuard` `g` directly on SSA
registers (with `ltConst amtId b` for `b ≤ w` or `ltPow2 amtId exp` for
`2^exp ≤ w` on `.shiftLtWidth w amtId`). -/
@[expose] def checkSsaGuardSubsumedByFact (f : CoreFact) (g : CoreGuard) : Bool :=
  match g with
  | .addNoOverflow w lid rid => factSubsumesFact f (.addNoOverflow w lid rid)
  | .subNoUnderflow lid rid => factSubsumesFact f (.subNoUnderflow lid rid)
  | .mulNoOverflow w lid rid => factSubsumesFact f (.mulNoOverflow w lid rid)
  | .shiftLtWidth w amtId => factSubsumesFact f (.ltConst amtId w)
  | .ltPow2 nid exp => factSubsumesFact f (.ltPow2 nid exp)
  | .nonzero nid => factSubsumesFact f (.nonzero nid)

theorem execSsaGuard_subsumed_sound (locals : IdxTrie (ValOutcome Nat))
    (hL : LocalsNoTrapOrUB locals) {f : CoreFact} {g : CoreGuard}
    (hF : SsaFactHolds locals f)
    (hSub : checkSsaGuardSubsumedByFact f g = true) :
    execSsaGuard locals g = .ok () ∨ execSsaGuard locals g = .immediateUB := by
  cases g with
  | addNoOverflow w lid rid =>
    dsimp only [checkSsaGuardSubsumedByFact] at hSub
    have hReq := ssaFactSubsumes_sound locals hF hSub
    dsimp only [execSsaGuard, evalSsaGuard]
    cases hA : getSsaReg locals lid with
    | trap _ =>
      have hNT := getSsaReg_noTrapOrUB hL lid
      rw [hA] at hNT; exact False.elim hNT
    | immediateUB => exact Or.inr rfl
    | poison => exact Or.inr rfl
    | ok a =>
      cases hB : getSsaReg locals rid with
      | trap _ =>
        have hNT := getSsaReg_noTrapOrUB hL rid
        rw [hB] at hNT; exact False.elim hNT
      | immediateUB => exact Or.inr rfl
      | poison => exact Or.inr rfl
      | ok b =>
        dsimp only [ValOutcome.bindStrict, ValOutcome.bind]
        rw [(nat_blt_iff (a + b) (pow2W w)).2 (hReq a b hA hB)]
        exact Or.inl rfl
  | subNoUnderflow lid rid =>
    dsimp only [checkSsaGuardSubsumedByFact] at hSub
    have hReq := ssaFactSubsumes_sound locals hF hSub
    dsimp only [execSsaGuard, evalSsaGuard]
    cases hA : getSsaReg locals lid with
    | trap _ =>
      have hNT := getSsaReg_noTrapOrUB hL lid
      rw [hA] at hNT; exact False.elim hNT
    | immediateUB => exact Or.inr rfl
    | poison => exact Or.inr rfl
    | ok a =>
      cases hB : getSsaReg locals rid with
      | trap _ =>
        have hNT := getSsaReg_noTrapOrUB hL rid
        rw [hB] at hNT; exact False.elim hNT
      | immediateUB => exact Or.inr rfl
      | poison => exact Or.inr rfl
      | ok b =>
        dsimp only [ValOutcome.bindStrict, ValOutcome.bind]
        rw [(nat_ble_iff b a).2 (hReq a b hA hB)]
        exact Or.inl rfl
  | mulNoOverflow w lid rid =>
    dsimp only [checkSsaGuardSubsumedByFact] at hSub
    have hReq := ssaFactSubsumes_sound locals hF hSub
    dsimp only [execSsaGuard, evalSsaGuard]
    cases hA : getSsaReg locals lid with
    | trap _ =>
      have hNT := getSsaReg_noTrapOrUB hL lid
      rw [hA] at hNT; exact False.elim hNT
    | immediateUB => exact Or.inr rfl
    | poison => exact Or.inr rfl
    | ok a =>
      cases hB : getSsaReg locals rid with
      | trap _ =>
        have hNT := getSsaReg_noTrapOrUB hL rid
        rw [hB] at hNT; exact False.elim hNT
      | immediateUB => exact Or.inr rfl
      | poison => exact Or.inr rfl
      | ok b =>
        dsimp only [ValOutcome.bindStrict, ValOutcome.bind]
        rw [(nat_blt_iff (a * b) (pow2W w)).2 (hReq a b hA hB)]
        exact Or.inl rfl
  | shiftLtWidth w amtId =>
    dsimp only [checkSsaGuardSubsumedByFact] at hSub
    have hReq := ssaFactSubsumes_sound locals hF hSub
    dsimp only [execSsaGuard, evalSsaGuard]
    cases hA : getSsaReg locals amtId with
    | trap _ =>
      have hNT := getSsaReg_noTrapOrUB hL amtId
      rw [hA] at hNT; exact False.elim hNT
    | immediateUB => exact Or.inr rfl
    | poison => exact Or.inr rfl
    | ok a =>
      dsimp only [ValOutcome.bindStrict, ValOutcome.bind]
      rw [(nat_blt_iff a w).2 (hReq a hA)]
      exact Or.inl rfl
  | ltPow2 nid exp =>
    dsimp only [checkSsaGuardSubsumedByFact] at hSub
    have hReq := ssaFactSubsumes_sound locals hF hSub
    dsimp only [execSsaGuard, evalSsaGuard]
    cases hA : getSsaReg locals nid with
    | trap _ =>
      have hNT := getSsaReg_noTrapOrUB hL nid
      rw [hA] at hNT; exact False.elim hNT
    | immediateUB => exact Or.inr rfl
    | poison => exact Or.inr rfl
    | ok a =>
      dsimp only [ValOutcome.bindStrict, ValOutcome.bind]
      rw [(nat_blt_iff a (pow2W exp)).2 (hReq a hA)]
      exact Or.inl rfl
  | nonzero nid =>
    dsimp only [checkSsaGuardSubsumedByFact] at hSub
    have hReq := ssaFactSubsumes_sound locals hF hSub
    dsimp only [execSsaGuard, evalSsaGuard]
    cases hA : getSsaReg locals nid with
    | trap _ =>
      have hNT := getSsaReg_noTrapOrUB hL nid
      rw [hA] at hNT; exact False.elim hNT
    | immediateUB => exact Or.inr rfl
    | poison => exact Or.inr rfl
    | ok a =>
      dsimp only [ValOutcome.bindStrict, ValOutcome.bind]
      rw [(nat_blt_iff 0 a).2 (hReq a hA)]
      exact Or.inl rfl

theorem execSsaInst_guard_elide_refines (env : Nat → Nat)
    (locals : IdxTrie (ValOutcome Nat)) (hL : LocalsNoTrapOrUB locals)
    {f : CoreFact} {g : CoreGuard} (hF : SsaFactHolds locals f)
    (hSub : checkSsaGuardSubsumedByFact f g = true) :
    ValOutcome.Refines (execSsaInst env (.guard g) locals) (.ok locals) := by
  dsimp only [execSsaInst]
  cases execSsaGuard_subsumed_sound locals hL hF hSub with
  | inl hOk => rw [hOk]; rfl
  | inr hUb => rw [hUb]; exact True.intro

/-! ## 6. Bridge Between `MiniSSA` Blocks and `Core.DomSubsume` Arenas -/

/-- State for scanning an SSA instruction window (`guards` after
`[op 0 .. op (bound-1)]`) via `List.foldl` (`0` `._unsafe_rec`,
zero wildcards). -/
structure CoreWindowScan where
  valid         : Bool
  nextId        : Nat
  startedGuards : Bool
  remGuards     : List CoreGuard

@[expose] noncomputable def allLtBound (bound : Nat) (xs : List Nat) : Bool :=
  List.foldr (fun x acc => Nat.blt x bound && acc) true xs

@[expose] def coreWindowInvalid : CoreWindowScan :=
  { valid := false, nextId := 0, startedGuards := false, remGuards := [] }

@[expose] noncomputable def coreWindowScanStep (arena : IdxTrie CoreNode)
    (st : CoreWindowScan) (inst : SsaInst) : CoreWindowScan :=
  match st.valid with
  | false => coreWindowInvalid
  | true =>
    match inst with
    | .op dst _ op args =>
      match st.startedGuards with
      | true => coreWindowInvalid
      | false =>
        match Nat.blt st.nextId 65535 &&
              Nat.beq dst st.nextId &&
              op.isTrapFree &&
              allLtBound st.nextId args &&
              optCoreNodeBeq (idxTrieGet arena dst) (some ⟨op, args⟩) with
        | true =>
          { valid := true
            nextId := st.nextId + 1
            startedGuards := false
            remGuards := st.remGuards }
        | false => coreWindowInvalid
    | .guard g =>
      match st.remGuards with
      | .nil => coreWindowInvalid
      | .cons eg rest =>
        match CoreGuard.beq g eg && checkCoreGuardBounded st.nextId g with
        | true =>
          { valid := true
            nextId := st.nextId
            startedGuards := true
            remGuards := rest }
        | false => coreWindowInvalid

@[expose] noncomputable def checkSsaInstsCoreWindow (arena : IdxTrie CoreNode) (bound : Nat)
    (expGuards : List CoreGuard) (insts : List SsaInst) : Bool :=
  let st0 : CoreWindowScan :=
    { valid := true, nextId := 0, startedGuards := false, remGuards := expGuards }
  let stEnd := List.foldl (coreWindowScanStep arena) st0 insts
  stEnd.valid && Nat.beq stEnd.nextId bound &&
    coreGuardListBeq stEnd.remGuards []

@[expose] noncomputable def checkSsaBlockCoreRet (arena : IdxTrie CoreNode) (bound : Nat)
    (expGuards : List CoreGuard) (retId : Nat) (blk : SsaBlock) : Bool :=
  ssaParamListBeq blk.params [] &&
  checkSsaInstsCoreWindow arena bound expGuards blk.insts &&
  match blk.term with
  | .ret r => Nat.beq r retId && Nat.blt r bound
  | .jump _ _ => false
  | .brIf _ _ _ _ _ => false

private theorem coreWindowScanStep_invalid (arena : IdxTrie CoreNode) :
    ∀ (insts : List SsaInst) (st : CoreWindowScan),
      st.valid = false →
      (List.foldl (coreWindowScanStep arena) st insts).valid = false
  | [], _, hF => hF
  | inst :: rest, st, hF => by
    dsimp only [List.foldl]
    have hSt : coreWindowScanStep arena st inst = coreWindowInvalid := by
      dsimp only [coreWindowScanStep]; rw [hF]
    rw [hSt]
    exact coreWindowScanStep_invalid arena rest coreWindowInvalid rfl

private theorem eq_of_optCoreNodeBeq_ssa {o1 o2 : Option CoreNode}
    (h : optCoreNodeBeq o1 o2 = true) : o1 = o2 := by
  cases o1 with
  | none =>
    cases o2 with
    | none => rfl
    | some _ => nomatch h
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

private theorem evalCoreOp_on_prefix_match (env : Nat → Nat)
    (arena : IdxTrie CoreNode) (locals : IdxTrie (ValOutcome Nat))
    (nid : Nat) (d : CoreNode)
    (hNode : idxTrieGet arena nid = some d)
    (hBound : allLtBound nid d.args = true)
    (hMatch : ∀ k, k < nid → getSsaReg locals k = evalCoreNode env arena k) :
    evalCoreOp env d.op (lookupSsaRegs locals d.args) =
      evalCoreNode env arena nid := by
  dsimp only [evalCoreNode]
  rw [evalCoreNodeFuel_step, hNode]
  dsimp only
  cases hArgs : d.args with
  | nil => rfl
  | cons a0 r1 =>
    cases hR1 : r1 with
    | nil =>
      rw [hArgs] at hBound
      dsimp only [allLtBound, List.foldr] at hBound
      have ha0Lt := (nat_blt_iff a0 nid).1 (bool_and_left hBound)
      dsimp only [lookupSsaRegs, List.foldr]
      rw [Nat.blt_eq.mpr ha0Lt, hMatch a0 ha0Lt]
      dsimp only [evalCoreNode]
      rw [evalCoreNodeFuel_irrel env arena (a0 + 1) nid a0
            (Nat.lt_succ_self a0) ha0Lt]
    | cons a1 r2 =>
      cases hR2 : r2 with
      | nil =>
        rw [hArgs, hR1] at hBound
        dsimp only [allLtBound, List.foldr] at hBound
        have ha0Lt := (nat_blt_iff a0 nid).1 (bool_and_left hBound)
        have ha1Lt := (nat_blt_iff a1 nid).1 (bool_and_left (bool_and_right hBound))
        dsimp only [lookupSsaRegs, List.foldr]
        rw [Nat.blt_eq.mpr ha0Lt, Nat.blt_eq.mpr ha1Lt,
            hMatch a0 ha0Lt, hMatch a1 ha1Lt]
        dsimp only [evalCoreNode]
        rw [evalCoreNodeFuel_irrel env arena (a0 + 1) nid a0
              (Nat.lt_succ_self a0) ha0Lt,
            evalCoreNodeFuel_irrel env arena (a1 + 1) nid a1
              (Nat.lt_succ_self a1) ha1Lt]
        rfl
      | cons a2 r3 =>
        cases hR3 : r3 with
        | nil =>
          rw [hArgs, hR1, hR2] at hBound
          dsimp only [allLtBound, List.foldr] at hBound
          have ha0Lt := (nat_blt_iff a0 nid).1 (bool_and_left hBound)
          have c1 := bool_and_right hBound
          have ha1Lt := (nat_blt_iff a1 nid).1 (bool_and_left c1)
          have ha2Lt := (nat_blt_iff a2 nid).1 (bool_and_left (bool_and_right c1))
          dsimp only [lookupSsaRegs, List.foldr]
          rw [Nat.blt_eq.mpr ha0Lt, Nat.blt_eq.mpr ha1Lt, Nat.blt_eq.mpr ha2Lt,
              hMatch a0 ha0Lt, hMatch a1 ha1Lt, hMatch a2 ha2Lt]
          dsimp only [evalCoreNode]
          rw [evalCoreNodeFuel_irrel env arena (a0 + 1) nid a0
                (Nat.lt_succ_self a0) ha0Lt,
              evalCoreNodeFuel_irrel env arena (a1 + 1) nid a1
                (Nat.lt_succ_self a1) ha1Lt,
              evalCoreNodeFuel_irrel env arena (a2 + 1) nid a2
                (Nat.lt_succ_self a2) ha2Lt]
          rfl
        | cons _ _ =>
          dsimp only [evalCoreOp, evalBitOpW, evalCastOpW,
            withArg0, withArg1, withArg2, withArg3, withArg0To3]
          cases d.op.tag with
          | arith aop =>
            cases aop <;> rfl
          | bit bop =>
            cases bop <;> rfl
          | cmp _ => rfl
          | cast _ => rfl
          | ctrl cop =>
            cases cop <;> rfl

private theorem lookupArgs_safe (locals : IdxTrie (ValOutcome Nat))
    (nid : Nat) (hSafe : ∀ k, k < nid → (getSsaReg locals k).NoTrapOrUB) :
    ∀ (rs : List Nat),
      allLtBound nid rs = true →
      AllArgsNoTrapOrUB (lookupSsaRegs locals rs)
  | [], _ => True.intro
  | r :: rs, hB => by
    dsimp only [allLtBound, List.foldr] at hB
    have hrLt := (nat_blt_iff r nid).1 (bool_and_left hB)
    dsimp only [lookupSsaRegs, List.foldr, AllArgsNoTrapOrUB]
    exact ⟨hSafe r hrLt, lookupArgs_safe locals nid hSafe rs (bool_and_right hB)⟩

private theorem evalCoreOp_lookup_noTrapOrUB (env : Nat → Nat)
    (locals : IdxTrie (ValOutcome Nat))
    (nid : Nat) (op : CoreOp) (args : List Nat)
    (hTf : op.isTrapFree = true)
    (hBound : allLtBound nid args = true)
    (hSafe : ∀ k, k < nid → (getSsaReg locals k).NoTrapOrUB) :
    (evalCoreOp env op (lookupSsaRegs locals args)).NoTrapOrUB :=
  evalCoreOp_noTrapOrUB env op hTf (lookupSsaRegs locals args)
    (lookupArgs_safe locals nid hSafe args hBound)

private theorem evalSsaGuard_eq_coreGuard (env : Nat → Nat)
    (arena : IdxTrie CoreNode) (locals : IdxTrie (ValOutcome Nat))
    (bound : Nat)
    (hMatch : ∀ k, k < bound → getSsaReg locals k = evalCoreNode env arena k) :
    ∀ {g : CoreGuard},
      checkCoreGuardBounded bound g = true →
      evalSsaGuard locals g = evalCoreGuard env arena g
  | .addNoOverflow _ lid rid, hB => by
    dsimp only [evalSsaGuard, evalCoreGuard]
    rw [hMatch lid ((nat_blt_iff lid bound).1 (bool_and_left hB)),
        hMatch rid ((nat_blt_iff rid bound).1 (bool_and_right hB))]
  | .subNoUnderflow lid rid, hB => by
    dsimp only [evalSsaGuard, evalCoreGuard]
    rw [hMatch lid ((nat_blt_iff lid bound).1 (bool_and_left hB)),
        hMatch rid ((nat_blt_iff rid bound).1 (bool_and_right hB))]
  | .mulNoOverflow _ lid rid, hB => by
    dsimp only [evalSsaGuard, evalCoreGuard]
    rw [hMatch lid ((nat_blt_iff lid bound).1 (bool_and_left hB)),
        hMatch rid ((nat_blt_iff rid bound).1 (bool_and_right hB))]
  | .shiftLtWidth _ amtId, hB => by
    dsimp only [evalSsaGuard, evalCoreGuard]
    rw [hMatch amtId ((nat_blt_iff amtId bound).1 hB)]
  | .ltPow2 nid _, hB => by
    dsimp only [evalSsaGuard, evalCoreGuard]
    rw [hMatch nid ((nat_blt_iff nid bound).1 hB)]
  | .nonzero nid, hB => by
    dsimp only [evalSsaGuard, evalCoreGuard]
    rw [hMatch nid ((nat_blt_iff nid bound).1 hB)]

@[expose] def CoreWindowResult (env : Nat → Nat) (arena : IdxTrie CoreNode)
    (bound : Nat) (guards : List CoreGuard)
    (execRes : ValOutcome (IdxTrie (ValOutcome Nat))) : Prop :=
  (evalCoreGuards env arena guards = .ok () ∧
   ∃ loc, execRes = .ok loc ∧
     ∀ k, k < bound →
       getSsaReg loc k = evalCoreNode env arena k ∧
       (evalCoreNode env arena k).NoTrapOrUB) ∨
  (evalCoreGuards env arena guards = .immediateUB ∧ execRes = .immediateUB) ∨
  (∃ c, evalCoreGuards env arena guards = .trap c ∧ execRes = .trap c)

private theorem coreWindowFold_sound (env : Nat → Nat)
    (arena : IdxTrie CoreNode) (bound : Nat) :
    ∀ (insts : List SsaInst) (st : CoreWindowScan)
      (locals : IdxTrie (ValOutcome Nat)),
      st.valid = true →
      (∀ k, k < st.nextId →
        getSsaReg locals k = evalCoreNode env arena k ∧
        (evalCoreNode env arena k).NoTrapOrUB) →
      (List.foldl (coreWindowScanStep arena) st insts).valid = true →
      (List.foldl (coreWindowScanStep arena) st insts).nextId = bound →
      (List.foldl (coreWindowScanStep arena) st insts).remGuards = [] →
      CoreWindowResult env arena bound st.remGuards
        (execSsaInsts env insts locals)
  | [], st, locals, _, hMatch, _, hNxt, hRem => by
    dsimp only [List.foldl] at hNxt hRem
    rw [hRem, execSsaInsts_nil]
    rw [hNxt] at hMatch
    exact Or.inl ⟨rfl, locals, rfl, hMatch⟩
  | inst :: rest, st, locals, hVal, hMatch, hEndVal, hEndNxt, hEndRem => by
    dsimp only [List.foldl] at hEndVal hEndNxt hEndRem
    have hStepVal : (coreWindowScanStep arena st inst).valid = true := by
      cases hSV : (coreWindowScanStep arena st inst).valid with
      | true => rfl
      | false =>
        rw [coreWindowScanStep_invalid arena rest _ hSV] at hEndVal
        nomatch hEndVal
    cases inst with
    | op dst ty op args =>
      dsimp only [coreWindowScanStep] at hStepVal hEndVal hEndNxt hEndRem
      rw [hVal] at hStepVal hEndVal hEndNxt hEndRem
      cases hSG : st.startedGuards with
      | true =>
        rw [hSG] at hStepVal; nomatch hStepVal
      | false =>
        rw [hSG] at hStepVal hEndVal hEndNxt hEndRem
        dsimp only at hStepVal hEndVal hEndNxt hEndRem
        cases hOpC : (Nat.blt st.nextId 65535 &&
              Nat.beq dst st.nextId &&
              op.isTrapFree &&
              allLtBound st.nextId args &&
              optCoreNodeBeq (idxTrieGet arena dst) (some ⟨op, args⟩)) with
        | false =>
          rw [hOpC] at hStepVal; nomatch hStepVal
        | true =>
          rw [hOpC] at hEndVal hEndNxt hEndRem
          have hNodeEq := eq_of_optCoreNodeBeq_ssa (bool_and_right hOpC)
          have c3 := bool_and_left hOpC
          have hArgsLt := bool_and_right c3
          have c2 := bool_and_left c3
          have hTf := bool_and_right c2
          have c1 := bool_and_left c2
          have hDst := nat_eq_of_beq (bool_and_right c1)
          have hNxt65 := (nat_blt_iff st.nextId 65535).1 (bool_and_left c1)
          have hValEq :
              evalCoreOp env op (lookupSsaRegs locals args) =
                evalCoreNode env arena st.nextId := by
            rw [← hDst] at hArgsLt
            rw [← hDst]
            exact evalCoreOp_on_prefix_match env arena locals dst ⟨op, args⟩
              hNodeEq hArgsLt (fun k hk =>
                (hMatch k (by rw [← hDst]; exact hk)).1)
          have hNoTrap : (evalCoreNode env arena st.nextId).NoTrapOrUB := by
            rw [← hValEq]
            rw [← hDst] at hArgsLt
            exact evalCoreOp_lookup_noTrapOrUB env locals dst op args
              hTf hArgsLt (fun k hk => by
                have hk' : k < st.nextId := by rw [← hDst]; exact hk
                rw [(hMatch k hk').1]
                exact (hMatch k hk').2)
          rw [execSsaInsts_cons]
          dsimp only [execSsaInst]
          rw [hValEq]
          cases hEv : evalCoreNode env arena st.nextId with
          | trap _ => rw [hEv] at hNoTrap; exact False.elim hNoTrap
          | immediateUB => rw [hEv] at hNoTrap; exact False.elim hNoTrap
          | ok n =>
            dsimp only [ValOutcome.bind]
            have hNextMatch : ∀ k, k < st.nextId + 1 →
                getSsaReg (idxTrieSet locals dst (.ok n)) k =
                  evalCoreNode env arena k ∧
                (evalCoreNode env arena k).NoTrapOrUB := by
              intro k hk
              cases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hk) with
              | inl hkLt =>
                have hNePos := idxToPos16_ne_of_lt hkLt hNxt65
                dsimp only [getSsaReg, idxTrieGet, idxTrieSet]
                rw [hDst, rawTreeGetFuel_set_ne 17 locals (idxToPos16 st.nextId)
                  (idxToPos16 k) (.ok n) hNePos]
                exact hMatch k hkLt
              | inr hkEq =>
                rw [hkEq]
                refine ⟨?_, by rw [hEv]; exact True.intro⟩
                dsimp only [getSsaReg]
                rw [hDst, idxTrieGet_set_same, hEv]
            exact coreWindowFold_sound env arena bound rest
              { valid := true, nextId := st.nextId + 1,
                startedGuards := false, remGuards := st.remGuards }
              (idxTrieSet locals dst (.ok n)) rfl hNextMatch
              hEndVal hEndNxt hEndRem
          | poison =>
            dsimp only [ValOutcome.bind]
            have hNextMatch : ∀ k, k < st.nextId + 1 →
                getSsaReg (idxTrieSet locals dst .poison) k =
                  evalCoreNode env arena k ∧
                (evalCoreNode env arena k).NoTrapOrUB := by
              intro k hk
              cases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hk) with
              | inl hkLt =>
                have hNePos := idxToPos16_ne_of_lt hkLt hNxt65
                dsimp only [getSsaReg, idxTrieGet, idxTrieSet]
                rw [hDst, rawTreeGetFuel_set_ne 17 locals (idxToPos16 st.nextId)
                  (idxToPos16 k) .poison hNePos]
                exact hMatch k hkLt
              | inr hkEq =>
                rw [hkEq]
                refine ⟨?_, by rw [hEv]; exact True.intro⟩
                dsimp only [getSsaReg]
                rw [hDst, idxTrieGet_set_same, hEv]
            exact coreWindowFold_sound env arena bound rest
              { valid := true, nextId := st.nextId + 1,
                startedGuards := false, remGuards := st.remGuards }
              (idxTrieSet locals dst .poison) rfl hNextMatch
              hEndVal hEndNxt hEndRem
    | guard g =>
      dsimp only [coreWindowScanStep] at hStepVal hEndVal hEndNxt hEndRem
      rw [hVal] at hStepVal hEndVal hEndNxt hEndRem
      cases hRG : st.remGuards with
      | nil =>
        rw [hRG] at hStepVal; nomatch hStepVal
      | cons eg gRest =>
        rw [hRG] at hStepVal hEndVal hEndNxt hEndRem
        dsimp only at hStepVal hEndVal hEndNxt hEndRem
        cases hGC : (CoreGuard.beq g eg && checkCoreGuardBounded st.nextId g) with
        | false =>
          rw [hGC] at hStepVal; nomatch hStepVal
        | true =>
          rw [hGC] at hEndVal hEndNxt hEndRem
          have hGEq := coreGuard_eq_of_beq (bool_and_left hGC)
          have hGBnd := bool_and_right hGC
          have hGuardEq : evalSsaGuard locals g = evalCoreGuard env arena eg := by
            rw [← hGEq]
            exact evalSsaGuard_eq_coreGuard env arena locals st.nextId
              (fun k hk => (hMatch k hk).1) hGBnd
          rw [execSsaInsts_cons]
          dsimp only [CoreWindowResult, evalCoreGuards, List.foldr,
            execSsaInst, execSsaGuard]
          rw [hGuardEq]
          cases hEvG : evalCoreGuard env arena eg with
          | trap c =>
            dsimp only [ValOutcome.bindStrict, ValOutcome.bind]
            exact Or.inr (Or.inr ⟨c, rfl, rfl⟩)
          | poison =>
            dsimp only [ValOutcome.bindStrict, ValOutcome.bind]
            exact Or.inr (Or.inl ⟨rfl, rfl⟩)
          | immediateUB =>
            dsimp only [ValOutcome.bindStrict, ValOutcome.bind]
            exact Or.inr (Or.inl ⟨rfl, rfl⟩)
          | ok b =>
            cases b with
            | false =>
              dsimp only [ValOutcome.bindStrict, ValOutcome.bind]
              exact Or.inr (Or.inr ⟨.assertFail, rfl, rfl⟩)
            | true =>
              dsimp only [ValOutcome.bindStrict, ValOutcome.bind]
              exact coreWindowFold_sound env arena bound rest
                { valid := true, nextId := st.nextId,
                  startedGuards := true, remGuards := gRest }
                locals rfl hMatch hEndVal hEndNxt hEndRem

/-- Soundness of `checkSsaInstsCoreWindow`: sequential execution of `insts`
from `.leaf` satisfies `CoreWindowResult` matching `(expGuards, arena)`. -/
theorem checkSsaInstsCoreWindow_sound (env : Nat → Nat)
    (arena : IdxTrie CoreNode) (bound : Nat) (expGuards : List CoreGuard)
    (insts : List SsaInst)
    (hChk : checkSsaInstsCoreWindow arena bound expGuards insts = true) :
    CoreWindowResult env arena bound expGuards
      (execSsaInsts env insts .leaf) := by
  dsimp only [checkSsaInstsCoreWindow] at hChk
  exact coreWindowFold_sound env arena bound insts
    { valid := true, nextId := 0, startedGuards := false, remGuards := expGuards }
    .leaf rfl (fun _ hk => False.elim (Nat.not_lt_zero _ hk))
    (bool_and_left (bool_and_left hChk))
    (nat_eq_of_beq (bool_and_right (bool_and_left hChk)))
    (eq_of_coreGuardListBeq _ [] (bool_and_right hChk))

/-- Soundness of `checkSsaBlockCoreRet`: when a `MiniSSA` block matches
`(guards, arena, retId)` under `checkSsaBlockCoreRet`, one `ssaStep` on that
block returns `.done v` matching `(evalCoreGuards ...).bind (evalCoreNode ...)`.
-/
theorem checkSsaBlockCoreRet_sound (fn : SsaFunc) (bid : Nat)
    (arena : IdxTrie CoreNode) (bound : Nat) (expGuards : List CoreGuard)
    (retId : Nat) (blk : SsaBlock)
    (hLookup : idxTrieGet fn.blocks bid = some blk)
    (hBlk : checkSsaBlockCoreRet arena bound expGuards retId blk = true)
    (env : Nat → Nat) :
    ssaStep fn env (bid, []) =
      .done (match (evalCoreGuards env arena expGuards).bind
                (fun _ => evalCoreNode env arena retId) with
             | .ok v => .ok v
             | .trap c => .trap c
             | .poison => .poison
             | .immediateUB => .immediateUB) := by
  dsimp only [checkSsaBlockCoreRet] at hBlk
  have hParams := eq_of_ssaParamListBeq blk.params []
    (bool_and_left (bool_and_left hBlk))
  have hWin := checkSsaInstsCoreWindow_sound env arena bound expGuards blk.insts
    (bool_and_right (bool_and_left hBlk))
  have hTerm := bool_and_right hBlk
  dsimp only [ssaStep]
  rw [hLookup]
  dsimp only
  rw [hParams]
  dsimp only [bindBlockParams, List.foldr]
  cases hWin with
  | inl hOk =>
    have ⟨hGOk, loc, hExOk, hLoc⟩ := hOk
    rw [hExOk, hGOk]
    dsimp only [ValOutcome.bind]
    cases hBlkT : blk.term with
    | jump _ _ => rw [hBlkT] at hTerm; nomatch hTerm
    | brIf _ _ _ _ _ => rw [hBlkT] at hTerm; nomatch hTerm
    | ret r =>
      rw [hBlkT] at hTerm
      dsimp only at hTerm
      have hReq := nat_eq_of_beq (bool_and_left hTerm)
      have hRLt := (nat_blt_iff r bound).1 (bool_and_right hTerm)
      dsimp only [evalSsaTerm]
      rw [hReq] at hRLt
      rw [hReq]
      rw [(hLoc retId hRLt).1]
      cases evalCoreNode env arena retId with
      | ok _ => rfl
      | trap _ => rfl
      | poison => rfl
      | immediateUB => rfl
  | inr hBad =>
    cases hBad with
    | inl hUb =>
      have ⟨hGUb, hExUb⟩ := hUb
      rw [hExUb, hGUb]; rfl
    | inr hTp =>
      have ⟨c, hGTp, hExTp⟩ := hTp
      rw [hExTp, hGTp]; rfl

/-- End-to-end CFG + `DomSubsume.domSubsumeCutCheck` (`BoolCertCut`) theorem:
replacing a leaf block `targetBid` in a multi-block `SsaFunc` with an optimized
block checked by `domSubsumeCutCheck` preserves `SsaRefinesUnder` for the
entire CFG whenever every predecessor transition on non-target blocks satisfies
`Inv` and establishes `DomEntryPre srcDom`. -/
theorem ssaCfg_domSubsumeCut_sound {W : Type}
    (specs : List (OpenRuleSpec W)) (hSpecs : OpenSpecsSound specs)
    (maxStepsPerNode : Nat)
    {srcDom : DomBlockIn} {outDom : DomBlockOut} {wDom : DomBlockWitness W}
    (hCut : BoolCertCut (domSubsumeCutCheck specs maxStepsPerNode)
      (srcDom, outDom, wDom))
    (srcFn tgtFn : SsaFunc) (fuel : Nat)
    (hEntryEq : srcFn.entry = tgtFn.entry)
    (EntryPre : (List (ValOutcome Nat) × (Nat → Nat)) → Prop)
    (Inv : Nat → List (ValOutcome Nat) → (Nat → Nat) → Prop)
    (hInit : ∀ q, EntryPre q → Inv srcFn.entry q.1 q.2)
    (hNonTarget : ∀ bid args env, Inv bid args env → bid ≠ srcDom.targetBid →
      match ssaStep srcFn env (bid, args) with
      | .done (.trap _) =>
        ∃ c2, ssaStep tgtFn env (bid, args) = .done (.trap c2)
      | .done (.ok v) =>
        ssaStep tgtFn env (bid, args) = .done (.ok v)
      | .done .poison => True
      | .done .immediateUB => True
      | .fault _ => True
      | .step st' =>
        ssaStep tgtFn env (bid, args) = .step st' ∧ Inv st'.1 st'.2 env)
    (hTargetArgs : ∀ args env, Inv srcDom.targetBid args env →
      args = [] ∧ ∃ ps, DomEntryPre srcDom (ps, env))
    (srcBlk tgtBlk : SsaBlock) (tgtBound : Nat)
    (hSrcBlk : idxTrieGet srcFn.blocks srcDom.targetBid = some srcBlk)
    (hTgtBlk : idxTrieGet tgtFn.blocks srcDom.targetBid = some tgtBlk)
    (hSrcWin : checkSsaBlockCoreRet srcDom.cfg.arena srcDom.cfg.nodeBound
      (getBlockGuards srcDom.cfg srcDom.targetBid) srcDom.srcRetId srcBlk = true)
    (hTgtWin : checkSsaBlockCoreRet outDom.arenaOut tgtBound
      outDom.guardsOut outDom.retId tgtBlk = true) :
    SsaRefinesUnder EntryPre srcFn tgtFn fuel := by
  have hDomRef := domSubsume_boolCertCut_sound specs hSpecs maxStepsPerNode hCut
  refine ssa_cfg_invariant_refines EntryPre Inv srcFn tgtFn fuel hEntryEq hInit ?_
  intro bid args env hInv
  cases hEqB : Nat.beq bid srcDom.targetBid with
  | false =>
    exact hNonTarget bid args env hInv (fun hEq => by
      rw [hEq, nat_beq_refl srcDom.targetBid] at hEqB; nomatch hEqB)
  | true =>
    have hEq := nat_eq_of_beq hEqB
    subst hEq
    have ⟨hArgsNil, ps, hDomPre⟩ := hTargetArgs args env hInv
    rw [hArgsNil]
    rw [checkSsaBlockCoreRet_sound srcFn srcDom.targetBid srcDom.cfg.arena
          srcDom.cfg.nodeBound (getBlockGuards srcDom.cfg srcDom.targetBid)
          srcDom.srcRetId srcBlk hSrcBlk hSrcWin env,
        checkSsaBlockCoreRet_sound tgtFn srcDom.targetBid outDom.arenaOut
          tgtBound outDom.guardsOut outDom.retId tgtBlk hTgtBlk
          hTgtWin env]
    cases hS :
        (evalCoreGuards env srcDom.cfg.arena
          (getBlockGuards srcDom.cfg srcDom.targetBid)).bind
          (fun _ => evalCoreNode env srcDom.cfg.arena srcDom.srcRetId) with
    | poison => exact True.intro
    | immediateUB => exact True.intro
    | trap c1 =>
      have hNoUbSrc : ¬ evalDomSourceBlock srcDom (ps, env) .faultUB := by
        dsimp only [evalDomSourceBlock, evalCoreBlockWithGuards,
          ValOutcome.toExecOutcome]
        rw [hS]
        intro hC; cases hC
      have ⟨hNoUbTgt, hSub⟩ := hDomRef (ps, env) hDomPre hNoUbSrc
      cases hT :
          (evalCoreGuards env outDom.arenaOut outDom.guardsOut).bind
            (fun _ => evalCoreNode env outDom.arenaOut outDom.retId) with
      | poison =>
        exact False.elim (hNoUbTgt (by
          dsimp only [evalDomCompiledBlock, evalCoreBlockWithGuards,
            ValOutcome.toExecOutcome]
          rw [hT]))
      | immediateUB =>
        exact False.elim (hNoUbTgt (by
          dsimp only [evalDomCompiledBlock, evalCoreBlockWithGuards,
            ValOutcome.toExecOutcome]
          rw [hT]))
      | ok vt =>
        have hEqO : ExecOutcome.returned vt () = ExecOutcome.aborted () := by
          have := hSub (.returned vt ()) (by
            dsimp only [evalDomCompiledBlock, evalCoreBlockWithGuards,
              ValOutcome.toExecOutcome]
            rw [hT])
          dsimp only [evalDomSourceBlock, evalCoreBlockWithGuards,
            ValOutcome.toExecOutcome] at this
          rw [hS] at this
          exact this
        cases hEqO
      | trap c2 => exact ⟨c2, rfl⟩
    | ok vs =>
      have hNoUbSrc : ¬ evalDomSourceBlock srcDom (ps, env) .faultUB := by
        dsimp only [evalDomSourceBlock, evalCoreBlockWithGuards,
          ValOutcome.toExecOutcome]
        rw [hS]
        intro hC; cases hC
      have ⟨hNoUbTgt, hSub⟩ := hDomRef (ps, env) hDomPre hNoUbSrc
      cases hT :
          (evalCoreGuards env outDom.arenaOut outDom.guardsOut).bind
            (fun _ => evalCoreNode env outDom.arenaOut outDom.retId) with
      | poison =>
        exact False.elim (hNoUbTgt (by
          dsimp only [evalDomCompiledBlock, evalCoreBlockWithGuards,
            ValOutcome.toExecOutcome]
          rw [hT]))
      | immediateUB =>
        exact False.elim (hNoUbTgt (by
          dsimp only [evalDomCompiledBlock, evalCoreBlockWithGuards,
            ValOutcome.toExecOutcome]
          rw [hT]))
      | trap c2 =>
        have hEqO : ExecOutcome.aborted () = ExecOutcome.returned vs () := by
          have := hSub (.aborted ()) (by
            dsimp only [evalDomCompiledBlock, evalCoreBlockWithGuards,
              ValOutcome.toExecOutcome]
            rw [hT])
          dsimp only [evalDomSourceBlock, evalCoreBlockWithGuards,
            ValOutcome.toExecOutcome] at this
          rw [hS] at this
          exact this
        cases hEqO
      | ok vt =>
        have hEqO : ExecOutcome.returned vt () = ExecOutcome.returned vs () := by
          have := hSub (.returned vt ()) (by
            dsimp only [evalDomCompiledBlock, evalCoreBlockWithGuards,
              ValOutcome.toExecOutcome]
            rw [hT])
          dsimp only [evalDomSourceBlock, evalCoreBlockWithGuards,
            ValOutcome.toExecOutcome] at this
          rw [hS] at this
          exact this
        injection hEqO with hvEq
        rw [hvEq]

end Anneal.Backend.MiniSSA

end
