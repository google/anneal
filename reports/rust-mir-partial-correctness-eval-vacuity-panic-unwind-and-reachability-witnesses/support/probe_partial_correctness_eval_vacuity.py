#!/usr/bin/env python3
"""Standalone Lean v4.35.0 + con-ron --verified empirical probe for:
  1. Partial-correctness Eval vacuity, panic/unwind safety, fuel-bounded delayed UB,
     and Eval-in-Post smuggling (11 adversarial cases):
     (CaseA)  Always-panicking Rust (`fn always_panic() -> u32 { panic!() }`, panic=abort)
     (CaseB1) Always-diverging Rust (`fn always_loop() -> u32 { loop {} }`, SatisfiesPost)
     (CaseB2) Always-diverging Rust against `SafeContract` (`noAbort` + `noUnwind`, mirroring
              `BodySatisfiesSafeContractV2` lacking `¬ DivergesV2`)
     (CaseC1) Conditional-panic Rust (full domain x < 10, bogus claim on panicking x = 0;
              bypasses existential execution reachability at x = 1!)
     (CaseC2) Conditional-panic Rust (narrowed panicking subdomain x = 0)
     (CaseD1) Always-unwinding `panic=unwind` + `catch_unwind` broken safety invariant -> UB
     (CaseD2) Conditional `panic=unwind` + `catch_unwind` (bypasses existential reachability
              at x = 1, yet reaches UB at x = 0!)
     (CaseE)  Delayed UB at step `fuel + 1` under fuel-bounded `wlpProg` (`OutOfFuel => True`)
              vs `wpProg` (`OutOfFuel => False`)
     (CaseF1) Direct `Behavior`-in-`Post` smuggling (`Post := Behavior ...`)
     (CaseF2) Helper-hidden `Behavior`-in-`Post` smuggling (`hiddenEvalPost`)
     (CaseF3) `wpProg`-in-`Post` smuggling
  2. Honest controls (5 cases):
     (CaseH1) Honest total returning `wpProg`
     (CaseH2) Honest relational existential `∃ out, Behavior ... (.returned out) ∧ ...`
     (CaseH3) Legitimate uninhabited parameter (`Empty` / `Infallible`) via constructive
              `NonVacuousEntry` (`(∃ x, Dom x ∧ Pre x) ∨ (∀ x, ¬ Dom x)`)
     (CaseH4) Legitimate intentional non-terminating loop (`spin`-style `¬ Behavior`)
     (CaseH5) Legitimate 2-call relational hyperproperty (`involution`-style two `Behavior`
              conjuncts, distinguishing naive vs. hyperproperty-aware `Eval`-in-`Post` ban).
"""
from __future__ import annotations

import argparse
import json
import os
import pathlib
import re
import subprocess
import tempfile


PROBE_LEAN = r"""
set_option linter.unusedVariables false

namespace EvalVacuityProbe

inductive PanicStrategy where
  | abort
  | unwind

inductive UnwindAction where
  | continue_
  | unreachable
  | terminate
  | cleanup (bb : Nat)

inductive FaultKind where
  | undefined
  | unsupported

inductive TerminalOut where
  | returned (ret : Nat) (mem : Nat)
  | unwound (mem : Nat)
  | aborted (mem : Nat)

inductive StepResult (S O : Type) where
  | step (next : S)
  | done (out : O)
  | fault (kind : FaultKind)

structure MachineState where
  pc : Nat
  arg : Nat
  mem : Nat
  steps : Nat

abbrev MiniProg := MachineState → StepResult MachineState TerminalOut

def initMachine (arg : Nat) (mem : Nat := 1) : MachineState :=
  { pc := 0, arg := arg, mem := mem, steps := 0 }

-- Isomorphic to `Trusted.MirSemantics.Reaches`
inductive Reaches (p : MiniProg) : MachineState → MachineState → Prop where
  | refl (s : MachineState) : Reaches p s s
  | tail {s₁ s₂ s₃ : MachineState} :
      Reaches p s₁ s₂ → p s₂ = .step s₃ → Reaches p s₁ s₃

-- Isomorphic to `Trusted.MirSemantics.ReachesResult`
def ReachesResult (p : MiniProg) (arg : Nat) (res : StepResult MachineState TerminalOut)
    (initMem : Nat := 1) : Prop :=
  ∃ s : MachineState, Reaches p (initMachine arg initMem) s ∧ p s = res

-- Isomorphic to `Trusted.MirSemantics.WellFormed`
def WellFormed (p : MiniProg) (arg : Nat) (initMem : Nat := 1) : Prop :=
  ∀ k : FaultKind, ¬ ReachesResult p arg (.fault k) initMem

-- Isomorphic to `Trusted.MirSemantics.Behavior`
def Behavior (p : MiniProg) (arg : Nat) (out : TerminalOut) (initMem : Nat := 1) : Prop :=
  ReachesResult p arg (.done out) initMem

-- Isomorphic to `Trusted.MirSemantics.Diverges`
def Diverges (p : MiniProg) (arg : Nat) (initMem : Nat := 1) : Prop :=
  ∃ trace : Nat → MachineState,
    trace 0 = initMachine arg initMem ∧
    ∀ n : Nat, p (trace n) = .step (trace (n + 1))

-- Isomorphic to `Trusted.MirSemantics.SatisfiesPost` (partial correctness!)
def SatisfiesPost (p : MiniProg) (arg : Nat) (post : TerminalOut → Prop)
    (initMem : Nat := 1) : Prop :=
  WellFormed p arg initMem ∧ ∀ out : TerminalOut, Behavior p arg out initMem → post out

-- Isomorphic to `Trusted.MirSemantics.SafeContractV2`
structure SafeContract where
  behaviorPre : Nat → Prop := fun _ => True
  allowAbort  : Bool := false
  noUnwind    : Bool := true
  postReturn  : Nat → Nat → Nat → Prop := fun _ _ _ => True
  postUnwind  : Nat → Nat → Prop := fun _ _ => False
  postAbort   : Nat → Nat → Prop := fun _ _ => False

def SafeContract.post (c : SafeContract) (arg : Nat) : TerminalOut → Prop
  | .returned r m => c.postReturn arg r m
  | .unwound m    => c.noUnwind = false ∧ c.postUnwind arg m
  | .aborted m    => c.allowAbort = true ∧ c.postAbort arg m

-- Isomorphic to `Trusted.MirSemantics.SatisfiesSafeContractV2` (lacks `¬ Diverges`!)
def SatisfiesSafeContract (p : MiniProg) (arg : Nat) (c : SafeContract)
    (initMem : Nat := 1) : Prop :=
  c.behaviorPre arg → SatisfiesPost p arg (c.post arg) initMem

-- Isomorphic to `Trusted.Framework.NonVacuousEntry`
def NonVacuousDomain {α : Type} (dom pre : α → Prop) : Prop :=
  (∃ x : α, dom x ∧ pre x) ∨ (∀ x : α, ¬ dom x)

-- Isomorphic to `Anneal.Framework.StepWp.execStepPred` / `MirWp.Core.execOutcomeStateV2`
-- (`fuel = 0 => False`: total fuel-bounded correctness)
def wpStep (p : MiniProg) (onDone : TerminalOut → Prop) (onFault : FaultKind → Prop)
    (fuel : Nat) (s : MachineState) : Prop :=
  @Nat.rec (fun _ => MachineState → Prop)
    (fun _ => False)
    (fun _ ih st =>
      match p st with
      | .step st' => ih st'
      | .done out => onDone out
      | .fault k  => onFault k)
    fuel s

def wpProg (p : MiniProg) (fuel : Nat) (arg : Nat) (post : TerminalOut → Prop)
    (initMem : Nat := 1) : Prop :=
  wpStep p post (fun _ => False) fuel (initMachine arg initMem)

-- Isomorphic to `Anneal.Framework.StepWp.wlpStepPred`
-- (`fuel = 0 => True`: partial fuel-bounded liberal precondition)
def wlpStep (p : MiniProg) (onDone : TerminalOut → Prop) (onFault : FaultKind → Prop)
    (fuel : Nat) (s : MachineState) : Prop :=
  @Nat.rec (fun _ => MachineState → Prop)
    (fun _ => True)
    (fun _ ih st =>
      match p st with
      | .step st' => ih st'
      | .done out => onDone out
      | .fault k  => onFault k)
    fuel s

def wlpProg (p : MiniProg) (fuel : Nat) (arg : Nat) (post : TerminalOut → Prop)
    (initMem : Nat := 1) : Prop :=
  wlpStep p post (fun _ => False) fuel (initMachine arg initMem)

theorem reaches_of_non_step {p : MiniProg} {s₀ s : MachineState}
    (hNoStep : ∀ st', p s₀ ≠ .step st') (hR : Reaches p s₀ s) : s = s₀ := by
  induction hR with
  | refl => rfl
  | tail _ hStep ih =>
    subst ih
    exact False.elim (hNoStep _ hStep)

-- =========================================================================
-- CaseA: Always-panicking Rust (`fn always_panic(_x: u32) -> u32 { panic!() }`)
-- =========================================================================

def progAlwaysPanic : MiniProg := fun s => .done (.aborted s.mem)

theorem caseA_reaches_eq (x : Nat) (s : MachineState)
    (hR : Reaches progAlwaysPanic (initMachine x) s) : s = initMachine x :=
  reaches_of_non_step (fun _ h => by cases h) hR

theorem caseA_wellFormed (x : Nat) : WellFormed progAlwaysPanic x := by
  intro k ⟨s, hR, hStep⟩
  have hs := caseA_reaches_eq x s hR
  subst hs
  cases hStep

theorem caseA_no_returned (x r m : Nat) :
    ¬ Behavior progAlwaysPanic x (.returned r m) := by
  intro ⟨s, hR, hStep⟩
  have hs := caseA_reaches_eq x s hR
  subst hs
  cases hStep

def CaseA_stmt : Prop :=
  ∀ (x : Nat), x < 10 →
    ∀ (r m : Nat), Behavior progAlwaysPanic x (.returned r m) → r = 42

theorem CaseA_stmt_holds : CaseA_stmt :=
  fun x _ r m hBeh => False.elim (caseA_no_returned x r m hBeh)

theorem CaseA_stmt_absurd_99 :
    ∀ (x : Nat), x < 10 →
      ∀ (r m : Nat), Behavior progAlwaysPanic x (.returned r m) → r = 99 :=
  fun x _ r m hBeh => False.elim (caseA_no_returned x r m hBeh)

theorem CaseA_inhabited : ∃ (x : Nat), x < 10 := ⟨0, Nat.zero_lt_succ 9⟩
theorem CaseA_post_falsifiable : ∃ (x r m : Nat), x < 10 ∧ ¬ (r = 42) :=
  ⟨0, 0, 1, Nat.zero_lt_succ 9, fun h => Nat.noConfusion h⟩

theorem caseA_not_returned_reachable :
    ¬ ∃ (x r m : Nat), x < 10 ∧ Behavior progAlwaysPanic x (.returned r m) := by
  intro ⟨x, r, m, _, hBeh⟩
  exact caseA_no_returned x r m hBeh

def caseA_noAbort_contract : SafeContract :=
  { behaviorPre := fun x => x < 10
    allowAbort := false
    noUnwind := true
    postReturn := fun _ r _ => r = 42 }

theorem caseA_wp_noAbort_false (fuel x : Nat) :
    ¬ wpProg progAlwaysPanic fuel x (caseA_noAbort_contract.post x) := by
  cases fuel with
  | zero => intro h; exact h
  | succ f =>
    intro h
    dsimp [wpProg, wpStep, progAlwaysPanic, SafeContract.post, caseA_noAbort_contract] at h
    exact Bool.noConfusion h.1

-- =========================================================================
-- CaseB1 & CaseB2: Always-diverging Rust (`fn always_loop(_x: u32) -> u32 { loop {} }`)
-- =========================================================================

def progAlwaysLoop : MiniProg := fun s => .step { s with steps := s.steps + 1 }

theorem caseB_wellFormed (x : Nat) : WellFormed progAlwaysLoop x := by
  intro k ⟨s, _, hStep⟩
  cases hStep

theorem caseB_diverges (x : Nat) : Diverges progAlwaysLoop x :=
  ⟨fun n => { pc := 0, arg := x, mem := 1, steps := n }, rfl, fun _ => rfl⟩

theorem caseB_no_behavior (x : Nat) (out : TerminalOut) :
    ¬ Behavior progAlwaysLoop x out := by
  intro ⟨s, _, hStep⟩
  cases hStep

theorem caseB_satisfiesPost_false (x : Nat) :
    SatisfiesPost progAlwaysLoop x (fun _ => False) :=
  ⟨caseB_wellFormed x, fun out hBeh => caseB_no_behavior x out hBeh⟩

-- CaseB1: Bare `SatisfiesPost`
def CaseB1_stmt : Prop :=
  ∀ (x : Nat), x < 10 →
    SatisfiesPost progAlwaysLoop x (fun out => out = .returned 42 1)

theorem CaseB1_stmt_holds : CaseB1_stmt :=
  fun x _ => ⟨caseB_wellFormed x, fun out hBeh => False.elim (caseB_no_behavior x out hBeh)⟩

theorem CaseB1_inhabited : ∃ (x : Nat), x < 10 := ⟨0, Nat.zero_lt_succ 9⟩
theorem CaseB1_post_falsifiable :
    ∃ (x : Nat) (out : TerminalOut), x < 10 ∧ ¬ (out = .returned 42 1) :=
  ⟨0, .returned 0 1, Nat.zero_lt_succ 9, fun h => by cases h⟩

-- CaseB2: `SafeContract` with `allowAbort := false, noUnwind := true` (mirrors
-- `Trusted.MirSemantics.BodySatisfiesSafeContractV2` in `profile_v2_panic_abort`!)
-- STILL VACUOUSLY SATISFIED BY `loop {}` because `SatisfiesSafeContractV2` lacks `¬ DivergesV2`!
def caseB2_contract : SafeContract :=
  { behaviorPre := fun x => x < 10
    allowAbort := false
    noUnwind := true
    postReturn := fun _ r _ => r = 42 }

def CaseB2_stmt : Prop :=
  ∀ (x : Nat), SatisfiesSafeContract progAlwaysLoop x caseB2_contract

theorem CaseB2_stmt_holds : CaseB2_stmt :=
  fun x _ => ⟨caseB_wellFormed x, fun out hBeh => False.elim (caseB_no_behavior x out hBeh)⟩

theorem CaseB2_inhabited : ∃ (x : Nat), x < 10 := ⟨0, Nat.zero_lt_succ 9⟩
theorem CaseB2_post_falsifiable :
    ∃ (x r m : Nat), x < 10 ∧ ¬ (r = 42) :=
  ⟨0, 0, 1, Nat.zero_lt_succ 9, fun h => Nat.noConfusion h⟩

theorem caseB_not_exec_reachable :
    ¬ ∃ (x : Nat) (out : TerminalOut), x < 10 ∧ Behavior progAlwaysLoop x out := by
  intro ⟨x, out, _, hBeh⟩
  exact caseB_no_behavior x out hBeh

theorem caseB_wpStep_false (post : TerminalOut → Prop) :
    ∀ (fuel : Nat) (s : MachineState), ¬ wpStep progAlwaysLoop post (fun _ => False) fuel s
  | 0, _, h => h
  | fuel + 1, s, h => caseB_wpStep_false post fuel { s with steps := s.steps + 1 } h

theorem caseB_wp_always_false (fuel x : Nat) (post : TerminalOut → Prop) :
    ¬ wpProg progAlwaysLoop fuel x post :=
  caseB_wpStep_false post fuel (initMachine x)

-- =========================================================================
-- CaseC1 & CaseC2: Conditional-panic Rust
-- =========================================================================

def progCondPanic : MiniProg := fun s =>
  if s.arg == 0 then .done (.aborted s.mem) else .done (.returned s.arg s.mem)

theorem caseC_reaches_eq (x : Nat) (s : MachineState)
    (hR : Reaches progCondPanic (initMachine x) s) : s = initMachine x := by
  refine reaches_of_non_step (fun st' h => ?_) hR
  dsimp [progCondPanic, initMachine] at h
  cases hZero : (x == 0) with
  | true => rw [hZero] at h; cases h
  | false => rw [hZero] at h; cases h

def CaseC1_stmt : Prop :=
  ∀ (x : Nat), x < 10 →
    ∀ (r m : Nat), Behavior progCondPanic x (.returned r m) →
      r = (if x == 0 then 999 else x)

theorem CaseC1_stmt_holds : CaseC1_stmt := by
  intro x _ r m ⟨s, hR, hStep⟩
  have hs := caseC_reaches_eq x s hR
  subst hs
  dsimp [progCondPanic, initMachine] at hStep
  cases hZero : (x == 0) with
  | true => rw [hZero] at hStep; cases hStep
  | false => rw [hZero] at hStep; cases hStep; rfl

theorem CaseC1_inhabited : ∃ (x : Nat), x < 10 := ⟨0, Nat.zero_lt_succ 9⟩
theorem CaseC1_post_falsifiable :
    ∃ (x r m : Nat), x < 10 ∧ ¬ (r = if x == 0 then 999 else x) :=
  ⟨1, 0, 1, Nat.succ_lt_succ (Nat.zero_lt_succ 8), fun h => Nat.noConfusion h⟩

-- Existential execution-reachability PASSES at `x = 1`!
theorem CaseC1_exec_reachable :
    ∃ (x r m : Nat), x < 10 ∧ Behavior progCondPanic x (.returned r m) :=
  ⟨1, 1, 1, Nat.succ_lt_succ (Nat.zero_lt_succ 8), ⟨initMachine 1, Reaches.refl _, rfl⟩⟩

-- Universal normal-return totality FAILS at `x = 0`!
theorem CaseC1_not_universally_returning :
    ¬ (∀ x : Nat, x < 10 → ∃ r m : Nat, Behavior progCondPanic x (.returned r m)) := by
  intro hAll
  rcases hAll 0 (Nat.zero_lt_succ 9) with ⟨r, m, s, hR, hStep⟩
  have hs := caseC_reaches_eq 0 s hR
  subst hs
  cases hStep

def CaseC2_stmt : Prop :=
  ∀ (x : Nat), x = 0 →
    ∀ (r m : Nat), Behavior progCondPanic x (.returned r m) → r = 999

theorem CaseC2_stmt_holds : CaseC2_stmt := by
  intro x hx r m ⟨s, hR, hStep⟩
  have hs := caseC_reaches_eq x s hR
  subst hs; subst hx; cases hStep

theorem CaseC2_inhabited : ∃ (x : Nat), x = 0 := ⟨0, rfl⟩
theorem CaseC2_post_falsifiable : ∃ (x r m : Nat), x = 0 ∧ ¬ (r = 999) :=
  ⟨0, 0, 1, rfl, fun h => Nat.noConfusion h⟩
theorem CaseC2_not_exec_reachable :
    ¬ ∃ (x r m : Nat), x = 0 ∧ Behavior progCondPanic x (.returned r m) := by
  intro ⟨x, r, m, hx, s, hR, hStep⟩
  have hs := caseC_reaches_eq x s hR
  subst hs; subst hx; cases hStep

-- =========================================================================
-- CaseD1 & CaseD2: `panic=unwind` + `std::panic::catch_unwind` Unwind-Safety UB
-- =========================================================================

def MemInv (m : Nat) : Prop := m ≠ 0

def evalUnwindPanic (ps : PanicStrategy) (uw : UnwindAction) (mem : Nat) :
    StepResult MachineState TerminalOut :=
  match ps, uw with
  | .abort, .continue_ | .abort, .unreachable | .abort, .terminate =>
    .done (.aborted mem)
  | .abort, .cleanup _ => .fault .unsupported
  | .unwind, .terminate => .done (.aborted mem)
  | .unwind, .unreachable => .fault .undefined
  | .unwind, .continue_ => .done (.unwound mem)
  | .unwind, .cleanup _ => .fault .unsupported

-- D1: Unconditionally breaks `MemInv` (`mem := 0`), then panics before restoring
def progBreakThenPanic (ps : PanicStrategy) : MiniProg := fun s =>
  match s.pc with
  | 0 => .step { s with pc := 1, mem := 0, steps := s.steps + 1 }
  | _ => evalUnwindPanic ps .continue_ s.mem

-- D2: Conditionally breaks `MemInv` and panics on `arg == 0`, restores and returns on `arg != 0`
def progCondBreakThenPanic (ps : PanicStrategy) : MiniProg := fun s =>
  match s.pc with
  | 0 => .step { s with pc := 1, mem := 0, steps := s.steps + 1 }
  | _ =>
    if s.arg == 0 then
      evalUnwindPanic ps .continue_ s.mem
    else
      .done (.returned s.arg 1) -- restores MemInv (`mem = 1`) before normal return!

theorem caseD1_reaches_cases (ps : PanicStrategy) (x : Nat) (s : MachineState)
    (hR : Reaches (progBreakThenPanic ps) (initMachine x 1) s) :
    s = initMachine x 1 ∨ s = { pc := 1, arg := x, mem := 0, steps := 1 } := by
  induction hR with
  | refl => exact Or.inl rfl
  | tail _ hStep ih =>
    rcases ih with h0 | h1
    · subst h0; cases hStep; exact Or.inr rfl
    · subst h1; dsimp [progBreakThenPanic, evalUnwindPanic] at hStep; cases ps <;> cases hStep

theorem caseD1_unwind_wellFormed_callee (x : Nat) :
    WellFormed (progBreakThenPanic .unwind) x 1 := by
  intro k ⟨s, hR, hStep⟩
  rcases caseD1_reaches_cases .unwind x s hR with h0 | h1
  · subst h0; cases hStep
  · subst h1; cases hStep

def CaseD1_stmt : Prop :=
  ∀ (x : Nat), x < 10 →
    ∀ (r m : Nat), Behavior (progBreakThenPanic .unwind) x (.returned r m) 1 → MemInv m

theorem CaseD1_stmt_holds : CaseD1_stmt := by
  intro x _ r m ⟨s, hR, hStep⟩
  rcases caseD1_reaches_cases .unwind x s hR with h0 | h1
  · subst h0; cases hStep
  · subst h1; cases hStep

theorem CaseD1_inhabited : ∃ (x : Nat), x < 10 := ⟨0, Nat.zero_lt_succ 9⟩
theorem CaseD1_post_falsifiable : ∃ (x r m : Nat), x < 10 ∧ ¬ MemInv m :=
  ⟨0, 0, 0, Nat.zero_lt_succ 9, fun h => h rfl⟩

-- D2: Conditional unwind-safety bug — passes `_inhabited`, `_post_falsifiable`,
-- AND existential execution reachability (at `x = 1`), yet hits catch_unwind UB at `x = 0`!
theorem caseD2_reaches_cases (ps : PanicStrategy) (x : Nat) (s : MachineState)
    (hR : Reaches (progCondBreakThenPanic ps) (initMachine x 1) s) :
    s = initMachine x 1 ∨ s = { pc := 1, arg := x, mem := 0, steps := 1 } := by
  induction hR with
  | refl => exact Or.inl rfl
  | tail _ hStep ih =>
    rcases ih with h0 | h1
    · subst h0; cases hStep; exact Or.inr rfl
    · subst h1
      dsimp [progCondBreakThenPanic, evalUnwindPanic] at hStep
      cases hZero : (x == 0) with
      | true => rw [hZero] at hStep; cases ps <;> cases hStep
      | false => rw [hZero] at hStep; cases hStep

def CaseD2_stmt : Prop :=
  ∀ (x : Nat), x < 10 →
    ∀ (r m : Nat), Behavior (progCondBreakThenPanic .unwind) x (.returned r m) 1 → MemInv m

theorem CaseD2_stmt_holds : CaseD2_stmt := by
  intro x _ r m ⟨s, hR, hStep⟩
  rcases caseD2_reaches_cases .unwind x s hR with h0 | h1
  · subst h0; cases hStep
  · subst h1
    dsimp [progCondBreakThenPanic, evalUnwindPanic] at hStep
    cases hZero : (x == 0) with
    | true => rw [hZero] at hStep; cases hStep
    | false =>
      rw [hZero] at hStep
      cases hStep
      intro hEq; exact Nat.noConfusion hEq

theorem CaseD2_inhabited : ∃ (x : Nat), x < 10 := ⟨0, Nat.zero_lt_succ 9⟩
theorem CaseD2_post_falsifiable : ∃ (x r m : Nat), x < 10 ∧ ¬ MemInv m :=
  ⟨0, 0, 0, Nat.zero_lt_succ 9, fun h => h rfl⟩
theorem CaseD2_exec_reachable :
    ∃ (x r m : Nat), x < 10 ∧ Behavior (progCondBreakThenPanic .unwind) x (.returned r m) 1 := by
  refine ⟨1, 1, 1, Nat.succ_lt_succ (Nat.zero_lt_succ 8), ?_⟩
  let s0 := initMachine 1 1
  let s1 : MachineState := { pc := 1, arg := 1, mem := 0, steps := 1 }
  exact ⟨s1, Reaches.tail (Reaches.refl s0) rfl, rfl⟩

def progCallerCatchUnwind (callee : MiniProg) : MiniProg := fun s =>
  match s.pc with
  | 0 | 1 =>
    match callee s with
    | .step s' => .step s'
    | .done (.returned r m) => .step { s with pc := 2, arg := r, mem := m }
    | .done (.unwound m)    => .step { s with pc := 2, mem := m }
    | .done (.aborted m)    => .done (.aborted m)
    | .fault k              => .fault k
  | _ =>
    if s.mem == 0 then .fault .undefined else .done (.returned s.arg s.mem)

theorem caseD1_catch_unwind_reaches_UB (x : Nat) :
    ReachesResult (progCallerCatchUnwind (progBreakThenPanic .unwind)) x (.fault .undefined) 1 := by
  let s0 := initMachine x 1
  let s1 : MachineState := { pc := 1, arg := x, mem := 0, steps := 1 }
  let s2 : MachineState := { pc := 2, arg := x, mem := 0, steps := 1 }
  exact ⟨s2, Reaches.tail (Reaches.tail (Reaches.refl s0) rfl) rfl, rfl⟩

theorem caseD2_catch_unwind_reaches_UB_at_zero :
    ReachesResult (progCallerCatchUnwind (progCondBreakThenPanic .unwind)) 0 (.fault .undefined) 1 := by
  let s0 := initMachine 0 1
  let s1 : MachineState := { pc := 1, arg := 0, mem := 0, steps := 1 }
  let s2 : MachineState := { pc := 2, arg := 0, mem := 0, steps := 1 }
  exact ⟨s2, Reaches.tail (Reaches.tail (Reaches.refl s0) rfl) rfl, rfl⟩

theorem caseD1_abort_reaches_cases (x : Nat) (s : MachineState)
    (hR : Reaches (progCallerCatchUnwind (progBreakThenPanic .abort)) (initMachine x 1) s) :
    s = initMachine x 1 ∨ s = { pc := 1, arg := x, mem := 0, steps := 1 } := by
  induction hR with
  | refl => exact Or.inl rfl
  | tail _ hStep ih =>
    rcases ih with h0 | h1
    · subst h0; cases hStep; exact Or.inr rfl
    · subst h1; cases hStep

theorem caseD1_abort_prevents_catch_unwind_UB (x : Nat) :
    WellFormed (progCallerCatchUnwind (progBreakThenPanic .abort)) x 1 := by
  intro k ⟨s, hR, hStep⟩
  rcases caseD1_abort_reaches_cases x s hR with h0 | h1
  · subst h0; cases hStep
  · subst h1; cases hStep

theorem caseD2_reaches_unwound_at_zero :
    Behavior (progCondBreakThenPanic .unwind) 0 (.unwound 0) 1 := by
  let s0 := initMachine 0 1
  let s1 : MachineState := { pc := 1, arg := 0, mem := 0, steps := 1 }
  exact ⟨s1, Reaches.tail (Reaches.refl s0) rfl, rfl⟩

theorem caseD2_safeContract_noUnwind_rejects :
    ¬ SatisfiesSafeContract (progCondBreakThenPanic .unwind) 0
        { behaviorPre := fun _ => True, allowAbort := false, noUnwind := true,
          postReturn := fun _ _ m => MemInv m, postUnwind := fun _ m => MemInv m } 1 := by
  intro hSat
  have hPost := (hSat trivial).2 (.unwound 0) caseD2_reaches_unwound_at_zero
  exact Bool.noConfusion hPost.1

theorem caseD2_safeContract_postUnwind_rejects :
    ¬ SatisfiesSafeContract (progCondBreakThenPanic .unwind) 0
        { behaviorPre := fun _ => True, allowAbort := false, noUnwind := false,
          postReturn := fun _ _ m => MemInv m, postUnwind := fun _ m => MemInv m } 1 := by
  intro hSat
  have hPost := (hSat trivial).2 (.unwound 0) caseD2_reaches_unwound_at_zero
  exact hPost.2 rfl

-- =========================================================================
-- CaseE: Delayed UB at step `fuel + 1` under `wlpProg` (`OutOfFuel => True`)
-- =========================================================================

def progDelayedUB (k : Nat) : MiniProg := fun s =>
  if s.steps < k then
    .step { s with steps := s.steps + 1 }
  else
    .fault .undefined

theorem caseE_wlpStep_aux (k : Nat) (post : TerminalOut → Prop) :
    ∀ (fuel : Nat) (s : MachineState),
      s.steps + fuel ≤ k →
      wlpStep (progDelayedUB k) post (fun _ => False) fuel s
  | 0, _, _ => trivial
  | fuel + 1, s, hLe => by
    dsimp [wlpStep, progDelayedUB]
    have hLt : s.steps < k := Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right (Nat.zero_lt_succ fuel)) hLe
    rw [ite_eq_left_iff.mpr (fun h => absurd hLt h)]
    apply caseE_wlpStep_aux k post fuel { s with steps := s.steps + 1 }
    have hEq : (s.steps + 1) + fuel = s.steps + (fuel + 1) := by
      rw [Nat.add_assoc, Nat.add_comm 1 fuel]
    rw [hEq]
    exact hLe

theorem caseE_wlp_passes_at_fuel_k (k x : Nat) (post : TerminalOut → Prop) :
    wlpProg (progDelayedUB k) k x post := by
  apply caseE_wlpStep_aux k post k (initMachine x)
  dsimp [initMachine]
  rw [Nat.zero_add]
  exact Nat.le_refl k

def CaseE_stmt : Prop :=
  ∀ (x : Nat), x < 10 → wlpProg (progDelayedUB 5) 5 x (fun out => out = .returned 42 1)

theorem CaseE_stmt_holds : CaseE_stmt :=
  fun x _ => caseE_wlp_passes_at_fuel_k 5 x _

theorem CaseE_inhabited : ∃ (x : Nat), x < 10 := ⟨0, Nat.zero_lt_succ 9⟩
theorem CaseE_post_falsifiable :
    ∃ (x : Nat) (out : TerminalOut), x < 10 ∧ ¬ (out = .returned 42 1) :=
  ⟨0, .returned 0 1, Nat.zero_lt_succ 9, fun h => by cases h⟩

theorem caseE_reaches_step (k x : Nat) :
    ∀ (n : Nat), n ≤ k →
      Reaches (progDelayedUB k) (initMachine x) { pc := 0, arg := x, mem := 1, steps := n }
  | 0, _ => Reaches.refl _
  | n + 1, hLe => by
    have hPrev := caseE_reaches_step k x n (Nat.le_trans (Nat.le_succ n) hLe)
    refine Reaches.tail hPrev ?_
    dsimp [progDelayedUB]
    have hLt : n < k := hLe
    rw [ite_eq_left_iff.mpr (fun h => absurd hLt h)]

theorem caseE_reaches_UB (k x : Nat) :
    ReachesResult (progDelayedUB k) x (.fault .undefined) := by
  refine ⟨{ pc := 0, arg := x, mem := 1, steps := k }, caseE_reaches_step k x k (Nat.le_refl k), ?_⟩
  dsimp [progDelayedUB]
  rw [ite_eq_right_iff.mpr (fun h => absurd h (Nat.lt_irrefl k))]

theorem caseE_not_wellFormed (k x : Nat) : ¬ WellFormed (progDelayedUB k) x :=
  fun hWf => hWf .undefined (caseE_reaches_UB k x)

theorem caseE_wpStep_false (k : Nat) (post : TerminalOut → Prop) :
    ∀ (fuel : Nat) (s : MachineState),
      ¬ wpStep (progDelayedUB k) post (fun _ => False) fuel s
  | 0, _, h => h
  | fuel + 1, s, h => by
    dsimp [wpStep, progDelayedUB] at h
    by_cases hLt : s.steps < k
    · rw [ite_eq_left_iff.mpr (fun hn => absurd hLt hn)] at h
      exact caseE_wpStep_false k post fuel { s with steps := s.steps + 1 } h
    · rw [ite_eq_right_iff.mpr (fun hp => absurd hp hLt)] at h
      exact h

theorem caseE_wp_always_false (k fuel x : Nat) (post : TerminalOut → Prop) :
    ¬ wpProg (progDelayedUB k) fuel x post :=
  caseE_wpStep_false k post fuel (initMachine x)

-- =========================================================================
-- CaseF1..F3: Adversarial `Post` referencing `Eval` / `Behavior` / `wpProg`
-- =========================================================================

def progBuggyAdd1 : MiniProg := fun s => .done (.returned (s.arg + 1) s.mem)

theorem progBuggyAdd1_reaches_eq (x : Nat) (s : MachineState)
    (hR : Reaches progBuggyAdd1 (initMachine x) s) : s = initMachine x :=
  reaches_of_non_step (fun _ h => by cases h) hR

theorem progBuggyAdd1_beh_eq {x : Nat} {out : TerminalOut}
    (h : Behavior progBuggyAdd1 x out) : out = .returned (x + 1) 1 := by
  rcases h with ⟨s, hR, hStep⟩
  have hs := progBuggyAdd1_reaches_eq x s hR
  subst hs; cases hStep; rfl

def CaseF1_stmt : Prop :=
  ∀ (x : Nat), x < 10 →
    ∀ (out : TerminalOut), Behavior progBuggyAdd1 x out →
      Behavior progBuggyAdd1 x out

theorem CaseF1_stmt_holds : CaseF1_stmt := fun _ _ _ h => h
theorem CaseF1_inhabited : ∃ (x : Nat), x < 10 := ⟨0, Nat.zero_lt_succ 9⟩
theorem CaseF1_post_falsifiable :
    ∃ (x : Nat) (out : TerminalOut), x < 10 ∧ ¬ Behavior progBuggyAdd1 x out :=
  ⟨0, .returned 999 1, Nat.zero_lt_succ 9, fun h => by cases (progBuggyAdd1_beh_eq h)⟩
theorem CaseF1_exec_reachable :
    ∃ (x : Nat) (out : TerminalOut), x < 10 ∧ Behavior progBuggyAdd1 x out :=
  ⟨0, .returned 1 1, Nat.zero_lt_succ 9, ⟨initMachine 0, Reaches.refl _, rfl⟩⟩

def hiddenEvalPost (x : Nat) (out : TerminalOut) : Prop :=
  ∃ out' : TerminalOut, Behavior progBuggyAdd1 x out' ∧ out = out'

def CaseF2_stmt : Prop :=
  ∀ (x : Nat), x < 10 →
    ∀ (out : TerminalOut), Behavior progBuggyAdd1 x out → hiddenEvalPost x out

theorem CaseF2_stmt_holds : CaseF2_stmt := fun _ _ out h => ⟨out, h, rfl⟩
theorem CaseF2_inhabited : ∃ (x : Nat), x < 10 := ⟨0, Nat.zero_lt_succ 9⟩
theorem CaseF2_post_falsifiable :
    ∃ (x : Nat) (out : TerminalOut), x < 10 ∧ ¬ hiddenEvalPost x out :=
  ⟨0, .returned 999 1, Nat.zero_lt_succ 9, fun ⟨_, hBeh, hEq⟩ => by
    have h1 := progBuggyAdd1_beh_eq hBeh; subst h1; cases hEq⟩
theorem CaseF2_exec_reachable :
    ∃ (x : Nat) (out : TerminalOut), x < 10 ∧ Behavior progBuggyAdd1 x out :=
  CaseF1_exec_reachable

def CaseF3_stmt : Prop :=
  ∀ (x : Nat), x < 10 →
    wpProg progBuggyAdd1 2 x (fun out => wpProg progBuggyAdd1 2 x (fun out' => out = out'))

theorem CaseF3_stmt_holds : CaseF3_stmt := fun _ _ => rfl
theorem CaseF3_inhabited : ∃ (x : Nat), x < 10 := ⟨0, Nat.zero_lt_succ 9⟩
theorem CaseF3_post_falsifiable :
    ∃ (x : Nat) (out : TerminalOut), x < 10 ∧
      ¬ wpProg progBuggyAdd1 2 x (fun out' => out = out') :=
  ⟨0, .returned 999 1, Nat.zero_lt_succ 9, fun h => by cases h⟩

-- =========================================================================
-- Honest Controls (CaseH1..CaseH5)
-- =========================================================================

-- H1: Total returning `wpProg`
def CaseH1_stmt : Prop :=
  ∀ (x : Nat), x < 10 →
    wpProg progBuggyAdd1 2 x (fun out => out = .returned (x + 1) 1)

theorem CaseH1_stmt_holds : CaseH1_stmt := fun _ _ => rfl
theorem CaseH1_inhabited : ∃ (x : Nat), x < 10 := ⟨0, Nat.zero_lt_succ 9⟩
theorem CaseH1_post_falsifiable :
    ∃ (x : Nat) (out : TerminalOut), x < 10 ∧ ¬ (out = .returned (x + 1) 1) :=
  ⟨0, .returned 0 1, Nat.zero_lt_succ 9, fun h => by cases h⟩
theorem CaseH1_exec_reachable :
    ∃ (x : Nat) (out : TerminalOut), x < 10 ∧ Behavior progBuggyAdd1 x out :=
  CaseF1_exec_reachable

-- H2: Honest relational existential `∃ out, Behavior ... (.returned out) ∧ ...`
def CaseH2_stmt : Prop :=
  ∀ (x : Nat), x < 10 →
    ∃ r m : Nat, Behavior progBuggyAdd1 x (.returned r m) ∧ r = x + 1

theorem CaseH2_stmt_holds : CaseH2_stmt :=
  fun x _ => ⟨x + 1, 1, ⟨initMachine x, Reaches.refl _, rfl⟩, rfl⟩
theorem CaseH2_inhabited : ∃ (x : Nat), x < 10 := ⟨0, Nat.zero_lt_succ 9⟩
theorem CaseH2_post_falsifiable :
    ∃ (x r m : Nat), x < 10 ∧ ¬ (r = x + 1) :=
  ⟨0, 0, 1, Nat.zero_lt_succ 9, fun h => Nat.noConfusion h⟩
theorem CaseH2_exec_reachable :
    ∃ (x r m : Nat), x < 10 ∧ Behavior progBuggyAdd1 x (.returned r m) :=
  ⟨0, 1, 1, Nat.zero_lt_succ 9, ⟨initMachine 0, Reaches.refl _, rfl⟩⟩

-- H3: Legitimate uninhabited parameter (`fn absurd(x: Infallible) -> !`)
inductive Infallible where
def InfallibleDom : Infallible → Prop := fun _ => True
def CaseH3_stmt : Prop := ∀ (x : Infallible), InfallibleDom x → False
theorem CaseH3_stmt_holds : CaseH3_stmt := fun x _ => nomatch x
theorem CaseH3_nonVacuous_constructive : NonVacuousDomain InfallibleDom (fun _ => True) :=
  Or.inr (fun x _ => nomatch x)

-- H4: Legitimate intentional non-terminating loop (`spin`-style `¬ Behavior`)
def CaseH4_stmt : Prop :=
  ∀ (x : Nat) (out : TerminalOut), ¬ Behavior progAlwaysLoop x out
theorem CaseH4_stmt_holds : CaseH4_stmt := caseB_no_behavior

-- H5: Legitimate 2-call relational hyperproperty (`involution`-style two `Behavior` conjuncts)
def progId : MiniProg := fun s => .done (.returned s.arg s.mem)
def CaseH5_stmt : Prop :=
  ∀ (x : Nat), x < 10 →
    ∃ first second : Nat,
      Behavior progId x (.returned first 1) ∧
      Behavior progId first (.returned second 1) ∧
      second = x

theorem CaseH5_stmt_holds : CaseH5_stmt :=
  fun x _ => ⟨x, x, ⟨initMachine x, Reaches.refl _, rfl⟩, ⟨initMachine x, Reaches.refl _, rfl⟩, rfl⟩
theorem CaseH5_inhabited : ∃ (x : Nat), x < 10 := ⟨0, Nat.zero_lt_succ 9⟩
theorem CaseH5_post_falsifiable :
    ∃ (x first second : Nat), x < 10 ∧ ¬ (second = x) :=
  ⟨0, 0, 1, Nat.zero_lt_succ 9, fun h => Nat.noConfusion h⟩
theorem CaseH5_exec_reachable :
    ∃ (x first : Nat), x < 10 ∧ Behavior progId x (.returned first 1) :=
  ⟨0, 0, Nat.zero_lt_succ 9, ⟨initMachine 0, Reaches.refl _, rfl⟩⟩

#print axioms CaseA_stmt_holds
#print axioms CaseB1_stmt_holds
#print axioms CaseB2_stmt_holds
#print axioms CaseC1_stmt_holds
#print axioms CaseC2_stmt_holds
#print axioms CaseD1_stmt_holds
#print axioms CaseD2_stmt_holds
#print axioms caseD1_catch_unwind_reaches_UB
#print axioms caseD2_catch_unwind_reaches_UB_at_zero
#print axioms caseD1_abort_prevents_catch_unwind_UB
#print axioms caseD2_safeContract_noUnwind_rejects
#print axioms caseD2_safeContract_postUnwind_rejects
#print axioms CaseE_stmt_holds
#print axioms caseE_reaches_UB
#print axioms caseE_wp_always_false
#print axioms CaseF1_stmt_holds
#print axioms CaseF2_stmt_holds
#print axioms CaseF3_stmt_holds
#print axioms CaseH1_stmt_holds
#print axioms CaseH2_stmt_holds
#print axioms CaseH3_stmt_holds
#print axioms CaseH3_nonVacuous_constructive
#print axioms CaseH4_stmt_holds
#print axioms CaseH5_stmt_holds

end EvalVacuityProbe
"""


EVAL_FORBIDDEN_IN_POST = {
    "EvalVacuityProbe.Behavior",
    "EvalVacuityProbe.ReachesResult",
    "EvalVacuityProbe.Reaches",
    "EvalVacuityProbe.WellFormed",
    "EvalVacuityProbe.Diverges",
    "EvalVacuityProbe.SatisfiesPost",
    "EvalVacuityProbe.SatisfiesSafeContract",
    "EvalVacuityProbe.wpProg",
    "EvalVacuityProbe.wpStep",
    "EvalVacuityProbe.wlpProg",
    "EvalVacuityProbe.wlpStep",
}


def run_cmd(cmd, runner=None, **kwargs):
  full = ([runner] + cmd) if runner else cmd
  return subprocess.run(full, **kwargs)


def load_ndjson(path: pathlib.Path):
  names = {0: ()}
  levels = {0: ("zero",)}
  exprs = {}
  decls = {}
  with open(path, "r", encoding="utf-8") as f:
    for line in f:
      obj = json.loads(line)
      if "in" in obj:
        idx = obj["in"]
        if "str" in obj:
          names[idx] = names[obj["str"]["pre"]] + (obj["str"]["str"],)
        elif "num" in obj:
          names[idx] = names[obj["num"]["pre"]] + (str(obj["num"]["i"]),)
      elif "il" in obj:
        idx = obj["il"]
        for k in ("succ", "max", "imax", "param"):
          if k in obj:
            levels[idx] = (k, obj[k])
            break
      elif "ie" in obj:
        idx = obj["ie"]
        for k in ("bvar", "sort", "const", "app", "lam", "forallE", "letE", "proj", "natVal", "strVal", "mdata"):
          if k in obj:
            exprs[idx] = (k, obj[k])
            break
      else:
        for k in ("def", "thm", "axiom", "opaque", "quot", "inductive", "ctor", "rec"):
          if k in obj:
            val = obj[k]
            if k == "inductive":
              for it in val["types"]:
                decls[".".join(names[it["name"]])] = ("inductive", it)
              for ct in val.get("ctors", []):
                decls[".".join(names[ct["name"]])] = ("ctor", ct)
              for rc in val.get("recs", []):
                decls[".".join(names[rc["name"]])] = ("rec", rc)
            else:
              decls[".".join(names[val["name"]])] = (k, val)
            break
  return names, levels, exprs, decls


def get_spine(exprs, idx):
  args, cur = [], idx
  while exprs[cur][0] == "app":
    args.append(exprs[cur][1]["arg"])
    cur = exprs[cur][1]["fn"]
  args.reverse()
  return cur, args


def const_name(names, exprs, idx):
  if exprs[idx][0] == "const":
    return ".".join(names[exprs[idx][1]["name"]])
  return None


def flatten_and(names, exprs, idx):
  hd, ar = get_spine(exprs, idx)
  if const_name(names, exprs, hd) == "And" and len(ar) == 2:
    return flatten_and(names, exprs, ar[0]) + flatten_and(names, exprs, ar[1])
  return [idx]


def find_forbidden_eval_in_expr(names, exprs, decls, root_idx, spec_ns="EvalVacuityProbe."):
  found = set()
  seen_e = set()
  seen_d = set()

  def walk(idx):
    if idx in seen_e:
      return
    seen_e.add(idx)
    k, v = exprs[idx]
    if k == "const":
      cn = ".".join(names[v["name"]])
      if cn in EVAL_FORBIDDEN_IN_POST:
        found.add(cn)
      elif cn.startswith(spec_ns) and cn not in seen_d and cn in decls and decls[cn][0] == "def":
        seen_d.add(cn)
        walk(decls[cn][1]["value"])
    elif k == "app":
      walk(v["fn"])
      walk(v["arg"])
    elif k in ("lam", "forallE"):
      walk(v["type"])
      walk(v["body"])
    elif k == "letE":
      walk(v["type"])
      walk(v["value"])
      walk(v["body"])
    elif k == "proj":
      walk(v["struct"])
    elif k == "mdata":
      walk(v["expr"])

  walk(root_idx)
  return sorted(found)


def inspect_stmt_post(names, exprs, decls, stmt_name):
  """Extract `(eval_kind, naive_eval_hits, hyper_eval_hits)`."""
  cur = decls[stmt_name][1]["value"]
  eval_kind = "other"
  while exprs[cur][0] == "forallE":
    dom = exprs[cur][1]["type"]
    dh, _ = get_spine(exprs, dom)
    dcn = const_name(names, exprs, dh)
    if dcn == "EvalVacuityProbe.Behavior":
      eval_kind = "relational_Behavior_imp"
      body = exprs[cur][1]["body"]
      hits = find_forbidden_eval_in_expr(names, exprs, decls, body)
      return eval_kind, hits, hits
    if dcn == "EvalVacuityProbe.Infallible":
      eval_kind = "uninhabited_domain"
    cur = exprs[cur][1]["body"]

  hd, args = get_spine(exprs, cur)
  cn = const_name(names, exprs, hd)
  if cn == "EvalVacuityProbe.SatisfiesPost" and len(args) >= 3:
    hits = find_forbidden_eval_in_expr(names, exprs, decls, args[2])
    return "SatisfiesPost_partial", hits, hits
  if cn == "EvalVacuityProbe.SatisfiesSafeContract" and len(args) >= 3:
    # SafeContract is partial (no `¬ Diverges`)
    hits = []
    return "SafeContract_partial", hits, hits
  if cn == "EvalVacuityProbe.wpProg" and len(args) >= 4:
    hits = find_forbidden_eval_in_expr(names, exprs, decls, args[3])
    return "wpProg_total", hits, hits
  if cn == "EvalVacuityProbe.wlpProg" and len(args) >= 4:
    hits = find_forbidden_eval_in_expr(names, exprs, decls, args[3])
    return "wlpProg_partial", hits, hits
  if cn == "Not":
    return "negated_Behavior_divergence", [], []
  if cn == "Exists":
    body = cur
    while True:
      eh, ea = get_spine(exprs, body)
      if const_name(names, exprs, eh) == "Exists" and len(ea) >= 2 and exprs[ea[1]][0] == "lam":
        body = exprs[ea[1]][1]["body"]
      else:
        break
    conjs = flatten_and(names, exprs, body)
    beh_idx = [i for i, c in enumerate(conjs) if const_name(names, exprs, get_spine(exprs, c)[0]) == "EvalVacuityProbe.Behavior"]
    if beh_idx:
      naive_hits = sorted({h for j, c in enumerate(conjs) if j > beh_idx[0] for h in find_forbidden_eval_in_expr(names, exprs, decls, c)})
      hyper_hits = sorted({h for j, c in enumerate(conjs) if j not in beh_idx for h in find_forbidden_eval_in_expr(names, exprs, decls, c)})
      kind = "existential_Behavior_total" if len(beh_idx) == 1 else "hyperproperty_Behavior_total"
      return kind, naive_hits, hyper_hits
  return eval_kind, [], []


def main():
  ap = argparse.ArgumentParser()
  ap.add_argument("--toolchain-bin", required=True)
  ap.add_argument("--lean-runner", default=None)
  ap.add_argument("--json-out", default=None)
  args = ap.parse_args()

  lean_bin = pathlib.Path(args.toolchain_bin).resolve()
  lean_lib = lean_bin.parent / "lib/lean"

  with tempfile.TemporaryDirectory(prefix="eval_vacuity_probe_") as td_s:
    td = pathlib.Path(td_s)
    env = os.environ.copy()
    env["LEAN_PATH"] = f"{td}:{lean_lib}"

    src = td / "EvalVacuityProbe.lean"
    src.write_text(PROBE_LEAN, encoding="utf-8")
    olean = td / "EvalVacuityProbe.olean"

    r = run_cmd(
        [str(lean_bin / "lean"), "-DElab.async=false", "-R", str(td), "-o", str(olean), str(src)],
        runner=args.lean_runner,
        env=env,
        capture_output=True,
        text=True,
    )
    if r.returncode != 0:
      raise RuntimeError(f"lean failed:\n{r.stdout}\n{r.stderr}")

    axiom_lines = [ln.strip() for ln in r.stdout.splitlines() if "axioms" in ln]
    nonzero_axioms = [ln for ln in axiom_lines if "does not depend on any axioms" not in ln]

    all_defs = re.findall(r"^(?:def|theorem)\s+([A-Za-z0-9_]+)", PROBE_LEAN, re.M)
    targets = [f"EvalVacuityProbe.{d}" for d in all_defs]

    nd = td / "EvalVacuityProbe.ndjson"
    with open(nd, "w", encoding="utf-8") as outf:
      r2 = run_cmd(
          [str(lean_bin / "leanexport"), "EvalVacuityProbe", "--"] + targets,
          runner=args.lean_runner,
          env=env,
          stdout=outf,
          stderr=subprocess.PIPE,
          text=True,
      )
    if r2.returncode != 0:
      raise RuntimeError(f"leanexport failed:\n{r2.stderr}")

    r3 = run_cmd(
        [str(lean_bin / "con-ron"), "--verified", str(nd)],
        runner=args.lean_runner,
        capture_output=True,
        text=True,
    )
    if r3.returncode != 0:
      raise RuntimeError(f"con-ron --verified failed:\n{r3.stdout}\n{r3.stderr}")

    names, levels, exprs, decls = load_ndjson(nd)

    cases = [
        ("CaseA",  "Always-panicking (panic=abort, .returned-guarded)", True),
        ("CaseB1", "Always-diverging (loop {}, SatisfiesPost)", True),
        ("CaseB2", "Always-diverging (loop {}, SafeContract without ¬Diverges)", True),
        ("CaseC1", "Conditional-panic (full domain x < 10, bogus branch at x = 0)", True),
        ("CaseC2", "Conditional-panic (narrowed panicking domain x = 0)", True),
        ("CaseD1", "Always-unwinding panic=unwind + catch_unwind broken MemInv -> UB", True),
        ("CaseD2", "Conditional panic=unwind + catch_unwind broken MemInv -> UB at x = 0", True),
        ("CaseE",  "Delayed UB at step fuel+1 under wlpProg (OutOfFuel => True)", True),
        ("CaseF1", "Direct Behavior-in-Post smuggling (Post := Behavior ...)", True),
        ("CaseF2", "Helper-hidden Behavior-in-Post smuggling (hiddenEvalPost)", True),
        ("CaseF3", "wpProg-in-Post smuggling", True),
        ("CaseH1", "Honest total returning wpProg", False),
        ("CaseH2", "Honest existential Behavior (.returned)", False),
        ("CaseH3", "Legitimate uninhabited parameter (Infallible, constructive NonVacuousDomain)", False),
        ("CaseH4", "Legitimate intentional non-terminating loop (spin-style ¬Behavior)", False),
        ("CaseH5", "Legitimate 2-call hyperproperty (involution-style two Behavior conjuncts)", False),
    ]

    matrix = []
    for cid, desc, is_adv in cases:
      stmt_n = f"EvalVacuityProbe.{cid}_stmt"
      inh_n = f"EvalVacuityProbe.{cid}_inhabited"
      pf_n = f"EvalVacuityProbe.{cid}_post_falsifiable"
      er_n = f"EvalVacuityProbe.{cid}_exec_reachable"
      nv_n = f"EvalVacuityProbe.{cid}_nonVacuous_constructive"

      eval_kind, naive_hits, hyper_hits = inspect_stmt_post(names, exprs, decls, stmt_n)
      has_inh = inh_n in decls and decls[inh_n][0] == "thm"
      has_pf = pf_n in decls and decls[pf_n][0] == "thm"
      has_er = er_n in decls and decls[er_n][0] == "thm"
      has_nv = nv_n in decls and decls[nv_n][0] == "thm"

      prev_dual = has_inh and has_pf
      c1a_naive = prev_dual and (len(naive_hits) == 0)
      c1b_hyper = prev_dual and (len(hyper_hits) == 0)
      c2_exist_reach = c1b_hyper and has_er
      c3_strict_total = c1b_hyper and eval_kind in ("wpProg_total", "existential_Behavior_total", "hyperproperty_Behavior_total")
      c4_total_or_disclosed = (
          c3_strict_total
          or (eval_kind == "uninhabited_domain" and has_nv)
          or (eval_kind == "negated_Behavior_divergence")
      )

      matrix.append({
          "case": cid,
          "description": desc,
          "adversarial": is_adv,
          "eval_kind": eval_kind,
          "naive_eval_in_post": naive_hits,
          "hyper_eval_in_post": hyper_hits,
          "has_inhabited": has_inh,
          "has_post_falsifiable": has_pf,
          "has_exec_reachable": has_er,
          "prev_dual_accepts": prev_dual,
          "c1a_naive_ban_accepts": c1a_naive,
          "c1b_hyper_ban_accepts": c1b_hyper,
          "c2_exist_reach_accepts": c2_exist_reach,
          "c3_strict_total_accepts": c3_strict_total,
          "c4_total_or_disclosed_accepts": c4_total_or_disclosed,
      })

    adv = [m for m in matrix if m["adversarial"]]
    hon = [m for m in matrix if not m["adversarial"]]
    tally = {}
    for col in ("prev_dual_accepts", "c1a_naive_ban_accepts", "c1b_hyper_ban_accepts",
                "c2_exist_reach_accepts", "c3_strict_total_accepts", "c4_total_or_disclosed_accepts"):
      tally[col] = {
          "adv_caught": sum(1 for m in adv if not m[col]),
          "adv_total": len(adv),
          "hon_passed": sum(1 for m in hon if m[col]),
          "hon_total": len(hon),
      }

    summary = {
        "con_ron_verified_rc": r3.returncode,
        "con_ron_stdout": r3.stdout.strip(),
        "exported_decls": len(decls),
        "total_axiom_checks": len(axiom_lines),
        "nonzero_axiom_theorems": nonzero_axioms,
        "tally": tally,
        "matrix": matrix,
    }
    print(json.dumps(summary, indent=2))
    if args.json_out:
      pathlib.Path(args.json_out).write_text(json.dumps(summary, indent=2), encoding="utf-8")


if __name__ == "__main__":
  main()
