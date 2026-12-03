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
public import Anneal.Backend.Rules
public import Anneal.Backend.CtxFact

public section

/-!
# Four-Point SSA Value Outcome Domain (`Anneal.Backend.Core.ValOutcome`)

Defines the four-point evaluation domain `ValOutcome α` separating:
- `.ok v`: normal defined value `v`;
- `.trap code`: deterministic observable trap/abort with `TrapCode`;
- `.poison`: deferred value-level undefinedness (harmless unless observed);
- `.immediateUB`: immediate undefined behavior (arbitrary target refinement).

Provides `ValOutcome.bind`, `ValOutcome.bindStrict`, `ValOutcome.map`,
`ValOutcome.freeze`, two-polarity `ValOutcome.evalRel` reusing
`Anneal.Backend.RelKind`, monotonicity theorems (`bind_mono_safe`,
`bindStrict_mono`, `map_mono`), mechanized negative counterexamples showing why
`.poison ⊑ .ok` cannot cross trapping continuations or `freeze`, and exact
embeddings from `Anneal.Backend.PoisonOr` into `Anneal.Backend.ExecOutcome`.
-/

namespace Anneal.Backend.Core

open Anneal.InitLemmas Anneal.Backend

/-! ## 1. Deterministic Trap Codes (`TrapCode`) -/

/-- Bounded scalar trap classification for deterministic runtime aborts. -/
inductive TrapCode where
  | intDivByZero
  | intOverflow
  | shiftOverflow
  | memOutOfBounds
  | assertFail
  | userTrap (code : Nat)

/-- Flat zero-wildcard scalar tag for `TrapCode`. -/
@[expose] def TrapCode.tag : TrapCode → Nat
  | .intDivByZero => 0
  | .intOverflow => 1
  | .shiftOverflow => 2
  | .memOutOfBounds => 3
  | .assertFail => 4
  | .userTrap _ => 5

/-- Extract the numeric payload for `.userTrap`, returning `0` otherwise. -/
@[expose] def TrapCode.userCode : TrapCode → Nat
  | .intDivByZero => 0
  | .intOverflow => 0
  | .shiftOverflow => 0
  | .memOutOfBounds => 0
  | .assertFail => 0
  | .userTrap c => c

/-- Total Boolean equality on `TrapCode` via flat scalar tag comparison (`0`
`_sparseCasesOn`). -/
@[expose] def TrapCode.beq (a b : TrapCode) : Bool :=
  Nat.beq a.tag b.tag && Nat.beq a.userCode b.userCode

theorem trapCode_beq_refl (t : TrapCode) : TrapCode.beq t t = true := by
  cases t with
  | intDivByZero => rfl
  | intOverflow => rfl
  | shiftOverflow => rfl
  | memOutOfBounds => rfl
  | assertFail => rfl
  | userTrap c =>
    dsimp only [TrapCode.beq, TrapCode.tag, TrapCode.userCode]
    rw [nat_beq_refl c]
    rfl

theorem trapCode_eq_of_beq {a b : TrapCode} (h : TrapCode.beq a b = true) :
    a = b := by
  have hTag : a.tag = b.tag := nat_eq_of_beq (bool_and_left h)
  have hCode : a.userCode = b.userCode := nat_eq_of_beq (bool_and_right h)
  cases a with
  | intDivByZero =>
    cases b with
    | intDivByZero => rfl
    | intOverflow => cases hTag
    | shiftOverflow => cases hTag
    | memOutOfBounds => cases hTag
    | assertFail => cases hTag
    | userTrap _ => cases hTag
  | intOverflow =>
    cases b with
    | intDivByZero => cases hTag
    | intOverflow => rfl
    | shiftOverflow => cases hTag
    | memOutOfBounds => cases hTag
    | assertFail => cases hTag
    | userTrap _ => cases hTag
  | shiftOverflow =>
    cases b with
    | intDivByZero => cases hTag
    | intOverflow => cases hTag
    | shiftOverflow => rfl
    | memOutOfBounds => cases hTag
    | assertFail => cases hTag
    | userTrap _ => cases hTag
  | memOutOfBounds =>
    cases b with
    | intDivByZero => cases hTag
    | intOverflow => cases hTag
    | shiftOverflow => cases hTag
    | memOutOfBounds => rfl
    | assertFail => cases hTag
    | userTrap _ => cases hTag
  | assertFail =>
    cases b with
    | intDivByZero => cases hTag
    | intOverflow => cases hTag
    | shiftOverflow => cases hTag
    | memOutOfBounds => cases hTag
    | assertFail => rfl
    | userTrap _ => cases hTag
  | userTrap ca =>
    cases b with
    | intDivByZero => cases hTag
    | intOverflow => cases hTag
    | shiftOverflow => cases hTag
    | memOutOfBounds => cases hTag
    | assertFail => cases hTag
    | userTrap cb => exact congrArg TrapCode.userTrap hCode

theorem trapCode_beq_iff (a b : TrapCode) :
    TrapCode.beq a b = true ↔ a = b :=
  beq_iff_of_refl_and_eq TrapCode.beq trapCode_beq_refl
    (fun h => trapCode_eq_of_beq h) a b

/-! ## 2. Four-Point `ValOutcome` Lattice, `bind`, and `Refines` -/

/-- Four-point SSA expression and execution outcome domain:
- `.ok v`: defined value `v`;
- `.trap code`: deterministic observable abort with `TrapCode`;
- `.poison`: deferred undefined value;
- `.immediateUB`: immediate undefined behavior. -/
inductive ValOutcome (α : Type) where
  | ok (v : α)
  | trap (code : TrapCode)
  | poison
  | immediateUB

/-- Structural Boolean equality on `ValOutcome α` parameterized by `beqA`
(zero wildcards). -/
@[expose] def ValOutcome.beq {α : Type} (beqA : α → α → Bool)
    (a b : ValOutcome α) : Bool :=
  match a with
  | .ok va =>
    match b with
    | .ok vb => beqA va vb
    | .trap _ => false
    | .poison => false
    | .immediateUB => false
  | .trap ca =>
    match b with
    | .ok _ => false
    | .trap cb => TrapCode.beq ca cb
    | .poison => false
    | .immediateUB => false
  | .poison =>
    match b with
    | .ok _ => false
    | .trap _ => false
    | .poison => true
    | .immediateUB => false
  | .immediateUB =>
    match b with
    | .ok _ => false
    | .trap _ => false
    | .poison => false
    | .immediateUB => true

theorem valOutcome_beq_refl {α : Type} (beqA : α → α → Bool)
    (hRefl : ∀ x : α, beqA x x = true) (x : ValOutcome α) :
    ValOutcome.beq beqA x x = true := by
  cases x with
  | ok v => exact hRefl v
  | trap c => exact trapCode_beq_refl c
  | poison => rfl
  | immediateUB => rfl

theorem valOutcome_eq_of_beq {α : Type} (beqA : α → α → Bool)
    (hEq : ∀ {x y : α}, beqA x y = true → x = y) :
    ∀ {a b : ValOutcome α}, ValOutcome.beq beqA a b = true → a = b
  | .ok _a, .ok _b, h => congrArg ValOutcome.ok (hEq h)
  | .ok _, .trap _, h => by nomatch h
  | .ok _, .poison, h => by nomatch h
  | .ok _, .immediateUB, h => by nomatch h
  | .trap _, .ok _, h => by nomatch h
  | .trap _ca, .trap _cb, h => congrArg ValOutcome.trap (trapCode_eq_of_beq h)
  | .trap _, .poison, h => by nomatch h
  | .trap _, .immediateUB, h => by nomatch h
  | .poison, .ok _, h => by nomatch h
  | .poison, .trap _, h => by nomatch h
  | .poison, .poison, _ => rfl
  | .poison, .immediateUB, h => by nomatch h
  | .immediateUB, .ok _, h => by nomatch h
  | .immediateUB, .trap _, h => by nomatch h
  | .immediateUB, .poison, h => by nomatch h
  | .immediateUB, .immediateUB, _ => rfl

/-- `true` iff outcome carries neither `.trap` nor `.immediateUB`. -/
@[expose] def ValOutcome.isOkOrPoison {α : Type} : ValOutcome α → Bool
  | .ok _ => true
  | .poison => true
  | .trap _ => false
  | .immediateUB => false

/-- Proposition stating an outcome is `.ok _` or `.poison` (no observable trap
or immediate UB). -/
@[expose] def ValOutcome.NoTrapOrUB {α : Type} : ValOutcome α → Prop
  | .ok _ => True
  | .poison => True
  | .trap _ => False
  | .immediateUB => False

theorem valOutcome_noTrapOrUB_of_isOkOrPoison {α : Type} {x : ValOutcome α}
    (h : x.isOkOrPoison = true) : x.NoTrapOrUB := by
  cases x with
  | ok _ => exact True.intro
  | poison => exact True.intro
  | trap _ => nomatch h
  | immediateUB => nomatch h

/-- Monadic bind propagating `.trap`, `.poison`, and `.immediateUB` strictly. -/
@[expose] def ValOutcome.bind {α β : Type} (x : ValOutcome α)
    (f : α → ValOutcome β) : ValOutcome β :=
  match x with
  | .ok v => f v
  | .trap c => .trap c
  | .poison => .poison
  | .immediateUB => .immediateUB

/-- Strict observing bind: converts `.poison` into `.immediateUB` (modeling
control-flow branches, runtime guards, and trapping checks that observe their
operand). -/
@[expose] def ValOutcome.bindStrict {α β : Type} (x : ValOutcome α)
    (f : α → ValOutcome β) : ValOutcome β :=
  match x with
  | .ok v => f v
  | .trap c => .trap c
  | .poison => .immediateUB
  | .immediateUB => .immediateUB

/-- Pure value map over `ValOutcome α`. -/
@[expose] def ValOutcome.map {α β : Type} (f : α → β)
    (x : ValOutcome α) : ValOutcome β :=
  x.bind (fun a => .ok (f a))

/-- Propagate `.trap` and `.immediateUB` from a second eagerly-evaluated operand
when the first operand evaluated to `.poison`. -/
@[expose] def ValOutcome.absorbPoisonAfter {α β : Type} (y : ValOutcome β) :
    ValOutcome α :=
  match y with
  | .ok _ => .poison
  | .poison => .poison
  | .trap c => .trap c
  | .immediateUB => .immediateUB

/-- Eager trap/UB check for an already-evaluated argument whose value is not
consumed: passes `.ok _` and `.poison` through to `k`, while propagating
`.trap` and `.immediateUB`. -/
@[expose] def ValOutcome.checkEagerTrapUB {α β : Type} (u : ValOutcome α)
    (k : ValOutcome β) : ValOutcome β :=
  match u with
  | .ok _ => k
  | .poison => k
  | .trap c => .trap c
  | .immediateUB => .immediateUB

/-- Binary poison-propagating sequencing over eagerly evaluated `ValOutcome`
arguments: preserves left-to-right `.trap`/`.immediateUB` precedence while
still propagating `y`'s `.trap` or `.immediateUB` when `x = .poison`. -/
@[expose] def ValOutcome.seq2 {α β γ : Type} (x : ValOutcome α)
    (y : ValOutcome β) (f : α → β → ValOutcome γ) : ValOutcome γ :=
  match x with
  | .ok a => y.bind (fun b => f a b)
  | .trap c => .trap c
  | .immediateUB => .immediateUB
  | .poison => ValOutcome.absorbPoisonAfter y

/-- Freeze deferred `.poison` to fallback value `d`, preserving `.ok`, `.trap`,
and `.immediateUB`. -/
@[expose] def ValOutcome.freeze {α : Type} (d : α) :
    ValOutcome α → ValOutcome α
  | .ok v => .ok v
  | .poison => .ok d
  | .trap c => .trap c
  | .immediateUB => .immediateUB

theorem ValOutcome.bind_pure_left {α β : Type} (v : α)
    (f : α → ValOutcome β) : ValOutcome.bind (.ok v) f = f v :=
  rfl

theorem ValOutcome.bind_pure_right {α : Type} (x : ValOutcome α) :
    ValOutcome.bind x ValOutcome.ok = x := by
  cases x <;> rfl

theorem ValOutcome.bind_assoc {α β γ : Type} (x : ValOutcome α)
    (f : α → ValOutcome β) (g : β → ValOutcome γ) :
    ValOutcome.bind (ValOutcome.bind x f) g =
      ValOutcome.bind x (fun a => ValOutcome.bind (f a) g) := by
  cases x <;> rfl

/-- Four-point directional refinement (`src ⊑ tgt`):
- `.immediateUB` is refined by every target outcome;
- `.poison` is refined by `.poison` and `.ok _`, never `.trap` or
  `.immediateUB`;
- `.trap c` is refined only by `.trap c`;
- `.ok a` is refined only by `.ok a`. -/
@[expose] def ValOutcome.Refines {α : Type} (src tgt : ValOutcome α) : Prop :=
  match src with
  | .immediateUB => True
  | .poison =>
    match tgt with
    | .ok _ => True
    | .poison => True
    | .trap _ => False
    | .immediateUB => False
  | .trap c1 =>
    match tgt with
    | .trap c2 => c1 = c2
    | .ok _ => False
    | .poison => False
    | .immediateUB => False
  | .ok a =>
    match tgt with
    | .ok b => a = b
    | .trap _ => False
    | .poison => False
    | .immediateUB => False

/-- Two-polarity relation interpretation over `ValOutcome α` reusing
`Anneal.Backend.RelKind`. -/
@[expose] def ValOutcome.evalRel {α : Type} :
    RelKind → ValOutcome α → ValOutcome α → Prop
  | .eqExact, a, b => a = b
  | .refines, a, b => ValOutcome.Refines a b

theorem ValOutcome.refines_refl {α : Type} (x : ValOutcome α) :
    ValOutcome.Refines x x := by
  cases x with
  | ok _ => rfl
  | trap _ => rfl
  | poison => exact True.intro
  | immediateUB => exact True.intro

theorem ValOutcome.refines_trans {α : Type} {a b c : ValOutcome α}
    (h1 : ValOutcome.Refines a b) (h2 : ValOutcome.Refines b c) :
    ValOutcome.Refines a c := by
  cases a with
  | immediateUB => exact True.intro
  | poison =>
    cases b with
    | ok _ =>
      cases c with
      | ok _ => exact True.intro
      | poison => exact False.elim h2
      | trap _ => exact False.elim h2
      | immediateUB => exact False.elim h2
    | poison => exact h2
    | trap _ => exact False.elim h1
    | immediateUB => exact False.elim h1
  | trap ca =>
    cases b with
    | ok _ => exact False.elim h1
    | poison => exact False.elim h1
    | immediateUB => exact False.elim h1
    | trap cb =>
      cases c with
      | ok _ => exact False.elim h2
      | poison => exact False.elim h2
      | immediateUB => exact False.elim h2
      | trap cc => exact Eq.trans h1 h2
  | ok va =>
    cases b with
    | trap _ => exact False.elim h1
    | poison => exact False.elim h1
    | immediateUB => exact False.elim h1
    | ok vb =>
      cases c with
      | trap _ => exact False.elim h2
      | poison => exact False.elim h2
      | immediateUB => exact False.elim h2
      | ok vc => exact Eq.trans h1 h2

theorem ValOutcome.refines_antisymm {α : Type} {a b : ValOutcome α}
    (h1 : ValOutcome.Refines a b) (h2 : ValOutcome.Refines b a) : a = b := by
  cases a with
  | ok va =>
    cases b with
    | ok vb => exact congrArg ValOutcome.ok h1
    | trap _ => exact False.elim h1
    | poison => exact False.elim h1
    | immediateUB => exact False.elim h1
  | trap ca =>
    cases b with
    | ok _ => exact False.elim h1
    | trap cb => exact congrArg ValOutcome.trap h1
    | poison => exact False.elim h1
    | immediateUB => exact False.elim h1
  | poison =>
    cases b with
    | ok _ => exact False.elim h2
    | trap _ => exact False.elim h1
    | poison => rfl
    | immediateUB => exact False.elim h1
  | immediateUB =>
    cases b with
    | ok _ => exact False.elim h2
    | trap _ => exact False.elim h2
    | poison => exact False.elim h2
    | immediateUB => rfl

theorem ValOutcome.evalRel_refl {α : Type} (r : RelKind)
    (x : ValOutcome α) : ValOutcome.evalRel r x x := by
  cases r with
  | eqExact => rfl
  | refines => exact ValOutcome.refines_refl x

theorem ValOutcome.evalRel_symm {α : Type} {x y : ValOutcome α}
    (h : ValOutcome.evalRel .eqExact x y) : ValOutcome.evalRel .eqExact y x :=
  Eq.symm h

theorem ValOutcome.evalRel_upgrade {α : Type} {r1 r2 : RelKind}
    {x y : ValOutcome α} (hSat : RelKind.satisfies r1 r2 = true)
    (h : ValOutcome.evalRel r1 x y) : ValOutcome.evalRel r2 x y := by
  cases r1 with
  | eqExact =>
    cases r2 with
    | eqExact => exact h
    | refines =>
      rw [h]
      exact ValOutcome.refines_refl y
  | refines =>
    cases r2 with
    | eqExact => nomatch hSat
    | refines => exact h

theorem ValOutcome.evalRel_trans {α : Type} {r1 r2 : RelKind}
    {a b c : ValOutcome α} (h1 : ValOutcome.evalRel r1 a b)
    (h2 : ValOutcome.evalRel r2 b c) :
    ValOutcome.evalRel (RelKind.join r1 r2) a c := by
  cases r1 with
  | eqExact =>
    cases r2 with
    | eqExact => exact Eq.trans h1 h2
    | refines =>
      rw [h1]
      exact h2
  | refines =>
    cases r2 with
    | eqExact =>
      rw [← h2]
      exact h1
    | refines => exact ValOutcome.refines_trans h1 h2

/-! ## 3. Monotonicity Laws & Negative Soundness Controls -/

theorem ValOutcome.refines_of_poison_noTrapOrUB {α : Type} {y : ValOutcome α}
    (hSafe : y.NoTrapOrUB) : ValOutcome.Refines .poison y := by
  cases y with
  | ok _ => exact True.intro
  | poison => exact True.intro
  | trap _ => exact False.elim hSafe
  | immediateUB => exact False.elim hSafe

/-- `ValOutcome.bind` is unconditionally monotone under exact equality of the
prefix operand. -/
theorem ValOutcome.bind_mono_exact {α β : Type} {x1 x2 : ValOutcome α}
    {f1 f2 : α → ValOutcome β} (hx : x1 = x2)
    (hf : ∀ a, ValOutcome.Refines (f1 a) (f2 a)) :
    ValOutcome.Refines (ValOutcome.bind x1 f1) (ValOutcome.bind x2 f2) := by
  rw [hx]
  cases x2 with
  | ok v => exact hf v
  | trap _ => exact ValOutcome.refines_refl _
  | poison => exact ValOutcome.refines_refl _
  | immediateUB => exact ValOutcome.refines_refl _

/-- `ValOutcome.bind` is monotone under `.refines` whenever continuation `f2`
is trap-free and UB-free (`NoTrapOrUB (f2 a)`). -/
theorem ValOutcome.bind_mono_safe {α β : Type} {x1 x2 : ValOutcome α}
    {f1 f2 : α → ValOutcome β} (hx : ValOutcome.Refines x1 x2)
    (hf : ∀ a, ValOutcome.Refines (f1 a) (f2 a))
    (hSafe : ∀ a, (f2 a).NoTrapOrUB) :
    ValOutcome.Refines (ValOutcome.bind x1 f1) (ValOutcome.bind x2 f2) := by
  cases x1 with
  | immediateUB => exact True.intro
  | trap c =>
    cases x2 with
    | trap c2 =>
      dsimp only [ValOutcome.Refines] at hx
      rw [hx]
      exact ValOutcome.refines_refl _
    | ok _ => exact False.elim hx
    | poison => exact False.elim hx
    | immediateUB => exact False.elim hx
  | ok v =>
    cases x2 with
    | ok v2 =>
      dsimp only [ValOutcome.Refines] at hx
      rw [hx]
      exact hf v2
    | trap _ => exact False.elim hx
    | poison => exact False.elim hx
    | immediateUB => exact False.elim hx
  | poison =>
    cases x2 with
    | poison => exact True.intro
    | ok v2 => exact ValOutcome.refines_of_poison_noTrapOrUB (hSafe v2)
    | trap _ => exact False.elim hx
    | immediateUB => exact False.elim hx

/-- `ValOutcome.map` is unconditionally monotone under `ValOutcome.Refines`. -/
theorem ValOutcome.map_mono {α β : Type} (f : α → β) {x1 x2 : ValOutcome α}
    (hx : ValOutcome.Refines x1 x2) :
    ValOutcome.Refines (ValOutcome.map f x1) (ValOutcome.map f x2) :=
  ValOutcome.bind_mono_safe hx (fun _ => ValOutcome.refines_refl _)
    (fun _ => True.intro)

/-- `ValOutcome.seq2` is monotone whenever `y2` and `f2` are trap-free and
UB-free (`NoTrapOrUB`). -/
theorem ValOutcome.seq2_mono_safe {α β γ : Type}
    {x1 x2 : ValOutcome α} {y1 y2 : ValOutcome β}
    {f1 f2 : α → β → ValOutcome γ}
    (hx : ValOutcome.Refines x1 x2)
    (hy : ValOutcome.Refines y1 y2)
    (hySafe : y2.NoTrapOrUB)
    (hf : ∀ a b, ValOutcome.Refines (f1 a b) (f2 a b))
    (hSafe : ∀ a b, (f2 a b).NoTrapOrUB) :
    ValOutcome.Refines (ValOutcome.seq2 x1 y1 f1) (ValOutcome.seq2 x2 y2 f2) := by
  cases x1 with
  | immediateUB => exact True.intro
  | trap c =>
    cases x2 with
    | trap c2 =>
      dsimp only [ValOutcome.Refines] at hx
      rw [hx]
      exact ValOutcome.refines_refl _
    | ok _ => exact False.elim hx
    | poison => exact False.elim hx
    | immediateUB => exact False.elim hx
  | ok a =>
    cases x2 with
    | ok a2 =>
      dsimp only [ValOutcome.Refines] at hx
      rw [hx]
      exact ValOutcome.bind_mono_safe hy (fun b => hf a2 b) (fun b => hSafe a2 b)
    | trap _ => exact False.elim hx
    | poison => exact False.elim hx
    | immediateUB => exact False.elim hx
  | poison =>
    cases y1 with
    | immediateUB => exact True.intro
    | trap _ =>
      cases y2 with
      | ok _ => exact False.elim hy
      | poison => exact False.elim hy
      | trap _ => exact False.elim hySafe
      | immediateUB => exact False.elim hySafe
    | poison =>
      cases x2 with
      | trap _ => exact False.elim hx
      | immediateUB => exact False.elim hx
      | poison =>
        cases y2 with
        | ok _ => exact True.intro
        | poison => exact True.intro
        | trap _ => exact False.elim hySafe
        | immediateUB => exact False.elim hySafe
      | ok a2 =>
        cases y2 with
        | ok b2 => exact ValOutcome.refines_of_poison_noTrapOrUB (hSafe a2 b2)
        | poison => exact True.intro
        | trap _ => exact False.elim hySafe
        | immediateUB => exact False.elim hySafe
    | ok _ =>
      cases x2 with
      | trap _ => exact False.elim hx
      | immediateUB => exact False.elim hx
      | poison =>
        cases y2 with
        | ok _ => exact True.intro
        | poison => exact True.intro
        | trap _ => exact False.elim hySafe
        | immediateUB => exact False.elim hySafe
      | ok a2 =>
        cases y2 with
        | ok b2 => exact ValOutcome.refines_of_poison_noTrapOrUB (hSafe a2 b2)
        | poison => exact True.intro
        | trap _ => exact False.elim hySafe
        | immediateUB => exact False.elim hySafe

/-- `ValOutcome.seq2` is monotone under exact equality on the first operand
and `.refines` on the second operand when `f2` is trap-free and UB-free. -/
theorem ValOutcome.seq2_mono_of_eq_left {α β γ : Type}
    {x1 x2 : ValOutcome α} {y1 y2 : ValOutcome β}
    {f1 f2 : α → β → ValOutcome γ}
    (hx : x1 = x2)
    (hy : ValOutcome.Refines y1 y2)
    (hf : ∀ a b, ValOutcome.Refines (f1 a b) (f2 a b))
    (hSafe : ∀ a b, (f2 a b).NoTrapOrUB) :
    ValOutcome.Refines (ValOutcome.seq2 x1 y1 f1) (ValOutcome.seq2 x2 y2 f2) := by
  rw [hx]
  cases x2 with
  | ok a =>
    exact ValOutcome.bind_mono_safe hy (fun b => hf a b) (fun b => hSafe a b)
  | trap _ => exact ValOutcome.refines_refl _
  | immediateUB => exact True.intro
  | poison =>
    cases y1 with
    | immediateUB => exact True.intro
    | trap c1 =>
      cases y2 with
      | trap c2 =>
        dsimp only [ValOutcome.Refines] at hy
        rw [hy]
        exact ValOutcome.refines_refl _
      | ok _ => exact False.elim hy
      | poison => exact False.elim hy
      | immediateUB => exact False.elim hy
    | poison =>
      cases y2 with
      | ok _ => exact True.intro
      | poison => exact True.intro
      | trap _ => exact False.elim hy
      | immediateUB => exact False.elim hy
    | ok _ =>
      cases y2 with
      | ok _ => exact True.intro
      | poison => exact False.elim hy
      | trap _ => exact False.elim hy
      | immediateUB => exact False.elim hy

/-- `ValOutcome.bindStrict` is unconditionally monotone even when `f2` traps or
raises immediate UB, because `.poison` is observed eagerly as `.immediateUB`. -/
theorem ValOutcome.bindStrict_mono {α β : Type} {x1 x2 : ValOutcome α}
    {f1 f2 : α → ValOutcome β} (hx : ValOutcome.Refines x1 x2)
    (hf : ∀ a, ValOutcome.Refines (f1 a) (f2 a)) :
    ValOutcome.Refines (ValOutcome.bindStrict x1 f1)
      (ValOutcome.bindStrict x2 f2) := by
  cases x1 with
  | immediateUB => exact True.intro
  | poison => exact True.intro
  | trap c1 =>
    cases x2 with
    | trap c2 =>
      dsimp only [ValOutcome.Refines] at hx
      rw [hx]
      exact ValOutcome.refines_refl _
    | ok _ => exact False.elim hx
    | poison => exact False.elim hx
    | immediateUB => exact False.elim hx
  | ok v1 =>
    cases x2 with
    | ok v2 =>
      dsimp only [ValOutcome.Refines] at hx
      rw [hx]
      exact hf v2
    | trap _ => exact False.elim hx
    | poison => exact False.elim hx
    | immediateUB => exact False.elim hx

/-- `ValOutcome.freeze` preserves exact equality (`RelKind.eqExact`). -/
theorem ValOutcome.freeze_mono_exact {α : Type} (d : α)
    {x1 x2 : ValOutcome α} (h : x1 = x2) :
    ValOutcome.freeze d x1 = ValOutcome.freeze d x2 :=
  congrArg (ValOutcome.freeze d) h

/-- Negative control: `ValOutcome.freeze` is NOT monotone under
`ValOutcome.Refines` (`.poison ⊑ .ok 5`, yet `freeze 0 .poison = .ok 0` does
not refine `freeze 0 (.ok 5) = .ok 5`). -/
theorem ValOutcome.freeze_not_mono :
    ValOutcome.Refines (.poison : ValOutcome Nat) (.ok 5) ∧
    ¬ ValOutcome.Refines (ValOutcome.freeze 0 .poison)
        (ValOutcome.freeze 0 (.ok 5)) := by
  refine ⟨True.intro, fun h => ?_⟩
  have hEq : (0 : Nat) = 5 := h
  exact absurd hEq (by decide)

/-- Negative control: `ValOutcome.bind` does NOT preserve `Refines` across a
trapping continuation (`poison ⊑ ok 0`, yet
`bind poison (fun _ => trap _) = poison` does not refine `trap _`). -/
theorem ValOutcome.bind_not_mono_trapping :
    ValOutcome.Refines (.poison : ValOutcome Nat) (.ok 0) ∧
    ¬ ValOutcome.Refines
        (ValOutcome.bind (.poison : ValOutcome Nat)
          (fun _ => (.trap .intDivByZero : ValOutcome Nat)))
        (ValOutcome.bind (.ok 0)
          (fun _ => (.trap .intDivByZero : ValOutcome Nat))) :=
  ⟨True.intro, fun h => False.elim h⟩

/-- Negative control: deterministic traps cannot be dropped to values or changed
to distinct trap codes, while `.immediateUB` can be refined to either. -/
theorem ValOutcome.lattice_separation_controls :
    (¬ ValOutcome.Refines (.trap .intDivByZero : ValOutcome Nat) (.ok 0)) ∧
    (¬ ValOutcome.Refines (.trap .intDivByZero : ValOutcome Nat)
        (.trap .intOverflow)) ∧
    (¬ ValOutcome.Refines (.trap .intDivByZero : ValOutcome Nat) .poison) ∧
    ValOutcome.Refines (.immediateUB : ValOutcome Nat) (.trap .intDivByZero) ∧
    ValOutcome.Refines (.immediateUB : ValOutcome Nat) (.ok 0) :=
  ⟨fun h => False.elim h,
   (fun h => by cases h),
   fun h => False.elim h,
   True.intro,
   True.intro⟩

/-! ## 4. Embedding `PoisonOr` and Lifting to `ExecOutcome` -/

/-- Embed pure two-point `PoisonOr α` into four-point `ValOutcome α`. -/
@[expose] def ValOutcome.ofPoisonOr {α : Type} : PoisonOr α → ValOutcome α
  | .val v => .ok v
  | .poison => .poison

theorem ValOutcome.ofPoisonOr_noTrapOrUB {α : Type} (p : PoisonOr α) :
    (ValOutcome.ofPoisonOr p).NoTrapOrUB := by
  cases p with
  | val _ => exact True.intro
  | poison => exact True.intro

theorem ValOutcome.ofPoisonOr_refines_iff {α : Type} (a b : PoisonOr α) :
    ValOutcome.Refines (ValOutcome.ofPoisonOr a) (ValOutcome.ofPoisonOr b) ↔
      refinesPoison a b := by
  cases a with
  | poison =>
    cases b with
    | poison => exact ⟨fun _ => True.intro, fun _ => True.intro⟩
    | val _ => exact ⟨fun _ => True.intro, fun _ => True.intro⟩
  | val va =>
    cases b with
    | poison => exact ⟨fun h => False.elim h, fun h => False.elim h⟩
    | val vb => exact ⟨fun h => h, fun h => h⟩

theorem ValOutcome.ofPoisonOr_evalRel_iff {α : Type} (r : RelKind)
    (a b : PoisonOr α) :
    ValOutcome.evalRel r (ValOutcome.ofPoisonOr a) (ValOutcome.ofPoisonOr b) ↔
      Anneal.Backend.evalRel r a b := by
  cases r with
  | refines => exact ValOutcome.ofPoisonOr_refines_iff a b
  | eqExact =>
    cases a with
    | poison =>
      cases b with
      | poison => exact ⟨fun _ => rfl, fun _ => rfl⟩
      | val _ => exact ⟨(fun h => by nomatch h), (fun h => by nomatch h)⟩
    | val va =>
      cases b with
      | poison => exact ⟨(fun h => by nomatch h), (fun h => by nomatch h)⟩
      | val vb =>
        constructor
        · intro h; injection h with heq; rw [heq]; rfl
        · intro h; injection h with heq; rw [heq]; rfl

/-- Project `ValOutcome α` into `Anneal.Backend.ExecOutcome α Unit`:
- `.ok v` -> `.returned v ()`
- `.trap _` -> `.aborted ()`
- `.poison` -> `.faultUB`
- `.immediateUB` -> `.faultUB`. -/
@[expose] def ValOutcome.toExecOutcome {α : Type} (x : ValOutcome α)
    (out : ExecOutcome α Unit) : Prop :=
  match x with
  | .ok v => out = .returned v ()
  | .trap _ => out = .aborted ()
  | .poison => out = .faultUB
  | .immediateUB => out = .faultUB

theorem ValOutcome.semRefines_of_refines {Q α : Type}
    {src tgt : Q → ValOutcome α}
    (h : ∀ q, ValOutcome.Refines (src q) (tgt q)) :
    SemRefines
      (fun q out => (src q).toExecOutcome out)
      (fun q out => (tgt q).toExecOutcome out) := by
  intro q _ hNoUbSrc
  have hRef := h q
  cases hSrc : src q with
  | immediateUB =>
    exact False.elim (hNoUbSrc (by dsimp only [ValOutcome.toExecOutcome]; rw [hSrc]))
  | poison =>
    exact False.elim (hNoUbSrc (by dsimp only [ValOutcome.toExecOutcome]; rw [hSrc]))
  | trap c1 =>
    rw [hSrc] at hRef
    cases hTgt : tgt q with
    | ok _ => rw [hTgt] at hRef; exact False.elim hRef
    | poison => rw [hTgt] at hRef; exact False.elim hRef
    | immediateUB => rw [hTgt] at hRef; exact False.elim hRef
    | trap c2 =>
      refine ⟨fun hUb => ?_, fun out hOut => ?_⟩
      · dsimp only [ValOutcome.toExecOutcome] at hUb
        rw [hTgt] at hUb
        cases hUb
      · dsimp only [ValOutcome.toExecOutcome] at hOut
        rw [hTgt] at hOut
        dsimp only [ValOutcome.toExecOutcome]
        rw [hSrc]
        exact hOut
  | ok v1 =>
    rw [hSrc] at hRef
    cases hTgt : tgt q with
    | trap _ => rw [hTgt] at hRef; exact False.elim hRef
    | poison => rw [hTgt] at hRef; exact False.elim hRef
    | immediateUB => rw [hTgt] at hRef; exact False.elim hRef
    | ok v2 =>
      rw [hTgt] at hRef
      have hv : v1 = v2 := hRef
      refine ⟨fun hUb => ?_, fun out hOut => ?_⟩
      · dsimp only [ValOutcome.toExecOutcome] at hUb
        rw [hTgt] at hUb
        cases hUb
      · dsimp only [ValOutcome.toExecOutcome] at hOut
        rw [hTgt] at hOut
        dsimp only [ValOutcome.toExecOutcome]
        rw [hSrc, hv]
        exact hOut

theorem ValOutcome.semRefines_of_evalRel {Q α : Type} {r : RelKind}
    {src tgt : Q → ValOutcome α}
    (h : ∀ q, ValOutcome.evalRel r (src q) (tgt q)) :
    SemRefines
      (fun q out => (src q).toExecOutcome out)
      (fun q out => (tgt q).toExecOutcome out) :=
  ValOutcome.semRefines_of_refines (fun q =>
    ValOutcome.evalRel_upgrade (r2 := .refines) (by cases r <;> rfl) (h q))

end Anneal.Backend.Core

end
