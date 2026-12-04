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
public import Anneal.ProjFold

public section

/-!
# Regression Canaries for `Anneal.ProjFold`

Pass-1-portable (`0`-TCB) regression proofs covering:
1. The nested-projection + 4-bind recursive `Option` state pattern that
   triggers Lean 4 kernel `lazy_delta_proj_reduction` memory blowup when
   equating symbolic fuel `d + 16` against concrete fuel `16` directly.
2. Meta-first `dsimp only` folding on nested pair/record projections.
3. Profile v2 `SafeContractV2` and `SpecsV2` projection isolation where unused
   fields differ.
-/

namespace Anneal.ProjFold.Canaries

structure CanaryState where
  a : Nat
  b : Nat → Nat

@[expose] def optBind {α β : Type} (x : Option α) (f : α → Option β) :
    Option β :=
  match x with
  | none => none
  | some a => f a

@[expose] def stepBody (flag : Bool) (k₁ k₂ : Option Nat) : Option Nat :=
  optBind (if flag then some 1 else some 2) fun v₁ =>
  optBind (if v₁ == 1 then some 3 else some 4) fun v₂ =>
  optBind (if v₂ == 3 then k₁ else k₂) fun v₃ =>
  optBind (if v₃ == 0 then k₁ else k₂) fun v₄ =>
  some v₄

@[expose] def recVisit (flag : Bool) (fuel : Nat) : Option Nat :=
  @Nat.rec (fun _ => Option Nat)
    none
    (fun _ ih => stepBody flag ih ih)
    fuel

@[expose] def mkPair (flag : Bool) (fuel : Nat) : CanaryState × Unit :=
  ({ a := 0
     b := fun _ => match recVisit flag fuel with | some n => n | none => 0 },
   ())

@[expose] def getS (flag : Bool) (fuel : Nat) : CanaryState :=
  (mkPair flag fuel).1

/-- Without witness folding, `(getS flag (d + 16)).a = (getS flag 16).a`
triggers `lazy_delta_proj_reduction` across `CanaryState.b` (`recVisit` at
`d + 16` vs `16`). Witness-folding with `proj_fold_eq` reduces each side
against `0` in sub-millisecond kernel time without expanding `recVisit`. -/
theorem mre_proj_fold_witness (flag : Bool) (d : Nat) :
    (getS flag (d + 16)).a = (getS flag 16).a :=
  proj_fold_eq CanaryState.a (w := 0) rfl rfl

/-- Variant equating `(mkPair ...).1.a` directly via `proj_fst_fold_eq`
without touching `CanaryState.b` or the outer `Unit` component. -/
theorem mre_proj_fst_witness (flag : Bool) (d : Nat) :
    (mkPair flag (d + 16)).1.a = (mkPair flag 16).1.a :=
  proj_fst_fold_eq CanaryState.a (w := 0) rfl rfl

/-- Nested-projection witness folding via `proj2_fold_eq`. -/
theorem mre_proj2_witness (flag : Bool) (d : Nat) :
    CanaryState.a (Prod.fst (mkPair flag (d + 16))) =
      CanaryState.a (Prod.fst (mkPair flag 16)) :=
  proj2_fold_eq CanaryState.a Prod.fst (w := 0) rfl rfl

/-- Meta-first `dsimp only` reduces nested pair/record projections in Meta
before kernel checking instead of invoking `lazy_delta_proj_reduction`. -/
theorem mre_proj_dsimp (flag : Bool) (d : Nat) :
    (getS flag (d + 16)).a = (getS flag 16).a := by
  dsimp only [getS, mkPair]

/-- Concrete fuel comparison with symbolic outer `flag` under `dsimp only`. -/
theorem mre_proj_dsimp_concrete (flag : Bool) :
    (getS flag 16).a = 0 := by
  dsimp only [getS, mkPair]

@[expose] def contractA : Trusted.MirSemantics.SafeContractV2 :=
  { behaviorPre := fun q => q.args.length = 1
    effects := { allowAbort := false }
    postReturn := fun _ out => out.ret = .unit
    postAbort := fun _ _ => False }

@[expose] def contractB : Trusted.MirSemantics.SafeContractV2 :=
  { behaviorPre := fun _ => True
    effects := { allowAbort := false }
    postReturn := fun _ out => out.ret = .unit
    postAbort := fun _ mem => mem.allocations.length = 0 }

/-- `safeContractV2_postReturn_fold_eq` equates matching `.postReturn`
projections even when `.behaviorPre` and `.postAbort` differ. -/
theorem safeContractV2_postReturn_canary :
    contractA.postReturn = contractB.postReturn :=
  safeContractV2_postReturn_fold_eq
    (w := fun _ out => out.ret = .unit) rfl rfl

/-- `safeContractV2_post_returned` projects `.returned` outcomes directly to
`.postReturn` without comparing `.postAbort` or `.effects`. -/
theorem safeContractV2_post_returned_canary
    (q : Trusted.MirSemantics.Query) (out : Trusted.MirSemantics.Out) :
    contractA.post q (.returned out) = (out.ret = .unit) :=
  safeContractV2_post_returned contractA q out

@[expose] def specsA : Trusted.MirSemantics.SpecsV2 :=
  { safety := fun name _ => name = "ok"
    property := fun p => p.pointerWidthBits = 64 }

@[expose] def specsB : Trusted.MirSemantics.SpecsV2 :=
  { safety := fun name _ => name = "ok"
    property := fun p => p.mirProfileVersion = 2 }

/-- `specsV2_safety_fold_eq` equates `.safety` projections independently of
`.property`. -/
theorem specsV2_safety_canary :
    specsA.safety = specsB.safety :=
  specsV2_safety_fold_eq (w := fun name _ => name = "ok") rfl rfl

end Anneal.ProjFold.Canaries

end
