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
public import Anneal.Hybrid

public section

/-!
# Protocol Refinement and Inductive-Invariant Upgrade Spine (`Anneal.Interop.ProtocolIR`)

Zero-TCB Pass-1 theory library defining a minimal state-machine intermediate
representation (`ProtocolMachine`), concrete trace reachability and action
habitation (`TraceReachable`, `ActionHabited`), inductive-invariant safety
transfer (`InductiveInvariant`, `inductiveCertGate` via
`Anneal.Hybrid.CertifiedGate`), and state-abstraction refinement (`Refines`).

External model checkers explore finite bounds of a `ProtocolMachine` and return
either concrete counterexample traces or candidate inductive invariants.
Concrete traces discharge `ActionHabited` directly
(`actionHabited_of_traceWitness`), and candidate invariants validated by a sound
Boolean checker upgrade through `inductiveCertGate` into universal,
kernel-checked safety proofs that transfer down to a concrete implementation via
`Refines`.
-/

namespace Anneal.Interop

/-- A state machine with initial predicate `init`, labeled transition relation
`step`, and safety invariant `inv`. -/
structure ProtocolMachine (S A : Type) where
  init : S → Prop
  step : S → A → S → Prop
  inv : S → Prop

/-- States reachable from an initial state of `m` in zero or more steps. -/
inductive Reachable {S A : Type} (m : ProtocolMachine S A) : S → Prop where
  | init {s : S} : m.init s → Reachable m s
  | step {s s' : S} {a : A} : Reachable m s → m.step s a s' → Reachable m s'

/-- A concrete trace witness from `sCur` through `(action, nextState)` steps
ending at `sFinal` (`inductive` predicate, `0` `._unsafe_rec`). -/
inductive TraceSteps {S A : Type} (m : ProtocolMachine S A) :
    S → List (A × S) → S → Prop where
  | nil {s : S} : TraceSteps m s [] s
  | cons {s sNext sFinal : S} {a : A} {rest : List (A × S)} :
      m.step s a sNext → TraceSteps m sNext rest sFinal →
      TraceSteps m s ((a, sNext) :: rest) sFinal

/-- A grounded concrete trace starting from an initial state of `m`. -/
@[expose] def TraceReachable {S A : Type} (m : ProtocolMachine S A)
    (s0 : S) (trace : List (A × S)) (sFinal : S) : Prop :=
  m.init s0 ∧ TraceSteps m s0 trace sFinal

theorem traceSteps_preserves_reachable {S A : Type} {m : ProtocolMachine S A}
    {sCur sFinal : S} {trace : List (A × S)}
    (hSteps : TraceSteps m sCur trace sFinal) (hReach : Reachable m sCur) :
    Reachable m sFinal := by
  induction hSteps with
  | nil => exact hReach
  | cons hStep _ ih => exact ih (Reachable.step hReach hStep)

/-- Every final state of a grounded concrete trace is reachable. -/
theorem traceReachable_implies_reachable {S A : Type} (m : ProtocolMachine S A)
    (s0 : S) (trace : List (A × S)) (sFinal : S)
    (hTrace : TraceReachable m s0 trace sFinal) : Reachable m sFinal :=
  traceSteps_preserves_reachable hTrace.2 (Reachable.init hTrace.1)

/-- Non-vacuity habitation witness for action `a`: some reachable state enables
a transition labeled `a`. -/
@[expose] def ActionHabited {S A : Type} (m : ProtocolMachine S A)
    (a : A) : Prop :=
  ∃ s s', Reachable m s ∧ m.step s a s'

/-- A concrete prefix trace ending in `sPre` followed by a valid `a`-step
discharges `ActionHabited m a`. -/
theorem actionHabited_of_traceWitness {S A : Type} (m : ProtocolMachine S A)
    (s0 sPre sPost : S) (prefixTrace : List (A × S)) (a : A)
    (hPrefix : TraceReachable m s0 prefixTrace sPre)
    (hStep : m.step sPre a sPost) : ActionHabited m a :=
  ⟨sPre, sPost, traceReachable_implies_reachable m s0 prefixTrace sPre hPrefix,
    hStep⟩

/-- A predicate `I` is an inductive invariant establishing `m.inv`. -/
structure InductiveInvariant {S A : Type} (m : ProtocolMachine S A)
    (I : S → Prop) : Prop where
  init_holds : ∀ s, m.init s → I s
  step_preserves : ∀ s a s', I s → m.step s a s' → I s'
  implies_inv : ∀ s, I s → m.inv s

/-- Every reachable state satisfies an inductive invariant `I`. -/
theorem inductiveInvariant_reachable {S A : Type} {m : ProtocolMachine S A}
    {I : S → Prop} (hInv : InductiveInvariant m I) {s : S}
    (hReach : Reachable m s) : I s := by
  induction hReach with
  | init hInit => exact hInv.init_holds _ hInit
  | step _ hStep ih => exact hInv.step_preserves _ _ _ ih hStep

/-- An inductive invariant establishes universal safety (`m.inv`) on every
reachable state. -/
theorem inductiveInvariant_implies_safety {S A : Type} {m : ProtocolMachine S A}
    {I : S → Prop} (hInv : InductiveInvariant m I) :
    ∀ s, Reachable m s → m.inv s :=
  fun s hReach => hInv.implies_inv s (inductiveInvariant_reachable hInv hReach)

/-- Package a sound Boolean inductive-invariant certificate checker into an
`Anneal.Hybrid.CertifiedGate`. An external model checker proposes a candidate
invariant representation `Cand` and witness `W`; the gate accepts only when
the checker verifies `InductiveInvariant m (decode cand)`, upgrading an
untrusted proposal into universal kernel-checked safety. -/
@[expose] def inductiveCertGate {S A Cand W : Type} (m : ProtocolMachine S A)
    (decode : Cand → S → Prop)
    (maxWitness : Unit → Nat) (wSize : W → Nat)
    (check : Cand → W → Bool)
    (sound : ∀ cand w, wSize w ≤ maxWitness () → check cand w = true →
      InductiveInvariant m (decode cand)) :
    Anneal.Hybrid.CertifiedGate Unit Cand W (fun _ => True)
      (fun _ _ => ∀ s, Reachable m s → m.inv s) where
  maxWitness := maxWitness
  wSize := wSize
  check := fun _ cand w => check cand w
  sound := fun _ cand w _ hSize hOk =>
    inductiveInvariant_implies_safety (sound cand w hSize hOk)

/-- Any candidate invariant accepted by `inductiveCertGate` establishes
universal safety on every reachable state of `m`. -/
theorem inductiveCertGate_sound {S A Cand W E : Type} (m : ProtocolMachine S A)
    (decode : Cand → S → Prop)
    (maxWitness : Unit → Nat) (wSize : W → Nat)
    (check : Cand → W → Bool)
    (sound : ∀ cand w, wSize w ≤ maxWitness () → check cand w = true →
      InductiveInvariant m (decode cand))
    (raw : Anneal.Hybrid.RawOutcome E Cand W) (cand : Cand)
    (hOk : Anneal.Hybrid.evalGate
      (inductiveCertGate m decode maxWitness wSize check sound) () raw =
        .ok cand) :
    ∀ s, Reachable m s → m.inv s :=
  Anneal.Hybrid.evalGate_sound
    (inductiveCertGate m decode maxWitness wSize check sound) () raw cand
    trivial hOk

/-- State-abstraction refinement from an implementation machine `impl` to a
protocol machine `proto` along projection `proj : SImpl → SProto`. -/
structure Refines {SImpl SProto A : Type}
    (impl : ProtocolMachine SImpl A) (proto : ProtocolMachine SProto A)
    (proj : SImpl → SProto) : Prop where
  init_refines : ∀ s, impl.init s → proto.init (proj s)
  step_refines : ∀ s a s', impl.step s a s' →
    proto.step (proj s) a (proj s')
  inv_lifted : ∀ s, proto.inv (proj s) → impl.inv s

/-- Refinement maps every reachable implementation state to a reachable
protocol state. -/
theorem refines_preserves_reachable {SImpl SProto A : Type}
    {impl : ProtocolMachine SImpl A} {proto : ProtocolMachine SProto A}
    {proj : SImpl → SProto} (hRef : Refines impl proto proj) {s : SImpl}
    (hReach : Reachable impl s) : Reachable proto (proj s) := by
  induction hReach with
  | init hInit => exact Reachable.init (hRef.init_refines _ hInit)
  | step _ hStep ih => exact Reachable.step ih (hRef.step_refines _ _ _ hStep)

/-- Universal safety of the protocol machine transfers down through `Refines`
to the implementation machine. -/
theorem refines_transfers_safety {SImpl SProto A : Type}
    {impl : ProtocolMachine SImpl A} {proto : ProtocolMachine SProto A}
    {proj : SImpl → SProto} (hRef : Refines impl proto proj)
    (hSafe : ∀ sp, Reachable proto sp → proto.inv sp) :
    ∀ s, Reachable impl s → impl.inv s :=
  fun s hReach => hRef.inv_lifted s
    (hSafe (proj s) (refines_preserves_reachable hRef hReach))

/-- Composing a protocol inductive invariant with an implementation refinement
yields universal safety for the implementation. -/
theorem refines_transfers_inductiveInvariant {SImpl SProto A : Type}
    {impl : ProtocolMachine SImpl A} {proto : ProtocolMachine SProto A}
    {proj : SImpl → SProto} {I : SProto → Prop}
    (hRef : Refines impl proto proj)
    (hInv : InductiveInvariant proto I) :
    ∀ s, Reachable impl s → impl.inv s :=
  refines_transfers_safety hRef (inductiveInvariant_implies_safety hInv)

/-- Refinement composes transitively across abstraction layers. -/
theorem refines_trans {S1 S2 S3 A : Type}
    {m1 : ProtocolMachine S1 A} {m2 : ProtocolMachine S2 A}
    {m3 : ProtocolMachine S3 A} {p12 : S1 → S2} {p23 : S2 → S3}
    (h12 : Refines m1 m2 p12) (h23 : Refines m2 m3 p23) :
    Refines m1 m3 (fun s => p23 (p12 s)) where
  init_refines := fun s hInit => h23.init_refines _ (h12.init_refines s hInit)
  step_refines := fun s a s' hStep =>
    h23.step_refines _ a _ (h12.step_refines s a s' hStep)
  inv_lifted := fun s hInv => h12.inv_lifted s (h23.inv_lifted _ hInv)

/-- Habitation of an action in the implementation witnesses habitation in the
refined protocol. -/
theorem refines_preserves_actionHabited {SImpl SProto A : Type}
    {impl : ProtocolMachine SImpl A} {proto : ProtocolMachine SProto A}
    {proj : SImpl → SProto} (hRef : Refines impl proto proj) {a : A}
    (hHab : ActionHabited impl a) : ActionHabited proto a := by
  cases hHab with
  | intro s h1 =>
    cases h1 with
    | intro s' h2 =>
      exact ⟨proj s, proj s', refines_preserves_reachable hRef h2.1,
        hRef.step_refines s a s' h2.2⟩

end Anneal.Interop
