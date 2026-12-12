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
public import Init.SimpLemmas
public import Init.Data.Nat.Basic
public import Init.Data.List.Basic
public import Init.Control.Except
public import Trusted.Framework
public import Trusted.MirAst
public import Trusted.MirModel
public import Trusted.MirSemantics
public import Trusted.Concurrency
public import Anneal.WeakMem.MirWpBridge
public import Anneal.WeakMem.ConcurrentClientCanaries

public section

namespace Anneal.WeakMem.ConcurrentClientProofs

open Trusted.MirAst Trusted.MirSemantics Trusted.Concurrency
open Trusted.Framework
open Anneal.WeakMem.MirWpBridge
open Anneal.WeakMem.ConcurrentClientCanaries

/-!
# Positive `ConcurrentClientClaim` Proofs
(`Anneal.WeakMem.ConcurrentClientProofs`)

A symbolic step bridge from `tryConcStepV2` to `ConcurrentClientClaim`, and
the positive claims and symbolic step lemmas it currently reaches for the
primitive models of `Anneal.WeakMem.ConcurrentClientCanaries`.

## What this module proves

1. **Step bridge (sections 1 and 2).** `concWellFormedFromV2_of_tryInv` turns
   a state invariant that is preserved by every accepted `tryConcStepV2`
   choice, and that keeps every `.active` thread enabled, into
   `ConcWellFormedFromV2`. The fail-closed stuck-thread fault of `ConcStepV2`
   is discharged inside the rule. `ThRow` and `SymRow2` state the invariant
   step per thread, and quantify over every message index, timestamp
   interval, and spurious-failure flag of an `.atomicSelect` choice.
   `pinned_claim` turns `ConcWellFormedFromV2` of the pinned entry into
   `ConcurrentClientClaim`. `gridState` names the states of a two-thread
   harness by the number of steps each thread has taken, so an invariant is
   a set of states and not a set of traces.
2. **Lock acquisition for every timestamp (section 3).** On the real
   `lockProg ordAcquire` from the unlocked state,
   `lock_first_acquire_0` and `lock_first_acquire_1` prove that every enabled
   `compare_exchange` choice of the first thread succeeds with a timestamp
   `.pos (.right q)`, and `lock_second_acquire_excluded_01` and
   `lock_second_acquire_excluded_10` prove that, for every such `q` and every
   message, timestamp, and spurious-failure choice, the other thread's
   `compare_exchange` can only fail.
3. **Positive claims on restricted entries (sections 4 and 5).**
   `onceReady_claim` and `lockHeld_claim` are `ConcurrentClientClaim` proofs
   for the unmodified `onceProg ordRelease` and `lockProg ordAcquire`
   programs over every interleaving and every message, timestamp, and
   spurious-failure choice. Their preconditions pin an initial atomic word
   on which no thread writes the word: the once cell is already initialized
   (`2`), and the lock is already held (`1`).
4. **Symbolic forward rewriting (sections 6 and 7).** Kernel reduction of
   an `ORC11` primitive stops at a comparison of two symbolic timestamps,
   such as `PosDyadic.lt q₁ q₂`. `applyAtomicRmwOrc11_eq_fwd`,
   `applyAtomicStoreOrc11_eq_fwd`, `applyAtomicLoadOrc11_eq_fwd`,
   `applyAtomicCasOrc11_eq_fwd_succ`, and `applyAtomicCasOrc11_eq_fwd_fail`
   rewrite a non-`SeqCst` primitive, under explicit `DenseTime` order
   hypotheses, to a guard-free forward form (`applyAtomicRmwFwd`,
   `applyAtomicStoreFwd`, `applyAtomicLoadFwd`, `applyAtomicCasFwd`) that
   reduces for symbolic timestamps. `applyAtomicRmwOrc11_none_of_not_lt`
   and `applyAtomicLoadOrc11_none_of_not_le` cover refuted hypotheses, and
   the `applyAtomic*Gated_eq_orc11` lemmas remove the fail-closed `SeqCst`
   gate. The compare-exchange lemmas cover a `Relaxed` failure ordering.
5. **Second `fetch_sub` for every timestamp pair (section 8).** On the real
   `arcProg arcFenceTerm`, after both threads read the payload and thread
   `0` decrements at any timestamp `.pos (.right q₁)`,
   `arc_second_decrement_all` shows that every enabled `fetch_sub` choice
   of thread `1` reads the message of thread `0` and steps to
   `arcDec2 q₁ q₂` for a `q₂` above `q₁`. This is a `tryConcStepV2` step
   with two symbolic timestamps. `arc_tail_branch`, `arc_tail_fence`,
   `arc_tail_write`, `arc_tail_return`, and `arc_tail_branch0` take the
   next five steps of one schedule from `arcDec2 q₁ q₂`, for every `q₁`
   and `q₂`: thread `1` branches, runs `fence(Acquire)`, writes the
   payload, and returns, and thread `0` branches. In particular the final
   payload write of the last decrementer is a `.step`. `arcDec2_eq_skel`
   confines the timestamps of `arcDec2 q₁ q₂` to the views of its threads
   and the shadow metadata of the atomic word (`skelState`).

## What this module does not prove

- **No positive `ConcurrentClientClaim` for `lockClient ordAcquire`,
  `onceClient ordRelease`, or `arcClient arcFenceTerm`** (the entries of
  `ConcurrentClientCanaries` in which the atomic word is written). Those
  claims remain open. The two claims proved here never execute a
  successful `compare_exchange`, `store`, or `fetch_sub`.
- Section 8 covers one order of the two decrements (thread `0` first, with
  both payload reads before the first decrement) and five steps of one
  schedule after the second decrement. It does not check the last step of
  that schedule (the return of thread `0`), and it does not enumerate the
  other interleavings, so it is not an all-interleaving result for
  `arcProg arcFenceTerm`.
- The forward rewriting lemmas are stated per primitive. Only the RMW
  lemmas are applied to a program step in this module (`fetch_sub`, through
  `arcRmwTry`); the store, load, and compare-exchange lemmas are not yet
  connected to `tryConcStepV2`.
- A `gridState` invariant compares states reached by different
  interleavings, and that comparison is checked by reduction of both
  states. Its cost grows with the number of steps taken.
- Reduction of a step from a state with a symbolic timestamp repeats the
  reduction of that state at every use, because Lean caches `whnf` results
  for closed terms only. `skelState` restores sharing for the components
  that do not depend on the timestamps. With it, a chain of five steps
  from `arcDec2 q₁ q₂` checks under the default `maxHeartbeats`; the sixth
  step, and a second `skelState` equation three steps later, do not.
- Every client has exactly two threads and a precondition pinned to one
  caller memory and one argument list (`pinnedSpec`).
-/

/-! ## 1. `tryConcStepV2` Invariant Bridge -/

/-- Invariant rule for `ConcWellFormedFromV2` at the `tryConcStepV2` level.
`hStep` covers every accepted scheduler choice, including every message
index, timestamp interval, and spurious-failure flag of `.atomicSelect`,
and `hEn` rules out the fail-closed stuck-thread fault. -/
theorem concWellFormedFromV2_of_tryInv {p : Program} {s₀ : ConcurrentState}
    (Inv : ConcurrentState → Prop) (hInit : Inv s₀)
    (hStep : ∀ (s : ConcurrentState) (c : ConcChoice)
      (r : StepResult ConcurrentState TerminalOut), Inv s →
      tryConcStepV2 p s c = some r → ∃ s', r = .step s' ∧ Inv s')
    (hEn : ∀ (s : ConcurrentState) (tid : ThreadId) (th : ConcThreadState),
      Inv s → listGet? s.threads tid = some th → th.status = .active →
      HasEnabledConcAction (tryConcStepV2 p) s tid) :
    ConcWellFormedFromV2 p s₀ :=
  fun s hReach _ =>
    have hInv : Inv s :=
      concReachesCore_invariant Inv hInit
        (fun s1 _ h1 hst =>
          let ⟨c, hc⟩ := concStepCore_elim hst
          match hc with
          | .inl hTry =>
            let ⟨_, hr, hI⟩ := hStep s1 c _ h1 hTry
            Eq.subst (motive := Inv) (StepResult.step.inj hr).symm hI
          | .inr hStuck => nomatch hStuck.1)
        s hReach
    concStepCore_no_fault_of_invariant
      (fun c hc =>
        let ⟨_, hr, _⟩ := hStep s c _ hInv hc
        nomatch hr)
      (fun tid th hget hact => hEn s tid th hInv hget hact)

/-- Introduction rule for `ConcurrentClientClaim` of a `pinnedSpec` client:
the pinned entry resolves, is admitted, is valid, and its initial state is
safe on every prefix. -/
theorem pinned_claim (prog : Program) (entry : ThreadId → DefId)
    (cm : CallerMemory) (argss : List (List Val))
    (entries : List ConcThreadEntry) (s₀ : ConcurrentState)
    (hvalid : ValidConcurrentEntryArgsV2 prog
      (pinnedHarness entry cm argss) cm argss)
    (hres : resolveConcEntries prog entry 0 argss = some entries)
    (hadm : concEntriesAdmittedV2 prog entries = true)
    (hinit : initConcStateV2 cm entries = .ok s₀)
    (hwf : ConcWellFormedFromV2 prog s₀) :
    ConcurrentClientClaim ⟨prog, pinnedSpec entry cm argss concGaps⟩ :=
  ⟨⟨rfl, List.Mem.head _⟩, rfl,
    fun _ _ cm' argss' _ hpre => by
      have hp : cm' = cm ∧ argss' = argss := hpre
      cases hp with
      | intro h1 h2 =>
        subst h1; subst h2
        exact ⟨entries, hres, hadm, fun _ => ⟨s₀, hinit, hwf⟩⟩,
    ⟨2, Nat.le_refl 2, cm, argss, hvalid, rfl, rfl⟩⟩

/-! ## 2. Symbolic Per-Thread Rows and Two-Thread Grids -/

/-- Symbolic transition row of thread `tid` at `s`: every accepted action,
for every message index, timestamp interval, and spurious-failure flag,
steps to a state in `Succ`, and the thread is enabled or not `.active`. -/
structure ThRow (p : Program) (s : ConcurrentState) (tid : ThreadId)
    (Succ : ConcurrentState → Prop) : Prop where
  elim : ∀ (a : ConcThreadAction)
    (r : StepResult ConcurrentState TerminalOut),
    tryConcStepV2 p s ⟨tid, a⟩ = some r → ∃ s', r = .step s' ∧ Succ s'
  en : HasEnabledConcAction (tryConcStepV2 p) s tid ∨
    threadActiveB s tid = false

/-- A choice that evaluates to `none` is not accepted. -/
theorem none_ne_some {α : Type} {x : Option α} {r : α} (h : x = some r)
    (e : x = none) : False :=
  nomatch e.symm.trans h

/-- A choice that evaluates to `.step s'` yields no other result. -/
theorem eq_step_of_try {x : Option (StepResult ConcurrentState TerminalOut)}
    {r : StepResult ConcurrentState TerminalOut} {s' : ConcurrentState}
    (h : x = some r) (e : x = some (.step s')) : r = .step s' :=
  (Option.some.inj (e.symm.trans h)).symm

/-- Row of a thread at a non-atomic program point. -/
theorem ThRow.normal {p : Program} {s : ConcurrentState} {tid : ThreadId}
    {Succ : ConcurrentState → Prop} {s' : ConcurrentState}
    (hn : tryConcStepV2 p s ⟨tid, .stepNormal⟩ = some (.step s'))
    (ha : ∀ (m : Nat) (f t : DenseTime) (b : Bool),
      tryConcStepV2 p s ⟨tid, .atomicSelect m f t b⟩ = none)
    (hs : Succ s') : ThRow p s tid Succ :=
  ⟨fun a _ h =>
      match a, h with
      | .stepNormal, h => ⟨s', eq_step_of_try h hn, hs⟩
      | .atomicSelect m f t b, h => (none_ne_some h (ha m f t b)).elim,
    Or.inl ⟨.stepNormal, by rw [hn]; rfl⟩⟩

/-- Row of a thread that is not `.active`. -/
theorem ThRow.done {p : Program} {s : ConcurrentState} {tid : ThreadId}
    {Succ : ConcurrentState → Prop}
    (hn : tryConcStepV2 p s ⟨tid, .stepNormal⟩ = none)
    (ha : ∀ (m : Nat) (f t : DenseTime) (b : Bool),
      tryConcStepV2 p s ⟨tid, .atomicSelect m f t b⟩ = none)
    (hf : threadActiveB s tid = false) : ThRow p s tid Succ :=
  ⟨fun a _ h =>
      match a, h with
      | .stepNormal, h => (none_ne_some h hn).elim
      | .atomicSelect m f t b, h => (none_ne_some h (ha m f t b)).elim,
    Or.inr hf⟩

/-- Row of a thread at an atomic access whose pool holds one message: the
access reads message `0` and steps to `s'` for every timestamp interval and
spurious-failure flag, and no other message index is enabled. -/
theorem ThRow.select0 {p : Program} {s : ConcurrentState} {tid : ThreadId}
    {Succ : ConcurrentState → Prop} {s' : ConcurrentState}
    (hn : tryConcStepV2 p s ⟨tid, .stepNormal⟩ = none)
    (h0 : ∀ (f t : DenseTime) (b : Bool),
      tryConcStepV2 p s ⟨tid, .atomicSelect 0 f t b⟩ = some (.step s'))
    (hS : ∀ (m : Nat) (f t : DenseTime) (b : Bool),
      tryConcStepV2 p s ⟨tid, .atomicSelect (m + 1) f t b⟩ = none)
    (hs : Succ s') : ThRow p s tid Succ :=
  ⟨fun a _ h =>
      match a, h with
      | .stepNormal, h => (none_ne_some h hn).elim
      | .atomicSelect 0 f t b, h => ⟨s', eq_step_of_try h (h0 f t b), hs⟩
      | .atomicSelect (m + 1) f t b, h =>
        (none_ne_some h (hS m f t b)).elim,
    Or.inl ⟨.atomicSelect 0 .bot .bot false, by rw [h0]; rfl⟩⟩

/-- Row of a thread at a strong `compare_exchange` whose pool holds one
message that does not match: reading message `0` fails the exchange and
steps to `s'` for every timestamp interval, a spurious failure is not
enabled, and no other message index is enabled. -/
theorem ThRow.casFail0 {p : Program} {s : ConcurrentState} {tid : ThreadId}
    {Succ : ConcurrentState → Prop} {s' : ConcurrentState}
    (hn : tryConcStepV2 p s ⟨tid, .stepNormal⟩ = none)
    (h0 : ∀ (f t : DenseTime),
      tryConcStepV2 p s ⟨tid, .atomicSelect 0 f t false⟩ =
        some (.step s'))
    (hT : ∀ (m : Nat) (f t : DenseTime),
      tryConcStepV2 p s ⟨tid, .atomicSelect m f t true⟩ = none)
    (hS : ∀ (m : Nat) (f t : DenseTime),
      tryConcStepV2 p s ⟨tid, .atomicSelect (m + 1) f t false⟩ = none)
    (hs : Succ s') : ThRow p s tid Succ :=
  ⟨fun a _ h =>
      match a, h with
      | .stepNormal, h => (none_ne_some h hn).elim
      | .atomicSelect 0 f t false, h =>
        ⟨s', eq_step_of_try h (h0 f t), hs⟩
      | .atomicSelect (m + 1) f t false, h =>
        (none_ne_some h (hS m f t)).elim
      | .atomicSelect m f t true, h => (none_ne_some h (hT m f t)).elim,
    Or.inl ⟨.atomicSelect 0 .bot .bot false, by rw [h0]; rfl⟩⟩

/-- Symbolic transition table row of a two-thread state `s`: a `ThRow` for
threads `0` and `1`, and no thread with an id `≥ 2`. -/
structure SymRow2 (p : Program) (s : ConcurrentState)
    (Succ : ConcurrentState → Prop) : Prop where
  t0 : ThRow p s 0 Succ
  t1 : ThRow p s 1 Succ
  big : ∀ (n : Nat) (a : ConcThreadAction),
    tryConcStepV2 p s ⟨n + 2, a⟩ = none
  bigA : ∀ n : Nat, threadActiveB s (n + 2) = false

theorem SymRow2.try_elim {p : Program} {s : ConcurrentState}
    {Succ : ConcurrentState → Prop} (row : SymRow2 p s Succ) :
    ∀ (c : ConcChoice) (r : StepResult ConcurrentState TerminalOut),
      tryConcStepV2 p s c = some r → ∃ s', r = .step s' ∧ Succ s'
  | ⟨0, a⟩, r, h => row.t0.elim a r h
  | ⟨1, a⟩, r, h => row.t1.elim a r h
  | ⟨n + 2, a⟩, _, h => (none_ne_some h (row.big n a)).elim

theorem SymRow2.enabled {p : Program} {s : ConcurrentState}
    {Succ : ConcurrentState → Prop} (row : SymRow2 p s Succ) :
    ∀ (tid : ThreadId) (th : ConcThreadState),
      listGet? s.threads tid = some th → th.status = .active →
      HasEnabledConcAction (tryConcStepV2 p) s tid
  | 0, _, hget, hact =>
    match row.t0.en with
    | .inl he => he
    | .inr hf => nomatch hf.symm.trans (threadActiveB_of_active hget hact)
  | 1, _, hget, hact =>
    match row.t1.en with
    | .inl he => he
    | .inr hf => nomatch hf.symm.trans (threadActiveB_of_active hget hact)
  | n + 2, _, hget, hact =>
    nomatch (row.bigA n).symm.trans (threadActiveB_of_active hget hact)

/-- All-prefix safety from `s₀`, over every interleaving and every message,
timestamp, and spurious-failure choice, of a two-thread harness whose
invariant states all have a `SymRow2` back into the invariant. -/
theorem wellFormed_of_symRows {p : Program} {s₀ : ConcurrentState}
    (Inv : ConcurrentState → Prop) (hInit : Inv s₀)
    (hRow : ∀ s : ConcurrentState, Inv s → SymRow2 p s Inv) :
    ConcWellFormedFromV2 p s₀ :=
  concWellFormedFromV2_of_tryInv Inv hInit
    (fun s c r hI h => (hRow s hI).try_elim c r h)
    (fun s tid th hI hget hact => (hRow s hI).enabled tid th hget hact)

/-- Replay `cs` from `s` with `nextOf` (a choice that does not take a
`.step` leaves the state unchanged). -/
@[expose] noncomputable def runChoices (p : Program) :
    List ConcChoice → ConcurrentState → ConcurrentState
  | [], s => s
  | c :: cs, s => runChoices p cs (nextOf p s c)

/-- The first `n` elements of a list, by structural recursion on the
list. -/
@[expose] def takeL {α : Type} : List α → Nat → List α
  | [], _ => []
  | _ :: _, 0 => []
  | a :: as, n + 1 => a :: takeL as n

/-- State of a two-thread harness after thread `0` has taken the first `i`
choices of `sc0` and thread `1` the first `j` choices of `sc1`, replayed
with thread `0` first. The index of a state is the per-thread step count,
not the interleaving that reached it. -/
@[expose] noncomputable def gridState (p : Program) (s₀ : ConcurrentState)
    (sc0 sc1 : List ConcChoice) (i j : Nat) : ConcurrentState :=
  runChoices p (takeL sc1 j) (runChoices p (takeL sc0 i) s₀)

/-- A timestamp above `tsA`, the timestamp of the seeded initial message of
an atomic word, is `.pos (.right q)`. Comparisons of `tsA` with such a
timestamp reduce for a symbolic `q`. -/
theorem denseLt_tsA_inv :
    ∀ t : DenseTime, DenseTime.lt tsA t = true →
      ∃ q : PosDyadic, t = .pos (.right q)
  | .bot, h => nomatch (h : false = true)
  | .pos .mid, h => nomatch (h : false = true)
  | .pos (.left _), h => nomatch (h : false = true)
  | .pos (.right q), _ => ⟨q, rfl⟩

/-! ## 3. `RawSpinLock`: Acquisition for Every Timestamp -/

/-- State after thread `x` wins the `compare_exchange` of
`lockProg ordAcquire` from the unlocked state by writing the lock message
`(tsA, .pos (.right q)]`. -/
@[expose] noncomputable def lockWon (x : Nat) (q : PosDyadic) :
    ConcurrentState :=
  nextOf (lockProg ordAcquire) (lockS0 ordAcquire)
    (sel x 0 .bot (.pos (.right q)))

/-- State after thread `y` then fails its `compare_exchange` by reading the
lock message of thread `x`. -/
@[expose] noncomputable def lockLost (x y : Nat) (q : PosDyadic) :
    ConcurrentState :=
  nextOf (lockProg ordAcquire) (lockWon x q) (sel y 1 .bot .bot)

/-- From the unlocked state, every enabled `compare_exchange` choice of
thread `0` (every message index, timestamp interval, and spurious-failure
flag) takes the lock with a timestamp `.pos (.right q)`. -/
theorem lock_first_acquire_0 :
    ∀ (m : Nat) (f t : DenseTime) (b : Bool)
      (r : StepResult ConcurrentState TerminalOut),
      tryConcStepV2 (lockProg ordAcquire) (lockS0 ordAcquire)
        ⟨0, .atomicSelect m f t b⟩ = some r →
      ∃ q : PosDyadic, r = .step (lockWon 0 q)
  | 0, _, .pos (.right q), false, _, h => ⟨q, eq_step_of_try h rfl⟩
  | 0, _, .bot, false, _, h => (none_ne_some h rfl).elim
  | 0, _, .pos .mid, false, _, h => (none_ne_some h rfl).elim
  | 0, _, .pos (.left _), false, _, h => (none_ne_some h rfl).elim
  | _ + 1, _, _, false, _, h => (none_ne_some h rfl).elim
  | _, _, _, true, _, h => (none_ne_some h rfl).elim

/-- Mutual exclusion of the `Acquire` `compare_exchange` for every
timestamp: after thread `0` takes the lock with any timestamp
`.pos (.right q)`, every enabled `compare_exchange` choice of thread `1`
(every message index, timestamp interval, and spurious-failure flag) reads
the lock message of thread `0` and fails. No choice of thread `1`
re-reads the initial unlocked message and succeeds, because its write
interval would overlap `(tsA, .pos (.right q)]`. -/
theorem lock_second_acquire_excluded_01 (q : PosDyadic) :
    ∀ (m : Nat) (f t : DenseTime) (b : Bool)
      (r : StepResult ConcurrentState TerminalOut),
      tryConcStepV2 (lockProg ordAcquire) (lockWon 0 q)
        ⟨1, .atomicSelect m f t b⟩ = some r →
      r = .step (lockLost 0 1 q)
  | 0, _, .bot, false, _, h => (none_ne_some h rfl).elim
  | 0, _, .pos .mid, false, _, h => (none_ne_some h rfl).elim
  | 0, _, .pos (.left _), false, _, h => (none_ne_some h rfl).elim
  | 0, _, .pos (.right _), false, _, h => (none_ne_some h rfl).elim
  | 1, _, _, false, _, h => eq_step_of_try h rfl
  | _ + 2, _, _, false, _, h => (none_ne_some h rfl).elim
  | _, _, _, true, _, h => (none_ne_some h rfl).elim

/-- From the unlocked state, every enabled `compare_exchange` choice of
thread `1` (every message index, timestamp interval, and spurious-failure
flag) takes the lock with a timestamp `.pos (.right q)`. -/
theorem lock_first_acquire_1 :
    ∀ (m : Nat) (f t : DenseTime) (b : Bool)
      (r : StepResult ConcurrentState TerminalOut),
      tryConcStepV2 (lockProg ordAcquire) (lockS0 ordAcquire)
        ⟨1, .atomicSelect m f t b⟩ = some r →
      ∃ q : PosDyadic, r = .step (lockWon 1 q)
  | 0, _, .pos (.right q), false, _, h => ⟨q, eq_step_of_try h rfl⟩
  | 0, _, .bot, false, _, h => (none_ne_some h rfl).elim
  | 0, _, .pos .mid, false, _, h => (none_ne_some h rfl).elim
  | 0, _, .pos (.left _), false, _, h => (none_ne_some h rfl).elim
  | _ + 1, _, _, false, _, h => (none_ne_some h rfl).elim
  | _, _, _, true, _, h => (none_ne_some h rfl).elim

/-- Mutual exclusion of the `Acquire` `compare_exchange` for every
timestamp: after thread `1` takes the lock with any timestamp
`.pos (.right q)`, every enabled `compare_exchange` choice of thread `0`
(every message index, timestamp interval, and spurious-failure flag) reads
the lock message of thread `1` and fails. No choice of thread `0`
re-reads the initial unlocked message and succeeds, because its write
interval would overlap `(tsA, .pos (.right q)]`. -/
theorem lock_second_acquire_excluded_10 (q : PosDyadic) :
    ∀ (m : Nat) (f t : DenseTime) (b : Bool)
      (r : StepResult ConcurrentState TerminalOut),
      tryConcStepV2 (lockProg ordAcquire) (lockWon 1 q)
        ⟨0, .atomicSelect m f t b⟩ = some r →
      r = .step (lockLost 1 0 q)
  | 0, _, .bot, false, _, h => (none_ne_some h rfl).elim
  | 0, _, .pos .mid, false, _, h => (none_ne_some h rfl).elim
  | 0, _, .pos (.left _), false, _, h => (none_ne_some h rfl).elim
  | 0, _, .pos (.right _), false, _, h => (none_ne_some h rfl).elim
  | 1, _, _, false, _, h => eq_step_of_try h rfl
  | _ + 2, _, _, false, _, h => (none_ne_some h rfl).elim
  | _, _, _, true, _, h => (none_ne_some h rfl).elim

/-! ## 4. `AtomicOnceU64`: Already-Initialized Fast Path -/

/-- Initial state of the two-thread `onceProg ordRelease` harness whose
state word already holds `2` (initialized). -/
@[expose] noncomputable def onceReadyS0 : ConcurrentState :=
  initOr emptyConcState (syncCm 2) (onceEntries ordRelease)

/-- Canonical scheduler choices of thread `tid`, in program order. -/
@[expose] def onceReadyScript (tid : Nat) : List ConcChoice :=
  [sel tid 0 .bot .bot, ⟨tid, .stepNormal⟩, ⟨tid, .stepNormal⟩,
    ⟨tid, .stepNormal⟩, ⟨tid, .stepNormal⟩]

/-- State after thread `0` has taken its first `i` steps and thread `1`
its first `j` steps (each thread takes 5 steps in total). -/
@[expose] noncomputable def onceReadyG (i j : Nat) : ConcurrentState :=
  gridState (onceProg ordRelease) onceReadyS0 (onceReadyScript 0)
    (onceReadyScript 1) i j

@[expose] def OnceReadyInv (s : ConcurrentState) : Prop :=
  ∃ i j : Nat, Nat.ble i 5 = true ∧ Nat.ble j 5 = true ∧
    s = onceReadyG i j

theorem onceReady_row_0_0 :
    SymRow2 (onceProg ordRelease) (onceReadyG 0 0)
      OnceReadyInv :=
  ⟨ThRow.select0 (s' := onceReadyG 1 0) rfl
      (fun _ _ _ => rfl) (fun _ _ _ _ => rfl)
      ⟨1, 0, rfl, rfl, rfl⟩,
    ThRow.select0 (s' := onceReadyG 0 1) rfl
      (fun _ _ _ => rfl) (fun _ _ _ _ => rfl)
      ⟨0, 1, rfl, rfl, rfl⟩,
    fun _ _ => rfl, fun _ => rfl⟩

theorem onceReady_row_0_1 :
    SymRow2 (onceProg ordRelease) (onceReadyG 0 1)
      OnceReadyInv :=
  ⟨ThRow.select0 (s' := onceReadyG 1 1) rfl
      (fun _ _ _ => rfl) (fun _ _ _ _ => rfl)
      ⟨1, 1, rfl, rfl, rfl⟩,
    ThRow.normal (s' := onceReadyG 0 2) rfl
      (fun _ _ _ _ => rfl) ⟨0, 2, rfl, rfl, rfl⟩,
    fun _ _ => rfl, fun _ => rfl⟩

theorem onceReady_row_0_2 :
    SymRow2 (onceProg ordRelease) (onceReadyG 0 2)
      OnceReadyInv :=
  ⟨ThRow.select0 (s' := onceReadyG 1 2) rfl
      (fun _ _ _ => rfl) (fun _ _ _ _ => rfl)
      ⟨1, 2, rfl, rfl, rfl⟩,
    ThRow.normal (s' := onceReadyG 0 3) rfl
      (fun _ _ _ _ => rfl) ⟨0, 3, rfl, rfl, rfl⟩,
    fun _ _ => rfl, fun _ => rfl⟩

theorem onceReady_row_0_3 :
    SymRow2 (onceProg ordRelease) (onceReadyG 0 3)
      OnceReadyInv :=
  ⟨ThRow.select0 (s' := onceReadyG 1 3) rfl
      (fun _ _ _ => rfl) (fun _ _ _ _ => rfl)
      ⟨1, 3, rfl, rfl, rfl⟩,
    ThRow.normal (s' := onceReadyG 0 4) rfl
      (fun _ _ _ _ => rfl) ⟨0, 4, rfl, rfl, rfl⟩,
    fun _ _ => rfl, fun _ => rfl⟩

theorem onceReady_row_0_4 :
    SymRow2 (onceProg ordRelease) (onceReadyG 0 4)
      OnceReadyInv :=
  ⟨ThRow.select0 (s' := onceReadyG 1 4) rfl
      (fun _ _ _ => rfl) (fun _ _ _ _ => rfl)
      ⟨1, 4, rfl, rfl, rfl⟩,
    ThRow.normal (s' := onceReadyG 0 5) rfl
      (fun _ _ _ _ => rfl) ⟨0, 5, rfl, rfl, rfl⟩,
    fun _ _ => rfl, fun _ => rfl⟩

theorem onceReady_row_0_5_t0 :
    ThRow (onceProg ordRelease) (onceReadyG 0 5) 0
      OnceReadyInv :=
  ThRow.select0 (s' := onceReadyG 1 5) rfl
      (fun _ _ _ => rfl) (fun _ _ _ _ => rfl)
      ⟨1, 5, rfl, rfl, rfl⟩

theorem onceReady_row_0_5_t1 :
    ThRow (onceProg ordRelease) (onceReadyG 0 5) 1
      OnceReadyInv :=
  ThRow.done rfl (fun _ _ _ _ => rfl) rfl

theorem onceReady_row_0_5 :
    SymRow2 (onceProg ordRelease) (onceReadyG 0 5)
      OnceReadyInv :=
  ⟨onceReady_row_0_5_t0, onceReady_row_0_5_t1,
    fun _ _ => rfl, fun _ => rfl⟩

theorem onceReady_row_1_0 :
    SymRow2 (onceProg ordRelease) (onceReadyG 1 0)
      OnceReadyInv :=
  ⟨ThRow.normal (s' := onceReadyG 2 0) rfl
      (fun _ _ _ _ => rfl) ⟨2, 0, rfl, rfl, rfl⟩,
    ThRow.select0 (s' := onceReadyG 1 1) rfl
      (fun _ _ _ => rfl) (fun _ _ _ _ => rfl)
      ⟨1, 1, rfl, rfl, rfl⟩,
    fun _ _ => rfl, fun _ => rfl⟩

theorem onceReady_row_1_1 :
    SymRow2 (onceProg ordRelease) (onceReadyG 1 1)
      OnceReadyInv :=
  ⟨ThRow.normal (s' := onceReadyG 2 1) rfl
      (fun _ _ _ _ => rfl) ⟨2, 1, rfl, rfl, rfl⟩,
    ThRow.normal (s' := onceReadyG 1 2) rfl
      (fun _ _ _ _ => rfl) ⟨1, 2, rfl, rfl, rfl⟩,
    fun _ _ => rfl, fun _ => rfl⟩

theorem onceReady_row_1_2 :
    SymRow2 (onceProg ordRelease) (onceReadyG 1 2)
      OnceReadyInv :=
  ⟨ThRow.normal (s' := onceReadyG 2 2) rfl
      (fun _ _ _ _ => rfl) ⟨2, 2, rfl, rfl, rfl⟩,
    ThRow.normal (s' := onceReadyG 1 3) rfl
      (fun _ _ _ _ => rfl) ⟨1, 3, rfl, rfl, rfl⟩,
    fun _ _ => rfl, fun _ => rfl⟩

theorem onceReady_row_1_3 :
    SymRow2 (onceProg ordRelease) (onceReadyG 1 3)
      OnceReadyInv :=
  ⟨ThRow.normal (s' := onceReadyG 2 3) rfl
      (fun _ _ _ _ => rfl) ⟨2, 3, rfl, rfl, rfl⟩,
    ThRow.normal (s' := onceReadyG 1 4) rfl
      (fun _ _ _ _ => rfl) ⟨1, 4, rfl, rfl, rfl⟩,
    fun _ _ => rfl, fun _ => rfl⟩

theorem onceReady_row_1_4_t0 :
    ThRow (onceProg ordRelease) (onceReadyG 1 4) 0
      OnceReadyInv :=
  ThRow.normal (s' := onceReadyG 2 4) rfl
      (fun _ _ _ _ => rfl) ⟨2, 4, rfl, rfl, rfl⟩

theorem onceReady_row_1_4_t1 :
    ThRow (onceProg ordRelease) (onceReadyG 1 4) 1
      OnceReadyInv :=
  ThRow.normal (s' := onceReadyG 1 5) rfl
      (fun _ _ _ _ => rfl) ⟨1, 5, rfl, rfl, rfl⟩

theorem onceReady_row_1_4 :
    SymRow2 (onceProg ordRelease) (onceReadyG 1 4)
      OnceReadyInv :=
  ⟨onceReady_row_1_4_t0, onceReady_row_1_4_t1,
    fun _ _ => rfl, fun _ => rfl⟩

theorem onceReady_row_1_5_t0 :
    ThRow (onceProg ordRelease) (onceReadyG 1 5) 0
      OnceReadyInv :=
  ThRow.normal (s' := onceReadyG 2 5) rfl
      (fun _ _ _ _ => rfl) ⟨2, 5, rfl, rfl, rfl⟩

theorem onceReady_row_1_5_t1 :
    ThRow (onceProg ordRelease) (onceReadyG 1 5) 1
      OnceReadyInv :=
  ThRow.done rfl (fun _ _ _ _ => rfl) rfl

theorem onceReady_row_1_5 :
    SymRow2 (onceProg ordRelease) (onceReadyG 1 5)
      OnceReadyInv :=
  ⟨onceReady_row_1_5_t0, onceReady_row_1_5_t1,
    fun _ _ => rfl, fun _ => rfl⟩

theorem onceReady_row_2_0 :
    SymRow2 (onceProg ordRelease) (onceReadyG 2 0)
      OnceReadyInv :=
  ⟨ThRow.normal (s' := onceReadyG 3 0) rfl
      (fun _ _ _ _ => rfl) ⟨3, 0, rfl, rfl, rfl⟩,
    ThRow.select0 (s' := onceReadyG 2 1) rfl
      (fun _ _ _ => rfl) (fun _ _ _ _ => rfl)
      ⟨2, 1, rfl, rfl, rfl⟩,
    fun _ _ => rfl, fun _ => rfl⟩

theorem onceReady_row_2_1 :
    SymRow2 (onceProg ordRelease) (onceReadyG 2 1)
      OnceReadyInv :=
  ⟨ThRow.normal (s' := onceReadyG 3 1) rfl
      (fun _ _ _ _ => rfl) ⟨3, 1, rfl, rfl, rfl⟩,
    ThRow.normal (s' := onceReadyG 2 2) rfl
      (fun _ _ _ _ => rfl) ⟨2, 2, rfl, rfl, rfl⟩,
    fun _ _ => rfl, fun _ => rfl⟩

theorem onceReady_row_2_2 :
    SymRow2 (onceProg ordRelease) (onceReadyG 2 2)
      OnceReadyInv :=
  ⟨ThRow.normal (s' := onceReadyG 3 2) rfl
      (fun _ _ _ _ => rfl) ⟨3, 2, rfl, rfl, rfl⟩,
    ThRow.normal (s' := onceReadyG 2 3) rfl
      (fun _ _ _ _ => rfl) ⟨2, 3, rfl, rfl, rfl⟩,
    fun _ _ => rfl, fun _ => rfl⟩

theorem onceReady_row_2_3_t0 :
    ThRow (onceProg ordRelease) (onceReadyG 2 3) 0
      OnceReadyInv :=
  ThRow.normal (s' := onceReadyG 3 3) rfl
      (fun _ _ _ _ => rfl) ⟨3, 3, rfl, rfl, rfl⟩

theorem onceReady_row_2_3_t1 :
    ThRow (onceProg ordRelease) (onceReadyG 2 3) 1
      OnceReadyInv :=
  ThRow.normal (s' := onceReadyG 2 4) rfl
      (fun _ _ _ _ => rfl) ⟨2, 4, rfl, rfl, rfl⟩

theorem onceReady_row_2_3 :
    SymRow2 (onceProg ordRelease) (onceReadyG 2 3)
      OnceReadyInv :=
  ⟨onceReady_row_2_3_t0, onceReady_row_2_3_t1,
    fun _ _ => rfl, fun _ => rfl⟩

theorem onceReady_row_2_4_t0 :
    ThRow (onceProg ordRelease) (onceReadyG 2 4) 0
      OnceReadyInv :=
  ThRow.normal (s' := onceReadyG 3 4) rfl
      (fun _ _ _ _ => rfl) ⟨3, 4, rfl, rfl, rfl⟩

theorem onceReady_row_2_4_t1 :
    ThRow (onceProg ordRelease) (onceReadyG 2 4) 1
      OnceReadyInv :=
  ThRow.normal (s' := onceReadyG 2 5) rfl
      (fun _ _ _ _ => rfl) ⟨2, 5, rfl, rfl, rfl⟩

theorem onceReady_row_2_4 :
    SymRow2 (onceProg ordRelease) (onceReadyG 2 4)
      OnceReadyInv :=
  ⟨onceReady_row_2_4_t0, onceReady_row_2_4_t1,
    fun _ _ => rfl, fun _ => rfl⟩

theorem onceReady_row_2_5_t0 :
    ThRow (onceProg ordRelease) (onceReadyG 2 5) 0
      OnceReadyInv :=
  ThRow.normal (s' := onceReadyG 3 5) rfl
      (fun _ _ _ _ => rfl) ⟨3, 5, rfl, rfl, rfl⟩

theorem onceReady_row_2_5_t1 :
    ThRow (onceProg ordRelease) (onceReadyG 2 5) 1
      OnceReadyInv :=
  ThRow.done rfl (fun _ _ _ _ => rfl) rfl

theorem onceReady_row_2_5 :
    SymRow2 (onceProg ordRelease) (onceReadyG 2 5)
      OnceReadyInv :=
  ⟨onceReady_row_2_5_t0, onceReady_row_2_5_t1,
    fun _ _ => rfl, fun _ => rfl⟩

theorem onceReady_row_3_0 :
    SymRow2 (onceProg ordRelease) (onceReadyG 3 0)
      OnceReadyInv :=
  ⟨ThRow.normal (s' := onceReadyG 4 0) rfl
      (fun _ _ _ _ => rfl) ⟨4, 0, rfl, rfl, rfl⟩,
    ThRow.select0 (s' := onceReadyG 3 1) rfl
      (fun _ _ _ => rfl) (fun _ _ _ _ => rfl)
      ⟨3, 1, rfl, rfl, rfl⟩,
    fun _ _ => rfl, fun _ => rfl⟩

theorem onceReady_row_3_1 :
    SymRow2 (onceProg ordRelease) (onceReadyG 3 1)
      OnceReadyInv :=
  ⟨ThRow.normal (s' := onceReadyG 4 1) rfl
      (fun _ _ _ _ => rfl) ⟨4, 1, rfl, rfl, rfl⟩,
    ThRow.normal (s' := onceReadyG 3 2) rfl
      (fun _ _ _ _ => rfl) ⟨3, 2, rfl, rfl, rfl⟩,
    fun _ _ => rfl, fun _ => rfl⟩

theorem onceReady_row_3_2_t0 :
    ThRow (onceProg ordRelease) (onceReadyG 3 2) 0
      OnceReadyInv :=
  ThRow.normal (s' := onceReadyG 4 2) rfl
      (fun _ _ _ _ => rfl) ⟨4, 2, rfl, rfl, rfl⟩

theorem onceReady_row_3_2_t1 :
    ThRow (onceProg ordRelease) (onceReadyG 3 2) 1
      OnceReadyInv :=
  ThRow.normal (s' := onceReadyG 3 3) rfl
      (fun _ _ _ _ => rfl) ⟨3, 3, rfl, rfl, rfl⟩

theorem onceReady_row_3_2 :
    SymRow2 (onceProg ordRelease) (onceReadyG 3 2)
      OnceReadyInv :=
  ⟨onceReady_row_3_2_t0, onceReady_row_3_2_t1,
    fun _ _ => rfl, fun _ => rfl⟩

theorem onceReady_row_3_3_t0 :
    ThRow (onceProg ordRelease) (onceReadyG 3 3) 0
      OnceReadyInv :=
  ThRow.normal (s' := onceReadyG 4 3) rfl
      (fun _ _ _ _ => rfl) ⟨4, 3, rfl, rfl, rfl⟩

theorem onceReady_row_3_3_t1 :
    ThRow (onceProg ordRelease) (onceReadyG 3 3) 1
      OnceReadyInv :=
  ThRow.normal (s' := onceReadyG 3 4) rfl
      (fun _ _ _ _ => rfl) ⟨3, 4, rfl, rfl, rfl⟩

theorem onceReady_row_3_3 :
    SymRow2 (onceProg ordRelease) (onceReadyG 3 3)
      OnceReadyInv :=
  ⟨onceReady_row_3_3_t0, onceReady_row_3_3_t1,
    fun _ _ => rfl, fun _ => rfl⟩

theorem onceReady_row_3_4_t0 :
    ThRow (onceProg ordRelease) (onceReadyG 3 4) 0
      OnceReadyInv :=
  ThRow.normal (s' := onceReadyG 4 4) rfl
      (fun _ _ _ _ => rfl) ⟨4, 4, rfl, rfl, rfl⟩

theorem onceReady_row_3_4_t1 :
    ThRow (onceProg ordRelease) (onceReadyG 3 4) 1
      OnceReadyInv :=
  ThRow.normal (s' := onceReadyG 3 5) rfl
      (fun _ _ _ _ => rfl) ⟨3, 5, rfl, rfl, rfl⟩

theorem onceReady_row_3_4 :
    SymRow2 (onceProg ordRelease) (onceReadyG 3 4)
      OnceReadyInv :=
  ⟨onceReady_row_3_4_t0, onceReady_row_3_4_t1,
    fun _ _ => rfl, fun _ => rfl⟩

theorem onceReady_row_3_5_t0 :
    ThRow (onceProg ordRelease) (onceReadyG 3 5) 0
      OnceReadyInv :=
  ThRow.normal (s' := onceReadyG 4 5) rfl
      (fun _ _ _ _ => rfl) ⟨4, 5, rfl, rfl, rfl⟩

theorem onceReady_row_3_5_t1 :
    ThRow (onceProg ordRelease) (onceReadyG 3 5) 1
      OnceReadyInv :=
  ThRow.done rfl (fun _ _ _ _ => rfl) rfl

theorem onceReady_row_3_5 :
    SymRow2 (onceProg ordRelease) (onceReadyG 3 5)
      OnceReadyInv :=
  ⟨onceReady_row_3_5_t0, onceReady_row_3_5_t1,
    fun _ _ => rfl, fun _ => rfl⟩

theorem onceReady_row_4_0 :
    SymRow2 (onceProg ordRelease) (onceReadyG 4 0)
      OnceReadyInv :=
  ⟨ThRow.normal (s' := onceReadyG 5 0) rfl
      (fun _ _ _ _ => rfl) ⟨5, 0, rfl, rfl, rfl⟩,
    ThRow.select0 (s' := onceReadyG 4 1) rfl
      (fun _ _ _ => rfl) (fun _ _ _ _ => rfl)
      ⟨4, 1, rfl, rfl, rfl⟩,
    fun _ _ => rfl, fun _ => rfl⟩

theorem onceReady_row_4_1_t0 :
    ThRow (onceProg ordRelease) (onceReadyG 4 1) 0
      OnceReadyInv :=
  ThRow.normal (s' := onceReadyG 5 1) rfl
      (fun _ _ _ _ => rfl) ⟨5, 1, rfl, rfl, rfl⟩

theorem onceReady_row_4_1_t1 :
    ThRow (onceProg ordRelease) (onceReadyG 4 1) 1
      OnceReadyInv :=
  ThRow.normal (s' := onceReadyG 4 2) rfl
      (fun _ _ _ _ => rfl) ⟨4, 2, rfl, rfl, rfl⟩

theorem onceReady_row_4_1 :
    SymRow2 (onceProg ordRelease) (onceReadyG 4 1)
      OnceReadyInv :=
  ⟨onceReady_row_4_1_t0, onceReady_row_4_1_t1,
    fun _ _ => rfl, fun _ => rfl⟩

theorem onceReady_row_4_2_t0 :
    ThRow (onceProg ordRelease) (onceReadyG 4 2) 0
      OnceReadyInv :=
  ThRow.normal (s' := onceReadyG 5 2) rfl
      (fun _ _ _ _ => rfl) ⟨5, 2, rfl, rfl, rfl⟩

theorem onceReady_row_4_2_t1 :
    ThRow (onceProg ordRelease) (onceReadyG 4 2) 1
      OnceReadyInv :=
  ThRow.normal (s' := onceReadyG 4 3) rfl
      (fun _ _ _ _ => rfl) ⟨4, 3, rfl, rfl, rfl⟩

theorem onceReady_row_4_2 :
    SymRow2 (onceProg ordRelease) (onceReadyG 4 2)
      OnceReadyInv :=
  ⟨onceReady_row_4_2_t0, onceReady_row_4_2_t1,
    fun _ _ => rfl, fun _ => rfl⟩

theorem onceReady_row_4_3_t0 :
    ThRow (onceProg ordRelease) (onceReadyG 4 3) 0
      OnceReadyInv :=
  ThRow.normal (s' := onceReadyG 5 3) rfl
      (fun _ _ _ _ => rfl) ⟨5, 3, rfl, rfl, rfl⟩

theorem onceReady_row_4_3_t1 :
    ThRow (onceProg ordRelease) (onceReadyG 4 3) 1
      OnceReadyInv :=
  ThRow.normal (s' := onceReadyG 4 4) rfl
      (fun _ _ _ _ => rfl) ⟨4, 4, rfl, rfl, rfl⟩

theorem onceReady_row_4_3 :
    SymRow2 (onceProg ordRelease) (onceReadyG 4 3)
      OnceReadyInv :=
  ⟨onceReady_row_4_3_t0, onceReady_row_4_3_t1,
    fun _ _ => rfl, fun _ => rfl⟩

theorem onceReady_row_4_4_t0 :
    ThRow (onceProg ordRelease) (onceReadyG 4 4) 0
      OnceReadyInv :=
  ThRow.normal (s' := onceReadyG 5 4) rfl
      (fun _ _ _ _ => rfl) ⟨5, 4, rfl, rfl, rfl⟩

theorem onceReady_row_4_4_t1 :
    ThRow (onceProg ordRelease) (onceReadyG 4 4) 1
      OnceReadyInv :=
  ThRow.normal (s' := onceReadyG 4 5) rfl
      (fun _ _ _ _ => rfl) ⟨4, 5, rfl, rfl, rfl⟩

theorem onceReady_row_4_4 :
    SymRow2 (onceProg ordRelease) (onceReadyG 4 4)
      OnceReadyInv :=
  ⟨onceReady_row_4_4_t0, onceReady_row_4_4_t1,
    fun _ _ => rfl, fun _ => rfl⟩

theorem onceReady_row_4_5_t0 :
    ThRow (onceProg ordRelease) (onceReadyG 4 5) 0
      OnceReadyInv :=
  ThRow.normal (s' := onceReadyG 5 5) rfl
      (fun _ _ _ _ => rfl) ⟨5, 5, rfl, rfl, rfl⟩

theorem onceReady_row_4_5_t1 :
    ThRow (onceProg ordRelease) (onceReadyG 4 5) 1
      OnceReadyInv :=
  ThRow.done rfl (fun _ _ _ _ => rfl) rfl

theorem onceReady_row_4_5 :
    SymRow2 (onceProg ordRelease) (onceReadyG 4 5)
      OnceReadyInv :=
  ⟨onceReady_row_4_5_t0, onceReady_row_4_5_t1,
    fun _ _ => rfl, fun _ => rfl⟩

theorem onceReady_row_5_0_t0 :
    ThRow (onceProg ordRelease) (onceReadyG 5 0) 0
      OnceReadyInv :=
  ThRow.done rfl (fun _ _ _ _ => rfl) rfl

theorem onceReady_row_5_0_t1 :
    ThRow (onceProg ordRelease) (onceReadyG 5 0) 1
      OnceReadyInv :=
  ThRow.select0 (s' := onceReadyG 5 1) rfl
      (fun _ _ _ => rfl) (fun _ _ _ _ => rfl)
      ⟨5, 1, rfl, rfl, rfl⟩

theorem onceReady_row_5_0 :
    SymRow2 (onceProg ordRelease) (onceReadyG 5 0)
      OnceReadyInv :=
  ⟨onceReady_row_5_0_t0, onceReady_row_5_0_t1,
    fun _ _ => rfl, fun _ => rfl⟩

theorem onceReady_row_5_1_t0 :
    ThRow (onceProg ordRelease) (onceReadyG 5 1) 0
      OnceReadyInv :=
  ThRow.done rfl (fun _ _ _ _ => rfl) rfl

theorem onceReady_row_5_1_t1 :
    ThRow (onceProg ordRelease) (onceReadyG 5 1) 1
      OnceReadyInv :=
  ThRow.normal (s' := onceReadyG 5 2) rfl
      (fun _ _ _ _ => rfl) ⟨5, 2, rfl, rfl, rfl⟩

theorem onceReady_row_5_1 :
    SymRow2 (onceProg ordRelease) (onceReadyG 5 1)
      OnceReadyInv :=
  ⟨onceReady_row_5_1_t0, onceReady_row_5_1_t1,
    fun _ _ => rfl, fun _ => rfl⟩

theorem onceReady_row_5_2_t0 :
    ThRow (onceProg ordRelease) (onceReadyG 5 2) 0
      OnceReadyInv :=
  ThRow.done rfl (fun _ _ _ _ => rfl) rfl

theorem onceReady_row_5_2_t1 :
    ThRow (onceProg ordRelease) (onceReadyG 5 2) 1
      OnceReadyInv :=
  ThRow.normal (s' := onceReadyG 5 3) rfl
      (fun _ _ _ _ => rfl) ⟨5, 3, rfl, rfl, rfl⟩

theorem onceReady_row_5_2 :
    SymRow2 (onceProg ordRelease) (onceReadyG 5 2)
      OnceReadyInv :=
  ⟨onceReady_row_5_2_t0, onceReady_row_5_2_t1,
    fun _ _ => rfl, fun _ => rfl⟩

theorem onceReady_row_5_3_t0 :
    ThRow (onceProg ordRelease) (onceReadyG 5 3) 0
      OnceReadyInv :=
  ThRow.done rfl (fun _ _ _ _ => rfl) rfl

theorem onceReady_row_5_3_t1 :
    ThRow (onceProg ordRelease) (onceReadyG 5 3) 1
      OnceReadyInv :=
  ThRow.normal (s' := onceReadyG 5 4) rfl
      (fun _ _ _ _ => rfl) ⟨5, 4, rfl, rfl, rfl⟩

theorem onceReady_row_5_3 :
    SymRow2 (onceProg ordRelease) (onceReadyG 5 3)
      OnceReadyInv :=
  ⟨onceReady_row_5_3_t0, onceReady_row_5_3_t1,
    fun _ _ => rfl, fun _ => rfl⟩

theorem onceReady_row_5_4_t0 :
    ThRow (onceProg ordRelease) (onceReadyG 5 4) 0
      OnceReadyInv :=
  ThRow.done rfl (fun _ _ _ _ => rfl) rfl

theorem onceReady_row_5_4_t1 :
    ThRow (onceProg ordRelease) (onceReadyG 5 4) 1
      OnceReadyInv :=
  ThRow.normal (s' := onceReadyG 5 5) rfl
      (fun _ _ _ _ => rfl) ⟨5, 5, rfl, rfl, rfl⟩

theorem onceReady_row_5_4 :
    SymRow2 (onceProg ordRelease) (onceReadyG 5 4)
      OnceReadyInv :=
  ⟨onceReady_row_5_4_t0, onceReady_row_5_4_t1,
    fun _ _ => rfl, fun _ => rfl⟩

theorem onceReady_row_5_5_t0 :
    ThRow (onceProg ordRelease) (onceReadyG 5 5) 0
      OnceReadyInv :=
  ThRow.done rfl (fun _ _ _ _ => rfl) rfl

theorem onceReady_row_5_5_t1 :
    ThRow (onceProg ordRelease) (onceReadyG 5 5) 1
      OnceReadyInv :=
  ThRow.done rfl (fun _ _ _ _ => rfl) rfl

theorem onceReady_row_5_5 :
    SymRow2 (onceProg ordRelease) (onceReadyG 5 5)
      OnceReadyInv :=
  ⟨onceReady_row_5_5_t0, onceReady_row_5_5_t1,
    fun _ _ => rfl, fun _ => rfl⟩

theorem onceReady_rows :
    ∀ i j : Nat, Nat.ble i 5 = true → Nat.ble j 5 = true →
      SymRow2 (onceProg ordRelease) (onceReadyG i j)
        OnceReadyInv
  | 0, 0, _, _ => onceReady_row_0_0
  | 0, 1, _, _ => onceReady_row_0_1
  | 0, 2, _, _ => onceReady_row_0_2
  | 0, 3, _, _ => onceReady_row_0_3
  | 0, 4, _, _ => onceReady_row_0_4
  | 0, 5, _, _ => onceReady_row_0_5
  | 1, 0, _, _ => onceReady_row_1_0
  | 1, 1, _, _ => onceReady_row_1_1
  | 1, 2, _, _ => onceReady_row_1_2
  | 1, 3, _, _ => onceReady_row_1_3
  | 1, 4, _, _ => onceReady_row_1_4
  | 1, 5, _, _ => onceReady_row_1_5
  | 2, 0, _, _ => onceReady_row_2_0
  | 2, 1, _, _ => onceReady_row_2_1
  | 2, 2, _, _ => onceReady_row_2_2
  | 2, 3, _, _ => onceReady_row_2_3
  | 2, 4, _, _ => onceReady_row_2_4
  | 2, 5, _, _ => onceReady_row_2_5
  | 3, 0, _, _ => onceReady_row_3_0
  | 3, 1, _, _ => onceReady_row_3_1
  | 3, 2, _, _ => onceReady_row_3_2
  | 3, 3, _, _ => onceReady_row_3_3
  | 3, 4, _, _ => onceReady_row_3_4
  | 3, 5, _, _ => onceReady_row_3_5
  | 4, 0, _, _ => onceReady_row_4_0
  | 4, 1, _, _ => onceReady_row_4_1
  | 4, 2, _, _ => onceReady_row_4_2
  | 4, 3, _, _ => onceReady_row_4_3
  | 4, 4, _, _ => onceReady_row_4_4
  | 4, 5, _, _ => onceReady_row_4_5
  | 5, 0, _, _ => onceReady_row_5_0
  | 5, 1, _, _ => onceReady_row_5_1
  | 5, 2, _, _ => onceReady_row_5_2
  | 5, 3, _, _ => onceReady_row_5_3
  | 5, 4, _, _ => onceReady_row_5_4
  | 5, 5, _, _ => onceReady_row_5_5
  | _ + 6, _, h, _ => nomatch (h : false = true)
  | _, _ + 6, _, h => nomatch (h : false = true)

/-- All-prefix safety from `onceReadyS0` over every interleaving and every
message, timestamp, and spurious-failure choice. -/
theorem onceReady_wellFormed :
    ConcWellFormedFromV2 (onceProg ordRelease) onceReadyS0 :=
  wellFormed_of_symRows OnceReadyInv ⟨0, 0, rfl, rfl, rfl⟩
    (fun _ h =>
      match h with
      | ⟨i, j, hi, hj, e⟩ => e ▸ onceReady_rows i j hi hj)

/-- Two threads calling `onceProg ordRelease` on a cell whose state word
already holds `2` (initialized). -/
@[expose] noncomputable def onceReadyClient : ConcurrentClient :=
  ⟨onceProg ordRelease,
    pinnedSpec (fun _ => 0) (syncCm 2) syncArgss concGaps⟩

/-- Positive claim for `onceProg ordRelease` entered with the state word
already `2`: over every interleaving and every message, timestamp, and
spurious-failure choice, both threads take the `Acquire` load fast path
and read the payload without a fault. -/
theorem onceReady_claim : ConcurrentClientClaim onceReadyClient :=
  pinned_claim (onceProg ordRelease) (fun _ => 0) (syncCm 2) syncArgss
    (onceEntries ordRelease) onceReadyS0
    (validConcArgs_intro (entries := onceEntries ordRelease)
      rfl rfl rfl rfl rfl rfl rfl rfl rfl)
    rfl rfl rfl onceReady_wellFormed

/-! ## 5. `RawSpinLock`: Contended (Already-Held) Path -/

/-- Initial state of the two-thread `lockProg ordAcquire` harness whose
lock word already holds `1` (held elsewhere). -/
@[expose] noncomputable def lockHeldS0 : ConcurrentState :=
  initOr emptyConcState (syncCm 1) (lockEntries ordAcquire)

/-- Canonical scheduler choices of thread `tid`, in program order. -/
@[expose] def lockHeldScript (tid : Nat) : List ConcChoice :=
  [sel tid 0 .bot .bot, ⟨tid, .stepNormal⟩, ⟨tid, .stepNormal⟩,
    ⟨tid, .stepNormal⟩]

/-- State after thread `0` has taken its first `i` steps and thread `1`
its first `j` steps (each thread takes 4 steps in total). -/
@[expose] noncomputable def lockHeldG (i j : Nat) : ConcurrentState :=
  gridState (lockProg ordAcquire) lockHeldS0 (lockHeldScript 0)
    (lockHeldScript 1) i j

@[expose] def LockHeldInv (s : ConcurrentState) : Prop :=
  ∃ i j : Nat, Nat.ble i 4 = true ∧ Nat.ble j 4 = true ∧
    s = lockHeldG i j

theorem lockHeld_row_0_0 :
    SymRow2 (lockProg ordAcquire) (lockHeldG 0 0)
      LockHeldInv :=
  ⟨ThRow.casFail0 (s' := lockHeldG 1 0) rfl
      (fun _ _ => rfl) (fun _ _ _ => rfl)
      (fun _ _ _ => rfl) ⟨1, 0, rfl, rfl, rfl⟩,
    ThRow.casFail0 (s' := lockHeldG 0 1) rfl
      (fun _ _ => rfl) (fun _ _ _ => rfl)
      (fun _ _ _ => rfl) ⟨0, 1, rfl, rfl, rfl⟩,
    fun _ _ => rfl, fun _ => rfl⟩

theorem lockHeld_row_0_1 :
    SymRow2 (lockProg ordAcquire) (lockHeldG 0 1)
      LockHeldInv :=
  ⟨ThRow.casFail0 (s' := lockHeldG 1 1) rfl
      (fun _ _ => rfl) (fun _ _ _ => rfl)
      (fun _ _ _ => rfl) ⟨1, 1, rfl, rfl, rfl⟩,
    ThRow.normal (s' := lockHeldG 0 2) rfl
      (fun _ _ _ _ => rfl) ⟨0, 2, rfl, rfl, rfl⟩,
    fun _ _ => rfl, fun _ => rfl⟩

theorem lockHeld_row_0_2 :
    SymRow2 (lockProg ordAcquire) (lockHeldG 0 2)
      LockHeldInv :=
  ⟨ThRow.casFail0 (s' := lockHeldG 1 2) rfl
      (fun _ _ => rfl) (fun _ _ _ => rfl)
      (fun _ _ _ => rfl) ⟨1, 2, rfl, rfl, rfl⟩,
    ThRow.normal (s' := lockHeldG 0 3) rfl
      (fun _ _ _ _ => rfl) ⟨0, 3, rfl, rfl, rfl⟩,
    fun _ _ => rfl, fun _ => rfl⟩

theorem lockHeld_row_0_3 :
    SymRow2 (lockProg ordAcquire) (lockHeldG 0 3)
      LockHeldInv :=
  ⟨ThRow.casFail0 (s' := lockHeldG 1 3) rfl
      (fun _ _ => rfl) (fun _ _ _ => rfl)
      (fun _ _ _ => rfl) ⟨1, 3, rfl, rfl, rfl⟩,
    ThRow.normal (s' := lockHeldG 0 4) rfl
      (fun _ _ _ _ => rfl) ⟨0, 4, rfl, rfl, rfl⟩,
    fun _ _ => rfl, fun _ => rfl⟩

theorem lockHeld_row_0_4 :
    SymRow2 (lockProg ordAcquire) (lockHeldG 0 4)
      LockHeldInv :=
  ⟨ThRow.casFail0 (s' := lockHeldG 1 4) rfl
      (fun _ _ => rfl) (fun _ _ _ => rfl)
      (fun _ _ _ => rfl) ⟨1, 4, rfl, rfl, rfl⟩,
    ThRow.done rfl (fun _ _ _ _ => rfl) rfl,
    fun _ _ => rfl, fun _ => rfl⟩

theorem lockHeld_row_1_0 :
    SymRow2 (lockProg ordAcquire) (lockHeldG 1 0)
      LockHeldInv :=
  ⟨ThRow.normal (s' := lockHeldG 2 0) rfl
      (fun _ _ _ _ => rfl) ⟨2, 0, rfl, rfl, rfl⟩,
    ThRow.casFail0 (s' := lockHeldG 1 1) rfl
      (fun _ _ => rfl) (fun _ _ _ => rfl)
      (fun _ _ _ => rfl) ⟨1, 1, rfl, rfl, rfl⟩,
    fun _ _ => rfl, fun _ => rfl⟩

theorem lockHeld_row_1_1 :
    SymRow2 (lockProg ordAcquire) (lockHeldG 1 1)
      LockHeldInv :=
  ⟨ThRow.normal (s' := lockHeldG 2 1) rfl
      (fun _ _ _ _ => rfl) ⟨2, 1, rfl, rfl, rfl⟩,
    ThRow.normal (s' := lockHeldG 1 2) rfl
      (fun _ _ _ _ => rfl) ⟨1, 2, rfl, rfl, rfl⟩,
    fun _ _ => rfl, fun _ => rfl⟩

theorem lockHeld_row_1_2 :
    SymRow2 (lockProg ordAcquire) (lockHeldG 1 2)
      LockHeldInv :=
  ⟨ThRow.normal (s' := lockHeldG 2 2) rfl
      (fun _ _ _ _ => rfl) ⟨2, 2, rfl, rfl, rfl⟩,
    ThRow.normal (s' := lockHeldG 1 3) rfl
      (fun _ _ _ _ => rfl) ⟨1, 3, rfl, rfl, rfl⟩,
    fun _ _ => rfl, fun _ => rfl⟩

theorem lockHeld_row_1_3 :
    SymRow2 (lockProg ordAcquire) (lockHeldG 1 3)
      LockHeldInv :=
  ⟨ThRow.normal (s' := lockHeldG 2 3) rfl
      (fun _ _ _ _ => rfl) ⟨2, 3, rfl, rfl, rfl⟩,
    ThRow.normal (s' := lockHeldG 1 4) rfl
      (fun _ _ _ _ => rfl) ⟨1, 4, rfl, rfl, rfl⟩,
    fun _ _ => rfl, fun _ => rfl⟩

theorem lockHeld_row_1_4_t0 :
    ThRow (lockProg ordAcquire) (lockHeldG 1 4) 0
      LockHeldInv :=
  ThRow.normal (s' := lockHeldG 2 4) rfl
      (fun _ _ _ _ => rfl) ⟨2, 4, rfl, rfl, rfl⟩

theorem lockHeld_row_1_4_t1 :
    ThRow (lockProg ordAcquire) (lockHeldG 1 4) 1
      LockHeldInv :=
  ThRow.done rfl (fun _ _ _ _ => rfl) rfl

theorem lockHeld_row_1_4 :
    SymRow2 (lockProg ordAcquire) (lockHeldG 1 4)
      LockHeldInv :=
  ⟨lockHeld_row_1_4_t0, lockHeld_row_1_4_t1,
    fun _ _ => rfl, fun _ => rfl⟩

theorem lockHeld_row_2_0 :
    SymRow2 (lockProg ordAcquire) (lockHeldG 2 0)
      LockHeldInv :=
  ⟨ThRow.normal (s' := lockHeldG 3 0) rfl
      (fun _ _ _ _ => rfl) ⟨3, 0, rfl, rfl, rfl⟩,
    ThRow.casFail0 (s' := lockHeldG 2 1) rfl
      (fun _ _ => rfl) (fun _ _ _ => rfl)
      (fun _ _ _ => rfl) ⟨2, 1, rfl, rfl, rfl⟩,
    fun _ _ => rfl, fun _ => rfl⟩

theorem lockHeld_row_2_1 :
    SymRow2 (lockProg ordAcquire) (lockHeldG 2 1)
      LockHeldInv :=
  ⟨ThRow.normal (s' := lockHeldG 3 1) rfl
      (fun _ _ _ _ => rfl) ⟨3, 1, rfl, rfl, rfl⟩,
    ThRow.normal (s' := lockHeldG 2 2) rfl
      (fun _ _ _ _ => rfl) ⟨2, 2, rfl, rfl, rfl⟩,
    fun _ _ => rfl, fun _ => rfl⟩

theorem lockHeld_row_2_2 :
    SymRow2 (lockProg ordAcquire) (lockHeldG 2 2)
      LockHeldInv :=
  ⟨ThRow.normal (s' := lockHeldG 3 2) rfl
      (fun _ _ _ _ => rfl) ⟨3, 2, rfl, rfl, rfl⟩,
    ThRow.normal (s' := lockHeldG 2 3) rfl
      (fun _ _ _ _ => rfl) ⟨2, 3, rfl, rfl, rfl⟩,
    fun _ _ => rfl, fun _ => rfl⟩

theorem lockHeld_row_2_3_t0 :
    ThRow (lockProg ordAcquire) (lockHeldG 2 3) 0
      LockHeldInv :=
  ThRow.normal (s' := lockHeldG 3 3) rfl
      (fun _ _ _ _ => rfl) ⟨3, 3, rfl, rfl, rfl⟩

theorem lockHeld_row_2_3_t1 :
    ThRow (lockProg ordAcquire) (lockHeldG 2 3) 1
      LockHeldInv :=
  ThRow.normal (s' := lockHeldG 2 4) rfl
      (fun _ _ _ _ => rfl) ⟨2, 4, rfl, rfl, rfl⟩

theorem lockHeld_row_2_3 :
    SymRow2 (lockProg ordAcquire) (lockHeldG 2 3)
      LockHeldInv :=
  ⟨lockHeld_row_2_3_t0, lockHeld_row_2_3_t1,
    fun _ _ => rfl, fun _ => rfl⟩

theorem lockHeld_row_2_4_t0 :
    ThRow (lockProg ordAcquire) (lockHeldG 2 4) 0
      LockHeldInv :=
  ThRow.normal (s' := lockHeldG 3 4) rfl
      (fun _ _ _ _ => rfl) ⟨3, 4, rfl, rfl, rfl⟩

theorem lockHeld_row_2_4_t1 :
    ThRow (lockProg ordAcquire) (lockHeldG 2 4) 1
      LockHeldInv :=
  ThRow.done rfl (fun _ _ _ _ => rfl) rfl

theorem lockHeld_row_2_4 :
    SymRow2 (lockProg ordAcquire) (lockHeldG 2 4)
      LockHeldInv :=
  ⟨lockHeld_row_2_4_t0, lockHeld_row_2_4_t1,
    fun _ _ => rfl, fun _ => rfl⟩

theorem lockHeld_row_3_0 :
    SymRow2 (lockProg ordAcquire) (lockHeldG 3 0)
      LockHeldInv :=
  ⟨ThRow.normal (s' := lockHeldG 4 0) rfl
      (fun _ _ _ _ => rfl) ⟨4, 0, rfl, rfl, rfl⟩,
    ThRow.casFail0 (s' := lockHeldG 3 1) rfl
      (fun _ _ => rfl) (fun _ _ _ => rfl)
      (fun _ _ _ => rfl) ⟨3, 1, rfl, rfl, rfl⟩,
    fun _ _ => rfl, fun _ => rfl⟩

theorem lockHeld_row_3_1 :
    SymRow2 (lockProg ordAcquire) (lockHeldG 3 1)
      LockHeldInv :=
  ⟨ThRow.normal (s' := lockHeldG 4 1) rfl
      (fun _ _ _ _ => rfl) ⟨4, 1, rfl, rfl, rfl⟩,
    ThRow.normal (s' := lockHeldG 3 2) rfl
      (fun _ _ _ _ => rfl) ⟨3, 2, rfl, rfl, rfl⟩,
    fun _ _ => rfl, fun _ => rfl⟩

theorem lockHeld_row_3_2_t0 :
    ThRow (lockProg ordAcquire) (lockHeldG 3 2) 0
      LockHeldInv :=
  ThRow.normal (s' := lockHeldG 4 2) rfl
      (fun _ _ _ _ => rfl) ⟨4, 2, rfl, rfl, rfl⟩

theorem lockHeld_row_3_2_t1 :
    ThRow (lockProg ordAcquire) (lockHeldG 3 2) 1
      LockHeldInv :=
  ThRow.normal (s' := lockHeldG 3 3) rfl
      (fun _ _ _ _ => rfl) ⟨3, 3, rfl, rfl, rfl⟩

theorem lockHeld_row_3_2 :
    SymRow2 (lockProg ordAcquire) (lockHeldG 3 2)
      LockHeldInv :=
  ⟨lockHeld_row_3_2_t0, lockHeld_row_3_2_t1,
    fun _ _ => rfl, fun _ => rfl⟩

theorem lockHeld_row_3_3_t0 :
    ThRow (lockProg ordAcquire) (lockHeldG 3 3) 0
      LockHeldInv :=
  ThRow.normal (s' := lockHeldG 4 3) rfl
      (fun _ _ _ _ => rfl) ⟨4, 3, rfl, rfl, rfl⟩

theorem lockHeld_row_3_3_t1 :
    ThRow (lockProg ordAcquire) (lockHeldG 3 3) 1
      LockHeldInv :=
  ThRow.normal (s' := lockHeldG 3 4) rfl
      (fun _ _ _ _ => rfl) ⟨3, 4, rfl, rfl, rfl⟩

theorem lockHeld_row_3_3 :
    SymRow2 (lockProg ordAcquire) (lockHeldG 3 3)
      LockHeldInv :=
  ⟨lockHeld_row_3_3_t0, lockHeld_row_3_3_t1,
    fun _ _ => rfl, fun _ => rfl⟩

theorem lockHeld_row_3_4_t0 :
    ThRow (lockProg ordAcquire) (lockHeldG 3 4) 0
      LockHeldInv :=
  ThRow.normal (s' := lockHeldG 4 4) rfl
      (fun _ _ _ _ => rfl) ⟨4, 4, rfl, rfl, rfl⟩

theorem lockHeld_row_3_4_t1 :
    ThRow (lockProg ordAcquire) (lockHeldG 3 4) 1
      LockHeldInv :=
  ThRow.done rfl (fun _ _ _ _ => rfl) rfl

theorem lockHeld_row_3_4 :
    SymRow2 (lockProg ordAcquire) (lockHeldG 3 4)
      LockHeldInv :=
  ⟨lockHeld_row_3_4_t0, lockHeld_row_3_4_t1,
    fun _ _ => rfl, fun _ => rfl⟩

theorem lockHeld_row_4_0 :
    SymRow2 (lockProg ordAcquire) (lockHeldG 4 0)
      LockHeldInv :=
  ⟨ThRow.done rfl (fun _ _ _ _ => rfl) rfl,
    ThRow.casFail0 (s' := lockHeldG 4 1) rfl
      (fun _ _ => rfl) (fun _ _ _ => rfl)
      (fun _ _ _ => rfl) ⟨4, 1, rfl, rfl, rfl⟩,
    fun _ _ => rfl, fun _ => rfl⟩

theorem lockHeld_row_4_1_t0 :
    ThRow (lockProg ordAcquire) (lockHeldG 4 1) 0
      LockHeldInv :=
  ThRow.done rfl (fun _ _ _ _ => rfl) rfl

theorem lockHeld_row_4_1_t1 :
    ThRow (lockProg ordAcquire) (lockHeldG 4 1) 1
      LockHeldInv :=
  ThRow.normal (s' := lockHeldG 4 2) rfl
      (fun _ _ _ _ => rfl) ⟨4, 2, rfl, rfl, rfl⟩

theorem lockHeld_row_4_1 :
    SymRow2 (lockProg ordAcquire) (lockHeldG 4 1)
      LockHeldInv :=
  ⟨lockHeld_row_4_1_t0, lockHeld_row_4_1_t1,
    fun _ _ => rfl, fun _ => rfl⟩

theorem lockHeld_row_4_2_t0 :
    ThRow (lockProg ordAcquire) (lockHeldG 4 2) 0
      LockHeldInv :=
  ThRow.done rfl (fun _ _ _ _ => rfl) rfl

theorem lockHeld_row_4_2_t1 :
    ThRow (lockProg ordAcquire) (lockHeldG 4 2) 1
      LockHeldInv :=
  ThRow.normal (s' := lockHeldG 4 3) rfl
      (fun _ _ _ _ => rfl) ⟨4, 3, rfl, rfl, rfl⟩

theorem lockHeld_row_4_2 :
    SymRow2 (lockProg ordAcquire) (lockHeldG 4 2)
      LockHeldInv :=
  ⟨lockHeld_row_4_2_t0, lockHeld_row_4_2_t1,
    fun _ _ => rfl, fun _ => rfl⟩

theorem lockHeld_row_4_3_t0 :
    ThRow (lockProg ordAcquire) (lockHeldG 4 3) 0
      LockHeldInv :=
  ThRow.done rfl (fun _ _ _ _ => rfl) rfl

theorem lockHeld_row_4_3_t1 :
    ThRow (lockProg ordAcquire) (lockHeldG 4 3) 1
      LockHeldInv :=
  ThRow.normal (s' := lockHeldG 4 4) rfl
      (fun _ _ _ _ => rfl) ⟨4, 4, rfl, rfl, rfl⟩

theorem lockHeld_row_4_3 :
    SymRow2 (lockProg ordAcquire) (lockHeldG 4 3)
      LockHeldInv :=
  ⟨lockHeld_row_4_3_t0, lockHeld_row_4_3_t1,
    fun _ _ => rfl, fun _ => rfl⟩

theorem lockHeld_row_4_4_t0 :
    ThRow (lockProg ordAcquire) (lockHeldG 4 4) 0
      LockHeldInv :=
  ThRow.done rfl (fun _ _ _ _ => rfl) rfl

theorem lockHeld_row_4_4_t1 :
    ThRow (lockProg ordAcquire) (lockHeldG 4 4) 1
      LockHeldInv :=
  ThRow.done rfl (fun _ _ _ _ => rfl) rfl

theorem lockHeld_row_4_4 :
    SymRow2 (lockProg ordAcquire) (lockHeldG 4 4)
      LockHeldInv :=
  ⟨lockHeld_row_4_4_t0, lockHeld_row_4_4_t1,
    fun _ _ => rfl, fun _ => rfl⟩

theorem lockHeld_rows :
    ∀ i j : Nat, Nat.ble i 4 = true → Nat.ble j 4 = true →
      SymRow2 (lockProg ordAcquire) (lockHeldG i j)
        LockHeldInv
  | 0, 0, _, _ => lockHeld_row_0_0
  | 0, 1, _, _ => lockHeld_row_0_1
  | 0, 2, _, _ => lockHeld_row_0_2
  | 0, 3, _, _ => lockHeld_row_0_3
  | 0, 4, _, _ => lockHeld_row_0_4
  | 1, 0, _, _ => lockHeld_row_1_0
  | 1, 1, _, _ => lockHeld_row_1_1
  | 1, 2, _, _ => lockHeld_row_1_2
  | 1, 3, _, _ => lockHeld_row_1_3
  | 1, 4, _, _ => lockHeld_row_1_4
  | 2, 0, _, _ => lockHeld_row_2_0
  | 2, 1, _, _ => lockHeld_row_2_1
  | 2, 2, _, _ => lockHeld_row_2_2
  | 2, 3, _, _ => lockHeld_row_2_3
  | 2, 4, _, _ => lockHeld_row_2_4
  | 3, 0, _, _ => lockHeld_row_3_0
  | 3, 1, _, _ => lockHeld_row_3_1
  | 3, 2, _, _ => lockHeld_row_3_2
  | 3, 3, _, _ => lockHeld_row_3_3
  | 3, 4, _, _ => lockHeld_row_3_4
  | 4, 0, _, _ => lockHeld_row_4_0
  | 4, 1, _, _ => lockHeld_row_4_1
  | 4, 2, _, _ => lockHeld_row_4_2
  | 4, 3, _, _ => lockHeld_row_4_3
  | 4, 4, _, _ => lockHeld_row_4_4
  | _ + 5, _, h, _ => nomatch (h : false = true)
  | _, _ + 5, _, h => nomatch (h : false = true)

/-- All-prefix safety from `lockHeldS0` over every interleaving and every
message, timestamp, and spurious-failure choice. -/
theorem lockHeld_wellFormed :
    ConcWellFormedFromV2 (lockProg ordAcquire) lockHeldS0 :=
  wellFormed_of_symRows LockHeldInv ⟨0, 0, rfl, rfl, rfl⟩
    (fun _ h =>
      match h with
      | ⟨i, j, hi, hj, e⟩ => e ▸ lockHeld_rows i j hi hj)

/-- Two threads calling `lockProg ordAcquire` on a lock whose word already
holds `1` (held elsewhere). -/
@[expose] noncomputable def lockHeldClient : ConcurrentClient :=
  ⟨lockProg ordAcquire,
    pinnedSpec (fun _ => 0) (syncCm 1) syncArgss concGaps⟩

/-- Positive claim for `lockProg ordAcquire` entered with the lock held:
over every interleaving and every message, timestamp, and
spurious-failure choice, both threads fail the `Acquire`
`compare_exchange` and return without touching the payload. -/
theorem lockHeld_claim : ConcurrentClientClaim lockHeldClient :=
  pinned_claim (lockProg ordAcquire) (fun _ => 0) (syncCm 1) syncArgss
    (lockEntries ordAcquire) lockHeldS0
    (validConcArgs_intro (entries := lockEntries ordAcquire)
      rfl rfl rfl rfl rfl rfl rfl rfl rfl)
    rfl rfl rfl lockHeld_wellFormed

/-! ## 6. `DenseTime` Order Rewriting Lemmas -/

theorem posLt_irrefl : ∀ p : PosDyadic, PosDyadic.lt p p = false
  | .mid => rfl
  | .left p => posLt_irrefl p
  | .right p => posLt_irrefl p

theorem posLt_asymm :
    ∀ {a b : PosDyadic}, PosDyadic.lt a b = true → PosDyadic.lt b a = false
  | .left a, .left b, h => posLt_asymm (a := a) (b := b) h
  | .right a, .right b, h => posLt_asymm (a := a) (b := b) h
  | .left _, .mid, _ => rfl
  | .left _, .right _, _ => rfl
  | .mid, .right _, _ => rfl
  | .mid, .mid, h => nomatch (h : false = true)
  | .mid, .left _, h => nomatch (h : false = true)
  | .right _, .mid, h => nomatch (h : false = true)
  | .right _, .left _, h => nomatch (h : false = true)

theorem denseLt_irrefl : ∀ t : DenseTime, DenseTime.lt t t = false
  | .bot => rfl
  | .pos p => posLt_irrefl p

theorem denseLt_asymm :
    ∀ {a b : DenseTime}, DenseTime.lt a b = true → DenseTime.lt b a = false
  | .bot, .bot, h => nomatch (h : false = true)
  | .bot, .pos _, _ => rfl
  | .pos _, .bot, h => nomatch (h : false = true)
  | .pos a, .pos b, h => posLt_asymm (a := a) (b := b) h

/-- `DenseTime.max` under an order hypothesis. -/
theorem denseMax_of_lt {a b : DenseTime} (h : DenseTime.lt a b = true) :
    DenseTime.max a b = b := by
  dsimp only [DenseTime.max]
  rw [h]
  rfl

/-- `DenseTime.max` under a refuted order hypothesis. -/
theorem denseMax_of_not_lt {a b : DenseTime}
    (h : DenseTime.lt a b = false) : DenseTime.max a b = a := by
  dsimp only [DenseTime.max]
  rw [h]
  rfl

/-- A write interval starting at the end of a message does not overlap
that message. -/
theorem intervalsOverlap_after (a b c : DenseTime) :
    intervalsOverlap a b c a = false := by
  dsimp only [intervalsOverlap]
  rw [denseLt_irrefl]
  rfl

theorem disjointFromPool_nil (f t : DenseTime) :
    disjointFromPool f t [] = true := rfl

theorem disjointFromPool_cons {f t : DenseTime} {m : AtomicMsgInterval}
    {ms : List AtomicMsgInterval}
    (h : intervalsOverlap f t m.fromTs m.toTs = false)
    (hr : disjointFromPool f t ms = true) :
    disjointFromPool f t (m :: ms) = true := by
  change (!intervalsOverlap f t m.fromTs m.toTs &&
    disjointFromPool f t ms) = true
  rw [h, hr]
  rfl

/-! ## 7. Symbolic Forward Rewriting of `ORC11` Primitives -/

/-- The fail-closed `SeqCst` gate is the identity on a transition whose
demoted form is the transition itself, when no thread is `scFenced`. -/
theorem scGate_self {α : Type} (mixed : Bool)
    (x : Option (Except FaultKind α)) : scGate mixed false x x = x := by
  cases mixed <;> cases x <;> rfl

theorem applyAtomicLoadGated_eq_orc11 {tid : ThreadId}
    {ord : AtomicOrdering} {aid : AllocId} {off sz msgIdx : Nat}
    {s : ConcurrentState} {th : ConcThreadState}
    (hOrd : scDemoteLoadOrd ord = ord)
    (hFen : (scAnyFenced s.threads || th.scFenced) = false) :
    applyAtomicLoadGated tid ord aid off sz msgIdx s th =
      applyAtomicLoadOrc11 tid ord aid off sz msgIdx s th := by
  dsimp only [applyAtomicLoadGated]
  rw [hOrd, hFen]
  exact scGate_self _ _

theorem applyAtomicStoreGated_eq_orc11 {tid : ThreadId}
    {ord : AtomicOrdering} {aid : AllocId} {off sz : Nat}
    {fromTs toTs : DenseTime} {newBytes : List AllocByte}
    {s : ConcurrentState} {th : ConcThreadState}
    (hOrd : scDemoteStoreOrd ord = ord)
    (hFen : (scAnyFenced s.threads || th.scFenced) = false) :
    applyAtomicStoreGated tid ord aid off sz fromTs toTs newBytes s th =
      applyAtomicStoreOrc11 tid ord aid off sz fromTs toTs newBytes s th := by
  dsimp only [applyAtomicStoreGated]
  rw [hOrd, hFen]
  exact scGate_self _ _

theorem applyAtomicRmwGated_eq_orc11 {tid : ThreadId}
    {ord : AtomicOrdering} {aid : AllocId} {off sz msgIdx : Nat}
    {toTs : DenseTime}
    {computeNext : List AllocByte → Except FaultKind (List AllocByte)}
    {s : ConcurrentState} {th : ConcThreadState}
    (hOrd : scDemoteRmwOrd ord = ord)
    (hFen : (scAnyFenced s.threads || th.scFenced) = false) :
    applyAtomicRmwGated tid ord aid off sz msgIdx toTs computeNext s th =
      applyAtomicRmwOrc11 tid ord aid off sz msgIdx toTs computeNext s
        th := by
  dsimp only [applyAtomicRmwGated]
  rw [hOrd, hFen]
  exact scGate_self _ _

theorem applyAtomicCasGated_eq_orc11 {isWeak : Bool} {tid : ThreadId}
    {succOrd failOrd : AtomicOrdering} {aid : AllocId}
    {off sz msgIdx : Nat} {toTs : DenseTime} {spuriousFail : Bool}
    {bytesMatch : List AllocByte → Except FaultKind Bool}
    {newBytes : List AllocByte} {s : ConcurrentState}
    {th : ConcThreadState}
    (hSucc : scDemoteRmwOrd succOrd = succOrd)
    (hFail : scDemoteLoadOrd failOrd = failOrd)
    (hFen : (scAnyFenced s.threads || th.scFenced) = false) :
    applyAtomicCasGated isWeak tid succOrd failOrd aid off sz msgIdx toTs
        spuriousFail bytesMatch newBytes s th =
      applyAtomicCasOrc11 isWeak tid succOrd failOrd aid off sz msgIdx
        toTs spuriousFail bytesMatch newBytes s th := by
  dsimp only [applyAtomicCasGated]
  rw [hSucc, hFail, hFen]
  exact scGate_self _ _

/-- Guard-free forward form of `applyAtomicRmwOrc11`: the view, interval,
and disjointness guards are dropped and the flat bytes are always
updated. It evaluates by reduction for symbolic timestamps. -/
@[expose] noncomputable def applyAtomicRmwFwd (tid : ThreadId)
    (ord : AtomicOrdering) (aid : AllocId) (off sz msgIdx : Nat)
    (toTs : DenseTime)
    (computeNext : List AllocByte → Except FaultKind (List AllocByte))
    (s : ConcurrentState) (th : ConcThreadState) :
    Option (Except FaultKind
      (List AllocByte × MemoryState × List AllocConcExtra ×
        ConcThreadState × MoView)) :=
  match lookupLiveAllocRange s.mem aid off sz with
  | none => some (.error .undefined)
  | some alloc =>
    match applyAtomicWriteRange tid true th.hbClocks.hbCur off sz
        (getExtra s.concExtras aid) with
    | .error k => some (.error k)
    | .ok (ex1, reframed) =>
      let (ex2, pool) := prepareAtomicPool alloc ex1 reframed off sz
      match listGet? pool.msgs msgIdx with
      | none => none
      | some msg =>
        match computeNext msg.bytes with
        | .error k => some (.error k)
        | .ok newBytes =>
          if !Nat.beq newBytes.length sz then some (.error .unsupported)
          else
            let c := commitAtomicRmwMsg ord aid off sz toTs msg newBytes
              s.mem ex2 pool s.sGlobalSc th
            some (.ok (msg.bytes, updateAllocBytes s.mem aid off newBytes,
              setExtra s.concExtras c.2.1, c.2.2.1, c.2.2.2))

/-- Flat-byte update of a committed RMW message above every pool
timestamp. -/
theorem commitAtomicRmwMsg_mem_of_max {ord : AtomicOrdering}
    {aid : AllocId} {off sz : Nat} {toTs : DenseTime}
    {msg : AtomicMsgInterval} {newBytes : List AllocByte}
    {mem : MemoryState} {ex : AllocConcExtra} {pool : AtomicPoolEntry}
    {g : MoView} {th : ConcThreadState}
    (hMax : DenseTime.lt (maxPoolToTs pool.msgs) toTs = true) :
    (commitAtomicRmwMsg ord aid off sz toTs msg newBytes mem ex pool g
      th).1 = updateAllocBytes mem aid off newBytes := by
  change (if DenseTime.lt (maxPoolToTs pool.msgs) toTs = true then
    updateAllocBytes mem aid off newBytes else mem) = _
  rw [hMax]
  rfl

/-- Symbolic forward rewriting of a non-`SeqCst` `applyAtomicRmwOrc11`
under `DenseTime` order hypotheses: when message `msgIdx` is readable at
the thread's view, `toTs` is above it and above every pool timestamp, and
the write interval is disjoint from the pool, the transition is its
guard-free forward form. -/
theorem applyAtomicRmwOrc11_eq_fwd {tid : ThreadId} {ord : AtomicOrdering}
    {aid : AllocId} {off sz msgIdx : Nat} {toTs : DenseTime}
    {computeNext : List AllocByte → Except FaultKind (List AllocByte)}
    {s : ConcurrentState} {th : ConcThreadState} {alloc : Allocation}
    {ex1 ex2 : AllocConcExtra} {reframed : Bool} {pool : AtomicPoolEntry}
    {msg : AtomicMsgInterval}
    (hOrd : AtomicOrdering.beq ord .seqCst = false)
    (hAlloc : lookupLiveAllocRange s.mem aid off sz = some alloc)
    (hWr : applyAtomicWriteRange tid true th.hbClocks.hbCur off sz
      (getExtra s.concExtras aid) = .ok (ex1, reframed))
    (hPool : prepareAtomicPool alloc ex1 reframed off sz = (ex2, pool))
    (hMsg : listGet? pool.msgs msgIdx = some msg)
    (hLe : DenseTime.le (moViewGet th.moCur (aid, off)) msg.toTs = true)
    (hLt : DenseTime.lt msg.toTs toTs = true)
    (hDisj : disjointFromPool msg.toTs toTs pool.msgs = true)
    (hMax : DenseTime.lt (maxPoolToTs pool.msgs) toTs = true) :
    applyAtomicRmwOrc11 tid ord aid off sz msgIdx toTs computeNext s th =
      applyAtomicRmwFwd tid ord aid off sz msgIdx toTs computeNext s
        th := by
  dsimp only [applyAtomicRmwOrc11, applyAtomicRmwFwd]
  rw [hAlloc]; dsimp only
  rw [hWr]; dsimp only
  rw [hPool]; dsimp only
  rw [hMsg]; dsimp only
  rw [hLe, hLt, hDisj, hOrd]
  cases hNext : computeNext msg.bytes with
  | error k => rfl
  | ok newBytes =>
    dsimp only
    cases hLen : Nat.beq newBytes.length sz with
    | false => rfl
    | true =>
      rw [← commitAtomicRmwMsg_mem_of_max (ord := ord) (off := off)
        (sz := sz) (msg := msg) (newBytes := newBytes) (mem := s.mem)
        (ex := ex2) (g := s.sGlobalSc) (th := th) hMax]
      rfl

/-- A non-`SeqCst` `applyAtomicRmwOrc11` whose `toTs` is not above the
selected message is not enabled. -/
theorem applyAtomicRmwOrc11_none_of_not_lt {tid : ThreadId}
    {ord : AtomicOrdering} {aid : AllocId} {off sz msgIdx : Nat}
    {toTs : DenseTime}
    {computeNext : List AllocByte → Except FaultKind (List AllocByte)}
    {s : ConcurrentState} {th : ConcThreadState} {alloc : Allocation}
    {ex1 ex2 : AllocConcExtra} {reframed : Bool} {pool : AtomicPoolEntry}
    {msg : AtomicMsgInterval}
    (hAlloc : lookupLiveAllocRange s.mem aid off sz = some alloc)
    (hWr : applyAtomicWriteRange tid true th.hbClocks.hbCur off sz
      (getExtra s.concExtras aid) = .ok (ex1, reframed))
    (hPool : prepareAtomicPool alloc ex1 reframed off sz = (ex2, pool))
    (hMsg : listGet? pool.msgs msgIdx = some msg)
    (hLt : DenseTime.lt msg.toTs toTs = false) :
    applyAtomicRmwOrc11 tid ord aid off sz msgIdx toTs computeNext s th =
      none := by
  dsimp only [applyAtomicRmwOrc11]
  rw [hAlloc]; dsimp only
  rw [hWr]; dsimp only
  rw [hPool]; dsimp only
  rw [hMsg]; dsimp only
  rw [hLt]
  cases DenseTime.le (moViewGet th.moCur (aid, off)) msg.toTs <;> rfl

/-- Guard-free forward form of `applyAtomicStoreOrc11`: the interval,
view, and disjointness guards are dropped and the flat bytes are always
updated. -/
@[expose] noncomputable def applyAtomicStoreFwd (tid : ThreadId)
    (ord : AtomicOrdering) (aid : AllocId) (off sz : Nat)
    (fromTs toTs : DenseTime) (newBytes : List AllocByte)
    (s : ConcurrentState) (th : ConcThreadState) :
    Option (Except FaultKind
      (MemoryState × List AllocConcExtra × ConcThreadState × MoView)) :=
  match lookupLiveAllocRange s.mem aid off sz with
  | none => some (.error .undefined)
  | some alloc =>
    match applyAtomicWriteRange tid false th.hbClocks.hbCur off sz
        (getExtra s.concExtras aid) with
    | .error k => some (.error k)
    | .ok (ex1, reframed) =>
      let (ex2, pool) := prepareAtomicPool alloc ex1 reframed off sz
      let c := commitAtomicStoreMsg ord aid off sz fromTs toTs newBytes
        s.mem ex2 pool s.sGlobalSc th
      some (.ok (updateAllocBytes s.mem aid off newBytes,
        setExtra s.concExtras c.2.1, c.2.2.1, c.2.2.2))

/-- Flat-byte update of a committed store message above every pool
timestamp. -/
theorem commitAtomicStoreMsg_mem_of_max {ord : AtomicOrdering}
    {aid : AllocId} {off sz : Nat} {fromTs toTs : DenseTime}
    {newBytes : List AllocByte} {mem : MemoryState} {ex : AllocConcExtra}
    {pool : AtomicPoolEntry} {g : MoView} {th : ConcThreadState}
    (hMax : DenseTime.lt (maxPoolToTs pool.msgs) toTs = true) :
    (commitAtomicStoreMsg ord aid off sz fromTs toTs newBytes mem ex pool g
      th).1 = updateAllocBytes mem aid off newBytes := by
  cases ord <;>
    (change (if DenseTime.lt (maxPoolToTs pool.msgs) toTs = true then
        updateAllocBytes mem aid off newBytes else mem) = _
     rw [hMax]
     rfl)

/-- Symbolic forward rewriting of a `Relaxed` or `Release`
`applyAtomicStoreOrc11` under `DenseTime` order hypotheses. -/
theorem applyAtomicStoreOrc11_eq_fwd {tid : ThreadId}
    {ord : AtomicOrdering} {aid : AllocId} {off sz : Nat}
    {fromTs toTs : DenseTime} {newBytes : List AllocByte}
    {s : ConcurrentState} {th : ConcThreadState} {alloc : Allocation}
    {ex1 ex2 : AllocConcExtra} {reframed : Bool} {pool : AtomicPoolEntry}
    (hOrd : ord = .relaxed ∨ ord = .release)
    (hLen : Nat.beq newBytes.length sz = true)
    (hAlloc : lookupLiveAllocRange s.mem aid off sz = some alloc)
    (hWr : applyAtomicWriteRange tid false th.hbClocks.hbCur off sz
      (getExtra s.concExtras aid) = .ok (ex1, reframed))
    (hPool : prepareAtomicPool alloc ex1 reframed off sz = (ex2, pool))
    (hLt : DenseTime.lt fromTs toTs = true)
    (hView : DenseTime.lt (moViewGet th.moCur (aid, off)) toTs = true)
    (hDisj : disjointFromPool fromTs toTs pool.msgs = true)
    (hMax : DenseTime.lt (maxPoolToTs pool.msgs) toTs = true) :
    applyAtomicStoreOrc11 tid ord aid off sz fromTs toTs newBytes s th =
      applyAtomicStoreFwd tid ord aid off sz fromTs toTs newBytes s th := by
  cases hOrd with
  | inl h =>
    subst h
    dsimp only [applyAtomicStoreOrc11, applyAtomicStoreFwd]
    rw [hLen, hAlloc]; dsimp only
    rw [hWr]; dsimp only
    rw [hPool]; dsimp only
    rw [hLt, hView, hDisj]
    rw [← commitAtomicStoreMsg_mem_of_max (ord := .relaxed) (off := off)
      (sz := sz) (fromTs := fromTs) (newBytes := newBytes) (mem := s.mem)
      (ex := ex2) (g := s.sGlobalSc) (th := th) hMax]
    rfl
  | inr h =>
    subst h
    dsimp only [applyAtomicStoreOrc11, applyAtomicStoreFwd]
    rw [hLen, hAlloc]; dsimp only
    rw [hWr]; dsimp only
    rw [hPool]; dsimp only
    rw [hLt, hView, hDisj]
    rw [← commitAtomicStoreMsg_mem_of_max (ord := .release) (off := off)
      (sz := sz) (fromTs := fromTs) (newBytes := newBytes) (mem := s.mem)
      (ex := ex2) (g := s.sGlobalSc) (th := th) hMax]
    rfl

/-- Guard-free forward form of `applyAtomicLoadOrc11`: the view guard is
dropped. -/
@[expose] noncomputable def applyAtomicLoadFwd (tid : ThreadId)
    (ord : AtomicOrdering) (aid : AllocId) (off sz msgIdx : Nat)
    (s : ConcurrentState) (th : ConcThreadState) :
    Option (Except FaultKind
      (List AllocByte × List AllocConcExtra × ConcThreadState × MoView)) :=
  match lookupLiveAllocRange s.mem aid off sz with
  | none => some (.error .undefined)
  | some alloc =>
    match applyAtomicReadRange tid th.hbClocks.hbCur off sz
        (getExtra s.concExtras aid) with
    | .error k => some (.error k)
    | .ok (ex1, reframed) =>
      let (ex2, pool) := prepareAtomicPool alloc ex1 reframed off sz
      match listGet? pool.msgs msgIdx with
      | none => none
      | some msg =>
        let u := applyLoadViewUpdate ord (aid, off) msg s.sGlobalSc th
        some (.ok (msg.bytes,
          setExtra s.concExtras (bumpHighWaterRange ex2 off sz msg.toTs),
          u.1, u.2))

/-- Symbolic forward rewriting of a `Relaxed` or `Acquire`
`applyAtomicLoadOrc11` when the selected message is not below the
thread's view. -/
theorem applyAtomicLoadOrc11_eq_fwd {tid : ThreadId}
    {ord : AtomicOrdering} {aid : AllocId} {off sz msgIdx : Nat}
    {s : ConcurrentState} {th : ConcThreadState} {alloc : Allocation}
    {ex1 ex2 : AllocConcExtra} {reframed : Bool} {pool : AtomicPoolEntry}
    {msg : AtomicMsgInterval}
    (hOrd : ord = .relaxed ∨ ord = .acquire)
    (hAlloc : lookupLiveAllocRange s.mem aid off sz = some alloc)
    (hRd : applyAtomicReadRange tid th.hbClocks.hbCur off sz
      (getExtra s.concExtras aid) = .ok (ex1, reframed))
    (hPool : prepareAtomicPool alloc ex1 reframed off sz = (ex2, pool))
    (hMsg : listGet? pool.msgs msgIdx = some msg)
    (hLe : DenseTime.le (moViewGet th.moCur (aid, off)) msg.toTs = true) :
    applyAtomicLoadOrc11 tid ord aid off sz msgIdx s th =
      applyAtomicLoadFwd tid ord aid off sz msgIdx s th := by
  cases hOrd with
  | inl h =>
    subst h
    dsimp only [applyAtomicLoadOrc11, applyAtomicLoadFwd]
    rw [hAlloc]; dsimp only
    rw [hRd]; dsimp only
    rw [hPool]; dsimp only
    rw [hMsg]; dsimp only
    rw [hLe]
    rfl
  | inr h =>
    subst h
    dsimp only [applyAtomicLoadOrc11, applyAtomicLoadFwd]
    rw [hAlloc]; dsimp only
    rw [hRd]; dsimp only
    rw [hPool]; dsimp only
    rw [hMsg]; dsimp only
    rw [hLe]
    rfl

/-- A `Relaxed` or `Acquire` `applyAtomicLoadOrc11` of a message below the
thread's view is not enabled. -/
theorem applyAtomicLoadOrc11_none_of_not_le {tid : ThreadId}
    {ord : AtomicOrdering} {aid : AllocId} {off sz msgIdx : Nat}
    {s : ConcurrentState} {th : ConcThreadState} {alloc : Allocation}
    {ex1 ex2 : AllocConcExtra} {reframed : Bool} {pool : AtomicPoolEntry}
    {msg : AtomicMsgInterval}
    (hOrd : ord = .relaxed ∨ ord = .acquire)
    (hAlloc : lookupLiveAllocRange s.mem aid off sz = some alloc)
    (hRd : applyAtomicReadRange tid th.hbClocks.hbCur off sz
      (getExtra s.concExtras aid) = .ok (ex1, reframed))
    (hPool : prepareAtomicPool alloc ex1 reframed off sz = (ex2, pool))
    (hMsg : listGet? pool.msgs msgIdx = some msg)
    (hLe : DenseTime.le (moViewGet th.moCur (aid, off)) msg.toTs = false) :
    applyAtomicLoadOrc11 tid ord aid off sz msgIdx s th = none := by
  cases hOrd with
  | inl h =>
    subst h
    dsimp only [applyAtomicLoadOrc11]
    rw [hAlloc]; dsimp only
    rw [hRd]; dsimp only
    rw [hPool]; dsimp only
    rw [hMsg]; dsimp only
    rw [hLe]
    rfl
  | inr h =>
    subst h
    dsimp only [applyAtomicLoadOrc11]
    rw [hAlloc]; dsimp only
    rw [hRd]; dsimp only
    rw [hPool]; dsimp only
    rw [hMsg]; dsimp only
    rw [hLe]
    rfl

/-- Guard-free forward form of `applyAtomicCasOrc11`: the view, interval,
and disjointness guards are dropped and a successful exchange always
updates the flat bytes. -/
@[expose] noncomputable def applyAtomicCasFwd (tid : ThreadId)
    (succOrd failOrd : AtomicOrdering) (aid : AllocId)
    (off sz msgIdx : Nat) (toTs : DenseTime) (spuriousFail : Bool)
    (bytesMatch : List AllocByte → Except FaultKind Bool)
    (newBytes : List AllocByte) (s : ConcurrentState)
    (th : ConcThreadState) :
    Option (Except FaultKind
      (Bool × List AllocByte × MemoryState × List AllocConcExtra ×
        ConcThreadState × MoView)) :=
  match lookupLiveAllocRange s.mem aid off sz with
  | none => some (.error .undefined)
  | some alloc =>
    match applyAtomicReadRange tid th.hbClocks.hbCur off sz
        (getExtra s.concExtras aid) with
    | .error k => some (.error k)
    | .ok (ex1r, reframedR) =>
      let (ex2r, pool) := prepareAtomicPool alloc ex1r reframedR off sz
      match listGet? pool.msgs msgIdx with
      | none => none
      | some msg =>
        match bytesMatch msg.bytes with
        | .error k => some (.error k)
        | .ok matched =>
          if matched && !spuriousFail then
            match applyAtomicWriteRange tid true th.hbClocks.hbCur off sz
                ex2r with
            | .error k => some (.error k)
            | .ok (ex1w, reframedW) =>
              let (ex2w, poolW) :=
                prepareAtomicPool alloc ex1w reframedW off sz
              let c := commitAtomicRmwMsg succOrd aid off sz toTs msg
                newBytes s.mem ex2w poolW s.sGlobalSc th
              some (.ok (true, msg.bytes,
                updateAllocBytes s.mem aid off newBytes,
                setExtra s.concExtras c.2.1, c.2.2.1, c.2.2.2))
          else
            let u := applyLoadViewUpdate failOrd (aid, off) msg
              s.sGlobalSc th
            some (.ok (false, msg.bytes, s.mem,
              setExtra s.concExtras
                (bumpHighWaterRange ex2r off sz msg.toTs),
              u.1, u.2))

/-- Symbolic forward rewriting of a failing `applyAtomicCasOrc11` with a
`Relaxed` failure ordering: the selected message is readable and either
does not match or the exchange fails spuriously. -/
theorem applyAtomicCasOrc11_eq_fwd_fail {isWeak : Bool} {tid : ThreadId}
    {succOrd : AtomicOrdering} {aid : AllocId} {off sz msgIdx : Nat}
    {toTs : DenseTime} {spuriousFail : Bool}
    {bytesMatch : List AllocByte → Except FaultKind Bool}
    {newBytes : List AllocByte} {s : ConcurrentState}
    {th : ConcThreadState} {alloc : Allocation}
    {ex1 ex2 : AllocConcExtra} {reframed : Bool} {pool : AtomicPoolEntry}
    {msg : AtomicMsgInterval} {matched : Bool}
    (hLen : Nat.beq newBytes.length sz = true)
    (hWeak : (!isWeak && spuriousFail) = false)
    (hAlloc : lookupLiveAllocRange s.mem aid off sz = some alloc)
    (hRd : applyAtomicReadRange tid th.hbClocks.hbCur off sz
      (getExtra s.concExtras aid) = .ok (ex1, reframed))
    (hPool : prepareAtomicPool alloc ex1 reframed off sz = (ex2, pool))
    (hMsg : listGet? pool.msgs msgIdx = some msg)
    (hLe : DenseTime.le (moViewGet th.moCur (aid, off)) msg.toTs = true)
    (hMatch : bytesMatch msg.bytes = .ok matched)
    (hCond : (matched && !spuriousFail) = false) :
    applyAtomicCasOrc11 isWeak tid succOrd .relaxed aid off sz msgIdx toTs
        spuriousFail bytesMatch newBytes s th =
      applyAtomicCasFwd tid succOrd .relaxed aid off sz msgIdx toTs
        spuriousFail bytesMatch newBytes s th := by
  dsimp only [applyAtomicCasOrc11, applyAtomicCasFwd]
  rw [hLen, hWeak, hAlloc]; dsimp only
  rw [hRd]; dsimp only
  rw [hPool]; dsimp only
  rw [hMsg]; dsimp only
  rw [hLe, hMatch]; dsimp only
  rw [hCond]
  rfl

/-- Symbolic forward rewriting of a successful non-`SeqCst`
`applyAtomicCasOrc11` with a `Relaxed` failure ordering under `DenseTime`
order hypotheses. -/
theorem applyAtomicCasOrc11_eq_fwd_succ {isWeak : Bool} {tid : ThreadId}
    {succOrd : AtomicOrdering} {aid : AllocId} {off sz msgIdx : Nat}
    {toTs : DenseTime} {spuriousFail : Bool}
    {bytesMatch : List AllocByte → Except FaultKind Bool}
    {newBytes : List AllocByte} {s : ConcurrentState}
    {th : ConcThreadState} {alloc : Allocation}
    {ex1 ex2 ex1w ex2w : AllocConcExtra} {reframed reframedW : Bool}
    {pool poolW : AtomicPoolEntry} {msg : AtomicMsgInterval}
    {matched : Bool}
    (hOrd : AtomicOrdering.beq succOrd .seqCst = false)
    (hLen : Nat.beq newBytes.length sz = true)
    (hWeak : (!isWeak && spuriousFail) = false)
    (hAlloc : lookupLiveAllocRange s.mem aid off sz = some alloc)
    (hRd : applyAtomicReadRange tid th.hbClocks.hbCur off sz
      (getExtra s.concExtras aid) = .ok (ex1, reframed))
    (hPool : prepareAtomicPool alloc ex1 reframed off sz = (ex2, pool))
    (hMsg : listGet? pool.msgs msgIdx = some msg)
    (hLe : DenseTime.le (moViewGet th.moCur (aid, off)) msg.toTs = true)
    (hMatch : bytesMatch msg.bytes = .ok matched)
    (hCond : (matched && !spuriousFail) = true)
    (hWr : applyAtomicWriteRange tid true th.hbClocks.hbCur off sz ex2 =
      .ok (ex1w, reframedW))
    (hPoolW : prepareAtomicPool alloc ex1w reframedW off sz =
      (ex2w, poolW))
    (hLt : DenseTime.lt msg.toTs toTs = true)
    (hDisj : disjointFromPool msg.toTs toTs poolW.msgs = true)
    (hMax : DenseTime.lt (maxPoolToTs poolW.msgs) toTs = true) :
    applyAtomicCasOrc11 isWeak tid succOrd .relaxed aid off sz msgIdx toTs
        spuriousFail bytesMatch newBytes s th =
      applyAtomicCasFwd tid succOrd .relaxed aid off sz msgIdx toTs
        spuriousFail bytesMatch newBytes s th := by
  dsimp only [applyAtomicCasOrc11, applyAtomicCasFwd]
  rw [hLen, hWeak, hAlloc]; dsimp only
  rw [hRd]; dsimp only
  rw [hPool]; dsimp only
  rw [hMsg]; dsimp only
  rw [hLe, hMatch]; dsimp only
  rw [hCond, hOrd, hWr]; dsimp only
  rw [hPoolW]; dsimp only
  rw [hLt, hDisj]
  rw [← commitAtomicRmwMsg_mem_of_max (ord := succOrd) (off := off)
    (sz := sz) (msg := msg) (newBytes := newBytes) (mem := s.mem)
    (ex := ex2w) (g := s.sGlobalSc) (th := th) hMax]
  rfl

/-! ## 8. `ArcCountCore`: Second Decrement for Every Timestamp Pair -/

/-- Continuation of `evalAtomicFetchRmwConc` after its
`applyAtomicRmwGated` call. -/
@[expose] noncomputable def fetchRmwFinish (inner : MirTy) (tid : ThreadId)
    (body : Body) (frame : FrameState) (s : ConcurrentState)
    (th : ConcThreadState) (locals1 : List LocalSlot)
    (argReadAccs : List MemAccess) (dst : Place)
    (target : Option BasicBlockId) :
    Option (Except FaultKind
      (List AllocByte × MemoryState × List AllocConcExtra ×
        ConcThreadState × MoView)) →
      Option (StepResult ConcurrentState TerminalOut)
  | none => none
  | some (.error k) => some (.fault k)
  | some (.ok (oldBs, mem2, ex2, th', g')) =>
    match decodeValV2 profileV2TargetEndian inner oldBs with
    | .error k => some (.fault k)
    | .ok none => some (.fault .undefined)
    | .ok (some curVal) =>
      some (finishAtomicConcStepV2 tid body frame s th locals1 argReadAccs
        dst target curVal mem2 ex2 th' g')

/-- `computeNext` of `fetch_sub(1)` on a `u8` word. -/
@[expose] noncomputable def arcNext (bs : List AllocByte) :
    Except FaultKind (List AllocByte) :=
  match decodeValV2 profileV2TargetEndian byteTy bs with
  | .error k => .error k
  | .ok none => .error .undefined
  | .ok (some (.scalar curSv)) =>
    match evalAtomicRmwIntVal .sub .i8 false curSv
        ⟨.i8, false, BitVec.ofNat 128 1⟩ with
    | .error k => .error k
    | .ok nextSv => encodeValV2 profileV2TargetEndian byteTy (.scalar nextSv)
  | .ok (some _) => .error .undefined

/-- Operands of the `fetch_sub` call of `arcBody`. -/
@[expose] noncomputable def arcRmwArgs : List Operand :=
  [.copy ⟨1, []⟩, byteOp 1, ordRelease]

/-- The `fetch_sub` step of thread `tid` of `arcProg arcFenceTerm`, reading
message `m` and writing up to `t`, with the gated RMW primitive replaced by
`G`. -/
@[expose] noncomputable def arcRmwTry
    (G : ThreadId → AtomicOrdering → AllocId → Nat → Nat → Nat →
      DenseTime → (List AllocByte → Except FaultKind (List AllocByte)) →
      ConcurrentState → ConcThreadState →
      Option (Except FaultKind
        (List AllocByte × MemoryState × List AllocConcExtra ×
          ConcThreadState × MoView)))
    (s : ConcurrentState) (tid : ThreadId) (m : Nat) (t : DenseTime) :
    Option (StepResult ConcurrentState TerminalOut) :=
  match listGet? s.threads tid with
  | none => none
  | some th =>
    match th.frames with
    | [] => none
    | frame :: _ =>
      fetchRmwFinish byteTy tid (arcBody arcFenceTerm) frame s th
        frame.locals
        (operandsReadAccesses (arcBody arcFenceTerm).locals frame.locals
          s.mem arcRmwArgs)
        ⟨5, []⟩ (some 2) (G tid .release 2 0 1 m t arcNext s th)

/-- `arcRmwTry` depends on its primitive only at the stepping thread. -/
theorem arcRmwTry_congr
    {G G' : ThreadId → AtomicOrdering → AllocId → Nat → Nat → Nat →
      DenseTime → (List AllocByte → Except FaultKind (List AllocByte)) →
      ConcurrentState → ConcThreadState →
      Option (Except FaultKind
        (List AllocByte × MemoryState × List AllocConcExtra ×
          ConcThreadState × MoView))}
    {s : ConcurrentState} {tid : ThreadId} {m : Nat} {t : DenseTime}
    (h : ∀ th : ConcThreadState, listGet? s.threads tid = some th →
      G tid .release 2 0 1 m t arcNext s th =
        G' tid .release 2 0 1 m t arcNext s th) :
    arcRmwTry G s tid m t = arcRmwTry G' s tid m t := by
  dsimp only [arcRmwTry]
  cases hth : listGet? s.threads tid with
  | none => rfl
  | some th =>
    dsimp only
    cases th.frames with
    | nil => rfl
    | cons frame rest =>
      dsimp only
      rw [h th hth]

/-- State of thread `tid`, or a fresh thread state when `tid` is absent. -/
@[expose] noncomputable def thOf (s : ConcurrentState) (tid : ThreadId) :
    ConcThreadState :=
  match listGet? s.threads tid with
  | some th => th
  | none => initConcThreadState tid []

theorem thOf_of_get {s : ConcurrentState} {tid : ThreadId}
    {th : ConcThreadState} (h : listGet? s.threads tid = some th) :
    th = thOf s tid := by
  dsimp only [thOf]
  rw [h]

/-- The state of a `.step` result, or `s`. -/
@[expose] noncomputable def stepOr (s : ConcurrentState) :
    Option (StepResult ConcurrentState TerminalOut) → ConcurrentState
  | some (.step s') => s'
  | some (.done _) => s
  | some (.fault _) => s
  | none => s

/-- State of `arcProg arcFenceTerm` after both threads have taken the
payload pointer and read the payload. -/
@[expose] noncomputable def arcRead2 : ConcurrentState :=
  nextOf (arcProg arcFenceTerm)
    (nextOf (arcProg arcFenceTerm)
      (nextOf (arcProg arcFenceTerm)
        (nextOf (arcProg arcFenceTerm) (arcS0 arcFenceTerm) stepT0) stepT0)
      stepT1) stepT1

/-- State after thread `0` then decrements `2 -> 1` by writing the message
`(tsA, .pos (.right q₁)]`. -/
@[expose] noncomputable def arcDec1 (q₁ : PosDyadic) : ConcurrentState :=
  nextOf (arcProg arcFenceTerm) arcRead2 (sel 0 0 .bot (.pos (.right q₁)))

/-- State after thread `1` then decrements `1 -> 0` by reading the message
of thread `0` and writing `(.pos (.right q₁), .pos (.right q₂)]`. -/
@[expose] noncomputable def arcDec2 (q₁ q₂ : PosDyadic) : ConcurrentState :=
  stepOr (arcDec1 q₁)
    (arcRmwTry applyAtomicRmwFwd (arcDec1 q₁) 1 1 (.pos (.right q₂)))

/-- Every enabled first `fetch_sub` choice of thread `0` writes a
timestamp `.pos (.right q₁)`. -/
theorem arc_first_decrement :
    ∀ (m : Nat) (f t : DenseTime) (b : Bool)
      (r : StepResult ConcurrentState TerminalOut),
      tryConcStepV2 (arcProg arcFenceTerm) arcRead2
        ⟨0, .atomicSelect m f t b⟩ = some r →
      ∃ q₁ : PosDyadic, r = .step (arcDec1 q₁)
  | 0, _, .pos (.right q₁), _, _, h => ⟨q₁, eq_step_of_try h rfl⟩
  | 0, _, .bot, _, _, h => (none_ne_some h rfl).elim
  | 0, _, .pos .mid, _, _, h => (none_ne_some h rfl).elim
  | 0, _, .pos (.left _), _, _, h => (none_ne_some h rfl).elim
  | _ + 1, _, _, _, _, h => (none_ne_some h rfl).elim

/-- The second `fetch_sub` of `arcProg arcFenceTerm` is the gated RMW
primitive inside `arcRmwTry`, for every message index and timestamp. -/
theorem arc_second_decrement_decomp (q₁ : PosDyadic) (m : Nat)
    (f t : DenseTime) (b : Bool) :
    tryConcStepV2 (arcProg arcFenceTerm) (arcDec1 q₁)
        ⟨1, .atomicSelect m f t b⟩ =
      arcRmwTry applyAtomicRmwGated (arcDec1 q₁) 1 m t := rfl

/-- The gated RMW primitive of the second `fetch_sub` is its guard-free
forward form whenever the new timestamp is above the first decrement. The
order hypothesis discharges the interval guard and the flat-byte update,
and irreflexivity discharges the disjointness guard. -/
theorem arc_second_decrement_prim (q₁ q₂ : PosDyadic)
    (h : PosDyadic.lt q₁ q₂ = true) :
    applyAtomicRmwGated 1 .release 2 0 1 1 (.pos (.right q₂)) arcNext
        (arcDec1 q₁) (thOf (arcDec1 q₁) 1) =
      applyAtomicRmwFwd 1 .release 2 0 1 1 (.pos (.right q₂)) arcNext
        (arcDec1 q₁) (thOf (arcDec1 q₁) 1) :=
  (applyAtomicRmwGated_eq_orc11 rfl rfl).trans
    (applyAtomicRmwOrc11_eq_fwd (hOrd := rfl) (hAlloc := rfl) (hWr := rfl)
      (hPool := rfl) (hMsg := rfl) (hLe := rfl) (hLt := h)
      (hDisj := disjointFromPool_cons rfl
        (disjointFromPool_cons (intervalsOverlap_after _ _ _)
          (disjointFromPool_nil _ _)))
      (hMax := h))

/-- The gated RMW primitive of the second `fetch_sub` is not enabled when
the new timestamp is not above the first decrement. -/
theorem arc_second_decrement_prim_blocked (q₁ q₂ : PosDyadic)
    (h : PosDyadic.lt q₁ q₂ = false) :
    applyAtomicRmwGated 1 .release 2 0 1 1 (.pos (.right q₂)) arcNext
        (arcDec1 q₁) (thOf (arcDec1 q₁) 1) = none :=
  (applyAtomicRmwGated_eq_orc11 rfl rfl).trans
    (applyAtomicRmwOrc11_none_of_not_lt (hAlloc := rfl) (hWr := rfl)
      (hPool := rfl) (hMsg := rfl) (hLt := h))

/-- Second decrement for every timestamp pair: after thread `0` decrements
at `.pos (.right q₁)`, thread `1` reading that message and writing any
`.pos (.right q₂)` above it steps to `arcDec2 q₁ q₂`. Both timestamps are
symbolic; no step of the proof reduces `PosDyadic.lt q₁ q₂`. -/
theorem arc_second_decrement (q₁ q₂ : PosDyadic)
    (h : PosDyadic.lt q₁ q₂ = true) (f : DenseTime) (b : Bool) :
    tryConcStepV2 (arcProg arcFenceTerm) (arcDec1 q₁)
        ⟨1, .atomicSelect 1 f (.pos (.right q₂)) b⟩ =
      some (.step (arcDec2 q₁ q₂)) :=
  (arc_second_decrement_decomp q₁ 1 f _ b).trans
    ((arcRmwTry_congr (fun th hth => by
        have e := thOf_of_get hth
        subst e
        exact arc_second_decrement_prim q₁ q₂ h)).trans rfl)

/-- A second decrement at a timestamp that is not above the first
decrement is not enabled. -/
theorem arc_second_decrement_blocked (q₁ q₂ : PosDyadic)
    (h : PosDyadic.lt q₁ q₂ = false) (f : DenseTime) (b : Bool) :
    tryConcStepV2 (arcProg arcFenceTerm) (arcDec1 q₁)
        ⟨1, .atomicSelect 1 f (.pos (.right q₂)) b⟩ = none :=
  (arc_second_decrement_decomp q₁ 1 f _ b).trans
    ((arcRmwTry_congr (G' := fun _ _ _ _ _ _ _ _ _ _ => none)
      (fun th hth => by
        have e := thOf_of_get hth
        subst e
        exact arc_second_decrement_prim_blocked q₁ q₂ h)).trans rfl)

/-- No second `fetch_sub` choice re-reads the initial count `2` at a
timestamp that is not `.pos (.right _)`. -/
theorem arc_second_decrement_stale_low (q₁ : PosDyadic) (f : DenseTime)
    (b : Bool) :
    tryConcStepV2 (arcProg arcFenceTerm) (arcDec1 q₁)
        ⟨1, .atomicSelect 0 f .bot b⟩ = none ∧
      tryConcStepV2 (arcProg arcFenceTerm) (arcDec1 q₁)
        ⟨1, .atomicSelect 0 f (.pos .mid) b⟩ = none :=
  ⟨rfl, rfl⟩

/-- No second `fetch_sub` choice re-reads the initial count `2`: its write
interval would overlap `(tsA, .pos (.right q₁)]`. -/
theorem arc_second_decrement_stale (q₁ q : PosDyadic) (f : DenseTime)
    (b : Bool) :
    tryConcStepV2 (arcProg arcFenceTerm) (arcDec1 q₁)
        ⟨1, .atomicSelect 0 f (.pos (.left q)) b⟩ = none ∧
      tryConcStepV2 (arcProg arcFenceTerm) (arcDec1 q₁)
        ⟨1, .atomicSelect 0 f (.pos (.right q)) b⟩ = none :=
  ⟨rfl, rfl⟩

/-- A second `fetch_sub` reading the message of thread `0` is not enabled
at a timestamp that is not `.pos (.right _)`. -/
theorem arc_second_decrement_low (q₁ : PosDyadic) (f : DenseTime)
    (b : Bool) :
    tryConcStepV2 (arcProg arcFenceTerm) (arcDec1 q₁)
        ⟨1, .atomicSelect 1 f .bot b⟩ = none ∧
      tryConcStepV2 (arcProg arcFenceTerm) (arcDec1 q₁)
        ⟨1, .atomicSelect 1 f (.pos .mid) b⟩ = none :=
  ⟨rfl, rfl⟩

/-- A second `fetch_sub` reading the message of thread `0` is not enabled
at a timestamp `.pos (.left _)`, and the pool holds two messages. -/
theorem arc_second_decrement_left (q₁ q : PosDyadic) (m : Nat)
    (f t : DenseTime) (b : Bool) :
    tryConcStepV2 (arcProg arcFenceTerm) (arcDec1 q₁)
        ⟨1, .atomicSelect 1 f (.pos (.left q)) b⟩ = none ∧
      tryConcStepV2 (arcProg arcFenceTerm) (arcDec1 q₁)
        ⟨1, .atomicSelect (m + 2) f t b⟩ = none :=
  ⟨rfl, rfl⟩

/-- Every enabled second `fetch_sub` choice of thread `1` (every message
index, timestamp interval, and spurious-failure flag) reads the message
of thread `0` and writes a timestamp `.pos (.right q₂)` above it. -/
theorem arc_second_decrement_all (q₁ : PosDyadic) :
    ∀ (m : Nat) (f t : DenseTime) (b : Bool)
      (r : StepResult ConcurrentState TerminalOut),
      tryConcStepV2 (arcProg arcFenceTerm) (arcDec1 q₁)
        ⟨1, .atomicSelect m f t b⟩ = some r →
      ∃ q₂ : PosDyadic, PosDyadic.lt q₁ q₂ = true ∧
        r = .step (arcDec2 q₁ q₂)
  | 0, f, .bot, b, _, h =>
    (none_ne_some h (arc_second_decrement_stale_low q₁ f b).1).elim
  | 0, f, .pos .mid, b, _, h =>
    (none_ne_some h (arc_second_decrement_stale_low q₁ f b).2).elim
  | 0, f, .pos (.left q), b, _, h =>
    (none_ne_some h (arc_second_decrement_stale q₁ q f b).1).elim
  | 0, f, .pos (.right q), b, _, h =>
    (none_ne_some h (arc_second_decrement_stale q₁ q f b).2).elim
  | 1, f, .bot, b, _, h =>
    (none_ne_some h (arc_second_decrement_low q₁ f b).1).elim
  | 1, f, .pos .mid, b, _, h =>
    (none_ne_some h (arc_second_decrement_low q₁ f b).2).elim
  | 1, f, .pos (.left q), b, _, h =>
    (none_ne_some h
      (arc_second_decrement_left q₁ q 0 f .bot b).1).elim
  | 1, f, .pos (.right q₂), b, _, h =>
    match hq : PosDyadic.lt q₁ q₂ with
    | true =>
      ⟨q₂, hq, eq_step_of_try h (arc_second_decrement q₁ q₂ hq f b)⟩
    | false =>
      (none_ne_some h (arc_second_decrement_blocked q₁ q₂ hq f b)).elim
  | m + 2, f, t, b, _, h =>
    (none_ne_some h (arc_second_decrement_left q₁ .mid m f t b).2).elim

/-- Whether a step attempt is a `.step`. -/
@[expose] noncomputable def isStepB :
    Option (StepResult ConcurrentState TerminalOut) → Bool
  | some (.step _) => true
  | some (.done _) => false
  | some (.fault _) => false
  | none => false

/-- A step attempt that is a `.step` steps to `nextOf`. Checking the
hypothesis by `rfl` reduces the attempt once. -/
theorem try_eq_nextOf {p : Program} {s : ConcurrentState} {c : ConcChoice}
    (h : isStepB (tryConcStepV2 p s c) = true) :
    tryConcStepV2 p s c = some (.step (nextOf p s c)) := by
  dsimp only [nextOf]
  cases hx : tryConcStepV2 p s c with
  | none => rw [hx] at h; exact nomatch (h : false = true)
  | some r =>
    cases r with
    | step s' => rfl
    | done o => rw [hx] at h; exact nomatch (h : false = true)
    | fault k => rw [hx] at h; exact nomatch (h : false = true)

/-- Thread state `c` with the modification-order views of `r`. -/
@[expose] noncomputable def skelTh (c r : ConcThreadState) :
    ConcThreadState :=
  { c with
    moCur := r.moCur, moAcq := r.moAcq, moRel := r.moRel
    sHbCur := r.sHbCur, sHbAcq := r.sHbAcq, sHbRel := r.sHbRel }

/-- Two-thread state `c` with the modification-order views of the threads
of `r` and the shadow metadata of allocation `aid` of `r`. Every other
component is a component of `c`. When `c` is a closed term, reduction of a
step from `skelState aid c r` shares the work on the components of `c`,
which Lean caches for closed terms only. -/
@[expose] noncomputable def skelState (aid : AllocId)
    (c r : ConcurrentState) : ConcurrentState :=
  { c with
    concExtras := c.concExtras.map (fun e =>
      if Nat.beq e.allocId aid then getExtra r.concExtras aid else e)
    threads :=
      [skelTh (thOf c 0) (thOf r 0), skelTh (thOf c 1) (thOf r 1)] }

/-- `arcDec2` at the closed timestamps `tsB` and `tsC`. -/
@[expose] noncomputable def arcDec2C : ConcurrentState :=
  arcDec2 .mid (.right .mid)

/-- `arcDec2 q₁ q₂` depends on the timestamps only through the views of
its threads and the shadow metadata of the atomic word: every other
component is the component of the closed state `arcDec2C`. -/
theorem arcDec2_eq_skel (q₁ q₂ : PosDyadic) :
    arcDec2 q₁ q₂ = skelState 2 arcDec2C (arcDec2 q₁ q₂) := rfl

/-- State after thread `1` then branches on the old count `1`. -/
@[expose] noncomputable def arcTail1 (q₁ q₂ : PosDyadic) :
    ConcurrentState :=
  nextOf (arcProg arcFenceTerm)
    (skelState 2 arcDec2C (arcDec2 q₁ q₂)) stepT1

/-- State after thread `1` then runs `fence(Acquire)`. -/
@[expose] noncomputable def arcTail2 (q₁ q₂ : PosDyadic) :
    ConcurrentState :=
  nextOf (arcProg arcFenceTerm) (arcTail1 q₁ q₂) stepT1

/-- State after thread `1` then writes the payload. -/
@[expose] noncomputable def arcTail3 (q₁ q₂ : PosDyadic) :
    ConcurrentState :=
  nextOf (arcProg arcFenceTerm) (arcTail2 q₁ q₂) stepT1

/-- State after thread `1` then returns. -/
@[expose] noncomputable def arcTail4 (q₁ q₂ : PosDyadic) :
    ConcurrentState :=
  nextOf (arcProg arcFenceTerm) (arcTail3 q₁ q₂) stepT1

/-- State after thread `0` then branches on the old count `2`. -/
@[expose] noncomputable def arcTail5 (q₁ q₂ : PosDyadic) :
    ConcurrentState :=
  nextOf (arcProg arcFenceTerm) (arcTail4 q₁ q₂) stepT0

/-- After both decrements, thread `1` branches on the old count `1`, for
every timestamp pair. -/
theorem arc_tail_branch (q₁ q₂ : PosDyadic) :
    tryConcStepV2 (arcProg arcFenceTerm) (arcDec2 q₁ q₂) stepT1 =
      some (.step (arcTail1 q₁ q₂)) :=
  (congrArg (fun s => tryConcStepV2 (arcProg arcFenceTerm) s stepT1)
    (arcDec2_eq_skel q₁ q₂)).trans (try_eq_nextOf rfl)

/-- Thread `1` then runs `fence(Acquire)`, for every timestamp pair. -/
theorem arc_tail_fence (q₁ q₂ : PosDyadic) :
    tryConcStepV2 (arcProg arcFenceTerm) (arcTail1 q₁ q₂) stepT1 =
      some (.step (arcTail2 q₁ q₂)) := try_eq_nextOf rfl

/-- `Release`-to-`Acquire` handoff for every timestamp pair: after both
decrements, the branch, and `fence(Acquire)`, the final payload write of
thread `1` (the last decrementer) is a `.step`. It does not race with the
payload read that thread `0` took before its `Release` decrement. -/
theorem arc_tail_write (q₁ q₂ : PosDyadic) :
    tryConcStepV2 (arcProg arcFenceTerm) (arcTail2 q₁ q₂) stepT1 =
      some (.step (arcTail3 q₁ q₂)) := try_eq_nextOf rfl

/-- Thread `1` then returns, for every timestamp pair. -/
theorem arc_tail_return (q₁ q₂ : PosDyadic) :
    tryConcStepV2 (arcProg arcFenceTerm) (arcTail3 q₁ q₂) stepT1 =
      some (.step (arcTail4 q₁ q₂)) := try_eq_nextOf rfl

/-- Thread `0` then branches on the old count `2`, for every timestamp
pair. -/
theorem arc_tail_branch0 (q₁ q₂ : PosDyadic) :
    tryConcStepV2 (arcProg arcFenceTerm) (arcTail4 q₁ q₂) stepT0 =
      some (.step (arcTail5 q₁ q₂)) := try_eq_nextOf rfl

end Anneal.WeakMem.ConcurrentClientProofs

end
