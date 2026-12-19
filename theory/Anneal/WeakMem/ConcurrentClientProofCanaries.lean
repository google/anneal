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

namespace Anneal.WeakMem.ConcurrentClientProofCanaries

open Trusted.MirAst Trusted.MirSemantics Trusted.Concurrency
open Trusted.Framework
open Anneal.WeakMem.MirWpBridge
open Anneal.WeakMem.ConcurrentClientCanaries

/-!
# Positive `ConcurrentClientClaim` Proofs
(`Anneal.WeakMem.ConcurrentClientProofCanaries`)

A symbolic step bridge from `tryConcStepV2` to `ConcurrentClientClaim`, and
full positive claims for the three primitive models of
`Anneal.WeakMem.ConcurrentClientCanaries` in which the atomic word is
written.

## What this module proves

1. **Full positive claims (sections 16, 20, and 24).**
   `lockClient_ordAcquire_claim`, `onceClient_ordRelease_claim`, and
   `arcClient_arcFenceTerm_claim` are `ConcurrentClientClaim` proofs for
   the unmodified `lockProg ordAcquire`, `onceProg ordRelease`, and
   `arcProg arcFenceTerm` programs from their initial states (lock
   unlocked, once cell uninitialized, count `2`). Each covers every
   interleaving of the two threads and every message index, timestamp
   interval, and spurious-failure flag of every `.atomicSelect` choice,
   up to and including the states in which both threads have returned.
   For the lock this includes either thread winning the first
   `compare_exchange`, its critical section and unlock, and the other
   thread failing against the lock message or acquiring the lock after
   the unlock. For the once cell it includes the other thread loading
   the initial, busy, or published state, and failing its
   `compare_exchange` against the busy or the published message. For the
   arc it includes either decrement order and the `fence(Acquire)` and
   payload write of the last decrementer.
2. **Step bridge (sections 1 and 2).** `concWellFormedFromV2_of_tryInv` turns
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
3. **Step lemmas at a program point (section 10).** `try_na` and
   `na_step2` step a thread over a statement or terminator that is not an
   atomic access; `cas_at`, `load_at`, `store_at`, `fetchSub_at`, and
   `fence_step` step it over an atomic call. A hypothesis of such a lemma
   is a computation on one component that the step reads (the frame, the
   memory, the happens-before clock, the shadow metadata), so at a use
   site it is checked by `rfl` on closed terms and variables. The cost of
   a step does not depend on the symbolic timestamps of the state, on the
   other thread, or on the number of steps taken so far.
4. **Timestamp guards as `Bool` expressions (sections 9 and 11).** The
   `casOrc_*`, `loadOrc_*`, `storeOrc_*`, and `rmwOrc_*` lemmas evaluate a
   non-`SeqCst` `ORC11` primitive up to its timestamp guard. A row proof
   case-splits on the guard and discharges the enabled case with the
   `DenseTime` order lemmas of section 9 (`posLt_trans`, `maxR_of_lt`,
   `ltR_inv`), so it covers every timestamp choice without a case split on
   a timestamp.
5. **Explicit states (section 12).** `stE` and `stB` build a two-thread
   state with a payload byte and a one-byte atomic word from its clocks,
   message pool, views, and thread frames. The `*Prim` lemmas evaluate each
   gated primitive on such a state, and `ThRow.na`, `ThRow.atomic`, and
   `ThRow.any` assemble a thread row from step lemmas.
6. **State families (sections 13 to 15, 17 to 19, and 21 to 23).** For
   each client, program-point lemmas (`lk_p*`, `on_p*`, `ar_p*`), one
   transition lemma per outcome of each atomic access, a family of states
   indexed by the program points of both threads and the symbolic
   timestamps (`lkSt`, `onSt` and `onPre`, `arSt` and `arPre`), and an
   invariant over that family (`LkInv`, `OnInv`, `ArInv`) with one
   `SymRow2` per member (`lk_rows`, `on_rows`, `ar_rows`).
   `lock_wellFormed`, `once_wellFormed`, and `arc_wellFormed` are the
   resulting all-prefix safety theorems.
7. **Restricted results (sections 3 to 8).** Section 3 proves lock
   acquisition and exclusion of the second `compare_exchange` for every
   timestamp; `lock_first_acquire_0` and `lock_first_acquire_1` give the
   rows of the initial lock state. Sections 4 and 5 prove
   `onceReady_claim` and `lockHeld_claim`, whose preconditions pin an
   atomic word that no thread writes. Sections 6 and 7 hold order and
   message-pool lemmas and the `applyAtomic*Gated_eq_orc11` lemmas that
   remove the fail-closed `SeqCst` gate, which sections 9 to 12 use, and
   guard-free forward forms of the primitives under explicit `DenseTime`
   order hypotheses (`applyAtomic*Orc11_eq_fwd`). Section 8 takes the
   second `fetch_sub` of `arcProg arcFenceTerm` and five further steps of
   one schedule for every timestamp pair (`arc_second_decrement_all`,
   `arc_tail_write`); the full claim for the arc uses only its
   definitions `fetchRmwFinish` and `arcNext`.

## What this module does not prove

- The claims are safety claims: `ConcurrentClientClaim` rules out every
  `ConcStepV2` fault, including the fail-closed stuck-thread fault, in
  every reachable state. They do not state termination or a functional
  postcondition.
- Every client has exactly two threads and a precondition pinned to one
  caller memory and one argument list (`pinnedSpec`).
- The step lemmas of section 10 cover `compare_exchange`, `load`, `store`,
  `fetch_sub(1)` on a `u8` word, and `fence`, and the guard lemmas of
  section 11 cover a non-`SeqCst` ordering with a `Relaxed`
  `compare_exchange` failure ordering. The `*Prim` lemmas of section 12 are
  stated for the orderings that the three clients use and for a one-byte
  atomic word next to one payload byte. Other access widths, orderings, and
  memory shapes need new instances.
- A state family and its rows are written per client. No lemma derives an
  invariant from a program.
- Sections 4, 5, and 8 compare states by reduction of whole states. Lean
  caches `whnf` results for closed terms only, so the cost of that
  comparison grows with the number of steps taken, and a state with a
  symbolic timestamp is reduced again at every use. Sections 9 to 24 do
  not use that method.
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

/-! ## 9. `DenseTime` Order Lemmas for Symbolic Timestamps -/

theorem posLt_trans : ∀ (a b c : PosDyadic),
    PosDyadic.lt a b = true → PosDyadic.lt b c = true →
      PosDyadic.lt a c = true := by
  intro a
  induction a with
  | mid =>
    intro b c h1 h2
    cases b <;> cases c <;>
      first
      | rfl
      | exact nomatch (h1 : false = true)
      | exact nomatch (h2 : false = true)
  | left a ih =>
    intro b c h1 h2
    cases b <;> cases c <;>
      first
      | rfl
      | exact nomatch (h1 : false = true)
      | exact nomatch (h2 : false = true)
      | exact ih _ _ h1 h2
  | right a ih =>
    intro b c h1 h2
    cases b <;> cases c <;>
      first
      | rfl
      | exact nomatch (h1 : false = true)
      | exact nomatch (h2 : false = true)
      | exact ih _ _ h1 h2

theorem posLt_right_self : ∀ q : PosDyadic, PosDyadic.lt q (.right q) = true
  | .mid => rfl
  | .left _ => rfl
  | .right q => posLt_right_self q

/-- The timestamp `.pos (.right q)`. Every timestamp above `tsA` has this
form (`denseLt_tsA_inv`), and two such timestamps compare as their
`PosDyadic` arguments do. -/
@[expose] def tsR (q : PosDyadic) : DenseTime := .pos (.right q)

theorem maxR_of_lt {a b : PosDyadic} (h : PosDyadic.lt a b = true) :
    DenseTime.max (tsR a) (tsR b) = tsR b :=
  denseMax_of_lt h

theorem maxR_of_gt {a b : PosDyadic} (h : PosDyadic.lt a b = true) :
    DenseTime.max (tsR b) (tsR a) = tsR b :=
  denseMax_of_not_lt (posLt_asymm h)

theorem maxR_self (a : PosDyadic) : DenseTime.max (tsR a) (tsR a) = tsR a :=
  denseMax_of_not_lt (posLt_irrefl a)

/-- A timestamp above `tsR a` is `tsR b` for a `b` above `a`. -/
theorem ltR_inv (a : PosDyadic) :
    ∀ t : DenseTime, DenseTime.lt (tsR a) t = true →
      ∃ b : PosDyadic, t = tsR b ∧ PosDyadic.lt a b = true
  | .bot, h => nomatch (h : false = true)
  | .pos .mid, h => nomatch (h : false = true)
  | .pos (.left _), h => nomatch (h : false = true)
  | .pos (.right b), h => ⟨b, rfl, h⟩

/-- A timestamp above `tsA` is `tsR b`. -/
theorem ltA_inv :
    ∀ t : DenseTime, DenseTime.lt tsA t = true →
      ∃ b : PosDyadic, t = tsR b
  | .bot, h => nomatch (h : false = true)
  | .pos .mid, h => nomatch (h : false = true)
  | .pos (.left _), h => nomatch (h : false = true)
  | .pos (.right b), _ => ⟨b, rfl⟩

theorem posBeq_refl : ∀ p : PosDyadic, PosDyadic.beq p p = true
  | .mid => rfl
  | .left p => posBeq_refl p
  | .right p => posBeq_refl p

theorem denseLe_refl : ∀ t : DenseTime, DenseTime.le t t = true
  | .bot => rfl
  | .pos p => by
    change (PosDyadic.lt p p || PosDyadic.beq p p) = true
    rw [posLt_irrefl, posBeq_refl]
    rfl

theorem denseLe_of_lt {a b : DenseTime} (h : DenseTime.lt a b = true) :
    DenseTime.le a b = true := by
  dsimp only [DenseTime.le]
  rw [h]
  rfl

theorem or2_false : ∀ {a b : Bool}, (!a || !b) = false →
    a = true ∧ b = true
  | true, true, _ => ⟨rfl, rfl⟩
  | true, false, h => nomatch h
  | false, true, h => nomatch h
  | false, false, h => nomatch h

theorem or3_false : ∀ {a b c : Bool}, (!a || !b || !c) = false →
    a = true ∧ b = true ∧ c = true
  | true, true, true, _ => ⟨rfl, rfl, rfl⟩
  | true, true, false, h => nomatch h
  | true, false, true, h => nomatch h
  | true, false, false, h => nomatch h
  | false, true, true, h => nomatch h
  | false, true, false, h => nomatch h
  | false, false, true, h => nomatch h
  | false, false, false, h => nomatch h

/-- The address of the one-byte atomic word of every client in this
module (allocation `2`, offset `0`). -/
@[expose] def aW : AllocAddr := (2, 0)

theorem vset1 {x t y : DenseTime} (h : DenseTime.max x t = y) :
    moViewSet [(aW, x)] aW t = [(aW, y), (aW, t)] := by
  subst h
  rfl

theorem vset2 {x1 x2 t y1 y2 : DenseTime} (h1 : DenseTime.max x1 t = y1)
    (h2 : DenseTime.max x2 t = y2) :
    moViewSet [(aW, x1), (aW, x2)] aW t = [(aW, y1), (aW, y2), (aW, t)] := by
  subst h1
  subst h2
  rfl

theorem vset3 {x1 x2 x3 t y1 y2 y3 : DenseTime}
    (h1 : DenseTime.max x1 t = y1) (h2 : DenseTime.max x2 t = y2)
    (h3 : DenseTime.max x3 t = y3) :
    moViewSet [(aW, x1), (aW, x2), (aW, x3)] aW t =
      [(aW, y1), (aW, y2), (aW, y3), (aW, t)] := by
  subst h1
  subst h2
  subst h3
  rfl

/-- Joining a two-entry view of one timestamp into the empty view. -/
theorem vjoin2_nil {x y : DenseTime} (h : DenseTime.max x x = y) :
    moViewJoin [(aW, x), (aW, x)] [] = [(aW, y), (aW, x)] := by
  subst h
  rfl

theorem vget1R (a : PosDyadic) : moViewGet [(aW, tsR a)] aW = tsR a := rfl

theorem vget2R (a : PosDyadic) :
    moViewGet [(aW, tsR a), (aW, tsR a)] aW = tsR a :=
  maxR_self a

theorem vget3R (a : PosDyadic) :
    moViewGet [(aW, tsR a), (aW, tsR a), (aW, tsR a)] aW = tsR a :=
  (congrArg (DenseTime.max (tsR a)) (maxR_self a)).trans (maxR_self a)

/-! ## 10. Step Lemmas at a Program Point

Each lemma of this section rewrites one `tryConcStepV2` step of one thread
from the statement or terminator at its program counter. A hypothesis is a
computation on a component of the state that the step reads (the frame,
the memory, the happens-before clock, the shadow metadata), never on the
whole state. At a use site those components are closed terms or variables,
so each hypothesis is checked by `rfl` in a time that does not depend on
the symbolic timestamps of the state, on the other thread, or on the
number of steps taken so far. -/

/-- Program point `i` of `bb` is not an atomic access, not a direct call,
and not an `osSync` terminator. -/
@[expose] def NaPoint (bb : BasicBlock) (i : Nat) : Prop :=
  Nat.beq i bb.statements.length = false ∨
    ((∀ (op : CoreCallOp) (args : List Operand) (dst : Place)
        (tgt : Option BasicBlockId) (uw : UnwindAction),
        bb.terminator = .coreCall op args dst tgt uw →
          isAtomicCoreOp op = false) ∧
      (∀ (callee : DefId) (args : List Operand) (dst : Place)
        (tgt : Option BasicBlockId) (uw : UnwindAction),
        bb.terminator = .call callee args dst tgt uw → False) ∧
      (∀ (eff : FutexEff) (args : List Operand) (dst : Place)
        (tgt : Option BasicBlockId) (uw : UnwindAction),
        bb.terminator = .osSync eff args dst tgt uw → False))

/-- At a non-atomic program point, `.stepNormal` is the non-atomic step
and no `.atomicSelect` choice is enabled. -/
theorem try_na {p : Program} {s : ConcurrentState} {tid : ThreadId}
    {th : ConcThreadState} {frame : FrameState} {rest : List FrameState}
    {body : Body} {bb : BasicBlock}
    (hTh : listGet? s.threads tid = some th)
    (hAct : th.status = .active)
    (hFr : th.frames = frame :: rest)
    (hBody : Trusted.MirSemantics.getElem? p.bodies frame.defId = some body)
    (hBB : Trusted.MirSemantics.getElem? body.basicBlocks frame.blockIdx =
      some bb)
    (hPt : NaPoint bb frame.stmtIdx) :
    tryConcStepV2 p s ⟨tid, .stepNormal⟩ =
        some (evalNonAtomicConcStepV2 p tid s th) ∧
      ∀ (m : Nat) (f t : DenseTime) (b : Bool),
        tryConcStepV2 p s ⟨tid, .atomicSelect m f t b⟩ = none := by
  dsimp only [tryConcStepV2]
  rw [hTh]; dsimp only
  rw [hAct]; dsimp only
  rw [hFr]; dsimp only
  rw [hBody]; dsimp only
  rw [hBB]; dsimp only
  cases hPt with
  | inl h =>
    rw [h]
    exact ⟨rfl, fun _ _ _ _ => rfl⟩
  | inr h =>
    cases hI : Nat.beq frame.stmtIdx bb.statements.length with
    | false => exact ⟨rfl, fun _ _ _ _ => rfl⟩
    | true =>
      cases hT : bb.terminator with
      | coreCall op args dst tgt uw =>
        dsimp only
        rw [h.1 op args dst tgt uw hT]
        exact ⟨rfl, fun _ _ _ _ => rfl⟩
      | osSync eff args dst tgt uw =>
        exact (h.2.2 eff args dst tgt uw hT).elim
      | _ => exact ⟨rfl, fun _ _ _ _ => rfl⟩

/-- A non-atomic step whose sequential step is a `.step`. -/
theorem na_eval_step {p : Program} {tid : ThreadId} {s : ConcurrentState}
    {th : ConcThreadState} {frame : FrameState} {rest : List FrameState}
    {body : Body} {bb : BasicBlock} {accs : List MemAccess}
    {ex1 : List AllocConcExtra} {seqNext : State}
    (hFr : th.frames = frame :: rest)
    (hBody : Trusted.MirSemantics.getElem? p.bodies frame.defId = some body)
    (hBB : Trusted.MirSemantics.getElem? body.basicBlocks frame.blockIdx =
      some bb)
    (hPt : NaPoint bb frame.stmtIdx)
    (hAcc : stepAccessesV2 p body frame rest s.mem = .ok accs)
    (hEx : applyMemAccesses tid th.hbClocks.hbCur accs s.concExtras =
      .ok ex1)
    (hSeq : evalStepV2 p
      { frames := frame :: rest, callerMem := s.callerMem, mem := s.mem } =
      .step seqNext)
    (hWe : th.waitEpisodeDepth = none) :
    evalNonAtomicConcStepV2 p tid s th =
      .step { s with
        mem := seqNext.mem
        callerMem := seqNext.callerMem
        concExtras := syncExtrasWithMem seqNext.mem ex1
        threads := listSet s.threads tid
          (tickThreadHb { th with frames := seqNext.frames }) } := by
  dsimp only [evalNonAtomicConcStepV2]
  rw [hFr]; dsimp only
  rw [hBody]; dsimp only
  rw [hAcc]; dsimp only
  rw [hEx]; dsimp only
  rw [hBB]; dsimp only
  cases hPt with
  | inl h =>
    rw [h, hSeq]
    dsimp only [settleWaitEpisode]
    rw [hWe]
    rfl
  | inr h =>
    cases hI : Nat.beq frame.stmtIdx bb.statements.length with
    | false =>
      rw [hSeq]
      dsimp only [settleWaitEpisode]
      rw [hWe]
      rfl
    | true =>
      cases hT : bb.terminator with
      | call callee args dst tgt uw =>
        exact (h.2.1 callee args dst tgt uw hT).elim
      | _ =>
        rw [hSeq]
        dsimp only [settleWaitEpisode]
        rw [hWe]
        rfl

/-- A non-atomic step whose sequential step is a `.done`: the thread
finishes. -/
theorem na_eval_done {p : Program} {tid : ThreadId} {s : ConcurrentState}
    {th : ConcThreadState} {frame : FrameState} {rest : List FrameState}
    {body : Body} {bb : BasicBlock} {accs : List MemAccess}
    {ex1 : List AllocConcExtra} {out : TerminalOut}
    (hFr : th.frames = frame :: rest)
    (hBody : Trusted.MirSemantics.getElem? p.bodies frame.defId = some body)
    (hBB : Trusted.MirSemantics.getElem? body.basicBlocks frame.blockIdx =
      some bb)
    (hPt : NaPoint bb frame.stmtIdx)
    (hAcc : stepAccessesV2 p body frame rest s.mem = .ok accs)
    (hEx : applyMemAccesses tid th.hbClocks.hbCur accs s.concExtras =
      .ok ex1)
    (hSeq : evalStepV2 p
      { frames := frame :: rest, callerMem := s.callerMem, mem := s.mem } =
      .done out)
    (hWe : th.waitEpisodeDepth = none) :
    evalNonAtomicConcStepV2 p tid s th =
      .step { s with
        concExtras := syncExtrasWithMem s.mem ex1
        threads := listSet s.threads tid
          (tickThreadHb { th with frames := [], status := .finished out }) } :=
    by
  dsimp only [evalNonAtomicConcStepV2]
  rw [hFr]; dsimp only
  rw [hBody]; dsimp only
  rw [hAcc]; dsimp only
  rw [hEx]; dsimp only
  rw [hBB]; dsimp only
  cases hPt with
  | inl h =>
    rw [h, hSeq]
    dsimp only [settleWaitEpisode]
    rw [hWe]
    rfl
  | inr h =>
    cases hI : Nat.beq frame.stmtIdx bb.statements.length with
    | false =>
      rw [hSeq]
      dsimp only [settleWaitEpisode]
      rw [hWe]
      rfl
    | true =>
      cases hT : bb.terminator with
      | call callee args dst tgt uw =>
        exact (h.2.1 callee args dst tgt uw hT).elim
      | _ =>
        rw [hSeq]
        dsimp only [settleWaitEpisode]
        rw [hWe]
        rfl

/-- Thread id of the thread at position `b` of a two-thread state. -/
@[expose] def tidOf (b : Bool) : ThreadId :=
  match b with
  | false => 0
  | true => 1

/-- Thread list of a two-thread state with `th` at position `b`. -/
@[expose] noncomputable def pair (b : Bool) (th o : ConcThreadState) :
    List ConcThreadState :=
  match b with
  | false => [th, o]
  | true => [o, th]

/-- Thread state without `SeqCst` views and without a release fence. -/
@[expose] noncomputable def mkTh (tid : ThreadId) (fr : List FrameState)
    (mc ma : MoView) (hb hfa : HbClock) (st : ConcThreadStatus)
    (mx : Bool) : ConcThreadState :=
  ⟨tid, fr, mc, ma, [], [], [], [], ⟨hb, hfa, []⟩, st, mx, false, none⟩

/-- Non-atomic `.step` of the thread at position `b` of a two-thread
state. The step reads the frame, the memory, the clock `hb`, and the
shadow metadata `exs`, and no other component. -/
theorem na_step2 (b : Bool) {p : Program} {mem mem' : MemoryState}
    {cm cm' : CallerMemory} {exs ex1 exs' : List AllocConcExtra}
    {o : ConcThreadState} {frame : FrameState}
    {rest frames' : List FrameState} {mc ma : MoView} {hb hb' hfa : HbClock}
    {mx : Bool} {body : Body} {bb : BasicBlock} {accs : List MemAccess}
    (hBody : Trusted.MirSemantics.getElem? p.bodies frame.defId = some body)
    (hBB : Trusted.MirSemantics.getElem? body.basicBlocks frame.blockIdx =
      some bb)
    (hPt : NaPoint bb frame.stmtIdx)
    (hAcc : stepAccessesV2 p body frame rest mem = .ok accs)
    (hEx : applyMemAccesses (tidOf b) hb accs exs = .ok ex1)
    (hSeq : evalStepV2 p ⟨frame :: rest, cm, mem⟩ =
      .step ⟨frames', cm', mem'⟩)
    (hSync : syncExtrasWithMem mem' ex1 = exs')
    (hTick : hbTick hb (tidOf b) = hb') :
    tryConcStepV2 p
        ⟨mem, cm, exs,
          pair b (mkTh (tidOf b) (frame :: rest) mc ma hb hfa .active mx) o,
          [], []⟩ ⟨tidOf b, .stepNormal⟩ =
      some (.step ⟨mem', cm', exs',
        pair b (mkTh (tidOf b) frames' mc ma hb' hfa .active mx) o,
        [], []⟩) := by
  subst hSync
  subst hTick
  cases b with
  | false =>
    exact (try_na (s := ⟨mem, cm, exs,
        [mkTh 0 (frame :: rest) mc ma hb hfa .active mx, o], [], []⟩)
        (tid := 0)
        (th := mkTh 0 (frame :: rest) mc ma hb hfa .active mx)
        rfl rfl rfl hBody hBB hPt).1.trans
      (congrArg some (na_eval_step (seqNext := ⟨frames', cm', mem'⟩) rfl
        hBody hBB hPt hAcc hEx hSeq rfl))
  | true =>
    exact (try_na (s := ⟨mem, cm, exs,
        [o, mkTh 1 (frame :: rest) mc ma hb hfa .active mx], [], []⟩)
        (tid := 1)
        (th := mkTh 1 (frame :: rest) mc ma hb hfa .active mx)
        rfl rfl rfl hBody hBB hPt).1.trans
      (congrArg some (na_eval_step (seqNext := ⟨frames', cm', mem'⟩) rfl
        hBody hBB hPt hAcc hEx hSeq rfl))

/-- Non-atomic `.done` of the thread at position `b`: the thread
finishes with `out`. -/
theorem na_done2 (b : Bool) {p : Program} {mem : MemoryState}
    {cm : CallerMemory} {exs ex1 exs' : List AllocConcExtra}
    {o : ConcThreadState} {frame : FrameState} {rest : List FrameState}
    {mc ma : MoView} {hb hb' hfa : HbClock} {mx : Bool} {body : Body}
    {bb : BasicBlock} {accs : List MemAccess} {out : TerminalOut}
    (hBody : Trusted.MirSemantics.getElem? p.bodies frame.defId = some body)
    (hBB : Trusted.MirSemantics.getElem? body.basicBlocks frame.blockIdx =
      some bb)
    (hPt : NaPoint bb frame.stmtIdx)
    (hAcc : stepAccessesV2 p body frame rest mem = .ok accs)
    (hEx : applyMemAccesses (tidOf b) hb accs exs = .ok ex1)
    (hSeq : evalStepV2 p ⟨frame :: rest, cm, mem⟩ = .done out)
    (hSync : syncExtrasWithMem mem ex1 = exs')
    (hTick : hbTick hb (tidOf b) = hb') :
    tryConcStepV2 p
        ⟨mem, cm, exs,
          pair b (mkTh (tidOf b) (frame :: rest) mc ma hb hfa .active mx) o,
          [], []⟩ ⟨tidOf b, .stepNormal⟩ =
      some (.step ⟨mem, cm, exs',
        pair b (mkTh (tidOf b) [] mc ma hb' hfa (.finished out) mx) o,
        [], []⟩) := by
  subst hSync
  subst hTick
  cases b with
  | false =>
    exact (try_na (s := ⟨mem, cm, exs,
        [mkTh 0 (frame :: rest) mc ma hb hfa .active mx, o], [], []⟩)
        (tid := 0)
        (th := mkTh 0 (frame :: rest) mc ma hb hfa .active mx)
        rfl rfl rfl hBody hBB hPt).1.trans
      (congrArg some (na_eval_done rfl hBody hBB hPt hAcc hEx hSeq rfl))
  | true =>
    exact (try_na (s := ⟨mem, cm, exs,
        [o, mkTh 1 (frame :: rest) mc ma hb hfa .active mx], [], []⟩)
        (tid := 1)
        (th := mkTh 1 (frame :: rest) mc ma hb hfa .active mx)
        rfl rfl rfl hBody hBB hPt).1.trans
      (congrArg some (na_eval_done rfl hBody hBB hPt hAcc hEx hSeq rfl))

/-- No `.atomicSelect` choice of the thread at position `b` is enabled at
a non-atomic program point. -/
theorem na_sel2 (b : Bool) {p : Program} {mem : MemoryState}
    {cm : CallerMemory} {exs : List AllocConcExtra} {o : ConcThreadState}
    {frame : FrameState} {rest : List FrameState} {mc ma : MoView}
    {hb hfa : HbClock} {mx : Bool} {body : Body} {bb : BasicBlock}
    (hBody : Trusted.MirSemantics.getElem? p.bodies frame.defId = some body)
    (hBB : Trusted.MirSemantics.getElem? body.basicBlocks frame.blockIdx =
      some bb)
    (hPt : NaPoint bb frame.stmtIdx) (m : Nat) (f t : DenseTime)
    (sp : Bool) :
    tryConcStepV2 p
        ⟨mem, cm, exs,
          pair b (mkTh (tidOf b) (frame :: rest) mc ma hb hfa .active mx) o,
          [], []⟩ ⟨tidOf b, .atomicSelect m f t sp⟩ = none := by
  cases b with
  | false =>
    exact (try_na (s := ⟨mem, cm, exs,
        [mkTh 0 (frame :: rest) mc ma hb hfa .active mx, o], [], []⟩)
        (tid := 0)
        (th := mkTh 0 (frame :: rest) mc ma hb hfa .active mx)
        rfl rfl rfl hBody hBB hPt).2 m f t sp
  | true =>
    exact (try_na (s := ⟨mem, cm, exs,
        [o, mkTh 1 (frame :: rest) mc ma hb hfa .active mx], [], []⟩)
        (tid := 1)
        (th := mkTh 1 (frame :: rest) mc ma hb hfa .active mx)
        rfl rfl rfl hBody hBB hPt).2 m f t sp

/-- No choice of a finished thread is enabled. -/
theorem fin2 (b : Bool) {p : Program} {mem : MemoryState}
    {cm : CallerMemory} {exs : List AllocConcExtra} {o : ConcThreadState}
    {fr : List FrameState} {mc ma : MoView} {hb hfa : HbClock}
    {out : TerminalOut} {mx : Bool} {g : MoView} (a : ConcThreadAction) :
    tryConcStepV2 p
        ⟨mem, cm, exs,
          pair b (mkTh (tidOf b) fr mc ma hb hfa (.finished out) mx) o,
          g, []⟩
        ⟨tidOf b, a⟩ = none := by
  cases b <;> rfl

theorem fin2_inactive (b : Bool) {mem : MemoryState} {cm : CallerMemory}
    {exs : List AllocConcExtra} {o : ConcThreadState}
    {fr : List FrameState} {mc ma : MoView} {hb hfa : HbClock}
    {out : TerminalOut} {mx : Bool} {g : MoView} :
    threadActiveB
        ⟨mem, cm, exs,
          pair b (mkTh (tidOf b) fr mc ma hb hfa (.finished out) mx) o,
          g, []⟩
        (tidOf b) = false := by
  cases b <;> rfl

/-- A two-thread state has no thread with an id `≥ 2`. -/
theorem big2 (b : Bool) {p : Program} {mem : MemoryState}
    {cm : CallerMemory} {exs : List AllocConcExtra}
    {th o : ConcThreadState} {g : MoView} (n : Nat)
    (a : ConcThreadAction) :
    tryConcStepV2 p ⟨mem, cm, exs, pair b th o, g, []⟩ ⟨n + 2, a⟩ =
      none := by
  cases b <;> rfl

theorem big2_inactive (b : Bool) {mem : MemoryState} {cm : CallerMemory}
    {exs : List AllocConcExtra} {th o : ConcThreadState} {g : MoView}
    (n : Nat) :
    threadActiveB ⟨mem, cm, exs, pair b th o, g, []⟩ (n + 2) = false := by
  cases b <;> rfl

/-- At the terminator of an atomic `CoreCallOp`, every choice of the
thread is `evalAtomicConcCallV2`. -/
theorem try_atomic {p : Program} {s : ConcurrentState} {tid : ThreadId}
    {th : ConcThreadState} {frame : FrameState} {rest : List FrameState}
    {body : Body} {bb : BasicBlock} {op : CoreCallOp} {args : List Operand}
    {dst : Place} {tgt : Option BasicBlockId} {uw : UnwindAction}
    (a : ConcThreadAction)
    (hTh : listGet? s.threads tid = some th)
    (hAct : th.status = .active)
    (hFr : th.frames = frame :: rest)
    (hBody : Trusted.MirSemantics.getElem? p.bodies frame.defId = some body)
    (hBB : Trusted.MirSemantics.getElem? body.basicBlocks frame.blockIdx =
      some bb)
    (hI : Nat.beq frame.stmtIdx bb.statements.length = true)
    (hT : bb.terminator = .coreCall op args dst tgt uw)
    (hOp : isAtomicCoreOp op = true) :
    tryConcStepV2 p s ⟨tid, a⟩ =
      evalAtomicConcCallV2 tid body frame s th a op args dst tgt := by
  dsimp only [tryConcStepV2]
  rw [hTh]; dsimp only
  rw [hAct]; dsimp only
  rw [hFr]; dsimp only
  rw [hBody]; dsimp only
  rw [hBB]; dsimp only
  rw [hI, hT]; dsimp only
  rw [hOp]
  rfl

/-- The common tail of every atomic step: the argument reads, the write of
the call result, and the new state. -/
theorem finish_step {tid : ThreadId} {body : Body} {frame : FrameState}
    {s : ConcurrentState} {th : ConcThreadState} {locals1 : List LocalSlot}
    {accs : List MemAccess} {dst : Place} {tgt : Option BasicBlockId}
    {retVal : Val} {ex2 ex1' ex2' : List AllocConcExtra} {th' : ConcThreadState}
    {g' : MoView} {frame' : FrameState} {mem2 memF : MemoryState}
    {dstAccs : List MemAccess} {s' : ConcurrentState}
    (h1 : applyMemAccesses tid th.hbClocks.hbCur accs ex2 = .ok ex1')
    (h2 : writeCallResultV2 body frame mem2 locals1 dst retVal tgt =
      .ok (frame', memF, dstAccs))
    (h3 : applyMemAccesses tid th'.hbClocks.hbCur dstAccs ex1' = .ok ex2')
    (hOut : { s with
        mem := memF
        concExtras := syncExtrasWithMem memF ex2'
        threads := listSet s.threads tid
          (tickThreadHb { th' with frames := frame' :: th.frames.drop 1 })
        sGlobalSc := g' } = s') :
    finishAtomicConcStepV2 tid body frame s th locals1 accs dst tgt retVal
        mem2 ex2 th' g' = .step s' := by
  subst hOut
  dsimp only [finishAtomicConcStepV2]
  rw [h1]; dsimp only
  rw [h2]; dsimp only
  rw [h3]

/-! ### `compare_exchange` -/

/-- `bytesMatch` of a `compare_exchange` against `expVal`. -/
@[expose] noncomputable def casMatch (inner : MirTy) (expVal : Val)
    (bs : List AllocByte) : Except FaultKind Bool :=
  match decodeValV2 profileV2TargetEndian inner bs with
  | .error k => .error k
  | .ok none => .error .undefined
  | .ok (some curVal) =>
    match atomicValsEqual curVal expVal with
    | none => .error .unsupported
    | some matched => .ok matched

/-- Continuation of an atomic `compare_exchange` after its gated
primitive. -/
@[expose] noncomputable def casFinish (inner : MirTy) (tid : ThreadId)
    (body : Body) (frame : FrameState) (s : ConcurrentState)
    (th : ConcThreadState) (locals1 : List LocalSlot)
    (accs : List MemAccess) (dst : Place) (target : Option BasicBlockId) :
    Option (Except FaultKind
      (Bool × List AllocByte × MemoryState × List AllocConcExtra ×
        ConcThreadState × MoView)) →
      Option (StepResult ConcurrentState TerminalOut)
  | none => none
  | some (.error k) => some (.fault k)
  | some (.ok (succeeded, oldBs, mem2, ex2, th', g')) =>
    match decodeValV2 profileV2TargetEndian inner oldBs with
    | .error k => some (.fault k)
    | .ok none => some (.fault .undefined)
    | .ok (some curVal) =>
      some (finishAtomicConcStepV2 tid body frame s th locals1 accs dst
        target
        (if succeeded then .adtVal 0 (.tuple [curVal])
          else .adtVal 1 (.tuple [curVal]))
        mem2 ex2 th' g')

theorem evalCas_eq {tid : ThreadId} {body : Body} {frame : FrameState}
    {s : ConcurrentState} {th : ConcThreadState} {inner : MirTy}
    {args : List Operand} {dst : Place} {target : Option BasicBlockId}
    {ptr : PtrVal} {argInner expTy newTy : MirTy}
    {expVal newVal succVal failVal : Val} {et1 et2 : EnumTy}
    {locals1 : List LocalSlot} {mem1 : MemoryState} {e : AdtEnumLayout}
    {vs : List MirTy} {succOrd failOrd : AtomicOrdering} {aid : AllocId}
    {lay : LayoutData} {newBytes : List AllocByte}
    (hArgs : evalArgOperandsV2 body.locals frame.locals s.mem args =
      .ok ([(.ref .shared (.atomic argInner), .ptr ptr), (expTy, expVal),
        (newTy, newVal), (.enum et1, succVal), (.enum et2, failVal)],
        locals1, mem1))
    (hDst : placeStaticTyV2 body.locals dst = some (.adtEnum e vs))
    (hChk : (!isAtomicElemTyV2 inner || !MirTy.beq inner argInner ||
      !MirTy.beq expTy inner || !MirTy.beq newTy inner ||
      !adtResultShapeV2 inner inner vs) = false)
    (hSucc : decodeAtomicOrdV2 succVal = .ok succOrd)
    (hFail : decodeAtomicOrdV2 failVal = .ok failOrd)
    (hRef : refValidInMem mem1 .shared (.atomic inner) (.ptr ptr) = .ok ())
    (hAid : ptr.allocId = some aid)
    (hLay : layoutOfTyV2 inner = some lay)
    (hEnc : encodeValV2 profileV2TargetEndian inner newVal = .ok newBytes) :
    (evalAtomicConcCallV2 tid body frame s th .stepNormal
        (.atomicCompareExchange inner) args dst target = none) ∧
    ∀ (m : Nat) (f t : DenseTime) (b : Bool),
      evalAtomicConcCallV2 tid body frame s th (.atomicSelect m f t b)
          (.atomicCompareExchange inner) args dst target =
        casFinish inner tid body frame s th locals1
          (operandsReadAccesses body.locals frame.locals s.mem args) dst
          target
          (applyAtomicCasGated false tid succOrd failOrd aid
            ptr.offsetBytes.toNat lay.size m t b (casMatch inner expVal)
            newBytes { s with mem := mem1 } th) := by
  dsimp only [evalAtomicConcCallV2]
  rw [hArgs, hDst]; dsimp only
  rw [hChk, hSucc, hFail]; dsimp only
  rw [hRef, hAid, hLay, hEnc]
  exact ⟨rfl, fun _ _ _ _ => rfl⟩

/-- A strong `compare_exchange` program point: an `.atomicSelect` choice
is the continuation `casFinish` of the gated primitive. -/
theorem cas_at {p : Program} {s s1 : ConcurrentState} {tid : ThreadId}
    {th : ConcThreadState} {frame : FrameState} {rest : List FrameState}
    {body : Body} {bb : BasicBlock} {args : List Operand} {dst : Place}
    {tgt : Option BasicBlockId} {uw : UnwindAction}
    {inner : MirTy} {ptr : PtrVal} {argInner expTy newTy : MirTy}
    {expVal newVal succVal failVal : Val} {et1 et2 : EnumTy}
    {locals1 : List LocalSlot} {mem1 : MemoryState} {e : AdtEnumLayout}
    {vs : List MirTy} {succOrd failOrd : AtomicOrdering} {aid : AllocId}
    {lay : LayoutData} {newBytes : List AllocByte} {off sz : Nat}
    {accs : List MemAccess} {m : Nat} {f t : DenseTime} {b : Bool}
    (hTh : listGet? s.threads tid = some th)
    (hAct : th.status = .active)
    (hFr : th.frames = frame :: rest)
    (hBody : Trusted.MirSemantics.getElem? p.bodies frame.defId = some body)
    (hBB : Trusted.MirSemantics.getElem? body.basicBlocks frame.blockIdx =
      some bb)
    (hI : Nat.beq frame.stmtIdx bb.statements.length = true)
    (hT : bb.terminator =
      .coreCall (.atomicCompareExchange inner) args dst tgt uw)
    (hArgs : evalArgOperandsV2 body.locals frame.locals s.mem args =
      .ok ([(.ref .shared (.atomic argInner), .ptr ptr), (expTy, expVal),
        (newTy, newVal), (.enum et1, succVal), (.enum et2, failVal)],
        locals1, mem1))
    (hDst : placeStaticTyV2 body.locals dst = some (.adtEnum e vs))
    (hChk : (!isAtomicElemTyV2 inner || !MirTy.beq inner argInner ||
      !MirTy.beq expTy inner || !MirTy.beq newTy inner ||
      !adtResultShapeV2 inner inner vs) = false)
    (hSucc : decodeAtomicOrdV2 succVal = .ok succOrd)
    (hFail : decodeAtomicOrdV2 failVal = .ok failOrd)
    (hRef : refValidInMem mem1 .shared (.atomic inner) (.ptr ptr) = .ok ())
    (hAid : ptr.allocId = some aid)
    (hLay : layoutOfTyV2 inner = some lay)
    (hEnc : encodeValV2 profileV2TargetEndian inner newVal = .ok newBytes)
    (hOff : ptr.offsetBytes.toNat = off)
    (hSz : lay.size = sz)
    (hAccs : operandsReadAccesses body.locals frame.locals s.mem args = accs)
    (hS1 : { s with mem := mem1 } = s1) :
    tryConcStepV2 p s ⟨tid, .atomicSelect m f t b⟩ =
      casFinish inner tid body frame s th locals1 accs dst tgt
        (applyAtomicCasGated false tid succOrd failOrd aid off sz m t b
          (casMatch inner expVal) newBytes s1 th) := by
  subst hOff
  subst hSz
  subst hAccs
  subst hS1
  exact (try_atomic _ hTh hAct hFr hBody hBB hI hT rfl).trans
    ((evalCas_eq hArgs hDst hChk hSucc hFail hRef hAid hLay hEnc).2 m f t b)

/-- `.stepNormal` is not enabled at a `compare_exchange`. -/
theorem cas_at_normal {p : Program} {s : ConcurrentState} {tid : ThreadId}
    {th : ConcThreadState} {frame : FrameState} {rest : List FrameState}
    {body : Body} {bb : BasicBlock} {args : List Operand} {dst : Place}
    {tgt : Option BasicBlockId} {uw : UnwindAction}
    {inner : MirTy} {ptr : PtrVal} {argInner expTy newTy : MirTy}
    {expVal newVal succVal failVal : Val} {et1 et2 : EnumTy}
    {locals1 : List LocalSlot} {mem1 : MemoryState} {e : AdtEnumLayout}
    {vs : List MirTy} {succOrd failOrd : AtomicOrdering} {aid : AllocId}
    {lay : LayoutData} {newBytes : List AllocByte}
    (hTh : listGet? s.threads tid = some th)
    (hAct : th.status = .active)
    (hFr : th.frames = frame :: rest)
    (hBody : Trusted.MirSemantics.getElem? p.bodies frame.defId = some body)
    (hBB : Trusted.MirSemantics.getElem? body.basicBlocks frame.blockIdx =
      some bb)
    (hI : Nat.beq frame.stmtIdx bb.statements.length = true)
    (hT : bb.terminator =
      .coreCall (.atomicCompareExchange inner) args dst tgt uw)
    (hArgs : evalArgOperandsV2 body.locals frame.locals s.mem args =
      .ok ([(.ref .shared (.atomic argInner), .ptr ptr), (expTy, expVal),
        (newTy, newVal), (.enum et1, succVal), (.enum et2, failVal)],
        locals1, mem1))
    (hDst : placeStaticTyV2 body.locals dst = some (.adtEnum e vs))
    (hChk : (!isAtomicElemTyV2 inner || !MirTy.beq inner argInner ||
      !MirTy.beq expTy inner || !MirTy.beq newTy inner ||
      !adtResultShapeV2 inner inner vs) = false)
    (hSucc : decodeAtomicOrdV2 succVal = .ok succOrd)
    (hFail : decodeAtomicOrdV2 failVal = .ok failOrd)
    (hRef : refValidInMem mem1 .shared (.atomic inner) (.ptr ptr) = .ok ())
    (hAid : ptr.allocId = some aid)
    (hLay : layoutOfTyV2 inner = some lay)
    (hEnc : encodeValV2 profileV2TargetEndian inner newVal =
      .ok newBytes) :
    tryConcStepV2 p s ⟨tid, .stepNormal⟩ = none :=
  (try_atomic _ hTh hAct hFr hBody hBB hI hT rfl).trans
    (evalCas_eq hArgs hDst hChk hSucc hFail hRef hAid hLay hEnc).1

/-- A `compare_exchange` whose gated primitive returns `.ok` is a
`.step`. -/
theorem casFinish_step {inner : MirTy} {tid : ThreadId} {body : Body}
    {frame : FrameState} {s : ConcurrentState} {th : ConcThreadState}
    {locals1 : List LocalSlot} {accs : List MemAccess} {dst : Place}
    {tgt : Option BasicBlockId}
    {r : Option (Except FaultKind
      (Bool × List AllocByte × MemoryState × List AllocConcExtra ×
        ConcThreadState × MoView))}
    {succ : Bool} {oldBs : List AllocByte} {curVal : Val}
    {ex2 ex1' ex2' : List AllocConcExtra} {th' : ConcThreadState}
    {g' : MoView} {frame' : FrameState} {mem2 memF : MemoryState}
    {dstAccs : List MemAccess} {s' : ConcurrentState}
    (hPrim : r = some (.ok (succ, oldBs, mem2, ex2, th', g')))
    (hDec : decodeValV2 profileV2TargetEndian inner oldBs =
      .ok (some curVal))
    (h1 : applyMemAccesses tid th.hbClocks.hbCur accs ex2 = .ok ex1')
    (h2 : writeCallResultV2 body frame mem2 locals1 dst
        (if succ then .adtVal 0 (.tuple [curVal])
          else .adtVal 1 (.tuple [curVal])) tgt =
      .ok (frame', memF, dstAccs))
    (h3 : applyMemAccesses tid th'.hbClocks.hbCur dstAccs ex1' = .ok ex2')
    (hOut : { s with
        mem := memF
        concExtras := syncExtrasWithMem memF ex2'
        threads := listSet s.threads tid
          (tickThreadHb { th' with frames := frame' :: th.frames.drop 1 })
        sGlobalSc := g' } = s') :
    casFinish inner tid body frame s th locals1 accs dst tgt r =
      some (.step s') := by
  subst hPrim
  dsimp only [casFinish]
  rw [hDec]; dsimp only
  rw [finish_step h1 h2 h3 hOut]

/-- A `compare_exchange` whose gated primitive is not enabled is not
enabled. -/
theorem casFinish_none {inner : MirTy} {tid : ThreadId} {body : Body}
    {frame : FrameState} {s : ConcurrentState} {th : ConcThreadState}
    {locals1 : List LocalSlot} {accs : List MemAccess} {dst : Place}
    {tgt : Option BasicBlockId}
    {r : Option (Except FaultKind
      (Bool × List AllocByte × MemoryState × List AllocConcExtra ×
        ConcThreadState × MoView))}
    (hPrim : r = none) :
    casFinish inner tid body frame s th locals1 accs dst tgt r = none := by
  subst hPrim
  rfl

/-! ### `load` -/

/-- Continuation of an atomic `load` after its gated primitive. -/
@[expose] noncomputable def loadFinish (inner : MirTy) (tid : ThreadId)
    (body : Body) (frame : FrameState) (s : ConcurrentState)
    (th : ConcThreadState) (locals1 : List LocalSlot)
    (accs : List MemAccess) (dst : Place) (target : Option BasicBlockId)
    (mem1 : MemoryState) :
    Option (Except FaultKind
      (List AllocByte × List AllocConcExtra × ConcThreadState × MoView)) →
      Option (StepResult ConcurrentState TerminalOut)
  | none => none
  | some (.error k) => some (.fault k)
  | some (.ok (bs, ex2, th', g')) =>
    match decodeValV2 profileV2TargetEndian inner bs with
    | .error k => some (.fault k)
    | .ok none => some (.fault .undefined)
    | .ok (some v) =>
      some (finishAtomicConcStepV2 tid body frame s th locals1 accs dst
        target v mem1 ex2 th' g')

theorem evalLoad_eq {tid : ThreadId} {body : Body} {frame : FrameState}
    {s : ConcurrentState} {th : ConcThreadState} {args : List Operand}
    {dst : Place} {tgt : Option BasicBlockId}
    {inner : MirTy} {ptr : PtrVal} {argInner dstTy : MirTy} {ordVal : Val}
    {et : EnumTy} {locals1 : List LocalSlot} {mem1 : MemoryState}
    {ord : AtomicOrdering} {aid : AllocId} {lay : LayoutData}
    (hArgs : evalArgOperandsV2 body.locals frame.locals s.mem args =
      .ok ([(.ref .shared (.atomic argInner), .ptr ptr), (.enum et, ordVal)],
        locals1, mem1))
    (hDst : placeStaticTyV2 body.locals dst = some dstTy)
    (hChk : (!isAtomicElemTyV2 inner || !MirTy.beq inner argInner ||
      !MirTy.beq dstTy inner) = false)
    (hOrd : decodeAtomicOrdV2 ordVal = .ok ord)
    (hRef : refValidInMem mem1 .shared (.atomic inner) (.ptr ptr) = .ok ())
    (hAid : ptr.allocId = some aid)
    (hLay : layoutOfTyV2 inner = some lay) :
    (evalAtomicConcCallV2 tid body frame s th .stepNormal
        (.atomicLoad inner) args dst tgt = none) ∧
    ∀ (m : Nat) (f t : DenseTime) (b : Bool),
      evalAtomicConcCallV2 tid body frame s th (.atomicSelect m f t b)
          (.atomicLoad inner) args dst tgt =
        loadFinish inner tid body frame s th locals1
          (operandsReadAccesses body.locals frame.locals s.mem args) dst
          tgt mem1
          (applyAtomicLoadGated tid ord aid ptr.offsetBytes.toNat lay.size
            m { s with mem := mem1 } th) := by
  dsimp only [evalAtomicConcCallV2]
  rw [hArgs, hDst]; dsimp only
  rw [hChk, hOrd]; dsimp only
  rw [hRef, hAid, hLay]
  exact ⟨rfl, fun _ _ _ _ => rfl⟩

/-- A `load` program point: an `.atomicSelect` choice is the continuation
`loadFinish` of the gated primitive. -/
theorem load_at {p : Program} {s s1 : ConcurrentState} {tid : ThreadId}
    {th : ConcThreadState} {frame : FrameState} {rest : List FrameState}
    {body : Body} {bb : BasicBlock} {args : List Operand} {dst : Place}
    {tgt : Option BasicBlockId} {uw : UnwindAction}
    {inner : MirTy} {ptr : PtrVal} {argInner dstTy : MirTy} {ordVal : Val}
    {et : EnumTy} {locals1 : List LocalSlot} {mem1 : MemoryState}
    {ord : AtomicOrdering} {aid : AllocId} {lay : LayoutData}
    {off sz : Nat} {accs : List MemAccess} {m : Nat} {f t : DenseTime}
    {b : Bool}
    (hTh : listGet? s.threads tid = some th)
    (hAct : th.status = .active)
    (hFr : th.frames = frame :: rest)
    (hBody : Trusted.MirSemantics.getElem? p.bodies frame.defId = some body)
    (hBB : Trusted.MirSemantics.getElem? body.basicBlocks frame.blockIdx =
      some bb)
    (hI : Nat.beq frame.stmtIdx bb.statements.length = true)
    (hT : bb.terminator = .coreCall (.atomicLoad inner) args dst tgt uw)
    (hArgs : evalArgOperandsV2 body.locals frame.locals s.mem args =
      .ok ([(.ref .shared (.atomic argInner), .ptr ptr), (.enum et, ordVal)],
        locals1, mem1))
    (hDst : placeStaticTyV2 body.locals dst = some dstTy)
    (hChk : (!isAtomicElemTyV2 inner || !MirTy.beq inner argInner ||
      !MirTy.beq dstTy inner) = false)
    (hOrd : decodeAtomicOrdV2 ordVal = .ok ord)
    (hRef : refValidInMem mem1 .shared (.atomic inner) (.ptr ptr) = .ok ())
    (hAid : ptr.allocId = some aid)
    (hLay : layoutOfTyV2 inner = some lay)
    (hOff : ptr.offsetBytes.toNat = off)
    (hSz : lay.size = sz)
    (hAccs : operandsReadAccesses body.locals frame.locals s.mem args = accs)
    (hS1 : { s with mem := mem1 } = s1) :
    tryConcStepV2 p s ⟨tid, .atomicSelect m f t b⟩ =
      loadFinish inner tid body frame s th locals1 accs dst tgt mem1
        (applyAtomicLoadGated tid ord aid off sz m s1 th) := by
  subst hOff
  subst hSz
  subst hAccs
  subst hS1
  exact (try_atomic _ hTh hAct hFr hBody hBB hI hT rfl).trans
    ((evalLoad_eq hArgs hDst hChk hOrd hRef hAid hLay).2 m f t b)

/-- `.stepNormal` is not enabled at a `load`. -/
theorem load_at_normal {p : Program} {s : ConcurrentState} {tid : ThreadId}
    {th : ConcThreadState} {frame : FrameState} {rest : List FrameState}
    {body : Body} {bb : BasicBlock} {args : List Operand} {dst : Place}
    {tgt : Option BasicBlockId} {uw : UnwindAction}
    {inner : MirTy} {ptr : PtrVal} {argInner dstTy : MirTy} {ordVal : Val}
    {et : EnumTy} {locals1 : List LocalSlot} {mem1 : MemoryState}
    {ord : AtomicOrdering} {aid : AllocId} {lay : LayoutData}
    (hTh : listGet? s.threads tid = some th)
    (hAct : th.status = .active)
    (hFr : th.frames = frame :: rest)
    (hBody : Trusted.MirSemantics.getElem? p.bodies frame.defId = some body)
    (hBB : Trusted.MirSemantics.getElem? body.basicBlocks frame.blockIdx =
      some bb)
    (hI : Nat.beq frame.stmtIdx bb.statements.length = true)
    (hT : bb.terminator = .coreCall (.atomicLoad inner) args dst tgt uw)
    (hArgs : evalArgOperandsV2 body.locals frame.locals s.mem args =
      .ok ([(.ref .shared (.atomic argInner), .ptr ptr), (.enum et, ordVal)],
        locals1, mem1))
    (hDst : placeStaticTyV2 body.locals dst = some dstTy)
    (hChk : (!isAtomicElemTyV2 inner || !MirTy.beq inner argInner ||
      !MirTy.beq dstTy inner) = false)
    (hOrd : decodeAtomicOrdV2 ordVal = .ok ord)
    (hRef : refValidInMem mem1 .shared (.atomic inner) (.ptr ptr) = .ok ())
    (hAid : ptr.allocId = some aid)
    (hLay : layoutOfTyV2 inner = some lay) :
    tryConcStepV2 p s ⟨tid, .stepNormal⟩ = none :=
  (try_atomic _ hTh hAct hFr hBody hBB hI hT rfl).trans
    (evalLoad_eq hArgs hDst hChk hOrd hRef hAid hLay).1

/-- A `load` whose gated primitive returns `.ok` is a `.step`. -/
theorem loadFinish_step {inner : MirTy} {tid : ThreadId} {body : Body}
    {frame : FrameState} {s : ConcurrentState} {th : ConcThreadState}
    {locals1 : List LocalSlot} {accs : List MemAccess} {dst : Place}
    {tgt : Option BasicBlockId}
    {mem2 : MemoryState}
    {r : Option (Except FaultKind
      (List AllocByte × List AllocConcExtra × ConcThreadState × MoView))}
    {bs : List AllocByte} {v : Val}
    {ex2 ex1' ex2' : List AllocConcExtra} {th' : ConcThreadState}
    {g' : MoView} {frame' : FrameState} {memF : MemoryState}
    {dstAccs : List MemAccess} {s' : ConcurrentState}
    (hPrim : r = some (.ok (bs, ex2, th', g')))
    (hDec : decodeValV2 profileV2TargetEndian inner bs = .ok (some v))
    (h1 : applyMemAccesses tid th.hbClocks.hbCur accs ex2 = .ok ex1')
    (h2 : writeCallResultV2 body frame mem2 locals1 dst v tgt =
      .ok (frame', memF, dstAccs))
    (h3 : applyMemAccesses tid th'.hbClocks.hbCur dstAccs ex1' = .ok ex2')
    (hOut : { s with
        mem := memF
        concExtras := syncExtrasWithMem memF ex2'
        threads := listSet s.threads tid
          (tickThreadHb { th' with frames := frame' :: th.frames.drop 1 })
        sGlobalSc := g' } = s') :
    loadFinish inner tid body frame s th locals1 accs dst tgt mem2 r =
      some (.step s') := by
  subst hPrim
  dsimp only [loadFinish]
  rw [hDec]; dsimp only
  rw [finish_step h1 h2 h3 hOut]

theorem loadFinish_none {inner : MirTy} {tid : ThreadId} {body : Body}
    {frame : FrameState} {s : ConcurrentState} {th : ConcThreadState}
    {locals1 : List LocalSlot} {accs : List MemAccess} {dst : Place}
    {tgt : Option BasicBlockId}
    {mem1 : MemoryState}
    {r : Option (Except FaultKind
      (List AllocByte × List AllocConcExtra × ConcThreadState × MoView))}
    (hPrim : r = none) :
    loadFinish inner tid body frame s th locals1 accs dst tgt mem1 r =
      none := by
  subst hPrim
  rfl

/-! ### `store` -/

/-- Continuation of an atomic `store` after its gated primitive. -/
@[expose] noncomputable def storeFinish (tid : ThreadId) (body : Body)
    (frame : FrameState) (s : ConcurrentState) (th : ConcThreadState)
    (locals1 : List LocalSlot) (accs : List MemAccess) (dst : Place)
    (target : Option BasicBlockId) :
    Option (Except FaultKind
      (MemoryState × List AllocConcExtra × ConcThreadState × MoView)) →
      Option (StepResult ConcurrentState TerminalOut)
  | none => none
  | some (.error k) => some (.fault k)
  | some (.ok (mem2, ex2, th', g')) =>
    some (finishAtomicConcStepV2 tid body frame s th locals1 accs dst
      target .unit mem2 ex2 th' g')

theorem evalStore_eq {tid : ThreadId} {body : Body} {frame : FrameState}
    {s : ConcurrentState} {th : ConcThreadState} {args : List Operand}
    {dst : Place} {tgt : Option BasicBlockId}
    {inner : MirTy} {ptr : PtrVal} {argInner valTy dstTy : MirTy}
    {newVal ordVal : Val} {et : EnumTy} {locals1 : List LocalSlot}
    {mem1 : MemoryState} {ord : AtomicOrdering} {aid : AllocId}
    {lay : LayoutData} {newBytes : List AllocByte}
    (hArgs : evalArgOperandsV2 body.locals frame.locals s.mem args =
      .ok ([(.ref .shared (.atomic argInner), .ptr ptr), (valTy, newVal),
        (.enum et, ordVal)], locals1, mem1))
    (hDst : placeStaticTyV2 body.locals dst = some dstTy)
    (hChk : (!isAtomicElemTyV2 inner || !MirTy.beq inner argInner ||
      !MirTy.beq valTy inner || !MirTy.beq dstTy .unit) = false)
    (hOrd : decodeAtomicOrdV2 ordVal = .ok ord)
    (hRef : refValidInMem mem1 .shared (.atomic inner) (.ptr ptr) = .ok ())
    (hAid : ptr.allocId = some aid)
    (hLay : layoutOfTyV2 inner = some lay)
    (hEnc : encodeValV2 profileV2TargetEndian inner newVal = .ok newBytes) :
    (evalAtomicConcCallV2 tid body frame s th .stepNormal
        (.atomicStore inner) args dst tgt = none) ∧
    ∀ (m : Nat) (f t : DenseTime) (b : Bool),
      evalAtomicConcCallV2 tid body frame s th (.atomicSelect m f t b)
          (.atomicStore inner) args dst tgt =
        storeFinish tid body frame s th locals1
          (operandsReadAccesses body.locals frame.locals s.mem args) dst
          tgt
          (applyAtomicStoreGated tid ord aid ptr.offsetBytes.toNat lay.size
            f t newBytes { s with mem := mem1 } th) := by
  dsimp only [evalAtomicConcCallV2]
  rw [hArgs, hDst]; dsimp only
  rw [hChk, hOrd]; dsimp only
  rw [hRef, hAid, hLay, hEnc]
  exact ⟨rfl, fun _ _ _ _ => rfl⟩

/-- A `store` program point: an `.atomicSelect` choice is the continuation
`storeFinish` of the gated primitive. The message index and the
spurious-failure flag of the choice are not read. -/
theorem store_at {p : Program} {s s1 : ConcurrentState} {tid : ThreadId}
    {th : ConcThreadState} {frame : FrameState} {rest : List FrameState}
    {body : Body} {bb : BasicBlock} {args : List Operand} {dst : Place}
    {tgt : Option BasicBlockId} {uw : UnwindAction}
    {inner : MirTy} {ptr : PtrVal} {argInner valTy dstTy : MirTy}
    {newVal ordVal : Val} {et : EnumTy} {locals1 : List LocalSlot}
    {mem1 : MemoryState} {ord : AtomicOrdering} {aid : AllocId}
    {lay : LayoutData} {newBytes : List AllocByte}
    {off sz : Nat} {accs : List MemAccess} {m : Nat} {f t : DenseTime}
    {b : Bool}
    (hTh : listGet? s.threads tid = some th)
    (hAct : th.status = .active)
    (hFr : th.frames = frame :: rest)
    (hBody : Trusted.MirSemantics.getElem? p.bodies frame.defId = some body)
    (hBB : Trusted.MirSemantics.getElem? body.basicBlocks frame.blockIdx =
      some bb)
    (hI : Nat.beq frame.stmtIdx bb.statements.length = true)
    (hT : bb.terminator = .coreCall (.atomicStore inner) args dst tgt uw)
    (hArgs : evalArgOperandsV2 body.locals frame.locals s.mem args =
      .ok ([(.ref .shared (.atomic argInner), .ptr ptr), (valTy, newVal),
        (.enum et, ordVal)], locals1, mem1))
    (hDst : placeStaticTyV2 body.locals dst = some dstTy)
    (hChk : (!isAtomicElemTyV2 inner || !MirTy.beq inner argInner ||
      !MirTy.beq valTy inner || !MirTy.beq dstTy .unit) = false)
    (hOrd : decodeAtomicOrdV2 ordVal = .ok ord)
    (hRef : refValidInMem mem1 .shared (.atomic inner) (.ptr ptr) = .ok ())
    (hAid : ptr.allocId = some aid)
    (hLay : layoutOfTyV2 inner = some lay)
    (hEnc : encodeValV2 profileV2TargetEndian inner newVal = .ok newBytes)
    (hOff : ptr.offsetBytes.toNat = off)
    (hSz : lay.size = sz)
    (hAccs : operandsReadAccesses body.locals frame.locals s.mem args = accs)
    (hS1 : { s with mem := mem1 } = s1) :
    tryConcStepV2 p s ⟨tid, .atomicSelect m f t b⟩ =
      storeFinish tid body frame s th locals1 accs dst tgt
        (applyAtomicStoreGated tid ord aid off sz f t newBytes s1 th) := by
  subst hOff
  subst hSz
  subst hAccs
  subst hS1
  exact (try_atomic _ hTh hAct hFr hBody hBB hI hT rfl).trans
    ((evalStore_eq hArgs hDst hChk hOrd hRef hAid hLay hEnc).2 m f t b)

/-- `.stepNormal` is not enabled at a `store`. -/
theorem store_at_normal {p : Program} {s : ConcurrentState} {tid : ThreadId}
    {th : ConcThreadState} {frame : FrameState} {rest : List FrameState}
    {body : Body} {bb : BasicBlock} {args : List Operand} {dst : Place}
    {tgt : Option BasicBlockId} {uw : UnwindAction}
    {inner : MirTy} {ptr : PtrVal} {argInner valTy dstTy : MirTy}
    {newVal ordVal : Val} {et : EnumTy} {locals1 : List LocalSlot}
    {mem1 : MemoryState} {ord : AtomicOrdering} {aid : AllocId}
    {lay : LayoutData} {newBytes : List AllocByte}
    (hTh : listGet? s.threads tid = some th)
    (hAct : th.status = .active)
    (hFr : th.frames = frame :: rest)
    (hBody : Trusted.MirSemantics.getElem? p.bodies frame.defId = some body)
    (hBB : Trusted.MirSemantics.getElem? body.basicBlocks frame.blockIdx =
      some bb)
    (hI : Nat.beq frame.stmtIdx bb.statements.length = true)
    (hT : bb.terminator = .coreCall (.atomicStore inner) args dst tgt uw)
    (hArgs : evalArgOperandsV2 body.locals frame.locals s.mem args =
      .ok ([(.ref .shared (.atomic argInner), .ptr ptr), (valTy, newVal),
        (.enum et, ordVal)], locals1, mem1))
    (hDst : placeStaticTyV2 body.locals dst = some dstTy)
    (hChk : (!isAtomicElemTyV2 inner || !MirTy.beq inner argInner ||
      !MirTy.beq valTy inner || !MirTy.beq dstTy .unit) = false)
    (hOrd : decodeAtomicOrdV2 ordVal = .ok ord)
    (hRef : refValidInMem mem1 .shared (.atomic inner) (.ptr ptr) = .ok ())
    (hAid : ptr.allocId = some aid)
    (hLay : layoutOfTyV2 inner = some lay)
    (hEnc : encodeValV2 profileV2TargetEndian inner newVal = .ok newBytes) :
    tryConcStepV2 p s ⟨tid, .stepNormal⟩ = none :=
  (try_atomic _ hTh hAct hFr hBody hBB hI hT rfl).trans
    (evalStore_eq hArgs hDst hChk hOrd hRef hAid hLay hEnc).1

/-- A `store` whose gated primitive returns `.ok` is a `.step`. -/
theorem storeFinish_step {tid : ThreadId} {body : Body}
    {frame : FrameState} {s : ConcurrentState} {th : ConcThreadState}
    {locals1 : List LocalSlot} {accs : List MemAccess} {dst : Place}
    {tgt : Option BasicBlockId}
    {r : Option (Except FaultKind
      (MemoryState × List AllocConcExtra × ConcThreadState × MoView))}
    {ex2 ex1' ex2' : List AllocConcExtra} {th' : ConcThreadState}
    {g' : MoView} {frame' : FrameState} {mem2 memF : MemoryState}
    {dstAccs : List MemAccess} {s' : ConcurrentState}
    (hPrim : r = some (.ok (mem2, ex2, th', g')))
    (h1 : applyMemAccesses tid th.hbClocks.hbCur accs ex2 = .ok ex1')
    (h2 : writeCallResultV2 body frame mem2 locals1 dst .unit tgt =
      .ok (frame', memF, dstAccs))
    (h3 : applyMemAccesses tid th'.hbClocks.hbCur dstAccs ex1' = .ok ex2')
    (hOut : { s with
        mem := memF
        concExtras := syncExtrasWithMem memF ex2'
        threads := listSet s.threads tid
          (tickThreadHb { th' with frames := frame' :: th.frames.drop 1 })
        sGlobalSc := g' } = s') :
    storeFinish tid body frame s th locals1 accs dst tgt r =
      some (.step s') := by
  subst hPrim
  dsimp only [storeFinish]
  rw [finish_step h1 h2 h3 hOut]

theorem storeFinish_none {tid : ThreadId} {body : Body}
    {frame : FrameState} {s : ConcurrentState} {th : ConcThreadState}
    {locals1 : List LocalSlot} {accs : List MemAccess} {dst : Place}
    {tgt : Option BasicBlockId}
    {r : Option (Except FaultKind
      (MemoryState × List AllocConcExtra × ConcThreadState × MoView))}
    (hPrim : r = none) :
    storeFinish tid body frame s th locals1 accs dst tgt r = none := by
  subst hPrim
  rfl

/-! ### `fetch_sub(1)` on a `u8` word -/

theorem evalFetchSub_eq {tid : ThreadId} {body : Body} {frame : FrameState}
    {s : ConcurrentState} {th : ConcThreadState} {args : List Operand}
    {dst : Place} {tgt : Option BasicBlockId}
    {ptr : PtrVal} {argInner rhsTy dstTy : MirTy} {ordVal : Val}
    {et : EnumTy} {locals1 : List LocalSlot} {mem1 : MemoryState}
    {ord : AtomicOrdering} {aid : AllocId} {lay : LayoutData}
    (hArgs : evalArgOperandsV2 body.locals frame.locals s.mem args =
      .ok ([(.ref .shared (.atomic argInner), .ptr ptr),
        (rhsTy, .scalar ⟨.i8, false, BitVec.ofNat 128 1⟩),
        (.enum et, ordVal)], locals1, mem1))
    (hDst : placeStaticTyV2 body.locals dst = some dstTy)
    (hChk : (!MirTy.beq byteTy argInner || !MirTy.beq rhsTy byteTy ||
      !MirTy.beq dstTy byteTy) = false)
    (hOrd : decodeAtomicOrdV2 ordVal = .ok ord)
    (hRef : refValidInMem mem1 .shared (.atomic byteTy) (.ptr ptr) = .ok ())
    (hAid : ptr.allocId = some aid)
    (hLay : layoutOfTyV2 byteTy = some lay) :
    (evalAtomicConcCallV2 tid body frame s th .stepNormal
        (.atomicFetchSub byteTy) args dst tgt = none) ∧
    ∀ (m : Nat) (f t : DenseTime) (b : Bool),
      evalAtomicConcCallV2 tid body frame s th (.atomicSelect m f t b)
          (.atomicFetchSub byteTy) args dst tgt =
        fetchRmwFinish byteTy tid body frame s th locals1
          (operandsReadAccesses body.locals frame.locals s.mem args) dst
          tgt
          (applyAtomicRmwGated tid ord aid ptr.offsetBytes.toNat lay.size
            m t arcNext { s with mem := mem1 } th) := by
  dsimp only [byteTy] at hChk hRef hLay
  dsimp only [evalAtomicConcCallV2]
  rw [hArgs]; dsimp only [evalAtomicFetchRmwConc, byteTy]
  rw [hDst]; dsimp only
  rw [hChk, hOrd]; dsimp only
  rw [hRef, hAid, hLay]
  exact ⟨rfl, fun _ _ _ _ => rfl⟩

/-- A `fetch_sub(1)` program point on a `u8` word: an `.atomicSelect`
choice is the continuation `fetchRmwFinish` of the gated primitive. -/
theorem fetchSub_at {p : Program} {s s1 : ConcurrentState} {tid : ThreadId}
    {th : ConcThreadState} {frame : FrameState} {rest : List FrameState}
    {body : Body} {bb : BasicBlock} {args : List Operand} {dst : Place}
    {tgt : Option BasicBlockId} {uw : UnwindAction}
    {ptr : PtrVal} {argInner rhsTy dstTy : MirTy} {ordVal : Val}
    {et : EnumTy} {locals1 : List LocalSlot} {mem1 : MemoryState}
    {ord : AtomicOrdering} {aid : AllocId} {lay : LayoutData}
    {off sz : Nat} {accs : List MemAccess} {m : Nat} {f t : DenseTime}
    {b : Bool}
    (hTh : listGet? s.threads tid = some th)
    (hAct : th.status = .active)
    (hFr : th.frames = frame :: rest)
    (hBody : Trusted.MirSemantics.getElem? p.bodies frame.defId = some body)
    (hBB : Trusted.MirSemantics.getElem? body.basicBlocks frame.blockIdx =
      some bb)
    (hI : Nat.beq frame.stmtIdx bb.statements.length = true)
    (hT : bb.terminator =
      .coreCall (.atomicFetchSub byteTy) args dst tgt uw)
    (hArgs : evalArgOperandsV2 body.locals frame.locals s.mem args =
      .ok ([(.ref .shared (.atomic argInner), .ptr ptr),
        (rhsTy, .scalar ⟨.i8, false, BitVec.ofNat 128 1⟩),
        (.enum et, ordVal)], locals1, mem1))
    (hDst : placeStaticTyV2 body.locals dst = some dstTy)
    (hChk : (!MirTy.beq byteTy argInner || !MirTy.beq rhsTy byteTy ||
      !MirTy.beq dstTy byteTy) = false)
    (hOrd : decodeAtomicOrdV2 ordVal = .ok ord)
    (hRef : refValidInMem mem1 .shared (.atomic byteTy) (.ptr ptr) = .ok ())
    (hAid : ptr.allocId = some aid)
    (hLay : layoutOfTyV2 byteTy = some lay)
    (hOff : ptr.offsetBytes.toNat = off)
    (hSz : lay.size = sz)
    (hAccs : operandsReadAccesses body.locals frame.locals s.mem args = accs)
    (hS1 : { s with mem := mem1 } = s1) :
    tryConcStepV2 p s ⟨tid, .atomicSelect m f t b⟩ =
      fetchRmwFinish byteTy tid body frame s th locals1 accs dst tgt
        (applyAtomicRmwGated tid ord aid off sz m t arcNext s1 th) := by
  subst hOff
  subst hSz
  subst hAccs
  subst hS1
  exact (try_atomic _ hTh hAct hFr hBody hBB hI hT rfl).trans
    ((evalFetchSub_eq hArgs hDst hChk hOrd hRef hAid hLay).2 m f t b)

/-- `.stepNormal` is not enabled at a `fetch_sub`. -/
theorem fetchSub_at_normal {p : Program} {s : ConcurrentState} {tid : ThreadId}
    {th : ConcThreadState} {frame : FrameState} {rest : List FrameState}
    {body : Body} {bb : BasicBlock} {args : List Operand} {dst : Place}
    {tgt : Option BasicBlockId} {uw : UnwindAction}
    {ptr : PtrVal} {argInner rhsTy dstTy : MirTy} {ordVal : Val}
    {et : EnumTy} {locals1 : List LocalSlot} {mem1 : MemoryState}
    {ord : AtomicOrdering} {aid : AllocId} {lay : LayoutData}
    (hTh : listGet? s.threads tid = some th)
    (hAct : th.status = .active)
    (hFr : th.frames = frame :: rest)
    (hBody : Trusted.MirSemantics.getElem? p.bodies frame.defId = some body)
    (hBB : Trusted.MirSemantics.getElem? body.basicBlocks frame.blockIdx =
      some bb)
    (hI : Nat.beq frame.stmtIdx bb.statements.length = true)
    (hT : bb.terminator =
      .coreCall (.atomicFetchSub byteTy) args dst tgt uw)
    (hArgs : evalArgOperandsV2 body.locals frame.locals s.mem args =
      .ok ([(.ref .shared (.atomic argInner), .ptr ptr),
        (rhsTy, .scalar ⟨.i8, false, BitVec.ofNat 128 1⟩),
        (.enum et, ordVal)], locals1, mem1))
    (hDst : placeStaticTyV2 body.locals dst = some dstTy)
    (hChk : (!MirTy.beq byteTy argInner || !MirTy.beq rhsTy byteTy ||
      !MirTy.beq dstTy byteTy) = false)
    (hOrd : decodeAtomicOrdV2 ordVal = .ok ord)
    (hRef : refValidInMem mem1 .shared (.atomic byteTy) (.ptr ptr) = .ok ())
    (hAid : ptr.allocId = some aid)
    (hLay : layoutOfTyV2 byteTy = some lay) :
    tryConcStepV2 p s ⟨tid, .stepNormal⟩ = none :=
  (try_atomic _ hTh hAct hFr hBody hBB hI hT rfl).trans
    (evalFetchSub_eq hArgs hDst hChk hOrd hRef hAid hLay).1

/-- A fetch-RMW whose gated primitive returns `.ok` is a `.step`. -/
theorem fetchRmwFinish_step {inner : MirTy} {tid : ThreadId} {body : Body}
    {frame : FrameState} {s : ConcurrentState} {th : ConcThreadState}
    {locals1 : List LocalSlot} {accs : List MemAccess} {dst : Place}
    {tgt : Option BasicBlockId}
    {r : Option (Except FaultKind
      (List AllocByte × MemoryState × List AllocConcExtra ×
        ConcThreadState × MoView))}
    {oldBs : List AllocByte} {curVal : Val}
    {ex2 ex1' ex2' : List AllocConcExtra} {th' : ConcThreadState}
    {g' : MoView} {frame' : FrameState} {mem2 memF : MemoryState}
    {dstAccs : List MemAccess} {s' : ConcurrentState}
    (hPrim : r = some (.ok (oldBs, mem2, ex2, th', g')))
    (hDec : decodeValV2 profileV2TargetEndian inner oldBs =
      .ok (some curVal))
    (h1 : applyMemAccesses tid th.hbClocks.hbCur accs ex2 = .ok ex1')
    (h2 : writeCallResultV2 body frame mem2 locals1 dst curVal tgt =
      .ok (frame', memF, dstAccs))
    (h3 : applyMemAccesses tid th'.hbClocks.hbCur dstAccs ex1' = .ok ex2')
    (hOut : { s with
        mem := memF
        concExtras := syncExtrasWithMem memF ex2'
        threads := listSet s.threads tid
          (tickThreadHb { th' with frames := frame' :: th.frames.drop 1 })
        sGlobalSc := g' } = s') :
    fetchRmwFinish inner tid body frame s th locals1 accs dst tgt r =
      some (.step s') := by
  subst hPrim
  dsimp only [fetchRmwFinish]
  rw [hDec]; dsimp only
  rw [finish_step h1 h2 h3 hOut]

theorem fetchRmwFinish_none {inner : MirTy} {tid : ThreadId} {body : Body}
    {frame : FrameState} {s : ConcurrentState} {th : ConcThreadState}
    {locals1 : List LocalSlot} {accs : List MemAccess} {dst : Place}
    {tgt : Option BasicBlockId}
    {r : Option (Except FaultKind
      (List AllocByte × MemoryState × List AllocConcExtra ×
        ConcThreadState × MoView))}
    (hPrim : r = none) :
    fetchRmwFinish inner tid body frame s th locals1 accs dst tgt r =
      none := by
  subst hPrim
  rfl

/-! ### `fence` -/

/-- A `fence` program point: every choice of the thread takes the same
`.step`. -/
theorem fence_step {p : Program} {s s' : ConcurrentState} {tid : ThreadId}
    {th th' : ConcThreadState} {frame frame' : FrameState}
    {rest : List FrameState} {body : Body} {bb : BasicBlock}
    {args : List Operand} {dst : Place} {tgt : Option BasicBlockId}
    {uw : UnwindAction} {ordVal : Val} {et : EnumTy}
    {locals1 : List LocalSlot} {mem1 memF : MemoryState} {dstTy : MirTy}
    {ord : AtomicOrdering} {g' : MoView} {ex1 ex2 : List AllocConcExtra}
    {dstAccs : List MemAccess} (a : ConcThreadAction)
    (hTh : listGet? s.threads tid = some th)
    (hAct : th.status = .active)
    (hFr : th.frames = frame :: rest)
    (hBody : Trusted.MirSemantics.getElem? p.bodies frame.defId = some body)
    (hBB : Trusted.MirSemantics.getElem? body.basicBlocks frame.blockIdx =
      some bb)
    (hI : Nat.beq frame.stmtIdx bb.statements.length = true)
    (hT : bb.terminator = .coreCall .atomicFence args dst tgt uw)
    (hArgs : evalArgOperandsV2 body.locals frame.locals s.mem args =
      .ok ([(.enum et, ordVal)], locals1, mem1))
    (hDst : placeStaticTyV2 body.locals dst = some dstTy)
    (hChk : (!MirTy.beq dstTy .unit) = false)
    (hOrd : decodeAtomicOrdV2 ordVal = .ok ord)
    (hF : applyFenceOrc11 ord s.sGlobalSc th = .ok (th', g'))
    (h1 : applyMemAccesses tid th.hbClocks.hbCur
      (operandsReadAccesses body.locals frame.locals s.mem args)
      s.concExtras = .ok ex1)
    (h2 : writeCallResultV2 body frame mem1 locals1 dst .unit tgt =
      .ok (frame', memF, dstAccs))
    (h3 : applyMemAccesses tid th'.hbClocks.hbCur dstAccs ex1 = .ok ex2)
    (hOut : { s with
        mem := memF
        concExtras := syncExtrasWithMem memF ex2
        threads := listSet s.threads tid
          (tickThreadHb { th' with frames := frame' :: th.frames.drop 1 })
        sGlobalSc := g' } = s') :
    tryConcStepV2 p s ⟨tid, a⟩ = some (.step s') := by
  rw [try_atomic a hTh hAct hFr hBody hBB hI hT rfl]
  dsimp only [evalAtomicConcCallV2]
  rw [hArgs, hDst]; dsimp only
  rw [hChk, hOrd]
  cases a <;>
    (dsimp only
     rw [hF]; dsimp only
     rw [finish_step h1 h2 h3 hOut]
     rfl)

/-! ## 11. Guard-Exposing Forms of the Non-`SeqCst` `ORC11` Primitives

Each lemma evaluates a primitive up to its timestamp guard and leaves the
guard as one `Bool` expression: the primitive is not enabled when the
guard is `true`, and is its committed result when the guard is `false`.
A row proof case-splits on the guard, so it covers every timestamp
choice without a case split on the timestamps. -/

theorem casOrc_none_spurious {tid : ThreadId} {succOrd : AtomicOrdering}
    {aid : AllocId} {off sz m : Nat} {t : DenseTime}
    {bm : List AllocByte → Except FaultKind Bool} {nb : List AllocByte}
    {s : ConcurrentState} {th : ConcThreadState}
    (hLen : Nat.beq nb.length sz = true) :
    applyAtomicCasOrc11 false tid succOrd .relaxed aid off sz m t true bm nb
      s th = none := by
  dsimp only [applyAtomicCasOrc11]
  rw [hLen]
  rfl

theorem casOrc_none_idx {isWeak : Bool} {tid : ThreadId}
    {succOrd : AtomicOrdering} {aid : AllocId} {off sz m : Nat}
    {t : DenseTime} {sp : Bool}
    {bm : List AllocByte → Except FaultKind Bool} {nb : List AllocByte}
    {s : ConcurrentState} {th : ConcThreadState} {alloc : Allocation}
    {ex1 ex2 : AllocConcExtra} {reframed : Bool} {pool : AtomicPoolEntry}
    (hLen : Nat.beq nb.length sz = true)
    (hWeak : (!isWeak && sp) = false)
    (hAlloc : lookupLiveAllocRange s.mem aid off sz = some alloc)
    (hRd : applyAtomicReadRange tid th.hbClocks.hbCur off sz
      (getExtra s.concExtras aid) = .ok (ex1, reframed))
    (hPool : prepareAtomicPool alloc ex1 reframed off sz = (ex2, pool))
    (hMsg : listGet? pool.msgs m = none) :
    applyAtomicCasOrc11 isWeak tid succOrd .relaxed aid off sz m t sp bm nb
      s th = none := by
  dsimp only [applyAtomicCasOrc11]
  rw [hLen, hWeak, hAlloc]; dsimp only
  rw [hRd]; dsimp only
  rw [hPool]; dsimp only
  rw [hMsg]
  rfl

theorem casOrc_none_view {isWeak : Bool} {tid : ThreadId}
    {succOrd : AtomicOrdering} {aid : AllocId} {off sz m : Nat}
    {t : DenseTime} {sp : Bool}
    {bm : List AllocByte → Except FaultKind Bool} {nb : List AllocByte}
    {s : ConcurrentState} {th : ConcThreadState} {alloc : Allocation}
    {ex1 ex2 : AllocConcExtra} {reframed : Bool} {pool : AtomicPoolEntry}
    {msg : AtomicMsgInterval}
    (hLen : Nat.beq nb.length sz = true)
    (hWeak : (!isWeak && sp) = false)
    (hAlloc : lookupLiveAllocRange s.mem aid off sz = some alloc)
    (hRd : applyAtomicReadRange tid th.hbClocks.hbCur off sz
      (getExtra s.concExtras aid) = .ok (ex1, reframed))
    (hPool : prepareAtomicPool alloc ex1 reframed off sz = (ex2, pool))
    (hMsg : listGet? pool.msgs m = some msg)
    (hLe : DenseTime.le (moViewGet th.moCur (aid, off)) msg.toTs = false) :
    applyAtomicCasOrc11 isWeak tid succOrd .relaxed aid off sz m t sp bm nb
      s th = none := by
  dsimp only [applyAtomicCasOrc11]
  rw [hLen, hWeak, hAlloc]; dsimp only
  rw [hRd]; dsimp only
  rw [hPool]; dsimp only
  rw [hMsg]; dsimp only
  rw [hLe]
  rfl

/-- A failing `compare_exchange` with a `Relaxed` failure ordering. -/
theorem casOrc_fail {isWeak : Bool} {tid : ThreadId}
    {succOrd : AtomicOrdering} {aid : AllocId} {off sz m : Nat}
    {t : DenseTime} {sp : Bool}
    {bm : List AllocByte → Except FaultKind Bool} {nb : List AllocByte}
    {s : ConcurrentState} {th : ConcThreadState} {alloc : Allocation}
    {ex1 ex2 : AllocConcExtra} {reframed : Bool} {pool : AtomicPoolEntry}
    {msg : AtomicMsgInterval} {matched : Bool}
    (hLen : Nat.beq nb.length sz = true)
    (hWeak : (!isWeak && sp) = false)
    (hAlloc : lookupLiveAllocRange s.mem aid off sz = some alloc)
    (hRd : applyAtomicReadRange tid th.hbClocks.hbCur off sz
      (getExtra s.concExtras aid) = .ok (ex1, reframed))
    (hPool : prepareAtomicPool alloc ex1 reframed off sz = (ex2, pool))
    (hMsg : listGet? pool.msgs m = some msg)
    (hLe : DenseTime.le (moViewGet th.moCur (aid, off)) msg.toTs = true)
    (hMatch : bm msg.bytes = .ok matched)
    (hCond : (matched && !sp) = false) :
    applyAtomicCasOrc11 isWeak tid succOrd .relaxed aid off sz m t sp bm nb
        s th =
      some (.ok (false, msg.bytes, s.mem,
        setExtra s.concExtras (bumpHighWaterRange ex2 off sz msg.toTs),
        (applyLoadViewUpdate .relaxed (aid, off) msg s.sGlobalSc th).1,
        (applyLoadViewUpdate .relaxed (aid, off) msg s.sGlobalSc th).2)) := by
  dsimp only [applyAtomicCasOrc11]
  rw [hLen, hWeak, hAlloc]; dsimp only
  rw [hRd]; dsimp only
  rw [hPool]; dsimp only
  rw [hMsg]; dsimp only
  rw [hLe, hMatch]; dsimp only
  rw [hCond]
  rfl

/-- A matching non-`SeqCst` `compare_exchange` with its interval guard
exposed. -/
theorem casOrc_succ {isWeak : Bool} {tid : ThreadId}
    {succOrd : AtomicOrdering} {aid : AllocId} {off sz m : Nat}
    {t : DenseTime} {sp : Bool}
    {bm : List AllocByte → Except FaultKind Bool} {nb : List AllocByte}
    {s : ConcurrentState} {th : ConcThreadState} {alloc : Allocation}
    {ex1 ex2 : AllocConcExtra} {reframed : Bool} {pool : AtomicPoolEntry}
    {ex1w ex2w : AllocConcExtra} {reframedW : Bool}
    {poolW : AtomicPoolEntry} {msg : AtomicMsgInterval} {matched : Bool}
    (hOrd : AtomicOrdering.beq succOrd .seqCst = false)
    (hLen : Nat.beq nb.length sz = true)
    (hWeak : (!isWeak && sp) = false)
    (hAlloc : lookupLiveAllocRange s.mem aid off sz = some alloc)
    (hRd : applyAtomicReadRange tid th.hbClocks.hbCur off sz
      (getExtra s.concExtras aid) = .ok (ex1, reframed))
    (hPool : prepareAtomicPool alloc ex1 reframed off sz = (ex2, pool))
    (hMsg : listGet? pool.msgs m = some msg)
    (hLe : DenseTime.le (moViewGet th.moCur (aid, off)) msg.toTs = true)
    (hMatch : bm msg.bytes = .ok matched)
    (hCond : (matched && !sp) = true)
    (hWr : applyAtomicWriteRange tid true th.hbClocks.hbCur off sz ex2 =
      .ok (ex1w, reframedW))
    (hPoolW : prepareAtomicPool alloc ex1w reframedW off sz =
      (ex2w, poolW)) :
    applyAtomicCasOrc11 isWeak tid succOrd .relaxed aid off sz m t sp bm nb
        s th =
      if (!DenseTime.lt msg.toTs t ||
          !disjointFromPool msg.toTs t poolW.msgs) = true then none
      else
        some (.ok (true, msg.bytes,
          (commitAtomicRmwMsg succOrd aid off sz t msg nb s.mem ex2w poolW
            s.sGlobalSc th).1,
          setExtra s.concExtras
            (commitAtomicRmwMsg succOrd aid off sz t msg nb s.mem ex2w poolW
              s.sGlobalSc th).2.1,
          (commitAtomicRmwMsg succOrd aid off sz t msg nb s.mem ex2w poolW
            s.sGlobalSc th).2.2.1,
          (commitAtomicRmwMsg succOrd aid off sz t msg nb s.mem ex2w poolW
            s.sGlobalSc th).2.2.2)) := by
  dsimp only [applyAtomicCasOrc11]
  rw [hLen, hWeak, hAlloc]; dsimp only
  rw [hRd]; dsimp only
  rw [hPool]; dsimp only
  rw [hMsg]; dsimp only
  rw [hLe, hMatch]; dsimp only
  rw [hCond, hOrd, hWr]; dsimp only
  rw [hPoolW]
  rfl

theorem ite_true_eq {α : Type} (c : Bool) (a b : α) (h : c = true) :
    (if c = true then a else b) = a := by
  subst h
  rfl

theorem ite_false_eq {α : Type} (c : Bool) (a b : α) (h : c = false) :
    (if c = true then a else b) = b := by
  subst h
  rfl

/-! ### `load` -/

theorem loadOrc_none_idx {tid : ThreadId} {ord : AtomicOrdering}
    {aid : AllocId} {off sz m : Nat} {s : ConcurrentState}
    {th : ConcThreadState} {alloc : Allocation}
    {ex1 ex2 : AllocConcExtra} {reframed : Bool} {pool : AtomicPoolEntry}
    (hOrd : ord = .relaxed ∨ ord = .acquire)
    (hAlloc : lookupLiveAllocRange s.mem aid off sz = some alloc)
    (hRd : applyAtomicReadRange tid th.hbClocks.hbCur off sz
      (getExtra s.concExtras aid) = .ok (ex1, reframed))
    (hPool : prepareAtomicPool alloc ex1 reframed off sz = (ex2, pool))
    (hMsg : listGet? pool.msgs m = none) :
    applyAtomicLoadOrc11 tid ord aid off sz m s th = none := by
  cases hOrd with
  | inl h =>
    subst h
    dsimp only [applyAtomicLoadOrc11]
    rw [hAlloc]; dsimp only
    rw [hRd]; dsimp only
    rw [hPool]; dsimp only
    rw [hMsg]
  | inr h =>
    subst h
    dsimp only [applyAtomicLoadOrc11]
    rw [hAlloc]; dsimp only
    rw [hRd]; dsimp only
    rw [hPool]; dsimp only
    rw [hMsg]

/-- A `Relaxed` or `Acquire` load of a message that is not below the
thread's view. -/
theorem loadOrc_some {tid : ThreadId} {ord : AtomicOrdering}
    {aid : AllocId} {off sz m : Nat} {s : ConcurrentState}
    {th : ConcThreadState} {alloc : Allocation}
    {ex1 ex2 : AllocConcExtra} {reframed : Bool} {pool : AtomicPoolEntry}
    {msg : AtomicMsgInterval}
    (hOrd : ord = .relaxed ∨ ord = .acquire)
    (hAlloc : lookupLiveAllocRange s.mem aid off sz = some alloc)
    (hRd : applyAtomicReadRange tid th.hbClocks.hbCur off sz
      (getExtra s.concExtras aid) = .ok (ex1, reframed))
    (hPool : prepareAtomicPool alloc ex1 reframed off sz = (ex2, pool))
    (hMsg : listGet? pool.msgs m = some msg)
    (hLe : DenseTime.le (moViewGet th.moCur (aid, off)) msg.toTs = true) :
    applyAtomicLoadOrc11 tid ord aid off sz m s th =
      some (.ok (msg.bytes,
        setExtra s.concExtras (bumpHighWaterRange ex2 off sz msg.toTs),
        (applyLoadViewUpdate ord (aid, off) msg s.sGlobalSc th).1,
        (applyLoadViewUpdate ord (aid, off) msg s.sGlobalSc th).2)) := by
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

/-! ### `store` -/

/-- A `Release` `store` whose timestamp guard is `true` is not enabled. -/
theorem storeOrc_none {tid : ThreadId} {aid : AllocId} {off sz : Nat}
    {f t : DenseTime} {nb : List AllocByte} {s : ConcurrentState}
    {th : ConcThreadState} {alloc : Allocation}
    {ex1 ex2 : AllocConcExtra} {reframed : Bool} {pool : AtomicPoolEntry}
    (hLen : Nat.beq nb.length sz = true)
    (hAlloc : lookupLiveAllocRange s.mem aid off sz = some alloc)
    (hWr : applyAtomicWriteRange tid false th.hbClocks.hbCur off sz
      (getExtra s.concExtras aid) = .ok (ex1, reframed))
    (hPool : prepareAtomicPool alloc ex1 reframed off sz = (ex2, pool))
    (hG : (!DenseTime.lt f t ||
      !DenseTime.lt (moViewGet th.moCur (aid, off)) t ||
      !disjointFromPool f t pool.msgs) = true) :
    applyAtomicStoreOrc11 tid .release aid off sz f t nb s th = none := by
  dsimp only [applyAtomicStoreOrc11]
  rw [hLen, hAlloc]; dsimp only
  rw [hWr]; dsimp only
  rw [hPool]; dsimp only
  revert hG
  cases DenseTime.lt f t <;>
    cases DenseTime.lt (moViewGet th.moCur (aid, off)) t <;>
    cases disjointFromPool f t pool.msgs <;>
    intro hG <;>
    first
    | rfl
    | exact nomatch hG

/-- A `Release` `store` whose timestamp guard is `false` commits. -/
theorem storeOrc_some {tid : ThreadId} {aid : AllocId} {off sz : Nat}
    {f t : DenseTime} {nb : List AllocByte} {s : ConcurrentState}
    {th : ConcThreadState} {alloc : Allocation}
    {ex1 ex2 : AllocConcExtra} {reframed : Bool} {pool : AtomicPoolEntry}
    (hLen : Nat.beq nb.length sz = true)
    (hAlloc : lookupLiveAllocRange s.mem aid off sz = some alloc)
    (hWr : applyAtomicWriteRange tid false th.hbClocks.hbCur off sz
      (getExtra s.concExtras aid) = .ok (ex1, reframed))
    (hPool : prepareAtomicPool alloc ex1 reframed off sz = (ex2, pool))
    (hG : (!DenseTime.lt f t ||
      !DenseTime.lt (moViewGet th.moCur (aid, off)) t ||
      !disjointFromPool f t pool.msgs) = false) :
    applyAtomicStoreOrc11 tid .release aid off sz f t nb s th =
      some (.ok (
        (commitAtomicStoreMsg .release aid off sz f t nb s.mem ex2 pool
          s.sGlobalSc th).1,
        setExtra s.concExtras
          (commitAtomicStoreMsg .release aid off sz f t nb s.mem ex2 pool
            s.sGlobalSc th).2.1,
        (commitAtomicStoreMsg .release aid off sz f t nb s.mem ex2 pool
          s.sGlobalSc th).2.2.1,
        (commitAtomicStoreMsg .release aid off sz f t nb s.mem ex2 pool
          s.sGlobalSc th).2.2.2)) := by
  dsimp only [applyAtomicStoreOrc11]
  rw [hLen, hAlloc]; dsimp only
  rw [hWr]; dsimp only
  rw [hPool]; dsimp only
  revert hG
  cases DenseTime.lt f t <;>
    cases DenseTime.lt (moViewGet th.moCur (aid, off)) t <;>
    cases disjointFromPool f t pool.msgs <;>
    intro hG <;>
    first
    | rfl
    | exact nomatch hG

/-! ### Read-modify-write -/

theorem rmwOrc_none_idx {tid : ThreadId} {ord : AtomicOrdering}
    {aid : AllocId} {off sz m : Nat} {t : DenseTime}
    {cn : List AllocByte → Except FaultKind (List AllocByte)}
    {s : ConcurrentState} {th : ConcThreadState} {alloc : Allocation}
    {ex1 ex2 : AllocConcExtra} {reframed : Bool} {pool : AtomicPoolEntry}
    (hAlloc : lookupLiveAllocRange s.mem aid off sz = some alloc)
    (hWr : applyAtomicWriteRange tid true th.hbClocks.hbCur off sz
      (getExtra s.concExtras aid) = .ok (ex1, reframed))
    (hPool : prepareAtomicPool alloc ex1 reframed off sz = (ex2, pool))
    (hMsg : listGet? pool.msgs m = none) :
    applyAtomicRmwOrc11 tid ord aid off sz m t cn s th = none := by
  dsimp only [applyAtomicRmwOrc11]
  rw [hAlloc]; dsimp only
  rw [hWr]; dsimp only
  rw [hPool]; dsimp only
  rw [hMsg]

/-- A non-`SeqCst` RMW whose timestamp guard is `true` is not enabled. -/
theorem rmwOrc_none {tid : ThreadId} {ord : AtomicOrdering}
    {aid : AllocId} {off sz m : Nat} {t : DenseTime}
    {cn : List AllocByte → Except FaultKind (List AllocByte)}
    {s : ConcurrentState} {th : ConcThreadState} {alloc : Allocation}
    {ex1 ex2 : AllocConcExtra} {reframed : Bool} {pool : AtomicPoolEntry}
    {msg : AtomicMsgInterval}
    (hOrd : AtomicOrdering.beq ord .seqCst = false)
    (hAlloc : lookupLiveAllocRange s.mem aid off sz = some alloc)
    (hWr : applyAtomicWriteRange tid true th.hbClocks.hbCur off sz
      (getExtra s.concExtras aid) = .ok (ex1, reframed))
    (hPool : prepareAtomicPool alloc ex1 reframed off sz = (ex2, pool))
    (hMsg : listGet? pool.msgs m = some msg)
    (hG : (!DenseTime.le (moViewGet th.moCur (aid, off)) msg.toTs ||
      !DenseTime.lt msg.toTs t ||
      !disjointFromPool msg.toTs t pool.msgs) = true) :
    applyAtomicRmwOrc11 tid ord aid off sz m t cn s th = none := by
  dsimp only [applyAtomicRmwOrc11]
  rw [hAlloc]; dsimp only
  rw [hWr]; dsimp only
  rw [hPool]; dsimp only
  rw [hMsg]; dsimp only
  rw [hOrd]
  revert hG
  cases DenseTime.le (moViewGet th.moCur (aid, off)) msg.toTs <;>
    cases DenseTime.lt msg.toTs t <;>
    cases disjointFromPool msg.toTs t pool.msgs <;>
    intro hG <;>
    first
    | rfl
    | exact nomatch hG

/-- A non-`SeqCst` RMW whose timestamp guard is `false` commits. -/
theorem rmwOrc_some {tid : ThreadId} {ord : AtomicOrdering}
    {aid : AllocId} {off sz m : Nat} {t : DenseTime}
    {cn : List AllocByte → Except FaultKind (List AllocByte)}
    {s : ConcurrentState} {th : ConcThreadState} {alloc : Allocation}
    {ex1 ex2 : AllocConcExtra} {reframed : Bool} {pool : AtomicPoolEntry}
    {msg : AtomicMsgInterval} {nb : List AllocByte}
    (hOrd : AtomicOrdering.beq ord .seqCst = false)
    (hAlloc : lookupLiveAllocRange s.mem aid off sz = some alloc)
    (hWr : applyAtomicWriteRange tid true th.hbClocks.hbCur off sz
      (getExtra s.concExtras aid) = .ok (ex1, reframed))
    (hPool : prepareAtomicPool alloc ex1 reframed off sz = (ex2, pool))
    (hMsg : listGet? pool.msgs m = some msg)
    (hG : (!DenseTime.le (moViewGet th.moCur (aid, off)) msg.toTs ||
      !DenseTime.lt msg.toTs t ||
      !disjointFromPool msg.toTs t pool.msgs) = false)
    (hNext : cn msg.bytes = .ok nb)
    (hLen : Nat.beq nb.length sz = true) :
    applyAtomicRmwOrc11 tid ord aid off sz m t cn s th =
      some (.ok (msg.bytes,
        (commitAtomicRmwMsg ord aid off sz t msg nb s.mem ex2 pool
          s.sGlobalSc th).1,
        setExtra s.concExtras
          (commitAtomicRmwMsg ord aid off sz t msg nb s.mem ex2 pool
            s.sGlobalSc th).2.1,
        (commitAtomicRmwMsg ord aid off sz t msg nb s.mem ex2 pool
          s.sGlobalSc th).2.2.1,
        (commitAtomicRmwMsg ord aid off sz t msg nb s.mem ex2 pool
          s.sGlobalSc th).2.2.2)) := by
  dsimp only [applyAtomicRmwOrc11]
  rw [hAlloc]; dsimp only
  rw [hWr]; dsimp only
  rw [hPool]; dsimp only
  rw [hMsg]; dsimp only
  rw [hOrd, hNext]; dsimp only
  rw [hLen]
  revert hG
  cases DenseTime.le (moViewGet th.moCur (aid, off)) msg.toTs <;>
    cases DenseTime.lt msg.toTs t <;>
    cases disjointFromPool msg.toTs t pool.msgs <;>
    intro hG <;>
    first
    | rfl
    | exact nomatch hG

/-! ## 12. Explicit States of a One-Byte Atomic Word

The clients of this module share one memory shape: a non-atomic payload
byte (allocation `1`) and a one-byte atomic word (allocation `2`). The
builders below name the components of a state of that shape, and the
`*Prim` lemmas evaluate each gated primitive on such a state for symbolic
clocks, pool messages, views, and timestamps. -/

@[expose] noncomputable def byteB (n : Nat) : AllocByte :=
  .init (UInt8.ofNat n) none

/-- Memory with payload byte `cb` and atomic byte `ab`. -/
@[expose] noncomputable def mem2 (cb ab : Nat) : MemoryState :=
  { nextAllocId := 3
    allocations :=
      [{ allocId := 1, alignLog2 := 0, mutability := .mut
         bytes := [byteB cb] },
       { allocId := 2, alignLog2 := 0, mutability := .mut
         bytes := [byteB ab] }] }

/-- Shadow metadata of the payload byte with cell clocks `cc`. -/
@[expose] noncomputable def cellEx (cc : List (Nat × MemoryCellClocks)) :
    AllocConcExtra :=
  ⟨1, MemoryCellClocks.empty, cc, [], []⟩

/-- Shadow metadata of the atomic word before its first atomic access. -/
@[expose] noncomputable def atomEx0 : AllocConcExtra :=
  ⟨2, MemoryCellClocks.empty, [], [], []⟩

/-- Shadow metadata of the atomic word after its first atomic access:
atomic read and write clocks `rv` and `wv`, pool messages `msgs`, and
high-water timestamp `h`. -/
@[expose] noncomputable def atomEx (rv wv : HbClock)
    (msgs : List AtomicMsgInterval) (h : DenseTime) : AllocConcExtra :=
  ⟨2, MemoryCellClocks.empty,
    [(0, ⟨(0, 0), [], some ⟨rv, wv, some 1, 0⟩⟩)], [⟨0, 1, msgs⟩],
    [(0, h)]⟩

/-- Message `(f, t]` holding byte `n`, with release view `rel` and release
clock `rhb`. -/
@[expose] noncomputable def mkMsg (f t : DenseTime) (n : Nat) (rel : MoView)
    (rhb : HbClock) : AtomicMsgInterval :=
  ⟨f, t, [byteB n], rel, rhb, []⟩

/-- State with payload byte `cb` (cell clocks `cc`), atomic byte `ab`
(shadow metadata `e2`), and threads `ths`. -/
@[expose] noncomputable def stE (cb ab : Nat) (cm : CallerMemory)
    (cc : List (Nat × MemoryCellClocks)) (e2 : AllocConcExtra)
    (ths : List ConcThreadState) : ConcurrentState :=
  ⟨mem2 cb ab, cm, [cellEx cc, e2], ths, [], []⟩

theorem fenced2 (b : Bool) {th o : ConcThreadState}
    (h1 : th.scFenced = false) (h2 : o.scFenced = false) :
    scAnyFenced (pair b th o) = false := by
  cases b with
  | false =>
    change (th.scFenced || (o.scFenced || false)) = false
    rw [h1, h2]
    rfl
  | true =>
    change (o.scFenced || (th.scFenced || false)) = false
    rw [h1, h2]
    rfl

theorem gateFen {ths : List ConcThreadState} (hF : scAnyFenced ths = false) :
    (scAnyFenced ths || false) = false := by
  rw [hF]
  rfl

/-! ### `compare_exchange(_, _, Acquire, Relaxed)` -/

theorem casPrim_none_spur {tid : ThreadId} {cb ab : Nat} {cm : CallerMemory}
    {cc : List (Nat × MemoryCellClocks)} {rv wv : HbClock}
    {msgs : List AtomicMsgInterval} {h : DenseTime}
    {ths : List ConcThreadState} {fr : List FrameState} {mc ma : MoView}
    {hb hfa : HbClock} {mx : Bool}
    {i : Nat} {t : DenseTime}
    {bm : List AllocByte → Except FaultKind Bool} {nb : List AllocByte}
    (hF : scAnyFenced ths = false)
    (hLen : Nat.beq nb.length 1 = true) :
    applyAtomicCasGated false tid .acquire .relaxed 2 0 1 i t true bm nb
      (stE cb ab cm cc (atomEx rv wv msgs h) ths)
      (mkTh tid fr mc ma hb hfa .active mx) = none :=
  (applyAtomicCasGated_eq_orc11 rfl rfl (gateFen hF)).trans
    (casOrc_none_spurious hLen)

theorem casPrim_none_idx {tid : ThreadId} {cb ab : Nat} {cm : CallerMemory}
    {cc : List (Nat × MemoryCellClocks)} {rv wv : HbClock}
    {msgs : List AtomicMsgInterval} {h : DenseTime}
    {ths : List ConcThreadState} {fr : List FrameState} {mc ma : MoView}
    {hb hfa : HbClock} {mx : Bool}
    {i : Nat} {t : DenseTime}
    {bm : List AllocByte → Except FaultKind Bool} {nb : List AllocByte}
    (hF : scAnyFenced ths = false)
    (hLen : Nat.beq nb.length 1 = true)
    (hMsg : listGet? msgs i = none) :
    applyAtomicCasGated false tid .acquire .relaxed 2 0 1 i t false bm nb
      (stE cb ab cm cc (atomEx rv wv msgs h) ths)
      (mkTh tid fr mc ma hb hfa .active mx) = none :=
  (applyAtomicCasGated_eq_orc11 rfl rfl (gateFen hF)).trans
    (casOrc_none_idx (pool := ⟨0, 1, msgs⟩) hLen rfl rfl rfl rfl hMsg)

theorem casPrim_none_view {tid : ThreadId} {cb ab : Nat} {cm : CallerMemory}
    {cc : List (Nat × MemoryCellClocks)} {rv wv : HbClock}
    {msgs : List AtomicMsgInterval} {h : DenseTime}
    {ths : List ConcThreadState} {fr : List FrameState} {mc ma : MoView}
    {hb hfa : HbClock} {mx : Bool}
    {i : Nat} {t : DenseTime}
    {bm : List AllocByte → Except FaultKind Bool} {nb : List AllocByte}
    {msg : AtomicMsgInterval}
    (hF : scAnyFenced ths = false)
    (hLen : Nat.beq nb.length 1 = true)
    (hMsg : listGet? msgs i = some msg)
    (hLe : DenseTime.le (moViewGet mc aW) msg.toTs = false) :
    applyAtomicCasGated false tid .acquire .relaxed 2 0 1 i t false bm nb
      (stE cb ab cm cc (atomEx rv wv msgs h) ths)
      (mkTh tid fr mc ma hb hfa .active mx) = none :=
  (applyAtomicCasGated_eq_orc11 rfl rfl (gateFen hF)).trans
    (casOrc_none_view (pool := ⟨0, 1, msgs⟩) hLen rfl rfl rfl rfl hMsg hLe)

/-- A `compare_exchange` that reads a message with another byte fails. -/
theorem casPrim_fail {tid : ThreadId} {cb ab : Nat} {cm : CallerMemory}
    {cc : List (Nat × MemoryCellClocks)} {rv wv : HbClock}
    {msgs : List AtomicMsgInterval} {h : DenseTime}
    {ths : List ConcThreadState} {fr : List FrameState} {mc ma : MoView}
    {hb hfa : HbClock} {mx : Bool}
    {i : Nat} {t : DenseTime}
    {bm : List AllocByte → Except FaultKind Bool} {nb : List AllocByte}
    {mf mt : DenseTime} {n : Nat} {rel : MoView} {rhb : HbClock}
    (hF : scAnyFenced ths = false)
    (hLen : Nat.beq nb.length 1 = true)
    (hMsg : listGet? msgs i = some (mkMsg mf mt n rel rhb))
    (hLe : DenseTime.le (moViewGet mc aW) mt = true)
    (hMatch : bm [byteB n] = .ok false) :
    applyAtomicCasGated false tid .acquire .relaxed 2 0 1 i t false bm nb
      (stE cb ab cm cc (atomEx rv wv msgs h) ths)
      (mkTh tid fr mc ma hb hfa .active mx) =
    some (.ok (false, [byteB n], mem2 cb ab,
      [atomEx (hbSet rv tid (hbGet hb tid)) wv msgs (DenseTime.max h mt),
        cellEx cc],
      mkTh tid fr (moViewSet mc aW mt) (moViewJoin ma rel) hb
        (hbJoin hfa rhb) .active (mx || true), [])) :=
  (applyAtomicCasGated_eq_orc11 rfl rfl (gateFen hF)).trans
    ((casOrc_fail (pool := ⟨0, 1, msgs⟩) (msg := mkMsg mf mt n rel rhb)
      hLen rfl rfl rfl rfl hMsg hLe hMatch rfl).trans rfl)

/-- A `compare_exchange` that reads a matching message is not enabled when
its write interval is empty or overlaps a message. -/
theorem casPrim_blocked {tid : ThreadId} {cb ab : Nat} {cm : CallerMemory}
    {cc : List (Nat × MemoryCellClocks)} {rv wv : HbClock}
    {msgs : List AtomicMsgInterval} {h : DenseTime}
    {ths : List ConcThreadState} {fr : List FrameState} {mc ma : MoView}
    {hb hfa : HbClock} {mx : Bool}
    {i : Nat} {t : DenseTime}
    {bm : List AllocByte → Except FaultKind Bool} {nb : List AllocByte}
    {mf mt : DenseTime} {n : Nat} {rel : MoView} {rhb : HbClock}
    (hF : scAnyFenced ths = false)
    (hLen : Nat.beq nb.length 1 = true)
    (hMsg : listGet? msgs i = some (mkMsg mf mt n rel rhb))
    (hLe : DenseTime.le (moViewGet mc aW) mt = true)
    (hMatch : bm [byteB n] = .ok true)
    (hG : (!DenseTime.lt mt t || !disjointFromPool mt t msgs) = true) :
    applyAtomicCasGated false tid .acquire .relaxed 2 0 1 i t false bm nb
      (stE cb ab cm cc (atomEx rv wv msgs h) ths)
      (mkTh tid fr mc ma hb hfa .active mx) = none :=
  (applyAtomicCasGated_eq_orc11 rfl rfl (gateFen hF)).trans
    ((casOrc_succ (pool := ⟨0, 1, msgs⟩) (poolW := ⟨0, 1, msgs⟩)
      (msg := mkMsg mf mt n rel rhb) rfl hLen rfl rfl rfl rfl hMsg hLe
      hMatch rfl rfl rfl).trans (ite_true_eq _ _ _ hG))

/-- A `compare_exchange` that reads a matching message and writes the
interval `(mt, t]` above every pool timestamp. -/
theorem casPrim_succ {tid : ThreadId} {cb ab : Nat} {cm : CallerMemory}
    {cc : List (Nat × MemoryCellClocks)} {rv wv : HbClock}
    {msgs : List AtomicMsgInterval} {h : DenseTime}
    {ths : List ConcThreadState} {fr : List FrameState} {mc ma : MoView}
    {hb hfa : HbClock} {mx : Bool}
    {i : Nat} {t : DenseTime}
    {bm : List AllocByte → Except FaultKind Bool} {k : Nat}
    {mf mt : DenseTime} {n : Nat} {rel : MoView} {rhb : HbClock}
    (hF : scAnyFenced ths = false)
    (hMsg : listGet? msgs i = some (mkMsg mf mt n rel rhb))
    (hLe : DenseTime.le (moViewGet mc aW) mt = true)
    (hMatch : bm [byteB n] = .ok true)
    (hG : (!DenseTime.lt mt t || !disjointFromPool mt t msgs) = false)
    (hMax : DenseTime.lt (maxPoolToTs msgs) t = true) :
    applyAtomicCasGated false tid .acquire .relaxed 2 0 1 i t false bm
      [byteB k]
      (stE cb ab cm cc (atomEx rv wv msgs h) ths)
      (mkTh tid fr mc ma hb hfa .active mx) =
    some (.ok (true, [byteB n], mem2 cb k,
      [atomEx (hbSet (hbSet rv tid (hbGet hb tid)) tid (hbGet hb tid))
          (hbSet wv tid (hbGet hb tid))
          (msgs ++ [mkMsg mt t k (moViewJoin rel []) (hbJoin rhb [])])
          (DenseTime.max h t),
        cellEx cc],
      mkTh tid fr (moViewSet (moViewJoin mc rel) aW t) (moViewJoin ma rel)
        (hbJoin hb rhb) (hbJoin hfa rhb) .active (mx || true), [])) :=
  (applyAtomicCasGated_eq_orc11 rfl rfl (gateFen hF)).trans
    ((casOrc_succ (pool := ⟨0, 1, msgs⟩) (poolW := ⟨0, 1, msgs⟩)
      (msg := mkMsg mf mt n rel rhb) rfl rfl rfl rfl rfl rfl hMsg hLe
      hMatch rfl rfl rfl).trans
      ((ite_false_eq _ _ _ hG).trans (by
        rw [commitAtomicRmwMsg_mem_of_max (pool := ⟨0, 1, msgs⟩) hMax]
        rfl)))

/-! ### `store(_, Release)` -/

theorem storePrim_none {tid : ThreadId} {cb ab : Nat} {cm : CallerMemory}
    {cc : List (Nat × MemoryCellClocks)} {rv wv : HbClock}
    {msgs : List AtomicMsgInterval} {h : DenseTime}
    {ths : List ConcThreadState} {fr : List FrameState} {mc ma : MoView}
    {hb hfa : HbClock} {mx : Bool}
    {f t : DenseTime} {nb : List AllocByte}
    (hF : scAnyFenced ths = false)
    (hLen : Nat.beq nb.length 1 = true)
    (hG : (!DenseTime.lt f t || !DenseTime.lt (moViewGet mc aW) t ||
      !disjointFromPool f t msgs) = true) :
    applyAtomicStoreGated tid .release 2 0 1 f t nb
      (stE cb ab cm cc (atomEx rv wv msgs h) ths)
      (mkTh tid fr mc ma hb hfa .active mx) = none :=
  (applyAtomicStoreGated_eq_orc11 rfl (gateFen hF)).trans
    (storeOrc_none (pool := ⟨0, 1, msgs⟩) hLen rfl rfl rfl hG)

/-- A `Release` store of byte `k` at `(f, t]` above every pool
timestamp. -/
theorem storePrim_some {tid : ThreadId} {cb ab : Nat} {cm : CallerMemory}
    {cc : List (Nat × MemoryCellClocks)} {rv wv : HbClock}
    {msgs : List AtomicMsgInterval} {h : DenseTime}
    {ths : List ConcThreadState} {fr : List FrameState} {mc ma : MoView}
    {hb hfa : HbClock} {mx : Bool}
    {f t : DenseTime} {k : Nat}
    (hF : scAnyFenced ths = false)
    (hG : (!DenseTime.lt f t || !DenseTime.lt (moViewGet mc aW) t ||
      !disjointFromPool f t msgs) = false)
    (hMax : DenseTime.lt (maxPoolToTs msgs) t = true) :
    applyAtomicStoreGated tid .release 2 0 1 f t [byteB k]
      (stE cb ab cm cc (atomEx rv wv msgs h) ths)
      (mkTh tid fr mc ma hb hfa .active mx) =
    some (.ok (mem2 cb k,
      [atomEx rv (hbSet wv tid (hbGet hb tid))
          (msgs ++ [mkMsg f t k (moViewSet mc aW t) hb])
          (DenseTime.max h t),
        cellEx cc],
      mkTh tid fr (moViewSet mc aW t) ma hb hfa .active (mx || true),
      [])) :=
  (applyAtomicStoreGated_eq_orc11 rfl (gateFen hF)).trans
    ((storeOrc_some (pool := ⟨0, 1, msgs⟩) rfl rfl rfl rfl hG).trans (by
      rw [commitAtomicStoreMsg_mem_of_max (pool := ⟨0, 1, msgs⟩) hMax]
      rfl))

/-! ### `load(Acquire)` -/

theorem loadPrim_none_idx {tid : ThreadId} {cb ab : Nat} {cm : CallerMemory}
    {cc : List (Nat × MemoryCellClocks)} {rv wv : HbClock}
    {msgs : List AtomicMsgInterval} {h : DenseTime}
    {ths : List ConcThreadState} {fr : List FrameState} {mc ma : MoView}
    {hb hfa : HbClock} {mx : Bool}
    {i : Nat}
    (hF : scAnyFenced ths = false)
    (hMsg : listGet? msgs i = none) :
    applyAtomicLoadGated tid .acquire 2 0 1 i
      (stE cb ab cm cc (atomEx rv wv msgs h) ths)
      (mkTh tid fr mc ma hb hfa .active mx) = none :=
  (applyAtomicLoadGated_eq_orc11 rfl (gateFen hF)).trans
    (loadOrc_none_idx (pool := ⟨0, 1, msgs⟩) (.inr rfl) rfl rfl rfl hMsg)

theorem loadPrim_none_view {tid : ThreadId} {cb ab : Nat} {cm : CallerMemory}
    {cc : List (Nat × MemoryCellClocks)} {rv wv : HbClock}
    {msgs : List AtomicMsgInterval} {h : DenseTime}
    {ths : List ConcThreadState} {fr : List FrameState} {mc ma : MoView}
    {hb hfa : HbClock} {mx : Bool}
    {i : Nat} {msg : AtomicMsgInterval}
    (hF : scAnyFenced ths = false)
    (hMsg : listGet? msgs i = some msg)
    (hLe : DenseTime.le (moViewGet mc aW) msg.toTs = false) :
    applyAtomicLoadGated tid .acquire 2 0 1 i
      (stE cb ab cm cc (atomEx rv wv msgs h) ths)
      (mkTh tid fr mc ma hb hfa .active mx) = none :=
  (applyAtomicLoadGated_eq_orc11 rfl (gateFen hF)).trans
    (applyAtomicLoadOrc11_none_of_not_le (pool := ⟨0, 1, msgs⟩)
      (.inr rfl) rfl rfl rfl hMsg hLe)

/-- An `Acquire` load of a message that is not below the thread's view. -/
theorem loadPrim_some {tid : ThreadId} {cb ab : Nat} {cm : CallerMemory}
    {cc : List (Nat × MemoryCellClocks)} {rv wv : HbClock}
    {msgs : List AtomicMsgInterval} {h : DenseTime}
    {ths : List ConcThreadState} {fr : List FrameState} {mc ma : MoView}
    {hb hfa : HbClock} {mx : Bool}
    {i : Nat} {mf mt : DenseTime} {n : Nat} {rel : MoView} {rhb : HbClock}
    (hF : scAnyFenced ths = false)
    (hMsg : listGet? msgs i = some (mkMsg mf mt n rel rhb))
    (hLe : DenseTime.le (moViewGet mc aW) mt = true) :
    applyAtomicLoadGated tid .acquire 2 0 1 i
      (stE cb ab cm cc (atomEx rv wv msgs h) ths)
      (mkTh tid fr mc ma hb hfa .active mx) =
    some (.ok ([byteB n],
      [atomEx (hbSet rv tid (hbGet hb tid)) wv msgs (DenseTime.max h mt),
        cellEx cc],
      mkTh tid fr (moViewJoin (moViewSet mc aW mt) rel) (moViewJoin ma rel)
        (hbJoin hb rhb) (hbJoin hfa rhb) .active (mx || true), [])) :=
  (applyAtomicLoadGated_eq_orc11 rfl (gateFen hF)).trans
    ((loadOrc_some (pool := ⟨0, 1, msgs⟩) (msg := mkMsg mf mt n rel rhb)
      (.inr rfl) rfl rfl rfl hMsg hLe).trans rfl)

/-! ### Read-modify-write with a `Release` ordering -/

theorem rmwPrim_none_idx {tid : ThreadId} {cb ab : Nat} {cm : CallerMemory}
    {cc : List (Nat × MemoryCellClocks)} {rv wv : HbClock}
    {msgs : List AtomicMsgInterval} {h : DenseTime}
    {ths : List ConcThreadState} {fr : List FrameState} {mc ma : MoView}
    {hb hfa : HbClock} {mx : Bool}
    {i : Nat} {t : DenseTime}
    {cn : List AllocByte → Except FaultKind (List AllocByte)}
    (hF : scAnyFenced ths = false)
    (hMsg : listGet? msgs i = none) :
    applyAtomicRmwGated tid .release 2 0 1 i t cn
      (stE cb ab cm cc (atomEx rv wv msgs h) ths)
      (mkTh tid fr mc ma hb hfa .active mx) = none :=
  (applyAtomicRmwGated_eq_orc11 rfl (gateFen hF)).trans
    (rmwOrc_none_idx (pool := ⟨0, 1, msgs⟩) rfl rfl rfl hMsg)

theorem rmwPrim_none {tid : ThreadId} {cb ab : Nat} {cm : CallerMemory}
    {cc : List (Nat × MemoryCellClocks)} {rv wv : HbClock}
    {msgs : List AtomicMsgInterval} {h : DenseTime}
    {ths : List ConcThreadState} {fr : List FrameState} {mc ma : MoView}
    {hb hfa : HbClock} {mx : Bool}
    {i : Nat} {t : DenseTime}
    {cn : List AllocByte → Except FaultKind (List AllocByte)}
    {msg : AtomicMsgInterval}
    (hF : scAnyFenced ths = false)
    (hMsg : listGet? msgs i = some msg)
    (hG : (!DenseTime.le (moViewGet mc aW) msg.toTs ||
      !DenseTime.lt msg.toTs t ||
      !disjointFromPool msg.toTs t msgs) = true) :
    applyAtomicRmwGated tid .release 2 0 1 i t cn
      (stE cb ab cm cc (atomEx rv wv msgs h) ths)
      (mkTh tid fr mc ma hb hfa .active mx) = none :=
  (applyAtomicRmwGated_eq_orc11 rfl (gateFen hF)).trans
    (rmwOrc_none (pool := ⟨0, 1, msgs⟩) rfl rfl rfl rfl hMsg hG)

/-- A `Release` RMW that reads message `i` and writes byte `k` at
`(mt, t]` above every pool timestamp. -/
theorem rmwPrim_some {tid : ThreadId} {cb ab : Nat} {cm : CallerMemory}
    {cc : List (Nat × MemoryCellClocks)} {rv wv : HbClock}
    {msgs : List AtomicMsgInterval} {h : DenseTime}
    {ths : List ConcThreadState} {fr : List FrameState} {mc ma : MoView}
    {hb hfa : HbClock} {mx : Bool}
    {i : Nat} {t : DenseTime}
    {cn : List AllocByte → Except FaultKind (List AllocByte)} {k : Nat}
    {mf mt : DenseTime} {n : Nat} {rel : MoView} {rhb : HbClock}
    (hF : scAnyFenced ths = false)
    (hMsg : listGet? msgs i = some (mkMsg mf mt n rel rhb))
    (hG : (!DenseTime.le (moViewGet mc aW) mt || !DenseTime.lt mt t ||
      !disjointFromPool mt t msgs) = false)
    (hNext : cn [byteB n] = .ok [byteB k])
    (hMax : DenseTime.lt (maxPoolToTs msgs) t = true) :
    applyAtomicRmwGated tid .release 2 0 1 i t cn
      (stE cb ab cm cc (atomEx rv wv msgs h) ths)
      (mkTh tid fr mc ma hb hfa .active mx) =
    some (.ok ([byteB n], mem2 cb k,
      [atomEx (hbSet rv tid (hbGet hb tid)) (hbSet wv tid (hbGet hb tid))
          (msgs ++ [mkMsg mt t k (moViewJoin rel (moViewSet mc aW t))
            (hbJoin rhb hb)])
          (DenseTime.max h t),
        cellEx cc],
      mkTh tid fr (moViewSet mc aW t) (moViewJoin ma rel) hb
        (hbJoin hfa rhb) .active (mx || true), [])) :=
  (applyAtomicRmwGated_eq_orc11 rfl (gateFen hF)).trans
    ((rmwOrc_some (pool := ⟨0, 1, msgs⟩) (msg := mkMsg mf mt n rel rhb)
      rfl rfl rfl rfl hMsg hG hNext rfl).trans (by
      rw [commitAtomicRmwMsg_mem_of_max (pool := ⟨0, 1, msgs⟩) hMax]
      rfl))

/-- The seeded initial message of an atomic word that holds byte `n`. -/
@[expose] noncomputable def seedMsg (n : Nat) : AtomicMsgInterval :=
  mkMsg .bot tsA n [] []

/-- The first atomic access of the word seeds its pool with `seedMsg`:
no RMW choice reads another message. -/
theorem rmwPrim0_none_idx {tid : ThreadId} {cb ab : Nat} {cm : CallerMemory}
    {cc : List (Nat × MemoryCellClocks)}
    {ths : List ConcThreadState} {fr : List FrameState} {mc ma : MoView}
    {hb hfa : HbClock} {mx : Bool}
    {i : Nat} {t : DenseTime}
    {cn : List AllocByte → Except FaultKind (List AllocByte)}
    (hF : scAnyFenced ths = false) :
    applyAtomicRmwGated tid .release 2 0 1 (i + 1) t cn
      (stE cb ab cm cc atomEx0 ths)
      (mkTh tid fr mc ma hb hfa .active mx) = none :=
  (applyAtomicRmwGated_eq_orc11 rfl (gateFen hF)).trans
    (rmwOrc_none_idx (pool := ⟨0, 1, [seedMsg ab]⟩) rfl rfl rfl rfl)

theorem rmwPrim0_none {tid : ThreadId} {cb ab : Nat} {cm : CallerMemory}
    {cc : List (Nat × MemoryCellClocks)}
    {ths : List ConcThreadState} {fr : List FrameState} {mc ma : MoView}
    {hb hfa : HbClock} {mx : Bool}
    {t : DenseTime}
    {cn : List AllocByte → Except FaultKind (List AllocByte)}
    (hF : scAnyFenced ths = false)
    (hG : (!DenseTime.le (moViewGet mc aW) tsA || !DenseTime.lt tsA t ||
      !disjointFromPool tsA t [seedMsg ab]) = true) :
    applyAtomicRmwGated tid .release 2 0 1 0 t cn
      (stE cb ab cm cc atomEx0 ths)
      (mkTh tid fr mc ma hb hfa .active mx) = none :=
  (applyAtomicRmwGated_eq_orc11 rfl (gateFen hF)).trans
    (rmwOrc_none (pool := ⟨0, 1, [seedMsg ab]⟩) (msg := seedMsg ab)
      rfl rfl rfl rfl rfl hG)

/-- The first atomic access of the word is a `Release` RMW that reads the
seeded message and writes byte `k` at `(tsA, t]`. -/
theorem rmwPrim0_some {tid : ThreadId} {cb ab : Nat} {cm : CallerMemory}
    {cc : List (Nat × MemoryCellClocks)}
    {ths : List ConcThreadState} {fr : List FrameState} {mc ma : MoView}
    {hb hfa : HbClock} {mx : Bool}
    {t : DenseTime}
    {cn : List AllocByte → Except FaultKind (List AllocByte)} {k : Nat}
    (hF : scAnyFenced ths = false)
    (hG : (!DenseTime.le (moViewGet mc aW) tsA || !DenseTime.lt tsA t ||
      !disjointFromPool tsA t [seedMsg ab]) = false)
    (hNext : cn [byteB ab] = .ok [byteB k])
    (hMax : DenseTime.lt tsA t = true) :
    applyAtomicRmwGated tid .release 2 0 1 0 t cn
      (stE cb ab cm cc atomEx0 ths)
      (mkTh tid fr mc ma hb hfa .active mx) =
    some (.ok ([byteB ab], mem2 cb k,
      [atomEx (hbSet [] tid (hbGet hb tid)) (hbSet [] tid (hbGet hb tid))
          [seedMsg ab,
            mkMsg tsA t k (moViewJoin [] (moViewSet mc aW t))
              (hbJoin [] hb)]
          (DenseTime.max tsA t),
        cellEx cc],
      mkTh tid fr (moViewSet mc aW t) (moViewJoin ma []) hb
        (hbJoin hfa []) .active (mx || true), [])) :=
  (applyAtomicRmwGated_eq_orc11 rfl (gateFen hF)).trans
    ((rmwOrc_some (pool := ⟨0, 1, [seedMsg ab]⟩) (msg := seedMsg ab)
      rfl rfl rfl rfl rfl hG hNext rfl).trans (by
      rw [commitAtomicRmwMsg_mem_of_max (pool := ⟨0, 1, [seedMsg ab]⟩)
        hMax]
      rfl))

/-- The first atomic access of the word seeds its pool with `seedMsg`:
no load reads another message. -/
theorem loadPrim0_none_idx {tid : ThreadId} {cb ab : Nat} {cm : CallerMemory}
    {cc : List (Nat × MemoryCellClocks)}
    {ths : List ConcThreadState} {fr : List FrameState} {mc ma : MoView}
    {hb hfa : HbClock} {mx : Bool}
    {i : Nat}
    (hF : scAnyFenced ths = false) :
    applyAtomicLoadGated tid .acquire 2 0 1 (i + 1)
      (stE cb ab cm cc atomEx0 ths)
      (mkTh tid fr mc ma hb hfa .active mx) = none :=
  (applyAtomicLoadGated_eq_orc11 rfl (gateFen hF)).trans
    (loadOrc_none_idx (pool := ⟨0, 1, [seedMsg ab]⟩) (.inr rfl) rfl rfl rfl
      rfl)

/-- The first atomic access of the word is an `Acquire` load of the
seeded message. -/
theorem loadPrim0_some {tid : ThreadId} {cb ab : Nat} {cm : CallerMemory}
    {cc : List (Nat × MemoryCellClocks)}
    {ths : List ConcThreadState} {fr : List FrameState} {mc ma : MoView}
    {hb hfa : HbClock} {mx : Bool}
    (hF : scAnyFenced ths = false)
    (hLe : DenseTime.le (moViewGet mc aW) tsA = true) :
    applyAtomicLoadGated tid .acquire 2 0 1 0
      (stE cb ab cm cc atomEx0 ths)
      (mkTh tid fr mc ma hb hfa .active mx) =
    some (.ok ([byteB ab],
      [atomEx (hbSet [] tid (hbGet hb tid)) [] [seedMsg ab] tsA, cellEx cc],
      mkTh tid fr (moViewJoin (moViewSet mc aW tsA) []) (moViewJoin ma [])
        (hbJoin hb []) (hbJoin hfa []) .active (mx || true), [])) :=
  (applyAtomicLoadGated_eq_orc11 rfl (gateFen hF)).trans
    ((loadOrc_some (pool := ⟨0, 1, [seedMsg ab]⟩) (msg := seedMsg ab)
      (.inr rfl) rfl rfl rfl rfl hLe).trans rfl)

/-! ### Steps of the thread at position `b` of an explicit state -/

/-- State `stE` whose thread at position `b` is
`mkTh (tidOf b) fr mc ma hb hfa st mx` and whose other thread is `o`. The
components of the stepping thread are the trailing arguments. -/
@[expose] noncomputable def stB (b : Bool) (cb ab : Nat) (cm : CallerMemory)
    (cc : List (Nat × MemoryCellClocks)) (e2 : AllocConcExtra)
    (o : ConcThreadState) (fr : List FrameState) (mc ma : MoView)
    (hb hfa : HbClock) (st : ConcThreadStatus) (mx : Bool) :
    ConcurrentState :=
  stE cb ab cm cc e2 (pair b (mkTh (tidOf b) fr mc ma hb hfa st mx) o)

/-- Non-atomic `.step` on an explicit state. The step may access the
payload byte: `hEx` is its race check against the cell clocks `cc`, and
`cb'` is the payload byte after the step. It does not read the atomic
word, the views, or the other thread. -/
theorem na_mem2 (b : Bool) {p : Program} {cb cb' ab : Nat}
    {cm : CallerMemory} {cc cc' : List (Nat × MemoryCellClocks)}
    {i2 : MemoryCellClocks} {c2 : List (Nat × MemoryCellClocks)}
    {p2 : List AtomicPoolEntry} {h2 : List (Nat × DenseTime)}
    {o : ConcThreadState} {frame : FrameState}
    {rest frames' : List FrameState} {mc ma : MoView} {hb hfa : HbClock}
    {mx : Bool} {body : Body} {bb : BasicBlock} {accs : List MemAccess}
    (hBody : Trusted.MirSemantics.getElem? p.bodies frame.defId = some body)
    (hBB : Trusted.MirSemantics.getElem? body.basicBlocks frame.blockIdx =
      some bb)
    (hPt : NaPoint bb frame.stmtIdx)
    (hAcc : stepAccessesV2 p body frame rest (mem2 cb ab) = .ok accs)
    (hEx : applyMemAccesses (tidOf b) hb accs
      [cellEx cc, ⟨2, i2, c2, p2, h2⟩] =
      .ok [cellEx cc', ⟨2, i2, c2, p2, h2⟩])
    (hSeq : evalStepV2 p ⟨frame :: rest, cm, mem2 cb ab⟩ =
      .step ⟨frames', cm, mem2 cb' ab⟩) :
    tryConcStepV2 p
        (stB b cb ab cm cc ⟨2, i2, c2, p2, h2⟩ o (frame :: rest) mc ma hb
          hfa .active mx) ⟨tidOf b, .stepNormal⟩ =
      some (.step
        (stB b cb' ab cm cc' ⟨2, i2, c2, p2, h2⟩ o frames' mc ma
          (hbTick hb (tidOf b)) hfa .active mx)) :=
  na_step2 b hBody hBB hPt hAcc hEx hSeq rfl rfl

/-- Non-atomic `.done` on an explicit state: the thread finishes with
`out` without a memory access. -/
theorem na_ret2 (b : Bool) {p : Program} {cb ab : Nat} {cm : CallerMemory}
    {cc : List (Nat × MemoryCellClocks)}
    {i2 : MemoryCellClocks} {c2 : List (Nat × MemoryCellClocks)}
    {p2 : List AtomicPoolEntry} {h2 : List (Nat × DenseTime)}
    {o : ConcThreadState} {frame : FrameState} {rest : List FrameState}
    {mc ma : MoView} {hb hfa : HbClock} {mx : Bool} {body : Body}
    {bb : BasicBlock} {out : TerminalOut}
    (hBody : Trusted.MirSemantics.getElem? p.bodies frame.defId = some body)
    (hBB : Trusted.MirSemantics.getElem? body.basicBlocks frame.blockIdx =
      some bb)
    (hPt : NaPoint bb frame.stmtIdx)
    (hAcc : stepAccessesV2 p body frame rest (mem2 cb ab) = .ok [])
    (hSeq : evalStepV2 p ⟨frame :: rest, cm, mem2 cb ab⟩ = .done out) :
    tryConcStepV2 p
        (stB b cb ab cm cc ⟨2, i2, c2, p2, h2⟩ o (frame :: rest) mc ma hb
          hfa .active mx) ⟨tidOf b, .stepNormal⟩ =
      some (.step
        (stB b cb ab cm cc ⟨2, i2, c2, p2, h2⟩ o [] mc ma
          (hbTick hb (tidOf b)) hfa (.finished out) mx)) :=
  na_done2 b hBody hBB hPt hAcc rfl hSeq rfl rfl

/-- Row of a thread at a non-atomic program point, from its step and the
absence of an enabled `.atomicSelect` choice. -/
theorem ThRow.na {p : Program} {s s' : ConcurrentState} {tid : ThreadId}
    {Succ : ConcurrentState → Prop}
    (hn : tryConcStepV2 p s ⟨tid, .stepNormal⟩ = some (.step s'))
    (ha : ∀ (m : Nat) (f t : DenseTime) (b : Bool),
      tryConcStepV2 p s ⟨tid, .atomicSelect m f t b⟩ = none)
    (hs : Succ s') : ThRow p s tid Succ :=
  ThRow.normal hn ha hs

/-- Row of a thread at an atomic access: `.stepNormal` is not enabled,
every enabled `.atomicSelect` choice steps into `Succ`, and one choice is
enabled. -/
theorem ThRow.atomic {p : Program} {s : ConcurrentState} {tid : ThreadId}
    {Succ : ConcurrentState → Prop}
    (hn : tryConcStepV2 p s ⟨tid, .stepNormal⟩ = none)
    (hSel : ∀ (m : Nat) (f t : DenseTime) (b : Bool)
      (r : StepResult ConcurrentState TerminalOut),
      tryConcStepV2 p s ⟨tid, .atomicSelect m f t b⟩ = some r →
        ∃ s', r = .step s' ∧ Succ s')
    (hEn : ∃ (m : Nat) (f t : DenseTime) (b : Bool),
      (tryConcStepV2 p s ⟨tid, .atomicSelect m f t b⟩).isSome = true) :
    ThRow p s tid Succ :=
  ⟨fun a r h =>
      match a, h with
      | .stepNormal, h => (none_ne_some h hn).elim
      | .atomicSelect m f t b, h => hSel m f t b r h,
    Or.inl (
      match hEn with
      | ⟨m, f, t, b, he⟩ => ⟨.atomicSelect m f t b, he⟩)⟩

/-- Row of a thread whose every choice takes the same step (a fence). -/
theorem ThRow.any {p : Program} {s s' : ConcurrentState} {tid : ThreadId}
    {Succ : ConcurrentState → Prop}
    (h : ∀ a : ConcThreadAction,
      tryConcStepV2 p s ⟨tid, a⟩ = some (.step s'))
    (hs : Succ s') : ThRow p s tid Succ :=
  ⟨fun a _ hr => ⟨s', eq_step_of_try hr (h a), hs⟩,
    Or.inl ⟨.stepNormal, by rw [h]; rfl⟩⟩

/-- An enabled step is `isSome`. -/
theorem isSome_of_step {x : Option (StepResult ConcurrentState TerminalOut)}
    {s' : ConcurrentState} (h : x = some (.step s')) : x.isSome = true := by
  rw [h]
  rfl

/-! ## 13. `RawSpinLock`: Program-Point Lemmas -/

/-- An initialized immediate local. -/
@[expose] noncomputable def imm (v : Val) : LocalSlot := .immediate (some v)

/-- An uninitialized immediate local. -/
@[expose] noncomputable def unin : LocalSlot := .immediate none

@[expose] noncomputable def scU8 (n : Nat) : Val :=
  .scalar ⟨.i8, false, BitVec.ofNat 128 n⟩

@[expose] noncomputable def scIsz (n : Nat) : Val :=
  .scalar ⟨.isize, true, BitVec.ofNat 128 n⟩

/-- `Result<u8, u8>` value of a `compare_exchange`: variant `i` holding
the old byte `n`. -/
@[expose] noncomputable def casRes (i n : Nat) : Val :=
  .adtVal i (.tuple [scU8 n])

/-- One frame of body `0` at block `blk`, statement `i`, with locals
`ls`. -/
@[expose] noncomputable def fr1 (blk i : Nat) (ls : List LocalSlot) :
    List FrameState :=
  [⟨0, blk, i, ls, none, none, none⟩]

/-- Terminal output of a thread that returns `()` when the payload byte
is `cb` and the atomic byte is `ab`. -/
@[expose] noncomputable def retOut (cb ab : Nat) : TerminalOut :=
  .returned ⟨.unit, ⟨(mem2 cb ab).allocations⟩⟩

/-- Locals of `lockBody`: the `compare_exchange` result `r`, the raw
payload pointer `rp`, and the discriminant `d`. -/
@[expose] noncomputable def lkLoc (r rp d : LocalSlot) : List LocalSlot :=
  [imm .unit, imm atomPtr, imm cellPtr, r, rp, imm .unit, d]

theorem lkBB0 :
    Trusted.MirSemantics.getElem? (lockBody ordAcquire).basicBlocks 0 =
      some ⟨[], .coreCall (.atomicCompareExchange byteTy)
        [.copy ⟨1, []⟩, byteOp 0, byteOp 1, ordAcquire, ordRelaxed]
        ⟨3, []⟩ (some 1) .continue_, false⟩ := rfl

theorem lkBB1 :
    Trusted.MirSemantics.getElem? (lockBody ordAcquire).basicBlocks 1 =
      some ⟨[.assign ⟨6, []⟩ (.discriminant ⟨3, []⟩)],
        .switchInt (.copy ⟨6, []⟩) ⟨[(BitVec.ofNat 128 0, 2)], 5⟩,
        false⟩ := rfl

theorem lkBB2 :
    Trusted.MirSemantics.getElem? (lockBody ordAcquire).basicBlocks 2 =
      some ⟨[], .coreCall (.unsafeCellGet byteTy) [.copy ⟨2, []⟩]
        ⟨4, []⟩ (some 3) .continue_, false⟩ := rfl

theorem lkBB3 :
    Trusted.MirSemantics.getElem? (lockBody ordAcquire).basicBlocks 3 =
      some ⟨[.assign ⟨4, [.deref]⟩ (.use (byteOp 7))],
        .coreCall (.atomicStore byteTy)
          [.copy ⟨1, []⟩, byteOp 0, ordRelease] ⟨5, []⟩ (some 4)
          .continue_, false⟩ := rfl

theorem lkBB4 :
    Trusted.MirSemantics.getElem? (lockBody ordAcquire).basicBlocks 4 =
      some ⟨[], .return_, false⟩ := rfl

theorem lkBB5 :
    Trusted.MirSemantics.getElem? (lockBody ordAcquire).basicBlocks 5 =
      some ⟨[], .return_, false⟩ := rfl

/-- A `switchInt` terminator is a non-atomic program point. -/
theorem naPoint_switch {stmts : List StatementKind} {d : Operand}
    {ts : SwitchTargets} {c : Bool} {i : Nat} :
    NaPoint ⟨stmts, .switchInt d ts, c⟩ i :=
  .inr ⟨fun _ _ _ _ _ h => (nomatch h),
    fun _ _ _ _ _ h => (nomatch h),
    fun _ _ _ _ _ h => (nomatch h)⟩

/-- A `return` terminator is a non-atomic program point. -/
theorem naPoint_return {stmts : List StatementKind} {c : Bool} {i : Nat} :
    NaPoint ⟨stmts, .return_, c⟩ i :=
  .inr ⟨fun _ _ _ _ _ h => (nomatch h),
    fun _ _ _ _ _ h => (nomatch h),
    fun _ _ _ _ _ h => (nomatch h)⟩

/-- An `UnsafeCell::get` terminator is a non-atomic program point. -/
theorem naPoint_cellGet {stmts : List StatementKind} {ty : MirTy}
    {args : List Operand} {dst : Place} {tgt : Option BasicBlockId}
    {uw : UnwindAction} {c : Bool} {i : Nat} :
    NaPoint ⟨stmts, .coreCall (.unsafeCellGet ty) args dst tgt uw, c⟩ i :=
  .inr ⟨fun _ _ _ _ _ h => (by cases h; rfl),
    fun _ _ _ _ _ h => (nomatch h),
    fun _ _ _ _ _ h => (nomatch h)⟩

/-- Locals of a thread of the lock inside the critical section. -/
@[expose] noncomputable def lkLw : List LocalSlot :=
  lkLoc (imm (casRes 0 0)) (imm cellPtr) (imm (scIsz 0))

/-- Locals of a thread of the lock before its `compare_exchange`. -/
@[expose] noncomputable def lkL0 : List LocalSlot := lkLoc unin unin unin

/-- `_6 = discriminant(_3)` after a successful `compare_exchange`. -/
theorem lk_p1ok (b : Bool) {cb ab : Nat} {cm : CallerMemory}
    {cc : List (Nat × MemoryCellClocks)} {i2 : MemoryCellClocks}
    {c2 : List (Nat × MemoryCellClocks)} {p2 : List AtomicPoolEntry}
    {h2 : List (Nat × DenseTime)} {o : ConcThreadState} {mc ma : MoView}
    {hb hfa : HbClock} {mx : Bool} :
    tryConcStepV2 (lockProg ordAcquire)
        (stB b cb ab cm cc ⟨2, i2, c2, p2, h2⟩ o
          (fr1 1 0 (lkLoc (imm (casRes 0 0)) unin unin))
          mc ma hb hfa .active mx) ⟨tidOf b, .stepNormal⟩ =
      some (.step
        (stB b cb ab cm cc ⟨2, i2, c2, p2, h2⟩ o
          (fr1 1 1 (lkLoc (imm (casRes 0 0)) unin (imm (scIsz 0))))
          mc ma (hbTick hb (tidOf b)) hfa .active mx)) :=
  na_mem2 b (body := lockBody ordAcquire) rfl lkBB1 (.inl rfl) rfl rfl rfl

/-- `_6 = discriminant(_3)` after a failed `compare_exchange`. -/
theorem lk_p1err (b : Bool) {cb ab : Nat} {cm : CallerMemory}
    {cc : List (Nat × MemoryCellClocks)} {i2 : MemoryCellClocks}
    {c2 : List (Nat × MemoryCellClocks)} {p2 : List AtomicPoolEntry}
    {h2 : List (Nat × DenseTime)} {o : ConcThreadState} {mc ma : MoView}
    {hb hfa : HbClock} {mx : Bool} :
    tryConcStepV2 (lockProg ordAcquire)
        (stB b cb ab cm cc ⟨2, i2, c2, p2, h2⟩ o
          (fr1 1 0 (lkLoc (imm (casRes 1 1)) unin unin))
          mc ma hb hfa .active mx) ⟨tidOf b, .stepNormal⟩ =
      some (.step
        (stB b cb ab cm cc ⟨2, i2, c2, p2, h2⟩ o
          (fr1 1 1 (lkLoc (imm (casRes 1 1)) unin (imm (scIsz 1))))
          mc ma (hbTick hb (tidOf b)) hfa .active mx)) :=
  na_mem2 b (body := lockBody ordAcquire) rfl lkBB1 (.inl rfl) rfl rfl rfl

/-- `switchInt(_6)` into the critical section. -/
theorem lk_p2ok (b : Bool) {cb ab : Nat} {cm : CallerMemory}
    {cc : List (Nat × MemoryCellClocks)} {i2 : MemoryCellClocks}
    {c2 : List (Nat × MemoryCellClocks)} {p2 : List AtomicPoolEntry}
    {h2 : List (Nat × DenseTime)} {o : ConcThreadState} {mc ma : MoView}
    {hb hfa : HbClock} {mx : Bool} :
    tryConcStepV2 (lockProg ordAcquire)
        (stB b cb ab cm cc ⟨2, i2, c2, p2, h2⟩ o
          (fr1 1 1 (lkLoc (imm (casRes 0 0)) unin (imm (scIsz 0))))
          mc ma hb hfa .active mx) ⟨tidOf b, .stepNormal⟩ =
      some (.step
        (stB b cb ab cm cc ⟨2, i2, c2, p2, h2⟩ o
          (fr1 2 0 (lkLoc (imm (casRes 0 0)) unin (imm (scIsz 0))))
          mc ma (hbTick hb (tidOf b)) hfa .active mx)) :=
  na_mem2 b (body := lockBody ordAcquire) rfl lkBB1 naPoint_switch rfl rfl rfl

/-- `switchInt(_6)` to the failure return. -/
theorem lk_p2err (b : Bool) {cb ab : Nat} {cm : CallerMemory}
    {cc : List (Nat × MemoryCellClocks)} {i2 : MemoryCellClocks}
    {c2 : List (Nat × MemoryCellClocks)} {p2 : List AtomicPoolEntry}
    {h2 : List (Nat × DenseTime)} {o : ConcThreadState} {mc ma : MoView}
    {hb hfa : HbClock} {mx : Bool} :
    tryConcStepV2 (lockProg ordAcquire)
        (stB b cb ab cm cc ⟨2, i2, c2, p2, h2⟩ o
          (fr1 1 1 (lkLoc (imm (casRes 1 1)) unin (imm (scIsz 1))))
          mc ma hb hfa .active mx) ⟨tidOf b, .stepNormal⟩ =
      some (.step
        (stB b cb ab cm cc ⟨2, i2, c2, p2, h2⟩ o
          (fr1 5 0 (lkLoc (imm (casRes 1 1)) unin (imm (scIsz 1))))
          mc ma (hbTick hb (tidOf b)) hfa .active mx)) :=
  na_mem2 b (body := lockBody ordAcquire) rfl lkBB1 naPoint_switch rfl rfl rfl

/-- `_4 = UnsafeCell::get(_2)`. -/
theorem lk_p3 (b : Bool) {cb ab : Nat} {cm : CallerMemory}
    {cc : List (Nat × MemoryCellClocks)} {i2 : MemoryCellClocks}
    {c2 : List (Nat × MemoryCellClocks)} {p2 : List AtomicPoolEntry}
    {h2 : List (Nat × DenseTime)} {o : ConcThreadState} {mc ma : MoView}
    {hb hfa : HbClock} {mx : Bool} :
    tryConcStepV2 (lockProg ordAcquire)
        (stB b cb ab cm cc ⟨2, i2, c2, p2, h2⟩ o
          (fr1 2 0 (lkLoc (imm (casRes 0 0)) unin (imm (scIsz 0))))
          mc ma hb hfa .active mx) ⟨tidOf b, .stepNormal⟩ =
      some (.step
        (stB b cb ab cm cc ⟨2, i2, c2, p2, h2⟩ o
          (fr1 3 0 lkLw)
          mc ma (hbTick hb (tidOf b)) hfa .active mx)) :=
  na_mem2 b (body := lockBody ordAcquire) rfl lkBB2 naPoint_cellGet rfl rfl rfl

/-- `(*_4) = 7`: the non-atomic payload write. `hEx` is its race check
against the cell clocks `cc` under the clock `hb` of the thread. -/
theorem lk_p4 (b : Bool) {cb ab : Nat} {cm : CallerMemory}
    {cc cc' : List (Nat × MemoryCellClocks)} {i2 : MemoryCellClocks}
    {c2 : List (Nat × MemoryCellClocks)} {p2 : List AtomicPoolEntry}
    {h2 : List (Nat × DenseTime)} {o : ConcThreadState} {mc ma : MoView}
    {hb hfa : HbClock} {mx : Bool}
    (hEx : applyMemAccesses (tidOf b) hb [⟨.write, 1, 0, 1⟩]
      [cellEx cc, ⟨2, i2, c2, p2, h2⟩] =
      .ok [cellEx cc', ⟨2, i2, c2, p2, h2⟩]) :
    tryConcStepV2 (lockProg ordAcquire)
        (stB b cb ab cm cc ⟨2, i2, c2, p2, h2⟩ o
          (fr1 3 0 lkLw)
          mc ma hb hfa .active mx) ⟨tidOf b, .stepNormal⟩ =
      some (.step
        (stB b 7 ab cm cc' ⟨2, i2, c2, p2, h2⟩ o
          (fr1 3 1 lkLw)
          mc ma (hbTick hb (tidOf b)) hfa .active mx)) :=
  na_mem2 b (body := lockBody ordAcquire) rfl lkBB3 (.inl rfl) rfl hEx rfl

/-- `return` after the unlock. -/
theorem lk_p6 (b : Bool) {cb ab : Nat}
    {cc : List (Nat × MemoryCellClocks)} {i2 : MemoryCellClocks}
    {c2 : List (Nat × MemoryCellClocks)} {p2 : List AtomicPoolEntry}
    {h2 : List (Nat × DenseTime)} {o : ConcThreadState} {mc ma : MoView}
    {hb hfa : HbClock} {mx : Bool} :
    tryConcStepV2 (lockProg ordAcquire)
        (stB b cb ab (syncCm 0) cc ⟨2, i2, c2, p2, h2⟩ o
          (fr1 4 0 lkLw)
          mc ma hb hfa .active mx) ⟨tidOf b, .stepNormal⟩ =
      some (.step
        (stB b cb ab (syncCm 0) cc ⟨2, i2, c2, p2, h2⟩ o [] mc ma
          (hbTick hb (tidOf b)) hfa (.finished (retOut cb ab)) mx)) :=
  na_ret2 b (body := lockBody ordAcquire) rfl lkBB4 naPoint_return rfl rfl

/-- `return` after a failed `compare_exchange`. -/
theorem lk_p6f (b : Bool) {cb ab : Nat}
    {cc : List (Nat × MemoryCellClocks)} {i2 : MemoryCellClocks}
    {c2 : List (Nat × MemoryCellClocks)} {p2 : List AtomicPoolEntry}
    {h2 : List (Nat × DenseTime)} {o : ConcThreadState} {mc ma : MoView}
    {hb hfa : HbClock} {mx : Bool} :
    tryConcStepV2 (lockProg ordAcquire)
        (stB b cb ab (syncCm 0) cc ⟨2, i2, c2, p2, h2⟩ o
          (fr1 5 0 (lkLoc (imm (casRes 1 1)) unin (imm (scIsz 1))))
          mc ma hb hfa .active mx) ⟨tidOf b, .stepNormal⟩ =
      some (.step
        (stB b cb ab (syncCm 0) cc ⟨2, i2, c2, p2, h2⟩ o [] mc ma
          (hbTick hb (tidOf b)) hfa (.finished (retOut cb ab)) mx)) :=
  na_ret2 b (body := lockBody ordAcquire) rfl lkBB5 naPoint_return rfl rfl

/-- The `compare_exchange(0, 1, Acquire, Relaxed)` step of the thread at
position `b` is the continuation of the gated primitive. The step reads
the frame and the memory; the shadow metadata, the views, the clocks, and
the other thread are passed to the primitive unchanged. -/
theorem lk_cas_at (b : Bool) {cb ab : Nat} {cm : CallerMemory}
    {cc : List (Nat × MemoryCellClocks)} {e2 : AllocConcExtra}
    {o : ConcThreadState} {mc ma : MoView} {hb hfa : HbClock} {mx : Bool}
    {m : Nat} {f t : DenseTime} {sp : Bool} :
    tryConcStepV2 (lockProg ordAcquire)
        (stB b cb ab cm cc e2 o (fr1 0 0 lkL0) mc ma hb hfa .active mx)
        ⟨tidOf b, .atomicSelect m f t sp⟩ =
      casFinish byteTy (tidOf b) (lockBody ordAcquire)
        ⟨0, 0, 0, lkL0, none, none, none⟩
        (stB b cb ab cm cc e2 o (fr1 0 0 lkL0) mc ma hb hfa .active mx)
        (mkTh (tidOf b) (fr1 0 0 lkL0) mc ma hb hfa .active mx) lkL0 []
        ⟨3, []⟩ (some 1)
        (applyAtomicCasGated false (tidOf b) .acquire .relaxed 2 0 1 m t sp
          (casMatch byteTy (scU8 0)) [byteB 1]
          (stB b cb ab cm cc e2 o (fr1 0 0 lkL0) mc ma hb hfa .active mx)
          (mkTh (tidOf b) (fr1 0 0 lkL0) mc ma hb hfa .active mx)) :=
  match b with
  | false =>
    cas_at (rest := []) rfl rfl rfl rfl lkBB0 rfl rfl rfl rfl rfl rfl rfl
      rfl rfl rfl rfl rfl rfl rfl rfl
  | true =>
    cas_at (rest := []) rfl rfl rfl rfl lkBB0 rfl rfl rfl rfl rfl rfl rfl
      rfl rfl rfl rfl rfl rfl rfl rfl

theorem lk_cas_normal (b : Bool) {cb ab : Nat} {cm : CallerMemory}
    {cc : List (Nat × MemoryCellClocks)} {e2 : AllocConcExtra}
    {o : ConcThreadState} {mc ma : MoView} {hb hfa : HbClock} {mx : Bool} :
    tryConcStepV2 (lockProg ordAcquire)
        (stB b cb ab cm cc e2 o (fr1 0 0 lkL0) mc ma hb hfa .active mx)
        ⟨tidOf b, .stepNormal⟩ = none :=
  match b with
  | false =>
    cas_at_normal (rest := []) (th := mkTh 0 (fr1 0 0 lkL0) mc ma hb hfa
      .active mx) rfl rfl rfl rfl lkBB0 rfl rfl rfl rfl rfl rfl rfl rfl rfl
      rfl rfl
  | true =>
    cas_at_normal (rest := []) (th := mkTh 1 (fr1 0 0 lkL0) mc ma hb hfa
      .active mx) rfl rfl rfl rfl lkBB0 rfl rfl rfl rfl rfl rfl rfl rfl rfl
      rfl rfl

/-- The `store(0, Release)` step of the thread at position `b` is the
continuation of the gated primitive. -/
theorem lk_store_at (b : Bool) {cb ab : Nat} {cm : CallerMemory}
    {cc : List (Nat × MemoryCellClocks)} {e2 : AllocConcExtra}
    {o : ConcThreadState} {mc ma : MoView} {hb hfa : HbClock} {mx : Bool}
    {m : Nat} {f t : DenseTime} {sp : Bool} :
    tryConcStepV2 (lockProg ordAcquire)
        (stB b cb ab cm cc e2 o (fr1 3 1 lkLw) mc ma hb hfa
          .active mx)
        ⟨tidOf b, .atomicSelect m f t sp⟩ =
      storeFinish (tidOf b) (lockBody ordAcquire)
        ⟨0, 3, 1, lkLw, none, none, none⟩
        (stB b cb ab cm cc e2 o (fr1 3 1 lkLw) mc ma hb hfa
          .active mx)
        (mkTh (tidOf b) (fr1 3 1 lkLw) mc ma hb hfa .active mx)
        lkLw [] ⟨5, []⟩ (some 4)
        (applyAtomicStoreGated (tidOf b) .release 2 0 1 f t [byteB 0]
          (stB b cb ab cm cc e2 o (fr1 3 1 lkLw) mc ma hb hfa
            .active mx)
          (mkTh (tidOf b) (fr1 3 1 lkLw) mc ma hb hfa .active
            mx)) :=
  match b with
  | false =>
    store_at (rest := []) rfl rfl rfl rfl lkBB3 rfl rfl rfl rfl rfl rfl rfl
      rfl rfl rfl rfl rfl rfl rfl
  | true =>
    store_at (rest := []) rfl rfl rfl rfl lkBB3 rfl rfl rfl rfl rfl rfl rfl
      rfl rfl rfl rfl rfl rfl rfl

theorem lk_store_normal (b : Bool) {cb ab : Nat} {cm : CallerMemory}
    {cc : List (Nat × MemoryCellClocks)} {e2 : AllocConcExtra}
    {o : ConcThreadState} {mc ma : MoView} {hb hfa : HbClock} {mx : Bool} :
    tryConcStepV2 (lockProg ordAcquire)
        (stB b cb ab cm cc e2 o (fr1 3 1 lkLw) mc ma hb hfa
          .active mx)
        ⟨tidOf b, .stepNormal⟩ = none :=
  match b with
  | false =>
    store_at_normal (rest := []) (th := mkTh 0 (fr1 3 1 lkLw)
      mc ma hb hfa .active mx) rfl rfl rfl rfl lkBB3 rfl rfl rfl rfl rfl rfl
      rfl rfl rfl rfl
  | true =>
    store_at_normal (rest := []) (th := mkTh 1 (fr1 3 1 lkLw)
      mc ma hb hfa .active mx) rfl rfl rfl rfl lkBB3 rfl rfl rfl rfl rfl rfl
      rfl rfl rfl rfl

/-! ### Transitions of the lock's atomic accesses

Each lemma is one `tryConcStepV2` step of the thread at position `b` for
symbolic clocks, pool messages, views, and timestamps. A hypothesis of the
form `e = x'` names the value `x'` of a timestamp-dependent component of
the successor state, so a caller can state the successor with `x'` in
normal form and discharge `e = x'` by an order lemma. -/

/-- A `compare_exchange` that reads a message holding `1` fails and moves
the thread to the failure path. -/
theorem lk_cas_fail (b : Bool) {cb ab : Nat} {cm : CallerMemory}
    {cc : List (Nat × MemoryCellClocks)} {rv wv : HbClock}
    {msgs : List AtomicMsgInterval} {h : DenseTime} {o : ConcThreadState}
    {mc ma : MoView} {hb hfa : HbClock} {mx : Bool}
    {i : Nat} {f t mf mt : DenseTime} {rel : MoView} {rhb : HbClock}
    {h' : DenseTime} {mc' ma' : MoView}
    (hO : o.scFenced = false)
    (hMsg : listGet? msgs i = some (mkMsg mf mt 1 rel rhb))
    (hLe : DenseTime.le (moViewGet mc aW) mt = true)
    (hH : DenseTime.max h mt = h')
    (hMc : moViewSet mc aW mt = mc')
    (hMa : moViewJoin ma rel = ma') :
    tryConcStepV2 (lockProg ordAcquire)
        (stB b cb ab cm cc (atomEx rv wv msgs h) o (fr1 0 0 lkL0) mc ma hb hfa
          .active mx)
        ⟨tidOf b, .atomicSelect i f t false⟩ =
      some (.step
        (stB b cb ab cm cc
          (atomEx (hbSet rv (tidOf b) (hbGet hb (tidOf b))) wv msgs h') o
          (fr1 1 0 (lkLoc (imm (casRes 1 1)) unin unin)) mc' ma'
          (hbTick hb (tidOf b)) (hbJoin hfa rhb) .active (mx || true))) := by
  subst hH
  subst hMc
  subst hMa
  cases b with
  | false =>
    exact (lk_cas_at false).trans
      (casFinish_step
        (casPrim_fail (fenced2 false rfl hO) rfl hMsg hLe rfl)
        rfl rfl rfl rfl rfl)
  | true =>
    exact (lk_cas_at true).trans
      (casFinish_step
        (casPrim_fail (fenced2 true rfl hO) rfl hMsg hLe rfl)
        rfl rfl rfl rfl rfl)

/-- A `compare_exchange` that reads a message holding `0` and writes
`(mt, t]` above every pool timestamp takes the lock. -/
theorem lk_cas_succ (b : Bool) {cb ab : Nat} {cm : CallerMemory}
    {cc : List (Nat × MemoryCellClocks)} {rv wv : HbClock}
    {msgs : List AtomicMsgInterval} {h : DenseTime} {o : ConcThreadState}
    {mc ma : MoView} {hb hfa : HbClock} {mx : Bool}
    {i : Nat} {f t mf mt : DenseTime} {rel : MoView} {rhb : HbClock}
    {h' : DenseTime} {mc' ma' rel' : MoView}
    (hO : o.scFenced = false)
    (hMsg : listGet? msgs i = some (mkMsg mf mt 0 rel rhb))
    (hLe : DenseTime.le (moViewGet mc aW) mt = true)
    (hG : (!DenseTime.lt mt t || !disjointFromPool mt t msgs) = false)
    (hMax : DenseTime.lt (maxPoolToTs msgs) t = true)
    (hH : DenseTime.max h t = h')
    (hMc : moViewSet (moViewJoin mc rel) aW t = mc')
    (hMa : moViewJoin ma rel = ma')
    (hRel : moViewJoin rel [] = rel') :
    tryConcStepV2 (lockProg ordAcquire)
        (stB b cb ab cm cc (atomEx rv wv msgs h) o (fr1 0 0 lkL0) mc ma hb hfa
          .active mx)
        ⟨tidOf b, .atomicSelect i f t false⟩ =
      some (.step
        (stB b cb 1 cm cc
          (atomEx
            (hbSet (hbSet rv (tidOf b) (hbGet hb (tidOf b))) (tidOf b)
              (hbGet hb (tidOf b)))
            (hbSet wv (tidOf b) (hbGet hb (tidOf b)))
            (msgs ++ [mkMsg mt t 1 rel' (hbJoin rhb [])]) h') o
          (fr1 1 0 (lkLoc (imm (casRes 0 0)) unin unin)) mc' ma'
          (hbTick (hbJoin hb rhb) (tidOf b)) (hbJoin hfa rhb) .active
          (mx || true))) := by
  subst hH
  subst hMc
  subst hMa
  subst hRel
  cases b with
  | false =>
    exact (lk_cas_at false).trans
      (casFinish_step
        (casPrim_succ (fenced2 false rfl hO) hMsg hLe rfl hG hMax)
        rfl rfl rfl rfl rfl)
  | true =>
    exact (lk_cas_at true).trans
      (casFinish_step
        (casPrim_succ (fenced2 true rfl hO) hMsg hLe rfl hG hMax)
        rfl rfl rfl rfl rfl)

/-- A `compare_exchange` that reads a message holding `0` is not enabled
when its write interval is empty or overlaps a message. -/
theorem lk_cas_blocked (b : Bool) {cb ab : Nat} {cm : CallerMemory}
    {cc : List (Nat × MemoryCellClocks)} {rv wv : HbClock}
    {msgs : List AtomicMsgInterval} {h : DenseTime} {o : ConcThreadState}
    {mc ma : MoView} {hb hfa : HbClock} {mx : Bool}
    {i : Nat} {f t mf mt : DenseTime} {rel : MoView} {rhb : HbClock}
    (hO : o.scFenced = false)
    (hMsg : listGet? msgs i = some (mkMsg mf mt 0 rel rhb))
    (hLe : DenseTime.le (moViewGet mc aW) mt = true)
    (hG : (!DenseTime.lt mt t || !disjointFromPool mt t msgs) = true) :
    tryConcStepV2 (lockProg ordAcquire)
        (stB b cb ab cm cc (atomEx rv wv msgs h) o (fr1 0 0 lkL0) mc ma hb hfa
          .active mx)
        ⟨tidOf b, .atomicSelect i f t false⟩ = none := by
  cases b with
  | false =>
    exact (lk_cas_at false).trans
      (casFinish_none
        (casPrim_blocked (fenced2 false rfl hO) rfl hMsg hLe rfl hG))
  | true =>
    exact (lk_cas_at true).trans
      (casFinish_none
        (casPrim_blocked (fenced2 true rfl hO) rfl hMsg hLe rfl hG))

/-- No `compare_exchange` choice reads a message index outside the
pool. -/
theorem lk_cas_none_idx (b : Bool) {cb ab : Nat} {cm : CallerMemory}
    {cc : List (Nat × MemoryCellClocks)} {rv wv : HbClock}
    {msgs : List AtomicMsgInterval} {h : DenseTime} {o : ConcThreadState}
    {mc ma : MoView} {hb hfa : HbClock} {mx : Bool}
    {i : Nat} {f t : DenseTime}
    (hO : o.scFenced = false)
    (hMsg : listGet? msgs i = none) :
    tryConcStepV2 (lockProg ordAcquire)
        (stB b cb ab cm cc (atomEx rv wv msgs h) o (fr1 0 0 lkL0) mc ma hb hfa
          .active mx)
        ⟨tidOf b, .atomicSelect i f t false⟩ = none := by
  cases b with
  | false =>
    exact (lk_cas_at false).trans
      (casFinish_none (casPrim_none_idx (fenced2 false rfl hO) rfl hMsg))
  | true =>
    exact (lk_cas_at true).trans
      (casFinish_none (casPrim_none_idx (fenced2 true rfl hO) rfl hMsg))

/-- A strong `compare_exchange` has no spurious failure. -/
theorem lk_cas_none_spur (b : Bool) {cb ab : Nat} {cm : CallerMemory}
    {cc : List (Nat × MemoryCellClocks)} {rv wv : HbClock}
    {msgs : List AtomicMsgInterval} {h : DenseTime} {o : ConcThreadState}
    {mc ma : MoView} {hb hfa : HbClock} {mx : Bool}
    {i : Nat} {f t : DenseTime}
    (hO : o.scFenced = false) :
    tryConcStepV2 (lockProg ordAcquire)
        (stB b cb ab cm cc (atomEx rv wv msgs h) o (fr1 0 0 lkL0) mc ma hb hfa
          .active mx)
        ⟨tidOf b, .atomicSelect i f t true⟩ = none := by
  cases b with
  | false =>
    exact (lk_cas_at false).trans
      (casFinish_none (casPrim_none_spur (fenced2 false rfl hO) rfl))
  | true =>
    exact (lk_cas_at true).trans
      (casFinish_none (casPrim_none_spur (fenced2 true rfl hO) rfl))

/-- The unlock `store(0, Release)` at `(f, t]` above every pool
timestamp. -/
theorem lk_store_some (b : Bool) {cb ab : Nat} {cm : CallerMemory}
    {cc : List (Nat × MemoryCellClocks)} {rv wv : HbClock}
    {msgs : List AtomicMsgInterval} {h : DenseTime} {o : ConcThreadState}
    {mc ma : MoView} {hb hfa : HbClock} {mx : Bool}
    {m : Nat} {f t : DenseTime} {sp : Bool} {h' : DenseTime}
    {mc' : MoView}
    (hO : o.scFenced = false)
    (hG : (!DenseTime.lt f t || !DenseTime.lt (moViewGet mc aW) t ||
      !disjointFromPool f t msgs) = false)
    (hMax : DenseTime.lt (maxPoolToTs msgs) t = true)
    (hH : DenseTime.max h t = h')
    (hMc : moViewSet mc aW t = mc') :
    tryConcStepV2 (lockProg ordAcquire)
        (stB b cb ab cm cc (atomEx rv wv msgs h) o
          (fr1 3 1 lkLw) mc ma hb hfa .active mx)
        ⟨tidOf b, .atomicSelect m f t sp⟩ =
      some (.step
        (stB b cb 0 cm cc
          (atomEx rv (hbSet wv (tidOf b) (hbGet hb (tidOf b)))
            (msgs ++ [mkMsg f t 0 mc' hb]) h') o
          (fr1 4 0 lkLw) mc' ma (hbTick hb (tidOf b)) hfa .active
          (mx || true))) := by
  subst hH
  subst hMc
  cases b with
  | false =>
    exact (lk_store_at false).trans
      (storeFinish_step (storePrim_some (fenced2 false rfl hO) hG hMax)
        rfl rfl rfl rfl)
  | true =>
    exact (lk_store_at true).trans
      (storeFinish_step (storePrim_some (fenced2 true rfl hO) hG hMax)
        rfl rfl rfl rfl)

/-- The unlock `store` is not enabled when its timestamp guard is
`true`. -/
theorem lk_store_none (b : Bool) {cb ab : Nat} {cm : CallerMemory}
    {cc : List (Nat × MemoryCellClocks)} {rv wv : HbClock}
    {msgs : List AtomicMsgInterval} {h : DenseTime} {o : ConcThreadState}
    {mc ma : MoView} {hb hfa : HbClock} {mx : Bool}
    {m : Nat} {f t : DenseTime} {sp : Bool}
    (hO : o.scFenced = false)
    (hG : (!DenseTime.lt f t || !DenseTime.lt (moViewGet mc aW) t ||
      !disjointFromPool f t msgs) = true) :
    tryConcStepV2 (lockProg ordAcquire)
        (stB b cb ab cm cc (atomEx rv wv msgs h) o
          (fr1 3 1 lkLw) mc ma hb hfa .active mx)
        ⟨tidOf b, .atomicSelect m f t sp⟩ = none := by
  cases b with
  | false =>
    exact (lk_store_at false).trans
      (storeFinish_none (storePrim_none (fenced2 false rfl hO) rfl hG))
  | true =>
    exact (lk_store_at true).trans
      (storeFinish_none (storePrim_none (fenced2 true rfl hO) rfl hG))

/-! ### No `.atomicSelect` choice at a non-atomic program point -/

theorem lk_p1ok_sel (b : Bool) {cb ab : Nat} {cm : CallerMemory}
    {cc : List (Nat × MemoryCellClocks)} {i2 : MemoryCellClocks}
    {c2 : List (Nat × MemoryCellClocks)} {p2 : List AtomicPoolEntry}
    {h2 : List (Nat × DenseTime)} {o : ConcThreadState} {mc ma : MoView}
    {hb hfa : HbClock} {mx : Bool}
    (m : Nat) (f t : DenseTime) (sp : Bool) :
    tryConcStepV2 (lockProg ordAcquire)
        (stB b cb ab cm cc ⟨2, i2, c2, p2, h2⟩ o
          (fr1 1 0 (lkLoc (imm (casRes 0 0)) unin unin))
          mc ma hb hfa .active mx) ⟨tidOf b, .atomicSelect m f t sp⟩ =
      none :=
  na_sel2 b (body := lockBody ordAcquire) rfl lkBB1 (.inl rfl) m f t sp

theorem lk_p1err_sel (b : Bool) {cb ab : Nat} {cm : CallerMemory}
    {cc : List (Nat × MemoryCellClocks)} {i2 : MemoryCellClocks}
    {c2 : List (Nat × MemoryCellClocks)} {p2 : List AtomicPoolEntry}
    {h2 : List (Nat × DenseTime)} {o : ConcThreadState} {mc ma : MoView}
    {hb hfa : HbClock} {mx : Bool}
    (m : Nat) (f t : DenseTime) (sp : Bool) :
    tryConcStepV2 (lockProg ordAcquire)
        (stB b cb ab cm cc ⟨2, i2, c2, p2, h2⟩ o
          (fr1 1 0 (lkLoc (imm (casRes 1 1)) unin unin))
          mc ma hb hfa .active mx) ⟨tidOf b, .atomicSelect m f t sp⟩ =
      none :=
  na_sel2 b (body := lockBody ordAcquire) rfl lkBB1 (.inl rfl) m f t sp

theorem lk_p2ok_sel (b : Bool) {cb ab : Nat} {cm : CallerMemory}
    {cc : List (Nat × MemoryCellClocks)} {i2 : MemoryCellClocks}
    {c2 : List (Nat × MemoryCellClocks)} {p2 : List AtomicPoolEntry}
    {h2 : List (Nat × DenseTime)} {o : ConcThreadState} {mc ma : MoView}
    {hb hfa : HbClock} {mx : Bool}
    (m : Nat) (f t : DenseTime) (sp : Bool) :
    tryConcStepV2 (lockProg ordAcquire)
        (stB b cb ab cm cc ⟨2, i2, c2, p2, h2⟩ o
          (fr1 1 1 (lkLoc (imm (casRes 0 0)) unin (imm (scIsz 0))))
          mc ma hb hfa .active mx) ⟨tidOf b, .atomicSelect m f t sp⟩ =
      none :=
  na_sel2 b (body := lockBody ordAcquire) rfl lkBB1 naPoint_switch m f t sp

theorem lk_p2err_sel (b : Bool) {cb ab : Nat} {cm : CallerMemory}
    {cc : List (Nat × MemoryCellClocks)} {i2 : MemoryCellClocks}
    {c2 : List (Nat × MemoryCellClocks)} {p2 : List AtomicPoolEntry}
    {h2 : List (Nat × DenseTime)} {o : ConcThreadState} {mc ma : MoView}
    {hb hfa : HbClock} {mx : Bool}
    (m : Nat) (f t : DenseTime) (sp : Bool) :
    tryConcStepV2 (lockProg ordAcquire)
        (stB b cb ab cm cc ⟨2, i2, c2, p2, h2⟩ o
          (fr1 1 1 (lkLoc (imm (casRes 1 1)) unin (imm (scIsz 1))))
          mc ma hb hfa .active mx) ⟨tidOf b, .atomicSelect m f t sp⟩ =
      none :=
  na_sel2 b (body := lockBody ordAcquire) rfl lkBB1 naPoint_switch m f t sp

theorem lk_p3_sel (b : Bool) {cb ab : Nat} {cm : CallerMemory}
    {cc : List (Nat × MemoryCellClocks)} {i2 : MemoryCellClocks}
    {c2 : List (Nat × MemoryCellClocks)} {p2 : List AtomicPoolEntry}
    {h2 : List (Nat × DenseTime)} {o : ConcThreadState} {mc ma : MoView}
    {hb hfa : HbClock} {mx : Bool}
    (m : Nat) (f t : DenseTime) (sp : Bool) :
    tryConcStepV2 (lockProg ordAcquire)
        (stB b cb ab cm cc ⟨2, i2, c2, p2, h2⟩ o
          (fr1 2 0 (lkLoc (imm (casRes 0 0)) unin (imm (scIsz 0))))
          mc ma hb hfa .active mx) ⟨tidOf b, .atomicSelect m f t sp⟩ =
      none :=
  na_sel2 b (body := lockBody ordAcquire) rfl lkBB2 naPoint_cellGet m f t sp

theorem lk_p4_sel (b : Bool) {cb ab : Nat} {cm : CallerMemory}
    {cc : List (Nat × MemoryCellClocks)} {i2 : MemoryCellClocks}
    {c2 : List (Nat × MemoryCellClocks)} {p2 : List AtomicPoolEntry}
    {h2 : List (Nat × DenseTime)} {o : ConcThreadState} {mc ma : MoView}
    {hb hfa : HbClock} {mx : Bool}
    (m : Nat) (f t : DenseTime) (sp : Bool) :
    tryConcStepV2 (lockProg ordAcquire)
        (stB b cb ab cm cc ⟨2, i2, c2, p2, h2⟩ o
          (fr1 3 0 lkLw)
          mc ma hb hfa .active mx) ⟨tidOf b, .atomicSelect m f t sp⟩ =
      none :=
  na_sel2 b (body := lockBody ordAcquire) rfl lkBB3 (.inl rfl) m f t sp

theorem lk_p6_sel (b : Bool) {cb ab : Nat} {cm : CallerMemory}
    {cc : List (Nat × MemoryCellClocks)} {i2 : MemoryCellClocks}
    {c2 : List (Nat × MemoryCellClocks)} {p2 : List AtomicPoolEntry}
    {h2 : List (Nat × DenseTime)} {o : ConcThreadState} {mc ma : MoView}
    {hb hfa : HbClock} {mx : Bool}
    (m : Nat) (f t : DenseTime) (sp : Bool) :
    tryConcStepV2 (lockProg ordAcquire)
        (stB b cb ab cm cc ⟨2, i2, c2, p2, h2⟩ o
          (fr1 4 0 lkLw)
          mc ma hb hfa .active mx) ⟨tidOf b, .atomicSelect m f t sp⟩ =
      none :=
  na_sel2 b (body := lockBody ordAcquire) rfl lkBB4 naPoint_return m f t sp

theorem lk_p6f_sel (b : Bool) {cb ab : Nat} {cm : CallerMemory}
    {cc : List (Nat × MemoryCellClocks)} {i2 : MemoryCellClocks}
    {c2 : List (Nat × MemoryCellClocks)} {p2 : List AtomicPoolEntry}
    {h2 : List (Nat × DenseTime)} {o : ConcThreadState} {mc ma : MoView}
    {hb hfa : HbClock} {mx : Bool}
    (m : Nat) (f t : DenseTime) (sp : Bool) :
    tryConcStepV2 (lockProg ordAcquire)
        (stB b cb ab cm cc ⟨2, i2, c2, p2, h2⟩ o
          (fr1 5 0 (lkLoc (imm (casRes 1 1)) unin (imm (scIsz 1))))
          mc ma hb hfa .active mx) ⟨tidOf b, .atomicSelect m f t sp⟩ =
      none :=
  na_sel2 b (body := lockBody ordAcquire) rfl lkBB5 naPoint_return m f t sp

/-! ## 14. `RawSpinLock`: State Family and Invariant

After the first `compare_exchange` succeeds, every reachable state of the
two-thread lock harness is `lkSt x xs ys P`: thread `tidOf x` (the winner)
is at `xs` on the success path, the other thread is at `ys`, and `P`
holds the symbolic timestamps of the lock and unlock messages. -/

/-- Program point of a thread after a successful `compare_exchange`:
`s1` discriminant, `s2` switch, `s3` `UnsafeCell::get`, `s4` payload
write, `s5` unlock store, `s6` return, `s7` finished. -/
inductive LkS where
  | s1 | s2 | s3 | s4 | s5 | s6 | s7

/-- Program point of a thread after a failed `compare_exchange`: `f1`
discriminant, `f2` switch, `f3` return, `f4` finished. -/
inductive LkF where
  | f1 | f2 | f3 | f4

/-- Program point of the thread that did not win the first
`compare_exchange`: before its `compare_exchange`, on the failure path,
or on the success path. -/
inductive LkY where
  | y0
  | f (j : LkF)
  | s (j : LkS)

/-- Symbolic parameters of a lock state: the winner's lock timestamp
`tsR q`, its unlock interval `(f2, tsR q2]`, the other thread's lock
timestamp `tsR q3` and unlock interval `(f4, tsR q4]`, and the memory
bytes each thread observed when it returned. -/
structure LkP where
  q : PosDyadic
  f2 : DenseTime
  q2 : PosDyadic
  q3 : PosDyadic
  f4 : DenseTime
  q4 : PosDyadic
  cbx : Nat
  abx : Nat
  cby : Nat
  aby : Nat

/-- The thread has written the payload. -/
@[expose] def LkS.wr : LkS → Bool
  | .s1 => false
  | .s2 => false
  | .s3 => false
  | .s4 => false
  | .s5 => true
  | .s6 => true
  | .s7 => true

/-- The thread has released the lock. -/
@[expose] def LkS.unl : LkS → Bool
  | .s1 => false
  | .s2 => false
  | .s3 => false
  | .s4 => false
  | .s5 => false
  | .s6 => true
  | .s7 => true

/-- Frames on the success path. -/
@[expose] noncomputable def lkFrS : LkS → List FrameState
  | .s1 => fr1 1 0 (lkLoc (imm (casRes 0 0)) unin unin)
  | .s2 => fr1 1 1 (lkLoc (imm (casRes 0 0)) unin (imm (scIsz 0)))
  | .s3 => fr1 2 0 (lkLoc (imm (casRes 0 0)) unin (imm (scIsz 0)))
  | .s4 => fr1 3 0 lkLw
  | .s5 => fr1 3 1 lkLw
  | .s6 => fr1 4 0 lkLw
  | .s7 => []

/-- Own clock component on the success path. -/
@[expose] def lkCkS : LkS → Nat
  | .s1 => 2
  | .s2 => 3
  | .s3 => 4
  | .s4 => 5
  | .s5 => 6
  | .s6 => 7
  | .s7 => 8

/-- Status on the success path; a finished thread observed the bytes
`cb` and `ab`. -/
@[expose] noncomputable def lkStS (cb ab : Nat) : LkS → ConcThreadStatus
  | .s1 => .active
  | .s2 => .active
  | .s3 => .active
  | .s4 => .active
  | .s5 => .active
  | .s6 => .active
  | .s7 => .finished (retOut cb ab)

/-- Frames on the failure path. -/
@[expose] noncomputable def lkFrF : LkF → List FrameState
  | .f1 => fr1 1 0 (lkLoc (imm (casRes 1 1)) unin unin)
  | .f2 => fr1 1 1 (lkLoc (imm (casRes 1 1)) unin (imm (scIsz 1)))
  | .f3 => fr1 5 0 (lkLoc (imm (casRes 1 1)) unin (imm (scIsz 1)))
  | .f4 => []

/-- Own clock component on the failure path. -/
@[expose] def lkCkF : LkF → Nat
  | .f1 => 2
  | .f2 => 3
  | .f3 => 4
  | .f4 => 5

@[expose] noncomputable def lkStF (cb ab : Nat) : LkF → ConcThreadStatus
  | .f1 => .active
  | .f2 => .active
  | .f3 => .active
  | .f4 => .finished (retOut cb ab)

/-- Clock of the thread at position `b` with own component `c`, before it
acquires a message of the other thread. -/
@[expose] def hbv (b : Bool) (c : Nat) : HbClock :=
  match b with
  | false => [c]
  | true => [0, c]

/-- Clock with component `cx` for the thread at position `x` and `cy`
for the other thread. -/
@[expose] def hbw (x : Bool) (cx cy : Nat) : HbClock :=
  match x with
  | false => [cx, cy]
  | true => [cy, cx]

/-- A view of `n` entries of the atomic word at `t`. -/
@[expose] def vw1 (t : DenseTime) : MoView := [(aW, t)]
@[expose] def vw2 (t : DenseTime) : MoView := [(aW, t), (aW, t)]
@[expose] def vw3 (t : DenseTime) : MoView := [(aW, t), (aW, t), (aW, t)]
@[expose] def vw4 (t : DenseTime) : MoView :=
  [(aW, t), (aW, t), (aW, t), (aW, t)]

/-- Thread state of the winner. -/
@[expose] noncomputable def lkTX (x : Bool) (xs : LkS) (P : LkP) :
    ConcThreadState :=
  mkTh (tidOf x) (lkFrS xs)
    (match xs.unl with
     | false => vw1 (tsR P.q)
     | true => vw2 (tsR P.q2))
    [] (hbv x (lkCkS xs)) [] (lkStS P.cbx P.abx xs) true

/-- Thread state of the other thread. On the success path it holds the
release view and the release clock of the winner's unlock message. -/
@[expose] noncomputable def lkTY (x : Bool) (ys : LkY) (P : LkP) :
    ConcThreadState :=
  match ys with
  | .y0 => mkTh (tidOf (!x)) (fr1 0 0 lkL0) [] [] (hbv (!x) 1) [] .active false
  | .f j =>
    mkTh (tidOf (!x)) (lkFrF j) (vw1 (tsR P.q)) [] (hbv (!x) (lkCkF j)) []
      (lkStF P.cby P.aby j) true
  | .s j =>
    mkTh (tidOf (!x)) (lkFrS j)
      (match j.unl with
       | false => vw3 (tsR P.q3)
       | true => vw4 (tsR P.q4))
      (vw2 (tsR P.q2)) (hbw x 6 (lkCkS j)) (hbv x 6)
      (lkStS P.cby P.aby j) true

/-- Payload byte. -/
@[expose] def lkCb (xs : LkS) : Nat :=
  match xs.wr with
  | false => 0
  | true => 7

/-- Flat atomic byte: `1` while the lock is held. -/
@[expose] def lkAbX (xs : LkS) : Nat :=
  match xs.unl with
  | false => 1
  | true => 0

@[expose] def lkAb (xs : LkS) (ys : LkY) : Nat :=
  match ys with
  | .y0 => lkAbX xs
  | .f _ => lkAbX xs
  | .s j => lkAbX j

/-- Cell clocks of the payload byte: the last writer and its clock. -/
@[expose] noncomputable def lkCcX (x : Bool) (xs : LkS) :
    List (Nat × MemoryCellClocks) :=
  match xs.wr with
  | false => []
  | true => [(0, ⟨(tidOf x, 5), [], none⟩)]

@[expose] noncomputable def lkCc (x : Bool) (xs : LkS) (ys : LkY) :
    List (Nat × MemoryCellClocks) :=
  match ys with
  | .y0 => lkCcX x xs
  | .f _ => lkCcX x xs
  | .s j =>
    match j.wr with
    | false => lkCcX x xs
    | true => [(0, ⟨(tidOf (!x), 5), [], none⟩)]

/-- Atomic read clock of the word. -/
@[expose] def lkRv (x : Bool) (ys : LkY) : HbClock :=
  match ys with
  | .y0 => hbv x 1
  | .f _ => [1, 1]
  | .s _ => [1, 1]

/-- Clock of a thread's last atomic write. -/
@[expose] def lkWx (xs : LkS) : Nat :=
  match xs.unl with
  | false => 1
  | true => 6

/-- Atomic write clock of the word. -/
@[expose] def lkWv (x : Bool) (xs : LkS) (ys : LkY) : HbClock :=
  match ys with
  | .y0 => hbv x (lkWx xs)
  | .f _ => hbv x (lkWx xs)
  | .s j => hbw x (lkWx xs) (lkWx j)

/-- Pool of the word: the seeded message, the winner's lock message, its
unlock message, the other thread's lock message, and its unlock
message. -/
@[expose] noncomputable def lkMsgs (x : Bool) (xs : LkS) (ys : LkY)
    (P : LkP) : List AtomicMsgInterval :=
  seedMsg 0 :: mkMsg tsA (tsR P.q) 1 [] [] ::
    (match xs.unl with
     | false => []
     | true =>
       mkMsg P.f2 (tsR P.q2) 0 (vw2 (tsR P.q2)) (hbv x 6) ::
         (match ys with
          | .y0 => []
          | .f _ => []
          | .s j =>
            mkMsg (tsR P.q2) (tsR P.q3) 1 (vw2 (tsR P.q2)) (hbv x 6) ::
              (match j.unl with
               | false => []
               | true =>
                 [mkMsg P.f4 (tsR P.q4) 0 (vw4 (tsR P.q4)) (hbw x 6 6)])))

/-- High-water timestamp of the word. -/
@[expose] def lkHwX (xs : LkS) (P : LkP) : DenseTime :=
  match xs.unl with
  | false => tsR P.q
  | true => tsR P.q2

@[expose] def lkHw (xs : LkS) (ys : LkY) (P : LkP) : DenseTime :=
  match ys with
  | .y0 => lkHwX xs P
  | .f _ => lkHwX xs P
  | .s j =>
    match j.unl with
    | false => tsR P.q3
    | true => tsR P.q4

/-- The lock state with the winner at position `x` and program point
`xs`, the other thread at `ys`, and parameters `P`. -/
@[expose] noncomputable def lkSt (x : Bool) (xs : LkS) (ys : LkY)
    (P : LkP) : ConcurrentState :=
  stE (lkCb xs) (lkAb xs ys) (syncCm 0) (lkCc x xs ys)
    (atomEx (lkRv x ys) (lkWv x xs ys) (lkMsgs x xs ys P) (lkHw xs ys P))
    (pair x (lkTX x xs P) (lkTY x ys P))

/-- Side conditions of `lkSt x xs ys P`: the other thread is on the
success path only after the winner released the lock, and the lock and
unlock timestamps increase. -/
@[expose] def LkOk (xs : LkS) (ys : LkY) (P : LkP) : Prop :=
  (xs.unl = true → PosDyadic.lt P.q P.q2 = true) ∧
    (match ys with
     | .y0 => True
     | .f _ => True
     | .s j =>
       xs.unl = true ∧ PosDyadic.lt P.q2 P.q3 = true ∧
         (j.unl = true → PosDyadic.lt P.q3 P.q4 = true))

/-- Invariant of the lock harness: the initial state, or a state
`lkSt x xs ys P` that satisfies `LkOk`. -/
@[expose] def LkInv (s : ConcurrentState) : Prop :=
  s = lockS0 ordAcquire ∨
    ∃ (x : Bool) (xs : LkS) (ys : LkY) (P : LkP),
      LkOk xs ys P ∧ s = lkSt x xs ys P

theorem lkTY_fen (x : Bool) (ys : LkY) (P : LkP) :
    (lkTY x ys P).scFenced = false := by
  cases ys <;> rfl

theorem lkTX_fen (x : Bool) (xs : LkS) (P : LkP) :
    (lkTX x xs P).scFenced = false := rfl

/-- Parameters of a lock state in which only the first lock timestamp is
in use. -/
@[expose] def lkP0 (q : PosDyadic) : LkP :=
  ⟨q, .bot, .mid, .mid, .bot, .mid, 0, 0, 0, 0⟩

/-- The state after thread `0` wins the first `compare_exchange` is the
family state `lkSt false .s1 .y0`. -/
theorem lockWon0_eq (q : PosDyadic) :
    lockWon 0 q = lkSt false .s1 .y0 (lkP0 q) := rfl

theorem lockWon1_eq (q : PosDyadic) :
    lockWon 1 q = lkSt true .s1 .y0 (lkP0 q) := rfl

/-! ## 15. `RawSpinLock`: Rows of the Invariant -/

theorem or3_intro : ∀ {a b c : Bool}, a = true → b = true → c = true →
    (!a || !b || !c) = false
  | true, true, true, _, _, _ => rfl

/-- A write interval that starts at or above the end of a message does
not overlap it. -/
theorem overlap_none {a b c d : DenseTime} (h : DenseTime.lt a d = false) :
    intervalsOverlap a b c d = false := by
  dsimp only [intervalsOverlap]
  rw [h]
  rfl

/-- No `compare_exchange` takes the lock from the seeded message once the
winner's lock message `(tsA, tsR q]` is in the pool: its write interval
would be empty or overlap that message. -/
theorem lk_guard0 (q : PosDyadic) (rest : List AtomicMsgInterval) :
    ∀ t : DenseTime,
      (!DenseTime.lt tsA t ||
        !disjointFromPool tsA t
          (seedMsg 0 :: mkMsg tsA (tsR q) 1 [] [] :: rest)) = true
  | .bot => rfl
  | .pos .mid => rfl
  | .pos (.left _) => rfl
  | .pos (.right _) => rfl

/-- The high-water timestamp of the word is at or above the winner's lock
timestamp. -/
theorem lkHwX_max (xs : LkS) (P : LkP)
    (h : xs.unl = true → PosDyadic.lt P.q P.q2 = true) :
    DenseTime.max (lkHwX xs P) (tsR P.q) = lkHwX xs P :=
  match xs, h with
  | .s1, _ => maxR_self P.q
  | .s2, _ => maxR_self P.q
  | .s3, _ => maxR_self P.q
  | .s4, _ => maxR_self P.q
  | .s5, _ => maxR_self P.q
  | .s6, h => maxR_of_gt (h rfl)
  | .s7, h => maxR_of_gt (h rfl)

/-- The latest pool timestamp of a three-message pool. -/
theorem maxPool3 {q q2 : PosDyadic} {f2 : DenseTime} {r2 : MoView}
    {b2 : HbClock} (h12 : PosDyadic.lt q q2 = true) :
    maxPoolToTs [seedMsg 0, mkMsg tsA (tsR q) 1 [] [],
      mkMsg f2 (tsR q2) 0 r2 b2] = tsR q2 :=
  (congrArg (DenseTime.max tsA) (maxR_of_lt h12)).trans rfl

/-- The latest pool timestamp of a four-message pool. -/
theorem maxPool4 {q q2 q3 : PosDyadic} {f2 : DenseTime} {r2 r3 : MoView}
    {b2 b3 : HbClock} (h12 : PosDyadic.lt q q2 = true)
    (h23 : PosDyadic.lt q2 q3 = true) :
    maxPoolToTs [seedMsg 0, mkMsg tsA (tsR q) 1 [] [],
      mkMsg f2 (tsR q2) 0 r2 b2, mkMsg (tsR q2) (tsR q3) 1 r3 b3] =
      tsR q3 :=
  (congrArg (fun z => DenseTime.max tsA (DenseTime.max (tsR q) z))
    (maxR_of_lt h23)).trans
    ((congrArg (DenseTime.max tsA)
      (maxR_of_lt (a := q) (b := q3) (posLt_trans q q2 q3 h12 h23))).trans
      rfl)

/-- The winner's unlock `store` is enabled at `(tsR q, tsR (.right q)]`. -/
theorem lk_guardX (q : PosDyadic) :
    (!DenseTime.lt (tsR q) (tsR (.right q)) ||
      !DenseTime.lt (moViewGet (vw1 (tsR q)) aW) (tsR (.right q)) ||
      !disjointFromPool (tsR q) (tsR (.right q))
        [seedMsg 0, mkMsg tsA (tsR q) 1 [] []]) = false :=
  or3_intro (posLt_right_self q) (posLt_right_self q)
    (disjointFromPool_cons rfl
      (disjointFromPool_cons (intervalsOverlap_after _ _ _)
        (disjointFromPool_nil _ _)))

/-- The other thread's unlock `store` is enabled at
`(tsR q3, tsR (.right q3)]`. -/
theorem lk_guardY {q q2 q3 : PosDyadic} {f2 : DenseTime} {r2 r3 : MoView}
    {b2 b3 : HbClock} (h12 : PosDyadic.lt q q2 = true)
    (h23 : PosDyadic.lt q2 q3 = true) :
    (!DenseTime.lt (tsR q3) (tsR (.right q3)) ||
      !DenseTime.lt (moViewGet (vw3 (tsR q3)) aW) (tsR (.right q3)) ||
      !disjointFromPool (tsR q3) (tsR (.right q3))
        [seedMsg 0, mkMsg tsA (tsR q) 1 [] [], mkMsg f2 (tsR q2) 0 r2 b2,
          mkMsg (tsR q2) (tsR q3) 1 r3 b3]) = false :=
  or3_intro (posLt_right_self q3)
    ((congrArg (fun z => DenseTime.lt z (tsR (.right q3)))
      (vget3R q3)).trans (posLt_right_self q3))
    (disjointFromPool_cons rfl
      (disjointFromPool_cons
        (overlap_none (a := tsR q3) (d := tsR q)
          (posLt_asymm (posLt_trans q q2 q3 h12 h23)))
        (disjointFromPool_cons (overlap_none (posLt_asymm h23))
          (disjointFromPool_cons (intervalsOverlap_after _ _ _)
            (disjointFromPool_nil _ _)))))

/-- Row of a thread at the unlock `store`, from the thread's view `tsR a`
of the word and a successor for every timestamp above `a`. Every enabled
choice writes a timestamp `tsR q'` above `a`, and the choice
`(tsR a, tsR (.right a)]` is enabled. -/
theorem lk_store_row (b : Bool) {cb ab : Nat} {cm : CallerMemory}
    {cc : List (Nat × MemoryCellClocks)} {rv wv : HbClock}
    {msgs : List AtomicMsgInterval} {h : DenseTime} {o : ConcThreadState}
    {mc ma : MoView} {hb hfa : HbClock} {mx : Bool} {a : PosDyadic}
    {Succ : ConcurrentState → Prop}
    (hO : o.scFenced = false)
    (hV : moViewGet mc aW = tsR a)
    (hEnG : (!DenseTime.lt (tsR a) (tsR (.right a)) ||
      !DenseTime.lt (moViewGet mc aW) (tsR (.right a)) ||
      !disjointFromPool (tsR a) (tsR (.right a)) msgs) = false)
    (hStep : ∀ (f : DenseTime) (q' : PosDyadic),
      PosDyadic.lt a q' = true →
      ∃ (h' : DenseTime) (mc' : MoView),
        DenseTime.lt (maxPoolToTs msgs) (tsR q') = true ∧
        DenseTime.max h (tsR q') = h' ∧
        moViewSet mc aW (tsR q') = mc' ∧
        Succ
          (stB b cb 0 cm cc
            (atomEx rv (hbSet wv (tidOf b) (hbGet hb (tidOf b)))
              (msgs ++ [mkMsg f (tsR q') 0 mc' hb]) h') o
            (fr1 4 0 lkLw) mc' ma (hbTick hb (tidOf b)) hfa
            .active (mx || true))) :
    ThRow (lockProg ordAcquire)
      (stB b cb ab cm cc (atomEx rv wv msgs h) o
        (fr1 3 1 lkLw) mc ma hb hfa .active mx)
      (tidOf b) Succ :=
  ThRow.atomic (lk_store_normal b)
    (fun m f t sp r hr =>
      match hG : (!DenseTime.lt f t ||
          !DenseTime.lt (moViewGet mc aW) t ||
          !disjointFromPool f t msgs) with
      | true => (none_ne_some hr (lk_store_none b hO hG)).elim
      | false =>
        match ltR_inv a t
            ((congrArg (fun z => DenseTime.lt z t) hV).symm.trans
              (or3_false hG).2.1) with
        | ⟨q', ht, hlt⟩ => by
          subst ht
          exact
            match hStep f q' hlt with
            | ⟨_, _, hMax, hH, hMc, hS⟩ =>
              ⟨_, eq_step_of_try hr (lk_store_some b hO hG hMax hH hMc),
                hS⟩)
    ⟨0, tsR a, tsR (.right a), false,
      match hStep (tsR a) (.right a) (posLt_right_self a) with
      | ⟨_, _, hMax, hH, hMc, _⟩ =>
        isSome_of_step (lk_store_some b hO hEnG hMax hH hMc)⟩

/-- Row of a thread at its `compare_exchange` once the winner's lock
message is in the pool: the seeded message cannot be taken, reading the
lock message fails, and `hRest` covers every later message. -/
theorem lk_cas_row (b : Bool) {cb ab : Nat} {cm : CallerMemory}
    {cc : List (Nat × MemoryCellClocks)} {rv wv : HbClock}
    {rest : List AtomicMsgInterval} {h : DenseTime} {o : ConcThreadState}
    {hb hfa : HbClock} {q : PosDyadic} {Succ : ConcurrentState → Prop}
    (hO : o.scFenced = false)
    (hFail : ∃ h' : DenseTime, DenseTime.max h (tsR q) = h' ∧
      Succ
        (stB b cb ab cm cc
          (atomEx (hbSet rv (tidOf b) (hbGet hb (tidOf b))) wv
            (seedMsg 0 :: mkMsg tsA (tsR q) 1 [] [] :: rest) h') o
          (fr1 1 0 (lkLoc (imm (casRes 1 1)) unin unin)) (vw1 (tsR q)) []
          (hbTick hb (tidOf b)) (hbJoin hfa []) .active (false || true)))
    (hRest : ∀ (m : Nat) (f t : DenseTime)
      (r : StepResult ConcurrentState TerminalOut),
      tryConcStepV2 (lockProg ordAcquire)
        (stB b cb ab cm cc
          (atomEx rv wv (seedMsg 0 :: mkMsg tsA (tsR q) 1 [] [] :: rest) h)
          o (fr1 0 0 lkL0) [] [] hb hfa .active false)
        ⟨tidOf b, .atomicSelect (m + 2) f t false⟩ = some r →
      ∃ s', r = .step s' ∧ Succ s') :
    ThRow (lockProg ordAcquire)
      (stB b cb ab cm cc
        (atomEx rv wv (seedMsg 0 :: mkMsg tsA (tsR q) 1 [] [] :: rest) h) o
        (fr1 0 0 lkL0) [] [] hb hfa .active false)
      (tidOf b) Succ :=
  ThRow.atomic (lk_cas_normal b)
    (fun m f t sp r =>
      match sp, m with
      | true, _ => fun hr =>
        (none_ne_some hr (lk_cas_none_spur b hO)).elim
      | false, 0 => fun hr =>
        (none_ne_some hr
          (lk_cas_blocked b hO (mf := .bot) (mt := tsA) (rel := [])
            (rhb := []) rfl rfl (lk_guard0 q rest t))).elim
      | false, 1 => fun hr =>
        match hFail with
        | ⟨_, hH, hS⟩ =>
          ⟨_, eq_step_of_try hr
            (lk_cas_fail b hO (mf := tsA) (mt := tsR q) (rel := [])
              (rhb := []) rfl rfl hH rfl rfl), hS⟩
      | false, m + 2 => fun hr => hRest m f t r hr)
    ⟨1, .bot, .bot, false,
      match hFail with
      | ⟨_, hH, _⟩ =>
        isSome_of_step
          (lk_cas_fail b hO (mf := tsA) (mt := tsR q) (rel := []) (rhb := [])
            rfl rfl hH rfl rfl)⟩

/-! ### Rows of the winner -/

theorem lk_rowX_s1 (x : Bool) (ys : LkY) (P : LkP)
    (hOk : LkOk .s1 ys P) :
    ThRow (lockProg ordAcquire) (lkSt x .s1 ys P) (tidOf x) LkInv :=
  match x with
  | false =>
    ThRow.na (lk_p1ok false) (lk_p1ok_sel false)
      (.inr ⟨false, .s2, ys, P, hOk, rfl⟩)
  | true =>
    ThRow.na (lk_p1ok true) (lk_p1ok_sel true)
      (.inr ⟨true, .s2, ys, P, hOk, rfl⟩)

theorem lk_rowX_s2 (x : Bool) (ys : LkY) (P : LkP)
    (hOk : LkOk .s2 ys P) :
    ThRow (lockProg ordAcquire) (lkSt x .s2 ys P) (tidOf x) LkInv :=
  match x with
  | false =>
    ThRow.na (lk_p2ok false) (lk_p2ok_sel false)
      (.inr ⟨false, .s3, ys, P, hOk, rfl⟩)
  | true =>
    ThRow.na (lk_p2ok true) (lk_p2ok_sel true)
      (.inr ⟨true, .s3, ys, P, hOk, rfl⟩)

theorem lk_rowX_s3 (x : Bool) (ys : LkY) (P : LkP)
    (hOk : LkOk .s3 ys P) :
    ThRow (lockProg ordAcquire) (lkSt x .s3 ys P) (tidOf x) LkInv :=
  match x with
  | false =>
    ThRow.na (lk_p3 false) (lk_p3_sel false)
      (.inr ⟨false, .s4, ys, P, hOk, rfl⟩)
  | true =>
    ThRow.na (lk_p3 true) (lk_p3_sel true)
      (.inr ⟨true, .s4, ys, P, hOk, rfl⟩)

/-- The winner's payload write: the other thread has not written the
payload, because it is not on the success path. -/
theorem lk_rowX_s4 (x : Bool) (ys : LkY) (P : LkP)
    (hOk : LkOk .s4 ys P) :
    ThRow (lockProg ordAcquire) (lkSt x .s4 ys P) (tidOf x) LkInv :=
  match x, ys, hOk with
  | false, .y0, hOk =>
    ThRow.na (lk_p4 false rfl) (lk_p4_sel false)
      (.inr ⟨false, .s5, .y0, P, hOk, rfl⟩)
  | false, .f j, hOk =>
    ThRow.na (lk_p4 false rfl) (lk_p4_sel false)
      (.inr ⟨false, .s5, .f j, P, hOk, rfl⟩)
  | false, .s _, hOk => nomatch hOk.2.1
  | true, .y0, hOk =>
    ThRow.na (lk_p4 true rfl) (lk_p4_sel true)
      (.inr ⟨true, .s5, .y0, P, hOk, rfl⟩)
  | true, .f j, hOk =>
    ThRow.na (lk_p4 true rfl) (lk_p4_sel true)
      (.inr ⟨true, .s5, .f j, P, hOk, rfl⟩)
  | true, .s _, hOk => nomatch hOk.2.1

/-- The winner's unlock: every enabled choice writes a timestamp
`tsR q'` above the lock timestamp. -/
theorem lk_rowX_s5 (x : Bool) (ys : LkY) (P : LkP)
    (hOk : LkOk .s5 ys P) :
    ThRow (lockProg ordAcquire) (lkSt x .s5 ys P) (tidOf x) LkInv :=
  match x, ys, hOk with
  | false, .y0, _ =>
    lk_store_row false (lkTY_fen false (.y0) P) (vget1R P.q) (lk_guardX P.q)
      (fun f q' hlt =>
        ⟨tsR q', vw2 (tsR q'), hlt, maxR_of_lt hlt,
          vset1 (maxR_of_lt hlt),
          .inr ⟨false, .s6, .y0, { P with f2 := f, q2 := q' },
            ⟨fun _ => hlt, True.intro⟩, rfl⟩⟩)
  | false, .f j, _ =>
    lk_store_row false (lkTY_fen false (.f j) P) (vget1R P.q) (lk_guardX P.q)
      (fun f q' hlt =>
        ⟨tsR q', vw2 (tsR q'), hlt, maxR_of_lt hlt,
          vset1 (maxR_of_lt hlt),
          .inr ⟨false, .s6, .f j, { P with f2 := f, q2 := q' },
            ⟨fun _ => hlt, True.intro⟩, rfl⟩⟩)
  | false, .s _, hOk => nomatch hOk.2.1
  | true, .y0, _ =>
    lk_store_row true (lkTY_fen true (.y0) P) (vget1R P.q) (lk_guardX P.q)
      (fun f q' hlt =>
        ⟨tsR q', vw2 (tsR q'), hlt, maxR_of_lt hlt,
          vset1 (maxR_of_lt hlt),
          .inr ⟨true, .s6, .y0, { P with f2 := f, q2 := q' },
            ⟨fun _ => hlt, True.intro⟩, rfl⟩⟩)
  | true, .f j, _ =>
    lk_store_row true (lkTY_fen true (.f j) P) (vget1R P.q) (lk_guardX P.q)
      (fun f q' hlt =>
        ⟨tsR q', vw2 (tsR q'), hlt, maxR_of_lt hlt,
          vset1 (maxR_of_lt hlt),
          .inr ⟨true, .s6, .f j, { P with f2 := f, q2 := q' },
            ⟨fun _ => hlt, True.intro⟩, rfl⟩⟩)
  | true, .s _, hOk => nomatch hOk.2.1

theorem lk_rowX_s6 (x : Bool) (ys : LkY) (P : LkP)
    (hOk : LkOk .s6 ys P) :
    ThRow (lockProg ordAcquire) (lkSt x .s6 ys P) (tidOf x) LkInv :=
  match x with
  | false =>
    ThRow.na (lk_p6 false) (lk_p6_sel false)
      (.inr ⟨false, .s7, ys,
        { P with cbx := lkCb .s6, abx := lkAb .s6 ys }, hOk, rfl⟩)
  | true =>
    ThRow.na (lk_p6 true) (lk_p6_sel true)
      (.inr ⟨true, .s7, ys,
        { P with cbx := lkCb .s6, abx := lkAb .s6 ys }, hOk, rfl⟩)

theorem lk_rowX_s7 (x : Bool) (ys : LkY) (P : LkP) :
    ThRow (lockProg ordAcquire) (lkSt x .s7 ys P) (tidOf x) LkInv :=
  ThRow.done (fin2 x _) (fun _ _ _ _ => fin2 x _) (fin2_inactive x)

theorem lk_rowX (x : Bool) (xs : LkS) (ys : LkY) (P : LkP)
    (hOk : LkOk xs ys P) :
    ThRow (lockProg ordAcquire) (lkSt x xs ys P) (tidOf x) LkInv :=
  match xs, hOk with
  | .s1, hOk => lk_rowX_s1 x ys P hOk
  | .s2, hOk => lk_rowX_s2 x ys P hOk
  | .s3, hOk => lk_rowX_s3 x ys P hOk
  | .s4, hOk => lk_rowX_s4 x ys P hOk
  | .s5, hOk => lk_rowX_s5 x ys P hOk
  | .s6, hOk => lk_rowX_s6 x ys P hOk
  | .s7, _ => lk_rowX_s7 x ys P

/-! ### Rows of the other thread -/

/-- The other thread's `compare_exchange` that reads the winner's unlock
message: every enabled choice takes the lock at a timestamp `tsR q3`
above the unlock timestamp. -/
theorem lk_y0_unlock (x : Bool) (xs : LkS) (hU : xs.unl = true) (P : LkP)
    (h12 : xs.unl = true → PosDyadic.lt P.q P.q2 = true) (f t : DenseTime)
    (r : StepResult ConcurrentState TerminalOut)
    (hr : tryConcStepV2 (lockProg ordAcquire) (lkSt x xs .y0 P)
      ⟨tidOf (!x), .atomicSelect 2 f t false⟩ = some r) :
    ∃ s', r = .step s' ∧ LkInv s' :=
  match x, xs, hU with
  | false, .s6, _ =>
    match hG : (!DenseTime.lt (tsR P.q2) t ||
        !disjointFromPool (tsR P.q2) t (lkMsgs false .s6 .y0 P)) with
    | true =>
      (none_ne_some hr
        (lk_cas_blocked true (lkTX_fen false .s6 P) (mf := P.f2)
          (mt := tsR P.q2) (rel := vw2 (tsR P.q2)) (rhb := hbv false 6)
          rfl rfl hG)).elim
    | false =>
      match ltR_inv P.q2 t (or2_false hG).1 with
      | ⟨q3, ht, h23⟩ => by
        subst ht
        exact ⟨_, eq_step_of_try hr
          (lk_cas_succ true (lkTX_fen false .s6 P) (mf := P.f2)
            (mt := tsR P.q2) (rel := vw2 (tsR P.q2)) (rhb := hbv false 6)
            rfl rfl hG
            ((congrArg (fun z => DenseTime.lt z (tsR q3))
              (maxPool3 (h12 rfl))).trans h23)
            (maxR_of_lt h23)
            (vset2 (maxR_of_lt h23) (maxR_of_lt h23)) rfl
            (vjoin2_nil (maxR_self P.q2))),
          .inr ⟨false, .s6, .s .s1, { P with q3 := q3 },
            ⟨h12, rfl, h23, fun h => nomatch h⟩, rfl⟩⟩
  | false, .s7, _ =>
    match hG : (!DenseTime.lt (tsR P.q2) t ||
        !disjointFromPool (tsR P.q2) t (lkMsgs false .s7 .y0 P)) with
    | true =>
      (none_ne_some hr
        (lk_cas_blocked true (lkTX_fen false .s7 P) (mf := P.f2)
          (mt := tsR P.q2) (rel := vw2 (tsR P.q2)) (rhb := hbv false 6)
          rfl rfl hG)).elim
    | false =>
      match ltR_inv P.q2 t (or2_false hG).1 with
      | ⟨q3, ht, h23⟩ => by
        subst ht
        exact ⟨_, eq_step_of_try hr
          (lk_cas_succ true (lkTX_fen false .s7 P) (mf := P.f2)
            (mt := tsR P.q2) (rel := vw2 (tsR P.q2)) (rhb := hbv false 6)
            rfl rfl hG
            ((congrArg (fun z => DenseTime.lt z (tsR q3))
              (maxPool3 (h12 rfl))).trans h23)
            (maxR_of_lt h23)
            (vset2 (maxR_of_lt h23) (maxR_of_lt h23)) rfl
            (vjoin2_nil (maxR_self P.q2))),
          .inr ⟨false, .s7, .s .s1, { P with q3 := q3 },
            ⟨h12, rfl, h23, fun h => nomatch h⟩, rfl⟩⟩
  | true, .s6, _ =>
    match hG : (!DenseTime.lt (tsR P.q2) t ||
        !disjointFromPool (tsR P.q2) t (lkMsgs true .s6 .y0 P)) with
    | true =>
      (none_ne_some hr
        (lk_cas_blocked false (lkTX_fen true .s6 P) (mf := P.f2)
          (mt := tsR P.q2) (rel := vw2 (tsR P.q2)) (rhb := hbv true 6)
          rfl rfl hG)).elim
    | false =>
      match ltR_inv P.q2 t (or2_false hG).1 with
      | ⟨q3, ht, h23⟩ => by
        subst ht
        exact ⟨_, eq_step_of_try hr
          (lk_cas_succ false (lkTX_fen true .s6 P) (mf := P.f2)
            (mt := tsR P.q2) (rel := vw2 (tsR P.q2)) (rhb := hbv true 6)
            rfl rfl hG
            ((congrArg (fun z => DenseTime.lt z (tsR q3))
              (maxPool3 (h12 rfl))).trans h23)
            (maxR_of_lt h23)
            (vset2 (maxR_of_lt h23) (maxR_of_lt h23)) rfl
            (vjoin2_nil (maxR_self P.q2))),
          .inr ⟨true, .s6, .s .s1, { P with q3 := q3 },
            ⟨h12, rfl, h23, fun h => nomatch h⟩, rfl⟩⟩
  | true, .s7, _ =>
    match hG : (!DenseTime.lt (tsR P.q2) t ||
        !disjointFromPool (tsR P.q2) t (lkMsgs true .s7 .y0 P)) with
    | true =>
      (none_ne_some hr
        (lk_cas_blocked false (lkTX_fen true .s7 P) (mf := P.f2)
          (mt := tsR P.q2) (rel := vw2 (tsR P.q2)) (rhb := hbv true 6)
          rfl rfl hG)).elim
    | false =>
      match ltR_inv P.q2 t (or2_false hG).1 with
      | ⟨q3, ht, h23⟩ => by
        subst ht
        exact ⟨_, eq_step_of_try hr
          (lk_cas_succ false (lkTX_fen true .s7 P) (mf := P.f2)
            (mt := tsR P.q2) (rel := vw2 (tsR P.q2)) (rhb := hbv true 6)
            rfl rfl hG
            ((congrArg (fun z => DenseTime.lt z (tsR q3))
              (maxPool3 (h12 rfl))).trans h23)
            (maxR_of_lt h23)
            (vset2 (maxR_of_lt h23) (maxR_of_lt h23)) rfl
            (vjoin2_nil (maxR_self P.q2))),
          .inr ⟨true, .s7, .s .s1, { P with q3 := q3 },
            ⟨h12, rfl, h23, fun h => nomatch h⟩, rfl⟩⟩

/-- The other thread's `compare_exchange`: it fails on the winner's lock
message, or takes the lock from the winner's unlock message. It never
takes the lock from the seeded message. -/
theorem lk_rowY_y0 (x : Bool) (xs : LkS) (P : LkP) (hOk : LkOk xs .y0 P) :
    ThRow (lockProg ordAcquire) (lkSt x xs .y0 P) (tidOf (!x)) LkInv :=
  match x, xs, hOk with
  | false, .s1, hOk =>
    lk_cas_row true (lkTX_fen false .s1 P)
      ⟨_, maxR_self P.q,
        .inr ⟨false, .s1, .f .f1, P, ⟨hOk.1, True.intro⟩, rfl⟩⟩
      (fun _ _ _ _ hr =>
        (none_ne_some hr
          (lk_cas_none_idx true (lkTX_fen false .s1 P) rfl)).elim)
  | false, .s2, hOk =>
    lk_cas_row true (lkTX_fen false .s2 P)
      ⟨_, maxR_self P.q,
        .inr ⟨false, .s2, .f .f1, P, ⟨hOk.1, True.intro⟩, rfl⟩⟩
      (fun _ _ _ _ hr =>
        (none_ne_some hr
          (lk_cas_none_idx true (lkTX_fen false .s2 P) rfl)).elim)
  | false, .s3, hOk =>
    lk_cas_row true (lkTX_fen false .s3 P)
      ⟨_, maxR_self P.q,
        .inr ⟨false, .s3, .f .f1, P, ⟨hOk.1, True.intro⟩, rfl⟩⟩
      (fun _ _ _ _ hr =>
        (none_ne_some hr
          (lk_cas_none_idx true (lkTX_fen false .s3 P) rfl)).elim)
  | false, .s4, hOk =>
    lk_cas_row true (lkTX_fen false .s4 P)
      ⟨_, maxR_self P.q,
        .inr ⟨false, .s4, .f .f1, P, ⟨hOk.1, True.intro⟩, rfl⟩⟩
      (fun _ _ _ _ hr =>
        (none_ne_some hr
          (lk_cas_none_idx true (lkTX_fen false .s4 P) rfl)).elim)
  | false, .s5, hOk =>
    lk_cas_row true (lkTX_fen false .s5 P)
      ⟨_, maxR_self P.q,
        .inr ⟨false, .s5, .f .f1, P, ⟨hOk.1, True.intro⟩, rfl⟩⟩
      (fun _ _ _ _ hr =>
        (none_ne_some hr
          (lk_cas_none_idx true (lkTX_fen false .s5 P) rfl)).elim)
  | false, .s6, hOk =>
    lk_cas_row true (lkTX_fen false .s6 P)
      ⟨_, maxR_of_gt (hOk.1 rfl),
        .inr ⟨false, .s6, .f .f1, P, ⟨hOk.1, True.intro⟩, rfl⟩⟩
      (fun m f t r =>
        match m with
        | 0 => fun hr => lk_y0_unlock false .s6 rfl P hOk.1 f t r hr
        | _ + 1 => fun hr =>
          (none_ne_some hr
            (lk_cas_none_idx true (lkTX_fen false .s6 P) rfl)).elim)
  | false, .s7, hOk =>
    lk_cas_row true (lkTX_fen false .s7 P)
      ⟨_, maxR_of_gt (hOk.1 rfl),
        .inr ⟨false, .s7, .f .f1, P, ⟨hOk.1, True.intro⟩, rfl⟩⟩
      (fun m f t r =>
        match m with
        | 0 => fun hr => lk_y0_unlock false .s7 rfl P hOk.1 f t r hr
        | _ + 1 => fun hr =>
          (none_ne_some hr
            (lk_cas_none_idx true (lkTX_fen false .s7 P) rfl)).elim)
  | true, .s1, hOk =>
    lk_cas_row false (lkTX_fen true .s1 P)
      ⟨_, maxR_self P.q,
        .inr ⟨true, .s1, .f .f1, P, ⟨hOk.1, True.intro⟩, rfl⟩⟩
      (fun _ _ _ _ hr =>
        (none_ne_some hr
          (lk_cas_none_idx false (lkTX_fen true .s1 P) rfl)).elim)
  | true, .s2, hOk =>
    lk_cas_row false (lkTX_fen true .s2 P)
      ⟨_, maxR_self P.q,
        .inr ⟨true, .s2, .f .f1, P, ⟨hOk.1, True.intro⟩, rfl⟩⟩
      (fun _ _ _ _ hr =>
        (none_ne_some hr
          (lk_cas_none_idx false (lkTX_fen true .s2 P) rfl)).elim)
  | true, .s3, hOk =>
    lk_cas_row false (lkTX_fen true .s3 P)
      ⟨_, maxR_self P.q,
        .inr ⟨true, .s3, .f .f1, P, ⟨hOk.1, True.intro⟩, rfl⟩⟩
      (fun _ _ _ _ hr =>
        (none_ne_some hr
          (lk_cas_none_idx false (lkTX_fen true .s3 P) rfl)).elim)
  | true, .s4, hOk =>
    lk_cas_row false (lkTX_fen true .s4 P)
      ⟨_, maxR_self P.q,
        .inr ⟨true, .s4, .f .f1, P, ⟨hOk.1, True.intro⟩, rfl⟩⟩
      (fun _ _ _ _ hr =>
        (none_ne_some hr
          (lk_cas_none_idx false (lkTX_fen true .s4 P) rfl)).elim)
  | true, .s5, hOk =>
    lk_cas_row false (lkTX_fen true .s5 P)
      ⟨_, maxR_self P.q,
        .inr ⟨true, .s5, .f .f1, P, ⟨hOk.1, True.intro⟩, rfl⟩⟩
      (fun _ _ _ _ hr =>
        (none_ne_some hr
          (lk_cas_none_idx false (lkTX_fen true .s5 P) rfl)).elim)
  | true, .s6, hOk =>
    lk_cas_row false (lkTX_fen true .s6 P)
      ⟨_, maxR_of_gt (hOk.1 rfl),
        .inr ⟨true, .s6, .f .f1, P, ⟨hOk.1, True.intro⟩, rfl⟩⟩
      (fun m f t r =>
        match m with
        | 0 => fun hr => lk_y0_unlock true .s6 rfl P hOk.1 f t r hr
        | _ + 1 => fun hr =>
          (none_ne_some hr
            (lk_cas_none_idx false (lkTX_fen true .s6 P) rfl)).elim)
  | true, .s7, hOk =>
    lk_cas_row false (lkTX_fen true .s7 P)
      ⟨_, maxR_of_gt (hOk.1 rfl),
        .inr ⟨true, .s7, .f .f1, P, ⟨hOk.1, True.intro⟩, rfl⟩⟩
      (fun m f t r =>
        match m with
        | 0 => fun hr => lk_y0_unlock true .s7 rfl P hOk.1 f t r hr
        | _ + 1 => fun hr =>
          (none_ne_some hr
            (lk_cas_none_idx false (lkTX_fen true .s7 P) rfl)).elim)

theorem lk_rowY_f1 (x : Bool) (xs : LkS) (P : LkP)
    (hOk : LkOk xs (.f .f1) P) :
    ThRow (lockProg ordAcquire) (lkSt x xs (.f .f1) P) (tidOf (!x)) LkInv :=
  match x with
  | false =>
    ThRow.na (lk_p1err true) (lk_p1err_sel true)
      (.inr ⟨false, xs, .f .f2, P, hOk, rfl⟩)
  | true =>
    ThRow.na (lk_p1err false) (lk_p1err_sel false)
      (.inr ⟨true, xs, .f .f2, P, hOk, rfl⟩)

theorem lk_rowY_f2 (x : Bool) (xs : LkS) (P : LkP)
    (hOk : LkOk xs (.f .f2) P) :
    ThRow (lockProg ordAcquire) (lkSt x xs (.f .f2) P) (tidOf (!x)) LkInv :=
  match x with
  | false =>
    ThRow.na (lk_p2err true) (lk_p2err_sel true)
      (.inr ⟨false, xs, .f .f3, P, hOk, rfl⟩)
  | true =>
    ThRow.na (lk_p2err false) (lk_p2err_sel false)
      (.inr ⟨true, xs, .f .f3, P, hOk, rfl⟩)

theorem lk_rowY_f3 (x : Bool) (xs : LkS) (P : LkP)
    (hOk : LkOk xs (.f .f3) P) :
    ThRow (lockProg ordAcquire) (lkSt x xs (.f .f3) P) (tidOf (!x)) LkInv :=
  match x with
  | false =>
    ThRow.na (lk_p6f true) (lk_p6f_sel true)
      (.inr ⟨false, xs, .f .f4,
        { P with cby := lkCb xs, aby := lkAb xs (.f .f3) }, hOk, rfl⟩)
  | true =>
    ThRow.na (lk_p6f false) (lk_p6f_sel false)
      (.inr ⟨true, xs, .f .f4,
        { P with cby := lkCb xs, aby := lkAb xs (.f .f3) }, hOk, rfl⟩)

theorem lk_rowY_f4 (x : Bool) (xs : LkS) (P : LkP) :
    ThRow (lockProg ordAcquire) (lkSt x xs (.f .f4) P) (tidOf (!x)) LkInv :=
  match x with
  | false =>
    ThRow.done (fin2 true _) (fun _ _ _ _ => fin2 true _) (fin2_inactive true)
  | true =>
    ThRow.done (fin2 false _) (fun _ _ _ _ => fin2 false _)
      (fin2_inactive false)

theorem lk_rowY_s1 (x : Bool) (xs : LkS) (P : LkP)
    (hOk : LkOk xs (.s .s1) P) :
    ThRow (lockProg ordAcquire) (lkSt x xs (.s .s1) P) (tidOf (!x)) LkInv :=
  match x with
  | false =>
    ThRow.na (lk_p1ok true) (lk_p1ok_sel true)
      (.inr ⟨false, xs, .s .s2, P, hOk, rfl⟩)
  | true =>
    ThRow.na (lk_p1ok false) (lk_p1ok_sel false)
      (.inr ⟨true, xs, .s .s2, P, hOk, rfl⟩)

theorem lk_rowY_s2 (x : Bool) (xs : LkS) (P : LkP)
    (hOk : LkOk xs (.s .s2) P) :
    ThRow (lockProg ordAcquire) (lkSt x xs (.s .s2) P) (tidOf (!x)) LkInv :=
  match x with
  | false =>
    ThRow.na (lk_p2ok true) (lk_p2ok_sel true)
      (.inr ⟨false, xs, .s .s3, P, hOk, rfl⟩)
  | true =>
    ThRow.na (lk_p2ok false) (lk_p2ok_sel false)
      (.inr ⟨true, xs, .s .s3, P, hOk, rfl⟩)

theorem lk_rowY_s3 (x : Bool) (xs : LkS) (P : LkP)
    (hOk : LkOk xs (.s .s3) P) :
    ThRow (lockProg ordAcquire) (lkSt x xs (.s .s3) P) (tidOf (!x)) LkInv :=
  match x with
  | false =>
    ThRow.na (lk_p3 true) (lk_p3_sel true)
      (.inr ⟨false, xs, .s .s4, P, hOk, rfl⟩)
  | true =>
    ThRow.na (lk_p3 false) (lk_p3_sel false)
      (.inr ⟨true, xs, .s .s4, P, hOk, rfl⟩)

/-- The other thread's payload write does not race with the winner's:
the `Acquire` `compare_exchange` joined the release clock of the winner's
unlock message into the thread's clock. -/
theorem lk_rowY_s4 (x : Bool) (xs : LkS) (P : LkP)
    (hOk : LkOk xs (.s .s4) P) :
    ThRow (lockProg ordAcquire) (lkSt x xs (.s .s4) P) (tidOf (!x)) LkInv :=
  match x, xs, hOk with
  | false, .s1, hOk => nomatch hOk.2.1
  | false, .s2, hOk => nomatch hOk.2.1
  | false, .s3, hOk => nomatch hOk.2.1
  | false, .s4, hOk => nomatch hOk.2.1
  | false, .s5, hOk => nomatch hOk.2.1
  | false, .s6, hOk =>
    ThRow.na (lk_p4 true rfl) (lk_p4_sel true)
      (.inr ⟨false, .s6, .s .s5, P, hOk, rfl⟩)
  | false, .s7, hOk =>
    ThRow.na (lk_p4 true rfl) (lk_p4_sel true)
      (.inr ⟨false, .s7, .s .s5, P, hOk, rfl⟩)
  | true, .s1, hOk => nomatch hOk.2.1
  | true, .s2, hOk => nomatch hOk.2.1
  | true, .s3, hOk => nomatch hOk.2.1
  | true, .s4, hOk => nomatch hOk.2.1
  | true, .s5, hOk => nomatch hOk.2.1
  | true, .s6, hOk =>
    ThRow.na (lk_p4 false rfl) (lk_p4_sel false)
      (.inr ⟨true, .s6, .s .s5, P, hOk, rfl⟩)
  | true, .s7, hOk =>
    ThRow.na (lk_p4 false rfl) (lk_p4_sel false)
      (.inr ⟨true, .s7, .s .s5, P, hOk, rfl⟩)

/-- The other thread's unlock. -/
theorem lk_rowY_s5 (x : Bool) (xs : LkS) (P : LkP)
    (hOk : LkOk xs (.s .s5) P) :
    ThRow (lockProg ordAcquire) (lkSt x xs (.s .s5) P) (tidOf (!x)) LkInv :=
  match x, xs, hOk with
  | false, .s1, hOk => nomatch hOk.2.1
  | false, .s2, hOk => nomatch hOk.2.1
  | false, .s3, hOk => nomatch hOk.2.1
  | false, .s4, hOk => nomatch hOk.2.1
  | false, .s5, hOk => nomatch hOk.2.1
  | false, .s6, hOk =>
    lk_store_row true (lkTX_fen false .s6 P) (vget3R P.q3)
      (lk_guardY (hOk.1 rfl) hOk.2.2.1)
      (fun f q' hlt =>
        ⟨tsR q', vw4 (tsR q'),
          (congrArg (fun z => DenseTime.lt z (tsR q'))
            (maxPool4 (hOk.1 rfl) hOk.2.2.1)).trans hlt,
          maxR_of_lt hlt,
          vset3 (maxR_of_lt hlt) (maxR_of_lt hlt) (maxR_of_lt hlt),
          .inr ⟨false, .s6, .s .s6, { P with f4 := f, q4 := q' },
            ⟨hOk.1, rfl, hOk.2.2.1, fun _ => hlt⟩, rfl⟩⟩)
  | false, .s7, hOk =>
    lk_store_row true (lkTX_fen false .s7 P) (vget3R P.q3)
      (lk_guardY (hOk.1 rfl) hOk.2.2.1)
      (fun f q' hlt =>
        ⟨tsR q', vw4 (tsR q'),
          (congrArg (fun z => DenseTime.lt z (tsR q'))
            (maxPool4 (hOk.1 rfl) hOk.2.2.1)).trans hlt,
          maxR_of_lt hlt,
          vset3 (maxR_of_lt hlt) (maxR_of_lt hlt) (maxR_of_lt hlt),
          .inr ⟨false, .s7, .s .s6, { P with f4 := f, q4 := q' },
            ⟨hOk.1, rfl, hOk.2.2.1, fun _ => hlt⟩, rfl⟩⟩)
  | true, .s1, hOk => nomatch hOk.2.1
  | true, .s2, hOk => nomatch hOk.2.1
  | true, .s3, hOk => nomatch hOk.2.1
  | true, .s4, hOk => nomatch hOk.2.1
  | true, .s5, hOk => nomatch hOk.2.1
  | true, .s6, hOk =>
    lk_store_row false (lkTX_fen true .s6 P) (vget3R P.q3)
      (lk_guardY (hOk.1 rfl) hOk.2.2.1)
      (fun f q' hlt =>
        ⟨tsR q', vw4 (tsR q'),
          (congrArg (fun z => DenseTime.lt z (tsR q'))
            (maxPool4 (hOk.1 rfl) hOk.2.2.1)).trans hlt,
          maxR_of_lt hlt,
          vset3 (maxR_of_lt hlt) (maxR_of_lt hlt) (maxR_of_lt hlt),
          .inr ⟨true, .s6, .s .s6, { P with f4 := f, q4 := q' },
            ⟨hOk.1, rfl, hOk.2.2.1, fun _ => hlt⟩, rfl⟩⟩)
  | true, .s7, hOk =>
    lk_store_row false (lkTX_fen true .s7 P) (vget3R P.q3)
      (lk_guardY (hOk.1 rfl) hOk.2.2.1)
      (fun f q' hlt =>
        ⟨tsR q', vw4 (tsR q'),
          (congrArg (fun z => DenseTime.lt z (tsR q'))
            (maxPool4 (hOk.1 rfl) hOk.2.2.1)).trans hlt,
          maxR_of_lt hlt,
          vset3 (maxR_of_lt hlt) (maxR_of_lt hlt) (maxR_of_lt hlt),
          .inr ⟨true, .s7, .s .s6, { P with f4 := f, q4 := q' },
            ⟨hOk.1, rfl, hOk.2.2.1, fun _ => hlt⟩, rfl⟩⟩)

theorem lk_rowY_s6 (x : Bool) (xs : LkS) (P : LkP)
    (hOk : LkOk xs (.s .s6) P) :
    ThRow (lockProg ordAcquire) (lkSt x xs (.s .s6) P) (tidOf (!x)) LkInv :=
  match x with
  | false =>
    ThRow.na (lk_p6 true) (lk_p6_sel true)
      (.inr ⟨false, xs, .s .s7,
        { P with cby := lkCb xs, aby := lkAb xs (.s .s6) }, hOk, rfl⟩)
  | true =>
    ThRow.na (lk_p6 false) (lk_p6_sel false)
      (.inr ⟨true, xs, .s .s7,
        { P with cby := lkCb xs, aby := lkAb xs (.s .s6) }, hOk, rfl⟩)

theorem lk_rowY_s7 (x : Bool) (xs : LkS) (P : LkP) :
    ThRow (lockProg ordAcquire) (lkSt x xs (.s .s7) P) (tidOf (!x)) LkInv :=
  match x with
  | false =>
    ThRow.done (fin2 true _) (fun _ _ _ _ => fin2 true _) (fin2_inactive true)
  | true =>
    ThRow.done (fin2 false _) (fun _ _ _ _ => fin2 false _)
      (fin2_inactive false)

theorem lk_rowY (x : Bool) (xs : LkS) (ys : LkY) (P : LkP)
    (hOk : LkOk xs ys P) :
    ThRow (lockProg ordAcquire) (lkSt x xs ys P) (tidOf (!x)) LkInv :=
  match ys, hOk with
  | .y0, hOk => lk_rowY_y0 x xs P hOk
  | .f .f1, hOk => lk_rowY_f1 x xs P hOk
  | .f .f2, hOk => lk_rowY_f2 x xs P hOk
  | .f .f3, hOk => lk_rowY_f3 x xs P hOk
  | .f .f4, _ => lk_rowY_f4 x xs P
  | .s .s1, hOk => lk_rowY_s1 x xs P hOk
  | .s .s2, hOk => lk_rowY_s2 x xs P hOk
  | .s .s3, hOk => lk_rowY_s3 x xs P hOk
  | .s .s4, hOk => lk_rowY_s4 x xs P hOk
  | .s .s5, hOk => lk_rowY_s5 x xs P hOk
  | .s .s6, hOk => lk_rowY_s6 x xs P hOk
  | .s .s7, _ => lk_rowY_s7 x xs P

/-! ## 16. `RawSpinLock`: Full Positive Claim -/

/-- Row of the initial state: either thread takes the lock at a timestamp
`tsR q`. -/
theorem lk_row_init : SymRow2 (lockProg ordAcquire) (lockS0 ordAcquire) LkInv :=
  ⟨ThRow.atomic rfl
      (fun m f t b r h =>
        match lock_first_acquire_0 m f t b r h with
        | ⟨q, hq⟩ =>
          ⟨_, hq, .inr ⟨false, .s1, .y0, lkP0 q,
            ⟨fun h => (nomatch h), True.intro⟩, lockWon0_eq q⟩⟩)
      ⟨0, .bot, tsB, false, rfl⟩,
    ThRow.atomic rfl
      (fun m f t b r h =>
        match lock_first_acquire_1 m f t b r h with
        | ⟨q, hq⟩ =>
          ⟨_, hq, .inr ⟨true, .s1, .y0, lkP0 q,
            ⟨fun h => (nomatch h), True.intro⟩, lockWon1_eq q⟩⟩)
      ⟨0, .bot, tsB, false, rfl⟩,
    fun _ _ => rfl, fun _ => rfl⟩

theorem lk_rows : ∀ s : ConcurrentState, LkInv s →
    SymRow2 (lockProg ordAcquire) s LkInv
  | _, .inl h => h ▸ lk_row_init
  | _, .inr ⟨false, xs, ys, P, hOk, h⟩ =>
    h ▸ ⟨lk_rowX false xs ys P hOk, lk_rowY false xs ys P hOk,
      big2 false, big2_inactive false⟩
  | _, .inr ⟨true, xs, ys, P, hOk, h⟩ =>
    h ▸ ⟨lk_rowY true xs ys P hOk, lk_rowX true xs ys P hOk,
      big2 true, big2_inactive true⟩

/-- All-prefix safety of the two-thread lock harness from the unlocked
state, over every interleaving and every message, timestamp, and
spurious-failure choice. -/
theorem lock_wellFormed :
    ConcWellFormedFromV2 (lockProg ordAcquire) (lockS0 ordAcquire) :=
  wellFormed_of_symRows LkInv (.inl rfl) lk_rows

/-- Full positive claim for `RawSpinLock` with the `Acquire` lock
ordering: for either acquisition order, every timestamp of the two
`compare_exchange` calls and the two unlock stores, and every failed
`compare_exchange`, the two payload writes do not race, and no reachable
state faults, through the states in which both threads have returned. -/
theorem lockClient_ordAcquire_claim :
    ConcurrentClientClaim (lockClient ordAcquire) :=
  pinned_claim (lockProg ordAcquire) (fun _ => 0) (syncCm 0) syncArgss
    (lockEntries ordAcquire) (lockS0 ordAcquire)
    (lock_valid_entry ordAcquire) rfl rfl rfl lock_wellFormed

/-! ## 17. `AtomicOnceU64`: Program-Point Lemmas -/

/-- Locals of `onceBody`: the loaded state `l3`, the raw payload pointer
`l4`, the payload read `l5`, the `compare_exchange` result `l6`, and its
discriminant `l7`. -/
@[expose] noncomputable def onLoc (l3 l4 l5 l6 l7 : LocalSlot) :
    List LocalSlot :=
  [imm .unit, imm atomPtr, imm cellPtr, l3, l4, l5, l6, l7, imm .unit]

/-- Locals of the initializer inside the initialization. -/
@[expose] noncomputable def onLw : List LocalSlot :=
  onLoc (imm (scU8 0)) (imm cellPtr) unin (imm (casRes 0 0)) (imm (scIsz 0))

/-- Locals of the initializer after its discriminant read. -/
@[expose] noncomputable def onLd : List LocalSlot :=
  onLoc (imm (scU8 0)) unin unin (imm (casRes 0 0)) (imm (scIsz 0))

/-- Locals of a thread after its payload read. -/
@[expose] noncomputable def onLr : List LocalSlot :=
  onLoc (imm (scU8 2)) (imm cellPtr) (imm (scU8 42)) unin unin

/-- Locals of a thread that loaded the byte v, failed its exchange on the
byte u, and read the discriminant. -/
@[expose] noncomputable def onLe (v u : Nat) : List LocalSlot :=
  onLoc (imm (scU8 v)) unin unin (imm (casRes 1 u)) (imm (scIsz 1))

/-- Locals of a thread at its exchange with loaded state l3. -/
@[expose] noncomputable def onLa (l3 : LocalSlot) : List LocalSlot :=
  onLoc l3 unin unin unin unin

/-- Locals of a thread of the once cell before its `load`. -/
@[expose] noncomputable def onL0 : List LocalSlot :=
  onLoc unin unin unin unin unin

theorem onBB0 :
    Trusted.MirSemantics.getElem? (onceBody ordRelease).basicBlocks 0 =
      some ⟨[], .coreCall (.atomicLoad byteTy)
        [.copy ⟨1, []⟩, ordAcquire] ⟨3, []⟩
        (some 1) .continue_, false⟩ := rfl

theorem onBB1 :
    Trusted.MirSemantics.getElem? (onceBody ordRelease).basicBlocks 1 =
      some ⟨[], .switchInt (.copy ⟨3, []⟩)
        ⟨[(BitVec.ofNat 128 2, 2)], 4⟩, false⟩ := rfl

theorem onBB2 :
    Trusted.MirSemantics.getElem? (onceBody ordRelease).basicBlocks 2 =
      some ⟨[], .coreCall (.unsafeCellGet byteTy) [.copy ⟨2, []⟩]
        ⟨4, []⟩ (some 3) .continue_, false⟩ := rfl

theorem onBB3 :
    Trusted.MirSemantics.getElem? (onceBody ordRelease).basicBlocks 3 =
      some ⟨[.assign ⟨5, []⟩ (.use (.copy ⟨4, [.deref]⟩))], .return_,
        false⟩ := rfl

theorem onBB4 :
    Trusted.MirSemantics.getElem? (onceBody ordRelease).basicBlocks 4 =
      some ⟨[], .coreCall (.atomicCompareExchange byteTy)
        [.copy ⟨1, []⟩, byteOp 0, byteOp 1, ordAcquire, ordRelaxed]
        ⟨6, []⟩ (some 5) .continue_, false⟩ := rfl

theorem onBB5 :
    Trusted.MirSemantics.getElem? (onceBody ordRelease).basicBlocks 5 =
      some ⟨[.assign ⟨7, []⟩ (.discriminant ⟨6, []⟩)],
        .switchInt (.copy ⟨7, []⟩) ⟨[(BitVec.ofNat 128 0, 6)], 9⟩,
        false⟩ := rfl

theorem onBB6 :
    Trusted.MirSemantics.getElem? (onceBody ordRelease).basicBlocks 6 =
      some ⟨[], .coreCall (.unsafeCellGet byteTy) [.copy ⟨2, []⟩]
        ⟨4, []⟩ (some 7) .continue_, false⟩ := rfl

theorem onBB7 :
    Trusted.MirSemantics.getElem? (onceBody ordRelease).basicBlocks 7 =
      some ⟨[.assign ⟨4, [.deref]⟩ (.use (byteOp 42))],
        .coreCall (.atomicStore byteTy)
          [.copy ⟨1, []⟩, byteOp 2, ordRelease] ⟨8, []⟩ (some 8)
          .continue_, false⟩ := rfl

theorem onBB8 :
    Trusted.MirSemantics.getElem? (onceBody ordRelease).basicBlocks 8 =
      some ⟨[], .return_, false⟩ := rfl

theorem onBB9 :
    Trusted.MirSemantics.getElem? (onceBody ordRelease).basicBlocks 9 =
      some ⟨[], .return_, false⟩ := rfl

/-- `switchInt(_3)` on the loaded state `0`. -/
theorem on_p1_0 (b : Bool) {cb ab : Nat} {cm : CallerMemory}
    {cc : List (Nat × MemoryCellClocks)} {i2 : MemoryCellClocks}
    {c2 : List (Nat × MemoryCellClocks)} {p2 : List AtomicPoolEntry}
    {h2 : List (Nat × DenseTime)} {o : ConcThreadState} {mc ma : MoView}
    {hb hfa : HbClock} {mx : Bool} :
    tryConcStepV2 (onceProg ordRelease)
        (stB b cb ab cm cc ⟨2, i2, c2, p2, h2⟩ o
          (fr1 1 0 (onLa (imm (scU8 0))))
          mc ma hb hfa .active mx) ⟨tidOf b, .stepNormal⟩ =
      some (.step
        (stB b cb ab cm cc ⟨2, i2, c2, p2, h2⟩ o
          (fr1 4 0 (onLa (imm (scU8 0))))
          mc ma (hbTick hb (tidOf b)) hfa .active mx)) :=
  na_mem2 b (body := onceBody ordRelease) rfl onBB1 naPoint_switch rfl rfl rfl

/-- `switchInt(_3)` on the loaded state `1`. -/
theorem on_p1_1 (b : Bool) {cb ab : Nat} {cm : CallerMemory}
    {cc : List (Nat × MemoryCellClocks)} {i2 : MemoryCellClocks}
    {c2 : List (Nat × MemoryCellClocks)} {p2 : List AtomicPoolEntry}
    {h2 : List (Nat × DenseTime)} {o : ConcThreadState} {mc ma : MoView}
    {hb hfa : HbClock} {mx : Bool} :
    tryConcStepV2 (onceProg ordRelease)
        (stB b cb ab cm cc ⟨2, i2, c2, p2, h2⟩ o
          (fr1 1 0 (onLa (imm (scU8 1))))
          mc ma hb hfa .active mx) ⟨tidOf b, .stepNormal⟩ =
      some (.step
        (stB b cb ab cm cc ⟨2, i2, c2, p2, h2⟩ o
          (fr1 4 0 (onLa (imm (scU8 1))))
          mc ma (hbTick hb (tidOf b)) hfa .active mx)) :=
  na_mem2 b (body := onceBody ordRelease) rfl onBB1 naPoint_switch rfl rfl rfl

/-- `switchInt(_3)` on the loaded state `2`. -/
theorem on_p1_2 (b : Bool) {cb ab : Nat} {cm : CallerMemory}
    {cc : List (Nat × MemoryCellClocks)} {i2 : MemoryCellClocks}
    {c2 : List (Nat × MemoryCellClocks)} {p2 : List AtomicPoolEntry}
    {h2 : List (Nat × DenseTime)} {o : ConcThreadState} {mc ma : MoView}
    {hb hfa : HbClock} {mx : Bool} :
    tryConcStepV2 (onceProg ordRelease)
        (stB b cb ab cm cc ⟨2, i2, c2, p2, h2⟩ o
          (fr1 1 0 (onLa (imm (scU8 2))))
          mc ma hb hfa .active mx) ⟨tidOf b, .stepNormal⟩ =
      some (.step
        (stB b cb ab cm cc ⟨2, i2, c2, p2, h2⟩ o
          (fr1 2 0 (onLa (imm (scU8 2))))
          mc ma (hbTick hb (tidOf b)) hfa .active mx)) :=
  na_mem2 b (body := onceBody ordRelease) rfl onBB1 naPoint_switch rfl rfl rfl

/-- `_4 = UnsafeCell::get(_2)` on the initialized path. -/
theorem on_p2 (b : Bool) {cb ab : Nat} {cm : CallerMemory}
    {cc : List (Nat × MemoryCellClocks)} {i2 : MemoryCellClocks}
    {c2 : List (Nat × MemoryCellClocks)} {p2 : List AtomicPoolEntry}
    {h2 : List (Nat × DenseTime)} {o : ConcThreadState} {mc ma : MoView}
    {hb hfa : HbClock} {mx : Bool} :
    tryConcStepV2 (onceProg ordRelease)
        (stB b cb ab cm cc ⟨2, i2, c2, p2, h2⟩ o
          (fr1 2 0 (onLa (imm (scU8 2))))
          mc ma hb hfa .active mx) ⟨tidOf b, .stepNormal⟩ =
      some (.step
        (stB b cb ab cm cc ⟨2, i2, c2, p2, h2⟩ o
          (fr1 3 0 (onLoc (imm (scU8 2)) (imm cellPtr) unin unin unin))
          mc ma (hbTick hb (tidOf b)) hfa .active mx)) :=
  na_mem2 b (body := onceBody ordRelease) rfl onBB2 naPoint_cellGet rfl rfl rfl

/-- `_5 = copy (*_4)`: the non-atomic payload read of the published
value `42`. `hEx` is its race check against the cell clocks `cc`. -/
theorem on_p3 (b : Bool) {ab : Nat} {cm : CallerMemory}
    {cc cc' : List (Nat × MemoryCellClocks)} {i2 : MemoryCellClocks}
    {c2 : List (Nat × MemoryCellClocks)} {p2 : List AtomicPoolEntry}
    {h2 : List (Nat × DenseTime)} {o : ConcThreadState} {mc ma : MoView}
    {hb hfa : HbClock} {mx : Bool}
    (hEx : applyMemAccesses (tidOf b) hb [⟨.read, 1, 0, 1⟩]
      [cellEx cc, ⟨2, i2, c2, p2, h2⟩] =
      .ok [cellEx cc', ⟨2, i2, c2, p2, h2⟩]) :
    tryConcStepV2 (onceProg ordRelease)
        (stB b 42 ab cm cc ⟨2, i2, c2, p2, h2⟩ o
          (fr1 3 0 (onLoc (imm (scU8 2)) (imm cellPtr) unin unin unin))
          mc ma hb hfa .active mx) ⟨tidOf b, .stepNormal⟩ =
      some (.step
        (stB b 42 ab cm cc' ⟨2, i2, c2, p2, h2⟩ o
          (fr1 3 1 onLr)
          mc ma (hbTick hb (tidOf b)) hfa .active mx)) :=
  na_mem2 b (body := onceBody ordRelease) rfl onBB3 (.inl rfl) rfl hEx rfl

/-- `return` after the payload read. -/
theorem on_p3r (b : Bool) {cb ab : Nat}
    {cc : List (Nat × MemoryCellClocks)} {i2 : MemoryCellClocks}
    {c2 : List (Nat × MemoryCellClocks)} {p2 : List AtomicPoolEntry}
    {h2 : List (Nat × DenseTime)} {o : ConcThreadState} {mc ma : MoView}
    {hb hfa : HbClock} {mx : Bool} :
    tryConcStepV2 (onceProg ordRelease)
        (stB b cb ab (syncCm 0) cc ⟨2, i2, c2, p2, h2⟩ o
          (fr1 3 1 onLr)
          mc ma hb hfa .active mx) ⟨tidOf b, .stepNormal⟩ =
      some (.step
        (stB b cb ab (syncCm 0) cc ⟨2, i2, c2, p2, h2⟩ o [] mc ma
          (hbTick hb (tidOf b)) hfa (.finished (retOut cb ab)) mx)) :=
  na_ret2 b (body := onceBody ordRelease) rfl onBB3 naPoint_return rfl rfl

/-- `_7 = discriminant(_6)` after a successful `compare_exchange`. -/
theorem on_p5ok (b : Bool) {cb ab : Nat} {cm : CallerMemory}
    {cc : List (Nat × MemoryCellClocks)} {i2 : MemoryCellClocks}
    {c2 : List (Nat × MemoryCellClocks)} {p2 : List AtomicPoolEntry}
    {h2 : List (Nat × DenseTime)} {o : ConcThreadState} {mc ma : MoView}
    {hb hfa : HbClock} {mx : Bool} :
    tryConcStepV2 (onceProg ordRelease)
        (stB b cb ab cm cc ⟨2, i2, c2, p2, h2⟩ o
          (fr1 5 0 (onLoc (imm (scU8 0)) unin unin (imm (casRes 0 0)) unin))
          mc ma hb hfa .active mx) ⟨tidOf b, .stepNormal⟩ =
      some (.step
        (stB b cb ab cm cc ⟨2, i2, c2, p2, h2⟩ o
          (fr1 5 1 onLd)
          mc ma (hbTick hb (tidOf b)) hfa .active mx)) :=
  na_mem2 b (body := onceBody ordRelease) rfl onBB5 (.inl rfl) rfl rfl rfl

/-- `_7 = discriminant(_6)` after a `compare_exchange` that failed on
the byte `1` (loaded state `0`). -/
theorem on_p5err_0_1 (b : Bool) {cb ab : Nat} {cm : CallerMemory}
    {cc : List (Nat × MemoryCellClocks)} {i2 : MemoryCellClocks}
    {c2 : List (Nat × MemoryCellClocks)} {p2 : List AtomicPoolEntry}
    {h2 : List (Nat × DenseTime)} {o : ConcThreadState} {mc ma : MoView}
    {hb hfa : HbClock} {mx : Bool} :
    tryConcStepV2 (onceProg ordRelease)
        (stB b cb ab cm cc ⟨2, i2, c2, p2, h2⟩ o
          (fr1 5 0 (onLoc (imm (scU8 0)) unin unin (imm (casRes 1 1)) unin))
          mc ma hb hfa .active mx) ⟨tidOf b, .stepNormal⟩ =
      some (.step
        (stB b cb ab cm cc ⟨2, i2, c2, p2, h2⟩ o
          (fr1 5 1 (onLe 0 1))
          mc ma (hbTick hb (tidOf b)) hfa .active mx)) :=
  na_mem2 b (body := onceBody ordRelease) rfl onBB5 (.inl rfl) rfl rfl rfl

/-- `switchInt(_7)` to the failure return. -/
theorem on_p5s_0_1 (b : Bool) {cb ab : Nat} {cm : CallerMemory}
    {cc : List (Nat × MemoryCellClocks)} {i2 : MemoryCellClocks}
    {c2 : List (Nat × MemoryCellClocks)} {p2 : List AtomicPoolEntry}
    {h2 : List (Nat × DenseTime)} {o : ConcThreadState} {mc ma : MoView}
    {hb hfa : HbClock} {mx : Bool} :
    tryConcStepV2 (onceProg ordRelease)
        (stB b cb ab cm cc ⟨2, i2, c2, p2, h2⟩ o
          (fr1 5 1 (onLe 0 1))
          mc ma hb hfa .active mx) ⟨tidOf b, .stepNormal⟩ =
      some (.step
        (stB b cb ab cm cc ⟨2, i2, c2, p2, h2⟩ o
          (fr1 9 0 (onLe 0 1))
          mc ma (hbTick hb (tidOf b)) hfa .active mx)) :=
  na_mem2 b (body := onceBody ordRelease) rfl onBB5 naPoint_switch rfl rfl rfl

/-- `return` after a failed `compare_exchange`. -/
theorem on_p9_0_1 (b : Bool) {cb ab : Nat}
    {cc : List (Nat × MemoryCellClocks)} {i2 : MemoryCellClocks}
    {c2 : List (Nat × MemoryCellClocks)} {p2 : List AtomicPoolEntry}
    {h2 : List (Nat × DenseTime)} {o : ConcThreadState} {mc ma : MoView}
    {hb hfa : HbClock} {mx : Bool} :
    tryConcStepV2 (onceProg ordRelease)
        (stB b cb ab (syncCm 0) cc ⟨2, i2, c2, p2, h2⟩ o
          (fr1 9 0 (onLe 0 1))
          mc ma hb hfa .active mx) ⟨tidOf b, .stepNormal⟩ =
      some (.step
        (stB b cb ab (syncCm 0) cc ⟨2, i2, c2, p2, h2⟩ o [] mc ma
          (hbTick hb (tidOf b)) hfa (.finished (retOut cb ab)) mx)) :=
  na_ret2 b (body := onceBody ordRelease) rfl onBB9 naPoint_return rfl rfl

/-- `_7 = discriminant(_6)` after a `compare_exchange` that failed on
the byte `2` (loaded state `0`). -/
theorem on_p5err_0_2 (b : Bool) {cb ab : Nat} {cm : CallerMemory}
    {cc : List (Nat × MemoryCellClocks)} {i2 : MemoryCellClocks}
    {c2 : List (Nat × MemoryCellClocks)} {p2 : List AtomicPoolEntry}
    {h2 : List (Nat × DenseTime)} {o : ConcThreadState} {mc ma : MoView}
    {hb hfa : HbClock} {mx : Bool} :
    tryConcStepV2 (onceProg ordRelease)
        (stB b cb ab cm cc ⟨2, i2, c2, p2, h2⟩ o
          (fr1 5 0 (onLoc (imm (scU8 0)) unin unin (imm (casRes 1 2)) unin))
          mc ma hb hfa .active mx) ⟨tidOf b, .stepNormal⟩ =
      some (.step
        (stB b cb ab cm cc ⟨2, i2, c2, p2, h2⟩ o
          (fr1 5 1 (onLe 0 2))
          mc ma (hbTick hb (tidOf b)) hfa .active mx)) :=
  na_mem2 b (body := onceBody ordRelease) rfl onBB5 (.inl rfl) rfl rfl rfl

/-- `switchInt(_7)` to the failure return. -/
theorem on_p5s_0_2 (b : Bool) {cb ab : Nat} {cm : CallerMemory}
    {cc : List (Nat × MemoryCellClocks)} {i2 : MemoryCellClocks}
    {c2 : List (Nat × MemoryCellClocks)} {p2 : List AtomicPoolEntry}
    {h2 : List (Nat × DenseTime)} {o : ConcThreadState} {mc ma : MoView}
    {hb hfa : HbClock} {mx : Bool} :
    tryConcStepV2 (onceProg ordRelease)
        (stB b cb ab cm cc ⟨2, i2, c2, p2, h2⟩ o
          (fr1 5 1 (onLe 0 2))
          mc ma hb hfa .active mx) ⟨tidOf b, .stepNormal⟩ =
      some (.step
        (stB b cb ab cm cc ⟨2, i2, c2, p2, h2⟩ o
          (fr1 9 0 (onLe 0 2))
          mc ma (hbTick hb (tidOf b)) hfa .active mx)) :=
  na_mem2 b (body := onceBody ordRelease) rfl onBB5 naPoint_switch rfl rfl rfl

/-- `return` after a failed `compare_exchange`. -/
theorem on_p9_0_2 (b : Bool) {cb ab : Nat}
    {cc : List (Nat × MemoryCellClocks)} {i2 : MemoryCellClocks}
    {c2 : List (Nat × MemoryCellClocks)} {p2 : List AtomicPoolEntry}
    {h2 : List (Nat × DenseTime)} {o : ConcThreadState} {mc ma : MoView}
    {hb hfa : HbClock} {mx : Bool} :
    tryConcStepV2 (onceProg ordRelease)
        (stB b cb ab (syncCm 0) cc ⟨2, i2, c2, p2, h2⟩ o
          (fr1 9 0 (onLe 0 2))
          mc ma hb hfa .active mx) ⟨tidOf b, .stepNormal⟩ =
      some (.step
        (stB b cb ab (syncCm 0) cc ⟨2, i2, c2, p2, h2⟩ o [] mc ma
          (hbTick hb (tidOf b)) hfa (.finished (retOut cb ab)) mx)) :=
  na_ret2 b (body := onceBody ordRelease) rfl onBB9 naPoint_return rfl rfl

/-- `_7 = discriminant(_6)` after a `compare_exchange` that failed on
the byte `1` (loaded state `1`). -/
theorem on_p5err_1_1 (b : Bool) {cb ab : Nat} {cm : CallerMemory}
    {cc : List (Nat × MemoryCellClocks)} {i2 : MemoryCellClocks}
    {c2 : List (Nat × MemoryCellClocks)} {p2 : List AtomicPoolEntry}
    {h2 : List (Nat × DenseTime)} {o : ConcThreadState} {mc ma : MoView}
    {hb hfa : HbClock} {mx : Bool} :
    tryConcStepV2 (onceProg ordRelease)
        (stB b cb ab cm cc ⟨2, i2, c2, p2, h2⟩ o
          (fr1 5 0 (onLoc (imm (scU8 1)) unin unin (imm (casRes 1 1)) unin))
          mc ma hb hfa .active mx) ⟨tidOf b, .stepNormal⟩ =
      some (.step
        (stB b cb ab cm cc ⟨2, i2, c2, p2, h2⟩ o
          (fr1 5 1 (onLe 1 1))
          mc ma (hbTick hb (tidOf b)) hfa .active mx)) :=
  na_mem2 b (body := onceBody ordRelease) rfl onBB5 (.inl rfl) rfl rfl rfl

/-- `switchInt(_7)` to the failure return. -/
theorem on_p5s_1_1 (b : Bool) {cb ab : Nat} {cm : CallerMemory}
    {cc : List (Nat × MemoryCellClocks)} {i2 : MemoryCellClocks}
    {c2 : List (Nat × MemoryCellClocks)} {p2 : List AtomicPoolEntry}
    {h2 : List (Nat × DenseTime)} {o : ConcThreadState} {mc ma : MoView}
    {hb hfa : HbClock} {mx : Bool} :
    tryConcStepV2 (onceProg ordRelease)
        (stB b cb ab cm cc ⟨2, i2, c2, p2, h2⟩ o
          (fr1 5 1 (onLe 1 1))
          mc ma hb hfa .active mx) ⟨tidOf b, .stepNormal⟩ =
      some (.step
        (stB b cb ab cm cc ⟨2, i2, c2, p2, h2⟩ o
          (fr1 9 0 (onLe 1 1))
          mc ma (hbTick hb (tidOf b)) hfa .active mx)) :=
  na_mem2 b (body := onceBody ordRelease) rfl onBB5 naPoint_switch rfl rfl rfl

/-- `return` after a failed `compare_exchange`. -/
theorem on_p9_1_1 (b : Bool) {cb ab : Nat}
    {cc : List (Nat × MemoryCellClocks)} {i2 : MemoryCellClocks}
    {c2 : List (Nat × MemoryCellClocks)} {p2 : List AtomicPoolEntry}
    {h2 : List (Nat × DenseTime)} {o : ConcThreadState} {mc ma : MoView}
    {hb hfa : HbClock} {mx : Bool} :
    tryConcStepV2 (onceProg ordRelease)
        (stB b cb ab (syncCm 0) cc ⟨2, i2, c2, p2, h2⟩ o
          (fr1 9 0 (onLe 1 1))
          mc ma hb hfa .active mx) ⟨tidOf b, .stepNormal⟩ =
      some (.step
        (stB b cb ab (syncCm 0) cc ⟨2, i2, c2, p2, h2⟩ o [] mc ma
          (hbTick hb (tidOf b)) hfa (.finished (retOut cb ab)) mx)) :=
  na_ret2 b (body := onceBody ordRelease) rfl onBB9 naPoint_return rfl rfl

/-- `_7 = discriminant(_6)` after a `compare_exchange` that failed on
the byte `2` (loaded state `1`). -/
theorem on_p5err_1_2 (b : Bool) {cb ab : Nat} {cm : CallerMemory}
    {cc : List (Nat × MemoryCellClocks)} {i2 : MemoryCellClocks}
    {c2 : List (Nat × MemoryCellClocks)} {p2 : List AtomicPoolEntry}
    {h2 : List (Nat × DenseTime)} {o : ConcThreadState} {mc ma : MoView}
    {hb hfa : HbClock} {mx : Bool} :
    tryConcStepV2 (onceProg ordRelease)
        (stB b cb ab cm cc ⟨2, i2, c2, p2, h2⟩ o
          (fr1 5 0 (onLoc (imm (scU8 1)) unin unin (imm (casRes 1 2)) unin))
          mc ma hb hfa .active mx) ⟨tidOf b, .stepNormal⟩ =
      some (.step
        (stB b cb ab cm cc ⟨2, i2, c2, p2, h2⟩ o
          (fr1 5 1 (onLe 1 2))
          mc ma (hbTick hb (tidOf b)) hfa .active mx)) :=
  na_mem2 b (body := onceBody ordRelease) rfl onBB5 (.inl rfl) rfl rfl rfl

/-- `switchInt(_7)` to the failure return. -/
theorem on_p5s_1_2 (b : Bool) {cb ab : Nat} {cm : CallerMemory}
    {cc : List (Nat × MemoryCellClocks)} {i2 : MemoryCellClocks}
    {c2 : List (Nat × MemoryCellClocks)} {p2 : List AtomicPoolEntry}
    {h2 : List (Nat × DenseTime)} {o : ConcThreadState} {mc ma : MoView}
    {hb hfa : HbClock} {mx : Bool} :
    tryConcStepV2 (onceProg ordRelease)
        (stB b cb ab cm cc ⟨2, i2, c2, p2, h2⟩ o
          (fr1 5 1 (onLe 1 2))
          mc ma hb hfa .active mx) ⟨tidOf b, .stepNormal⟩ =
      some (.step
        (stB b cb ab cm cc ⟨2, i2, c2, p2, h2⟩ o
          (fr1 9 0 (onLe 1 2))
          mc ma (hbTick hb (tidOf b)) hfa .active mx)) :=
  na_mem2 b (body := onceBody ordRelease) rfl onBB5 naPoint_switch rfl rfl rfl

/-- `return` after a failed `compare_exchange`. -/
theorem on_p9_1_2 (b : Bool) {cb ab : Nat}
    {cc : List (Nat × MemoryCellClocks)} {i2 : MemoryCellClocks}
    {c2 : List (Nat × MemoryCellClocks)} {p2 : List AtomicPoolEntry}
    {h2 : List (Nat × DenseTime)} {o : ConcThreadState} {mc ma : MoView}
    {hb hfa : HbClock} {mx : Bool} :
    tryConcStepV2 (onceProg ordRelease)
        (stB b cb ab (syncCm 0) cc ⟨2, i2, c2, p2, h2⟩ o
          (fr1 9 0 (onLe 1 2))
          mc ma hb hfa .active mx) ⟨tidOf b, .stepNormal⟩ =
      some (.step
        (stB b cb ab (syncCm 0) cc ⟨2, i2, c2, p2, h2⟩ o [] mc ma
          (hbTick hb (tidOf b)) hfa (.finished (retOut cb ab)) mx)) :=
  na_ret2 b (body := onceBody ordRelease) rfl onBB9 naPoint_return rfl rfl

/-- `switchInt(_7)` into the initializer. -/
theorem on_p5sok (b : Bool) {cb ab : Nat} {cm : CallerMemory}
    {cc : List (Nat × MemoryCellClocks)} {i2 : MemoryCellClocks}
    {c2 : List (Nat × MemoryCellClocks)} {p2 : List AtomicPoolEntry}
    {h2 : List (Nat × DenseTime)} {o : ConcThreadState} {mc ma : MoView}
    {hb hfa : HbClock} {mx : Bool} :
    tryConcStepV2 (onceProg ordRelease)
        (stB b cb ab cm cc ⟨2, i2, c2, p2, h2⟩ o
          (fr1 5 1 onLd)
          mc ma hb hfa .active mx) ⟨tidOf b, .stepNormal⟩ =
      some (.step
        (stB b cb ab cm cc ⟨2, i2, c2, p2, h2⟩ o
          (fr1 6 0 onLd)
          mc ma (hbTick hb (tidOf b)) hfa .active mx)) :=
  na_mem2 b (body := onceBody ordRelease) rfl onBB5 naPoint_switch rfl rfl rfl

/-- `_4 = UnsafeCell::get(_2)` in the initializer. -/
theorem on_p6 (b : Bool) {cb ab : Nat} {cm : CallerMemory}
    {cc : List (Nat × MemoryCellClocks)} {i2 : MemoryCellClocks}
    {c2 : List (Nat × MemoryCellClocks)} {p2 : List AtomicPoolEntry}
    {h2 : List (Nat × DenseTime)} {o : ConcThreadState} {mc ma : MoView}
    {hb hfa : HbClock} {mx : Bool} :
    tryConcStepV2 (onceProg ordRelease)
        (stB b cb ab cm cc ⟨2, i2, c2, p2, h2⟩ o
          (fr1 6 0 onLd)
          mc ma hb hfa .active mx) ⟨tidOf b, .stepNormal⟩ =
      some (.step
        (stB b cb ab cm cc ⟨2, i2, c2, p2, h2⟩ o
          (fr1 7 0 onLw)
          mc ma (hbTick hb (tidOf b)) hfa .active mx)) :=
  na_mem2 b (body := onceBody ordRelease) rfl onBB6 naPoint_cellGet rfl rfl rfl

/-- `(*_4) = 42`: the non-atomic payload write of the initializer.
`hEx` is its race check against the cell clocks `cc`. -/
theorem on_p7 (b : Bool) {cb ab : Nat} {cm : CallerMemory}
    {cc cc' : List (Nat × MemoryCellClocks)} {i2 : MemoryCellClocks}
    {c2 : List (Nat × MemoryCellClocks)} {p2 : List AtomicPoolEntry}
    {h2 : List (Nat × DenseTime)} {o : ConcThreadState} {mc ma : MoView}
    {hb hfa : HbClock} {mx : Bool}
    (hEx : applyMemAccesses (tidOf b) hb [⟨.write, 1, 0, 1⟩]
      [cellEx cc, ⟨2, i2, c2, p2, h2⟩] =
      .ok [cellEx cc', ⟨2, i2, c2, p2, h2⟩]) :
    tryConcStepV2 (onceProg ordRelease)
        (stB b cb ab cm cc ⟨2, i2, c2, p2, h2⟩ o
          (fr1 7 0 onLw)
          mc ma hb hfa .active mx) ⟨tidOf b, .stepNormal⟩ =
      some (.step
        (stB b 42 ab cm cc' ⟨2, i2, c2, p2, h2⟩ o
          (fr1 7 1 onLw)
          mc ma (hbTick hb (tidOf b)) hfa .active mx)) :=
  na_mem2 b (body := onceBody ordRelease) rfl onBB7 (.inl rfl) rfl hEx rfl

/-- `return` of the initializer. -/
theorem on_p8 (b : Bool) {cb ab : Nat}
    {cc : List (Nat × MemoryCellClocks)} {i2 : MemoryCellClocks}
    {c2 : List (Nat × MemoryCellClocks)} {p2 : List AtomicPoolEntry}
    {h2 : List (Nat × DenseTime)} {o : ConcThreadState} {mc ma : MoView}
    {hb hfa : HbClock} {mx : Bool} :
    tryConcStepV2 (onceProg ordRelease)
        (stB b cb ab (syncCm 0) cc ⟨2, i2, c2, p2, h2⟩ o
          (fr1 8 0 onLw)
          mc ma hb hfa .active mx) ⟨tidOf b, .stepNormal⟩ =
      some (.step
        (stB b cb ab (syncCm 0) cc ⟨2, i2, c2, p2, h2⟩ o [] mc ma
          (hbTick hb (tidOf b)) hfa (.finished (retOut cb ab)) mx)) :=
  na_ret2 b (body := onceBody ordRelease) rfl onBB8 naPoint_return rfl rfl

/-! ### Transitions of the once cell's atomic accesses -/

/-- The `load(Acquire)` step of the thread at position `b` is the
continuation of the gated primitive. -/
theorem on_load_at (b : Bool) {cb ab : Nat} {cm : CallerMemory}
    {cc : List (Nat × MemoryCellClocks)} {e2 : AllocConcExtra}
    {o : ConcThreadState} {mc ma : MoView} {hb hfa : HbClock} {mx : Bool}
    {m : Nat} {f t : DenseTime} {sp : Bool} :
    tryConcStepV2 (onceProg ordRelease)
        (stB b cb ab cm cc e2 o (fr1 0 0 onL0) mc ma hb hfa .active mx)
        ⟨tidOf b, .atomicSelect m f t sp⟩ =
      loadFinish byteTy (tidOf b) (onceBody ordRelease)
        ⟨0, 0, 0, onL0, none, none, none⟩
        (stB b cb ab cm cc e2 o (fr1 0 0 onL0) mc ma hb hfa .active mx)
        (mkTh (tidOf b) (fr1 0 0 onL0) mc ma hb hfa .active mx) onL0 []
        ⟨3, []⟩ (some 1) (mem2 cb ab)
        (applyAtomicLoadGated (tidOf b) .acquire 2 0 1 m
          (stB b cb ab cm cc e2 o (fr1 0 0 onL0) mc ma hb hfa .active mx)
          (mkTh (tidOf b) (fr1 0 0 onL0) mc ma hb hfa .active mx)) :=
  match b with
  | false =>
    load_at (rest := []) rfl rfl rfl rfl onBB0 rfl rfl rfl rfl rfl rfl rfl
      rfl rfl rfl rfl rfl rfl
  | true =>
    load_at (rest := []) rfl rfl rfl rfl onBB0 rfl rfl rfl rfl rfl rfl rfl
      rfl rfl rfl rfl rfl rfl

theorem on_load_normal (b : Bool) {cb ab : Nat} {cm : CallerMemory}
    {cc : List (Nat × MemoryCellClocks)} {e2 : AllocConcExtra}
    {o : ConcThreadState} {mc ma : MoView} {hb hfa : HbClock} {mx : Bool} :
    tryConcStepV2 (onceProg ordRelease)
        (stB b cb ab cm cc e2 o (fr1 0 0 onL0) mc ma hb hfa .active mx)
        ⟨tidOf b, .stepNormal⟩ = none :=
  match b with
  | false =>
    load_at_normal (rest := []) (th := mkTh 0 (fr1 0 0 onL0) mc ma hb hfa
      .active mx) rfl rfl rfl rfl onBB0 rfl rfl rfl rfl rfl rfl rfl rfl rfl
  | true =>
    load_at_normal (rest := []) (th := mkTh 1 (fr1 0 0 onL0) mc ma hb hfa
      .active mx) rfl rfl rfl rfl onBB0 rfl rfl rfl rfl rfl rfl rfl rfl rfl

/-- A `load` that reads a message holding `0`. -/
theorem on_load_0 (b : Bool) {cb ab : Nat} {cm : CallerMemory}
    {cc : List (Nat × MemoryCellClocks)} {rv wv : HbClock}
    {msgs : List AtomicMsgInterval} {h : DenseTime} {o : ConcThreadState}
    {mc ma : MoView} {hb hfa : HbClock} {mx : Bool}
    {i : Nat} {f t mf mt : DenseTime} {sp : Bool} {rel : MoView}
    {rhb : HbClock} {h' : DenseTime} {mc' ma' : MoView}
    (hO : o.scFenced = false)
    (hMsg : listGet? msgs i = some (mkMsg mf mt 0 rel rhb))
    (hLe : DenseTime.le (moViewGet mc aW) mt = true)
    (hH : DenseTime.max h mt = h')
    (hMc : moViewJoin (moViewSet mc aW mt) rel = mc')
    (hMa : moViewJoin ma rel = ma') :
    tryConcStepV2 (onceProg ordRelease)
        (stB b cb ab cm cc (atomEx rv wv msgs h) o (fr1 0 0 onL0) mc ma hb hfa
          .active mx)
        ⟨tidOf b, .atomicSelect i f t sp⟩ =
      some (.step
        (stB b cb ab cm cc
          (atomEx (hbSet rv (tidOf b) (hbGet hb (tidOf b))) wv msgs h') o
          (fr1 1 0 (onLa (imm (scU8 0)))) mc' ma'
          (hbTick (hbJoin hb rhb) (tidOf b)) (hbJoin hfa rhb) .active
          (mx || true))) := by
  subst hH
  subst hMc
  subst hMa
  cases b with
  | false =>
    exact (on_load_at false).trans
      (loadFinish_step (loadPrim_some (fenced2 false rfl hO) hMsg hLe)
        rfl rfl rfl rfl rfl)
  | true =>
    exact (on_load_at true).trans
      (loadFinish_step (loadPrim_some (fenced2 true rfl hO) hMsg hLe)
        rfl rfl rfl rfl rfl)

/-- A `load` that reads a message holding `1`. -/
theorem on_load_1 (b : Bool) {cb ab : Nat} {cm : CallerMemory}
    {cc : List (Nat × MemoryCellClocks)} {rv wv : HbClock}
    {msgs : List AtomicMsgInterval} {h : DenseTime} {o : ConcThreadState}
    {mc ma : MoView} {hb hfa : HbClock} {mx : Bool}
    {i : Nat} {f t mf mt : DenseTime} {sp : Bool} {rel : MoView}
    {rhb : HbClock} {h' : DenseTime} {mc' ma' : MoView}
    (hO : o.scFenced = false)
    (hMsg : listGet? msgs i = some (mkMsg mf mt 1 rel rhb))
    (hLe : DenseTime.le (moViewGet mc aW) mt = true)
    (hH : DenseTime.max h mt = h')
    (hMc : moViewJoin (moViewSet mc aW mt) rel = mc')
    (hMa : moViewJoin ma rel = ma') :
    tryConcStepV2 (onceProg ordRelease)
        (stB b cb ab cm cc (atomEx rv wv msgs h) o (fr1 0 0 onL0) mc ma hb hfa
          .active mx)
        ⟨tidOf b, .atomicSelect i f t sp⟩ =
      some (.step
        (stB b cb ab cm cc
          (atomEx (hbSet rv (tidOf b) (hbGet hb (tidOf b))) wv msgs h') o
          (fr1 1 0 (onLa (imm (scU8 1)))) mc' ma'
          (hbTick (hbJoin hb rhb) (tidOf b)) (hbJoin hfa rhb) .active
          (mx || true))) := by
  subst hH
  subst hMc
  subst hMa
  cases b with
  | false =>
    exact (on_load_at false).trans
      (loadFinish_step (loadPrim_some (fenced2 false rfl hO) hMsg hLe)
        rfl rfl rfl rfl rfl)
  | true =>
    exact (on_load_at true).trans
      (loadFinish_step (loadPrim_some (fenced2 true rfl hO) hMsg hLe)
        rfl rfl rfl rfl rfl)

/-- A `load` that reads a message holding `2`. -/
theorem on_load_2 (b : Bool) {cb ab : Nat} {cm : CallerMemory}
    {cc : List (Nat × MemoryCellClocks)} {rv wv : HbClock}
    {msgs : List AtomicMsgInterval} {h : DenseTime} {o : ConcThreadState}
    {mc ma : MoView} {hb hfa : HbClock} {mx : Bool}
    {i : Nat} {f t mf mt : DenseTime} {sp : Bool} {rel : MoView}
    {rhb : HbClock} {h' : DenseTime} {mc' ma' : MoView}
    (hO : o.scFenced = false)
    (hMsg : listGet? msgs i = some (mkMsg mf mt 2 rel rhb))
    (hLe : DenseTime.le (moViewGet mc aW) mt = true)
    (hH : DenseTime.max h mt = h')
    (hMc : moViewJoin (moViewSet mc aW mt) rel = mc')
    (hMa : moViewJoin ma rel = ma') :
    tryConcStepV2 (onceProg ordRelease)
        (stB b cb ab cm cc (atomEx rv wv msgs h) o (fr1 0 0 onL0) mc ma hb hfa
          .active mx)
        ⟨tidOf b, .atomicSelect i f t sp⟩ =
      some (.step
        (stB b cb ab cm cc
          (atomEx (hbSet rv (tidOf b) (hbGet hb (tidOf b))) wv msgs h') o
          (fr1 1 0 (onLa (imm (scU8 2)))) mc' ma'
          (hbTick (hbJoin hb rhb) (tidOf b)) (hbJoin hfa rhb) .active
          (mx || true))) := by
  subst hH
  subst hMc
  subst hMa
  cases b with
  | false =>
    exact (on_load_at false).trans
      (loadFinish_step (loadPrim_some (fenced2 false rfl hO) hMsg hLe)
        rfl rfl rfl rfl rfl)
  | true =>
    exact (on_load_at true).trans
      (loadFinish_step (loadPrim_some (fenced2 true rfl hO) hMsg hLe)
        rfl rfl rfl rfl rfl)

/-- No `load` choice reads a message index outside the pool. -/
theorem on_load_none_idx (b : Bool) {cb ab : Nat} {cm : CallerMemory}
    {cc : List (Nat × MemoryCellClocks)} {rv wv : HbClock}
    {msgs : List AtomicMsgInterval} {h : DenseTime} {o : ConcThreadState}
    {mc ma : MoView} {hb hfa : HbClock} {mx : Bool}
    {i : Nat} {f t : DenseTime} {sp : Bool}
    (hO : o.scFenced = false)
    (hMsg : listGet? msgs i = none) :
    tryConcStepV2 (onceProg ordRelease)
        (stB b cb ab cm cc (atomEx rv wv msgs h) o (fr1 0 0 onL0) mc ma hb hfa
          .active mx)
        ⟨tidOf b, .atomicSelect i f t sp⟩ = none := by
  cases b with
  | false =>
    exact (on_load_at false).trans
      (loadFinish_none (loadPrim_none_idx (fenced2 false rfl hO) hMsg))
  | true =>
    exact (on_load_at true).trans
      (loadFinish_none (loadPrim_none_idx (fenced2 true rfl hO) hMsg))

/-- The first `load` of the word seeds the pool and reads the seeded
message. -/
theorem on_load0 (b : Bool) {cb : Nat} {cm : CallerMemory}
    {cc : List (Nat × MemoryCellClocks)} {o : ConcThreadState}
    {mc ma : MoView} {hb hfa : HbClock} {mx : Bool}
    {f t : DenseTime} {sp : Bool} {mc' ma' : MoView}
    (hO : o.scFenced = false)
    (hLe : DenseTime.le (moViewGet mc aW) tsA = true)
    (hMc : moViewJoin (moViewSet mc aW tsA) [] = mc')
    (hMa : moViewJoin ma [] = ma') :
    tryConcStepV2 (onceProg ordRelease)
        (stB b cb 0 cm cc atomEx0 o (fr1 0 0 onL0) mc ma hb hfa .active mx)
        ⟨tidOf b, .atomicSelect 0 f t sp⟩ =
      some (.step
        (stB b cb 0 cm cc
          (atomEx (hbSet [] (tidOf b) (hbGet hb (tidOf b))) [] [seedMsg 0]
            tsA) o
          (fr1 1 0 (onLa (imm (scU8 0)))) mc' ma'
          (hbTick (hbJoin hb []) (tidOf b)) (hbJoin hfa []) .active
          (mx || true))) := by
  subst hMc
  subst hMa
  cases b with
  | false =>
    exact (on_load_at false).trans
      (loadFinish_step (loadPrim0_some (fenced2 false rfl hO) hLe)
        rfl rfl rfl rfl rfl)
  | true =>
    exact (on_load_at true).trans
      (loadFinish_step (loadPrim0_some (fenced2 true rfl hO) hLe)
        rfl rfl rfl rfl rfl)

theorem on_load0_none (b : Bool) {cb : Nat} {cm : CallerMemory}
    {cc : List (Nat × MemoryCellClocks)} {o : ConcThreadState}
    {mc ma : MoView} {hb hfa : HbClock} {mx : Bool}
    {i : Nat} {f t : DenseTime} {sp : Bool}
    (hO : o.scFenced = false) :
    tryConcStepV2 (onceProg ordRelease)
        (stB b cb 0 cm cc atomEx0 o (fr1 0 0 onL0) mc ma hb hfa .active mx)
        ⟨tidOf b, .atomicSelect (i + 1) f t sp⟩ = none := by
  cases b with
  | false =>
    exact (on_load_at false).trans
      (loadFinish_none (loadPrim0_none_idx (fenced2 false rfl hO)))
  | true =>
    exact (on_load_at true).trans
      (loadFinish_none (loadPrim0_none_idx (fenced2 true rfl hO)))

/-- The `compare_exchange(0, 1, Acquire, Relaxed)` step of the thread at
position `b` is the continuation of the gated primitive, for every loaded
state `l3`. -/
theorem on_cas_at (b : Bool) {cb ab : Nat} {cm : CallerMemory}
    {cc : List (Nat × MemoryCellClocks)} {e2 : AllocConcExtra}
    {o : ConcThreadState} {mc ma : MoView} {hb hfa : HbClock} {mx : Bool}
    {l3 : LocalSlot} {m : Nat} {f t : DenseTime} {sp : Bool} :
    tryConcStepV2 (onceProg ordRelease)
        (stB b cb ab cm cc e2 o (fr1 4 0 (onLa l3)) mc ma hb hfa .active mx)
        ⟨tidOf b, .atomicSelect m f t sp⟩ =
      casFinish byteTy (tidOf b) (onceBody ordRelease)
        ⟨0, 4, 0, onLa l3, none, none, none⟩
        (stB b cb ab cm cc e2 o (fr1 4 0 (onLa l3)) mc ma hb hfa .active mx)
        (mkTh (tidOf b) (fr1 4 0 (onLa l3)) mc ma hb hfa .active mx)
        (onLa l3) [] ⟨6, []⟩ (some 5)
        (applyAtomicCasGated false (tidOf b) .acquire .relaxed 2 0 1 m t sp
          (casMatch byteTy (scU8 0)) [byteB 1]
          (stB b cb ab cm cc e2 o (fr1 4 0 (onLa l3)) mc ma hb hfa .active mx)
          (mkTh (tidOf b) (fr1 4 0 (onLa l3)) mc ma hb hfa .active mx)) :=
  match b with
  | false =>
    cas_at (rest := []) rfl rfl rfl rfl onBB4 rfl rfl rfl rfl rfl rfl rfl
      rfl rfl rfl rfl rfl rfl rfl rfl
  | true =>
    cas_at (rest := []) rfl rfl rfl rfl onBB4 rfl rfl rfl rfl rfl rfl rfl
      rfl rfl rfl rfl rfl rfl rfl rfl

theorem on_cas_normal (b : Bool) {cb ab : Nat} {cm : CallerMemory}
    {cc : List (Nat × MemoryCellClocks)} {e2 : AllocConcExtra}
    {o : ConcThreadState} {mc ma : MoView} {hb hfa : HbClock} {mx : Bool}
    {l3 : LocalSlot} :
    tryConcStepV2 (onceProg ordRelease)
        (stB b cb ab cm cc e2 o (fr1 4 0 (onLa l3)) mc ma hb hfa .active mx)
        ⟨tidOf b, .stepNormal⟩ = none :=
  match b with
  | false =>
    cas_at_normal (rest := [])
      (th := mkTh 0 (fr1 4 0 (onLa l3)) mc ma hb hfa .active mx) rfl rfl rfl rfl
      onBB4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
  | true =>
    cas_at_normal (rest := [])
      (th := mkTh 1 (fr1 4 0 (onLa l3)) mc ma hb hfa .active mx) rfl rfl rfl rfl
      onBB4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl

/-- A `compare_exchange` that reads a message holding `1` fails. -/
theorem on_cas_fail_1 (b : Bool) {cb ab : Nat} {cm : CallerMemory}
    {cc : List (Nat × MemoryCellClocks)} {rv wv : HbClock}
    {msgs : List AtomicMsgInterval} {h : DenseTime} {o : ConcThreadState}
    {mc ma : MoView} {hb hfa : HbClock} {mx : Bool}
    {l3 : LocalSlot} {i : Nat} {f t mf mt : DenseTime} {rel : MoView}
    {rhb : HbClock} {h' : DenseTime} {mc' ma' : MoView}
    (hO : o.scFenced = false)
    (hMsg : listGet? msgs i = some (mkMsg mf mt 1 rel rhb))
    (hLe : DenseTime.le (moViewGet mc aW) mt = true)
    (hH : DenseTime.max h mt = h')
    (hMc : moViewSet mc aW mt = mc')
    (hMa : moViewJoin ma rel = ma') :
    tryConcStepV2 (onceProg ordRelease)
        (stB b cb ab cm cc (atomEx rv wv msgs h) o
          (fr1 4 0 (onLa l3)) mc ma hb hfa .active mx)
        ⟨tidOf b, .atomicSelect i f t false⟩ =
      some (.step
        (stB b cb ab cm cc
          (atomEx (hbSet rv (tidOf b) (hbGet hb (tidOf b))) wv msgs h') o
          (fr1 5 0 (onLoc l3 unin unin (imm (casRes 1 1)) unin)) mc' ma'
          (hbTick hb (tidOf b)) (hbJoin hfa rhb) .active (mx || true))) := by
  subst hH
  subst hMc
  subst hMa
  cases b with
  | false =>
    exact (on_cas_at false).trans
      (casFinish_step
        (casPrim_fail (fenced2 false rfl hO) rfl hMsg hLe rfl)
        rfl rfl rfl rfl rfl)
  | true =>
    exact (on_cas_at true).trans
      (casFinish_step
        (casPrim_fail (fenced2 true rfl hO) rfl hMsg hLe rfl)
        rfl rfl rfl rfl rfl)

/-- A `compare_exchange` that reads a message holding `2` fails. -/
theorem on_cas_fail_2 (b : Bool) {cb ab : Nat} {cm : CallerMemory}
    {cc : List (Nat × MemoryCellClocks)} {rv wv : HbClock}
    {msgs : List AtomicMsgInterval} {h : DenseTime} {o : ConcThreadState}
    {mc ma : MoView} {hb hfa : HbClock} {mx : Bool}
    {l3 : LocalSlot} {i : Nat} {f t mf mt : DenseTime} {rel : MoView}
    {rhb : HbClock} {h' : DenseTime} {mc' ma' : MoView}
    (hO : o.scFenced = false)
    (hMsg : listGet? msgs i = some (mkMsg mf mt 2 rel rhb))
    (hLe : DenseTime.le (moViewGet mc aW) mt = true)
    (hH : DenseTime.max h mt = h')
    (hMc : moViewSet mc aW mt = mc')
    (hMa : moViewJoin ma rel = ma') :
    tryConcStepV2 (onceProg ordRelease)
        (stB b cb ab cm cc (atomEx rv wv msgs h) o
          (fr1 4 0 (onLa l3)) mc ma hb hfa .active mx)
        ⟨tidOf b, .atomicSelect i f t false⟩ =
      some (.step
        (stB b cb ab cm cc
          (atomEx (hbSet rv (tidOf b) (hbGet hb (tidOf b))) wv msgs h') o
          (fr1 5 0 (onLoc l3 unin unin (imm (casRes 1 2)) unin)) mc' ma'
          (hbTick hb (tidOf b)) (hbJoin hfa rhb) .active (mx || true))) := by
  subst hH
  subst hMc
  subst hMa
  cases b with
  | false =>
    exact (on_cas_at false).trans
      (casFinish_step
        (casPrim_fail (fenced2 false rfl hO) rfl hMsg hLe rfl)
        rfl rfl rfl rfl rfl)
  | true =>
    exact (on_cas_at true).trans
      (casFinish_step
        (casPrim_fail (fenced2 true rfl hO) rfl hMsg hLe rfl)
        rfl rfl rfl rfl rfl)

/-- A `compare_exchange` that reads a message holding `0` and writes
`(mt, t]` above every pool timestamp wins the initialization. -/
theorem on_cas_succ (b : Bool) {cb ab : Nat} {cm : CallerMemory}
    {cc : List (Nat × MemoryCellClocks)} {rv wv : HbClock}
    {msgs : List AtomicMsgInterval} {h : DenseTime} {o : ConcThreadState}
    {mc ma : MoView} {hb hfa : HbClock} {mx : Bool}
    {l3 : LocalSlot} {i : Nat} {f t mf mt : DenseTime} {rel : MoView}
    {rhb : HbClock} {h' : DenseTime} {mc' ma' rel' : MoView}
    (hO : o.scFenced = false)
    (hMsg : listGet? msgs i = some (mkMsg mf mt 0 rel rhb))
    (hLe : DenseTime.le (moViewGet mc aW) mt = true)
    (hG : (!DenseTime.lt mt t || !disjointFromPool mt t msgs) = false)
    (hMax : DenseTime.lt (maxPoolToTs msgs) t = true)
    (hH : DenseTime.max h t = h')
    (hMc : moViewSet (moViewJoin mc rel) aW t = mc')
    (hMa : moViewJoin ma rel = ma')
    (hRel : moViewJoin rel [] = rel') :
    tryConcStepV2 (onceProg ordRelease)
        (stB b cb ab cm cc (atomEx rv wv msgs h) o
          (fr1 4 0 (onLa l3)) mc ma hb hfa .active mx)
        ⟨tidOf b, .atomicSelect i f t false⟩ =
      some (.step
        (stB b cb 1 cm cc
          (atomEx
            (hbSet (hbSet rv (tidOf b) (hbGet hb (tidOf b))) (tidOf b)
              (hbGet hb (tidOf b)))
            (hbSet wv (tidOf b) (hbGet hb (tidOf b)))
            (msgs ++ [mkMsg mt t 1 rel' (hbJoin rhb [])]) h') o
          (fr1 5 0 (onLoc l3 unin unin (imm (casRes 0 0)) unin)) mc' ma'
          (hbTick (hbJoin hb rhb) (tidOf b)) (hbJoin hfa rhb) .active
          (mx || true))) := by
  subst hH
  subst hMc
  subst hMa
  subst hRel
  cases b with
  | false =>
    exact (on_cas_at false).trans
      (casFinish_step
        (casPrim_succ (fenced2 false rfl hO) hMsg hLe rfl hG hMax)
        rfl rfl rfl rfl rfl)
  | true =>
    exact (on_cas_at true).trans
      (casFinish_step
        (casPrim_succ (fenced2 true rfl hO) hMsg hLe rfl hG hMax)
        rfl rfl rfl rfl rfl)

theorem on_cas_blocked (b : Bool) {cb ab : Nat} {cm : CallerMemory}
    {cc : List (Nat × MemoryCellClocks)} {rv wv : HbClock}
    {msgs : List AtomicMsgInterval} {h : DenseTime} {o : ConcThreadState}
    {mc ma : MoView} {hb hfa : HbClock} {mx : Bool}
    {l3 : LocalSlot} {i : Nat} {f t mf mt : DenseTime} {rel : MoView}
    {rhb : HbClock}
    (hO : o.scFenced = false)
    (hMsg : listGet? msgs i = some (mkMsg mf mt 0 rel rhb))
    (hLe : DenseTime.le (moViewGet mc aW) mt = true)
    (hG : (!DenseTime.lt mt t || !disjointFromPool mt t msgs) = true) :
    tryConcStepV2 (onceProg ordRelease)
        (stB b cb ab cm cc (atomEx rv wv msgs h) o
          (fr1 4 0 (onLa l3)) mc ma hb hfa .active mx)
        ⟨tidOf b, .atomicSelect i f t false⟩ = none := by
  cases b with
  | false =>
    exact (on_cas_at false).trans
      (casFinish_none
        (casPrim_blocked (fenced2 false rfl hO) rfl hMsg hLe rfl hG))
  | true =>
    exact (on_cas_at true).trans
      (casFinish_none
        (casPrim_blocked (fenced2 true rfl hO) rfl hMsg hLe rfl hG))

theorem on_cas_none_idx (b : Bool) {cb ab : Nat} {cm : CallerMemory}
    {cc : List (Nat × MemoryCellClocks)} {rv wv : HbClock}
    {msgs : List AtomicMsgInterval} {h : DenseTime} {o : ConcThreadState}
    {mc ma : MoView} {hb hfa : HbClock} {mx : Bool}
    {l3 : LocalSlot} {i : Nat} {f t : DenseTime}
    (hO : o.scFenced = false)
    (hMsg : listGet? msgs i = none) :
    tryConcStepV2 (onceProg ordRelease)
        (stB b cb ab cm cc (atomEx rv wv msgs h) o
          (fr1 4 0 (onLa l3)) mc ma hb hfa .active mx)
        ⟨tidOf b, .atomicSelect i f t false⟩ = none := by
  cases b with
  | false =>
    exact (on_cas_at false).trans
      (casFinish_none (casPrim_none_idx (fenced2 false rfl hO) rfl hMsg))
  | true =>
    exact (on_cas_at true).trans
      (casFinish_none (casPrim_none_idx (fenced2 true rfl hO) rfl hMsg))

/-- A `compare_exchange` does not read a message below the thread's
view. -/
theorem on_cas_none_view (b : Bool) {cb ab : Nat} {cm : CallerMemory}
    {cc : List (Nat × MemoryCellClocks)} {rv wv : HbClock}
    {msgs : List AtomicMsgInterval} {h : DenseTime} {o : ConcThreadState}
    {mc ma : MoView} {hb hfa : HbClock} {mx : Bool}
    {l3 : LocalSlot} {i : Nat} {f t : DenseTime}
    {msg : AtomicMsgInterval}
    (hO : o.scFenced = false)
    (hMsg : listGet? msgs i = some msg)
    (hLe : DenseTime.le (moViewGet mc aW) msg.toTs = false) :
    tryConcStepV2 (onceProg ordRelease)
        (stB b cb ab cm cc (atomEx rv wv msgs h) o
          (fr1 4 0 (onLa l3)) mc ma hb hfa .active mx)
        ⟨tidOf b, .atomicSelect i f t false⟩ = none := by
  cases b with
  | false =>
    exact (on_cas_at false).trans
      (casFinish_none
        (casPrim_none_view (fenced2 false rfl hO) rfl hMsg hLe))
  | true =>
    exact (on_cas_at true).trans
      (casFinish_none
        (casPrim_none_view (fenced2 true rfl hO) rfl hMsg hLe))

theorem on_cas_none_spur (b : Bool) {cb ab : Nat} {cm : CallerMemory}
    {cc : List (Nat × MemoryCellClocks)} {rv wv : HbClock}
    {msgs : List AtomicMsgInterval} {h : DenseTime} {o : ConcThreadState}
    {mc ma : MoView} {hb hfa : HbClock} {mx : Bool}
    {l3 : LocalSlot} {i : Nat} {f t : DenseTime}
    (hO : o.scFenced = false) :
    tryConcStepV2 (onceProg ordRelease)
        (stB b cb ab cm cc (atomEx rv wv msgs h) o
          (fr1 4 0 (onLa l3)) mc ma hb hfa .active mx)
        ⟨tidOf b, .atomicSelect i f t true⟩ = none := by
  cases b with
  | false =>
    exact (on_cas_at false).trans
      (casFinish_none (casPrim_none_spur (fenced2 false rfl hO) rfl))
  | true =>
    exact (on_cas_at true).trans
      (casFinish_none (casPrim_none_spur (fenced2 true rfl hO) rfl))

/-- The publication `store(2, Release)` step of the thread at position
`b` is the continuation of the gated primitive. -/
theorem on_store_at (b : Bool) {cb ab : Nat} {cm : CallerMemory}
    {cc : List (Nat × MemoryCellClocks)} {e2 : AllocConcExtra}
    {o : ConcThreadState} {mc ma : MoView} {hb hfa : HbClock} {mx : Bool}
    {m : Nat} {f t : DenseTime} {sp : Bool} :
    tryConcStepV2 (onceProg ordRelease)
        (stB b cb ab cm cc e2 o (fr1 7 1 onLw) mc ma hb hfa
          .active mx)
        ⟨tidOf b, .atomicSelect m f t sp⟩ =
      storeFinish (tidOf b) (onceBody ordRelease)
        ⟨0, 7, 1, onLw, none, none,
          none⟩
        (stB b cb ab cm cc e2 o (fr1 7 1 onLw) mc ma hb hfa
          .active mx)
        (mkTh (tidOf b) (fr1 7 1 onLw) mc ma hb hfa .active mx)
        onLw [] ⟨8, []⟩ (some 8)
        (applyAtomicStoreGated (tidOf b) .release 2 0 1 f t [byteB 2]
          (stB b cb ab cm cc e2 o (fr1 7 1 onLw) mc ma hb hfa
          .active mx)
          (mkTh (tidOf b) (fr1 7 1 onLw) mc ma hb hfa .active mx)) :=
  match b with
  | false =>
    store_at (rest := []) rfl rfl rfl rfl onBB7 rfl rfl rfl rfl rfl rfl rfl
      rfl rfl rfl rfl rfl rfl rfl
  | true =>
    store_at (rest := []) rfl rfl rfl rfl onBB7 rfl rfl rfl rfl rfl rfl rfl
      rfl rfl rfl rfl rfl rfl rfl

theorem on_store_normal (b : Bool) {cb ab : Nat} {cm : CallerMemory}
    {cc : List (Nat × MemoryCellClocks)} {e2 : AllocConcExtra}
    {o : ConcThreadState} {mc ma : MoView} {hb hfa : HbClock} {mx : Bool} :
    tryConcStepV2 (onceProg ordRelease)
        (stB b cb ab cm cc e2 o (fr1 7 1 onLw) mc ma hb hfa
          .active mx)
        ⟨tidOf b, .stepNormal⟩ = none :=
  match b with
  | false =>
    store_at_normal (rest := [])
      (th := mkTh 0 (fr1 7 1 onLw) mc ma hb
        hfa .active mx) rfl rfl rfl rfl onBB7 rfl rfl rfl rfl rfl rfl rfl
      rfl rfl rfl
  | true =>
    store_at_normal (rest := [])
      (th := mkTh 1 (fr1 7 1 onLw) mc ma hb
        hfa .active mx) rfl rfl rfl rfl onBB7 rfl rfl rfl rfl rfl rfl rfl
      rfl rfl rfl

/-- The publication `store(2, Release)` at `(f, t]` above every pool
timestamp. -/
theorem on_store_some (b : Bool) {cb ab : Nat} {cm : CallerMemory}
    {cc : List (Nat × MemoryCellClocks)} {rv wv : HbClock}
    {msgs : List AtomicMsgInterval} {h : DenseTime} {o : ConcThreadState}
    {mc ma : MoView} {hb hfa : HbClock} {mx : Bool}
    {m : Nat} {f t : DenseTime} {sp : Bool} {h' : DenseTime}
    {mc' : MoView}
    (hO : o.scFenced = false)
    (hG : (!DenseTime.lt f t || !DenseTime.lt (moViewGet mc aW) t ||
      !disjointFromPool f t msgs) = false)
    (hMax : DenseTime.lt (maxPoolToTs msgs) t = true)
    (hH : DenseTime.max h t = h')
    (hMc : moViewSet mc aW t = mc') :
    tryConcStepV2 (onceProg ordRelease)
        (stB b cb ab cm cc (atomEx rv wv msgs h) o
          (fr1 7 1 onLw) mc ma hb hfa
          .active mx)
        ⟨tidOf b, .atomicSelect m f t sp⟩ =
      some (.step
        (stB b cb 2 cm cc
          (atomEx rv (hbSet wv (tidOf b) (hbGet hb (tidOf b)))
            (msgs ++ [mkMsg f t 2 mc' hb]) h') o
          (fr1 8 0 onLw) mc' ma
          (hbTick hb (tidOf b)) hfa .active (mx || true))) := by
  subst hH
  subst hMc
  cases b with
  | false =>
    exact (on_store_at false).trans
      (storeFinish_step (storePrim_some (fenced2 false rfl hO) hG hMax)
        rfl rfl rfl rfl)
  | true =>
    exact (on_store_at true).trans
      (storeFinish_step (storePrim_some (fenced2 true rfl hO) hG hMax)
        rfl rfl rfl rfl)

theorem on_store_none (b : Bool) {cb ab : Nat} {cm : CallerMemory}
    {cc : List (Nat × MemoryCellClocks)} {rv wv : HbClock}
    {msgs : List AtomicMsgInterval} {h : DenseTime} {o : ConcThreadState}
    {mc ma : MoView} {hb hfa : HbClock} {mx : Bool}
    {m : Nat} {f t : DenseTime} {sp : Bool}
    (hO : o.scFenced = false)
    (hG : (!DenseTime.lt f t || !DenseTime.lt (moViewGet mc aW) t ||
      !disjointFromPool f t msgs) = true) :
    tryConcStepV2 (onceProg ordRelease)
        (stB b cb ab cm cc (atomEx rv wv msgs h) o
          (fr1 7 1 onLw) mc ma hb hfa
          .active mx)
        ⟨tidOf b, .atomicSelect m f t sp⟩ = none := by
  cases b with
  | false =>
    exact (on_store_at false).trans
      (storeFinish_none (storePrim_none (fenced2 false rfl hO) rfl hG))
  | true =>
    exact (on_store_at true).trans
      (storeFinish_none (storePrim_none (fenced2 true rfl hO) rfl hG))

/-! ## 18. `AtomicOnceU64`: State Family and Invariant

Before a `compare_exchange` succeeds, a reachable state of the two-thread
once harness is `onPre i j` (a closed state). Afterwards it is
`onSt x xs ys P`: thread `tidOf x` (the initializer) is at `xs`, the other
thread is at `ys`, and `P` holds the symbolic timestamps of the lock
message `(tsA, tsR q]` and the publication message `(f2, tsR q2]`. -/

/-- Program point of a thread before any `compare_exchange` succeeds:
`a0` before its `load`, `a1` at the switch after loading `0`, `a2` at its
`compare_exchange`. -/
inductive OnA where
  | a0 | a1 | a2

/-- Program point of the initializer: `w1` discriminant, `w2` switch,
`w3` `UnsafeCell::get`, `w4` payload write, `w5` publication store, `w6`
return, `w7` finished. -/
inductive OnW where
  | w1 | w2 | w3 | w4 | w5 | w6 | w7

/-- Program point of a thread that loaded the published state: `r1`
switch, `r2` `UnsafeCell::get`, `r3` payload read, `r4` return, `r5`
finished. -/
inductive OnR where
  | r1 | r2 | r3 | r4 | r5

/-- Program point of a thread after a failed `compare_exchange`: `e1`
discriminant, `e2` switch, `e3` return, `e4` finished. -/
inductive OnE where
  | e1 | e2 | e3 | e4

/-- Program point of the thread that is not the initializer: `a i` as in
`OnA`; `b1` and `b2` after loading the lock message (`1`); `r j` after
loading the publication (`2`); `e v u j` after a failed
`compare_exchange`, where `v` says that the thread had loaded `1` (not
`0`) and `u` says that the `compare_exchange` read `2` (not `1`). -/
inductive OnY where
  | a (i : OnA)
  | b1
  | b2
  | r (j : OnR)
  | e (v u : Bool) (j : OnE)

/-- Symbolic parameters of a once state. -/
structure OnP where
  q : PosDyadic
  f2 : DenseTime
  q2 : PosDyadic
  cbx : Nat
  abx : Nat
  cby : Nat
  aby : Nat

/-- The thread has loaded the atomic word. -/
@[expose] def OnA.ld : OnA → Bool
  | .a0 => false
  | .a1 => true
  | .a2 => true

/-- The initializer has written the payload. -/
@[expose] def OnW.wr : OnW → Bool
  | .w1 => false
  | .w2 => false
  | .w3 => false
  | .w4 => false
  | .w5 => true
  | .w6 => true
  | .w7 => true

/-- The initializer has published. -/
@[expose] def OnW.pub : OnW → Bool
  | .w1 => false
  | .w2 => false
  | .w3 => false
  | .w4 => false
  | .w5 => false
  | .w6 => true
  | .w7 => true

/-- The thread has read the payload. -/
@[expose] def OnR.rd : OnR → Bool
  | .r1 => false
  | .r2 => false
  | .r3 => false
  | .r4 => true
  | .r5 => true

@[expose] noncomputable def onFrW : OnW → List FrameState
  | .w1 => fr1 5 0 (onLoc (imm (scU8 0)) unin unin (imm (casRes 0 0)) unin)
  | .w2 => fr1 5 1 onLd
  | .w3 => fr1 6 0 onLd
  | .w4 => fr1 7 0 onLw
  | .w5 => fr1 7 1 onLw
  | .w6 => fr1 8 0 onLw
  | .w7 => []

@[expose] def onCkW : OnW → Nat
  | .w1 => 4
  | .w2 => 5
  | .w3 => 6
  | .w4 => 7
  | .w5 => 8
  | .w6 => 9
  | .w7 => 10

@[expose] noncomputable def onStW (cb ab : Nat) : OnW → ConcThreadStatus
  | .w1 => .active
  | .w2 => .active
  | .w3 => .active
  | .w4 => .active
  | .w5 => .active
  | .w6 => .active
  | .w7 => .finished (retOut cb ab)

@[expose] noncomputable def onFrR : OnR → List FrameState
  | .r1 => fr1 1 0 (onLa (imm (scU8 2)))
  | .r2 => fr1 2 0 (onLa (imm (scU8 2)))
  | .r3 => fr1 3 0 (onLoc (imm (scU8 2)) (imm cellPtr) unin unin unin)
  | .r4 => fr1 3 1 onLr
  | .r5 => []

@[expose] def onCkR : OnR → Nat
  | .r1 => 2
  | .r2 => 3
  | .r3 => 4
  | .r4 => 5
  | .r5 => 6

@[expose] noncomputable def onStR (cb ab : Nat) : OnR → ConcThreadStatus
  | .r1 => .active
  | .r2 => .active
  | .r3 => .active
  | .r4 => .active
  | .r5 => .finished (retOut cb ab)

/-- The byte a thread loaded: `1` or `0`. -/
@[expose] def onVn (v : Bool) : Nat :=
  match v with
  | false => 0
  | true => 1

/-- The byte a failed `compare_exchange` read: `2` or `1`. -/
@[expose] def onUn (u : Bool) : Nat :=
  match u with
  | false => 1
  | true => 2

@[expose] noncomputable def onFrE (v u : Bool) : OnE → List FrameState
  | .e1 =>
    fr1 5 0
      (onLoc (imm (scU8 (onVn v))) unin unin (imm (casRes 1 (onUn u))) unin)
  | .e2 =>
    fr1 5 1
      (onLoc (imm (scU8 (onVn v))) unin unin (imm (casRes 1 (onUn u)))
        (imm (scIsz 1)))
  | .e3 =>
    fr1 9 0
      (onLoc (imm (scU8 (onVn v))) unin unin (imm (casRes 1 (onUn u)))
        (imm (scIsz 1)))
  | .e4 => []

@[expose] def onCkE : OnE → Nat
  | .e1 => 4
  | .e2 => 5
  | .e3 => 6
  | .e4 => 7

@[expose] noncomputable def onStE (cb ab : Nat) : OnE → ConcThreadStatus
  | .e1 => .active
  | .e2 => .active
  | .e3 => .active
  | .e4 => .finished (retOut cb ab)

/-- Thread state at position `b` before any `compare_exchange`
succeeds. -/
@[expose] noncomputable def onTA (b : Bool) : OnA → ConcThreadState
  | .a0 => mkTh (tidOf b) (fr1 0 0 onL0) [] [] (hbv b 1) [] .active false
  | .a1 =>
    mkTh (tidOf b) (fr1 1 0 (onLa (imm (scU8 0)))) (vw1 tsA) []
      (hbv b 2) [] .active true
  | .a2 =>
    mkTh (tidOf b) (fr1 4 0 (onLa (imm (scU8 0)))) (vw1 tsA) []
      (hbv b 3) [] .active true

/-- Thread state of the initializer. -/
@[expose] noncomputable def onTX (x : Bool) (xs : OnW) (P : OnP) :
    ConcThreadState :=
  mkTh (tidOf x) (onFrW xs)
    (match xs.pub with
     | false => vw2 (tsR P.q)
     | true => vw3 (tsR P.q2))
    [] (hbv x (onCkW xs)) [] (onStW P.cbx P.abx xs) true

/-- Thread state of the other thread. After loading the publication it
holds the release view and the release clock of the publication. -/
@[expose] noncomputable def onTY (x : Bool) (ys : OnY) (P : OnP) :
    ConcThreadState :=
  match ys with
  | .a i => onTA (!x) i
  | .b1 =>
    mkTh (tidOf (!x)) (fr1 1 0 (onLa (imm (scU8 1))))
      (vw1 (tsR P.q)) [] (hbv (!x) 2) [] .active true
  | .b2 =>
    mkTh (tidOf (!x)) (fr1 4 0 (onLa (imm (scU8 1))))
      (vw1 (tsR P.q)) [] (hbv (!x) 3) [] .active true
  | .r j =>
    mkTh (tidOf (!x)) (onFrR j) (vw4 (tsR P.q2)) (vw3 (tsR P.q2))
      (hbw x 8 (onCkR j)) (hbv x 8) (onStR P.cby P.aby j) true
  | .e v u j =>
    mkTh (tidOf (!x)) (onFrE v u j)
      (match u with
       | false => vw2 (tsR P.q)
       | true => vw2 (tsR P.q2))
      (match u with
       | false => []
       | true => vw3 (tsR P.q2))
      (hbv (!x) (onCkE j))
      (match u with
       | false => []
       | true => hbv x 8)
      (onStE P.cby P.aby j) true

@[expose] def onCb (xs : OnW) : Nat :=
  match xs.wr with
  | false => 0
  | true => 42

@[expose] def onAb (xs : OnW) : Nat :=
  match xs.pub with
  | false => 1
  | true => 2

/-- Non-atomic read clock of the payload: the other thread's read. -/
@[expose] def onRd (x : Bool) (ys : OnY) : HbClock :=
  match ys with
  | .a _ => []
  | .b1 => []
  | .b2 => []
  | .r j =>
    (match j.rd with
     | false => []
     | true => hbv (!x) 4)
  | .e _ _ _ => []

@[expose] noncomputable def onCc (x : Bool) (xs : OnW) (ys : OnY) :
    List (Nat × MemoryCellClocks) :=
  match xs.wr with
  | false => []
  | true => [(0, ⟨(tidOf x, 7), onRd x ys, none⟩)]

/-- Clock of the other thread's last atomic read. -/
@[expose] def onRy (ys : OnY) : Nat :=
  match ys with
  | .a i =>
    (match i.ld with
     | false => 0
     | true => 1)
  | .b1 => 1
  | .b2 => 1
  | .r _ => 1
  | .e _ _ _ => 3

@[expose] def onRv (x : Bool) (ys : OnY) : HbClock :=
  match x with
  | false =>
    (match onRy ys with
     | 0 => [3]
     | n + 1 => [3, n + 1])
  | true => [onRy ys, 3]

@[expose] def onWv (x : Bool) (xs : OnW) : HbClock :=
  hbv x
    (match xs.pub with
     | false => 3
     | true => 8)

@[expose] noncomputable def onMsgs (x : Bool) (xs : OnW) (P : OnP) :
    List AtomicMsgInterval :=
  seedMsg 0 :: mkMsg tsA (tsR P.q) 1 [] [] ::
    (match xs.pub with
     | false => []
     | true => [mkMsg P.f2 (tsR P.q2) 2 (vw3 (tsR P.q2)) (hbv x 8)])

@[expose] def onHw (xs : OnW) (P : OnP) : DenseTime :=
  match xs.pub with
  | false => tsR P.q
  | true => tsR P.q2

/-- The once state with the initializer at position `x` and program point
`xs`, the other thread at `ys`, and parameters `P`. -/
@[expose] noncomputable def onSt (x : Bool) (xs : OnW) (ys : OnY)
    (P : OnP) : ConcurrentState :=
  stE (onCb xs) (onAb xs) (syncCm 0) (onCc x xs ys)
    (atomEx (onRv x ys) (onWv x xs) (onMsgs x xs P) (onHw xs P))
    (pair x (onTX x xs P) (onTY x ys P))

/-- Shadow metadata of the word before any `compare_exchange`
succeeds. -/
@[expose] noncomputable def onE2 (i j : OnA) : AllocConcExtra :=
  match i.ld, j.ld with
  | false, false => atomEx0
  | true, false => atomEx [1] [] [seedMsg 0] tsA
  | false, true => atomEx [0, 1] [] [seedMsg 0] tsA
  | true, true => atomEx [1, 1] [] [seedMsg 0] tsA

/-- The once state before any `compare_exchange` succeeds, with thread
`0` at `i` and thread `1` at `j`. -/
@[expose] noncomputable def onPre (i j : OnA) : ConcurrentState :=
  stE 0 0 (syncCm 0) [] (onE2 i j) [onTA false i, onTA true j]

/-- Side conditions of `onSt x xs ys P`: the publication timestamp is
above the lock timestamp, and the other thread has read the publication
only after the initializer published. -/
@[expose] def OnOk (xs : OnW) (ys : OnY) (P : OnP) : Prop :=
  (xs.pub = true → PosDyadic.lt P.q P.q2 = true) ∧
    (match ys with
     | .a _ => True
     | .b1 => True
     | .b2 => True
     | .r _ => xs.pub = true
     | .e _ u _ => u = true → xs.pub = true)

/-- Invariant of the once harness. -/
@[expose] def OnInv (s : ConcurrentState) : Prop :=
  (∃ i j : OnA, s = onPre i j) ∨
    ∃ (x : Bool) (xs : OnW) (ys : OnY) (P : OnP),
      OnOk xs ys P ∧ s = onSt x xs ys P

theorem onTA_fen (b : Bool) (i : OnA) : (onTA b i).scFenced = false := by
  cases i <;> rfl

theorem onTY_fen (x : Bool) (ys : OnY) (P : OnP) :
    (onTY x ys P).scFenced = false := by
  cases ys with
  | a i => exact onTA_fen (!x) i
  | b1 => rfl
  | b2 => rfl
  | r j => rfl
  | e v u j => rfl

theorem onTX_fen (x : Bool) (xs : OnW) (P : OnP) :
    (onTX x xs P).scFenced = false := rfl

/-- The initial state of the once harness is `onPre .a0 .a0`. -/
theorem onceS0_eq : onceS0 ordRelease = onPre .a0 .a0 := rfl

@[expose] def onP0 (q : PosDyadic) : OnP := ⟨q, .bot, .mid, 0, 0, 0, 0⟩

/-! ## 19. `AtomicOnceU64`: Rows of the Invariant -/

theorem onHw_tsA (xs : OnW) (P : OnP) :
    DenseTime.max (onHw xs P) tsA = onHw xs P := by
  cases xs <;> rfl

theorem onHw_q (xs : OnW) (P : OnP)
    (h : xs.pub = true → PosDyadic.lt P.q P.q2 = true) :
    DenseTime.max (onHw xs P) (tsR P.q) = onHw xs P :=
  match xs, h with
  | .w1, _ => maxR_self P.q
  | .w2, _ => maxR_self P.q
  | .w3, _ => maxR_self P.q
  | .w4, _ => maxR_self P.q
  | .w5, _ => maxR_self P.q
  | .w6, h => maxR_of_gt (h rfl)
  | .w7, h => maxR_of_gt (h rfl)

/-- The publication `store` is enabled at `(tsR q, tsR (.right q)]`. -/
theorem on_guardX (q : PosDyadic) :
    (!DenseTime.lt (tsR q) (tsR (.right q)) ||
      !DenseTime.lt (moViewGet (vw2 (tsR q)) aW) (tsR (.right q)) ||
      !disjointFromPool (tsR q) (tsR (.right q))
        [seedMsg 0, mkMsg tsA (tsR q) 1 [] []]) = false :=
  or3_intro (posLt_right_self q)
    ((congrArg (fun z => DenseTime.lt z (tsR (.right q)))
      (vget2R q)).trans (posLt_right_self q))
    (disjointFromPool_cons rfl
      (disjointFromPool_cons (intervalsOverlap_after _ _ _)
        (disjointFromPool_nil _ _)))

/-- Row of the initializer at the publication `store`. Every enabled
choice writes a timestamp `tsR q'` above the thread's view `tsR a`. -/
theorem on_store_row (b : Bool) {cb ab : Nat} {cm : CallerMemory}
    {cc : List (Nat × MemoryCellClocks)} {rv wv : HbClock}
    {msgs : List AtomicMsgInterval} {h : DenseTime} {o : ConcThreadState}
    {mc ma : MoView} {hb hfa : HbClock} {mx : Bool} {a : PosDyadic}
    {Succ : ConcurrentState → Prop}
    (hO : o.scFenced = false)
    (hV : moViewGet mc aW = tsR a)
    (hEnG : (!DenseTime.lt (tsR a) (tsR (.right a)) ||
      !DenseTime.lt (moViewGet mc aW) (tsR (.right a)) ||
      !disjointFromPool (tsR a) (tsR (.right a)) msgs) = false)
    (hStep : ∀ (f : DenseTime) (q' : PosDyadic),
      PosDyadic.lt a q' = true →
      ∃ (h' : DenseTime) (mc' : MoView),
        DenseTime.lt (maxPoolToTs msgs) (tsR q') = true ∧
        DenseTime.max h (tsR q') = h' ∧
        moViewSet mc aW (tsR q') = mc' ∧
        Succ
          (stB b cb 2 cm cc
            (atomEx rv (hbSet wv (tidOf b) (hbGet hb (tidOf b)))
              (msgs ++ [mkMsg f (tsR q') 2 mc' hb]) h') o
            (fr1 8 0 onLw) mc' ma
            (hbTick hb (tidOf b)) hfa .active (mx || true))) :
    ThRow (onceProg ordRelease)
      (stB b cb ab cm cc (atomEx rv wv msgs h) o
        (fr1 7 1 onLw) mc ma hb hfa
        .active mx)
      (tidOf b) Succ :=
  ThRow.atomic (on_store_normal b)
    (fun m f t sp r hr =>
      match hG : (!DenseTime.lt f t ||
          !DenseTime.lt (moViewGet mc aW) t ||
          !disjointFromPool f t msgs) with
      | true => (none_ne_some hr (on_store_none b hO hG)).elim
      | false =>
        match ltR_inv a t
            ((congrArg (fun z => DenseTime.lt z t) hV).symm.trans
              (or3_false hG).2.1) with
        | ⟨q', ht, hlt⟩ => by
          subst ht
          exact
            match hStep f q' hlt with
            | ⟨_, _, hMax, hH, hMc, hS⟩ =>
              ⟨_, eq_step_of_try hr (on_store_some b hO hG hMax hH hMc),
                hS⟩)
    ⟨0, tsR a, tsR (.right a), false,
      match hStep (tsR a) (.right a) (posLt_right_self a) with
      | ⟨_, _, hMax, hH, hMc, _⟩ =>
        isSome_of_step (on_store_some b hO hEnG hMax hH hMc)⟩

/-- Row of a thread at its `compare_exchange` once the lock message is in
the pool: `h0` rules out the seeded message, reading the lock message
fails, and `hRest` covers every later message. -/
theorem on_cas_row (b : Bool) {cb ab : Nat} {cm : CallerMemory}
    {cc : List (Nat × MemoryCellClocks)} {rv wv : HbClock}
    {rest : List AtomicMsgInterval} {h : DenseTime} {o : ConcThreadState}
    {mc ma : MoView} {hb hfa : HbClock} {mx : Bool} {l3 : LocalSlot}
    {q : PosDyadic} {Succ : ConcurrentState → Prop}
    (hO : o.scFenced = false)
    (h0 : ∀ f t : DenseTime,
      tryConcStepV2 (onceProg ordRelease)
        (stB b cb ab cm cc
          (atomEx rv wv (seedMsg 0 :: mkMsg tsA (tsR q) 1 [] [] :: rest) h)
          o (fr1 4 0 (onLa l3)) mc ma hb hfa .active mx)
        ⟨tidOf b, .atomicSelect 0 f t false⟩ = none)
    (hFail : ∃ (h' : DenseTime) (mc' : MoView),
      DenseTime.le (moViewGet mc aW) (tsR q) = true ∧
      DenseTime.max h (tsR q) = h' ∧
      moViewSet mc aW (tsR q) = mc' ∧
      Succ
        (stB b cb ab cm cc
          (atomEx (hbSet rv (tidOf b) (hbGet hb (tidOf b))) wv
            (seedMsg 0 :: mkMsg tsA (tsR q) 1 [] [] :: rest) h') o
          (fr1 5 0 (onLoc l3 unin unin (imm (casRes 1 1)) unin)) mc'
          (moViewJoin ma []) (hbTick hb (tidOf b)) (hbJoin hfa []) .active
          (mx || true)))
    (hRest : ∀ (m : Nat) (f t : DenseTime)
      (r : StepResult ConcurrentState TerminalOut),
      tryConcStepV2 (onceProg ordRelease)
        (stB b cb ab cm cc
          (atomEx rv wv (seedMsg 0 :: mkMsg tsA (tsR q) 1 [] [] :: rest) h)
          o (fr1 4 0 (onLa l3)) mc ma hb hfa .active mx)
        ⟨tidOf b, .atomicSelect (m + 2) f t false⟩ = some r →
      ∃ s', r = .step s' ∧ Succ s') :
    ThRow (onceProg ordRelease)
      (stB b cb ab cm cc
        (atomEx rv wv (seedMsg 0 :: mkMsg tsA (tsR q) 1 [] [] :: rest) h) o
        (fr1 4 0 (onLa l3)) mc ma hb hfa .active mx)
      (tidOf b) Succ :=
  ThRow.atomic (on_cas_normal b)
    (fun m f t sp r =>
      match sp, m with
      | true, _ => fun hr =>
        (none_ne_some hr (on_cas_none_spur b hO)).elim
      | false, 0 => fun hr => (none_ne_some hr (h0 f t)).elim
      | false, 1 => fun hr =>
        match hFail with
        | ⟨_, _, hLe, hH, hMc, hS⟩ =>
          ⟨_, eq_step_of_try hr
            (on_cas_fail_1 b hO (mf := tsA) (mt := tsR q) (rel := [])
              (rhb := []) rfl hLe hH hMc rfl), hS⟩
      | false, m + 2 => fun hr => hRest m f t r hr)
    ⟨1, .bot, .bot, false,
      match hFail with
      | ⟨_, _, hLe, hH, hMc, _⟩ =>
        isSome_of_step
          (on_cas_fail_1 b hO (mf := tsA) (mt := tsR q) (rel := [])
            (rhb := []) rfl hLe hH hMc rfl)⟩

/-- Row of a thread at its `load` once the lock message is in the pool:
it reads the seeded message, the lock message, or a later message. -/
theorem on_load_row (b : Bool) {cb ab : Nat} {cm : CallerMemory}
    {cc : List (Nat × MemoryCellClocks)} {rv wv : HbClock}
    {rest : List AtomicMsgInterval} {h : DenseTime} {o : ConcThreadState}
    {hb hfa : HbClock} {mx : Bool} {q : PosDyadic}
    {Succ : ConcurrentState → Prop}
    (hO : o.scFenced = false)
    (h0 : ∃ h' : DenseTime, DenseTime.max h tsA = h' ∧
      Succ
        (stB b cb ab cm cc
          (atomEx (hbSet rv (tidOf b) (hbGet hb (tidOf b))) wv
            (seedMsg 0 :: mkMsg tsA (tsR q) 1 [] [] :: rest) h') o
          (fr1 1 0 (onLa (imm (scU8 0)))) (vw1 tsA) []
          (hbTick (hbJoin hb []) (tidOf b)) (hbJoin hfa []) .active
          (mx || true)))
    (h1 : ∃ h' : DenseTime, DenseTime.max h (tsR q) = h' ∧
      Succ
        (stB b cb ab cm cc
          (atomEx (hbSet rv (tidOf b) (hbGet hb (tidOf b))) wv
            (seedMsg 0 :: mkMsg tsA (tsR q) 1 [] [] :: rest) h') o
          (fr1 1 0 (onLa (imm (scU8 1)))) (vw1 (tsR q)) []
          (hbTick (hbJoin hb []) (tidOf b)) (hbJoin hfa []) .active
          (mx || true)))
    (hRest : ∀ (m : Nat) (f t : DenseTime) (sp : Bool)
      (r : StepResult ConcurrentState TerminalOut),
      tryConcStepV2 (onceProg ordRelease)
        (stB b cb ab cm cc
          (atomEx rv wv (seedMsg 0 :: mkMsg tsA (tsR q) 1 [] [] :: rest) h)
          o (fr1 0 0 onL0) [] [] hb hfa .active mx)
        ⟨tidOf b, .atomicSelect (m + 2) f t sp⟩ = some r →
      ∃ s', r = .step s' ∧ Succ s') :
    ThRow (onceProg ordRelease)
      (stB b cb ab cm cc
        (atomEx rv wv (seedMsg 0 :: mkMsg tsA (tsR q) 1 [] [] :: rest) h) o
        (fr1 0 0 onL0) [] [] hb hfa .active mx)
      (tidOf b) Succ :=
  ThRow.atomic (on_load_normal b)
    (fun m f t sp r =>
      match m with
      | 0 => fun hr =>
        match h0 with
        | ⟨_, hH, hS⟩ =>
          ⟨_, eq_step_of_try hr
            (on_load_0 b hO (mf := .bot) (mt := tsA) (rel := []) (rhb := [])
              rfl rfl hH rfl rfl), hS⟩
      | 1 => fun hr =>
        match h1 with
        | ⟨_, hH, hS⟩ =>
          ⟨_, eq_step_of_try hr
            (on_load_1 b hO (mf := tsA) (mt := tsR q) (rel := [])
              (rhb := []) rfl rfl hH rfl rfl), hS⟩
      | m + 2 => fun hr => hRest m f t sp r hr)
    ⟨0, .bot, .bot, false,
      match h0 with
      | ⟨_, hH, _⟩ =>
        isSome_of_step
          (on_load_0 b hO (mf := .bot) (mt := tsA) (rel := []) (rhb := [])
            rfl rfl hH rfl rfl)⟩

/-! ### Rows of the initializer -/

theorem on_rowX_w1 (x : Bool) (ys : OnY) (P : OnP)
    (hOk : OnOk .w1 ys P) :
    ThRow (onceProg ordRelease) (onSt x .w1 ys P) (tidOf x) OnInv :=
  match x with
  | false =>
    ThRow.na (on_p5ok false)
      (na_sel2 false (body := onceBody ordRelease) rfl onBB5 (.inl rfl))
      (.inr ⟨false, .w2, ys, P, hOk, rfl⟩)
  | true =>
    ThRow.na (on_p5ok true)
      (na_sel2 true (body := onceBody ordRelease) rfl onBB5 (.inl rfl))
      (.inr ⟨true, .w2, ys, P, hOk, rfl⟩)

theorem on_rowX_w2 (x : Bool) (ys : OnY) (P : OnP)
    (hOk : OnOk .w2 ys P) :
    ThRow (onceProg ordRelease) (onSt x .w2 ys P) (tidOf x) OnInv :=
  match x with
  | false =>
    ThRow.na (on_p5sok false)
      (na_sel2 false (body := onceBody ordRelease) rfl onBB5 naPoint_switch)
      (.inr ⟨false, .w3, ys, P, hOk, rfl⟩)
  | true =>
    ThRow.na (on_p5sok true)
      (na_sel2 true (body := onceBody ordRelease) rfl onBB5 naPoint_switch)
      (.inr ⟨true, .w3, ys, P, hOk, rfl⟩)

theorem on_rowX_w3 (x : Bool) (ys : OnY) (P : OnP)
    (hOk : OnOk .w3 ys P) :
    ThRow (onceProg ordRelease) (onSt x .w3 ys P) (tidOf x) OnInv :=
  match x with
  | false =>
    ThRow.na (on_p6 false)
      (na_sel2 false (body := onceBody ordRelease) rfl onBB6 naPoint_cellGet)
      (.inr ⟨false, .w4, ys, P, hOk, rfl⟩)
  | true =>
    ThRow.na (on_p6 true)
      (na_sel2 true (body := onceBody ordRelease) rfl onBB6 naPoint_cellGet)
      (.inr ⟨true, .w4, ys, P, hOk, rfl⟩)

/-- The initializer's payload write: the other thread has not read the
payload, because the state is not published. -/
theorem on_rowX_w4 (x : Bool) (ys : OnY) (P : OnP)
    (hOk : OnOk .w4 ys P) :
    ThRow (onceProg ordRelease) (onSt x .w4 ys P) (tidOf x) OnInv :=
  match x, ys, hOk with
  | false, .a i, hOk =>
    ThRow.na (on_p7 false rfl)
      (na_sel2 false (body := onceBody ordRelease) rfl onBB7 (.inl rfl))
      (.inr ⟨false, .w5, .a i, P, hOk, rfl⟩)
  | false, .b1, hOk =>
    ThRow.na (on_p7 false rfl)
      (na_sel2 false (body := onceBody ordRelease) rfl onBB7 (.inl rfl))
      (.inr ⟨false, .w5, .b1, P, hOk, rfl⟩)
  | false, .b2, hOk =>
    ThRow.na (on_p7 false rfl)
      (na_sel2 false (body := onceBody ordRelease) rfl onBB7 (.inl rfl))
      (.inr ⟨false, .w5, .b2, P, hOk, rfl⟩)
  | false, .e v u j, hOk =>
    ThRow.na (on_p7 false rfl)
      (na_sel2 false (body := onceBody ordRelease) rfl onBB7 (.inl rfl))
      (.inr ⟨false, .w5, .e v u j, P, hOk, rfl⟩)
  | false, .r _, hOk => nomatch hOk.2
  | true, .a i, hOk =>
    ThRow.na (on_p7 true rfl)
      (na_sel2 true (body := onceBody ordRelease) rfl onBB7 (.inl rfl))
      (.inr ⟨true, .w5, .a i, P, hOk, rfl⟩)
  | true, .b1, hOk =>
    ThRow.na (on_p7 true rfl)
      (na_sel2 true (body := onceBody ordRelease) rfl onBB7 (.inl rfl))
      (.inr ⟨true, .w5, .b1, P, hOk, rfl⟩)
  | true, .b2, hOk =>
    ThRow.na (on_p7 true rfl)
      (na_sel2 true (body := onceBody ordRelease) rfl onBB7 (.inl rfl))
      (.inr ⟨true, .w5, .b2, P, hOk, rfl⟩)
  | true, .e v u j, hOk =>
    ThRow.na (on_p7 true rfl)
      (na_sel2 true (body := onceBody ordRelease) rfl onBB7 (.inl rfl))
      (.inr ⟨true, .w5, .e v u j, P, hOk, rfl⟩)
  | true, .r _, hOk => nomatch hOk.2

/-- The publication: every enabled choice writes a timestamp `tsR q'`
above the lock timestamp. -/
theorem on_rowX_w5 (x : Bool) (ys : OnY) (P : OnP)
    (hOk : OnOk .w5 ys P) :
    ThRow (onceProg ordRelease) (onSt x .w5 ys P) (tidOf x) OnInv :=
  match x, ys, hOk with
  | false, .a i, _ =>
    on_store_row false (onTY_fen false (.a i) P) (vget2R P.q) (on_guardX P.q)
      (fun f q' hlt =>
        ⟨tsR q', vw3 (tsR q'), hlt, maxR_of_lt hlt,
          vset2 (maxR_of_lt hlt) (maxR_of_lt hlt),
          .inr ⟨false, .w6, .a i, { P with f2 := f, q2 := q' },
            ⟨fun _ => hlt, True.intro⟩, rfl⟩⟩)
  | false, .b1, _ =>
    on_store_row false (onTY_fen false (.b1) P) (vget2R P.q) (on_guardX P.q)
      (fun f q' hlt =>
        ⟨tsR q', vw3 (tsR q'), hlt, maxR_of_lt hlt,
          vset2 (maxR_of_lt hlt) (maxR_of_lt hlt),
          .inr ⟨false, .w6, .b1, { P with f2 := f, q2 := q' },
            ⟨fun _ => hlt, True.intro⟩, rfl⟩⟩)
  | false, .b2, _ =>
    on_store_row false (onTY_fen false (.b2) P) (vget2R P.q) (on_guardX P.q)
      (fun f q' hlt =>
        ⟨tsR q', vw3 (tsR q'), hlt, maxR_of_lt hlt,
          vset2 (maxR_of_lt hlt) (maxR_of_lt hlt),
          .inr ⟨false, .w6, .b2, { P with f2 := f, q2 := q' },
            ⟨fun _ => hlt, True.intro⟩, rfl⟩⟩)
  | false, .e v false j, _ =>
    on_store_row false (onTY_fen false (.e v false j) P) (vget2R P.q)
      (on_guardX P.q)
      (fun f q' hlt =>
        ⟨tsR q', vw3 (tsR q'), hlt, maxR_of_lt hlt,
          vset2 (maxR_of_lt hlt) (maxR_of_lt hlt),
          .inr ⟨false, .w6, .e v false j, { P with f2 := f, q2 := q' },
            ⟨fun _ => hlt, fun h => nomatch h⟩, rfl⟩⟩)
  | false, .r _, hOk => nomatch hOk.2
  | false, .e _ true _, hOk => nomatch hOk.2 rfl
  | true, .a i, _ =>
    on_store_row true (onTY_fen true (.a i) P) (vget2R P.q) (on_guardX P.q)
      (fun f q' hlt =>
        ⟨tsR q', vw3 (tsR q'), hlt, maxR_of_lt hlt,
          vset2 (maxR_of_lt hlt) (maxR_of_lt hlt),
          .inr ⟨true, .w6, .a i, { P with f2 := f, q2 := q' },
            ⟨fun _ => hlt, True.intro⟩, rfl⟩⟩)
  | true, .b1, _ =>
    on_store_row true (onTY_fen true (.b1) P) (vget2R P.q) (on_guardX P.q)
      (fun f q' hlt =>
        ⟨tsR q', vw3 (tsR q'), hlt, maxR_of_lt hlt,
          vset2 (maxR_of_lt hlt) (maxR_of_lt hlt),
          .inr ⟨true, .w6, .b1, { P with f2 := f, q2 := q' },
            ⟨fun _ => hlt, True.intro⟩, rfl⟩⟩)
  | true, .b2, _ =>
    on_store_row true (onTY_fen true (.b2) P) (vget2R P.q) (on_guardX P.q)
      (fun f q' hlt =>
        ⟨tsR q', vw3 (tsR q'), hlt, maxR_of_lt hlt,
          vset2 (maxR_of_lt hlt) (maxR_of_lt hlt),
          .inr ⟨true, .w6, .b2, { P with f2 := f, q2 := q' },
            ⟨fun _ => hlt, True.intro⟩, rfl⟩⟩)
  | true, .e v false j, _ =>
    on_store_row true (onTY_fen true (.e v false j) P) (vget2R P.q)
      (on_guardX P.q)
      (fun f q' hlt =>
        ⟨tsR q', vw3 (tsR q'), hlt, maxR_of_lt hlt,
          vset2 (maxR_of_lt hlt) (maxR_of_lt hlt),
          .inr ⟨true, .w6, .e v false j, { P with f2 := f, q2 := q' },
            ⟨fun _ => hlt, fun h => nomatch h⟩, rfl⟩⟩)
  | true, .r _, hOk => nomatch hOk.2
  | true, .e _ true _, hOk => nomatch hOk.2 rfl

theorem on_rowX_w6 (x : Bool) (ys : OnY) (P : OnP)
    (hOk : OnOk .w6 ys P) :
    ThRow (onceProg ordRelease) (onSt x .w6 ys P) (tidOf x) OnInv :=
  match x with
  | false =>
    ThRow.na (on_p8 false)
      (na_sel2 false (body := onceBody ordRelease) rfl onBB8 naPoint_return)
      (.inr ⟨false, .w7, ys,
        { P with cbx := onCb .w6, abx := onAb .w6 }, hOk, rfl⟩)
  | true =>
    ThRow.na (on_p8 true)
      (na_sel2 true (body := onceBody ordRelease) rfl onBB8 naPoint_return)
      (.inr ⟨true, .w7, ys,
        { P with cbx := onCb .w6, abx := onAb .w6 }, hOk, rfl⟩)

theorem on_rowX_w7 (x : Bool) (ys : OnY) (P : OnP) :
    ThRow (onceProg ordRelease) (onSt x .w7 ys P) (tidOf x) OnInv :=
  ThRow.done (fin2 x _) (fun _ _ _ _ => fin2 x _) (fin2_inactive x)

theorem on_rowX (x : Bool) (xs : OnW) (ys : OnY) (P : OnP)
    (hOk : OnOk xs ys P) :
    ThRow (onceProg ordRelease) (onSt x xs ys P) (tidOf x) OnInv :=
  match xs, hOk with
  | .w1, hOk => on_rowX_w1 x ys P hOk
  | .w2, hOk => on_rowX_w2 x ys P hOk
  | .w3, hOk => on_rowX_w3 x ys P hOk
  | .w4, hOk => on_rowX_w4 x ys P hOk
  | .w5, hOk => on_rowX_w5 x ys P hOk
  | .w6, hOk => on_rowX_w6 x ys P hOk
  | .w7, _ => on_rowX_w7 x ys P

/-! ### Rows of the other thread -/

/-- The other thread's `load`: it reads the seeded message, the lock
message, or the publication. -/
theorem on_rowY_a0 (x : Bool) (xs : OnW) (P : OnP)
    (hOk : OnOk xs (.a .a0) P) :
    ThRow (onceProg ordRelease) (onSt x xs (.a .a0) P) (tidOf (!x)) OnInv :=
  match x, xs, hOk with
  | false, .w1, hOk =>
    on_load_row true (onTX_fen false .w1 P)
      ⟨_, onHw_tsA .w1 P, .inr ⟨false, .w1, .a .a1, P, hOk, rfl⟩⟩
      ⟨_, onHw_q .w1 P hOk.1, .inr ⟨false, .w1, .b1, P, hOk, rfl⟩⟩
      (fun _ _ _ _ _ hr =>
        (none_ne_some hr
            (on_load_none_idx true (onTX_fen false .w1 P) rfl)).elim)
  | false, .w2, hOk =>
    on_load_row true (onTX_fen false .w2 P)
      ⟨_, onHw_tsA .w2 P, .inr ⟨false, .w2, .a .a1, P, hOk, rfl⟩⟩
      ⟨_, onHw_q .w2 P hOk.1, .inr ⟨false, .w2, .b1, P, hOk, rfl⟩⟩
      (fun _ _ _ _ _ hr =>
        (none_ne_some hr
            (on_load_none_idx true (onTX_fen false .w2 P) rfl)).elim)
  | false, .w3, hOk =>
    on_load_row true (onTX_fen false .w3 P)
      ⟨_, onHw_tsA .w3 P, .inr ⟨false, .w3, .a .a1, P, hOk, rfl⟩⟩
      ⟨_, onHw_q .w3 P hOk.1, .inr ⟨false, .w3, .b1, P, hOk, rfl⟩⟩
      (fun _ _ _ _ _ hr =>
        (none_ne_some hr
            (on_load_none_idx true (onTX_fen false .w3 P) rfl)).elim)
  | false, .w4, hOk =>
    on_load_row true (onTX_fen false .w4 P)
      ⟨_, onHw_tsA .w4 P, .inr ⟨false, .w4, .a .a1, P, hOk, rfl⟩⟩
      ⟨_, onHw_q .w4 P hOk.1, .inr ⟨false, .w4, .b1, P, hOk, rfl⟩⟩
      (fun _ _ _ _ _ hr =>
        (none_ne_some hr
            (on_load_none_idx true (onTX_fen false .w4 P) rfl)).elim)
  | false, .w5, hOk =>
    on_load_row true (onTX_fen false .w5 P)
      ⟨_, onHw_tsA .w5 P, .inr ⟨false, .w5, .a .a1, P, hOk, rfl⟩⟩
      ⟨_, onHw_q .w5 P hOk.1, .inr ⟨false, .w5, .b1, P, hOk, rfl⟩⟩
      (fun _ _ _ _ _ hr =>
        (none_ne_some hr
            (on_load_none_idx true (onTX_fen false .w5 P) rfl)).elim)
  | false, .w6, hOk =>
    on_load_row true (onTX_fen false .w6 P)
      ⟨_, onHw_tsA .w6 P, .inr ⟨false, .w6, .a .a1, P, hOk, rfl⟩⟩
      ⟨_, onHw_q .w6 P hOk.1, .inr ⟨false, .w6, .b1, P, hOk, rfl⟩⟩
      (fun m _ _ _ _ =>
        match m with
        | 0 => fun hr =>
          ⟨_, eq_step_of_try hr
            (on_load_2 true (onTX_fen false .w6 P) (mf := P.f2)
              (mt := tsR P.q2) (rel := vw3 (tsR P.q2)) (rhb := hbv false 8)
              rfl rfl (maxR_self P.q2)
              (vset3 (maxR_self P.q2) (maxR_self P.q2) (maxR_self P.q2))
              rfl),
            .inr ⟨false, .w6, .r .r1, P, ⟨hOk.1, rfl⟩, rfl⟩⟩
        | _ + 1 => fun hr =>
          (none_ne_some hr
            (on_load_none_idx true (onTX_fen false .w6 P) rfl)).elim)
  | false, .w7, hOk =>
    on_load_row true (onTX_fen false .w7 P)
      ⟨_, onHw_tsA .w7 P, .inr ⟨false, .w7, .a .a1, P, hOk, rfl⟩⟩
      ⟨_, onHw_q .w7 P hOk.1, .inr ⟨false, .w7, .b1, P, hOk, rfl⟩⟩
      (fun m _ _ _ _ =>
        match m with
        | 0 => fun hr =>
          ⟨_, eq_step_of_try hr
            (on_load_2 true (onTX_fen false .w7 P) (mf := P.f2)
              (mt := tsR P.q2) (rel := vw3 (tsR P.q2)) (rhb := hbv false 8)
              rfl rfl (maxR_self P.q2)
              (vset3 (maxR_self P.q2) (maxR_self P.q2) (maxR_self P.q2))
              rfl),
            .inr ⟨false, .w7, .r .r1, P, ⟨hOk.1, rfl⟩, rfl⟩⟩
        | _ + 1 => fun hr =>
          (none_ne_some hr
            (on_load_none_idx true (onTX_fen false .w7 P) rfl)).elim)
  | true, .w1, hOk =>
    on_load_row false (onTX_fen true .w1 P)
      ⟨_, onHw_tsA .w1 P, .inr ⟨true, .w1, .a .a1, P, hOk, rfl⟩⟩
      ⟨_, onHw_q .w1 P hOk.1, .inr ⟨true, .w1, .b1, P, hOk, rfl⟩⟩
      (fun _ _ _ _ _ hr =>
        (none_ne_some hr
            (on_load_none_idx false (onTX_fen true .w1 P) rfl)).elim)
  | true, .w2, hOk =>
    on_load_row false (onTX_fen true .w2 P)
      ⟨_, onHw_tsA .w2 P, .inr ⟨true, .w2, .a .a1, P, hOk, rfl⟩⟩
      ⟨_, onHw_q .w2 P hOk.1, .inr ⟨true, .w2, .b1, P, hOk, rfl⟩⟩
      (fun _ _ _ _ _ hr =>
        (none_ne_some hr
            (on_load_none_idx false (onTX_fen true .w2 P) rfl)).elim)
  | true, .w3, hOk =>
    on_load_row false (onTX_fen true .w3 P)
      ⟨_, onHw_tsA .w3 P, .inr ⟨true, .w3, .a .a1, P, hOk, rfl⟩⟩
      ⟨_, onHw_q .w3 P hOk.1, .inr ⟨true, .w3, .b1, P, hOk, rfl⟩⟩
      (fun _ _ _ _ _ hr =>
        (none_ne_some hr
            (on_load_none_idx false (onTX_fen true .w3 P) rfl)).elim)
  | true, .w4, hOk =>
    on_load_row false (onTX_fen true .w4 P)
      ⟨_, onHw_tsA .w4 P, .inr ⟨true, .w4, .a .a1, P, hOk, rfl⟩⟩
      ⟨_, onHw_q .w4 P hOk.1, .inr ⟨true, .w4, .b1, P, hOk, rfl⟩⟩
      (fun _ _ _ _ _ hr =>
        (none_ne_some hr
            (on_load_none_idx false (onTX_fen true .w4 P) rfl)).elim)
  | true, .w5, hOk =>
    on_load_row false (onTX_fen true .w5 P)
      ⟨_, onHw_tsA .w5 P, .inr ⟨true, .w5, .a .a1, P, hOk, rfl⟩⟩
      ⟨_, onHw_q .w5 P hOk.1, .inr ⟨true, .w5, .b1, P, hOk, rfl⟩⟩
      (fun _ _ _ _ _ hr =>
        (none_ne_some hr
            (on_load_none_idx false (onTX_fen true .w5 P) rfl)).elim)
  | true, .w6, hOk =>
    on_load_row false (onTX_fen true .w6 P)
      ⟨_, onHw_tsA .w6 P, .inr ⟨true, .w6, .a .a1, P, hOk, rfl⟩⟩
      ⟨_, onHw_q .w6 P hOk.1, .inr ⟨true, .w6, .b1, P, hOk, rfl⟩⟩
      (fun m _ _ _ _ =>
        match m with
        | 0 => fun hr =>
          ⟨_, eq_step_of_try hr
            (on_load_2 false (onTX_fen true .w6 P) (mf := P.f2)
              (mt := tsR P.q2) (rel := vw3 (tsR P.q2)) (rhb := hbv true 8)
              rfl rfl (maxR_self P.q2)
              (vset3 (maxR_self P.q2) (maxR_self P.q2) (maxR_self P.q2))
              rfl),
            .inr ⟨true, .w6, .r .r1, P, ⟨hOk.1, rfl⟩, rfl⟩⟩
        | _ + 1 => fun hr =>
          (none_ne_some hr
            (on_load_none_idx false (onTX_fen true .w6 P) rfl)).elim)
  | true, .w7, hOk =>
    on_load_row false (onTX_fen true .w7 P)
      ⟨_, onHw_tsA .w7 P, .inr ⟨true, .w7, .a .a1, P, hOk, rfl⟩⟩
      ⟨_, onHw_q .w7 P hOk.1, .inr ⟨true, .w7, .b1, P, hOk, rfl⟩⟩
      (fun m _ _ _ _ =>
        match m with
        | 0 => fun hr =>
          ⟨_, eq_step_of_try hr
            (on_load_2 false (onTX_fen true .w7 P) (mf := P.f2)
              (mt := tsR P.q2) (rel := vw3 (tsR P.q2)) (rhb := hbv true 8)
              rfl rfl (maxR_self P.q2)
              (vset3 (maxR_self P.q2) (maxR_self P.q2) (maxR_self P.q2))
              rfl),
            .inr ⟨true, .w7, .r .r1, P, ⟨hOk.1, rfl⟩, rfl⟩⟩
        | _ + 1 => fun hr =>
          (none_ne_some hr
            (on_load_none_idx false (onTX_fen true .w7 P) rfl)).elim)

theorem on_rowY_a1 (x : Bool) (xs : OnW) (P : OnP)
    (hOk : OnOk xs (.a .a1) P) :
    ThRow (onceProg ordRelease) (onSt x xs (.a .a1) P) (tidOf (!x)) OnInv :=
  match x with
  | false =>
    ThRow.na (on_p1_0 true)
      (na_sel2 true (body := onceBody ordRelease) rfl onBB1 naPoint_switch)
      (.inr ⟨false, xs, .a .a2, P, hOk, rfl⟩)
  | true =>
    ThRow.na (on_p1_0 false)
      (na_sel2 false (body := onceBody ordRelease) rfl onBB1 naPoint_switch)
      (.inr ⟨true, xs, .a .a2, P, hOk, rfl⟩)

/-- The `compare_exchange` of a thread that loaded `0`: the seeded
message cannot be taken, and the lock message or the publication makes
it fail. -/
theorem on_rowY_a2 (x : Bool) (xs : OnW) (P : OnP)
    (hOk : OnOk xs (.a .a2) P) :
    ThRow (onceProg ordRelease) (onSt x xs (.a .a2) P) (tidOf (!x)) OnInv :=
  match x, xs, hOk with
  | false, .w1, hOk =>
    on_cas_row true (onTX_fen false .w1 P)
      (fun _ t =>
        on_cas_blocked true (onTX_fen false .w1 P) (mf := .bot) (mt := tsA)
          (rel := []) (rhb := []) rfl rfl (lk_guard0 P.q _ t))
      ⟨_, _, rfl, onHw_q .w1 P hOk.1, rfl,
        .inr ⟨false, .w1, .e false false .e1, P,
          ⟨hOk.1, fun h => nomatch h⟩, rfl⟩⟩
      (fun _ _ _ _ hr =>
        (none_ne_some hr
            (on_cas_none_idx true (onTX_fen false .w1 P) rfl)).elim)
  | false, .w2, hOk =>
    on_cas_row true (onTX_fen false .w2 P)
      (fun _ t =>
        on_cas_blocked true (onTX_fen false .w2 P) (mf := .bot) (mt := tsA)
          (rel := []) (rhb := []) rfl rfl (lk_guard0 P.q _ t))
      ⟨_, _, rfl, onHw_q .w2 P hOk.1, rfl,
        .inr ⟨false, .w2, .e false false .e1, P,
          ⟨hOk.1, fun h => nomatch h⟩, rfl⟩⟩
      (fun _ _ _ _ hr =>
        (none_ne_some hr
            (on_cas_none_idx true (onTX_fen false .w2 P) rfl)).elim)
  | false, .w3, hOk =>
    on_cas_row true (onTX_fen false .w3 P)
      (fun _ t =>
        on_cas_blocked true (onTX_fen false .w3 P) (mf := .bot) (mt := tsA)
          (rel := []) (rhb := []) rfl rfl (lk_guard0 P.q _ t))
      ⟨_, _, rfl, onHw_q .w3 P hOk.1, rfl,
        .inr ⟨false, .w3, .e false false .e1, P,
          ⟨hOk.1, fun h => nomatch h⟩, rfl⟩⟩
      (fun _ _ _ _ hr =>
        (none_ne_some hr
            (on_cas_none_idx true (onTX_fen false .w3 P) rfl)).elim)
  | false, .w4, hOk =>
    on_cas_row true (onTX_fen false .w4 P)
      (fun _ t =>
        on_cas_blocked true (onTX_fen false .w4 P) (mf := .bot) (mt := tsA)
          (rel := []) (rhb := []) rfl rfl (lk_guard0 P.q _ t))
      ⟨_, _, rfl, onHw_q .w4 P hOk.1, rfl,
        .inr ⟨false, .w4, .e false false .e1, P,
          ⟨hOk.1, fun h => nomatch h⟩, rfl⟩⟩
      (fun _ _ _ _ hr =>
        (none_ne_some hr
            (on_cas_none_idx true (onTX_fen false .w4 P) rfl)).elim)
  | false, .w5, hOk =>
    on_cas_row true (onTX_fen false .w5 P)
      (fun _ t =>
        on_cas_blocked true (onTX_fen false .w5 P) (mf := .bot) (mt := tsA)
          (rel := []) (rhb := []) rfl rfl (lk_guard0 P.q _ t))
      ⟨_, _, rfl, onHw_q .w5 P hOk.1, rfl,
        .inr ⟨false, .w5, .e false false .e1, P,
          ⟨hOk.1, fun h => nomatch h⟩, rfl⟩⟩
      (fun _ _ _ _ hr =>
        (none_ne_some hr
            (on_cas_none_idx true (onTX_fen false .w5 P) rfl)).elim)
  | false, .w6, hOk =>
    on_cas_row true (onTX_fen false .w6 P)
      (fun _ t =>
        on_cas_blocked true (onTX_fen false .w6 P) (mf := .bot) (mt := tsA)
          (rel := []) (rhb := []) rfl rfl (lk_guard0 P.q _ t))
      ⟨_, _, rfl, onHw_q .w6 P hOk.1, rfl,
        .inr ⟨false, .w6, .e false false .e1, P,
          ⟨hOk.1, fun h => nomatch h⟩, rfl⟩⟩
      (fun m _ _ _ =>
        match m with
        | 0 => fun hr =>
          ⟨_, eq_step_of_try hr
            (on_cas_fail_2 true (onTX_fen false .w6 P) (mf := P.f2)
              (mt := tsR P.q2) (rel := vw3 (tsR P.q2)) (rhb := hbv false 8)
              rfl rfl (maxR_self P.q2) rfl rfl),
            .inr ⟨false, .w6, .e false true .e1, P,
              ⟨hOk.1, fun _ => rfl⟩, rfl⟩⟩
        | _ + 1 => fun hr =>
          (none_ne_some hr
            (on_cas_none_idx true (onTX_fen false .w6 P) rfl)).elim)
  | false, .w7, hOk =>
    on_cas_row true (onTX_fen false .w7 P)
      (fun _ t =>
        on_cas_blocked true (onTX_fen false .w7 P) (mf := .bot) (mt := tsA)
          (rel := []) (rhb := []) rfl rfl (lk_guard0 P.q _ t))
      ⟨_, _, rfl, onHw_q .w7 P hOk.1, rfl,
        .inr ⟨false, .w7, .e false false .e1, P,
          ⟨hOk.1, fun h => nomatch h⟩, rfl⟩⟩
      (fun m _ _ _ =>
        match m with
        | 0 => fun hr =>
          ⟨_, eq_step_of_try hr
            (on_cas_fail_2 true (onTX_fen false .w7 P) (mf := P.f2)
              (mt := tsR P.q2) (rel := vw3 (tsR P.q2)) (rhb := hbv false 8)
              rfl rfl (maxR_self P.q2) rfl rfl),
            .inr ⟨false, .w7, .e false true .e1, P,
              ⟨hOk.1, fun _ => rfl⟩, rfl⟩⟩
        | _ + 1 => fun hr =>
          (none_ne_some hr
            (on_cas_none_idx true (onTX_fen false .w7 P) rfl)).elim)
  | true, .w1, hOk =>
    on_cas_row false (onTX_fen true .w1 P)
      (fun _ t =>
        on_cas_blocked false (onTX_fen true .w1 P) (mf := .bot) (mt := tsA)
          (rel := []) (rhb := []) rfl rfl (lk_guard0 P.q _ t))
      ⟨_, _, rfl, onHw_q .w1 P hOk.1, rfl,
        .inr ⟨true, .w1, .e false false .e1, P,
          ⟨hOk.1, fun h => nomatch h⟩, rfl⟩⟩
      (fun _ _ _ _ hr =>
        (none_ne_some hr
            (on_cas_none_idx false (onTX_fen true .w1 P) rfl)).elim)
  | true, .w2, hOk =>
    on_cas_row false (onTX_fen true .w2 P)
      (fun _ t =>
        on_cas_blocked false (onTX_fen true .w2 P) (mf := .bot) (mt := tsA)
          (rel := []) (rhb := []) rfl rfl (lk_guard0 P.q _ t))
      ⟨_, _, rfl, onHw_q .w2 P hOk.1, rfl,
        .inr ⟨true, .w2, .e false false .e1, P,
          ⟨hOk.1, fun h => nomatch h⟩, rfl⟩⟩
      (fun _ _ _ _ hr =>
        (none_ne_some hr
            (on_cas_none_idx false (onTX_fen true .w2 P) rfl)).elim)
  | true, .w3, hOk =>
    on_cas_row false (onTX_fen true .w3 P)
      (fun _ t =>
        on_cas_blocked false (onTX_fen true .w3 P) (mf := .bot) (mt := tsA)
          (rel := []) (rhb := []) rfl rfl (lk_guard0 P.q _ t))
      ⟨_, _, rfl, onHw_q .w3 P hOk.1, rfl,
        .inr ⟨true, .w3, .e false false .e1, P,
          ⟨hOk.1, fun h => nomatch h⟩, rfl⟩⟩
      (fun _ _ _ _ hr =>
        (none_ne_some hr
            (on_cas_none_idx false (onTX_fen true .w3 P) rfl)).elim)
  | true, .w4, hOk =>
    on_cas_row false (onTX_fen true .w4 P)
      (fun _ t =>
        on_cas_blocked false (onTX_fen true .w4 P) (mf := .bot) (mt := tsA)
          (rel := []) (rhb := []) rfl rfl (lk_guard0 P.q _ t))
      ⟨_, _, rfl, onHw_q .w4 P hOk.1, rfl,
        .inr ⟨true, .w4, .e false false .e1, P,
          ⟨hOk.1, fun h => nomatch h⟩, rfl⟩⟩
      (fun _ _ _ _ hr =>
        (none_ne_some hr
            (on_cas_none_idx false (onTX_fen true .w4 P) rfl)).elim)
  | true, .w5, hOk =>
    on_cas_row false (onTX_fen true .w5 P)
      (fun _ t =>
        on_cas_blocked false (onTX_fen true .w5 P) (mf := .bot) (mt := tsA)
          (rel := []) (rhb := []) rfl rfl (lk_guard0 P.q _ t))
      ⟨_, _, rfl, onHw_q .w5 P hOk.1, rfl,
        .inr ⟨true, .w5, .e false false .e1, P,
          ⟨hOk.1, fun h => nomatch h⟩, rfl⟩⟩
      (fun _ _ _ _ hr =>
        (none_ne_some hr
            (on_cas_none_idx false (onTX_fen true .w5 P) rfl)).elim)
  | true, .w6, hOk =>
    on_cas_row false (onTX_fen true .w6 P)
      (fun _ t =>
        on_cas_blocked false (onTX_fen true .w6 P) (mf := .bot) (mt := tsA)
          (rel := []) (rhb := []) rfl rfl (lk_guard0 P.q _ t))
      ⟨_, _, rfl, onHw_q .w6 P hOk.1, rfl,
        .inr ⟨true, .w6, .e false false .e1, P,
          ⟨hOk.1, fun h => nomatch h⟩, rfl⟩⟩
      (fun m _ _ _ =>
        match m with
        | 0 => fun hr =>
          ⟨_, eq_step_of_try hr
            (on_cas_fail_2 false (onTX_fen true .w6 P) (mf := P.f2)
              (mt := tsR P.q2) (rel := vw3 (tsR P.q2)) (rhb := hbv true 8)
              rfl rfl (maxR_self P.q2) rfl rfl),
            .inr ⟨true, .w6, .e false true .e1, P,
              ⟨hOk.1, fun _ => rfl⟩, rfl⟩⟩
        | _ + 1 => fun hr =>
          (none_ne_some hr
            (on_cas_none_idx false (onTX_fen true .w6 P) rfl)).elim)
  | true, .w7, hOk =>
    on_cas_row false (onTX_fen true .w7 P)
      (fun _ t =>
        on_cas_blocked false (onTX_fen true .w7 P) (mf := .bot) (mt := tsA)
          (rel := []) (rhb := []) rfl rfl (lk_guard0 P.q _ t))
      ⟨_, _, rfl, onHw_q .w7 P hOk.1, rfl,
        .inr ⟨true, .w7, .e false false .e1, P,
          ⟨hOk.1, fun h => nomatch h⟩, rfl⟩⟩
      (fun m _ _ _ =>
        match m with
        | 0 => fun hr =>
          ⟨_, eq_step_of_try hr
            (on_cas_fail_2 false (onTX_fen true .w7 P) (mf := P.f2)
              (mt := tsR P.q2) (rel := vw3 (tsR P.q2)) (rhb := hbv true 8)
              rfl rfl (maxR_self P.q2) rfl rfl),
            .inr ⟨true, .w7, .e false true .e1, P,
              ⟨hOk.1, fun _ => rfl⟩, rfl⟩⟩
        | _ + 1 => fun hr =>
          (none_ne_some hr
            (on_cas_none_idx false (onTX_fen true .w7 P) rfl)).elim)

theorem on_rowY_b1 (x : Bool) (xs : OnW) (P : OnP)
    (hOk : OnOk xs (.b1) P) :
    ThRow (onceProg ordRelease) (onSt x xs (.b1) P) (tidOf (!x)) OnInv :=
  match x with
  | false =>
    ThRow.na (on_p1_1 true)
      (na_sel2 true (body := onceBody ordRelease) rfl onBB1 naPoint_switch)
      (.inr ⟨false, xs, .b2, P, hOk, rfl⟩)
  | true =>
    ThRow.na (on_p1_1 false)
      (na_sel2 false (body := onceBody ordRelease) rfl onBB1 naPoint_switch)
      (.inr ⟨true, xs, .b2, P, hOk, rfl⟩)

/-- The `compare_exchange` of a thread that loaded `1`: the seeded
message is below its view, and the lock message or the publication makes
it fail. -/
theorem on_rowY_b2 (x : Bool) (xs : OnW) (P : OnP)
    (hOk : OnOk xs .b2 P) :
    ThRow (onceProg ordRelease) (onSt x xs .b2 P) (tidOf (!x)) OnInv :=
  match x, xs, hOk with
  | false, .w1, hOk =>
    on_cas_row true (onTX_fen false .w1 P)
      (fun _ _ =>
        on_cas_none_view true (onTX_fen false .w1 P) (msg := seedMsg 0) rfl
          rfl)
      ⟨_, _, denseLe_refl (tsR P.q), onHw_q .w1 P hOk.1,
        vset1 (maxR_self P.q),
        .inr ⟨false, .w1, .e true false .e1, P,
          ⟨hOk.1, fun h => nomatch h⟩, rfl⟩⟩
      (fun _ _ _ _ hr =>
        (none_ne_some hr
            (on_cas_none_idx true (onTX_fen false .w1 P) rfl)).elim)
  | false, .w2, hOk =>
    on_cas_row true (onTX_fen false .w2 P)
      (fun _ _ =>
        on_cas_none_view true (onTX_fen false .w2 P) (msg := seedMsg 0) rfl
          rfl)
      ⟨_, _, denseLe_refl (tsR P.q), onHw_q .w2 P hOk.1,
        vset1 (maxR_self P.q),
        .inr ⟨false, .w2, .e true false .e1, P,
          ⟨hOk.1, fun h => nomatch h⟩, rfl⟩⟩
      (fun _ _ _ _ hr =>
        (none_ne_some hr
            (on_cas_none_idx true (onTX_fen false .w2 P) rfl)).elim)
  | false, .w3, hOk =>
    on_cas_row true (onTX_fen false .w3 P)
      (fun _ _ =>
        on_cas_none_view true (onTX_fen false .w3 P) (msg := seedMsg 0) rfl
          rfl)
      ⟨_, _, denseLe_refl (tsR P.q), onHw_q .w3 P hOk.1,
        vset1 (maxR_self P.q),
        .inr ⟨false, .w3, .e true false .e1, P,
          ⟨hOk.1, fun h => nomatch h⟩, rfl⟩⟩
      (fun _ _ _ _ hr =>
        (none_ne_some hr
            (on_cas_none_idx true (onTX_fen false .w3 P) rfl)).elim)
  | false, .w4, hOk =>
    on_cas_row true (onTX_fen false .w4 P)
      (fun _ _ =>
        on_cas_none_view true (onTX_fen false .w4 P) (msg := seedMsg 0) rfl
          rfl)
      ⟨_, _, denseLe_refl (tsR P.q), onHw_q .w4 P hOk.1,
        vset1 (maxR_self P.q),
        .inr ⟨false, .w4, .e true false .e1, P,
          ⟨hOk.1, fun h => nomatch h⟩, rfl⟩⟩
      (fun _ _ _ _ hr =>
        (none_ne_some hr
            (on_cas_none_idx true (onTX_fen false .w4 P) rfl)).elim)
  | false, .w5, hOk =>
    on_cas_row true (onTX_fen false .w5 P)
      (fun _ _ =>
        on_cas_none_view true (onTX_fen false .w5 P) (msg := seedMsg 0) rfl
          rfl)
      ⟨_, _, denseLe_refl (tsR P.q), onHw_q .w5 P hOk.1,
        vset1 (maxR_self P.q),
        .inr ⟨false, .w5, .e true false .e1, P,
          ⟨hOk.1, fun h => nomatch h⟩, rfl⟩⟩
      (fun _ _ _ _ hr =>
        (none_ne_some hr
            (on_cas_none_idx true (onTX_fen false .w5 P) rfl)).elim)
  | false, .w6, hOk =>
    on_cas_row true (onTX_fen false .w6 P)
      (fun _ _ =>
        on_cas_none_view true (onTX_fen false .w6 P) (msg := seedMsg 0) rfl
          rfl)
      ⟨_, _, denseLe_refl (tsR P.q), onHw_q .w6 P hOk.1,
        vset1 (maxR_self P.q),
        .inr ⟨false, .w6, .e true false .e1, P,
          ⟨hOk.1, fun h => nomatch h⟩, rfl⟩⟩
      (fun m _ _ _ =>
        match m with
        | 0 => fun hr =>
          ⟨_, eq_step_of_try hr
            (on_cas_fail_2 true (onTX_fen false .w6 P) (mf := P.f2)
              (mt := tsR P.q2) (rel := vw3 (tsR P.q2)) (rhb := hbv false 8)
              rfl (denseLe_of_lt (hOk.1 rfl)) (maxR_self P.q2)
              (vset1 (maxR_of_lt (hOk.1 rfl))) rfl),
            .inr ⟨false, .w6, .e true true .e1, P,
              ⟨hOk.1, fun _ => rfl⟩, rfl⟩⟩
        | _ + 1 => fun hr =>
          (none_ne_some hr
            (on_cas_none_idx true (onTX_fen false .w6 P) rfl)).elim)
  | false, .w7, hOk =>
    on_cas_row true (onTX_fen false .w7 P)
      (fun _ _ =>
        on_cas_none_view true (onTX_fen false .w7 P) (msg := seedMsg 0) rfl
          rfl)
      ⟨_, _, denseLe_refl (tsR P.q), onHw_q .w7 P hOk.1,
        vset1 (maxR_self P.q),
        .inr ⟨false, .w7, .e true false .e1, P,
          ⟨hOk.1, fun h => nomatch h⟩, rfl⟩⟩
      (fun m _ _ _ =>
        match m with
        | 0 => fun hr =>
          ⟨_, eq_step_of_try hr
            (on_cas_fail_2 true (onTX_fen false .w7 P) (mf := P.f2)
              (mt := tsR P.q2) (rel := vw3 (tsR P.q2)) (rhb := hbv false 8)
              rfl (denseLe_of_lt (hOk.1 rfl)) (maxR_self P.q2)
              (vset1 (maxR_of_lt (hOk.1 rfl))) rfl),
            .inr ⟨false, .w7, .e true true .e1, P,
              ⟨hOk.1, fun _ => rfl⟩, rfl⟩⟩
        | _ + 1 => fun hr =>
          (none_ne_some hr
            (on_cas_none_idx true (onTX_fen false .w7 P) rfl)).elim)
  | true, .w1, hOk =>
    on_cas_row false (onTX_fen true .w1 P)
      (fun _ _ =>
        on_cas_none_view false (onTX_fen true .w1 P) (msg := seedMsg 0) rfl
          rfl)
      ⟨_, _, denseLe_refl (tsR P.q), onHw_q .w1 P hOk.1,
        vset1 (maxR_self P.q),
        .inr ⟨true, .w1, .e true false .e1, P,
          ⟨hOk.1, fun h => nomatch h⟩, rfl⟩⟩
      (fun _ _ _ _ hr =>
        (none_ne_some hr
            (on_cas_none_idx false (onTX_fen true .w1 P) rfl)).elim)
  | true, .w2, hOk =>
    on_cas_row false (onTX_fen true .w2 P)
      (fun _ _ =>
        on_cas_none_view false (onTX_fen true .w2 P) (msg := seedMsg 0) rfl
          rfl)
      ⟨_, _, denseLe_refl (tsR P.q), onHw_q .w2 P hOk.1,
        vset1 (maxR_self P.q),
        .inr ⟨true, .w2, .e true false .e1, P,
          ⟨hOk.1, fun h => nomatch h⟩, rfl⟩⟩
      (fun _ _ _ _ hr =>
        (none_ne_some hr
            (on_cas_none_idx false (onTX_fen true .w2 P) rfl)).elim)
  | true, .w3, hOk =>
    on_cas_row false (onTX_fen true .w3 P)
      (fun _ _ =>
        on_cas_none_view false (onTX_fen true .w3 P) (msg := seedMsg 0) rfl
          rfl)
      ⟨_, _, denseLe_refl (tsR P.q), onHw_q .w3 P hOk.1,
        vset1 (maxR_self P.q),
        .inr ⟨true, .w3, .e true false .e1, P,
          ⟨hOk.1, fun h => nomatch h⟩, rfl⟩⟩
      (fun _ _ _ _ hr =>
        (none_ne_some hr
            (on_cas_none_idx false (onTX_fen true .w3 P) rfl)).elim)
  | true, .w4, hOk =>
    on_cas_row false (onTX_fen true .w4 P)
      (fun _ _ =>
        on_cas_none_view false (onTX_fen true .w4 P) (msg := seedMsg 0) rfl
          rfl)
      ⟨_, _, denseLe_refl (tsR P.q), onHw_q .w4 P hOk.1,
        vset1 (maxR_self P.q),
        .inr ⟨true, .w4, .e true false .e1, P,
          ⟨hOk.1, fun h => nomatch h⟩, rfl⟩⟩
      (fun _ _ _ _ hr =>
        (none_ne_some hr
            (on_cas_none_idx false (onTX_fen true .w4 P) rfl)).elim)
  | true, .w5, hOk =>
    on_cas_row false (onTX_fen true .w5 P)
      (fun _ _ =>
        on_cas_none_view false (onTX_fen true .w5 P) (msg := seedMsg 0) rfl
          rfl)
      ⟨_, _, denseLe_refl (tsR P.q), onHw_q .w5 P hOk.1,
        vset1 (maxR_self P.q),
        .inr ⟨true, .w5, .e true false .e1, P,
          ⟨hOk.1, fun h => nomatch h⟩, rfl⟩⟩
      (fun _ _ _ _ hr =>
        (none_ne_some hr
            (on_cas_none_idx false (onTX_fen true .w5 P) rfl)).elim)
  | true, .w6, hOk =>
    on_cas_row false (onTX_fen true .w6 P)
      (fun _ _ =>
        on_cas_none_view false (onTX_fen true .w6 P) (msg := seedMsg 0) rfl
          rfl)
      ⟨_, _, denseLe_refl (tsR P.q), onHw_q .w6 P hOk.1,
        vset1 (maxR_self P.q),
        .inr ⟨true, .w6, .e true false .e1, P,
          ⟨hOk.1, fun h => nomatch h⟩, rfl⟩⟩
      (fun m _ _ _ =>
        match m with
        | 0 => fun hr =>
          ⟨_, eq_step_of_try hr
            (on_cas_fail_2 false (onTX_fen true .w6 P) (mf := P.f2)
              (mt := tsR P.q2) (rel := vw3 (tsR P.q2)) (rhb := hbv true 8)
              rfl (denseLe_of_lt (hOk.1 rfl)) (maxR_self P.q2)
              (vset1 (maxR_of_lt (hOk.1 rfl))) rfl),
            .inr ⟨true, .w6, .e true true .e1, P,
              ⟨hOk.1, fun _ => rfl⟩, rfl⟩⟩
        | _ + 1 => fun hr =>
          (none_ne_some hr
            (on_cas_none_idx false (onTX_fen true .w6 P) rfl)).elim)
  | true, .w7, hOk =>
    on_cas_row false (onTX_fen true .w7 P)
      (fun _ _ =>
        on_cas_none_view false (onTX_fen true .w7 P) (msg := seedMsg 0) rfl
          rfl)
      ⟨_, _, denseLe_refl (tsR P.q), onHw_q .w7 P hOk.1,
        vset1 (maxR_self P.q),
        .inr ⟨true, .w7, .e true false .e1, P,
          ⟨hOk.1, fun h => nomatch h⟩, rfl⟩⟩
      (fun m _ _ _ =>
        match m with
        | 0 => fun hr =>
          ⟨_, eq_step_of_try hr
            (on_cas_fail_2 false (onTX_fen true .w7 P) (mf := P.f2)
              (mt := tsR P.q2) (rel := vw3 (tsR P.q2)) (rhb := hbv true 8)
              rfl (denseLe_of_lt (hOk.1 rfl)) (maxR_self P.q2)
              (vset1 (maxR_of_lt (hOk.1 rfl))) rfl),
            .inr ⟨true, .w7, .e true true .e1, P,
              ⟨hOk.1, fun _ => rfl⟩, rfl⟩⟩
        | _ + 1 => fun hr =>
          (none_ne_some hr
            (on_cas_none_idx false (onTX_fen true .w7 P) rfl)).elim)

theorem on_rowY_r1 (x : Bool) (xs : OnW) (P : OnP)
    (hOk : OnOk xs (.r .r1) P) :
    ThRow (onceProg ordRelease) (onSt x xs (.r .r1) P) (tidOf (!x)) OnInv :=
  match x with
  | false =>
    ThRow.na (on_p1_2 true)
      (na_sel2 true (body := onceBody ordRelease) rfl onBB1 naPoint_switch)
      (.inr ⟨false, xs, .r .r2, P, hOk, rfl⟩)
  | true =>
    ThRow.na (on_p1_2 false)
      (na_sel2 false (body := onceBody ordRelease) rfl onBB1 naPoint_switch)
      (.inr ⟨true, xs, .r .r2, P, hOk, rfl⟩)

theorem on_rowY_r2 (x : Bool) (xs : OnW) (P : OnP)
    (hOk : OnOk xs (.r .r2) P) :
    ThRow (onceProg ordRelease) (onSt x xs (.r .r2) P) (tidOf (!x)) OnInv :=
  match x with
  | false =>
    ThRow.na (on_p2 true)
      (na_sel2 true (body := onceBody ordRelease) rfl onBB2 naPoint_cellGet)
      (.inr ⟨false, xs, .r .r3, P, hOk, rfl⟩)
  | true =>
    ThRow.na (on_p2 false)
      (na_sel2 false (body := onceBody ordRelease) rfl onBB2 naPoint_cellGet)
      (.inr ⟨true, xs, .r .r3, P, hOk, rfl⟩)

/-- The payload read of a thread that loaded the publication does not
race with the initializer's write: the `Acquire` load joined the release
clock of the publication into the thread's clock. -/
theorem on_rowY_r3 (x : Bool) (xs : OnW) (P : OnP)
    (hOk : OnOk xs (.r .r3) P) :
    ThRow (onceProg ordRelease) (onSt x xs (.r .r3) P) (tidOf (!x)) OnInv :=
  match x, xs, hOk with
  | false, .w1, hOk => nomatch hOk.2
  | false, .w2, hOk => nomatch hOk.2
  | false, .w3, hOk => nomatch hOk.2
  | false, .w4, hOk => nomatch hOk.2
  | false, .w5, hOk => nomatch hOk.2
  | false, .w6, hOk =>
    ThRow.na (on_p3 true rfl)
      (na_sel2 true (body := onceBody ordRelease) rfl onBB3 (.inl rfl))
      (.inr ⟨false, .w6, .r .r4, P, hOk, rfl⟩)
  | false, .w7, hOk =>
    ThRow.na (on_p3 true rfl)
      (na_sel2 true (body := onceBody ordRelease) rfl onBB3 (.inl rfl))
      (.inr ⟨false, .w7, .r .r4, P, hOk, rfl⟩)
  | true, .w1, hOk => nomatch hOk.2
  | true, .w2, hOk => nomatch hOk.2
  | true, .w3, hOk => nomatch hOk.2
  | true, .w4, hOk => nomatch hOk.2
  | true, .w5, hOk => nomatch hOk.2
  | true, .w6, hOk =>
    ThRow.na (on_p3 false rfl)
      (na_sel2 false (body := onceBody ordRelease) rfl onBB3 (.inl rfl))
      (.inr ⟨true, .w6, .r .r4, P, hOk, rfl⟩)
  | true, .w7, hOk =>
    ThRow.na (on_p3 false rfl)
      (na_sel2 false (body := onceBody ordRelease) rfl onBB3 (.inl rfl))
      (.inr ⟨true, .w7, .r .r4, P, hOk, rfl⟩)

theorem on_rowY_r4 (x : Bool) (xs : OnW) (P : OnP)
    (hOk : OnOk xs (.r .r4) P) :
    ThRow (onceProg ordRelease) (onSt x xs (.r .r4) P) (tidOf (!x)) OnInv :=
  match x with
  | false =>
    ThRow.na (on_p3r true)
      (na_sel2 true (body := onceBody ordRelease) rfl onBB3 naPoint_return)
      (.inr ⟨false, xs, .r .r5,
        { P with cby := onCb xs, aby := onAb xs }, hOk, rfl⟩)
  | true =>
    ThRow.na (on_p3r false)
      (na_sel2 false (body := onceBody ordRelease) rfl onBB3 naPoint_return)
      (.inr ⟨true, xs, .r .r5,
        { P with cby := onCb xs, aby := onAb xs }, hOk, rfl⟩)

theorem on_rowY_r5 (x : Bool) (xs : OnW) (P : OnP) :
    ThRow (onceProg ordRelease) (onSt x xs (.r .r5) P) (tidOf (!x)) OnInv :=
  match x with
  | false =>
    ThRow.done (fin2 true _) (fun _ _ _ _ => fin2 true _)
      (fin2_inactive true)
  | true =>
    ThRow.done (fin2 false _) (fun _ _ _ _ => fin2 false _)
      (fin2_inactive false)

theorem on_rowY_e1 (x : Bool) (xs : OnW) (v u : Bool) (P : OnP)
    (hOk : OnOk xs (.e v u .e1) P) :
    ThRow (onceProg ordRelease) (onSt x xs (.e v u .e1) P) (tidOf (!x)) OnInv :=
  match x, v, u, hOk with
  | false, false, false, hOk =>
    ThRow.na (on_p5err_0_1 true)
      (na_sel2 true (body := onceBody ordRelease) rfl onBB5 (.inl rfl))
      (.inr ⟨false, xs, .e false false .e2, P, hOk, rfl⟩)
  | false, false, true, hOk =>
    ThRow.na (on_p5err_0_2 true)
      (na_sel2 true (body := onceBody ordRelease) rfl onBB5 (.inl rfl))
      (.inr ⟨false, xs, .e false true .e2, P, hOk, rfl⟩)
  | false, true, false, hOk =>
    ThRow.na (on_p5err_1_1 true)
      (na_sel2 true (body := onceBody ordRelease) rfl onBB5 (.inl rfl))
      (.inr ⟨false, xs, .e true false .e2, P, hOk, rfl⟩)
  | false, true, true, hOk =>
    ThRow.na (on_p5err_1_2 true)
      (na_sel2 true (body := onceBody ordRelease) rfl onBB5 (.inl rfl))
      (.inr ⟨false, xs, .e true true .e2, P, hOk, rfl⟩)
  | true, false, false, hOk =>
    ThRow.na (on_p5err_0_1 false)
      (na_sel2 false (body := onceBody ordRelease) rfl onBB5 (.inl rfl))
      (.inr ⟨true, xs, .e false false .e2, P, hOk, rfl⟩)
  | true, false, true, hOk =>
    ThRow.na (on_p5err_0_2 false)
      (na_sel2 false (body := onceBody ordRelease) rfl onBB5 (.inl rfl))
      (.inr ⟨true, xs, .e false true .e2, P, hOk, rfl⟩)
  | true, true, false, hOk =>
    ThRow.na (on_p5err_1_1 false)
      (na_sel2 false (body := onceBody ordRelease) rfl onBB5 (.inl rfl))
      (.inr ⟨true, xs, .e true false .e2, P, hOk, rfl⟩)
  | true, true, true, hOk =>
    ThRow.na (on_p5err_1_2 false)
      (na_sel2 false (body := onceBody ordRelease) rfl onBB5 (.inl rfl))
      (.inr ⟨true, xs, .e true true .e2, P, hOk, rfl⟩)

theorem on_rowY_e2 (x : Bool) (xs : OnW) (v u : Bool) (P : OnP)
    (hOk : OnOk xs (.e v u .e2) P) :
    ThRow (onceProg ordRelease) (onSt x xs (.e v u .e2) P) (tidOf (!x)) OnInv :=
  match x, v, u, hOk with
  | false, false, false, hOk =>
    ThRow.na (on_p5s_0_1 true)
      (na_sel2 true (body := onceBody ordRelease) rfl onBB5 naPoint_switch)
      (.inr ⟨false, xs, .e false false .e3, P, hOk, rfl⟩)
  | false, false, true, hOk =>
    ThRow.na (on_p5s_0_2 true)
      (na_sel2 true (body := onceBody ordRelease) rfl onBB5 naPoint_switch)
      (.inr ⟨false, xs, .e false true .e3, P, hOk, rfl⟩)
  | false, true, false, hOk =>
    ThRow.na (on_p5s_1_1 true)
      (na_sel2 true (body := onceBody ordRelease) rfl onBB5 naPoint_switch)
      (.inr ⟨false, xs, .e true false .e3, P, hOk, rfl⟩)
  | false, true, true, hOk =>
    ThRow.na (on_p5s_1_2 true)
      (na_sel2 true (body := onceBody ordRelease) rfl onBB5 naPoint_switch)
      (.inr ⟨false, xs, .e true true .e3, P, hOk, rfl⟩)
  | true, false, false, hOk =>
    ThRow.na (on_p5s_0_1 false)
      (na_sel2 false (body := onceBody ordRelease) rfl onBB5 naPoint_switch)
      (.inr ⟨true, xs, .e false false .e3, P, hOk, rfl⟩)
  | true, false, true, hOk =>
    ThRow.na (on_p5s_0_2 false)
      (na_sel2 false (body := onceBody ordRelease) rfl onBB5 naPoint_switch)
      (.inr ⟨true, xs, .e false true .e3, P, hOk, rfl⟩)
  | true, true, false, hOk =>
    ThRow.na (on_p5s_1_1 false)
      (na_sel2 false (body := onceBody ordRelease) rfl onBB5 naPoint_switch)
      (.inr ⟨true, xs, .e true false .e3, P, hOk, rfl⟩)
  | true, true, true, hOk =>
    ThRow.na (on_p5s_1_2 false)
      (na_sel2 false (body := onceBody ordRelease) rfl onBB5 naPoint_switch)
      (.inr ⟨true, xs, .e true true .e3, P, hOk, rfl⟩)

theorem on_rowY_e3 (x : Bool) (xs : OnW) (v u : Bool) (P : OnP)
    (hOk : OnOk xs (.e v u .e3) P) :
    ThRow (onceProg ordRelease) (onSt x xs (.e v u .e3) P) (tidOf (!x)) OnInv :=
  match x, v, u, hOk with
  | false, false, false, hOk =>
    ThRow.na (on_p9_0_1 true)
      (na_sel2 true (body := onceBody ordRelease) rfl onBB9 naPoint_return)
      (.inr ⟨false, xs, .e false false .e4,
        { P with cby := onCb xs, aby := onAb xs }, hOk, rfl⟩)
  | false, false, true, hOk =>
    ThRow.na (on_p9_0_2 true)
      (na_sel2 true (body := onceBody ordRelease) rfl onBB9 naPoint_return)
      (.inr ⟨false, xs, .e false true .e4,
        { P with cby := onCb xs, aby := onAb xs }, hOk, rfl⟩)
  | false, true, false, hOk =>
    ThRow.na (on_p9_1_1 true)
      (na_sel2 true (body := onceBody ordRelease) rfl onBB9 naPoint_return)
      (.inr ⟨false, xs, .e true false .e4,
        { P with cby := onCb xs, aby := onAb xs }, hOk, rfl⟩)
  | false, true, true, hOk =>
    ThRow.na (on_p9_1_2 true)
      (na_sel2 true (body := onceBody ordRelease) rfl onBB9 naPoint_return)
      (.inr ⟨false, xs, .e true true .e4,
        { P with cby := onCb xs, aby := onAb xs }, hOk, rfl⟩)
  | true, false, false, hOk =>
    ThRow.na (on_p9_0_1 false)
      (na_sel2 false (body := onceBody ordRelease) rfl onBB9 naPoint_return)
      (.inr ⟨true, xs, .e false false .e4,
        { P with cby := onCb xs, aby := onAb xs }, hOk, rfl⟩)
  | true, false, true, hOk =>
    ThRow.na (on_p9_0_2 false)
      (na_sel2 false (body := onceBody ordRelease) rfl onBB9 naPoint_return)
      (.inr ⟨true, xs, .e false true .e4,
        { P with cby := onCb xs, aby := onAb xs }, hOk, rfl⟩)
  | true, true, false, hOk =>
    ThRow.na (on_p9_1_1 false)
      (na_sel2 false (body := onceBody ordRelease) rfl onBB9 naPoint_return)
      (.inr ⟨true, xs, .e true false .e4,
        { P with cby := onCb xs, aby := onAb xs }, hOk, rfl⟩)
  | true, true, true, hOk =>
    ThRow.na (on_p9_1_2 false)
      (na_sel2 false (body := onceBody ordRelease) rfl onBB9 naPoint_return)
      (.inr ⟨true, xs, .e true true .e4,
        { P with cby := onCb xs, aby := onAb xs }, hOk, rfl⟩)

theorem on_rowY_e4 (x : Bool) (xs : OnW) (v u : Bool) (P : OnP) :
    ThRow (onceProg ordRelease) (onSt x xs (.e v u .e4) P) (tidOf (!x)) OnInv :=
  match x with
  | false =>
    ThRow.done (fin2 true _) (fun _ _ _ _ => fin2 true _)
      (fin2_inactive true)
  | true =>
    ThRow.done (fin2 false _) (fun _ _ _ _ => fin2 false _)
      (fin2_inactive false)

theorem on_rowY (x : Bool) (xs : OnW) (ys : OnY) (P : OnP)
    (hOk : OnOk xs ys P) :
    ThRow (onceProg ordRelease) (onSt x xs ys P) (tidOf (!x)) OnInv :=
  match ys, hOk with
  | .a .a0, hOk => on_rowY_a0 x xs P hOk
  | .a .a1, hOk => on_rowY_a1 x xs P hOk
  | .a .a2, hOk => on_rowY_a2 x xs P hOk
  | .b1, hOk => on_rowY_b1 x xs P hOk
  | .b2, hOk => on_rowY_b2 x xs P hOk
  | .r .r1, hOk => on_rowY_r1 x xs P hOk
  | .r .r2, hOk => on_rowY_r2 x xs P hOk
  | .r .r3, hOk => on_rowY_r3 x xs P hOk
  | .r .r4, hOk => on_rowY_r4 x xs P hOk
  | .r .r5, _ => on_rowY_r5 x xs P
  | .e v u .e1, hOk => on_rowY_e1 x xs v u P hOk
  | .e v u .e2, hOk => on_rowY_e2 x xs v u P hOk
  | .e v u .e3, hOk => on_rowY_e3 x xs v u P hOk
  | .e v u .e4, _ => on_rowY_e4 x xs v u P

/-! ### Rows before a `compare_exchange` succeeds -/

/-- Row of thread `0` before a `compare_exchange` succeeds: it loads the
seeded message, branches, or wins the `compare_exchange` at a timestamp
`tsR q`. -/
theorem on_pre_row0 : ∀ i j : OnA,
    ThRow (onceProg ordRelease) (onPre i j) 0 OnInv
  | .a0, .a0 =>
    ThRow.atomic (on_load_normal false)
      (fun m _ _ _ _ =>
        match m with
        | 0 => fun hr =>
          ⟨_, eq_step_of_try hr
            (on_load0 false (onTA_fen true .a0) rfl rfl rfl),
            .inl ⟨.a1, .a0, rfl⟩⟩
        | _ + 1 => fun hr =>
          (none_ne_some hr (on_load0_none false (onTA_fen true .a0))).elim)
      ⟨0, .bot, .bot, false,
        isSome_of_step (on_load0 false (onTA_fen true .a0) rfl rfl rfl)⟩
  | .a0, .a1 =>
    ThRow.atomic (on_load_normal false)
      (fun m _ _ _ _ =>
        match m with
        | 0 => fun hr =>
          ⟨_, eq_step_of_try hr
            (on_load_0 false (onTA_fen true .a1) (mf := .bot) (mt := tsA)
              (rel := []) (rhb := []) rfl rfl rfl rfl rfl),
            .inl ⟨.a1, .a1, rfl⟩⟩
        | _ + 1 => fun hr =>
          (none_ne_some hr
            (on_load_none_idx false (onTA_fen true .a1) rfl)).elim)
      ⟨0, .bot, .bot, false,
        isSome_of_step
          (on_load_0 false (onTA_fen true .a1) (mf := .bot) (mt := tsA)
              (rel := []) (rhb := []) rfl rfl rfl rfl rfl)⟩
  | .a0, .a2 =>
    ThRow.atomic (on_load_normal false)
      (fun m _ _ _ _ =>
        match m with
        | 0 => fun hr =>
          ⟨_, eq_step_of_try hr
            (on_load_0 false (onTA_fen true .a2) (mf := .bot) (mt := tsA)
              (rel := []) (rhb := []) rfl rfl rfl rfl rfl),
            .inl ⟨.a1, .a2, rfl⟩⟩
        | _ + 1 => fun hr =>
          (none_ne_some hr
            (on_load_none_idx false (onTA_fen true .a2) rfl)).elim)
      ⟨0, .bot, .bot, false,
        isSome_of_step
          (on_load_0 false (onTA_fen true .a2) (mf := .bot) (mt := tsA)
              (rel := []) (rhb := []) rfl rfl rfl rfl rfl)⟩
  | .a1, .a0 =>
    ThRow.na (on_p1_0 false)
      (na_sel2 false (body := onceBody ordRelease) rfl onBB1 naPoint_switch)
      (.inl ⟨.a2, .a0, rfl⟩)
  | .a1, .a1 =>
    ThRow.na (on_p1_0 false)
      (na_sel2 false (body := onceBody ordRelease) rfl onBB1 naPoint_switch)
      (.inl ⟨.a2, .a1, rfl⟩)
  | .a1, .a2 =>
    ThRow.na (on_p1_0 false)
      (na_sel2 false (body := onceBody ordRelease) rfl onBB1 naPoint_switch)
      (.inl ⟨.a2, .a2, rfl⟩)
  | .a2, .a0 =>
    ThRow.atomic (on_cas_normal false)
      (fun m f t sp r =>
        match sp, m with
        | true, _ => fun hr =>
          (none_ne_some hr (on_cas_none_spur false (onTA_fen true .a0))).elim
        | false, 0 => fun hr =>
          match hG : (!DenseTime.lt tsA t ||
              !disjointFromPool tsA t [seedMsg 0]) with
          | true =>
            (none_ne_some hr
              (on_cas_blocked false (onTA_fen true .a0) (mf := .bot)
                (mt := tsA) (rel := []) (rhb := [])
                rfl rfl hG)).elim
          | false =>
            match ltA_inv t (or2_false hG).1 with
            | ⟨q, ht⟩ => by
              subst ht
              exact ⟨_, eq_step_of_try hr
                (on_cas_succ false (onTA_fen true .a0) (mf := .bot)
                  (mt := tsA) (rel := []) (rhb := [])
                  rfl rfl hG rfl rfl rfl rfl rfl),
                .inr ⟨false, .w1, .a .a0, onP0 q,
                  ⟨fun h => (nomatch h), True.intro⟩, rfl⟩⟩
        | false, _ + 1 => fun hr =>
          (none_ne_some hr
            (on_cas_none_idx false (onTA_fen true .a0) rfl)).elim)
      ⟨0, .bot, tsB, false,
        isSome_of_step
          (on_cas_succ false (onTA_fen true .a0) (mf := .bot)
            (mt := tsA) (rel := []) (rhb := [])
            rfl rfl rfl rfl rfl rfl rfl rfl)⟩
  | .a2, .a1 =>
    ThRow.atomic (on_cas_normal false)
      (fun m f t sp r =>
        match sp, m with
        | true, _ => fun hr =>
          (none_ne_some hr (on_cas_none_spur false (onTA_fen true .a1))).elim
        | false, 0 => fun hr =>
          match hG : (!DenseTime.lt tsA t ||
              !disjointFromPool tsA t [seedMsg 0]) with
          | true =>
            (none_ne_some hr
              (on_cas_blocked false (onTA_fen true .a1) (mf := .bot)
                (mt := tsA) (rel := []) (rhb := [])
                rfl rfl hG)).elim
          | false =>
            match ltA_inv t (or2_false hG).1 with
            | ⟨q, ht⟩ => by
              subst ht
              exact ⟨_, eq_step_of_try hr
                (on_cas_succ false (onTA_fen true .a1) (mf := .bot)
                  (mt := tsA) (rel := []) (rhb := [])
                  rfl rfl hG rfl rfl rfl rfl rfl),
                .inr ⟨false, .w1, .a .a1, onP0 q,
                  ⟨fun h => (nomatch h), True.intro⟩, rfl⟩⟩
        | false, _ + 1 => fun hr =>
          (none_ne_some hr
            (on_cas_none_idx false (onTA_fen true .a1) rfl)).elim)
      ⟨0, .bot, tsB, false,
        isSome_of_step
          (on_cas_succ false (onTA_fen true .a1) (mf := .bot)
            (mt := tsA) (rel := []) (rhb := [])
            rfl rfl rfl rfl rfl rfl rfl rfl)⟩
  | .a2, .a2 =>
    ThRow.atomic (on_cas_normal false)
      (fun m f t sp r =>
        match sp, m with
        | true, _ => fun hr =>
          (none_ne_some hr (on_cas_none_spur false (onTA_fen true .a2))).elim
        | false, 0 => fun hr =>
          match hG : (!DenseTime.lt tsA t ||
              !disjointFromPool tsA t [seedMsg 0]) with
          | true =>
            (none_ne_some hr
              (on_cas_blocked false (onTA_fen true .a2) (mf := .bot)
                (mt := tsA) (rel := []) (rhb := [])
                rfl rfl hG)).elim
          | false =>
            match ltA_inv t (or2_false hG).1 with
            | ⟨q, ht⟩ => by
              subst ht
              exact ⟨_, eq_step_of_try hr
                (on_cas_succ false (onTA_fen true .a2) (mf := .bot)
                  (mt := tsA) (rel := []) (rhb := [])
                  rfl rfl hG rfl rfl rfl rfl rfl),
                .inr ⟨false, .w1, .a .a2, onP0 q,
                  ⟨fun h => (nomatch h), True.intro⟩, rfl⟩⟩
        | false, _ + 1 => fun hr =>
          (none_ne_some hr
            (on_cas_none_idx false (onTA_fen true .a2) rfl)).elim)
      ⟨0, .bot, tsB, false,
        isSome_of_step
          (on_cas_succ false (onTA_fen true .a2) (mf := .bot)
            (mt := tsA) (rel := []) (rhb := [])
            rfl rfl rfl rfl rfl rfl rfl rfl)⟩

/-- Row of thread `1` before a `compare_exchange` succeeds. -/
theorem on_pre_row1 : ∀ i j : OnA,
    ThRow (onceProg ordRelease) (onPre i j) 1 OnInv
  | .a0, .a0 =>
    ThRow.atomic (on_load_normal true)
      (fun m _ _ _ _ =>
        match m with
        | 0 => fun hr =>
          ⟨_, eq_step_of_try hr
            (on_load0 true (onTA_fen false .a0) rfl rfl rfl),
            .inl ⟨.a0, .a1, rfl⟩⟩
        | _ + 1 => fun hr =>
          (none_ne_some hr (on_load0_none true (onTA_fen false .a0))).elim)
      ⟨0, .bot, .bot, false,
        isSome_of_step (on_load0 true (onTA_fen false .a0) rfl rfl rfl)⟩
  | .a0, .a1 =>
    ThRow.na (on_p1_0 true)
      (na_sel2 true (body := onceBody ordRelease) rfl onBB1 naPoint_switch)
      (.inl ⟨.a0, .a2, rfl⟩)
  | .a0, .a2 =>
    ThRow.atomic (on_cas_normal true)
      (fun m f t sp r =>
        match sp, m with
        | true, _ => fun hr =>
          (none_ne_some hr (on_cas_none_spur true (onTA_fen false .a0))).elim
        | false, 0 => fun hr =>
          match hG : (!DenseTime.lt tsA t ||
              !disjointFromPool tsA t [seedMsg 0]) with
          | true =>
            (none_ne_some hr
              (on_cas_blocked true (onTA_fen false .a0) (mf := .bot)
                (mt := tsA) (rel := []) (rhb := [])
                rfl rfl hG)).elim
          | false =>
            match ltA_inv t (or2_false hG).1 with
            | ⟨q, ht⟩ => by
              subst ht
              exact ⟨_, eq_step_of_try hr
                (on_cas_succ true (onTA_fen false .a0) (mf := .bot)
                  (mt := tsA) (rel := []) (rhb := [])
                  rfl rfl hG rfl rfl rfl rfl rfl),
                .inr ⟨true, .w1, .a .a0, onP0 q,
                  ⟨fun h => (nomatch h), True.intro⟩, rfl⟩⟩
        | false, _ + 1 => fun hr =>
          (none_ne_some hr
            (on_cas_none_idx true (onTA_fen false .a0) rfl)).elim)
      ⟨0, .bot, tsB, false,
        isSome_of_step
          (on_cas_succ true (onTA_fen false .a0) (mf := .bot)
            (mt := tsA) (rel := []) (rhb := [])
            rfl rfl rfl rfl rfl rfl rfl rfl)⟩
  | .a1, .a0 =>
    ThRow.atomic (on_load_normal true)
      (fun m _ _ _ _ =>
        match m with
        | 0 => fun hr =>
          ⟨_, eq_step_of_try hr
            (on_load_0 true (onTA_fen false .a1) (mf := .bot) (mt := tsA)
              (rel := []) (rhb := []) rfl rfl rfl rfl rfl),
            .inl ⟨.a1, .a1, rfl⟩⟩
        | _ + 1 => fun hr =>
          (none_ne_some hr
            (on_load_none_idx true (onTA_fen false .a1) rfl)).elim)
      ⟨0, .bot, .bot, false,
        isSome_of_step
          (on_load_0 true (onTA_fen false .a1) (mf := .bot) (mt := tsA)
              (rel := []) (rhb := []) rfl rfl rfl rfl rfl)⟩
  | .a1, .a1 =>
    ThRow.na (on_p1_0 true)
      (na_sel2 true (body := onceBody ordRelease) rfl onBB1 naPoint_switch)
      (.inl ⟨.a1, .a2, rfl⟩)
  | .a1, .a2 =>
    ThRow.atomic (on_cas_normal true)
      (fun m f t sp r =>
        match sp, m with
        | true, _ => fun hr =>
          (none_ne_some hr (on_cas_none_spur true (onTA_fen false .a1))).elim
        | false, 0 => fun hr =>
          match hG : (!DenseTime.lt tsA t ||
              !disjointFromPool tsA t [seedMsg 0]) with
          | true =>
            (none_ne_some hr
              (on_cas_blocked true (onTA_fen false .a1) (mf := .bot)
                (mt := tsA) (rel := []) (rhb := [])
                rfl rfl hG)).elim
          | false =>
            match ltA_inv t (or2_false hG).1 with
            | ⟨q, ht⟩ => by
              subst ht
              exact ⟨_, eq_step_of_try hr
                (on_cas_succ true (onTA_fen false .a1) (mf := .bot)
                  (mt := tsA) (rel := []) (rhb := [])
                  rfl rfl hG rfl rfl rfl rfl rfl),
                .inr ⟨true, .w1, .a .a1, onP0 q,
                  ⟨fun h => (nomatch h), True.intro⟩, rfl⟩⟩
        | false, _ + 1 => fun hr =>
          (none_ne_some hr
            (on_cas_none_idx true (onTA_fen false .a1) rfl)).elim)
      ⟨0, .bot, tsB, false,
        isSome_of_step
          (on_cas_succ true (onTA_fen false .a1) (mf := .bot)
            (mt := tsA) (rel := []) (rhb := [])
            rfl rfl rfl rfl rfl rfl rfl rfl)⟩
  | .a2, .a0 =>
    ThRow.atomic (on_load_normal true)
      (fun m _ _ _ _ =>
        match m with
        | 0 => fun hr =>
          ⟨_, eq_step_of_try hr
            (on_load_0 true (onTA_fen false .a2) (mf := .bot) (mt := tsA)
              (rel := []) (rhb := []) rfl rfl rfl rfl rfl),
            .inl ⟨.a2, .a1, rfl⟩⟩
        | _ + 1 => fun hr =>
          (none_ne_some hr
            (on_load_none_idx true (onTA_fen false .a2) rfl)).elim)
      ⟨0, .bot, .bot, false,
        isSome_of_step
          (on_load_0 true (onTA_fen false .a2) (mf := .bot) (mt := tsA)
              (rel := []) (rhb := []) rfl rfl rfl rfl rfl)⟩
  | .a2, .a1 =>
    ThRow.na (on_p1_0 true)
      (na_sel2 true (body := onceBody ordRelease) rfl onBB1 naPoint_switch)
      (.inl ⟨.a2, .a2, rfl⟩)
  | .a2, .a2 =>
    ThRow.atomic (on_cas_normal true)
      (fun m f t sp r =>
        match sp, m with
        | true, _ => fun hr =>
          (none_ne_some hr (on_cas_none_spur true (onTA_fen false .a2))).elim
        | false, 0 => fun hr =>
          match hG : (!DenseTime.lt tsA t ||
              !disjointFromPool tsA t [seedMsg 0]) with
          | true =>
            (none_ne_some hr
              (on_cas_blocked true (onTA_fen false .a2) (mf := .bot)
                (mt := tsA) (rel := []) (rhb := [])
                rfl rfl hG)).elim
          | false =>
            match ltA_inv t (or2_false hG).1 with
            | ⟨q, ht⟩ => by
              subst ht
              exact ⟨_, eq_step_of_try hr
                (on_cas_succ true (onTA_fen false .a2) (mf := .bot)
                  (mt := tsA) (rel := []) (rhb := [])
                  rfl rfl hG rfl rfl rfl rfl rfl),
                .inr ⟨true, .w1, .a .a2, onP0 q,
                  ⟨fun h => (nomatch h), True.intro⟩, rfl⟩⟩
        | false, _ + 1 => fun hr =>
          (none_ne_some hr
            (on_cas_none_idx true (onTA_fen false .a2) rfl)).elim)
      ⟨0, .bot, tsB, false,
        isSome_of_step
          (on_cas_succ true (onTA_fen false .a2) (mf := .bot)
            (mt := tsA) (rel := []) (rhb := [])
            rfl rfl rfl rfl rfl rfl rfl rfl)⟩

/-! ## 20. `AtomicOnceU64`: Full Positive Claim -/

theorem on_rows : ∀ s : ConcurrentState, OnInv s →
    SymRow2 (onceProg ordRelease) s OnInv
  | _, .inl ⟨i, j, h⟩ =>
    h ▸ ⟨on_pre_row0 i j, on_pre_row1 i j,
      big2 false, big2_inactive false⟩
  | _, .inr ⟨false, xs, ys, P, hOk, h⟩ =>
    h ▸ ⟨on_rowX false xs ys P hOk, on_rowY false xs ys P hOk,
      big2 false, big2_inactive false⟩
  | _, .inr ⟨true, xs, ys, P, hOk, h⟩ =>
    h ▸ ⟨on_rowY true xs ys P hOk, on_rowX true xs ys P hOk,
      big2 true, big2_inactive true⟩

/-- All-prefix safety of the two-thread once harness from the
uninitialized state, over every interleaving and every message,
timestamp, and spurious-failure choice. -/
theorem once_wellFormed :
    ConcWellFormedFromV2 (onceProg ordRelease) (onceS0 ordRelease) :=
  wellFormed_of_symRows OnInv (.inl ⟨.a0, .a0, onceS0_eq⟩) on_rows

/-- Full positive claim for `AtomicOnceU64` with the `Release`
publication: either thread may win the initialization at any timestamp,
the other thread may load the uninitialized, busy, or published state at
any point, no payload read races with the initializer's write, and no
reachable state faults, through the states in which both threads have
returned. -/
theorem onceClient_ordRelease_claim :
    ConcurrentClientClaim (onceClient ordRelease) :=
  pinned_claim (onceProg ordRelease) (fun _ => 0) (syncCm 0) syncArgss
    (onceEntries ordRelease) (onceS0 ordRelease)
    (once_valid_entry ordRelease) rfl rfl rfl once_wellFormed

/-! ## 21. `ArcCountCore`: Program-Point Lemmas -/

/-- Locals of `arcBody`: the raw payload pointer `l3`, the payload read
`l4`, and the old count `l5`. -/
@[expose] noncomputable def arLoc (l3 l4 l5 : LocalSlot) : List LocalSlot :=
  [imm .unit, imm atomPtr, imm cellPtr, l3, l4, l5, imm .unit]

/-- Locals of a thread at its decrement. -/
@[expose] noncomputable def arLs : List LocalSlot :=
  arLoc (imm cellPtr) (imm (scU8 0)) unin

/-- Locals of the first decrementer (old count 2). -/
@[expose] noncomputable def arLd : List LocalSlot :=
  arLoc (imm cellPtr) (imm (scU8 0)) (imm (scU8 2))

/-- Locals of the last decrementer (old count 1). -/
@[expose] noncomputable def arLg : List LocalSlot :=
  arLoc (imm cellPtr) (imm (scU8 0)) (imm (scU8 1))

theorem arBB0 :
    Trusted.MirSemantics.getElem? (arcBody arcFenceTerm).basicBlocks 0 =
      some ⟨[], .coreCall (.unsafeCellGet byteTy) [.copy ⟨2, []⟩]
        ⟨3, []⟩ (some 1) .continue_, false⟩ := rfl

theorem arBB1 :
    Trusted.MirSemantics.getElem? (arcBody arcFenceTerm).basicBlocks 1 =
      some ⟨[.assign ⟨4, []⟩ (.use (.copy ⟨3, [.deref]⟩))],
        .coreCall (.atomicFetchSub byteTy)
          [.copy ⟨1, []⟩, byteOp 1, ordRelease] ⟨5, []⟩ (some 2)
          .continue_, false⟩ := rfl

theorem arBB2 :
    Trusted.MirSemantics.getElem? (arcBody arcFenceTerm).basicBlocks 2 =
      some ⟨[], .switchInt (.copy ⟨5, []⟩)
        ⟨[(BitVec.ofNat 128 1, 3)], 5⟩, false⟩ := rfl

theorem arBB3 :
    Trusted.MirSemantics.getElem? (arcBody arcFenceTerm).basicBlocks 3 =
      some ⟨[], arcFenceTerm, false⟩ := rfl

theorem arBB4 :
    Trusted.MirSemantics.getElem? (arcBody arcFenceTerm).basicBlocks 4 =
      some ⟨[.assign ⟨3, [.deref]⟩ (.use (byteOp 9))], .return_,
        false⟩ := rfl

theorem arBB5 :
    Trusted.MirSemantics.getElem? (arcBody arcFenceTerm).basicBlocks 5 =
      some ⟨[], .return_, false⟩ := rfl

/-- `_3 = UnsafeCell::get(_2)`. -/
theorem ar_p0 (b : Bool) {cb ab : Nat} {cm : CallerMemory}
    {cc : List (Nat × MemoryCellClocks)} {i2 : MemoryCellClocks}
    {c2 : List (Nat × MemoryCellClocks)} {p2 : List AtomicPoolEntry}
    {h2 : List (Nat × DenseTime)} {o : ConcThreadState} {mc ma : MoView}
    {hb hfa : HbClock} {mx : Bool} :
    tryConcStepV2 (arcProg arcFenceTerm)
        (stB b cb ab cm cc ⟨2, i2, c2, p2, h2⟩ o
          (fr1 0 0 (arLoc unin unin unin))
          mc ma hb hfa .active mx) ⟨tidOf b, .stepNormal⟩ =
      some (.step
        (stB b cb ab cm cc ⟨2, i2, c2, p2, h2⟩ o
          (fr1 1 0 (arLoc (imm cellPtr) unin unin))
          mc ma (hbTick hb (tidOf b)) hfa .active mx)) :=
  na_mem2 b (body := arcBody arcFenceTerm) rfl arBB0 naPoint_cellGet rfl rfl rfl

/-- `_4 = copy (*_3)`: the non-atomic payload read before the
decrement. `hEx` is its race check against the cell clocks `cc`. -/
theorem ar_p1 (b : Bool) {ab : Nat} {cm : CallerMemory}
    {cc cc' : List (Nat × MemoryCellClocks)} {i2 : MemoryCellClocks}
    {c2 : List (Nat × MemoryCellClocks)} {p2 : List AtomicPoolEntry}
    {h2 : List (Nat × DenseTime)} {o : ConcThreadState} {mc ma : MoView}
    {hb hfa : HbClock} {mx : Bool}
    (hEx : applyMemAccesses (tidOf b) hb [⟨.read, 1, 0, 1⟩]
      [cellEx cc, ⟨2, i2, c2, p2, h2⟩] =
      .ok [cellEx cc', ⟨2, i2, c2, p2, h2⟩]) :
    tryConcStepV2 (arcProg arcFenceTerm)
        (stB b 0 ab cm cc ⟨2, i2, c2, p2, h2⟩ o
          (fr1 1 0 (arLoc (imm cellPtr) unin unin))
          mc ma hb hfa .active mx) ⟨tidOf b, .stepNormal⟩ =
      some (.step
        (stB b 0 ab cm cc' ⟨2, i2, c2, p2, h2⟩ o
          (fr1 1 1 arLs)
          mc ma (hbTick hb (tidOf b)) hfa .active mx)) :=
  na_mem2 b (body := arcBody arcFenceTerm) rfl arBB1 (.inl rfl) rfl hEx rfl

/-- `switchInt(_5)` on the old count `2`: not the last reference. -/
theorem ar_p2d (b : Bool) {cb ab : Nat} {cm : CallerMemory}
    {cc : List (Nat × MemoryCellClocks)} {i2 : MemoryCellClocks}
    {c2 : List (Nat × MemoryCellClocks)} {p2 : List AtomicPoolEntry}
    {h2 : List (Nat × DenseTime)} {o : ConcThreadState} {mc ma : MoView}
    {hb hfa : HbClock} {mx : Bool} :
    tryConcStepV2 (arcProg arcFenceTerm)
        (stB b cb ab cm cc ⟨2, i2, c2, p2, h2⟩ o
          (fr1 2 0 arLd)
          mc ma hb hfa .active mx) ⟨tidOf b, .stepNormal⟩ =
      some (.step
        (stB b cb ab cm cc ⟨2, i2, c2, p2, h2⟩ o
          (fr1 5 0 arLd)
          mc ma (hbTick hb (tidOf b)) hfa .active mx)) :=
  na_mem2 b (body := arcBody arcFenceTerm) rfl arBB2 naPoint_switch rfl rfl rfl

/-- `switchInt(_5)` on the old count `1`: the last reference. -/
theorem ar_p2g (b : Bool) {cb ab : Nat} {cm : CallerMemory}
    {cc : List (Nat × MemoryCellClocks)} {i2 : MemoryCellClocks}
    {c2 : List (Nat × MemoryCellClocks)} {p2 : List AtomicPoolEntry}
    {h2 : List (Nat × DenseTime)} {o : ConcThreadState} {mc ma : MoView}
    {hb hfa : HbClock} {mx : Bool} :
    tryConcStepV2 (arcProg arcFenceTerm)
        (stB b cb ab cm cc ⟨2, i2, c2, p2, h2⟩ o
          (fr1 2 0 arLg)
          mc ma hb hfa .active mx) ⟨tidOf b, .stepNormal⟩ =
      some (.step
        (stB b cb ab cm cc ⟨2, i2, c2, p2, h2⟩ o
          (fr1 3 0 arLg)
          mc ma (hbTick hb (tidOf b)) hfa .active mx)) :=
  na_mem2 b (body := arcBody arcFenceTerm) rfl arBB2 naPoint_switch rfl rfl rfl

/-- `(*_3) = 9`: the non-atomic payload write of the last
decrementer. `hEx` is its race check against the cell clocks `cc`. -/
theorem ar_p4 (b : Bool) {cb ab : Nat} {cm : CallerMemory}
    {cc cc' : List (Nat × MemoryCellClocks)} {i2 : MemoryCellClocks}
    {c2 : List (Nat × MemoryCellClocks)} {p2 : List AtomicPoolEntry}
    {h2 : List (Nat × DenseTime)} {o : ConcThreadState} {mc ma : MoView}
    {hb hfa : HbClock} {mx : Bool}
    (hEx : applyMemAccesses (tidOf b) hb [⟨.write, 1, 0, 1⟩]
      [cellEx cc, ⟨2, i2, c2, p2, h2⟩] =
      .ok [cellEx cc', ⟨2, i2, c2, p2, h2⟩]) :
    tryConcStepV2 (arcProg arcFenceTerm)
        (stB b cb ab cm cc ⟨2, i2, c2, p2, h2⟩ o
          (fr1 4 0 arLg)
          mc ma hb hfa .active mx) ⟨tidOf b, .stepNormal⟩ =
      some (.step
        (stB b 9 ab cm cc' ⟨2, i2, c2, p2, h2⟩ o
          (fr1 4 1 arLg)
          mc ma (hbTick hb (tidOf b)) hfa .active mx)) :=
  na_mem2 b (body := arcBody arcFenceTerm) rfl arBB4 (.inl rfl) rfl hEx rfl

/-- `return` of the last decrementer. -/
theorem ar_p4r (b : Bool) {cb ab : Nat}
    {cc : List (Nat × MemoryCellClocks)} {i2 : MemoryCellClocks}
    {c2 : List (Nat × MemoryCellClocks)} {p2 : List AtomicPoolEntry}
    {h2 : List (Nat × DenseTime)} {o : ConcThreadState} {mc ma : MoView}
    {hb hfa : HbClock} {mx : Bool} :
    tryConcStepV2 (arcProg arcFenceTerm)
        (stB b cb ab (syncCm 2) cc ⟨2, i2, c2, p2, h2⟩ o
          (fr1 4 1 arLg)
          mc ma hb hfa .active mx) ⟨tidOf b, .stepNormal⟩ =
      some (.step
        (stB b cb ab (syncCm 2) cc ⟨2, i2, c2, p2, h2⟩ o [] mc ma
          (hbTick hb (tidOf b)) hfa (.finished (retOut cb ab)) mx)) :=
  na_ret2 b (body := arcBody arcFenceTerm) rfl arBB4 naPoint_return rfl rfl

/-- `return` of the first decrementer. -/
theorem ar_p5 (b : Bool) {cb ab : Nat}
    {cc : List (Nat × MemoryCellClocks)} {i2 : MemoryCellClocks}
    {c2 : List (Nat × MemoryCellClocks)} {p2 : List AtomicPoolEntry}
    {h2 : List (Nat × DenseTime)} {o : ConcThreadState} {mc ma : MoView}
    {hb hfa : HbClock} {mx : Bool} :
    tryConcStepV2 (arcProg arcFenceTerm)
        (stB b cb ab (syncCm 2) cc ⟨2, i2, c2, p2, h2⟩ o
          (fr1 5 0 arLd)
          mc ma hb hfa .active mx) ⟨tidOf b, .stepNormal⟩ =
      some (.step
        (stB b cb ab (syncCm 2) cc ⟨2, i2, c2, p2, h2⟩ o [] mc ma
          (hbTick hb (tidOf b)) hfa (.finished (retOut cb ab)) mx)) :=
  na_ret2 b (body := arcBody arcFenceTerm) rfl arBB5 naPoint_return rfl rfl

/-- `fence(Acquire)`: every choice of the thread joins its acquire view
and its acquire clock into its current view and clock. -/
theorem ar_fence (b : Bool) {cb ab : Nat} {cm : CallerMemory}
    {cc : List (Nat × MemoryCellClocks)} {i2 : MemoryCellClocks}
    {c2 : List (Nat × MemoryCellClocks)} {p2 : List AtomicPoolEntry}
    {h2 : List (Nat × DenseTime)} {o : ConcThreadState} {mc ma : MoView}
    {hb hfa : HbClock} {mx : Bool}
    {mc' : MoView} (a : ConcThreadAction)
    (hMc : moViewJoin mc ma = mc') :
    tryConcStepV2 (arcProg arcFenceTerm)
        (stB b cb ab cm cc ⟨2, i2, c2, p2, h2⟩ o (fr1 3 0 arLg) mc ma hb hfa
          .active mx)
        ⟨tidOf b, a⟩ =
      some (.step
        (stB b cb ab cm cc ⟨2, i2, c2, p2, h2⟩ o (fr1 4 0 arLg) mc' ma
          (hbTick (hbJoin hb hfa) (tidOf b)) hfa .active mx)) := by
  subst hMc
  cases b with
  | false =>
    exact fence_step (rest := []) a rfl rfl rfl rfl arBB3 rfl rfl rfl rfl
      rfl rfl rfl rfl rfl rfl rfl
  | true =>
    exact fence_step (rest := []) a rfl rfl rfl rfl arBB3 rfl rfl rfl rfl
      rfl rfl rfl rfl rfl rfl rfl

/-- The `fetch_sub(1, Release)` step of the thread at position `b` is
the continuation of the gated primitive. -/
theorem ar_sub_at (b : Bool) {cb ab : Nat} {cm : CallerMemory}
    {cc : List (Nat × MemoryCellClocks)} {e2 : AllocConcExtra}
    {o : ConcThreadState} {mc ma : MoView} {hb hfa : HbClock} {mx : Bool}
    {m : Nat} {f t : DenseTime} {sp : Bool} :
    tryConcStepV2 (arcProg arcFenceTerm)
        (stB b cb ab cm cc e2 o (fr1 1 1 arLs) mc ma hb hfa
          .active mx)
        ⟨tidOf b, .atomicSelect m f t sp⟩ =
      fetchRmwFinish byteTy (tidOf b) (arcBody arcFenceTerm)
        ⟨0, 1, 1, arLs, none, none, none⟩
        (stB b cb ab cm cc e2 o (fr1 1 1 arLs) mc ma hb hfa
          .active mx)
        (mkTh (tidOf b) (fr1 1 1 arLs) mc ma hb hfa .active mx)
        arLs [] ⟨5, []⟩ (some 2)
        (applyAtomicRmwGated (tidOf b) .release 2 0 1 m t arcNext
          (stB b cb ab cm cc e2 o (fr1 1 1 arLs) mc ma hb hfa
          .active mx)
          (mkTh (tidOf b) (fr1 1 1 arLs) mc ma hb hfa .active mx)) :=
  match b with
  | false =>
    fetchSub_at (rest := []) rfl rfl rfl rfl arBB1 rfl rfl rfl rfl rfl rfl
      rfl rfl rfl rfl rfl rfl rfl
  | true =>
    fetchSub_at (rest := []) rfl rfl rfl rfl arBB1 rfl rfl rfl rfl rfl rfl
      rfl rfl rfl rfl rfl rfl rfl

theorem ar_sub_normal (b : Bool) {cb ab : Nat} {cm : CallerMemory}
    {cc : List (Nat × MemoryCellClocks)} {e2 : AllocConcExtra}
    {o : ConcThreadState} {mc ma : MoView} {hb hfa : HbClock} {mx : Bool} :
    tryConcStepV2 (arcProg arcFenceTerm)
        (stB b cb ab cm cc e2 o (fr1 1 1 arLs) mc ma hb hfa
          .active mx)
        ⟨tidOf b, .stepNormal⟩ = none :=
  match b with
  | false =>
    fetchSub_at_normal (rest := [])
      (th := mkTh 0 (fr1 1 1 arLs) mc ma hb hfa .active mx) rfl rfl rfl rfl
      arBB1 rfl rfl rfl rfl rfl rfl rfl rfl rfl
  | true =>
    fetchSub_at_normal (rest := [])
      (th := mkTh 1 (fr1 1 1 arLs) mc ma hb hfa .active mx) rfl rfl rfl rfl
      arBB1 rfl rfl rfl rfl rfl rfl rfl rfl rfl

/-- The first decrement: the first atomic access of the word reads the
seeded count `2` and writes `1` at `(tsA, t]`. -/
theorem ar_sub0_some (b : Bool) {cb : Nat} {cm : CallerMemory}
    {cc : List (Nat × MemoryCellClocks)} {o : ConcThreadState}
    {mc ma : MoView} {hb hfa : HbClock} {mx : Bool}
    {f t : DenseTime} {sp : Bool} {h' : DenseTime}
    {mc' ma' rel' : MoView}
    (hO : o.scFenced = false)
    (hG : (!DenseTime.le (moViewGet mc aW) tsA || !DenseTime.lt tsA t ||
      !disjointFromPool tsA t [seedMsg 2]) = false)
    (hMax : DenseTime.lt tsA t = true)
    (hH : DenseTime.max tsA t = h')
    (hMc : moViewSet mc aW t = mc')
    (hMa : moViewJoin ma [] = ma')
    (hRel : moViewJoin [] (moViewSet mc aW t) = rel') :
    tryConcStepV2 (arcProg arcFenceTerm)
        (stB b cb 2 cm cc atomEx0 o (fr1 1 1 arLs) mc ma hb hfa
          .active mx)
        ⟨tidOf b, .atomicSelect 0 f t sp⟩ =
      some (.step
        (stB b cb 1 cm cc
          (atomEx (hbSet [] (tidOf b) (hbGet hb (tidOf b)))
            (hbSet [] (tidOf b) (hbGet hb (tidOf b)))
            [seedMsg 2, mkMsg tsA t 1 rel' (hbJoin [] hb)] h') o
          (fr1 2 0 arLd) mc' ma'
          (hbTick hb (tidOf b)) (hbJoin hfa []) .active (mx || true))) := by
  subst hH
  subst hMc
  subst hMa
  subst hRel
  cases b with
  | false =>
    exact (ar_sub_at false).trans
      (fetchRmwFinish_step
        (rmwPrim0_some (fenced2 false rfl hO) hG rfl hMax)
        rfl rfl rfl rfl rfl)
  | true =>
    exact (ar_sub_at true).trans
      (fetchRmwFinish_step
        (rmwPrim0_some (fenced2 true rfl hO) hG rfl hMax)
        rfl rfl rfl rfl rfl)

theorem ar_sub0_none (b : Bool) {cb : Nat} {cm : CallerMemory}
    {cc : List (Nat × MemoryCellClocks)} {o : ConcThreadState}
    {mc ma : MoView} {hb hfa : HbClock} {mx : Bool}
    {f t : DenseTime} {sp : Bool}
    (hO : o.scFenced = false)
    (hG : (!DenseTime.le (moViewGet mc aW) tsA || !DenseTime.lt tsA t ||
      !disjointFromPool tsA t [seedMsg 2]) = true) :
    tryConcStepV2 (arcProg arcFenceTerm)
        (stB b cb 2 cm cc atomEx0 o (fr1 1 1 arLs) mc ma hb hfa
          .active mx)
        ⟨tidOf b, .atomicSelect 0 f t sp⟩ = none := by
  cases b with
  | false =>
    exact (ar_sub_at false).trans
      (fetchRmwFinish_none (rmwPrim0_none (fenced2 false rfl hO) hG))
  | true =>
    exact (ar_sub_at true).trans
      (fetchRmwFinish_none (rmwPrim0_none (fenced2 true rfl hO) hG))

theorem ar_sub0_none_idx (b : Bool) {cb : Nat} {cm : CallerMemory}
    {cc : List (Nat × MemoryCellClocks)} {o : ConcThreadState}
    {mc ma : MoView} {hb hfa : HbClock} {mx : Bool}
    {i : Nat} {f t : DenseTime} {sp : Bool}
    (hO : o.scFenced = false) :
    tryConcStepV2 (arcProg arcFenceTerm)
        (stB b cb 2 cm cc atomEx0 o (fr1 1 1 arLs) mc ma hb hfa
          .active mx)
        ⟨tidOf b, .atomicSelect (i + 1) f t sp⟩ = none := by
  cases b with
  | false =>
    exact (ar_sub_at false).trans
      (fetchRmwFinish_none (rmwPrim0_none_idx (fenced2 false rfl hO)))
  | true =>
    exact (ar_sub_at true).trans
      (fetchRmwFinish_none (rmwPrim0_none_idx (fenced2 true rfl hO)))

/-- The second decrement: a `fetch_sub` that reads a message holding the
count `1` and writes `0` at `(mt, t]` above every pool timestamp. -/
theorem ar_sub_some (b : Bool) {cb ab : Nat} {cm : CallerMemory}
    {cc : List (Nat × MemoryCellClocks)} {rv wv : HbClock}
    {msgs : List AtomicMsgInterval} {h : DenseTime} {o : ConcThreadState}
    {mc ma : MoView} {hb hfa : HbClock} {mx : Bool}
    {i : Nat} {f t mf mt : DenseTime} {sp : Bool} {rel : MoView}
    {rhb : HbClock} {h' : DenseTime} {mc' ma' rel' : MoView}
    (hO : o.scFenced = false)
    (hMsg : listGet? msgs i = some (mkMsg mf mt 1 rel rhb))
    (hG : (!DenseTime.le (moViewGet mc aW) mt || !DenseTime.lt mt t ||
      !disjointFromPool mt t msgs) = false)
    (hMax : DenseTime.lt (maxPoolToTs msgs) t = true)
    (hH : DenseTime.max h t = h')
    (hMc : moViewSet mc aW t = mc')
    (hMa : moViewJoin ma rel = ma')
    (hRel : moViewJoin rel (moViewSet mc aW t) = rel') :
    tryConcStepV2 (arcProg arcFenceTerm)
        (stB b cb ab cm cc (atomEx rv wv msgs h) o
          (fr1 1 1 arLs) mc ma hb hfa .active mx)
        ⟨tidOf b, .atomicSelect i f t sp⟩ =
      some (.step
        (stB b cb 0 cm cc
          (atomEx (hbSet rv (tidOf b) (hbGet hb (tidOf b)))
            (hbSet wv (tidOf b) (hbGet hb (tidOf b)))
            (msgs ++ [mkMsg mt t 0 rel' (hbJoin rhb hb)]) h') o
          (fr1 2 0 arLg) mc' ma'
          (hbTick hb (tidOf b)) (hbJoin hfa rhb) .active (mx || true))) := by
  subst hH
  subst hMc
  subst hMa
  subst hRel
  cases b with
  | false =>
    exact (ar_sub_at false).trans
      (fetchRmwFinish_step
        (rmwPrim_some (fenced2 false rfl hO) hMsg hG rfl hMax)
        rfl rfl rfl rfl rfl)
  | true =>
    exact (ar_sub_at true).trans
      (fetchRmwFinish_step
        (rmwPrim_some (fenced2 true rfl hO) hMsg hG rfl hMax)
        rfl rfl rfl rfl rfl)

theorem ar_sub_none (b : Bool) {cb ab : Nat} {cm : CallerMemory}
    {cc : List (Nat × MemoryCellClocks)} {rv wv : HbClock}
    {msgs : List AtomicMsgInterval} {h : DenseTime} {o : ConcThreadState}
    {mc ma : MoView} {hb hfa : HbClock} {mx : Bool}
    {i : Nat} {f t : DenseTime} {sp : Bool} {msg : AtomicMsgInterval}
    (hO : o.scFenced = false)
    (hMsg : listGet? msgs i = some msg)
    (hG : (!DenseTime.le (moViewGet mc aW) msg.toTs ||
      !DenseTime.lt msg.toTs t ||
      !disjointFromPool msg.toTs t msgs) = true) :
    tryConcStepV2 (arcProg arcFenceTerm)
        (stB b cb ab cm cc (atomEx rv wv msgs h) o
          (fr1 1 1 arLs) mc ma hb hfa .active mx)
        ⟨tidOf b, .atomicSelect i f t sp⟩ = none := by
  cases b with
  | false =>
    exact (ar_sub_at false).trans
      (fetchRmwFinish_none (rmwPrim_none (fenced2 false rfl hO) hMsg hG))
  | true =>
    exact (ar_sub_at true).trans
      (fetchRmwFinish_none (rmwPrim_none (fenced2 true rfl hO) hMsg hG))

theorem ar_sub_none_idx (b : Bool) {cb ab : Nat} {cm : CallerMemory}
    {cc : List (Nat × MemoryCellClocks)} {rv wv : HbClock}
    {msgs : List AtomicMsgInterval} {h : DenseTime} {o : ConcThreadState}
    {mc ma : MoView} {hb hfa : HbClock} {mx : Bool}
    {i : Nat} {f t : DenseTime} {sp : Bool}
    (hO : o.scFenced = false)
    (hMsg : listGet? msgs i = none) :
    tryConcStepV2 (arcProg arcFenceTerm)
        (stB b cb ab cm cc (atomEx rv wv msgs h) o
          (fr1 1 1 arLs) mc ma hb hfa .active mx)
        ⟨tidOf b, .atomicSelect i f t sp⟩ = none := by
  cases b with
  | false =>
    exact (ar_sub_at false).trans
      (fetchRmwFinish_none
        (rmwPrim_none_idx (fenced2 false rfl hO) hMsg))
  | true =>
    exact (ar_sub_at true).trans
      (fetchRmwFinish_none
        (rmwPrim_none_idx (fenced2 true rfl hO) hMsg))

/-! ## 22. `ArcCountCore`: State Family and Invariant

Before the first `fetch_sub`, a reachable state of the two-thread arc
harness is `arPre i j` (a closed state). Afterwards it is
`arSt x xs ys P`: thread `tidOf x` decremented first (`2 -> 1`) at
`tsR q1`, the other thread is at `ys`, and, once it has decremented
(`1 -> 0`), its timestamp is `tsR q2`. -/

/-- Program point of a thread before its `fetch_sub`: `c0`
`UnsafeCell::get`, `c1` payload read, `c2` `fetch_sub`. -/
inductive ArC where
  | c0 | c1 | c2

/-- Program point of the first decrementer: `d1` switch, `d2` return,
`d3` finished. -/
inductive ArD where
  | d1 | d2 | d3

/-- Program point of the last decrementer: `g1` switch, `g2`
`fence(Acquire)`, `g3` payload write, `g4` return, `g5` finished. -/
inductive ArG where
  | g1 | g2 | g3 | g4 | g5

/-- Program point of the thread that does not decrement first. -/
inductive ArY where
  | c (i : ArC)
  | g (j : ArG)

/-- Symbolic parameters of an arc state. -/
structure ArP where
  q1 : PosDyadic
  q2 : PosDyadic
  cbx : Nat
  abx : Nat
  cby : Nat
  aby : Nat

/-- The thread has read the payload. -/
@[expose] def ArC.rd : ArC → Bool
  | .c0 => false
  | .c1 => false
  | .c2 => true

/-- The thread has run `fence(Acquire)`. -/
@[expose] def ArG.fen : ArG → Bool
  | .g1 => false
  | .g2 => false
  | .g3 => true
  | .g4 => true
  | .g5 => true

/-- The thread has written the payload. -/
@[expose] def ArG.wr : ArG → Bool
  | .g1 => false
  | .g2 => false
  | .g3 => false
  | .g4 => true
  | .g5 => true

@[expose] noncomputable def arFrC : ArC → List FrameState
  | .c0 => fr1 0 0 (arLoc unin unin unin)
  | .c1 => fr1 1 0 (arLoc (imm cellPtr) unin unin)
  | .c2 => fr1 1 1 arLs

@[expose] def arCkC : ArC → Nat
  | .c0 => 1
  | .c1 => 2
  | .c2 => 3

@[expose] noncomputable def arFrD : ArD → List FrameState
  | .d1 => fr1 2 0 arLd
  | .d2 => fr1 5 0 arLd
  | .d3 => []

@[expose] def arCkD : ArD → Nat
  | .d1 => 4
  | .d2 => 5
  | .d3 => 6

@[expose] noncomputable def arStD (cb ab : Nat) : ArD → ConcThreadStatus
  | .d1 => .active
  | .d2 => .active
  | .d3 => .finished (retOut cb ab)

@[expose] noncomputable def arFrG : ArG → List FrameState
  | .g1 => fr1 2 0 arLg
  | .g2 => fr1 3 0 arLg
  | .g3 => fr1 4 0 arLg
  | .g4 => fr1 4 1 arLg
  | .g5 => []

@[expose] def arCkG : ArG → Nat
  | .g1 => 4
  | .g2 => 5
  | .g3 => 6
  | .g4 => 7
  | .g5 => 8

@[expose] noncomputable def arStG (cb ab : Nat) : ArG → ConcThreadStatus
  | .g1 => .active
  | .g2 => .active
  | .g3 => .active
  | .g4 => .active
  | .g5 => .finished (retOut cb ab)

/-- Thread state at position `b` before its `fetch_sub`. -/
@[expose] noncomputable def arTC (b : Bool) (i : ArC) : ConcThreadState :=
  mkTh (tidOf b) (arFrC i) [] [] (hbv b (arCkC i)) [] .active false

/-- Thread state of the first decrementer. -/
@[expose] noncomputable def arTX (x : Bool) (xs : ArD) (P : ArP) :
    ConcThreadState :=
  mkTh (tidOf x) (arFrD xs) (vw1 (tsR P.q1)) [] (hbv x (arCkD xs)) []
    (arStD P.cbx P.abx xs) true

/-- Thread state of the other thread. After its `fetch_sub` it holds the
release view and the release clock of the first decrement in its acquire
view and clock; `fence(Acquire)` joins them into its current view and
clock. -/
@[expose] noncomputable def arTY (x : Bool) (ys : ArY) (P : ArP) :
    ConcThreadState :=
  match ys with
  | .c i => arTC (!x) i
  | .g j =>
    mkTh (tidOf (!x)) (arFrG j)
      (match j.fen with
       | false => vw1 (tsR P.q2)
       | true => vw2 (tsR P.q2))
      (vw1 (tsR P.q1))
      (match j.fen with
       | false => hbv (!x) (arCkG j)
       | true => hbw x 3 (arCkG j))
      (hbv x 3) (arStG P.cby P.aby j) true

@[expose] def arCb (ys : ArY) : Nat :=
  match ys with
  | .c _ => 0
  | .g j =>
    (match j.wr with
     | false => 0
     | true => 9)

@[expose] def arAb (ys : ArY) : Nat :=
  match ys with
  | .c _ => 1
  | .g _ => 0

/-- Cell clocks of the payload: the non-atomic reads of both threads,
until the last decrementer writes. -/
@[expose] noncomputable def arCc (x : Bool) (ys : ArY) :
    List (Nat × MemoryCellClocks) :=
  match ys with
  | .c i =>
    [(0, ⟨(0, 0),
      (match i.rd with
       | false => hbv x 2
       | true => hbw x 2 2), none⟩)]
  | .g j =>
    (match j.wr with
     | false => [(0, ⟨(0, 0), hbw x 2 2, none⟩)]
     | true => [(0, ⟨(tidOf (!x), 6), [], none⟩)])

/-- Atomic read clock and atomic write clock of the word. -/
@[expose] def arVv (x : Bool) (ys : ArY) : HbClock :=
  match ys with
  | .c _ => hbv x 3
  | .g _ => hbw x 3 3

@[expose] noncomputable def arMsgs (x : Bool) (ys : ArY) (P : ArP) :
    List AtomicMsgInterval :=
  seedMsg 2 :: mkMsg tsA (tsR P.q1) 1 (vw1 (tsR P.q1)) (hbv x 3) ::
    (match ys with
     | .c _ => []
     | .g _ =>
       [mkMsg (tsR P.q1) (tsR P.q2) 0 [(aW, tsR P.q2), (aW, tsR P.q1)]
          (hbw x 3 3)])

@[expose] def arHw (ys : ArY) (P : ArP) : DenseTime :=
  match ys with
  | .c _ => tsR P.q1
  | .g _ => tsR P.q2

/-- The arc state in which the thread at position `x` decremented first
and is at `xs`, and the other thread is at `ys`. -/
@[expose] noncomputable def arSt (x : Bool) (xs : ArD) (ys : ArY)
    (P : ArP) : ConcurrentState :=
  stE (arCb ys) (arAb ys) (syncCm 2) (arCc x ys)
    (atomEx (arVv x ys) (arVv x ys) (arMsgs x ys P) (arHw ys P))
    (pair x (arTX x xs P) (arTY x ys P))

/-- Cell clocks of the payload before the first `fetch_sub`. -/
@[expose] noncomputable def arCcPre (i j : ArC) :
    List (Nat × MemoryCellClocks) :=
  match i.rd, j.rd with
  | false, false => []
  | true, false => [(0, ⟨(0, 0), [2], none⟩)]
  | false, true => [(0, ⟨(0, 0), [0, 2], none⟩)]
  | true, true => [(0, ⟨(0, 0), [2, 2], none⟩)]

/-- The arc state before the first `fetch_sub`, with thread `0` at `i`
and thread `1` at `j`. -/
@[expose] noncomputable def arPre (i j : ArC) : ConcurrentState :=
  stE 0 2 (syncCm 2) (arCcPre i j) atomEx0 [arTC false i, arTC true j]

/-- Side condition of `arSt x xs ys P`: the second decrement is above the
first. -/
@[expose] def ArOk (ys : ArY) (P : ArP) : Prop :=
  match ys with
  | .c _ => True
  | .g _ => PosDyadic.lt P.q1 P.q2 = true

/-- Invariant of the arc harness. -/
@[expose] def ArInv (s : ConcurrentState) : Prop :=
  (∃ i j : ArC, s = arPre i j) ∨
    ∃ (x : Bool) (xs : ArD) (ys : ArY) (P : ArP),
      ArOk ys P ∧ s = arSt x xs ys P

theorem arTC_fen (b : Bool) (i : ArC) : (arTC b i).scFenced = false := rfl

theorem arTY_fen (x : Bool) (ys : ArY) (P : ArP) :
    (arTY x ys P).scFenced = false := by
  cases ys <;> rfl

theorem arTX_fen (x : Bool) (xs : ArD) (P : ArP) :
    (arTX x xs P).scFenced = false := rfl

/-- The initial state of the arc harness is `arPre .c0 .c0`. -/
theorem arcS0_eq : arcS0 arcFenceTerm = arPre .c0 .c0 := rfl

@[expose] def arP0 (q : PosDyadic) : ArP := ⟨q, .mid, 0, 0, 0, 0⟩

/-! ## 23. `ArcCountCore`: Rows of the Invariant -/

/-- No second `fetch_sub` re-reads the seeded count `2`: its write
interval would be empty or overlap the first decrement `(tsA, tsR q]`. -/
theorem ar_guard0 (q : PosDyadic) (r : MoView) (c : HbClock)
    (rest : List AtomicMsgInterval) :
    ∀ t : DenseTime,
      (!DenseTime.le (moViewGet [] aW) (seedMsg 2).toTs ||
        !DenseTime.lt (seedMsg 2).toTs t ||
        !disjointFromPool (seedMsg 2).toTs t
          (seedMsg 2 :: mkMsg tsA (tsR q) 1 r c :: rest)) = true
  | .bot => rfl
  | .pos .mid => rfl
  | .pos (.left _) => rfl
  | .pos (.right _) => rfl

/-- The second `fetch_sub` is enabled at `(tsR q, tsR (.right q)]`. -/
theorem ar_guard1 (q : PosDyadic) (r : MoView) (c : HbClock) :
    (!DenseTime.le (moViewGet [] aW) (tsR q) ||
      !DenseTime.lt (tsR q) (tsR (.right q)) ||
      !disjointFromPool (tsR q) (tsR (.right q))
        [seedMsg 2, mkMsg tsA (tsR q) 1 r c]) = false :=
  or3_intro rfl (posLt_right_self q)
    (disjointFromPool_cons rfl
      (disjointFromPool_cons (intervalsOverlap_after _ _ _)
        (disjointFromPool_nil _ _)))

/-! ### Rows of the first decrementer -/

theorem ar_rowX_d1 (x : Bool) (ys : ArY) (P : ArP) (hOk : ArOk ys P) :
    ThRow (arcProg arcFenceTerm) (arSt x .d1 ys P) (tidOf x) ArInv :=
  match x with
  | false =>
    ThRow.na (ar_p2d false)
      (na_sel2 false (body := arcBody arcFenceTerm) rfl arBB2 naPoint_switch)
      (.inr ⟨false, .d2, ys, P, hOk, rfl⟩)
  | true =>
    ThRow.na (ar_p2d true)
      (na_sel2 true (body := arcBody arcFenceTerm) rfl arBB2 naPoint_switch)
      (.inr ⟨true, .d2, ys, P, hOk, rfl⟩)

theorem ar_rowX_d2 (x : Bool) (ys : ArY) (P : ArP) (hOk : ArOk ys P) :
    ThRow (arcProg arcFenceTerm) (arSt x .d2 ys P) (tidOf x) ArInv :=
  match x with
  | false =>
    ThRow.na (ar_p5 false)
      (na_sel2 false (body := arcBody arcFenceTerm) rfl arBB5 naPoint_return)
      (.inr ⟨false, .d3, ys, { P with cbx := arCb ys, abx := arAb ys }, hOk,
        rfl⟩)
  | true =>
    ThRow.na (ar_p5 true)
      (na_sel2 true (body := arcBody arcFenceTerm) rfl arBB5 naPoint_return)
      (.inr ⟨true, .d3, ys, { P with cbx := arCb ys, abx := arAb ys }, hOk,
        rfl⟩)

theorem ar_rowX_d3 (x : Bool) (ys : ArY) (P : ArP) :
    ThRow (arcProg arcFenceTerm) (arSt x .d3 ys P) (tidOf x) ArInv :=
  ThRow.done (fin2 x _) (fun _ _ _ _ => fin2 x _) (fin2_inactive x)

theorem ar_rowX (x : Bool) (xs : ArD) (ys : ArY) (P : ArP)
    (hOk : ArOk ys P) :
    ThRow (arcProg arcFenceTerm) (arSt x xs ys P) (tidOf x) ArInv :=
  match xs with
  | .d1 => ar_rowX_d1 x ys P hOk
  | .d2 => ar_rowX_d2 x ys P hOk
  | .d3 => ar_rowX_d3 x ys P

/-! ### Rows of the other thread -/

theorem ar_rowY_c0 (x : Bool) (xs : ArD) (P : ArP)
    (hOk : ArOk (.c .c0) P) :
    ThRow (arcProg arcFenceTerm) (arSt x xs (.c .c0) P) (tidOf (!x)) ArInv :=
  match x with
  | false =>
    ThRow.na (ar_p0 true)
      (na_sel2 true (body := arcBody arcFenceTerm) rfl arBB0 naPoint_cellGet)
      (.inr ⟨false, xs, .c .c1, P, hOk, rfl⟩)
  | true =>
    ThRow.na (ar_p0 false)
      (na_sel2 false (body := arcBody arcFenceTerm) rfl arBB0 naPoint_cellGet)
      (.inr ⟨true, xs, .c .c1, P, hOk, rfl⟩)

theorem ar_rowY_c1 (x : Bool) (xs : ArD) (P : ArP)
    (hOk : ArOk (.c .c1) P) :
    ThRow (arcProg arcFenceTerm) (arSt x xs (.c .c1) P) (tidOf (!x)) ArInv :=
  match x with
  | false =>
    ThRow.na (ar_p1 true rfl)
      (na_sel2 true (body := arcBody arcFenceTerm) rfl arBB1 (.inl rfl))
      (.inr ⟨false, xs, .c .c2, P, hOk, rfl⟩)
  | true =>
    ThRow.na (ar_p1 false rfl)
      (na_sel2 false (body := arcBody arcFenceTerm) rfl arBB1 (.inl rfl))
      (.inr ⟨true, xs, .c .c2, P, hOk, rfl⟩)

/-- The second `fetch_sub`: every enabled choice reads the first
decrement and writes a timestamp `tsR q2` above it. No choice re-reads the
seeded count. -/
theorem ar_rowY_c2 (x : Bool) (xs : ArD) (P : ArP)
    (_ : ArOk (.c .c2) P) :
    ThRow (arcProg arcFenceTerm) (arSt x xs (.c .c2) P) (tidOf (!x)) ArInv :=
  match x with
  | false =>
    ThRow.atomic (ar_sub_normal true)
      (fun m _ t _ r =>
        match m with
        | 0 => fun hr =>
          (none_ne_some hr
            (ar_sub_none true (arTX_fen false xs P) (msg := seedMsg 2) rfl
              (ar_guard0 P.q1 _ _ _ t))).elim
        | 1 => fun hr =>
          match hG : (!DenseTime.le (moViewGet [] aW) (tsR P.q1) ||
              !DenseTime.lt (tsR P.q1) t ||
              !disjointFromPool (tsR P.q1) t
                (arMsgs false (.c .c2) P)) with
          | true =>
            (none_ne_some hr
              (ar_sub_none true (arTX_fen false xs P)
                (msg := mkMsg tsA (tsR P.q1) 1 (vw1 (tsR P.q1))
                  (hbv false 3)) rfl hG)).elim
          | false =>
            match ltR_inv P.q1 t (or3_false hG).2.1 with
            | ⟨q2, ht, h12⟩ => by
              subst ht
              exact ⟨_, eq_step_of_try hr
                (ar_sub_some true (arTX_fen false xs P) (mf := tsA)
                  (mt := tsR P.q1)
                  (rel := vw1 (tsR P.q1)) (rhb := hbv false 3)
                  rfl hG h12 (maxR_of_lt h12) rfl rfl
                  (vset1 (maxR_of_gt h12))),
                .inr ⟨false, xs, .g .g1, { P with q2 := q2 }, h12, rfl⟩⟩
        | _ + 2 => fun hr =>
          (none_ne_some hr
            (ar_sub_none_idx true (arTX_fen false xs P) rfl)).elim)
      ⟨1, .bot, tsR (.right P.q1), false,
        isSome_of_step
          (ar_sub_some true (arTX_fen false xs P) (mf := tsA) (mt := tsR P.q1)
                  (rel := vw1 (tsR P.q1)) (rhb := hbv false 3)
            rfl (ar_guard1 P.q1 _ _) (posLt_right_self P.q1)
            (maxR_of_lt (posLt_right_self P.q1)) rfl rfl
            (vset1 (maxR_of_gt (posLt_right_self P.q1))))⟩
  | true =>
    ThRow.atomic (ar_sub_normal false)
      (fun m _ t _ r =>
        match m with
        | 0 => fun hr =>
          (none_ne_some hr
            (ar_sub_none false (arTX_fen true xs P) (msg := seedMsg 2) rfl
              (ar_guard0 P.q1 _ _ _ t))).elim
        | 1 => fun hr =>
          match hG : (!DenseTime.le (moViewGet [] aW) (tsR P.q1) ||
              !DenseTime.lt (tsR P.q1) t ||
              !disjointFromPool (tsR P.q1) t
                (arMsgs true (.c .c2) P)) with
          | true =>
            (none_ne_some hr
              (ar_sub_none false (arTX_fen true xs P)
                (msg := mkMsg tsA (tsR P.q1) 1 (vw1 (tsR P.q1))
                  (hbv true 3)) rfl hG)).elim
          | false =>
            match ltR_inv P.q1 t (or3_false hG).2.1 with
            | ⟨q2, ht, h12⟩ => by
              subst ht
              exact ⟨_, eq_step_of_try hr
                (ar_sub_some false (arTX_fen true xs P) (mf := tsA)
                  (mt := tsR P.q1)
                  (rel := vw1 (tsR P.q1)) (rhb := hbv true 3)
                  rfl hG h12 (maxR_of_lt h12) rfl rfl
                  (vset1 (maxR_of_gt h12))),
                .inr ⟨true, xs, .g .g1, { P with q2 := q2 }, h12, rfl⟩⟩
        | _ + 2 => fun hr =>
          (none_ne_some hr
            (ar_sub_none_idx false (arTX_fen true xs P) rfl)).elim)
      ⟨1, .bot, tsR (.right P.q1), false,
        isSome_of_step
          (ar_sub_some false (arTX_fen true xs P) (mf := tsA) (mt := tsR P.q1)
                  (rel := vw1 (tsR P.q1)) (rhb := hbv true 3)
            rfl (ar_guard1 P.q1 _ _) (posLt_right_self P.q1)
            (maxR_of_lt (posLt_right_self P.q1)) rfl rfl
            (vset1 (maxR_of_gt (posLt_right_self P.q1))))⟩

theorem ar_rowY_g1 (x : Bool) (xs : ArD) (P : ArP)
    (hOk : ArOk (.g .g1) P) :
    ThRow (arcProg arcFenceTerm) (arSt x xs (.g .g1) P) (tidOf (!x)) ArInv :=
  match x with
  | false =>
    ThRow.na (ar_p2g true)
      (na_sel2 true (body := arcBody arcFenceTerm) rfl arBB2 naPoint_switch)
      (.inr ⟨false, xs, .g .g2, P, hOk, rfl⟩)
  | true =>
    ThRow.na (ar_p2g false)
      (na_sel2 false (body := arcBody arcFenceTerm) rfl arBB2 naPoint_switch)
      (.inr ⟨true, xs, .g .g2, P, hOk, rfl⟩)

/-- The `Release`-to-`Acquire` handoff: `fence(Acquire)` joins the
release clock of the first decrement into the clock of the last
decrementer. -/
theorem ar_rowY_g2 (x : Bool) (xs : ArD) (P : ArP)
    (hOk : ArOk (.g .g2) P) :
    ThRow (arcProg arcFenceTerm) (arSt x xs (.g .g2) P) (tidOf (!x)) ArInv :=
  match x with
  | false =>
    ThRow.any (fun a => ar_fence true a (vset1 (maxR_of_lt hOk)))
      (.inr ⟨false, xs, .g .g3, P, hOk, rfl⟩)
  | true =>
    ThRow.any (fun a => ar_fence false a (vset1 (maxR_of_lt hOk)))
      (.inr ⟨true, xs, .g .g3, P, hOk, rfl⟩)

/-- The final payload write of the last decrementer does not race
with the payload read that the first decrementer took before its
`Release` decrement. -/
theorem ar_rowY_g3 (x : Bool) (xs : ArD) (P : ArP)
    (hOk : ArOk (.g .g3) P) :
    ThRow (arcProg arcFenceTerm) (arSt x xs (.g .g3) P) (tidOf (!x)) ArInv :=
  match x with
  | false =>
    ThRow.na (ar_p4 true rfl)
      (na_sel2 true (body := arcBody arcFenceTerm) rfl arBB4 (.inl rfl))
      (.inr ⟨false, xs, .g .g4, P, hOk, rfl⟩)
  | true =>
    ThRow.na (ar_p4 false rfl)
      (na_sel2 false (body := arcBody arcFenceTerm) rfl arBB4 (.inl rfl))
      (.inr ⟨true, xs, .g .g4, P, hOk, rfl⟩)

theorem ar_rowY_g4 (x : Bool) (xs : ArD) (P : ArP)
    (hOk : ArOk (.g .g4) P) :
    ThRow (arcProg arcFenceTerm) (arSt x xs (.g .g4) P) (tidOf (!x)) ArInv :=
  match x with
  | false =>
    ThRow.na (ar_p4r true)
      (na_sel2 true (body := arcBody arcFenceTerm) rfl arBB4 naPoint_return)
      (.inr ⟨false, xs, .g .g5,
        { P with cby := arCb (.g .g4), aby := arAb (.g .g4) }, hOk, rfl⟩)
  | true =>
    ThRow.na (ar_p4r false)
      (na_sel2 false (body := arcBody arcFenceTerm) rfl arBB4 naPoint_return)
      (.inr ⟨true, xs, .g .g5,
        { P with cby := arCb (.g .g4), aby := arAb (.g .g4) }, hOk, rfl⟩)

theorem ar_rowY_g5 (x : Bool) (xs : ArD) (P : ArP) :
    ThRow (arcProg arcFenceTerm) (arSt x xs (.g .g5) P) (tidOf (!x)) ArInv :=
  match x with
  | false =>
    ThRow.done (fin2 true _) (fun _ _ _ _ => fin2 true _)
      (fin2_inactive true)
  | true =>
    ThRow.done (fin2 false _) (fun _ _ _ _ => fin2 false _)
      (fin2_inactive false)

theorem ar_rowY (x : Bool) (xs : ArD) (ys : ArY) (P : ArP)
    (hOk : ArOk ys P) :
    ThRow (arcProg arcFenceTerm) (arSt x xs ys P) (tidOf (!x)) ArInv :=
  match ys, hOk with
  | .c .c0, hOk => ar_rowY_c0 x xs P hOk
  | .c .c1, hOk => ar_rowY_c1 x xs P hOk
  | .c .c2, hOk => ar_rowY_c2 x xs P hOk
  | .g .g1, hOk => ar_rowY_g1 x xs P hOk
  | .g .g2, hOk => ar_rowY_g2 x xs P hOk
  | .g .g3, hOk => ar_rowY_g3 x xs P hOk
  | .g .g4, hOk => ar_rowY_g4 x xs P hOk
  | .g .g5, _ => ar_rowY_g5 x xs P

/-! ### Rows before the first `fetch_sub` -/

/-- Row of thread `0` before the first `fetch_sub`: it takes the payload
pointer, reads the payload, or decrements `2 -> 1` at a timestamp
`tsR q`. -/
theorem ar_pre_row0 : ∀ i j : ArC,
    ThRow (arcProg arcFenceTerm) (arPre i j) 0 ArInv
  | .c0, .c0 =>
    ThRow.na (ar_p0 false)
      (na_sel2 false (body := arcBody arcFenceTerm) rfl arBB0 naPoint_cellGet)
      (.inl ⟨.c1, .c0, rfl⟩)
  | .c0, .c1 =>
    ThRow.na (ar_p0 false)
      (na_sel2 false (body := arcBody arcFenceTerm) rfl arBB0 naPoint_cellGet)
      (.inl ⟨.c1, .c1, rfl⟩)
  | .c0, .c2 =>
    ThRow.na (ar_p0 false)
      (na_sel2 false (body := arcBody arcFenceTerm) rfl arBB0 naPoint_cellGet)
      (.inl ⟨.c1, .c2, rfl⟩)
  | .c1, .c0 =>
    ThRow.na (ar_p1 false rfl)
      (na_sel2 false (body := arcBody arcFenceTerm) rfl arBB1 (.inl rfl))
      (.inl ⟨.c2, .c0, rfl⟩)
  | .c1, .c1 =>
    ThRow.na (ar_p1 false rfl)
      (na_sel2 false (body := arcBody arcFenceTerm) rfl arBB1 (.inl rfl))
      (.inl ⟨.c2, .c1, rfl⟩)
  | .c1, .c2 =>
    ThRow.na (ar_p1 false rfl)
      (na_sel2 false (body := arcBody arcFenceTerm) rfl arBB1 (.inl rfl))
      (.inl ⟨.c2, .c2, rfl⟩)
  | .c2, .c0 =>
    ThRow.atomic (ar_sub_normal false)
      (fun m _ t _ r =>
        match m with
        | 0 => fun hr =>
          match hG : (!DenseTime.le (moViewGet [] aW) tsA ||
              !DenseTime.lt tsA t ||
              !disjointFromPool tsA t [seedMsg 2]) with
          | true =>
            (none_ne_some hr
              (ar_sub0_none false (arTC_fen true .c0) hG)).elim
          | false =>
            match ltA_inv t (or3_false hG).2.1 with
            | ⟨q, ht⟩ => by
              subst ht
              exact ⟨_, eq_step_of_try hr
                (ar_sub0_some false (arTC_fen true .c0) hG rfl rfl rfl rfl rfl),
                .inr ⟨false, .d1, .c .c0, arP0 q, True.intro, rfl⟩⟩
        | _ + 1 => fun hr =>
          (none_ne_some hr (ar_sub0_none_idx false (arTC_fen true .c0))).elim)
      ⟨0, .bot, tsB, false,
        isSome_of_step
          (ar_sub0_some false (arTC_fen true .c0) rfl rfl rfl rfl rfl rfl)⟩
  | .c2, .c1 =>
    ThRow.atomic (ar_sub_normal false)
      (fun m _ t _ r =>
        match m with
        | 0 => fun hr =>
          match hG : (!DenseTime.le (moViewGet [] aW) tsA ||
              !DenseTime.lt tsA t ||
              !disjointFromPool tsA t [seedMsg 2]) with
          | true =>
            (none_ne_some hr
              (ar_sub0_none false (arTC_fen true .c1) hG)).elim
          | false =>
            match ltA_inv t (or3_false hG).2.1 with
            | ⟨q, ht⟩ => by
              subst ht
              exact ⟨_, eq_step_of_try hr
                (ar_sub0_some false (arTC_fen true .c1) hG rfl rfl rfl rfl rfl),
                .inr ⟨false, .d1, .c .c1, arP0 q, True.intro, rfl⟩⟩
        | _ + 1 => fun hr =>
          (none_ne_some hr (ar_sub0_none_idx false (arTC_fen true .c1))).elim)
      ⟨0, .bot, tsB, false,
        isSome_of_step
          (ar_sub0_some false (arTC_fen true .c1) rfl rfl rfl rfl rfl rfl)⟩
  | .c2, .c2 =>
    ThRow.atomic (ar_sub_normal false)
      (fun m _ t _ r =>
        match m with
        | 0 => fun hr =>
          match hG : (!DenseTime.le (moViewGet [] aW) tsA ||
              !DenseTime.lt tsA t ||
              !disjointFromPool tsA t [seedMsg 2]) with
          | true =>
            (none_ne_some hr
              (ar_sub0_none false (arTC_fen true .c2) hG)).elim
          | false =>
            match ltA_inv t (or3_false hG).2.1 with
            | ⟨q, ht⟩ => by
              subst ht
              exact ⟨_, eq_step_of_try hr
                (ar_sub0_some false (arTC_fen true .c2) hG rfl rfl rfl rfl rfl),
                .inr ⟨false, .d1, .c .c2, arP0 q, True.intro, rfl⟩⟩
        | _ + 1 => fun hr =>
          (none_ne_some hr (ar_sub0_none_idx false (arTC_fen true .c2))).elim)
      ⟨0, .bot, tsB, false,
        isSome_of_step
          (ar_sub0_some false (arTC_fen true .c2) rfl rfl rfl rfl rfl rfl)⟩

/-- Row of thread `1` before the first `fetch_sub`. -/
theorem ar_pre_row1 : ∀ i j : ArC,
    ThRow (arcProg arcFenceTerm) (arPre i j) 1 ArInv
  | .c0, .c0 =>
    ThRow.na (ar_p0 true)
      (na_sel2 true (body := arcBody arcFenceTerm) rfl arBB0 naPoint_cellGet)
      (.inl ⟨.c0, .c1, rfl⟩)
  | .c0, .c1 =>
    ThRow.na (ar_p1 true rfl)
      (na_sel2 true (body := arcBody arcFenceTerm) rfl arBB1 (.inl rfl))
      (.inl ⟨.c0, .c2, rfl⟩)
  | .c0, .c2 =>
    ThRow.atomic (ar_sub_normal true)
      (fun m _ t _ r =>
        match m with
        | 0 => fun hr =>
          match hG : (!DenseTime.le (moViewGet [] aW) tsA ||
              !DenseTime.lt tsA t ||
              !disjointFromPool tsA t [seedMsg 2]) with
          | true =>
            (none_ne_some hr
              (ar_sub0_none true (arTC_fen false .c0) hG)).elim
          | false =>
            match ltA_inv t (or3_false hG).2.1 with
            | ⟨q, ht⟩ => by
              subst ht
              exact ⟨_, eq_step_of_try hr
                (ar_sub0_some true (arTC_fen false .c0) hG rfl rfl rfl rfl rfl),
                .inr ⟨true, .d1, .c .c0, arP0 q, True.intro, rfl⟩⟩
        | _ + 1 => fun hr =>
          (none_ne_some hr (ar_sub0_none_idx true (arTC_fen false .c0))).elim)
      ⟨0, .bot, tsB, false,
        isSome_of_step
          (ar_sub0_some true (arTC_fen false .c0) rfl rfl rfl rfl rfl rfl)⟩
  | .c1, .c0 =>
    ThRow.na (ar_p0 true)
      (na_sel2 true (body := arcBody arcFenceTerm) rfl arBB0 naPoint_cellGet)
      (.inl ⟨.c1, .c1, rfl⟩)
  | .c1, .c1 =>
    ThRow.na (ar_p1 true rfl)
      (na_sel2 true (body := arcBody arcFenceTerm) rfl arBB1 (.inl rfl))
      (.inl ⟨.c1, .c2, rfl⟩)
  | .c1, .c2 =>
    ThRow.atomic (ar_sub_normal true)
      (fun m _ t _ r =>
        match m with
        | 0 => fun hr =>
          match hG : (!DenseTime.le (moViewGet [] aW) tsA ||
              !DenseTime.lt tsA t ||
              !disjointFromPool tsA t [seedMsg 2]) with
          | true =>
            (none_ne_some hr
              (ar_sub0_none true (arTC_fen false .c1) hG)).elim
          | false =>
            match ltA_inv t (or3_false hG).2.1 with
            | ⟨q, ht⟩ => by
              subst ht
              exact ⟨_, eq_step_of_try hr
                (ar_sub0_some true (arTC_fen false .c1) hG rfl rfl rfl rfl rfl),
                .inr ⟨true, .d1, .c .c1, arP0 q, True.intro, rfl⟩⟩
        | _ + 1 => fun hr =>
          (none_ne_some hr (ar_sub0_none_idx true (arTC_fen false .c1))).elim)
      ⟨0, .bot, tsB, false,
        isSome_of_step
          (ar_sub0_some true (arTC_fen false .c1) rfl rfl rfl rfl rfl rfl)⟩
  | .c2, .c0 =>
    ThRow.na (ar_p0 true)
      (na_sel2 true (body := arcBody arcFenceTerm) rfl arBB0 naPoint_cellGet)
      (.inl ⟨.c2, .c1, rfl⟩)
  | .c2, .c1 =>
    ThRow.na (ar_p1 true rfl)
      (na_sel2 true (body := arcBody arcFenceTerm) rfl arBB1 (.inl rfl))
      (.inl ⟨.c2, .c2, rfl⟩)
  | .c2, .c2 =>
    ThRow.atomic (ar_sub_normal true)
      (fun m _ t _ r =>
        match m with
        | 0 => fun hr =>
          match hG : (!DenseTime.le (moViewGet [] aW) tsA ||
              !DenseTime.lt tsA t ||
              !disjointFromPool tsA t [seedMsg 2]) with
          | true =>
            (none_ne_some hr
              (ar_sub0_none true (arTC_fen false .c2) hG)).elim
          | false =>
            match ltA_inv t (or3_false hG).2.1 with
            | ⟨q, ht⟩ => by
              subst ht
              exact ⟨_, eq_step_of_try hr
                (ar_sub0_some true (arTC_fen false .c2) hG rfl rfl rfl rfl rfl),
                .inr ⟨true, .d1, .c .c2, arP0 q, True.intro, rfl⟩⟩
        | _ + 1 => fun hr =>
          (none_ne_some hr (ar_sub0_none_idx true (arTC_fen false .c2))).elim)
      ⟨0, .bot, tsB, false,
        isSome_of_step
          (ar_sub0_some true (arTC_fen false .c2) rfl rfl rfl rfl rfl rfl)⟩

/-! ## 24. `ArcCountCore`: Full Positive Claim -/

theorem ar_rows : ∀ s : ConcurrentState, ArInv s →
    SymRow2 (arcProg arcFenceTerm) s ArInv
  | _, .inl ⟨i, j, h⟩ =>
    h ▸ ⟨ar_pre_row0 i j, ar_pre_row1 i j,
      big2 false, big2_inactive false⟩
  | _, .inr ⟨false, xs, ys, P, hOk, h⟩ =>
    h ▸ ⟨ar_rowX false xs ys P hOk, ar_rowY false xs ys P hOk,
      big2 false, big2_inactive false⟩
  | _, .inr ⟨true, xs, ys, P, hOk, h⟩ =>
    h ▸ ⟨ar_rowY true xs ys P hOk, ar_rowX true xs ys P hOk,
      big2 true, big2_inactive true⟩

/-- All-prefix safety of the two-thread arc harness from the count `2`,
over every interleaving and every message, timestamp, and
spurious-failure choice. -/
theorem arc_wellFormed :
    ConcWellFormedFromV2 (arcProg arcFenceTerm) (arcS0 arcFenceTerm) :=
  wellFormed_of_symRows ArInv (.inl ⟨.c0, .c0, arcS0_eq⟩) ar_rows

/-- Full positive claim for `ArcCountCore` with `fence(Acquire)`: for
either order of the two decrements and every pair of timestamps, the last
decrementer's `fence(Acquire)` orders its payload write after the payload
read of the first decrementer, and no reachable state faults, through the
states in which both threads have returned. -/
theorem arcClient_arcFenceTerm_claim :
    ConcurrentClientClaim (arcClient arcFenceTerm) :=
  pinned_claim (arcProg arcFenceTerm) (fun _ => 0) (syncCm 2) syncArgss
    (arcEntries arcFenceTerm) (arcS0 arcFenceTerm)
    (arc_valid_entry arcFenceTerm) rfl rfl rfl arc_wellFormed

end Anneal.WeakMem.ConcurrentClientProofCanaries

end
