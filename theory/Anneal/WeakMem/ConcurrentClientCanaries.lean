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

public section

namespace Anneal.WeakMem.ConcurrentClientCanaries

open Trusted.MirAst Trusted.MirSemantics Trusted.Concurrency
open Trusted.Framework
open Anneal.WeakMem.MirWpBridge

/-!
# `ConcurrentClientClaim` Canaries (`Anneal.WeakMem.ConcurrentClientCanaries`)

Positive and negative controls for the closed concurrent claim root
`Trusted.Concurrency.ConcurrentClientClaim`. Every program below is a
hand-written `Trusted.MirAst.Program`, and every execution fact is checked
on the real machine (`tryConcStepV2`, `ConcStepV2`, `ConcReachesV2`), not on
a model of it.

## Coverage

1. **Claim boundary.**
   - `retClient_claim`, `shareAtomicClient_claim`, `shareCellClient_claim`:
     the claim is inhabited by two-thread clients that disclose
     `.unbridgedSemantics "concurrent_mir_v2"`. These proofs cover every
     interleaving and every scheduler choice, for bodies that only return.
   - `retClientVacuous_rejected`: a contradictory precondition refutes the
     claim.
   - `claim_requires_unbridged_gap`, `retClientNoGap_rejected`,
     `retClientOtherGaps_rejected`: a gap ledger without
     `.unbridgedSemantics "concurrent_mir_v2"` refutes the claim.
   - `alias_mut_*_rejected`, `disjoint_mut_mut_admitted`,
     `alias_atomic_atomic_admitted`, `alias_cell_cell_admitted`:
     `ValidConcurrentEntryArgsV2` rejects a `&mut` argument of one thread
     that aliases a reference argument of another thread, and admits
     shared `&Atomic` and `&UnsafeCell` references to one allocation.
   - `racyClient_refuted`: two threads writing one `UnsafeCell<u8>` without
     synchronization reach `FaultKind.undefined`, which refutes the claim.
2. **Mutants of synchronization primitives** (models of
   `tests/corpora/weakmem/*_mutant.rs`). Each mutant is statically admitted
   and has a valid entry, and a replayed trace reaches `FaultKind.undefined`
   on a non-atomic access, which refutes the claim:
   - `lockMutant_refuted`, `lockAnyMutant_refuted`: `RawSpinLock` with the
     lock `compare_exchange` weakened from `Acquire` to `Relaxed`.
   - `onceMutant_refuted`: `AtomicOnceU64` with the publication weakened
     from `Release` to `Relaxed`.
   - `arcMutant_refuted`: `ArcCountCore` without `fence(Acquire)` before
     the final write.
   - `seqMutant_refuted`: `SeqLock` with a non-atomic payload read.

## What this module does not prove

- **No positive `ConcurrentClientClaim` proof for `RawSpinLock`,
  `AtomicOnceU64`, or `ArcCountCore`.** For the correctly synchronized
  variant of each primitive this module proves only that it is statically
  admitted, that its entry is valid, and that the one schedule on which its
  mutant faults instead runs to completion without a fault
  (`lock_schedule_completes`, `once_schedule_completes`,
  `arc_schedule_completes`), plus one contended schedule each for the lock
  and the once cell (`lock_contended_schedule_completes`,
  `once_contended_schedule_completes`). These are single schedules. A
  claim proof needs an invariant over all interleavings and all timestamp
  and message choices of the atomic accesses, which this module does not
  contain.
- The primitive models are hand-written, not captured from the fixtures.
  They use `u8` words, pass the atomic word and the payload cell as two
  separate references instead of one `&self`, and run each operation once
  without a retry loop. The `SeqLock` writer is specialized to one write
  from sequence number `0`.
- Every refuted client has exactly two threads and, except
  `lockAnyMutant_refuted`, a precondition pinned to one caller memory and
  one argument list (`pinnedSpec`). `not_claim_of_traceFault` refutes any
  other specification whose precondition admits the same entry.
-/

/-! ## 1. Trace Replay and Claim-Refutation Infrastructure -/

/-- A choice that `tryConcStepV2` accepts is a `ConcStepV2` step. -/
theorem concStepV2_of_try {p : Program} {s : ConcurrentState}
    {c : ConcChoice} {r : StepResult ConcurrentState TerminalOut}
    (h : tryConcStepV2 p s c = some r) : ConcStepV2 p s r := by
  refine ⟨c, Or.inl ?_, ?_⟩
  · rw [h]; rfl
  · change evalConcChoiceCore (tryConcStepV2 p) c s = r
    dsimp only [evalConcChoiceCore]
    rw [h]

/-- One replay step of `traceFault`: continue on `.step`, report `.fault`,
and give up on `.done` or a choice that is not enabled. -/
@[expose] noncomputable def traceFaultStep
    (next : ConcurrentState → Option FaultKind) :
    Option (StepResult ConcurrentState TerminalOut) → Option FaultKind
  | some (.step s') => next s'
  | some (.fault k) => some k
  | some (.done _) => none
  | none => none

/-- Replay the scheduler choices `tr` from `s` on the real machine
(`tryConcStepV2`) and return the fault kind of the first faulting step.
Returns `none` if a choice is not enabled or the trace ends without a
fault. -/
@[expose] noncomputable def traceFault (p : Program) :
    List ConcChoice → ConcurrentState → Option FaultKind
  | [], _ => none
  | c :: rest, s => traceFaultStep (traceFault p rest) (tryConcStepV2 p s c)

/-- Replay the scheduler choices `tr` from `s` and return the state they
reach, or `none` if any choice is not enabled, faults, or finishes. -/
@[expose] noncomputable def traceEnd (p : Program) :
    List ConcChoice → ConcurrentState → Option ConcurrentState
  | [], s => some s
  | c :: rest, s =>
    match tryConcStepV2 p s c with
    | some (.step s') => traceEnd p rest s'
    | some (.fault _) => none
    | some (.done _) => none
    | none => none

/-- A trace that `traceFault` replays to `some k` is a real execution: its
prefix is a `ConcReachesV2` path and its last choice is a `ConcStepV2` step
to `.fault k`. -/
theorem traceFault_sound (p : Program) (k : FaultKind) :
    ∀ (tr : List ConcChoice) (s : ConcurrentState),
      traceFault p tr s = some k →
      ∃ s', ConcReachesV2 p s s' ∧ ConcStepV2 p s' (.fault k)
  | [], _, h => nomatch h
  | c :: rest, s, h => by
    have h' : traceFaultStep (traceFault p rest) (tryConcStepV2 p s c) =
        some k := h
    cases hTry : tryConcStepV2 p s c with
    | none => rw [hTry] at h'; nomatch h'
    | some r =>
      rw [hTry] at h'
      cases r with
      | step s' =>
        let ⟨s'', hReach, hFault⟩ := traceFault_sound p k rest s' h'
        exact ⟨s'', concReachesCore_trans
          (.tail (.refl s) (concStepV2_of_try hTry)) hReach, hFault⟩
      | done o => nomatch h'
      | fault k' =>
        have hk : k' = k := Option.some.inj h'
        exact ⟨s, .refl s, hk ▸ concStepV2_of_try hTry⟩

/-- A trace that `traceEnd` replays to `some s'` is a `ConcReachesV2`
path. -/
theorem traceEnd_sound (p : Program) :
    ∀ (tr : List ConcChoice) (s s' : ConcurrentState),
      traceEnd p tr s = some s' → ConcReachesV2 p s s'
  | [], s, s', h => Option.some.inj h ▸ .refl s
  | c :: rest, s, s', h => by
    cases hTry : tryConcStepV2 p s c with
    | none => simp only [traceEnd, hTry] at h; nomatch h
    | some r =>
      cases r with
      | step s₁ =>
        simp only [traceEnd, hTry] at h
        exact concReachesCore_trans
          (.tail (.refl s) (concStepV2_of_try hTry))
          (traceEnd_sound p rest s₁ s' h)
      | done o => simp only [traceEnd, hTry] at h; nomatch h
      | fault k' => simp only [traceEnd, hTry] at h; nomatch h

/-- A replayed fault trace refutes all-prefix safety from its start state. -/
theorem not_wellFormed_of_traceFault {p : Program} {s₀ : ConcurrentState}
    {tr : List ConcChoice} {k : FaultKind}
    (h : traceFault p tr s₀ = some k) : ¬ ConcWellFormedFromV2 p s₀ :=
  fun hwf =>
    let ⟨s', hReach, hFault⟩ := traceFault_sound p k tr s₀ h
    hwf s' hReach k hFault

/-- Introduction rule for `ValidConcurrentEntryArgsV2` from the resolved
thread entries and its seven component checks. -/
theorem validConcArgs_intro {p : Program} {n : Nat}
    {h : ConcurrentHarnessSpec n} {cm : CallerMemory}
    {argss : List (List Val)} {entries : List ConcThreadEntry}
    (hlen : argss.length = n)
    (hres : resolveConcEntries p h.threadEntry 0 argss = some entries)
    (hcm : validCallerMemory cm = true)
    (hmatch : concEntriesArgsMatchV2 entries = true)
    (hdyn : tyListHasDynV2 (concEntriesParamTys entries) = false)
    (hraw : tyListHasRawPtrV2 (concEntriesParamTys entries) = false)
    (hrefs : refsValidInMemList (entryMemoryWithCaller cm)
      (concEntriesParamTys entries) (concEntriesArgs entries) = true)
    (hspans : spansPairwiseDisjoint
      (valueAccessSpansList (entryMemoryWithCaller cm)
        (concEntriesParamTys entries) (concEntriesArgs entries)) = true)
    (hown : ownedTreeOkV2 (entryMemoryWithCaller cm)
      (concEntriesParamTys entries) (concEntriesArgs entries) = true) :
    ValidConcurrentEntryArgsV2 p h cm argss := by
  refine And.intro hlen ?_
  rw [hres]
  exact ⟨hcm, hmatch, hdyn, hraw, hrefs, hspans, hown⟩

/-- `ValidConcurrentEntryArgsV2` implies that the access spans of all
threads' arguments, concatenated in thread order, are pairwise disjoint. -/
theorem validConcArgs_spans {p : Program} {n : Nat}
    {h : ConcurrentHarnessSpec n} {cm : CallerMemory}
    {argss : List (List Val)} {entries : List ConcThreadEntry}
    (hres : resolveConcEntries p h.threadEntry 0 argss = some entries)
    (hv : ValidConcurrentEntryArgsV2 p h cm argss) :
    spansPairwiseDisjoint
      (valueAccessSpansList (entryMemoryWithCaller cm)
        (concEntriesParamTys entries) (concEntriesArgs entries)) = true := by
  have h2 := hv.2
  rw [hres] at h2
  exact h2.2.2.2.2.2.1

/-- Refutation rule for `ConcurrentClientClaim`: one valid entry that
satisfies the precondition and has a replayed trace to a fault refutes the
claim. -/
theorem not_claim_of_traceFault (c : ConcurrentClient) (n : Nat)
    (hn : c.spec.minThreads ≤ n) (cm : CallerMemory)
    (argss : List (List Val)) (entries : List ConcThreadEntry)
    (s₀ : ConcurrentState) (tr : List ConcChoice) (k : FaultKind)
    (hpre : (c.spec.harness n hn).pre cm argss)
    (hvalid : ValidConcurrentEntryArgsV2 c.program (c.spec.harness n hn)
      cm argss)
    (hres : resolveConcEntries c.program (c.spec.harness n hn).threadEntry
      0 argss = some entries)
    (hinit : initConcStateV2 cm entries = .ok s₀)
    (htrace : traceFault c.program tr s₀ = some k) :
    ¬ ConcurrentClientClaim c := by
  intro hclaim
  let ⟨entries', hres', _, hwf⟩ := hclaim.2.2.1 n hn cm argss hvalid.1 hpre
  have hE : entries' = entries := Option.some.inj (hres'.symm.trans hres)
  let ⟨s₀', hinit', hwf'⟩ := hwf hvalid
  rw [hE] at hinit'
  have hS : s₀' = s₀ := Except.ok.inj (hinit'.symm.trans hinit)
  rw [hS] at hwf'
  exact not_wellFormed_of_traceFault htrace hwf'

/-- The gap ledger every canary client discloses. -/
@[expose] def concGaps : List DisclosedGap :=
  [.unbridgedSemantics "concurrent_mir_v2"]

/-- Client specification pinned to one entry: at least two threads, thread
`tid` enters body `entry tid`, and the precondition admits exactly the
shared caller memory `cm₀` and the per-thread argument lists `argss₀`. The
harness is a fixed-`N` harness with `N = argss₀.length`.

Pinning the precondition makes a refutation as strong as possible (the
client is unsafe even on this one valid entry) and a proof as weak as
possible (it covers only this one entry). -/
@[expose] def pinnedSpec (entry : ThreadId → DefId) (cm₀ : CallerMemory)
    (argss₀ : List (List Val)) (gaps : List DisclosedGap) :
    ConcurrentClientSpec where
  minThreads := 2
  harness := fun _ _ =>
    { threadEntry := entry
      pre := fun cm argss => cm = cm₀ ∧ argss = argss₀ }
  gaps := gaps

/-- The two-thread harness instance of a `pinnedSpec` client. -/
@[expose] def pinnedHarness (entry : ThreadId → DefId) (cm₀ : CallerMemory)
    (argss₀ : List (List Val)) : ConcurrentHarnessSpec 2 :=
  (pinnedSpec entry cm₀ argss₀ concGaps).harness 2 (Nat.le_refl 2)

/-- Initial state of `entries` over `cm`, defaulting to `fallback` when
`initConcStateV2` rejects the entry. -/
@[expose] noncomputable def initOr (fallback : ConcurrentState)
    (cm : CallerMemory) (entries : List ConcThreadEntry) : ConcurrentState :=
  match initConcStateV2 cm entries with
  | .ok s => s
  | .error _ => fallback

/-- State reached by choice `c` from `s`, or `s` itself when `c` does not
take a `.step`. -/
@[expose] noncomputable def nextOf (p : Program) (s : ConcurrentState)
    (c : ConcChoice) : ConcurrentState :=
  match tryConcStepV2 p s c with
  | some (.step s') => s'
  | some (.done _) => s
  | some (.fault _) => s
  | none => s

/-- A state with no memory and no threads (the `initOr` fallback). -/
@[expose] noncomputable def emptyConcState : ConcurrentState :=
  { mem := entryMemoryWithCaller ⟨[]⟩, callerMem := ⟨[]⟩
    concExtras := [], threads := [], sGlobalSc := [], futexTable := [] }

/-- Refutation rule for `pinnedSpec` clients: a valid pinned entry with a
replayed fault trace from its initial state refutes the claim. -/
theorem pinned_refuted (prog : Program) (entry : ThreadId → DefId)
    (cm : CallerMemory) (argss : List (List Val))
    (gaps : List DisclosedGap) (entries : List ConcThreadEntry)
    (tr : List ConcChoice) (k : FaultKind)
    (hvalid : ValidConcurrentEntryArgsV2 prog
      (pinnedHarness entry cm argss) cm argss)
    (hres : resolveConcEntries prog entry 0 argss = some entries)
    (hinit : initConcStateV2 cm entries =
      .ok (initOr emptyConcState cm entries))
    (htrace : traceFault prog tr (initOr emptyConcState cm entries) =
      some k) :
    ¬ ConcurrentClientClaim ⟨prog, pinnedSpec entry cm argss gaps⟩ :=
  not_claim_of_traceFault ⟨prog, pinnedSpec entry cm argss gaps⟩ 2
    (Nat.le_refl 2) cm argss entries _ tr k (And.intro rfl rfl) hvalid
    hres hinit htrace

/-- Whether every thread of `s` is `.finished`. -/
@[expose] noncomputable def allFinishedB (s : ConcurrentState) : Bool :=
  s.threads.all (fun th =>
    match th.status with
    | .finished _ => true
    | .active => false
    | .waiting _ => false)

/-- Whether replaying `tr` from `s` takes every step without a fault and
ends with every thread `.finished`. -/
@[expose] noncomputable def traceCompletes (p : Program)
    (tr : List ConcChoice) (s : ConcurrentState) : Bool :=
  match traceEnd p tr s with
  | some s' => allFinishedB s'
  | none => false

/-- A schedule that `traceCompletes` is a fault-free `ConcReachesV2` path to
a state in which every thread is `.finished`. -/
theorem traceCompletes_sound {p : Program} {tr : List ConcChoice}
    {s : ConcurrentState} (h : traceCompletes p tr s = true) :
    ∃ s', ConcReachesV2 p s s' ∧ allFinishedB s' = true := by
  unfold traceCompletes at h
  cases hEnd : traceEnd p tr s with
  | none => rw [hEnd] at h; nomatch h
  | some s' =>
    rw [hEnd] at h
    exact ⟨s', traceEnd_sound p tr s s' hEnd, h⟩

/-! ## 2. Finite Two-Thread Transition Tables -/

/-- Whether thread `tid` of `s` exists and is `.active`. -/
@[expose] noncomputable def threadActiveB (s : ConcurrentState)
    (tid : ThreadId) : Bool :=
  match listGet? s.threads tid with
  | some th =>
    (match th.status with
     | .active => true
     | .waiting _ => false
     | .finished _ => false)
  | none => false

theorem threadActiveB_of_active {s : ConcurrentState} {tid : ThreadId}
    {th : ConcThreadState} (hget : listGet? s.threads tid = some th)
    (hact : th.status = .active) : threadActiveB s tid = true := by
  unfold threadActiveB
  rw [hget]
  dsimp only
  rw [hact]

/-- Transition-table row of a two-thread state `s` whose threads sit at
non-atomic program points: `r0` and `r1` are the results of the `.stepNormal`
choice of threads `0` and `1`, every `.atomicSelect` choice and every choice
of a thread id `≥ 2` is not enabled, and each thread is either enabled or
not `.active`. -/
structure Row2 (p : Program) (s : ConcurrentState)
    (r0 r1 : Option (StepResult ConcurrentState TerminalOut)) : Prop where
  n0 : tryConcStepV2 p s ⟨0, .stepNormal⟩ = r0
  a0 : ∀ (m : Nat) (f t : DenseTime) (b : Bool),
    tryConcStepV2 p s ⟨0, .atomicSelect m f t b⟩ = none
  n1 : tryConcStepV2 p s ⟨1, .stepNormal⟩ = r1
  a1 : ∀ (m : Nat) (f t : DenseTime) (b : Bool),
    tryConcStepV2 p s ⟨1, .atomicSelect m f t b⟩ = none
  big : ∀ (n : Nat) (a : ConcThreadAction),
    tryConcStepV2 p s ⟨n + 2, a⟩ = none
  e0 : r0.isSome = true ∨ threadActiveB s 0 = false
  e1 : r1.isSome = true ∨ threadActiveB s 1 = false
  bigA : ∀ n : Nat, threadActiveB s (n + 2) = false

theorem Row2.try_elim {p : Program} {s : ConcurrentState}
    {r0 r1 : Option (StepResult ConcurrentState TerminalOut)}
    (row : Row2 p s r0 r1) :
    ∀ (c : ConcChoice) (r : StepResult ConcurrentState TerminalOut),
      tryConcStepV2 p s c = some r → r0 = some r ∨ r1 = some r
  | ⟨0, .stepNormal⟩, _, h => Or.inl (row.n0.symm.trans h)
  | ⟨0, .atomicSelect m f t b⟩, _, h =>
    nomatch (row.a0 m f t b).symm.trans h
  | ⟨1, .stepNormal⟩, _, h => Or.inr (row.n1.symm.trans h)
  | ⟨1, .atomicSelect m f t b⟩, _, h =>
    nomatch (row.a1 m f t b).symm.trans h
  | ⟨n + 2, a⟩, _, h => nomatch (row.big n a).symm.trans h

theorem Row2.enabled {p : Program} {s : ConcurrentState}
    {r0 r1 : Option (StepResult ConcurrentState TerminalOut)}
    (row : Row2 p s r0 r1) :
    ∀ (tid : ThreadId) (th : ConcThreadState),
      listGet? s.threads tid = some th → th.status = .active →
      HasEnabledConcAction (tryConcStepV2 p) s tid
  | 0, _, hget, hact =>
    match row.e0 with
    | .inl hs => ⟨.stepNormal, by rw [row.n0]; exact hs⟩
    | .inr hf => nomatch hf.symm.trans (threadActiveB_of_active hget hact)
  | 1, _, hget, hact =>
    match row.e1 with
    | .inl hs => ⟨.stepNormal, by rw [row.n1]; exact hs⟩
    | .inr hf => nomatch hf.symm.trans (threadActiveB_of_active hget hact)
  | n + 2, _, hget, hact =>
    nomatch (row.bigA n).symm.trans (threadActiveB_of_active hget hact)

/-- A row whose two results are not faults has no faulting `ConcStepV2`
step, including the fail-closed stuck-thread fault. -/
theorem Row2.no_fault {p : Program} {s : ConcurrentState}
    {r0 r1 : Option (StepResult ConcurrentState TerminalOut)}
    (row : Row2 p s r0 r1) (h0 : ∀ k, r0 ≠ some (.fault k))
    (h1 : ∀ k, r1 ≠ some (.fault k)) (k : FaultKind) :
    ¬ ConcStepV2 p s (.fault k) :=
  concStepCore_no_fault_of_invariant
    (fun c hc =>
      match row.try_elim c _ hc with
      | .inl h => h0 k h
      | .inr h => h1 k h)
    row.enabled

/-- Every `ConcStepV2` successor of a row's state is one of its two
results. -/
theorem Row2.step_elim {p : Program} {s s' : ConcurrentState}
    {r0 r1 : Option (StepResult ConcurrentState TerminalOut)}
    (row : Row2 p s r0 r1) (h : ConcStepV2 p s (.step s')) :
    r0 = some (.step s') ∨ r1 = some (.step s') := by
  let ⟨c, hc⟩ := concStepCore_elim h
  cases hc with
  | inl hTry => exact row.try_elim c _ hTry
  | inr hStuck => nomatch hStuck.1

/-- The `.stepNormal` choices of threads `0` and `1`. -/
@[expose] def stepT0 : ConcChoice := ⟨0, .stepNormal⟩
@[expose] def stepT1 : ConcChoice := ⟨1, .stepNormal⟩

/-- The five states of a two-thread harness in which each thread takes
exactly one `.stepNormal` step: the start state `s0`, the states after one
thread has stepped, and the states after both have stepped in either
order. -/
@[expose] def OneStepInv (p : Program) (s0 s : ConcurrentState) : Prop :=
  s = s0 ∨ s = nextOf p s0 stepT0 ∨ s = nextOf p s0 stepT1 ∨
    s = nextOf p (nextOf p s0 stepT0) stepT1 ∨
    s = nextOf p (nextOf p s0 stepT1) stepT0

/-- Transition tables of the five `OneStepInv` states: each thread steps
once and is then no longer `.active`. -/
structure OneStepRows (p : Program) (s0 : ConcurrentState) : Prop where
  r0 : Row2 p s0 (some (.step (nextOf p s0 stepT0)))
    (some (.step (nextOf p s0 stepT1)))
  rA : Row2 p (nextOf p s0 stepT0) none
    (some (.step (nextOf p (nextOf p s0 stepT0) stepT1)))
  rB : Row2 p (nextOf p s0 stepT1)
    (some (.step (nextOf p (nextOf p s0 stepT1) stepT0))) none
  rAB : Row2 p (nextOf p (nextOf p s0 stepT0) stepT1) none none
  rBA : Row2 p (nextOf p (nextOf p s0 stepT1) stepT0) none none

theorem OneStepRows.step {p : Program} {s0 : ConcurrentState}
    (rows : OneStepRows p s0) :
    ∀ (s s' : ConcurrentState), OneStepInv p s0 s →
      ConcStepV2 p s (.step s') → OneStepInv p s0 s'
  | _, _, .inl rfl, h =>
    match rows.r0.step_elim h with
    | .inl e => .inr (.inl (StepResult.step.inj (Option.some.inj e)).symm)
    | .inr e =>
      .inr (.inr (.inl (StepResult.step.inj (Option.some.inj e)).symm))
  | _, _, .inr (.inl rfl), h =>
    match rows.rA.step_elim h with
    | .inl e => nomatch e
    | .inr e =>
      .inr (.inr (.inr (.inl
        (StepResult.step.inj (Option.some.inj e)).symm)))
  | _, _, .inr (.inr (.inl rfl)), h =>
    match rows.rB.step_elim h with
    | .inl e =>
      .inr (.inr (.inr (.inr
        (StepResult.step.inj (Option.some.inj e)).symm)))
    | .inr e => nomatch e
  | _, _, .inr (.inr (.inr (.inl rfl))), h =>
    match rows.rAB.step_elim h with
    | .inl e => nomatch e
    | .inr e => nomatch e
  | _, _, .inr (.inr (.inr (.inr rfl))), h =>
    match rows.rBA.step_elim h with
    | .inl e => nomatch e
    | .inr e => nomatch e

theorem OneStepRows.no_fault {p : Program} {s0 : ConcurrentState}
    (rows : OneStepRows p s0) :
    ∀ (s : ConcurrentState), OneStepInv p s0 s →
      ∀ k : FaultKind, ¬ ConcStepV2 p s (.fault k)
  | _, .inl rfl, k =>
    rows.r0.no_fault (fun _ h => nomatch h) (fun _ h => nomatch h) k
  | _, .inr (.inl rfl), k =>
    rows.rA.no_fault (fun _ h => nomatch h) (fun _ h => nomatch h) k
  | _, .inr (.inr (.inl rfl)), k =>
    rows.rB.no_fault (fun _ h => nomatch h) (fun _ h => nomatch h) k
  | _, .inr (.inr (.inr (.inl rfl))), k =>
    rows.rAB.no_fault (fun _ h => nomatch h) (fun _ h => nomatch h) k
  | _, .inr (.inr (.inr (.inr rfl))), k =>
    rows.rBA.no_fault (fun _ h => nomatch h) (fun _ h => nomatch h) k

/-- All-prefix safety from `s0`, over every interleaving and every scheduler
choice, of a two-thread harness whose five states have `OneStepRows`. -/
theorem OneStepRows.wellFormed {p : Program} {s0 : ConcurrentState}
    (rows : OneStepRows p s0) : ConcWellFormedFromV2 p s0 :=
  fun s hReach =>
    rows.no_fault s
      (concReachesCore_invariant (OneStepInv p s0) (Or.inl rfl) rows.step s
        hReach)

/-! ## 3. Claim-Boundary Controls -/

/-- `u8` (`IntWidth.i8`, unsigned). -/
@[expose] noncomputable def byteTy : MirTy := .int .i8 false

/-- `fn entry() { return }`. -/
@[expose] noncomputable def retBody : Body where
  argumentCount := 0
  locals := [.unit]
  basicBlocks := [{ statements := [], terminator := .return_ }]
  identity := "canary::ret_entry"

@[expose] noncomputable def retProg : Program where
  scope := .unit
  pointerWidthBits := 64
  mirProfileVersion := 2
  bodies := [retBody]

@[expose] noncomputable def retEntries : List ConcThreadEntry :=
  [⟨0, retBody, []⟩, ⟨0, retBody, []⟩]

@[expose] noncomputable def retS0 : ConcurrentState :=
  initOr emptyConcState ⟨[]⟩ retEntries

theorem retRows : OneStepRows retProg retS0 :=
  ⟨⟨rfl, fun _ _ _ _ => rfl, rfl, fun _ _ _ _ => rfl, fun _ _ => rfl,
      Or.inl rfl, Or.inl rfl, fun _ => rfl⟩,
    ⟨rfl, fun _ _ _ _ => rfl, rfl, fun _ _ _ _ => rfl, fun _ _ => rfl,
      Or.inr rfl, Or.inl rfl, fun _ => rfl⟩,
    ⟨rfl, fun _ _ _ _ => rfl, rfl, fun _ _ _ _ => rfl, fun _ _ => rfl,
      Or.inl rfl, Or.inr rfl, fun _ => rfl⟩,
    ⟨rfl, fun _ _ _ _ => rfl, rfl, fun _ _ _ _ => rfl, fun _ _ => rfl,
      Or.inr rfl, Or.inr rfl, fun _ => rfl⟩,
    ⟨rfl, fun _ _ _ _ => rfl, rfl, fun _ _ _ _ => rfl, fun _ _ => rfl,
      Or.inr rfl, Or.inr rfl, fun _ => rfl⟩⟩

/-- All-prefix safety of the two-thread `retProg` harness, over every
interleaving and every scheduler choice. -/
theorem retProg_wellFormed : ConcWellFormedFromV2 retProg retS0 :=
  retRows.wellFormed

/-- Two-thread client over `retProg` with the empty caller memory. -/
@[expose] noncomputable def retClient : ConcurrentClient :=
  ⟨retProg, pinnedSpec (fun _ => 0) ⟨[]⟩ [[], []] concGaps⟩

theorem retClient_valid_entry :
    ValidConcurrentEntryArgsV2 retProg
      (pinnedHarness (fun _ => 0) ⟨[]⟩ [[], []]) ⟨[]⟩ [[], []] :=
  validConcArgs_intro (entries := retEntries) rfl rfl rfl rfl rfl rfl rfl
    rfl rfl

/-- Positive control: `ConcurrentClientClaim` is inhabited by a two-thread
client that discloses `.unbridgedSemantics "concurrent_mir_v2"`. -/
theorem retClient_claim : ConcurrentClientClaim retClient :=
  ⟨⟨rfl, List.Mem.head _⟩, rfl,
    fun _ _ cm argss _ hpre => by
      have hp : cm = ⟨[]⟩ ∧ argss = [[], []] := hpre
      cases hp with
      | intro h1 h2 =>
        subst h1; subst h2
        exact ⟨retEntries, rfl, rfl,
          fun _ => ⟨retS0, rfl, retProg_wellFormed⟩⟩,
    ⟨2, Nat.le_refl 2, ⟨[]⟩, [[], []], retClient_valid_entry, rfl,
      rfl⟩⟩

/-- Negative control: a specification that does not disclose
`.unbridgedSemantics "concurrent_mir_v2"` refutes the claim. -/
theorem claim_requires_unbridged_gap (c : ConcurrentClient)
    (h : ¬ DisclosedGap.unbridgedSemantics "concurrent_mir_v2" ∈
      c.spec.gaps) : ¬ ConcurrentClientClaim c :=
  fun hc =>
    have hg : "concurrent_mir_v2" = "concurrent_mir_v2" ∧
        DisclosedGap.unbridgedSemantics "concurrent_mir_v2" ∈ c.spec.gaps :=
      hc.1
    h hg.2

/-- `retClient` with an empty gap ledger. -/
@[expose] noncomputable def retClientNoGap : ConcurrentClient :=
  ⟨retProg, pinnedSpec (fun _ => 0) ⟨[]⟩ [[], []] []⟩

/-- `retClient` disclosing other gaps but not the unbridged semantics. -/
@[expose] noncomputable def retClientOtherGaps : ConcurrentClient :=
  ⟨retProg, pinnedSpec (fun _ => 0) ⟨[]⟩ [[], []]
    [.selectedUnitScope, .callerMemoryThreadIsolation "concurrent_mir_v2"]⟩

theorem retClientNoGap_rejected : ¬ ConcurrentClientClaim retClientNoGap :=
  claim_requires_unbridged_gap _ (fun h => nomatch h)

theorem retClientOtherGaps_rejected :
    ¬ ConcurrentClientClaim retClientOtherGaps :=
  claim_requires_unbridged_gap _ (fun h => by
    cases h with
    | tail _ h2 =>
      cases h2 with
      | tail _ h3 => nomatch h3)

/-- `retClient` with a contradictory precondition. -/
@[expose] noncomputable def retClientVacuous : ConcurrentClient :=
  ⟨retProg,
    { minThreads := 2
      harness := fun _ _ =>
        { threadEntry := fun _ => 0, pre := fun _ _ => False }
      gaps := concGaps }⟩

/-- Negative control: a contradictory precondition refutes the claim even
though the program, gap ledger, and license are those of `retClient`. -/
theorem retClientVacuous_rejected :
    ¬ ConcurrentClientClaim retClientVacuous :=
  concurrentClientClaim_rejects_vacuous_pre _ (fun _ _ _ _ h => h)

/-! ## 4. Shared Fixtures for Memory-Sharing Clients -/

@[expose] noncomputable def mutByteTy : MirTy := .ref .mut byteTy
@[expose] noncomputable def shrByteTy : MirTy := .ref .shared byteTy
/-- `&Atomic<u8>`. -/
@[expose] noncomputable def atomTy : MirTy := .ref .shared (.atomic byteTy)
/-- `&UnsafeCell<u8>`. -/
@[expose] noncomputable def cellTy : MirTy :=
  .ref .shared (.unsafeCell byteTy)
/-- `*mut u8`. -/
@[expose] noncomputable def rawTy : MirTy := .rawPtr .mut byteTy

@[expose] noncomputable def mkProg (bodies : List Body) : Program where
  scope := .unit
  pointerWidthBits := 64
  mirProfileVersion := 2
  bodies := bodies

/-- Caller memory with two one-byte allocations: allocation `1` (the
non-atomic payload, initially `0`) and allocation `2` (the atomic word,
initially `a`). -/
@[expose] noncomputable def syncCm (a : UInt8) : CallerMemory :=
  ⟨[{ allocId := 1, alignLog2 := 0, mutability := .mut
      bytes := [.init 0 none] },
    { allocId := 2, alignLog2 := 0, mutability := .mut
      bytes := [.init a none] }]⟩

/-- Pointer to offset `0` of allocation `a`. -/
@[expose] noncomputable def ptrTo (a : Nat) : Val :=
  .ptr ⟨some a, 0, .isize⟩

/-- Pointer to the payload byte (allocation `1`). -/
@[expose] noncomputable def cellPtr : Val := ptrTo 1
/-- Pointer to the atomic word (allocation `2`). -/
@[expose] noncomputable def atomPtr : Val := ptrTo 2

/-- `core::sync::atomic::Ordering` as a five-variant fieldless enum. -/
@[expose] noncomputable def ordTy : EnumTy :=
  { id := 900, discrWidth := .isize, discrSigned := true
    tagRepr := .scalar .i8 false, discriminants := [0, 1, 2, 3, 4] }

@[expose] noncomputable def ordOp (d : Nat) : Operand :=
  .constant ⟨.enum ordTy, .scalar (BitVec.ofNat 128 d)⟩

@[expose] noncomputable def ordRelaxed : Operand := ordOp 0
@[expose] noncomputable def ordRelease : Operand := ordOp 1
@[expose] noncomputable def ordAcquire : Operand := ordOp 2

/-- `const n_u8`. -/
@[expose] noncomputable def byteOp (n : Nat) : Operand :=
  .constant ⟨byteTy, .scalar (BitVec.ofNat 128 n)⟩

/-- `Result<u8, u8>` with a direct `u8` tag at offset `0` and the payload at
offset `1` (the layout shape of `Anneal.Stdlib.Result.resultUintTy`). -/
@[expose] noncomputable def resultByteTy : MirTy :=
  .adtEnum
    { id := 7001, size := 2, alignLog2 := 0, discrWidth := .isize
      discrSigned := true, discriminants := [0, 1], tagOffset := 0
      tagWidth := .i8, tagSigned := false, tagValidStart := 0
      tagValidEnd := 1, encoding := .direct }
    [.struct_
       { id := 7002, size := 2, alignLog2 := 0, fieldOffsets := [1] }
       [byteTy],
     .struct_
       { id := 7003, size := 2, alignLog2 := 0, fieldOffsets := [1] }
       [byteTy]]

/-- Timestamp of the seeded initial message of an atomic word, followed by
four later timestamps. -/
@[expose] def tsA : DenseTime := .pos .mid
@[expose] def tsB : DenseTime := .pos (.right .mid)
@[expose] def tsC : DenseTime := .pos (.right (.right .mid))
@[expose] def tsD : DenseTime := .pos (.right (.right (.right .mid)))
@[expose] def tsE : DenseTime :=
  .pos (.right (.right (.right (.right .mid))))

/-- Atomic choice of thread `tid`: read message `m`, write the interval
`(f, t]`, no spurious failure. -/
@[expose] def sel (tid m : Nat) (f t : DenseTime) : ConcChoice :=
  ⟨tid, .atomicSelect m f t false⟩

/-- Per-thread arguments `(&atomic, &cell)` shared by both threads. -/
@[expose] noncomputable def syncArgss : List (List Val) :=
  [[atomPtr, cellPtr], [atomPtr, cellPtr]]

/-! ## 5. Cross-Thread Entry-Argument Aliasing Controls -/

/-- `fn entry(_1: ty) { return }`. -/
@[expose] noncomputable def argBody (ty : MirTy) : Body where
  argumentCount := 1
  locals := [.unit, ty]
  basicBlocks := [{ statements := [], terminator := .return_ }]
  identity := "canary::arg_entry"

/-- Thread `0` enters `argBody t0` and thread `1` enters `argBody t1`. -/
@[expose] noncomputable def argProg (t0 t1 : MirTy) : Program :=
  mkProg [argBody t0, argBody t1]

@[expose] noncomputable def argEntries (t0 t1 : MirTy) (v0 v1 : Val) :
    List ConcThreadEntry :=
  [⟨0, argBody t0, [v0]⟩, ⟨1, argBody t1, [v1]⟩]

/-- Two-thread harness with `threadEntry tid = tid`. -/
@[expose] def argHarness : ConcurrentHarnessSpec 2 :=
  { threadEntry := fun tid => tid, pre := fun _ _ => True }

/-- Entry arguments whose concatenated access spans are not pairwise
disjoint are not valid. -/
theorem not_validConcArgs_of_spans {p : Program} {n : Nat}
    {h : ConcurrentHarnessSpec n} {cm : CallerMemory}
    {argss : List (List Val)} {entries : List ConcThreadEntry}
    (hres : resolveConcEntries p h.threadEntry 0 argss = some entries)
    (hspans : spansPairwiseDisjoint
      (valueAccessSpansList (entryMemoryWithCaller cm)
        (concEntriesParamTys entries) (concEntriesArgs entries)) = false) :
    ¬ ValidConcurrentEntryArgsV2 p h cm argss :=
  fun hv => nomatch hspans.symm.trans (validConcArgs_spans hres hv)

/-- Two threads holding `&mut u8` to the same byte are rejected. -/
theorem alias_mut_mut_rejected :
    ¬ ValidConcurrentEntryArgsV2 (argProg mutByteTy mutByteTy) argHarness
      (syncCm 0) [[cellPtr], [cellPtr]] :=
  not_validConcArgs_of_spans
    (entries := argEntries mutByteTy mutByteTy cellPtr cellPtr) rfl rfl

/-- The aliased `&mut u8` entry passes every check of
`ValidConcurrentEntryArgsV2` other than span disjointness, so
`alias_mut_mut_rejected` is caused by the aliasing alone. -/
theorem alias_mut_mut_other_checks_pass :
    validCallerMemory (syncCm 0) = true ∧
    concEntriesArgsMatchV2
      (argEntries mutByteTy mutByteTy cellPtr cellPtr) = true ∧
    refsValidInMemList (entryMemoryWithCaller (syncCm 0))
      (concEntriesParamTys (argEntries mutByteTy mutByteTy cellPtr cellPtr))
      (concEntriesArgs (argEntries mutByteTy mutByteTy cellPtr cellPtr)) =
      true ∧
    ownedTreeOkV2 (entryMemoryWithCaller (syncCm 0))
      (concEntriesParamTys (argEntries mutByteTy mutByteTy cellPtr cellPtr))
      (concEntriesArgs (argEntries mutByteTy mutByteTy cellPtr cellPtr)) =
      true :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- Two threads holding `&mut u8` to different bytes are admitted. -/
theorem disjoint_mut_mut_admitted :
    ValidConcurrentEntryArgsV2 (argProg mutByteTy mutByteTy) argHarness
      (syncCm 0) [[cellPtr], [atomPtr]] :=
  validConcArgs_intro
    (entries := argEntries mutByteTy mutByteTy cellPtr atomPtr)
    rfl rfl rfl rfl rfl rfl rfl rfl rfl

/-- `&mut u8` in one thread aliasing `&u8` in another is rejected. -/
theorem alias_mut_shared_rejected :
    ¬ ValidConcurrentEntryArgsV2 (argProg mutByteTy shrByteTy) argHarness
      (syncCm 0) [[cellPtr], [cellPtr]] :=
  not_validConcArgs_of_spans
    (entries := argEntries mutByteTy shrByteTy cellPtr cellPtr) rfl rfl

/-- `&mut u8` in one thread aliasing `&Atomic<u8>` in another is
rejected. -/
theorem alias_mut_atomic_rejected :
    ¬ ValidConcurrentEntryArgsV2 (argProg mutByteTy atomTy) argHarness
      (syncCm 0) [[cellPtr], [cellPtr]] :=
  not_validConcArgs_of_spans
    (entries := argEntries mutByteTy atomTy cellPtr cellPtr) rfl rfl

/-- `&mut u8` in one thread aliasing `&UnsafeCell<u8>` in another is
rejected. -/
theorem alias_mut_cell_rejected :
    ¬ ValidConcurrentEntryArgsV2 (argProg mutByteTy cellTy) argHarness
      (syncCm 0) [[cellPtr], [cellPtr]] :=
  not_validConcArgs_of_spans
    (entries := argEntries mutByteTy cellTy cellPtr cellPtr) rfl rfl

/-- Two threads sharing one `&Atomic<u8>` are admitted. -/
theorem alias_atomic_atomic_admitted :
    ValidConcurrentEntryArgsV2 (argProg atomTy atomTy) argHarness
      (syncCm 0) [[cellPtr], [cellPtr]] :=
  validConcArgs_intro (entries := argEntries atomTy atomTy cellPtr cellPtr)
    rfl rfl rfl rfl rfl rfl rfl rfl rfl

/-- Two threads sharing one `&UnsafeCell<u8>` are admitted. -/
theorem alias_cell_cell_admitted :
    ValidConcurrentEntryArgsV2 (argProg cellTy cellTy) argHarness
      (syncCm 0) [[cellPtr], [cellPtr]] :=
  validConcArgs_intro (entries := argEntries cellTy cellTy cellPtr cellPtr)
    rfl rfl rfl rfl rfl rfl rfl rfl rfl

/-- Both threads enter `argBody ty`. -/
@[expose] noncomputable def shareProg (ty : MirTy) : Program :=
  mkProg [argBody ty]

@[expose] noncomputable def shareArgss : List (List Val) :=
  [[atomPtr], [atomPtr]]

@[expose] noncomputable def shareEntries (ty : MirTy) :
    List ConcThreadEntry :=
  [⟨0, argBody ty, [atomPtr]⟩, ⟨0, argBody ty, [atomPtr]⟩]

@[expose] noncomputable def shareS0 (ty : MirTy) (a : UInt8) :
    ConcurrentState :=
  initOr emptyConcState (syncCm a) (shareEntries ty)

/-- Two threads that receive the same shared reference of type `ty` to
allocation `2` and return, for every initial value `a` of that allocation's
byte in `syncCm a`. -/
@[expose] noncomputable def shareClient (ty : MirTy) : ConcurrentClient :=
  ⟨shareProg ty,
    { minThreads := 2
      harness := fun _ _ =>
        { threadEntry := fun _ => 0
          pre := fun cm argss =>
            (∃ a : UInt8, cm = syncCm a) ∧ argss = shareArgss }
      gaps := concGaps }⟩

theorem shareAtomic_rows (a : UInt8) :
    OneStepRows (shareProg atomTy) (shareS0 atomTy a) :=
  ⟨⟨rfl, fun _ _ _ _ => rfl, rfl, fun _ _ _ _ => rfl, fun _ _ => rfl,
      Or.inl rfl, Or.inl rfl, fun _ => rfl⟩,
    ⟨rfl, fun _ _ _ _ => rfl, rfl, fun _ _ _ _ => rfl, fun _ _ => rfl,
      Or.inr rfl, Or.inl rfl, fun _ => rfl⟩,
    ⟨rfl, fun _ _ _ _ => rfl, rfl, fun _ _ _ _ => rfl, fun _ _ => rfl,
      Or.inl rfl, Or.inr rfl, fun _ => rfl⟩,
    ⟨rfl, fun _ _ _ _ => rfl, rfl, fun _ _ _ _ => rfl, fun _ _ => rfl,
      Or.inr rfl, Or.inr rfl, fun _ => rfl⟩,
    ⟨rfl, fun _ _ _ _ => rfl, rfl, fun _ _ _ _ => rfl, fun _ _ => rfl,
      Or.inr rfl, Or.inr rfl, fun _ => rfl⟩⟩

theorem shareCell_rows (a : UInt8) :
    OneStepRows (shareProg cellTy) (shareS0 cellTy a) :=
  ⟨⟨rfl, fun _ _ _ _ => rfl, rfl, fun _ _ _ _ => rfl, fun _ _ => rfl,
      Or.inl rfl, Or.inl rfl, fun _ => rfl⟩,
    ⟨rfl, fun _ _ _ _ => rfl, rfl, fun _ _ _ _ => rfl, fun _ _ => rfl,
      Or.inr rfl, Or.inl rfl, fun _ => rfl⟩,
    ⟨rfl, fun _ _ _ _ => rfl, rfl, fun _ _ _ _ => rfl, fun _ _ => rfl,
      Or.inl rfl, Or.inr rfl, fun _ => rfl⟩,
    ⟨rfl, fun _ _ _ _ => rfl, rfl, fun _ _ _ _ => rfl, fun _ _ => rfl,
      Or.inr rfl, Or.inr rfl, fun _ => rfl⟩,
    ⟨rfl, fun _ _ _ _ => rfl, rfl, fun _ _ _ _ => rfl, fun _ _ => rfl,
      Or.inr rfl, Or.inr rfl, fun _ => rfl⟩⟩

/-- Positive control: two threads sharing one `&Atomic<u8>` satisfy the
claim, for all `256` initial values of the shared byte. The bodies only
return, so this exercises entry validity and admission of shared atomic
references, not an atomic access. -/
theorem shareAtomicClient_claim :
    ConcurrentClientClaim (shareClient atomTy) :=
  ⟨⟨rfl, List.Mem.head _⟩, rfl,
    fun _ _ cm argss _ hpre => by
      have hp : (∃ a : UInt8, cm = syncCm a) ∧ argss = shareArgss := hpre
      cases hp with
      | intro h1 h2 =>
        cases h1 with
        | intro a ha =>
          subst ha; subst h2
          exact ⟨shareEntries atomTy, rfl, rfl,
            fun _ =>
              ⟨shareS0 atomTy a, rfl, (shareAtomic_rows a).wellFormed⟩⟩,
    ⟨2, Nat.le_refl 2, syncCm 0, shareArgss,
      validConcArgs_intro (entries := shareEntries atomTy) rfl rfl rfl rfl
        rfl rfl rfl rfl rfl,
      ⟨0, rfl⟩, rfl⟩⟩

/-- Positive control: two threads sharing one `&UnsafeCell<u8>` satisfy the
claim when neither accesses the cell (compare `racyClient_refuted`). -/
theorem shareCellClient_claim :
    ConcurrentClientClaim (shareClient cellTy) :=
  ⟨⟨rfl, List.Mem.head _⟩, rfl,
    fun _ _ cm argss _ hpre => by
      have hp : (∃ a : UInt8, cm = syncCm a) ∧ argss = shareArgss := hpre
      cases hp with
      | intro h1 h2 =>
        cases h1 with
        | intro a ha =>
          subst ha; subst h2
          exact ⟨shareEntries cellTy, rfl, rfl,
            fun _ =>
              ⟨shareS0 cellTy a, rfl, (shareCell_rows a).wellFormed⟩⟩,
    ⟨2, Nat.le_refl 2, syncCm 0, shareArgss,
      validConcArgs_intro (entries := shareEntries cellTy) rfl rfl rfl rfl
        rfl rfl rfl rfl rfl,
      ⟨0, rfl⟩, rfl⟩⟩

/-! ## 6. Racy Non-Atomic `UnsafeCell` Client -/

/-- ```text
fn racy_write(_1: &UnsafeCell<u8>) {
  bb0: _2 = UnsafeCell::get(copy _1) -> bb1
  bb1: (*_2) = const 1_u8; return
}
``` -/
@[expose] noncomputable def racyBody : Body where
  argumentCount := 1
  locals := [.unit, cellTy, rawTy]
  basicBlocks := [
    { statements := []
      terminator := .coreCall (.unsafeCellGet byteTy) [.copy ⟨1, []⟩]
        ⟨2, []⟩ (some 1) .continue_ },
    { statements := [.assign ⟨2, [.deref]⟩ (.use (byteOp 1))]
      terminator := .return_ }]
  identity := "canary::racy_write"

@[expose] noncomputable def racyProg : Program := mkProg [racyBody]

@[expose] noncomputable def racyArgss : List (List Val) :=
  [[cellPtr], [cellPtr]]

@[expose] noncomputable def racyEntries : List ConcThreadEntry :=
  [⟨0, racyBody, [cellPtr]⟩, ⟨0, racyBody, [cellPtr]⟩]

@[expose] noncomputable def racyS0 : ConcurrentState :=
  initOr emptyConcState (syncCm 0) racyEntries

/-- Both threads take the cell pointer, thread `0` writes, and thread `1`
writes with no happens-before edge from thread `0`'s write. -/
@[expose] def racyTrace : List ConcChoice :=
  [stepT0, stepT0, stepT1, stepT1]

/-- Two threads that both write one `UnsafeCell<u8>` without
synchronization. -/
@[expose] noncomputable def racyClient : ConcurrentClient :=
  ⟨racyProg, pinnedSpec (fun _ => 0) (syncCm 0) racyArgss concGaps⟩

theorem racy_admitted : concEntriesAdmittedV2 racyProg racyEntries = true :=
  rfl

theorem racy_valid_entry :
    ValidConcurrentEntryArgsV2 racyProg
      (pinnedHarness (fun _ => 0) (syncCm 0) racyArgss) (syncCm 0)
      racyArgss :=
  validConcArgs_intro (entries := racyEntries) rfl rfl rfl rfl rfl rfl rfl
    rfl rfl

theorem racy_fault_trace :
    traceFault racyProg racyTrace racyS0 = some .undefined := rfl

/-- The racy client reaches a `FaultKind.undefined` step. -/
theorem racy_reaches_undefined :
    ∃ s, ConcReachesV2 racyProg racyS0 s ∧
      ConcStepV2 racyProg s (.fault .undefined) :=
  traceFault_sound racyProg .undefined racyTrace racyS0 racy_fault_trace

/-- Negative control: the racy client is admitted and has a valid entry,
and its data race refutes the claim. -/
theorem racyClient_refuted : ¬ ConcurrentClientClaim racyClient :=
  pinned_refuted racyProg (fun _ => 0) (syncCm 0) racyArgss concGaps
    racyEntries racyTrace .undefined racy_valid_entry rfl rfl
    racy_fault_trace

/-- Paired control: the same body and schedule on two different cells take
every step without a fault and finish both threads. -/
theorem racy_disjoint_cells_complete :
    traceCompletes racyProg (racyTrace ++ [stepT0, stepT1])
      (initOr emptyConcState (syncCm 0)
        [⟨0, racyBody, [cellPtr]⟩, ⟨0, racyBody, [atomPtr]⟩]) = true :=
  rfl

/-! ## 7. `RawSpinLock` Model: `Acquire` Lock vs `Relaxed` Mutant -/

/-- Model of `RawSpinLock::try_write_guarded` with the lock ordering `acq`
(`try_lock` is `compare_exchange(false, true, acq, Relaxed).is_ok()`):

```text
fn try_write(_1: &Atomic<u8>, _2: &UnsafeCell<u8>) {
  bb0: _3 = Atomic::compare_exchange(copy _1, const 0_u8, const 1_u8,
              acq, Relaxed) -> bb1
  bb1: _6 = discriminant(_3);
       switchInt(copy _6) -> [0: bb2, otherwise: bb5]
  bb2: _4 = UnsafeCell::get(copy _2) -> bb3
  bb3: (*_4) = const 7_u8;
       _5 = Atomic::store(copy _1, const 0_u8, Release) -> bb4
  bb4: return
  bb5: return
}
``` -/
@[expose] noncomputable def lockBody (acq : Operand) : Body where
  argumentCount := 2
  locals :=
    [.unit, atomTy, cellTy, resultByteTy, rawTy, .unit, .int .isize true]
  basicBlocks := [
    { statements := []
      terminator := .coreCall (.atomicCompareExchange byteTy)
        [.copy ⟨1, []⟩, byteOp 0, byteOp 1, acq, ordRelaxed] ⟨3, []⟩
        (some 1) .continue_ },
    { statements := [.assign ⟨6, []⟩ (.discriminant ⟨3, []⟩)]
      terminator := .switchInt (.copy ⟨6, []⟩)
        ⟨[(BitVec.ofNat 128 0, 2)], 5⟩ },
    { statements := []
      terminator := .coreCall (.unsafeCellGet byteTy) [.copy ⟨2, []⟩]
        ⟨4, []⟩ (some 3) .continue_ },
    { statements := [.assign ⟨4, [.deref]⟩ (.use (byteOp 7))]
      terminator := .coreCall (.atomicStore byteTy)
        [.copy ⟨1, []⟩, byteOp 0, ordRelease] ⟨5, []⟩ (some 4)
        .continue_ },
    { statements := [], terminator := .return_ },
    { statements := [], terminator := .return_ }]
  identity := "canary::spin_try_write"

@[expose] noncomputable def lockProg (acq : Operand) : Program :=
  mkProg [lockBody acq]

@[expose] noncomputable def lockEntries (acq : Operand) :
    List ConcThreadEntry :=
  [⟨0, lockBody acq, [atomPtr, cellPtr]⟩,
    ⟨0, lockBody acq, [atomPtr, cellPtr]⟩]

@[expose] noncomputable def lockS0 (acq : Operand) : ConcurrentState :=
  initOr emptyConcState (syncCm 0) (lockEntries acq)

/-- Thread `0` locks, writes, and unlocks; thread `1` then locks by reading
thread `0`'s unlock message and writes. -/
@[expose] def lockTrace : List ConcChoice :=
  [sel 0 0 tsA tsB, stepT0, stepT0, stepT0, stepT0, sel 0 0 tsB tsC,
    sel 1 2 tsC tsD, stepT1, stepT1, stepT1, stepT1]

/-- `lockTrace` followed by thread `0`'s return and thread `1`'s unlock and
return. -/
@[expose] def lockFullTrace : List ConcChoice :=
  lockTrace ++ [stepT0, sel 1 0 tsD tsE, stepT1]

/-- Thread `0` locks; thread `1`'s `compare_exchange` reads thread `0`'s
lock message, fails, and returns; thread `0` writes, unlocks, and
returns. -/
@[expose] def lockContendedTrace : List ConcChoice :=
  [sel 0 0 tsA tsB, sel 1 1 tsB tsC, stepT1, stepT1, stepT1,
    stepT0, stepT0, stepT0, stepT0, sel 0 0 tsB tsC, stepT0]

@[expose] noncomputable def lockClient (acq : Operand) : ConcurrentClient :=
  ⟨lockProg acq, pinnedSpec (fun _ => 0) (syncCm 0) syncArgss concGaps⟩

theorem lockMutant_admitted :
    concEntriesAdmittedV2 (lockProg ordRelaxed) (lockEntries ordRelaxed) =
      true := rfl

theorem lock_admitted :
    concEntriesAdmittedV2 (lockProg ordAcquire) (lockEntries ordAcquire) =
      true := rfl

theorem lock_valid_entry (acq : Operand) :
    ValidConcurrentEntryArgsV2 (lockProg acq)
      (pinnedHarness (fun _ => 0) (syncCm 0) syncArgss) (syncCm 0)
      syncArgss :=
  validConcArgs_intro (entries := lockEntries acq) rfl rfl rfl rfl rfl rfl
    rfl rfl rfl

theorem lockMutant_fault_trace :
    traceFault (lockProg ordRelaxed) lockTrace (lockS0 ordRelaxed) =
      some .undefined := rfl

/-- The `Acquire -> Relaxed` mutant reaches a `FaultKind.undefined` step:
thread `1`'s payload write races with thread `0`'s. -/
theorem lockMutant_reaches_undefined :
    ∃ s, ConcReachesV2 (lockProg ordRelaxed) (lockS0 ordRelaxed) s ∧
      ConcStepV2 (lockProg ordRelaxed) s (.fault .undefined) :=
  traceFault_sound _ .undefined lockTrace _ lockMutant_fault_trace

/-- Negative mutant: weakening the lock ordering to `Relaxed` refutes the
claim. -/
theorem lockMutant_refuted :
    ¬ ConcurrentClientClaim (lockClient ordRelaxed) :=
  pinned_refuted (lockProg ordRelaxed) (fun _ => 0) (syncCm 0) syncArgss
    concGaps (lockEntries ordRelaxed) lockTrace .undefined
    (lock_valid_entry ordRelaxed) rfl rfl lockMutant_fault_trace

/-- Paired control: with the `Acquire` lock ordering the same schedule
takes every step without a fault and finishes both threads. This covers
one schedule; it is not a `ConcurrentClientClaim` proof. -/
theorem lock_schedule_completes :
    traceCompletes (lockProg ordAcquire) lockFullTrace (lockS0 ordAcquire) =
      true := rfl

/-- Paired control: with the `Acquire` lock ordering a contended schedule,
in which thread `1` fails to take the lock, also completes without a
fault. -/
theorem lock_contended_schedule_completes :
    traceCompletes (lockProg ordAcquire) lockContendedTrace
      (lockS0 ordAcquire) = true := rfl

/-- `RawSpinLock` client over every thread count `n ≥ 2`: all `n` threads
share the lock word and the payload cell. -/
@[expose] noncomputable def lockAnyClient (acq : Operand) :
    ConcurrentClient :=
  ⟨lockProg acq,
    { minThreads := 2
      harness := fun n _ =>
        { threadEntry := fun _ => 0
          pre := fun cm argss =>
            cm = syncCm 0 ∧ argss = List.replicate n [atomPtr, cellPtr] }
      gaps := concGaps }⟩

/-- Negative mutant under the unbounded harness: the two-thread instance
already refutes the `Relaxed` lock for every thread count `n ≥ 2`. -/
theorem lockAnyMutant_refuted :
    ¬ ConcurrentClientClaim (lockAnyClient ordRelaxed) :=
  not_claim_of_traceFault (lockAnyClient ordRelaxed) 2 (Nat.le_refl 2)
    (syncCm 0) syncArgss (lockEntries ordRelaxed) (lockS0 ordRelaxed)
    lockTrace .undefined (And.intro rfl rfl)
    (validConcArgs_intro (entries := lockEntries ordRelaxed) rfl rfl rfl
      rfl rfl rfl rfl rfl rfl)
    rfl rfl lockMutant_fault_trace

/-! ## 8. `AtomicOnceU64` Model: `Release` Publication vs `Relaxed` Mutant -/

/-- Model of `AtomicOnceU64::get_or_init` with the publication ordering
`pub`:

```text
fn get_or_init(_1: &Atomic<u8>, _2: &UnsafeCell<u8>) {
  bb0: _3 = Atomic::load(copy _1, Acquire) -> bb1
  bb1: switchInt(copy _3) -> [2: bb2, otherwise: bb4]
  bb2: _4 = UnsafeCell::get(copy _2) -> bb3
  bb3: _5 = copy (*_4); return
  bb4: _6 = Atomic::compare_exchange(copy _1, const 0_u8, const 1_u8,
              Acquire, Relaxed) -> bb5
  bb5: _7 = discriminant(_6);
       switchInt(copy _7) -> [0: bb6, otherwise: bb9]
  bb6: _4 = UnsafeCell::get(copy _2) -> bb7
  bb7: (*_4) = const 42_u8;
       _8 = Atomic::store(copy _1, const 2_u8, pub) -> bb8
  bb8: return
  bb9: return
}
``` -/
@[expose] noncomputable def onceBody (pub : Operand) : Body where
  argumentCount := 2
  locals :=
    [.unit, atomTy, cellTy, byteTy, rawTy, byteTy, resultByteTy,
      .int .isize true, .unit]
  basicBlocks := [
    { statements := []
      terminator := .coreCall (.atomicLoad byteTy)
        [.copy ⟨1, []⟩, ordAcquire] ⟨3, []⟩ (some 1) .continue_ },
    { statements := []
      terminator := .switchInt (.copy ⟨3, []⟩)
        ⟨[(BitVec.ofNat 128 2, 2)], 4⟩ },
    { statements := []
      terminator := .coreCall (.unsafeCellGet byteTy) [.copy ⟨2, []⟩]
        ⟨4, []⟩ (some 3) .continue_ },
    { statements := [.assign ⟨5, []⟩ (.use (.copy ⟨4, [.deref]⟩))]
      terminator := .return_ },
    { statements := []
      terminator := .coreCall (.atomicCompareExchange byteTy)
        [.copy ⟨1, []⟩, byteOp 0, byteOp 1, ordAcquire, ordRelaxed]
        ⟨6, []⟩ (some 5) .continue_ },
    { statements := [.assign ⟨7, []⟩ (.discriminant ⟨6, []⟩)]
      terminator := .switchInt (.copy ⟨7, []⟩)
        ⟨[(BitVec.ofNat 128 0, 6)], 9⟩ },
    { statements := []
      terminator := .coreCall (.unsafeCellGet byteTy) [.copy ⟨2, []⟩]
        ⟨4, []⟩ (some 7) .continue_ },
    { statements := [.assign ⟨4, [.deref]⟩ (.use (byteOp 42))]
      terminator := .coreCall (.atomicStore byteTy)
        [.copy ⟨1, []⟩, byteOp 2, pub] ⟨8, []⟩ (some 8) .continue_ },
    { statements := [], terminator := .return_ },
    { statements := [], terminator := .return_ }]
  identity := "canary::once_get_or_init"

@[expose] noncomputable def onceProg (pub : Operand) : Program :=
  mkProg [onceBody pub]

@[expose] noncomputable def onceEntries (pub : Operand) :
    List ConcThreadEntry :=
  [⟨0, onceBody pub, [atomPtr, cellPtr]⟩,
    ⟨0, onceBody pub, [atomPtr, cellPtr]⟩]

@[expose] noncomputable def onceS0 (pub : Operand) : ConcurrentState :=
  initOr emptyConcState (syncCm 0) (onceEntries pub)

/-- Thread `0` loads state `0`, wins the `compare_exchange`, writes the
payload, publishes state `2`, and returns; thread `1` loads the published
state and reads the payload. -/
@[expose] def onceTrace : List ConcChoice :=
  [sel 0 0 tsA tsA, stepT0, sel 0 0 tsA tsB, stepT0, stepT0, stepT0,
    stepT0, sel 0 0 tsB tsC, stepT0,
    sel 1 2 tsA tsA, stepT1, stepT1, stepT1]

/-- Thread `0` wins the `compare_exchange`; thread `1` then loads state
`1`, loses the `compare_exchange`, and returns; thread `0` writes,
publishes, and returns. -/
@[expose] def onceContendedTrace : List ConcChoice :=
  [sel 0 0 tsA tsA, stepT0, sel 0 0 tsA tsB,
    sel 1 1 tsA tsA, stepT1, sel 1 1 tsB tsC, stepT1, stepT1, stepT1,
    stepT0, stepT0, stepT0, stepT0, sel 0 0 tsB tsC, stepT0]

@[expose] noncomputable def onceClient (pub : Operand) : ConcurrentClient :=
  ⟨onceProg pub, pinnedSpec (fun _ => 0) (syncCm 0) syncArgss concGaps⟩

theorem onceMutant_admitted :
    concEntriesAdmittedV2 (onceProg ordRelaxed) (onceEntries ordRelaxed) =
      true := rfl

theorem once_admitted :
    concEntriesAdmittedV2 (onceProg ordRelease) (onceEntries ordRelease) =
      true := rfl

theorem once_valid_entry (pub : Operand) :
    ValidConcurrentEntryArgsV2 (onceProg pub)
      (pinnedHarness (fun _ => 0) (syncCm 0) syncArgss) (syncCm 0)
      syncArgss :=
  validConcArgs_intro (entries := onceEntries pub) rfl rfl rfl rfl rfl rfl
    rfl rfl rfl

theorem onceMutant_fault_trace :
    traceFault (onceProg ordRelaxed) onceTrace (onceS0 ordRelaxed) =
      some .undefined := rfl

/-- The `Release -> Relaxed` mutant reaches a `FaultKind.undefined` step:
thread `1`'s payload read races with thread `0`'s write. -/
theorem onceMutant_reaches_undefined :
    ∃ s, ConcReachesV2 (onceProg ordRelaxed) (onceS0 ordRelaxed) s ∧
      ConcStepV2 (onceProg ordRelaxed) s (.fault .undefined) :=
  traceFault_sound _ .undefined onceTrace _ onceMutant_fault_trace

/-- Negative mutant: weakening the publication to `Relaxed` refutes the
claim. -/
theorem onceMutant_refuted :
    ¬ ConcurrentClientClaim (onceClient ordRelaxed) :=
  pinned_refuted (onceProg ordRelaxed) (fun _ => 0) (syncCm 0) syncArgss
    concGaps (onceEntries ordRelaxed) onceTrace .undefined
    (once_valid_entry ordRelaxed) rfl rfl onceMutant_fault_trace

/-- Paired control: with the `Release` publication the same schedule takes
every step without a fault and finishes both threads. This covers one
schedule; it is not a `ConcurrentClientClaim` proof. -/
theorem once_schedule_completes :
    traceCompletes (onceProg ordRelease) (onceTrace ++ [stepT1])
      (onceS0 ordRelease) = true := rfl

/-- Paired control: with the `Release` publication a contended schedule,
in which thread `1` loses the `compare_exchange`, also completes without a
fault. -/
theorem once_contended_schedule_completes :
    traceCompletes (onceProg ordRelease) onceContendedTrace
      (onceS0 ordRelease) = true := rfl

/-! ## 9. `ArcCountCore` Model: `fence(Acquire)` vs Missing-Fence Mutant -/

/-- `fence(Acquire)` before the final write (block `3` of `arcBody`). -/
@[expose] noncomputable def arcFenceTerm : TerminatorKind :=
  .coreCall .atomicFence [ordAcquire] ⟨6, []⟩ (some 4) .continue_

/-- No fence before the final write (block `3` of `arcBody`). -/
@[expose] noncomputable def arcNoFenceTerm : TerminatorKind := .goto 4

/-- Model of `ArcCountCore::read_and_drop` whose block `3` is `preWrite`:

```text
fn read_and_drop(_1: &Atomic<u8>, _2: &UnsafeCell<u8>) {
  bb0: _3 = UnsafeCell::get(copy _2) -> bb1
  bb1: _4 = copy (*_3);
       _5 = Atomic::fetch_sub(copy _1, const 1_u8, Release) -> bb2
  bb2: switchInt(copy _5) -> [1: bb3, otherwise: bb5]
  bb3: preWrite -> bb4
  bb4: (*_3) = const 9_u8; return
  bb5: return
}
``` -/
@[expose] noncomputable def arcBody (preWrite : TerminatorKind) : Body where
  argumentCount := 2
  locals := [.unit, atomTy, cellTy, rawTy, byteTy, byteTy, .unit]
  basicBlocks := [
    { statements := []
      terminator := .coreCall (.unsafeCellGet byteTy) [.copy ⟨2, []⟩]
        ⟨3, []⟩ (some 1) .continue_ },
    { statements := [.assign ⟨4, []⟩ (.use (.copy ⟨3, [.deref]⟩))]
      terminator := .coreCall (.atomicFetchSub byteTy)
        [.copy ⟨1, []⟩, byteOp 1, ordRelease] ⟨5, []⟩ (some 2)
        .continue_ },
    { statements := []
      terminator := .switchInt (.copy ⟨5, []⟩)
        ⟨[(BitVec.ofNat 128 1, 3)], 5⟩ },
    { statements := [], terminator := preWrite },
    { statements := [.assign ⟨3, [.deref]⟩ (.use (byteOp 9))]
      terminator := .return_ },
    { statements := [], terminator := .return_ }]
  identity := "canary::arc_read_and_drop"

@[expose] noncomputable def arcProg (preWrite : TerminatorKind) : Program :=
  mkProg [arcBody preWrite]

@[expose] noncomputable def arcEntries (preWrite : TerminatorKind) :
    List ConcThreadEntry :=
  [⟨0, arcBody preWrite, [atomPtr, cellPtr]⟩,
    ⟨0, arcBody preWrite, [atomPtr, cellPtr]⟩]

/-- Initial state with reference count `2`. -/
@[expose] noncomputable def arcS0 (preWrite : TerminatorKind) :
    ConcurrentState :=
  initOr emptyConcState (syncCm 2) (arcEntries preWrite)

/-- Thread `0` reads the payload, decrements `2 -> 1`, and returns; thread
`1` reads the payload, decrements `1 -> 0`, runs block `3`, and writes the
payload. -/
@[expose] def arcTrace : List ConcChoice :=
  [stepT0, stepT0, sel 0 0 tsA tsB, stepT0, stepT0,
    stepT1, stepT1, sel 1 1 tsB tsC, stepT1, stepT1, stepT1]

@[expose] noncomputable def arcClient (preWrite : TerminatorKind) :
    ConcurrentClient :=
  ⟨arcProg preWrite,
    pinnedSpec (fun _ => 0) (syncCm 2) syncArgss concGaps⟩

theorem arcMutant_admitted :
    concEntriesAdmittedV2 (arcProg arcNoFenceTerm)
      (arcEntries arcNoFenceTerm) = true := rfl

theorem arc_admitted :
    concEntriesAdmittedV2 (arcProg arcFenceTerm) (arcEntries arcFenceTerm) =
      true := rfl

theorem arc_valid_entry (preWrite : TerminatorKind) :
    ValidConcurrentEntryArgsV2 (arcProg preWrite)
      (pinnedHarness (fun _ => 0) (syncCm 2) syncArgss) (syncCm 2)
      syncArgss :=
  validConcArgs_intro (entries := arcEntries preWrite) rfl rfl rfl rfl rfl
    rfl rfl rfl rfl

theorem arcMutant_fault_trace :
    traceFault (arcProg arcNoFenceTerm) arcTrace (arcS0 arcNoFenceTerm) =
      some .undefined := rfl

/-- The missing-fence mutant reaches a `FaultKind.undefined` step: thread
`1`'s final write races with thread `0`'s earlier read. -/
theorem arcMutant_reaches_undefined :
    ∃ s, ConcReachesV2 (arcProg arcNoFenceTerm) (arcS0 arcNoFenceTerm) s ∧
      ConcStepV2 (arcProg arcNoFenceTerm) s (.fault .undefined) :=
  traceFault_sound _ .undefined arcTrace _ arcMutant_fault_trace

/-- Negative mutant: dropping `fence(Acquire)` refutes the claim. -/
theorem arcMutant_refuted :
    ¬ ConcurrentClientClaim (arcClient arcNoFenceTerm) :=
  pinned_refuted (arcProg arcNoFenceTerm) (fun _ => 0) (syncCm 2) syncArgss
    concGaps (arcEntries arcNoFenceTerm) arcTrace .undefined
    (arc_valid_entry arcNoFenceTerm) rfl rfl arcMutant_fault_trace

/-- Paired control: with `fence(Acquire)` the same schedule takes every step
without a fault and finishes both threads. This covers one schedule; it is
not a `ConcurrentClientClaim` proof. -/
theorem arc_schedule_completes :
    traceCompletes (arcProg arcFenceTerm) (arcTrace ++ [stepT1])
      (arcS0 arcFenceTerm) = true := rfl

/-! ## 10. `SeqLock` Mutant: Non-Atomic Payload Read -/

/-- Writer of the `SeqLock` mutant model, specialized to one write from
sequence number `0`:

```text
fn seq_write(_1: &Atomic<u8>, _2: &UnsafeCell<u8>) {
  bb0: _3 = Atomic::store(copy _1, const 1_u8, Relaxed) -> bb1
  bb1: _4 = fence(Release) -> bb2
  bb2: _5 = UnsafeCell::get(copy _2) -> bb3
  bb3: (*_5) = const 9_u8;
       _6 = Atomic::store(copy _1, const 2_u8, Release) -> bb4
  bb4: return
}
``` -/
@[expose] noncomputable def seqWriteBody : Body where
  argumentCount := 2
  locals := [.unit, atomTy, cellTy, .unit, .unit, rawTy, .unit]
  basicBlocks := [
    { statements := []
      terminator := .coreCall (.atomicStore byteTy)
        [.copy ⟨1, []⟩, byteOp 1, ordRelaxed] ⟨3, []⟩ (some 1)
        .continue_ },
    { statements := []
      terminator := .coreCall .atomicFence [ordRelease] ⟨4, []⟩ (some 2)
        .continue_ },
    { statements := []
      terminator := .coreCall (.unsafeCellGet byteTy) [.copy ⟨2, []⟩]
        ⟨5, []⟩ (some 3) .continue_ },
    { statements := [.assign ⟨5, [.deref]⟩ (.use (byteOp 9))]
      terminator := .coreCall (.atomicStore byteTy)
        [.copy ⟨1, []⟩, byteOp 2, ordRelease] ⟨6, []⟩ (some 4)
        .continue_ },
    { statements := [], terminator := .return_ }]
  identity := "canary::seqlock_write"

/-- Reader of the `SeqLock` mutant model: the payload is read non-atomically
through the `UnsafeCell` pointer (one attempt, no retry loop):

```text
fn seq_read_na(_1: &Atomic<u8>, _2: &UnsafeCell<u8>) {
  bb0: _3 = Atomic::load(copy _1, Acquire) -> bb1
  bb1: switchInt(copy _3) -> [0: bb2, 2: bb2, otherwise: bb6]
  bb2: _4 = UnsafeCell::get(copy _2) -> bb3
  bb3: _5 = copy (*_4); _6 = fence(Acquire) -> bb4
  bb4: _7 = Atomic::load(copy _1, Relaxed) -> bb5
  bb5: return
  bb6: return
}
``` -/
@[expose] noncomputable def seqReadNaBody : Body where
  argumentCount := 2
  locals :=
    [.unit, atomTy, cellTy, byteTy, rawTy, byteTy, .unit, byteTy]
  basicBlocks := [
    { statements := []
      terminator := .coreCall (.atomicLoad byteTy)
        [.copy ⟨1, []⟩, ordAcquire] ⟨3, []⟩ (some 1) .continue_ },
    { statements := []
      terminator := .switchInt (.copy ⟨3, []⟩)
        ⟨[(BitVec.ofNat 128 0, 2), (BitVec.ofNat 128 2, 2)], 6⟩ },
    { statements := []
      terminator := .coreCall (.unsafeCellGet byteTy) [.copy ⟨2, []⟩]
        ⟨4, []⟩ (some 3) .continue_ },
    { statements := [.assign ⟨5, []⟩ (.use (.copy ⟨4, [.deref]⟩))]
      terminator := .coreCall .atomicFence [ordAcquire] ⟨6, []⟩ (some 4)
        .continue_ },
    { statements := []
      terminator := .coreCall (.atomicLoad byteTy)
        [.copy ⟨1, []⟩, ordRelaxed] ⟨7, []⟩ (some 5) .continue_ },
    { statements := [], terminator := .return_ },
    { statements := [], terminator := .return_ }]
  identity := "canary::seqlock_read_na"

/-- Thread `0` enters `seqWriteBody`; thread `1` enters `seqReadNaBody`. -/
@[expose] noncomputable def seqProg : Program :=
  mkProg [seqWriteBody, seqReadNaBody]

@[expose] noncomputable def seqEntries : List ConcThreadEntry :=
  [⟨0, seqWriteBody, [atomPtr, cellPtr]⟩,
    ⟨1, seqReadNaBody, [atomPtr, cellPtr]⟩]

@[expose] noncomputable def seqS0 : ConcurrentState :=
  initOr emptyConcState (syncCm 0) seqEntries

/-- Thread `1` loads the even sequence number `0` and takes the payload
pointer; thread `0` marks the sequence odd, fences, and writes the payload;
thread `1` then reads the payload. -/
@[expose] def seqTrace : List ConcChoice :=
  [sel 1 0 tsA tsA, stepT1, stepT1,
    sel 0 0 tsA tsB, stepT0, stepT0, stepT0, stepT1]

@[expose] noncomputable def seqClient : ConcurrentClient :=
  ⟨seqProg, pinnedSpec (fun tid => tid) (syncCm 0) syncArgss concGaps⟩

theorem seqMutant_admitted :
    concEntriesAdmittedV2 seqProg seqEntries = true := rfl

theorem seq_valid_entry :
    ValidConcurrentEntryArgsV2 seqProg
      (pinnedHarness (fun tid => tid) (syncCm 0) syncArgss) (syncCm 0)
      syncArgss :=
  validConcArgs_intro (entries := seqEntries) rfl rfl rfl rfl rfl rfl rfl
    rfl rfl

theorem seqMutant_fault_trace :
    traceFault seqProg seqTrace seqS0 = some .undefined := rfl

/-- The `SeqLock` mutant reaches a `FaultKind.undefined` step: thread `1`'s
non-atomic payload read races with thread `0`'s write. -/
theorem seqMutant_reaches_undefined :
    ∃ s, ConcReachesV2 seqProg seqS0 s ∧
      ConcStepV2 seqProg s (.fault .undefined) :=
  traceFault_sound _ .undefined seqTrace _ seqMutant_fault_trace

/-- Negative mutant: the non-atomic payload read refutes the claim. -/
theorem seqMutant_refuted : ¬ ConcurrentClientClaim seqClient :=
  pinned_refuted seqProg (fun tid => tid) (syncCm 0) syncArgss concGaps
    seqEntries seqTrace .undefined seq_valid_entry rfl rfl
    seqMutant_fault_trace

end Anneal.WeakMem.ConcurrentClientCanaries

end
