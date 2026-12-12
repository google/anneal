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
public import Trusted.MirAst
public import Trusted.MirModel
public import Trusted.MirSemantics
public import Trusted.Concurrency
public import Anneal.WeakMem.FutexMutexProofs
public import Anneal.WeakMem.FutexMutexFullProof
public import Anneal.WeakMem.FutexMutexAllInterleavings

public section

namespace Anneal.WeakMem.FutexMutexDeadlockFree

open Trusted.MirAst Trusted.MirSemantics Trusted.Concurrency
open Anneal.WeakMem.FutexMutexProofs
open Anneal.WeakMem.FutexMutexFullProof
open Anneal.WeakMem.FutexMutexAllInterleavings

/-!
# All-Interleavings Deadlock Freedom for `futexProg`

`Anneal.WeakMem.FutexMutexDeadlockFree` — Step 2b-2b for `futex_mutex.rs`:
proves all-interleavings deadlock freedom (`DeadlockFreeV2 futexProg s2`,
combining both `DeadlockFreeProgress` and `DeadlockFreeWaitEpisode`) for the
two-thread futex mutex model `futexProg` starting from `s2`, built atop
`FutexInv` and the progress witnesses of
`Anneal.WeakMem.FutexMutexAllInterleavings`.

## What this module proves

1. **Progress-deadlock freedom
   (`futex_mutex_all_interleavings_deadlock_free_progress`).** In every state
   reachable from `s2`, no non-empty subsystem `tids` satisfies
   `IsDeadlockedSubsystemProgress`: any waiting thread `w ∈ tids` is covered
   by the other thread `o ∉ tids` holding the lock with `CONTENDED` or heading
   to `futex_wake`, so bounded induction on `holderProgressRank (ph o)`
   (`≤ 7` steps) builds a finite `ConcStepOutside` path waking `w`.
2. **Wait-episode depth well-formedness (`waitEpisodeDepthWf_reaches`).** On
   every `ConcStepV2` transition of `futexProg`, `0 < d ≤ th.frames.length` is
   preserved for every thread with `th.waitEpisodeDepth = some d`, so returning
   (`th.frames = []`) always ends any wait episode.
3. **Wait-episode deadlock freedom
   (`futex_mutex_all_interleavings_deadlock_free_wait_episode`) and full
   `DeadlockFreeV2` (`futex_mutex_all_interleavings_deadlock_free`).** From
   every state reachable from `s2`, any thread `tid < 2` has a finite
   `ConcReachesV2` schedule (draining any current holder to `UNLOCKED`, then
   advancing `tid` by bounded induction on `finishRank`) reaching `.finished`
   with `th.frames = []` and therefore `¬ InWaitEpisode s' tid`.

## What this module does not prove

- The model simplifications of `Anneal.WeakMem.FutexMutexProofs` apply
  unchanged: two threads (`s2`), one inlined body, spin budget `0`, no retry
  `compare_exchange` before the loop, two reference arguments instead of
  `&self`, and the `futex_wait` timeout passed as an argument local.
- Fairness or starvation freedom under adversarial schedulers (these are
  stronger than `DeadlockFreeV2`).
-/

/-! ## 1. Progress-Deadlock Freedom (`DeadlockFreeProgress`) -/

private theorem concStepOutside_of_try {p : Program} {tids : List ThreadId}
    {s s' : ConcurrentState} {c : ConcChoice}
    (hout : ¬ c.tid ∈ tids)
    (htry : tryConcStepV2 p s c = some (.step s')) :
    ConcStepOutside (tryConcStepV2 p) tids s (.step s') := by
  refine ⟨c, hout, Or.inl (by rw [htry]; rfl), ?_⟩
  dsimp only [evalConcChoiceCore]
  rw [htry]

private theorem holderProgressRank_le_7 {p : ThreadPhase} {topWord : LockWord}
    (hCov : (p.isHolder = true ∧ topWord = .contended) ∨
      p = .at9 .contended ∨ p = .at10) :
    holderProgressRank p ≤ 7 := by
  cases hCov with
  | inr hwk =>
    cases hwk with
    | inl h9 => rw [h9]; decide
    | inr h10 => rw [h10]; decide
  | inl hhd =>
    have hHold := hhd.1
    cases p with
    | at1_0_ok => decide
    | at1_1_ok => decide
    | at5 w =>
      cases w with
      | unlocked => decide
      | locked | contended => nomatch hHold
    | at7 => decide
    | at8_0 => decide
    | at8_1 => decide
    | at0 | at1_0_err _ | at1_1_err | at2 | at3 _ | at4 | at6 | waiting
    | at9 _ | at10 | at11 | finished => nomatch hHold

private theorem holder_reaches_wake_outside {tids : List ThreadId}
    {w o : ThreadId} (hoOut : ¬ o ∈ tids) :
    ∀ (n : Nat) {s : ConcurrentState} {a1 a2 : Allocation}
      {e1 e2 : AllocConcExtra} {t0 t1 : ConcThreadState}
      {ph : ThreadId → ThreadPhase} {initMsgs : List AtomicMsgInterval}
      {topMsg : AtomicMsgInterval} {topWord : LockWord},
      FutexStateInv s a1 a2 e1 e2 t0 t1 ph initMsgs topMsg topWord →
      w < 2 → ph w = .waiting → o < 2 → o ≠ w →
      (((ph o).isHolder = true ∧ topWord = .contended) ∨
        ph o = .at9 .contended ∨ ph o = .at10) →
      holderProgressRank (ph o) ≤ n →
      ∃ s', ConcReachesCore (ConcStepOutside (tryConcStepV2 futexProg) tids)
          s s' ∧ ¬ IsFutexWaiting s' w
  | 0, s, _, _, _, _, _, _, ph, _, _, _, h, hw, hPhW, ho, hne, hCov, hr => by
    cases holder_wake_step h hw hPhW ho hne hCov with
    | inl hwake =>
      let ⟨_, s', htry, hnw⟩ := hwake
      exact ⟨s', .tail (.refl s) (concStepOutside_of_try hoOut htry), hnw⟩
    | inr hstep =>
      let ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hlt⟩ := hstep
      exact False.elim (Nat.not_lt_zero _ (Nat.lt_of_lt_of_le hlt hr))
  | n + 1, s, _, _, _, _, _, _, ph, _, _, _, h, hw, hPhW, ho, hne, hCov,
      hr => by
    cases holder_wake_step h hw hPhW ho hne hCov with
    | inl hwake =>
      let ⟨_, s', htry, hnw⟩ := hwake
      exact ⟨s', .tail (.refl s) (concStepOutside_of_try hoOut htry), hnw⟩
    | inr hstep =>
      let ⟨_, s₁, _, _, _, _, _, _, ph', _, _, _, htry, h', hPhW', hCov',
        hlt⟩ := hstep
      have hr' : holderProgressRank (ph' o) ≤ n :=
        Nat.le_of_lt_succ (Nat.lt_of_lt_of_le hlt hr)
      let ⟨s', hreach, hnw⟩ :=
        holder_reaches_wake_outside hoOut n h' hw hPhW' ho hne hCov' hr'
      exact ⟨s', reaches_trans
        (.tail (.refl s) (concStepOutside_of_try hoOut htry)) hreach, hnw⟩

private theorem ne_waiting_of_cov {p : ThreadPhase} {topWord : LockWord}
    (hCov : (p.isHolder = true ∧ topWord = .contended) ∨
      p = .at9 .contended ∨ p = .at10) : p ≠ .waiting := by
  intro hw
  rw [hw] at hCov
  cases hCov with
  | inl h1 => nomatch h1.1
  | inr h2 =>
    cases h2 with
    | inl h9 => nomatch h9
    | inr h10 => nomatch h10

/-- No `FutexInv` state has a progress-deadlocked subsystem. -/
theorem futexInv_not_progress_deadlocked {s : ConcurrentState}
    {tids : List ThreadId} (hInv : FutexInv s) :
    ¬ IsDeadlockedSubsystemProgress (tryConcStepV2 futexProg) s tids := by
  intro hDead
  cases tids with
  | nil => exact hDead.1 rfl
  | cons w rest =>
    let ⟨_, _, _, _, _, _, _, _, _, _, h⟩ := futexInv_unpack hInv
    have hw0 : IsFutexWaiting s w :=
      hDead.2 s (.refl s) w (List.Mem.head _)
    let ⟨hw, hPhW⟩ := phase_eq_waiting_of_isFutexWaiting h hw0
    let ⟨o, ho, hne, hCov⟩ := h.hWaiterCov w hw hPhW
    have hNeWO : _ ≠ ThreadPhase.waiting := ne_waiting_of_cov hCov
    have hoOut : ¬ o ∈ w :: rest := fun hoIn =>
      not_isFutexWaiting_of_ne_waiting h hNeWO (hDead.2 s (.refl s) o hoIn)
    let ⟨s', hreach, hnw⟩ :=
      holder_reaches_wake_outside hoOut 7 h hw hPhW ho hne hCov
        (holderProgressRank_le_7 hCov)
    exact hnw (hDead.2 s' hreach w (List.Mem.head _))

/-- All-interleavings progress-deadlock freedom for `futexProg` starting from
`s2`. -/
theorem futex_mutex_all_interleavings_deadlock_free_progress :
    DeadlockFreeProgress (tryConcStepV2 futexProg) s2 :=
  fun _ _ hReach => futexInv_not_progress_deadlocked (futexInv_reaches hReach)

/-! ## 2. Wait-Episode Depth Well-Formedness (`WaitEpisodeDepthWf`) -/

/-- A thread's `waitEpisodeDepth`, if set, is strictly positive and bounded by
its current call-stack depth. -/
def ThreadWaitWf (th : ConcThreadState) : Prop :=
  ∀ d, th.waitEpisodeDepth = some d → 0 < d ∧ d ≤ th.frames.length

/-- Every thread in `s` satisfies `ThreadWaitWf`. -/
def WaitEpisodeDepthWf (s : ConcurrentState) : Prop :=
  ∀ i th, listGet? s.threads i = some th → ThreadWaitWf th

private theorem nat_le_of_blt_false :
    ∀ {a b : Nat}, Nat.blt a b = false → b ≤ a
  | 0, 0, _ => Nat.le_refl 0
  | 0, _ + 1, h => nomatch h
  | _ + 1, 0, _ => Nat.zero_le _
  | _ + 1, _ + 1, h => Nat.succ_le_succ (nat_le_of_blt_false h)

private theorem nat_beq_refl_df : ∀ n : Nat, Nat.beq n n = true
  | 0 => rfl
  | n + 1 => nat_beq_refl_df n

private theorem nat_beq_eq_df : ∀ a b : Nat, Nat.beq a b = true → a = b
  | 0, 0, _ => rfl
  | _ + 1, 0, h => nomatch h
  | 0, _ + 1, h => nomatch h
  | a + 1, b + 1, h => congrArg Nat.succ (nat_beq_eq_df a b h)

private theorem listGet?_listSet_wf {xs : List ConcThreadState}
    {tid : ThreadId} {th' : ConcThreadState}
    (hxs : ∀ i th, listGet? xs i = some th → ThreadWaitWf th)
    (hth' : ThreadWaitWf th') :
    ∀ i th, listGet? (listSet xs tid th') i = some th →
      ThreadWaitWf th := by
  intro i th hgi
  cases heq : Nat.beq i tid with
  | true =>
    have ei := nat_beq_eq_df _ _ heq
    subst ei
    cases hold : listGet? xs i with
    | none =>
      have hsetNone : ∀ (ys : List ConcThreadState) (k : Nat)
          (v : ConcThreadState), listGet? ys k = none →
          listGet? (listSet ys k v) k = none := by
        intro ys
        induction ys with
        | nil => intro _ _ _; rfl
        | cons _ _ ih =>
          intro k v hk
          cases k with
          | zero => nomatch hk
          | succ k' => exact ih k' v hk
      rw [hsetNone xs i th' hold] at hgi
      nomatch hgi
    | some _ =>
      rw [listGet?_listSet_same hold] at hgi
      have eth := Option.some.inj hgi
      subst eth
      exact hth'
  | false =>
    have hne : tid ≠ i := fun e => by
      rw [e, nat_beq_refl_df] at heq; nomatch heq
    rw [listGet?_listSet_ne hne] at hgi
    exact hxs i th hgi

private theorem threadWaitWf_tick {th : ConcThreadState}
    (h : ThreadWaitWf th) : ThreadWaitWf (tickThreadHb th) := h

private theorem threadWaitWf_settle {th : ConcThreadState}
    (hpos : ∀ d, th.waitEpisodeDepth = some d → 0 < d) :
    ThreadWaitWf (settleWaitEpisode th) := by
  intro d hd
  unfold settleWaitEpisode at hd
  cases hwe : th.waitEpisodeDepth with
  | none => rw [hwe] at hd; dsimp only at hd; rw [hwe] at hd; nomatch hd
  | some d0 =>
    rw [hwe] at hd
    dsimp only at hd
    cases hblt : Nat.blt th.frames.length d0 with
    | true => rw [hblt] at hd; nomatch hd
    | false =>
      rw [hblt] at hd
      have heq : d0 = d := Option.some.inj (hwe.symm.trans hd)
      subst heq
      have hfr : (settleWaitEpisode th).frames = th.frames := by
        unfold settleWaitEpisode
        rw [hwe]
        dsimp only
        rw [hblt]
        rfl
      rw [hfr]
      exact ⟨hpos d0 hwe, nat_le_of_blt_false hblt⟩

private theorem ite_false_eq {α : Type} (a b : α) :
    (if false = true then a else b) = b := rfl

private theorem ite_true_eq {α : Type} (a b : α) :
    (if true = true then a else b) = a := rfl

private theorem ite_bool_cases {α : Type} {P : Prop} {b : Bool} {t e y : α}
    (h : (if b = true then t else e) = y)
    (ht : t = y → P) (he : e = y → P) : P := by
  cases b with
  | true => exact ht h
  | false => exact he h

private theorem ite_bool_elim_true {α : Type} {b : Bool} {t e y : α}
    (hb : b = true) (h : (if b = true then t else e) = y) : t = y := by
  cases b with
  | true => exact h
  | false => nomatch hb

private theorem ite_bool_elim_false {α : Type} {b : Bool} {t e y : α}
    (hb : b = false) (h : (if b = true then t else e) = y) : e = y := by
  cases b with
  | true => nomatch hb
  | false => exact h

private theorem ite_none_eq {α : Type} {c : Bool} {e : Option α} {y : α}
    (h : (if c = true then none else e) = some y) : e = some y := by
  cases c with
  | true => nomatch h
  | false => exact h

private theorem ite_err_eq_ok {α : Type} {c : Bool} {k : FaultKind}
    {e : Option (Except FaultKind α)} {v : α}
    (h : (if c = true then some (.error k) else e) = some (.ok v)) :
    e = some (.ok v) := by
  cases c with
  | true => nomatch h
  | false => exact h

private theorem ite_fault_eq_step {c : Bool} {k : FaultKind}
    {e : Option (StepResult ConcurrentState TerminalOut)}
    {s' : ConcurrentState}
    (h : (if c = true then some (.fault k) else e) = some (.step s')) :
    e = some (.step s') := by
  cases c with
  | true => nomatch h
  | false => exact h

private theorem scGate_ok_elim {α : Type} {mixed fenced : Bool}
    {core demoted : Option (Except FaultKind α)} {v : α}
    (h : scGate mixed fenced core demoted = some (.ok v)) :
    core = some (.ok v) := by
  unfold scGate at h
  cases hm : mixed && fenced with
  | true => rw [hm] at h; nomatch h
  | false =>
    rw [hm] at h
    cases hc : core with
    | some _ =>
      rw [hc] at h
      exact congrArg some (Option.some.inj h)
    | none =>
      rw [hc] at h
      cases hmd : mixed && demoted.isSome with
      | true => rw [hmd] at h; nomatch h
      | false => rw [hmd] at h; nomatch h

private theorem applyAtomicLoadOrc11_we {tid : ThreadId} {ord : AtomicOrdering}
    {aid off sz msgIdx : Nat} {s : ConcurrentState} {th th' : ConcThreadState}
    {bs : List AllocByte} {ex : List AllocConcExtra} {sc : MoView}
    (h : applyAtomicLoadOrc11 tid ord aid off sz msgIdx s th =
      some (.ok (bs, ex, th', sc))) :
    th'.waitEpisodeDepth = th.waitEpisodeDepth := by
  unfold applyAtomicLoadOrc11 at h
  cases ord with
  | release | acqRel => nomatch h
  | relaxed | acquire | seqCst =>
    dsimp only at h
    cases h1 : lookupLiveAllocRange s.mem aid off sz with
    | none => rw [h1] at h; nomatch h
    | some alloc =>
      rw [h1] at h; dsimp only at h
      cases h2 : applyAtomicReadRange tid th.hbClocks.hbCur off sz
          (getExtra s.concExtras aid) with
      | error _ => rw [h2] at h; nomatch h
      | ok p =>
        rw [h2] at h; dsimp only at h
        cases h3 : listGet? (prepareAtomicPool alloc p.1 p.2 off sz).2.msgs
            msgIdx with
        | none => rw [h3] at h; nomatch h
        | some msg =>
          rw [h3] at h; dsimp only at h
          have hok := ite_none_eq h
          injection hok with h1; injection h1 with hp
          injection hp with _ hp1; injection hp1 with _ hp2
          injection hp2 with hth _
          rw [← hth]; rfl

private theorem applyAtomicRmwOrc11_we {tid : ThreadId} {ord : AtomicOrdering}
    {aid off sz msgIdx : Nat} {toTs : DenseTime}
    {computeNext : List AllocByte → Except FaultKind (List AllocByte)}
    {s : ConcurrentState} {th th' : ConcThreadState} {bs : List AllocByte}
    {mem : MemoryState} {ex : List AllocConcExtra} {sc : MoView}
    (h : applyAtomicRmwOrc11 tid ord aid off sz msgIdx toTs computeNext s th =
      some (.ok (bs, mem, ex, th', sc))) :
    th'.waitEpisodeDepth = th.waitEpisodeDepth := by
  unfold applyAtomicRmwOrc11 at h
  cases h1 : lookupLiveAllocRange s.mem aid off sz with
  | none => rw [h1] at h; nomatch h
  | some alloc =>
    rw [h1] at h; dsimp only at h
    cases h2 : applyAtomicWriteRange tid true th.hbClocks.hbCur off sz
        (getExtra s.concExtras aid) with
    | error _ => rw [h2] at h; nomatch h
    | ok p =>
      rw [h2] at h; dsimp only at h
      cases h3 : listGet? (prepareAtomicPool alloc p.1 p.2 off sz).2.msgs
          msgIdx with
      | none => rw [h3] at h; nomatch h
      | some msg =>
        rw [h3] at h; dsimp only at h
        have h4 := ite_none_eq h
        cases h5 : computeNext msg.bytes with
        | error _ => rw [h5] at h4; nomatch h4
        | ok newBytes =>
          rw [h5] at h4; dsimp only at h4
          have hok := ite_err_eq_ok h4
          injection hok with he; injection he with hp
          injection hp with _ hp1; injection hp1 with _ hp2
          injection hp2 with _ hp3; injection hp3 with hth _
          rw [← hth]; rfl

private theorem applyAtomicCasOrc11_we {isWeak : Bool} {tid : ThreadId}
    {succOrd failOrd : AtomicOrdering} {aid off sz msgIdx : Nat}
    {toTs : DenseTime} {sp : Bool}
    {bytesMatch : List AllocByte → Except FaultKind Bool}
    {newBytes : List AllocByte} {s : ConcurrentState}
    {th th' : ConcThreadState} {okB : Bool} {bs : List AllocByte}
    {mem : MemoryState} {ex : List AllocConcExtra} {sc : MoView}
    (h : applyAtomicCasOrc11 isWeak tid succOrd failOrd aid off sz msgIdx toTs
        sp bytesMatch newBytes s th =
      some (.ok (okB, bs, mem, ex, th', sc))) :
    th'.waitEpisodeDepth = th.waitEpisodeDepth := by
  unfold applyAtomicCasOrc11 at h
  cases failOrd with
  | release | acqRel => nomatch h
  | relaxed | acquire | seqCst =>
    dsimp only at h
    have h0 := ite_none_eq (ite_err_eq_ok h)
    cases h1 : lookupLiveAllocRange s.mem aid off sz with
    | none => rw [h1] at h0; nomatch h0
    | some alloc =>
      rw [h1] at h0; dsimp only at h0
      cases h2 : applyAtomicReadRange tid th.hbClocks.hbCur off sz
          (getExtra s.concExtras aid) with
      | error _ => rw [h2] at h0; nomatch h0
      | ok pr =>
        rw [h2] at h0; dsimp only at h0
        cases h3 : listGet? (prepareAtomicPool alloc pr.1 pr.2 off sz).2.msgs
            msgIdx with
        | none => rw [h3] at h0; nomatch h0
        | some msg =>
          rw [h3] at h0; dsimp only at h0
          have h4 := ite_none_eq h0
          cases hbm : bytesMatch msg.bytes with
          | error _ => rw [hbm] at h4; nomatch h4
          | ok matched =>
            rw [hbm] at h4; dsimp only at h4
            cases hms : matched && !sp with
            | true =>
              rw [hms, ite_true_eq] at h4
              have h5 := ite_none_eq h4
              cases h6 : applyAtomicWriteRange tid true th.hbClocks.hbCur
                  off sz (prepareAtomicPool alloc pr.1 pr.2 off sz).1 with
              | error _ => rw [h6] at h5; nomatch h5
              | ok pw =>
                rw [h6] at h5
                have hok := ite_none_eq h5
                injection hok with he; injection he with hp
                injection hp with _ hp1; injection hp1 with _ hp2
                injection hp2 with _ hp3; injection hp3 with _ hp4
                injection hp4 with hth _
                rw [← hth]; rfl
            | false =>
              rw [hms, ite_false_eq] at h4
              have hok := ite_none_eq h4
              injection hok with he; injection he with hp
              injection hp with _ hp1; injection hp1 with _ hp2
              injection hp2 with _ hp3; injection hp3 with _ hp4
              injection hp4 with hth _
              rw [← hth]; rfl

private theorem wf_finishAtomicConcStepV2 {tid : ThreadId} {body : Body}
    {frame : FrameState} {rest : List FrameState} {s s' : ConcurrentState}
    {th thPost : ConcThreadState} {locals1 : List LocalSlot}
    {argReadAccs : List MemAccess} {dst : Place}
    {target : Option BasicBlockId} {retVal : Val} {memPost : MemoryState}
    {extrasPost : List AllocConcExtra} {sGlobalScPost : MoView}
    (hWf : WaitEpisodeDepthWf s) (hth : listGet? s.threads tid = some th)
    (hfr : th.frames = frame :: rest)
    (hwe : thPost.waitEpisodeDepth = th.waitEpisodeDepth)
    (hstep : finishAtomicConcStepV2 tid body frame s th locals1 argReadAccs
        dst target retVal memPost extrasPost thPost sGlobalScPost =
      .step s') : WaitEpisodeDepthWf s' := by
  unfold finishAtomicConcStepV2 at hstep
  cases h1 : applyMemAccesses tid th.hbClocks.hbCur argReadAccs extrasPost with
  | error _ => rw [h1] at hstep; nomatch hstep
  | ok ex1 =>
    rw [h1] at hstep; dsimp only at hstep
    cases h2 : writeCallResultV2 body frame memPost locals1 dst retVal target
        with
    | error _ => rw [h2] at hstep; nomatch hstep
    | ok w =>
      rw [h2] at hstep; dsimp only at hstep
      cases h3 : applyMemAccesses tid thPost.hbClocks.hbCur w.2.2 ex1 with
      | error _ => rw [h3] at hstep; nomatch hstep
      | ok _ =>
        rw [h3] at hstep; dsimp only at hstep
        have hs := StepResult.step.inj hstep
        subst hs
        refine listGet?_listSet_wf hWf (threadWaitWf_tick ?_)
        intro d hd
        have hd0 : th.waitEpisodeDepth = some d := hwe.symm.trans hd
        have hw := hWf tid th hth d hd0
        rw [hfr] at hw
        rw [hfr]
        exact hw

private theorem wf_blockFutexWaitV2 {tid : ThreadId} {frame : FrameState}
    {rest : List FrameState} {s s' : ConcurrentState}
    {th thPost : ConcThreadState} {locals1 : List LocalSlot}
    {argReadAccs : List MemAccess} {addr : AllocAddr} {memPost : MemoryState}
    {extrasPost : List AllocConcExtra} {sGlobalScPost : MoView}
    (hWf : WaitEpisodeDepthWf s) (hth : listGet? s.threads tid = some th)
    (hfr : th.frames = frame :: rest)
    (hwe : thPost.waitEpisodeDepth = th.waitEpisodeDepth)
    (hstep : blockFutexWaitV2 tid frame s th locals1 argReadAccs addr memPost
        extrasPost thPost sGlobalScPost = .step s') :
    WaitEpisodeDepthWf s' := by
  unfold blockFutexWaitV2 at hstep
  cases h1 : applyMemAccesses tid th.hbClocks.hbCur argReadAccs extrasPost with
  | error _ => rw [h1] at hstep; nomatch hstep
  | ok _ =>
    rw [h1] at hstep; dsimp only at hstep
    have hs := StepResult.step.inj hstep
    subst hs
    refine listGet?_listSet_wf hWf (threadWaitWf_tick ?_)
    intro d hd
    dsimp only at hd
    have heq := Option.some.inj hd
    cases h0 : thPost.waitEpisodeDepth with
    | some d0 =>
      rw [h0] at heq
      subst heq
      have hw := hWf tid th hth d0 (hwe.symm.trans h0)
      rw [hfr] at hw
      rw [hfr]
      exact hw
    | none =>
      rw [h0] at heq
      subst heq
      rw [hfr]
      exact ⟨Nat.zero_lt_succ rest.length, Nat.le_refl _⟩

private theorem resumeFutexWaitV2_wf {p : Program} {wth wth' : ConcThreadState}
    {ret : Bool} {mem mem' : MemoryState}
    {extras extras' : List AllocConcExtra}
    (hWfW : ThreadWaitWf wth)
    (hres : resumeFutexWaitV2 p wth ret mem extras =
      .ok (wth', mem', extras')) : ThreadWaitWf wth' := by
  unfold resumeFutexWaitV2 at hres
  cases hst : wth.status with
  | active => rw [hst] at hres; nomatch hres
  | finished _ => rw [hst] at hres; nomatch hres
  | waiting _ =>
    rw [hst] at hres
    cases hfr : wth.frames with
    | nil => rw [hfr] at hres; nomatch hres
    | cons frame rest =>
      rw [hfr] at hres; dsimp only at hres
      cases h1 : Trusted.MirSemantics.getElem? p.bodies frame.defId with
      | none => rw [h1] at hres; nomatch hres
      | some body =>
        rw [h1] at hres; dsimp only at hres
        cases h2 : Trusted.MirSemantics.getElem? body.basicBlocks
            frame.blockIdx with
        | none => rw [h2] at hres; nomatch hres
        | some bb =>
          rw [h2] at hres; dsimp only at hres
          cases h3 : !Nat.beq frame.stmtIdx bb.statements.length with
          | true => rw [h3] at hres; nomatch hres
          | false =>
            rw [h3, ite_false_eq] at hres
            cases h4 : bb.terminator with
            | osSync eff _ dst target _ =>
              rw [h4] at hres
              cases eff with
              | futexWake => nomatch hres
              | futexWait =>
                dsimp only at hres
                cases h5 : writeCallResultV2 body frame mem frame.locals dst
                    (.bool ret) target with
                | error _ => rw [h5] at hres; nomatch hres
                | ok wr =>
                  rw [h5] at hres; dsimp only at hres
                  cases h6 : applyMemAccesses wth.tid wth.hbClocks.hbCur
                      wr.2.2 extras with
                  | error _ => rw [h6] at hres; nomatch hres
                  | ok _ =>
                    rw [h6] at hres
                    injection hres with hp
                    injection hp with hwth _
                    rw [← hwth]
                    intro d hd
                    have hw := hWfW d hd
                    rw [hfr] at hw
                    exact hw
            | goto _ | switchInt _ _ | return_ | unreachable | unwindResume
            | assert _ _ _ _ _ | call _ _ _ _ _ | coreCall _ _ _ _ _
            | sysrootCall _ _ _ _ _ | callNe _ _ _ _ _
            | callVia _ _ _ _ _ _ | vtableCall _ _ _ _ _ _
            | callIndirect _ _ _ _ _ _ | drop _ _ _ | unsupported =>
              rw [h4] at hres; nomatch hres

private theorem wf_seqRes_step {tid : ThreadId} {s s' : ConcurrentState}
    {th : ConcThreadState} {ex1 : List AllocConcExtra}
    (hWf : WaitEpisodeDepthWf s) (hth : listGet? s.threads tid = some th) :
    ∀ (seqRes : StepResult State TerminalOut),
      (match seqRes with
       | .fault k => StepResult.fault k
       | .done out =>
         let thDone := tickThreadHb (settleWaitEpisode
           { th with frames := [], status := .finished out })
         StepResult.step { s with
           concExtras := syncExtrasWithMem s.mem ex1
           threads := listSet s.threads tid thDone }
       | .step seqNext =>
         let thNext := tickThreadHb (settleWaitEpisode
           { th with frames := seqNext.frames })
         StepResult.step { s with
           mem := seqNext.mem
           callerMem := seqNext.callerMem
           concExtras := syncExtrasWithMem seqNext.mem ex1
           threads := listSet s.threads tid thNext }) =
        (StepResult.step s' : StepResult ConcurrentState TerminalOut) →
      WaitEpisodeDepthWf s'
  | .fault _, h => nomatch h
  | .done _, h => by
    have hs := StepResult.step.inj h; subst hs
    exact listGet?_listSet_wf hWf
      (threadWaitWf_tick (threadWaitWf_settle
        (fun d hd => (hWf tid th hth d hd).1)))
  | .step _, h => by
    have hs := StepResult.step.inj h; subst hs
    exact listGet?_listSet_wf hWf
      (threadWaitWf_tick (threadWaitWf_settle
        (fun d hd => (hWf tid th hth d hd).1)))

private theorem wf_evalNonAtomicConcStepV2 {p : Program} {tid : ThreadId}
    {s s' : ConcurrentState} {th : ConcThreadState}
    (hWf : WaitEpisodeDepthWf s) (hth : listGet? s.threads tid = some th)
    (hstep : evalNonAtomicConcStepV2 p tid s th = .step s') :
    WaitEpisodeDepthWf s' := by
  unfold evalNonAtomicConcStepV2 at hstep
  cases hfr : th.frames with
  | nil => rw [hfr] at hstep; nomatch hstep
  | cons frame rest =>
    rw [hfr] at hstep; dsimp only at hstep
    cases h1 : Trusted.MirSemantics.getElem? p.bodies frame.defId with
    | none => rw [h1] at hstep; nomatch hstep
    | some body =>
      rw [h1] at hstep; dsimp only at hstep
      cases h2 : stepAccessesV2 p body frame rest s.mem with
      | error _ => rw [h2] at hstep; nomatch hstep
      | ok accs =>
        rw [h2] at hstep; dsimp only at hstep
        cases h3 : applyMemAccesses tid th.hbClocks.hbCur accs s.concExtras with
        | error _ => rw [h3] at hstep; nomatch hstep
        | ok _ =>
          rw [h3] at hstep; dsimp only at hstep
          exact wf_seqRes_step hWf hth _ hstep

private theorem wf_atomicLoad_step {tid : ThreadId} {frame : FrameState}
    {s s' : ConcurrentState} {th : ConcThreadState} {act : ConcThreadAction}
    {o4 o5 o6 o7 o8 o9 o10 o11 : Option Val}
    (hWf : WaitEpisodeDepthWf s) (hth : listGet? s.threads tid = some th)
    (hfr : th.frames = [frame])
    (hlocs : frame.locals = [
      .immediate (some .unit), .immediate (some (ptrTo 2)),
      .immediate (some (ptrTo 1)), .immediate (some (.optionVal none)),
      .immediate o4, .immediate o5, .immediate o6, .immediate o7,
      .immediate o8, .immediate o9, .immediate o10, .immediate o11])
    (hstep : evalAtomicConcCallV2 tid futexBody frame s th act
        (.atomicLoad wordTy) [.copy ⟨1, []⟩, ordRelaxed]
        ⟨6, []⟩ (some 3) = some (.step s')) : WaitEpisodeDepthWf s' := by
  have hargs : evalArgOperandsV2 futexBody.locals frame.locals s.mem
      [.copy ⟨1, []⟩, ordRelaxed] =
      .ok ([(.ref .shared (.atomic wordTy), .ptr ⟨some 2, 0, .isize⟩),
            (.enum ordTy, .enumVal ordTy 0)], frame.locals, s.mem) := by
    rw [hlocs]; rfl
  have hdst : placeStaticTyV2 futexBody.locals ⟨6, []⟩ = some wordTy := rfl
  have hord : decodeAtomicOrdV2 (.enumVal ordTy 0) = .ok .relaxed := rfl
  have hlay : layoutOfTyV2 wordTy = some { size := 4, alignLog2 := 2 } := rfl
  unfold evalAtomicConcCallV2 at hstep
  rw [hargs, hdst] at hstep
  dsimp only at hstep
  have h0 := ite_fault_eq_step hstep
  rw [hord] at h0; dsimp only at h0
  rw [hlay] at h0
  cases href : refValidInMem s.mem .shared (.atomic wordTy)
      (.ptr ⟨some 2, 0, .isize⟩) with
  | error _ => rw [href] at h0; nomatch h0
  | ok _ =>
    rw [href] at h0; dsimp only at h0
    cases act with
    | stepNormal => nomatch h0
    | atomicSelect msgIdx _ _ _ =>
      dsimp only at h0
      cases hl : applyAtomicLoadGated tid .relaxed 2 ((0 : UInt64).toNat) 4
          msgIdx s th with
      | none => rw [hl] at h0; nomatch h0
      | some r =>
        rw [hl] at h0
        cases r with
        | error _ => nomatch h0
        | ok res =>
          dsimp only at h0
          cases hd : decodeValV2 profileV2TargetEndian wordTy res.1 with
          | error _ => rw [hd] at h0; nomatch h0
          | ok ov =>
            rw [hd] at h0
            cases ov with
            | none => nomatch h0
            | some _ =>
              exact wf_finishAtomicConcStepV2 hWf hth hfr
                (applyAtomicLoadOrc11_we (scGate_ok_elim hl))
                (Option.some.inj h0)

private theorem wf_atomicSwap_step {tid : ThreadId} {frame : FrameState}
    {s s' : ConcurrentState} {th : ConcThreadState} {act : ConcThreadAction}
    {wOrd ordIdx : Nat} {ordOpV : Operand} {ord : AtomicOrdering}
    {dstId : LocalId} {tgt : BasicBlockId} {newBytes : List AllocByte}
    (hWf : WaitEpisodeDepthWf s) (hth : listGet? s.threads tid = some th)
    (hfr : th.frames = [frame])
    (hargs : evalArgOperandsV2 futexBody.locals frame.locals s.mem
        [.copy ⟨1, []⟩, wordOp wOrd, ordOpV] =
      .ok ([(.ref .shared (.atomic wordTy), .ptr ⟨some 2, 0, .isize⟩),
            (wordTy, .scalar ⟨.i32, false, BitVec.ofNat 128 wOrd⟩),
            (.enum ordTy, .enumVal ordTy ordIdx)],
        frame.locals, s.mem))
    (hdst : placeStaticTyV2 futexBody.locals ⟨dstId, []⟩ = some wordTy)
    (hord : decodeAtomicOrdV2 (.enumVal ordTy ordIdx) = .ok ord)
    (henc : encodeValV2 profileV2TargetEndian wordTy
        (.scalar ⟨.i32, false, BitVec.ofNat 128 wOrd⟩) = .ok newBytes)
    (hstep : evalAtomicConcCallV2 tid futexBody frame s th act
        (.atomicSwap wordTy) [.copy ⟨1, []⟩, wordOp wOrd, ordOpV]
        ⟨dstId, []⟩ (some tgt) = some (.step s')) :
    WaitEpisodeDepthWf s' := by
  have hlay : layoutOfTyV2 wordTy = some { size := 4, alignLog2 := 2 } := rfl
  unfold evalAtomicConcCallV2 at hstep
  rw [hargs, hdst] at hstep
  dsimp only at hstep
  have h0 := ite_fault_eq_step hstep
  rw [hord] at h0; dsimp only at h0
  rw [hlay, henc] at h0
  cases href : refValidInMem s.mem .shared (.atomic wordTy)
      (.ptr ⟨some 2, 0, .isize⟩) with
  | error _ => rw [href] at h0; nomatch h0
  | ok _ =>
    rw [href] at h0; dsimp only at h0
    cases act with
    | stepNormal => nomatch h0
    | atomicSelect msgIdx _ toTs _ =>
      dsimp only at h0
      cases hr0 : applyAtomicRmwGated tid ord 2 ((0 : UInt64).toNat) 4 msgIdx
          toTs (fun _ => .ok newBytes) s th with
      | none => rw [hr0] at h0; nomatch h0
      | some r =>
        rw [hr0] at h0
        cases r with
        | error _ => nomatch h0
        | ok res =>
          dsimp only at h0
          cases hd : decodeValV2 profileV2TargetEndian wordTy res.1 with
          | error _ => rw [hd] at h0; nomatch h0
          | ok ov =>
            rw [hd] at h0
            cases ov with
            | none => nomatch h0
            | some _ =>
              exact wf_finishAtomicConcStepV2 hWf hth hfr
                (applyAtomicRmwOrc11_we (scGate_ok_elim hr0))
                (Option.some.inj h0)

private theorem wf_atomicCas_step {tid : ThreadId} {frame : FrameState}
    {s s' : ConcurrentState} {th : ConcThreadState} {act : ConcThreadAction}
    {o4 o5 o6 o7 o8 o9 o10 o11 : Option Val}
    (hWf : WaitEpisodeDepthWf s) (hth : listGet? s.threads tid = some th)
    (hfr : th.frames = [frame])
    (hlocs : frame.locals = [
      .immediate (some .unit), .immediate (some (ptrTo 2)),
      .immediate (some (ptrTo 1)), .immediate (some (.optionVal none)),
      .immediate o4, .immediate o5, .immediate o6, .immediate o7,
      .immediate o8, .immediate o9, .immediate o10, .immediate o11])
    (hstep : evalAtomicConcCallV2 tid futexBody frame s th act
        (.atomicCompareExchange wordTy)
        [.copy ⟨1, []⟩, wordOp 0, wordOp 1, ordAcquire, ordRelaxed]
        ⟨4, []⟩ (some 1) = some (.step s')) : WaitEpisodeDepthWf s' := by
  have hargs : evalArgOperandsV2 futexBody.locals frame.locals s.mem
      [.copy ⟨1, []⟩, wordOp 0, wordOp 1, ordAcquire, ordRelaxed] =
      .ok ([(.ref .shared (.atomic wordTy), .ptr ⟨some 2, 0, .isize⟩),
            (wordTy, LockWord.unlocked.val),
            (wordTy, LockWord.locked.val),
            (.enum ordTy, .enumVal ordTy 2),
            (.enum ordTy, .enumVal ordTy 0)], frame.locals, s.mem) := by
    rw [hlocs]; rfl
  have hdst : placeStaticTyV2 futexBody.locals ⟨4, []⟩ =
      some resultWordTy := rfl
  have hord2 : decodeAtomicOrdV2 (.enumVal ordTy 2) = .ok .acquire := rfl
  have hord0 : decodeAtomicOrdV2 (.enumVal ordTy 0) = .ok .relaxed := rfl
  have hlay : layoutOfTyV2 wordTy = some { size := 4, alignLog2 := 2 } := rfl
  have henc : encodeValV2 profileV2TargetEndian wordTy LockWord.locked.val =
      .ok LockWord.locked.bytes := rfl
  unfold evalAtomicConcCallV2 at hstep
  rw [hargs, hdst] at hstep
  dsimp only at hstep
  have h0 := ite_fault_eq_step hstep
  rw [hord2, hord0] at h0; dsimp only at h0
  rw [hlay, henc] at h0
  cases href : refValidInMem s.mem .shared (.atomic wordTy)
      (.ptr ⟨some 2, 0, .isize⟩) with
  | error _ => rw [href] at h0; nomatch h0
  | ok _ =>
    rw [href] at h0; dsimp only at h0
    cases act with
    | stepNormal => nomatch h0
    | atomicSelect msgIdx _ toTs sp =>
      dsimp only at h0
      cases hc0 : applyAtomicCasGated false tid .acquire .relaxed 2
          ((0 : UInt64).toNat) 4 msgIdx toTs sp _ LockWord.locked.bytes
          s th with
      | none => rw [hc0] at h0; nomatch h0
      | some r =>
        rw [hc0] at h0
        cases r with
        | error _ => nomatch h0
        | ok res =>
          dsimp only at h0
          cases hd : decodeValV2 profileV2TargetEndian wordTy res.2.1 with
          | error _ => rw [hd] at h0; nomatch h0
          | ok ov =>
            rw [hd] at h0
            cases ov with
            | none => nomatch h0
            | some _ =>
              exact wf_finishAtomicConcStepV2 hWf hth hfr
                (applyAtomicCasOrc11_we (scGate_ok_elim hc0))
                (Option.some.inj h0)

private theorem wf_futexWait_step {tid : ThreadId} {frame : FrameState}
    {s s' : ConcurrentState} {th : ConcThreadState} {act : ConcThreadAction}
    {o4 o5 o6 o7 o8 o9 o10 o11 : Option Val}
    (hWf : WaitEpisodeDepthWf s) (hth : listGet? s.threads tid = some th)
    (hfr : th.frames = [frame])
    (hlocs : frame.locals = [
      .immediate (some .unit), .immediate (some (ptrTo 2)),
      .immediate (some (ptrTo 1)), .immediate (some (.optionVal none)),
      .immediate o4, .immediate o5, .immediate o6, .immediate o7,
      .immediate o8, .immediate o9, .immediate o10, .immediate o11])
    (hstep : evalOsSyncConcV2 futexProg tid futexBody frame s th act
        .futexWait [.copy ⟨1, []⟩, wordOp 2, .copy ⟨3, []⟩]
        ⟨8, []⟩ (some 2) = some (.step s')) : WaitEpisodeDepthWf s' := by
  have hargs : evalArgOperandsV2 futexBody.locals frame.locals s.mem
      [.copy ⟨1, []⟩, wordOp 2, .copy ⟨3, []⟩] =
      .ok ([(.ref .shared (.atomic wordTy), .ptr ⟨some 2, 0, .isize⟩),
            (wordTy, LockWord.contended.val),
            (timeoutTy, .optionVal none)], frame.locals, s.mem) := by
    rw [hlocs]; rfl
  have hdst : placeStaticTyV2 futexBody.locals ⟨8, []⟩ = some .bool := rfl
  have hlay : layoutOfTyV2 wordTy = some { size := 4, alignLog2 := 2 } := rfl
  unfold evalOsSyncConcV2 at hstep
  rw [hargs, hdst] at hstep
  dsimp only at hstep
  have h0 := ite_fault_eq_step hstep
  rw [hlay] at h0
  cases href : refValidInMem s.mem .shared (.atomic wordTy)
      (.ptr ⟨some 2, 0, .isize⟩) with
  | error _ => rw [href] at h0; nomatch h0
  | ok _ =>
    rw [href] at h0; dsimp only at h0
    cases act with
    | stepNormal => nomatch h0
    | atomicSelect msgIdx _ _ _ =>
      dsimp only at h0
      cases hl : applyAtomicLoadGated tid .relaxed 2 ((0 : UInt64).toNat) 4
          msgIdx s _ with
      | none => rw [hl] at h0; nomatch h0
      | some r =>
        rw [hl] at h0
        cases r with
        | error _ => nomatch h0
        | ok res =>
          dsimp only at h0
          cases hd : decodeValV2 profileV2TargetEndian wordTy res.1 with
          | error _ => rw [hd] at h0; nomatch h0
          | ok ov =>
            rw [hd] at h0
            cases ov with
            | none => nomatch h0
            | some cv =>
              dsimp only at h0
              cases heq : atomicValsEqual cv LockWord.contended.val with
              | none => rw [heq] at h0; nomatch h0
              | some b =>
                rw [heq] at h0
                have hwe := applyAtomicLoadOrc11_we (scGate_ok_elim hl)
                cases b with
                | false =>
                  exact wf_finishAtomicConcStepV2 hWf hth hfr hwe
                    (Option.some.inj h0)
                | true =>
                  exact wf_blockFutexWaitV2 hWf hth hfr hwe
                    (Option.some.inj h0)

private theorem wf_futexWake_step {tid : ThreadId} {frame : FrameState}
    {s s' : ConcurrentState} {th : ConcThreadState} {act : ConcThreadAction}
    {o4 o5 o6 o7 o8 o9 o10 o11 : Option Val}
    (hWf : WaitEpisodeDepthWf s) (hth : listGet? s.threads tid = some th)
    (hfr : th.frames = [frame])
    (hlocs : frame.locals = [
      .immediate (some .unit), .immediate (some (ptrTo 2)),
      .immediate (some (ptrTo 1)), .immediate (some (.optionVal none)),
      .immediate o4, .immediate o5, .immediate o6, .immediate o7,
      .immediate o8, .immediate o9, .immediate o10, .immediate o11])
    (hstep : evalOsSyncConcV2 futexProg tid futexBody frame s th act
        .futexWake [.copy ⟨1, []⟩] ⟨11, []⟩ (some 11) =
      some (.step s')) : WaitEpisodeDepthWf s' := by
  have hargs : evalArgOperandsV2 futexBody.locals frame.locals s.mem
      [.copy ⟨1, []⟩] =
      .ok ([(.ref .shared (.atomic wordTy), .ptr ⟨some 2, 0, .isize⟩)],
        frame.locals, s.mem) := by
    rw [hlocs]; rfl
  have hdst : placeStaticTyV2 futexBody.locals ⟨11, []⟩ = some .bool := rfl
  have hlay : layoutOfTyV2 wordTy = some { size := 4, alignLog2 := 2 } := rfl
  unfold evalOsSyncConcV2 at hstep
  rw [hargs, hdst] at hstep
  dsimp only at hstep
  have h0 := ite_fault_eq_step hstep
  rw [hlay] at h0
  cases href : refValidInMem s.mem .shared (.atomic wordTy)
      (.ptr ⟨some 2, 0, .isize⟩) with
  | error _ => rw [href] at h0; nomatch h0
  | ok _ =>
    rw [href] at h0; dsimp only at h0
    cases act with
    | atomicSelect _ _ _ _ => nomatch h0
    | stepNormal =>
      dsimp only at h0
      cases hlv : lookupLiveAllocRange s.mem 2 ((0 : UInt64).toNat) 4 with
      | none => rw [hlv] at h0; nomatch h0
      | some _ =>
        rw [hlv] at h0; dsimp only at h0
        have hwake := Option.some.inj h0
        unfold evalFutexWakeV2 at hwake
        dsimp only at hwake
        let addr : AllocAddr := (2, (0 : UInt64).toNat)
        cases hws : (getFutexSlot s.futexTable addr).waiters with
        | nil =>
          rw [hws] at hwake; dsimp only at hwake
          let s0 : ConcurrentState :=
            { s with
              futexTable := setFutexSlot s.futexTable addr
                { moView := moViewJoin (getFutexSlot s.futexTable addr).moView
                    th.moCur
                  hbClock := th.hbClocks.hbCur
                  waiters := [] } }
          exact wf_finishAtomicConcStepV2 (s := s0) hWf hth hfr rfl hwake
        | cons w restW =>
          rw [hws] at hwake; dsimp only at hwake
          cases hne : Nat.beq w tid with
          | true => rw [hne] at hwake; nomatch hwake
          | false =>
            rw [hne] at hwake
            cases hwth : listGet? s.threads w with
            | none => rw [hwth] at hwake; nomatch hwake
            | some wth =>
              rw [hwth] at hwake; dsimp only at hwake
              let slotRel : FutexSlot :=
                { moView := moViewJoin (getFutexSlot s.futexTable addr).moView
                    th.moCur
                  hbClock := th.hbClocks.hbCur
                  waiters := w :: restW }
              cases hres : resumeFutexWaitV2 futexProg
                  (futexAcquireSlot slotRel wth) true s.mem s.concExtras with
              | error _ => rw [hres] at hwake; nomatch hwake
              | ok rres =>
                rw [hres] at hwake; dsimp only at hwake
                have hWfAcq : ThreadWaitWf (futexAcquireSlot slotRel wth) :=
                  hWf w wth hwth
                have hWfW : ThreadWaitWf rres.1 :=
                  resumeFutexWaitV2_wf hWfAcq hres
                let s1 : ConcurrentState :=
                  { s with
                    threads := listSet s.threads w rres.1
                    futexTable := setFutexSlot s.futexTable addr
                      { slotRel with waiters := restW } }
                have hWf1 : WaitEpisodeDepthWf s1 :=
                  listGet?_listSet_wf hWf hWfW
                have hneWT : w ≠ tid := fun e => by
                  rw [e, nat_beq_refl_df] at hne; nomatch hne
                have hth1 : listGet? s1.threads tid = some th := by
                  dsimp only [s1]
                  rw [listGet?_listSet_ne hneWT]; exact hth
                exact wf_finishAtomicConcStepV2 hWf1 hth1 hfr rfl hwake

private theorem wf_nonAtomic_act {p : Program} {tid : ThreadId}
    {s s' : ConcurrentState} {th : ConcThreadState} {act : ConcThreadAction}
    (hWf : WaitEpisodeDepthWf s) (hth : listGet? s.threads tid = some th)
    (h : (match act with
      | .stepNormal => some (evalNonAtomicConcStepV2 p tid s th)
      | _ => none) = some (.step s')) : WaitEpisodeDepthWf s' := by
  cases act with
  | atomicSelect _ _ _ _ => nomatch h
  | stepNormal => exact wf_evalNonAtomicConcStepV2 hWf hth (Option.some.inj h)

/-- Every accepted `tryConcStepV2` step of `futexProg` from a `FutexInv` state
preserves `WaitEpisodeDepthWf`. -/
theorem waitEpisodeDepthWf_try_step {s s' : ConcurrentState} {c : ConcChoice}
    (hInv : FutexInv s) (hWf : WaitEpisodeDepthWf s)
    (htry : tryConcStepV2 futexProg s c = some (.step s')) :
    WaitEpisodeDepthWf s' := by
  unfold tryConcStepV2 at htry
  cases hth : listGet? s.threads c.tid with
  | none => rw [hth] at htry; nomatch htry
  | some th =>
    rw [hth] at htry; dsimp only at htry
    cases hst : th.status with
    | finished _ => rw [hst] at htry; nomatch htry
    | waiting _ =>
      rw [hst] at htry; dsimp only at htry
      cases hact : c.action with
      | atomicSelect _ _ _ _ => rw [hact] at htry; nomatch htry
      | stepNormal =>
        rw [hact] at htry
        have hsp := Option.some.inj htry
        unfold futexSpuriousWakeV2 at hsp
        cases hres : resumeFutexWaitV2 futexProg th false s.mem s.concExtras
            with
        | error _ => rw [hres] at hsp; nomatch hsp
        | ok rres =>
          rw [hres] at hsp
          have hs := StepResult.step.inj hsp
          subst hs
          exact listGet?_listSet_wf hWf
            (resumeFutexWaitV2_wf (hWf c.tid th hth) hres)
    | active =>
      rw [hst] at htry; dsimp only at htry
      let ⟨_, _, _, _, _, _, _, _, _, _, hS⟩ := futexInv_unpack hInv
      let ⟨frame, o4, o5, o6, o7, o8, o9, o10, o11, hfr, hdef, hlocs⟩ :=
        active_frame_locals hS hth hst
      have hbody : Trusted.MirSemantics.getElem? futexProg.bodies 0 =
          some futexBody := rfl
      rw [hfr] at htry; dsimp only at htry
      rw [hdef, hbody] at htry; dsimp only at htry
      exact match hblk : frame.blockIdx with
      | 0 => by
        have hbb : Trusted.MirSemantics.getElem? futexBody.basicBlocks 0 =
            some { statements := []
                   terminator := .coreCall (.atomicCompareExchange wordTy)
                     [.copy ⟨1, []⟩, wordOp 0, wordOp 1, ordAcquire,
                      ordRelaxed]
                     ⟨4, []⟩ (some 1) .continue_ } := rfl
        rw [hblk, hbb] at htry; dsimp only at htry
        exact ite_bool_cases htry
          (fun h => wf_atomicCas_step hWf hth hfr hlocs
            (ite_bool_elim_true rfl h))
          (wf_nonAtomic_act hWf hth)
      | 1 => by
        have hbb : Trusted.MirSemantics.getElem? futexBody.basicBlocks 1 =
            some { statements :=
                     [.assign ⟨5, []⟩ (.discriminant ⟨4, []⟩)]
                   terminator := .switchInt (.copy ⟨5, []⟩)
                     ⟨[(BitVec.ofNat 128 0, 7)], 2⟩ } := rfl
        rw [hblk, hbb] at htry; dsimp only at htry
        exact ite_bool_cases htry (wf_nonAtomic_act hWf hth)
          (wf_nonAtomic_act hWf hth)
      | 2 => by
        have hbb : Trusted.MirSemantics.getElem? futexBody.basicBlocks 2 =
            some { statements := []
                   terminator := .coreCall (.atomicLoad wordTy)
                     [.copy ⟨1, []⟩, ordRelaxed] ⟨6, []⟩ (some 3)
                     .continue_ } := rfl
        rw [hblk, hbb] at htry; dsimp only at htry
        exact ite_bool_cases htry
          (fun h => wf_atomicLoad_step hWf hth hfr hlocs
            (ite_bool_elim_true rfl h))
          (wf_nonAtomic_act hWf hth)
      | 3 => by
        have hbb : Trusted.MirSemantics.getElem? futexBody.basicBlocks 3 =
            some { statements := []
                   terminator := .switchInt (.copy ⟨6, []⟩)
                     ⟨[(BitVec.ofNat 128 2, 6)], 4⟩ } := rfl
        rw [hblk, hbb] at htry; dsimp only at htry
        exact ite_bool_cases htry (wf_nonAtomic_act hWf hth)
          (wf_nonAtomic_act hWf hth)
      | 4 => by
        have hbb : Trusted.MirSemantics.getElem? futexBody.basicBlocks 4 =
            some { statements := []
                   terminator := .coreCall (.atomicSwap wordTy)
                     [.copy ⟨1, []⟩, wordOp 2, ordAcquire]
                     ⟨7, []⟩ (some 5) .continue_ } := rfl
        rw [hblk, hbb] at htry; dsimp only at htry
        exact ite_bool_cases htry
          (fun h => wf_atomicSwap_step (wOrd := 2) (ordIdx := 2)
            (ordOpV := ordAcquire) (ord := .acquire) (dstId := 7) (tgt := 5)
            (newBytes := LockWord.contended.bytes)
            hWf hth hfr (by rw [hlocs]; rfl) rfl rfl rfl
            (ite_bool_elim_true rfl h))
          (wf_nonAtomic_act hWf hth)
      | 5 => by
        have hbb : Trusted.MirSemantics.getElem? futexBody.basicBlocks 5 =
            some { statements := []
                   terminator := .switchInt (.copy ⟨7, []⟩)
                     ⟨[(BitVec.ofNat 128 0, 7)], 6⟩ } := rfl
        rw [hblk, hbb] at htry; dsimp only at htry
        exact ite_bool_cases htry (wf_nonAtomic_act hWf hth)
          (wf_nonAtomic_act hWf hth)
      | 6 => by
        have hbb : Trusted.MirSemantics.getElem? futexBody.basicBlocks 6 =
            some { statements := []
                   terminator := .osSync .futexWait
                     [.copy ⟨1, []⟩, wordOp 2, .copy ⟨3, []⟩]
                     ⟨8, []⟩ (some 2) .continue_ } := rfl
        rw [hblk, hbb] at htry; dsimp only at htry
        exact ite_bool_cases htry (wf_futexWait_step hWf hth hfr hlocs)
          (wf_nonAtomic_act hWf hth)
      | 7 => by
        have hbb : Trusted.MirSemantics.getElem? futexBody.basicBlocks 7 =
            some { statements := []
                   terminator := .coreCall (.unsafeCellGet payloadTy)
                     [.copy ⟨2, []⟩] ⟨9, []⟩ (some 8)
                     .continue_ } := rfl
        rw [hblk, hbb] at htry; dsimp only at htry
        exact ite_bool_cases htry
          (fun h => wf_nonAtomic_act hWf hth (ite_bool_elim_false rfl h))
          (wf_nonAtomic_act hWf hth)
      | 8 => by
        have hbb : Trusted.MirSemantics.getElem? futexBody.basicBlocks 8 =
            some { statements :=
                     [.assign ⟨9, [.deref]⟩ (.use (payloadOp 7))]
                   terminator := .coreCall (.atomicSwap wordTy)
                     [.copy ⟨1, []⟩, wordOp 0, ordRelease]
                     ⟨10, []⟩ (some 9) .continue_ } := rfl
        rw [hblk, hbb] at htry; dsimp only at htry
        exact ite_bool_cases htry
          (fun h => wf_atomicSwap_step (wOrd := 0) (ordIdx := 1)
            (ordOpV := ordRelease) (ord := .release) (dstId := 10) (tgt := 9)
            (newBytes := LockWord.unlocked.bytes)
            hWf hth hfr (by rw [hlocs]; rfl) rfl rfl rfl
            (ite_bool_elim_true rfl h))
          (wf_nonAtomic_act hWf hth)
      | 9 => by
        have hbb : Trusted.MirSemantics.getElem? futexBody.basicBlocks 9 =
            some { statements := []
                   terminator := .switchInt (.copy ⟨10, []⟩)
                     ⟨[(BitVec.ofNat 128 2, 10)], 11⟩ } := rfl
        rw [hblk, hbb] at htry; dsimp only at htry
        exact ite_bool_cases htry (wf_nonAtomic_act hWf hth)
          (wf_nonAtomic_act hWf hth)
      | 10 => by
        have hbb : Trusted.MirSemantics.getElem? futexBody.basicBlocks 10 =
            some { statements := []
                   terminator := .osSync .futexWake [.copy ⟨1, []⟩]
                     ⟨11, []⟩ (some 11) .continue_ } := rfl
        rw [hblk, hbb] at htry; dsimp only at htry
        exact ite_bool_cases htry (wf_futexWake_step hWf hth hfr hlocs)
          (wf_nonAtomic_act hWf hth)
      | 11 => by
        have hbb : Trusted.MirSemantics.getElem? futexBody.basicBlocks 11 =
            some { statements := [], terminator := .return_ } := rfl
        rw [hblk, hbb] at htry; dsimp only at htry
        exact ite_bool_cases htry (wf_nonAtomic_act hWf hth)
          (wf_nonAtomic_act hWf hth)
      | n + 12 => by
        have hbb : Trusted.MirSemantics.getElem? futexBody.basicBlocks
            (n + 12) = none := rfl
        rw [hblk, hbb] at htry; nomatch htry

/-- Every `ConcStepV2` transition of `futexProg` from a `FutexInv` state
preserves `WaitEpisodeDepthWf`. -/
theorem waitEpisodeDepthWf_step {s s' : ConcurrentState}
    (hInv : FutexInv s) (hWf : WaitEpisodeDepthWf s)
    (hStep : ConcStepV2 futexProg s (.step s')) : WaitEpisodeDepthWf s' := by
  let ⟨c, _, hEval⟩ := hStep
  cases hTry : tryConcStepV2 futexProg s c with
  | none =>
    have hF := eval_of_try_none hTry
    rw [hF] at hEval; nomatch hEval
  | some _ =>
    dsimp only [evalConcChoiceCore] at hEval
    rw [hTry] at hEval
    subst hEval
    exact waitEpisodeDepthWf_try_step hInv hWf hTry

private theorem waitEpisodeDepthWf_s2 : WaitEpisodeDepthWf s2 := by
  intro i _ hgi _ hd
  cases i with
  | zero =>
    have eth := Option.some.inj hgi
    subst eth; nomatch hd
  | succ k =>
    cases k with
    | zero =>
      have eth := Option.some.inj hgi
      subst eth; nomatch hd
    | succ _ => nomatch hgi

/-- `WaitEpisodeDepthWf` holds for every state reachable from `s2` under
`futexProg`. -/
theorem waitEpisodeDepthWf_reaches {s : ConcurrentState}
    (hReach : ConcReachesV2 futexProg s2 s) : WaitEpisodeDepthWf s := by
  induction hReach with
  | refl => exact waitEpisodeDepthWf_s2
  | tail hPrev hStep ih =>
    exact waitEpisodeDepthWf_step (futexInv_reaches hPrev) ih hStep

private theorem not_inWaitEpisode_of_frames_nil {s : ConcurrentState}
    {tid : ThreadId} {th : ConcThreadState}
    (hWf : WaitEpisodeDepthWf s) (hth : listGet? s.threads tid = some th)
    (hfr : th.frames = []) : ¬ InWaitEpisode s tid := by
  intro hin
  let ⟨_, d, hget, hd⟩ := hin
  rw [hth] at hget
  have eth := Option.some.inj hget
  subst eth
  have ⟨hpos, hle⟩ := hWf tid th hth d hd
  rw [hfr] at hle
  exact Nat.not_lt_zero 0 (Nat.lt_of_lt_of_le hpos hle)

/-! ## 3. Wait-Episode Deadlock Freedom and `DeadlockFreeV2` -/

private theorem finishRank_le_14 (p : ThreadPhase) : finishRank p ≤ 14 := by
  cases p with
  | finished | at11 | at10 | at9 _ | at8_1 | at8_0 | at7 | at1_1_ok | at1_0_ok
  | at4 | at0 | at2 | at6 | at1_1_err | at1_0_err _ | waiting =>
    dsimp only [finishRank]; decide
  | at3 w =>
    cases w with
    | unlocked | locked | contended => decide
  | at5 w =>
    cases w with
    | unlocked | locked | contended => decide

private theorem holder_reaches_unlocked :
    ∀ (n : Nat) {s : ConcurrentState} {a1 a2 : Allocation}
      {e1 e2 : AllocConcExtra} {t0 t1 : ConcThreadState}
      {ph : ThreadId → ThreadPhase} {initMsgs : List AtomicMsgInterval}
      {topMsg : AtomicMsgInterval} {topWord : LockWord} {o : ThreadId},
      FutexStateInv s a1 a2 e1 e2 t0 t1 ph initMsgs topMsg topWord →
      o < 2 → (ph o).isHolder = true → finishRank (ph o) ≤ n →
      ∃ s' a1' a2' e1' e2' t0' t1' ph' initMsgs' topMsg' topWord',
        ConcReachesV2 futexProg s s' ∧
        FutexStateInv s' a1' a2' e1' e2' t0' t1' ph' initMsgs' topMsg'
          topWord' ∧
        topWord' = .unlocked
  | 0, _, _, _, _, _, _, _, ph, _, _, _, o, h, ho, hHold, hr => by
    have hNeFin : ph o ≠ .finished := fun e => by
      rw [e] at hHold; nomatch hHold
    let ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hlt⟩ :=
      finish_progress_step h ho (Or.inl hHold) hNeFin
    exact False.elim (Nat.not_lt_zero _ (Nat.lt_of_lt_of_le hlt hr))
  | n + 1, s, _, _, _, _, _, _, ph, _, _, _, o, h, ho, hHold, hr => by
    have hNeFin : ph o ≠ .finished := fun e => by
      rw [e] at hHold; nomatch hHold
    let ⟨_, s₁, a1', a2', e1', e2', t0', t1', ph', initMsgs', topMsg',
      topWord', htry, h', hOwn', hlt⟩ :=
      finish_progress_step h ho (Or.inl hHold) hNeFin
    have hStep : ConcReachesV2 futexProg s s₁ :=
      .tail (.refl s) (concStepV2_of_try htry)
    cases hOwn' with
    | inr hUn' =>
      exact ⟨s₁, a1', a2', e1', e2', t0', t1', ph', initMsgs', topMsg',
        topWord', hStep, h', hUn'⟩
    | inl hHold' =>
      have hr' : finishRank (ph' o) ≤ n :=
        Nat.le_of_lt_succ (Nat.lt_of_lt_of_le hlt hr)
      let ⟨s', a1'', a2'', e1'', e2'', t0'', t1'', ph'', initMsgs'', topMsg'',
        topWord'', hReach', h'', hUn''⟩ :=
        holder_reaches_unlocked n h' ho hHold' hr'
      exact ⟨s', a1'', a2'', e1'', e2'', t0'', t1'', ph'', initMsgs'',
        topMsg'', topWord'', reaches_trans hStep hReach', h'', hUn''⟩

private theorem reaches_unlocked {s : ConcurrentState} {a1 a2 : Allocation}
    {e1 e2 : AllocConcExtra} {t0 t1 : ConcThreadState}
    {ph : ThreadId → ThreadPhase} {initMsgs : List AtomicMsgInterval}
    {topMsg : AtomicMsgInterval} {topWord : LockWord}
    (h : FutexStateInv s a1 a2 e1 e2 t0 t1 ph initMsgs topMsg topWord) :
    ∃ s' a1' a2' e1' e2' t0' t1' ph' initMsgs' topMsg' topWord',
      ConcReachesV2 futexProg s s' ∧
      FutexStateInv s' a1' a2' e1' e2' t0' t1' ph' initMsgs' topMsg'
        topWord' ∧
      topWord' = .unlocked := by
  cases h0 : (ph 0).isHolder with
  | true =>
    exact holder_reaches_unlocked 14 h (by decide) h0 (finishRank_le_14 _)
  | false =>
    cases h1 : (ph 1).isHolder with
    | true =>
      exact holder_reaches_unlocked 14 h (by decide) h1 (finishRank_le_14 _)
    | false =>
      have hUn : topWord = .unlocked := h.hTopUnlocked.2 (fun i hi => by
        cases i with
        | zero => exact h0
        | succ k =>
          cases k with
          | zero => exact h1
          | succ m =>
            exact False.elim (Nat.not_lt_zero m
              (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ hi))))
      exact ⟨s, a1, a2, e1, e2, t0, t1, ph, initMsgs, topMsg, topWord,
        .refl s, h, hUn⟩

private theorem reaches_finished_of_own :
    ∀ (n : Nat) {s : ConcurrentState} {a1 a2 : Allocation}
      {e1 e2 : AllocConcExtra} {t0 t1 : ConcThreadState}
      {ph : ThreadId → ThreadPhase} {initMsgs : List AtomicMsgInterval}
      {topMsg : AtomicMsgInterval} {topWord : LockWord} {tid : ThreadId},
      FutexStateInv s a1 a2 e1 e2 t0 t1 ph initMsgs topMsg topWord →
      tid < 2 → ((ph tid).isHolder = true ∨ topWord = .unlocked) →
      finishRank (ph tid) ≤ n →
      ∃ s', ConcReachesV2 futexProg s s' ∧
        ∃ th, listGet? s'.threads tid = some th ∧ th.frames = []
  | 0, s, _, _, _, _, _, _, ph, _, _, _, tid, h, htid, hOwn, hr => by
    cases hPh : ph tid with
    | finished =>
      exact ⟨s, .refl s, frames_nil_of_finished h htid hPh⟩
    | at0 | at1_0_ok | at1_0_err _ | at1_1_ok | at1_1_err | at2 | at3 _ | at4
    | at5 _ | at6 | waiting | at7 | at8_0 | at8_1 | at9 _ | at10 | at11 =>
      have hNeFin : ph tid ≠ .finished := by rw [hPh]; intro hx; nomatch hx
      let ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hlt⟩ :=
        finish_progress_step h htid hOwn hNeFin
      exact False.elim (Nat.not_lt_zero _ (Nat.lt_of_lt_of_le hlt hr))
  | n + 1, s, _, _, _, _, _, _, ph, _, _, _, tid, h, htid, hOwn, hr => by
    cases hPh : ph tid with
    | finished =>
      exact ⟨s, .refl s, frames_nil_of_finished h htid hPh⟩
    | at0 | at1_0_ok | at1_0_err _ | at1_1_ok | at1_1_err | at2 | at3 _ | at4
    | at5 _ | at6 | waiting | at7 | at8_0 | at8_1 | at9 _ | at10 | at11 =>
      have hNeFin : ph tid ≠ .finished := by rw [hPh]; intro hx; nomatch hx
      let ⟨_, s₁, _, _, _, _, _, _, ph', _, _, _, htry, h', hOwn', hlt⟩ :=
        finish_progress_step h htid hOwn hNeFin
      have hr' : finishRank (ph' tid) ≤ n :=
        Nat.le_of_lt_succ (Nat.lt_of_lt_of_le hlt hr)
      let ⟨s', hReach', hFin⟩ :=
        reaches_finished_of_own n h' htid hOwn' hr'
      exact ⟨s', reaches_trans (.tail (.refl s) (concStepV2_of_try htry))
        hReach', hFin⟩

/-- From any `FutexInv` state, either thread `tid < 2` has a finite schedule
reaching `.finished` (empty frame stack). -/
theorem futexInv_reaches_finished {s : ConcurrentState} {tid : ThreadId}
    (hInv : FutexInv s) (htid : tid < 2) :
    ∃ s', ConcReachesV2 futexProg s s' ∧
      ∃ th, listGet? s'.threads tid = some th ∧ th.frames = [] := by
  let ⟨_, _, _, _, _, _, _, _, _, _, h⟩ := futexInv_unpack hInv
  let ⟨_, _, _, _, _, _, _, _, _, _, _, hR1, h1, hUn⟩ := reaches_unlocked h
  let ⟨s₂, hR2, hFin⟩ :=
    reaches_finished_of_own 14 h1 htid (Or.inr hUn) (finishRank_le_14 _)
  exact ⟨s₂, reaches_trans hR1 hR2, hFin⟩

/-- All-interleavings wait-episode deadlock freedom for `futexProg` starting
from `s2`. -/
theorem futex_mutex_all_interleavings_deadlock_free_wait_episode :
    DeadlockFreeWaitEpisode (tryConcStepV2 futexProg) s2 := by
  intro s tids hReach hDead
  cases tids with
  | nil => exact hDead.1 rfl
  | cons tid _ =>
    have hInv := futexInv_reaches hReach
    cases tid with
    | zero =>
      let ⟨s', hR', _, hth, hfr⟩ :=
        futexInv_reaches_finished (tid := 0) hInv (by decide)
      have hWf' := waitEpisodeDepthWf_reaches (reaches_trans hReach hR')
      exact not_inWaitEpisode_of_frames_nil hWf' hth hfr
        (hDead.2 s' hR' 0 (List.Mem.head _))
    | succ k =>
      cases k with
      | zero =>
        let ⟨s', hR', _, hth, hfr⟩ :=
          futexInv_reaches_finished (tid := 1) hInv (by decide)
        have hWf' := waitEpisodeDepthWf_reaches (reaches_trans hReach hR')
        exact not_inWaitEpisode_of_frames_nil hWf' hth hfr
          (hDead.2 s' hR' 1 (List.Mem.head _))
      | succ m =>
        let ⟨_, _, _, _, _, _, _, _, _, _, h⟩ := futexInv_unpack hInv
        let ⟨_, _, hget, _⟩ :=
          hDead.2 s (.refl s) (m + 2) (List.Mem.head _)
        rw [h.hThreads] at hget
        nomatch hget

/-- All-interleavings deadlock freedom (`DeadlockFreeV2`: neither progress
deadlock nor wait-episode deadlock) for the two-thread futex mutex `futexProg`
starting from `s2`, over every interleaving, symbolic `DenseTime` choice, and
demonic spurious wakeup. -/
theorem futex_mutex_all_interleavings_deadlock_free :
    DeadlockFreeV2 futexProg s2 := by
  intro s tids hReach hDead
  cases hDead with
  | inl hProg =>
    exact futex_mutex_all_interleavings_deadlock_free_progress s tids hReach
      hProg
  | inr hEp =>
    exact futex_mutex_all_interleavings_deadlock_free_wait_episode s tids
      hReach hEp

end Anneal.WeakMem.FutexMutexDeadlockFree

end
