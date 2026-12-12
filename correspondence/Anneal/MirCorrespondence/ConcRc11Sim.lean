-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import Init.NotationExtra
import Init.Data.Nat.Basic
import Trusted.Concurrency
import Trusted.Correspondence.Rc11Declarative
import Anneal.ClassicalEm

namespace Anneal.MirCorrespondence.ConcRc11Sim

open Trusted.Correspondence.Rc11Declarative
open Trusted.Concurrency
open Trusted.MirSemantics

/-- Declarative thread identifiers (`Rc11Declarative.ThreadId`). -/
abbrev DeclTid := Trusted.Correspondence.Rc11Declarative.ThreadId

/-!
# Declarative RC11 to Operational `ORC11` Simulation Anchor
(`Anneal.MirCorrespondence.ConcRc11Sim`)

Pass-2 bridge between the declarative RC11 reference model
(`Trusted.Correspondence.Rc11Declarative`, C++20 `P0982R1` release sequences)
and the operational `DenseTime` `ORC11` machine (`Trusted.Concurrency`), scoped
strictly to the non-`SeqCst` fragment (`NonAtomic`, `Relaxed`, `Acquire`,
`Release`, `AcqRel`). `SeqCst` events and futex events are out of scope.

The machine also carries `Op-SC2'` state for `SeqCst` accesses: the global
bound `sGlobalSc`, the per-thread `sHbCur` / `sHbAcq` / `sHbRel` views, the
per-message `sRel` view, and the `scMixed` / `scFenced` gate flags. The
non-`SeqCst` transitions treated here return `sGlobalSc` unchanged, and the
simulation relation does not constrain any of this state.

## What Is Proved (kernel-checked, `0` `sorry`)

1. **Fragment (`SeqCstFree`, `Orc11Consistent`):** on `SeqCst`-free graphs the
   `P0668R5` relation `psc` is empty, so `ScConsistent` holds vacuously and
   `Rc11Consistent` coincides with `Orc11Consistent`.
2. **Ordering admission:** every valid non-`SeqCst` atomic load, store, RMW,
   and fence label maps to an ordering accepted by
   `Trusted.Concurrency.orc11OpAdmitted`, and such fences step successfully
   under `applyFenceOrc11`.
3. **Timestamp embedding (`rankTs`, `MoEmbedding`):** an order-preserving
   embedding of `mo` ranks into `DenseTime` whose unit message intervals
   `(rankTs n, rankTs (n + 1)]` are pairwise disjoint, agreeing with the
   machine's `(hw, stepRight hw]` seeding.
4. **Coherence implies the operational view guards:** RC11 `Coherence` plus
   the embedding discharge the `DenseTime` guards that
   `applyAtomicLoadOrc11`, `applyAtomicStoreOrc11`, and `applyAtomicRmwOrc11`
   impose on `moCur` and on the message pool.
5. **Simulation relation (`ConcRc11SimRel`, `ThreadSim`, `MsgSim`):** relates
   a graph, an executed event set `done`, and a `ConcurrentState` through
   per-thread `moCur` / `moAcq` / `moRel` views and per-location message
   pools (timestamps and release views). It is established by
   `initConcStateCore` (`concRc11SimRel_init`).
6. **Single-step admission** (`orc11_load_admitted_by_conc`,
   `orc11_store_admitted_by_conc`, `orc11_rmw_admitted_by_conc`,
   `orc11_fence_admitted_by_conc`): in a related state, the operational
   transition function for the next graph event returns `some (.ok _)`
   (`.ok _` for fences) and leaves `sGlobalSc` unchanged.
7. **Single-step preservation** (`conc_fence_step_preserves_sim`,
   `conc_load_step_preserves_sim`, `conc_store_step_preserves_sim`,
   `conc_rmw_step_preserves_sim`, and `conc_view_stable_step_preserves_sim`
   for steps that leave views untouched, such as non-atomic accesses): the
   successor state is related for `Extend done n`. Release/acquire
   synchronization is carried by `seen_of_msgView` (`sw ⊆ hb`) and `P0982R1`
   release sequences by `msgView_rmw_extend`.
8. **Forward-simulation step diagrams** (`orc11_fence_step_simulated`,
   `orc11_load_step_simulated`, `orc11_store_step_simulated`,
   `orc11_rmw_step_simulated`): admission and preservation combined for the
   canonical successor state. They assume only the allocation lookup, a race
   check that succeeds without re-framing, the existence of the accessed
   word's pool, and (for loads and RMWs) that the selected pool message
   carries the embedded timestamp of the write being read.
9. **Thread frontier and event shape** (`PoClosed`, `front_of_poClosed`,
   `validOrdering_of_wf`, `not_seqCst_of_seqCstFree`): the `hfront`,
   ordering-validity, and non-`SeqCst` hypotheses of the step diagrams
   follow from `po`-prefix closure of the executed set, well-formedness, and
   `SeqCstFree`.
10. **Unified step** (`StepReady`, `Orc11EvStep`,
    `orc11_event_step_simulated`, `LayerReady`, `stepReady_of_layerReady`):
    one diagram for the four event kinds. `StepReady` holds what a state
    must still provide and `Orc11EvStep` is the operational transition
    labelled by a graph event. `LayerReady` is the machine-side part of
    `StepReady`; the graph-side part (the `rf` source, locations,
    atomicity, and the operational ordering) is read off the event's label.
11. **Multi-step forward simulation and finite-prefix trace inclusion,
    conditional on the memory-safety layer** (`SchedOk`, `Orc11Run`,
    `MemLayerInv`, `orc11_run_simulated`,
    `rc11_orc11_consistent_admitted_by_conc`,
    `rc11_seqCstFree_admitted_by_conc`): from a related state satisfying a
    layer invariant, every valid schedule (a `po ∪ rf`-respecting
    linearization of a prefix of the graph) is executed by a run of labelled
    `apply*Orc11` transitions that ends in a related state.
12. **Existence of a complete schedule** (`orc11_complete_schedule_exists`,
    `rc11_orc11_consistent_complete_run_admitted`): `NoThinAir` and
    finiteness give a valid schedule that runs every thread event.
13. **Existence of `MoEmbedding`** (`moRank`, `moEmbeddingOfConsistent`,
    with `mo_of_rf_rmw` and `mo_pred_rmw_iff`): counting `mo`-predecessors
    embeds `mo`, and `Atomicity` with `Coherence` places each RMW
    immediately after the write it reads.
14. **Fence-only instance** (`ThreadSlots`, `threadSlots_init`, `FenceOnly`,
    `memLayerInv_fenceOnly`, `orc11_fenceOnly_complete_run_admitted`): for
    graphs whose thread events are all fences the layer invariant is the
    existence of thread slots, and the complete-run theorem holds from
    every `initConcStateCore` state that has a frame stack for each thread
    of the graph, with no layer hypothesis left. This shows that the
    hypotheses of item 11 are satisfiable. It does not cover memory
    accesses.

Items 12 to 14 use excluded middle (`Anneal.ClassicalEm.prop_em`).

## What Is NOT Proved Here

- **No unconditional trace inclusion for memory accesses.** The run
  theorems of item 11 assume a `MemLayerInv` instance and a related start
  state. The only instance constructed here is the fence-only one of item
  14. `MemLayerInv` stands for everything below: thread
  slots, allocation lookup (`lookupLiveAllocRange`), race-detector success
  without re-framing (`applyAtomicReadRange` / `applyAtomicWriteRange`
  returning `.ok (_, false)`), existence of the accessed word's pool,
  pool completeness (the pool holds a message carrying the embedded
  timestamp of the write being read), and the byte payloads of stores and
  RMWs (`newBytes`, `computeNext`).
- **Start state and first-access pool seeding.** The state built by
  `initConcStateCore` has no message pools, while `LayerReady` needs the
  pool of every accessed word. From that state `MemLayerInv` therefore
  cannot be met once an atomic load, store, or RMW becomes enabled. The
  first access that seeds a pool (including the message of the `init`
  write), re-framing, and pools cleared by non-atomic writes are not
  covered.
- **Non-atomic accesses and futex events** have no `LayerReady` or
  `StepReady` constructor. The run theorems apply only to graphs whose
  thread events are non-`SeqCst` atomic loads, stores, RMWs, and fences.
  `conc_view_stable_step_preserves_sim` is the only result for other steps.
- **`ConcStepV2`.** Runs are chains of `apply*Orc11` transitions with the
  canonical successor `{ s with mem, concExtras, threads := listSet .. }`.
  The successor that `ConcStepV2` builds also updates frames, ticks the
  `HbClock` of the thread, applies non-atomic accesses, and re-syncs
  `concExtras`. The two are not related here, and no MIR program is related
  to a graph.
- **`HbClock`, `MemoryCellClocks`, and memory contents** are not related to
  the graph: there is no proof that `DataRaceFree` makes the race check
  succeed, and no value correspondence between message bytes and the values
  of graph labels.
- **`SeqCst`, futex events, and compare-exchange** (`applyAtomicCasOrc11`)
  are out of scope.
- **Fail-closed `SeqCst` gate.** The theorems are about the core transitions
  `applyAtomic{Load,Store,Rmw}Orc11`. `ConcStepV2` calls them through
  `applyAtomic{Load,Store,Rmw}Gated` (`scGate`), which faults on every
  non-`SeqCst` access once some thread has set `scFenced`. Only a `SeqCst`
  fence sets that flag, but this module does not prove that it stays unset
  on `SeqCst`-free runs.
-/

/-! ## 1. Boolean and Closure Helpers -/

private theorem bor_of_left {x y : Bool} (h : x = true) : (x || y) = true := by
  subst h; rfl

private theorem bor_of_right {x y : Bool} (h : y = true) :
    (x || y) = true := by
  subst h; cases x <;> rfl

private theorem band_false_left {x y : Bool} (h : x = false) :
    (x && y) = false := by
  subst h; rfl

private theorem band_false_right {x y : Bool} (h : y = false) :
    (x && y) = false := by
  subst h; cases x <;> rfl

private theorem band_intro {x y : Bool} (hx : x = true) (hy : y = true) :
    (x && y) = true := by
  subst hx; subst hy; rfl

private theorem bnot_of_false {x : Bool} (h : x = false) : (!x) = true := by
  subst h; rfl

private theorem tc_trans {α : Type} {r : Rel α} {a b c : α}
    (h1 : Rel.tc r a b) (h2 : Rel.tc r b c) : Rel.tc r a c := by
  induction h1 with
  | single h => exact Rel.tc.step h h2
  | step h _ ih => exact Rel.tc.step h (ih h2)

/-! ## 2. The Non-`SeqCst` (`ORC11`) Fragment -/

/-- No event of `g` carries `seqCst` ordering. -/
def SeqCstFree (g : ExecGraph) : Prop := ∀ e, ¬ isSeqCst g e

/-- On a `SeqCst`-free graph the partial SC relation `psc` is empty. -/
theorem psc_isEmpty_of_seqCstFree {g : ExecGraph} (h : SeqCstFree g) :
    Rel.isEmpty (psc g) := by
  intro a b hp
  cases hp with
  | inl hbase =>
    cases hbase with
    | intro x hx =>
      cases hx.1 with
      | inl hl => exact h a hl.1
      | inr hr => exact h a hr.1.2
  | inr hf => exact h a hf.1.2

/-- On a `SeqCst`-free graph `ScConsistent` holds vacuously. -/
theorem scConsistent_of_seqCstFree {g : ExecGraph} (h : SeqCstFree g) :
    ScConsistent g :=
  And.intro
    (fun _ hcyc => by
      cases hcyc with
      | single hs => exact psc_isEmpty_of_seqCstFree h _ _ hs
      | step hs _ => exact psc_isEmpty_of_seqCstFree h _ _ hs)
    (fun a b hp => False.elim (psc_isEmpty_of_seqCstFree h a b hp))

/-- RC11 consistency restricted to the non-`SeqCst` fragment: the `P0668R5`
SC axiom is replaced by the requirement that no event is `seqCst`. -/
structure Orc11Consistent (g : ExecGraph) : Prop where
  wf : WellFormedExec g
  coherence : Coherence g
  atomicity : Atomicity g
  noThinAir : NoThinAir g
  seqCstFree : SeqCstFree g

/-- An `Orc11Consistent` graph is `Rc11Consistent`. -/
theorem rc11Consistent_of_orc11 {g : ExecGraph} (h : Orc11Consistent g) :
    Rc11Consistent g :=
  { wf := h.wf, coherence := h.coherence, atomicity := h.atomicity
    scConsistent := scConsistent_of_seqCstFree h.seqCstFree
    noThinAir := h.noThinAir }

/-- A `SeqCst`-free `Rc11Consistent` graph is `Orc11Consistent`. -/
theorem orc11_of_rc11Consistent {g : ExecGraph} (h : Rc11Consistent g)
    (hf : SeqCstFree g) : Orc11Consistent g :=
  { wf := h.wf, coherence := h.coherence, atomicity := h.atomicity
    noThinAir := h.noThinAir, seqCstFree := hf }

/-! ## 3. Ordering Translation and `ORC11` Ordering Admission -/

/-- Declarative orderings (`Rc11Declarative.Ordering`). -/
abbrev DeclOrdering := Trusted.Correspondence.Rc11Declarative.Ordering

/-- Operational orderings (`Trusted.MirAst.AtomicOrdering`). -/
abbrev OpOrdering := Trusted.MirAst.AtomicOrdering

/-- Translate a declarative ordering to the operational `AtomicOrdering`
(`none` for `nonAtomic`, which has no atomic counterpart). -/
def ordToAtomic : DeclOrdering → Option OpOrdering
  | .nonAtomic => none
  | .relaxed => some .relaxed
  | .acquire => some .acquire
  | .release => some .release
  | .acqRel => some .acqRel
  | .seqCst => some .seqCst

/-- Operational `AtomicOpKind` of a declarative label (`none` for `init` and
futex labels, which the core machine does not execute as atomic operations).
-/
def labelOpKind : EventLabel → Option AtomicOpKind
  | .init _ _ => none
  | .read _ _ _ => some .load
  | .write _ _ _ => some .store
  | .rmw _ _ _ _ => some .rmw
  | .fence _ => some .fence
  | .futexWait _ _ _ => none
  | .futexWake _ _ => none

/-- Every declaratively valid non-`SeqCst` atomic load, store, RMW, or fence
label carries an ordering that `orc11OpAdmitted` accepts. -/
theorem orc11_admits_valid_label (lbl : EventLabel) (ord : DeclOrdering)
    (ao : OpOrdering) (op : AtomicOpKind)
    (hv : lbl.validOrdering = true) (ho : lbl.ordering? = some ord)
    (hsc : ord.isSeqCst = false) (hao : ordToAtomic ord = some ao)
    (hop : labelOpKind lbl = some op) :
    Trusted.Concurrency.orc11OpAdmitted op ao = true := by
  cases lbl with
  | init l v => nomatch hop
  | read l v o =>
    injection ho with ho; subst ho
    injection hop with hop; subst hop
    cases o with
    | nonAtomic => nomatch hao
    | relaxed => injection hao with hao; subst hao; rfl
    | acquire => injection hao with hao; subst hao; rfl
    | release => nomatch hv
    | acqRel => nomatch hv
    | seqCst => nomatch hsc
  | write l v o =>
    injection ho with ho; subst ho
    injection hop with hop; subst hop
    cases o with
    | nonAtomic => nomatch hao
    | relaxed => injection hao with hao; subst hao; rfl
    | acquire => nomatch hv
    | release => injection hao with hao; subst hao; rfl
    | acqRel => nomatch hv
    | seqCst => nomatch hsc
  | rmw l rv wv o =>
    injection ho with ho; subst ho
    injection hop with hop; subst hop
    cases o with
    | nonAtomic => nomatch hao
    | relaxed => injection hao with hao; subst hao; rfl
    | acquire => injection hao with hao; subst hao; rfl
    | release => injection hao with hao; subst hao; rfl
    | acqRel => injection hao with hao; subst hao; rfl
    | seqCst => nomatch hsc
  | fence o =>
    injection ho with ho; subst ho
    injection hop with hop; subst hop
    cases o with
    | nonAtomic => nomatch hao
    | relaxed => nomatch hv
    | acquire => injection hao with hao; subst hao; rfl
    | release => injection hao with hao; subst hao; rfl
    | acqRel => injection hao with hao; subst hao; rfl
    | seqCst => nomatch hsc
  | futexWait l e o => nomatch hop
  | futexWake l c => nomatch hop

/-- A declaratively valid non-`SeqCst` fence steps successfully under the
operational `applyFenceOrc11` (it neither faults nor fails closed) and
returns the `SeqCst` bound `sg` unchanged. -/
theorem orc11_fence_admitted_by_conc (ord : DeclOrdering) (ao : OpOrdering)
    (sg : MoView) (th : ConcThreadState)
    (hv : (EventLabel.fence ord).validOrdering = true)
    (hsc : ord.isSeqCst = false) (hao : ordToAtomic ord = some ao) :
    ∃ th', Trusted.Concurrency.applyFenceOrc11 ao sg th = .ok (th', sg) := by
  cases ord with
  | nonAtomic => nomatch hao
  | relaxed => nomatch hv
  | acquire => injection hao with hao; subst hao; exact Exists.intro _ rfl
  | release => injection hao with hao; subst hao; exact Exists.intro _ rfl
  | acqRel => injection hao with hao; subst hao; exact Exists.intro _ rfl
  | seqCst => nomatch hsc

/-! ## 4. Order-Preserving `DenseTime` Embedding of `mo` Ranks -/

/-- `rankPos n = right^n mid`. -/
noncomputable def rankPos : Nat → PosDyadic
  | 0 => .mid
  | n + 1 => .right (rankPos n)

/-- `DenseTime` timestamp of `mo` rank `n` (`rankTs 0 = bot`). -/
noncomputable def rankTs : Nat → DenseTime
  | 0 => .bot
  | n + 1 => .pos (rankPos n)

/-- `rankTs` iterates the machine's strict successor `DenseTime.stepRight`. -/
theorem rankTs_succ_eq_stepRight :
    ∀ n : Nat, rankTs (n + 1) = DenseTime.stepRight (rankTs n)
  | 0 => rfl
  | _ + 1 => rfl

private theorem rankPos_lt :
    ∀ {a b : Nat}, a < b → PosDyadic.lt (rankPos a) (rankPos b) = true
  | 0, 0, h => absurd h (Nat.lt_irrefl 0)
  | 0, _ + 1, _ => rfl
  | _ + 1, 0, h => absurd h (Nat.not_lt_zero _)
  | a + 1, b + 1, h =>
    rankPos_lt (a := a) (b := b) (Nat.lt_of_succ_lt_succ h)

private theorem rankPos_not_lt :
    ∀ {a b : Nat}, b ≤ a → PosDyadic.lt (rankPos a) (rankPos b) = false
  | 0, 0, _ => rfl
  | 0, _ + 1, h => absurd h (Nat.not_succ_le_zero _)
  | _ + 1, 0, _ => rfl
  | a + 1, b + 1, h =>
    rankPos_not_lt (a := a) (b := b) (Nat.le_of_succ_le_succ h)

private theorem rankPos_beq_refl :
    ∀ a : Nat, PosDyadic.beq (rankPos a) (rankPos a) = true
  | 0 => rfl
  | a + 1 => rankPos_beq_refl a

/-- `rankTs` is strictly monotone. -/
theorem rankTs_lt :
    ∀ {a b : Nat}, a < b → DenseTime.lt (rankTs a) (rankTs b) = true
  | 0, 0, h => absurd h (Nat.lt_irrefl 0)
  | 0, _ + 1, _ => rfl
  | _ + 1, 0, h => absurd h (Nat.not_lt_zero _)
  | a + 1, b + 1, h =>
    rankPos_lt (a := a) (b := b) (Nat.lt_of_succ_lt_succ h)

/-- `rankTs` reflects order: `b ≤ a` rules out `rankTs a < rankTs b`. -/
theorem rankTs_not_lt :
    ∀ {a b : Nat}, b ≤ a → DenseTime.lt (rankTs a) (rankTs b) = false
  | 0, 0, _ => rfl
  | 0, _ + 1, h => absurd h (Nat.not_succ_le_zero _)
  | _ + 1, 0, _ => rfl
  | a + 1, b + 1, h =>
    rankPos_not_lt (a := a) (b := b) (Nat.le_of_succ_le_succ h)

private theorem rankTs_beq_refl :
    ∀ a : Nat, DenseTime.beq (rankTs a) (rankTs a) = true
  | 0 => rfl
  | a + 1 => rankPos_beq_refl a

/-- `rankTs` is monotone for the machine's non-strict order `DenseTime.le`. -/
theorem rankTs_le {a b : Nat} (h : a ≤ b) :
    DenseTime.le (rankTs a) (rankTs b) = true := by
  cases Nat.lt_or_eq_of_le h with
  | inl hlt => exact bor_of_left (rankTs_lt hlt)
  | inr heq => subst heq; exact bor_of_right (rankTs_beq_refl a)

/-- Unit message intervals `(rankTs a, rankTs (a + 1)]` and
`(rankTs b, rankTs (b + 1)]` of distinct ranks do not overlap. -/
theorem unit_intervals_disjoint {a b : Nat} (hne : a ≠ b) :
    Trusted.Concurrency.intervalsOverlap
      (rankTs a) (rankTs (a + 1)) (rankTs b) (rankTs (b + 1)) = false := by
  cases Nat.lt_or_gt_of_ne hne with
  | inl hlt =>
    exact band_false_right (rankTs_not_lt (a := b) (b := a + 1) hlt)
  | inr hgt =>
    exact band_false_left (rankTs_not_lt (a := a) (b := b + 1) hgt)

/-- The machine's seed interval `(bot, stepRight bot]` created by
`ensureSeededPool` on a fresh allocation is the unit interval of rank `0`. -/
theorem seed_interval_is_rank_zero :
    DenseTime.bot = rankTs 0 ∧ DenseTime.stepRight DenseTime.bot = rankTs 1 :=
  And.intro rfl rfl

/-- Order-preserving embedding of the finite per-location `mo` chains of `g`
into natural-number ranks. `rmwAdj` requires each RMW to sit immediately
after the write it reads, which `Atomicity` guarantees for the `mo`-index
ranking. `moEmbeddingOfConsistent` constructs one for every
`Orc11Consistent` graph. -/
structure MoEmbedding (g : ExecGraph) where
  rank : EventId → Nat
  mono : ∀ w1 w2, g.mo w1 w2 → rank w1 < rank w2
  rmwAdj : ∀ w u, g.rf w u → isRmw g u → rank u = rank w + 1

/-- Message `toTs` timestamp of write `w`. -/
noncomputable def MoEmbedding.ts {g : ExecGraph} (emb : MoEmbedding g)
    (w : EventId) : DenseTime :=
  rankTs (emb.rank w + 1)

/-- Message `fromTs` timestamp of write `w`. -/
noncomputable def MoEmbedding.fromTs {g : ExecGraph} (emb : MoEmbedding g)
    (w : EventId) : DenseTime :=
  rankTs (emb.rank w)

/-- `mo` embeds strictly monotonically into `DenseTime`. -/
theorem mo_ts_lt {g : ExecGraph} (emb : MoEmbedding g) {w1 w2 : EventId}
    (h : g.mo w1 w2) : DenseTime.lt (emb.ts w1) (emb.ts w2) = true :=
  rankTs_lt (Nat.succ_lt_succ (emb.mono w1 w2 h))

/-- Every write's message interval `(fromTs, ts]` is nonempty. -/
theorem fromTs_lt_ts {g : ExecGraph} (emb : MoEmbedding g) (w : EventId) :
    DenseTime.lt (emb.fromTs w) (emb.ts w) = true :=
  rankTs_lt (Nat.lt_succ_self (emb.rank w))

/-- An RMW's message interval starts exactly at the `toTs` of the write it
reads, as `commitAtomicRmwMsg` requires (`fromTs := msg.toTs`). -/
theorem rmw_fromTs_eq_source_ts {g : ExecGraph} (emb : MoEmbedding g)
    {w u : EventId} (hrf : g.rf w u) (hu : isRmw g u) :
    emb.fromTs u = emb.ts w := by
  unfold MoEmbedding.fromTs MoEmbedding.ts
  rw [emb.rmwAdj w u hrf hu]

/-! ## 5. Coherence Implies the Operational View Guards -/

/-- `w ∈ rf? ; hb ; [e]`: write `w` is known to the thread about to execute
`e`, either through happens-before or through a read that happens-before `e`.
-/
def ViewJust (g : ExecGraph) (w e : EventId) : Prop :=
  hb g w e ∨ ∃ x, g.rf w x ∧ hb g x e

/-- `w ∈ rf? ; hb? ; [p]`: write `w` has been observed at executed event `p`.
-/
def ViewSeen (g : ExecGraph) (w p : EventId) : Prop :=
  w = p ∨ g.rf w p ∨ ViewJust g w p

/-- A write observed at `p` is known at every `po`-later event `n`. -/
theorem viewJust_of_seen_po {g : ExecGraph} {w p n : EventId}
    (hs : ViewSeen g w p) (hpo : g.po p n) : ViewJust g w n := by
  have hpn : hb g p n := Rel.tc.single (Or.inl hpo)
  cases hs with
  | inl h => subst h; exact Or.inl hpn
  | inr h =>
    cases h with
    | inl hrf => exact Or.inr (Exists.intro p (And.intro hrf hpn))
    | inr hj =>
      cases hj with
      | inl hhb => exact Or.inl (tc_trans hhb hpn)
      | inr hx =>
        cases hx with
        | intro x hx =>
          exact Or.inr (Exists.intro x (And.intro hx.1 (tc_trans hx.2 hpn)))

/-- `Coherence` forbids an event from knowing itself through `rf? ; hb`. -/
theorem viewJust_irrefl {g : ExecGraph} (hc : Coherence g) (e : EventId) :
    ¬ ViewJust g e e := by
  intro hj
  cases hj with
  | inl h => exact hc.1 e (Exists.intro e (And.intro h (Or.inl rfl)))
  | inr hx =>
    cases hx with
    | intro x hx =>
      exact hc.1 x (Exists.intro e (And.intro hx.2
        (Or.inr (Rel.tc.single (Or.inl hx.1)))))

/-- `Coherence` forbids reading from a write that is `mo`-before a write
already known to the reader (`CoRR` / `CoWR`). -/
theorem no_mo_into_view {g : ExecGraph} (hc : Coherence g)
    {w w' r : EventId} (hrf : g.rf w r) (hj : ViewJust g w' r) :
    ¬ g.mo w w' := by
  intro hmo
  cases Nat.decEq r w' with
  | isTrue heq => subst heq; exact viewJust_irrefl hc _ hj
  | isFalse hne =>
    have hrb : rb g r w' :=
      Exists.intro w (And.intro hrf (And.intro hmo hne))
    cases hj with
    | inl h =>
      exact hc.1 w' (Exists.intro r (And.intro h
        (Or.inr (Rel.tc.single (Or.inr (Or.inr hrb))))))
    | inr hx =>
      cases hx with
      | intro x hx =>
        exact hc.1 x (Exists.intro r (And.intro hx.2
          (Or.inr (Rel.tc.step (Or.inr (Or.inr hrb))
            (Rel.tc.single (Or.inl hx.1))))))

/-- The source of an `rf` edge is a write. -/
theorem isWrite_of_rf {g : ExecGraph} (hwf : WellFormedExec g)
    {w r : EventId} (hrf : g.rf w r) : isWrite g w := by
  cases hwf.rfValid w r hrf with
  | intro evW h1 =>
    cases h1 with
    | intro evR h2 =>
      cases h2 with
      | intro l h3 =>
        cases h3 with
        | intro v h4 => exact Exists.intro evW (And.intro h4.1 h4.2.2.1)

/-- **Load guard.** If `r` reads from `w` and the reader already knows the
same-location write `w'`, then `ts w' ≤ ts w`: the operational load guard
`DenseTime.le (moViewGet th.moCur addr) msg.toTs` holds whenever `moCur`
records `ts w'`. -/
theorem load_view_guard {g : ExecGraph} (hwf : WellFormedExec g)
    (hc : Coherence g) (emb : MoEmbedding g) {w w' r : EventId}
    (hrf : g.rf w r) (hj : ViewJust g w' r) (hw' : isWrite g w')
    (hloc : sameLoc g w' w) :
    DenseTime.le (emb.ts w') (emb.ts w) = true := by
  cases Nat.decEq w' w with
  | isTrue heq => subst heq; exact rankTs_le (Nat.le_refl _)
  | isFalse hne =>
    cases hwf.moTotalPerLoc w' w hw' (isWrite_of_rf hwf hrf) hloc hne with
    | inl hmo =>
      exact rankTs_le
        (Nat.le_of_lt (Nat.succ_lt_succ (emb.mono w' w hmo)))
    | inr hmo => exact False.elim (no_mo_into_view hc hrf hj hmo)

/-- **Store guard.** If the writer of `w` already knows the same-location
write `w'`, then `ts w' < ts w`: the operational store guard
`DenseTime.lt (moViewGet th.moCur addr) toTs` holds whenever `moCur` records
`ts w'` (`CoWW` / `CoRW`). -/
theorem store_view_guard {g : ExecGraph} (hwf : WellFormedExec g)
    (hc : Coherence g) (emb : MoEmbedding g) {w w' : EventId}
    (hj : ViewJust g w' w) (hw : isWrite g w) (hw' : isWrite g w')
    (hloc : sameLoc g w' w) :
    DenseTime.lt (emb.ts w') (emb.ts w) = true := by
  cases Nat.decEq w' w with
  | isTrue heq => subst heq; exact False.elim (viewJust_irrefl hc _ hj)
  | isFalse hne =>
    cases hwf.moTotalPerLoc w' w hw' hw hloc hne with
    | inl hmo => exact mo_ts_lt emb hmo
    | inr hmo =>
      cases hj with
      | inl h =>
        exact False.elim (hc.1 w' (Exists.intro w (And.intro h
          (Or.inr (Rel.tc.single (Or.inr (Or.inl hmo)))))))
      | inr hx =>
        cases hx with
        | intro x hx =>
          exact False.elim (hc.1 x (Exists.intro w (And.intro hx.2
            (Or.inr (Rel.tc.step (Or.inr (Or.inl hmo))
              (Rel.tc.single (Or.inl hx.1)))))))

/-- **RMW timestamp guard.** An RMW's `toTs` lies strictly above the `toTs`
of the write it reads (`DenseTime.lt msg.toTs toTs`). -/
theorem rmw_ts_guard {g : ExecGraph} (emb : MoEmbedding g) {w u : EventId}
    (hrf : g.rf w u) (hu : isRmw g u) :
    DenseTime.lt (emb.ts w) (emb.ts u) = true := by
  rw [← rmw_fromTs_eq_source_ts emb hrf hu]
  exact fromTs_lt_ts emb u

/-! ## 6. `MoView` Entry Invariants -/


private theorem nat_eq_of_beq : ∀ {a b : Nat}, Nat.beq a b = true → a = b
  | 0, 0, _ => rfl
  | 0, _ + 1, h => Bool.noConfusion h
  | _ + 1, 0, h => Bool.noConfusion h
  | _ + 1, _ + 1, h => congrArg Nat.succ (nat_eq_of_beq h)

private theorem band_left {x y : Bool} (h : (x && y) = true) : x = true := by
  cases x with
  | true => rfl
  | false => exact Bool.noConfusion h

private theorem band_right {x y : Bool} (h : (x && y) = true) :
    y = true := by
  cases x with
  | true => exact h
  | false => exact Bool.noConfusion h

private theorem allocAddr_eq_of_beq :
    ∀ {a b : AllocAddr}, allocAddrBeq a b = true → a = b
  | (a1, a2), (b1, b2), h => by
    have h1 : a1 = b1 := nat_eq_of_beq (band_left h)
    have h2 : a2 = b2 := nat_eq_of_beq (band_right h)
    subst h1; subst h2; rfl

private theorem denseMax_cases {P : DenseTime → Prop} {a b : DenseTime}
    (ha : P a) (hb : P b) : P (DenseTime.max a b) := by
  unfold DenseTime.max
  cases DenseTime.lt a b with
  | false => exact ha
  | true => exact hb

private theorem denseMax_bot_right :
    ∀ t : DenseTime, DenseTime.max t DenseTime.bot = t
  | .bot => rfl
  | .pos _ => rfl

/-- Every entry `(k, t)` of a `MoView` satisfies `Q k t`. -/
noncomputable def EntriesSat (Q : AllocAddr → DenseTime → Prop) :
    MoView → Prop
  | [] => True
  | e :: rest => Q e.1 e.2 ∧ EntriesSat Q rest

theorem entriesSat_mono {Q Q' : AllocAddr → DenseTime → Prop}
    (h : ∀ k t, Q k t → Q' k t) :
    ∀ v : MoView, EntriesSat Q v → EntriesSat Q' v
  | [], _ => True.intro
  | _ :: rest, hv =>
    And.intro (h _ _ (And.left hv)) (entriesSat_mono h rest (And.right hv))

private theorem moViewGet_cons (k : AllocAddr) (t : DenseTime)
    (rest : MoView) (x : AllocAddr) :
    moViewGet ((k, t) :: rest) x =
      (if allocAddrBeq k x = true then DenseTime.max t (moViewGet rest x)
       else moViewGet rest x) := rfl

private theorem moViewSet_cons (k : AllocAddr) (old : DenseTime)
    (rest : MoView) (a : AllocAddr) (t : DenseTime) :
    moViewSet ((k, old) :: rest) a t =
      (if allocAddrBeq k a = true then
         (k, DenseTime.max old t) :: moViewSet rest a t
       else (k, old) :: moViewSet rest a t) := rfl

/-- A lookup in a `MoView` whose entries satisfy `Q` is either `bot` (no
entry) or satisfies `Q` at the queried address. -/
theorem moViewGet_sat {Q : AllocAddr → DenseTime → Prop} :
    ∀ (v : MoView) (x : AllocAddr), EntriesSat Q v →
      moViewGet v x = DenseTime.bot ∨ Q x (moViewGet v x)
  | [], _, _ => Or.inl rfl
  | (k, t) :: rest, x, hv => by
    have ih := moViewGet_sat rest x (And.right hv)
    have hk : Q k t := And.left hv
    rw [moViewGet_cons]
    cases hbeq : allocAddrBeq k x with
    | false => exact ih
    | true =>
      have hkx : k = x := allocAddr_eq_of_beq hbeq
      subst hkx
      refine Or.inr ?_
      change Q k (DenseTime.max t (moViewGet rest k))
      cases ih with
      | inl h0 => rw [h0, denseMax_bot_right]; exact hk
      | inr hq => exact denseMax_cases hk hq

/-- `moViewSet` preserves `EntriesSat`. -/
theorem moViewSet_sat {Q : AllocAddr → DenseTime → Prop} :
    ∀ (v : MoView) (a : AllocAddr) (t : DenseTime),
      EntriesSat Q v → Q a t → EntriesSat Q (moViewSet v a t)
  | [], _, _, _, hq => And.intro hq True.intro
  | (k, old) :: rest, a, t, hv, hq => by
    have ih := moViewSet_sat rest a t (And.right hv) hq
    have hk : Q k old := And.left hv
    rw [moViewSet_cons]
    cases hbeq : allocAddrBeq k a with
    | false => exact And.intro hk ih
    | true =>
      have hka : k = a := allocAddr_eq_of_beq hbeq
      subst hka
      exact And.intro (denseMax_cases hk hq) ih

/-- `moViewJoin` preserves `EntriesSat`. -/
theorem moViewJoin_sat {Q : AllocAddr → DenseTime → Prop} :
    ∀ (v1 v2 : MoView),
      EntriesSat Q v1 → EntriesSat Q v2 → EntriesSat Q (moViewJoin v1 v2)
  | [], _, _, h2 => h2
  | (k, t) :: rest, v2, h1, h2 =>
    moViewJoin_sat rest (moViewSet v2 k t) (And.right h1)
      (moViewSet_sat v2 k t h2 (And.left h1))

/-! ## 7. Simulation Relation -/

/-- Placement of declarative locations in operational memory: location `l`
is the atomic word of `sizeOf l` bytes at `addrOf l = (allocId, offset)`. -/
structure ConcLayout where
  addrOf : Location → AllocAddr
  sizeOf : Location → Nat
  addrInj : ∀ l1 l2, addrOf l1 = addrOf l2 → l1 = l2

/-- Event `w` is a write to location `l`. -/
def WriteAt (g : ExecGraph) (w : EventId) (l : Location) : Prop :=
  ∃ ev, g.findEvent? w = some ev ∧ ev.label.isWrite = true ∧
    ev.label.loc? = some l

/-- Event `e` is executed by thread `t`. -/
def ThreadOf (g : ExecGraph) (e : EventId) (t : DeclTid) : Prop :=
  ∃ ev, g.findEvent? e = some ev ∧ ev.tid = some t

theorem isWrite_of_writeAt {g : ExecGraph} {w : EventId} {l : Location}
    (h : WriteAt g w l) : isWrite g w := by
  cases h with
  | intro ev h => exact Exists.intro ev (And.intro h.1 h.2.1)

theorem sameLoc_of_writeAt {g : ExecGraph} {a b : EventId} {l : Location}
    (ha : WriteAt g a l) (hb : WriteAt g b l) : sameLoc g a b := by
  cases ha with
  | intro ev1 ha =>
    cases hb with
    | intro ev2 hb =>
      exact Exists.intro ev1 (Exists.intro ev2 (Exists.intro l
        (And.intro ha.1 (And.intro hb.1 (And.intro ha.2.2 hb.2.2)))))

/-- Executed-event set extended with the newly executed event `n`. -/
def Extend (done : EventId → Prop) (n : EventId) : EventId → Prop :=
  fun e => done e ∨ e = n

/-- The release view carried by the message of write `w` may mention `w'`
when `w'` was observed at a release event `a` (a release write, or a release
fence `po`-before an atomic write) whose release sequence (`rs`) reaches `w`.
-/
def MsgViewJust (g : ExecGraph) (w' w : EventId) : Prop :=
  ∃ a w0, ViewSeen g w' a ∧ swReleaseSide g a w0 ∧ rs g w0 w

/-- `moCur` of thread `t` may mention `w'` when `w'` was observed at an
executed event of `t`. -/
def CurJust (g : ExecGraph) (done : EventId → Prop) (t : DeclTid)
    (w' : EventId) : Prop :=
  ∃ p, done p ∧ ThreadOf g p t ∧ ViewSeen g w' p

/-- `moAcq` of thread `t` may mention `w'` when an executed atomic read of
`t` read a message whose release view mentions `w'`. -/
def AcqJust (g : ExecGraph) (done : EventId → Prop) (t : DeclTid)
    (w' : EventId) : Prop :=
  ∃ r w, done r ∧ ThreadOf g r t ∧ isAtomicRead g r ∧ g.rf w r ∧
    MsgViewJust g w' w

/-- `moRel` of thread `t` may mention `w'` when `w'` was observed at an
executed release fence of `t`. -/
def RelJust (g : ExecGraph) (done : EventId → Prop) (t : DeclTid)
    (w' : EventId) : Prop :=
  ∃ f, done f ∧ ThreadOf g f t ∧ isRelease g f ∧ isFence g f ∧
    ViewSeen g w' f

/-- A `MoView` entry `(k, t)` is the embedded timestamp of a write `w'` to
the location placed at `k`, justified by `J w'`. -/
def ViewEntry (g : ExecGraph) (emb : MoEmbedding g) (lay : ConcLayout)
    (J : EventId → Prop) (k : AllocAddr) (t : DenseTime) : Prop :=
  ∃ l w', lay.addrOf l = k ∧ WriteAt g w' l ∧ J w' ∧ t = emb.ts w'

theorem sat_mono {g : ExecGraph} {emb : MoEmbedding g} {lay : ConcLayout}
    {J J' : EventId → Prop} (h : ∀ w', J w' → J' w') {v : MoView}
    (hv : EntriesSat (ViewEntry g emb lay J) v) :
    EntriesSat (ViewEntry g emb lay J') v :=
  entriesSat_mono
    (fun _ _ he => by
      cases he with
      | intro l he =>
        cases he with
        | intro w' he =>
          exact Exists.intro l (Exists.intro w' (And.intro he.1
            (And.intro he.2.1 (And.intro (h w' he.2.2.1) he.2.2.2)))))
    v hv

/-- Per-thread simulation: every `moCur`, `moAcq`, and `moRel` entry of the
operational thread state is the timestamp of a graph write justified by the
executed events `done`. -/
structure ThreadSim (g : ExecGraph) (emb : MoEmbedding g) (lay : ConcLayout)
    (done : EventId → Prop) (t : DeclTid) (th : ConcThreadState) : Prop where
  cur : EntriesSat (ViewEntry g emb lay (CurJust g done t)) th.moCur
  acq : EntriesSat (ViewEntry g emb lay (AcqJust g done t)) th.moAcq
  rel : EntriesSat (ViewEntry g emb lay (RelJust g done t)) th.moRel

/-- Message simulation: `m` is the message of an executed write `w` to `l`
occupying the unit interval of `w`, and its release view is justified. -/
def MsgSim (g : ExecGraph) (emb : MoEmbedding g) (lay : ConcLayout)
    (done : EventId → Prop) (l : Location) (m : AtomicMsgInterval) : Prop :=
  ∃ w, done w ∧ WriteAt g w l ∧ m.fromTs = emb.fromTs w ∧
    m.toTs = emb.ts w ∧
    EntriesSat (ViewEntry g emb lay (fun w' => MsgViewJust g w' w))
      m.relMoView

/-- Every message of a pool satisfies `P`. -/
noncomputable def PoolAll (P : AtomicMsgInterval → Prop) :
    List AtomicMsgInterval → Prop
  | [] => True
  | m :: ms => P m ∧ PoolAll P ms

/-- **Simulation relation** between a declarative graph `g` with executed
events `done` and an operational `ConcurrentState`: every thread satisfies
`ThreadSim`, and every stored message pool of a placed location holds only
messages satisfying `MsgSim`. `HbClock`s, `MemoryCellClocks`, and memory
contents are not related by this relation. -/
structure ConcRc11SimRel (g : ExecGraph) (emb : MoEmbedding g)
    (lay : ConcLayout) (done : EventId → Prop) (s : ConcurrentState) :
    Prop where
  threads : ∀ t th, Trusted.Concurrency.listGet? s.threads t = some th →
    ThreadSim g emb lay done t th
  pools : ∀ l pool,
    Trusted.Concurrency.findPool
      (Trusted.Concurrency.getExtra s.concExtras (lay.addrOf l).1)
      (lay.addrOf l).2 (lay.sizeOf l) = some pool →
    PoolAll (MsgSim g emb lay done l) pool.msgs

/-! ## 8. Initial-State Establishment -/

private theorem initThreads_views :
    ∀ (fs : List (List FrameState)) (k i : Nat) (th : ConcThreadState),
      Trusted.Concurrency.listGet?
        (Trusted.Concurrency.initConcThreadsAux k fs) i = some th →
      th.moCur = [] ∧ th.moAcq = [] ∧ th.moRel = []
  | [], _, _, _, h => nomatch h
  | _ :: _, _, 0, _, h => by
    injection h with h
    subst h
    exact And.intro rfl (And.intro rfl rfl)
  | _ :: rest, k, i + 1, th, h => initThreads_views rest (k + 1) i th h

private theorem find?_cons_of_true {α : Type} {p : α → Bool} {x : α}
    (xs : List α) (h : p x = true) : List.find? p (x :: xs) = some x := by
  have e : List.find? p (x :: xs) =
      (match p x with | true => some x | false => List.find? p xs) := rfl
  rw [e, h]

private theorem find?_cons_of_false {α : Type} {p : α → Bool} {x : α}
    (xs : List α) (h : p x = false) :
    List.find? p (x :: xs) = List.find? p xs := by
  have e : List.find? p (x :: xs) =
      (match p x with | true => some x | false => List.find? p xs) := rfl
  rw [e, h]

private theorem getExtra_cons_true (x : Trusted.Concurrency.AllocConcExtra)
    (xs : List Trusted.Concurrency.AllocConcExtra) (aid : Nat)
    (h : Nat.beq x.allocId aid = true) :
    Trusted.Concurrency.getExtra (x :: xs) aid = x := by
  have e : Trusted.Concurrency.getExtra (x :: xs) aid =
      (match List.find? (fun e => Nat.beq e.allocId aid) (x :: xs) with
       | some e => e
       | none => Trusted.Concurrency.AllocConcExtra.emptyFor aid) := rfl
  rw [e, find?_cons_of_true (p := fun e => Nat.beq e.allocId aid) xs h]

private theorem getExtra_cons_false (x : Trusted.Concurrency.AllocConcExtra)
    (xs : List Trusted.Concurrency.AllocConcExtra) (aid : Nat)
    (h : Nat.beq x.allocId aid = false) :
    Trusted.Concurrency.getExtra (x :: xs) aid =
      Trusted.Concurrency.getExtra xs aid := by
  have e1 : Trusted.Concurrency.getExtra (x :: xs) aid =
      (match List.find? (fun e => Nat.beq e.allocId aid) (x :: xs) with
       | some e => e
       | none => Trusted.Concurrency.AllocConcExtra.emptyFor aid) := rfl
  have e2 : Trusted.Concurrency.getExtra xs aid =
      (match List.find? (fun e => Nat.beq e.allocId aid) xs with
       | some e => e
       | none => Trusted.Concurrency.AllocConcExtra.emptyFor aid) := rfl
  rw [e1, e2, find?_cons_of_false (p := fun e => Nat.beq e.allocId aid) xs h]

private theorem syncExtras_pools_nil :
    ∀ (as : List Allocation) (aid : Nat),
      (Trusted.Concurrency.getExtra
        (as.map (fun a => Trusted.Concurrency.getExtra [] a.allocId))
        aid).atomicPools = []
  | [], _ => rfl
  | a :: rest, aid => by
    have ih := syncExtras_pools_nil rest aid
    have hm : (a :: rest).map
          (fun a => Trusted.Concurrency.getExtra [] a.allocId) =
        Trusted.Concurrency.getExtra [] a.allocId ::
          rest.map (fun a => Trusted.Concurrency.getExtra [] a.allocId) :=
      rfl
    rw [hm]
    cases h : Nat.beq
        (Trusted.Concurrency.getExtra [] a.allocId).allocId aid with
    | true => rw [getExtra_cons_true _ _ _ h]; rfl
    | false => rw [getExtra_cons_false _ _ _ h]; exact ih

private theorem findPool_none_of_pools_nil
    {ex : Trusted.Concurrency.AllocConcExtra} (off sz : Nat)
    (h : ex.atomicPools = []) :
    Trusted.Concurrency.findPool ex off sz = none := by
  unfold Trusted.Concurrency.findPool
  rw [h]
  rfl

/-- **Initial-state establishment.** Every state produced by
`initConcStateCore` is related to every graph with no executed events. -/
theorem concRc11SimRel_init {g : ExecGraph} {emb : MoEmbedding g}
    {lay : ConcLayout} {cm : CallerMemory}
    {frames : List (List FrameState)} {s0 : ConcurrentState}
    (h : Trusted.Concurrency.initConcStateCore cm frames = .ok s0) :
    ConcRc11SimRel g emb lay (fun _ => False) s0 := by
  unfold Trusted.Concurrency.initConcStateCore at h
  cases hc : (!Trusted.MirSemantics.validCallerMemory cm ||
      frames.isEmpty) with
  | true => rw [hc] at h; nomatch h
  | false =>
    rw [hc] at h
    injection h with h
    subst h
    exact ConcRc11SimRel.mk
      (fun t th hth => by
        have hv := initThreads_views frames 0 t th hth
        exact ThreadSim.mk
          (by rw [hv.1]; exact True.intro)
          (by rw [hv.2.1]; exact True.intro)
          (by rw [hv.2.2]; exact True.intro))
      (fun l pool hp => by
        have e : none = some pool :=
          Eq.trans (Eq.symm
            (findPool_none_of_pools_nil (lay.addrOf l).2 (lay.sizeOf l)
              (syncExtras_pools_nil _ (lay.addrOf l).1))) hp
        nomatch e)

/-! ## 9. Graph Lemmas for View Justifications -/

/-- Observation propagates along happens-before. -/
theorem viewSeen_of_seen_hb {g : ExecGraph} {w a b : EventId}
    (hs : ViewSeen g w a) (hab : hb g a b) : ViewSeen g w b := by
  refine Or.inr (Or.inr ?_)
  cases hs with
  | inl h => subst h; exact Or.inl hab
  | inr h =>
    cases h with
    | inl hrf => exact Or.inr (Exists.intro a (And.intro hrf hab))
    | inr hj =>
      cases hj with
      | inl hhb => exact Or.inl (tc_trans hhb hab)
      | inr hx =>
        cases hx with
        | intro x hx =>
          exact Or.inr (Exists.intro x (And.intro hx.1 (tc_trans hx.2 hab)))

/-- **Release/acquire synchronization.** If the release view of `w`'s message
mentions `w'`, `r` reads `w`, and `b` is the acquire side of `r` (an acquire
read `r = b`, or an acquire fence `po`-after `r`), then `w'` is observed at
`b` through `sw ⊆ hb`. -/
theorem seen_of_msgView {g : ExecGraph} {w' w r b : EventId}
    (hm : MsgViewJust g w' w) (hrf : g.rf w r)
    (hacq : swAcquireSide g r b) : ViewSeen g w' b := by
  cases hm with
  | intro a hm =>
    cases hm with
    | intro w0 hm =>
      have hsw : swAtomic g a b :=
        Exists.intro w0 (Exists.intro w (Exists.intro r
          (And.intro hm.2.1 (And.intro hm.2.2 (And.intro hrf hacq)))))
      exact viewSeen_of_seen_hb hm.1 (Rel.tc.single (Or.inr (Or.inl hsw)))

/-- **`P0982R1` release-sequence extension.** An RMW `u` reading `w` extends
every release sequence reaching `w`, so `u`'s message inherits the release
view of `w`'s message. -/
theorem msgView_rmw_extend {g : ExecGraph} {w' w u : EventId}
    (hm : MsgViewJust g w' w) (hrf : g.rf w u) (hu : isRmw g u) :
    MsgViewJust g w' u := by
  cases hm with
  | intro a hm =>
    cases hm with
    | intro w0 hm =>
      have hstep : Rel.tc (rfRmwStep g) w u :=
        Rel.tc.single (And.intro hrf hu)
      have hrtc : Rel.rtc (rfRmwStep g) w0 u := by
        cases hm.2.2.2 with
        | inl heq => subst heq; exact Or.inr hstep
        | inr htc => exact Or.inr (tc_trans htc hstep)
      exact Exists.intro a (Exists.intro w0 (And.intro hm.1
        (And.intro hm.2.1 (And.intro hm.2.2.1 hrtc))))

/-- A release atomic write publishes everything observed at it. -/
theorem msgView_release_self {g : ExecGraph} {w' w : EventId}
    (hs : ViewSeen g w' w) (hrel : isRelease g w)
    (haw : isAtomicWrite g w) : MsgViewJust g w' w :=
  Exists.intro w (Exists.intro w (And.intro hs
    (And.intro (And.intro hrel (Or.inl (And.intro haw rfl)))
      (And.intro haw (Or.inl rfl)))))

/-- An atomic write `po`-after a release fence publishes everything observed
at that fence. -/
theorem msgView_of_release_fence {g : ExecGraph} {w' f w : EventId}
    (hs : ViewSeen g w' f) (hrel : isRelease g f) (hf : isFence g f)
    (hpo : g.po f w) (haw : isAtomicWrite g w) : MsgViewJust g w' w :=
  Exists.intro f (Exists.intro w (And.intro hs
    (And.intro (And.intro hrel (Or.inr (And.intro hf (And.intro hpo haw))))
      (And.intro haw (Or.inl rfl)))))

theorem curJust_extend {g : ExecGraph} {done : EventId → Prop}
    {t : DeclTid} {n w' : EventId} (h : CurJust g done t w') :
    CurJust g (Extend done n) t w' := by
  cases h with
  | intro p hp => exact Exists.intro p (And.intro (Or.inl hp.1) hp.2)

theorem acqJust_extend {g : ExecGraph} {done : EventId → Prop}
    {t : DeclTid} {n w' : EventId} (h : AcqJust g done t w') :
    AcqJust g (Extend done n) t w' := by
  cases h with
  | intro r h =>
    cases h with
    | intro w h =>
      exact Exists.intro r (Exists.intro w (And.intro (Or.inl h.1) h.2))

theorem relJust_extend {g : ExecGraph} {done : EventId → Prop}
    {t : DeclTid} {n w' : EventId} (h : RelJust g done t w') :
    RelJust g (Extend done n) t w' := by
  cases h with
  | intro f hf => exact Exists.intro f (And.intro (Or.inl hf.1) hf.2)

theorem curJust_new {g : ExecGraph} {done : EventId → Prop} {t : DeclTid}
    {n w' : EventId} (hthr : ThreadOf g n t) (hs : ViewSeen g w' n) :
    CurJust g (Extend done n) t w' :=
  Exists.intro n (And.intro (Or.inr rfl) (And.intro hthr hs))

/-- A write in `moCur` is known (`rf? ; hb`) at the thread's next event. -/
theorem viewJust_of_curJust {g : ExecGraph} {done : EventId → Prop}
    {t : DeclTid} {n w' : EventId}
    (hfront : ∀ p, done p → ThreadOf g p t → g.po p n)
    (h : CurJust g done t w') : ViewJust g w' n := by
  cases h with
  | intro p hp => exact viewJust_of_seen_po hp.2.2 (hfront p hp.1 hp.2.1)

theorem seen_of_curJust {g : ExecGraph} {done : EventId → Prop}
    {t : DeclTid} {n w' : EventId}
    (hfront : ∀ p, done p → ThreadOf g p t → g.po p n)
    (h : CurJust g done t w') : ViewSeen g w' n :=
  Or.inr (Or.inr (viewJust_of_curJust hfront h))

/-- A write in `moAcq` is observed at the thread's next acquire fence. -/
theorem seen_of_acqJust {g : ExecGraph} {done : EventId → Prop}
    {t : DeclTid} {n w' : EventId}
    (hfront : ∀ p, done p → ThreadOf g p t → g.po p n)
    (hacq : isAcquire g n) (hfence : isFence g n)
    (h : AcqJust g done t w') : ViewSeen g w' n := by
  cases h with
  | intro r h =>
    cases h with
    | intro w h =>
      exact seen_of_msgView h.2.2.2.2 h.2.2.2.1
        (And.intro hacq (Or.inr (And.intro h.2.2.1
          (And.intro (hfront r h.1 h.2.1) hfence))))

/-- A write in `moRel` is published by the thread's next atomic write. -/
theorem msgView_of_relJust {g : ExecGraph} {done : EventId → Prop}
    {t : DeclTid} {w w' : EventId}
    (hfront : ∀ p, done p → ThreadOf g p t → g.po p w)
    (haw : isAtomicWrite g w) (h : RelJust g done t w') :
    MsgViewJust g w' w := by
  cases h with
  | intro f hf =>
    exact msgView_of_release_fence hf.2.2.2.2 hf.2.2.1 hf.2.2.2.1
      (hfront f hf.1 hf.2.1) haw

/-! ## 10. Step Preservation of `ThreadSim` on the Operational Primitives -/

/-- **Fence step.** `applyFenceOrc11` preserves `ThreadSim` for a non-`SeqCst`
fence event `f` of thread `t` (`hfront`: every executed event of `t` is
`po`-before `f`). -/
theorem fence_preserves_threadSim {g : ExecGraph} {emb : MoEmbedding g}
    {lay : ConcLayout} {done : EventId → Prop} {t : DeclTid}
    {th th' : ConcThreadState} {f : EventId} {ev : Event}
    {ord : DeclOrdering} {ao : OpOrdering} {sg sg' : MoView}
    (hsim : ThreadSim g emb lay done t th)
    (hfront : ∀ p, done p → ThreadOf g p t → g.po p f)
    (hthr : ThreadOf g f t)
    (hfind : g.findEvent? f = some ev) (hlbl : ev.label = .fence ord)
    (hsc : ord.isSeqCst = false) (hao : ordToAtomic ord = some ao)
    (hstep : Trusted.Concurrency.applyFenceOrc11 ao sg th = .ok (th', sg')) :
    ThreadSim g emb lay (Extend done f) t th' := by
  have hfence : isFence g f :=
    Exists.intro ev (And.intro hfind (by rw [hlbl]; rfl))
  have hcur := sat_mono (J' := CurJust g (Extend done f) t)
    (fun w' (h : CurJust g done t w') => curJust_extend h) hsim.cur
  have hacq := sat_mono (J' := AcqJust g (Extend done f) t)
    (fun w' (h : AcqJust g done t w') => acqJust_extend h) hsim.acq
  have hrel := sat_mono (J' := RelJust g (Extend done f) t)
    (fun w' (h : RelJust g done t w') => relJust_extend h) hsim.rel
  have hcurSeen := sat_mono (J' := fun w' => ViewSeen g w' f)
    (fun w' (h : CurJust g done t w') => seen_of_curJust hfront h) hsim.cur
  cases ord with
  | nonAtomic => nomatch hao
  | relaxed => injection hao with hao; subst hao; nomatch hstep
  | seqCst => nomatch hsc
  | acquire =>
    injection hao with hao; subst hao
    injection hstep with hstep
    injection hstep with hstep; subst hstep
    have hisAcq : isAcquire g f :=
      Exists.intro ev (Exists.intro .acquire (And.intro hfind
        (And.intro (by rw [hlbl]; rfl) rfl)))
    have hacqSeen := sat_mono (J' := CurJust g (Extend done f) t)
      (fun w' (h : AcqJust g done t w') =>
        curJust_new hthr (seen_of_acqJust hfront hisAcq hfence h)) hsim.acq
    exact ThreadSim.mk (moViewJoin_sat _ _ hcur hacqSeen) hacq hrel
  | release =>
    injection hao with hao; subst hao
    injection hstep with hstep
    injection hstep with hstep; subst hstep
    have hisRel : isRelease g f :=
      Exists.intro ev (Exists.intro .release (And.intro hfind
        (And.intro (by rw [hlbl]; rfl) rfl)))
    exact ThreadSim.mk hcur hacq
      (sat_mono (J' := RelJust g (Extend done f) t)
        (fun w' (h : ViewSeen g w' f) =>
          Exists.intro f (And.intro (Or.inr rfl) (And.intro hthr
            (And.intro hisRel (And.intro hfence h))))) hcurSeen)
  | acqRel =>
    injection hao with hao; subst hao
    injection hstep with hstep
    injection hstep with hstep; subst hstep
    have hisAcq : isAcquire g f :=
      Exists.intro ev (Exists.intro .acqRel (And.intro hfind
        (And.intro (by rw [hlbl]; rfl) rfl)))
    have hisRel : isRelease g f :=
      Exists.intro ev (Exists.intro .acqRel (And.intro hfind
        (And.intro (by rw [hlbl]; rfl) rfl)))
    have hacqSeen := sat_mono (J' := fun w' => ViewSeen g w' f)
      (fun w' (h : AcqJust g done t w') =>
        seen_of_acqJust hfront hisAcq hfence h) hsim.acq
    have hmc := moViewJoin_sat _ _ hcurSeen hacqSeen
    exact ThreadSim.mk
      (sat_mono (J' := CurJust g (Extend done f) t)
        (fun w' (h : ViewSeen g w' f) => curJust_new hthr h) hmc)
      hacq
      (sat_mono (J' := RelJust g (Extend done f) t)
        (fun w' (h : ViewSeen g w' f) =>
          Exists.intro f (And.intro (Or.inr rfl) (And.intro hthr
            (And.intro hisRel (And.intro hfence h))))) hmc)

/-- **Load step.** `applyLoadViewUpdate` preserves `ThreadSim` when atomic
read `r` of thread `t` reads the message of write `w` to `l`. -/
theorem load_preserves_threadSim {g : ExecGraph} {emb : MoEmbedding g}
    {lay : ConcLayout} {done : EventId → Prop} {t : DeclTid}
    {th : ConcThreadState} {r w : EventId} {l : Location}
    {msg : AtomicMsgInterval} {ao : OpOrdering} {sg : MoView}
    (hsim : ThreadSim g emb lay done t th)
    (hthr : ThreadOf g r t) (hrf : g.rf w r) (hwl : WriteAt g w l)
    (hread : isAtomicRead g r)
    (hord : ao = .relaxed ∨ (ao = .acquire ∧ isAcquire g r))
    (hts : msg.toTs = emb.ts w)
    (hmv : EntriesSat (ViewEntry g emb lay (fun w' => MsgViewJust g w' w))
      msg.relMoView) :
    ThreadSim g emb lay (Extend done r) t
      (Trusted.Concurrency.applyLoadViewUpdate ao (lay.addrOf l) msg sg
        th).1 := by
  have hcur0 : EntriesSat (ViewEntry g emb lay (CurJust g (Extend done r) t))
      (moViewSet th.moCur (lay.addrOf l) msg.toTs) :=
    moViewSet_sat _ _ _
      (sat_mono (fun w' (h : CurJust g done t w') => curJust_extend h)
        hsim.cur)
      (Exists.intro l (Exists.intro w (And.intro rfl (And.intro hwl
        (And.intro (curJust_new hthr (Or.inr (Or.inl hrf))) hts)))))
  have hacq : EntriesSat (ViewEntry g emb lay (AcqJust g (Extend done r) t))
      (moViewJoin th.moAcq msg.relMoView) :=
    moViewJoin_sat _ _
      (sat_mono (fun w' (h : AcqJust g done t w') => acqJust_extend h)
        hsim.acq)
      (sat_mono (J' := AcqJust g (Extend done r) t)
        (fun w' (h : MsgViewJust g w' w) =>
          Exists.intro r (Exists.intro w (And.intro (Or.inr rfl)
            (And.intro hthr (And.intro hread (And.intro hrf h))))))
        hmv)
  have hrel := sat_mono (J' := RelJust g (Extend done r) t)
    (fun w' (h : RelJust g done t w') => relJust_extend h) hsim.rel
  cases hord with
  | inl h => subst h; exact ThreadSim.mk hcur0 hacq hrel
  | inr h =>
    cases h with
    | intro h1 h2 =>
      subst h1
      exact ThreadSim.mk
        (moViewJoin_sat _ _ hcur0
          (sat_mono (J' := CurJust g (Extend done r) t)
            (fun w' (h : MsgViewJust g w' w) =>
              curJust_new hthr (seen_of_msgView h hrf
                (And.intro h2 (Or.inl (And.intro hread rfl)))))
            hmv))
        hacq hrel


/-- The message appended to the pool by a non-`SeqCst`
`commitAtomicStoreMsg`. -/
noncomputable def storeMsg (ao : OpOrdering) (addr : AllocAddr)
    (fromTs toTs : DenseTime) (newBytes : List AllocByte)
    (th : ConcThreadState) : AtomicMsgInterval :=
  { fromTs := fromTs, toTs := toTs, bytes := newBytes
    relMoView :=
      if Trusted.MirAst.AtomicOrdering.beq ao .release = true then
        moViewSet th.moCur addr toTs
      else th.moRel
    relHbClock :=
      if Trusted.MirAst.AtomicOrdering.beq ao .release = true then
        th.hbClocks.hbCur
      else th.hbClocks.hbFenceRel
    sRel :=
      if Trusted.MirAst.AtomicOrdering.beq ao .release = true then
        th.sHbCur
      else th.sHbRel }

/-- A non-`SeqCst` `commitAtomicStoreMsg` appends `storeMsg`, advances
`moCur`, sets `scMixed`, and returns the `SeqCst` bound `sg` unchanged. -/
theorem commitAtomicStoreMsg_eq (ao : OpOrdering) (aid off sz : Nat)
    (fromTs toTs : DenseTime) (newBytes : List AllocByte) (mem : MemoryState)
    (ex : AllocConcExtra) (pool : AtomicPoolEntry) (sg : MoView)
    (th : ConcThreadState) (h : ao = .relaxed ∨ ao = .release) :
    Trusted.Concurrency.commitAtomicStoreMsg ao aid off sz fromTs toTs
        newBytes mem ex pool sg th =
      ((Trusted.Concurrency.appendAtomicMsg aid off sz
          (storeMsg ao (aid, off) fromTs toTs newBytes th) mem ex pool).1,
       (Trusted.Concurrency.appendAtomicMsg aid off sz
          (storeMsg ao (aid, off) fromTs toTs newBytes th) mem ex pool).2,
       { th with
         moCur := moViewSet th.moCur (aid, off) toTs
         scMixed := th.scMixed || true },
       sg) := by
  cases h with
  | inl h => subst h; rfl
  | inr h => subst h; rfl

/-- **Store step (thread).** Advancing `moCur` to the new write's timestamp
preserves `ThreadSim`. -/
theorem store_preserves_threadSim {g : ExecGraph} {emb : MoEmbedding g}
    {lay : ConcLayout} {done : EventId → Prop} {t : DeclTid}
    {th : ConcThreadState} {w : EventId} {l : Location}
    (hsim : ThreadSim g emb lay done t th)
    (hthr : ThreadOf g w t) (hwl : WriteAt g w l) :
    ThreadSim g emb lay (Extend done w) t
      { th with moCur := moViewSet th.moCur (lay.addrOf l) (emb.ts w) } :=
  ThreadSim.mk
    (moViewSet_sat _ _ _
      (sat_mono (fun w' (h : CurJust g done t w') => curJust_extend h)
        hsim.cur)
      (Exists.intro l (Exists.intro w (And.intro rfl (And.intro hwl
        (And.intro (curJust_new hthr (Or.inl rfl)) rfl))))))
    (sat_mono (fun w' (h : AcqJust g done t w') => acqJust_extend h)
      hsim.acq)
    (sat_mono (fun w' (h : RelJust g done t w') => relJust_extend h)
      hsim.rel)

/-- **Store step (message).** The message appended by a non-`SeqCst` atomic
store `w` satisfies `MsgSim`: a `release` store publishes the writer's
`moCur`, a `relaxed` store publishes `moRel` (the last release fence). -/
theorem storeMsg_sim {g : ExecGraph} {emb : MoEmbedding g}
    {lay : ConcLayout} {done : EventId → Prop} {t : DeclTid}
    {th : ConcThreadState} {w : EventId} {l : Location} {ao : OpOrdering}
    (newBytes : List AllocByte)
    (hsim : ThreadSim g emb lay done t th)
    (hfront : ∀ p, done p → ThreadOf g p t → g.po p w)
    (hwl : WriteAt g w l) (haw : isAtomicWrite g w)
    (hord : ao = .relaxed ∨ (ao = .release ∧ isRelease g w)) :
    MsgSim g emb lay (Extend done w) l
      (storeMsg ao (lay.addrOf l) (emb.fromTs w) (emb.ts w) newBytes th) := by
  refine Exists.intro w (And.intro (Or.inr rfl) (And.intro hwl
    (And.intro rfl (And.intro rfl ?_))))
  cases hord with
  | inl h =>
    subst h
    exact sat_mono (J' := fun w' => MsgViewJust g w' w)
      (fun w' (h : RelJust g done t w') => msgView_of_relJust hfront haw h)
      hsim.rel
  | inr h =>
    cases h with
    | intro h1 h2 =>
      subst h1
      exact moViewSet_sat _ _ _
        (sat_mono (J' := fun w' => MsgViewJust g w' w)
          (fun w' (h : CurJust g done t w') =>
            msgView_release_self (seen_of_curJust hfront h) h2 haw)
          hsim.cur)
        (Exists.intro l (Exists.intro w (And.intro rfl (And.intro hwl
          (And.intro (msgView_release_self (Or.inl rfl) h2 haw) rfl)))))

/-- `moCur` after `commitAtomicRmwMsg`. -/
noncomputable def rmwCur (ao : OpOrdering) (addr : AllocAddr)
    (toTs : DenseTime) (msg : AtomicMsgInterval) (th : ConcThreadState) :
    MoView :=
  moViewSet
    (if (Trusted.MirAst.AtomicOrdering.beq ao .acquire ||
         Trusted.MirAst.AtomicOrdering.beq ao .acqRel) = true then
       moViewJoin th.moCur msg.relMoView
     else th.moCur)
    addr toTs

/-- Release view of the message appended by `commitAtomicRmwMsg`. -/
noncomputable def rmwRelView (ao : OpOrdering) (addr : AllocAddr)
    (toTs : DenseTime) (msg : AtomicMsgInterval) (th : ConcThreadState) :
    MoView :=
  moViewJoin msg.relMoView
    (if (Trusted.MirAst.AtomicOrdering.beq ao .release ||
         Trusted.MirAst.AtomicOrdering.beq ao .acqRel) = true then
       rmwCur ao addr toTs msg th
     else th.moRel)

/-- Thread-view projections of a non-`SeqCst` `commitAtomicRmwMsg`. -/
theorem commitAtomicRmwMsg_views (ao : OpOrdering) (aid off sz : Nat)
    (toTs : DenseTime) (msg : AtomicMsgInterval) (newBytes : List AllocByte)
    (mem : MemoryState) (ex : AllocConcExtra) (pool : AtomicPoolEntry)
    (sg : MoView) (th : ConcThreadState) (hsc : ao ≠ .seqCst) :
    (Trusted.Concurrency.commitAtomicRmwMsg ao aid off sz toTs msg newBytes
        mem ex pool sg th).2.2.1.moCur = rmwCur ao (aid, off) toTs msg th ∧
    (Trusted.Concurrency.commitAtomicRmwMsg ao aid off sz toTs msg newBytes
        mem ex pool sg th).2.2.1.moAcq = moViewJoin th.moAcq msg.relMoView ∧
    (Trusted.Concurrency.commitAtomicRmwMsg ao aid off sz toTs msg newBytes
        mem ex pool sg th).2.2.1.moRel = th.moRel := by
  cases ao with
  | seqCst => exact absurd rfl hsc
  | relaxed => exact And.intro rfl (And.intro rfl rfl)
  | acquire => exact And.intro rfl (And.intro rfl rfl)
  | release => exact And.intro rfl (And.intro rfl rfl)
  | acqRel => exact And.intro rfl (And.intro rfl rfl)

/-- **RMW step.** For a non-`SeqCst` RMW `u` of thread `t` reading the
message of `w`, the views computed by `commitAtomicRmwMsg` are justified:
the new `moCur` and `moAcq` satisfy the `ThreadSim` clauses, and the release
view of the appended message is justified for `u` (inheriting `w`'s release
view through the `P0982R1` release sequence). -/
theorem rmw_views_sim {g : ExecGraph} {emb : MoEmbedding g}
    {lay : ConcLayout} {done : EventId → Prop} {t : DeclTid}
    {th : ConcThreadState} {u w : EventId} {l : Location}
    {msg : AtomicMsgInterval} {ao : OpOrdering}
    (hsim : ThreadSim g emb lay done t th)
    (hfront : ∀ p, done p → ThreadOf g p t → g.po p u)
    (hthr : ThreadOf g u t) (hrf : g.rf w u) (hu : isRmw g u)
    (hul : WriteAt g u l) (hread : isAtomicRead g u)
    (haw : isAtomicWrite g u)
    (hacq : (Trusted.MirAst.AtomicOrdering.beq ao .acquire ||
        Trusted.MirAst.AtomicOrdering.beq ao .acqRel) = true →
      isAcquire g u)
    (hrel : (Trusted.MirAst.AtomicOrdering.beq ao .release ||
        Trusted.MirAst.AtomicOrdering.beq ao .acqRel) = true →
      isRelease g u)
    (hmv : EntriesSat (ViewEntry g emb lay (fun w' => MsgViewJust g w' w))
      msg.relMoView) :
    EntriesSat (ViewEntry g emb lay (CurJust g (Extend done u) t))
      (rmwCur ao (lay.addrOf l) (emb.ts u) msg th) ∧
    EntriesSat (ViewEntry g emb lay (AcqJust g (Extend done u) t))
      (moViewJoin th.moAcq msg.relMoView) ∧
    EntriesSat (ViewEntry g emb lay (RelJust g (Extend done u) t))
      th.moRel ∧
    EntriesSat (ViewEntry g emb lay (fun w' => MsgViewJust g w' u))
      (rmwRelView ao (lay.addrOf l) (emb.ts u) msg th) := by
  have hcurSeen0 := sat_mono (J' := fun w' => ViewSeen g w' u)
    (fun w' (h : CurJust g done t w') => seen_of_curJust hfront h) hsim.cur
  have hnew : ViewEntry g emb lay (fun w' => ViewSeen g w' u)
      (lay.addrOf l) (emb.ts u) :=
    Exists.intro l (Exists.intro u (And.intro rfl (And.intro hul
      (And.intro (Or.inl rfl) rfl))))
  have hseenCur : EntriesSat (ViewEntry g emb lay (fun w' => ViewSeen g w' u))
      (rmwCur ao (lay.addrOf l) (emb.ts u) msg th) := by
    unfold rmwCur
    cases hb : (Trusted.MirAst.AtomicOrdering.beq ao .acquire ||
        Trusted.MirAst.AtomicOrdering.beq ao .acqRel) with
    | false => exact moViewSet_sat _ _ _ hcurSeen0 hnew
    | true =>
      exact moViewSet_sat _ _ _
        (moViewJoin_sat _ _ hcurSeen0
          (sat_mono (J' := fun w' => ViewSeen g w' u)
            (fun w' (h : MsgViewJust g w' w) =>
              seen_of_msgView h hrf
                (And.intro (hacq hb) (Or.inl (And.intro hread rfl))))
            hmv))
        hnew
  have hrelPart : EntriesSat
      (ViewEntry g emb lay (fun w' => MsgViewJust g w' u))
      (if (Trusted.MirAst.AtomicOrdering.beq ao .release ||
           Trusted.MirAst.AtomicOrdering.beq ao .acqRel) = true then
         rmwCur ao (lay.addrOf l) (emb.ts u) msg th
       else th.moRel) := by
    cases hb : (Trusted.MirAst.AtomicOrdering.beq ao .release ||
        Trusted.MirAst.AtomicOrdering.beq ao .acqRel) with
    | false =>
      exact sat_mono (J' := fun w' => MsgViewJust g w' u)
        (fun w' (h : RelJust g done t w') =>
          msgView_of_relJust hfront haw h) hsim.rel
    | true =>
      exact sat_mono (J' := fun w' => MsgViewJust g w' u)
        (fun w' (h : ViewSeen g w' u) =>
          msgView_release_self h (hrel hb) haw) hseenCur
  exact And.intro
    (sat_mono (J' := CurJust g (Extend done u) t)
      (fun w' (h : ViewSeen g w' u) => curJust_new hthr h) hseenCur)
    (And.intro
      (moViewJoin_sat _ _
        (sat_mono (fun w' (h : AcqJust g done t w') => acqJust_extend h)
          hsim.acq)
        (sat_mono (J' := AcqJust g (Extend done u) t)
          (fun w' (h : MsgViewJust g w' w) =>
            Exists.intro u (Exists.intro w (And.intro (Or.inr rfl)
              (And.intro hthr (And.intro hread (And.intro hrf h))))))
          hmv))
      (And.intro
        (sat_mono (fun w' (h : RelJust g done t w') => relJust_extend h)
          hsim.rel)
        (moViewJoin_sat _ _
          (sat_mono (J' := fun w' => MsgViewJust g w' u)
            (fun w' (h : MsgViewJust g w' w) => msgView_rmw_extend h hrf hu)
            hmv)
          hrelPart)))

/-! ## 11. Operational Guards from the Simulation -/

/-- **Load / RMW-read guard from `ThreadSim`.** -/
theorem sim_load_guard {g : ExecGraph} {emb : MoEmbedding g}
    {lay : ConcLayout} {done : EventId → Prop} {t : DeclTid}
    {th : ConcThreadState} {r w : EventId} {l : Location}
    (hwf : WellFormedExec g) (hc : Coherence g)
    (hsim : ThreadSim g emb lay done t th)
    (hfront : ∀ p, done p → ThreadOf g p t → g.po p r)
    (hrf : g.rf w r) (hwl : WriteAt g w l) :
    DenseTime.le (moViewGet th.moCur (lay.addrOf l)) (emb.ts w) = true := by
  cases moViewGet_sat th.moCur (lay.addrOf l) hsim.cur with
  | inl h0 => rw [h0]; exact rankTs_le (Nat.zero_le _)
  | inr hq =>
    cases hq with
    | intro l' hq =>
      cases hq with
      | intro w' hq =>
        have hl : l' = l := lay.addrInj l' l hq.1
        subst hl
        rw [hq.2.2.2]
        exact load_view_guard hwf hc emb hrf
          (viewJust_of_curJust hfront hq.2.2.1)
          (isWrite_of_writeAt hq.2.1) (sameLoc_of_writeAt hq.2.1 hwl)

/-- **Store guard from `ThreadSim`.** -/
theorem sim_store_guard {g : ExecGraph} {emb : MoEmbedding g}
    {lay : ConcLayout} {done : EventId → Prop} {t : DeclTid}
    {th : ConcThreadState} {w : EventId} {l : Location}
    (hwf : WellFormedExec g) (hc : Coherence g)
    (hsim : ThreadSim g emb lay done t th)
    (hfront : ∀ p, done p → ThreadOf g p t → g.po p w)
    (hwl : WriteAt g w l) :
    DenseTime.lt (moViewGet th.moCur (lay.addrOf l)) (emb.ts w) = true := by
  cases moViewGet_sat th.moCur (lay.addrOf l) hsim.cur with
  | inl h0 => rw [h0]; exact rankTs_lt (Nat.zero_lt_succ _)
  | inr hq =>
    cases hq with
    | intro l' hq =>
      cases hq with
      | intro w' hq =>
        have hl : l' = l := lay.addrInj l' l hq.1
        subst hl
        rw [hq.2.2.2]
        exact store_view_guard hwf hc emb
          (viewJust_of_curJust hfront hq.2.2.1)
          (isWrite_of_writeAt hwl) (isWrite_of_writeAt hq.2.1)
          (sameLoc_of_writeAt hq.2.1 hwl)

/-- **Pool-disjointness guard.** The unit interval of a not-yet-executed
write `w` to `l` is disjoint from every message of a pool related by
`MsgSim` (`disjointFromPool` holds). -/
theorem sim_pool_disjoint {g : ExecGraph} {emb : MoEmbedding g}
    {lay : ConcLayout} {done : EventId → Prop} {w : EventId} {l : Location}
    (hwf : WellFormedExec g) (hnd : ¬ done w) (hwl : WriteAt g w l) :
    ∀ msgs : List AtomicMsgInterval,
      PoolAll (MsgSim g emb lay done l) msgs →
      Trusted.Concurrency.disjointFromPool (emb.fromTs w) (emb.ts w) msgs =
        true
  | [], _ => rfl
  | m :: ms, h => by
    have ih := sim_pool_disjoint hwf hnd hwl ms (And.right h)
    cases (And.left h) with
    | intro w2 hw2 =>
      have hne : w2 ≠ w := fun e => hnd (e ▸ hw2.1)
      have hrk : emb.rank w ≠ emb.rank w2 := by
        cases hwf.moTotalPerLoc w2 w (isWrite_of_writeAt hw2.2.1)
            (isWrite_of_writeAt hwl) (sameLoc_of_writeAt hw2.2.1 hwl)
            hne with
        | inl hmo => exact Nat.ne_of_gt (emb.mono w2 w hmo)
        | inr hmo => exact Nat.ne_of_lt (emb.mono w w2 hmo)
      have hov : Trusted.Concurrency.intervalsOverlap (emb.fromTs w)
          (emb.ts w) m.fromTs m.toTs = false := by
        rw [hw2.2.2.1, hw2.2.2.2.1]
        exact unit_intervals_disjoint hrk
      exact band_intro (bnot_of_false hov) ih

/-! ## 12. Single-Step Admission by the Operational `ORC11` Transitions

The theorems below show that the operational transition functions return
`some (.ok _)` (neither blocked, nor faulting, nor failing closed). The
allocation lookup (`lookupLiveAllocRange`), the race detector
(`applyAtomicReadRange` / `applyAtomicWriteRange`), and pool preparation
(`prepareAtomicPool`) are explicit hypotheses: this module does not relate
`HbClock`s or `MemoryCellClocks` to the declarative graph. -/


/-- A non-`SeqCst` `applyAtomicLoadOrc11` succeeds once its layer checks
pass and the `moCur` guard holds, and it returns `sGlobalSc` unchanged. -/
theorem applyAtomicLoadOrc11_enabled {tid aid off sz msgIdx : Nat}
    {ao : OpOrdering} {s : ConcurrentState} {th : ConcThreadState}
    {alloc : Allocation} {ex1 ex2 : AllocConcExtra} {reframed : Bool}
    {pool : AtomicPoolEntry} {msg : AtomicMsgInterval}
    (hord : ao = .relaxed ∨ ao = .acquire)
    (halloc : lookupLiveAllocRange s.mem aid off sz = some alloc)
    (hrace : applyAtomicReadRange tid th.hbClocks.hbCur off sz
      (getExtra s.concExtras aid) = .ok (ex1, reframed))
    (hprep : prepareAtomicPool alloc ex1 reframed off sz = (ex2, pool))
    (hmsg : listGet? pool.msgs msgIdx = some msg)
    (hview : DenseTime.le (moViewGet th.moCur (aid, off)) msg.toTs = true) :
    applyAtomicLoadOrc11 tid ao aid off sz msgIdx s th =
      some (.ok (msg.bytes,
        setExtra s.concExtras (bumpHighWaterRange ex2 off sz msg.toTs),
        (applyLoadViewUpdate ao (aid, off) msg s.sGlobalSc th).1,
        s.sGlobalSc)) := by
  cases hord with
  | inl h =>
    subst h
    unfold Trusted.Concurrency.applyAtomicLoadOrc11
    simp only [halloc, hrace, hprep, hmsg, hview]
    rfl
  | inr h =>
    subst h
    unfold Trusted.Concurrency.applyAtomicLoadOrc11
    simp only [halloc, hrace, hprep, hmsg, hview]
    rfl

/-- A non-`SeqCst` `applyAtomicStoreOrc11` succeeds once its layer checks
pass and the timestamp, `moCur`, and pool-disjointness guards hold, and it
returns `sGlobalSc` unchanged. -/
theorem applyAtomicStoreOrc11_enabled {tid aid off sz : Nat}
    {ao : OpOrdering} {s : ConcurrentState} {th : ConcThreadState}
    {alloc : Allocation} {ex1 ex2 : AllocConcExtra} {reframed : Bool}
    {pool : AtomicPoolEntry} {fromTs toTs : DenseTime}
    {newBytes : List AllocByte}
    (hord : ao = .relaxed ∨ ao = .release)
    (hlen : Nat.beq newBytes.length sz = true)
    (halloc : lookupLiveAllocRange s.mem aid off sz = some alloc)
    (hrace : applyAtomicWriteRange tid false th.hbClocks.hbCur off sz
      (getExtra s.concExtras aid) = .ok (ex1, reframed))
    (hprep : prepareAtomicPool alloc ex1 reframed off sz = (ex2, pool))
    (hg1 : DenseTime.lt fromTs toTs = true)
    (hg2 : DenseTime.lt (moViewGet th.moCur (aid, off)) toTs = true)
    (hg3 : disjointFromPool fromTs toTs pool.msgs = true) :
    applyAtomicStoreOrc11 tid ao aid off sz fromTs toTs newBytes s th =
      some (.ok
        ((commitAtomicStoreMsg ao aid off sz fromTs toTs newBytes s.mem ex2
            pool s.sGlobalSc th).1,
         setExtra s.concExtras
           (commitAtomicStoreMsg ao aid off sz fromTs toTs newBytes s.mem
             ex2 pool s.sGlobalSc th).2.1,
         (commitAtomicStoreMsg ao aid off sz fromTs toTs newBytes s.mem ex2
            pool s.sGlobalSc th).2.2.1,
         s.sGlobalSc)) := by
  cases hord with
  | inl h =>
    subst h
    unfold Trusted.Concurrency.applyAtomicStoreOrc11
    simp only [hlen, halloc, hrace, hprep, hg1, hg2, hg3]
    rfl
  | inr h =>
    subst h
    unfold Trusted.Concurrency.applyAtomicStoreOrc11
    simp only [hlen, halloc, hrace, hprep, hg1, hg2, hg3]
    rfl

/-- A non-`SeqCst` `applyAtomicRmwOrc11` succeeds once its layer checks
pass and the `moCur`, timestamp, and pool-disjointness guards hold, and it
returns `sGlobalSc` unchanged. -/
theorem applyAtomicRmwOrc11_enabled {tid aid off sz msgIdx : Nat}
    {ao : OpOrdering} {s : ConcurrentState} {th : ConcThreadState}
    {alloc : Allocation} {ex1 ex2 : AllocConcExtra} {reframed : Bool}
    {pool : AtomicPoolEntry} {msg : AtomicMsgInterval} {toTs : DenseTime}
    {newBytes : List AllocByte}
    {computeNext : List AllocByte → Except FaultKind (List AllocByte)}
    (hsc : ao ≠ .seqCst)
    (halloc : lookupLiveAllocRange s.mem aid off sz = some alloc)
    (hrace : applyAtomicWriteRange tid true th.hbClocks.hbCur off sz
      (getExtra s.concExtras aid) = .ok (ex1, reframed))
    (hprep : prepareAtomicPool alloc ex1 reframed off sz = (ex2, pool))
    (hmsg : listGet? pool.msgs msgIdx = some msg)
    (hg1 : DenseTime.le (moViewGet th.moCur (aid, off)) msg.toTs = true)
    (hg2 : DenseTime.lt msg.toTs toTs = true)
    (hg3 : disjointFromPool msg.toTs toTs pool.msgs = true)
    (hnext : computeNext msg.bytes = .ok newBytes)
    (hlen : Nat.beq newBytes.length sz = true) :
    applyAtomicRmwOrc11 tid ao aid off sz msgIdx toTs computeNext s th =
      some (.ok (msg.bytes,
        (commitAtomicRmwMsg ao aid off sz toTs msg newBytes s.mem ex2 pool
            s.sGlobalSc th).1,
        setExtra s.concExtras
          (commitAtomicRmwMsg ao aid off sz toTs msg newBytes s.mem ex2 pool
            s.sGlobalSc th).2.1,
        (commitAtomicRmwMsg ao aid off sz toTs msg newBytes s.mem ex2 pool
            s.sGlobalSc th).2.2.1,
        s.sGlobalSc)) := by
  cases ao with
  | seqCst => exact absurd rfl hsc
  | relaxed =>
    unfold Trusted.Concurrency.applyAtomicRmwOrc11
    simp only [halloc, hrace, hprep, hmsg, hg1, hg2, hg3, hnext, hlen]
    rfl
  | acquire =>
    unfold Trusted.Concurrency.applyAtomicRmwOrc11
    simp only [halloc, hrace, hprep, hmsg, hg1, hg2, hg3, hnext, hlen]
    rfl
  | release =>
    unfold Trusted.Concurrency.applyAtomicRmwOrc11
    simp only [halloc, hrace, hprep, hmsg, hg1, hg2, hg3, hnext, hlen]
    rfl
  | acqRel =>
    unfold Trusted.Concurrency.applyAtomicRmwOrc11
    simp only [halloc, hrace, hprep, hmsg, hg1, hg2, hg3, hnext, hlen]
    rfl

/-- **Load admission.** In a state related by `ConcRc11SimRel` to an
`Orc11Consistent` graph, the atomic load `r` of thread `t` reading the
message of `w` is admitted by `applyAtomicLoadOrc11`. -/
theorem orc11_load_admitted_by_conc {g : ExecGraph} {emb : MoEmbedding g}
    {lay : ConcLayout} {done : EventId → Prop} {s : ConcurrentState}
    {t : DeclTid} {th : ConcThreadState} {r w : EventId} {l : Location}
    {tid aid off sz msgIdx : Nat} {ao : OpOrdering} {alloc : Allocation}
    {ex1 ex2 : AllocConcExtra} {reframed : Bool} {pool : AtomicPoolEntry}
    {msg : AtomicMsgInterval}
    (hcons : Orc11Consistent g) (hsim : ConcRc11SimRel g emb lay done s)
    (hth : listGet? s.threads t = some th)
    (hfront : ∀ p, done p → ThreadOf g p t → g.po p r)
    (hrf : g.rf w r) (hwl : WriteAt g w l)
    (hord : ao = .relaxed ∨ ao = .acquire)
    (haddr : lay.addrOf l = (aid, off))
    (halloc : lookupLiveAllocRange s.mem aid off sz = some alloc)
    (hrace : applyAtomicReadRange tid th.hbClocks.hbCur off sz
      (getExtra s.concExtras aid) = .ok (ex1, reframed))
    (hprep : prepareAtomicPool alloc ex1 reframed off sz = (ex2, pool))
    (hmsg : listGet? pool.msgs msgIdx = some msg)
    (hts : msg.toTs = emb.ts w) :
    applyAtomicLoadOrc11 tid ao aid off sz msgIdx s th =
      some (.ok (msg.bytes,
        setExtra s.concExtras (bumpHighWaterRange ex2 off sz msg.toTs),
        (applyLoadViewUpdate ao (aid, off) msg s.sGlobalSc th).1,
        s.sGlobalSc)) :=
  applyAtomicLoadOrc11_enabled hord halloc hrace hprep hmsg
    (by
      rw [← haddr, hts]
      exact sim_load_guard hcons.wf hcons.coherence (hsim.threads t th hth)
        hfront hrf hwl)

/-- **Store admission.** In a state related by `ConcRc11SimRel` to an
`Orc11Consistent` graph, the not-yet-executed atomic store `w` of thread `t`
is admitted by `applyAtomicStoreOrc11` at its embedded unit interval. -/
theorem orc11_store_admitted_by_conc {g : ExecGraph} {emb : MoEmbedding g}
    {lay : ConcLayout} {done : EventId → Prop} {s : ConcurrentState}
    {t : DeclTid} {th : ConcThreadState} {w : EventId} {l : Location}
    {tid aid off sz : Nat} {ao : OpOrdering} {alloc : Allocation}
    {ex1 ex2 : AllocConcExtra} {reframed : Bool} {pool : AtomicPoolEntry}
    {newBytes : List AllocByte}
    (hcons : Orc11Consistent g) (hsim : ConcRc11SimRel g emb lay done s)
    (hth : listGet? s.threads t = some th)
    (hfront : ∀ p, done p → ThreadOf g p t → g.po p w)
    (hnd : ¬ done w) (hwl : WriteAt g w l)
    (hord : ao = .relaxed ∨ ao = .release)
    (hlen : Nat.beq newBytes.length sz = true)
    (haddr : lay.addrOf l = (aid, off))
    (halloc : lookupLiveAllocRange s.mem aid off sz = some alloc)
    (hrace : applyAtomicWriteRange tid false th.hbClocks.hbCur off sz
      (getExtra s.concExtras aid) = .ok (ex1, reframed))
    (hprep : prepareAtomicPool alloc ex1 reframed off sz = (ex2, pool))
    (hpool : PoolAll (MsgSim g emb lay done l) pool.msgs) :
    applyAtomicStoreOrc11 tid ao aid off sz (emb.fromTs w) (emb.ts w)
        newBytes s th =
      some (.ok
        ((commitAtomicStoreMsg ao aid off sz (emb.fromTs w) (emb.ts w)
            newBytes s.mem ex2 pool s.sGlobalSc th).1,
         setExtra s.concExtras
           (commitAtomicStoreMsg ao aid off sz (emb.fromTs w) (emb.ts w)
             newBytes s.mem ex2 pool s.sGlobalSc th).2.1,
         (commitAtomicStoreMsg ao aid off sz (emb.fromTs w) (emb.ts w)
            newBytes s.mem ex2 pool s.sGlobalSc th).2.2.1,
         s.sGlobalSc)) :=
  applyAtomicStoreOrc11_enabled hord hlen halloc hrace hprep
    (fromTs_lt_ts emb w)
    (by
      rw [← haddr]
      exact sim_store_guard hcons.wf hcons.coherence (hsim.threads t th hth)
        hfront hwl)
    (sim_pool_disjoint hcons.wf hnd hwl pool.msgs hpool)

/-- **RMW admission.** In a state related by `ConcRc11SimRel` to an
`Orc11Consistent` graph, the not-yet-executed RMW `u` of thread `t` reading
the message of `w` is admitted by `applyAtomicRmwOrc11`, extending that
message at the embedded timestamp of `u`. -/
theorem orc11_rmw_admitted_by_conc {g : ExecGraph} {emb : MoEmbedding g}
    {lay : ConcLayout} {done : EventId → Prop} {s : ConcurrentState}
    {t : DeclTid} {th : ConcThreadState} {u w : EventId} {l : Location}
    {tid aid off sz msgIdx : Nat} {ao : OpOrdering} {alloc : Allocation}
    {ex1 ex2 : AllocConcExtra} {reframed : Bool} {pool : AtomicPoolEntry}
    {msg : AtomicMsgInterval} {newBytes : List AllocByte}
    {computeNext : List AllocByte → Except FaultKind (List AllocByte)}
    (hcons : Orc11Consistent g) (hsim : ConcRc11SimRel g emb lay done s)
    (hth : listGet? s.threads t = some th)
    (hfront : ∀ p, done p → ThreadOf g p t → g.po p u)
    (hrf : g.rf w u) (hu : isRmw g u) (hwl : WriteAt g w l)
    (hul : WriteAt g u l) (hnd : ¬ done u)
    (hsc : ao ≠ .seqCst)
    (haddr : lay.addrOf l = (aid, off))
    (halloc : lookupLiveAllocRange s.mem aid off sz = some alloc)
    (hrace : applyAtomicWriteRange tid true th.hbClocks.hbCur off sz
      (getExtra s.concExtras aid) = .ok (ex1, reframed))
    (hprep : prepareAtomicPool alloc ex1 reframed off sz = (ex2, pool))
    (hmsg : listGet? pool.msgs msgIdx = some msg)
    (hts : msg.toTs = emb.ts w)
    (hpool : PoolAll (MsgSim g emb lay done l) pool.msgs)
    (hnext : computeNext msg.bytes = .ok newBytes)
    (hlen : Nat.beq newBytes.length sz = true) :
    applyAtomicRmwOrc11 tid ao aid off sz msgIdx (emb.ts u) computeNext s
        th =
      some (.ok (msg.bytes,
        (commitAtomicRmwMsg ao aid off sz (emb.ts u) msg newBytes s.mem ex2
            pool s.sGlobalSc th).1,
        setExtra s.concExtras
          (commitAtomicRmwMsg ao aid off sz (emb.ts u) msg newBytes s.mem ex2
            pool s.sGlobalSc th).2.1,
        (commitAtomicRmwMsg ao aid off sz (emb.ts u) msg newBytes s.mem ex2
            pool s.sGlobalSc th).2.2.1,
        s.sGlobalSc)) :=
  applyAtomicRmwOrc11_enabled hsc halloc hrace hprep hmsg
    (by
      rw [← haddr, hts]
      exact sim_load_guard hcons.wf hcons.coherence (hsim.threads t th hth)
        hfront hrf hwl)
    (by rw [hts]; exact rmw_ts_guard emb hrf hu)
    (by
      rw [hts, ← rmw_fromTs_eq_source_ts emb hrf hu]
      exact sim_pool_disjoint hcons.wf hnd hul pool.msgs hpool)
    hnext hlen

/-! ## 13. State-Level Step Preservation of `ConcRc11SimRel`

The theorems below show that the successor state of each operational
transition is again related by `ConcRc11SimRel`. They assume the *steady
state* of the memory-safety layer: the extra `ex2` returned by pool
preparation carries the same allocation identifier and the same message
pools as the stored extra (no re-framing and no re-seeding). -/

private theorem nat_beq_refl : ∀ n : Nat, Nat.beq n n = true
  | 0 => rfl
  | n + 1 => nat_beq_refl n

private theorem nat_beq_false_of_ne {a b : Nat} (h : a ≠ b) :
    Nat.beq a b = false := by
  cases hb : Nat.beq a b with
  | false => rfl
  | true => exact absurd (nat_eq_of_beq hb) h

private theorem prod_ext :
    ∀ (p q : AllocAddr), p.1 = q.1 → p.2 = q.2 → p = q
  | (_, _), (_, _), h1, h2 => by
    cases h1; cases h2; rfl

private theorem listGet?_listSet {α : Type} (v : α) :
    ∀ (xs : List α) (i j : Nat) (x : α),
      listGet? (listSet xs i v) j = some x →
      (j = i ∧ x = v) ∨ (j ≠ i ∧ listGet? xs j = some x)
  | [], _, _, _, h => nomatch h
  | _ :: _, 0, 0, _, h => by
    injection h with h
    exact Or.inl (And.intro rfl h.symm)
  | _ :: _, 0, j + 1, _, h => Or.inr (And.intro (Nat.succ_ne_zero j) h)
  | _ :: _, i + 1, 0, _, h =>
    Or.inr (And.intro (fun e => Nat.succ_ne_zero i e.symm) h)
  | _ :: ys, i + 1, j + 1, x, h =>
    match listGet?_listSet v ys i j x h with
    | Or.inl hh => Or.inl (And.intro (congrArg Nat.succ hh.1) hh.2)
    | Or.inr hh => Or.inr (And.intro (fun e => hh.1 (Nat.succ.inj e)) hh.2)

private theorem filter_cons_of_true {α : Type} {p : α → Bool} {x : α}
    (xs : List α) (h : p x = true) :
    List.filter p (x :: xs) = x :: List.filter p xs := by
  have e : List.filter p (x :: xs) =
      (match p x with
       | true => x :: List.filter p xs
       | false => List.filter p xs) := rfl
  rw [e, h]

private theorem filter_cons_of_false {α : Type} {p : α → Bool} {x : α}
    (xs : List α) (h : p x = false) :
    List.filter p (x :: xs) = List.filter p xs := by
  have e : List.filter p (x :: xs) =
      (match p x with
       | true => x :: List.filter p xs
       | false => List.filter p xs) := rfl
  rw [e, h]

private theorem find?_filter_of_imp {α : Type} (q p : α → Bool)
    (h : ∀ x, q x = true → p x = true) :
    ∀ xs : List α, List.find? q (List.filter p xs) = List.find? q xs
  | [] => rfl
  | x :: xs => by
    have ih := find?_filter_of_imp q p h xs
    cases hp : p x with
    | true =>
      rw [filter_cons_of_true xs hp]
      cases hq : q x with
      | true => rw [find?_cons_of_true _ hq, find?_cons_of_true _ hq]
      | false =>
        rw [find?_cons_of_false _ hq, find?_cons_of_false _ hq]
        exact ih
    | false =>
      rw [filter_cons_of_false xs hp]
      have hq : q x = false := by
        cases hq' : q x with
        | false => rfl
        | true => exact nomatch (Eq.trans (Eq.symm hp) (h x hq'))
      rw [find?_cons_of_false _ hq]
      exact ih

private theorem find?_some_prop {α : Type} (p : α → Bool) :
    ∀ (xs : List α) (x : α), List.find? p xs = some x → p x = true
  | [], _, h => nomatch h
  | y :: ys, x, h => by
    cases hp : p y with
    | true =>
      rw [find?_cons_of_true ys hp] at h
      injection h with h
      subst h
      exact hp
    | false =>
      rw [find?_cons_of_false ys hp] at h
      exact find?_some_prop p ys x h

private theorem getExtra_setExtra_same (extras : List AllocConcExtra)
    (ex : AllocConcExtra) : getExtra (setExtra extras ex) ex.allocId = ex :=
  getExtra_cons_true ex _ ex.allocId (nat_beq_refl _)

private theorem getExtra_eq_of_find?_eq {xs ys : List AllocConcExtra}
    {aid : Nat}
    (h : List.find? (fun e => Nat.beq e.allocId aid) xs =
      List.find? (fun e => Nat.beq e.allocId aid) ys) :
    getExtra xs aid = getExtra ys aid := by
  have e1 : getExtra xs aid =
      (match List.find? (fun e => Nat.beq e.allocId aid) xs with
       | some e => e
       | none => AllocConcExtra.emptyFor aid) := rfl
  have e2 : getExtra ys aid =
      (match List.find? (fun e => Nat.beq e.allocId aid) ys with
       | some e => e
       | none => AllocConcExtra.emptyFor aid) := rfl
  rw [e1, e2, h]

private theorem getExtra_setExtra_other (extras : List AllocConcExtra)
    (ex : AllocConcExtra) (aid : Nat)
    (h : Nat.beq ex.allocId aid = false) :
    getExtra (setExtra extras ex) aid = getExtra extras aid := by
  have e0 : getExtra (setExtra extras ex) aid =
      getExtra
        (extras.filter (fun e => !Nat.beq e.allocId ex.allocId)) aid :=
    getExtra_cons_false ex _ aid h
  rw [e0]
  exact getExtra_eq_of_find?_eq
    (find?_filter_of_imp (fun e : AllocConcExtra => Nat.beq e.allocId aid)
      (fun e : AllocConcExtra => !Nat.beq e.allocId ex.allocId)
      (fun x hx => by
        have hb : Nat.beq x.allocId ex.allocId = false := by
          cases hb' : Nat.beq x.allocId ex.allocId with
          | false => rfl
          | true =>
            have e1 : x.allocId = aid := nat_eq_of_beq hx
            have e2 : x.allocId = ex.allocId := nat_eq_of_beq hb'
            have e3 : Nat.beq ex.allocId aid = true := by
              rw [← e2, e1]; exact nat_beq_refl aid
            exact nomatch (Eq.trans (Eq.symm h) e3)
        exact bnot_of_false hb)
      extras)

private theorem findPool_congr {ex ex0 : AllocConcExtra}
    (h : ex.atomicPools = ex0.atomicPools) (off sz : Nat) :
    findPool ex off sz = findPool ex0 off sz := by
  unfold Trusted.Concurrency.findPool
  rw [h]

private theorem findPool_setPool_same (ex : AllocConcExtra)
    (entry : AtomicPoolEntry) :
    findPool (setPool ex entry) entry.off entry.size = some entry :=
  find?_cons_of_true
    (p := fun p : AtomicPoolEntry =>
      Nat.beq p.off entry.off && Nat.beq p.size entry.size)
    _ (band_intro (nat_beq_refl _) (nat_beq_refl _))

private theorem findPool_setPool_other (ex : AllocConcExtra)
    (entry : AtomicPoolEntry) (off sz : Nat)
    (h : (Nat.beq entry.off off && Nat.beq entry.size sz) = false) :
    findPool (setPool ex entry) off sz = findPool ex off sz := by
  have e0 : findPool (setPool ex entry) off sz =
      List.find? (fun p : AtomicPoolEntry =>
          Nat.beq p.off off && Nat.beq p.size sz)
        (ex.atomicPools.filter (fun p =>
          !(Nat.beq p.off entry.off && Nat.beq p.size entry.size))) :=
    find?_cons_of_false
      (p := fun p : AtomicPoolEntry =>
        Nat.beq p.off off && Nat.beq p.size sz) _ h
  rw [e0]
  exact find?_filter_of_imp
    (fun p : AtomicPoolEntry => Nat.beq p.off off && Nat.beq p.size sz)
    (fun p : AtomicPoolEntry =>
      !(Nat.beq p.off entry.off && Nat.beq p.size entry.size))
    (fun x hx => by
      have hb : (Nat.beq x.off entry.off && Nat.beq x.size entry.size) =
          false := by
        cases hb' : (Nat.beq x.off entry.off &&
            Nat.beq x.size entry.size) with
        | false => rfl
        | true =>
          have e1 : x.off = off := nat_eq_of_beq (band_left hx)
          have e2 : x.size = sz := nat_eq_of_beq (band_right hx)
          have e3 : x.off = entry.off := nat_eq_of_beq (band_left hb')
          have e4 : x.size = entry.size := nat_eq_of_beq (band_right hb')
          have e5 : (Nat.beq entry.off off && Nat.beq entry.size sz) =
              true := by
            rw [← e3, ← e4, e1, e2]
            exact band_intro (nat_beq_refl _) (nat_beq_refl _)
          exact nomatch (Eq.trans (Eq.symm h) e5)
      exact bnot_of_false hb)
    ex.atomicPools

private theorem bumpHighWaterRange_fields :
    ∀ (sz : Nat) (ex : AllocConcExtra) (off : Nat) (ts : DenseTime),
      (bumpHighWaterRange ex off sz ts).atomicPools = ex.atomicPools ∧
      (bumpHighWaterRange ex off sz ts).allocId = ex.allocId
  | 0, _, _, _ => And.intro rfl rfl
  | n + 1, ex, off, ts =>
    bumpHighWaterRange_fields n
      (Trusted.Concurrency.bumpHighWaterByte ex off ts) (off + 1) ts

theorem threadSim_extend {g : ExecGraph} {emb : MoEmbedding g}
    {lay : ConcLayout} {done : EventId → Prop} {t : DeclTid}
    {th : ConcThreadState} (n : EventId)
    (h : ThreadSim g emb lay done t th) :
    ThreadSim g emb lay (Extend done n) t th :=
  ThreadSim.mk
    (sat_mono (fun w' (h : CurJust g done t w') => curJust_extend h) h.cur)
    (sat_mono (fun w' (h : AcqJust g done t w') => acqJust_extend h) h.acq)
    (sat_mono (fun w' (h : RelJust g done t w') => relJust_extend h) h.rel)

/-- `ThreadSim` depends only on the thread's `moCur`, `moAcq`, and `moRel`.
-/
theorem threadSim_of_views_eq {g : ExecGraph} {emb : MoEmbedding g}
    {lay : ConcLayout} {done : EventId → Prop} {t : DeclTid}
    {th th' : ConcThreadState} (h : ThreadSim g emb lay done t th)
    (h1 : th'.moCur = th.moCur) (h2 : th'.moAcq = th.moAcq)
    (h3 : th'.moRel = th.moRel) : ThreadSim g emb lay done t th' :=
  ThreadSim.mk (by rw [h1]; exact h.cur) (by rw [h2]; exact h.acq)
    (by rw [h3]; exact h.rel)

theorem msgSim_extend {g : ExecGraph} {emb : MoEmbedding g}
    {lay : ConcLayout} {done : EventId → Prop} {l : Location}
    {m : AtomicMsgInterval} (n : EventId)
    (h : MsgSim g emb lay done l m) :
    MsgSim g emb lay (Extend done n) l m := by
  cases h with
  | intro w hw => exact Exists.intro w (And.intro (Or.inl hw.1) hw.2)

theorem poolAll_mono {P P' : AtomicMsgInterval → Prop}
    (h : ∀ m, P m → P' m) :
    ∀ ms : List AtomicMsgInterval, PoolAll P ms → PoolAll P' ms
  | [], _ => True.intro
  | _ :: ms, hp =>
    And.intro (h _ (And.left hp)) (poolAll_mono h ms (And.right hp))

theorem poolAll_append {P : AtomicMsgInterval → Prop} :
    ∀ (ms : List AtomicMsgInterval) (m : AtomicMsgInterval),
      PoolAll P ms → P m → PoolAll P (ms ++ [m])
  | [], _, _, hm => And.intro hm True.intro
  | _ :: ms, m, hp, hm =>
    And.intro (And.left hp) (poolAll_append ms m (And.right hp) hm)

/-- Generic successor-state lemma: replacing thread `t` by a thread state
satisfying `ThreadSim` and re-establishing the pool clause yields a related
state for the extended executed set. -/
theorem concRc11SimRel_step {g : ExecGraph} {emb : MoEmbedding g}
    {lay : ConcLayout} {done : EventId → Prop} {s s' : ConcurrentState}
    {n : EventId} {t : DeclTid} {thF : ConcThreadState}
    (hsim : ConcRc11SimRel g emb lay done s)
    (hthreads : s'.threads = listSet s.threads t thF)
    (hthF : ThreadSim g emb lay (Extend done n) t thF)
    (hpools : ∀ l' pool',
      findPool (getExtra s'.concExtras (lay.addrOf l').1) (lay.addrOf l').2
        (lay.sizeOf l') = some pool' →
      PoolAll (MsgSim g emb lay (Extend done n) l') pool'.msgs) :
    ConcRc11SimRel g emb lay (Extend done n) s' :=
  ConcRc11SimRel.mk
    (fun t' th' hget => by
      rw [hthreads] at hget
      cases listGet?_listSet thF s.threads t t' th' hget with
      | inl h =>
        cases h with
        | intro h1 h2 => subst h1; subst h2; exact hthF
      | inr h => exact threadSim_extend n (hsim.threads t' th' h.2))
    hpools

/-- Pool clause after replacing the extra of `l`'s allocation by `ex'`. -/
theorem pools_after_step {g : ExecGraph} {emb : MoEmbedding g}
    {lay : ConcLayout} {done : EventId → Prop} {s : ConcurrentState}
    (n : EventId) {l : Location} {ex' : AllocConcExtra}
    (hsim : ConcRc11SimRel g emb lay done s)
    (hid : ex'.allocId = (lay.addrOf l).1)
    (hother : ∀ off' sz', off' ≠ (lay.addrOf l).2 →
      findPool ex' off' sz' =
        findPool (getExtra s.concExtras (lay.addrOf l).1) off' sz')
    (hself : ∀ pool',
      findPool ex' (lay.addrOf l).2 (lay.sizeOf l) = some pool' →
      PoolAll (MsgSim g emb lay (Extend done n) l) pool'.msgs) :
    ∀ l' pool',
      findPool (getExtra (setExtra s.concExtras ex') (lay.addrOf l').1)
        (lay.addrOf l').2 (lay.sizeOf l') = some pool' →
      PoolAll (MsgSim g emb lay (Extend done n) l') pool'.msgs := by
  intro l' pool' hp
  have hmono : ∀ l0 (ms : List AtomicMsgInterval),
      PoolAll (MsgSim g emb lay done l0) ms →
      PoolAll (MsgSim g emb lay (Extend done n) l0) ms :=
    fun l0 ms h => poolAll_mono (fun m hm => msgSim_extend n hm) ms h
  cases Nat.decEq (lay.addrOf l').1 (lay.addrOf l).1 with
  | isFalse hne =>
    have hb : Nat.beq ex'.allocId (lay.addrOf l').1 = false :=
      nat_beq_false_of_ne (fun e => hne (Eq.trans (Eq.symm e) hid))
    rw [getExtra_setExtra_other _ _ _ hb] at hp
    exact hmono l' _ (hsim.pools l' pool' hp)
  | isTrue he =>
    have e1 : getExtra (setExtra s.concExtras ex') (lay.addrOf l').1 =
        ex' := by
      rw [he, ← hid]; exact getExtra_setExtra_same _ _
    rw [e1] at hp
    cases Nat.decEq (lay.addrOf l').2 (lay.addrOf l).2 with
    | isTrue ho =>
      have hl : l' = l := lay.addrInj l' l (prod_ext _ _ he ho)
      subst hl
      exact hself pool' hp
    | isFalse ho =>
      rw [hother _ _ ho, ← he] at hp
      exact hmono l' _ (hsim.pools l' pool' hp)

/-- The pool entry produced by `appendAtomicMsg`. -/
noncomputable def appendPool (pool : AtomicPoolEntry)
    (m : AtomicMsgInterval) : AtomicPoolEntry :=
  { pool with msgs := pool.msgs ++ [m] }

/-- Pool clause after `appendAtomicMsg` appends a message satisfying
`MsgSim` to the stored pool of `l`. -/
theorem pools_after_append {g : ExecGraph} {emb : MoEmbedding g}
    {lay : ConcLayout} {done : EventId → Prop} {s : ConcurrentState}
    (n : EventId) {l : Location} {ex2 : AllocConcExtra}
    {pool : AtomicPoolEntry} {newMsg : AtomicMsgInterval} (mem : MemoryState)
    (hsim : ConcRc11SimRel g emb lay done s)
    (hex2id : ex2.allocId = (lay.addrOf l).1)
    (hex2pools : ex2.atomicPools =
      (getExtra s.concExtras (lay.addrOf l).1).atomicPools)
    (hfind : findPool (getExtra s.concExtras (lay.addrOf l).1)
      (lay.addrOf l).2 (lay.sizeOf l) = some pool)
    (hnew : MsgSim g emb lay (Extend done n) l newMsg) :
    ∀ l' pool',
      findPool (getExtra (setExtra s.concExtras
          (appendAtomicMsg (lay.addrOf l).1 (lay.addrOf l).2 (lay.sizeOf l)
            newMsg mem ex2 pool).2) (lay.addrOf l').1)
        (lay.addrOf l').2 (lay.sizeOf l') = some pool' →
      PoolAll (MsgSim g emb lay (Extend done n) l') pool'.msgs := by
  have hkey : (Nat.beq pool.off (lay.addrOf l).2 &&
      Nat.beq pool.size (lay.sizeOf l)) = true :=
    find?_some_prop
      (fun p : AtomicPoolEntry =>
        Nat.beq p.off (lay.addrOf l).2 && Nat.beq p.size (lay.sizeOf l))
      _ pool hfind
  have hoff : pool.off = (lay.addrOf l).2 := nat_eq_of_beq (band_left hkey)
  have hsz : pool.size = lay.sizeOf l := nat_eq_of_beq (band_right hkey)
  have hf := bumpHighWaterRange_fields (lay.sizeOf l)
    (setPool ex2 (appendPool pool newMsg)) (lay.addrOf l).2 newMsg.toTs
  have hcongr : ∀ off' sz',
      findPool (appendAtomicMsg (lay.addrOf l).1 (lay.addrOf l).2
          (lay.sizeOf l) newMsg mem ex2 pool).2 off' sz' =
        findPool (setPool ex2 (appendPool pool newMsg)) off' sz' :=
    fun off' sz' => findPool_congr hf.1 off' sz'
  exact pools_after_step n hsim (Eq.trans hf.2 hex2id)
    (fun off' sz' hne => by
      rw [hcongr off' sz']
      have hb : (Nat.beq (appendPool pool newMsg).off off' &&
          Nat.beq (appendPool pool newMsg).size sz') = false :=
        band_false_left (nat_beq_false_of_ne
          (fun e => hne (Eq.trans (Eq.symm e) hoff)))
      rw [findPool_setPool_other ex2 _ off' sz' hb]
      exact findPool_congr hex2pools off' sz')
    (fun pool' hp => by
      rw [hcongr, ← hoff, ← hsz] at hp
      have e : some (appendPool pool newMsg) = some pool' :=
        Eq.trans (Eq.symm (findPool_setPool_same ex2
          (appendPool pool newMsg))) hp
      injection e with e
      subst e
      exact poolAll_append pool.msgs newMsg
        (poolAll_mono (fun m hm => msgSim_extend n hm) _
          (hsim.pools l pool hfind))
        hnew)

/-- **Fence step preserves the simulation** (non-`SeqCst` fence). -/
theorem conc_fence_step_preserves_sim {g : ExecGraph} {emb : MoEmbedding g}
    {lay : ConcLayout} {done : EventId → Prop} {s s' : ConcurrentState}
    {t : DeclTid} {th th' thF : ConcThreadState} {f : EventId} {ev : Event}
    {ord : DeclOrdering} {ao : OpOrdering} {sg sg' : MoView}
    (hsim : ConcRc11SimRel g emb lay done s)
    (hth : listGet? s.threads t = some th)
    (hfront : ∀ p, done p → ThreadOf g p t → g.po p f)
    (hthr : ThreadOf g f t)
    (hfind : g.findEvent? f = some ev) (hlbl : ev.label = .fence ord)
    (hsc : ord.isSeqCst = false) (hao : ordToAtomic ord = some ao)
    (hstep : Trusted.Concurrency.applyFenceOrc11 ao sg th = .ok (th', sg'))
    (hthreads : s'.threads = listSet s.threads t thF)
    (hextras : s'.concExtras = s.concExtras)
    (hviews : thF.moCur = th'.moCur ∧ thF.moAcq = th'.moAcq ∧
      thF.moRel = th'.moRel) :
    ConcRc11SimRel g emb lay (Extend done f) s' :=
  concRc11SimRel_step hsim hthreads
    (threadSim_of_views_eq
      (fence_preserves_threadSim (hsim.threads t th hth) hfront hthr hfind
        hlbl hsc hao hstep)
      hviews.1 hviews.2.1 hviews.2.2)
    (fun l' pool' hp => by
      rw [hextras] at hp
      exact poolAll_mono (fun m hm => msgSim_extend f hm) _
        (hsim.pools l' pool' hp))

/-- **Load step preserves the simulation** (steady-state pools). -/
theorem conc_load_step_preserves_sim {g : ExecGraph} {emb : MoEmbedding g}
    {lay : ConcLayout} {done : EventId → Prop} {s s' : ConcurrentState}
    {t : DeclTid} {th thF : ConcThreadState} {r w : EventId} {l : Location}
    {msg : AtomicMsgInterval} {ao : OpOrdering} {ex2 : AllocConcExtra}
    {sg : MoView}
    (hsim : ConcRc11SimRel g emb lay done s)
    (hth : listGet? s.threads t = some th)
    (hthr : ThreadOf g r t) (hrf : g.rf w r) (hwl : WriteAt g w l)
    (hread : isAtomicRead g r)
    (hord : ao = .relaxed ∨ (ao = .acquire ∧ isAcquire g r))
    (hts : msg.toTs = emb.ts w)
    (hmv : EntriesSat (ViewEntry g emb lay (fun w' => MsgViewJust g w' w))
      msg.relMoView)
    (hex2id : ex2.allocId = (lay.addrOf l).1)
    (hex2pools : ex2.atomicPools =
      (getExtra s.concExtras (lay.addrOf l).1).atomicPools)
    (hthreads : s'.threads = listSet s.threads t thF)
    (hextras : s'.concExtras = setExtra s.concExtras
      (bumpHighWaterRange ex2 (lay.addrOf l).2 (lay.sizeOf l) msg.toTs))
    (hviews :
      thF.moCur =
        (applyLoadViewUpdate ao (lay.addrOf l) msg sg th).1.moCur ∧
      thF.moAcq =
        (applyLoadViewUpdate ao (lay.addrOf l) msg sg th).1.moAcq ∧
      thF.moRel =
        (applyLoadViewUpdate ao (lay.addrOf l) msg sg th).1.moRel) :
    ConcRc11SimRel g emb lay (Extend done r) s' := by
  have hf := bumpHighWaterRange_fields (lay.sizeOf l) ex2 (lay.addrOf l).2
    msg.toTs
  have hcongr : ∀ off' sz',
      findPool (bumpHighWaterRange ex2 (lay.addrOf l).2 (lay.sizeOf l)
          msg.toTs) off' sz' =
        findPool (getExtra s.concExtras (lay.addrOf l).1) off' sz' :=
    fun off' sz' => findPool_congr (Eq.trans hf.1 hex2pools) off' sz'
  exact concRc11SimRel_step hsim hthreads
    (threadSim_of_views_eq
      (load_preserves_threadSim (sg := sg) (hsim.threads t th hth) hthr hrf
        hwl hread hord hts hmv)
      hviews.1 hviews.2.1 hviews.2.2)
    (fun l' pool' hp => by
      rw [hextras] at hp
      exact pools_after_step r hsim (Eq.trans hf.2 hex2id)
        (fun off' sz' _ => hcongr off' sz')
        (fun pool'' hp'' => by
          rw [hcongr] at hp''
          exact poolAll_mono (fun m hm => msgSim_extend r hm) _
            (hsim.pools l pool'' hp''))
        l' pool' hp)

/-- **Store step preserves the simulation** (steady-state pools). -/
theorem conc_store_step_preserves_sim {g : ExecGraph} {emb : MoEmbedding g}
    {lay : ConcLayout} {done : EventId → Prop} {s s' : ConcurrentState}
    {t : DeclTid} {th thF : ConcThreadState} {w : EventId} {l : Location}
    {ao : OpOrdering} {ex2 : AllocConcExtra} {pool : AtomicPoolEntry}
    {newBytes : List AllocByte} {sg : MoView}
    (hsim : ConcRc11SimRel g emb lay done s)
    (hth : listGet? s.threads t = some th)
    (hfront : ∀ p, done p → ThreadOf g p t → g.po p w)
    (hthr : ThreadOf g w t) (hwl : WriteAt g w l) (haw : isAtomicWrite g w)
    (hord : ao = .relaxed ∨ (ao = .release ∧ isRelease g w))
    (hex2id : ex2.allocId = (lay.addrOf l).1)
    (hex2pools : ex2.atomicPools =
      (getExtra s.concExtras (lay.addrOf l).1).atomicPools)
    (hfind : findPool (getExtra s.concExtras (lay.addrOf l).1)
      (lay.addrOf l).2 (lay.sizeOf l) = some pool)
    (hthreads : s'.threads = listSet s.threads t thF)
    (hextras : s'.concExtras = setExtra s.concExtras
      (commitAtomicStoreMsg ao (lay.addrOf l).1 (lay.addrOf l).2
        (lay.sizeOf l) (emb.fromTs w) (emb.ts w) newBytes s.mem ex2 pool
        sg th).2.1)
    (hviews :
      thF.moCur = (commitAtomicStoreMsg ao (lay.addrOf l).1 (lay.addrOf l).2
        (lay.sizeOf l) (emb.fromTs w) (emb.ts w) newBytes s.mem ex2 pool
        sg th).2.2.1.moCur ∧
      thF.moAcq = (commitAtomicStoreMsg ao (lay.addrOf l).1 (lay.addrOf l).2
        (lay.sizeOf l) (emb.fromTs w) (emb.ts w) newBytes s.mem ex2 pool
        sg th).2.2.1.moAcq ∧
      thF.moRel = (commitAtomicStoreMsg ao (lay.addrOf l).1 (lay.addrOf l).2
        (lay.sizeOf l) (emb.fromTs w) (emb.ts w) newBytes s.mem ex2 pool
        sg th).2.2.1.moRel) :
    ConcRc11SimRel g emb lay (Extend done w) s' := by
  have hord' : ao = .relaxed ∨ ao = .release := by
    cases hord with
    | inl h => exact Or.inl h
    | inr h => exact Or.inr h.1
  rw [commitAtomicStoreMsg_eq _ _ _ _ _ _ _ _ _ _ _ _ hord'] at hextras hviews
  exact concRc11SimRel_step hsim hthreads
    (threadSim_of_views_eq
      (store_preserves_threadSim (hsim.threads t th hth) hthr hwl)
      hviews.1 hviews.2.1 hviews.2.2)
    (fun l' pool' hp => by
      rw [hextras] at hp
      exact pools_after_append w s.mem hsim hex2id hex2pools hfind
        (storeMsg_sim newBytes (hsim.threads t th hth) hfront hwl haw hord)
        l' pool' hp)

/-- The message appended to the pool by a non-`SeqCst`
`commitAtomicRmwMsg`. -/
noncomputable def rmwMsg (ao : OpOrdering) (addr : AllocAddr)
    (toTs : DenseTime) (msg : AtomicMsgInterval) (newBytes : List AllocByte)
    (th : ConcThreadState) : AtomicMsgInterval :=
  { fromTs := msg.toTs, toTs := toTs, bytes := newBytes
    relMoView := rmwRelView ao addr toTs msg th
    relHbClock :=
      Trusted.Concurrency.hbJoin msg.relHbClock
        (if (Trusted.MirAst.AtomicOrdering.beq ao .release ||
             Trusted.MirAst.AtomicOrdering.beq ao .acqRel) = true then
           (if (Trusted.MirAst.AtomicOrdering.beq ao .acquire ||
                Trusted.MirAst.AtomicOrdering.beq ao .acqRel) = true then
              Trusted.Concurrency.hbJoin th.hbClocks.hbCur msg.relHbClock
            else th.hbClocks.hbCur)
         else th.hbClocks.hbFenceRel)
    sRel :=
      moViewJoin msg.sRel
        (if (Trusted.MirAst.AtomicOrdering.beq ao .release ||
             Trusted.MirAst.AtomicOrdering.beq ao .acqRel) = true then
           (if (Trusted.MirAst.AtomicOrdering.beq ao .acquire ||
                Trusted.MirAst.AtomicOrdering.beq ao .acqRel) = true then
              moViewJoin th.sHbCur msg.sRel
            else th.sHbCur)
         else th.sHbRel) }

/-- A non-`SeqCst` `commitAtomicRmwMsg` appends `rmwMsg` to the pool. -/
theorem commitAtomicRmwMsg_extra (ao : OpOrdering) (aid off sz : Nat)
    (toTs : DenseTime) (msg : AtomicMsgInterval) (newBytes : List AllocByte)
    (mem : MemoryState) (ex : AllocConcExtra) (pool : AtomicPoolEntry)
    (sg : MoView) (th : ConcThreadState) (hsc : ao ≠ .seqCst) :
    (commitAtomicRmwMsg ao aid off sz toTs msg newBytes mem ex pool sg
        th).2.1 =
      (appendAtomicMsg aid off sz
        (rmwMsg ao (aid, off) toTs msg newBytes th) mem ex pool).2 := by
  cases ao with
  | seqCst => exact absurd rfl hsc
  | relaxed => rfl
  | acquire => rfl
  | release => rfl
  | acqRel => rfl

/-- **RMW step preserves the simulation** (non-`SeqCst` RMW, steady-state
pools). -/
theorem conc_rmw_step_preserves_sim {g : ExecGraph} {emb : MoEmbedding g}
    {lay : ConcLayout} {done : EventId → Prop} {s s' : ConcurrentState}
    {t : DeclTid} {th thF : ConcThreadState} {u w : EventId} {l : Location}
    {msg : AtomicMsgInterval} {ao : OpOrdering} {ex2 : AllocConcExtra}
    {pool : AtomicPoolEntry} {newBytes : List AllocByte} {sg : MoView}
    (hsim : ConcRc11SimRel g emb lay done s)
    (hth : listGet? s.threads t = some th)
    (hfront : ∀ p, done p → ThreadOf g p t → g.po p u)
    (hthr : ThreadOf g u t) (hrf : g.rf w u) (hu : isRmw g u)
    (hul : WriteAt g u l) (hread : isAtomicRead g u)
    (haw : isAtomicWrite g u) (hsc : ao ≠ .seqCst)
    (hacq : (Trusted.MirAst.AtomicOrdering.beq ao .acquire ||
        Trusted.MirAst.AtomicOrdering.beq ao .acqRel) = true →
      isAcquire g u)
    (hrel : (Trusted.MirAst.AtomicOrdering.beq ao .release ||
        Trusted.MirAst.AtomicOrdering.beq ao .acqRel) = true →
      isRelease g u)
    (hts : msg.toTs = emb.ts w)
    (hmv : EntriesSat (ViewEntry g emb lay (fun w' => MsgViewJust g w' w))
      msg.relMoView)
    (hex2id : ex2.allocId = (lay.addrOf l).1)
    (hex2pools : ex2.atomicPools =
      (getExtra s.concExtras (lay.addrOf l).1).atomicPools)
    (hfind : findPool (getExtra s.concExtras (lay.addrOf l).1)
      (lay.addrOf l).2 (lay.sizeOf l) = some pool)
    (hthreads : s'.threads = listSet s.threads t thF)
    (hextras : s'.concExtras = setExtra s.concExtras
      (commitAtomicRmwMsg ao (lay.addrOf l).1 (lay.addrOf l).2
        (lay.sizeOf l) (emb.ts u) msg newBytes s.mem ex2 pool sg th).2.1)
    (hviews :
      thF.moCur = (commitAtomicRmwMsg ao (lay.addrOf l).1 (lay.addrOf l).2
        (lay.sizeOf l) (emb.ts u) msg newBytes s.mem ex2 pool sg
        th).2.2.1.moCur ∧
      thF.moAcq = (commitAtomicRmwMsg ao (lay.addrOf l).1 (lay.addrOf l).2
        (lay.sizeOf l) (emb.ts u) msg newBytes s.mem ex2 pool sg
        th).2.2.1.moAcq ∧
      thF.moRel = (commitAtomicRmwMsg ao (lay.addrOf l).1 (lay.addrOf l).2
        (lay.sizeOf l) (emb.ts u) msg newBytes s.mem ex2 pool sg
        th).2.2.1.moRel) :
    ConcRc11SimRel g emb lay (Extend done u) s' := by
  have hv := rmw_views_sim (hsim.threads t th hth) hfront hthr hrf hu hul
    hread haw hacq hrel hmv
  have hc := commitAtomicRmwMsg_views ao (lay.addrOf l).1 (lay.addrOf l).2
    (lay.sizeOf l) (emb.ts u) msg newBytes s.mem ex2 pool sg th hsc
  have hthF : ThreadSim g emb lay (Extend done u) t thF :=
    ThreadSim.mk (by rw [hviews.1, hc.1]; exact hv.1)
      (by rw [hviews.2.1, hc.2.1]; exact hv.2.1)
      (by rw [hviews.2.2, hc.2.2]; exact hv.2.2.1)
  have hnew : MsgSim g emb lay (Extend done u) l
      (rmwMsg ao ((lay.addrOf l).1, (lay.addrOf l).2) (emb.ts u) msg newBytes
        th) :=
    Exists.intro u (And.intro (Or.inr rfl) (And.intro hul
      (And.intro
        (Eq.trans hts (Eq.symm (rmw_fromTs_eq_source_ts emb hrf hu)))
        (And.intro rfl hv.2.2.2))))
  exact concRc11SimRel_step hsim hthreads hthF
    (fun l' pool' hp => by
      rw [hextras,
        commitAtomicRmwMsg_extra _ _ _ _ _ _ _ _ _ _ _ _ hsc] at hp
      exact pools_after_append u s.mem hsim hex2id hex2pools hfind hnew
        l' pool' hp)

/-- **Steady-state pool preparation.** Without re-framing, and when the
pool of the accessed word already exists, `prepareAtomicPool` returns the
extra unchanged together with that pool. -/
theorem prepareAtomicPool_steady {alloc : Allocation} {ex1 : AllocConcExtra}
    {off sz : Nat} {pool : AtomicPoolEntry}
    (hfind : findPool ex1 off sz = some pool) :
    prepareAtomicPool alloc ex1 false off sz = (ex1, pool) := by
  have e0 : prepareAtomicPool alloc ex1 false off sz =
      Trusted.Concurrency.ensureSeededPool alloc ex1 off sz := rfl
  rw [e0]
  unfold Trusted.Concurrency.ensureSeededPool
  rw [hfind]

/-- **View-stable step preserves the simulation.** A step of thread `t`
executing event `n` that leaves `moCur`, `moAcq`, and `moRel` unchanged and
only keeps or drops message pools (as non-atomic accesses do) preserves
`ConcRc11SimRel`. -/
theorem conc_view_stable_step_preserves_sim {g : ExecGraph}
    {emb : MoEmbedding g} {lay : ConcLayout} {done : EventId → Prop}
    {s s' : ConcurrentState} (n : EventId) {t : DeclTid}
    {th thF : ConcThreadState}
    (hsim : ConcRc11SimRel g emb lay done s)
    (hth : listGet? s.threads t = some th)
    (hthreads : s'.threads = listSet s.threads t thF)
    (hviews : thF.moCur = th.moCur ∧ thF.moAcq = th.moAcq ∧
      thF.moRel = th.moRel)
    (hpools : ∀ l' pool',
      findPool (getExtra s'.concExtras (lay.addrOf l').1) (lay.addrOf l').2
        (lay.sizeOf l') = some pool' →
      ∃ pool0,
        findPool (getExtra s.concExtras (lay.addrOf l').1) (lay.addrOf l').2
          (lay.sizeOf l') = some pool0 ∧
        pool'.msgs = pool0.msgs) :
    ConcRc11SimRel g emb lay (Extend done n) s' :=
  concRc11SimRel_step hsim hthreads
    (threadSim_extend n
      (threadSim_of_views_eq (hsim.threads t th hth) hviews.1 hviews.2.1
        hviews.2.2))
    (fun l' pool' hp => by
      cases hpools l' pool' hp with
      | intro pool0 h0 =>
        rw [h0.2]
        exact poolAll_mono (fun m hm => msgSim_extend n hm) _
          (hsim.pools l' pool0 h0.1))

/-! ## 14. Steady-State Facts of the Race-Detector Layer

The race-detector range checks only update per-byte cell clocks. When they
succeed without re-framing and the accessed word already has a pool, the
steady-state hypotheses of the step-preservation theorems hold. -/

private theorem natLoop_inv {α : Type} (P : α → Prop)
    (f : Nat → α → Except FaultKind α)
    (hf : ∀ b st st', f b st = .ok st' → P st → P st') :
    ∀ (n off : Nat) (st st' : α),
      Trusted.Concurrency.natLoop f off n st = .ok st' → P st → P st'
  | 0, _, _, _, h, hp => by
    injection h with h
    subst h
    exact hp
  | n + 1, off, st, st', h, hp => by
    have e : Trusted.Concurrency.natLoop f off (n + 1) st =
        (match f off st with
         | .error k => .error k
         | .ok st1 => Trusted.Concurrency.natLoop f (off + 1) n st1) := rfl
    rw [e] at h
    cases hfo : f off st with
    | error k => rw [hfo] at h; nomatch h
    | ok st1 =>
      rw [hfo] at h
      exact natLoop_inv P f hf n (off + 1) st1 st' h (hf off st st1 hfo hp)

/-- A successful atomic write/RMW race check leaves the message pools and
the allocation identifier of the extra unchanged. -/
theorem applyAtomicWriteRange_fields {tid : Nat} {isRmw : Bool}
    {hbCur : Trusted.Concurrency.HbClock} {off sz : Nat}
    {ex ex1 : AllocConcExtra} {reframed : Bool}
    (h : applyAtomicWriteRange tid isRmw hbCur off sz ex =
      .ok (ex1, reframed)) :
    ex1.atomicPools = ex.atomicPools ∧ ex1.allocId = ex.allocId := by
  unfold Trusted.Concurrency.applyAtomicWriteRange at h
  exact natLoop_inv
    (fun st : AllocConcExtra × Bool =>
      st.1.atomicPools = ex.atomicPools ∧ st.1.allocId = ex.allocId)
    _
    (fun b st st' hstep hp => by
      cases st with
      | mk ex0 fl =>
        dsimp only at hstep
        cases hc1 : (!Trusted.Concurrency.hbPairLe
            (Trusted.Concurrency.getCellClock ex0 b).naWrite hbCur ||
            !Trusted.Concurrency.hbLe
              (Trusted.Concurrency.getCellClock ex0 b).naRead hbCur) with
        | true => rw [hc1] at hstep; nomatch hstep
        | false =>
          rw [hc1] at hstep
          cases hops : (Trusted.Concurrency.getCellClock ex0 b).atomicOps with
          | none =>
            rw [hops] at hstep
            injection hstep with hstep
            subst hstep
            exact hp
          | some ao =>
            rw [hops] at hstep
            dsimp only at hstep
            cases hsf : Trusted.Concurrency.sameAtomicFrame ao off sz with
            | true =>
              rw [hsf] at hstep
              injection hstep with hstep
              subst hstep
              exact hp
            | false =>
              rw [hsf] at hstep
              cases hle : (Trusted.Concurrency.hbLe ao.writeVec hbCur &&
                  Trusted.Concurrency.hbLe ao.readVec hbCur) with
              | true =>
                rw [hle] at hstep
                injection hstep with hstep
                subst hstep
                exact hp
              | false => rw [hle] at hstep; nomatch hstep)
    sz off (ex, false) (ex1, reframed) h (And.intro rfl rfl)

/-- A successful atomic read race check leaves the message pools and the
allocation identifier of the extra unchanged. -/
theorem applyAtomicReadRange_fields {tid : Nat}
    {hbCur : Trusted.Concurrency.HbClock} {off sz : Nat}
    {ex ex1 : AllocConcExtra} {reframed : Bool}
    (h : applyAtomicReadRange tid hbCur off sz ex = .ok (ex1, reframed)) :
    ex1.atomicPools = ex.atomicPools ∧ ex1.allocId = ex.allocId := by
  unfold Trusted.Concurrency.applyAtomicReadRange at h
  exact natLoop_inv
    (fun st : AllocConcExtra × Bool =>
      st.1.atomicPools = ex.atomicPools ∧ st.1.allocId = ex.allocId)
    _
    (fun b st st' hstep hp => by
      cases st with
      | mk ex0 fl =>
        dsimp only at hstep
        cases hc1 : (!Trusted.Concurrency.hbPairLe
            (Trusted.Concurrency.getCellClock ex0 b).naWrite hbCur) with
        | true => rw [hc1] at hstep; nomatch hstep
        | false =>
          rw [hc1] at hstep
          cases hops : (Trusted.Concurrency.getCellClock ex0 b).atomicOps with
          | none =>
            rw [hops] at hstep
            injection hstep with hstep
            subst hstep
            exact hp
          | some ao =>
            rw [hops] at hstep
            dsimp only at hstep
            cases hsf : Trusted.Concurrency.sameAtomicFrame ao off sz with
            | true =>
              rw [hsf] at hstep
              injection hstep with hstep
              subst hstep
              exact hp
            | false =>
              rw [hsf] at hstep
              cases hle : (Trusted.Concurrency.hbLe ao.writeVec hbCur &&
                  Trusted.Concurrency.hbLe ao.readVec hbCur) with
              | true =>
                rw [hle] at hstep
                injection hstep with hstep
                subst hstep
                exact hp
              | false =>
                rw [hle] at hstep
                cases hw : Trusted.Concurrency.hbLe ao.writeVec hbCur with
                | true =>
                  rw [hw] at hstep
                  injection hstep with hstep
                  subst hstep
                  exact hp
                | false => rw [hw] at hstep; nomatch hstep)
    sz off (ex, false) (ex1, reframed) h (And.intro rfl rfl)

/-- `getExtra` returns an extra carrying the requested allocation
identifier. -/
theorem getExtra_allocId :
    ∀ (extras : List AllocConcExtra) (aid : Nat),
      (getExtra extras aid).allocId = aid
  | [], _ => rfl
  | x :: xs, aid => by
    have ih := getExtra_allocId xs aid
    cases h : Nat.beq x.allocId aid with
    | true => rw [getExtra_cons_true _ _ _ h]; exact nat_eq_of_beq h
    | false => rw [getExtra_cons_false _ _ _ h]; exact ih

/-- **Steady state after an atomic write/RMW race check.** If the check
succeeds without re-framing and the accessed word already has a stored pool,
then pool preparation returns that pool and the hypotheses `hprep`,
`hex2id`, and `hex2pools` of the store and RMW step theorems hold with
`ex2 := ex1`. -/
theorem steady_after_write_race {s : ConcurrentState} {tid : Nat}
    {isRmw : Bool} {hbCur : Trusted.Concurrency.HbClock} {aid off sz : Nat}
    (alloc : Allocation) {ex1 : AllocConcExtra} {pool : AtomicPoolEntry}
    (hrace : applyAtomicWriteRange tid isRmw hbCur off sz
      (getExtra s.concExtras aid) = .ok (ex1, false))
    (hfind : findPool (getExtra s.concExtras aid) off sz = some pool) :
    prepareAtomicPool alloc ex1 false off sz = (ex1, pool) ∧
    ex1.allocId = aid ∧
    ex1.atomicPools = (getExtra s.concExtras aid).atomicPools := by
  have hf := applyAtomicWriteRange_fields hrace
  exact And.intro
    (prepareAtomicPool_steady
      (Eq.trans (findPool_congr hf.1 off sz) hfind))
    (And.intro (Eq.trans hf.2 (getExtra_allocId _ _)) hf.1)

/-- **Steady state after an atomic read race check.** The load analogue of
`steady_after_write_race`. -/
theorem steady_after_read_race {s : ConcurrentState} {tid : Nat}
    {hbCur : Trusted.Concurrency.HbClock} {aid off sz : Nat}
    (alloc : Allocation) {ex1 : AllocConcExtra} {pool : AtomicPoolEntry}
    (hrace : applyAtomicReadRange tid hbCur off sz
      (getExtra s.concExtras aid) = .ok (ex1, false))
    (hfind : findPool (getExtra s.concExtras aid) off sz = some pool) :
    prepareAtomicPool alloc ex1 false off sz = (ex1, pool) ∧
    ex1.allocId = aid ∧
    ex1.atomicPools = (getExtra s.concExtras aid).atomicPools := by
  have hf := applyAtomicReadRange_fields hrace
  exact And.intro
    (prepareAtomicPool_steady
      (Eq.trans (findPool_congr hf.1 off sz) hfind))
    (And.intro (Eq.trans hf.2 (getExtra_allocId _ _)) hf.1)

/-! ## 15. Forward-Simulation Step Diagrams

Each theorem combines admission and preservation for one event kind: in a
related state, the operational transition function succeeds and the
canonical successor state is related for the extended executed set. The
remaining layer hypotheses are the allocation lookup, a successful race
check without re-framing, and the existence of the accessed word's pool. -/

theorem poolAll_get {P : AtomicMsgInterval → Prop} :
    ∀ (ms : List AtomicMsgInterval) (i : Nat) (m : AtomicMsgInterval),
      PoolAll P ms → listGet? ms i = some m → P m
  | [], _, _, _, h => nomatch h
  | _ :: _, 0, _, hp, h => by
    injection h with h
    subst h
    exact And.left hp
  | _ :: xs, i + 1, m, hp, h => poolAll_get xs i m (And.right hp) h

/-- A pool message whose `toTs` is the embedded timestamp of `w` is the
message of `w`, so its release view is justified for `w`. -/
theorem msgSim_view_of_ts {g : ExecGraph} {emb : MoEmbedding g}
    {lay : ConcLayout} {done : EventId → Prop} {l : Location}
    {m : AtomicMsgInterval} {w : EventId} (hwf : WellFormedExec g)
    (hm : MsgSim g emb lay done l m) (hwl : WriteAt g w l)
    (hts : m.toTs = emb.ts w) :
    EntriesSat (ViewEntry g emb lay (fun w' => MsgViewJust g w' w))
      m.relMoView := by
  cases hm with
  | intro w2 h2 =>
    cases Nat.decEq w2 w with
    | isTrue he => subst he; exact h2.2.2.2.2
    | isFalse hne =>
      have heq : emb.ts w2 = emb.ts w := Eq.trans (Eq.symm h2.2.2.2.1) hts
      cases hwf.moTotalPerLoc w2 w (isWrite_of_writeAt h2.2.1)
          (isWrite_of_writeAt hwl) (sameLoc_of_writeAt h2.2.1 hwl) hne with
      | inl hmo =>
        have hlt := mo_ts_lt emb hmo
        rw [heq] at hlt
        exact nomatch (Eq.trans (Eq.symm hlt)
          (rankTs_not_lt (Nat.le_refl _)))
      | inr hmo =>
        have hlt := mo_ts_lt emb hmo
        rw [heq] at hlt
        exact nomatch (Eq.trans (Eq.symm hlt)
          (rankTs_not_lt (Nat.le_refl _)))

/-- **Fence step diagram.** -/
theorem orc11_fence_step_simulated {g : ExecGraph} {emb : MoEmbedding g}
    {lay : ConcLayout} {done : EventId → Prop} {s : ConcurrentState}
    {t : DeclTid} {th : ConcThreadState} {f : EventId} {ev : Event}
    {ord : DeclOrdering} {ao : OpOrdering}
    (hsim : ConcRc11SimRel g emb lay done s)
    (hth : listGet? s.threads t = some th)
    (hfront : ∀ p, done p → ThreadOf g p t → g.po p f)
    (hthr : ThreadOf g f t)
    (hfind : g.findEvent? f = some ev) (hlbl : ev.label = .fence ord)
    (hv : (EventLabel.fence ord).validOrdering = true)
    (hsc : ord.isSeqCst = false) (hao : ordToAtomic ord = some ao) :
    ∃ th', Trusted.Concurrency.applyFenceOrc11 ao s.sGlobalSc th =
        .ok (th', s.sGlobalSc) ∧
      ConcRc11SimRel g emb lay (Extend done f)
        { s with threads := listSet s.threads t th' } := by
  cases orc11_fence_admitted_by_conc ord ao s.sGlobalSc th hv hsc hao with
  | intro th' hstep =>
    exact Exists.intro th' (And.intro hstep
      (conc_fence_step_preserves_sim hsim hth hfront hthr hfind hlbl hsc hao
        hstep rfl rfl (And.intro rfl (And.intro rfl rfl))))

/-- **Load step diagram.** -/
theorem orc11_load_step_simulated {g : ExecGraph} {emb : MoEmbedding g}
    {lay : ConcLayout} {done : EventId → Prop} {s : ConcurrentState}
    {t : DeclTid} {th : ConcThreadState} {r w : EventId} {l : Location}
    {tid msgIdx : Nat} {ao : OpOrdering} {alloc : Allocation}
    {ex1 : AllocConcExtra} {pool : AtomicPoolEntry}
    {msg : AtomicMsgInterval}
    (hcons : Orc11Consistent g) (hsim : ConcRc11SimRel g emb lay done s)
    (hth : listGet? s.threads t = some th)
    (hfront : ∀ p, done p → ThreadOf g p t → g.po p r)
    (hthr : ThreadOf g r t) (hrf : g.rf w r) (hwl : WriteAt g w l)
    (hread : isAtomicRead g r)
    (hord : ao = .relaxed ∨ (ao = .acquire ∧ isAcquire g r))
    (halloc : lookupLiveAllocRange s.mem (lay.addrOf l).1 (lay.addrOf l).2
      (lay.sizeOf l) = some alloc)
    (hrace : applyAtomicReadRange tid th.hbClocks.hbCur (lay.addrOf l).2
      (lay.sizeOf l) (getExtra s.concExtras (lay.addrOf l).1) =
        .ok (ex1, false))
    (hfind : findPool (getExtra s.concExtras (lay.addrOf l).1)
      (lay.addrOf l).2 (lay.sizeOf l) = some pool)
    (hmsg : listGet? pool.msgs msgIdx = some msg)
    (hts : msg.toTs = emb.ts w) :
    ∃ extras' th',
      applyAtomicLoadOrc11 tid ao (lay.addrOf l).1 (lay.addrOf l).2
          (lay.sizeOf l) msgIdx s th =
        some (.ok (msg.bytes, extras', th', s.sGlobalSc)) ∧
      ConcRc11SimRel g emb lay (Extend done r)
        { s with concExtras := extras'
                 threads := listSet s.threads t th' } := by
  have hst := steady_after_read_race alloc hrace hfind
  have hord' : ao = .relaxed ∨ ao = .acquire := by
    cases hord with
    | inl h => exact Or.inl h
    | inr h => exact Or.inr h.1
  have hmv := msgSim_view_of_ts hcons.wf
    (poolAll_get _ _ _ (hsim.pools l pool hfind) hmsg) hwl hts
  exact Exists.intro _ (Exists.intro _ (And.intro
    (orc11_load_admitted_by_conc hcons hsim hth hfront hrf hwl hord' rfl
      halloc hrace hst.1 hmsg hts)
    (conc_load_step_preserves_sim (sg := s.sGlobalSc) hsim hth hthr hrf hwl
      hread hord hts hmv hst.2.1 hst.2.2 rfl rfl
      (And.intro rfl (And.intro rfl rfl)))))

/-- **Store step diagram.** -/
theorem orc11_store_step_simulated {g : ExecGraph} {emb : MoEmbedding g}
    {lay : ConcLayout} {done : EventId → Prop} {s : ConcurrentState}
    {t : DeclTid} {th : ConcThreadState} {w : EventId} {l : Location}
    {tid : Nat} {ao : OpOrdering} {alloc : Allocation}
    {ex1 : AllocConcExtra} {pool : AtomicPoolEntry}
    {newBytes : List AllocByte}
    (hcons : Orc11Consistent g) (hsim : ConcRc11SimRel g emb lay done s)
    (hth : listGet? s.threads t = some th)
    (hfront : ∀ p, done p → ThreadOf g p t → g.po p w)
    (hnd : ¬ done w) (hthr : ThreadOf g w t) (hwl : WriteAt g w l)
    (haw : isAtomicWrite g w)
    (hord : ao = .relaxed ∨ (ao = .release ∧ isRelease g w))
    (hlen : Nat.beq newBytes.length (lay.sizeOf l) = true)
    (halloc : lookupLiveAllocRange s.mem (lay.addrOf l).1 (lay.addrOf l).2
      (lay.sizeOf l) = some alloc)
    (hrace : applyAtomicWriteRange tid false th.hbClocks.hbCur
      (lay.addrOf l).2 (lay.sizeOf l)
      (getExtra s.concExtras (lay.addrOf l).1) = .ok (ex1, false))
    (hfind : findPool (getExtra s.concExtras (lay.addrOf l).1)
      (lay.addrOf l).2 (lay.sizeOf l) = some pool) :
    ∃ mem' extras' th',
      applyAtomicStoreOrc11 tid ao (lay.addrOf l).1 (lay.addrOf l).2
          (lay.sizeOf l) (emb.fromTs w) (emb.ts w) newBytes s th =
        some (.ok (mem', extras', th', s.sGlobalSc)) ∧
      ConcRc11SimRel g emb lay (Extend done w)
        { s with mem := mem', concExtras := extras'
                 threads := listSet s.threads t th' } := by
  have hst := steady_after_write_race alloc hrace hfind
  have hord' : ao = .relaxed ∨ ao = .release := by
    cases hord with
    | inl h => exact Or.inl h
    | inr h => exact Or.inr h.1
  exact Exists.intro _ (Exists.intro _ (Exists.intro _ (And.intro
    (orc11_store_admitted_by_conc hcons hsim hth hfront hnd hwl hord' hlen
      rfl halloc hrace hst.1 (hsim.pools l pool hfind))
    (conc_store_step_preserves_sim (sg := s.sGlobalSc) hsim hth hfront hthr
      hwl haw hord hst.2.1 hst.2.2 hfind rfl rfl
      (And.intro rfl (And.intro rfl rfl))))))

/-- **RMW step diagram.** -/
theorem orc11_rmw_step_simulated {g : ExecGraph} {emb : MoEmbedding g}
    {lay : ConcLayout} {done : EventId → Prop} {s : ConcurrentState}
    {t : DeclTid} {th : ConcThreadState} {u w : EventId} {l : Location}
    {tid msgIdx : Nat} {ao : OpOrdering} {alloc : Allocation}
    {ex1 : AllocConcExtra} {pool : AtomicPoolEntry}
    {msg : AtomicMsgInterval} {newBytes : List AllocByte}
    {computeNext : List AllocByte → Except FaultKind (List AllocByte)}
    (hcons : Orc11Consistent g) (hsim : ConcRc11SimRel g emb lay done s)
    (hth : listGet? s.threads t = some th)
    (hfront : ∀ p, done p → ThreadOf g p t → g.po p u)
    (hnd : ¬ done u) (hthr : ThreadOf g u t) (hrf : g.rf w u)
    (hu : isRmw g u) (hwl : WriteAt g w l) (hul : WriteAt g u l)
    (hread : isAtomicRead g u) (haw : isAtomicWrite g u)
    (hsc : ao ≠ .seqCst)
    (hacq : (Trusted.MirAst.AtomicOrdering.beq ao .acquire ||
        Trusted.MirAst.AtomicOrdering.beq ao .acqRel) = true →
      isAcquire g u)
    (hrel : (Trusted.MirAst.AtomicOrdering.beq ao .release ||
        Trusted.MirAst.AtomicOrdering.beq ao .acqRel) = true →
      isRelease g u)
    (halloc : lookupLiveAllocRange s.mem (lay.addrOf l).1 (lay.addrOf l).2
      (lay.sizeOf l) = some alloc)
    (hrace : applyAtomicWriteRange tid true th.hbClocks.hbCur
      (lay.addrOf l).2 (lay.sizeOf l)
      (getExtra s.concExtras (lay.addrOf l).1) = .ok (ex1, false))
    (hfind : findPool (getExtra s.concExtras (lay.addrOf l).1)
      (lay.addrOf l).2 (lay.sizeOf l) = some pool)
    (hmsg : listGet? pool.msgs msgIdx = some msg)
    (hts : msg.toTs = emb.ts w)
    (hnext : computeNext msg.bytes = .ok newBytes)
    (hlen : Nat.beq newBytes.length (lay.sizeOf l) = true) :
    ∃ mem' extras' th',
      applyAtomicRmwOrc11 tid ao (lay.addrOf l).1 (lay.addrOf l).2
          (lay.sizeOf l) msgIdx (emb.ts u) computeNext s th =
        some (.ok (msg.bytes, mem', extras', th', s.sGlobalSc)) ∧
      ConcRc11SimRel g emb lay (Extend done u)
        { s with mem := mem', concExtras := extras'
                 threads := listSet s.threads t th' } := by
  have hst := steady_after_write_race alloc hrace hfind
  have hmv := msgSim_view_of_ts hcons.wf
    (poolAll_get _ _ _ (hsim.pools l pool hfind) hmsg) hwl hts
  exact Exists.intro _ (Exists.intro _ (Exists.intro _ (And.intro
    (orc11_rmw_admitted_by_conc hcons hsim hth hfront hrf hu hwl hul hnd hsc
      rfl halloc hrace hst.1 hmsg hts (hsim.pools l pool hfind) hnext hlen)
    (conc_rmw_step_preserves_sim (sg := s.sGlobalSc) hsim hth hfront hthr
      hrf hu hul hread haw hsc hacq hrel hts hmv hst.2.1 hst.2.2 hfind rfl
      rfl (And.intro rfl (And.intro rfl rfl))))))

/-! ## 16. Executed-Set Closure and the Thread Frontier

The step diagrams take the thread frontier `hfront` as a hypothesis. It
follows from `po`-prefix closure of the executed set, which a schedule
maintains when it only runs events whose `po`-predecessors have run. -/

/-- The executed set `done` is closed under `po`-predecessors. -/
def PoClosed (g : ExecGraph) (done : EventId → Prop) : Prop :=
  ∀ a b, g.po a b → done b → done a

/-- Event `e` may run next: it is a thread event that has not run, all of
its `po`-predecessors have run, and every write it reads has run or is an
`init` write (`init` writes are not executed by any thread). -/
structure Enabled (g : ExecGraph) (done : EventId → Prop) (e : EventId) :
    Prop where
  isThread : ∃ t, ThreadOf g e t
  fresh : ¬ done e
  poDone : ∀ p, g.po p e → done p
  rfDone : ∀ w, g.rf w e → done w ∨ isInit g w

/-- The empty executed set is `po`-prefix closed. -/
theorem poClosed_empty (g : ExecGraph) : PoClosed g (fun _ => False) :=
  fun _ _ _ h => h

/-- Running an event whose `po`-predecessors have run preserves closure. -/
theorem poClosed_extend {g : ExecGraph} {done : EventId → Prop}
    {e : EventId} (hc : PoClosed g done) (hpo : ∀ p, g.po p e → done p) :
    PoClosed g (Extend done e) :=
  fun a b hab hb =>
    match hb with
    | Or.inl hd => Or.inl (hc a b hab hd)
    | Or.inr heq => Or.inl (hpo a (heq ▸ hab))

/-- **Thread frontier.** If `done` is `po`-prefix closed and `e` has not run,
every executed event of `e`'s thread is `po`-before `e`. This discharges the
`hfront` hypothesis of the step diagrams. -/
theorem front_of_poClosed {g : ExecGraph} {done : EventId → Prop}
    {e : EventId} {t : DeclTid} (hwf : WellFormedExec g)
    (hc : PoClosed g done) (hnd : ¬ done e) (hthr : ThreadOf g e t) :
    ∀ p, done p → ThreadOf g p t → g.po p e :=
  fun p hp hpt =>
    match hpt, hthr with
    | Exists.intro ev1 h1, Exists.intro ev2 h2 =>
      have hne : p ≠ e := fun heq => hnd (heq ▸ hp)
      match hwf.poTotalPerThread p e ev1 ev2 t h1.1 h2.1 h1.2 h2.2 hne with
      | Or.inl h => h
      | Or.inr h => absurd (hc e p h hp) hnd

/-! ## 17. Event Shape Facts from Well-Formedness -/

private theorem valid_of_findEventInList :
    ∀ (es : List Event) (e : EventId) (ev : Event),
      allEventsValid es → findEventInList es e = some ev →
      ev.label.validOrdering = true ∧
        (ev.label.isInit = true ↔ ev.tid = none)
  | [], _, _, _, h => nomatch h
  | x :: xs, e, ev, hv, h => by
    have hv' : x.label.validOrdering = true ∧
        (x.label.isInit = true ↔ x.tid = none) ∧ allEventsValid xs := hv
    cases hb : Nat.beq x.id e with
    | true =>
      have e1 : findEventInList (x :: xs) e =
          (if Nat.beq x.id e then some x else findEventInList xs e) := rfl
      rw [e1, hb] at h
      have h' : some x = some ev := h
      injection h' with h'
      subst h'
      exact And.intro hv'.1 hv'.2.1
    | false =>
      have e1 : findEventInList (x :: xs) e =
          (if Nat.beq x.id e then some x else findEventInList xs e) := rfl
      rw [e1, hb] at h
      have h' : findEventInList xs e = some ev := h
      exact valid_of_findEventInList xs e ev hv'.2.2 h'

/-- Every event of a well-formed graph carries a valid ordering. -/
theorem validOrdering_of_wf {g : ExecGraph} {e : EventId} {ev : Event}
    (hwf : WellFormedExec g) (hfind : g.findEvent? e = some ev) :
    ev.label.validOrdering = true :=
  (valid_of_findEventInList g.events e ev hwf.eventsValid hfind).1

/-- An event executed by a thread is not an `init` write. -/
theorem not_isInit_of_threadOf {g : ExecGraph} {e : EventId} {t : DeclTid}
    (hwf : WellFormedExec g) (hthr : ThreadOf g e t) : ¬ isInit g e :=
  fun hi =>
    match hthr, hi with
    | Exists.intro ev1 h1, Exists.intro ev2 h2 => by
      have heq : some ev1 = some ev2 := Eq.trans (Eq.symm h1.1) h2.1
      injection heq with heq
      subst heq
      have hiff :=
        (valid_of_findEventInList g.events e ev1 hwf.eventsValid h1.1).2
      have hnone : ev1.tid = none := hiff.1 h2.2
      rw [h1.2] at hnone
      nomatch hnone

/-- The `init` writes form a `po`-prefix-closed set: `po` only relates
thread events. -/
theorem poClosed_isInit {g : ExecGraph} (hwf : WellFormedExec g) :
    PoClosed g (isInit g) :=
  fun a b hab hb =>
    match hwf.poInEvents a b hab with
    | Exists.intro _ (Exists.intro ev2 (Exists.intro _ h)) =>
      absurd hb (not_isInit_of_threadOf hwf
        (Exists.intro ev2 (And.intro h.2.1 h.2.2.2)))

/-- On a `SeqCst`-free graph no event ordering is `seqCst`. -/
theorem not_seqCst_of_seqCstFree {g : ExecGraph} {e : EventId} {ev : Event}
    {ord : DeclOrdering} (hf : SeqCstFree g)
    (hfind : g.findEvent? e = some ev)
    (hord : ev.label.ordering? = some ord) : ord.isSeqCst = false := by
  cases h : ord.isSeqCst with
  | false => rfl
  | true =>
    exact absurd (Exists.intro ev (Exists.intro ord
      (And.intro hfind (And.intro hord h)))) (hf e)

/-! ## 18. Unified Event Step

`StepReady` collects, per event kind, what the step diagrams still assume
about a state: the event's shape in the graph, the thread slot, and the
memory-safety layer (allocation lookup, a race check that succeeds without
re-framing, the accessed word's pool, and for loads and RMWs a pool message
carrying the embedded timestamp of the write being read). `Orc11EvStep` is
the operational transition labelled by a graph event. -/

/-- Layer facts under which graph event `e` can be executed in state `s`. -/
inductive StepReady (g : ExecGraph) (emb : MoEmbedding g) (lay : ConcLayout)
    (s : ConcurrentState) (e : EventId) : Prop where
  | fence {t : DeclTid} {th : ConcThreadState} {ev : Event}
      {ord : DeclOrdering} {ao : OpOrdering}
      (hth : listGet? s.threads t = some th)
      (hthr : ThreadOf g e t)
      (hfind : g.findEvent? e = some ev) (hlbl : ev.label = .fence ord)
      (hao : ordToAtomic ord = some ao) :
      StepReady g emb lay s e
  | load {t : DeclTid} {th : ConcThreadState} {w : EventId} {l : Location}
      {tid msgIdx : Nat} {ao : OpOrdering} {alloc : Allocation}
      {ex1 : AllocConcExtra} {pool : AtomicPoolEntry}
      {msg : AtomicMsgInterval}
      (hth : listGet? s.threads t = some th)
      (hthr : ThreadOf g e t) (hrf : g.rf w e) (hwl : WriteAt g w l)
      (hread : isAtomicRead g e)
      (hord : ao = .relaxed ∨ (ao = .acquire ∧ isAcquire g e))
      (halloc : lookupLiveAllocRange s.mem (lay.addrOf l).1 (lay.addrOf l).2
        (lay.sizeOf l) = some alloc)
      (hrace : applyAtomicReadRange tid th.hbClocks.hbCur (lay.addrOf l).2
        (lay.sizeOf l) (getExtra s.concExtras (lay.addrOf l).1) =
          .ok (ex1, false))
      (hpool : findPool (getExtra s.concExtras (lay.addrOf l).1)
        (lay.addrOf l).2 (lay.sizeOf l) = some pool)
      (hmsg : listGet? pool.msgs msgIdx = some msg)
      (hts : msg.toTs = emb.ts w) :
      StepReady g emb lay s e
  | store {t : DeclTid} {th : ConcThreadState} {l : Location}
      {tid : Nat} {ao : OpOrdering} {alloc : Allocation}
      {ex1 : AllocConcExtra} {pool : AtomicPoolEntry}
      {newBytes : List AllocByte}
      (hth : listGet? s.threads t = some th)
      (hthr : ThreadOf g e t) (hwl : WriteAt g e l)
      (haw : isAtomicWrite g e)
      (hord : ao = .relaxed ∨ (ao = .release ∧ isRelease g e))
      (hlen : Nat.beq newBytes.length (lay.sizeOf l) = true)
      (halloc : lookupLiveAllocRange s.mem (lay.addrOf l).1 (lay.addrOf l).2
        (lay.sizeOf l) = some alloc)
      (hrace : applyAtomicWriteRange tid false th.hbClocks.hbCur
        (lay.addrOf l).2 (lay.sizeOf l)
        (getExtra s.concExtras (lay.addrOf l).1) = .ok (ex1, false))
      (hpool : findPool (getExtra s.concExtras (lay.addrOf l).1)
        (lay.addrOf l).2 (lay.sizeOf l) = some pool) :
      StepReady g emb lay s e
  | rmw {t : DeclTid} {th : ConcThreadState} {w : EventId} {l : Location}
      {tid msgIdx : Nat} {ao : OpOrdering} {alloc : Allocation}
      {ex1 : AllocConcExtra} {pool : AtomicPoolEntry}
      {msg : AtomicMsgInterval} {newBytes : List AllocByte}
      {computeNext : List AllocByte → Except FaultKind (List AllocByte)}
      (hth : listGet? s.threads t = some th)
      (hthr : ThreadOf g e t) (hrf : g.rf w e)
      (hu : isRmw g e) (hwl : WriteAt g w l) (hul : WriteAt g e l)
      (hread : isAtomicRead g e) (haw : isAtomicWrite g e)
      (hsc : ao ≠ .seqCst)
      (hacq : (Trusted.MirAst.AtomicOrdering.beq ao .acquire ||
          Trusted.MirAst.AtomicOrdering.beq ao .acqRel) = true →
        isAcquire g e)
      (hrel : (Trusted.MirAst.AtomicOrdering.beq ao .release ||
          Trusted.MirAst.AtomicOrdering.beq ao .acqRel) = true →
        isRelease g e)
      (halloc : lookupLiveAllocRange s.mem (lay.addrOf l).1 (lay.addrOf l).2
        (lay.sizeOf l) = some alloc)
      (hrace : applyAtomicWriteRange tid true th.hbClocks.hbCur
        (lay.addrOf l).2 (lay.sizeOf l)
        (getExtra s.concExtras (lay.addrOf l).1) = .ok (ex1, false))
      (hpool : findPool (getExtra s.concExtras (lay.addrOf l).1)
        (lay.addrOf l).2 (lay.sizeOf l) = some pool)
      (hmsg : listGet? pool.msgs msgIdx = some msg)
      (hts : msg.toTs = emb.ts w)
      (hnext : computeNext msg.bytes = .ok newBytes)
      (hlen : Nat.beq newBytes.length (lay.sizeOf l) = true) :
      StepReady g emb lay s e

/-- Operational `ORC11` transition labelled by graph event `e`: thread `t`
of `e` runs the transition function matching `e`'s kind at the placed
location, with an ordering that the step diagrams allow for `e` and the
embedded timestamps, and the state is updated to the canonical successor.
A load or RMW reads the stored pool message that carries the embedded
timestamp of the write `e` reads from. Each constructor requires the
transition function to return `s.sGlobalSc` unchanged, as the non-`SeqCst`
step diagrams establish, so the successor keeps `sGlobalSc`. -/
inductive Orc11EvStep (g : ExecGraph) (emb : MoEmbedding g)
    (lay : ConcLayout) (e : EventId) (s : ConcurrentState) :
    ConcurrentState → Prop where
  | fence {t : DeclTid} {th th' : ConcThreadState} {ev : Event}
      {ord : DeclOrdering} {ao : OpOrdering}
      (hth : listGet? s.threads t = some th)
      (hthr : ThreadOf g e t)
      (hfind : g.findEvent? e = some ev) (hlbl : ev.label = .fence ord)
      (hao : ordToAtomic ord = some ao)
      (hstep : applyFenceOrc11 ao s.sGlobalSc th = .ok (th', s.sGlobalSc)) :
      Orc11EvStep g emb lay e s { s with threads := listSet s.threads t th' }
  | load {t : DeclTid} {th th' : ConcThreadState} {w : EventId}
      {l : Location} {tid msgIdx : Nat} {ao : OpOrdering}
      {pool : AtomicPoolEntry} {msg : AtomicMsgInterval}
      {extras' : List AllocConcExtra}
      (hth : listGet? s.threads t = some th)
      (hthr : ThreadOf g e t) (hrf : g.rf w e) (hwl : WriteAt g w l)
      (hread : isAtomicRead g e)
      (hord : ao = .relaxed ∨ (ao = .acquire ∧ isAcquire g e))
      (hpool : findPool (getExtra s.concExtras (lay.addrOf l).1)
        (lay.addrOf l).2 (lay.sizeOf l) = some pool)
      (hmsg : listGet? pool.msgs msgIdx = some msg)
      (hts : msg.toTs = emb.ts w)
      (hstep : applyAtomicLoadOrc11 tid ao (lay.addrOf l).1 (lay.addrOf l).2
          (lay.sizeOf l) msgIdx s th =
        some (.ok (msg.bytes, extras', th', s.sGlobalSc))) :
      Orc11EvStep g emb lay e s
        { s with concExtras := extras'
                 threads := listSet s.threads t th' }
  | store {t : DeclTid} {th th' : ConcThreadState} {l : Location}
      {tid : Nat} {ao : OpOrdering} {newBytes : List AllocByte}
      {mem' : MemoryState} {extras' : List AllocConcExtra}
      (hth : listGet? s.threads t = some th)
      (hthr : ThreadOf g e t) (hwl : WriteAt g e l)
      (haw : isAtomicWrite g e)
      (hord : ao = .relaxed ∨ (ao = .release ∧ isRelease g e))
      (hstep : applyAtomicStoreOrc11 tid ao (lay.addrOf l).1 (lay.addrOf l).2
          (lay.sizeOf l) (emb.fromTs e) (emb.ts e) newBytes s th =
        some (.ok (mem', extras', th', s.sGlobalSc))) :
      Orc11EvStep g emb lay e s
        { s with mem := mem', concExtras := extras'
                 threads := listSet s.threads t th' }
  | rmw {t : DeclTid} {th th' : ConcThreadState} {w : EventId}
      {l : Location} {tid msgIdx : Nat} {ao : OpOrdering}
      {computeNext : List AllocByte → Except FaultKind (List AllocByte)}
      {pool : AtomicPoolEntry} {msg : AtomicMsgInterval}
      {mem' : MemoryState} {extras' : List AllocConcExtra}
      (hth : listGet? s.threads t = some th)
      (hthr : ThreadOf g e t) (hrf : g.rf w e) (hu : isRmw g e)
      (hwl : WriteAt g w l) (hul : WriteAt g e l)
      (hsc : ao ≠ .seqCst)
      (hacq : (Trusted.MirAst.AtomicOrdering.beq ao .acquire ||
          Trusted.MirAst.AtomicOrdering.beq ao .acqRel) = true →
        isAcquire g e)
      (hrel : (Trusted.MirAst.AtomicOrdering.beq ao .release ||
          Trusted.MirAst.AtomicOrdering.beq ao .acqRel) = true →
        isRelease g e)
      (hpool : findPool (getExtra s.concExtras (lay.addrOf l).1)
        (lay.addrOf l).2 (lay.sizeOf l) = some pool)
      (hmsg : listGet? pool.msgs msgIdx = some msg)
      (hts : msg.toTs = emb.ts w)
      (hstep : applyAtomicRmwOrc11 tid ao (lay.addrOf l).1 (lay.addrOf l).2
          (lay.sizeOf l) msgIdx (emb.ts e) computeNext s th =
        some (.ok (msg.bytes, mem', extras', th', s.sGlobalSc))) :
      Orc11EvStep g emb lay e s
        { s with mem := mem', concExtras := extras'
                 threads := listSet s.threads t th' }

/-- **Unified step diagram.** In a related state with a `po`-prefix-closed
executed set, a ready event that has not run is executed by a labelled
operational transition, and the successor is related for the extended
executed set. The thread frontier, ordering validity, and non-`SeqCst`
side conditions of the per-kind diagrams are discharged here. -/
theorem orc11_event_step_simulated {g : ExecGraph} {emb : MoEmbedding g}
    {lay : ConcLayout} {done : EventId → Prop} {s : ConcurrentState}
    {e : EventId}
    (hcons : Orc11Consistent g) (hsim : ConcRc11SimRel g emb lay done s)
    (hc : PoClosed g done) (hnd : ¬ done e)
    (hr : StepReady g emb lay s e) :
    ∃ s', Orc11EvStep g emb lay e s s' ∧
      ConcRc11SimRel g emb lay (Extend done e) s' := by
  cases hr with
  | fence hth hthr hfind hlbl hao =>
    have hv := validOrdering_of_wf hcons.wf hfind
    rw [hlbl] at hv
    have hsc := not_seqCst_of_seqCstFree hcons.seqCstFree hfind
      (by rw [hlbl]; rfl)
    cases orc11_fence_step_simulated hsim hth
        (front_of_poClosed hcons.wf hc hnd hthr) hthr hfind hlbl hv hsc
        hao with
    | intro th' h =>
      exact Exists.intro _ (And.intro
        (Orc11EvStep.fence hth hthr hfind hlbl hao h.1) h.2)
  | load hth hthr hrf hwl hread hord halloc hrace hpool hmsg hts =>
    cases orc11_load_step_simulated hcons hsim hth
        (front_of_poClosed hcons.wf hc hnd hthr) hthr hrf hwl hread hord
        halloc hrace hpool hmsg hts with
    | intro extras' h =>
      cases h with
      | intro th' h =>
        exact Exists.intro _ (And.intro
          (Orc11EvStep.load hth hthr hrf hwl hread hord hpool hmsg hts h.1)
          h.2)
  | store hth hthr hwl haw hord hlen halloc hrace hpool =>
    cases orc11_store_step_simulated hcons hsim hth
        (front_of_poClosed hcons.wf hc hnd hthr) hnd hthr hwl haw hord
        hlen halloc hrace hpool with
    | intro mem' h =>
      cases h with
      | intro extras' h =>
        cases h with
        | intro th' h =>
          exact Exists.intro _ (And.intro
            (Orc11EvStep.store hth hthr hwl haw hord h.1) h.2)
  | rmw hth hthr hrf hu hwl hul hread haw hsc hacq hrel halloc hrace hpool
      hmsg hts hnext hlen =>
    cases orc11_rmw_step_simulated hcons hsim hth
        (front_of_poClosed hcons.wf hc hnd hthr) hnd hthr hrf hu hwl hul
        hread haw hsc hacq hrel halloc hrace hpool hmsg hts hnext hlen with
    | intro mem' h =>
      cases h with
      | intro extras' h =>
        cases h with
        | intro th' h =>
          exact Exists.intro _ (And.intro
            (Orc11EvStep.rmw hth hthr hrf hu hwl hul hsc hacq hrel hpool
              hmsg hts h.1) h.2)

/-! ## 19. Machine-Side Readiness

`LayerReady` keeps only the machine-side part of `StepReady`: the thread
slot and the memory-safety layer for the event read off its label. The
graph-side part (the `rf` source, `WriteAt`, atomicity, and the ordering
translation) follows from well-formedness and `SeqCstFree`. The byte
payloads (`newBytes`, `computeNext`) and the race-detector thread id `tid`
are free: no MIR program is related to the graph here. -/

/-- Declarative values (`Rc11Declarative.Val`). -/
abbrev DeclVal := Trusted.Correspondence.Rc11Declarative.Val

private theorem fence_ord_shape :
    ∀ ord : DeclOrdering, (EventLabel.fence ord).validOrdering = true →
      ∃ ao, ordToAtomic ord = some ao
  | .nonAtomic, hv => nomatch hv
  | .relaxed, hv => nomatch hv
  | .acquire, _ => Exists.intro _ rfl
  | .release, _ => Exists.intro _ rfl
  | .acqRel, _ => Exists.intro _ rfl
  | .seqCst, _ => Exists.intro _ rfl

private theorem load_ord_shape (l : Location) (v : DeclVal) :
    ∀ ord : DeclOrdering, (EventLabel.read l v ord).validOrdering = true →
      ord.isAtomic = true → ord.isSeqCst = false →
      ∃ ao : OpOrdering,
        ao = .relaxed ∨ (ao = .acquire ∧ ord.isAcquire = true)
  | .nonAtomic, _, hat, _ => nomatch hat
  | .relaxed, _, _, _ => Exists.intro .relaxed (Or.inl rfl)
  | .acquire, _, _, _ =>
    Exists.intro .acquire (Or.inr (And.intro rfl rfl))
  | .release, hv, _, _ => nomatch hv
  | .acqRel, hv, _, _ => nomatch hv
  | .seqCst, _, _, hsc => nomatch hsc

private theorem store_ord_shape (l : Location) (v : DeclVal) :
    ∀ ord : DeclOrdering, (EventLabel.write l v ord).validOrdering = true →
      ord.isAtomic = true → ord.isSeqCst = false →
      ∃ ao : OpOrdering,
        ao = .relaxed ∨ (ao = .release ∧ ord.isRelease = true)
  | .nonAtomic, _, hat, _ => nomatch hat
  | .relaxed, _, _, _ => Exists.intro .relaxed (Or.inl rfl)
  | .acquire, hv, _, _ => nomatch hv
  | .release, _, _, _ =>
    Exists.intro .release (Or.inr (And.intro rfl rfl))
  | .acqRel, hv, _, _ => nomatch hv
  | .seqCst, _, _, hsc => nomatch hsc

private theorem rmw_ord_shape (l : Location) (rv wv : DeclVal) :
    ∀ ord : DeclOrdering,
      (EventLabel.rmw l rv wv ord).validOrdering = true →
      ord.isSeqCst = false →
      ord.isAtomic = true ∧ ∃ ao : OpOrdering, ao ≠ .seqCst ∧
        ((Trusted.MirAst.AtomicOrdering.beq ao .acquire ||
            Trusted.MirAst.AtomicOrdering.beq ao .acqRel) = true →
          ord.isAcquire = true) ∧
        ((Trusted.MirAst.AtomicOrdering.beq ao .release ||
            Trusted.MirAst.AtomicOrdering.beq ao .acqRel) = true →
          ord.isRelease = true)
  | .nonAtomic, hv, _ => nomatch hv
  | .relaxed, _, _ =>
    And.intro rfl (Exists.intro .relaxed (And.intro (fun h => nomatch h)
      (And.intro (fun h => nomatch h) (fun h => nomatch h))))
  | .acquire, _, _ =>
    And.intro rfl (Exists.intro .acquire (And.intro (fun h => nomatch h)
      (And.intro (fun _ => rfl) (fun h => nomatch h))))
  | .release, _, _ =>
    And.intro rfl (Exists.intro .release (And.intro (fun h => nomatch h)
      (And.intro (fun h => nomatch h) (fun _ => rfl))))
  | .acqRel, _, _ =>
    And.intro rfl (Exists.intro .acqRel (And.intro (fun h => nomatch h)
      (And.intro (fun _ => rfl) (fun _ => rfl))))
  | .seqCst, _, hsc => nomatch hsc

/-- The write read by an event whose label targets `l` is a write to `l`. -/
theorem writeAt_of_rf {g : ExecGraph} (hwf : WellFormedExec g)
    {w e : EventId} {ev : Event} {l : Location} (hrf : g.rf w e)
    (hfind : g.findEvent? e = some ev) (hloc : ev.label.loc? = some l) :
    WriteAt g w l :=
  match hwf.rfValid w e hrf with
  | Exists.intro evW (Exists.intro evR (Exists.intro l'
      (Exists.intro _ h))) => by
    have heq : some evR = some ev := Eq.trans (Eq.symm h.2.1) hfind
    injection heq with heq
    subst heq
    have hl : some l' = some l := Eq.trans (Eq.symm h.2.2.2.2.2.1) hloc
    injection hl with hl
    subst hl
    exact Exists.intro evW (And.intro h.1 (And.intro h.2.2.1 h.2.2.2.2.1))

/-- Machine-side facts under which graph event `e` can be executed in state
`s`, by the kind of `e`'s label: the thread slot, and for memory events the
allocation lookup, a race check that succeeds without re-framing, the
accessed word's pool, and (loads and RMWs) a pool message carrying the
embedded timestamp of the write being read. -/
inductive LayerReady (g : ExecGraph) (emb : MoEmbedding g) (lay : ConcLayout)
    (s : ConcurrentState) (e : EventId) : Prop where
  | fence {t : DeclTid} {th : ConcThreadState} {ev : Event}
      {ord : DeclOrdering}
      (hth : listGet? s.threads t = some th)
      (hthr : ThreadOf g e t)
      (hfind : g.findEvent? e = some ev) (hlbl : ev.label = .fence ord) :
      LayerReady g emb lay s e
  | load {t : DeclTid} {th : ConcThreadState} {ev : Event} {l : Location}
      {v : DeclVal} {ord : DeclOrdering} {tid : Nat} {alloc : Allocation}
      {ex1 : AllocConcExtra} {pool : AtomicPoolEntry}
      (hth : listGet? s.threads t = some th)
      (hthr : ThreadOf g e t)
      (hfind : g.findEvent? e = some ev) (hlbl : ev.label = .read l v ord)
      (hat : ord.isAtomic = true)
      (halloc : lookupLiveAllocRange s.mem (lay.addrOf l).1 (lay.addrOf l).2
        (lay.sizeOf l) = some alloc)
      (hrace : applyAtomicReadRange tid th.hbClocks.hbCur (lay.addrOf l).2
        (lay.sizeOf l) (getExtra s.concExtras (lay.addrOf l).1) =
          .ok (ex1, false))
      (hpool : findPool (getExtra s.concExtras (lay.addrOf l).1)
        (lay.addrOf l).2 (lay.sizeOf l) = some pool)
      (hmsgs : ∀ w, g.rf w e → ∃ msgIdx msg,
        listGet? pool.msgs msgIdx = some msg ∧ msg.toTs = emb.ts w) :
      LayerReady g emb lay s e
  | store {t : DeclTid} {th : ConcThreadState} {ev : Event} {l : Location}
      {v : DeclVal} {ord : DeclOrdering} {tid : Nat} {alloc : Allocation}
      {ex1 : AllocConcExtra} {pool : AtomicPoolEntry}
      {newBytes : List AllocByte}
      (hth : listGet? s.threads t = some th)
      (hthr : ThreadOf g e t)
      (hfind : g.findEvent? e = some ev) (hlbl : ev.label = .write l v ord)
      (hat : ord.isAtomic = true)
      (hlen : Nat.beq newBytes.length (lay.sizeOf l) = true)
      (halloc : lookupLiveAllocRange s.mem (lay.addrOf l).1 (lay.addrOf l).2
        (lay.sizeOf l) = some alloc)
      (hrace : applyAtomicWriteRange tid false th.hbClocks.hbCur
        (lay.addrOf l).2 (lay.sizeOf l)
        (getExtra s.concExtras (lay.addrOf l).1) = .ok (ex1, false))
      (hpool : findPool (getExtra s.concExtras (lay.addrOf l).1)
        (lay.addrOf l).2 (lay.sizeOf l) = some pool) :
      LayerReady g emb lay s e
  | rmw {t : DeclTid} {th : ConcThreadState} {ev : Event} {l : Location}
      {rv wv : DeclVal} {ord : DeclOrdering} {tid : Nat} {alloc : Allocation}
      {ex1 : AllocConcExtra} {pool : AtomicPoolEntry}
      {computeNext : List AllocByte → Except FaultKind (List AllocByte)}
      (hth : listGet? s.threads t = some th)
      (hthr : ThreadOf g e t)
      (hfind : g.findEvent? e = some ev)
      (hlbl : ev.label = .rmw l rv wv ord)
      (halloc : lookupLiveAllocRange s.mem (lay.addrOf l).1 (lay.addrOf l).2
        (lay.sizeOf l) = some alloc)
      (hrace : applyAtomicWriteRange tid true th.hbClocks.hbCur
        (lay.addrOf l).2 (lay.sizeOf l)
        (getExtra s.concExtras (lay.addrOf l).1) = .ok (ex1, false))
      (hpool : findPool (getExtra s.concExtras (lay.addrOf l).1)
        (lay.addrOf l).2 (lay.sizeOf l) = some pool)
      (hmsgs : ∀ w, g.rf w e → ∃ msgIdx msg newBytes,
        listGet? pool.msgs msgIdx = some msg ∧ msg.toTs = emb.ts w ∧
        computeNext msg.bytes = .ok newBytes ∧
        Nat.beq newBytes.length (lay.sizeOf l) = true) :
      LayerReady g emb lay s e

/-- **Graph-side readiness is automatic.** On an `Orc11Consistent` graph the
machine-side facts `LayerReady` give `StepReady`: the `rf` source, the
locations, atomicity, and the operational ordering are read off the label.
-/
theorem stepReady_of_layerReady {g : ExecGraph} {emb : MoEmbedding g}
    {lay : ConcLayout} {s : ConcurrentState} {e : EventId}
    (hcons : Orc11Consistent g) (h : LayerReady g emb lay s e) :
    StepReady g emb lay s e := by
  cases h with
  | fence hth hthr hfind hlbl =>
    have hv := validOrdering_of_wf hcons.wf hfind
    rw [hlbl] at hv
    cases fence_ord_shape _ hv with
    | intro ao hao => exact StepReady.fence hth hthr hfind hlbl hao
  | @load t th ev l v ord tid alloc ex1 pool hth hthr hfind hlbl hat halloc
      hrace hpool hmsgs =>
    have hv := validOrdering_of_wf hcons.wf hfind
    rw [hlbl] at hv
    have ho : ev.label.ordering? = some ord :=
      congrArg EventLabel.ordering? hlbl
    have hsc := not_seqCst_of_seqCstFree hcons.seqCstFree hfind ho
    have hrd : isRead g e :=
      Exists.intro ev (And.intro hfind (congrArg EventLabel.isRead hlbl))
    have hatm : isAtomic g e :=
      Exists.intro ev (Exists.intro ord
        (And.intro hfind (And.intro ho hat)))
    cases hcons.wf.rfTotal e hrd with
    | intro w hrf =>
      have hwl : WriteAt g w l :=
        writeAt_of_rf hcons.wf hrf hfind (congrArg EventLabel.loc? hlbl)
      cases hmsgs w hrf with
      | intro msgIdx hm =>
        cases hm with
        | intro msg hm =>
          cases load_ord_shape l v ord hv hat hsc with
          | intro ao hsh =>
            have hord : ao = .relaxed ∨
                (ao = .acquire ∧ isAcquire g e) := by
              cases hsh with
              | inl h => exact Or.inl h
              | inr h =>
                exact Or.inr (And.intro h.1 (Exists.intro ev
                  (Exists.intro ord
                    (And.intro hfind (And.intro ho h.2)))))
            exact StepReady.load hth hthr hrf hwl (And.intro hrd hatm)
              hord halloc hrace hpool hm.1 hm.2
  | @store t th ev l v ord tid alloc ex1 pool newBytes hth hthr hfind hlbl
      hat hlen halloc hrace hpool =>
    have hv := validOrdering_of_wf hcons.wf hfind
    rw [hlbl] at hv
    have ho : ev.label.ordering? = some ord :=
      congrArg EventLabel.ordering? hlbl
    have hsc := not_seqCst_of_seqCstFree hcons.seqCstFree hfind ho
    have hwr : isWrite g e :=
      Exists.intro ev (And.intro hfind (congrArg EventLabel.isWrite hlbl))
    have hatm : isAtomic g e :=
      Exists.intro ev (Exists.intro ord
        (And.intro hfind (And.intro ho hat)))
    have hwl : WriteAt g e l :=
      Exists.intro ev (And.intro hfind
        (And.intro (congrArg EventLabel.isWrite hlbl)
          (congrArg EventLabel.loc? hlbl)))
    cases store_ord_shape l v ord hv hat hsc with
    | intro ao hsh =>
      have hord : ao = .relaxed ∨ (ao = .release ∧ isRelease g e) := by
        cases hsh with
        | inl h => exact Or.inl h
        | inr h =>
          exact Or.inr (And.intro h.1 (Exists.intro ev
            (Exists.intro ord (And.intro hfind (And.intro ho h.2)))))
      exact StepReady.store hth hthr hwl (And.intro hwr hatm) hord hlen
        halloc hrace hpool
  | @rmw t th ev l rv wv ord tid alloc ex1 pool computeNext hth hthr hfind
      hlbl halloc hrace hpool hmsgs =>
    have hv := validOrdering_of_wf hcons.wf hfind
    rw [hlbl] at hv
    have ho : ev.label.ordering? = some ord :=
      congrArg EventLabel.ordering? hlbl
    have hsc := not_seqCst_of_seqCstFree hcons.seqCstFree hfind ho
    have hsh := rmw_ord_shape l rv wv ord hv hsc
    have hrd : isRead g e :=
      Exists.intro ev (And.intro hfind (congrArg EventLabel.isRead hlbl))
    have hwr : isWrite g e :=
      Exists.intro ev (And.intro hfind (congrArg EventLabel.isWrite hlbl))
    have hu : isRmw g e :=
      Exists.intro ev (And.intro hfind (congrArg EventLabel.isRmw hlbl))
    have hatm : isAtomic g e :=
      Exists.intro ev (Exists.intro ord
        (And.intro hfind (And.intro ho hsh.1)))
    have hul : WriteAt g e l :=
      Exists.intro ev (And.intro hfind
        (And.intro (congrArg EventLabel.isWrite hlbl)
          (congrArg EventLabel.loc? hlbl)))
    cases hcons.wf.rfTotal e hrd with
    | intro w hrf =>
      have hwl : WriteAt g w l :=
        writeAt_of_rf hcons.wf hrf hfind (congrArg EventLabel.loc? hlbl)
      cases hmsgs w hrf with
      | intro msgIdx hm =>
        cases hm with
        | intro msg hm =>
          cases hm with
          | intro newBytes hm =>
            cases hsh.2 with
            | intro ao hao =>
              exact StepReady.rmw hth hthr hrf hu hwl hul
                (And.intro hrd hatm) (And.intro hwr hatm) hao.1
                (fun hb => Exists.intro ev (Exists.intro ord
                  (And.intro hfind (And.intro ho (hao.2.1 hb)))))
                (fun hb => Exists.intro ev (Exists.intro ord
                  (And.intro hfind (And.intro ho (hao.2.2 hb)))))
                halloc hrace hpool hm.1 hm.2.1 hm.2.2.1 hm.2.2.2

/-! ## 20. Schedules, Runs, and Finite-Prefix Trace Inclusion

A schedule is a list of graph events. `SchedOk` requires each event to be
`Enabled` when it runs, so a valid schedule is a `po ∪ rf`-respecting
linearization of a prefix of the graph. `Orc11Run` chains labelled
operational transitions. The memory-safety layer is abstracted as an
invariant `I` of the executed set and the state (`MemLayerInv`): it must
make every enabled event `LayerReady` and be preserved by labelled
transitions. Instantiating `I` for graphs with memory accesses is what
remains to turn the theorems below into an unconditional statement. -/

/-- Executed set after running schedule `es` from `done`. -/
noncomputable def ExtendAll :
    (EventId → Prop) → List EventId → EventId → Prop
  | done, [] => done
  | done, e :: es => ExtendAll (Extend done e) es

/-- Every event of the schedule is `Enabled` at the point where it runs. -/
noncomputable def SchedOk (g : ExecGraph) :
    (EventId → Prop) → List EventId → Prop
  | _, [] => True
  | done, e :: es => Enabled g done e ∧ SchedOk g (Extend done e) es

/-- Operational run executing the events of a schedule in order. -/
inductive Orc11Run (g : ExecGraph) (emb : MoEmbedding g) (lay : ConcLayout) :
    ConcurrentState → List EventId → ConcurrentState → Prop where
  | nil {s : ConcurrentState} : Orc11Run g emb lay s [] s
  | cons {s s' s'' : ConcurrentState} {e : EventId} {es : List EventId}
      (hstep : Orc11EvStep g emb lay e s s')
      (hrest : Orc11Run g emb lay s' es s'') :
      Orc11Run g emb lay s (e :: es) s''

/-- **Memory-safety layer invariant.** `I done s` is an invariant of the
executed set and the operational state that makes every enabled event
`LayerReady` in related states and is preserved by labelled transitions.
This structure isolates everything the trace-inclusion theorems assume
beyond `Orc11Consistent`: thread slots, allocation liveness, race-check
success without re-framing, pool existence, pool completeness, and the
byte payloads of stores and RMWs. The only instance in this module is
`memLayerInv_fenceOnly`. `LayerReady` has no case for non-atomic accesses
or futex events, so an instance can only exist for graphs whose enabled
thread events are always atomic loads, stores, RMWs, or fences. -/
structure MemLayerInv (g : ExecGraph) (emb : MoEmbedding g)
    (lay : ConcLayout) (I : (EventId → Prop) → ConcurrentState → Prop) :
    Prop where
  ready : ∀ done s e, ConcRc11SimRel g emb lay done s → I done s →
    PoClosed g done → Enabled g done e → LayerReady g emb lay s e
  step : ∀ done s e s', ConcRc11SimRel g emb lay done s → I done s →
    PoClosed g done → Enabled g done e → Orc11EvStep g emb lay e s s' →
    I (Extend done e) s'

/-- Events already executed stay executed along a schedule. -/
theorem extendAll_of_done :
    ∀ (es : List EventId) (done : EventId → Prop) (e : EventId),
      done e → ExtendAll done es e
  | [], _, _, h => h
  | x :: xs, done, e, h => extendAll_of_done xs (Extend done x) e (Or.inl h)

/-- **Multi-step forward simulation.** From any related state satisfying
the layer invariant, every valid schedule is executed by an operational run
whose final state is related for the executed set extended by the schedule,
and the invariant and `po`-prefix closure are re-established. -/
theorem orc11_run_simulated {g : ExecGraph} {emb : MoEmbedding g}
    {lay : ConcLayout} {I : (EventId → Prop) → ConcurrentState → Prop}
    (hcons : Orc11Consistent g) (hI : MemLayerInv g emb lay I) :
    ∀ (es : List EventId) (done : EventId → Prop) (s : ConcurrentState),
      ConcRc11SimRel g emb lay done s → I done s → PoClosed g done →
      SchedOk g done es →
      ∃ s', Orc11Run g emb lay s es s' ∧
        ConcRc11SimRel g emb lay (ExtendAll done es) s' ∧
        I (ExtendAll done es) s' ∧ PoClosed g (ExtendAll done es)
  | [], _, s, hsim, hi, hc, _ =>
    Exists.intro s (And.intro Orc11Run.nil
      (And.intro hsim (And.intro hi hc)))
  | e :: es, done, s, hsim, hi, hc, hs =>
    have hen : Enabled g done e := hs.1
    match orc11_event_step_simulated hcons hsim hc hen.fresh
        (stepReady_of_layerReady hcons
          (hI.ready done s e hsim hi hc hen)) with
    | Exists.intro s1 h1 =>
      match orc11_run_simulated hcons hI es (Extend done e) s1 h1.2
          (hI.step done s e s1 hsim hi hc hen h1.1)
          (poClosed_extend hc hen.poDone) hs.2 with
      | Exists.intro s' h' =>
        Exists.intro s' (And.intro (Orc11Run.cons h1.1 h'.1) h'.2)

/-- **Finite-prefix trace inclusion (non-`SeqCst` `ORC11` fragment),
conditional on the memory-safety layer.** Let `g` be `Orc11Consistent` and
let `s0` be related to `g` for a `po`-prefix-closed executed set `done0`
(for example the `init` writes, `poClosed_isInit`) and satisfy a layer
invariant `I`. Then every valid schedule `es` from `done0` (a
`po ∪ rf`-respecting linearization of a prefix of `g`) is executed from
`s0` by an operational run of labelled `ORC11` transitions, ending in a
state related to `g` for `done0` extended by exactly the scheduled events.

The start state is a hypothesis. The state built by `initConcStateCore`
(`concRc11SimRel_init`) has no message pools and `LayerReady` needs the pool
of every accessed word, so from that state `MemLayerInv` can only be met
when no atomic load, store, or RMW ever becomes enabled. -/
theorem rc11_orc11_consistent_admitted_by_conc {g : ExecGraph}
    {emb : MoEmbedding g} {lay : ConcLayout}
    {I : (EventId → Prop) → ConcurrentState → Prop}
    {done0 : EventId → Prop} {s0 : ConcurrentState}
    (hcons : Orc11Consistent g) (hI : MemLayerInv g emb lay I)
    (hsim0 : ConcRc11SimRel g emb lay done0 s0) (hI0 : I done0 s0)
    (hc0 : PoClosed g done0) (es : List EventId)
    (hs : SchedOk g done0 es) :
    ∃ s', Orc11Run g emb lay s0 es s' ∧
      ConcRc11SimRel g emb lay (ExtendAll done0 es) s' :=
  match orc11_run_simulated hcons hI es done0 s0 hsim0 hI0 hc0 hs with
  | Exists.intro s' h => Exists.intro s' (And.intro h.1 h.2.1)

/-- `rc11_orc11_consistent_admitted_by_conc` stated for a `SeqCst`-free
`Rc11Consistent` graph. -/
theorem rc11_seqCstFree_admitted_by_conc {g : ExecGraph}
    {emb : MoEmbedding g} {lay : ConcLayout}
    {I : (EventId → Prop) → ConcurrentState → Prop}
    {done0 : EventId → Prop} {s0 : ConcurrentState}
    (hcons : Rc11Consistent g) (hf : SeqCstFree g)
    (hI : MemLayerInv g emb lay I)
    (hsim0 : ConcRc11SimRel g emb lay done0 s0) (hI0 : I done0 s0)
    (hc0 : PoClosed g done0) (es : List EventId)
    (hs : SchedOk g done0 es) :
    ∃ s', Orc11Run g emb lay s0 es s' ∧
      ConcRc11SimRel g emb lay (ExtendAll done0 es) s' :=
  rc11_orc11_consistent_admitted_by_conc (orc11_of_rc11Consistent hcons hf)
    hI hsim0 hI0 hc0 es hs

/-! ## 21. Existence of a Complete Schedule

`NoThinAir` (acyclicity of `po ∪ rf`) and finiteness of the event list give
a valid schedule that runs every thread event of the graph. The proof picks
a `(po ∪ rf)+`-minimal remaining event at each step, which needs excluded
middle (`Anneal.ClassicalEm.prop_em`). -/

/-- Membership of an event identifier in a list. -/
noncomputable def InList (x : EventId) : List EventId → Prop
  | [] => False
  | y :: ys => x = y ∨ InList x ys

/-- Remove every occurrence of `e` from a list of event identifiers. -/
noncomputable def removeId (e : EventId) : List EventId → List EventId
  | [] => []
  | y :: ys =>
    match Nat.beq y e with
    | true => removeId e ys
    | false => y :: removeId e ys

private theorem removeId_cons_true {e y : EventId} (ys : List EventId)
    (h : Nat.beq y e = true) : removeId e (y :: ys) = removeId e ys := by
  have e1 : removeId e (y :: ys) =
      (match Nat.beq y e with
       | true => removeId e ys
       | false => y :: removeId e ys) := rfl
  rw [e1, h]

private theorem removeId_cons_false {e y : EventId} (ys : List EventId)
    (h : Nat.beq y e = false) :
    removeId e (y :: ys) = y :: removeId e ys := by
  have e1 : removeId e (y :: ys) =
      (match Nat.beq y e with
       | true => removeId e ys
       | false => y :: removeId e ys) := rfl
  rw [e1, h]

private theorem removeId_length_le (e : EventId) :
    ∀ ys : List EventId, (removeId e ys).length ≤ ys.length
  | [] => Nat.le_refl 0
  | y :: ys => by
    cases hb : Nat.beq y e with
    | true =>
      rw [removeId_cons_true ys hb]
      exact Nat.le_succ_of_le (removeId_length_le e ys)
    | false =>
      rw [removeId_cons_false ys hb]
      exact Nat.succ_le_succ (removeId_length_le e ys)

private theorem removeId_length_lt (e : EventId) :
    ∀ ys : List EventId, InList e ys →
      (removeId e ys).length < ys.length
  | [], h => False.elim h
  | y :: ys, h => by
    cases hb : Nat.beq y e with
    | true =>
      rw [removeId_cons_true ys hb]
      exact Nat.lt_succ_of_le (removeId_length_le e ys)
    | false =>
      rw [removeId_cons_false ys hb]
      cases h with
      | inl heq =>
        subst heq
        rw [nat_beq_refl] at hb
        nomatch hb
      | inr hin => exact Nat.succ_lt_succ (removeId_length_lt e ys hin)

private theorem inList_removeId {x e : EventId} (hne : x ≠ e) :
    ∀ ys : List EventId, InList x ys → InList x (removeId e ys)
  | [], h => h
  | y :: ys, h => by
    cases hb : Nat.beq y e with
    | true =>
      rw [removeId_cons_true ys hb]
      cases h with
      | inl heq =>
        subst heq
        exact absurd (nat_eq_of_beq hb) hne
      | inr hin => exact inList_removeId hne ys hin
    | false =>
      rw [removeId_cons_false ys hb]
      cases h with
      | inl heq => exact Or.inl heq
      | inr hin => exact Or.inr (inList_removeId hne ys hin)

private theorem inList_of_removeId {x e : EventId} :
    ∀ ys : List EventId, InList x (removeId e ys) → InList x ys ∧ x ≠ e
  | [], h => False.elim h
  | y :: ys, h => by
    cases hb : Nat.beq y e with
    | true =>
      rw [removeId_cons_true ys hb] at h
      have ih := inList_of_removeId ys h
      exact And.intro (Or.inr ih.1) ih.2
    | false =>
      rw [removeId_cons_false ys hb] at h
      cases h with
      | inl heq =>
        refine And.intro (Or.inl heq) ?_
        intro hxe
        subst heq
        subst hxe
        rw [nat_beq_refl] at hb
        nomatch hb
      | inr hin =>
        have ih := inList_of_removeId ys hin
        exact And.intro (Or.inr ih.1) ih.2

/-- A nonempty list has a minimal element for any irreflexive transitive
relation. -/
private theorem exists_minimal {T : Rel EventId} (hirr : Rel.irrefl T)
    (htr : ∀ a b c, T a b → T b c → T a c) :
    ∀ (rem : List EventId) (x : EventId),
      ∃ m, InList m (x :: rem) ∧ ∀ y, InList y (x :: rem) → ¬ T y m
  | [], x =>
    Exists.intro x (And.intro (Or.inl rfl) (fun y hy hT => by
      cases hy with
      | inl h => subst h; exact hirr _ hT
      | inr h => exact h))
  | z :: zs, x =>
    match exists_minimal hirr htr zs z with
    | Exists.intro m hm =>
      match Anneal.ClassicalEm.prop_em (T x m) with
      | Or.inl hxm =>
        Exists.intro x (And.intro (Or.inl rfl) (fun y hy hT => by
          cases hy with
          | inl h => subst h; exact hirr _ hT
          | inr h => exact hm.2 y h (htr y x m hT hxm)))
      | Or.inr hnxm =>
        Exists.intro m (And.intro (Or.inr hm.1) (fun y hy hT => by
          cases hy with
          | inl h => subst h; exact hnxm hT
          | inr h => exact hm.2 y h hT))

private theorem sched_exists_aux {g : ExecGraph}
    (hirr : Rel.acyclic (Rel.union g.po g.rf)) :
    ∀ (n : Nat) (rem : List EventId) (done : EventId → Prop),
      rem.length ≤ n →
      (∀ e, InList e rem → ¬ done e) →
      (∀ e p, InList e rem → g.po p e → done p ∨ InList p rem) →
      (∀ e w, InList e rem → g.rf w e →
        done w ∨ isInit g w ∨ InList w rem) →
      (∀ e, InList e rem → ∃ t, ThreadOf g e t) →
      ∃ es, SchedOk g done es ∧ ∀ e, InList e rem → ExtendAll done es e
  | _, [], _, _, _, _, _, _ =>
    Exists.intro [] (And.intro True.intro (fun _ h => False.elim h))
  | 0, _ :: _, _, hlen, _, _, _, _ =>
    absurd hlen (Nat.not_succ_le_zero _)
  | n + 1, x :: xs, done, hlen, hnd, hpo, hrf, hthr =>
    match exists_minimal (T := Rel.tc (Rel.union g.po g.rf)) hirr
        (fun _ _ _ => tc_trans) xs x with
    | Exists.intro m hm =>
      have hen : Enabled g done m :=
        { isThread := hthr m hm.1
          fresh := hnd m hm.1
          poDone := fun p hp =>
            match hpo m p hm.1 hp with
            | Or.inl h => h
            | Or.inr h => False.elim (hm.2 p h (Rel.tc.single (Or.inl hp)))
          rfDone := fun w hw =>
            match hrf m w hm.1 hw with
            | Or.inl h => Or.inl h
            | Or.inr (Or.inl h) => Or.inr h
            | Or.inr (Or.inr h) =>
              False.elim (hm.2 w h (Rel.tc.single (Or.inr hw))) }
      have hlen' : (removeId m (x :: xs)).length ≤ n :=
        Nat.le_of_lt_succ
          (Nat.lt_of_lt_of_le (removeId_length_lt m _ hm.1) hlen)
      match sched_exists_aux hirr n (removeId m (x :: xs)) (Extend done m)
          hlen'
          (fun e he hd =>
            have h2 := inList_of_removeId _ he
            match hd with
            | Or.inl h => hnd e h2.1 h
            | Or.inr h => h2.2 h)
          (fun e p he hp =>
            have h2 := inList_of_removeId _ he
            match hpo e p h2.1 hp with
            | Or.inl h => Or.inl (Or.inl h)
            | Or.inr h =>
              match Nat.decEq p m with
              | isTrue heq => Or.inl (Or.inr heq)
              | isFalse hne => Or.inr (inList_removeId hne _ h))
          (fun e w he hw =>
            have h2 := inList_of_removeId _ he
            match hrf e w h2.1 hw with
            | Or.inl h => Or.inl (Or.inl h)
            | Or.inr (Or.inl h) => Or.inr (Or.inl h)
            | Or.inr (Or.inr h) =>
              match Nat.decEq w m with
              | isTrue heq => Or.inl (Or.inr heq)
              | isFalse hne => Or.inr (Or.inr (inList_removeId hne _ h)))
          (fun e he => hthr e (inList_of_removeId _ he).1)
      with
      | Exists.intro es hes =>
        Exists.intro (m :: es) (And.intro (And.intro hen hes.1)
          (fun e he =>
            match Nat.decEq e m with
            | isTrue heq =>
              extendAll_of_done es (Extend done m) e (Or.inr heq)
            | isFalse hne => hes.2 e (inList_removeId hne _ he)))

/-- The identifiers of the events of a list that satisfy `P`. -/
private theorem exists_filtered_ids (P : EventId → Prop) :
    ∀ l : List Event, ∃ rem : List EventId,
      (∀ e, InList e rem → P e) ∧
      (∀ e ev, findEventInList l e = some ev → P e → InList e rem)
  | [] =>
    Exists.intro [] (And.intro (fun _ h => False.elim h)
      (fun _ _ h _ => nomatch h))
  | x :: xs =>
    match exists_filtered_ids P xs with
    | Exists.intro rem hrem =>
      have e1 : ∀ e, findEventInList (x :: xs) e =
          (if Nat.beq x.id e then some x else findEventInList xs e) :=
        fun _ => rfl
      match Anneal.ClassicalEm.prop_em (P x.id) with
      | Or.inl hp =>
        Exists.intro (x.id :: rem) (And.intro
          (fun e he => by
            cases he with
            | inl h => subst h; exact hp
            | inr h => exact hrem.1 e h)
          (fun e ev hf hpe => by
            cases hb : Nat.beq x.id e with
            | true => exact Or.inl (Eq.symm (nat_eq_of_beq hb))
            | false =>
              rw [e1 e, hb] at hf
              have hf' : findEventInList xs e = some ev := hf
              exact Or.inr (hrem.2 e ev hf' hpe)))
      | Or.inr hnp =>
        Exists.intro rem (And.intro hrem.1
          (fun e ev hf hpe => by
            cases hb : Nat.beq x.id e with
            | true =>
              have heq := nat_eq_of_beq hb
              subst heq
              exact absurd hpe hnp
            | false =>
              rw [e1 e, hb] at hf
              have hf' : findEventInList xs e = some ev := hf
              exact hrem.2 e ev hf' hpe))

/-- **Existence of a complete schedule.** Every `Orc11Consistent` graph has
a valid schedule that runs every thread event of the graph, starting from
any executed set `done0` that holds only `init` writes (the empty set, or
all of them). This is a `po ∪ rf` linearization of the thread events. -/
theorem orc11_complete_schedule_exists {g : ExecGraph}
    (hcons : Orc11Consistent g) (done0 : EventId → Prop)
    (hd0 : ∀ e, done0 e → isInit g e) :
    ∃ es, SchedOk g done0 es ∧
      ∀ e t, ThreadOf g e t → ExtendAll done0 es e :=
  match exists_filtered_ids (fun e => ∃ t, ThreadOf g e t) g.events with
  | Exists.intro rem hrem =>
    match sched_exists_aux hcons.noThinAir rem.length rem done0
        (Nat.le_refl _)
        (fun e he hd =>
          match hrem.1 e he with
          | Exists.intro _ hthr =>
            not_isInit_of_threadOf hcons.wf hthr (hd0 e hd))
        (fun e p _ hp =>
          match hcons.wf.poInEvents p e hp with
          | Exists.intro ev1 (Exists.intro _ (Exists.intro t h)) =>
            Or.inr (hrem.2 p ev1 h.1 (Exists.intro t
              (Exists.intro ev1 (And.intro h.1 h.2.2.1)))))
        (fun _ w _ hw =>
          match isWrite_of_rf hcons.wf hw with
          | Exists.intro evW h => by
            have hiff := (valid_of_findEventInList g.events w evW
              hcons.wf.eventsValid h.1).2
            cases htid : evW.tid with
            | none =>
              exact Or.inr (Or.inl (Exists.intro evW
                (And.intro h.1 (hiff.2 htid))))
            | some t =>
              exact Or.inr (Or.inr (hrem.2 w evW h.1 (Exists.intro t
                (Exists.intro evW (And.intro h.1 htid))))))
        hrem.1 with
    | Exists.intro es hes =>
      Exists.intro es (And.intro hes.1 (fun e t hthr =>
        match hthr with
        | Exists.intro ev hf =>
          hes.2 e (hrem.2 e ev hf.1 (Exists.intro t hthr))))

/-- **Complete-run trace inclusion (non-`SeqCst` `ORC11` fragment),
conditional on the memory-safety layer.** Under the hypotheses of
`rc11_orc11_consistent_admitted_by_conc`, with `done0` holding only `init`
writes, some operational run from `s0` executes every thread event of `g`.
-/
theorem rc11_orc11_consistent_complete_run_admitted {g : ExecGraph}
    {emb : MoEmbedding g} {lay : ConcLayout}
    {I : (EventId → Prop) → ConcurrentState → Prop}
    {done0 : EventId → Prop} {s0 : ConcurrentState}
    (hcons : Orc11Consistent g) (hI : MemLayerInv g emb lay I)
    (hsim0 : ConcRc11SimRel g emb lay done0 s0) (hI0 : I done0 s0)
    (hc0 : PoClosed g done0) (hd0 : ∀ e, done0 e → isInit g e) :
    ∃ es s', Orc11Run g emb lay s0 es s' ∧
      ConcRc11SimRel g emb lay (ExtendAll done0 es) s' ∧
      ∀ e t, ThreadOf g e t → ExtendAll done0 es e :=
  match orc11_complete_schedule_exists hcons done0 hd0 with
  | Exists.intro es hes =>
    match rc11_orc11_consistent_admitted_by_conc hcons hI hsim0 hI0 hc0 es
        hes.1 with
    | Exists.intro s' h =>
      Exists.intro es (Exists.intro s'
        (And.intro h.1 (And.intro h.2 hes.2)))

/-! ## 22. Fence-Only Graphs: an Unconditional Instance

For graphs whose thread events are all fences the layer invariant is just
the existence of thread slots, which `initConcStateCore` states can supply.
This instantiates `MemLayerInv` and shows that the hypotheses of the run
theorems are satisfiable. It says nothing about memory accesses. -/

private theorem listGet?_listSet_some {α : Type} (v : α) :
    ∀ (xs : List α) (i j : Nat) (x : α), listGet? xs j = some x →
      ∃ y, listGet? (listSet xs i v) j = some y
  | [], _, _, _, h => nomatch h
  | _ :: _, 0, 0, _, _ => Exists.intro v rfl
  | _ :: _, 0, _ + 1, x, h => Exists.intro x h
  | _ :: _, _ + 1, 0, x, h => Exists.intro x h
  | _ :: ys, i + 1, j + 1, x, h => listGet?_listSet_some v ys i j x h

/-- Every thread that has an event in `g` has a thread slot in `s`. -/
def ThreadSlots (g : ExecGraph) (s : ConcurrentState) : Prop :=
  ∀ e t, ThreadOf g e t → ∃ th, listGet? s.threads t = some th

/-- Labelled transitions keep every thread slot. -/
theorem threadSlots_step {g : ExecGraph} {emb : MoEmbedding g}
    {lay : ConcLayout} {e : EventId} {s s' : ConcurrentState}
    (hstep : Orc11EvStep g emb lay e s s') (hs : ThreadSlots g s) :
    ThreadSlots g s' := by
  intro e' t' ht'
  cases hs e' t' ht' with
  | intro th0 h0 =>
    cases hstep <;> exact listGet?_listSet_some _ _ _ _ _ h0

private theorem initThreads_slot :
    ∀ (fs : List (List FrameState)) (k i : Nat), i < fs.length →
      ∃ th, listGet? (initConcThreadsAux k fs) i = some th
  | [], _, _, h => absurd h (Nat.not_lt_zero _)
  | _ :: _, _, 0, _ => Exists.intro _ rfl
  | _ :: rest, k, i + 1, h =>
    initThreads_slot rest (k + 1) i (Nat.lt_of_succ_lt_succ h)

/-- `initConcStateCore` creates one thread slot per frame stack, so its
states have a slot for every thread of `g` when the thread identifiers of
`g` are below the number of frame stacks. -/
theorem threadSlots_init {g : ExecGraph} {cm : CallerMemory}
    {frames : List (List FrameState)} {s0 : ConcurrentState}
    (h : Trusted.Concurrency.initConcStateCore cm frames = .ok s0)
    (hT : ∀ e t, ThreadOf g e t → t < frames.length) :
    ThreadSlots g s0 := by
  unfold Trusted.Concurrency.initConcStateCore at h
  cases hc : (!Trusted.MirSemantics.validCallerMemory cm ||
      frames.isEmpty) with
  | true => rw [hc] at h; nomatch h
  | false =>
    rw [hc] at h
    injection h with h
    subst h
    exact fun e t ht => initThreads_slot frames 0 t (hT e t ht)

/-- All thread events of `g` are fences. -/
def FenceOnly (g : ExecGraph) : Prop :=
  ∀ e t, ThreadOf g e t →
    ∃ ev ord, g.findEvent? e = some ev ∧ ev.label = .fence ord

/-- On a fence-only graph, thread slots form a layer invariant. -/
theorem memLayerInv_fenceOnly {g : ExecGraph} {emb : MoEmbedding g}
    {lay : ConcLayout} (hf : FenceOnly g) :
    MemLayerInv g emb lay (fun _ s => ThreadSlots g s) :=
  { ready := fun _ _ e _ hi _ hen =>
      match hen.isThread with
      | Exists.intro t hthr =>
        match hi e t hthr, hf e t hthr with
        | Exists.intro _ hth, Exists.intro _ (Exists.intro _ h) =>
          LayerReady.fence hth hthr h.1 h.2
    step := fun _ _ _ _ _ hi _ _ hstep => threadSlots_step hstep hi }

/-- **Unconditional complete-run trace inclusion for fence-only graphs.**
From a state built by `initConcStateCore` with a frame stack for every
thread of `g`, some operational run executes every thread event of an
`Orc11Consistent` fence-only graph and ends in a related state. No layer
hypothesis remains. -/
theorem orc11_fenceOnly_complete_run_admitted {g : ExecGraph}
    {emb : MoEmbedding g} {lay : ConcLayout} {cm : CallerMemory}
    {frames : List (List FrameState)} {s0 : ConcurrentState}
    (hcons : Orc11Consistent g) (hf : FenceOnly g)
    (hinit : Trusted.Concurrency.initConcStateCore cm frames = .ok s0)
    (hT : ∀ e t, ThreadOf g e t → t < frames.length) :
    ∃ es s', Orc11Run g emb lay s0 es s' ∧
      ConcRc11SimRel g emb lay (ExtendAll (fun _ => False) es) s' ∧
      ∀ e t, ThreadOf g e t → ExtendAll (fun _ => False) es e :=
  rc11_orc11_consistent_complete_run_admitted hcons
    (memLayerInv_fenceOnly hf) (concRc11SimRel_init hinit)
    (threadSlots_init hinit hT) (poClosed_empty g)
    (fun _ h => False.elim h)

/-! ## 23. Existence of the `mo` Embedding

The rank of a write is the number of events `mo`-before it. `mo` is a
strict order whose edges lie inside the finite event list, so the rank is
strictly monotone, and `Atomicity` with `Coherence` makes the write read by
an RMW its immediate `mo`-predecessor, so the RMW's rank is one more. Counting
uses excluded middle (`Anneal.ClassicalEm.prop_em`). -/

private noncomputable def decOf (c : Prop) : Decidable c :=
  Classical.choice
    (match Anneal.ClassicalEm.prop_em c with
     | Or.inl h => Nonempty.intro (isTrue h)
     | Or.inr h => Nonempty.intro (isFalse h))

private theorem ite_of_pos {c : Prop} (inst : Decidable c) (hc : c)
    (a b : Nat) : @ite Nat c inst a b = a :=
  match inst with
  | isTrue _ => rfl
  | isFalse hn => absurd hc hn

private theorem ite_of_neg {c : Prop} (inst : Decidable c) (hc : ¬ c)
    (a b : Nat) : @ite Nat c inst a b = b :=
  match inst with
  | isTrue h => absurd h hc
  | isFalse _ => rfl

/-- Number of events of `es` whose identifier satisfies `P`. -/
noncomputable def countIds (P : EventId → Prop) : List Event → Nat
  | [] => 0
  | x :: xs =>
    @ite Nat (P x.id) (decOf (P x.id)) (countIds P xs + 1) (countIds P xs)

private theorem countIds_cons_pos (P : EventId → Prop) (x : Event)
    (xs : List Event) (h : P x.id) :
    countIds P (x :: xs) = countIds P xs + 1 :=
  ite_of_pos (decOf (P x.id)) h _ _

private theorem countIds_cons_neg (P : EventId → Prop) (x : Event)
    (xs : List Event) (h : ¬ P x.id) :
    countIds P (x :: xs) = countIds P xs :=
  ite_of_neg (decOf (P x.id)) h _ _

private theorem idInEvents_cons (w : EventId) (x : Event)
    (xs : List Event) :
    idInEvents w (x :: xs) = (Nat.beq x.id w || idInEvents w xs) := rfl

private theorem countIds_le {P Q : EventId → Prop}
    (himp : ∀ x, P x → Q x) :
    ∀ es : List Event, countIds P es ≤ countIds Q es
  | [] => Nat.le_refl 0
  | x :: xs => by
    have ih := countIds_le himp xs
    cases Anneal.ClassicalEm.prop_em (P x.id) with
    | inl hp =>
      rw [countIds_cons_pos P x xs hp,
        countIds_cons_pos Q x xs (himp _ hp)]
      exact Nat.succ_le_succ ih
    | inr hnp =>
      rw [countIds_cons_neg P x xs hnp]
      cases Anneal.ClassicalEm.prop_em (Q x.id) with
      | inl hq =>
        rw [countIds_cons_pos Q x xs hq]
        exact Nat.le_succ_of_le ih
      | inr hnq =>
        rw [countIds_cons_neg Q x xs hnq]
        exact ih

private theorem countIds_lt {P Q : EventId → Prop}
    (himp : ∀ x, P x → Q x) {w : EventId} (hq : Q w) (hnp : ¬ P w) :
    ∀ es : List Event, idInEvents w es = true →
      countIds P es < countIds Q es
  | [], h => nomatch h
  | x :: xs, h => by
    rw [idInEvents_cons] at h
    cases hb : Nat.beq x.id w with
    | true =>
      have heq := nat_eq_of_beq hb
      have hqx : Q x.id := by rw [heq]; exact hq
      have hnpx : ¬ P x.id := by rw [heq]; exact hnp
      rw [countIds_cons_pos Q x xs hqx, countIds_cons_neg P x xs hnpx]
      exact Nat.lt_succ_of_le (countIds_le himp xs)
    | false =>
      rw [hb] at h
      have h' : idInEvents w xs = true := h
      have ih := countIds_lt himp hq hnp xs h'
      cases Anneal.ClassicalEm.prop_em (P x.id) with
      | inl hp =>
        rw [countIds_cons_pos P x xs hp,
          countIds_cons_pos Q x xs (himp _ hp)]
        exact Nat.succ_lt_succ ih
      | inr hnp' =>
        rw [countIds_cons_neg P x xs hnp']
        cases Anneal.ClassicalEm.prop_em (Q x.id) with
        | inl hq' =>
          rw [countIds_cons_pos Q x xs hq']
          exact Nat.lt_trans ih (Nat.lt_succ_self _)
        | inr hnq' =>
          rw [countIds_cons_neg Q x xs hnq']
          exact ih

private theorem countIds_congr {P Q : EventId → Prop} {w : EventId}
    (hiff : ∀ x, x ≠ w → (Q x ↔ P x)) :
    ∀ es : List Event, idInEvents w es = false →
      countIds Q es = countIds P es
  | [], _ => rfl
  | x :: xs, h => by
    rw [idInEvents_cons] at h
    cases hb : Nat.beq x.id w with
    | true =>
      rw [hb] at h
      have h' : true = false := h
      nomatch h'
    | false =>
      rw [hb] at h
      have h' : idInEvents w xs = false := h
      have ih := countIds_congr hiff xs h'
      have hne : x.id ≠ w := fun heq => by
        rw [heq, nat_beq_refl] at hb
        nomatch hb
      cases Anneal.ClassicalEm.prop_em (P x.id) with
      | inl hp =>
        rw [countIds_cons_pos P x xs hp,
          countIds_cons_pos Q x xs ((hiff _ hne).2 hp), ih]
      | inr hnp =>
        rw [countIds_cons_neg P x xs hnp,
          countIds_cons_neg Q x xs (fun hq => hnp ((hiff _ hne).1 hq)), ih]

private theorem countIds_succ {P Q : EventId → Prop} {w : EventId}
    (hiff : ∀ x, x ≠ w → (Q x ↔ P x)) (hq : Q w) (hnp : ¬ P w) :
    ∀ es : List Event, distinctEventIds es → idInEvents w es = true →
      countIds Q es = countIds P es + 1
  | [], _, h => nomatch h
  | x :: xs, hd, h => by
    have hd' : idInEvents x.id xs = false ∧ distinctEventIds xs := hd
    rw [idInEvents_cons] at h
    cases hb : Nat.beq x.id w with
    | true =>
      have heq := nat_eq_of_beq hb
      have hqx : Q x.id := by rw [heq]; exact hq
      have hnpx : ¬ P x.id := by rw [heq]; exact hnp
      have hnot : idInEvents w xs = false := by rw [← heq]; exact hd'.1
      rw [countIds_cons_pos Q x xs hqx, countIds_cons_neg P x xs hnpx,
        countIds_congr hiff xs hnot]
    | false =>
      rw [hb] at h
      have h' : idInEvents w xs = true := h
      have ih := countIds_succ hiff hq hnp xs hd'.2 h'
      have hne : x.id ≠ w := fun heq => by
        rw [heq, nat_beq_refl] at hb
        nomatch hb
      cases Anneal.ClassicalEm.prop_em (P x.id) with
      | inl hp =>
        rw [countIds_cons_pos P x xs hp,
          countIds_cons_pos Q x xs ((hiff _ hne).2 hp), ih]
      | inr hnp' =>
        rw [countIds_cons_neg P x xs hnp',
          countIds_cons_neg Q x xs (fun hq' => hnp' ((hiff _ hne).1 hq')),
          ih]

private theorem idInEvents_of_find :
    ∀ (es : List Event) (e : EventId) (ev : Event),
      findEventInList es e = some ev → idInEvents e es = true
  | [], _, _, h => nomatch h
  | x :: xs, e, ev, h => by
    rw [idInEvents_cons]
    cases hb : Nat.beq x.id e with
    | true => rfl
    | false =>
      have e1 : findEventInList (x :: xs) e =
          (if Nat.beq x.id e then some x else findEventInList xs e) := rfl
      rw [e1, hb] at h
      have h' : findEventInList xs e = some ev := h
      exact idInEvents_of_find xs e ev h'

private theorem label_isWrite_of_isRmw :
    ∀ lbl : EventLabel, lbl.isRmw = true → lbl.isWrite = true
  | .init _ _, h => nomatch h
  | .read _ _ _, h => nomatch h
  | .write _ _ _, h => nomatch h
  | .rmw _ _ _ _, _ => rfl
  | .fence _, h => nomatch h
  | .futexWait _ _ _, h => nomatch h
  | .futexWake _ _, h => nomatch h

/-- An RMW event is a write. -/
theorem isWrite_of_isRmw {g : ExecGraph} {u : EventId} (h : isRmw g u) :
    isWrite g u :=
  match h with
  | Exists.intro ev h =>
    Exists.intro ev (And.intro h.1 (label_isWrite_of_isRmw _ h.2))

/-- An `rf` edge relates events on the same location. -/
theorem sameLoc_of_rf {g : ExecGraph} (hwf : WellFormedExec g)
    {w r : EventId} (hrf : g.rf w r) : sameLoc g w r :=
  match hwf.rfValid w r hrf with
  | Exists.intro evW (Exists.intro evR (Exists.intro l
      (Exists.intro _ h))) =>
    Exists.intro evW (Exists.intro evR (Exists.intro l
      (And.intro h.1 (And.intro h.2.1
        (And.intro h.2.2.2.2.1 h.2.2.2.2.2.1)))))

private theorem sameLoc_join {g : ExecGraph} {a b c : EventId}
    (h1 : sameLoc g a c) (h2 : sameLoc g b c) : sameLoc g a b :=
  match h1, h2 with
  | Exists.intro ea (Exists.intro ec (Exists.intro l h1)),
    Exists.intro eb (Exists.intro ec' (Exists.intro l' h2)) => by
    have heq : some ec = some ec' := Eq.trans (Eq.symm h1.2.1) h2.2.1
    injection heq with heq
    subst heq
    have hl : some l = some l' := Eq.trans (Eq.symm h1.2.2.2) h2.2.2.2
    injection hl with hl
    subst hl
    exact Exists.intro ea (Exists.intro eb (Exists.intro l
      (And.intro h1.1 (And.intro h2.1 (And.intro h1.2.2.1 h2.2.2.1)))))

/-- An RMW is `mo`-after the write it reads (`Coherence`: `irrefl eco`). -/
theorem mo_of_rf_rmw {g : ExecGraph} (hcons : Orc11Consistent g)
    {w u : EventId} (hrf : g.rf w u) (hu : isRmw g u) : g.mo w u := by
  cases Nat.decEq w u with
  | isTrue heq =>
    subst heq
    exact False.elim
      (hcons.coherence.2 w (Rel.tc.single (Or.inl hrf)))
  | isFalse hne =>
    cases hcons.wf.moTotalPerLoc w u (isWrite_of_rf hcons.wf hrf)
        (isWrite_of_isRmw hu) (sameLoc_of_rf hcons.wf hrf) hne with
    | inl h => exact h
    | inr h =>
      exact False.elim (hcons.coherence.2 u
        (Rel.tc.step (Or.inr (Or.inl h)) (Rel.tc.single (Or.inl hrf))))

/-- **Immediate `mo`-predecessor.** Under `Atomicity`, the writes `mo`-before
an RMW, other than the write it reads, are exactly the writes `mo`-before
that write. -/
theorem mo_pred_rmw_iff {g : ExecGraph} (hcons : Orc11Consistent g)
    {w u x : EventId} (hrf : g.rf w u) (hu : isRmw g u) (hne : x ≠ w) :
    g.mo x u ↔ g.mo x w :=
  Iff.intro
    (fun hxu => by
      have hv := hcons.wf.moValid x u hxu
      cases hcons.wf.moTotalPerLoc x w hv.1 (isWrite_of_rf hcons.wf hrf)
          (sameLoc_join hv.2.2 (sameLoc_of_rf hcons.wf hrf)) hne with
      | inl h => exact h
      | inr h =>
        have hux : u ≠ x := fun heq => by
          subst heq
          exact hcons.wf.moIrrefl _ hxu
        exact False.elim (hcons.atomicity u u
          (And.intro (And.intro hu rfl)
            (Exists.intro x (And.intro
              (Exists.intro w (And.intro hrf (And.intro h hux))) hxu)))))
    (fun hxw => hcons.wf.moTrans x w u hxw (mo_of_rf_rmw hcons hrf hu))

/-- `mo` rank of `w`: the number of events of `g` that are `mo`-before `w`.
-/
noncomputable def moRank (g : ExecGraph) (w : EventId) : Nat :=
  countIds (fun x => g.mo x w) g.events

/-- **Existence of the `mo` embedding.** Every `Orc11Consistent` graph has
a `MoEmbedding`, given by `moRank`. This discharges the embedding
hypothesis of the simulation theorems. -/
noncomputable def moEmbeddingOfConsistent {g : ExecGraph}
    (hcons : Orc11Consistent g) : MoEmbedding g :=
  { rank := moRank g
    mono := fun w1 w2 h =>
      match (hcons.wf.moValid w1 w2 h).1 with
      | Exists.intro ev hev =>
        countIds_lt (P := fun x => g.mo x w1) (Q := fun x => g.mo x w2)
          (fun x hx => hcons.wf.moTrans x w1 w2 hx h) h
          (hcons.wf.moIrrefl w1) g.events
          (idInEvents_of_find g.events w1 ev hev.1)
    rmwAdj := fun w u hrf hu =>
      match isWrite_of_rf hcons.wf hrf with
      | Exists.intro ev hev =>
        countIds_succ (P := fun x => g.mo x w) (Q := fun x => g.mo x u)
          (fun _ hne => mo_pred_rmw_iff hcons hrf hu hne)
          (mo_of_rf_rmw hcons hrf hu) (hcons.wf.moIrrefl w) g.events
          hcons.wf.distinctIds (idInEvents_of_find g.events w ev hev.1) }

end Anneal.MirCorrespondence.ConcRc11Sim
