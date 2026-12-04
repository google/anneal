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

@[expose] public section

namespace Anneal.WmmIsa.Rc11Mca

/-!
# Declarative `RC11 + P0982R1 + P0668R5 + MCA` Model (`Anneal.WmmIsa.Rc11Mca`)

SC constraints are derived directly from `po`, `rf`, `mo`, `hb`, and event
attributes following Lahav et al. (PLDI 2017), WG21 P0668R5, and WG21 P0982R1;
`ExecutionGraph` carries no free external SC-order field:

1. **P0982R1 Release Sequences (`ReleaseSeq`):** Starts at an atomic write and
   extends strictly through `rf ; [RMW]` chains (no same-thread discrete store
   extension).
2. **C++20 `P0668R5` `psc_base ∪ psc_f` (`PscBase`, `PscFence`,
   `ScConsistentP0668`):**
   - `scb := po ∪ ((po \ loc) ; hb ; (po \ loc)) ∪ (hb ∩ loc) ∪ mo ∪ fr`
   - `psc_base := ([SC_acc] ∪ ([F_sc] ; hb?)) ; scb ;`
     `([SC_acc] ∪ (hb? ; [F_sc]))`
   - `psc_f := [F_sc] ; (hb ∪ (hb ; eco ; hb)) ; [F_sc]`
3. **MCA SC-Read Visibility (`McaScReadVis`, `ConsistentRc11Mca`):**
   Adds `([SC] ; fr ; rfe ; [SC])` to the `psc` acyclicity relation:
   `acyclic(psc_base ∪ psc_f ∪ ([SC] ; fr ; rfe ; [SC]))`.
   This matches `x86-TSO`, `ARMv8-A MCA`, and `RVWMO` on
   `IRIW+rlx_writes+sc_reads (1, 0, 1, 0)` (forbidden under `Rc11Mca` and
   multi-copy-atomic operational semantics, allowed under non-MCA C++20
   `P0668R5`), while preserving `SB+sc_acq (0, 0)` and forbidding `SB+sc (0, 0)`
   and `IRIW+sc (1, 0, 1, 0)`. Note that `ConsistentRc11Mca` is strictly
   stronger than C++20/Rust (`ConsistentRc11`) and applies to multi-copy-atomic
   hardware targets (`x86-TSO`, `ARMv8-A`, `RVWMO`); language-level or non-MCA
   (`POWER`, `ARMv7`) reasoning should use `ConsistentRc11`.
-/

/-! ## 1. Orderings, Events, and Relation Combinators -/

/-- Atomic memory ordering tags matching C++20 / Rust `core::sync::atomic`. -/
inductive MemOrder where
  | relaxed
  | acquire
  | release
  | acqRel
  | seqCst

/-- Event identifier in a finite candidate execution graph. -/
abbrev EventId := Nat

/-- Location identifier. -/
abbrev LocId := Nat

/-- Thread identifier (`0` reserved for initialization writes). -/
abbrev ThreadId := Nat

/-- Binary relation over `α`. -/
abbrev Rel (α : Type) := α → α → Prop

/-- Event kinds in a declarative RC11 execution graph. -/
inductive EventKind where
  | initWrite
  | naRead
  | naWrite
  | atomicLoad (ord : MemOrder)
  | atomicStore (ord : MemOrder)
  | atomicRmw (ord : MemOrder)
  | fence (ord : MemOrder)
  | futexWaitMatch
  | futexWaitMismatch
  | futexWake

/-- Candidate memory/synchronization event. -/
structure MemEvent where
  id : EventId
  tid : ThreadId
  kind : EventKind
  loc? : Option LocId
  valRead? : Option Nat
  valWritten? : Option Nat

def isReadKind : EventKind → Bool
  | .naRead | .atomicLoad _ | .atomicRmw _
  | .futexWaitMatch | .futexWaitMismatch => true
  | _ => false

def isWriteKind : EventKind → Bool
  | .initWrite | .naWrite | .atomicStore _ | .atomicRmw _ => true
  | _ => false

def isInitWriteKind : EventKind → Bool
  | .initWrite => true
  | _ => false

def isRmwKind : EventKind → Bool
  | .atomicRmw _ => true
  | _ => false

def isAtomicAccessKind : EventKind → Bool
  | .atomicLoad _ | .atomicStore _ | .atomicRmw _
  | .futexWaitMatch | .futexWaitMismatch => true
  | _ => false

def isFenceKind : EventKind → Bool
  | .fence _ => true
  | _ => false

def hasReleaseOrd : EventKind → Bool
  | .atomicStore .release | .atomicStore .seqCst
  | .atomicRmw .release | .atomicRmw .acqRel | .atomicRmw .seqCst
  | .fence .release | .fence .acqRel | .fence .seqCst => true
  | _ => false

def hasAcquireOrd : EventKind → Bool
  | .atomicLoad .acquire | .atomicLoad .seqCst
  | .atomicRmw .acquire | .atomicRmw .acqRel | .atomicRmw .seqCst
  | .fence .acquire | .fence .acqRel | .fence .seqCst => true
  | _ => false

def hasSeqCstOrd : EventKind → Bool
  | .atomicLoad .seqCst | .atomicStore .seqCst
  | .atomicRmw .seqCst | .fence .seqCst => true
  | _ => false

def isSeqCstAccessKind (k : EventKind) : Bool :=
  hasSeqCstOrd k && !isFenceKind k

def isSeqCstFenceKind (k : EventKind) : Bool :=
  hasSeqCstOrd k && isFenceKind k

def relUnion {α : Type} (r1 r2 : Rel α) : Rel α :=
  fun x y => r1 x y ∨ r2 x y

def relComp {α : Type} (r1 r2 : Rel α) : Rel α :=
  fun x z => ∃ y, r1 x y ∧ r2 y z

/-- Non-empty transitive closure `r⁺`. -/
inductive RelTransGen {α : Type} (r : Rel α) : Rel α where
  | single {x y : α} : r x y → RelTransGen r x y
  | tail {x y z : α} : RelTransGen r x y → r y z → RelTransGen r x z

/-- Reflexive-transitive closure `r*`. -/
inductive RelReflTransGen {α : Type} (r : Rel α) : Rel α where
  | refl (x : α) : RelReflTransGen r x x
  | tail {x y z : α} : RelReflTransGen r x y → r y z → RelReflTransGen r x z

def RelIrreflexive {α : Type} (r : Rel α) : Prop :=
  ∀ x : α, ¬ r x x

def RelAcyclic {α : Type} (r : Rel α) : Prop :=
  RelIrreflexive (RelTransGen r)

theorem relTransGen_trans {α : Type} {r : Rel α} {x y z : α}
    (h1 : RelTransGen r x y) (h2 : RelTransGen r y z) :
    RelTransGen r x z :=
  match h2 with
  | .single hyz => .tail h1 hyz
  | .tail h2' hwz => .tail (relTransGen_trans h1 h2') hwz

/-! ## 2. Candidate Execution Graphs and Derived Relations -/

/-- Candidate declarative execution graph. `PscBase`, `PscFence`, and
`McaScReadVis` derive SC constraints directly from `po`, `rf`, `mo`, `hb`, and
event attributes; the graph carries no free SC-order field. -/
structure ExecutionGraph where
  events : List MemEvent
  eventOf : EventId → Option MemEvent
  po : Rel EventId
  rf : Rel EventId
  mo : Rel EventId
  futexSync : Rel EventId

def EventHasKind (G : ExecutionGraph) (eid : EventId)
    (pred : EventKind → Bool) : Prop :=
  ∃ ev, G.eventOf eid = some ev ∧ pred ev.kind = true

def SameLoc (G : ExecutionGraph) (a b : EventId) : Prop :=
  ∃ ea eb l,
    G.eventOf a = some ea ∧
    G.eventOf b = some eb ∧
    ea.loc? = some l ∧
    eb.loc? = some l

/-- C++20 `P0982R1` RMW-only release sequence `rs`: starts at any write `w`
and extends strictly via `rf ; [RMW]`. -/
inductive ReleaseSeq (G : ExecutionGraph) : Rel EventId where
  | refl {w : EventId} :
      EventHasKind G w isWriteKind →
      ReleaseSeq G w w
  | rmwStep {w w1 w2 : EventId} :
      ReleaseSeq G w w1 →
      G.rf w1 w2 →
      EventHasKind G w2 isRmwKind →
      ReleaseSeq G w w2

def ReleaseSeqRf (G : ExecutionGraph) (w r : EventId) : Prop :=
  ∃ w', ReleaseSeq G w w' ∧ G.rf w' r

/-- Synchronizes-with (`sw`) over atomic `rs ; rf` pairs, release/acquire
fences, and matched futex wake/wait pairs. -/
def SyncWith (G : ExecutionGraph) (a b : EventId) : Prop :=
  (EventHasKind G a hasReleaseOrd ∧ ¬ EventHasKind G a isFenceKind ∧
    ReleaseSeqRf G a b ∧
    EventHasKind G b hasAcquireOrd ∧ ¬ EventHasKind G b isFenceKind) ∨
  (EventHasKind G a isFenceKind ∧ EventHasKind G a hasReleaseOrd ∧
    (∃ w, G.po a w ∧ EventHasKind G w isAtomicAccessKind ∧ ReleaseSeqRf G w b) ∧
    EventHasKind G b hasAcquireOrd ∧ ¬ EventHasKind G b isFenceKind) ∨
  (EventHasKind G a hasReleaseOrd ∧ ¬ EventHasKind G a isFenceKind ∧
    (∃ r, ReleaseSeqRf G a r ∧ EventHasKind G r isAtomicAccessKind ∧ G.po r b) ∧
    EventHasKind G b isFenceKind ∧ EventHasKind G b hasAcquireOrd) ∨
  (EventHasKind G a isFenceKind ∧ EventHasKind G a hasReleaseOrd ∧
    (∃ w r, G.po a w ∧ EventHasKind G w isAtomicAccessKind ∧
      ReleaseSeqRf G w r ∧ EventHasKind G r isAtomicAccessKind ∧ G.po r b) ∧
    EventHasKind G b isFenceKind ∧ EventHasKind G b hasAcquireOrd) ∨
  G.futexSync a b

/-- Happens-before `hb = (po ∪ sw)⁺`. -/
def HappensBefore (G : ExecutionGraph) : Rel EventId :=
  RelTransGen (relUnion G.po (SyncWith G))

/-- Reads-before / from-read `fr = (rf⁻¹ ; mo) \ id` (excluding identity so
single-event RMWs reading from their `mo`-predecessor never form trivial
self-loops). -/
def FrEdge (G : ExecutionGraph) (r w' : EventId) : Prop :=
  ∃ w, G.rf w r ∧ G.mo w w' ∧ r ≠ w'

/-- Single-step extended coherence `rf ∪ mo ∪ fr`. -/
def EcoStep (G : ExecutionGraph) : Rel EventId :=
  relUnion G.rf (relUnion G.mo (FrEdge G))

/-- Extended coherence `eco = (rf ∪ mo ∪ fr)⁺`. -/
def EcoOrder (G : ExecutionGraph) : Rel EventId :=
  RelTransGen (EcoStep G)

/-- `hb ; eco?` relation checked for coherence irreflexivity. -/
def HbEcoOpt (G : ExecutionGraph) (x y : EventId) : Prop :=
  HappensBefore G x y ∨ relComp (HappensBefore G) (EcoOrder G) x y

/-- `po \ loc`: program-order edge between distinct or non-memory locations. -/
def PoNeqLoc (G : ExecutionGraph) (a b : EventId) : Prop :=
  G.po a b ∧ ¬ SameLoc G a b

/-- `hb ∩ loc`: happens-before edge between same-location accesses. -/
def HbSameLoc (G : ExecutionGraph) (a b : EventId) : Prop :=
  HappensBefore G a b ∧ SameLoc G a b

/-- `P0668R5` / `RC11` SC-before base relation:
`scb := po ∪ ((po \ loc) ; hb ; (po \ loc)) ∪ (hb ∩ loc) ∪ mo ∪ fr`. -/
def ScbRel (G : ExecutionGraph) (a b : EventId) : Prop :=
  G.po a b ∨
  (∃ x y, PoNeqLoc G a x ∧ HappensBefore G x y ∧ PoNeqLoc G y b) ∨
  HbSameLoc G a b ∨
  G.mo a b ∨
  FrEdge G a b

/-- Left fence-extension `( [SC_acc] ∪ ([F_sc] ; hb?) )`. -/
def PscLeft (G : ExecutionGraph) (a x : EventId) : Prop :=
  (a = x ∧ EventHasKind G a isSeqCstAccessKind) ∨
  (EventHasKind G a isSeqCstFenceKind ∧ (a = x ∨ HappensBefore G a x))

/-- Right fence-extension `( [SC_acc] ∪ (hb? ; [F_sc]) )`. -/
def PscRight (G : ExecutionGraph) (y b : EventId) : Prop :=
  (y = b ∧ EventHasKind G b isSeqCstAccessKind) ∨
  (EventHasKind G b isSeqCstFenceKind ∧ (y = b ∨ HappensBefore G y b))

/-- C++20 `P0668R5` `psc_base`: `PscLeft ; scb ; PscRight`. -/
def PscBase (G : ExecutionGraph) (a b : EventId) : Prop :=
  ∃ x y, PscLeft G a x ∧ ScbRel G x y ∧ PscRight G y b

/-- C++20 `P0668R5` `psc_f`: `[F_sc] ; (hb ∪ hb ; eco ; hb) ; [F_sc]`. -/
def PscFence (G : ExecutionGraph) (a b : EventId) : Prop :=
  EventHasKind G a isSeqCstFenceKind ∧
  EventHasKind G b isSeqCstFenceKind ∧
  (HappensBefore G a b ∨
    ∃ x y, HappensBefore G a x ∧ EcoOrder G x y ∧ HappensBefore G y b)

/-- External read-from (`rfe`): reads-from edge across distinct threads. -/
def RfExt (G : ExecutionGraph) (w r : EventId) : Prop :=
  G.rf w r ∧ ∃ ew er, G.eventOf w = some ew ∧ G.eventOf r = some er ∧
    ew.tid ≠ er.tid

/-- MCA SC-read visibility edge `[SC] ; fr ; rfe ; [SC]`: enforces
multi-copy-atomic visibility of relaxed/plain writes observed cross-thread by
an `SC` read before another `SC` read observes an older value (while permitting
single-thread store-buffer forwarding `rfi` from unlocked stores on TSO). -/
def McaScReadVis (G : ExecutionGraph) (a b : EventId) : Prop :=
  EventHasKind G a hasSeqCstOrd ∧
  EventHasKind G b hasSeqCstOrd ∧
  ∃ w, FrEdge G a w ∧ RfExt G w b

/-! ## 3. Consistency Predicates (`Rc11P0668` vs. `Rc11Mca`) -/

/-- Coherence (`hb ; eco?` irreflexive). -/
def CoherentRc11 (G : ExecutionGraph) : Prop :=
  RelIrreflexive (HbEcoOpt G)

/-- RMW atomicity (`rf` targeting a single-event RMW must come from its
immediate `mo` predecessor: `mo w r` holds and no `mo`-intervening write
exists). -/
def RmwAtomicityRc11 (G : ExecutionGraph) : Prop :=
  ∀ w r : EventId,
    G.rf w r →
    EventHasKind G r isRmwKind →
    G.mo w r ∧ ¬ (∃ w' : EventId, G.mo w w' ∧ G.mo w' r)

/-- RC11 `no-thin-air` axiom: `(po ∪ rf)⁺` irreflexive. -/
def NoThinAirRc11 (G : ExecutionGraph) : Prop :=
  RelIrreflexive (RelTransGen (relUnion G.po G.rf))

/-- C++20 `P0668R5` SC consistency: `acyclic(psc_base ∪ psc_f)`. -/
def ScConsistentP0668 (G : ExecutionGraph) : Prop :=
  RelAcyclic (relUnion (PscBase G) (PscFence G))

/-- Structural graph well-formedness (`po` intra-thread irreflexive/transitive,
`rf` write-to-read same-location functional & total on reads, and `mo` a strict
total order on same-location writes with every `initWrite` `mo`-minimal per
location, ruling out `CoWR`-from-init cycles). -/
def WellFormedRc11 (G : ExecutionGraph) : Prop :=
  (∀ a b, G.po a b →
    ∃ ea eb, G.eventOf a = some ea ∧ G.eventOf b = some eb ∧
      ea.tid = eb.tid) ∧
  RelIrreflexive G.po ∧
  (∀ a b c, G.po a b → G.po b c → G.po a c) ∧
  (∀ w r, G.rf w r →
    EventHasKind G w isWriteKind ∧ EventHasKind G r isReadKind ∧
      SameLoc G w r) ∧
  (∀ w1 w2 r, G.rf w1 r → G.rf w2 r → w1 = w2) ∧
  (∀ r, EventHasKind G r isReadKind → ∃ w, G.rf w r) ∧
  (∀ w1 w2, G.mo w1 w2 →
    EventHasKind G w1 isWriteKind ∧ EventHasKind G w2 isWriteKind ∧
      SameLoc G w1 w2) ∧
  RelIrreflexive G.mo ∧
  (∀ a b c, G.mo a b → G.mo b c → G.mo a c) ∧
  (∀ a b, a ≠ b →
    EventHasKind G a isWriteKind → EventHasKind G b isWriteKind →
    SameLoc G a b → G.mo a b ∨ G.mo b a) ∧
  (∀ i w, i ≠ w →
    EventHasKind G i isInitWriteKind → EventHasKind G w isWriteKind →
    SameLoc G i w → G.mo i w)

/-- MCA-strengthened SC consistency (`Rc11Mca`):
`acyclic(psc_base ∪ psc_f ∪ ([SC] ; fr ; rfe ; [SC]))`. -/
def ScConsistentMca (G : ExecutionGraph) : Prop :=
  RelAcyclic (relUnion (relUnion (PscBase G) (PscFence G)) (McaScReadVis G))

/-- Spurious-futex-wakeup non-synchronization invariant. -/
def ValidFutexSyncRc11 (G : ExecutionGraph) : Prop :=
  ∀ w r : EventId, G.futexSync w r →
    (∃ ew er, G.eventOf w = some ew ∧ G.eventOf r = some er ∧
      ew.kind = .futexWake ∧ er.kind = .futexWaitMatch)

/-- Un-strengthened declarative `RC11` (`P0668R5` + `P0982R1`). -/
def ConsistentRc11 (G : ExecutionGraph) : Prop :=
  CoherentRc11 G ∧
  RmwAtomicityRc11 G ∧
  NoThinAirRc11 G ∧
  ScConsistentP0668 G ∧
  ValidFutexSyncRc11 G

/-- MCA-strengthened declarative `Rc11Mca` (`ConsistentRc11` with
`ScConsistentMca`). -/
def ConsistentRc11Mca (G : ExecutionGraph) : Prop :=
  CoherentRc11 G ∧
  RmwAtomicityRc11 G ∧
  NoThinAirRc11 G ∧
  ScConsistentMca G ∧
  ValidFutexSyncRc11 G

/-- Well-formed and `ConsistentRc11`. -/
def ValidRc11 (G : ExecutionGraph) : Prop :=
  WellFormedRc11 G ∧ ConsistentRc11 G

/-- Well-formed and `ConsistentRc11Mca`. -/
def ValidRc11Mca (G : ExecutionGraph) : Prop :=
  WellFormedRc11 G ∧ ConsistentRc11Mca G

theorem relTransGen_sub {α : Type} {r1 r2 : Rel α}
    (hSub : ∀ a b, r1 a b → r2 a b) {x y : α}
    (h : RelTransGen r1 x y) : RelTransGen r2 x y :=
  match h with
  | .single h1 => .single (hSub _ _ h1)
  | .tail h1 h2 => .tail (relTransGen_sub hSub h1) (hSub _ _ h2)

/-- Any `ConsistentRc11Mca` execution also satisfies `ConsistentRc11`. -/
theorem consistentRc11_of_mca {G : ExecutionGraph}
    (h : ConsistentRc11Mca G) : ConsistentRc11 G := by
  refine ⟨h.1, h.2.1, h.2.2.1, ?_, h.2.2.2.2⟩
  intro x hx
  exact h.2.2.2.1 x (relTransGen_sub (fun _ _ hStep => Or.inl hStep) hx)

/-! ## 4. General `PscBase` / `McaScReadVis` Structural Theorems -/

/-- Any `po`-ordered pair of `SC` memory accesses is ordered in `PscBase`. -/
theorem pscBase_of_po_sc {G : ExecutionGraph} {a b : EventId}
    (ha : EventHasKind G a isSeqCstAccessKind)
    (hb : EventHasKind G b isSeqCstAccessKind)
    (hPo : G.po a b) : PscBase G a b :=
  ⟨a, b, Or.inl ⟨rfl, ha⟩, Or.inl hPo, Or.inl ⟨rfl, hb⟩⟩

/-- Any `fr`-ordered pair of `SC` memory accesses is ordered in `PscBase`. -/
theorem pscBase_of_fr_sc {G : ExecutionGraph} {a b : EventId}
    (ha : EventHasKind G a isSeqCstAccessKind)
    (hb : EventHasKind G b isSeqCstAccessKind)
    (hFr : FrEdge G a b) : PscBase G a b :=
  ⟨a, b, Or.inl ⟨rfl, ha⟩, Or.inr (Or.inr (Or.inr (Or.inr hFr))), Or.inl ⟨rfl, hb⟩⟩

/-- General `SB+sc (0, 0)` impossibility under `ScConsistentP0668` (and hence
`ConsistentRc11Mca`) for any candidate graph realizing the `SB+sc` dependency
shape. -/
theorem sb_sc_0_0_forbidden {G : ExecutionGraph}
    (hSc : ScConsistentP0668 G)
    {wx wy rx ry : EventId}
    (hwx : EventHasKind G wx isSeqCstAccessKind)
    (hwy : EventHasKind G wy isSeqCstAccessKind)
    (hrx : EventHasKind G rx isSeqCstAccessKind)
    (hry : EventHasKind G ry isSeqCstAccessKind)
    (hPo1 : G.po wx ry)
    (hFr1 : FrEdge G ry wy)
    (hPo2 : G.po wy rx)
    (hFr2 : FrEdge G rx wx) : False := by
  apply hSc wx
  have e1 : relUnion (PscBase G) (PscFence G) wx ry :=
    Or.inl (pscBase_of_po_sc hwx hry hPo1)
  have e2 : relUnion (PscBase G) (PscFence G) ry wy :=
    Or.inl (pscBase_of_fr_sc hry hwy hFr1)
  have e3 : relUnion (PscBase G) (PscFence G) wy rx :=
    Or.inl (pscBase_of_po_sc hwy hrx hPo2)
  have e4 : relUnion (PscBase G) (PscFence G) rx wx :=
    Or.inl (pscBase_of_fr_sc hrx hwx hFr2)
  exact .tail (.tail (.tail (.single e1) e2) e3) e4

/-- General `IRIW+sc (1, 0, 1, 0)` impossibility under `ScConsistentP0668`. -/
theorem iriw_sc_1_0_1_0_forbidden {G : ExecutionGraph}
    (hSc : ScConsistentP0668 G)
    {wx wy r3x r3y r4y r4x : EventId}
    (hwx : EventHasKind G wx isSeqCstAccessKind)
    (hwy : EventHasKind G wy isSeqCstAccessKind)
    (hr3x : EventHasKind G r3x isSeqCstAccessKind)
    (hr3y : EventHasKind G r3y isSeqCstAccessKind)
    (hr4y : EventHasKind G r4y isSeqCstAccessKind)
    (hr4x : EventHasKind G r4x isSeqCstAccessKind)
    (hHb1 : HbSameLoc G wx r3x)
    (hPo3 : G.po r3x r3y)
    (hFr3 : FrEdge G r3y wy)
    (hHb2 : HbSameLoc G wy r4y)
    (hPo4 : G.po r4y r4x)
    (hFr4 : FrEdge G r4x wx) : False := by
  apply hSc wx
  have e1 : PscBase G wx r3x :=
    ⟨wx, r3x, Or.inl ⟨rfl, hwx⟩, Or.inr (Or.inr (Or.inl hHb1)), Or.inl ⟨rfl, hr3x⟩⟩
  have e2 : PscBase G r3x r3y := pscBase_of_po_sc hr3x hr3y hPo3
  have e3 : PscBase G r3y wy := pscBase_of_fr_sc hr3y hwy hFr3
  have e4 : PscBase G wy r4y :=
    ⟨wy, r4y, Or.inl ⟨rfl, hwy⟩, Or.inr (Or.inr (Or.inl hHb2)), Or.inl ⟨rfl, hr4y⟩⟩
  have e5 : PscBase G r4y r4x := pscBase_of_po_sc hr4y hr4x hPo4
  have e6 : PscBase G r4x wx := pscBase_of_fr_sc hr4x hwx hFr4
  exact .tail (.tail (.tail (.tail (.tail (.single (Or.inl e1)) (Or.inl e2))
    (Or.inl e3)) (Or.inl e4)) (Or.inl e5)) (Or.inl e6)

/-- General `IRIW+rlx_writes+sc_reads (1, 0, 1, 0)` impossibility under
`ScConsistentMca` (`Rc11Mca`), even when `wx` and `wy` are `relaxed` stores! -/
theorem iriw_rlx_writes_sc_reads_forbidden {G : ExecutionGraph}
    (hMca : ScConsistentMca G)
    {wx wy r3x r3y r4y r4x : EventId}
    (hr3x : EventHasKind G r3x isSeqCstAccessKind)
    (hr3y : EventHasKind G r3y isSeqCstAccessKind)
    (hr4y : EventHasKind G r4y isSeqCstAccessKind)
    (hr4x : EventHasKind G r4x isSeqCstAccessKind)
    (hSc3x : EventHasKind G r3x hasSeqCstOrd)
    (hSc3y : EventHasKind G r3y hasSeqCstOrd)
    (hSc4y : EventHasKind G r4y hasSeqCstOrd)
    (hSc4x : EventHasKind G r4x hasSeqCstOrd)
    (hPo3 : G.po r3x r3y)
    (hFr3 : FrEdge G r3y wy)
    (hRf4 : RfExt G wy r4y)
    (hPo4 : G.po r4y r4x)
    (hFr4 : FrEdge G r4x wx)
    (hRf3 : RfExt G wx r3x) : False := by
  apply hMca r3x
  have e1 : relUnion (relUnion (PscBase G) (PscFence G)) (McaScReadVis G) r3x r3y :=
    Or.inl (Or.inl (pscBase_of_po_sc hr3x hr3y hPo3))
  have e2 : relUnion (relUnion (PscBase G) (PscFence G)) (McaScReadVis G) r3y r4y :=
    Or.inr ⟨hSc3y, hSc4y, wy, hFr3, hRf4⟩
  have e3 : relUnion (relUnion (PscBase G) (PscFence G)) (McaScReadVis G) r4y r4x :=
    Or.inl (Or.inl (pscBase_of_po_sc hr4y hr4x hPo4))
  have e4 : relUnion (relUnion (PscBase G) (PscFence G)) (McaScReadVis G) r4x r3x :=
    Or.inr ⟨hSc4x, hSc3x, wx, hFr4, hRf3⟩
  exact .tail (.tail (.tail (.single e1) e2) e3) e4

/-- `LB+rlx (1, 1)` is forbidden for arbitrary graphs by `NoThinAirRc11`. -/
theorem lb_1_1_forbidden {G : ExecutionGraph}
    (hNta : NoThinAirRc11 G)
    {r1 w1 r2 w2 : EventId}
    (hPo1 : G.po r1 w1) (hRf1 : G.rf w1 r2)
    (hPo2 : G.po r2 w2) (hRf2 : G.rf w2 r1) : False := by
  apply hNta r1
  exact .tail (.tail (.tail (.single (Or.inl hPo1)) (Or.inr hRf1))
    (Or.inl hPo2)) (Or.inr hRf2)

/-! ## 5. Concrete Witness Controls (`[kernel-checked proof]`) -/

def ev (id tid : Nat) (k : EventKind) (loc? : Option LocId) : MemEvent :=
  { id := id, tid := tid, kind := k, loc? := loc?, valRead? := none, valWritten? := none }

def lookupById : List MemEvent → EventId → Option MemEvent
  | [], _ => none
  | e :: rest, id => if Nat.beq e.id id then some e else lookupById rest id

private theorem bool_and_left_local {a b : Bool} (h : (a && b) = true) :
    a = true := by
  cases a with
  | false => cases b <;> nomatch h
  | true => rfl

private theorem bool_and_right_local {a b : Bool} (h : (a && b) = true) :
    b = true := by
  cases a with
  | false => cases b <;> nomatch h
  | true => exact h

theorem lookupById_forAll :
    ∀ (evs : List MemEvent) (p : MemEvent → Bool),
      List.foldr (fun e acc => p e && acc) true evs = true →
      ∀ id e, lookupById evs id = some e → p e = true
  | [], _, _, _, _, h => by nomatch h
  | hd :: tl, p, hAll, id, e, hLk => by
    dsimp only [List.foldr] at hAll
    have hp : p hd = true := bool_and_left_local hAll
    have htl : List.foldr (fun e acc => p e && acc) true tl = true :=
      bool_and_right_local hAll
    dsimp only [lookupById] at hLk
    cases hEq : Nat.beq hd.id id with
    | true =>
      rw [hEq] at hLk
      injection hLk with hSome
      rw [← hSome]
      exact hp
    | false =>
      rw [hEq] at hLk
      exact lookupById_forAll tl p htl id e hLk

/-- Concrete `IRIW+rlx_writes+sc_reads (1, 0, 1, 0)` witness graph:
`0: init(x=0)`, `1: init(y=0)`, `2: T1 W_rlx(x=1)`, `3: T2 W_rlx(y=1)`,
`4: T3 R_sc(x)=1`, `5: T3 R_sc(y)=0`, `6: T4 R_sc(y)=1`, `7: T4 R_sc(x)=0`. -/
def iriwRlxWritesScReadsEvents : List MemEvent :=
  [ ev 0 0 .initWrite (some 0)
  , ev 1 0 .initWrite (some 1)
  , ev 2 1 (.atomicStore .relaxed) (some 0)
  , ev 3 2 (.atomicStore .relaxed) (some 1)
  , ev 4 3 (.atomicLoad .seqCst) (some 0)
  , ev 5 3 (.atomicLoad .seqCst) (some 1)
  , ev 6 4 (.atomicLoad .seqCst) (some 1)
  , ev 7 4 (.atomicLoad .seqCst) (some 0) ]

def iriwRlxWritesScReadsGraph : ExecutionGraph where
  events := iriwRlxWritesScReadsEvents
  eventOf := lookupById iriwRlxWritesScReadsEvents
  po a b := (a = 4 ∧ b = 5) ∨ (a = 6 ∧ b = 7)
  rf w r := (w = 2 ∧ r = 4) ∨ (w = 1 ∧ r = 5) ∨ (w = 3 ∧ r = 6) ∨ (w = 0 ∧ r = 7)
  mo w1 w2 := (w1 = 0 ∧ w2 = 2) ∨ (w1 = 1 ∧ w2 = 3)
  futexSync _ _ := False

/-- Positive separation: `Rc11Mca` forbids the concrete
`IRIW+rlx_writes+sc_reads (1, 0, 1, 0)` witness graph. -/
theorem iriw_rlx_writes_sc_reads_witness_forbidden_mca :
    ¬ ConsistentRc11Mca iriwRlxWritesScReadsGraph := by
  intro hMca
  exact iriw_rlx_writes_sc_reads_forbidden hMca.2.2.2.1
    (r3x := 4) (r3y := 5) (r4y := 6) (r4x := 7) (wx := 2) (wy := 3)
    ⟨ev 4 3 (.atomicLoad .seqCst) (some 0), rfl, rfl⟩
    ⟨ev 5 3 (.atomicLoad .seqCst) (some 1), rfl, rfl⟩
    ⟨ev 6 4 (.atomicLoad .seqCst) (some 1), rfl, rfl⟩
    ⟨ev 7 4 (.atomicLoad .seqCst) (some 0), rfl, rfl⟩
    ⟨ev 4 3 (.atomicLoad .seqCst) (some 0), rfl, rfl⟩
    ⟨ev 5 3 (.atomicLoad .seqCst) (some 1), rfl, rfl⟩
    ⟨ev 6 4 (.atomicLoad .seqCst) (some 1), rfl, rfl⟩
    ⟨ev 7 4 (.atomicLoad .seqCst) (some 0), rfl, rfl⟩
    (Or.inl ⟨rfl, rfl⟩)
    ⟨1, Or.inr (Or.inl ⟨rfl, rfl⟩), Or.inr ⟨rfl, rfl⟩, fun h => by nomatch h⟩
    ⟨Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)),
      ⟨ev 3 2 (.atomicStore .relaxed) (some 1),
       ev 6 4 (.atomicLoad .seqCst) (some 1), rfl, rfl,
       fun h => by nomatch h⟩⟩
    (Or.inr ⟨rfl, rfl⟩)
    ⟨0, Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩)), Or.inl ⟨rfl, rfl⟩, fun h => by nomatch h⟩
    ⟨Or.inl ⟨rfl, rfl⟩,
      ⟨ev 2 1 (.atomicStore .relaxed) (some 0),
       ev 4 3 (.atomicLoad .seqCst) (some 0), rfl, rfl,
       fun h => by nomatch h⟩⟩

/-- Concrete `SB+sc_acq (0, 0)` witness graph:
`0: init(x=0)`, `1: init(y=0)`, `2: T1 W_sc(x=1)`, `3: T1 R_acq(y)=0`,
`4: T2 W_sc(y=1)`, `5: T2 R_acq(x)=0`.
Because `R_acq` is `acquire` (not `seqCst`), `Rc11Mca` admits `(0, 0)`. -/
def sbScAcqEvents : List MemEvent :=
  [ ev 0 0 .initWrite (some 0)
  , ev 1 0 .initWrite (some 1)
  , ev 2 1 (.atomicStore .seqCst) (some 0)
  , ev 3 1 (.atomicLoad .acquire) (some 1)
  , ev 4 2 (.atomicStore .seqCst) (some 1)
  , ev 5 2 (.atomicLoad .acquire) (some 0) ]

def sbScAcqGraph : ExecutionGraph where
  events := sbScAcqEvents
  eventOf := lookupById sbScAcqEvents
  po a b := (a = 2 ∧ b = 3) ∨ (a = 4 ∧ b = 5)
  rf w r := (w = 1 ∧ r = 3) ∨ (w = 0 ∧ r = 5)
  mo w1 w2 := (w1 = 0 ∧ w2 = 2) ∨ (w1 = 1 ∧ w2 = 4)
  futexSync _ _ := False

private theorem lookupById_sbScAcq_lt6 {id : EventId} {e : MemEvent}
    (h : lookupById sbScAcqEvents id = some e) :
    (id = 0 ∧ e = ev 0 0 .initWrite (some 0)) ∨
    (id = 1 ∧ e = ev 1 0 .initWrite (some 1)) ∨
    (id = 2 ∧ e = ev 2 1 (.atomicStore .seqCst) (some 0)) ∨
    (id = 3 ∧ e = ev 3 1 (.atomicLoad .acquire) (some 1)) ∨
    (id = 4 ∧ e = ev 4 2 (.atomicStore .seqCst) (some 1)) ∨
    (id = 5 ∧ e = ev 5 2 (.atomicLoad .acquire) (some 0)) := by
  cases id with
  | zero =>
    dsimp only [lookupById, sbScAcqEvents] at h
    injection h with hEq; exact Or.inl ⟨rfl, hEq.symm⟩
  | succ n =>
    cases n with
    | zero =>
      dsimp only [lookupById, sbScAcqEvents] at h
      injection h with hEq; exact Or.inr (Or.inl ⟨rfl, hEq.symm⟩)
    | succ n =>
      cases n with
      | zero =>
        dsimp only [lookupById, sbScAcqEvents] at h
        injection h with hEq; exact Or.inr (Or.inr (Or.inl ⟨rfl, hEq.symm⟩))
      | succ n =>
        cases n with
        | zero =>
          dsimp only [lookupById, sbScAcqEvents] at h
          injection h with hEq
          exact Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, hEq.symm⟩)))
        | succ n =>
          cases n with
          | zero =>
            dsimp only [lookupById, sbScAcqEvents] at h
            injection h with hEq
            exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, hEq.symm⟩))))
          | succ n =>
            cases n with
            | zero =>
              dsimp only [lookupById, sbScAcqEvents] at h
              injection h with hEq
              exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, hEq.symm⟩))))
            | succ n =>
              dsimp only [lookupById, sbScAcqEvents] at h
              nomatch h

private theorem sbScAcq_no_fence {a : EventId} :
    ¬ EventHasKind sbScAcqGraph a isFenceKind := by
  intro hF
  cases hF with
  | intro ea hPair =>
    have hCases := lookupById_sbScAcq_lt6 hPair.1
    cases hCases with
    | inl h => rw [h.2] at hPair; exact Bool.noConfusion hPair.2
    | inr r => cases r with
    | inl h => rw [h.2] at hPair; exact Bool.noConfusion hPair.2
    | inr r => cases r with
    | inl h => rw [h.2] at hPair; exact Bool.noConfusion hPair.2
    | inr r => cases r with
    | inl h => rw [h.2] at hPair; exact Bool.noConfusion hPair.2
    | inr r => cases r with
    | inl h => rw [h.2] at hPair; exact Bool.noConfusion hPair.2
    | inr h => rw [h.2] at hPair; exact Bool.noConfusion hPair.2

private theorem sbScAcq_sc_is_2_or_4 {a : EventId}
    (hSc : EventHasKind sbScAcqGraph a hasSeqCstOrd) :
    a = 2 ∨ a = 4 := by
  cases hSc with
  | intro ea hPair =>
    have hCases := lookupById_sbScAcq_lt6 hPair.1
    cases hCases with
    | inl h => rw [h.2] at hPair; exact Bool.noConfusion hPair.2
    | inr r => cases r with
    | inl h => rw [h.2] at hPair; exact Bool.noConfusion hPair.2
    | inr r => cases r with
    | inl h => exact Or.inl h.1
    | inr r => cases r with
    | inl h => rw [h.2] at hPair; exact Bool.noConfusion hPair.2
    | inr r => cases r with
    | inl h => exact Or.inr h.1
    | inr h => rw [h.2] at hPair; exact Bool.noConfusion hPair.2

private theorem sbScAcq_no_scFence {a : EventId}
    (hF : EventHasKind sbScAcqGraph a isSeqCstFenceKind) : False := by
  cases hF with
  | intro ea hPair =>
    exact sbScAcq_no_fence ⟨ea, hPair.1, bool_and_right_local hPair.2⟩
private theorem sbScAcq_scAcc_is_2_or_4 {a : EventId}
    (hSc : EventHasKind sbScAcqGraph a isSeqCstAccessKind) :
    a = 2 ∨ a = 4 := by
  cases hSc with
  | intro ea hPair =>
    exact sbScAcq_sc_is_2_or_4
      ⟨ea, hPair.1, bool_and_left_local hPair.2⟩

private theorem sbScAcq_no_sw {a b : EventId} :
    ¬ SyncWith sbScAcqGraph a b := by
  intro hSw
  cases hSw with
  | inl c1 =>
    cases c1.2.2.1 with
    | intro w' hPair =>
      have hRelA : EventHasKind sbScAcqGraph a hasReleaseOrd := c1.1
      have hW' : w' = 1 ∨ w' = 0 := by
        cases hPair.2 with
        | inl h13 => exact Or.inl h13.1
        | inr h05 => exact Or.inr h05.1
      have hA_eq_w' : a = w' := by
        cases hPair.1 with
        | refl _ => rfl
        | rmwStep _ hRf2 _ =>
          cases hRf2 with
          | inl h13 =>
            cases hRelA with
            | intro ea hEa =>
              exact False.elim (by
                have hRmw := ‹EventHasKind sbScAcqGraph _ isRmwKind›
                cases hRmw with
                | intro er hEr =>
                  rw [h13.2] at hEr
                  dsimp only [sbScAcqGraph, lookupById, sbScAcqEvents] at hEr
                  injection hEr.1 with hEq
                  rw [← hEq] at hEr
                  exact Bool.noConfusion hEr.2)
          | inr h05 =>
            exact False.elim (by
              have hRmw := ‹EventHasKind sbScAcqGraph _ isRmwKind›
              cases hRmw with
              | intro er hEr =>
                rw [h05.2] at hEr
                dsimp only [sbScAcqGraph, lookupById, sbScAcqEvents] at hEr
                injection hEr.1 with hEq
                rw [← hEq] at hEr
                exact Bool.noConfusion hEr.2)
      rw [hA_eq_w'] at hRelA
      cases hRelA with
      | intro ea hEa =>
        cases hW' with
        | inl hw1 =>
          rw [hw1] at hEa
          dsimp only [sbScAcqGraph, lookupById, sbScAcqEvents] at hEa
          injection hEa.1 with hEq; rw [← hEq] at hEa
          exact Bool.noConfusion hEa.2
        | inr hw0 =>
          rw [hw0] at hEa
          dsimp only [sbScAcqGraph, lookupById, sbScAcqEvents] at hEa
          injection hEa.1 with hEq; rw [← hEq] at hEa
          exact Bool.noConfusion hEa.2
  | inr rest =>
    cases rest with
    | inl c2 => exact sbScAcq_no_fence c2.1
    | inr rest2 =>
      cases rest2 with
      | inl c3 => exact sbScAcq_no_fence c3.2.2.2.1
      | inr rest3 =>
        cases rest3 with
        | inl c4 => exact sbScAcq_no_fence c4.1
        | inr hFx => exact hFx

private theorem sbScAcq_hb_iff {a b : EventId}
    (hHb : HappensBefore sbScAcqGraph a b) :
    (a = 2 ∧ b = 3) ∨ (a = 4 ∧ b = 5) := by
  induction hHb with
  | single hStep =>
    cases hStep with
    | inl hPo => exact hPo
    | inr hSw => exact False.elim (sbScAcq_no_sw hSw)
  | tail _ hStep ih =>
    cases hStep with
    | inl hPo =>
      cases ih with
      | inl h23 =>
        cases hPo with
        | inl h => rw [h23.2] at h; nomatch h.1
        | inr h => rw [h23.2] at h; nomatch h.1
      | inr h45 =>
        cases hPo with
        | inl h => rw [h45.2] at h; nomatch h.1
        | inr h => rw [h45.2] at h; nomatch h.1
    | inr hSw => exact False.elim (sbScAcq_no_sw hSw)

private theorem sbScAcq_eco_from_3_or_5 {x y : EventId}
    (hx : x = 3 ∨ x = 5) (hEco : EcoOrder sbScAcqGraph x y) :
    (x = 3 ∧ y = 4) ∨ (x = 5 ∧ y = 2) := by
  induction hEco with
  | single hStep =>
    cases hStep with
    | inl hRf =>
      cases hx with
      | inl h3 =>
        cases hRf with
        | inl h => rw [h3] at h; nomatch h.1
        | inr h => rw [h3] at h; nomatch h.1
      | inr h5 =>
        cases hRf with
        | inl h => rw [h5] at h; nomatch h.1
        | inr h => rw [h5] at h; nomatch h.1
    | inr hMoFr =>
      cases hMoFr with
      | inl hMo =>
        cases hx with
        | inl h3 =>
          cases hMo with
          | inl h => rw [h3] at h; nomatch h.1
          | inr h => rw [h3] at h; nomatch h.1
        | inr h5 =>
          cases hMo with
          | inl h => rw [h5] at h; nomatch h.1
          | inr h => rw [h5] at h; nomatch h.1
      | inr hFr =>
        cases hFr with
        | intro w hPair =>
          cases hPair.1 with
          | inl h13 =>
            cases hPair.2.1 with
            | inl h02 => rw [h13.1] at h02; nomatch h02.1
            | inr h14 => exact Or.inl ⟨h13.2, h14.2⟩
          | inr h05 =>
            cases hPair.2.1 with
            | inl h02 => exact Or.inr ⟨h05.2, h02.2⟩
            | inr h14 => rw [h05.1] at h14; nomatch h14.1
  | tail _ hStep ih =>
    cases ih hx with
    | inl h34 =>
      have hy4 := h34.2
      cases hStep with
      | inl hRf =>
        cases hRf with
        | inl h => rw [hy4] at h; nomatch h.1
        | inr h => rw [hy4] at h; nomatch h.1
      | inr hMoFr =>
        cases hMoFr with
        | inl hMo =>
          cases hMo with
          | inl h => rw [hy4] at h; nomatch h.1
          | inr h => rw [hy4] at h; nomatch h.1
        | inr hFr =>
          cases hFr with
          | intro w hPair =>
            cases hPair.1 with
            | inl h13 => rw [hy4] at h13; nomatch h13.2
            | inr h05 => rw [hy4] at h05; nomatch h05.2
    | inr h52 =>
      have hy2 := h52.2
      cases hStep with
      | inl hRf =>
        cases hRf with
        | inl h => rw [hy2] at h; nomatch h.1
        | inr h => rw [hy2] at h; nomatch h.1
      | inr hMoFr =>
        cases hMoFr with
        | inl hMo =>
          cases hMo with
          | inl h => rw [hy2] at h; nomatch h.1
          | inr h => rw [hy2] at h; nomatch h.1
        | inr hFr =>
          cases hFr with
          | intro w hPair =>
            cases hPair.1 with
            | inl h13 => rw [hy2] at h13; nomatch h13.2
            | inr h05 => rw [hy2] at h05; nomatch h05.2

private theorem sbScAcq_nta_reach {x y : EventId}
    (hTr : RelTransGen (relUnion sbScAcqGraph.po sbScAcqGraph.rf) x y) :
    (x = 0 ∧ y = 5) ∨ (x = 1 ∧ y = 3) ∨ (x = 2 ∧ y = 3) ∨ (x = 4 ∧ y = 5) := by
  induction hTr with
  | single hStep =>
    cases hStep with
    | inl hPo =>
      cases hPo with
      | inl h => exact Or.inr (Or.inr (Or.inl h))
      | inr h => exact Or.inr (Or.inr (Or.inr h))
    | inr hRf =>
      cases hRf with
      | inl h => exact Or.inr (Or.inl h)
      | inr h => exact Or.inl h
  | tail _ hStep ih =>
    cases ih with
    | inl h =>
      cases hStep with
      | inl hPo => cases hPo with | inl h1 => rw [h.2] at h1; nomatch h1.1 | inr h1 => rw [h.2] at h1; nomatch h1.1
      | inr hRf => cases hRf with | inl h1 => rw [h.2] at h1; nomatch h1.1 | inr h1 => rw [h.2] at h1; nomatch h1.1
    | inr r => cases r with
    | inl h =>
      cases hStep with
      | inl hPo => cases hPo with | inl h1 => rw [h.2] at h1; nomatch h1.1 | inr h1 => rw [h.2] at h1; nomatch h1.1
      | inr hRf => cases hRf with | inl h1 => rw [h.2] at h1; nomatch h1.1 | inr h1 => rw [h.2] at h1; nomatch h1.1
    | inr r => cases r with
    | inl h =>
      cases hStep with
      | inl hPo => cases hPo with | inl h1 => rw [h.2] at h1; nomatch h1.1 | inr h1 => rw [h.2] at h1; nomatch h1.1
      | inr hRf => cases hRf with | inl h1 => rw [h.2] at h1; nomatch h1.1 | inr h1 => rw [h.2] at h1; nomatch h1.1
    | inr h =>
      cases hStep with
      | inl hPo => cases hPo with | inl h1 => rw [h.2] at h1; nomatch h1.1 | inr h1 => rw [h.2] at h1; nomatch h1.1
      | inr hRf => cases hRf with | inl h1 => rw [h.2] at h1; nomatch h1.1 | inr h1 => rw [h.2] at h1; nomatch h1.1

/-- Positive control: `SB+sc_acq (0, 0)` IS admitted by `ConsistentRc11Mca`
(because `R_acq` is `acquire` rather than `seqCst`, matching both `RC11` and
multi-copy-atomic hardware semantics). -/
theorem sbScAcq_consistent_mca : ConsistentRc11Mca sbScAcqGraph := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro x hHbEco
    cases hHbEco with
    | inl hHb =>
      cases sbScAcq_hb_iff hHb with
      | inl h => rw [h.1] at h; nomatch h.2
      | inr h => rw [h.1] at h; nomatch h.2
    | inr hComp =>
      cases hComp with
      | intro y hPair =>
        cases sbScAcq_hb_iff hPair.1 with
        | inl h23 =>
          cases sbScAcq_eco_from_3_or_5 (Or.inl h23.2) hPair.2 with
          | inl h34 => rw [h23.1] at h34; nomatch h34.2
          | inr h52 => rw [h23.2] at h52; nomatch h52.1
        | inr h45 =>
          cases sbScAcq_eco_from_3_or_5 (Or.inr h45.2) hPair.2 with
          | inl h34 => rw [h45.2] at h34; nomatch h34.1
          | inr h52 => rw [h45.1] at h52; nomatch h52.2
  · intro w r _ hRmw
    cases hRmw with
    | intro er hPair =>
      have hCases := lookupById_sbScAcq_lt6 hPair.1
      cases hCases with
      | inl h => rw [h.2] at hPair; exact Bool.noConfusion hPair.2
      | inr r1 => cases r1 with
      | inl h => rw [h.2] at hPair; exact Bool.noConfusion hPair.2
      | inr r1 => cases r1 with
      | inl h => rw [h.2] at hPair; exact Bool.noConfusion hPair.2
      | inr r1 => cases r1 with
      | inl h => rw [h.2] at hPair; exact Bool.noConfusion hPair.2
      | inr r1 => cases r1 with
      | inl h => rw [h.2] at hPair; exact Bool.noConfusion hPair.2
      | inr h => rw [h.2] at hPair; exact Bool.noConfusion hPair.2
  · intro x hNta
    cases sbScAcq_nta_reach hNta with
    | inl h => rw [h.1] at h; nomatch h.2
    | inr r => cases r with
    | inl h => rw [h.1] at h; nomatch h.2
    | inr r => cases r with
    | inl h => rw [h.1] at h; nomatch h.2
    | inr h => rw [h.1] at h; nomatch h.2
  · have hEmpty : ∀ a b,
        ¬ relUnion (relUnion (PscBase sbScAcqGraph) (PscFence sbScAcqGraph))
            (McaScReadVis sbScAcqGraph) a b := by
      intro a b hEdge
      cases hEdge with
      | inl hPF =>
        cases hPF with
        | inl hPB =>
          cases hPB with
          | intro x hRest =>
            cases hRest with
            | intro y hTri =>
              have hxEq : x = 2 ∨ x = 4 := by
                cases hTri.1 with
                | inl hAcc =>
                  rw [← hAcc.1]
                  exact sbScAcq_scAcc_is_2_or_4 hAcc.2
                | inr hF => exact False.elim (sbScAcq_no_scFence hF.1)
              have hyEq : y = 2 ∨ y = 4 := by
                cases hTri.2.2 with
                | inl hAcc =>
                  rw [hAcc.1]
                  exact sbScAcq_scAcc_is_2_or_4 hAcc.2
                | inr hF => exact False.elim (sbScAcq_no_scFence hF.1)
              cases hTri.2.1 with
              | inl hPo =>
                cases hyEq with
                | inl h => rw [h] at hPo; cases hPo with | inl h1 => nomatch h1.2 | inr h1 => nomatch h1.2
                | inr h => rw [h] at hPo; cases hPo with | inl h1 => nomatch h1.2 | inr h1 => nomatch h1.2
              | inr r1 => cases r1 with
              | inl hMid =>
                cases hMid with
                | intro p hP =>
                  cases hP with
                  | intro q hQ =>
                    cases sbScAcq_hb_iff hQ.2.1 with
                    | inl h23 =>
                      have hPo2 := hQ.2.2.1
                      rw [h23.2] at hPo2
                      cases hPo2 with | inl h => nomatch h.1 | inr h => nomatch h.1
                    | inr h45 =>
                      have hPo2 := hQ.2.2.1
                      rw [h45.2] at hPo2
                      cases hPo2 with | inl h => nomatch h.1 | inr h => nomatch h.1
              | inr r2 => cases r2 with
              | inl hHbLoc =>
                cases sbScAcq_hb_iff hHbLoc.1 with
                | inl h23 => rw [h23.2] at hyEq; cases hyEq with | inl h => nomatch h | inr h => nomatch h
                | inr h45 => rw [h45.2] at hyEq; cases hyEq with | inl h => nomatch h | inr h => nomatch h
              | inr r3 => cases r3 with
              | inl hMo =>
                cases hxEq with
                | inl h => rw [h] at hMo; cases hMo with | inl h1 => nomatch h1.1 | inr h1 => nomatch h1.1
                | inr h => rw [h] at hMo; cases hMo with | inl h1 => nomatch h1.1 | inr h1 => nomatch h1.1
              | inr hFr =>
                cases hFr with
                | intro w hPair =>
                  cases hxEq with
                  | inl h => rw [h] at hPair; cases hPair.1 with | inl h1 => nomatch h1.2 | inr h1 => nomatch h1.2
                  | inr h => rw [h] at hPair; cases hPair.1 with | inl h1 => nomatch h1.2 | inr h1 => nomatch h1.2
        | inr hPFen => exact sbScAcq_no_scFence hPFen.1
      | inr hMcaVis =>
        cases sbScAcq_sc_is_2_or_4 hMcaVis.1 with
        | inl h2 =>
          rw [h2] at hMcaVis
          cases hMcaVis.2.2 with
          | intro w hPair =>
            cases hPair.1 with
            | intro w0 hP0 =>
              cases hP0.1 with | inl h => nomatch h.2 | inr h => nomatch h.2
        | inr h4 =>
          rw [h4] at hMcaVis
          cases hMcaVis.2.2 with
          | intro w hPair =>
            cases hPair.1 with
            | intro w0 hP0 =>
              cases hP0.1 with | inl h => nomatch h.2 | inr h => nomatch h.2
    intro x hx
    cases hx with
    | single h => exact hEmpty x x h
    | tail _ h => exact hEmpty _ x h
  · intro _ _ hFx; exact False.elim hFx

private theorem iriw_no_fence {a : EventId} :
    ¬ EventHasKind iriwRlxWritesScReadsGraph a isFenceKind := by
  intro hF
  cases hF with
  | intro ea hPair =>
    have hFalse := lookupById_forAll iriwRlxWritesScReadsEvents
      (fun e => !isFenceKind e.kind) rfl a ea hPair.1
    rw [hPair.2] at hFalse
    exact Bool.noConfusion hFalse

private theorem iriw_no_scFence {a : EventId}
    (hF : EventHasKind iriwRlxWritesScReadsGraph a isSeqCstFenceKind) : False := by
  cases hF with
  | intro ea hPair => exact iriw_no_fence ⟨ea, hPair.1, bool_and_right_local hPair.2⟩

private theorem iriw_no_rmw {a : EventId} :
    ¬ EventHasKind iriwRlxWritesScReadsGraph a isRmwKind := by
  intro hR
  cases hR with
  | intro ea hPair =>
    have hFalse := lookupById_forAll iriwRlxWritesScReadsEvents
      (fun e => !isRmwKind e.kind) rfl a ea hPair.1
    rw [hPair.2] at hFalse
    exact Bool.noConfusion hFalse

private theorem iriw_no_rel {a : EventId} :
    ¬ EventHasKind iriwRlxWritesScReadsGraph a hasReleaseOrd := by
  intro hR
  cases hR with
  | intro ea hPair =>
    have hFalse := lookupById_forAll iriwRlxWritesScReadsEvents
      (fun e => !hasReleaseOrd e.kind) rfl a ea hPair.1
    rw [hPair.2] at hFalse
    exact Bool.noConfusion hFalse

private theorem lookupById_id_eq :
    ∀ (evs : List MemEvent) (id : EventId) (e : MemEvent),
      lookupById evs id = some e → e.id = id
  | [], _, _, h => by nomatch h
  | hd :: tl, id, e, h => by
    dsimp only [lookupById] at h
    cases hB : Nat.beq hd.id id with
    | true =>
      rw [hB] at h
      injection h with hS
      rw [← hS]
      exact Nat.eq_of_beq_eq_true hB
    | false =>
      rw [hB] at h
      exact lookupById_id_eq tl id e h

private theorem iriw_scAcc_ids {a : EventId}
    (hSc : EventHasKind iriwRlxWritesScReadsGraph a isSeqCstAccessKind) :
    Nat.ble 4 a = true := by
  cases hSc with
  | intro ea hPair =>
    have hProp := lookupById_forAll iriwRlxWritesScReadsEvents
      (fun e => !isSeqCstAccessKind e.kind || Nat.ble 4 e.id) rfl a ea hPair.1
    have hId := lookupById_id_eq iriwRlxWritesScReadsEvents a ea hPair.1
    rw [hPair.2] at hProp
    have hSimp : (!true || Nat.ble 4 ea.id) = Nat.ble 4 ea.id := rfl
    rw [hSimp] at hProp
    rw [← hId]
    exact hProp

private theorem iriw_no_sw {a b : EventId} :
    ¬ SyncWith iriwRlxWritesScReadsGraph a b := by
  intro hSw
  cases hSw with
  | inl c1 =>
    cases c1.2.2.1 with
    | intro w' hPair =>
      cases hPair.1 with
      | refl _ => exact iriw_no_rel c1.1
      | rmwStep _ _ hRmw => exact iriw_no_rmw hRmw
  | inr rest =>
    cases rest with
    | inl c2 => exact iriw_no_fence c2.1
    | inr rest =>
      cases rest with
      | inl c3 => exact iriw_no_fence c3.2.2.2.1
      | inr rest =>
        cases rest with
        | inl c4 => exact iriw_no_fence c4.1
        | inr hFx => exact hFx

private theorem iriw_hb_iff {a b : EventId}
    (hHb : HappensBefore iriwRlxWritesScReadsGraph a b) :
    (a = 4 ∧ b = 5) ∨ (a = 6 ∧ b = 7) := by
  induction hHb with
  | single hStep =>
    cases hStep with
    | inl hPo => exact hPo
    | inr hSw => exact False.elim (iriw_no_sw hSw)
  | tail _ hStep ih =>
    cases hStep with
    | inl hPo =>
      cases ih with
      | inl h45 =>
        cases hPo with
        | inl h => rw [h45.2] at h; nomatch h.1
        | inr h => rw [h45.2] at h; nomatch h.1
      | inr h67 =>
        cases hPo with
        | inl h => rw [h67.2] at h; nomatch h.1
        | inr h => rw [h67.2] at h; nomatch h.1
    | inr hSw => exact False.elim (iriw_no_sw hSw)

private theorem iriw_eco_from_5_or_7 {y z : EventId}
    (hy : y = 5 ∨ y = 7)
    (hEco : EcoOrder iriwRlxWritesScReadsGraph y z) :
    (y = 5 ∧ (z = 3 ∨ z = 6)) ∨ (y = 7 ∧ (z = 2 ∨ z = 4)) := by
  induction hEco with
  | single hStep =>
    cases hStep with
    | inl hRf =>
      cases hy with
      | inl h5 =>
        cases hRf with
        | inl h => rw [h5] at h; nomatch h.1
        | inr r => cases r with
          | inl h => rw [h5] at h; nomatch h.1
          | inr r => cases r with
            | inl h => rw [h5] at h; nomatch h.1
            | inr h => rw [h5] at h; nomatch h.1
      | inr h7 =>
        cases hRf with
        | inl h => rw [h7] at h; nomatch h.1
        | inr r => cases r with
          | inl h => rw [h7] at h; nomatch h.1
          | inr r => cases r with
            | inl h => rw [h7] at h; nomatch h.1
            | inr h => rw [h7] at h; nomatch h.1
    | inr hMF =>
      cases hMF with
      | inl hMo =>
        cases hy with
        | inl h5 => cases hMo with | inl h => rw [h5] at h; nomatch h.1 | inr h => rw [h5] at h; nomatch h.1
        | inr h7 => cases hMo with | inl h => rw [h7] at h; nomatch h.1 | inr h => rw [h7] at h; nomatch h.1
      | inr hFr =>
        cases hFr with
        | intro w hP =>
          cases hP.1 with
          | inl h24 => cases hP.2.1 with | inl h => rw [h24.1] at h; nomatch h.1 | inr h => rw [h24.1] at h; nomatch h.1
          | inr r => cases r with
            | inl h15 => cases hP.2.1 with | inl h => rw [h15.1] at h; nomatch h.1 | inr h13 => exact Or.inl ⟨h15.2, Or.inl h13.2⟩
            | inr r => cases r with
              | inl h36 => cases hP.2.1 with | inl h => rw [h36.1] at h; nomatch h.1 | inr h => rw [h36.1] at h; nomatch h.1
              | inr h07 => cases hP.2.1 with | inl h02 => exact Or.inr ⟨h07.2, Or.inl h02.2⟩ | inr h => rw [h07.1] at h; nomatch h.1
  | tail _ hStep ih =>
    cases ih hy with
    | inl h5 =>
      cases h5.2 with
      | inl hz3 =>
        cases hStep with
        | inl hRf =>
          cases hRf with
          | inl h => rw [hz3] at h; nomatch h.1
          | inr r => cases r with
            | inl h => rw [hz3] at h; nomatch h.1
            | inr r => cases r with
              | inl h36 => exact Or.inl ⟨h5.1, Or.inr h36.2⟩
              | inr h => rw [hz3] at h; nomatch h.1
        | inr hMF =>
          cases hMF with
          | inl hMo => cases hMo with | inl h => rw [hz3] at h; nomatch h.1 | inr h => rw [hz3] at h; nomatch h.1
          | inr hFr =>
            cases hFr with
            | intro _ hP =>
              cases hP.1 with
              | inl h => rw [hz3] at h; nomatch h.2
              | inr r => cases r with
                | inl h => rw [hz3] at h; nomatch h.2
                | inr r => cases r with
                  | inl h => rw [hz3] at h; nomatch h.2
                  | inr h => rw [hz3] at h; nomatch h.2
      | inr hz6 =>
        cases hStep with
        | inl hRf =>
          cases hRf with
          | inl h => rw [hz6] at h; nomatch h.1
          | inr r => cases r with
            | inl h => rw [hz6] at h; nomatch h.1
            | inr r => cases r with
              | inl h => rw [hz6] at h; nomatch h.1
              | inr h => rw [hz6] at h; nomatch h.1
        | inr hMF =>
          cases hMF with
          | inl hMo => cases hMo with | inl h => rw [hz6] at h; nomatch h.1 | inr h => rw [hz6] at h; nomatch h.1
          | inr hFr =>
            cases hFr with
            | intro _ hP =>
              cases hP.1 with
              | inl h => rw [hz6] at h; nomatch h.2
              | inr r => cases r with
                | inl h => rw [hz6] at h; nomatch h.2
                | inr r => cases r with
                  | inl h36 =>
                    cases hP.2.1 with
                    | inl h => rw [h36.1] at h; nomatch h.1
                    | inr h => rw [h36.1] at h; nomatch h.1
                  | inr h => rw [hz6] at h; nomatch h.2
    | inr h7 =>
      cases h7.2 with
      | inl hz2 =>
        cases hStep with
        | inl hRf =>
          cases hRf with
          | inl h24 => exact Or.inr ⟨h7.1, Or.inr h24.2⟩
          | inr r => cases r with
            | inl h => rw [hz2] at h; nomatch h.1
            | inr r => cases r with
              | inl h => rw [hz2] at h; nomatch h.1
              | inr h => rw [hz2] at h; nomatch h.1
        | inr hMF =>
          cases hMF with
          | inl hMo => cases hMo with | inl h => rw [hz2] at h; nomatch h.1 | inr h => rw [hz2] at h; nomatch h.1
          | inr hFr =>
            cases hFr with
            | intro _ hP =>
              cases hP.1 with
              | inl h => rw [hz2] at h; nomatch h.2
              | inr r => cases r with
                | inl h => rw [hz2] at h; nomatch h.2
                | inr r => cases r with
                  | inl h => rw [hz2] at h; nomatch h.2
                  | inr h => rw [hz2] at h; nomatch h.2
      | inr hz4 =>
        cases hStep with
        | inl hRf =>
          cases hRf with
          | inl h => rw [hz4] at h; nomatch h.1
          | inr r => cases r with
            | inl h => rw [hz4] at h; nomatch h.1
            | inr r => cases r with
              | inl h => rw [hz4] at h; nomatch h.1
              | inr h => rw [hz4] at h; nomatch h.1
        | inr hMF =>
          cases hMF with
          | inl hMo => cases hMo with | inl h => rw [hz4] at h; nomatch h.1 | inr h => rw [hz4] at h; nomatch h.1
          | inr hFr =>
            cases hFr with
            | intro _ hP =>
              cases hP.1 with
              | inl h24 =>
                cases hP.2.1 with
                | inl h => rw [h24.1] at h; nomatch h.1
                | inr h => rw [h24.1] at h; nomatch h.1
              | inr r => cases r with
                | inl h => rw [hz4] at h; nomatch h.2
                | inr r => cases r with
                  | inl h => rw [hz4] at h; nomatch h.2
                  | inr h => rw [hz4] at h; nomatch h.2

private theorem iriw_no_out_5 {y : EventId}
    (hE : relUnion iriwRlxWritesScReadsGraph.po iriwRlxWritesScReadsGraph.rf 5 y) : False := by
  cases hE with
  | inl hP => cases hP with | inl h => nomatch h.1 | inr h => nomatch h.1
  | inr hR => cases hR with | inl h => nomatch h.1 | inr r => cases r with | inl h => nomatch h.1 | inr r => cases r with | inl h => nomatch h.1 | inr h => nomatch h.1

private theorem iriw_no_out_7 {y : EventId}
    (hE : relUnion iriwRlxWritesScReadsGraph.po iriwRlxWritesScReadsGraph.rf 7 y) : False := by
  cases hE with
  | inl hP => cases hP with | inl h => nomatch h.1 | inr h => nomatch h.1
  | inr hR => cases hR with | inl h => nomatch h.1 | inr r => cases r with | inl h => nomatch h.1 | inr r => cases r with | inl h => nomatch h.1 | inr h => nomatch h.1

private theorem iriw_nta_reach {x y : EventId}
    (hTr : RelTransGen (relUnion iriwRlxWritesScReadsGraph.po iriwRlxWritesScReadsGraph.rf) x y) :
    (x = 0 ∧ y = 7) ∨ (x = 1 ∧ y = 5) ∨
    (x = 2 ∧ (y = 4 ∨ y = 5)) ∨ (x = 3 ∧ (y = 6 ∨ y = 7)) ∨
    (x = 4 ∧ y = 5) ∨ (x = 6 ∧ y = 7) := by
  induction hTr with
  | single hStep =>
    cases hStep with
    | inl hPo =>
      cases hPo with
      | inl h => exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))
      | inr h => exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h))))
    | inr hRf =>
      cases hRf with
      | inl h => exact Or.inr (Or.inr (Or.inl ⟨h.1, Or.inl h.2⟩))
      | inr r => cases r with
        | inl h => exact Or.inr (Or.inl h)
        | inr r => cases r with
          | inl h => exact Or.inr (Or.inr (Or.inr (Or.inl ⟨h.1, Or.inl h.2⟩)))
          | inr h => exact Or.inl h
  | tail _ hStep ih =>
    cases ih with
    | inl h => rw [h.2] at hStep; exact False.elim (iriw_no_out_7 hStep)
    | inr r => cases r with
      | inl h => rw [h.2] at hStep; exact False.elim (iriw_no_out_5 hStep)
      | inr r => cases r with
        | inl h =>
          cases h.2 with
          | inl h4 =>
            cases hStep with
            | inl hPo => cases hPo with | inl h1 => exact Or.inr (Or.inr (Or.inl ⟨h.1, Or.inr h1.2⟩)) | inr h1 => rw [h4] at h1; nomatch h1.1
            | inr hRf => rw [h4] at hRf; cases hRf with | inl h1 => nomatch h1.1 | inr r => cases r with | inl h1 => nomatch h1.1 | inr r => cases r with | inl h1 => nomatch h1.1 | inr h1 => nomatch h1.1
          | inr h5 => rw [h5] at hStep; exact False.elim (iriw_no_out_5 hStep)
        | inr r => cases r with
          | inl h =>
            cases h.2 with
            | inl h6 =>
              cases hStep with
              | inl hPo => cases hPo with | inl h1 => rw [h6] at h1; nomatch h1.1 | inr h1 => exact Or.inr (Or.inr (Or.inr (Or.inl ⟨h.1, Or.inr h1.2⟩)))
              | inr hRf => rw [h6] at hRf; cases hRf with | inl h1 => nomatch h1.1 | inr r => cases r with | inl h1 => nomatch h1.1 | inr r => cases r with | inl h1 => nomatch h1.1 | inr h1 => nomatch h1.1
            | inr h7 => rw [h7] at hStep; exact False.elim (iriw_no_out_7 hStep)
          | inr r => cases r with
            | inl h => rw [h.2] at hStep; exact False.elim (iriw_no_out_5 hStep)
            | inr h => rw [h.2] at hStep; exact False.elim (iriw_no_out_7 hStep)

private theorem iriw_po_trans_iff {x y : EventId}
    (hTr : RelTransGen (fun a b => (a = 4 ∧ b = 5) ∨ (a = 6 ∧ b = 7)) x y) :
    (x = 4 ∧ y = 5) ∨ (x = 6 ∧ y = 7) := by
  induction hTr with
  | single h => exact h
  | tail _ hStep ih =>
    cases ih with
    | inl h45 => cases hStep with | inl h => rw [h45.2] at h; nomatch h.1 | inr h => rw [h45.2] at h; nomatch h.1
    | inr h67 => cases hStep with | inl h => rw [h67.2] at h; nomatch h.1 | inr h => rw [h67.2] at h; nomatch h.1

/-- Negative separation control: un-strengthened declarative `C++20` `RC11`
(`ConsistentRc11`) ADMITS `IRIW+rlx_writes+sc_reads (1, 0, 1, 0)`, whereas
`ConsistentRc11Mca` forbids it
(`iriw_rlx_writes_sc_reads_witness_forbidden_mca`), separating non-MCA `C++20`
`P0668R5` from multi-copy-atomic `Rc11Mca`. -/
theorem iriw_rlx_writes_sc_reads_admitted_p0668 :
    ConsistentRc11 iriwRlxWritesScReadsGraph := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro x hHbEco
    cases hHbEco with
    | inl hHb =>
      cases iriw_hb_iff hHb with
      | inl h => rw [h.1] at h; nomatch h.2
      | inr h => rw [h.1] at h; nomatch h.2
    | inr hComp =>
      cases hComp with
      | intro y hPair =>
        cases iriw_hb_iff hPair.1 with
        | inl h45 =>
          have hEco := iriw_eco_from_5_or_7 (Or.inl h45.2) hPair.2
          cases hEco with
          | inl h5 =>
            cases h5.2 with
            | inl hz3 => exact False.elim (by have h := Eq.trans (Eq.symm h45.1) hz3; nomatch h)
            | inr hz6 => exact False.elim (by have h := Eq.trans (Eq.symm h45.1) hz6; nomatch h)
          | inr h7 =>
            exact False.elim (by have h := Eq.trans (Eq.symm h45.2) h7.1; nomatch h)
        | inr h67 =>
          have hEco := iriw_eco_from_5_or_7 (Or.inr h67.2) hPair.2
          cases hEco with
          | inl h5 =>
            exact False.elim (by have h := Eq.trans (Eq.symm h67.2) h5.1; nomatch h)
          | inr h7 =>
            cases h7.2 with
            | inl hz2 => exact False.elim (by have h := Eq.trans (Eq.symm h67.1) hz2; nomatch h)
            | inr hz4 => exact False.elim (by have h := Eq.trans (Eq.symm h67.1) hz4; nomatch h)
  · intro _ _ _ hRmw
    exact False.elim (iriw_no_rmw hRmw)
  · intro x hNta
    cases iriw_nta_reach hNta with
    | inl h => rw [h.1] at h; nomatch h.2
    | inr r => cases r with
      | inl h => rw [h.1] at h; nomatch h.2
      | inr r => cases r with
        | inl h => cases h.2 with | inl h4 => rw [h.1] at h4; nomatch h4 | inr h5 => rw [h.1] at h5; nomatch h5
        | inr r => cases r with
          | inl h => cases h.2 with | inl h6 => rw [h.1] at h6; nomatch h6 | inr h7 => rw [h.1] at h7; nomatch h7
          | inr r => cases r with
            | inl h => rw [h.1] at h; nomatch h.2
            | inr h => rw [h.1] at h; nomatch h.2
  · have hPscSubPo : ∀ a b,
        relUnion (PscBase iriwRlxWritesScReadsGraph)
          (PscFence iriwRlxWritesScReadsGraph) a b →
        (a = 4 ∧ b = 5) ∨ (a = 6 ∧ b = 7) := by
      intro a b hEdge
      cases hEdge with
      | inl hPB =>
        cases hPB with
        | intro p hRest =>
          cases hRest with
          | intro q hTri =>
            have hp4 : Nat.ble 4 p = true := by
              cases hTri.1 with
              | inl hAcc => rw [← hAcc.1]; exact iriw_scAcc_ids hAcc.2
              | inr hF => exact False.elim (iriw_no_scFence hF.1)
            have hq4 : Nat.ble 4 q = true := by
              cases hTri.2.2 with
              | inl hAcc => rw [hAcc.1]; exact iriw_scAcc_ids hAcc.2
              | inr hF => exact False.elim (iriw_no_scFence hF.1)
            have hap : a = p := by
              cases hTri.1 with | inl hAcc => exact hAcc.1 | inr hF => exact False.elim (iriw_no_scFence hF.1)
            have hqb : q = b := by
              cases hTri.2.2 with | inl hAcc => exact hAcc.1 | inr hF => exact False.elim (iriw_no_scFence hF.1)
            rw [hap, ← hqb]
            cases hTri.2.1 with
            | inl hPo => exact hPo
            | inr r1 => cases r1 with
              | inl hMid =>
                cases hMid with
                | intro u hu => cases hu with | intro v hv =>
                  cases iriw_hb_iff hv.2.1 with
                  | inl h45 => have hPo2 := hv.2.2.1; rw [h45.2] at hPo2; cases hPo2 with | inl h => nomatch h.1 | inr h => nomatch h.1
                  | inr h67 => have hPo2 := hv.2.2.1; rw [h67.2] at hPo2; cases hPo2 with | inl h => nomatch h.1 | inr h => nomatch h.1
              | inr r2 => cases r2 with
                | inl hHbLoc =>
                  cases iriw_hb_iff hHbLoc.1 with
                  | inl h45 =>
                    cases hHbLoc.2 with | intro ea hR => cases hR with | intro eb hR2 => cases hR2 with | intro l hL =>
                      rw [h45.1] at hL; rw [h45.2] at hL
                      dsimp only [iriwRlxWritesScReadsGraph, lookupById, iriwRlxWritesScReadsEvents] at hL
                      injection hL.1 with hEa; injection hL.2.1 with hEb
                      rw [← hEa] at hL; rw [← hEb] at hL
                      injection hL.2.2.1 with hL0; injection hL.2.2.2 with hL1
                      rw [← hL0] at hL1; nomatch hL1
                  | inr h67 =>
                    cases hHbLoc.2 with | intro ea hR => cases hR with | intro eb hR2 => cases hR2 with | intro l hL =>
                      rw [h67.1] at hL; rw [h67.2] at hL
                      dsimp only [iriwRlxWritesScReadsGraph, lookupById, iriwRlxWritesScReadsEvents] at hL
                      injection hL.1 with hEa; injection hL.2.1 with hEb
                      rw [← hEa] at hL; rw [← hEb] at hL
                      injection hL.2.2.1 with hL0; injection hL.2.2.2 with hL1
                      rw [← hL0] at hL1; nomatch hL1
                | inr r3 => cases r3 with
                  | inl hMo =>
                    cases hMo with
                    | inl h02 => rw [h02.1] at hp4; exact False.elim (Bool.noConfusion hp4)
                    | inr h13 => rw [h13.1] at hp4; exact False.elim (Bool.noConfusion hp4)
                  | inr hFr =>
                    cases hFr with
                    | intro w hPair =>
                      cases hPair.2.1 with
                      | inl h02 => rw [h02.2] at hq4; exact False.elim (Bool.noConfusion hq4)
                      | inr h13 => rw [h13.2] at hq4; exact False.elim (Bool.noConfusion hq4)
      | inr hPFen => exact False.elim (iriw_no_scFence hPFen.1)
    intro x hx
    have hTrans := relTransGen_sub hPscSubPo hx
    cases iriw_po_trans_iff hTrans with
    | inl h => rw [h.1] at h; nomatch h.2
    | inr h => rw [h.1] at h; nomatch h.2
  · intro _ _ hFx; exact False.elim hFx

/-- Concrete `SB+sc (0, 0)` witness graph:
`0: init(x=0)`, `1: init(y=0)`, `2: T1 W_sc(x=1)`, `3: T1 R_sc(y)=0`,
`4: T2 W_sc(y=1)`, `5: T2 R_sc(x)=0`.
Forbidden by both `P0668R5` (`ConsistentRc11`) and `ConsistentRc11Mca`. -/
def sbScEvents : List MemEvent :=
  [ ev 0 0 .initWrite (some 0)
  , ev 1 0 .initWrite (some 1)
  , ev 2 1 (.atomicStore .seqCst) (some 0)
  , ev 3 1 (.atomicLoad .seqCst) (some 1)
  , ev 4 2 (.atomicStore .seqCst) (some 1)
  , ev 5 2 (.atomicLoad .seqCst) (some 0) ]

def sbScGraph : ExecutionGraph where
  events := sbScEvents
  eventOf := lookupById sbScEvents
  po a b := (a = 2 ∧ b = 3) ∨ (a = 4 ∧ b = 5)
  rf w r := (w = 1 ∧ r = 3) ∨ (w = 0 ∧ r = 5)
  mo w1 w2 := (w1 = 0 ∧ w2 = 2) ∨ (w1 = 1 ∧ w2 = 4)
  futexSync _ _ := False

theorem sbSc_witness_forbidden_p0668 : ¬ ConsistentRc11 sbScGraph := by
  intro hRc11
  exact sb_sc_0_0_forbidden hRc11.2.2.2.1 (wx := 2) (wy := 4) (rx := 5) (ry := 3)
    ⟨ev 2 1 (.atomicStore .seqCst) (some 0), rfl, rfl⟩
    ⟨ev 4 2 (.atomicStore .seqCst) (some 1), rfl, rfl⟩
    ⟨ev 5 2 (.atomicLoad .seqCst) (some 0), rfl, rfl⟩
    ⟨ev 3 1 (.atomicLoad .seqCst) (some 1), rfl, rfl⟩
    (Or.inl ⟨rfl, rfl⟩)
    ⟨1, Or.inl ⟨rfl, rfl⟩, Or.inr ⟨rfl, rfl⟩, fun h => by nomatch h⟩
    (Or.inr ⟨rfl, rfl⟩)
    ⟨0, Or.inr ⟨rfl, rfl⟩, Or.inl ⟨rfl, rfl⟩, fun h => by nomatch h⟩

theorem sbSc_witness_forbidden_mca : ¬ ConsistentRc11Mca sbScGraph := by
  intro hMca
  exact sbSc_witness_forbidden_p0668 (consistentRc11_of_mca hMca)

/-- Concrete `IRIW+sc (1, 0, 1, 0)` witness graph:
`0: init(x=0)`, `1: init(y=0)`, `2: T1 W_sc(x=1)`, `3: T2 W_sc(y=1)`,
`4: T3 R_sc(x)=1`, `5: T3 R_sc(y)=0`, `6: T4 R_sc(y)=1`, `7: T4 R_sc(x)=0`.
Both `P0668R5` (`HbSameLoc` via `SyncWith`) and `Rc11Mca` forbid this. -/
def iriwScEvents : List MemEvent :=
  [ ev 0 0 .initWrite (some 0)
  , ev 1 0 .initWrite (some 1)
  , ev 2 1 (.atomicStore .seqCst) (some 0)
  , ev 3 2 (.atomicStore .seqCst) (some 1)
  , ev 4 3 (.atomicLoad .seqCst) (some 0)
  , ev 5 3 (.atomicLoad .seqCst) (some 1)
  , ev 6 4 (.atomicLoad .seqCst) (some 1)
  , ev 7 4 (.atomicLoad .seqCst) (some 0) ]

def iriwScGraph : ExecutionGraph where
  events := iriwScEvents
  eventOf := lookupById iriwScEvents
  po a b := (a = 4 ∧ b = 5) ∨ (a = 6 ∧ b = 7)
  rf w r := (w = 2 ∧ r = 4) ∨ (w = 1 ∧ r = 5) ∨ (w = 3 ∧ r = 6) ∨ (w = 0 ∧ r = 7)
  mo w1 w2 := (w1 = 0 ∧ w2 = 2) ∨ (w1 = 1 ∧ w2 = 3)
  futexSync _ _ := False

theorem iriwSc_witness_forbidden_p0668 : ¬ ConsistentRc11 iriwScGraph := by
  intro hRc11
  have hSw1 : SyncWith iriwScGraph 2 4 :=
    Or.inl ⟨⟨ev 2 1 (.atomicStore .seqCst) (some 0), rfl, rfl⟩,
      fun h => by cases h with | intro e he => injection he.1 with hEq; rw [← hEq] at he; exact Bool.noConfusion he.2,
      ⟨2, ReleaseSeq.refl ⟨ev 2 1 (.atomicStore .seqCst) (some 0), rfl, rfl⟩, Or.inl ⟨rfl, rfl⟩⟩,
      ⟨ev 4 3 (.atomicLoad .seqCst) (some 0), rfl, rfl⟩,
      fun h => by cases h with | intro e he => injection he.1 with hEq; rw [← hEq] at he; exact Bool.noConfusion he.2⟩
  have hSw2 : SyncWith iriwScGraph 3 6 :=
    Or.inl ⟨⟨ev 3 2 (.atomicStore .seqCst) (some 1), rfl, rfl⟩,
      fun h => by cases h with | intro e he => injection he.1 with hEq; rw [← hEq] at he; exact Bool.noConfusion he.2,
      ⟨3, ReleaseSeq.refl ⟨ev 3 2 (.atomicStore .seqCst) (some 1), rfl, rfl⟩, Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))⟩,
      ⟨ev 6 4 (.atomicLoad .seqCst) (some 1), rfl, rfl⟩,
      fun h => by cases h with | intro e he => injection he.1 with hEq; rw [← hEq] at he; exact Bool.noConfusion he.2⟩
  exact iriw_sc_1_0_1_0_forbidden hRc11.2.2.2.1
    (wx := 2) (wy := 3) (r3x := 4) (r3y := 5) (r4y := 6) (r4x := 7)
    ⟨ev 2 1 (.atomicStore .seqCst) (some 0), rfl, rfl⟩
    ⟨ev 3 2 (.atomicStore .seqCst) (some 1), rfl, rfl⟩
    ⟨ev 4 3 (.atomicLoad .seqCst) (some 0), rfl, rfl⟩
    ⟨ev 5 3 (.atomicLoad .seqCst) (some 1), rfl, rfl⟩
    ⟨ev 6 4 (.atomicLoad .seqCst) (some 1), rfl, rfl⟩
    ⟨ev 7 4 (.atomicLoad .seqCst) (some 0), rfl, rfl⟩
    ⟨RelTransGen.single (Or.inr hSw1), ⟨_, _, 0, rfl, rfl, rfl, rfl⟩⟩
    (Or.inl ⟨rfl, rfl⟩)
    ⟨1, Or.inr (Or.inl ⟨rfl, rfl⟩), Or.inr ⟨rfl, rfl⟩, fun h => by nomatch h⟩
    ⟨RelTransGen.single (Or.inr hSw2), ⟨_, _, 1, rfl, rfl, rfl, rfl⟩⟩
    (Or.inr ⟨rfl, rfl⟩)
    ⟨0, Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩)), Or.inl ⟨rfl, rfl⟩, fun h => by nomatch h⟩

theorem iriwSc_witness_forbidden_mca : ¬ ConsistentRc11Mca iriwScGraph := by
  intro hMca
  exact iriwSc_witness_forbidden_p0668 (consistentRc11_of_mca hMca)

/-! ## 6. Well-Formed Positive Witnesses & Non-Vacuous `SeqCst` RMW Canary -/

private theorem lookupById_iriw_lt8 {x : EventId} {e : MemEvent}
    (h : lookupById iriwRlxWritesScReadsEvents x = some e) :
    (x = 0 ∧ e = ev 0 0 .initWrite (some 0)) ∨
    (x = 1 ∧ e = ev 1 0 .initWrite (some 1)) ∨
    (x = 2 ∧ e = ev 2 1 (.atomicStore .relaxed) (some 0)) ∨
    (x = 3 ∧ e = ev 3 2 (.atomicStore .relaxed) (some 1)) ∨
    (x = 4 ∧ e = ev 4 3 (.atomicLoad .seqCst) (some 0)) ∨
    (x = 5 ∧ e = ev 5 3 (.atomicLoad .seqCst) (some 1)) ∨
    (x = 6 ∧ e = ev 6 4 (.atomicLoad .seqCst) (some 1)) ∨
    (x = 7 ∧ e = ev 7 4 (.atomicLoad .seqCst) (some 0)) := by
  cases x with
  | zero => dsimp only [lookupById, iriwRlxWritesScReadsEvents] at h; injection h with hEq; exact Or.inl ⟨rfl, hEq.symm⟩
  | succ n =>
    cases n with
    | zero => dsimp only [lookupById, iriwRlxWritesScReadsEvents] at h; injection h with hEq; exact Or.inr (Or.inl ⟨rfl, hEq.symm⟩)
    | succ n =>
      cases n with
      | zero => dsimp only [lookupById, iriwRlxWritesScReadsEvents] at h; injection h with hEq; exact Or.inr (Or.inr (Or.inl ⟨rfl, hEq.symm⟩))
      | succ n =>
        cases n with
        | zero => dsimp only [lookupById, iriwRlxWritesScReadsEvents] at h; injection h with hEq; exact Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, hEq.symm⟩)))
        | succ n =>
          cases n with
          | zero => dsimp only [lookupById, iriwRlxWritesScReadsEvents] at h; injection h with hEq; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, hEq.symm⟩))))
          | succ n =>
            cases n with
            | zero => dsimp only [lookupById, iriwRlxWritesScReadsEvents] at h; injection h with hEq; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, hEq.symm⟩)))))
            | succ n =>
              cases n with
              | zero => dsimp only [lookupById, iriwRlxWritesScReadsEvents] at h; injection h with hEq; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, hEq.symm⟩))))))
              | succ n =>
                cases n with
                | zero => dsimp only [lookupById, iriwRlxWritesScReadsEvents] at h; injection h with hEq; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, hEq.symm⟩))))))
                | succ _ => dsimp only [lookupById, iriwRlxWritesScReadsEvents] at h; nomatch h

/-- Well-formedness of `iriwRlxWritesScReadsGraph` (`po`, `rf`, `mo` satisfy
`WellFormedRc11`). -/
theorem iriwRlxWritesScReads_wellFormed :
    WellFormedRc11 iriwRlxWritesScReadsGraph := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro a b hPo
    cases hPo with
    | inl h => rw [h.1, h.2]; exact ⟨_, _, rfl, rfl, rfl⟩
    | inr h => rw [h.1, h.2]; exact ⟨_, _, rfl, rfl, rfl⟩
  · intro a hPo; cases hPo with | inl h => rw [h.1] at h; nomatch h.2 | inr h => rw [h.1] at h; nomatch h.2
  · intro a b c h1 h2
    cases h1 with
    | inl h1' => cases h2 with | inl h2' => rw [h1'.2] at h2'; nomatch h2'.1 | inr h2' => rw [h1'.2] at h2'; nomatch h2'.1
    | inr h1' => cases h2 with | inl h2' => rw [h1'.2] at h2'; nomatch h2'.1 | inr h2' => rw [h1'.2] at h2'; nomatch h2'.1
  · intro w r hRf
    cases hRf with
    | inl h => rw [h.1, h.2]; exact ⟨⟨_, rfl, rfl⟩, ⟨_, rfl, rfl⟩, ⟨_, _, _, rfl, rfl, rfl, rfl⟩⟩
    | inr s => cases s with
    | inl h => rw [h.1, h.2]; exact ⟨⟨_, rfl, rfl⟩, ⟨_, rfl, rfl⟩, ⟨_, _, _, rfl, rfl, rfl, rfl⟩⟩
    | inr s => cases s with
    | inl h => rw [h.1, h.2]; exact ⟨⟨_, rfl, rfl⟩, ⟨_, rfl, rfl⟩, ⟨_, _, _, rfl, rfl, rfl, rfl⟩⟩
    | inr h => rw [h.1, h.2]; exact ⟨⟨_, rfl, rfl⟩, ⟨_, rfl, rfl⟩, ⟨_, _, _, rfl, rfl, rfl, rfl⟩⟩
  · intro w1 w2 r h1 h2
    cases h1 with
    | inl h1' =>
      cases h2 with
      | inl h2' => rw [h1'.1, h2'.1]
      | inr s => cases s with
      | inl h2' => rw [h1'.2] at h2'; nomatch h2'.2
      | inr s => cases s with
      | inl h2' => rw [h1'.2] at h2'; nomatch h2'.2
      | inr h2' => rw [h1'.2] at h2'; nomatch h2'.2
    | inr s1 => cases s1 with
    | inl h1' =>
      cases h2 with
      | inl h2' => rw [h1'.2] at h2'; nomatch h2'.2
      | inr s => cases s with
      | inl h2' => rw [h1'.1, h2'.1]
      | inr s => cases s with
      | inl h2' => rw [h1'.2] at h2'; nomatch h2'.2
      | inr h2' => rw [h1'.2] at h2'; nomatch h2'.2
    | inr s1 => cases s1 with
    | inl h1' =>
      cases h2 with
      | inl h2' => rw [h1'.2] at h2'; nomatch h2'.2
      | inr s => cases s with
      | inl h2' => rw [h1'.2] at h2'; nomatch h2'.2
      | inr s => cases s with
      | inl h2' => rw [h1'.1, h2'.1]
      | inr h2' => rw [h1'.2] at h2'; nomatch h2'.2
    | inr h1' =>
      cases h2 with
      | inl h2' => rw [h1'.2] at h2'; nomatch h2'.2
      | inr s => cases s with
      | inl h2' => rw [h1'.2] at h2'; nomatch h2'.2
      | inr s => cases s with
      | inl h2' => rw [h1'.2] at h2'; nomatch h2'.2
      | inr h2' => rw [h1'.1, h2'.1]
  · intro r hR
    cases hR with | intro er hEr =>
    cases lookupById_iriw_lt8 hEr.1 with
    | inl h => rw [h.2] at hEr; exact Bool.noConfusion hEr.2
    | inr s => cases s with
    | inl h => rw [h.2] at hEr; exact Bool.noConfusion hEr.2
    | inr s => cases s with
    | inl h => rw [h.2] at hEr; exact Bool.noConfusion hEr.2
    | inr s => cases s with
    | inl h => rw [h.2] at hEr; exact Bool.noConfusion hEr.2
    | inr s => cases s with
    | inl h => rw [h.1]; exact ⟨2, Or.inl ⟨rfl, rfl⟩⟩
    | inr s => cases s with
    | inl h => rw [h.1]; exact ⟨1, Or.inr (Or.inl ⟨rfl, rfl⟩)⟩
    | inr s => cases s with
    | inl h => rw [h.1]; exact ⟨3, Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))⟩
    | inr h => rw [h.1]; exact ⟨0, Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩))⟩
  · intro w1 w2 hMo
    cases hMo with
    | inl h => rw [h.1, h.2]; exact ⟨⟨_, rfl, rfl⟩, ⟨_, rfl, rfl⟩, ⟨_, _, _, rfl, rfl, rfl, rfl⟩⟩
    | inr h => rw [h.1, h.2]; exact ⟨⟨_, rfl, rfl⟩, ⟨_, rfl, rfl⟩, ⟨_, _, _, rfl, rfl, rfl, rfl⟩⟩
  · intro a hMo; cases hMo with | inl h => rw [h.1] at h; nomatch h.2 | inr h => rw [h.1] at h; nomatch h.2
  · intro a b c h1 h2
    cases h1 with
    | inl h1' => cases h2 with | inl h2' => rw [h1'.2] at h2'; nomatch h2'.1 | inr h2' => rw [h1'.2] at h2'; nomatch h2'.1
    | inr h1' => cases h2 with | inl h2' => rw [h1'.2] at h2'; nomatch h2'.1 | inr h2' => rw [h1'.2] at h2'; nomatch h2'.1
  · intro a b hNe ha hb hLoc
    cases ha with | intro ea hA => cases hb with | intro eb hB =>
    cases hLoc with | intro ea' hL => cases hL with | intro eb' hL' => cases hL' with | intro l hLocEq =>
    rw [hA.1] at hLocEq; injection hLocEq.1 with hEaEq; rw [← hEaEq] at hLocEq
    rw [hB.1] at hLocEq; injection hLocEq.2.1 with hEbEq; rw [← hEbEq] at hLocEq
    have hWriteA : (a = 0 ∧ ea = ev 0 0 .initWrite (some 0)) ∨
        (a = 1 ∧ ea = ev 1 0 .initWrite (some 1)) ∨
        (a = 2 ∧ ea = ev 2 1 (.atomicStore .relaxed) (some 0)) ∨
        (a = 3 ∧ ea = ev 3 2 (.atomicStore .relaxed) (some 1)) := by
      cases lookupById_iriw_lt8 hA.1 with
      | inl h => exact Or.inl h
      | inr s => cases s with
      | inl h => exact Or.inr (Or.inl h)
      | inr s => cases s with
      | inl h => exact Or.inr (Or.inr (Or.inl h))
      | inr s => cases s with
      | inl h => exact Or.inr (Or.inr (Or.inr h))
      | inr s => cases s with
      | inl h => rw [h.2] at hA; exact Bool.noConfusion hA.2
      | inr s => cases s with
      | inl h => rw [h.2] at hA; exact Bool.noConfusion hA.2
      | inr s => cases s with
      | inl h => rw [h.2] at hA; exact Bool.noConfusion hA.2
      | inr h => rw [h.2] at hA; exact Bool.noConfusion hA.2
    have hWriteB : (b = 0 ∧ eb = ev 0 0 .initWrite (some 0)) ∨
        (b = 1 ∧ eb = ev 1 0 .initWrite (some 1)) ∨
        (b = 2 ∧ eb = ev 2 1 (.atomicStore .relaxed) (some 0)) ∨
        (b = 3 ∧ eb = ev 3 2 (.atomicStore .relaxed) (some 1)) := by
      cases lookupById_iriw_lt8 hB.1 with
      | inl h => exact Or.inl h
      | inr s => cases s with
      | inl h => exact Or.inr (Or.inl h)
      | inr s => cases s with
      | inl h => exact Or.inr (Or.inr (Or.inl h))
      | inr s => cases s with
      | inl h => exact Or.inr (Or.inr (Or.inr h))
      | inr s => cases s with
      | inl h => rw [h.2] at hB; exact Bool.noConfusion hB.2
      | inr s => cases s with
      | inl h => rw [h.2] at hB; exact Bool.noConfusion hB.2
      | inr s => cases s with
      | inl h => rw [h.2] at hB; exact Bool.noConfusion hB.2
      | inr h => rw [h.2] at hB; exact Bool.noConfusion hB.2
    cases hWriteA with
    | inl ha0 =>
      cases hWriteB with
      | inl hb0 => exact False.elim (hNe (ha0.1.trans hb0.1.symm))
      | inr s => cases s with
      | inl hb1 => rw [ha0.2, hb1.2] at hLocEq; injection hLocEq.2.2.1 with p; injection hLocEq.2.2.2 with q; rw [← p] at q; nomatch q
      | inr s => cases s with
      | inl hb2 => exact Or.inl (Or.inl ⟨ha0.1, hb2.1⟩)
      | inr hb3 => rw [ha0.2, hb3.2] at hLocEq; injection hLocEq.2.2.1 with p; injection hLocEq.2.2.2 with q; rw [← p] at q; nomatch q
    | inr sA => cases sA with
    | inl ha1 =>
      cases hWriteB with
      | inl hb0 => rw [ha1.2, hb0.2] at hLocEq; injection hLocEq.2.2.1 with p; injection hLocEq.2.2.2 with q; rw [← p] at q; nomatch q
      | inr s => cases s with
      | inl hb1 => exact False.elim (hNe (ha1.1.trans hb1.1.symm))
      | inr s => cases s with
      | inl hb2 => rw [ha1.2, hb2.2] at hLocEq; injection hLocEq.2.2.1 with p; injection hLocEq.2.2.2 with q; rw [← p] at q; nomatch q
      | inr hb3 => exact Or.inl (Or.inr ⟨ha1.1, hb3.1⟩)
    | inr sA => cases sA with
    | inl ha2 =>
      cases hWriteB with
      | inl hb0 => exact Or.inr (Or.inl ⟨hb0.1, ha2.1⟩)
      | inr s => cases s with
      | inl hb1 => rw [ha2.2, hb1.2] at hLocEq; injection hLocEq.2.2.1 with p; injection hLocEq.2.2.2 with q; rw [← p] at q; nomatch q
      | inr s => cases s with
      | inl hb2 => exact False.elim (hNe (ha2.1.trans hb2.1.symm))
      | inr hb3 => rw [ha2.2, hb3.2] at hLocEq; injection hLocEq.2.2.1 with p; injection hLocEq.2.2.2 with q; rw [← p] at q; nomatch q
    | inr ha3 =>
      cases hWriteB with
      | inl hb0 => rw [ha3.2, hb0.2] at hLocEq; injection hLocEq.2.2.1 with p; injection hLocEq.2.2.2 with q; rw [← p] at q; nomatch q
      | inr s => cases s with
      | inl hb1 => exact Or.inr (Or.inr ⟨hb1.1, ha3.1⟩)
      | inr s => cases s with
      | inl hb2 => rw [ha3.2, hb2.2] at hLocEq; injection hLocEq.2.2.1 with p; injection hLocEq.2.2.2 with q; rw [← p] at q; nomatch q
      | inr hb3 => exact False.elim (hNe (ha3.1.trans hb3.1.symm))
  · intro i w hNe hi hw hLoc
    cases hi with | intro ei hI => cases hw with | intro ew hW =>
    cases hLoc with | intro ei' hL => cases hL with | intro ew' hL' => cases hL' with | intro l hLocEq =>
    rw [hI.1] at hLocEq; injection hLocEq.1 with hEiEq; rw [← hEiEq] at hLocEq
    rw [hW.1] at hLocEq; injection hLocEq.2.1 with hEwEq; rw [← hEwEq] at hLocEq
    cases lookupById_iriw_lt8 hI.1 with
    | inl hi0 =>
      cases lookupById_iriw_lt8 hW.1 with
      | inl hw0 => exact False.elim (hNe (hi0.1.trans hw0.1.symm))
      | inr s => cases s with
      | inl hw1 => rw [hi0.2, hw1.2] at hLocEq; injection hLocEq.2.2.1 with p; injection hLocEq.2.2.2 with q; rw [← p] at q; nomatch q
      | inr s => cases s with
      | inl hw2 => exact Or.inl ⟨hi0.1, hw2.1⟩
      | inr s => cases s with
      | inl hw3 => rw [hi0.2, hw3.2] at hLocEq; injection hLocEq.2.2.1 with p; injection hLocEq.2.2.2 with q; rw [← p] at q; nomatch q
      | inr s => cases s with
      | inl hw4 => rw [hw4.2] at hW; exact Bool.noConfusion hW.2
      | inr s => cases s with
      | inl hw5 => rw [hw5.2] at hW; exact Bool.noConfusion hW.2
      | inr s => cases s with
      | inl hw6 => rw [hw6.2] at hW; exact Bool.noConfusion hW.2
      | inr hw7 => rw [hw7.2] at hW; exact Bool.noConfusion hW.2
    | inr s => cases s with
    | inl hi1 =>
      cases lookupById_iriw_lt8 hW.1 with
      | inl hw0 => rw [hi1.2, hw0.2] at hLocEq; injection hLocEq.2.2.1 with p; injection hLocEq.2.2.2 with q; rw [← p] at q; nomatch q
      | inr s => cases s with
      | inl hw1 => exact False.elim (hNe (hi1.1.trans hw1.1.symm))
      | inr s => cases s with
      | inl hw2 => rw [hi1.2, hw2.2] at hLocEq; injection hLocEq.2.2.1 with p; injection hLocEq.2.2.2 with q; rw [← p] at q; nomatch q
      | inr s => cases s with
      | inl hw3 => exact Or.inr ⟨hi1.1, hw3.1⟩
      | inr s => cases s with
      | inl hw4 => rw [hw4.2] at hW; exact Bool.noConfusion hW.2
      | inr s => cases s with
      | inl hw5 => rw [hw5.2] at hW; exact Bool.noConfusion hW.2
      | inr s => cases s with
      | inl hw6 => rw [hw6.2] at hW; exact Bool.noConfusion hW.2
      | inr hw7 => rw [hw7.2] at hW; exact Bool.noConfusion hW.2
    | inr s => cases s with
    | inl h => rw [h.2] at hI; exact Bool.noConfusion hI.2
    | inr s => cases s with
    | inl h => rw [h.2] at hI; exact Bool.noConfusion hI.2
    | inr s => cases s with
    | inl h => rw [h.2] at hI; exact Bool.noConfusion hI.2
    | inr s => cases s with
    | inl h => rw [h.2] at hI; exact Bool.noConfusion hI.2
    | inr s => cases s with
    | inl h => rw [h.2] at hI; exact Bool.noConfusion hI.2
    | inr h => rw [h.2] at hI; exact Bool.noConfusion hI.2

/-- Well-formed admission of `IRIW+rlx_writes+sc_reads (1, 0, 1, 0)` under
non-MCA `C++20` `P0668R5` (`ValidRc11`). -/
theorem iriw_rlx_writes_sc_reads_valid_p0668 :
    ValidRc11 iriwRlxWritesScReadsGraph :=
  ⟨iriwRlxWritesScReads_wellFormed, iriw_rlx_writes_sc_reads_admitted_p0668⟩

/-- Well-formedness of `sbScAcqGraph` (`po`, `rf`, `mo` satisfy
`WellFormedRc11`). -/
theorem sbScAcq_wellFormed : WellFormedRc11 sbScAcqGraph := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro a b hPo
    cases hPo with
    | inl h => rw [h.1, h.2]; exact ⟨_, _, rfl, rfl, rfl⟩
    | inr h => rw [h.1, h.2]; exact ⟨_, _, rfl, rfl, rfl⟩
  · intro a hPo; cases hPo with | inl h => rw [h.1] at h; nomatch h.2 | inr h => rw [h.1] at h; nomatch h.2
  · intro a b c h1 h2
    cases h1 with
    | inl h1' => cases h2 with | inl h2' => rw [h1'.2] at h2'; nomatch h2'.1 | inr h2' => rw [h1'.2] at h2'; nomatch h2'.1
    | inr h1' => cases h2 with | inl h2' => rw [h1'.2] at h2'; nomatch h2'.1 | inr h2' => rw [h1'.2] at h2'; nomatch h2'.1
  · intro w r hRf
    cases hRf with
    | inl h => rw [h.1, h.2]; exact ⟨⟨_, rfl, rfl⟩, ⟨_, rfl, rfl⟩, ⟨_, _, _, rfl, rfl, rfl, rfl⟩⟩
    | inr h => rw [h.1, h.2]; exact ⟨⟨_, rfl, rfl⟩, ⟨_, rfl, rfl⟩, ⟨_, _, _, rfl, rfl, rfl, rfl⟩⟩
  · intro w1 w2 r h1 h2
    cases h1 with
    | inl h1' => cases h2 with | inl h2' => rw [h1'.1, h2'.1] | inr h2' => rw [h1'.2] at h2'; nomatch h2'.2
    | inr h1' => cases h2 with | inl h2' => rw [h1'.2] at h2'; nomatch h2'.2 | inr h2' => rw [h1'.1, h2'.1]
  · intro r hR
    cases hR with
    | intro er hPair =>
      cases lookupById_sbScAcq_lt6 hPair.1 with
      | inl h => rw [h.2] at hPair; exact Bool.noConfusion hPair.2
      | inr s => cases s with
      | inl h => rw [h.2] at hPair; exact Bool.noConfusion hPair.2
      | inr s => cases s with
      | inl h => rw [h.2] at hPair; exact Bool.noConfusion hPair.2
      | inr s => cases s with
      | inl h => rw [h.1]; exact ⟨1, Or.inl ⟨rfl, rfl⟩⟩
      | inr s => cases s with
      | inl h => rw [h.2] at hPair; exact Bool.noConfusion hPair.2
      | inr h => rw [h.1]; exact ⟨0, Or.inr ⟨rfl, rfl⟩⟩
  · intro w1 w2 hMo
    cases hMo with
    | inl h => rw [h.1, h.2]; exact ⟨⟨_, rfl, rfl⟩, ⟨_, rfl, rfl⟩, ⟨_, _, _, rfl, rfl, rfl, rfl⟩⟩
    | inr h => rw [h.1, h.2]; exact ⟨⟨_, rfl, rfl⟩, ⟨_, rfl, rfl⟩, ⟨_, _, _, rfl, rfl, rfl, rfl⟩⟩
  · intro a hMo; cases hMo with | inl h => rw [h.1] at h; nomatch h.2 | inr h => rw [h.1] at h; nomatch h.2
  · intro a b c h1 h2
    cases h1 with
    | inl h1' => cases h2 with | inl h2' => rw [h1'.2] at h2'; nomatch h2'.1 | inr h2' => rw [h1'.2] at h2'; nomatch h2'.1
    | inr h1' => cases h2 with | inl h2' => rw [h1'.2] at h2'; nomatch h2'.1 | inr h2' => rw [h1'.2] at h2'; nomatch h2'.1
  · intro a b hNe ha hb hLoc
    cases ha with | intro ea hA => cases hb with | intro eb hB =>
    cases hLoc with | intro ea' hL => cases hL with | intro eb' hL' => cases hL' with | intro l hLocEq =>
    rw [hA.1] at hLocEq; injection hLocEq.1 with hEaEq; rw [← hEaEq] at hLocEq
    rw [hB.1] at hLocEq; injection hLocEq.2.1 with hEbEq; rw [← hEbEq] at hLocEq
    cases lookupById_sbScAcq_lt6 hA.1 with
    | inl ha0 =>
      cases lookupById_sbScAcq_lt6 hB.1 with
      | inl hb0 => exact False.elim (hNe (ha0.1.trans hb0.1.symm))
      | inr s => cases s with
      | inl hb1 => rw [ha0.2, hb1.2] at hLocEq; injection hLocEq.2.2.1 with p; injection hLocEq.2.2.2 with q; rw [← p] at q; nomatch q
      | inr s => cases s with
      | inl hb2 => exact Or.inl (Or.inl ⟨ha0.1, hb2.1⟩)
      | inr s => cases s with
      | inl hb3 => rw [hb3.2] at hB; exact Bool.noConfusion hB.2
      | inr s => cases s with
      | inl hb4 => rw [ha0.2, hb4.2] at hLocEq; injection hLocEq.2.2.1 with p; injection hLocEq.2.2.2 with q; rw [← p] at q; nomatch q
      | inr hb5 => rw [hb5.2] at hB; exact Bool.noConfusion hB.2
    | inr s => cases s with
    | inl ha1 =>
      cases lookupById_sbScAcq_lt6 hB.1 with
      | inl hb0 => rw [ha1.2, hb0.2] at hLocEq; injection hLocEq.2.2.1 with p; injection hLocEq.2.2.2 with q; rw [← p] at q; nomatch q
      | inr s => cases s with
      | inl hb1 => exact False.elim (hNe (ha1.1.trans hb1.1.symm))
      | inr s => cases s with
      | inl hb2 => rw [ha1.2, hb2.2] at hLocEq; injection hLocEq.2.2.1 with p; injection hLocEq.2.2.2 with q; rw [← p] at q; nomatch q
      | inr s => cases s with
      | inl hb3 => rw [hb3.2] at hB; exact Bool.noConfusion hB.2
      | inr s => cases s with
      | inl hb4 => exact Or.inl (Or.inr ⟨ha1.1, hb4.1⟩)
      | inr hb5 => rw [hb5.2] at hB; exact Bool.noConfusion hB.2
    | inr s => cases s with
    | inl ha2 =>
      cases lookupById_sbScAcq_lt6 hB.1 with
      | inl hb0 => exact Or.inr (Or.inl ⟨hb0.1, ha2.1⟩)
      | inr s => cases s with
      | inl hb1 => rw [ha2.2, hb1.2] at hLocEq; injection hLocEq.2.2.1 with p; injection hLocEq.2.2.2 with q; rw [← p] at q; nomatch q
      | inr s => cases s with
      | inl hb2 => exact False.elim (hNe (ha2.1.trans hb2.1.symm))
      | inr s => cases s with
      | inl hb3 => rw [hb3.2] at hB; exact Bool.noConfusion hB.2
      | inr s => cases s with
      | inl hb4 => rw [ha2.2, hb4.2] at hLocEq; injection hLocEq.2.2.1 with p; injection hLocEq.2.2.2 with q; rw [← p] at q; nomatch q
      | inr hb5 => rw [hb5.2] at hB; exact Bool.noConfusion hB.2
    | inr s => cases s with
    | inl ha3 => rw [ha3.2] at hA; exact Bool.noConfusion hA.2
    | inr s => cases s with
    | inl ha4 =>
      cases lookupById_sbScAcq_lt6 hB.1 with
      | inl hb0 => rw [ha4.2, hb0.2] at hLocEq; injection hLocEq.2.2.1 with p; injection hLocEq.2.2.2 with q; rw [← p] at q; nomatch q
      | inr s => cases s with
      | inl hb1 => exact Or.inr (Or.inr ⟨hb1.1, ha4.1⟩)
      | inr s => cases s with
      | inl hb2 => rw [ha4.2, hb2.2] at hLocEq; injection hLocEq.2.2.1 with p; injection hLocEq.2.2.2 with q; rw [← p] at q; nomatch q
      | inr s => cases s with
      | inl hb3 => rw [hb3.2] at hB; exact Bool.noConfusion hB.2
      | inr s => cases s with
      | inl hb4 => exact False.elim (hNe (ha4.1.trans hb4.1.symm))
      | inr hb5 => rw [hb5.2] at hB; exact Bool.noConfusion hB.2
    | inr ha5 => rw [ha5.2] at hA; exact Bool.noConfusion hA.2
  · intro i w hNe hi hw hLoc
    cases hi with | intro ei hI => cases hw with | intro ew hW =>
    cases hLoc with | intro ei' hL => cases hL with | intro ew' hL' => cases hL' with | intro l hLocEq =>
    rw [hI.1] at hLocEq; injection hLocEq.1 with hEiEq; rw [← hEiEq] at hLocEq
    rw [hW.1] at hLocEq; injection hLocEq.2.1 with hEwEq; rw [← hEwEq] at hLocEq
    cases lookupById_sbScAcq_lt6 hI.1 with
    | inl hi0 =>
      cases lookupById_sbScAcq_lt6 hW.1 with
      | inl hw0 => exact False.elim (hNe (hi0.1.trans hw0.1.symm))
      | inr s => cases s with
      | inl hw1 => rw [hi0.2, hw1.2] at hLocEq; injection hLocEq.2.2.1 with p; injection hLocEq.2.2.2 with q; rw [← p] at q; nomatch q
      | inr s => cases s with
      | inl hw2 => exact Or.inl ⟨hi0.1, hw2.1⟩
      | inr s => cases s with
      | inl hw3 => rw [hw3.2] at hW; exact Bool.noConfusion hW.2
      | inr s => cases s with
      | inl hw4 => rw [hi0.2, hw4.2] at hLocEq; injection hLocEq.2.2.1 with p; injection hLocEq.2.2.2 with q; rw [← p] at q; nomatch q
      | inr hw5 => rw [hw5.2] at hW; exact Bool.noConfusion hW.2
    | inr s => cases s with
    | inl hi1 =>
      cases lookupById_sbScAcq_lt6 hW.1 with
      | inl hw0 => rw [hi1.2, hw0.2] at hLocEq; injection hLocEq.2.2.1 with p; injection hLocEq.2.2.2 with q; rw [← p] at q; nomatch q
      | inr s => cases s with
      | inl hw1 => exact False.elim (hNe (hi1.1.trans hw1.1.symm))
      | inr s => cases s with
      | inl hw2 => rw [hi1.2, hw2.2] at hLocEq; injection hLocEq.2.2.1 with p; injection hLocEq.2.2.2 with q; rw [← p] at q; nomatch q
      | inr s => cases s with
      | inl hw3 => rw [hw3.2] at hW; exact Bool.noConfusion hW.2
      | inr s => cases s with
      | inl hw4 => exact Or.inr ⟨hi1.1, hw4.1⟩
      | inr hw5 => rw [hw5.2] at hW; exact Bool.noConfusion hW.2
    | inr s => cases s with
    | inl h => rw [h.2] at hI; exact Bool.noConfusion hI.2
    | inr s => cases s with
    | inl h => rw [h.2] at hI; exact Bool.noConfusion hI.2
    | inr s => cases s with
    | inl h => rw [h.2] at hI; exact Bool.noConfusion hI.2
    | inr h => rw [h.2] at hI; exact Bool.noConfusion hI.2

theorem sbScAcq_valid_mca : ValidRc11Mca sbScAcqGraph :=
  ⟨sbScAcq_wellFormed, sbScAcq_consistent_mca⟩

/-- Positive non-vacuity canary for single-event `SeqCst` RMWs under `FrEdge`
excluding identity: `0: init(x=0)`, `1: T1 RMW_sc(x)` reading from `0` with
`mo 0 1` is both `WellFormedRc11` and `ConsistentRc11Mca`. -/
def rmwSeqCstEvents : List MemEvent :=
  [ ev 0 0 .initWrite (some 0)
  , ev 1 1 (.atomicRmw .seqCst) (some 0) ]

def rmwSeqCstGraph : ExecutionGraph where
  events := rmwSeqCstEvents
  eventOf := lookupById rmwSeqCstEvents
  po _ _ := False
  rf w r := w = 0 ∧ r = 1
  mo w1 w2 := w1 = 0 ∧ w2 = 1
  futexSync _ _ := False

private theorem rmwSeqCst_cases {x : EventId} {e : MemEvent}
    (h : lookupById rmwSeqCstEvents x = some e) :
    (x = 0 ∧ e = ev 0 0 .initWrite (some 0)) ∨
    (x = 1 ∧ e = ev 1 1 (.atomicRmw .seqCst) (some 0)) := by
  cases x with
  | zero => dsimp only [lookupById, rmwSeqCstEvents] at h; injection h with hEq; exact Or.inl ⟨rfl, hEq.symm⟩
  | succ n =>
    cases n with
    | zero => dsimp only [lookupById, rmwSeqCstEvents] at h; injection h with hEq; exact Or.inr ⟨rfl, hEq.symm⟩
    | succ _ => dsimp only [lookupById, rmwSeqCstEvents] at h; nomatch h

private theorem rmwSeqCst_no_fr {a b : EventId} :
    ¬ FrEdge rmwSeqCstGraph a b := by
  intro hFr
  cases hFr with
  | intro w hP => exact hP.2.2 (hP.1.2.trans hP.2.1.2.symm)

private theorem rmwSeqCst_no_hb {a b : EventId} :
    ¬ HappensBefore rmwSeqCstGraph a b := by
  intro hHb
  have hBase : ∀ x y, ¬ relUnion rmwSeqCstGraph.po (SyncWith rmwSeqCstGraph) x y := by
    intro x y hStep
    cases hStep with
    | inl hPo => exact hPo
    | inr hSw =>
      cases hSw with
      | inl c1 =>
        cases c1.2.2.1 with | intro w' hW =>
        cases hW.1 with
        | refl _ =>
          have hEq : x = 0 := hW.2.1
          rw [hEq] at c1
          cases c1.1 with | intro e hE =>
          dsimp only [rmwSeqCstGraph, lookupById, rmwSeqCstEvents] at hE
          injection hE.1 with hEv; rw [← hEv] at hE
          exact Bool.noConfusion hE.2
        | rmwStep _ hRf2 _ =>
          have hEq : w' = 0 := hW.2.1
          rw [hEq] at hRf2; nomatch hRf2.2
      | inr r1 => cases r1 with
      | inl c2 =>
        cases c2.2.2.1 with
        | intro _ hW => exact False.elim hW.1
      | inr r2 => cases r2 with
      | inl c3 =>
        cases c3.2.2.1 with
        | intro _ hR => exact False.elim hR.2.2
      | inr r3 => cases r3 with
      | inl c4 =>
        cases c4.2.2.1 with
        | intro _ hW =>
          cases hW with
          | intro _ hR => exact False.elim hR.1
      | inr hFx => exact hFx
  cases hHb with
  | single hS => exact hBase _ _ hS
  | tail _ hS => exact hBase _ _ hS

theorem rmwSeqCst_valid_mca : ValidRc11Mca rmwSeqCstGraph := by
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_⟩⟩
  · intro _ _ hPo; exact False.elim hPo
  · intro _ hPo; exact False.elim hPo
  · intro _ _ _ hPo; exact False.elim hPo
  · intro w r hRf
    rw [hRf.1, hRf.2]
    exact ⟨⟨_, rfl, rfl⟩, ⟨_, rfl, rfl⟩, ⟨_, _, _, rfl, rfl, rfl, rfl⟩⟩
  · intro w1 w2 r h1 h2; rw [h1.1, h2.1]
  · intro r hR
    cases hR with | intro er hEr =>
    cases rmwSeqCst_cases hEr.1 with
    | inl h0 => rw [h0.2] at hEr; exact Bool.noConfusion hEr.2
    | inr h1 => rw [h1.1]; exact ⟨0, rfl, rfl⟩
  · intro w1 w2 hMo
    rw [hMo.1, hMo.2]
    exact ⟨⟨_, rfl, rfl⟩, ⟨_, rfl, rfl⟩, ⟨_, _, _, rfl, rfl, rfl, rfl⟩⟩
  · intro a hMo; rw [hMo.1] at hMo; nomatch hMo.2
  · intro a b c h1 h2; rw [h1.2] at h2; nomatch h2.1
  · intro a b hNe ha hb _
    cases ha with | intro ea hA => cases hb with | intro eb hB =>
    cases rmwSeqCst_cases hA.1 with
    | inl h0 =>
      cases rmwSeqCst_cases hB.1 with
      | inl hb0 => exact False.elim (hNe (h0.1.trans hb0.1.symm))
      | inr hb1 => exact Or.inl ⟨h0.1, hb1.1⟩
    | inr h1 =>
      cases rmwSeqCst_cases hB.1 with
      | inl hb0 => exact Or.inr ⟨hb0.1, h1.1⟩
      | inr hb1 => exact False.elim (hNe (h1.1.trans hb1.1.symm))
  · intro i w hNe hi hw _
    cases hi with | intro ei hI => cases hw with | intro ew hW =>
    cases rmwSeqCst_cases hI.1 with
    | inl hi0 =>
      cases rmwSeqCst_cases hW.1 with
      | inl hw0 => exact False.elim (hNe (hi0.1.trans hw0.1.symm))
      | inr hw1 => exact ⟨hi0.1, hw1.1⟩
    | inr hi1 => rw [hi1.2] at hI; exact Bool.noConfusion hI.2
  · intro x hOpt
    cases hOpt with
    | inl hHb => exact rmwSeqCst_no_hb hHb
    | inr hComp => cases hComp with | intro _ hP => exact rmwSeqCst_no_hb hP.1
  · intro w r hRf _
    refine ⟨hRf, ?_⟩
    intro hBet
    cases hBet with | intro w' hW =>
    rw [hRf.2] at hW
    rw [hW.2.1] at hW
    nomatch hW.1.2
  · intro x hNta
    have hStep : ∀ a b, relUnion rmwSeqCstGraph.po rmwSeqCstGraph.rf a b → a = 0 ∧ b = 1 := by
      intro a b hS
      cases hS with
      | inl hPo => exact False.elim hPo
      | inr hRf => exact hRf
    have hTc : ∀ a b, RelTransGen (relUnion rmwSeqCstGraph.po rmwSeqCstGraph.rf) a b → a = 0 ∧ b = 1 := by
      intro a b hT
      induction hT with
      | single h1 => exact hStep _ _ h1
      | tail _ h2 ih => have h2' := hStep _ _ h2; rw [ih.2] at h2'; nomatch h2'.1
    have hx := hTc _ _ hNta
    rw [hx.1] at hx; nomatch hx.2
  · have hPscSubMo : ∀ a b,
        relUnion (relUnion (PscBase rmwSeqCstGraph) (PscFence rmwSeqCstGraph))
          (McaScReadVis rmwSeqCstGraph) a b → a = 0 ∧ b = 1 := by
      intro a b hE
      cases hE with
      | inl hPF =>
        cases hPF with
        | inl hPB =>
          cases hPB with | intro x hX => cases hX with | intro y hTri =>
          have hx : a = x ∧ x = 1 := by
            cases hTri.1 with
            | inl hAcc =>
              refine ⟨hAcc.1, ?_⟩
              cases hAcc.2 with | intro e hE =>
              rw [hAcc.1] at hE
              cases rmwSeqCst_cases hE.1 with
              | inl h0 => rw [h0.2] at hE; exact Bool.noConfusion hE.2
              | inr h1 => exact h1.1
            | inr hF =>
              cases hF.1 with | intro e hE =>
              cases rmwSeqCst_cases hE.1 with
              | inl h0 => rw [h0.2] at hE; exact Bool.noConfusion hE.2
              | inr h1 => rw [h1.2] at hE; exact Bool.noConfusion hE.2
          rw [hx.2] at hTri
          cases hTri.2.1 with
          | inl hPo => exact False.elim hPo
          | inr r1 => cases r1 with
          | inl hMid => cases hMid with | intro p hP => cases hP with | intro q hQ => exact False.elim hQ.1.1
          | inr r2 => cases r2 with
          | inl hHbL => exact False.elim (rmwSeqCst_no_hb hHbL.1)
          | inr r3 => cases r3 with
          | inl hMo => nomatch hMo.1
          | inr hFr => exact False.elim (rmwSeqCst_no_fr hFr)
        | inr hPFen =>
          cases hPFen.1 with | intro e hE =>
          cases rmwSeqCst_cases hE.1 with
          | inl h0 => rw [h0.2] at hE; exact Bool.noConfusion hE.2
          | inr h1 => rw [h1.2] at hE; exact Bool.noConfusion hE.2
      | inr hMca =>
        cases hMca.2.2 with | intro _ hFr => exact False.elim (rmwSeqCst_no_fr hFr.1)
    intro x hCyc
    have hTc : ∀ a b,
        RelTransGen (relUnion (relUnion (PscBase rmwSeqCstGraph) (PscFence rmwSeqCstGraph))
          (McaScReadVis rmwSeqCstGraph)) a b → a = 0 ∧ b = 1 := by
      intro a b hT
      induction hT with
      | single h1 => exact hPscSubMo _ _ h1
      | tail _ h2 ih => have h2' := hPscSubMo _ _ h2; rw [ih.2] at h2'; nomatch h2'.1
    have hx := hTc _ _ hCyc
    rw [hx.1] at hx; nomatch hx.2
  · intro _ _ hFx; exact False.elim hFx

/-- Negative atomicity witness (`rf W R` with inverted `mo R W`):
`0: T1 W_rlx(x)`, `1: T2 RMW_rlx(x)` with `rf 0 1` and `mo 1 0` is
well-formed yet forbidden by `RmwAtomicityRc11`. -/
def rmwInvertedEvents : List MemEvent :=
  [ ev 0 1 (.atomicStore .relaxed) (some 0)
  , ev 1 2 (.atomicRmw .relaxed) (some 0) ]

def rmwInvertedGraph : ExecutionGraph where
  events := rmwInvertedEvents
  eventOf := lookupById rmwInvertedEvents
  po _ _ := False
  rf w r := w = 0 ∧ r = 1
  mo w1 w2 := w1 = 1 ∧ w2 = 0
  futexSync _ _ := False

private theorem rmwInverted_cases {x : EventId} {e : MemEvent}
    (h : lookupById rmwInvertedEvents x = some e) :
    (x = 0 ∧ e = ev 0 1 (.atomicStore .relaxed) (some 0)) ∨
    (x = 1 ∧ e = ev 1 2 (.atomicRmw .relaxed) (some 0)) := by
  cases x with
  | zero => dsimp only [lookupById, rmwInvertedEvents] at h; injection h with hEq; exact Or.inl ⟨rfl, hEq.symm⟩
  | succ n =>
    cases n with
    | zero => dsimp only [lookupById, rmwInvertedEvents] at h; injection h with hEq; exact Or.inr ⟨rfl, hEq.symm⟩
    | succ _ => dsimp only [lookupById, rmwInvertedEvents] at h; nomatch h

theorem rmwInverted_wellFormed : WellFormedRc11 rmwInvertedGraph := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro _ _ hPo; exact False.elim hPo
  · intro _ hPo; exact False.elim hPo
  · intro _ _ _ hPo; exact False.elim hPo
  · intro w r hRf
    rw [hRf.1, hRf.2]
    exact ⟨⟨_, rfl, rfl⟩, ⟨_, rfl, rfl⟩, ⟨_, _, _, rfl, rfl, rfl, rfl⟩⟩
  · intro w1 w2 r h1 h2; rw [h1.1, h2.1]
  · intro r hR
    cases hR with | intro er hEr =>
    cases rmwInverted_cases hEr.1 with
    | inl h0 => rw [h0.2] at hEr; exact Bool.noConfusion hEr.2
    | inr h1 => rw [h1.1]; exact ⟨0, rfl, rfl⟩
  · intro w1 w2 hMo
    rw [hMo.1, hMo.2]
    exact ⟨⟨_, rfl, rfl⟩, ⟨_, rfl, rfl⟩, ⟨_, _, _, rfl, rfl, rfl, rfl⟩⟩
  · intro a hMo; rw [hMo.1] at hMo; nomatch hMo.2
  · intro a b c h1 h2; rw [h1.2] at h2; nomatch h2.1
  · intro a b hNe ha hb _
    cases ha with | intro ea hA => cases hb with | intro eb hB =>
    cases rmwInverted_cases hA.1 with
    | inl h0 =>
      cases rmwInverted_cases hB.1 with
      | inl hb0 => exact False.elim (hNe (h0.1.trans hb0.1.symm))
      | inr hb1 => exact Or.inr ⟨hb1.1, h0.1⟩
    | inr h1 =>
      cases rmwInverted_cases hB.1 with
      | inl hb0 => exact Or.inl ⟨h1.1, hb0.1⟩
      | inr hb1 => exact False.elim (hNe (h1.1.trans hb1.1.symm))
  · intro i _ _ hi _ _
    cases hi with | intro ei hI =>
    cases rmwInverted_cases hI.1 with
    | inl h0 => rw [h0.2] at hI; exact Bool.noConfusion hI.2
    | inr h1 => rw [h1.2] at hI; exact Bool.noConfusion hI.2

theorem rmw_rf_mo_inverted_forbidden :
    ¬ ConsistentRc11 rmwInvertedGraph ∧ ¬ ConsistentRc11Mca rmwInvertedGraph := by
  have hNot : ¬ RmwAtomicityRc11 rmwInvertedGraph := by
    intro hAtom
    have hMo01 := (hAtom 0 1 ⟨rfl, rfl⟩ ⟨_, rfl, rfl⟩).1
    nomatch hMo01.1
  exact ⟨fun h => hNot h.2.1, fun h => hNot h.2.1⟩

/-- General `CoWR`-from-init impossibility: under `ValidRc11` (and hence
`ValidRc11Mca`), a read `r` `po`-after a same-location write `w` cannot read
from an initialization write `i` (`i ≠ w`, `r ≠ w`), because `WellFormedRc11`
forces `G.mo i w`, creating an `hb ; fr` cycle `(w —po→ r —fr→ w)`. -/
theorem cowr_from_init_forbidden {G : ExecutionGraph}
    (hVal : ValidRc11 G)
    {i w r : EventId}
    (hNeIW : i ≠ w) (hNeRW : r ≠ w)
    (hInit : EventHasKind G i isInitWriteKind)
    (hWrite : EventHasKind G w isWriteKind)
    (hLoc : SameLoc G i w)
    (hPo : G.po w r) (hRf : G.rf i r) : False := by
  have hMo : G.mo i w :=
    hVal.1.2.2.2.2.2.2.2.2.2.2 i w hNeIW hInit hWrite hLoc
  have hHb : HappensBefore G w r := RelTransGen.single (Or.inl hPo)
  have hFr : FrEdge G r w := ⟨i, hRf, hMo, hNeRW⟩
  have hEco : EcoOrder G r w := RelTransGen.single (Or.inr (Or.inr hFr))
  exact hVal.2.1 w (Or.inr ⟨r, hHb, hEco⟩)

/-- Negative `CoWR`-from-init witness attempting to place `initWrite` `mo`-last:
`0: init(x=0)`, `1: T1 W_rlx(x, 1) —po→ 2: T1 R_rlx(x)` reading `0` with
`mo 1 0`. Forbidden under `ValidRc11` (and `ValidRc11Mca`) because
`WellFormedRc11` enforces `initWrite` `mo`-minimality. -/
def cowrFromInitEvents : List MemEvent :=
  [ ev 0 0 .initWrite (some 0)
  , ev 1 1 (.atomicStore .relaxed) (some 0)
  , ev 2 1 (.atomicLoad .relaxed) (some 0) ]

def cowrFromInitGraph : ExecutionGraph where
  events := cowrFromInitEvents
  eventOf := lookupById cowrFromInitEvents
  po a b := a = 1 ∧ b = 2
  rf w r := w = 0 ∧ r = 2
  mo w1 w2 := w1 = 1 ∧ w2 = 0
  futexSync _ _ := False

theorem cowrFromInit_forbidden :
    ¬ ValidRc11 cowrFromInitGraph ∧ ¬ ValidRc11Mca cowrFromInitGraph := by
  have hNotWf : ¬ WellFormedRc11 cowrFromInitGraph := by
    intro hWf
    have hMo01 :=
      hWf.2.2.2.2.2.2.2.2.2.2 0 1 (fun h => by nomatch h)
        ⟨_, rfl, rfl⟩ ⟨_, rfl, rfl⟩ ⟨_, _, _, rfl, rfl, rfl, rfl⟩
    nomatch hMo01.1
  exact ⟨fun h => hNotWf h.1, fun h => hNotWf h.1⟩

end Anneal.WmmIsa.Rc11Mca

end
