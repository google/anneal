-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

-- anneal-trust-tier: candidate:mir_semantics
prelude
import Init.NotationExtra

namespace Trusted.Correspondence.Rc11Declarative

/-!
# Declarative RC11 (`P0982R1` + `P0668R5`) Reference Memory Model
(`Trusted.Correspondence.Rc11Declarative`)

**HUMAN COMPREHENSION PRIORITY:**
This module defines the tactic-free declarative axiomatic C++20 / Rust RC11
weak-memory reference specification (`P0982R1` release sequences + `P0668R5`
strong sequentially consistent relation `psc` + RC11 no-thin-air acyclicity
`po ∪ rf` + futex wake->wait synchronization). It serves as the independent
Pass-2 correspondence target for Anneal's operational weak-memory semantics,
importing only `Init.NotationExtra` (zero `Anneal.*`, `Miri.*`, or
`Trusted.MirSemantics.*` imports; zero tactics; zero `._unsafe_rec`; zero
`sorry`).

## Normative Sources

- Ori Lahav, Viktor Vafeiadis, Jeehoon Kang, Chung-Kil Hur, and Derek Dreyer,
  *"Repairing Sequential Consistency in C/C++11"*, PLDI 2017 (RC11 axiomatic
  model: `coherence`, `atomicity`, `psc_base`, `psc_f`, and `acyclic (po ∪ rf)`
  no-thin-air).
- ISO/IEC JTC1/SC22/WG21 `P0982R1` (*"Weaken Release Sequences"*, adopted in
  C++20 `[intro.races]/13`): release sequences include optional same-thread
  same-location atomic writes and contiguous `rf`-linked RMW chains, never
  non-RMW writes from other threads.
- ISO/IEC JTC1/SC22/WG21 `P0668R5` (*"Revising the C++ memory model"*, adopted
  in C++20 `[atomics.order]/3-4`): strong SC consistency via `scb`, `psc_base`,
  `psc_f`, and total SC order `S` (`ExecGraph.sc`).
- Rust `core::sync::atomic::Ordering` and `std::sys::sync::futex` wake->wait
  synchronization semantics (`Ordering`, `EventLabel.futexWait`,
  `EventLabel.futexWake`).

## Design Notes

1. **Merged RMW (`EventLabel.rmw`) Events:** Each successful atomic RMW is a
   single event acting as both a read (`readVal`) and a write (`writeVal`).
   Accordingly, `rb` (`fr`) subtracts identity (`a ≠ b`), `Coherence` requires
   both `irrefl (hb ; eco?)` and `irrefl eco` (supplying the internal
   read-before-write edge of a merged RMW so an RMW cannot read from a write
   ordered after it in `mo`), and `Atomicity` enforces
   `empty (rmwRel ∩ (rb ; mo))` (no intervening write in `mo` between the
   source write of an RMW and the RMW itself).
2. **Initialization (`EventLabel.init`):** Initial writes carry `tid = none`,
   are strictly minimal per location in `mo`, do not participate in per-thread
   `po`, and do not race with program accesses in `DataRace`.
3. **Futex Synchronization (`futexWait` / `futexWake`):** `futexWait` performs
   a `relaxed` atomic read of `loc` observing `observed`; when
   `observed = expected`, an optional `ExecGraph.futexSw` edge from a
   `futexWake` with `0 < count` on the same location adds a `sw` edge, while
   omitting `futexSw` models spurious wakeups without synchronization.
-/

/-! ## 1. Pure Binary Relation Algebra -/

/-- A homogeneous binary relation over `α`. -/
abbrev Rel (α : Type) := α → α → Prop

namespace Rel

/-- Empty relation. -/
def empty {α : Type} : Rel α := fun _ _ => False

/-- Identity (diagonal) relation. -/
def id {α : Type} : Rel α := fun a b => a = b

/-- Domain restriction `[P]` represented as a sub-identity relation. -/
def dom {α : Type} (P : α → Prop) : Rel α := fun a b => P a ∧ a = b

/-- Union of two relations (`r1 ∪ r2`). -/
def union {α : Type} (r1 r2 : Rel α) : Rel α := fun a b => r1 a b ∨ r2 a b

/-- Intersection of two relations (`r1 ∩ r2`). -/
def inter {α : Type} (r1 r2 : Rel α) : Rel α := fun a b => r1 a b ∧ r2 a b

/-- Difference of two relations (`r1 \ r2`). -/
def diff {α : Type} (r1 r2 : Rel α) : Rel α := fun a b => r1 a b ∧ ¬ r2 a b

/-- Relational composition (`r1 ; r2`). -/
def comp {α : Type} (r1 r2 : Rel α) : Rel α := fun a c => ∃ b, r1 a b ∧ r2 b c

/-- Converse / inverse relation (`r⁻¹`). -/
def inv {α : Type} (r : Rel α) : Rel α := fun a b => r b a

/-- Reflexive closure (`r?`). -/
def rc {α : Type} (r : Rel α) : Rel α := fun a b => a = b ∨ r a b

/-- Transitive closure (`r+`), right-linear for direct inversion. -/
inductive tc {α : Type} (r : Rel α) : α → α → Prop where
  | single {a b : α} : r a b → tc r a b
  | step {a b c : α} : r a b → tc r b c → tc r a c

/-- Reflexive-transitive closure (`r*`). -/
def rtc {α : Type} (r : Rel α) : Rel α := rc (tc r)

/-- Emptiness predicate (`r = ∅`). -/
def isEmpty {α : Type} (r : Rel α) : Prop := ∀ a b, ¬ r a b

/-- Irreflexivity predicate (`∀ a, ¬ r a a`). -/
def irrefl {α : Type} (r : Rel α) : Prop := ∀ a, ¬ r a a

/-- Acyclicity predicate (`irreflexive (r+)`). -/
def acyclic {α : Type} (r : Rel α) : Prop := irrefl (tc r)

/-- Transitivity predicate. -/
def trans {α : Type} (r : Rel α) : Prop :=
  ∀ a b c, r a b → r b c → r a c

/-- Relation inclusion (`r1 ⊆ r2`). -/
def sub {α : Type} (r1 r2 : Rel α) : Prop := ∀ a b, r1 a b → r2 a b

end Rel

/-! ## 2. Memory Orderings, Events, and Execution Graphs -/

/-- Memory orderings matching C++20 (`std::memory_order`) and Rust
(`core::sync::atomic::Ordering`), extended with `nonAtomic` for plain
non-atomic memory accesses. -/
inductive Ordering where
  | nonAtomic
  | relaxed
  | acquire
  | release
  | acqRel
  | seqCst

namespace Ordering

/-- `true` iff `ord` is an atomic ordering (anything other than `nonAtomic`).
-/
def isAtomic : Ordering → Bool
  | .nonAtomic => false
  | .relaxed => true
  | .acquire => true
  | .release => true
  | .acqRel => true
  | .seqCst => true

/-- `true` iff `ord` is `nonAtomic`. -/
def isNonAtomic : Ordering → Bool
  | .nonAtomic => true
  | .relaxed => false
  | .acquire => false
  | .release => false
  | .acqRel => false
  | .seqCst => false

/-- `true` iff `ord` carries acquire semantics (`acquire`, `acqRel`, or
`seqCst`). -/
def isAcquire : Ordering → Bool
  | .nonAtomic => false
  | .relaxed => false
  | .acquire => true
  | .release => false
  | .acqRel => true
  | .seqCst => true

/-- `true` iff `ord` carries release semantics (`release`, `acqRel`, or
`seqCst`). -/
def isRelease : Ordering → Bool
  | .nonAtomic => false
  | .relaxed => false
  | .acquire => false
  | .release => true
  | .acqRel => true
  | .seqCst => true

/-- `true` iff `ord` is sequentially consistent (`seqCst`). -/
def isSeqCst : Ordering → Bool
  | .nonAtomic => false
  | .relaxed => false
  | .acquire => false
  | .release => false
  | .acqRel => false
  | .seqCst => true

/-- Structural boolean equality on `Ordering`. -/
def beq (o1 o2 : Ordering) : Bool :=
  match o1, o2 with
  | .nonAtomic, .nonAtomic => true
  | .relaxed, .relaxed => true
  | .acquire, .acquire => true
  | .release, .release => true
  | .acqRel, .acqRel => true
  | .seqCst, .seqCst => true
  | .nonAtomic, .relaxed => false
  | .nonAtomic, .acquire => false
  | .nonAtomic, .release => false
  | .nonAtomic, .acqRel => false
  | .nonAtomic, .seqCst => false
  | .relaxed, .nonAtomic => false
  | .relaxed, .acquire => false
  | .relaxed, .release => false
  | .relaxed, .acqRel => false
  | .relaxed, .seqCst => false
  | .acquire, .nonAtomic => false
  | .acquire, .relaxed => false
  | .acquire, .release => false
  | .acquire, .acqRel => false
  | .acquire, .seqCst => false
  | .release, .nonAtomic => false
  | .release, .relaxed => false
  | .release, .acquire => false
  | .release, .acqRel => false
  | .release, .seqCst => false
  | .acqRel, .nonAtomic => false
  | .acqRel, .relaxed => false
  | .acqRel, .acquire => false
  | .acqRel, .release => false
  | .acqRel, .seqCst => false
  | .seqCst, .nonAtomic => false
  | .seqCst, .relaxed => false
  | .seqCst, .acquire => false
  | .seqCst, .release => false
  | .seqCst, .acqRel => false

/-- Ordering strength partial order (`o1 ≤ o2`). -/
def le (o1 o2 : Ordering) : Bool :=
  (!o1.isAtomic || o2.isAtomic) &&
  (!o1.isAcquire || o2.isAcquire) &&
  (!o1.isRelease || o2.isRelease) &&
  (!o1.isSeqCst || o2.isSeqCst)

end Ordering

/-- Unique identifier for an event in an execution graph. -/
abbrev EventId := Nat

/-- Identifier for an executing thread. -/
abbrev ThreadId := Nat

/-- Abstract memory / futex address. -/
abbrev Location := Nat

/-- Abstract scalar value read or written by a memory event. -/
abbrev Val := Nat

/-- Action label of an RC11 execution event. -/
inductive EventLabel where
  /-- Initial pre-thread write to `loc` with value `val`. -/
  | init (loc : Location) (val : Val)
  /-- Memory load from `loc` reading `val` with ordering `ord`. -/
  | read (loc : Location) (val : Val) (ord : Ordering)
  /-- Memory store to `loc` writing `val` with ordering `ord`. -/
  | write (loc : Location) (val : Val) (ord : Ordering)
  /-- Successful atomic read-modify-write on `loc`, reading `readVal` and
  writing `writeVal` with ordering `ord`. -/
  | rmw (loc : Location) (readVal : Val) (writeVal : Val) (ord : Ordering)
  /-- Atomic thread fence with ordering `ord`. -/
  | fence (ord : Ordering)
  /-- Futex wait on `loc`: performs a `relaxed` atomic read observing
  `observed`; parks if `observed = expected` and may resume via `futexSw` or
  spuriously. -/
  | futexWait (loc : Location) (expected : Val) (observed : Val)
  /-- Futex wake on `loc` waking up to `count` parked waiters. -/
  | futexWake (loc : Location) (count : Nat)

namespace EventLabel

/-- Target location of an event label, if any (`none` for `fence`). -/
def loc? : EventLabel → Option Location
  | .init loc _ => some loc
  | .read loc _ _ => some loc
  | .write loc _ _ => some loc
  | .rmw loc _ _ _ => some loc
  | .fence _ => none
  | .futexWait loc _ _ => some loc
  | .futexWake loc _ => some loc

/-- Value observed by a read-bearing event label. -/
def readVal? : EventLabel → Option Val
  | .init _ _ => none
  | .read _ val _ => some val
  | .write _ _ _ => none
  | .rmw _ readVal _ _ => some readVal
  | .fence _ => none
  | .futexWait _ _ observed => some observed
  | .futexWake _ _ => none

/-- Value stored by a write-bearing event label. -/
def writeVal? : EventLabel → Option Val
  | .init _ val => some val
  | .read _ _ _ => none
  | .write _ val _ => some val
  | .rmw _ _ writeVal _ => some writeVal
  | .fence _ => none
  | .futexWait _ _ _ => none
  | .futexWake _ _ => none

/-- Memory ordering carried by an event label (`none` for `init` and
`futexWake`; `some .relaxed` for the atomic load in `futexWait`). -/
def ordering? : EventLabel → Option Ordering
  | .init _ _ => none
  | .read _ _ ord => some ord
  | .write _ _ ord => some ord
  | .rmw _ _ _ ord => some ord
  | .fence ord => some ord
  | .futexWait _ _ _ => some .relaxed
  | .futexWake _ _ => none

/-- `true` iff the label is an initial write (`init`). -/
def isInit : EventLabel → Bool
  | .init _ _ => true
  | .read _ _ _ => false
  | .write _ _ _ => false
  | .rmw _ _ _ _ => false
  | .fence _ => false
  | .futexWait _ _ _ => false
  | .futexWake _ _ => false

/-- `true` iff the label performs a memory read (`read`, `rmw`, or
`futexWait`). -/
def isRead : EventLabel → Bool
  | .init _ _ => false
  | .read _ _ _ => true
  | .write _ _ _ => false
  | .rmw _ _ _ _ => true
  | .fence _ => false
  | .futexWait _ _ _ => true
  | .futexWake _ _ => false

/-- `true` iff the label performs a memory write (`init`, `write`, or `rmw`).
-/
def isWrite : EventLabel → Bool
  | .init _ _ => true
  | .read _ _ _ => false
  | .write _ _ _ => true
  | .rmw _ _ _ _ => true
  | .fence _ => false
  | .futexWait _ _ _ => false
  | .futexWake _ _ => false

/-- `true` iff the label is an atomic read-modify-write (`rmw`). -/
def isRmw : EventLabel → Bool
  | .init _ _ => false
  | .read _ _ _ => false
  | .write _ _ _ => false
  | .rmw _ _ _ _ => true
  | .fence _ => false
  | .futexWait _ _ _ => false
  | .futexWake _ _ => false

/-- `true` iff the label is a thread fence (`fence`). -/
def isFence : EventLabel → Bool
  | .init _ _ => false
  | .read _ _ _ => false
  | .write _ _ _ => false
  | .rmw _ _ _ _ => false
  | .fence _ => true
  | .futexWait _ _ _ => false
  | .futexWake _ _ => false

/-- `true` iff the label is a `futexWait`. -/
def isFutexWait : EventLabel → Bool
  | .init _ _ => false
  | .read _ _ _ => false
  | .write _ _ _ => false
  | .rmw _ _ _ _ => false
  | .fence _ => false
  | .futexWait _ _ _ => true
  | .futexWake _ _ => false

/-- `true` iff the label is a `futexWake`. -/
def isFutexWake : EventLabel → Bool
  | .init _ _ => false
  | .read _ _ _ => false
  | .write _ _ _ => false
  | .rmw _ _ _ _ => false
  | .fence _ => false
  | .futexWait _ _ _ => false
  | .futexWake _ _ => true

/-- `true` iff the label accesses memory (`isRead || isWrite`). -/
def isMemAccess (lbl : EventLabel) : Bool :=
  lbl.isRead || lbl.isWrite

/-- `true` iff the label's memory ordering is valid under C++20 / Rust rules
(e.g., loads cannot be `release`/`acqRel`, stores cannot be `acquire`/`acqRel`,
RMWs must be atomic, and Rust fences must be `acquire`/`release`/`acqRel`/
`seqCst`). -/
def validOrdering : EventLabel → Bool
  | .init _ _ => true
  | .read _ _ ord =>
    match ord with
    | .nonAtomic => true
    | .relaxed => true
    | .acquire => true
    | .release => false
    | .acqRel => false
    | .seqCst => true
  | .write _ _ ord =>
    match ord with
    | .nonAtomic => true
    | .relaxed => true
    | .acquire => false
    | .release => true
    | .acqRel => false
    | .seqCst => true
  | .rmw _ _ _ ord =>
    match ord with
    | .nonAtomic => false
    | .relaxed => true
    | .acquire => true
    | .release => true
    | .acqRel => true
    | .seqCst => true
  | .fence ord =>
    match ord with
    | .nonAtomic => false
    | .relaxed => false
    | .acquire => true
    | .release => true
    | .acqRel => true
    | .seqCst => true
  | .futexWait _ _ _ => true
  | .futexWake _ _ => true

end EventLabel

/-- A single event in an RC11 execution graph. `tid = none` for `init` events
and `tid = some t` for thread-executed events. -/
structure Event where
  id : EventId
  tid : Option ThreadId
  label : EventLabel

/-- Look up the first event with identifier `e` in `es`. Uses `List.foldr`
so Lean emits zero `._unsafe_rec` auxiliaries while remaining computable. -/
def findEventInList (es : List Event) (e : EventId) : Option Event :=
  List.foldr (fun ev rest => if Nat.beq ev.id e then some ev else rest) none es

/-- `true` iff identifier `e` appears in `es`. -/
def idInEvents (e : EventId) (es : List Event) : Bool :=
  List.foldr (fun ev rest => Nat.beq ev.id e || rest) false es

/-- All event identifiers in `es` are pairwise distinct. -/
def distinctEventIds (es : List Event) : Prop :=
  List.rec True
    (fun ev rest ih => idInEvents ev.id rest = false ∧ ih)
    es

/-- Every event in `es` has a valid ordering and satisfies
`isInit ↔ tid = none`. -/
def allEventsValid (es : List Event) : Prop :=
  List.rec True
    (fun ev _ ih =>
      ev.label.validOrdering = true ∧
      (ev.label.isInit = true ↔ ev.tid = none) ∧
      ih)
    es

/-- Declarative RC11 execution graph carrying the finite event list together
with program order (`po`), reads-from (`rf`), modification/coherence order
(`mo`), total sequentially consistent order `S` (`sc`, per `P0668R5`), and
optional futex wake->wait synchronization edges (`futexSw`). -/
structure ExecGraph where
  events : List Event
  po : Rel EventId
  rf : Rel EventId
  mo : Rel EventId
  sc : Rel EventId
  futexSw : Rel EventId := Rel.empty

namespace ExecGraph

/-- Look up event `e` in `g.events`. -/
def findEvent? (g : ExecGraph) (e : EventId) : Option Event :=
  findEventInList g.events e

end ExecGraph

/-! ## 3. Event Classification Predicates -/

/-- Event `e` is present in `g`. -/
def hasEvent (g : ExecGraph) (e : EventId) : Prop :=
  ∃ ev, g.findEvent? e = some ev

/-- Event `e` is an initial write (`init`). -/
def isInit (g : ExecGraph) (e : EventId) : Prop :=
  ∃ ev, g.findEvent? e = some ev ∧ ev.label.isInit = true

/-- Event `e` is a read (`read`, `rmw`, or `futexWait`). -/
def isRead (g : ExecGraph) (e : EventId) : Prop :=
  ∃ ev, g.findEvent? e = some ev ∧ ev.label.isRead = true

/-- Event `e` is a write (`init`, `write`, or `rmw`). -/
def isWrite (g : ExecGraph) (e : EventId) : Prop :=
  ∃ ev, g.findEvent? e = some ev ∧ ev.label.isWrite = true

/-- Event `e` is an atomic read-modify-write (`rmw`). -/
def isRmw (g : ExecGraph) (e : EventId) : Prop :=
  ∃ ev, g.findEvent? e = some ev ∧ ev.label.isRmw = true

/-- Event `e` is a fence (`fence`). -/
def isFence (g : ExecGraph) (e : EventId) : Prop :=
  ∃ ev, g.findEvent? e = some ev ∧ ev.label.isFence = true

/-- Event `e` is a `futexWait`. -/
def isFutexWait (g : ExecGraph) (e : EventId) : Prop :=
  ∃ ev, g.findEvent? e = some ev ∧ ev.label.isFutexWait = true

/-- Event `e` is a `futexWake`. -/
def isFutexWake (g : ExecGraph) (e : EventId) : Prop :=
  ∃ ev, g.findEvent? e = some ev ∧ ev.label.isFutexWake = true

/-- Event `e` accesses memory (`read`, `write`, `rmw`, `init`, or `futexWait`).
-/
def isMemAccess (g : ExecGraph) (e : EventId) : Prop :=
  ∃ ev, g.findEvent? e = some ev ∧ ev.label.isMemAccess = true

/-- Event `e` carries an atomic ordering. -/
def isAtomic (g : ExecGraph) (e : EventId) : Prop :=
  ∃ ev ord, g.findEvent? e = some ev ∧
    ev.label.ordering? = some ord ∧ ord.isAtomic = true

/-- Event `e` carries `nonAtomic` ordering. -/
def isNonAtomic (g : ExecGraph) (e : EventId) : Prop :=
  ∃ ev ord, g.findEvent? e = some ev ∧
    ev.label.ordering? = some ord ∧ ord.isNonAtomic = true

/-- Event `e` carries acquire semantics (`acquire`, `acqRel`, or `seqCst`). -/
def isAcquire (g : ExecGraph) (e : EventId) : Prop :=
  ∃ ev ord, g.findEvent? e = some ev ∧
    ev.label.ordering? = some ord ∧ ord.isAcquire = true

/-- Event `e` carries release semantics (`release`, `acqRel`, or `seqCst`). -/
def isRelease (g : ExecGraph) (e : EventId) : Prop :=
  ∃ ev ord, g.findEvent? e = some ev ∧
    ev.label.ordering? = some ord ∧ ord.isRelease = true

/-- Event `e` carries sequentially consistent semantics (`seqCst`). -/
def isSeqCst (g : ExecGraph) (e : EventId) : Prop :=
  ∃ ev ord, g.findEvent? e = some ev ∧
    ev.label.ordering? = some ord ∧ ord.isSeqCst = true

/-- Event `e` is an atomic read (`read`/`rmw` with atomic ordering, or
`futexWait`). -/
def isAtomicRead (g : ExecGraph) (e : EventId) : Prop :=
  isRead g e ∧ isAtomic g e

/-- Event `e` is an atomic write (`write`/`rmw` with atomic ordering; excludes
`init` and `nonAtomic` writes). -/
def isAtomicWrite (g : ExecGraph) (e : EventId) : Prop :=
  isWrite g e ∧ isAtomic g e

/-- Event `e` is a sequentially consistent fence (`F ∩ SC`). -/
def isScFence (g : ExecGraph) (e : EventId) : Prop :=
  isFence g e ∧ isSeqCst g e

/-- Events `a` and `b` target the same memory/futex location. -/
def sameLoc (g : ExecGraph) (a b : EventId) : Prop :=
  ∃ ev1 ev2 l,
    g.findEvent? a = some ev1 ∧
    g.findEvent? b = some ev2 ∧
    ev1.label.loc? = some l ∧
    ev2.label.loc? = some l

/-! ## 4. Derived RC11 Relations (`rb`/`fr`, `rs`, `sw`, `hb`, `eco`, `psc`) -/

/-- Reads-before / from-reads (`rb = fr = (rf⁻¹ ; mo) \ id`): read `a` read
from a write `w` that strictly precedes write `b` in `mo` (with `a ≠ b` so a
merged RMW event does not self-loop through its own source write). -/
def rb (g : ExecGraph) : Rel EventId :=
  fun a b => ∃ w, g.rf w a ∧ g.mo w b ∧ a ≠ b

/-- Alias for `rb` (from-reads). -/
abbrev fr (g : ExecGraph) : Rel EventId := rb g

/-- Same-location program order (`po|_{loc}`). -/
def poLoc (g : ExecGraph) : Rel EventId :=
  Rel.inter g.po (sameLoc g)

/-- Non-same-location program order (`po|_{\neq loc} = po \ po|_{loc}`,
matching Lahav et al. PLDI 2017 Section 2.1; includes edges incident to
fences). -/
def poNonLoc (g : ExecGraph) : Rel EventId :=
  Rel.diff g.po (sameLoc g)

/-- One `rf`-linked RMW step (`rf ; [RMW]`) used to extend a release sequence.
Under `Atomicity`, every such edge is an immediate step in `mo`. -/
def rfRmwStep (g : ExecGraph) : Rel EventId :=
  fun a b => g.rf a b ∧ isRmw g b

/-- Release sequence (`rs`, RC11 / C++20 `P0982R1`):
`[W_atomic] ; (po|_{loc})? ; [W_atomic] ; (rf ; [RMW])*`.

Starts at an atomic write `a`, optionally moves to a same-thread same-location
atomic write, and continues along zero or more contiguous `rf`-linked atomic
RMWs. Non-RMW writes from other threads never extend `rs`. -/
def rs (g : ExecGraph) : Rel EventId :=
  fun a b =>
    isAtomicWrite g a ∧
    ∃ w,
      (w = a ∨ poLoc g a w) ∧
      isAtomicWrite g w ∧
      Rel.rtc (rfRmwStep g) w b

/-- Release side of atomic `sw`: either `a` is itself a release atomic write
(`w0 = a`), or `a` is a release fence `po`-before an atomic write `w0`. -/
def swReleaseSide (g : ExecGraph) (a w0 : EventId) : Prop :=
  isRelease g a ∧
  ((isAtomicWrite g a ∧ w0 = a) ∨
   (isFence g a ∧ g.po a w0 ∧ isAtomicWrite g w0))

/-- Acquire side of atomic `sw`: either `b` is itself an acquire atomic read
(`r = b`), or `r` is an atomic read `po`-before an acquire fence `b`. -/
def swAcquireSide (g : ExecGraph) (r b : EventId) : Prop :=
  isAcquire g b ∧
  ((isAtomicRead g b ∧ r = b) ∨
   (isAtomicRead g r ∧ g.po r b ∧ isFence g b))

/-- Atomic synchronizes-with (`sw_atomic`):
`[Release] ; ([F] ; po)? ; rs ; rf ; [R_atomic] ; (po ; [F])? ; [Acquire]`. -/
def swAtomic (g : ExecGraph) : Rel EventId :=
  fun a b =>
    ∃ w0 w r,
      swReleaseSide g a w0 ∧
      rs g w0 w ∧
      g.rf w r ∧
      swAcquireSide g r b

/-- Synchronizes-with (`sw`): atomic release/acquire synchronization unioned
with futex wake->wait synchronization (`g.futexSw`). -/
def sw (g : ExecGraph) : Rel EventId :=
  Rel.union (swAtomic g) g.futexSw

/-- Happens-before (`hb = (po ∪ sw)+`). -/
def hb (g : ExecGraph) : Rel EventId :=
  Rel.tc (Rel.union g.po (sw g))

/-- Same-location happens-before (`hb|_{loc}`). -/
def hbLoc (g : ExecGraph) : Rel EventId :=
  Rel.inter (hb g) (sameLoc g)

/-- Extended coherence order (`eco = (rf ∪ mo ∪ rb)+`). -/
def eco (g : ExecGraph) : Rel EventId :=
  Rel.tc (Rel.union g.rf (Rel.union g.mo (rb g)))

/-- SC-before relation (`scb`, Lahav et al. PLDI 2017 / ISO C++20 `P0668R5`):
`po ∪ (po|_{\neq loc} ; hb ; po|_{\neq loc}) ∪ hb|_{loc} ∪ mo ∪ rb`. -/
def scb (g : ExecGraph) : Rel EventId :=
  Rel.union g.po
    (Rel.union
      (Rel.comp (poNonLoc g) (Rel.comp (hb g) (poNonLoc g)))
      (Rel.union (hbLoc g) (Rel.union g.mo (rb g))))

/-- Left SC boundary (`[SC] ∪ [F ∩ SC] ; hb?`) in `psc_base`. -/
def pscLeft (g : ExecGraph) : Rel EventId :=
  fun a b => (isSeqCst g a ∧ a = b) ∨ (isScFence g a ∧ Rel.rc (hb g) a b)

/-- Right SC boundary (`[SC] ∪ hb? ; [F ∩ SC]`) in `psc_base`. -/
def pscRight (g : ExecGraph) : Rel EventId :=
  fun a b => (isSeqCst g b ∧ a = b) ∨ (Rel.rc (hb g) a b ∧ isScFence g b)

/-- Partial SC base relation (`psc_base`, `P0668R5`):
`([SC] ∪ [F ∩ SC] ; hb?) ; scb ; ([SC] ∪ hb? ; [F ∩ SC])`. -/
def pscBase (g : ExecGraph) : Rel EventId :=
  Rel.comp (pscLeft g) (Rel.comp (scb g) (pscRight g))

/-- Partial SC fence relation (`psc_f`, `P0668R5`):
`[F ∩ SC] ; (hb ∪ hb ; eco ; hb) ; [F ∩ SC]`. -/
def pscF (g : ExecGraph) : Rel EventId :=
  fun a b =>
    isScFence g a ∧
    isScFence g b ∧
    (hb g a b ∨ Rel.comp (hb g) (Rel.comp (eco g) (hb g)) a b)

/-- Combined partial SC relation (`psc = psc_base ∪ psc_f`, `P0668R5`). -/
def psc (g : ExecGraph) : Rel EventId :=
  Rel.union (pscBase g) (pscF g)

/-- Diagonal relation identifying merged RMW events (`[RMW]`), used in the
`Atomicity` axiom `empty (rmwRel ∩ (rb ; mo))`. -/
def rmwRel (g : ExecGraph) : Rel EventId :=
  Rel.dom (isRmw g)

/-! ## 5. Well-Formedness, RC11 Consistency Axioms, and Data-Race Freedom -/

/-- Structural well-formedness of an `ExecGraph`:
- unique event identifiers, valid per-operation orderings, `init ↔ tid = none`,
  and at most one `init` per location;
- `po`: strict total order per thread on non-init events;
- `rf`: functional, total on reads, matching location and read/write values;
- `mo`: per-location strict total order on writes/RMWs/inits with `init`
  strictly minimal;
- `sc`: strict total order `S` on all `seqCst` events;
- `futexSw`: relates a `futexWake` (`0 < count`) to a parked `futexWait`
  (`observed = expected`) on the same location. -/
structure WellFormedExec (g : ExecGraph) : Prop where
  distinctIds : distinctEventIds g.events
  eventsValid : allEventsValid g.events
  uniqueInit :
    ∀ e1 e2, isInit g e1 → isInit g e2 → sameLoc g e1 e2 → e1 = e2
  poInEvents :
    ∀ a b, g.po a b →
      ∃ ev1 ev2 t,
        g.findEvent? a = some ev1 ∧
        g.findEvent? b = some ev2 ∧
        ev1.tid = some t ∧
        ev2.tid = some t
  poIrrefl : Rel.irrefl g.po
  poTrans : Rel.trans g.po
  poTotalPerThread :
    ∀ a b ev1 ev2 t,
      g.findEvent? a = some ev1 →
      g.findEvent? b = some ev2 →
      ev1.tid = some t →
      ev2.tid = some t →
      a ≠ b →
      g.po a b ∨ g.po b a
  rfValid :
    ∀ w r, g.rf w r →
      ∃ evW evR l v,
        g.findEvent? w = some evW ∧
        g.findEvent? r = some evR ∧
        evW.label.isWrite = true ∧
        evR.label.isRead = true ∧
        evW.label.loc? = some l ∧
        evR.label.loc? = some l ∧
        evW.label.writeVal? = some v ∧
        evR.label.readVal? = some v
  rfUnique : ∀ w1 w2 r, g.rf w1 r → g.rf w2 r → w1 = w2
  rfTotal : ∀ r, isRead g r → ∃ w, g.rf w r
  moValid :
    ∀ w1 w2, g.mo w1 w2 →
      isWrite g w1 ∧ isWrite g w2 ∧ sameLoc g w1 w2
  moIrrefl : Rel.irrefl g.mo
  moTrans : Rel.trans g.mo
  moTotalPerLoc :
    ∀ w1 w2,
      isWrite g w1 → isWrite g w2 → sameLoc g w1 w2 → w1 ≠ w2 →
      g.mo w1 w2 ∨ g.mo w2 w1
  moInitMinimal :
    ∀ i w,
      isInit g i → isWrite g w → ¬ isInit g w → sameLoc g i w →
      g.mo i w
  scValid : ∀ a b, g.sc a b → isSeqCst g a ∧ isSeqCst g b
  scIrrefl : Rel.irrefl g.sc
  scTrans : Rel.trans g.sc
  scTotal :
    ∀ a b, isSeqCst g a → isSeqCst g b → a ≠ b →
      g.sc a b ∨ g.sc b a
  futexSwValid :
    ∀ a b, g.futexSw a b →
      ∃ evA evB l cnt exp,
        g.findEvent? a = some evA ∧
        g.findEvent? b = some evB ∧
        evA.label = .futexWake l cnt ∧
        0 < cnt ∧
        evB.label = .futexWait l exp exp

/-- **Coherence:** `irreflexive (hb ; eco?) ∧ irreflexive eco`
(enforces `CoRR`, `CoWR`, `CoRW`, `CoWW`, irreflexivity of `hb`, and
`mo`-consistency of merged RMW reads). -/
def Coherence (g : ExecGraph) : Prop :=
  Rel.irrefl (Rel.comp (hb g) (Rel.rc (eco g))) ∧
  Rel.irrefl (eco g)

/-- **Atomicity (RMW):** `empty (rmwRel ∩ (rb ; mo))` — no write may intervene
in `mo` between the write read by an RMW and the RMW's own write. -/
def Atomicity (g : ExecGraph) : Prop :=
  Rel.isEmpty (Rel.inter (rmwRel g) (Rel.comp (rb g) g.mo))

/-- **Sequential Consistency (`P0668R5`):** `psc = psc_base ∪ psc_f` is acyclic
and contained in the total SC order `g.sc`. -/
def ScConsistent (g : ExecGraph) : Prop :=
  Rel.acyclic (psc g) ∧ Rel.sub (psc g) g.sc

/-- **No-Thin-Air (RC11):** `po ∪ rf` is acyclic, forbidding out-of-thin-air
load-buffering (`LB`) cycles. -/
def NoThinAir (g : ExecGraph) : Prop :=
  Rel.acyclic (Rel.union g.po g.rf)

/-- Full RC11 (`P0982R1` + `P0668R5`) execution consistency. -/
structure Rc11Consistent (g : ExecGraph) : Prop where
  wf : WellFormedExec g
  coherence : Coherence g
  atomicity : Atomicity g
  scConsistent : ScConsistent g
  noThinAir : NoThinAir g

/-- A data race between two distinct non-init memory accesses `a` and `b` to
the same location where at least one is a write, at least one is `nonAtomic`,
and neither happens-before the other (`¬ hb a b ∧ ¬ hb b a`). -/
def DataRace (g : ExecGraph) (a b : EventId) : Prop :=
  hasEvent g a ∧
  hasEvent g b ∧
  a ≠ b ∧
  ¬ isInit g a ∧
  ¬ isInit g b ∧
  isMemAccess g a ∧
  isMemAccess g b ∧
  sameLoc g a b ∧
  (isWrite g a ∨ isWrite g b) ∧
  (isNonAtomic g a ∨ isNonAtomic g b) ∧
  ¬ hb g a b ∧
  ¬ hb g b a

/-- An execution is data-race-free iff no pair of events forms a `DataRace`. -/
def DataRaceFree (g : ExecGraph) : Prop :=
  ∀ a b, ¬ DataRace g a b

end Trusted.Correspondence.Rc11Declarative
