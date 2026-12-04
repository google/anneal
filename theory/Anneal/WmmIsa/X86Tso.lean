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
public import Init.Data.Nat.Div.Basic
public import Init.Data.List.Basic
public import Init.Data.UInt.BasicAux
public import Anneal.WmmIsa.Rc11Mca
public import Anneal.ElfX86.PrefixDecode
public import Anneal.ElfX86.AtomicsDecode

@[expose] public section

namespace Anneal.WmmIsa.X86Tso

open Anneal.WmmIsa.Rc11Mca
open Anneal.ElfX86
open Anneal.ElfX86.AtomicsDecode

/-!
# `x86-TSO` Axiomatic & Operational Model (`Anneal.WmmIsa.X86Tso`)

Pass-1-pure (`prelude` + `Init.*` + `Rc11Mca` + `ElfX86.AtomicsDecode`, zero
`sorry`) formalization of `x86-TSO`:

1. **Axiomatic `x86-TSO` (`TsoExec`, `ConsistentX86Tso`):**
   - `TsoPpo`: preserves `R -> R`, `R -> W`, `W -> W`, omitting only `W -> R`.
   - `TsoImplied`: orders any `po` edge touching or enclosing `MFENCE` or
     `LOCK`/implicit-`XCHG` RMW.
   - `ConsistentX86Tso`: `acyclic((po ∩ loc) ∪ rf ∪ co ∪ fr)` (`TsoUniproc`)
     and `acyclic(ppo ∪ implied ∪ rfe ∪ co ∪ fr)` (`TsoGhbAcyclic`).
2. **Operational FIFO Store-Buffer Machine (`TsoMachine`, `SbPlainStep`/
   `SbPlainReach`, `SbFencedStep`/`SbFencedReach`):** Models per-thread FIFO
   write buffers, store-forwarding on read, background head-drain flushes, and
   barrier stalls (`buf = []`) on `MFENCE` / `LOCK` over 2-thread `SB`
   transition systems following Owens, Sarkar, and Sewell (TPHOLs 2009).
3. **Litmus Theorems (`[kernel-checked proof]`):**
   - `sb_plain_op_admitted` & `sbPlainTsoExec_valid`: `SB+plain (0, 0)` is
     reachable under `SbPlainReach` and valid under `ValidX86Tso`.
   - `sb_fenced_op_forbidden`: inductive invariant over arbitrary interleavings
     proving `SB+mfence (0, 0)` / `SB+lock (0, 0)` unreachable in all steps of
     `SbFencedReach`.
   - `tso_sb_mfence_forbidden`, `tso_sb_lock_forbidden`,
     `tso_mp_plain_forbidden`, `tso_lb_plain_forbidden`,
     `tso_iriw_plain_forbidden`.
4. **TSO Idempotent-RMW Drain Lemma (`tso_idempotent_rmw_dead_equiv`,
   `tso_idempotent_rmw_live_equiv`, `decoded_lock_orl_bytes_equiv_mfence`):**
   Proves result-dead (`lock orl $0, disp(%rsp)`) and result-live
   (`lock orl $0, disp(%rsp); mov (%addr), %dst`) stack-probe barriers flush
   the thread's store buffer identically to `MFENCE` at every word address in
   the word-addressed `TsoMem` model (linked directly to
   `decodeOneWithAtomics`).
5. **Conditional TSO-to-RC11-MCA Bridge (`scConsistentMca_of_tso_embedding`):**
   Proves that any `Rc11Mca.ExecutionGraph` satisfying explicit `TsoScLowering`
   embedding hypotheses (`PscBase`, `PscFence ⊆ TsoGhb⁺`, `FrEdge ⊆ TsoFr`,
   `RfExt ⊆ TsoRfe`) inherits `ScConsistentMca` from `ConsistentX86Tso`.
   Includes structural lemmas deriving `TsoGhb` edges from `TsoImplied`
   (`MFENCE` / `LOCK`) barriers.
-/

/-! ## 1. Axiomatic `x86-TSO` Model -/

/-- Event kinds in an axiomatic `x86-TSO` execution graph. -/
inductive TsoEventKind where
  | initWrite
  | read
  | write
  | mfence
  | lockedRmw

def TsoEventKind.tag : TsoEventKind → Nat
  | .initWrite => 0
  | .read => 1
  | .write => 2
  | .mfence => 3
  | .lockedRmw => 4

def TsoEventKind.beq (a b : TsoEventKind) : Bool :=
  Nat.beq a.tag b.tag

def tsoIsPlainRead : TsoEventKind → Bool
  | .read => true
  | _ => false

def tsoIsPlainWrite : TsoEventKind → Bool
  | .initWrite | .write => true
  | _ => false

def tsoIsBarrierOrLocked : TsoEventKind → Bool
  | .mfence | .lockedRmw => true
  | _ => false

def tsoIsRead : TsoEventKind → Bool
  | .read | .lockedRmw => true
  | _ => false

def tsoIsWrite : TsoEventKind → Bool
  | .initWrite | .write | .lockedRmw => true
  | _ => false

def tsoIsInitWrite : TsoEventKind → Bool
  | .initWrite => true
  | _ => false

/-- An event in an axiomatic `x86-TSO` execution. -/
structure TsoEvent where
  id : EventId
  tid : ThreadId
  kind : TsoEventKind
  loc? : Option LocId

/-- Axiomatic `x86-TSO` execution graph (`po`, `rf`, `co`). -/
structure TsoExec where
  events : List TsoEvent
  eventOf : EventId → Option TsoEvent
  po : Rel EventId
  rf : Rel EventId
  co : Rel EventId

def TsoHasKind (G : TsoExec) (eid : EventId)
    (pred : TsoEventKind → Bool) : Prop :=
  ∃ ev, G.eventOf eid = some ev ∧ pred ev.kind = true

def TsoSameLoc (G : TsoExec) (a b : EventId) : Prop :=
  ∃ ea eb l,
    G.eventOf a = some ea ∧
    G.eventOf b = some eb ∧
    ea.loc? = some l ∧
    eb.loc? = some l

/-- `po ∩ loc`: program-order edge between same-location accesses. -/
def TsoPoLoc (G : TsoExec) (a b : EventId) : Prop :=
  G.po a b ∧ TsoSameLoc G a b

/-- `x86-TSO` preserved program order `ppo = po \ (W × R)`. Note `R -> R`,
`R -> W`, and `W -> W` are all preserved. -/
def TsoPpo (G : TsoExec) (a b : EventId) : Prop :=
  G.po a b ∧ ¬ (TsoHasKind G a tsoIsPlainWrite ∧ TsoHasKind G b tsoIsPlainRead)

/-- `x86-TSO` implied fence order (`MFENCE` and `LOCK` / `XCHG [mem]`): orders
any `po` pair touching or bracketing a serializing barrier/RMW. -/
def TsoImplied (G : TsoExec) (a b : EventId) : Prop :=
  G.po a b ∧
  (TsoHasKind G a tsoIsBarrierOrLocked ∨
   TsoHasKind G b tsoIsBarrierOrLocked ∨
   ∃ f, G.po a f ∧ TsoHasKind G f tsoIsBarrierOrLocked ∧ G.po f b)

/-- External read-from (`rfe`): `rf` across distinct threads. -/
def TsoRfe (G : TsoExec) (w r : EventId) : Prop :=
  G.rf w r ∧
  ∃ ew er, G.eventOf w = some ew ∧ G.eventOf r = some er ∧ ew.tid ≠ er.tid

/-- From-read (`fr = (rf⁻¹ ; co) \ id`), excluding self-loops on single-event
`lockedRmw` instructions reading from their `co`-predecessor. -/
def TsoFr (G : TsoExec) (r w' : EventId) : Prop :=
  ∃ w, G.rf w r ∧ G.co w w' ∧ r ≠ w'

/-- Uniprocessor coherence (`uniproc`): `acyclic((po ∩ loc) ∪ rf ∪ co ∪ fr)`.
-/
def TsoUniproc (G : TsoExec) : Prop :=
  RelAcyclic (relUnion (TsoPoLoc G)
    (relUnion G.rf (relUnion G.co (TsoFr G))))

/-- Global happens-before (`ghb`): `ppo ∪ implied ∪ rfe ∪ co ∪ fr`. -/
def TsoGhb (G : TsoExec) : Rel EventId :=
  relUnion (TsoPpo G)
    (relUnion (TsoImplied G)
      (relUnion (TsoRfe G) (relUnion G.co (TsoFr G))))

/-- `x86-TSO` execution-graph well-formedness (`po` intra-thread
irreflexive/transitive, `rf` write-to-read same-loc functional & total on
reads, `co` strict total order per location over writes with every `initWrite`
`co`-minimal per location, ruling out `CoWR`-from-init cycles). -/
def WellFormedTso (G : TsoExec) : Prop :=
  (∀ a b, G.po a b →
    ∃ ea eb, G.eventOf a = some ea ∧ G.eventOf b = some eb ∧
      ea.tid = eb.tid) ∧
  RelIrreflexive G.po ∧
  (∀ a b c, G.po a b → G.po b c → G.po a c) ∧
  (∀ w r, G.rf w r →
    TsoHasKind G w tsoIsWrite ∧ TsoHasKind G r tsoIsRead ∧
      TsoSameLoc G w r) ∧
  (∀ w1 w2 r, G.rf w1 r → G.rf w2 r → w1 = w2) ∧
  (∀ r, TsoHasKind G r tsoIsRead → ∃ w, G.rf w r) ∧
  (∀ w1 w2, G.co w1 w2 →
    TsoHasKind G w1 tsoIsWrite ∧ TsoHasKind G w2 tsoIsWrite ∧
      TsoSameLoc G w1 w2) ∧
  RelIrreflexive G.co ∧
  (∀ a b c, G.co a b → G.co b c → G.co a c) ∧
  (∀ a b, a ≠ b →
    TsoHasKind G a tsoIsWrite → TsoHasKind G b tsoIsWrite →
    TsoSameLoc G a b → G.co a b ∨ G.co b a) ∧
  (∀ i w, i ≠ w →
    TsoHasKind G i tsoIsInitWrite → TsoHasKind G w tsoIsWrite →
    TsoSameLoc G i w → G.co i w)

/-- `x86-TSO` axiomatic consistency (`TsoUniproc ∧ acyclic(ghb)`). -/
def ConsistentX86Tso (G : TsoExec) : Prop :=
  TsoUniproc G ∧ RelAcyclic (TsoGhb G)

/-- Well-formed and `ConsistentX86Tso`. -/
def ValidX86Tso (G : TsoExec) : Prop :=
  WellFormedTso G ∧ ConsistentX86Tso G

/-! ## 2. Axiomatic `x86-TSO` Litmus Theorems (`[kernel-checked proof]`) -/

/-- `SB+mfence (0, 0)` is forbidden under `ConsistentX86Tso` for arbitrary
graphs realizing `wx -> fx -> ry` and `wy -> fy -> rx` with `fr` edges. -/
theorem tso_sb_mfence_forbidden {G : TsoExec}
    (hTso : ConsistentX86Tso G)
    {wx fx ry wy fy rx : EventId}
    (hfx : TsoHasKind G fx tsoIsBarrierOrLocked)
    (hfy : TsoHasKind G fy tsoIsBarrierOrLocked)
    (hPoX1 : G.po wx fx) (hPoX2 : G.po fx ry) (hPoX : G.po wx ry)
    (hFr1 : TsoFr G ry wy)
    (hPoY1 : G.po wy fy) (hPoY2 : G.po fy rx) (hPoY : G.po wy rx)
    (hFr2 : TsoFr G rx wx) : False := by
  apply hTso.2 wx
  have e1 : TsoGhb G wx ry :=
    Or.inr (Or.inl ⟨hPoX, Or.inr (Or.inr ⟨fx, hPoX1, hfx, hPoX2⟩)⟩)
  have e2 : TsoGhb G ry wy :=
    Or.inr (Or.inr (Or.inr (Or.inr hFr1)))
  have e3 : TsoGhb G wy rx :=
    Or.inr (Or.inl ⟨hPoY, Or.inr (Or.inr ⟨fy, hPoY1, hfy, hPoY2⟩)⟩)
  have e4 : TsoGhb G rx wx :=
    Or.inr (Or.inr (Or.inr (Or.inr hFr2)))
  exact .tail (.tail (.tail (.single e1) e2) e3) e4

/-- `SB+lock (0, 0)` is forbidden under `ConsistentX86Tso` whenever the writes
are `LOCK`-prefixed or `XCHG [mem]` (`lockedRmw`). -/
theorem tso_sb_lock_forbidden {G : TsoExec}
    (hTso : ConsistentX86Tso G)
    {wx ry wy rx : EventId}
    (hwx : TsoHasKind G wx tsoIsBarrierOrLocked)
    (hwy : TsoHasKind G wy tsoIsBarrierOrLocked)
    (hPoX : G.po wx ry) (hFr1 : TsoFr G ry wy)
    (hPoY : G.po wy rx) (hFr2 : TsoFr G rx wx) : False := by
  apply hTso.2 wx
  have e1 : TsoGhb G wx ry := Or.inr (Or.inl ⟨hPoX, Or.inl hwx⟩)
  have e2 : TsoGhb G ry wy := Or.inr (Or.inr (Or.inr (Or.inr hFr1)))
  have e3 : TsoGhb G wy rx := Or.inr (Or.inl ⟨hPoY, Or.inl hwy⟩)
  have e4 : TsoGhb G rx wx := Or.inr (Or.inr (Or.inr (Or.inr hFr2)))
  exact .tail (.tail (.tail (.single e1) e2) e3) e4

/-- `MP+plain (1, 0)` is forbidden under `ConsistentX86Tso` without any fence
because `W -> W` and `R -> R` are in `ppo`. -/
theorem tso_mp_plain_forbidden {G : TsoExec}
    (hTso : ConsistentX86Tso G)
    {wx wy ry rx : EventId}
    (hNotReadWy : ¬ TsoHasKind G wy tsoIsPlainRead)
    (hNotWriteRy : ¬ TsoHasKind G ry tsoIsPlainWrite)
    (hPoW : G.po wx wy) (hRfe : TsoRfe G wy ry)
    (hPoR : G.po ry rx) (hFr : TsoFr G rx wx) : False := by
  apply hTso.2 wx
  have e1 : TsoGhb G wx wy :=
    Or.inl ⟨hPoW, fun h => hNotReadWy h.2⟩
  have e2 : TsoGhb G wy ry := Or.inr (Or.inr (Or.inl hRfe))
  have e3 : TsoGhb G ry rx :=
    Or.inl ⟨hPoR, fun h => hNotWriteRy h.1⟩
  have e4 : TsoGhb G rx wx := Or.inr (Or.inr (Or.inr (Or.inr hFr)))
  exact .tail (.tail (.tail (.single e1) e2) e3) e4

/-- `LB+plain (1, 1)` is forbidden under `ConsistentX86Tso` without any fence
because `R -> W` is in `ppo`. -/
theorem tso_lb_plain_forbidden {G : TsoExec}
    (hTso : ConsistentX86Tso G)
    {r1 w1 r2 w2 : EventId}
    (hNotWriteR1 : ¬ TsoHasKind G r1 tsoIsPlainWrite)
    (hNotWriteR2 : ¬ TsoHasKind G r2 tsoIsPlainWrite)
    (hPo1 : G.po r1 w1) (hRfe1 : TsoRfe G w1 r2)
    (hPo2 : G.po r2 w2) (hRfe2 : TsoRfe G w2 r1) : False := by
  apply hTso.2 r1
  have e1 : TsoGhb G r1 w1 := Or.inl ⟨hPo1, fun h => hNotWriteR1 h.1⟩
  have e2 : TsoGhb G w1 r2 := Or.inr (Or.inr (Or.inl hRfe1))
  have e3 : TsoGhb G r2 w2 := Or.inl ⟨hPo2, fun h => hNotWriteR2 h.1⟩
  have e4 : TsoGhb G w2 r1 := Or.inr (Or.inr (Or.inl hRfe2))
  exact .tail (.tail (.tail (.single e1) e2) e3) e4

/-- `IRIW+plain (1, 0, 1, 0)` (and hence `IRIW+rlx_writes+sc_reads`) is
forbidden under `ConsistentX86Tso` because `x86-TSO` is multi-copy atomic and
`R -> R ∈ ppo`. -/
theorem tso_iriw_plain_forbidden {G : TsoExec}
    (hTso : ConsistentX86Tso G)
    {wx wy r3x r3y r4y r4x : EventId}
    (hNotWrite3x : ¬ TsoHasKind G r3x tsoIsPlainWrite)
    (hNotWrite4y : ¬ TsoHasKind G r4y tsoIsPlainWrite)
    (hRfe3 : TsoRfe G wx r3x) (hPo3 : G.po r3x r3y) (hFr3 : TsoFr G r3y wy)
    (hRfe4 : TsoRfe G wy r4y) (hPo4 : G.po r4y r4x) (hFr4 : TsoFr G r4x wx) :
    False := by
  apply hTso.2 r3x
  have e1 : TsoGhb G r3x r3y := Or.inl ⟨hPo3, fun h => hNotWrite3x h.1⟩
  have e2 : TsoGhb G r3y wy := Or.inr (Or.inr (Or.inr (Or.inr hFr3)))
  have e3 : TsoGhb G wy r4y := Or.inr (Or.inr (Or.inl hRfe4))
  have e4 : TsoGhb G r4y r4x := Or.inl ⟨hPo4, fun h => hNotWrite4y h.1⟩
  have e5 : TsoGhb G r4x wx := Or.inr (Or.inr (Or.inr (Or.inr hFr4)))
  have e6 : TsoGhb G wx r3x := Or.inr (Or.inr (Or.inl hRfe3))
  exact .tail (.tail (.tail (.tail (.tail (.single e1) e2) e3) e4) e5) e6

/-! ## 3. Concrete Axiomatic `SB+plain (0, 0)` Witness -/

def tsoEv (id tid : Nat) (k : TsoEventKind) (loc? : Option LocId) :
    TsoEvent :=
  { id := id, tid := tid, kind := k, loc? := loc? }

def tsoLookup : List TsoEvent → EventId → Option TsoEvent
  | [], _ => none
  | e :: tl, id => if Nat.beq e.id id then some e else tsoLookup tl id

def sbPlainTsoEvents : List TsoEvent :=
  [ tsoEv 0 0 .initWrite (some 0)
  , tsoEv 1 0 .initWrite (some 1)
  , tsoEv 2 1 .write (some 0)
  , tsoEv 3 1 .read (some 1)
  , tsoEv 4 2 .write (some 1)
  , tsoEv 5 2 .read (some 0) ]

def sbPlainTsoExec : TsoExec where
  events := sbPlainTsoEvents
  eventOf := tsoLookup sbPlainTsoEvents
  po a b := (a = 2 ∧ b = 3) ∨ (a = 4 ∧ b = 5)
  rf w r := (w = 1 ∧ r = 3) ∨ (w = 0 ∧ r = 5)
  co w1 w2 := (w1 = 0 ∧ w2 = 2) ∨ (w1 = 1 ∧ w2 = 4)

private theorem sbPlain_fr_from_3_or_5 {x z : EventId}
    (hx : x = 3 ∨ x = 5) (hFr : TsoFr sbPlainTsoExec x z) :
    (x = 3 ∧ z = 4) ∨ (x = 5 ∧ z = 2) := by
  cases hFr with
  | intro w hPair =>
    cases hx with
    | inl h3 =>
      rw [h3] at hPair
      cases hPair.1 with
      | inl h13 =>
        cases hPair.2.1 with
        | inl h02 => rw [h13.1] at h02; nomatch h02.1
        | inr h14 => exact Or.inl ⟨h3, h14.2⟩
      | inr h05 => nomatch h05.2
    | inr h5 =>
      rw [h5] at hPair
      cases hPair.1 with
      | inl h13 => nomatch h13.2
      | inr h05 =>
        cases hPair.2.1 with
        | inl h02 => exact Or.inr ⟨h5, h02.2⟩
        | inr h14 => rw [h05.1] at h14; nomatch h14.1

private theorem sbPlain_uniproc_step {x y : EventId}
    (hStep : relUnion (TsoPoLoc sbPlainTsoExec)
      (relUnion sbPlainTsoExec.rf (relUnion sbPlainTsoExec.co
        (TsoFr sbPlainTsoExec))) x y) :
    (x = 1 ∧ y = 3) ∨ (x = 0 ∧ y = 5) ∨ (x = 0 ∧ y = 2) ∨
    (x = 1 ∧ y = 4) ∨ (x = 3 ∧ y = 4) ∨ (x = 5 ∧ y = 2) := by
  cases hStep with
  | inl hPoLoc =>
    cases hPoLoc.1 with
    | inl h23 =>
      cases hPoLoc.2 with | intro ea hR => cases hR with | intro eb hR2 =>
      cases hR2 with | intro l hL =>
      rw [h23.1] at hL; rw [h23.2] at hL
      dsimp only [sbPlainTsoExec, tsoLookup, sbPlainTsoEvents] at hL
      injection hL.1 with hEa; injection hL.2.1 with hEb
      rw [← hEa] at hL; rw [← hEb] at hL
      injection hL.2.2.1 with hL0; injection hL.2.2.2 with hL1
      rw [← hL0] at hL1; nomatch hL1
    | inr h45 =>
      cases hPoLoc.2 with | intro ea hR => cases hR with | intro eb hR2 =>
      cases hR2 with | intro l hL =>
      rw [h45.1] at hL; rw [h45.2] at hL
      dsimp only [sbPlainTsoExec, tsoLookup, sbPlainTsoEvents] at hL
      injection hL.1 with hEa; injection hL.2.1 with hEb
      rw [← hEa] at hL; rw [← hEb] at hL
      injection hL.2.2.1 with hL1; injection hL.2.2.2 with hL0
      rw [← hL1] at hL0; nomatch hL0
  | inr r1 => cases r1 with
    | inl hRf =>
      cases hRf with | inl h => exact Or.inl h | inr h => exact Or.inr (Or.inl h)
    | inr r2 => cases r2 with
      | inl hCo =>
        cases hCo with
        | inl h => exact Or.inr (Or.inr (Or.inl h))
        | inr h => exact Or.inr (Or.inr (Or.inr (Or.inl h)))
      | inr hFr =>
        cases hFr with | intro w hP =>
        cases hP.1 with
        | inl h13 =>
          cases hP.2.1 with
          | inl h02 => rw [h13.1] at h02; nomatch h02.1
          | inr h14 => exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h13.2, h14.2⟩))))
        | inr h05 =>
          cases hP.2.1 with
          | inl h02 => exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨h05.2, h02.2⟩))))
          | inr h14 => rw [h05.1] at h14; nomatch h14.1

private theorem sbPlain_uniproc_tc {x y : EventId}
    (hTr : RelTransGen (relUnion (TsoPoLoc sbPlainTsoExec)
      (relUnion sbPlainTsoExec.rf (relUnion sbPlainTsoExec.co
        (TsoFr sbPlainTsoExec)))) x y) :
    (x = 1 ∧ y = 3) ∨ (x = 0 ∧ y = 5) ∨ (x = 0 ∧ y = 2) ∨
    (x = 1 ∧ y = 4) ∨ (x = 3 ∧ y = 4) ∨ (x = 5 ∧ y = 2) := by
  induction hTr with
  | single hS => exact sbPlain_uniproc_step hS
  | tail _ hS ih =>
    have hNext := sbPlain_uniproc_step hS
    cases ih with
    | inl h =>
      cases hNext with
      | inl h1 => rw [h.2] at h1; nomatch h1.1
      | inr r => cases r with
      | inl h1 => rw [h.2] at h1; nomatch h1.1
      | inr r => cases r with
      | inl h1 => rw [h.2] at h1; nomatch h1.1
      | inr r => cases r with
      | inl h1 => rw [h.2] at h1; nomatch h1.1
      | inr r => cases r with
      | inl h34 => exact Or.inr (Or.inr (Or.inr (Or.inl ⟨h.1, h34.2⟩)))
      | inr h52 => rw [h.2] at h52; nomatch h52.1
    | inr r => cases r with
    | inl h =>
      cases hNext with
      | inl h1 => rw [h.2] at h1; nomatch h1.1
      | inr r => cases r with
      | inl h1 => rw [h.2] at h1; nomatch h1.1
      | inr r => cases r with
      | inl h1 => rw [h.2] at h1; nomatch h1.1
      | inr r => cases r with
      | inl h1 => rw [h.2] at h1; nomatch h1.1
      | inr r => cases r with
      | inl h34 => rw [h.2] at h34; nomatch h34.1
      | inr h52 => exact Or.inr (Or.inr (Or.inl ⟨h.1, h52.2⟩))
    | inr r => cases r with
    | inl h =>
      cases hNext with
      | inl h1 => rw [h.2] at h1; nomatch h1.1
      | inr r => cases r with
      | inl h1 => rw [h.2] at h1; nomatch h1.1
      | inr r => cases r with
      | inl h1 => rw [h.2] at h1; nomatch h1.1
      | inr r => cases r with
      | inl h1 => rw [h.2] at h1; nomatch h1.1
      | inr r => cases r with
      | inl h1 => rw [h.2] at h1; nomatch h1.1
      | inr h1 => rw [h.2] at h1; nomatch h1.1
    | inr r => cases r with
    | inl h =>
      cases hNext with
      | inl h1 => rw [h.2] at h1; nomatch h1.1
      | inr r => cases r with
      | inl h1 => rw [h.2] at h1; nomatch h1.1
      | inr r => cases r with
      | inl h1 => rw [h.2] at h1; nomatch h1.1
      | inr r => cases r with
      | inl h1 => rw [h.2] at h1; nomatch h1.1
      | inr r => cases r with
      | inl h1 => rw [h.2] at h1; nomatch h1.1
      | inr h1 => rw [h.2] at h1; nomatch h1.1
    | inr r => cases r with
    | inl h =>
      cases hNext with
      | inl h1 => rw [h.2] at h1; nomatch h1.1
      | inr r => cases r with
      | inl h1 => rw [h.2] at h1; nomatch h1.1
      | inr r => cases r with
      | inl h1 => rw [h.2] at h1; nomatch h1.1
      | inr r => cases r with
      | inl h1 => rw [h.2] at h1; nomatch h1.1
      | inr r => cases r with
      | inl h1 => rw [h.2] at h1; nomatch h1.1
      | inr h1 => rw [h.2] at h1; nomatch h1.1
    | inr h =>
      cases hNext with
      | inl h1 => rw [h.2] at h1; nomatch h1.1
      | inr r => cases r with
      | inl h1 => rw [h.2] at h1; nomatch h1.1
      | inr r => cases r with
      | inl h1 => rw [h.2] at h1; nomatch h1.1
      | inr r => cases r with
      | inl h1 => rw [h.2] at h1; nomatch h1.1
      | inr r => cases r with
      | inl h1 => rw [h.2] at h1; nomatch h1.1
      | inr h1 => rw [h.2] at h1; nomatch h1.1

private theorem sbPlain_ghb_step {x y : EventId}
    (hStep : TsoGhb sbPlainTsoExec x y) :
    (x = 1 ∧ y = 3) ∨ (x = 0 ∧ y = 5) ∨ (x = 0 ∧ y = 2) ∨
    (x = 1 ∧ y = 4) ∨ (x = 3 ∧ y = 4) ∨ (x = 5 ∧ y = 2) := by
  cases hStep with
  | inl hPpo =>
    cases hPpo.1 with
    | inl h23 =>
      have hNeg := hPpo.2
      rw [h23.1, h23.2] at hNeg
      exact False.elim (hNeg
        ⟨⟨tsoEv 2 1 .write (some 0), rfl, rfl⟩,
         ⟨tsoEv 3 1 .read (some 1), rfl, rfl⟩⟩)
    | inr h45 =>
      have hNeg := hPpo.2
      rw [h45.1, h45.2] at hNeg
      exact False.elim (hNeg
        ⟨⟨tsoEv 4 2 .write (some 1), rfl, rfl⟩,
         ⟨tsoEv 5 2 .read (some 0), rfl, rfl⟩⟩)
  | inr r1 => cases r1 with
  | inl hImp =>
    have hCheck : ∀ z, (z = 2 ∨ z = 3 ∨ z = 4 ∨ z = 5) →
        ¬ TsoHasKind sbPlainTsoExec z tsoIsBarrierOrLocked := by
      intro z hz hK
      cases hK with | intro ez hEz =>
      cases hz with
      | inl h => rw [h] at hEz; injection hEz.1 with hEq; rw [← hEq] at hEz; exact Bool.noConfusion hEz.2
      | inr r => cases r with
      | inl h => rw [h] at hEz; injection hEz.1 with hEq; rw [← hEq] at hEz; exact Bool.noConfusion hEz.2
      | inr r => cases r with
      | inl h => rw [h] at hEz; injection hEz.1 with hEq; rw [← hEq] at hEz; exact Bool.noConfusion hEz.2
      | inr h => rw [h] at hEz; injection hEz.1 with hEq; rw [← hEq] at hEz; exact Bool.noConfusion hEz.2
    cases hImp.1 with
    | inl h23 =>
      cases hImp.2 with
      | inl ha => exact False.elim (hCheck x (Or.inl h23.1) ha)
      | inr r => cases r with
      | inl hb => exact False.elim (hCheck y (Or.inr (Or.inl h23.2)) hb)
      | inr hf =>
        cases hf with | intro f hF =>
        rw [h23.1] at hF
        cases hF.1 with
        | inl h23' => rw [h23'.2] at hF; cases hF.2.2 with | inl h1 => nomatch h1.1 | inr h1 => nomatch h1.1
        | inr h45' => nomatch h45'.1
    | inr h45 =>
      cases hImp.2 with
      | inl ha => exact False.elim (hCheck x (Or.inr (Or.inr (Or.inl h45.1))) ha)
      | inr r => cases r with
      | inl hb => exact False.elim (hCheck y (Or.inr (Or.inr (Or.inr h45.2))) hb)
      | inr hf =>
        cases hf with | intro f hF =>
        rw [h45.1] at hF
        cases hF.1 with
        | inl h23' => nomatch h23'.1
        | inr h45' => rw [h45'.2] at hF; cases hF.2.2 with | inl h1 => nomatch h1.1 | inr h1 => nomatch h1.1
  | inr r2 => cases r2 with
  | inl hRfe =>
    cases hRfe.1 with | inl h => exact Or.inl h | inr h => exact Or.inr (Or.inl h)
  | inr r3 => cases r3 with
  | inl hCo =>
    cases hCo with
    | inl h => exact Or.inr (Or.inr (Or.inl h))
    | inr h => exact Or.inr (Or.inr (Or.inr (Or.inl h)))
  | inr hFr =>
    cases hFr with | intro w hP =>
    cases hP.1 with
    | inl h13 =>
      cases hP.2.1 with
      | inl h02 => rw [h13.1] at h02; nomatch h02.1
      | inr h14 => exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h13.2, h14.2⟩))))
    | inr h05 =>
      cases hP.2.1 with
      | inl h02 => exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨h05.2, h02.2⟩))))
      | inr h14 => rw [h05.1] at h14; nomatch h14.1

/-- `SB+plain (0, 0)` IS consistent with `ConsistentX86Tso`. -/
theorem sb_plain_ax_consistent : ConsistentX86Tso sbPlainTsoExec := by
  refine ⟨?_, ?_⟩
  · intro x hTr
    cases sbPlain_uniproc_tc hTr with
    | inl h => rw [h.1] at h; nomatch h.2
    | inr r => cases r with
    | inl h => rw [h.1] at h; nomatch h.2
    | inr r => cases r with
    | inl h => rw [h.1] at h; nomatch h.2
    | inr r => cases r with
    | inl h => rw [h.1] at h; nomatch h.2
    | inr r => cases r with
    | inl h => rw [h.1] at h; nomatch h.2
    | inr h => rw [h.1] at h; nomatch h.2
  · intro x hTr
    have hSub : ∀ a b, TsoGhb sbPlainTsoExec a b →
        relUnion (TsoPoLoc sbPlainTsoExec)
          (relUnion sbPlainTsoExec.rf (relUnion sbPlainTsoExec.co
            (TsoFr sbPlainTsoExec))) a b := by
      intro a b hGhb
      cases sbPlain_ghb_step hGhb with
      | inl h => exact Or.inr (Or.inl (Or.inl h))
      | inr r => cases r with
      | inl h => exact Or.inr (Or.inl (Or.inr h))
      | inr r => cases r with
      | inl h => exact Or.inr (Or.inr (Or.inl (Or.inl h)))
      | inr r => cases r with
      | inl h => exact Or.inr (Or.inr (Or.inl (Or.inr h)))
      | inr r => cases r with
      | inl h =>
        rw [h.1, h.2]
        exact Or.inr (Or.inr (Or.inr ⟨1, Or.inl ⟨rfl, rfl⟩, Or.inr ⟨rfl, rfl⟩,
          fun hNe => by nomatch hNe⟩))
      | inr h =>
        rw [h.1, h.2]
        exact Or.inr (Or.inr (Or.inr ⟨0, Or.inr ⟨rfl, rfl⟩, Or.inl ⟨rfl, rfl⟩,
          fun hNe => by nomatch hNe⟩))
    have hU := relTransGen_sub hSub hTr
    cases sbPlain_uniproc_tc hU with
    | inl h => rw [h.1] at h; nomatch h.2
    | inr r => cases r with
    | inl h => rw [h.1] at h; nomatch h.2
    | inr r => cases r with
    | inl h => rw [h.1] at h; nomatch h.2
    | inr r => cases r with
    | inl h => rw [h.1] at h; nomatch h.2
    | inr r => cases r with
    | inl h => rw [h.1] at h; nomatch h.2
    | inr h => rw [h.1] at h; nomatch h.2

private theorem sbPlainTso_lt6 {x : EventId} {e : TsoEvent}
    (h : tsoLookup sbPlainTsoEvents x = some e) :
    (x = 0 ∧ e = tsoEv 0 0 .initWrite (some 0)) ∨
    (x = 1 ∧ e = tsoEv 1 0 .initWrite (some 1)) ∨
    (x = 2 ∧ e = tsoEv 2 1 .write (some 0)) ∨
    (x = 3 ∧ e = tsoEv 3 1 .read (some 1)) ∨
    (x = 4 ∧ e = tsoEv 4 2 .write (some 1)) ∨
    (x = 5 ∧ e = tsoEv 5 2 .read (some 0)) := by
  cases x with
  | zero => dsimp only [tsoLookup, sbPlainTsoEvents] at h; injection h with hEq; exact Or.inl ⟨rfl, hEq.symm⟩
  | succ n =>
    cases n with
    | zero => dsimp only [tsoLookup, sbPlainTsoEvents] at h; injection h with hEq; exact Or.inr (Or.inl ⟨rfl, hEq.symm⟩)
    | succ n =>
      cases n with
      | zero => dsimp only [tsoLookup, sbPlainTsoEvents] at h; injection h with hEq; exact Or.inr (Or.inr (Or.inl ⟨rfl, hEq.symm⟩))
      | succ n =>
        cases n with
        | zero => dsimp only [tsoLookup, sbPlainTsoEvents] at h; injection h with hEq; exact Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, hEq.symm⟩)))
        | succ n =>
          cases n with
          | zero => dsimp only [tsoLookup, sbPlainTsoEvents] at h; injection h with hEq; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, hEq.symm⟩))))
          | succ n =>
            cases n with
            | zero => dsimp only [tsoLookup, sbPlainTsoEvents] at h; injection h with hEq; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, hEq.symm⟩))))
            | succ _ => dsimp only [tsoLookup, sbPlainTsoEvents] at h; nomatch h

/-- `sbPlainTsoExec` is well-formed and `ConsistentX86Tso` (`ValidX86Tso`). -/
theorem sbPlainTsoExec_valid : ValidX86Tso sbPlainTsoExec := by
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, sb_plain_ax_consistent⟩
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
    cases hR with | intro er hEr =>
    cases sbPlainTso_lt6 hEr.1 with
    | inl h => rw [h.2] at hEr; exact Bool.noConfusion hEr.2
    | inr s => cases s with
    | inl h => rw [h.2] at hEr; exact Bool.noConfusion hEr.2
    | inr s => cases s with
    | inl h => rw [h.2] at hEr; exact Bool.noConfusion hEr.2
    | inr s => cases s with
    | inl h => rw [h.1]; exact ⟨1, Or.inl ⟨rfl, rfl⟩⟩
    | inr s => cases s with
    | inl h => rw [h.2] at hEr; exact Bool.noConfusion hEr.2
    | inr h => rw [h.1]; exact ⟨0, Or.inr ⟨rfl, rfl⟩⟩
  · intro w1 w2 hCo
    cases hCo with
    | inl h => rw [h.1, h.2]; exact ⟨⟨_, rfl, rfl⟩, ⟨_, rfl, rfl⟩, ⟨_, _, _, rfl, rfl, rfl, rfl⟩⟩
    | inr h => rw [h.1, h.2]; exact ⟨⟨_, rfl, rfl⟩, ⟨_, rfl, rfl⟩, ⟨_, _, _, rfl, rfl, rfl, rfl⟩⟩
  · intro a hCo; cases hCo with | inl h => rw [h.1] at h; nomatch h.2 | inr h => rw [h.1] at h; nomatch h.2
  · intro a b c h1 h2
    cases h1 with
    | inl h1' => cases h2 with | inl h2' => rw [h1'.2] at h2'; nomatch h2'.1 | inr h2' => rw [h1'.2] at h2'; nomatch h2'.1
    | inr h1' => cases h2 with | inl h2' => rw [h1'.2] at h2'; nomatch h2'.1 | inr h2' => rw [h1'.2] at h2'; nomatch h2'.1
  · intro a b hNe ha hb hLoc
    cases ha with | intro ea hA => cases hb with | intro eb hB =>
    cases hLoc with | intro ea' hL => cases hL with | intro eb' hL' => cases hL' with | intro l hLocEq =>
    rw [hA.1] at hLocEq; injection hLocEq.1 with hEaEq; rw [← hEaEq] at hLocEq
    rw [hB.1] at hLocEq; injection hLocEq.2.1 with hEbEq; rw [← hEbEq] at hLocEq
    cases sbPlainTso_lt6 hA.1 with
    | inl ha0 =>
      cases sbPlainTso_lt6 hB.1 with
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
      cases sbPlainTso_lt6 hB.1 with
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
      cases sbPlainTso_lt6 hB.1 with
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
      cases sbPlainTso_lt6 hB.1 with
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
    cases sbPlainTso_lt6 hI.1 with
    | inl hi0 =>
      cases sbPlainTso_lt6 hW.1 with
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
      cases sbPlainTso_lt6 hW.1 with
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

/-- Non-vacuity positive canary for single-event `lockedRmw` under `TsoFr`
excluding identity: `0: initWrite(x)`, `1: T1 lockedRmw(x)` with `rf 0 1` and
`co 0 1` satisfies `ValidX86Tso` (no `TsoFr 1 1` self-loop). -/
def tsoLockedRmwEvents : List TsoEvent :=
  [ tsoEv 0 0 .initWrite (some 0)
  , tsoEv 1 1 .lockedRmw (some 0) ]

def tsoLockedRmwExec : TsoExec where
  events := tsoLockedRmwEvents
  eventOf := tsoLookup tsoLockedRmwEvents
  po _ _ := False
  rf w r := w = 0 ∧ r = 1
  co w1 w2 := w1 = 0 ∧ w2 = 1

private theorem tsoLockedRmw_cases {x : EventId} {e : TsoEvent}
    (h : tsoLookup tsoLockedRmwEvents x = some e) :
    (x = 0 ∧ e = tsoEv 0 0 .initWrite (some 0)) ∨
    (x = 1 ∧ e = tsoEv 1 1 .lockedRmw (some 0)) := by
  cases x with
  | zero => dsimp only [tsoLookup, tsoLockedRmwEvents] at h; injection h with hEq; exact Or.inl ⟨rfl, hEq.symm⟩
  | succ n =>
    cases n with
    | zero => dsimp only [tsoLookup, tsoLockedRmwEvents] at h; injection h with hEq; exact Or.inr ⟨rfl, hEq.symm⟩
    | succ _ => dsimp only [tsoLookup, tsoLockedRmwEvents] at h; nomatch h

private theorem tsoLockedRmw_no_fr {a b : EventId} :
    ¬ TsoFr tsoLockedRmwExec a b := by
  intro hFr
  cases hFr with
  | intro _ hP => exact hP.2.2 (hP.1.2.trans hP.2.1.2.symm)

theorem tsoLockedRmw_valid : ValidX86Tso tsoLockedRmwExec := by
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_⟩⟩
  · intro _ _ hPo; exact False.elim hPo
  · intro _ hPo; exact False.elim hPo
  · intro _ _ _ hPo; exact False.elim hPo
  · intro w r hRf
    rw [hRf.1, hRf.2]
    exact ⟨⟨_, rfl, rfl⟩, ⟨_, rfl, rfl⟩, ⟨_, _, _, rfl, rfl, rfl, rfl⟩⟩
  · intro w1 w2 r h1 h2; rw [h1.1, h2.1]
  · intro r hR
    cases hR with | intro er hEr =>
    cases tsoLockedRmw_cases hEr.1 with
    | inl h0 => rw [h0.2] at hEr; exact Bool.noConfusion hEr.2
    | inr h1 => rw [h1.1]; exact ⟨0, rfl, rfl⟩
  · intro w1 w2 hCo
    rw [hCo.1, hCo.2]
    exact ⟨⟨_, rfl, rfl⟩, ⟨_, rfl, rfl⟩, ⟨_, _, _, rfl, rfl, rfl, rfl⟩⟩
  · intro a hCo; rw [hCo.1] at hCo; nomatch hCo.2
  · intro a b c h1 h2; rw [h1.2] at h2; nomatch h2.1
  · intro a b hNe ha hb _
    cases ha with | intro ea hA => cases hb with | intro eb hB =>
    cases tsoLockedRmw_cases hA.1 with
    | inl h0 =>
      cases tsoLockedRmw_cases hB.1 with
      | inl hb0 => exact False.elim (hNe (h0.1.trans hb0.1.symm))
      | inr hb1 => exact Or.inl ⟨h0.1, hb1.1⟩
    | inr h1 =>
      cases tsoLockedRmw_cases hB.1 with
      | inl hb0 => exact Or.inr ⟨hb0.1, h1.1⟩
      | inr hb1 => exact False.elim (hNe (h1.1.trans hb1.1.symm))
  · intro i w hNe hi hw _
    cases hi with | intro ei hI => cases hw with | intro ew hW =>
    cases tsoLockedRmw_cases hI.1 with
    | inl hi0 =>
      cases tsoLockedRmw_cases hW.1 with
      | inl hw0 => exact False.elim (hNe (hi0.1.trans hw0.1.symm))
      | inr hw1 => exact ⟨hi0.1, hw1.1⟩
    | inr hi1 => rw [hi1.2] at hI; exact Bool.noConfusion hI.2
  · have hStep : ∀ a b,
        relUnion (TsoPoLoc tsoLockedRmwExec)
          (relUnion tsoLockedRmwExec.rf (relUnion tsoLockedRmwExec.co
            (TsoFr tsoLockedRmwExec))) a b → a = 0 ∧ b = 1 := by
      intro a b hS
      cases hS with
      | inl hPL => exact False.elim hPL.1
      | inr r1 => cases r1 with
      | inl hRf => exact hRf
      | inr r2 => cases r2 with
      | inl hCo => exact hCo
      | inr hFr => exact False.elim (tsoLockedRmw_no_fr hFr)
    have hTc : ∀ a b,
        RelTransGen (relUnion (TsoPoLoc tsoLockedRmwExec)
          (relUnion tsoLockedRmwExec.rf (relUnion tsoLockedRmwExec.co
            (TsoFr tsoLockedRmwExec)))) a b → a = 0 ∧ b = 1 := by
      intro a b hT
      induction hT with
      | single h1 => exact hStep _ _ h1
      | tail _ h2 ih => have h2' := hStep _ _ h2; rw [ih.2] at h2'; nomatch h2'.1
    intro x hCyc
    have hx := hTc _ _ hCyc
    rw [hx.1] at hx; nomatch hx.2
  · have hStep : ∀ a b, TsoGhb tsoLockedRmwExec a b → a = 0 ∧ b = 1 := by
      intro a b hS
      cases hS with
      | inl hPpo => exact False.elim hPpo.1
      | inr r1 => cases r1 with
      | inl hImp => exact False.elim hImp.1
      | inr r2 => cases r2 with
      | inl hRfe => exact hRfe.1
      | inr r3 => cases r3 with
      | inl hCo => exact hCo
      | inr hFr => exact False.elim (tsoLockedRmw_no_fr hFr)
    have hTc : ∀ a b, RelTransGen (TsoGhb tsoLockedRmwExec) a b →
        a = 0 ∧ b = 1 := by
      intro a b hT
      induction hT with
      | single h1 => exact hStep _ _ h1
      | tail _ h2 ih => have h2' := hStep _ _ h2; rw [ih.2] at h2'; nomatch h2'.1
    intro x hCyc
    have hx := hTc _ _ hCyc
    rw [hx.1] at hx; nomatch hx.2

/-- General `CoWR`-from-init impossibility under `ValidX86Tso`: a read `r`
`po`-after a same-location write `w` cannot read from an initialization write
`i` (`i ≠ w`, `r ≠ w`), because `WellFormedTso` forces `G.co i w`, creating a
`TsoUniproc` cycle `(w —po-loc→ r —fr→ w)`. -/
theorem tso_cowr_from_init_forbidden {G : TsoExec}
    (hVal : ValidX86Tso G)
    {i w r : EventId}
    (hNeIW : i ≠ w) (hNeRW : r ≠ w)
    (hInit : TsoHasKind G i tsoIsInitWrite)
    (hWrite : TsoHasKind G w tsoIsWrite)
    (hLocIW : TsoSameLoc G i w) (hLocWR : TsoSameLoc G w r)
    (hPo : G.po w r) (hRf : G.rf i r) : False := by
  have hCo : G.co i w :=
    hVal.1.2.2.2.2.2.2.2.2.2.2 i w hNeIW hInit hWrite hLocIW
  have hPoLoc : TsoPoLoc G w r := ⟨hPo, hLocWR⟩
  have hFr : TsoFr G r w := ⟨i, hRf, hCo, hNeRW⟩
  exact hVal.2.1 w
    (.tail (.single (Or.inl hPoLoc)) (Or.inr (Or.inr (Or.inr hFr))))

/-- Negative `CoWR`-from-init witness attempting to place `initWrite` `co`-last:
`0: init(x)`, `1: T1 write(x) —po→ 2: T1 read(x)` reading `0` with `co 1 0`.
Forbidden under `ValidX86Tso` because `WellFormedTso` enforces `initWrite`
`co`-minimality. -/
def tsoCowrFromInitEvents : List TsoEvent :=
  [ tsoEv 0 0 .initWrite (some 0)
  , tsoEv 1 1 .write (some 0)
  , tsoEv 2 1 .read (some 0) ]

def tsoCowrFromInitExec : TsoExec where
  events := tsoCowrFromInitEvents
  eventOf := tsoLookup tsoCowrFromInitEvents
  po a b := a = 1 ∧ b = 2
  rf w r := w = 0 ∧ r = 2
  co w1 w2 := w1 = 1 ∧ w2 = 0

theorem tsoCowrFromInit_forbidden : ¬ ValidX86Tso tsoCowrFromInitExec := by
  intro hVal
  have hCo01 :=
    hVal.1.2.2.2.2.2.2.2.2.2.2 0 1 (fun h => by nomatch h)
      ⟨_, rfl, rfl⟩ ⟨_, rfl, rfl⟩ ⟨_, _, _, rfl, rfl, rfl, rfl⟩
  nomatch hCo01.1

/-! ## 4. Operational FIFO Store-Buffer Machine & Inductive Invariants -/

/-- A per-thread FIFO store buffer holding buffered `(addr, value)` writes. -/
abbrev ThreadBuf := List (UInt64 × UInt64)

/-- Total memory map. -/
abbrev TsoMem := UInt64 → UInt64

def updateMem (m : TsoMem) (addr val : UInt64) : TsoMem :=
  fun a => if a == addr then val else m a

/-- Store-buffer forwarding lookup: returns the newest write to `addr` in FIFO
order (scanning oldest-to-newest and keeping the latest match). -/
def latestBufVal? (buf : ThreadBuf) (addr : UInt64) : Option UInt64 :=
  List.foldl (fun acc entry => if entry.1 == addr then some entry.2 else acc)
    none buf

/-- `x86-TSO` load: forward from the thread's own store buffer if present, else
read shared global memory. -/
def readTsoMem (m : TsoMem) (buf : ThreadBuf) (addr : UInt64) : UInt64 :=
  match latestBufVal? buf addr with
  | some v => v
  | none => m addr

/-- Drain an entire FIFO store buffer head-first into global memory. -/
def drainBuf (m : TsoMem) : ThreadBuf → TsoMem
  | [] => m
  | (a, v) :: rest => drainBuf (updateMem m a v) rest

/-- Two-thread `x86-TSO` operational machine state. -/
structure TsoMachine where
  mem : TsoMem
  buf0 : ThreadBuf
  buf1 : ThreadBuf

/-- Initial zero-memory, empty-buffer two-thread `x86-TSO` machine state. -/
def sbPlainOpStart : TsoMachine :=
  { mem := fun _ => 0, buf0 := [], buf1 := [] }

/-- Execution state for an unfenced two-thread `SB+plain` program
(`0: store(loc,1)`, `1: load(other)`). -/
structure SbPlainSys (xAddr yAddr : UInt64) where
  mach : TsoMachine
  pc0 : Nat
  pc1 : Nat
  r0 : Option UInt64
  r1 : Option UInt64

def sbPlainInit (xAddr yAddr : UInt64) : SbPlainSys xAddr yAddr :=
  { mach := sbPlainOpStart
  , pc0 := 0
  , pc1 := 0
  , r0 := none
  , r1 := none }

/-- Single-step operational transitions of unfenced `SB+plain` with per-thread
FIFO store buffering and nondeterministic background flushes. -/
inductive SbPlainStep (xAddr yAddr : UInt64) :
    SbPlainSys xAddr yAddr → SbPlainSys xAddr yAddr → Prop where
  | t0Store (s : SbPlainSys xAddr yAddr) :
      s.pc0 = 0 →
      SbPlainStep xAddr yAddr s
        { s with
          mach := { s.mach with buf0 := s.mach.buf0 ++ [(xAddr, 1)] }
          pc0 := 1 }
  | t0Load (s : SbPlainSys xAddr yAddr) :
      s.pc0 = 1 →
      SbPlainStep xAddr yAddr s
        { s with
          r0 := some (readTsoMem s.mach.mem s.mach.buf0 yAddr)
          pc0 := 2 }
  | t1Store (s : SbPlainSys xAddr yAddr) :
      s.pc1 = 0 →
      SbPlainStep xAddr yAddr s
        { s with
          mach := { s.mach with buf1 := s.mach.buf1 ++ [(yAddr, 1)] }
          pc1 := 1 }
  | t1Load (s : SbPlainSys xAddr yAddr) :
      s.pc1 = 1 →
      SbPlainStep xAddr yAddr s
        { s with
          r1 := some (readTsoMem s.mach.mem s.mach.buf1 xAddr)
          pc1 := 2 }
  | flush0 (s : SbPlainSys xAddr yAddr) (a v : UInt64) (rest : ThreadBuf) :
      s.mach.buf0 = (a, v) :: rest →
      SbPlainStep xAddr yAddr s
        { s with
          mach := { s.mach with
                    mem := updateMem s.mach.mem a v
                    buf0 := rest } }
  | flush1 (s : SbPlainSys xAddr yAddr) (a v : UInt64) (rest : ThreadBuf) :
      s.mach.buf1 = (a, v) :: rest →
      SbPlainStep xAddr yAddr s
        { s with
          mach := { s.mach with
                    mem := updateMem s.mach.mem a v
                    buf1 := rest } }

/-- Multi-step operational reachability from `sbPlainInit`. -/
inductive SbPlainReach (xAddr yAddr : UInt64) :
    SbPlainSys xAddr yAddr → Prop where
  | init : SbPlainReach xAddr yAddr (sbPlainInit xAddr yAddr)
  | step {s1 s2 : SbPlainSys xAddr yAddr} :
      SbPlainReach xAddr yAddr s1 →
      SbPlainStep xAddr yAddr s1 s2 →
      SbPlainReach xAddr yAddr s2

/-- Operational `SB+plain (0, 0)` reachability: buffering both stores before
either buffer flushes reaches `(r0 = some 0, r1 = some 0)` in 4 steps of
`SbPlainStep`. -/
theorem sb_plain_op_admitted (xAddr yAddr : UInt64) (hNe : xAddr ≠ yAddr) :
    ∃ s : SbPlainSys xAddr yAddr,
      SbPlainReach xAddr yAddr s ∧
      s.r0 = some 0 ∧ s.r1 = some 0 := by
  let s0 := sbPlainInit xAddr yAddr
  let s1 : SbPlainSys xAddr yAddr :=
    { s0 with
      mach := { s0.mach with buf0 := s0.mach.buf0 ++ [(xAddr, 1)] }
      pc0 := 1 }
  let s2 : SbPlainSys xAddr yAddr :=
    { s1 with
      mach := { s1.mach with buf1 := s1.mach.buf1 ++ [(yAddr, 1)] }
      pc1 := 1 }
  let s3 : SbPlainSys xAddr yAddr :=
    { s2 with
      r0 := some (readTsoMem s2.mach.mem s2.mach.buf0 yAddr)
      pc0 := 2 }
  let s4 : SbPlainSys xAddr yAddr :=
    { s3 with
      r1 := some (readTsoMem s3.mach.mem s3.mach.buf1 xAddr)
      pc1 := 2 }
  have hr1 : SbPlainReach xAddr yAddr s1 :=
    SbPlainReach.step SbPlainReach.init (SbPlainStep.t0Store s0 rfl)
  have hr2 : SbPlainReach xAddr yAddr s2 :=
    SbPlainReach.step hr1 (SbPlainStep.t1Store s1 rfl)
  have hr3 : SbPlainReach xAddr yAddr s3 :=
    SbPlainReach.step hr2 (SbPlainStep.t0Load s2 rfl)
  have hr4 : SbPlainReach xAddr yAddr s4 :=
    SbPlainReach.step hr3 (SbPlainStep.t1Load s3 rfl)
  have hxy : (xAddr == yAddr) = false := by
    cases hEq : (xAddr == yAddr) with
    | false => rfl
    | true => exact False.elim (hNe (eq_of_beq hEq))
  have hyx : (yAddr == xAddr) = false := by
    cases hEq : (yAddr == xAddr) with
    | false => rfl
    | true => exact False.elim (hNe (Eq.symm (eq_of_beq hEq)))
  refine ⟨s4, hr4, ?_, ?_⟩
  · change some (readTsoMem (fun _ => 0) ([] ++ [(xAddr, 1)]) yAddr) = some 0
    dsimp only [readTsoMem, latestBufVal?]
    rw [List.nil_append]
    dsimp only [List.foldl]
    rw [hxy]
    rfl
  · change some (readTsoMem (fun _ => 0) ([] ++ [(yAddr, 1)]) xAddr) = some 0
    dsimp only [readTsoMem, latestBufVal?]
    rw [List.nil_append]
    dsimp only [List.foldl]
    rw [hyx]
    rfl

/-- Execution state for an arbitrarily interleaved two-thread `SB+mfence` /
`SB+lock` program (`0: store(loc,1)`, `1: MFENCE/LOCK drain`, `2: load(other)`).
-/
structure SbFencedSys (xAddr yAddr : UInt64) where
  mach : TsoMachine
  pc0 : Nat
  pc1 : Nat
  r0 : Option UInt64
  r1 : Option UInt64

/-- Atomic single-step transitions of `SbFencedSys` with nondeterministic
FIFO hardware flushes. -/
inductive SbFencedStep (xAddr yAddr : UInt64) :
    SbFencedSys xAddr yAddr → SbFencedSys xAddr yAddr → Prop where
  | t0Store (s : SbFencedSys xAddr yAddr) :
      s.pc0 = 0 →
      SbFencedStep xAddr yAddr s
        { s with
          mach := { s.mach with buf0 := s.mach.buf0 ++ [(xAddr, 1)] }
          pc0 := 1 }
  | t0Fence (s : SbFencedSys xAddr yAddr) :
      s.pc0 = 1 → s.mach.buf0 = [] →
      SbFencedStep xAddr yAddr s { s with pc0 := 2 }
  | t0Load (s : SbFencedSys xAddr yAddr) :
      s.pc0 = 2 → s.mach.buf0 = [] →
      SbFencedStep xAddr yAddr s
        { s with
          pc0 := 3
          r0 := some (readTsoMem s.mach.mem s.mach.buf0 yAddr) }
  | t1Store (s : SbFencedSys xAddr yAddr) :
      s.pc1 = 0 →
      SbFencedStep xAddr yAddr s
        { s with
          mach := { s.mach with buf1 := s.mach.buf1 ++ [(yAddr, 1)] }
          pc1 := 1 }
  | t1Fence (s : SbFencedSys xAddr yAddr) :
      s.pc1 = 1 → s.mach.buf1 = [] →
      SbFencedStep xAddr yAddr s { s with pc1 := 2 }
  | t1Load (s : SbFencedSys xAddr yAddr) :
      s.pc1 = 2 → s.mach.buf1 = [] →
      SbFencedStep xAddr yAddr s
        { s with
          pc1 := 3
          r1 := some (readTsoMem s.mach.mem s.mach.buf1 xAddr) }
  | flush0 (s : SbFencedSys xAddr yAddr) (a v : UInt64) (rest : ThreadBuf) :
      s.mach.buf0 = (a, v) :: rest →
      SbFencedStep xAddr yAddr s
        { s with
          mach := { s.mach with mem := updateMem s.mach.mem a v, buf0 := rest } }
  | flush1 (s : SbFencedSys xAddr yAddr) (a v : UInt64) (rest : ThreadBuf) :
      s.mach.buf1 = (a, v) :: rest →
      SbFencedStep xAddr yAddr s
        { s with
          mach := { s.mach with mem := updateMem s.mach.mem a v, buf1 := rest } }

inductive SbFencedReach (xAddr yAddr : UInt64) :
    SbFencedSys xAddr yAddr → Prop where
  | init :
      SbFencedReach xAddr yAddr
        { mach := sbPlainOpStart, pc0 := 0, pc1 := 0, r0 := none, r1 := none }
  | step {s s' : SbFencedSys xAddr yAddr} :
      SbFencedReach xAddr yAddr s →
      SbFencedStep xAddr yAddr s s' →
      SbFencedReach xAddr yAddr s'

/-- Inductive invariant ruling out `(r0 = 0, r1 = 0)` on `SbFencedSys`. -/
def SbFencedInv (xAddr yAddr : UInt64) (s : SbFencedSys xAddr yAddr) : Prop :=
  (s.pc0 = 0 → s.mach.buf0 = [] ∧ s.mach.mem xAddr = 0) ∧
  (s.pc0 = 1 →
    (s.mach.buf0 = [(xAddr, 1)] ∧ s.mach.mem xAddr = 0) ∨
    (s.mach.buf0 = [] ∧ s.mach.mem xAddr = 1)) ∧
  (2 ≤ s.pc0 → s.mach.buf0 = [] ∧ s.mach.mem xAddr = 1) ∧
  (s.pc1 = 0 → s.mach.buf1 = [] ∧ s.mach.mem yAddr = 0) ∧
  (s.pc1 = 1 →
    (s.mach.buf1 = [(yAddr, 1)] ∧ s.mach.mem yAddr = 0) ∨
    (s.mach.buf1 = [] ∧ s.mach.mem yAddr = 1)) ∧
  (2 ≤ s.pc1 → s.mach.buf1 = [] ∧ s.mach.mem yAddr = 1) ∧
  (s.r0.isSome = true → 3 ≤ s.pc0) ∧
  (s.r1.isSome = true → 3 ≤ s.pc1) ∧
  ¬ (s.r0 = some 0 ∧ s.r1 = some 0)

private theorem updateMem_self (m : TsoMem) (a v : UInt64) :
    updateMem m a v a = v := by
  dsimp only [updateMem]
  have hRefl : (a == a) = true := beq_self_eq_true a
  rw [hRefl]
  rfl

private theorem updateMem_ne (m : TsoMem) {a b v : UInt64} (hNe : a ≠ b) :
    updateMem m a v b = m b := by
  dsimp only [updateMem]
  cases hEq : (b == a) with
  | false => rfl
  | true => exact False.elim (hNe (Eq.symm (eq_of_beq hEq)))

private theorem sbFencedInv_init (xAddr yAddr : UInt64) :
    SbFencedInv xAddr yAddr
      { mach := sbPlainOpStart, pc0 := 0, pc1 := 0, r0 := none, r1 := none } :=
  ⟨fun _ => ⟨rfl, rfl⟩,
   fun h => (by nomatch h),
   fun h => (by cases h),
   fun _ => ⟨rfl, rfl⟩,
   fun h => (by nomatch h),
   fun h => (by cases h),
   fun h => (by nomatch h),
   fun h => (by nomatch h),
   fun h => (by nomatch h.1)⟩

private theorem sbFencedInv_step {xAddr yAddr : UInt64} (hNe : xAddr ≠ yAddr)
    {s s' : SbFencedSys xAddr yAddr}
    (hInv : SbFencedInv xAddr yAddr s)
    (hStep : SbFencedStep xAddr yAddr s s') :
    SbFencedInv xAddr yAddr s' := by
  cases hStep with
  | t0Store hpc0 =>
    have h0 := hInv.1 hpc0
    refine ⟨fun h => (by nomatch h), ?_, fun h => (by cases h with | step h1 => cases h1),
      hInv.2.2.2.1, hInv.2.2.2.2.1, hInv.2.2.2.2.2.1,
      fun h => (by
        have h3 := hInv.2.2.2.2.2.2.1 h
        rw [hpc0] at h3
        nomatch h3),
      hInv.2.2.2.2.2.2.2.1,
      hInv.2.2.2.2.2.2.2.2⟩
    intro _
    rw [h0.1, h0.2]
    exact Or.inl ⟨rfl, rfl⟩
  | t0Fence hpc0 hBuf0 =>
    have h1 := hInv.2.1 hpc0
    have hMemX : s.mach.mem xAddr = 1 := by
      cases h1 with
      | inl hL => rw [hBuf0] at hL; nomatch hL.1
      | inr hR => exact hR.2
    exact ⟨fun h => (by nomatch h), fun h => (by nomatch h),
      fun _ => ⟨hBuf0, hMemX⟩,
      hInv.2.2.2.1, hInv.2.2.2.2.1, hInv.2.2.2.2.2.1,
      fun h => (by
        have h3 := hInv.2.2.2.2.2.2.1 h
        rw [hpc0] at h3
        nomatch h3),
      hInv.2.2.2.2.2.2.2.1,
      hInv.2.2.2.2.2.2.2.2⟩
  | t0Load hpc0 hBuf0 =>
    have hGe2 : 2 ≤ s.pc0 := by rw [hpc0]; exact Nat.le_refl 2
    have hMemX := hInv.2.2.1 hGe2
    refine ⟨fun h => (by nomatch h), fun h => (by nomatch h),
      fun _ => ⟨hBuf0, hMemX.2⟩,
      hInv.2.2.2.1, hInv.2.2.2.2.1, hInv.2.2.2.2.2.1,
      fun _ => Nat.le_refl 3,
      hInv.2.2.2.2.2.2.2.1, ?_⟩
    intro hBoth
    have hPc1Ge3 : 3 ≤ s.pc1 :=
      hInv.2.2.2.2.2.2.2.1 (by rw [hBoth.2]; rfl)
    have hPc1Ge2 : 2 ≤ s.pc1 := Nat.le_trans (by decide : 2 ≤ 3) hPc1Ge3
    have hMemY1 : s.mach.mem yAddr = 1 := (hInv.2.2.2.2.2.1 hPc1Ge2).2
    have hR0Eq := hBoth.1
    dsimp only [readTsoMem] at hR0Eq
    rw [hBuf0] at hR0Eq
    dsimp only [latestBufVal?, List.foldl] at hR0Eq
    rw [hMemY1] at hR0Eq
    injection hR0Eq with hOneZero
    nomatch hOneZero
  | t1Store hpc1 =>
    have h0 := hInv.2.2.2.1 hpc1
    refine ⟨hInv.1, hInv.2.1, hInv.2.2.1,
      fun h => (by nomatch h), ?_, fun h => (by cases h with | step h1 => cases h1),
      hInv.2.2.2.2.2.2.1,
      fun h => (by
        have h3 := hInv.2.2.2.2.2.2.2.1 h
        rw [hpc1] at h3
        nomatch h3),
      hInv.2.2.2.2.2.2.2.2⟩
    intro _
    rw [h0.1, h0.2]
    exact Or.inl ⟨rfl, rfl⟩
  | t1Fence hpc1 hBuf1 =>
    have h1 := hInv.2.2.2.2.1 hpc1
    have hMemY : s.mach.mem yAddr = 1 := by
      cases h1 with
      | inl hL => rw [hBuf1] at hL; nomatch hL.1
      | inr hR => exact hR.2
    exact ⟨hInv.1, hInv.2.1, hInv.2.2.1,
      fun h => (by nomatch h), fun h => (by nomatch h),
      fun _ => ⟨hBuf1, hMemY⟩,
      hInv.2.2.2.2.2.2.1,
      fun h => (by
        have h3 := hInv.2.2.2.2.2.2.2.1 h
        rw [hpc1] at h3
        nomatch h3),
      hInv.2.2.2.2.2.2.2.2⟩
  | t1Load hpc1 hBuf1 =>
    have hGe2 : 2 ≤ s.pc1 := by rw [hpc1]; exact Nat.le_refl 2
    have hMemY := hInv.2.2.2.2.2.1 hGe2
    refine ⟨hInv.1, hInv.2.1, hInv.2.2.1,
      fun h => (by nomatch h), fun h => (by nomatch h),
      fun _ => ⟨hBuf1, hMemY.2⟩,
      hInv.2.2.2.2.2.2.1,
      fun _ => Nat.le_refl 3, ?_⟩
    intro hBoth
    have hPc0Ge3 : 3 ≤ s.pc0 :=
      hInv.2.2.2.2.2.2.1 (by rw [hBoth.1]; rfl)
    have hPc0Ge2 : 2 ≤ s.pc0 := Nat.le_trans (by decide : 2 ≤ 3) hPc0Ge3
    have hMemX1 : s.mach.mem xAddr = 1 := (hInv.2.2.1 hPc0Ge2).2
    have hR1Eq := hBoth.2
    dsimp only [readTsoMem] at hR1Eq
    rw [hBuf1] at hR1Eq
    dsimp only [latestBufVal?, List.foldl] at hR1Eq
    rw [hMemX1] at hR1Eq
    injection hR1Eq with hOneZero
    nomatch hOneZero
  | flush0 a v rest hBuf0 =>
    have ha : a = xAddr ∧ v = 1 ∧ rest = [] := by
      cases Nat.eq_zero_or_pos s.pc0 with
      | inl h0 =>
        have hb := (hInv.1 h0).1
        rw [hBuf0] at hb; nomatch hb
      | inr hPos =>
        cases hEq1 : Nat.beq s.pc0 1 with
        | true =>
          have h1 : s.pc0 = 1 := Nat.eq_of_beq_eq_true hEq1
          cases hInv.2.1 h1 with
          | inl hL =>
            rw [hBuf0] at hL
            injection hL.1 with hHd hTl
            injection hHd with hAx hV1
            exact ⟨hAx, hV1, hTl⟩
          | inr hR => rw [hBuf0] at hR; nomatch hR.1
        | false =>
          have hGe2 : 2 ≤ s.pc0 := by
            cases hPc : s.pc0 with
            | zero => rw [hPc] at hPos; cases hPos
            | succ k =>
              cases k with
              | zero => rw [hPc] at hEq1; nomatch hEq1
              | succ m => exact Nat.succ_le_succ (Nat.succ_le_succ (Nat.zero_le m))
          have hb := (hInv.2.2.1 hGe2).1
          rw [hBuf0] at hb; nomatch hb
    have hy : updateMem s.mach.mem a v yAddr = s.mach.mem yAddr := by
      rw [ha.1]
      exact updateMem_ne s.mach.mem hNe
    have hx : updateMem s.mach.mem a v xAddr = 1 := by
      rw [ha.1, ha.2.1]
      exact updateMem_self s.mach.mem xAddr 1
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, hInv.2.2.2.2.2.2.1,
      hInv.2.2.2.2.2.2.2.1, hInv.2.2.2.2.2.2.2.2⟩
    · intro h0; have hb := (hInv.1 h0).1; rw [hBuf0] at hb; nomatch hb
    · intro _
      rw [ha.2.2]
      dsimp only
      rw [hx]
      exact Or.inr ⟨rfl, rfl⟩
    · intro hGe2; have hb := (hInv.2.2.1 hGe2).1; rw [hBuf0] at hb; nomatch hb
    · intro h0; dsimp only; rw [hy]; exact hInv.2.2.2.1 h0
    · intro h1; dsimp only; rw [hy]; exact hInv.2.2.2.2.1 h1
    · intro hGe2; dsimp only; rw [hy]; exact hInv.2.2.2.2.2.1 hGe2
  | flush1 a v rest hBuf1 =>
    have ha : a = yAddr ∧ v = 1 ∧ rest = [] := by
      cases Nat.eq_zero_or_pos s.pc1 with
      | inl h0 =>
        have hb := (hInv.2.2.2.1 h0).1
        rw [hBuf1] at hb; nomatch hb
      | inr hPos =>
        cases hEq1 : Nat.beq s.pc1 1 with
        | true =>
          have h1 : s.pc1 = 1 := Nat.eq_of_beq_eq_true hEq1
          cases hInv.2.2.2.2.1 h1 with
          | inl hL =>
            rw [hBuf1] at hL
            injection hL.1 with hHd hTl
            injection hHd with hAy hV1
            exact ⟨hAy, hV1, hTl⟩
          | inr hR => rw [hBuf1] at hR; nomatch hR.1
        | false =>
          have hGe2 : 2 ≤ s.pc1 := by
            cases hPc : s.pc1 with
            | zero => rw [hPc] at hPos; cases hPos
            | succ k =>
              cases k with
              | zero => rw [hPc] at hEq1; nomatch hEq1
              | succ m => exact Nat.succ_le_succ (Nat.succ_le_succ (Nat.zero_le m))
          have hb := (hInv.2.2.2.2.2.1 hGe2).1
          rw [hBuf1] at hb; nomatch hb
    have hx : updateMem s.mach.mem a v xAddr = s.mach.mem xAddr := by
      rw [ha.1]
      exact updateMem_ne s.mach.mem (fun h => hNe (Eq.symm h))
    have hy : updateMem s.mach.mem a v yAddr = 1 := by
      rw [ha.1, ha.2.1]
      exact updateMem_self s.mach.mem yAddr 1
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, hInv.2.2.2.2.2.2.1,
      hInv.2.2.2.2.2.2.2.1, hInv.2.2.2.2.2.2.2.2⟩
    · intro h0; dsimp only; rw [hx]; exact hInv.1 h0
    · intro h1; dsimp only; rw [hx]; exact hInv.2.1 h1
    · intro hGe2; dsimp only; rw [hx]; exact hInv.2.2.1 hGe2
    · intro h0; have hb := (hInv.2.2.2.1 h0).1; rw [hBuf1] at hb; nomatch hb
    · intro _
      rw [ha.2.2]
      dsimp only
      rw [hy]
      exact Or.inr ⟨rfl, rfl⟩
    · intro hGe2; have hb := (hInv.2.2.2.2.2.1 hGe2).1; rw [hBuf1] at hb; nomatch hb

private theorem sbFenced_reach_inv {xAddr yAddr : UInt64} (hNe : xAddr ≠ yAddr)
    {s : SbFencedSys xAddr yAddr}
    (hReach : SbFencedReach xAddr yAddr s) :
    SbFencedInv xAddr yAddr s := by
  induction hReach with
  | init => exact sbFencedInv_init xAddr yAddr
  | step _ hSt ih => exact sbFencedInv_step hNe ih hSt

/-- Operational `SB+mfence (0, 0)` / `SB+lock (0, 0)` impossibility under
arbitrary FIFO store-buffer flush schedules. -/
theorem sb_fenced_op_forbidden {xAddr yAddr : UInt64} (hNe : xAddr ≠ yAddr)
    {s : SbFencedSys xAddr yAddr}
    (hReach : SbFencedReach xAddr yAddr s) :
    ¬ (s.r0 = some 0 ∧ s.r1 = some 0) :=
  (sbFenced_reach_inv hNe hReach).2.2.2.2.2.2.2.2

/-! ## 5. TSO Idempotent-RMW Drain Equivalence (Result-Dead & Result-Live) -/

/-- Execute `MFENCE` operationally: drains the thread's store buffer to global
memory and clears the store buffer. -/
def execMfenceOp (m : TsoMem) (buf : ThreadBuf) : TsoMem × ThreadBuf :=
  (drainBuf m buf, [])

/-- Structural bitwise OR over `bits` bits (zero `Quot.sound`). -/
def natBitOr : Nat → Nat → Nat → Nat
  | 0, _, _ => 0
  | k + 1, x, y =>
    let bx := Nat.beq (Nat.mod x 2) 1
    let by_ := Nat.beq (Nat.mod y 2) 1
    let bit := if bx || by_ then 1 else 0
    bit + 2 * natBitOr k (Nat.div x 2) (Nat.div y 2)

private theorem nat_mod2_cases (x : Nat) :
    Nat.mod x 2 = 0 ∨ Nat.mod x 2 = 1 := by
  have hLt : Nat.mod x 2 < 2 := Nat.mod_lt x (Nat.zero_lt_succ 1)
  cases hm : Nat.mod x 2 with
  | zero => exact Or.inl rfl
  | succ k =>
    cases k with
    | zero => exact Or.inr rfl
    | succ k' =>
      rw [hm] at hLt
      exact False.elim (Nat.not_lt_of_ge
        (Nat.succ_le_succ (Nat.succ_le_succ (Nat.zero_le k'))) hLt)

private theorem nat_div2_lt {x m : Nat} (h : x < m * 2) : Nat.div x 2 < m := by
  cases Nat.lt_or_ge (Nat.div x 2) m with
  | inl hLt => exact hLt
  | inr hGe =>
    have hMul : m * 2 ≤ Nat.div x 2 * 2 := Nat.mul_le_mul_right 2 hGe
    have hSum : Nat.div x 2 * 2 ≤ Nat.mod x 2 + 2 * Nat.div x 2 := by
      rw [Nat.mul_comm (Nat.div x 2) 2]
      exact Nat.le_add_left (2 * Nat.div x 2) (Nat.mod x 2)
    have hRecomp : Nat.mod x 2 + 2 * Nat.div x 2 = x := Nat.mod_add_div x 2
    rw [hRecomp] at hSum
    exact False.elim (Nat.not_lt_of_ge (Nat.le_trans hMul hSum) h)

theorem natBitOr_zero_right :
    ∀ (k x : Nat), x < Nat.pow 2 k → natBitOr k x 0 = x
  | 0, 0, _ => rfl
  | 0, x + 1, h =>
    False.elim (Nat.not_lt_of_ge (Nat.succ_le_succ (Nat.zero_le x)) h)
  | k + 1, x, h => by
    have hPow : Nat.pow 2 (k + 1) = Nat.pow 2 k * 2 := Nat.pow_succ 2 k
    rw [hPow] at h
    have ih := natBitOr_zero_right k (Nat.div x 2) (nat_div2_lt h)
    dsimp only [natBitOr]
    change (if (Nat.beq (Nat.mod x 2) 1 || Nat.beq (Nat.mod 0 2) 1) then 1
      else 0) + 2 * natBitOr k (Nat.div x 2) 0 = x
    rw [ih]
    have hRecomp : Nat.mod x 2 + 2 * Nat.div x 2 = x := Nat.mod_add_div x 2
    cases nat_mod2_cases x with
    | inl hm0 =>
      rw [hm0]
      rw [hm0] at hRecomp
      exact hRecomp
    | inr hm1 =>
      rw [hm1]
      rw [hm1] at hRecomp
      exact hRecomp

private theorem uint64_ofNat_toNat_local (v : UInt64) :
    UInt64.ofNat v.toNat = v := by
  cases v with
  | ofBitVec bv =>
    cases bv with
    | ofFin f =>
      cases f with
      | mk val isLt =>
        change UInt64.ofBitVec (BitVec.ofFin ⟨Nat.mod val (Nat.pow 2 64), _⟩) =
          UInt64.ofBitVec (BitVec.ofFin ⟨val, isLt⟩)
        have hm : Nat.mod val (Nat.pow 2 64) = val := Nat.mod_eq_of_lt isLt
        simp only [hm]

theorem uint64_bitOr_zero_right (v : UInt64) :
    UInt64.ofNat (natBitOr 64 v.toNat 0) = v := by
  rw [natBitOr_zero_right 64 v.toNat v.toBitVec.isLt]
  exact uint64_ofNat_toNat_local v

/-- Execute `lock orl $imm, [spAddr]` (result-dead stack-probe RMW): drains the
thread's store buffer and writes back `(drained spAddr) ||| imm` via
`natBitOr`, clearing the store buffer. -/
def execLockOrStackProbeDeadOp (m : TsoMem) (buf : ThreadBuf)
    (spAddr : UInt64) (imm : UInt64 := 0) : TsoMem × ThreadBuf :=
  let drained := drainBuf m buf
  let written := UInt64.ofNat (natBitOr 64 (drained spAddr).toNat imm.toNat)
  (updateMem drained spAddr written, [])

/-- Execute `lock orl $imm, [spAddr]; mov (%sharedAddr), %dst` (result-live
variant): drains the store buffer, executes the stack-probe RMW with immediate
`imm`, and loads `sharedAddr`. -/
def execLockOrStackProbeLiveOp (m : TsoMem) (buf : ThreadBuf)
    (spAddr sharedAddr : UInt64) (imm : UInt64 := 0) :
    (TsoMem × ThreadBuf) × UInt64 :=
  let st' := execLockOrStackProbeDeadOp m buf spAddr imm
  (st', readTsoMem st'.1 st'.2 sharedAddr)

/-- Result-dead idempotent-RMW TSO drain equivalence: when `imm = 0`,
`lock orl $0, [spAddr]` flushes the store buffer and agrees with `MFENCE` at
EVERY address `a : UInt64` (including `a = spAddr` itself). -/
theorem tso_idempotent_rmw_dead_equiv (m : TsoMem) (buf : ThreadBuf)
    (spAddr a : UInt64) :
    (execLockOrStackProbeDeadOp m buf spAddr 0).2 = [] ∧
    (execLockOrStackProbeDeadOp m buf spAddr 0).1 a =
      (execMfenceOp m buf).1 a := by
  refine ⟨rfl, ?_⟩
  change (if (a == spAddr) = true then
      UInt64.ofNat (natBitOr 64 (drainBuf m buf spAddr).toNat 0)
    else drainBuf m buf a) = drainBuf m buf a
  rw [uint64_bitOr_zero_right]
  cases hEq : (a == spAddr) with
  | false => rfl
  | true => rw [(eq_of_beq hEq).symm]; rfl

/-- Result-live idempotent-RMW TSO drain equivalence: when `imm = 0`,
`lock orl $0, [spAddr]; mov (%sharedAddr), %dst` flushes the store buffer and
reads the exact same value at any `sharedAddr` (even `sharedAddr = spAddr`) as
`MFENCE; mov (%sharedAddr), %dst`. -/
theorem tso_idempotent_rmw_live_equiv (m : TsoMem) (buf : ThreadBuf)
    (spAddr sharedAddr : UInt64) :
    let live := execLockOrStackProbeLiveOp m buf spAddr sharedAddr 0
    let fence := execMfenceOp m buf
    live.1.2 = [] ∧
    live.2 = readTsoMem fence.1 fence.2 sharedAddr := by
  refine ⟨rfl, ?_⟩
  dsimp only [execLockOrStackProbeLiveOp, readTsoMem, latestBufVal?, List.foldl]
  exact (tso_idempotent_rmw_dead_equiv m buf spAddr sharedAddr).2

/-- Modulo-`2^64` signed displacement addition `base + disp` without
`HAdd`/`HSub` on `UInt64` or unary negation. -/
def addDispU64 (base : UInt64) : Int → UInt64
  | .ofNat n => UInt64.ofNat (base.toNat + n)
  | .negSucc k =>
    let off := Nat.mod (k + 1) 0x10000000000000000
    UInt64.ofNat (base.toNat + (0x10000000000000000 - off))

/-- Extract the `(disp, imm)` pair of a decoded `lock orl $imm, disp(%rsp)`
instruction (no segment override, base `%rsp`, no index, 64-bit addressing). -/
def decodedLockOrStackProbe? (ins : AtomicX86Insn) : Option (Int × Int) :=
  match ins with
  | .baseline (.aluRmImm .s32 true .or
      (.mem (.gpr none false (some .rsp) none disp)) imm) =>
    some (disp, imm)
  | _ => none

/-- Execute a decoded zero-immediate `lock orl $0, disp(%rsp)` stack-probe
barrier in the word-addressed `TsoMem` (`UInt64 → UInt64`) model, deriving the
effective target address `addDispU64 rsp disp` from the decoded `MemAddr`
displacement and applying `execLockOrStackProbeDeadOp` (`natBitOr 64` with `0`,
which is a no-op on both the low 32 bits and full 64-bit word). -/
def execDecodedLockOrZeroOp (ins : AtomicX86Insn) (m : TsoMem)
    (buf : ThreadBuf) (rsp : UInt64) : Option (TsoMem × ThreadBuf) :=
  match decodedLockOrStackProbe? ins with
  | some (disp, imm) =>
    if imm == 0 then
      some (execLockOrStackProbeDeadOp m buf (addDispU64 rsp disp) 0)
    else none
  | none => none

/-- Decode bytes via `decodeOneWithAtomics` and execute a decoded zero-immediate
`lock orl $0, disp(%rsp)` stack-probe barrier at `addDispU64 rsp disp`. -/
def execDecodedBytesLockOrZeroOp (cfg : DecodeConfig)
    (relocs : List PcRelReloc) (pos : Nat) (bs : List UInt8)
    (m : TsoMem) (buf : ThreadBuf) (rsp : UInt64) :
    Option (TsoMem × ThreadBuf) :=
  match decodeOneWithAtomics cfg relocs pos bs with
  | some (ins, _) => execDecodedLockOrZeroOp ins m buf rsp
  | none => none

theorem lock_orl_stack_probe_decoded_serializing :
    (match decodeOneWithAtomics { requireRelocForRip := false } [] 0
        [0xF0, 0x83, 0x4C, 0x24, 0xC0, 0x00] with
     | some (ins, len) =>
       Nat.beq len 6 && ins.isLockOrStackProbe && ins.isTsoSerializing &&
       (match decodedLockOrStackProbe? ins with
        | some (disp, imm) => (disp == Int.negSucc 63) && (imm == 0)
        | none => false)
     | none => false) = true := rfl

/-- Decoder-to-operational drain equivalence: any byte stream `bs` decoding via
`decodeOneWithAtomics` to `lock orl $0, disp(%rsp)` executes via
`execDecodedBytesLockOrZeroOp` at `addDispU64 rsp disp` to an empty store
buffer agreeing with `execMfenceOp` at every word address `a : UInt64` in the
word-level `TsoMem` model. -/
theorem decoded_lock_orl_zero_equiv_mfence
    {cfg : DecodeConfig} {relocs : List PcRelReloc} {pos len : Nat}
    {bs : List UInt8} {ins : AtomicX86Insn} {disp : Int}
    (hDec : decodeOneWithAtomics cfg relocs pos bs = some (ins, len))
    (hProbe : decodedLockOrStackProbe? ins = some (disp, 0))
    (m : TsoMem) (buf : ThreadBuf) (rsp : UInt64) :
    ∃ st',
      execDecodedBytesLockOrZeroOp cfg relocs pos bs m buf rsp = some st' ∧
      st'.2 = [] ∧
      ∀ a : UInt64, st'.1 a = (execMfenceOp m buf).1 a := by
  refine ⟨execLockOrStackProbeDeadOp m buf (addDispU64 rsp disp) 0,
    ?_, rfl, ?_⟩
  · dsimp only [execDecodedBytesLockOrZeroOp, execDecodedLockOrZeroOp]
    rw [hDec]
    dsimp only []
    rw [hProbe]
    rfl
  · intro a
    exact (tso_idempotent_rmw_dead_equiv m buf (addDispU64 rsp disp) a).2

/-- Concrete byte-stream composition: decoding `lock orl $0, -64(%rsp)`
(`F0 83 4C 24 C0 00`) and executing it via `execDecodedBytesLockOrZeroOp` at
`addDispU64 rsp (-64)` drains the store buffer and agrees with
`execMfenceOp` at every address `a : UInt64`. -/
theorem decoded_lock_orl_bytes_equiv_mfence
    (m : TsoMem) (buf : ThreadBuf) (rsp : UInt64) :
    ∃ ins len st',
      decodeOneWithAtomics { requireRelocForRip := false } [] 0
        [0xF0, 0x83, 0x4C, 0x24, 0xC0, 0x00] = some (ins, len) ∧
      len = 6 ∧ ins.isLockOrStackProbe = true ∧
      ins.isTsoSerializing = true ∧
      decodedLockOrStackProbe? ins = some (Int.negSucc 63, 0) ∧
      execDecodedBytesLockOrZeroOp { requireRelocForRip := false } [] 0
        [0xF0, 0x83, 0x4C, 0x24, 0xC0, 0x00] m buf rsp = some st' ∧
      st'.2 = [] ∧
      ∀ a : UInt64, st'.1 a = (execMfenceOp m buf).1 a := by
  refine ⟨_, 6,
    execLockOrStackProbeDeadOp m buf (addDispU64 rsp (Int.negSucc 63)) 0,
    rfl, rfl, rfl, rfl, rfl, rfl, rfl, ?_⟩
  intro a
  exact (tso_idempotent_rmw_dead_equiv m buf
    (addDispU64 rsp (Int.negSucc 63)) a).2

/-! ## 6. Conditional TSO-to-RC11-MCA Bridge: `ConsistentX86Tso → ScConsistentMca` -/

/-- Any `po`-ordered pair spanning an `MFENCE` or `lockedRmw` event
(`TsoImplied`) is directly in `TsoGhb` (without extra hypotheses). -/
theorem tsoImplied_fence_enclosing_in_ghb (T : TsoExec) {a b : EventId}
    (hPo : T.po a b)
    (hMid : ∃ f, T.po a f ∧ TsoHasKind T f tsoIsBarrierOrLocked ∧ T.po f b) :
    TsoGhb T a b :=
  Or.inr (Or.inl ⟨hPo, Or.inr (Or.inr hMid)⟩)

/-- Any `po` edge starting at an `MFENCE` or `lockedRmw` event is directly in
`TsoGhb`. -/
theorem tsoImplied_barrier_left_in_ghb (T : TsoExec) {a b : EventId}
    (hPo : T.po a b) (ha : TsoHasKind T a tsoIsBarrierOrLocked) :
    TsoGhb T a b :=
  Or.inr (Or.inl ⟨hPo, Or.inl ha⟩)

/-- Any `po` edge ending at an `MFENCE` or `lockedRmw` event is directly in
`TsoGhb`. -/
theorem tsoImplied_barrier_right_in_ghb (T : TsoExec) {a b : EventId}
    (hPo : T.po a b) (hb : TsoHasKind T b tsoIsBarrierOrLocked) :
    TsoGhb T a b :=
  Or.inr (Or.inl ⟨hPo, Or.inr (Or.inl hb)⟩)

/-- Assumed target-lowering bridge witnesses under which an
`Rc11Mca.ExecutionGraph` `G` realized by an `x86-TSO` execution `T` embeds
`PscBase`, `PscFence`, `FrEdge`, and `RfExt` into `T`. Note that deriving
`pscBaseToGhb` and `pscFenceToGhb` from a specific compiler mapping (for
instance, lowering SC accesses/fences via `TsoImplied`) requires establishing
these embedding hypotheses for that mapping. -/
structure TsoScLowering (G : ExecutionGraph) (T : TsoExec) : Prop where
  pscBaseToGhb : ∀ a b, PscBase G a b → RelTransGen (TsoGhb T) a b
  pscFenceToGhb : ∀ a b, PscFence G a b → RelTransGen (TsoGhb T) a b
  frSame : ∀ a b, FrEdge G a b → TsoFr T a b
  rfeSame : ∀ a b, RfExt G a b → TsoRfe T a b

/-- Helper: flattening `RelTransGen (RelTransGen r)` structurally via the
outer induction directly on the inner `RelTransGen`. -/
private theorem tc_of_tc {α : Type} {r : Rel α} {x y z : α}
    (hxy : RelTransGen r x y) (hyz : RelTransGen r y z) :
    RelTransGen r x z :=
  match hyz with
  | .single h => .tail hxy h
  | .tail hyu h => .tail (tc_of_tc hxy hyu) h

theorem relTransGen_flatten {α : Type} {r : Rel α} {x y : α}
    (h : RelTransGen (RelTransGen r) x y) : RelTransGen r x y := by
  induction h with
  | single h1 => exact h1
  | tail _ hStep ih => exact tc_of_tc ih hStep

/-- Conditional TSO-to-RC11-MCA containment: assuming `ConsistentX86Tso T`
and the `TsoScLowering G T` embedding hypotheses (`PscBase`,
`PscFence ⊆ TsoGhb⁺`, `FrEdge ⊆ TsoFr`, `RfExt ⊆ TsoRfe`), `G` satisfies
`ScConsistentMca` (`Rc11Mca`). -/
theorem scConsistentMca_of_tso_embedding {G : ExecutionGraph} {T : TsoExec}
    (hTso : ConsistentX86Tso T) (hLow : TsoScLowering G T) :
    ScConsistentMca G := by
  have hStepSub : ∀ a b,
      relUnion (relUnion (PscBase G) (PscFence G)) (McaScReadVis G) a b →
      RelTransGen (TsoGhb T) a b := by
    intro a b hE
    cases hE with
    | inl hPF =>
      cases hPF with
      | inl hPB => exact hLow.pscBaseToGhb a b hPB
      | inr hPFen => exact hLow.pscFenceToGhb a b hPFen
    | inr hMca =>
      cases hMca.2.2 with
      | intro w hPair =>
        have e1 : TsoGhb T a w :=
          Or.inr (Or.inr (Or.inr (Or.inr (hLow.frSame a w hPair.1))))
        have e2 : TsoGhb T w b :=
          Or.inr (Or.inr (Or.inl (hLow.rfeSame w b hPair.2)))
        exact .tail (.single e1) e2
  intro x hx
  exact hTso.2 x (relTransGen_flatten (relTransGen_sub hStepSub hx))

end Anneal.WmmIsa.X86Tso

end
