-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import Init.NotationExtra
import Trusted.Correspondence.Rc11Declarative

namespace Anneal.MirCorrespondence.Rc11DeclarativeCanaries

open Trusted.Correspondence.Rc11Declarative

/-!
# Pass-2 RC11 Declarative Litmus Canaries
(`Anneal.MirCorrespondence.Rc11DeclarativeCanaries`)

Kernel-checked positive and negative litmus witnesses validating
`Trusted.Correspondence.Rc11Declarative` (0 `sorry`, constructive axioms
`⊆ [propext]`, Pass-2 allowlisted tactics only):

1. **MP (Message Passing):** Release/Acquire forbids weak
   `r_flag = 1, r_data = 0` (`∀ mo sc, ¬ Rc11Consistent`) and admits strong
   `r_data = 42` with `DataRaceFree`; Relaxed/Relaxed admits
   `r_flag = 1, r_data = 0` and exhibits a concrete non-atomic `DataRace`
   (`¬ DataRaceFree`).
2. **SB (Store Buffering):** Relaxed admits `r1 = 0, r2 = 0` (`Rc11Consistent`
   and `DataRaceFree`); SeqCst and Relaxed + `fence(SeqCst)` forbid
   `r1 = 0, r2 = 0` via `psc` (`pscBase` and `pscF`) acyclicity.
3. **LB (Load Buffering — No-Thin-Air):** Relaxed `r1 = 1, r2 = 1` is forbidden
   for all `(mo, sc)` by RC11 `NoThinAir` (`acyclic (po ∪ rf)`).
4. **IRIW (Independent Reads of Independent Writes):** Acq/Rel admits
   `r1 = 1, r2 = 0, r3 = 1, r4 = 0`; SeqCst forbids it for all `(mo, sc)` via
   `pscBase` acyclicity.
5. **RMW Release Sequence (`P0982R1`):** Release write -> Relaxed RMW ->
   Acquire load establishes `rs`, `sw`, and `hb`, forbids stale payload reads,
   and admits fresh DRF execution; a non-RMW Relaxed write (whether from
   another thread or from the same thread) breaks `rs`, `sw`, and `hb`,
   admitting stale reads with a `DataRace`.
6. **Atomicity (`rmw ∩ (rb ; mo) = ∅`):** Two concurrent RMWs reading from the
   same initial write cannot both succeed (`∀ mo sc, ¬ Rc11Consistent`);
   chained RMWs (`init -> rmw1 -> rmw2`) are `Rc11Consistent` and
   `DataRaceFree`.
7. **Futex Synchronization:** Matched `futexWake -> futexWait` (`futexSw`)
   establishes `sw` and `hb`, admits DRF publication, and forbids stale reads;
   spurious wakeup (`futexSw = Rel.empty`) does not establish `hb` and exhibits
   a `DataRace`.
-/

/-! ## Section 1: Self-Contained Constructive & Finite-Graph Helpers -/

private theorem nat_beq_refl : ∀ n : Nat, Nat.beq n n = true
  | 0 => rfl
  | n + 1 => nat_beq_refl n

private theorem nat_eq_of_beq : ∀ {a b : Nat}, Nat.beq a b = true → a = b
  | 0, 0, _ => rfl
  | 0, _ + 1, h => Bool.noConfusion h
  | _ + 1, 0, h => Bool.noConfusion h
  | _ + 1, _ + 1, h => congrArg Nat.succ (nat_eq_of_beq h)

private theorem nat_ne_of_beq_false {a b : Nat} (h : Nat.beq a b = false) :
    a ≠ b := by
  intro heq
  subst heq
  rw [nat_beq_refl a] at h
  exact Bool.noConfusion h

private theorem nat_le_of_ble : ∀ {a b : Nat}, Nat.ble a b = true → a ≤ b
  | 0, _, _ => Nat.zero_le _
  | _ + 1, 0, h => Bool.noConfusion h
  | _ + 1, _ + 1, h => Nat.succ_le_succ (nat_le_of_ble h)

private theorem nat_lt_of_blt {a b : Nat} (h : Nat.blt a b = true) : a < b :=
  nat_le_of_ble h

private theorem bool_and_left {a b : Bool} (h : (a && b) = true) : a = true := by
  cases a with
  | true => rfl
  | false => exact Bool.noConfusion h

private theorem bool_and_right {a b : Bool} (h : (a && b) = true) : b = true := by
  cases a with
  | true => exact h
  | false => exact Bool.noConfusion h

private theorem bool_and_intro {a b : Bool} (ha : a = true) (hb : b = true) :
    (a && b) = true := by
  rw [ha, hb]; rfl

private theorem bool_or_elim {a b : Bool} (h : (a || b) = true) :
    a = true ∨ b = true := by
  cases a with
  | true => exact Or.inl rfl
  | false => exact Or.inr h

private theorem bool_not_true_elim {a : Bool} (h : (!a) = true) : a = false := by
  cases a with
  | true => exact Bool.noConfusion h
  | false => rfl

private theorem bool_not_false_intro {a : Bool} (h : a = false) : (!a) = true := by
  rw [h]; rfl

/-- Pure boolean implication (`c → t`) without `Decidable` `ite` overhead. -/
private def bimpl (c t : Bool) : Bool := !c || t

private theorem bimpl_elim {c t : Bool} (h : bimpl c t = true)
    (hc : c = true) : t = true := by
  dsimp only [bimpl] at h
  rw [hc] at h
  exact h

private theorem findEventInList_nil {e : EventId} {ev : Event}
    (h : findEventInList [] e = some ev) : False := by
  cases h

private theorem findEventInList_cons {hd : Event} {tl : List Event}
    {e : EventId} {ev : Event}
    (h : findEventInList (hd :: tl) e = some ev) :
    (e = hd.id ∧ ev = hd) ∨ (e ≠ hd.id ∧ findEventInList tl e = some ev) := by
  dsimp only [findEventInList, List.foldr] at h
  cases hbeq : Nat.beq hd.id e with
  | true =>
    rw [hbeq] at h
    injection h with hev
    exact Or.inl ⟨(nat_eq_of_beq hbeq).symm, hev.symm⟩
  | false =>
    rw [hbeq] at h
    have hne : hd.id ≠ e := nat_ne_of_beq_false hbeq
    exact Or.inr ⟨fun he => hne he.symm, h⟩

private def optNatEqSome (o1 o2 : Option Nat) : Bool :=
  match o1, o2 with
  | some a, some b => Nat.beq a b
  | none, _ => false
  | some _, none => false

private def listAll {α : Type} (p : α → Bool) (xs : List α) : Bool :=
  List.foldr (fun x ih => p x && ih) true xs

private def listAny {α : Type} (p : α → Bool) (xs : List α) : Bool :=
  List.foldr (fun x ih => p x || ih) false xs

private def pairIn (ps : List (EventId × EventId)) (a b : EventId) : Bool :=
  listAny (fun p => Nat.beq p.1 a && Nat.beq p.2 b) ps

private def relOfPairs (ps : List (EventId × EventId)) : Rel EventId :=
  fun a b => pairIn ps a b = true

private theorem listAll_mem_pair {ps : List (EventId × EventId)}
    {p : EventId × EventId → Bool} (hall : listAll p ps = true)
    {a b : EventId} (hin : pairIn ps a b = true) : p (a, b) = true := by
  induction ps with
  | nil => exact Bool.noConfusion hin
  | cons hd tl ih =>
    dsimp only [listAll] at hall
    dsimp only [pairIn, listAny] at hin
    cases bool_or_elim hin with
    | inl heq =>
      have h1 : hd.1 = a := nat_eq_of_beq (bool_and_left heq)
      have h2 : hd.2 = b := nat_eq_of_beq (bool_and_right heq)
      have hhd : p hd = true := bool_and_left hall
      cases hd with
      | mk x y =>
        dsimp only at h1 h2
        subst h1; subst h2
        exact hhd
    | inr hrest =>
      exact ih (bool_and_right hall) hrest

private theorem listAll_findEvent {es : List Event} {p : Event → Bool}
    (hall : listAll p es = true) {e : EventId} {ev : Event}
    (hfind : findEventInList es e = some ev) : p ev = true := by
  induction es with
  | nil => exact False.elim (findEventInList_nil hfind)
  | cons hd tl ih =>
    dsimp only [listAll] at hall
    cases findEventInList_cons hfind with
    | inl h0 =>
      rw [h0.2]
      exact bool_and_left hall
    | inr hrest =>
      exact ih (bool_and_right hall) hrest.2

private theorem tc_rank_lt {α : Type} {r : Rel α} (rank : α → Nat)
    (hstep : ∀ x y, r x y → rank x < rank y) {a b : α}
    (h : Rel.tc r a b) : rank a < rank b := by
  induction h with
  | single hab => exact hstep _ _ hab
  | step hab _ ih => exact Nat.lt_trans (hstep _ _ hab) ih

private theorem acyclic_of_rank {α : Type} {r : Rel α} (rank : α → Nat)
    (hstep : ∀ x y, r x y → rank x < rank y) : Rel.acyclic r := by
  intro a haa
  exact Nat.lt_irrefl (rank a) (tc_rank_lt rank hstep haa)

private theorem sameLoc_symm {g : ExecGraph} {a b : EventId}
    (h : sameLoc g a b) : sameLoc g b a := by
  cases h with
  | intro ev1 h =>
    cases h with
    | intro ev2 h =>
      cases h with
      | intro l h =>
        exact ⟨ev2, ev1, l, h.2.1, h.1, h.2.2.2, h.2.2.1⟩

private theorem sameLoc_trans {g : ExecGraph} {a b c : EventId}
    (h1 : sameLoc g a b) (h2 : sameLoc g b c) : sameLoc g a c := by
  cases h1 with
  | intro ev1 h1 =>
    cases h1 with
    | intro ev2 h1 =>
      cases h1 with
      | intro l1 h1 =>
        cases h2 with
        | intro ev2' h2 =>
          cases h2 with
          | intro ev3 h2 =>
            cases h2 with
            | intro l2 h2 =>
              have h1b := h1.2.1
              have h2b := h2.1
              rw [h1b] at h2b
              injection h2b with hev
              subst hev
              have hl1 := h1.2.2.2
              have hl2 := h2.2.2.1
              rw [hl1] at hl2
              injection hl2 with hl
              subst hl
              exact ⟨ev1, ev3, l1, h1.1, h2.2.1, h1.2.2.1, h2.2.2.2⟩

private theorem rf_sameLoc {g : ExecGraph} (wf : WellFormedExec g)
    {a b : EventId} (h : g.rf a b) : sameLoc g a b := by
  cases wf.rfValid a b h with
  | intro evW h =>
    cases h with
    | intro evR h =>
      cases h with
      | intro l h =>
        cases h with
        | intro v h =>
          exact ⟨evW, evR, l, h.1, h.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1⟩

private theorem rb_sameLoc {g : ExecGraph} (wf : WellFormedExec g)
    {a b : EventId} (h : rb g a b) : sameLoc g a b := by
  cases h with
  | intro w h =>
    exact sameLoc_trans (sameLoc_symm (rf_sameLoc wf h.1))
      (wf.moValid w b h.2.1).2.2

private theorem eco_sameLoc {g : ExecGraph} (wf : WellFormedExec g)
    {a b : EventId} (h : eco g a b) : sameLoc g a b := by
  induction h with
  | single hstep =>
    cases hstep with
    | inl hrf => exact rf_sameLoc wf hrf
    | inr hrest =>
      cases hrest with
      | inl hmo => exact (wf.moValid _ _ hmo).2.2
      | inr hrb => exact rb_sameLoc wf hrb
  | @step x y z hstep _ ih =>
    have hsl : sameLoc g x y := by
      cases hstep with
      | inl hrf => exact rf_sameLoc wf hrf
      | inr hrest =>
        cases hrest with
        | inl hmo => exact (wf.moValid x y hmo).2.2
        | inr hrb => exact rb_sameLoc wf hrb
    exact sameLoc_trans hsl ih

private theorem coherence_of_ranks {g : ExecGraph} (wf : WellFormedExec g)
    (hbRank ecoRank : EventId → Nat)
    (h_hb_step : ∀ a b, Rel.union g.po (sw g) a b → hbRank a < hbRank b)
    (h_eco_step : ∀ a b,
      Rel.union g.rf (Rel.union g.mo (rb g)) a b → ecoRank a < ecoRank b)
    (h_hbLoc_eco : ∀ a b, hb g a b → sameLoc g a b → ecoRank a < ecoRank b) :
    Coherence g := by
  constructor
  · intro a hcomp
    cases hcomp with
    | intro b hpair =>
      cases hpair with
      | intro hhb hrc =>
        cases hrc with
        | inl heq =>
          subst heq
          exact Nat.lt_irrefl (hbRank b) (tc_rank_lt hbRank h_hb_step hhb)
        | inr heco =>
          have hsl : sameLoc g a b := sameLoc_symm (eco_sameLoc wf heco)
          have hlt1 : ecoRank a < ecoRank b := h_hbLoc_eco a b hhb hsl
          have hlt2 : ecoRank b < ecoRank a :=
            tc_rank_lt ecoRank h_eco_step heco
          exact Nat.lt_irrefl (ecoRank a) (Nat.lt_trans hlt1 hlt2)
  · exact acyclic_of_rank ecoRank h_eco_step

private theorem scConsistent_of_no_sc {g : ExecGraph}
    (hno : ∀ a, ¬ isSeqCst g a) : ScConsistent g := by
  have hpsc_empty : ∀ a b, ¬ psc g a b := by
    intro a b hpsc
    cases hpsc with
    | inl hbase =>
      cases hbase with
      | intro x hbase =>
        cases hbase with
        | intro hleft _ =>
          cases hleft with
          | inl hsc => exact hno a hsc.1
          | inr hscf => exact hno a hscf.1.2
    | inr hf =>
      exact hno a hf.1.2
  constructor
  · intro a htc
    cases htc with
    | single h => exact hpsc_empty a a h
    | step h _ => exact hpsc_empty _ _ h
  · intro a b h
    exact False.elim (hpsc_empty a b h)

private theorem atomicity_of_no_rmw {g : ExecGraph}
    (hno : ∀ a, ¬ isRmw g a) : Atomicity g := by
  intro a b h
  exact hno a h.1.1

private theorem findEvent_id_eq {es : List Event} {e : EventId} {ev : Event}
    (h : findEventInList es e = some ev) : ev.id = e := by
  induction es with
  | nil => exact False.elim (findEventInList_nil h)
  | cons hd tl ih =>
    cases findEventInList_cons h with
    | inl h0 => rw [h0.2, h0.1]
    | inr hrest => exact ih hrest.2

/-- Computable boolean well-formedness checker for concrete finite execution
graphs with pair-list relations (`relOfPairs`). Every check is kernel-verified
by `wfExec_of_boolCheck`. -/
private noncomputable def checkDistinctIds (es : List Event) : Bool :=
  List.rec true (fun ev rest ih => !idInEvents ev.id rest && ih) es

private def checkEventsValid (es : List Event) : Bool :=
  List.foldr
    (fun ev ih =>
      ev.label.validOrdering &&
      (match ev.label.isInit, ev.tid with
       | true, none => true
       | false, some _ => true
       | true, some _ => false
       | false, none => false) &&
      ih)
    true es

private def evIsSeqCst (ev : Event) : Bool :=
  match ev.label.ordering? with
  | some ord => ord.isSeqCst
  | none => false

private def evIsNonAtomic (ev : Event) : Bool :=
  match ev.label.ordering? with
  | some ord => ord.isNonAtomic
  | none => false

private def evIsRelease (ev : Event) : Bool :=
  match ev.label.ordering? with
  | some ord => ord.isRelease
  | none => false

private def evIsAcquire (ev : Event) : Bool :=
  match ev.label.ordering? with
  | some ord => ord.isAcquire
  | none => false

private def futexWakeOf : EventLabel → Option (Location × Nat)
  | .init _ _ => none
  | .read _ _ _ => none
  | .write _ _ _ => none
  | .rmw _ _ _ _ => none
  | .fence _ => none
  | .futexWait _ _ _ => none
  | .futexWake l cnt => some (l, cnt)

private def futexWaitOf : EventLabel → Option (Location × Val × Val)
  | .init _ _ => none
  | .read _ _ _ => none
  | .write _ _ _ => none
  | .rmw _ _ _ _ => none
  | .fence _ => none
  | .futexWait l exp obs => some (l, exp, obs)
  | .futexWake _ _ => none

private def checkFutexSwEdge (es : List Event) (a b : EventId) : Bool :=
  match findEventInList es a with
  | none => false
  | some evA =>
    match findEventInList es b with
    | none => false
    | some evB =>
      match futexWakeOf evA.label with
      | none => false
      | some (l1, cnt) =>
        match futexWaitOf evB.label with
        | none => false
        | some (l2, exp, obs) =>
          Nat.beq l1 l2 && Nat.blt 0 cnt && Nat.beq exp obs

private noncomputable def checkWfExec (es : List Event)
    (poPs rfPs moPs scPs fswPs : List (EventId × EventId)) : Bool :=
  let uniqueInitOk :=
    listAll (fun e1 =>
      listAll (fun e2 =>
        bimpl (e1.label.isInit && e2.label.isInit &&
               optNatEqSome e1.label.loc? e2.label.loc?)
          (Nat.beq e1.id e2.id)) es) es
  let poInEvOk :=
    listAll (fun p =>
      match findEventInList es p.1, findEventInList es p.2 with
      | some e1, some e2 => optNatEqSome e1.tid e2.tid
      | _, _ => false) poPs
  let poIrreflOk := listAll (fun p => !Nat.beq p.1 p.2) poPs
  let poTransOk :=
    listAll (fun p1 =>
      listAll (fun p2 =>
        bimpl (Nat.beq p1.2 p2.1) (pairIn poPs p1.1 p2.2)) poPs) poPs
  let poTotalOk :=
    listAll (fun e1 =>
      listAll (fun e2 =>
        bimpl (optNatEqSome e1.tid e2.tid && !Nat.beq e1.id e2.id)
          (pairIn poPs e1.id e2.id || pairIn poPs e2.id e1.id)) es) es
  let rfValidOk :=
    listAll (fun p =>
      match findEventInList es p.1, findEventInList es p.2 with
      | some ew, some er =>
        ew.label.isWrite && er.label.isRead &&
        optNatEqSome ew.label.loc? er.label.loc? &&
        optNatEqSome ew.label.writeVal? er.label.readVal?
      | _, _ => false) rfPs
  let rfUniqueOk :=
    listAll (fun p1 =>
      listAll (fun p2 =>
        bimpl (Nat.beq p1.2 p2.2) (Nat.beq p1.1 p2.1)) rfPs) rfPs
  let rfTotalOk :=
    listAll (fun er =>
      bimpl er.label.isRead (listAny (fun p => Nat.beq p.2 er.id) rfPs)) es
  let moValidOk :=
    listAll (fun p =>
      match findEventInList es p.1, findEventInList es p.2 with
      | some e1, some e2 =>
        e1.label.isWrite && e2.label.isWrite &&
        optNatEqSome e1.label.loc? e2.label.loc?
      | _, _ => false) moPs
  let moIrreflOk := listAll (fun p => !Nat.beq p.1 p.2) moPs
  let moTransOk :=
    listAll (fun p1 =>
      listAll (fun p2 =>
        bimpl (Nat.beq p1.2 p2.1) (pairIn moPs p1.1 p2.2)) moPs) moPs
  let moTotalOk :=
    listAll (fun e1 =>
      listAll (fun e2 =>
        bimpl (e1.label.isWrite && e2.label.isWrite &&
               optNatEqSome e1.label.loc? e2.label.loc? && !Nat.beq e1.id e2.id)
          (pairIn moPs e1.id e2.id || pairIn moPs e2.id e1.id)) es) es
  let moInitOk :=
    listAll (fun ei =>
      listAll (fun ew =>
        bimpl (ei.label.isInit && ew.label.isWrite && !ew.label.isInit &&
               optNatEqSome ei.label.loc? ew.label.loc?)
          (pairIn moPs ei.id ew.id)) es) es
  let scValidOk :=
    listAll (fun p =>
      match findEventInList es p.1, findEventInList es p.2 with
      | some e1, some e2 => evIsSeqCst e1 && evIsSeqCst e2
      | _, _ => false) scPs
  let scIrreflOk := listAll (fun p => !Nat.beq p.1 p.2) scPs
  let scTransOk :=
    listAll (fun p1 =>
      listAll (fun p2 =>
        bimpl (Nat.beq p1.2 p2.1) (pairIn scPs p1.1 p2.2)) scPs) scPs
  let scTotalOk :=
    listAll (fun e1 =>
      listAll (fun e2 =>
        bimpl (evIsSeqCst e1 && evIsSeqCst e2 && !Nat.beq e1.id e2.id)
          (pairIn scPs e1.id e2.id || pairIn scPs e2.id e1.id)) es) es
  let fswOk := listAll (fun p => checkFutexSwEdge es p.1 p.2) fswPs
  checkDistinctIds es && checkEventsValid es && uniqueInitOk &&
  poInEvOk && poIrreflOk && poTransOk && poTotalOk &&
  rfValidOk && rfUniqueOk && rfTotalOk &&
  moValidOk && moIrreflOk && moTransOk && moTotalOk && moInitOk &&
  scValidOk && scIrreflOk && scTransOk && scTotalOk && fswOk

private theorem distinctIds_of_bool : ∀ {es : List Event},
    checkDistinctIds es = true → distinctEventIds es
  | [], _ => trivial
  | _ :: _, h =>
    ⟨bool_not_true_elim (bool_and_left h), distinctIds_of_bool (bool_and_right h)⟩

private theorem eventsValid_of_bool : ∀ {es : List Event},
    checkEventsValid es = true → allEventsValid es
  | [], _ => trivial
  | ev :: _, h => by
    have h1 := bool_and_left h
    have h2 := bool_and_right h
    have hv := bool_and_left h1
    have hi := bool_and_right h1
    refine ⟨hv, ?_, eventsValid_of_bool h2⟩
    cases hinit : ev.label.isInit with
    | true =>
      cases htid : ev.tid with
      | none => exact ⟨fun _ => rfl, fun _ => rfl⟩
      | some _ => rw [hinit, htid] at hi; exact Bool.noConfusion hi
    | false =>
      cases htid : ev.tid with
      | none => rw [hinit, htid] at hi; exact Bool.noConfusion hi
      | some _ =>
        exact ⟨fun h => Bool.noConfusion h, fun h => by cases h⟩

private theorem listAny_pair_exists {ps : List (EventId × EventId)}
    {r : EventId} (h : listAny (fun p => Nat.beq p.2 r) ps = true) :
    ∃ w, pairIn ps w r = true := by
  induction ps with
  | nil => exact Bool.noConfusion h
  | cons hd tl ih =>
    dsimp only [listAny] at h
    cases bool_or_elim h with
    | inl hhd =>
      refine ⟨hd.1, ?_⟩
      dsimp only [pairIn, listAny, List.foldr]
      rw [nat_beq_refl hd.1, hhd]
      rfl
    | inr htl =>
      cases ih htl with
      | intro w hw =>
        refine ⟨w, ?_⟩
        dsimp only [pairIn, listAny] at hw
        dsimp only [pairIn, listAny, List.foldr]
        rw [hw]
        cases (Nat.beq hd.1 w && Nat.beq hd.2 r) <;> rfl

private theorem optNatEqSome_elim {o1 o2 : Option Nat}
    (h : optNatEqSome o1 o2 = true) :
    ∃ v, o1 = some v ∧ o2 = some v := by
  cases o1 with
  | none => exact Bool.noConfusion h
  | some a =>
    cases o2 with
    | none => exact Bool.noConfusion h
    | some b =>
      have hab : a = b := nat_eq_of_beq h
      subst hab
      exact ⟨a, rfl, rfl⟩

private theorem optNatEqSome_of_eq {v : Nat} :
    optNatEqSome (some v) (some v) = true :=
  nat_beq_refl v

private theorem bool_ne_of_not_eq {a b : Nat} (h : a ≠ b) :
    (!Nat.beq a b) = true := by
  cases hb : Nat.beq a b with
  | false => rfl
  | true => exact False.elim (h (nat_eq_of_beq hb))

private theorem wfExec_of_boolCheck (es : List Event)
    (poPs rfPs moPs scPs fswPs : List (EventId × EventId))
    (hok : checkWfExec es poPs rfPs moPs scPs fswPs = true) :
    WellFormedExec {
      events := es
      po := relOfPairs poPs
      rf := relOfPairs rfPs
      mo := relOfPairs moPs
      sc := relOfPairs scPs
      futexSw := relOfPairs fswPs
    } := by
  dsimp only [checkWfExec] at hok
  have hfswOk := bool_and_right hok; have hok := bool_and_left hok
  have hscTotalOk := bool_and_right hok; have hok := bool_and_left hok
  have hscTransOk := bool_and_right hok; have hok := bool_and_left hok
  have hscIrreflOk := bool_and_right hok; have hok := bool_and_left hok
  have hscValidOk := bool_and_right hok; have hok := bool_and_left hok
  have hmoInitOk := bool_and_right hok; have hok := bool_and_left hok
  have hmoTotalOk := bool_and_right hok; have hok := bool_and_left hok
  have hmoTransOk := bool_and_right hok; have hok := bool_and_left hok
  have hmoIrreflOk := bool_and_right hok; have hok := bool_and_left hok
  have hmoValidOk := bool_and_right hok; have hok := bool_and_left hok
  have hrfTotalOk := bool_and_right hok; have hok := bool_and_left hok
  have hrfUniqueOk := bool_and_right hok; have hok := bool_and_left hok
  have hrfValidOk := bool_and_right hok; have hok := bool_and_left hok
  have hpoTotalOk := bool_and_right hok; have hok := bool_and_left hok
  have hpoTransOk := bool_and_right hok; have hok := bool_and_left hok
  have hpoIrreflOk := bool_and_right hok; have hok := bool_and_left hok
  have hpoInEvOk := bool_and_right hok; have hok := bool_and_left hok
  have huniqueInitOk := bool_and_right hok; have hok := bool_and_left hok
  have heventsValidOk := bool_and_right hok
  have hdistinctOk := bool_and_left hok
  constructor
  · exact distinctIds_of_bool hdistinctOk
  · exact eventsValid_of_bool heventsValidOk
  · -- uniqueInit
    intro e1 e2 hi1 hi2 hsl
    cases hi1 with
    | intro ev1 h1 =>
      cases hi2 with
      | intro ev2 h2 =>
        cases hsl with
        | intro ev1' hsl =>
          cases hsl with
          | intro ev2' hsl =>
            cases hsl with
            | intro l hsl =>
              have hs1 := hsl.1; rw [h1.1] at hs1; injection hs1 with q1; subst q1
              have hs2 := hsl.2.1; rw [h2.1] at hs2; injection hs2 with q2; subst q2
              have hchk := listAll_findEvent (listAll_findEvent huniqueInitOk h1.1) h2.1
              have hcond : (ev1.label.isInit && ev2.label.isInit &&
                  optNatEqSome ev1.label.loc? ev2.label.loc?) = true := by
                rw [h1.2, h2.2, hsl.2.2.1, hsl.2.2.2, optNatEqSome_of_eq]; rfl
              have heq := nat_eq_of_beq (bimpl_elim hchk hcond)
              rw [← findEvent_id_eq h1.1, ← findEvent_id_eq h2.1]
              exact heq
  · -- poInEvents
    intro a b hpo
    have hchk := listAll_mem_pair hpoInEvOk hpo
    cases ha : findEventInList es a with
    | none => rw [ha] at hchk; exact Bool.noConfusion hchk
    | some e1 =>
      cases hb : findEventInList es b with
      | none => rw [ha, hb] at hchk; exact Bool.noConfusion hchk
      | some e2 =>
        rw [ha, hb] at hchk
        cases optNatEqSome_elim hchk with
        | intro t ht => exact ⟨e1, e2, t, ha, hb, ht.1, ht.2⟩
  · -- poIrrefl
    intro a hpo
    have hchk := listAll_mem_pair hpoIrreflOk hpo
    rw [nat_beq_refl a] at hchk
    exact Bool.noConfusion hchk
  · -- poTrans
    intro a b c h1 h2
    have hchk := listAll_mem_pair (listAll_mem_pair hpoTransOk h1) h2
    exact bimpl_elim hchk (nat_beq_refl b)
  · -- poTotalPerThread
    intro a b ev1 ev2 t ha hb ht1 ht2 hne
    have hchk := listAll_findEvent (listAll_findEvent hpoTotalOk ha) hb
    have hid1 : ev1.id = a := findEvent_id_eq ha
    have hid2 : ev2.id = b := findEvent_id_eq hb
    have hcond : (optNatEqSome ev1.tid ev2.tid && !Nat.beq ev1.id ev2.id) = true := by
      rw [ht1, ht2, optNatEqSome_of_eq, hid1, hid2, bool_ne_of_not_eq hne]; rfl
    have hor := bimpl_elim hchk hcond
    rw [hid1, hid2] at hor
    exact bool_or_elim hor
  · -- rfValid
    intro w r hrf
    have hchk := listAll_mem_pair hrfValidOk hrf
    cases hw : findEventInList es w with
    | none => rw [hw] at hchk; exact Bool.noConfusion hchk
    | some ew =>
      cases hr : findEventInList es r with
      | none => rw [hw, hr] at hchk; exact Bool.noConfusion hchk
      | some er =>
        rw [hw, hr] at hchk
        have hval := bool_and_right hchk; have hchk := bool_and_left hchk
        have hloc := bool_and_right hchk; have hchk := bool_and_left hchk
        have hrd := bool_and_right hchk
        have hwr := bool_and_left hchk
        cases optNatEqSome_elim hloc with
        | intro l hl =>
          cases optNatEqSome_elim hval with
          | intro v hv =>
            exact ⟨ew, er, l, v, hw, hr, hwr, hrd, hl.1, hl.2, hv.1, hv.2⟩
  · -- rfUnique
    intro w1 w2 r h1 h2
    have hchk := listAll_mem_pair (listAll_mem_pair hrfUniqueOk h1) h2
    exact nat_eq_of_beq (bimpl_elim hchk (nat_beq_refl r))
  · -- rfTotal
    intro r hr
    cases hr with
    | intro er her =>
      have hchk := listAll_findEvent hrfTotalOk her.1
      have hany := bimpl_elim hchk her.2
      rw [findEvent_id_eq her.1] at hany
      exact listAny_pair_exists hany
  · -- moValid
    intro w1 w2 hmo
    have hchk := listAll_mem_pair hmoValidOk hmo
    cases h1 : findEventInList es w1 with
    | none => rw [h1] at hchk; exact Bool.noConfusion hchk
    | some e1 =>
      cases h2 : findEventInList es w2 with
      | none => rw [h1, h2] at hchk; exact Bool.noConfusion hchk
      | some e2 =>
        rw [h1, h2] at hchk
        have hloc := bool_and_right hchk; have hchk := bool_and_left hchk
        have hw2 := bool_and_right hchk
        have hw1 := bool_and_left hchk
        cases optNatEqSome_elim hloc with
        | intro l hl =>
          exact ⟨⟨e1, h1, hw1⟩, ⟨e2, h2, hw2⟩, ⟨e1, e2, l, h1, h2, hl.1, hl.2⟩⟩
  · -- moIrrefl
    intro a hmo
    have hchk := listAll_mem_pair hmoIrreflOk hmo
    rw [nat_beq_refl a] at hchk
    exact Bool.noConfusion hchk
  · -- moTrans
    intro a b c h1 h2
    have hchk := listAll_mem_pair (listAll_mem_pair hmoTransOk h1) h2
    exact bimpl_elim hchk (nat_beq_refl b)
  · -- moTotalPerLoc
    intro w1 w2 hw1 hw2 hsl hne
    cases hw1 with
    | intro e1 h1 =>
      cases hw2 with
      | intro e2 h2 =>
        cases hsl with
        | intro e1' hsl =>
          cases hsl with
          | intro e2' hsl =>
            cases hsl with
            | intro l hsl =>
              have hs1 := hsl.1; rw [h1.1] at hs1; injection hs1 with q1; subst q1
              have hs2 := hsl.2.1; rw [h2.1] at hs2; injection hs2 with q2; subst q2
              have hchk := listAll_findEvent (listAll_findEvent hmoTotalOk h1.1) h2.1
              have hid1 : e1.id = w1 := findEvent_id_eq h1.1
              have hid2 : e2.id = w2 := findEvent_id_eq h2.1
              have hcond : (e1.label.isWrite && e2.label.isWrite &&
                  optNatEqSome e1.label.loc? e2.label.loc? &&
                  !Nat.beq e1.id e2.id) = true := by
                rw [h1.2, h2.2, hsl.2.2.1, hsl.2.2.2, optNatEqSome_of_eq,
                  hid1, hid2, bool_ne_of_not_eq hne]; rfl
              have hor := bimpl_elim hchk hcond
              rw [hid1, hid2] at hor
              exact bool_or_elim hor
  · -- moInitMinimal
    intro i w hi hw hni hsl
    cases hi with
    | intro ei h1 =>
      cases hw with
      | intro ew h2 =>
        cases hsl with
        | intro e1' hsl =>
          cases hsl with
          | intro e2' hsl =>
            cases hsl with
            | intro l hsl =>
              have hs1 := hsl.1; rw [h1.1] at hs1; injection hs1 with q1; subst q1
              have hs2 := hsl.2.1; rw [h2.1] at hs2; injection hs2 with q2; subst q2
              have hni_b : ew.label.isInit = false := by
                cases hbi : ew.label.isInit with
                | false => rfl
                | true => exact False.elim (hni ⟨ew, h2.1, hbi⟩)
              have hchk := listAll_findEvent (listAll_findEvent hmoInitOk h1.1) h2.1
              have hcond : (ei.label.isInit && ew.label.isWrite && !ew.label.isInit &&
                  optNatEqSome ei.label.loc? ew.label.loc?) = true := by
                rw [h1.2, h2.2, hni_b, hsl.2.2.1, hsl.2.2.2, optNatEqSome_of_eq]; rfl
              have hres := bimpl_elim hchk hcond
              rw [findEvent_id_eq h1.1, findEvent_id_eq h2.1] at hres
              exact hres
  · -- scValid
    intro a b hsc
    have hchk := listAll_mem_pair hscValidOk hsc
    cases ha : findEventInList es a with
    | none => rw [ha] at hchk; exact Bool.noConfusion hchk
    | some e1 =>
      cases hb : findEventInList es b with
      | none => rw [ha, hb] at hchk; exact Bool.noConfusion hchk
      | some e2 =>
        rw [ha, hb] at hchk
        have h1 := bool_and_left hchk
        have h2 := bool_and_right hchk
        dsimp only [evIsSeqCst] at h1 h2
        cases ho1 : e1.label.ordering? with
        | none => rw [ho1] at h1; exact Bool.noConfusion h1
        | some o1 =>
          cases ho2 : e2.label.ordering? with
          | none => rw [ho2] at h2; exact Bool.noConfusion h2
          | some o2 =>
            rw [ho1] at h1; rw [ho2] at h2
            exact ⟨⟨e1, o1, ha, ho1, h1⟩, ⟨e2, o2, hb, ho2, h2⟩⟩
  · -- scIrrefl
    intro a hsc
    have hchk := listAll_mem_pair hscIrreflOk hsc
    rw [nat_beq_refl a] at hchk
    exact Bool.noConfusion hchk
  · -- scTrans
    intro a b c h1 h2
    have hchk := listAll_mem_pair (listAll_mem_pair hscTransOk h1) h2
    exact bimpl_elim hchk (nat_beq_refl b)
  · -- scTotal
    intro a b ha hb hne
    cases ha with
    | intro e1 h1 =>
      cases h1 with
      | intro o1 h1 =>
        cases hb with
        | intro e2 h2 =>
          cases h2 with
          | intro o2 h2 =>
            have hchk := listAll_findEvent (listAll_findEvent hscTotalOk h1.1) h2.1
            have hid1 : e1.id = a := findEvent_id_eq h1.1
            have hid2 : e2.id = b := findEvent_id_eq h2.1
            have hsc1 : evIsSeqCst e1 = true := by
              dsimp only [evIsSeqCst]; rw [h1.2.1]; exact h1.2.2
            have hsc2 : evIsSeqCst e2 = true := by
              dsimp only [evIsSeqCst]; rw [h2.2.1]; exact h2.2.2
            have hcond : (evIsSeqCst e1 && evIsSeqCst e2 &&
                !Nat.beq e1.id e2.id) = true := by
              rw [hsc1, hsc2, hid1, hid2, bool_ne_of_not_eq hne]; rfl
            have hor := bimpl_elim hchk hcond
            rw [hid1, hid2] at hor
            exact bool_or_elim hor
  · -- futexSwValid
    intro a b hf
    have hchk := listAll_mem_pair hfswOk hf
    dsimp only [checkFutexSwEdge] at hchk
    cases ha : findEventInList es a with
    | none => rw [ha] at hchk; exact Bool.noConfusion hchk
    | some evA =>
      cases hb : findEventInList es b with
      | none => rw [ha, hb] at hchk; exact Bool.noConfusion hchk
      | some evB =>
        rw [ha, hb] at hchk
        dsimp only at hchk
        cases hlA : evA.label with
        | init _ _ => rw [hlA] at hchk; exact Bool.noConfusion hchk
        | read _ _ _ => rw [hlA] at hchk; exact Bool.noConfusion hchk
        | write _ _ _ => rw [hlA] at hchk; exact Bool.noConfusion hchk
        | rmw _ _ _ _ => rw [hlA] at hchk; exact Bool.noConfusion hchk
        | fence _ => rw [hlA] at hchk; exact Bool.noConfusion hchk
        | futexWait _ _ _ => rw [hlA] at hchk; exact Bool.noConfusion hchk
        | futexWake l1 cnt =>
          rw [hlA] at hchk
          dsimp only [futexWakeOf] at hchk
          cases hlB : evB.label with
          | init _ _ => rw [hlB] at hchk; exact Bool.noConfusion hchk
          | read _ _ _ => rw [hlB] at hchk; exact Bool.noConfusion hchk
          | write _ _ _ => rw [hlB] at hchk; exact Bool.noConfusion hchk
          | rmw _ _ _ _ => rw [hlB] at hchk; exact Bool.noConfusion hchk
          | fence _ => rw [hlB] at hchk; exact Bool.noConfusion hchk
          | futexWake _ _ => rw [hlB] at hchk; exact Bool.noConfusion hchk
          | futexWait l2 exp obs =>
            rw [hlB] at hchk
            dsimp only [futexWaitOf] at hchk
            have heobs := nat_eq_of_beq (bool_and_right hchk)
            have h1 := bool_and_left hchk
            have hcnt := nat_lt_of_blt (bool_and_right h1)
            have hl12 := nat_eq_of_beq (bool_and_left h1)
            subst hl12; subst heobs
            exact ⟨evA, evB, l1, cnt, exp, ha, hb, hlA, hcnt, hlB⟩

/-- Sound boolean checker for `DataRaceFree`: given a witness list `hbPs` of
proven `hb` pairs, checks that every conflicting non-init pair is ordered by
`hbPs`. -/
private def checkDrfWithHb (es : List Event)
    (hbPs : List (EventId × EventId)) : Bool :=
  listAll (fun e1 =>
    listAll (fun e2 =>
      bimpl (!Nat.beq e1.id e2.id &&
             !e1.label.isInit && !e2.label.isInit &&
             e1.label.isMemAccess && e2.label.isMemAccess &&
             optNatEqSome e1.label.loc? e2.label.loc? &&
             (e1.label.isWrite || e2.label.isWrite) &&
             (evIsNonAtomic e1 || evIsNonAtomic e2))
        (pairIn hbPs e1.id e2.id || pairIn hbPs e2.id e1.id)) es) es

private theorem drf_of_boolCheck {g : ExecGraph}
    (hbPs : List (EventId × EventId))
    (hhb : ∀ a b, pairIn hbPs a b = true → hb g a b)
    (hok : checkDrfWithHb g.events hbPs = true) :
    DataRaceFree g := by
  intro a b hr
  cases hr.1 with
  | intro e1 h1 =>
    cases hr.2.1 with
    | intro e2 h2 =>
      have hne := hr.2.2.1
      have hni1 := hr.2.2.2.1
      have hni2 := hr.2.2.2.2.1
      have hma1 := hr.2.2.2.2.2.1
      have hma2 := hr.2.2.2.2.2.2.1
      have hsl := hr.2.2.2.2.2.2.2.1
      have hwr := hr.2.2.2.2.2.2.2.2.1
      have hna := hr.2.2.2.2.2.2.2.2.2.1
      have hnhb1 := hr.2.2.2.2.2.2.2.2.2.2.1
      have hnhb2 := hr.2.2.2.2.2.2.2.2.2.2.2
      have hchk := listAll_findEvent (listAll_findEvent hok h1) h2
      have hid1 : e1.id = a := findEvent_id_eq h1
      have hid2 : e2.id = b := findEvent_id_eq h2
      have hni1b : e1.label.isInit = false := by
        cases hb : e1.label.isInit with
        | false => rfl
        | true => exact False.elim (hni1 ⟨e1, h1, hb⟩)
      have hni2b : e2.label.isInit = false := by
        cases hb : e2.label.isInit with
        | false => rfl
        | true => exact False.elim (hni2 ⟨e2, h2, hb⟩)
      have hma1b : e1.label.isMemAccess = true := by
        cases hma1 with
        | intro e1' h => rw [h1] at h; injection h.1 with q; subst q; exact h.2
      have hma2b : e2.label.isMemAccess = true := by
        cases hma2 with
        | intro e2' h => rw [h2] at h; injection h.1 with q; subst q; exact h.2
      have hslb : optNatEqSome e1.label.loc? e2.label.loc? = true := by
        cases hsl with
        | intro e1' hsl =>
          cases hsl with
          | intro e2' hsl =>
            cases hsl with
            | intro l hsl =>
              have q1 := hsl.1; rw [h1] at q1; injection q1 with q1; subst q1
              have q2 := hsl.2.1; rw [h2] at q2; injection q2 with q2; subst q2
              rw [hsl.2.2.1, hsl.2.2.2]; exact optNatEqSome_of_eq
      have hwrb : (e1.label.isWrite || e2.label.isWrite) = true := by
        cases hwr with
        | inl hw =>
          cases hw with
          | intro e1' h =>
            rw [h1] at h; injection h.1 with q; subst q; rw [h.2]; rfl
        | inr hw =>
          cases hw with
          | intro e2' h =>
            rw [h2] at h; injection h.1 with q; subst q; rw [h.2]
            cases e1.label.isWrite <;> rfl
      have hnab : (evIsNonAtomic e1 || evIsNonAtomic e2) = true := by
        cases hna with
        | inl hn =>
          cases hn with
          | intro e1' h =>
            cases h with
            | intro o h =>
              have q := h.1; rw [h1] at q; injection q with q; subst q
              dsimp only [evIsNonAtomic]
              rw [h.2.1]; dsimp only; rw [h.2.2]; rfl
        | inr hn =>
          cases hn with
          | intro e2' h =>
            cases h with
            | intro o h =>
              have q := h.1; rw [h2] at q; injection q with q; subst q
              dsimp only [evIsNonAtomic]
              rw [h.2.1]; dsimp only; rw [h.2.2]
              exact Bool.or_true _
      have hcond : (!Nat.beq e1.id e2.id &&
          !e1.label.isInit && !e2.label.isInit &&
          e1.label.isMemAccess && e2.label.isMemAccess &&
          optNatEqSome e1.label.loc? e2.label.loc? &&
          (e1.label.isWrite || e2.label.isWrite) &&
          (evIsNonAtomic e1 || evIsNonAtomic e2)) = true := by
        rw [hid1, hid2, bool_ne_of_not_eq hne, hni1b, hni2b, hma1b, hma2b,
          hslb, hwrb, hnab]; rfl
      have hor := bimpl_elim hchk hcond
      rw [hid1, hid2] at hor
      cases bool_or_elim hor with
      | inl h12 => exact hnhb1 (hhb a b h12)
      | inr h21 => exact hnhb2 (hhb b a h21)

private theorem no_sc_of_bool {g : ExecGraph}
    (hok : listAll (fun ev => !evIsSeqCst ev) g.events = true) :
    ∀ a, ¬ isSeqCst g a := by
  intro a hsc
  cases hsc with
  | intro ev h =>
    cases h with
    | intro ord h =>
      have hc := listAll_findEvent hok h.1
      dsimp only [evIsSeqCst] at hc
      rw [h.2.1] at hc; dsimp only at hc; rw [h.2.2] at hc
      exact Bool.noConfusion hc

private theorem no_rmw_of_bool {g : ExecGraph}
    (hok : listAll (fun ev => !ev.label.isRmw) g.events = true) :
    ∀ a, ¬ isRmw g a := by
  intro a hrmw
  cases hrmw with
  | intro ev h =>
    have hc := listAll_findEvent hok h.1
    rw [h.2] at hc
    exact Bool.noConfusion hc

private theorem no_swAtomic_of_no_rel {g : ExecGraph}
    (hok : listAll (fun ev => !evIsRelease ev) g.events = true) :
    ∀ a b, ¬ swAtomic g a b := by
  intro a b hsw
  cases hsw with
  | intro w0 h =>
    cases h with
    | intro w h =>
      cases h with
      | intro r h =>
        cases h.1.1 with
        | intro ev hrel =>
          cases hrel with
          | intro ord hrel =>
            have hc := listAll_findEvent hok hrel.1
            dsimp only [evIsRelease] at hc
            rw [hrel.2.1] at hc; dsimp only at hc; rw [hrel.2.2] at hc
            exact Bool.noConfusion hc

private theorem rank_pairs_lt {ps : List (EventId × EventId)} (rank : EventId → Nat)
    (hok : listAll (fun p => Nat.blt (rank p.1) (rank p.2)) ps = true)
    {a b : EventId} (h : relOfPairs ps a b) : rank a < rank b :=
  nat_lt_of_blt (listAll_mem_pair hok h)

private theorem rank_rb_lt {rfPs moPs : List (EventId × EventId)}
    (rank : EventId → Nat)
    (hok : listAll (fun pr =>
      listAll (fun pm =>
        bimpl (Nat.beq pr.1 pm.1 && !Nat.beq pr.2 pm.2)
          (Nat.blt (rank pr.2) (rank pm.2))) moPs) rfPs = true)
    {a b : EventId}
    (h : ∃ w, relOfPairs rfPs w a ∧ relOfPairs moPs w b ∧ a ≠ b) :
    rank a < rank b := by
  cases h with
  | intro w hw =>
    have hc := listAll_mem_pair (listAll_mem_pair hok hw.1) hw.2.1
    have hcond : (Nat.beq w w && !Nat.beq a b) = true := by
      rw [nat_beq_refl w, bool_ne_of_not_eq hw.2.2]; rfl
    exact nat_lt_of_blt (bimpl_elim hc hcond)

private theorem hb_subset_po_of_no_sw {g : ExecGraph}
    (hnoSw : ∀ a b, ¬ sw g a b) (hpoTrans : Rel.trans g.po)
    {a b : EventId} (hhb : hb g a b) : g.po a b := by
  induction hhb with
  | single h =>
    cases h with
    | inl hp => exact hp
    | inr hs => exact False.elim (hnoSw _ _ hs)
  | step h _ ih =>
    cases h with
    | inl hp => exact hpoTrans _ _ _ hp ih
    | inr hs => exact False.elim (hnoSw _ _ hs)

private theorem no_hb_sameLoc_of_no_sw {g : ExecGraph}
    {poPs : List (EventId × EventId)}
    (hpoEq : g.po = relOfPairs poPs)
    (hnoSw : ∀ a b, ¬ sw g a b)
    (hpoTrans : Rel.trans g.po)
    (hpoDiffLoc : listAll (fun p =>
      match findEventInList g.events p.1, findEventInList g.events p.2 with
      | some e1, some e2 => !optNatEqSome e1.label.loc? e2.label.loc?
      | _, _ => false) poPs = true)
    {a b : EventId} (hhb : hb g a b) (hsl : sameLoc g a b) : False := by
  have hpo : g.po a b := hb_subset_po_of_no_sw hnoSw hpoTrans hhb
  rw [hpoEq] at hpo
  have hc := listAll_mem_pair hpoDiffLoc hpo
  cases hsl with
  | intro e1 hsl =>
    cases hsl with
    | intro e2 hsl =>
      cases hsl with
      | intro l hsl =>
        have h1 := hsl.1; have h2 := hsl.2.1
        dsimp only [ExecGraph.findEvent?] at h1 h2
        rw [h1, h2] at hc
        dsimp only at hc
        rw [hsl.2.2.1, hsl.2.2.2, optNatEqSome_of_eq] at hc
        exact Bool.noConfusion hc

private theorem atomicity_of_boolCheck {g : ExecGraph}
    {rfPs moPs : List (EventId × EventId)}
    (hrfEq : g.rf = relOfPairs rfPs)
    (hmoEq : g.mo = relOfPairs moPs)
    (hok : listAll (fun pr =>
      listAll (fun pm1 =>
        listAll (fun pm2 =>
          bimpl (Nat.beq pr.1 pm1.1 && !Nat.beq pr.2 pm1.2 &&
                 Nat.beq pm1.2 pm2.1 && Nat.beq pm2.2 pr.2)
            (match findEventInList g.events pr.2 with
             | some ev => !ev.label.isRmw
             | none => true)) moPs) moPs) rfPs = true) :
    Atomicity g := by
  intro a b h
  cases h with
  | intro hrmw hcomp =>
    cases hrmw with
    | intro hisRmw heq =>
      subst heq
      cases hcomp with
      | intro mid hmid =>
        cases hmid with
        | intro hrb hmo2 =>
          cases hrb with
          | intro w hw =>
            have hrf := hw.1
            have hmo1 := hw.2.1
            rw [hrfEq] at hrf
            rw [hmoEq] at hmo1 hmo2
            have hc := listAll_mem_pair
              (listAll_mem_pair (listAll_mem_pair hok hrf) hmo1) hmo2
            have hcond : (Nat.beq w w && !Nat.beq a mid &&
                Nat.beq mid mid && Nat.beq a a) = true := by
              rw [nat_beq_refl w, bool_ne_of_not_eq hw.2.2,
                nat_beq_refl mid, nat_beq_refl a]; rfl
            have hres := bimpl_elim hc hcond
            cases hisRmw with
            | intro ev hev =>
              have hfind := hev.1
              dsimp only [ExecGraph.findEvent?] at hfind
              rw [hfind] at hres
              dsimp only at hres
              rw [hev.2] at hres
              exact Bool.noConfusion hres

private theorem pairIn_singleton_elim {x y a b : EventId}
    (h : pairIn [(x, y)] a b = true) : a = x ∧ b = y := by
  dsimp only [pairIn, listAny] at h
  cases bool_or_elim h with
  | inl hxy =>
    exact ⟨(nat_eq_of_beq (bool_and_left hxy)).symm,
      (nat_eq_of_beq (bool_and_right hxy)).symm⟩
  | inr hf => exact False.elim (Bool.noConfusion hf)

/-! ## Section 2: MP (Message Passing) Litmus Canaries -/

def locX : Location := 0
def locY : Location := 1

/-- MP (Release/Acquire) events with weak outcome `r_flag = 1, r_data = 0`. -/
def mpRelAcqWeakEvents : List Event := [
  ⟨0, none, .init locX 0⟩,
  ⟨1, none, .init locY 0⟩,
  ⟨2, some 1, .write locX 42 .nonAtomic⟩,
  ⟨3, some 1, .write locY 1 .release⟩,
  ⟨4, some 2, .read locY 1 .acquire⟩,
  ⟨5, some 2, .read locX 0 .nonAtomic⟩
]

def mpPoPs : List (EventId × EventId) := [(2, 3), (4, 5)]
def mpWeakRfPs : List (EventId × EventId) := [(3, 4), (0, 5)]
def mpStrongRfPs : List (EventId × EventId) := [(3, 4), (2, 5)]
def mpMoPs : List (EventId × EventId) := [(0, 2), (1, 3)]

def mpRelAcqWeakGraph (mo sc : Rel EventId) : ExecGraph := {
  events := mpRelAcqWeakEvents
  po := relOfPairs mpPoPs
  rf := relOfPairs mpWeakRfPs
  mo := mo
  sc := sc
}

/-- **MP (Release/Acquire) negative canary:** Release/Acquire forbids weak
outcome `r_flag = 1, r_data = 0` under every `(mo, sc)` assignment. -/
theorem mp_rel_acq_forbids_weak (mo sc : Rel EventId) :
    ¬ Rc11Consistent (mpRelAcqWeakGraph mo sc) := by
  intro hcons
  let g := mpRelAcqWeakGraph mo sc
  have hsw : sw g 3 4 := by
    left
    refine ⟨3, 3, 4, ?_, ?_, rfl, ?_⟩
    · exact ⟨⟨⟨3, some 1, .write locY 1 .release⟩, .release, rfl, rfl, rfl⟩,
        Or.inl ⟨⟨⟨⟨3, some 1, .write locY 1 .release⟩, rfl, rfl⟩,
          ⟨⟨3, some 1, .write locY 1 .release⟩, .release, rfl, rfl, rfl⟩⟩, rfl⟩⟩
    · exact ⟨⟨⟨⟨3, some 1, .write locY 1 .release⟩, rfl, rfl⟩,
          ⟨⟨3, some 1, .write locY 1 .release⟩, .release, rfl, rfl, rfl⟩⟩,
        Or.inl rfl⟩
    · exact ⟨⟨⟨4, some 2, .read locY 1 .acquire⟩, .acquire, rfl, rfl, rfl⟩,
        Or.inl ⟨⟨⟨⟨4, some 2, .read locY 1 .acquire⟩, rfl, rfl⟩,
          ⟨⟨4, some 2, .read locY 1 .acquire⟩, .acquire, rfl, rfl, rfl⟩⟩, rfl⟩⟩
  have hhb : hb g 2 5 :=
    Rel.tc.step (b := 3) (Or.inl rfl)
      (Rel.tc.step (b := 4) (Or.inr hsw)
        (Rel.tc.single (Or.inl rfl)))
  have hmo : g.mo 0 2 := by
    apply hcons.wf.moInitMinimal 0 2
    · exact ⟨⟨0, none, .init locX 0⟩, rfl, rfl⟩
    · exact ⟨⟨2, some 1, .write locX 42 .nonAtomic⟩, rfl, rfl⟩
    · intro hi
      cases hi with
      | intro ev h =>
        dsimp only [g, mpRelAcqWeakGraph, ExecGraph.findEvent?,
          mpRelAcqWeakEvents, findEventInList] at h
        injection h.1 with q; subst q; exact Bool.noConfusion h.2
    · exact ⟨⟨0, none, .init locX 0⟩, ⟨2, some 1, .write locX 42 .nonAtomic⟩,
        locX, rfl, rfl, rfl, rfl⟩
  have hrb : rb g 5 2 := ⟨0, rfl, hmo, by decide⟩
  exact hcons.coherence.1 2 ⟨5, hhb, Or.inr (Rel.tc.single (Or.inr (Or.inr hrb)))⟩

/-- MP (Release/Acquire) events with strong outcome `r_flag = 1, r_data = 42`.
-/
def mpRelAcqStrongEvents : List Event := [
  ⟨0, none, .init locX 0⟩,
  ⟨1, none, .init locY 0⟩,
  ⟨2, some 1, .write locX 42 .nonAtomic⟩,
  ⟨3, some 1, .write locY 1 .release⟩,
  ⟨4, some 2, .read locY 1 .acquire⟩,
  ⟨5, some 2, .read locX 42 .nonAtomic⟩
]

def mpRelAcqStrongGraph : ExecGraph := {
  events := mpRelAcqStrongEvents
  po := relOfPairs mpPoPs
  rf := relOfPairs mpStrongRfPs
  mo := relOfPairs mpMoPs
  sc := relOfPairs []
  futexSw := relOfPairs []
}

/-- **MP (Release/Acquire) positive canary:** Release/Acquire allows
`r_flag = 1, r_data = 42` with both `Rc11Consistent` and `DataRaceFree`. -/
theorem mp_rel_acq_allows_strong_drf :
    ∃ g, Rc11Consistent g ∧ DataRaceFree g ∧
      g.findEvent? 4 = some ⟨4, some 2, .read locY 1 .acquire⟩ ∧
      g.findEvent? 5 = some ⟨5, some 2, .read locX 42 .nonAtomic⟩ := by
  have hwf : WellFormedExec mpRelAcqStrongGraph :=
    wfExec_of_boolCheck mpRelAcqStrongEvents mpPoPs mpStrongRfPs mpMoPs [] [] rfl
  have hsw_rank : ∀ a b, sw mpRelAcqStrongGraph a b → a < b := by
    intro a b hsw
    cases hsw with
    | inl hat =>
      cases hat with
      | intro w0 h =>
        cases h with
        | intro w h =>
          cases h with
          | intro r h =>
            have ha3 : a = 3 := by
              cases h.1.1 with
              | intro ev hev =>
                cases hev with
                | intro ord hev =>
                  have hc : listAll (fun e => bimpl (evIsRelease e) (Nat.beq e.id 3))
                      mpRelAcqStrongEvents = true := rfl
                  have h1 := listAll_findEvent hc hev.1
                  have hrel : evIsRelease ev = true := by
                    dsimp only [evIsRelease]; rw [hev.2.1]; exact hev.2.2
                  rw [← findEvent_id_eq hev.1]
                  exact nat_eq_of_beq (bimpl_elim h1 hrel)
            have hb4 : b = 4 := by
              cases h.2.2.2.1 with
              | intro ev hev =>
                cases hev with
                | intro ord hev =>
                  have hc : listAll (fun e => bimpl (evIsAcquire e) (Nat.beq e.id 4))
                      mpRelAcqStrongEvents = true := rfl
                  have h1 := listAll_findEvent hc hev.1
                  have hacq : evIsAcquire ev = true := by
                    dsimp only [evIsAcquire]; rw [hev.2.1]; exact hev.2.2
                  rw [← findEvent_id_eq hev.1]
                  exact nat_eq_of_beq (bimpl_elim h1 hacq)
            rw [ha3, hb4]; decide
    | inr hf => exact False.elim (Bool.noConfusion hf)
  have hhb_step : ∀ a b,
      Rel.union mpRelAcqStrongGraph.po (sw mpRelAcqStrongGraph) a b → a < b := by
    intro a b h
    cases h with
    | inl hp => exact rank_pairs_lt (fun x => x) rfl hp
    | inr hs => exact hsw_rank a b hs
  have heco_step : ∀ a b,
      Rel.union mpRelAcqStrongGraph.rf
        (Rel.union mpRelAcqStrongGraph.mo (rb mpRelAcqStrongGraph)) a b → a < b := by
    intro a b h
    cases h with
    | inl hrf => exact rank_pairs_lt (fun x => x) rfl hrf
    | inr h =>
      cases h with
      | inl hmo => exact rank_pairs_lt (fun x => x) rfl hmo
      | inr hrb => exact rank_rb_lt (fun x => x) rfl hrb
  have hsw34 : sw mpRelAcqStrongGraph 3 4 := by
    left
    refine ⟨3, 3, 4, ?_, ?_, rfl, ?_⟩
    · exact ⟨⟨⟨3, some 1, .write locY 1 .release⟩, .release, rfl, rfl, rfl⟩,
        Or.inl ⟨⟨⟨⟨3, some 1, .write locY 1 .release⟩, rfl, rfl⟩,
          ⟨⟨3, some 1, .write locY 1 .release⟩, .release, rfl, rfl, rfl⟩⟩, rfl⟩⟩
    · exact ⟨⟨⟨⟨3, some 1, .write locY 1 .release⟩, rfl, rfl⟩,
          ⟨⟨3, some 1, .write locY 1 .release⟩, .release, rfl, rfl, rfl⟩⟩,
        Or.inl rfl⟩
    · exact ⟨⟨⟨4, some 2, .read locY 1 .acquire⟩, .acquire, rfl, rfl, rfl⟩,
        Or.inl ⟨⟨⟨⟨4, some 2, .read locY 1 .acquire⟩, rfl, rfl⟩,
          ⟨⟨4, some 2, .read locY 1 .acquire⟩, .acquire, rfl, rfl, rfl⟩⟩, rfl⟩⟩
  have hhb25 : hb mpRelAcqStrongGraph 2 5 :=
    Rel.tc.step (b := 3) (Or.inl rfl)
      (Rel.tc.step (b := 4) (Or.inr hsw34)
        (Rel.tc.single (Or.inl rfl)))
  refine ⟨mpRelAcqStrongGraph, ?_, ?_, rfl, rfl⟩
  · constructor
    · exact hwf
    · exact coherence_of_ranks hwf (fun x => x) (fun x => x) hhb_step heco_step
        (fun a b hhb _ => tc_rank_lt (fun x => x) hhb_step hhb)
    · exact atomicity_of_no_rmw (no_rmw_of_bool rfl)
    · exact scConsistent_of_no_sc (no_sc_of_bool rfl)
    · apply acyclic_of_rank (fun x => x)
      intro a b h
      cases h with
      | inl hp => exact rank_pairs_lt (fun x => x) rfl hp
      | inr hr => exact rank_pairs_lt (fun x => x) rfl hr
  · apply drf_of_boolCheck [(2, 5)]
    · intro a b hin
      have h25 := pairIn_singleton_elim hin
      rw [h25.1, h25.2]; exact hhb25
    · rfl

/-- MP (Relaxed/Relaxed) events with weak outcome `r_flag = 1, r_data = 0` and
non-atomic payload accesses (`2` and `5`). -/
def mpRelaxedWeakEvents : List Event := [
  ⟨0, none, .init locX 0⟩,
  ⟨1, none, .init locY 0⟩,
  ⟨2, some 1, .write locX 42 .nonAtomic⟩,
  ⟨3, some 1, .write locY 1 .relaxed⟩,
  ⟨4, some 2, .read locY 1 .relaxed⟩,
  ⟨5, some 2, .read locX 0 .nonAtomic⟩
]

def mpRelaxedWeakGraph : ExecGraph := {
  events := mpRelaxedWeakEvents
  po := relOfPairs mpPoPs
  rf := relOfPairs mpWeakRfPs
  mo := relOfPairs mpMoPs
  sc := relOfPairs []
  futexSw := relOfPairs []
}

private def mpWeakEcoRank : EventId → Nat
  | 0 => 0
  | 1 => 0
  | 5 => 1
  | 2 => 2
  | 3 => 2
  | 4 => 3
  | _ => 4

/-- **MP (Relaxed/Relaxed) positive + data-race canary:** Relaxed/Relaxed allows
the weak outcome `r_flag = 1, r_data = 0` (`Rc11Consistent`), and the
non-atomic payload accesses (`2` and `5`) exhibit a concrete `DataRace`
(`¬ DataRaceFree`). -/
theorem mp_relaxed_allows_weak_and_races :
    ∃ g, Rc11Consistent g ∧
      g.findEvent? 4 = some ⟨4, some 2, .read locY 1 .relaxed⟩ ∧
      g.findEvent? 5 = some ⟨5, some 2, .read locX 0 .nonAtomic⟩ ∧
      DataRace g 2 5 ∧
      ¬ DataRaceFree g := by
  have hwf : WellFormedExec mpRelaxedWeakGraph :=
    wfExec_of_boolCheck mpRelaxedWeakEvents mpPoPs mpWeakRfPs mpMoPs [] [] rfl
  have hnoSw : ∀ a b, ¬ sw mpRelaxedWeakGraph a b := by
    intro a b h
    cases h with
    | inl ha => exact no_swAtomic_of_no_rel rfl a b ha
    | inr hf => exact Bool.noConfusion hf
  have hhb_step : ∀ a b,
      Rel.union mpRelaxedWeakGraph.po (sw mpRelaxedWeakGraph) a b → a < b := by
    intro a b h
    cases h with
    | inl hp => exact rank_pairs_lt (fun x => x) rfl hp
    | inr hs => exact False.elim (hnoSw a b hs)
  have heco_step : ∀ a b,
      Rel.union mpRelaxedWeakGraph.rf
        (Rel.union mpRelaxedWeakGraph.mo (rb mpRelaxedWeakGraph)) a b →
      mpWeakEcoRank a < mpWeakEcoRank b := by
    intro a b h
    cases h with
    | inl hrf => exact rank_pairs_lt mpWeakEcoRank rfl hrf
    | inr h =>
      cases h with
      | inl hmo => exact rank_pairs_lt mpWeakEcoRank rfl hmo
      | inr hrb => exact rank_rb_lt mpWeakEcoRank rfl hrb
  have hhb_no_sameLoc : ∀ a b,
      hb mpRelaxedWeakGraph a b → sameLoc mpRelaxedWeakGraph a b → False :=
    fun a b hhb hsl => no_hb_sameLoc_of_no_sw rfl hnoSw hwf.poTrans rfl hhb hsl
  have hrace : DataRace mpRelaxedWeakGraph 2 5 := by
    refine ⟨⟨⟨2, some 1, .write locX 42 .nonAtomic⟩, rfl⟩,
      ⟨⟨5, some 2, .read locX 0 .nonAtomic⟩, rfl⟩,
      by decide, ?_, ?_,
      ⟨⟨2, some 1, .write locX 42 .nonAtomic⟩, rfl, rfl⟩,
      ⟨⟨5, some 2, .read locX 0 .nonAtomic⟩, rfl, rfl⟩,
      ⟨⟨2, some 1, .write locX 42 .nonAtomic⟩, ⟨5, some 2, .read locX 0 .nonAtomic⟩,
        locX, rfl, rfl, rfl, rfl⟩,
      Or.inl ⟨⟨2, some 1, .write locX 42 .nonAtomic⟩, rfl, rfl⟩,
      Or.inl ⟨⟨2, some 1, .write locX 42 .nonAtomic⟩, .nonAtomic, rfl, rfl, rfl⟩,
      ?_, ?_⟩
    · intro hi
      cases hi with
      | intro ev h =>
        dsimp only [mpRelaxedWeakGraph, ExecGraph.findEvent?,
          mpRelaxedWeakEvents, findEventInList] at h
        injection h.1 with q; subst q; exact Bool.noConfusion h.2
    · intro hi
      cases hi with
      | intro ev h =>
        dsimp only [mpRelaxedWeakGraph, ExecGraph.findEvent?,
          mpRelaxedWeakEvents, findEventInList] at h
        injection h.1 with q; subst q; exact Bool.noConfusion h.2
    · intro h25
      exact hhb_no_sameLoc 2 5 h25
        ⟨⟨2, some 1, .write locX 42 .nonAtomic⟩, ⟨5, some 2, .read locX 0 .nonAtomic⟩,
          locX, rfl, rfl, rfl, rfl⟩
    · intro h52
      exact hhb_no_sameLoc 5 2 h52
        ⟨⟨5, some 2, .read locX 0 .nonAtomic⟩, ⟨2, some 1, .write locX 42 .nonAtomic⟩,
          locX, rfl, rfl, rfl, rfl⟩
  refine ⟨mpRelaxedWeakGraph, ?_, rfl, rfl, hrace, fun hdrf => hdrf 2 5 hrace⟩
  constructor
  · exact hwf
  · exact coherence_of_ranks hwf (fun x => x) mpWeakEcoRank hhb_step heco_step
      (fun a b hhb hsl => False.elim (hhb_no_sameLoc a b hhb hsl))
  · exact atomicity_of_no_rmw (no_rmw_of_bool rfl)
  · exact scConsistent_of_no_sc (no_sc_of_bool rfl)
  · apply acyclic_of_rank (fun x => x)
    intro a b h
    cases h with
    | inl hp => exact rank_pairs_lt (fun x => x) rfl hp
    | inr hr => exact rank_pairs_lt (fun x => x) rfl hr

/-! ## Section 3: SB (Store Buffering) Litmus Canaries -/

/-- SB (Relaxed) events with weak outcome `r_y = 0, r_x = 0`:
- `0`: `init(x, 0)`, `1`: `init(y, 0)`
- T1: `2`: `write(x, 1, relaxed)` `-po->` `3`: `read(y, 0, relaxed)`
- T2: `4`: `write(y, 1, relaxed)` `-po->` `5`: `read(x, 0, relaxed)`. -/
def sbRelaxedEvents : List Event := [
  ⟨0, none, .init locX 0⟩,
  ⟨1, none, .init locY 0⟩,
  ⟨2, some 1, .write locX 1 .relaxed⟩,
  ⟨3, some 1, .read locY 0 .relaxed⟩,
  ⟨4, some 2, .write locY 1 .relaxed⟩,
  ⟨5, some 2, .read locX 0 .relaxed⟩
]

def sbPoPs : List (EventId × EventId) := [(2, 3), (4, 5)]
def sbWeakRfPs : List (EventId × EventId) := [(1, 3), (0, 5)]
def sbMoPs : List (EventId × EventId) := [(0, 2), (1, 4)]

def sbRelaxedGraph : ExecGraph := {
  events := sbRelaxedEvents
  po := relOfPairs sbPoPs
  rf := relOfPairs sbWeakRfPs
  mo := relOfPairs sbMoPs
  sc := relOfPairs []
  futexSw := relOfPairs []
}

private def sbEcoRank : EventId → Nat
  | 0 => 0
  | 1 => 0
  | 3 => 1
  | 5 => 1
  | 2 => 2
  | 4 => 2
  | _ => 3

/-- **SB (Relaxed) positive canary:** Relaxed Store Buffering allows
`r1 = 0, r2 = 0` with `Rc11Consistent` and `DataRaceFree`. -/
theorem sb_relaxed_allows_weak :
    ∃ g, Rc11Consistent g ∧ DataRaceFree g ∧
      g.findEvent? 3 = some ⟨3, some 1, .read locY 0 .relaxed⟩ ∧
      g.findEvent? 5 = some ⟨5, some 2, .read locX 0 .relaxed⟩ := by
  have hwf : WellFormedExec sbRelaxedGraph :=
    wfExec_of_boolCheck sbRelaxedEvents sbPoPs sbWeakRfPs sbMoPs [] [] rfl
  have hnoSw : ∀ a b, ¬ sw sbRelaxedGraph a b := by
    intro a b h
    cases h with
    | inl ha => exact no_swAtomic_of_no_rel rfl a b ha
    | inr hf => exact Bool.noConfusion hf
  have hhb_step : ∀ a b,
      Rel.union sbRelaxedGraph.po (sw sbRelaxedGraph) a b → a < b := by
    intro a b h
    cases h with
    | inl hp => exact rank_pairs_lt (fun x => x) rfl hp
    | inr hs => exact False.elim (hnoSw a b hs)
  have heco_step : ∀ a b,
      Rel.union sbRelaxedGraph.rf
        (Rel.union sbRelaxedGraph.mo (rb sbRelaxedGraph)) a b →
      sbEcoRank a < sbEcoRank b := by
    intro a b h
    cases h with
    | inl hrf => exact rank_pairs_lt sbEcoRank rfl hrf
    | inr h =>
      cases h with
      | inl hmo => exact rank_pairs_lt sbEcoRank rfl hmo
      | inr hrb => exact rank_rb_lt sbEcoRank rfl hrb
  refine ⟨sbRelaxedGraph, ?_, ?_, rfl, rfl⟩
  · constructor
    · exact hwf
    · exact coherence_of_ranks hwf (fun x => x) sbEcoRank hhb_step heco_step
        (fun a b hhb hsl => False.elim
          (no_hb_sameLoc_of_no_sw rfl hnoSw hwf.poTrans rfl hhb hsl))
    · exact atomicity_of_no_rmw (no_rmw_of_bool rfl)
    · exact scConsistent_of_no_sc (no_sc_of_bool rfl)
    · apply acyclic_of_rank (fun x => x)
      intro a b h
      cases h with
      | inl hp => exact rank_pairs_lt (fun x => x) rfl hp
      | inr hr => exact rank_pairs_lt (fun x => x) rfl hr
  · exact drf_of_boolCheck [] (fun _ _ h => Bool.noConfusion h) rfl

/-- SB (SeqCst) events with weak outcome `r_y = 0, r_x = 0`. -/
def sbSeqCstEvents : List Event := [
  ⟨0, none, .init locX 0⟩,
  ⟨1, none, .init locY 0⟩,
  ⟨2, some 1, .write locX 1 .seqCst⟩,
  ⟨3, some 1, .read locY 0 .seqCst⟩,
  ⟨4, some 2, .write locY 1 .seqCst⟩,
  ⟨5, some 2, .read locX 0 .seqCst⟩
]

def sbSeqCstGraph (mo sc : Rel EventId) : ExecGraph := {
  events := sbSeqCstEvents
  po := relOfPairs sbPoPs
  rf := relOfPairs sbWeakRfPs
  mo := mo
  sc := sc
}

/-- **SB (SeqCst) negative canary:** SeqCst forbids `r1 = 0, r2 = 0` for every
`(mo, sc)` via a 4-cycle `2 -> 3 -> 4 -> 5 -> 2` in `pscBase ⊆ psc`. -/
theorem sb_seqcst_forbids_weak (mo sc : Rel EventId) :
    ¬ Rc11Consistent (sbSeqCstGraph mo sc) := by
  intro hcons
  let g := sbSeqCstGraph mo sc
  have hsc2 : isSeqCst g 2 := ⟨⟨2, some 1, .write locX 1 .seqCst⟩, .seqCst, rfl, rfl, rfl⟩
  have hsc3 : isSeqCst g 3 := ⟨⟨3, some 1, .read locY 0 .seqCst⟩, .seqCst, rfl, rfl, rfl⟩
  have hsc4 : isSeqCst g 4 := ⟨⟨4, some 2, .write locY 1 .seqCst⟩, .seqCst, rfl, rfl, rfl⟩
  have hsc5 : isSeqCst g 5 := ⟨⟨5, some 2, .read locX 0 .seqCst⟩, .seqCst, rfl, rfl, rfl⟩
  have hmo02 : g.mo 0 2 := by
    apply hcons.wf.moInitMinimal 0 2
    · exact ⟨⟨0, none, .init locX 0⟩, rfl, rfl⟩
    · exact ⟨⟨2, some 1, .write locX 1 .seqCst⟩, rfl, rfl⟩
    · intro hi
      cases hi with
      | intro ev h =>
        dsimp only [g, sbSeqCstGraph, ExecGraph.findEvent?,
          sbSeqCstEvents, findEventInList] at h
        injection h.1 with q; subst q; exact Bool.noConfusion h.2
    · exact ⟨⟨0, none, .init locX 0⟩, ⟨2, some 1, .write locX 1 .seqCst⟩,
        locX, rfl, rfl, rfl, rfl⟩
  have hmo14 : g.mo 1 4 := by
    apply hcons.wf.moInitMinimal 1 4
    · exact ⟨⟨1, none, .init locY 0⟩, rfl, rfl⟩
    · exact ⟨⟨4, some 2, .write locY 1 .seqCst⟩, rfl, rfl⟩
    · intro hi
      cases hi with
      | intro ev h =>
        dsimp only [g, sbSeqCstGraph, ExecGraph.findEvent?,
          sbSeqCstEvents, findEventInList] at h
        injection h.1 with q; subst q; exact Bool.noConfusion h.2
    · exact ⟨⟨1, none, .init locY 0⟩, ⟨4, some 2, .write locY 1 .seqCst⟩,
        locY, rfl, rfl, rfl, rfl⟩
  have hrb34 : rb g 3 4 := ⟨1, rfl, hmo14, by decide⟩
  have hrb52 : rb g 5 2 := ⟨0, rfl, hmo02, by decide⟩
  have hp23 : psc g 2 3 :=
    Or.inl ⟨2, Or.inl ⟨hsc2, rfl⟩, 3, Or.inl rfl, Or.inl ⟨hsc3, rfl⟩⟩
  have hp34 : psc g 3 4 :=
    Or.inl ⟨3, Or.inl ⟨hsc3, rfl⟩, 4,
      Or.inr (Or.inr (Or.inr (Or.inr hrb34))), Or.inl ⟨hsc4, rfl⟩⟩
  have hp45 : psc g 4 5 :=
    Or.inl ⟨4, Or.inl ⟨hsc4, rfl⟩, 5, Or.inl rfl, Or.inl ⟨hsc5, rfl⟩⟩
  have hp52 : psc g 5 2 :=
    Or.inl ⟨5, Or.inl ⟨hsc5, rfl⟩, 2,
      Or.inr (Or.inr (Or.inr (Or.inr hrb52))), Or.inl ⟨hsc2, rfl⟩⟩
  have hcyc : Rel.tc (psc g) 2 2 :=
    Rel.tc.step hp23 (Rel.tc.step hp34 (Rel.tc.step hp45 (Rel.tc.single hp52)))
  exact hcons.scConsistent.1 2 hcyc

/-- SB with Relaxed accesses and `fence .seqCst` on both threads (directly
exercising `pscF` / `P0668R5` SC fences). -/
def sbScFenceEvents : List Event := [
  ⟨0, none, .init locX 0⟩,
  ⟨1, none, .init locY 0⟩,
  ⟨2, some 1, .write locX 1 .relaxed⟩,
  ⟨3, some 1, .fence .seqCst⟩,
  ⟨4, some 1, .read locY 0 .relaxed⟩,
  ⟨5, some 2, .write locY 1 .relaxed⟩,
  ⟨6, some 2, .fence .seqCst⟩,
  ⟨7, some 2, .read locX 0 .relaxed⟩
]

def sbScFencePoPs : List (EventId × EventId) :=
  [(2, 3), (3, 4), (2, 4), (5, 6), (6, 7), (5, 7)]

def sbScFenceRfPs : List (EventId × EventId) := [(1, 4), (0, 7)]

def sbScFenceGraph (mo sc : Rel EventId) : ExecGraph := {
  events := sbScFenceEvents
  po := relOfPairs sbScFencePoPs
  rf := relOfPairs sbScFenceRfPs
  mo := mo
  sc := sc
}

/-- **SB (`fence(SeqCst)`) negative canary:** Relaxed SB separated by
`fence(SeqCst)` forbids `r1 = 0, r2 = 0` for every `(mo, sc)` via a 2-cycle
`3 -> 6 -> 3` in `pscF ⊆ psc`. -/
theorem sb_sc_fence_forbids_weak (mo sc : Rel EventId) :
    ¬ Rc11Consistent (sbScFenceGraph mo sc) := by
  intro hcons
  let g := sbScFenceGraph mo sc
  have hsf3 : isScFence g 3 :=
    ⟨⟨⟨3, some 1, .fence .seqCst⟩, rfl, rfl⟩,
     ⟨⟨3, some 1, .fence .seqCst⟩, .seqCst, rfl, rfl, rfl⟩⟩
  have hsf6 : isScFence g 6 :=
    ⟨⟨⟨6, some 2, .fence .seqCst⟩, rfl, rfl⟩,
     ⟨⟨6, some 2, .fence .seqCst⟩, .seqCst, rfl, rfl, rfl⟩⟩
  have hmo02 : g.mo 0 2 := by
    apply hcons.wf.moInitMinimal 0 2
    · exact ⟨⟨0, none, .init locX 0⟩, rfl, rfl⟩
    · exact ⟨⟨2, some 1, .write locX 1 .relaxed⟩, rfl, rfl⟩
    · intro hi
      cases hi with
      | intro ev h =>
        dsimp only [g, sbScFenceGraph, ExecGraph.findEvent?,
          sbScFenceEvents, findEventInList] at h
        injection h.1 with q; subst q; exact Bool.noConfusion h.2
    · exact ⟨⟨0, none, .init locX 0⟩, ⟨2, some 1, .write locX 1 .relaxed⟩,
        locX, rfl, rfl, rfl, rfl⟩
  have hmo15 : g.mo 1 5 := by
    apply hcons.wf.moInitMinimal 1 5
    · exact ⟨⟨1, none, .init locY 0⟩, rfl, rfl⟩
    · exact ⟨⟨5, some 2, .write locY 1 .relaxed⟩, rfl, rfl⟩
    · intro hi
      cases hi with
      | intro ev h =>
        dsimp only [g, sbScFenceGraph, ExecGraph.findEvent?,
          sbScFenceEvents, findEventInList] at h
        injection h.1 with q; subst q; exact Bool.noConfusion h.2
    · exact ⟨⟨1, none, .init locY 0⟩, ⟨5, some 2, .write locY 1 .relaxed⟩,
        locY, rfl, rfl, rfl, rfl⟩
  have hrb45 : rb g 4 5 := ⟨1, rfl, hmo15, by decide⟩
  have hrb72 : rb g 7 2 := ⟨0, rfl, hmo02, by decide⟩
  have hpf36 : pscF g 3 6 :=
    ⟨hsf3, hsf6, Or.inr ⟨4, Rel.tc.single (Or.inl rfl),
      5, Rel.tc.single (Or.inr (Or.inr hrb45)), Rel.tc.single (Or.inl rfl)⟩⟩
  have hpf63 : pscF g 6 3 :=
    ⟨hsf6, hsf3, Or.inr ⟨7, Rel.tc.single (Or.inl rfl),
      2, Rel.tc.single (Or.inr (Or.inr hrb72)), Rel.tc.single (Or.inl rfl)⟩⟩
  exact hcons.scConsistent.1 3
    (Rel.tc.step (Or.inr hpf36) (Rel.tc.single (Or.inr hpf63)))

/-! ## Section 4: LB (Load Buffering — RC11 No-Thin-Air) Canary -/

/-- LB (Relaxed) events with out-of-thin-air outcome `r_x = 1, r_y = 1`. -/
def lbRelaxedEvents : List Event := [
  ⟨0, none, .init locX 0⟩,
  ⟨1, none, .init locY 0⟩,
  ⟨2, some 1, .read locX 1 .relaxed⟩,
  ⟨3, some 1, .write locY 1 .relaxed⟩,
  ⟨4, some 2, .read locY 1 .relaxed⟩,
  ⟨5, some 2, .write locX 1 .relaxed⟩
]

def lbPoPs : List (EventId × EventId) := [(2, 3), (4, 5)]
def lbOotaRfPs : List (EventId × EventId) := [(5, 2), (3, 4)]

def lbRelaxedOotaGraph (mo sc : Rel EventId) : ExecGraph := {
  events := lbRelaxedEvents
  po := relOfPairs lbPoPs
  rf := relOfPairs lbOotaRfPs
  mo := mo
  sc := sc
}

/-- **LB (No-Thin-Air) negative canary:** Relaxed Load Buffering outcome
`r1 = 1, r2 = 1` is forbidden for every `(mo, sc)` by RC11 `NoThinAir`
(`acyclic (po ∪ rf)`). -/
theorem lb_relaxed_forbids_oota (mo sc : Rel EventId) :
    ¬ Rc11Consistent (lbRelaxedOotaGraph mo sc) := by
  intro hcons
  have hcyc : Rel.tc (Rel.union (lbRelaxedOotaGraph mo sc).po
      (lbRelaxedOotaGraph mo sc).rf) 2 2 :=
    Rel.tc.step (b := 3) (Or.inl rfl)
      (Rel.tc.step (b := 4) (Or.inr rfl)
        (Rel.tc.step (b := 5) (Or.inl rfl)
          (Rel.tc.single (Or.inr rfl))))
  exact hcons.noThinAir 2 hcyc

/-! ## Section 5: IRIW (Independent Reads of Independent Writes) Canaries -/

/-- IRIW (Acq/Rel) events with weak outcome `r1 = 1, r2 = 0, r3 = 1, r4 = 0`.
-/
def iriwAcqRelEvents : List Event := [
  ⟨0, none, .init locX 0⟩,
  ⟨1, none, .init locY 0⟩,
  ⟨2, some 1, .write locX 1 .release⟩,
  ⟨3, some 2, .write locY 1 .release⟩,
  ⟨4, some 3, .read locX 1 .acquire⟩,
  ⟨5, some 3, .read locY 0 .acquire⟩,
  ⟨6, some 4, .read locY 1 .acquire⟩,
  ⟨7, some 4, .read locX 0 .acquire⟩
]

def iriwPoPs : List (EventId × EventId) := [(4, 5), (6, 7)]
def iriwWeakRfPs : List (EventId × EventId) := [(2, 4), (1, 5), (3, 6), (0, 7)]
def iriwMoPs : List (EventId × EventId) := [(0, 2), (1, 3)]

def iriwAcqRelGraph : ExecGraph := {
  events := iriwAcqRelEvents
  po := relOfPairs iriwPoPs
  rf := relOfPairs iriwWeakRfPs
  mo := relOfPairs iriwMoPs
  sc := relOfPairs []
  futexSw := relOfPairs []
}

private def iriwEcoRank : EventId → Nat
  | 0 => 0
  | 1 => 0
  | 5 => 1
  | 7 => 1
  | 2 => 2
  | 3 => 2
  | 4 => 3
  | 6 => 3
  | _ => 4

private theorem iriwAcqRel_sw_only {a b : EventId}
    (h : sw iriwAcqRelGraph a b) : (a = 2 ∧ b = 4) ∨ (a = 3 ∧ b = 6) := by
  cases h with
  | inr hf => exact False.elim (Bool.noConfusion hf)
  | inl hat =>
    cases hat with
    | intro w0 hat =>
      cases hat with
      | intro w hat =>
        cases hat with
        | intro r hat =>
          have hrel := hat.1
          have hrs := hat.2.1
          have hrf := hat.2.2.1
          have hacq := hat.2.2.2
          have ha_eq : w0 = a := by
            cases hrel.2 with
            | inl h1 => exact h1.2
            | inr h2 =>
              cases h2.1 with
              | intro ev hev =>
                have hc : listAll (fun e => !e.label.isFence) iriwAcqRelEvents = true := rfl
                have hf := listAll_findEvent hc hev.1
                rw [hev.2] at hf; exact Bool.noConfusion hf
          have hb_eq : r = b := by
            cases hacq.2 with
            | inl h1 => exact h1.2
            | inr h2 =>
              cases h2.2.2 with
              | intro ev hev =>
                have hc : listAll (fun e => !e.label.isFence) iriwAcqRelEvents = true := rfl
                have hf := listAll_findEvent hc hev.1
                rw [hev.2] at hf; exact Bool.noConfusion hf
          subst ha_eq; subst hb_eq
          have hw_eq : w = w0 := by
            cases hrs.2 with
            | inl heq => exact heq.symm
            | inr htc =>
              cases htc with
              | single hst => exact False.elim (no_rmw_of_bool rfl _ hst.2)
              | step hst _ => exact False.elim (no_rmw_of_bool rfl _ hst.2)
          subst hw_eq
          have hc_rf : listAll (fun p =>
            match findEventInList iriwAcqRelEvents p.1 with
            | some ev =>
              bimpl (evIsRelease ev)
                ((Nat.beq p.1 2 && Nat.beq p.2 4) ||
                 (Nat.beq p.1 3 && Nat.beq p.2 6))
            | none => false) iriwWeakRfPs = true := rfl
          have hpair := listAll_mem_pair hc_rf hrf
          cases hrel.1 with
          | intro ev hev =>
            cases hev with
            | intro ord hev =>
              have q := hev.1
              dsimp only [iriwAcqRelGraph, ExecGraph.findEvent?] at q
              rw [q] at hpair
              dsimp only at hpair
              have hrev : evIsRelease ev = true := by
                dsimp only [evIsRelease]; rw [hev.2.1]; exact hev.2.2
              have hor := bimpl_elim hpair hrev
              cases bool_or_elim hor with
              | inl h24 =>
                exact Or.inl ⟨nat_eq_of_beq (bool_and_left h24),
                  nat_eq_of_beq (bool_and_right h24)⟩
              | inr h36 =>
                exact Or.inr ⟨nat_eq_of_beq (bool_and_left h36),
                  nat_eq_of_beq (bool_and_right h36)⟩

private def iriwHbPs : List (EventId × EventId) :=
  [(2, 4), (2, 5), (4, 5), (3, 6), (3, 7), (6, 7)]

private theorem iriwAcqRel_hb_edges {a b : EventId}
    (h : hb iriwAcqRelGraph a b) : pairIn iriwHbPs a b = true := by
  have hstep : ∀ x y, Rel.union iriwAcqRelGraph.po (sw iriwAcqRelGraph) x y →
      pairIn iriwHbPs x y = true := by
    intro x y hxy
    cases hxy with
    | inl hpo =>
      have hc : listAll (fun p => pairIn iriwHbPs p.1 p.2) iriwPoPs = true := rfl
      exact listAll_mem_pair hc hpo
    | inr hsw =>
      cases iriwAcqRel_sw_only hsw with
      | inl h24 => rw [h24.1, h24.2]; rfl
      | inr h36 => rw [h36.1, h36.2]; rfl
  have htrans : ∀ x y z,
      pairIn iriwHbPs x y = true → pairIn iriwHbPs y z = true →
      pairIn iriwHbPs x z = true := by
    intro x y z h1 h2
    have hc : listAll (fun p1 =>
      listAll (fun p2 =>
        bimpl (Nat.beq p1.2 p2.1) (pairIn iriwHbPs p1.1 p2.2))
        iriwHbPs) iriwHbPs = true := rfl
    exact bimpl_elim (listAll_mem_pair (listAll_mem_pair hc h1) h2) (nat_beq_refl y)
  induction h with
  | single hxy => exact hstep _ _ hxy
  | step hxy _ ih => exact htrans _ _ _ (hstep _ _ hxy) ih

/-- **IRIW (Acq/Rel) positive canary:** Acquire/Release allows the weak IRIW
outcome `r1 = 1, r2 = 0, r3 = 1, r4 = 0` with `Rc11Consistent` and
`DataRaceFree`. -/
theorem iriw_acq_rel_allows_weak :
    ∃ g, Rc11Consistent g ∧ DataRaceFree g ∧
      g.findEvent? 4 = some ⟨4, some 3, .read locX 1 .acquire⟩ ∧
      g.findEvent? 5 = some ⟨5, some 3, .read locY 0 .acquire⟩ ∧
      g.findEvent? 6 = some ⟨6, some 4, .read locY 1 .acquire⟩ ∧
      g.findEvent? 7 = some ⟨7, some 4, .read locX 0 .acquire⟩ := by
  have hwf : WellFormedExec iriwAcqRelGraph :=
    wfExec_of_boolCheck iriwAcqRelEvents iriwPoPs iriwWeakRfPs iriwMoPs [] [] rfl
  have hhb_step : ∀ a b,
      Rel.union iriwAcqRelGraph.po (sw iriwAcqRelGraph) a b → a < b := by
    intro a b h
    cases h with
    | inl hp => exact rank_pairs_lt (fun x => x) rfl hp
    | inr hs =>
      cases iriwAcqRel_sw_only hs with
      | inl h24 => rw [h24.1, h24.2]; decide
      | inr h36 => rw [h36.1, h36.2]; decide
  have heco_step : ∀ a b,
      Rel.union iriwAcqRelGraph.rf
        (Rel.union iriwAcqRelGraph.mo (rb iriwAcqRelGraph)) a b →
      iriwEcoRank a < iriwEcoRank b := by
    intro a b h
    cases h with
    | inl hrf => exact rank_pairs_lt iriwEcoRank rfl hrf
    | inr h =>
      cases h with
      | inl hmo => exact rank_pairs_lt iriwEcoRank rfl hmo
      | inr hrb => exact rank_rb_lt iriwEcoRank rfl hrb
  have hhbLoc_eco : ∀ a b, hb iriwAcqRelGraph a b → sameLoc iriwAcqRelGraph a b →
      iriwEcoRank a < iriwEcoRank b := by
    intro a b hhb hsl
    have hin := iriwAcqRel_hb_edges hhb
    have hc : listAll (fun p =>
      match findEventInList iriwAcqRelEvents p.1,
            findEventInList iriwAcqRelEvents p.2 with
      | some e1, some e2 =>
        bimpl (optNatEqSome e1.label.loc? e2.label.loc?)
          (Nat.blt (iriwEcoRank p.1) (iriwEcoRank p.2))
      | _, _ => false) iriwHbPs = true := rfl
    have hchk := listAll_mem_pair hc hin
    cases hsl with
    | intro e1 hsl =>
      cases hsl with
      | intro e2 hsl =>
        cases hsl with
        | intro l hsl =>
          have q1 := hsl.1; have q2 := hsl.2.1
          dsimp only [iriwAcqRelGraph, ExecGraph.findEvent?] at q1 q2
          rw [q1, q2] at hchk
          dsimp only at hchk
          have hloc : optNatEqSome e1.label.loc? e2.label.loc? = true := by
            rw [hsl.2.2.1, hsl.2.2.2]; exact optNatEqSome_of_eq
          exact nat_lt_of_blt (bimpl_elim hchk hloc)
  refine ⟨iriwAcqRelGraph, ?_, ?_, rfl, rfl, rfl, rfl⟩
  · constructor
    · exact hwf
    · exact coherence_of_ranks hwf (fun x => x) iriwEcoRank hhb_step heco_step hhbLoc_eco
    · exact atomicity_of_no_rmw (no_rmw_of_bool rfl)
    · exact scConsistent_of_no_sc (no_sc_of_bool rfl)
    · apply acyclic_of_rank (fun x => x)
      intro a b h
      cases h with
      | inl hp => exact rank_pairs_lt (fun x => x) rfl hp
      | inr hr => exact rank_pairs_lt (fun x => x) rfl hr
  · exact drf_of_boolCheck [] (fun _ _ h => Bool.noConfusion h) rfl

/-- IRIW (SeqCst) events with weak outcome `r1 = 1, r2 = 0, r3 = 1, r4 = 0`. -/
def iriwSeqCstEvents : List Event := [
  ⟨0, none, .init locX 0⟩,
  ⟨1, none, .init locY 0⟩,
  ⟨2, some 1, .write locX 1 .seqCst⟩,
  ⟨3, some 2, .write locY 1 .seqCst⟩,
  ⟨4, some 3, .read locX 1 .seqCst⟩,
  ⟨5, some 3, .read locY 0 .seqCst⟩,
  ⟨6, some 4, .read locY 1 .seqCst⟩,
  ⟨7, some 4, .read locX 0 .seqCst⟩
]

def iriwSeqCstGraph (mo sc : Rel EventId) : ExecGraph := {
  events := iriwSeqCstEvents
  po := relOfPairs iriwPoPs
  rf := relOfPairs iriwWeakRfPs
  mo := mo
  sc := sc
}

/-- **IRIW (SeqCst) negative canary:** SeqCst forbids
`r1 = 1, r2 = 0, r3 = 1, r4 = 0` for every `(mo, sc)` via a 6-cycle
`2 -> 4 -> 5 -> 3 -> 6 -> 7 -> 2` in `pscBase ⊆ psc`. -/
theorem iriw_seqcst_forbids_weak (mo sc : Rel EventId) :
    ¬ Rc11Consistent (iriwSeqCstGraph mo sc) := by
  intro hcons
  let g := iriwSeqCstGraph mo sc
  have hsc2 : isSeqCst g 2 := ⟨⟨2, some 1, .write locX 1 .seqCst⟩, .seqCst, rfl, rfl, rfl⟩
  have hsc3 : isSeqCst g 3 := ⟨⟨3, some 2, .write locY 1 .seqCst⟩, .seqCst, rfl, rfl, rfl⟩
  have hsc4 : isSeqCst g 4 := ⟨⟨4, some 3, .read locX 1 .seqCst⟩, .seqCst, rfl, rfl, rfl⟩
  have hsc5 : isSeqCst g 5 := ⟨⟨5, some 3, .read locY 0 .seqCst⟩, .seqCst, rfl, rfl, rfl⟩
  have hsc6 : isSeqCst g 6 := ⟨⟨6, some 4, .read locY 1 .seqCst⟩, .seqCst, rfl, rfl, rfl⟩
  have hsc7 : isSeqCst g 7 := ⟨⟨7, some 4, .read locX 0 .seqCst⟩, .seqCst, rfl, rfl, rfl⟩
  have hsw24 : sw g 2 4 := by
    left
    refine ⟨2, 2, 4, ?_, ?_, rfl, ?_⟩
    · exact ⟨⟨⟨2, some 1, .write locX 1 .seqCst⟩, .seqCst, rfl, rfl, rfl⟩,
        Or.inl ⟨⟨⟨⟨2, some 1, .write locX 1 .seqCst⟩, rfl, rfl⟩,
          ⟨⟨2, some 1, .write locX 1 .seqCst⟩, .seqCst, rfl, rfl, rfl⟩⟩, rfl⟩⟩
    · exact ⟨⟨⟨⟨2, some 1, .write locX 1 .seqCst⟩, rfl, rfl⟩,
          ⟨⟨2, some 1, .write locX 1 .seqCst⟩, .seqCst, rfl, rfl, rfl⟩⟩,
        Or.inl rfl⟩
    · exact ⟨⟨⟨4, some 3, .read locX 1 .seqCst⟩, .seqCst, rfl, rfl, rfl⟩,
        Or.inl ⟨⟨⟨⟨4, some 3, .read locX 1 .seqCst⟩, rfl, rfl⟩,
          ⟨⟨4, some 3, .read locX 1 .seqCst⟩, .seqCst, rfl, rfl, rfl⟩⟩, rfl⟩⟩
  have hsw36 : sw g 3 6 := by
    left
    refine ⟨3, 3, 6, ?_, ?_, rfl, ?_⟩
    · exact ⟨⟨⟨3, some 2, .write locY 1 .seqCst⟩, .seqCst, rfl, rfl, rfl⟩,
        Or.inl ⟨⟨⟨⟨3, some 2, .write locY 1 .seqCst⟩, rfl, rfl⟩,
          ⟨⟨3, some 2, .write locY 1 .seqCst⟩, .seqCst, rfl, rfl, rfl⟩⟩, rfl⟩⟩
    · exact ⟨⟨⟨⟨3, some 2, .write locY 1 .seqCst⟩, rfl, rfl⟩,
          ⟨⟨3, some 2, .write locY 1 .seqCst⟩, .seqCst, rfl, rfl, rfl⟩⟩,
        Or.inl rfl⟩
    · exact ⟨⟨⟨6, some 4, .read locY 1 .seqCst⟩, .seqCst, rfl, rfl, rfl⟩,
        Or.inl ⟨⟨⟨⟨6, some 4, .read locY 1 .seqCst⟩, rfl, rfl⟩,
          ⟨⟨6, some 4, .read locY 1 .seqCst⟩, .seqCst, rfl, rfl, rfl⟩⟩, rfl⟩⟩
  have hhbLoc24 : hbLoc g 2 4 :=
    ⟨Rel.tc.single (Or.inr hsw24),
     ⟨⟨2, some 1, .write locX 1 .seqCst⟩, ⟨4, some 3, .read locX 1 .seqCst⟩,
      locX, rfl, rfl, rfl, rfl⟩⟩
  have hhbLoc36 : hbLoc g 3 6 :=
    ⟨Rel.tc.single (Or.inr hsw36),
     ⟨⟨3, some 2, .write locY 1 .seqCst⟩, ⟨6, some 4, .read locY 1 .seqCst⟩,
      locY, rfl, rfl, rfl, rfl⟩⟩
  have hmo02 : g.mo 0 2 := by
    apply hcons.wf.moInitMinimal 0 2
    · exact ⟨⟨0, none, .init locX 0⟩, rfl, rfl⟩
    · exact ⟨⟨2, some 1, .write locX 1 .seqCst⟩, rfl, rfl⟩
    · intro hi
      cases hi with
      | intro ev h =>
        dsimp only [g, iriwSeqCstGraph, ExecGraph.findEvent?,
          iriwSeqCstEvents, findEventInList] at h
        injection h.1 with q; subst q; exact Bool.noConfusion h.2
    · exact ⟨⟨0, none, .init locX 0⟩, ⟨2, some 1, .write locX 1 .seqCst⟩,
        locX, rfl, rfl, rfl, rfl⟩
  have hmo13 : g.mo 1 3 := by
    apply hcons.wf.moInitMinimal 1 3
    · exact ⟨⟨1, none, .init locY 0⟩, rfl, rfl⟩
    · exact ⟨⟨3, some 2, .write locY 1 .seqCst⟩, rfl, rfl⟩
    · intro hi
      cases hi with
      | intro ev h =>
        dsimp only [g, iriwSeqCstGraph, ExecGraph.findEvent?,
          iriwSeqCstEvents, findEventInList] at h
        injection h.1 with q; subst q; exact Bool.noConfusion h.2
    · exact ⟨⟨1, none, .init locY 0⟩, ⟨3, some 2, .write locY 1 .seqCst⟩,
        locY, rfl, rfl, rfl, rfl⟩
  have hrb53 : rb g 5 3 := ⟨1, rfl, hmo13, by decide⟩
  have hrb72 : rb g 7 2 := ⟨0, rfl, hmo02, by decide⟩
  have hp24 : psc g 2 4 :=
    Or.inl ⟨2, Or.inl ⟨hsc2, rfl⟩, 4, Or.inr (Or.inr (Or.inl hhbLoc24)), Or.inl ⟨hsc4, rfl⟩⟩
  have hp45 : psc g 4 5 :=
    Or.inl ⟨4, Or.inl ⟨hsc4, rfl⟩, 5, Or.inl rfl, Or.inl ⟨hsc5, rfl⟩⟩
  have hp53 : psc g 5 3 :=
    Or.inl ⟨5, Or.inl ⟨hsc5, rfl⟩, 3, Or.inr (Or.inr (Or.inr (Or.inr hrb53))), Or.inl ⟨hsc3, rfl⟩⟩
  have hp36 : psc g 3 6 :=
    Or.inl ⟨3, Or.inl ⟨hsc3, rfl⟩, 6, Or.inr (Or.inr (Or.inl hhbLoc36)), Or.inl ⟨hsc6, rfl⟩⟩
  have hp67 : psc g 6 7 :=
    Or.inl ⟨6, Or.inl ⟨hsc6, rfl⟩, 7, Or.inl rfl, Or.inl ⟨hsc7, rfl⟩⟩
  have hp72 : psc g 7 2 :=
    Or.inl ⟨7, Or.inl ⟨hsc7, rfl⟩, 2, Or.inr (Or.inr (Or.inr (Or.inr hrb72))), Or.inl ⟨hsc2, rfl⟩⟩
  exact hcons.scConsistent.1 2
    (Rel.tc.step hp24 (Rel.tc.step hp45 (Rel.tc.step hp53
      (Rel.tc.step hp36 (Rel.tc.step hp67 (Rel.tc.single hp72))))))

/-! ## Section 6: RMW Release Sequence (`P0982R1`) Canaries -/

/-- Release sequence via Relaxed RMW (`P0982R1` positive). -/
def rmwRsEvents (rval : Val) : List Event := [
  ⟨0, none, .init locX 0⟩,
  ⟨1, none, .init locY 0⟩,
  ⟨2, some 1, .write locX 42 .nonAtomic⟩,
  ⟨3, some 1, .write locY 1 .release⟩,
  ⟨4, some 2, .rmw locY 1 2 .relaxed⟩,
  ⟨5, some 3, .read locY 2 .acquire⟩,
  ⟨6, some 3, .read locX rval .nonAtomic⟩
]

def rmwRsPoPs : List (EventId × EventId) := [(2, 3), (5, 6)]
def rmwRsStaleRfPs : List (EventId × EventId) := [(3, 4), (4, 5), (0, 6)]
def rmwRsFreshRfPs : List (EventId × EventId) := [(3, 4), (4, 5), (2, 6)]
def rmwRsMoPs : List (EventId × EventId) := [(0, 2), (1, 3), (1, 4), (3, 4)]

def rmwRsStaleGraph (mo sc : Rel EventId) : ExecGraph := {
  events := rmwRsEvents 0
  po := relOfPairs rmwRsPoPs
  rf := relOfPairs rmwRsStaleRfPs
  mo := mo
  sc := sc
}

/-- **RMW Release Sequence (`P0982R1`) synchronization & stale-read
impossibility:** Release write (`3`) -> Relaxed RMW (`4`) -> Acquire load (`5`)
establishes `rs 3 4`, `sw 3 5`, and `hb 2 6`, and forbids reading stale payload
`0` under every `(mo, sc)`. -/
theorem rmw_rs_establishes_sw_hb_and_forbids_stale (mo sc : Rel EventId) :
    rs (rmwRsStaleGraph mo sc) 3 4 ∧
    sw (rmwRsStaleGraph mo sc) 3 5 ∧
    hb (rmwRsStaleGraph mo sc) 2 6 ∧
    ¬ Rc11Consistent (rmwRsStaleGraph mo sc) := by
  let g := rmwRsStaleGraph mo sc
  have hrs : rs g 3 4 :=
    ⟨⟨⟨⟨3, some 1, .write locY 1 .release⟩, rfl, rfl⟩,
      ⟨⟨3, some 1, .write locY 1 .release⟩, .release, rfl, rfl, rfl⟩⟩,
     Or.inr (Rel.tc.single ⟨rfl, ⟨⟨4, some 2, .rmw locY 1 2 .relaxed⟩, rfl, rfl⟩⟩)⟩
  have hsw : sw g 3 5 := by
    left
    refine ⟨3, 4, 5, ?_, hrs, rfl, ?_⟩
    · exact ⟨⟨⟨3, some 1, .write locY 1 .release⟩, .release, rfl, rfl, rfl⟩,
        Or.inl ⟨⟨⟨⟨3, some 1, .write locY 1 .release⟩, rfl, rfl⟩,
          ⟨⟨3, some 1, .write locY 1 .release⟩, .release, rfl, rfl, rfl⟩⟩, rfl⟩⟩
    · exact ⟨⟨⟨5, some 3, .read locY 2 .acquire⟩, .acquire, rfl, rfl, rfl⟩,
        Or.inl ⟨⟨⟨⟨5, some 3, .read locY 2 .acquire⟩, rfl, rfl⟩,
          ⟨⟨5, some 3, .read locY 2 .acquire⟩, .acquire, rfl, rfl, rfl⟩⟩, rfl⟩⟩
  have hhb : hb g 2 6 :=
    Rel.tc.step (b := 3) (Or.inl rfl)
      (Rel.tc.step (b := 5) (Or.inr hsw)
        (Rel.tc.single (Or.inl rfl)))
  refine ⟨hrs, hsw, hhb, ?_⟩
  intro hcons
  have hmo : g.mo 0 2 := by
    apply hcons.wf.moInitMinimal 0 2
    · exact ⟨⟨0, none, .init locX 0⟩, rfl, rfl⟩
    · exact ⟨⟨2, some 1, .write locX 42 .nonAtomic⟩, rfl, rfl⟩
    · intro hi
      cases hi with
      | intro ev h =>
        dsimp only [g, rmwRsStaleGraph, ExecGraph.findEvent?,
          rmwRsEvents, findEventInList] at h
        injection h.1 with q; subst q; exact Bool.noConfusion h.2
    · exact ⟨⟨0, none, .init locX 0⟩, ⟨2, some 1, .write locX 42 .nonAtomic⟩,
        locX, rfl, rfl, rfl, rfl⟩
  have hrb : rb g 6 2 := ⟨0, rfl, hmo, by decide⟩
  exact hcons.coherence.1 2 ⟨6, hhb, Or.inr (Rel.tc.single (Or.inr (Or.inr hrb)))⟩

def rmwRsFreshGraph : ExecGraph := {
  events := rmwRsEvents 42
  po := relOfPairs rmwRsPoPs
  rf := relOfPairs rmwRsFreshRfPs
  mo := relOfPairs rmwRsMoPs
  sc := relOfPairs []
  futexSw := relOfPairs []
}

/-- **RMW Release Sequence (`P0982R1`) positive DRF witness:** Fresh payload
read `42` through the RMW release sequence is `Rc11Consistent` and
`DataRaceFree`. -/
theorem rmw_rs_allows_fresh_drf :
    Rc11Consistent rmwRsFreshGraph ∧ DataRaceFree rmwRsFreshGraph := by
  have hwf : WellFormedExec rmwRsFreshGraph :=
    wfExec_of_boolCheck (rmwRsEvents 42) rmwRsPoPs rmwRsFreshRfPs rmwRsMoPs [] [] rfl
  have hsw_rank : ∀ a b, sw rmwRsFreshGraph a b → a < b := by
    intro a b hsw
    cases hsw with
    | inr hf => exact False.elim (Bool.noConfusion hf)
    | inl hat =>
      cases hat with
      | intro w0 h =>
        cases h with
        | intro w h =>
          cases h with
          | intro r h =>
            have ha3 : a = 3 := by
              cases h.1.1 with
              | intro ev hev =>
                cases hev with
                | intro ord hev =>
                  have hc : listAll (fun e => bimpl (evIsRelease e) (Nat.beq e.id 3))
                      (rmwRsEvents 42) = true := rfl
                  have h1 := listAll_findEvent hc hev.1
                  have hrel : evIsRelease ev = true := by
                    dsimp only [evIsRelease]; rw [hev.2.1]; exact hev.2.2
                  rw [← findEvent_id_eq hev.1]
                  exact nat_eq_of_beq (bimpl_elim h1 hrel)
            have hb5 : b = 5 := by
              cases h.2.2.2.1 with
              | intro ev hev =>
                cases hev with
                | intro ord hev =>
                  have hc : listAll (fun e => bimpl (evIsAcquire e) (Nat.beq e.id 5))
                      (rmwRsEvents 42) = true := rfl
                  have h1 := listAll_findEvent hc hev.1
                  have hacq : evIsAcquire ev = true := by
                    dsimp only [evIsAcquire]; rw [hev.2.1]; exact hev.2.2
                  rw [← findEvent_id_eq hev.1]
                  exact nat_eq_of_beq (bimpl_elim h1 hacq)
            rw [ha3, hb5]; decide
  have hhb_step : ∀ a b,
      Rel.union rmwRsFreshGraph.po (sw rmwRsFreshGraph) a b → a < b := by
    intro a b h
    cases h with
    | inl hp => exact rank_pairs_lt (fun x => x) rfl hp
    | inr hs => exact hsw_rank a b hs
  have heco_step : ∀ a b,
      Rel.union rmwRsFreshGraph.rf
        (Rel.union rmwRsFreshGraph.mo (rb rmwRsFreshGraph)) a b → a < b := by
    intro a b h
    cases h with
    | inl hrf => exact rank_pairs_lt (fun x => x) rfl hrf
    | inr h =>
      cases h with
      | inl hmo => exact rank_pairs_lt (fun x => x) rfl hmo
      | inr hrb => exact rank_rb_lt (fun x => x) rfl hrb
  have hsw35 : sw rmwRsFreshGraph 3 5 := by
    left
    refine ⟨3, 4, 5, ?_, ?_, rfl, ?_⟩
    · exact ⟨⟨⟨3, some 1, .write locY 1 .release⟩, .release, rfl, rfl, rfl⟩,
        Or.inl ⟨⟨⟨⟨3, some 1, .write locY 1 .release⟩, rfl, rfl⟩,
          ⟨⟨3, some 1, .write locY 1 .release⟩, .release, rfl, rfl, rfl⟩⟩, rfl⟩⟩
    · exact ⟨⟨⟨⟨3, some 1, .write locY 1 .release⟩, rfl, rfl⟩,
          ⟨⟨3, some 1, .write locY 1 .release⟩, .release, rfl, rfl, rfl⟩⟩,
        Or.inr (Rel.tc.single ⟨rfl, ⟨⟨4, some 2, .rmw locY 1 2 .relaxed⟩, rfl, rfl⟩⟩)⟩
    · exact ⟨⟨⟨5, some 3, .read locY 2 .acquire⟩, .acquire, rfl, rfl, rfl⟩,
        Or.inl ⟨⟨⟨⟨5, some 3, .read locY 2 .acquire⟩, rfl, rfl⟩,
          ⟨⟨5, some 3, .read locY 2 .acquire⟩, .acquire, rfl, rfl, rfl⟩⟩, rfl⟩⟩
  have hhb26 : hb rmwRsFreshGraph 2 6 :=
    Rel.tc.step (b := 3) (Or.inl rfl)
      (Rel.tc.step (b := 5) (Or.inr hsw35)
        (Rel.tc.single (Or.inl rfl)))
  constructor
  · constructor
    · exact hwf
    · exact coherence_of_ranks hwf (fun x => x) (fun x => x) hhb_step heco_step
        (fun a b hhb _ => tc_rank_lt (fun x => x) hhb_step hhb)
    · exact atomicity_of_boolCheck (g := rmwRsFreshGraph) rfl rfl rfl
    · exact scConsistent_of_no_sc (no_sc_of_bool rfl)
    · apply acyclic_of_rank (fun x => x)
      intro a b h
      cases h with
      | inl hp => exact rank_pairs_lt (fun x => x) rfl hp
      | inr hr => exact rank_pairs_lt (fun x => x) rfl hr
  · apply drf_of_boolCheck [(2, 6)]
    · intro a b hin
      have h26 := pairIn_singleton_elim hin
      rw [h26.1, h26.2]; exact hhb26
    · rfl

/-- Broken release sequence (`P0982R1` negative): T2 performs a **non-RMW**
Relaxed write (`4`) instead of an RMW. -/
def brokenRsEvents : List Event := [
  ⟨0, none, .init locX 0⟩,
  ⟨1, none, .init locY 0⟩,
  ⟨2, some 1, .write locX 42 .nonAtomic⟩,
  ⟨3, some 1, .write locY 1 .release⟩,
  ⟨4, some 2, .write locY 2 .relaxed⟩,
  ⟨5, some 3, .read locY 2 .acquire⟩,
  ⟨6, some 3, .read locX 0 .nonAtomic⟩
]

def brokenRsRfPs : List (EventId × EventId) := [(4, 5), (0, 6)]

def brokenRsGraph : ExecGraph := {
  events := brokenRsEvents
  po := relOfPairs rmwRsPoPs
  rf := relOfPairs brokenRsRfPs
  mo := relOfPairs rmwRsMoPs
  sc := relOfPairs []
  futexSw := relOfPairs []
}

private def brokenRsEcoRank : EventId → Nat
  | 0 => 0
  | 1 => 0
  | 6 => 1
  | 2 => 2
  | 3 => 2
  | 4 => 3
  | 5 => 4
  | _ => 5

/-- **Non-RMW other-thread write breaks `rs` (`P0982R1`):** Replacing T2's RMW
with a plain Relaxed write breaks `rs 3 4`, eliminates `sw`, removes `hb 2 6`,
makes the stale outcome `Rc11Consistent`, and exhibits a concrete `DataRace` on
the non-atomic payload (`¬ DataRaceFree`). -/
theorem non_rmw_other_thread_breaks_rs :
    Rc11Consistent brokenRsGraph ∧
    ¬ rs brokenRsGraph 3 4 ∧
    ¬ sw brokenRsGraph 3 5 ∧
    ¬ hb brokenRsGraph 2 6 ∧
    DataRace brokenRsGraph 2 6 ∧
    ¬ DataRaceFree brokenRsGraph := by
  have hwf : WellFormedExec brokenRsGraph :=
    wfExec_of_boolCheck brokenRsEvents rmwRsPoPs brokenRsRfPs rmwRsMoPs [] [] rfl
  have hno_rmw : ∀ a, ¬ isRmw brokenRsGraph a := no_rmw_of_bool rfl
  have hnrs34 : ¬ rs brokenRsGraph 3 4 := by
    intro hrs
    cases hrs.2 with
    | inl h34 => exact False.elim (by cases h34)
    | inr htc =>
      cases htc with
      | single hst => exact False.elim (hno_rmw 4 hst.2)
      | step hst _ => exact False.elim (hno_rmw _ hst.2)
  have hnoSw : ∀ a b, ¬ sw brokenRsGraph a b := by
    intro a b hsw
    cases hsw with
    | inr hf => exact Bool.noConfusion hf
    | inl hat =>
      cases hat with
      | intro w0 hat =>
        cases hat with
        | intro w hat =>
          cases hat with
          | intro r hat =>
            have ha3 : a = 3 := by
              cases hat.1.1 with
              | intro ev hev =>
                cases hev with
                | intro ord hev =>
                  have hc : listAll (fun e => bimpl (evIsRelease e) (Nat.beq e.id 3))
                      brokenRsEvents = true := rfl
                  have h1 := listAll_findEvent hc hev.1
                  have hrel : evIsRelease ev = true := by
                    dsimp only [evIsRelease]; rw [hev.2.1]; exact hev.2.2
                  rw [← findEvent_id_eq hev.1]
                  exact nat_eq_of_beq (bimpl_elim h1 hrel)
            subst ha3
            have hw0 : w0 = 3 := by
              cases hat.1.2 with
              | inl h1 => exact h1.2
              | inr h2 =>
                cases h2.1 with
                | intro ev hev =>
                  have hc : listAll (fun e => !e.label.isFence) brokenRsEvents = true := rfl
                  have hf := listAll_findEvent hc hev.1
                  rw [hev.2] at hf; exact Bool.noConfusion hf
            subst hw0
            have hw40 : w = 4 ∨ w = 0 := by
              have hc : listAll (fun p => Nat.beq p.1 4 || Nat.beq p.1 0)
                  brokenRsRfPs = true := rfl
              have h1 := listAll_mem_pair hc hat.2.2.1
              cases bool_or_elim h1 with
              | inl h4 => exact Or.inl (nat_eq_of_beq h4)
              | inr h0 => exact Or.inr (nat_eq_of_beq h0)
            cases hw40 with
            | inl hw4 => subst hw4; exact hnrs34 hat.2.1
            | inr hw0' =>
              subst hw0'
              cases hat.2.1.2 with
              | inl h30 => exact Nat.noConfusion h30
              | inr htc =>
                cases htc with
                | single hst => exact False.elim (hno_rmw 0 hst.2)
                | step hst _ => exact False.elim (hno_rmw _ hst.2)
  have hhb_no_sameLoc : ∀ a b,
      hb brokenRsGraph a b → sameLoc brokenRsGraph a b → False :=
    fun a b hhb hsl => no_hb_sameLoc_of_no_sw rfl hnoSw hwf.poTrans rfl hhb hsl
  have hnhb26 : ¬ hb brokenRsGraph 2 6 := fun h =>
    hhb_no_sameLoc 2 6 h
      ⟨⟨2, some 1, .write locX 42 .nonAtomic⟩, ⟨6, some 3, .read locX 0 .nonAtomic⟩,
        locX, rfl, rfl, rfl, rfl⟩
  have hnhb62 : ¬ hb brokenRsGraph 6 2 := fun h =>
    hhb_no_sameLoc 6 2 h
      ⟨⟨6, some 3, .read locX 0 .nonAtomic⟩, ⟨2, some 1, .write locX 42 .nonAtomic⟩,
        locX, rfl, rfl, rfl, rfl⟩
  have hrace : DataRace brokenRsGraph 2 6 := by
    refine ⟨⟨⟨2, some 1, .write locX 42 .nonAtomic⟩, rfl⟩,
      ⟨⟨6, some 3, .read locX 0 .nonAtomic⟩, rfl⟩,
      by decide, ?_, ?_,
      ⟨⟨2, some 1, .write locX 42 .nonAtomic⟩, rfl, rfl⟩,
      ⟨⟨6, some 3, .read locX 0 .nonAtomic⟩, rfl, rfl⟩,
      ⟨⟨2, some 1, .write locX 42 .nonAtomic⟩, ⟨6, some 3, .read locX 0 .nonAtomic⟩,
        locX, rfl, rfl, rfl, rfl⟩,
      Or.inl ⟨⟨2, some 1, .write locX 42 .nonAtomic⟩, rfl, rfl⟩,
      Or.inl ⟨⟨2, some 1, .write locX 42 .nonAtomic⟩, .nonAtomic, rfl, rfl, rfl⟩,
      hnhb26, hnhb62⟩
    · intro hi
      cases hi with
      | intro ev h =>
        dsimp only [brokenRsGraph, ExecGraph.findEvent?,
          brokenRsEvents, findEventInList] at h
        injection h.1 with q; subst q; exact Bool.noConfusion h.2
    · intro hi
      cases hi with
      | intro ev h =>
        dsimp only [brokenRsGraph, ExecGraph.findEvent?,
          brokenRsEvents, findEventInList] at h
        injection h.1 with q; subst q; exact Bool.noConfusion h.2
  have hhb_step : ∀ a b,
      Rel.union brokenRsGraph.po (sw brokenRsGraph) a b → a < b := by
    intro a b h
    cases h with
    | inl hp => exact rank_pairs_lt (fun x => x) rfl hp
    | inr hs => exact False.elim (hnoSw a b hs)
  have heco_step : ∀ a b,
      Rel.union brokenRsGraph.rf
        (Rel.union brokenRsGraph.mo (rb brokenRsGraph)) a b →
      brokenRsEcoRank a < brokenRsEcoRank b := by
    intro a b h
    cases h with
    | inl hrf => exact rank_pairs_lt brokenRsEcoRank rfl hrf
    | inr h =>
      cases h with
      | inl hmo => exact rank_pairs_lt brokenRsEcoRank rfl hmo
      | inr hrb => exact rank_rb_lt brokenRsEcoRank rfl hrb
  refine ⟨?_, hnrs34, hnoSw 3 5, hnhb26, hrace, fun hdrf => hdrf 2 6 hrace⟩
  constructor
  · exact hwf
  · exact coherence_of_ranks hwf (fun x => x) brokenRsEcoRank hhb_step heco_step
      (fun a b hhb hsl => False.elim (hhb_no_sameLoc a b hhb hsl))
  · exact atomicity_of_no_rmw hno_rmw
  · exact scConsistent_of_no_sc (no_sc_of_bool rfl)
  · apply acyclic_of_rank (fun x => x)
    intro a b h
    cases h with
    | inl hp => exact rank_pairs_lt (fun x => x) rfl hp
    | inr hr => exact rank_pairs_lt (fun x => x) rfl hr

/-! ## Section 7: Atomicity (`rmw ∩ (rb ; mo) = ∅`) Canaries -/

/-- Two concurrent RMWs on `locX` both reading from `init(x, 0)`. -/
def concurrentRmwEvents : List Event := [
  ⟨0, none, .init locX 0⟩,
  ⟨1, some 1, .rmw locX 0 1 .relaxed⟩,
  ⟨2, some 2, .rmw locX 0 2 .relaxed⟩
]

def concurrentRmwRfPs : List (EventId × EventId) := [(0, 1), (0, 2)]

def concurrentRmwGraph (mo sc : Rel EventId) : ExecGraph := {
  events := concurrentRmwEvents
  po := Rel.empty
  rf := relOfPairs concurrentRmwRfPs
  mo := mo
  sc := sc
}

/-- **Atomicity negative canary:** Two concurrent RMWs reading from the same
initial write `0` cannot both succeed under any `(mo, sc)` — whichever comes
second in `mo` violates `empty (rmwRel ∩ (rb ; mo))`. -/
theorem concurrent_rmw_same_rf_forbidden (mo sc : Rel EventId) :
    ¬ Rc11Consistent (concurrentRmwGraph mo sc) := by
  intro hcons
  let g := concurrentRmwGraph mo sc
  have hw1 : isWrite g 1 := ⟨⟨1, some 1, .rmw locX 0 1 .relaxed⟩, rfl, rfl⟩
  have hw2 : isWrite g 2 := ⟨⟨2, some 2, .rmw locX 0 2 .relaxed⟩, rfl, rfl⟩
  have hrmw1 : isRmw g 1 := ⟨⟨1, some 1, .rmw locX 0 1 .relaxed⟩, rfl, rfl⟩
  have hrmw2 : isRmw g 2 := ⟨⟨2, some 2, .rmw locX 0 2 .relaxed⟩, rfl, rfl⟩
  have hsl12 : sameLoc g 1 2 :=
    ⟨⟨1, some 1, .rmw locX 0 1 .relaxed⟩, ⟨2, some 2, .rmw locX 0 2 .relaxed⟩,
      locX, rfl, rfl, rfl, rfl⟩
  have hmo01 : g.mo 0 1 := by
    apply hcons.wf.moInitMinimal 0 1
    · exact ⟨⟨0, none, .init locX 0⟩, rfl, rfl⟩
    · exact hw1
    · intro hi
      cases hi with
      | intro ev h =>
        dsimp only [g, concurrentRmwGraph, ExecGraph.findEvent?,
          concurrentRmwEvents, findEventInList] at h
        injection h.1 with q; subst q; exact Bool.noConfusion h.2
    · exact ⟨⟨0, none, .init locX 0⟩, ⟨1, some 1, .rmw locX 0 1 .relaxed⟩,
        locX, rfl, rfl, rfl, rfl⟩
  have hmo02 : g.mo 0 2 := by
    apply hcons.wf.moInitMinimal 0 2
    · exact ⟨⟨0, none, .init locX 0⟩, rfl, rfl⟩
    · exact hw2
    · intro hi
      cases hi with
      | intro ev h =>
        dsimp only [g, concurrentRmwGraph, ExecGraph.findEvent?,
          concurrentRmwEvents, findEventInList] at h
        injection h.1 with q; subst q; exact Bool.noConfusion h.2
    · exact ⟨⟨0, none, .init locX 0⟩, ⟨2, some 2, .rmw locX 0 2 .relaxed⟩,
        locX, rfl, rfl, rfl, rfl⟩
  cases hcons.wf.moTotalPerLoc 1 2 hw1 hw2 hsl12 (by decide) with
  | inl hmo12 =>
    have hrb21 : rb g 2 1 := ⟨0, rfl, hmo01, by decide⟩
    exact hcons.atomicity 2 2 ⟨⟨hrmw2, rfl⟩, ⟨1, hrb21, hmo12⟩⟩
  | inr hmo21 =>
    have hrb12 : rb g 1 2 := ⟨0, rfl, hmo02, by decide⟩
    exact hcons.atomicity 1 1 ⟨⟨hrmw1, rfl⟩, ⟨2, hrb12, hmo21⟩⟩

/-- Chained RMWs (`0 -> 1 -> 2`) satisfy `Atomicity`, `Rc11Consistent`, and
`DataRaceFree`. -/
def chainedRmwEvents : List Event := [
  ⟨0, none, .init locX 0⟩,
  ⟨1, some 1, .rmw locX 0 1 .relaxed⟩,
  ⟨2, some 2, .rmw locX 1 2 .relaxed⟩
]

def chainedRmwRfPs : List (EventId × EventId) := [(0, 1), (1, 2)]
def chainedRmwMoPs : List (EventId × EventId) := [(0, 1), (0, 2), (1, 2)]

def chainedRmwGraph : ExecGraph := {
  events := chainedRmwEvents
  po := relOfPairs []
  rf := relOfPairs chainedRmwRfPs
  mo := relOfPairs chainedRmwMoPs
  sc := relOfPairs []
  futexSw := relOfPairs []
}

/-- **Atomicity positive canary:** Chained RMWs (`init -> rmw1 -> rmw2`) are
`Rc11Consistent` and `DataRaceFree`. -/
theorem chained_rmw_allowed :
    Rc11Consistent chainedRmwGraph ∧ DataRaceFree chainedRmwGraph := by
  have hwf : WellFormedExec chainedRmwGraph :=
    wfExec_of_boolCheck chainedRmwEvents [] chainedRmwRfPs chainedRmwMoPs [] [] rfl
  have hnoSw : ∀ a b, ¬ sw chainedRmwGraph a b := by
    intro a b h
    cases h with
    | inl ha => exact no_swAtomic_of_no_rel rfl a b ha
    | inr hf => exact Bool.noConfusion hf
  have hnoHb : ∀ a b, ¬ hb chainedRmwGraph a b := by
    intro a b h
    cases h with
    | single hs =>
      cases hs with
      | inl hp => exact Bool.noConfusion hp
      | inr hsw => exact hnoSw _ _ hsw
    | step hs _ =>
      cases hs with
      | inl hp => exact Bool.noConfusion hp
      | inr hsw => exact hnoSw _ _ hsw
  have heco_step : ∀ a b,
      Rel.union chainedRmwGraph.rf
        (Rel.union chainedRmwGraph.mo (rb chainedRmwGraph)) a b → a < b := by
    intro a b h
    cases h with
    | inl hrf => exact rank_pairs_lt (fun x => x) rfl hrf
    | inr h =>
      cases h with
      | inl hmo => exact rank_pairs_lt (fun x => x) rfl hmo
      | inr hrb => exact rank_rb_lt (fun x => x) rfl hrb
  constructor
  · constructor
    · exact hwf
    · exact coherence_of_ranks hwf (fun x => x) (fun x => x)
        (fun a b h => by
          cases h with
          | inl hp => exact False.elim (Bool.noConfusion hp)
          | inr hs => exact False.elim (hnoSw a b hs))
        heco_step
        (fun a b hhb _ => False.elim (hnoHb a b hhb))
    · exact atomicity_of_boolCheck (g := chainedRmwGraph) rfl rfl rfl
    · exact scConsistent_of_no_sc (no_sc_of_bool rfl)
    · apply acyclic_of_rank (fun x => x)
      intro a b h
      cases h with
      | inl hp => exact False.elim (Bool.noConfusion hp)
      | inr hr => exact rank_pairs_lt (fun x => x) rfl hr
  · exact drf_of_boolCheck [] (fun _ _ h => Bool.noConfusion h) rfl

/-! ## Section 8: Futex Wake -> Wait Synchronization Canaries -/

/-- Futex publication events:
- `0`: `init(x, 0)` (payload), `1`: `init(y, 0)` (futex word)
- T1: `2`: `write(x, 42, nonAtomic)` `-po->` `3`: `futexWake(y, 1)`
- T2: `4`: `futexWait(y, 0, 0)` (`rf 1 4`) `-po->`
  `5`: `read(x, rval, nonAtomic)`. -/
def futexEvents (rval : Val) : List Event := [
  ⟨0, none, .init locX 0⟩,
  ⟨1, none, .init locY 0⟩,
  ⟨2, some 1, .write locX 42 .nonAtomic⟩,
  ⟨3, some 1, .futexWake locY 1⟩,
  ⟨4, some 2, .futexWait locY 0 0⟩,
  ⟨5, some 2, .read locX rval .nonAtomic⟩
]

def futexPoPs : List (EventId × EventId) := [(2, 3), (4, 5)]
def futexFreshRfPs : List (EventId × EventId) := [(1, 4), (2, 5)]
def futexStaleRfPs : List (EventId × EventId) := [(1, 4), (0, 5)]
def futexMoPs : List (EventId × EventId) := [(0, 2)]
def futexSwPs : List (EventId × EventId) := [(3, 4)]

def futexSyncStaleGraph (mo sc : Rel EventId) : ExecGraph := {
  events := futexEvents 0
  po := relOfPairs futexPoPs
  rf := relOfPairs futexStaleRfPs
  mo := mo
  sc := sc
  futexSw := relOfPairs futexSwPs
}

def futexSyncFreshGraph : ExecGraph := {
  events := futexEvents 42
  po := relOfPairs futexPoPs
  rf := relOfPairs futexFreshRfPs
  mo := relOfPairs futexMoPs
  sc := relOfPairs []
  futexSw := relOfPairs futexSwPs
}

def futexSpuriousGraph : ExecGraph := {
  events := futexEvents 0
  po := relOfPairs futexPoPs
  rf := relOfPairs futexStaleRfPs
  mo := relOfPairs futexMoPs
  sc := relOfPairs []
  futexSw := relOfPairs []
}

/-- **Futex wake->wait synchronization canary:** Matched
`futexWake -> futexWait` (`futexSw`) establishes `sw` and `hb`, forbids stale
non-atomic payload reads for every `(mo, sc)`, and admits fresh
`Rc11Consistent ∧ DataRaceFree` execution. -/
theorem futex_wake_wait_sync_and_forbids_stale :
    (∀ mo sc, ¬ Rc11Consistent (futexSyncStaleGraph mo sc)) ∧
    Rc11Consistent futexSyncFreshGraph ∧
    DataRaceFree futexSyncFreshGraph := by
  refine ⟨?_, ?_, ?_⟩
  · intro mo sc hcons
    let g := futexSyncStaleGraph mo sc
    have hhb : hb g 2 5 :=
      Rel.tc.step (b := 3) (Or.inl rfl)
        (Rel.tc.step (b := 4) (Or.inr (Or.inr rfl))
          (Rel.tc.single (Or.inl rfl)))
    have hmo : g.mo 0 2 := by
      apply hcons.wf.moInitMinimal 0 2
      · exact ⟨⟨0, none, .init locX 0⟩, rfl, rfl⟩
      · exact ⟨⟨2, some 1, .write locX 42 .nonAtomic⟩, rfl, rfl⟩
      · intro hi
        cases hi with
        | intro ev h =>
          dsimp only [g, futexSyncStaleGraph, ExecGraph.findEvent?,
            futexEvents, findEventInList] at h
          injection h.1 with q; subst q; exact Bool.noConfusion h.2
      · exact ⟨⟨0, none, .init locX 0⟩, ⟨2, some 1, .write locX 42 .nonAtomic⟩,
          locX, rfl, rfl, rfl, rfl⟩
    have hrb : rb g 5 2 := ⟨0, rfl, hmo, by decide⟩
    exact hcons.coherence.1 2 ⟨5, hhb, Or.inr (Rel.tc.single (Or.inr (Or.inr hrb)))⟩
  · have hwf : WellFormedExec futexSyncFreshGraph :=
      wfExec_of_boolCheck (futexEvents 42) futexPoPs futexFreshRfPs
        futexMoPs [] futexSwPs rfl
    have hhb_step : ∀ a b,
        Rel.union futexSyncFreshGraph.po (sw futexSyncFreshGraph) a b → a < b := by
      intro a b h
      cases h with
      | inl hp => exact rank_pairs_lt (fun x => x) rfl hp
      | inr hs =>
        cases hs with
        | inl ha => exact False.elim (no_swAtomic_of_no_rel rfl a b ha)
        | inr hf => exact rank_pairs_lt (fun x => x) rfl hf
    have heco_step : ∀ a b,
        Rel.union futexSyncFreshGraph.rf
          (Rel.union futexSyncFreshGraph.mo (rb futexSyncFreshGraph)) a b → a < b := by
      intro a b h
      cases h with
      | inl hrf => exact rank_pairs_lt (fun x => x) rfl hrf
      | inr h =>
        cases h with
        | inl hmo => exact rank_pairs_lt (fun x => x) rfl hmo
        | inr hrb => exact rank_rb_lt (fun x => x) rfl hrb
    constructor
    · exact hwf
    · exact coherence_of_ranks hwf (fun x => x) (fun x => x) hhb_step heco_step
        (fun a b hhb _ => tc_rank_lt (fun x => x) hhb_step hhb)
    · exact atomicity_of_no_rmw (no_rmw_of_bool rfl)
    · exact scConsistent_of_no_sc (no_sc_of_bool rfl)
    · apply acyclic_of_rank (fun x => x)
      intro a b h
      cases h with
      | inl hp => exact rank_pairs_lt (fun x => x) rfl hp
      | inr hr => exact rank_pairs_lt (fun x => x) rfl hr
  · have hhb25 : hb futexSyncFreshGraph 2 5 :=
      Rel.tc.step (b := 3) (Or.inl rfl)
        (Rel.tc.step (b := 4) (Or.inr (Or.inr rfl))
          (Rel.tc.single (Or.inl rfl)))
    apply drf_of_boolCheck [(2, 5)]
    · intro a b hin
      have h25 := pairIn_singleton_elim hin
      rw [h25.1, h25.2]; exact hhb25
    · rfl

/-- **Futex spurious-wakeup canary:** Without a matching `futexSw` edge, a
spurious wakeup establishes no `hb` and admits a concrete non-atomic `DataRace`
(`¬ DataRaceFree`). -/
theorem futex_spurious_wake_races :
    Rc11Consistent futexSpuriousGraph ∧
    ¬ hb futexSpuriousGraph 2 5 ∧
    DataRace futexSpuriousGraph 2 5 ∧
    ¬ DataRaceFree futexSpuriousGraph := by
  have hwf : WellFormedExec futexSpuriousGraph :=
    wfExec_of_boolCheck (futexEvents 0) futexPoPs futexStaleRfPs
      futexMoPs [] [] rfl
  have hnoSw : ∀ a b, ¬ sw futexSpuriousGraph a b := by
    intro a b h
    cases h with
    | inl ha => exact no_swAtomic_of_no_rel rfl a b ha
    | inr hf => exact Bool.noConfusion hf
  have hhb_no_sameLoc : ∀ a b,
      hb futexSpuriousGraph a b → sameLoc futexSpuriousGraph a b → False :=
    fun a b hhb hsl => no_hb_sameLoc_of_no_sw rfl hnoSw hwf.poTrans rfl hhb hsl
  have hnhb25 : ¬ hb futexSpuriousGraph 2 5 := fun h =>
    hhb_no_sameLoc 2 5 h
      ⟨⟨2, some 1, .write locX 42 .nonAtomic⟩, ⟨5, some 2, .read locX 0 .nonAtomic⟩,
        locX, rfl, rfl, rfl, rfl⟩
  have hnhb52 : ¬ hb futexSpuriousGraph 5 2 := fun h =>
    hhb_no_sameLoc 5 2 h
      ⟨⟨5, some 2, .read locX 0 .nonAtomic⟩, ⟨2, some 1, .write locX 42 .nonAtomic⟩,
        locX, rfl, rfl, rfl, rfl⟩
  have hrace : DataRace futexSpuriousGraph 2 5 := by
    refine ⟨⟨⟨2, some 1, .write locX 42 .nonAtomic⟩, rfl⟩,
      ⟨⟨5, some 2, .read locX 0 .nonAtomic⟩, rfl⟩,
      by decide, ?_, ?_,
      ⟨⟨2, some 1, .write locX 42 .nonAtomic⟩, rfl, rfl⟩,
      ⟨⟨5, some 2, .read locX 0 .nonAtomic⟩, rfl, rfl⟩,
      ⟨⟨2, some 1, .write locX 42 .nonAtomic⟩, ⟨5, some 2, .read locX 0 .nonAtomic⟩,
        locX, rfl, rfl, rfl, rfl⟩,
      Or.inl ⟨⟨2, some 1, .write locX 42 .nonAtomic⟩, rfl, rfl⟩,
      Or.inl ⟨⟨2, some 1, .write locX 42 .nonAtomic⟩, .nonAtomic, rfl, rfl, rfl⟩,
      hnhb25, hnhb52⟩
    · intro hi
      cases hi with
      | intro ev h =>
        dsimp only [futexSpuriousGraph, ExecGraph.findEvent?,
          futexEvents, findEventInList] at h
        injection h.1 with q; subst q; exact Bool.noConfusion h.2
    · intro hi
      cases hi with
      | intro ev h =>
        dsimp only [futexSpuriousGraph, ExecGraph.findEvent?,
          futexEvents, findEventInList] at h
        injection h.1 with q; subst q; exact Bool.noConfusion h.2
  have hhb_step : ∀ a b,
      Rel.union futexSpuriousGraph.po (sw futexSpuriousGraph) a b → a < b := by
    intro a b h
    cases h with
    | inl hp => exact rank_pairs_lt (fun x => x) rfl hp
    | inr hs => exact False.elim (hnoSw a b hs)
  have heco_step : ∀ a b,
      Rel.union futexSpuriousGraph.rf
        (Rel.union futexSpuriousGraph.mo (rb futexSpuriousGraph)) a b →
      mpWeakEcoRank a < mpWeakEcoRank b := by
    intro a b h
    cases h with
    | inl hrf => exact rank_pairs_lt mpWeakEcoRank rfl hrf
    | inr h =>
      cases h with
      | inl hmo => exact rank_pairs_lt mpWeakEcoRank rfl hmo
      | inr hrb => exact rank_rb_lt mpWeakEcoRank rfl hrb
  refine ⟨?_, hnhb25, hrace, fun hdrf => hdrf 2 5 hrace⟩
  constructor
  · exact hwf
  · exact coherence_of_ranks hwf (fun x => x) mpWeakEcoRank hhb_step heco_step
      (fun a b hhb hsl => False.elim (hhb_no_sameLoc a b hhb hsl))
  · exact atomicity_of_no_rmw (no_rmw_of_bool rfl)
  · exact scConsistent_of_no_sc (no_sc_of_bool rfl)
  · apply acyclic_of_rank (fun x => x)
    intro a b h
    cases h with
    | inl hp => exact rank_pairs_lt (fun x => x) rfl hp
    | inr hr => exact rank_pairs_lt (fun x => x) rfl hr

/-! ## Section 9: Additional Coverage Witnesses (Non-Empty SC Order, Fences,
Same-Thread Release Sequence) -/

/-- SB (SeqCst) with sequentially consistent interleaved outcome
`r_x = 0, r_y = 1` (T2 executes before T1 in `g.sc`):
- `0`: `init(x, 0)`, `1`: `init(y, 0)`
- T2: `2`: `write(y, 1, seqCst)` `-po->` `3`: `read(x, 0, seqCst)` (`rf 0 3`)
- T1: `4`: `write(x, 1, seqCst)` `-po->` `5`: `read(y, 1, seqCst)`
  (`rf 2 5`). -/
def sbSeqCstInterleavedEvents : List Event := [
  ⟨0, none, .init locX 0⟩,
  ⟨1, none, .init locY 0⟩,
  ⟨2, some 2, .write locY 1 .seqCst⟩,
  ⟨3, some 2, .read locX 0 .seqCst⟩,
  ⟨4, some 1, .write locX 1 .seqCst⟩,
  ⟨5, some 1, .read locY 1 .seqCst⟩
]

def sbScIntPoPs : List (EventId × EventId) := [(2, 3), (4, 5)]
def sbScIntRfPs : List (EventId × EventId) := [(0, 3), (2, 5)]
def sbScIntMoPs : List (EventId × EventId) := [(0, 4), (1, 2)]
def sbScIntScPs : List (EventId × EventId) :=
  [(2, 3), (2, 4), (2, 5), (3, 4), (3, 5), (4, 5)]

def sbSeqCstInterleavedGraph : ExecGraph := {
  events := sbSeqCstInterleavedEvents
  po := relOfPairs sbScIntPoPs
  rf := relOfPairs sbScIntRfPs
  mo := relOfPairs sbScIntMoPs
  sc := relOfPairs sbScIntScPs
  futexSw := relOfPairs []
}

/-- **SB (SeqCst) positive witness with non-empty total SC order `g.sc`:**
Confirms `ScConsistent` (`Rel.acyclic (psc g) ∧ Rel.sub (psc g) g.sc`) is
satisfiable for sequentially consistent interleaved outcomes
(`r_x = 0, r_y = 1`). -/
theorem sb_seqcst_allows_interleaved :
    Rc11Consistent sbSeqCstInterleavedGraph ∧
    DataRaceFree sbSeqCstInterleavedGraph ∧
    sbSeqCstInterleavedGraph.sc 2 3 ∧
    sbSeqCstInterleavedGraph.sc 3 4 ∧
    sbSeqCstInterleavedGraph.sc 4 5 := by
  have hwf : WellFormedExec sbSeqCstInterleavedGraph :=
    wfExec_of_boolCheck sbSeqCstInterleavedEvents sbScIntPoPs sbScIntRfPs
      sbScIntMoPs sbScIntScPs [] rfl
  have hnoFence : ∀ a, ¬ isFence sbSeqCstInterleavedGraph a := by
    intro a hf
    cases hf with
    | intro ev h =>
      have hc : listAll (fun e => !e.label.isFence) sbSeqCstInterleavedEvents = true := rfl
      have h1 := listAll_findEvent hc h.1
      rw [h.2] at h1; exact Bool.noConfusion h1
  have hnoRmw : ∀ a, ¬ isRmw sbSeqCstInterleavedGraph a := no_rmw_of_bool rfl
  have hsw_lt : ∀ a b, sw sbSeqCstInterleavedGraph a b → a < b := by
    intro a b hsw
    cases hsw with
    | inr hf => exact False.elim (Bool.noConfusion hf)
    | inl hat =>
      cases hat with
      | intro w0 hat =>
        cases hat with
        | intro w hat =>
          cases hat with
          | intro r hat =>
            have ha_eq : w0 = a := by
              cases hat.1.2 with
              | inl h1 => exact h1.2
              | inr h2 => exact False.elim (hnoFence a h2.1)
            have hb_eq : r = b := by
              cases hat.2.2.2.2 with
              | inl h1 => exact h1.2
              | inr h2 => exact False.elim (hnoFence b h2.2.2)
            subst ha_eq; subst hb_eq
            have hrf_lt : w < r := rank_pairs_lt (fun z => z) rfl hat.2.2.1
            cases hat.2.1.2 with
            | inl heq => rw [heq]; exact hrf_lt
            | inr htc =>
              cases htc with
              | single hst => exact False.elim (hnoRmw _ hst.2)
              | step hst _ => exact False.elim (hnoRmw _ hst.2)
  have hhb_step : ∀ a b,
      Rel.union sbSeqCstInterleavedGraph.po (sw sbSeqCstInterleavedGraph) a b → a < b := by
    intro a b h
    cases h with
    | inl hp => exact rank_pairs_lt (fun x => x) rfl hp
    | inr hs => exact hsw_lt a b hs
  have heco_step : ∀ a b,
      Rel.union sbSeqCstInterleavedGraph.rf
        (Rel.union sbSeqCstInterleavedGraph.mo (rb sbSeqCstInterleavedGraph)) a b → a < b := by
    intro a b h
    cases h with
    | inl hrf => exact rank_pairs_lt (fun x => x) rfl hrf
    | inr h =>
      cases h with
      | inl hmo => exact rank_pairs_lt (fun x => x) rfl hmo
      | inr hrb => exact rank_rb_lt (fun x => x) rfl hrb
  have hscb_lt : ∀ a b, scb sbSeqCstInterleavedGraph a b → a < b := by
    intro a b hscb
    cases hscb with
    | inl hp => exact rank_pairs_lt (fun x => x) rfl hp
    | inr h =>
      cases h with
      | inl hcomp =>
        cases hcomp with
        | intro x hx =>
          cases hx.2 with
          | intro y hy =>
            exact Nat.lt_trans (rank_pairs_lt (fun z => z) rfl hx.1.1)
              (Nat.lt_trans (tc_rank_lt (fun z => z) hhb_step hy.1)
                (rank_pairs_lt (fun z => z) rfl hy.2.1))
      | inr h =>
        cases h with
        | inl hhbl => exact tc_rank_lt (fun x => x) hhb_step hhbl.1
        | inr h =>
          cases h with
          | inl hmo => exact rank_pairs_lt (fun x => x) rfl hmo
          | inr hrb => exact rank_rb_lt (fun x => x) rfl hrb
  have hpsc_lt : ∀ a b, psc sbSeqCstInterleavedGraph a b → a < b := by
    intro a b hp
    cases hp with
    | inr hf => exact False.elim (hnoFence a hf.1.1)
    | inl hbase =>
      cases hbase with
      | intro x hx =>
        cases hx.2 with
        | intro y hy =>
          have hax : a = x := by
            cases hx.1 with
            | inl h => exact h.2
            | inr h => exact False.elim (hnoFence a h.1.1)
          have hyb : y = b := by
            cases hy.2 with
            | inl h => exact h.2
            | inr h => exact False.elim (hnoFence b h.2.1)
          subst hax; subst hyb
          exact hscb_lt _ _ hy.1
  have hpsc_sub_sc : Rel.sub (psc sbSeqCstInterleavedGraph) sbSeqCstInterleavedGraph.sc := by
    intro a b hp
    have hlt : a < b := hpsc_lt a b hp
    have hne : a ≠ b := fun heq => by subst heq; exact Nat.lt_irrefl a hlt
    have hsca : isSeqCst sbSeqCstInterleavedGraph a := by
      cases hp with
      | inr hf => exact hf.1.2
      | inl hbase =>
        cases hbase with
        | intro x hx =>
          cases hx.1 with
          | inl h => exact h.1
          | inr h => exact h.1.2
    have hscb : isSeqCst sbSeqCstInterleavedGraph b := by
      cases hp with
      | inr hf => exact hf.2.1.2
      | inl hbase =>
        cases hbase with
        | intro x hx =>
          cases hx.2 with
          | intro y hy =>
            cases hy.2 with
            | inl h => exact h.1
            | inr h => exact h.2.2
    cases hwf.scTotal a b hsca hscb hne with
    | inl hab => exact hab
    | inr hba =>
      have hba_lt : b < a := rank_pairs_lt (fun x => x) rfl hba
      exact False.elim (Nat.lt_irrefl a (Nat.lt_trans hlt hba_lt))
  refine ⟨?_, ?_, rfl, rfl, rfl⟩
  · constructor
    · exact hwf
    · exact coherence_of_ranks hwf (fun x => x) (fun x => x) hhb_step heco_step
        (fun a b hhb _ => tc_rank_lt (fun x => x) hhb_step hhb)
    · exact atomicity_of_no_rmw hnoRmw
    · exact ⟨acyclic_of_rank (fun x => x) hpsc_lt, hpsc_sub_sc⟩
    · apply acyclic_of_rank (fun x => x)
      intro a b h
      cases h with
      | inl hp => exact rank_pairs_lt (fun x => x) rfl hp
      | inr hr => exact rank_pairs_lt (fun x => x) rfl hr
  · exact drf_of_boolCheck [] (fun _ _ h => Bool.noConfusion h) rfl

/-- Fence-based Message Passing (`fence(Release)` + `write(Relaxed)` ->
`read(Relaxed)` + `fence(Acquire)`): exercises both fence branches of
`swReleaseSide` and `swAcquireSide`. -/
def fenceMpEvents : List Event := [
  ⟨0, none, .init locX 0⟩,
  ⟨1, none, .init locY 0⟩,
  ⟨2, some 1, .write locX 42 .nonAtomic⟩,
  ⟨3, some 1, .fence .release⟩,
  ⟨4, some 1, .write locY 1 .relaxed⟩,
  ⟨5, some 2, .read locY 1 .relaxed⟩,
  ⟨6, some 2, .fence .acquire⟩,
  ⟨7, some 2, .read locX 0 .nonAtomic⟩
]

def fenceMpPoPs : List (EventId × EventId) :=
  [(2, 3), (3, 4), (2, 4), (5, 6), (6, 7), (5, 7)]

def fenceMpRfPs : List (EventId × EventId) := [(4, 5), (0, 7)]

def fenceMpGraph (mo sc : Rel EventId) : ExecGraph := {
  events := fenceMpEvents
  po := relOfPairs fenceMpPoPs
  rf := relOfPairs fenceMpRfPs
  mo := mo
  sc := sc
}

/-- **Release-fence -> Acquire-fence synchronization canary:**
`fence(Release); W_rlx(y,1)` synchronizes-with `R_rlx(y,1); fence(Acquire)`
(`sw 3 6`), establishes `hb 2 7`, and forbids stale payload read `0` for all
`(mo, sc)`. -/
theorem fence_rel_acq_establishes_sw_and_forbids_stale (mo sc : Rel EventId) :
    sw (fenceMpGraph mo sc) 3 6 ∧
    hb (fenceMpGraph mo sc) 2 7 ∧
    ¬ Rc11Consistent (fenceMpGraph mo sc) := by
  let g := fenceMpGraph mo sc
  have hsw : sw g 3 6 := by
    left
    refine ⟨4, 4, 5, ?_, ?_, rfl, ?_⟩
    · exact ⟨⟨⟨3, some 1, .fence .release⟩, .release, rfl, rfl, rfl⟩,
        Or.inr ⟨⟨⟨3, some 1, .fence .release⟩, rfl, rfl⟩, rfl,
          ⟨⟨⟨4, some 1, .write locY 1 .relaxed⟩, rfl, rfl⟩,
           ⟨⟨4, some 1, .write locY 1 .relaxed⟩, .relaxed, rfl, rfl, rfl⟩⟩⟩⟩
    · exact ⟨⟨⟨⟨4, some 1, .write locY 1 .relaxed⟩, rfl, rfl⟩,
          ⟨⟨4, some 1, .write locY 1 .relaxed⟩, .relaxed, rfl, rfl, rfl⟩⟩,
        Or.inl rfl⟩
    · exact ⟨⟨⟨6, some 2, .fence .acquire⟩, .acquire, rfl, rfl, rfl⟩,
        Or.inr ⟨⟨⟨⟨5, some 2, .read locY 1 .relaxed⟩, rfl, rfl⟩,
          ⟨⟨5, some 2, .read locY 1 .relaxed⟩, .relaxed, rfl, rfl, rfl⟩⟩,
          rfl, ⟨⟨6, some 2, .fence .acquire⟩, rfl, rfl⟩⟩⟩
  have hhb : hb g 2 7 :=
    Rel.tc.step (b := 3) (Or.inl rfl)
      (Rel.tc.step (b := 6) (Or.inr hsw)
        (Rel.tc.single (Or.inl rfl)))
  refine ⟨hsw, hhb, ?_⟩
  intro hcons
  have hmo : g.mo 0 2 := by
    apply hcons.wf.moInitMinimal 0 2
    · exact ⟨⟨0, none, .init locX 0⟩, rfl, rfl⟩
    · exact ⟨⟨2, some 1, .write locX 42 .nonAtomic⟩, rfl, rfl⟩
    · intro hi
      cases hi with
      | intro ev h =>
        dsimp only [g, fenceMpGraph, ExecGraph.findEvent?,
          fenceMpEvents, findEventInList] at h
        injection h.1 with q; subst q; exact Bool.noConfusion h.2
    · exact ⟨⟨0, none, .init locX 0⟩, ⟨2, some 1, .write locX 42 .nonAtomic⟩,
        locX, rfl, rfl, rfl, rfl⟩
  have hrb : rb g 7 2 := ⟨0, rfl, hmo, by decide⟩
  exact hcons.coherence.1 2 ⟨7, hhb, Or.inr (Rel.tc.single (Or.inr (Or.inr hrb)))⟩

/-- Same-thread same-location non-RMW write breaking a release sequence
(C++20 `P0982R1` negative):
- `0`: `init(x, 0)`, `1`: `init(y, 0)`
- T1: `2`: `write(x, 42, nonAtomic)` -> `3`: `write(y, 1, release)` ->
  `4`: `write(y, 2, relaxed)`
- T2: `5`: `read(y, 2, acquire)` (`rf 4 5`) -> `6`: `read(x, 0, nonAtomic)`. -/
def sameThreadRsEvents : List Event := [
  ⟨0, none, .init locX 0⟩,
  ⟨1, none, .init locY 0⟩,
  ⟨2, some 1, .write locX 42 .nonAtomic⟩,
  ⟨3, some 1, .write locY 1 .release⟩,
  ⟨4, some 1, .write locY 2 .relaxed⟩,
  ⟨5, some 2, .read locY 2 .acquire⟩,
  ⟨6, some 2, .read locX 0 .nonAtomic⟩
]

def sameThreadRsPoPs : List (EventId × EventId) :=
  [(2, 3), (3, 4), (2, 4), (5, 6)]

def sameThreadRsRfPs : List (EventId × EventId) := [(4, 5), (0, 6)]

def sameThreadRsMoPs : List (EventId × EventId) :=
  [(0, 2), (1, 3), (1, 4), (3, 4)]

def sameThreadRsGraph : ExecGraph := {
  events := sameThreadRsEvents
  po := relOfPairs sameThreadRsPoPs
  rf := relOfPairs sameThreadRsRfPs
  mo := relOfPairs sameThreadRsMoPs
  sc := relOfPairs []
  futexSw := relOfPairs []
}

/-- **Same-thread non-RMW write breaks `rs` (C++20 `P0982R1`):** Under
C++20 / Rust `P0982R1`, a same-thread same-location Relaxed non-RMW write (`4`)
after a Release write (`3`) does NOT extend `rs 3 4`, does NOT establish
`sw 3 5` or `hb 2 6`, makes the stale payload read `0` `Rc11Consistent`, and
exhibits a concrete `DataRace` on the non-atomic payload (`¬ DataRaceFree`). -/
theorem same_thread_write_breaks_rs :
    Rc11Consistent sameThreadRsGraph ∧
    ¬ rs sameThreadRsGraph 3 4 ∧
    ¬ sw sameThreadRsGraph 3 5 ∧
    ¬ hb sameThreadRsGraph 2 6 ∧
    DataRace sameThreadRsGraph 2 6 ∧
    ¬ DataRaceFree sameThreadRsGraph := by
  have hwf : WellFormedExec sameThreadRsGraph :=
    wfExec_of_boolCheck sameThreadRsEvents sameThreadRsPoPs sameThreadRsRfPs
      sameThreadRsMoPs [] [] rfl
  have hno_rmw : ∀ a, ¬ isRmw sameThreadRsGraph a := no_rmw_of_bool rfl
  have hnrs34 : ¬ rs sameThreadRsGraph 3 4 := by
    intro hrs
    cases hrs.2 with
    | inl h34 => exact False.elim (by cases h34)
    | inr htc =>
      cases htc with
      | single hst => exact False.elim (hno_rmw 4 hst.2)
      | step hst _ => exact False.elim (hno_rmw _ hst.2)
  have hnoSw : ∀ a b, ¬ sw sameThreadRsGraph a b := by
    intro a b hsw
    cases hsw with
    | inr hf => exact Bool.noConfusion hf
    | inl hat =>
      cases hat with
      | intro w0 hat =>
        cases hat with
        | intro w hat =>
          cases hat with
          | intro r hat =>
            have ha3 : a = 3 := by
              cases hat.1.1 with
              | intro ev hev =>
                cases hev with
                | intro ord hev =>
                  have hc : listAll (fun e => bimpl (evIsRelease e) (Nat.beq e.id 3))
                      sameThreadRsEvents = true := rfl
                  have h1 := listAll_findEvent hc hev.1
                  have hrel : evIsRelease ev = true := by
                    dsimp only [evIsRelease]; rw [hev.2.1]; exact hev.2.2
                  rw [← findEvent_id_eq hev.1]
                  exact nat_eq_of_beq (bimpl_elim h1 hrel)
            subst ha3
            have hw0 : w0 = 3 := by
              cases hat.1.2 with
              | inl h1 => exact h1.2
              | inr h2 =>
                cases h2.1 with
                | intro ev hev =>
                  have hc : listAll (fun e => !e.label.isFence) sameThreadRsEvents = true := rfl
                  have hf := listAll_findEvent hc hev.1
                  rw [hev.2] at hf; exact Bool.noConfusion hf
            subst hw0
            have hw3 : w = 3 := by
              cases hat.2.1.2 with
              | inl heq => exact heq.symm
              | inr htc =>
                cases htc with
                | single hst => exact False.elim (hno_rmw _ hst.2)
                | step hst _ => exact False.elim (hno_rmw _ hst.2)
            subst hw3
            have hc : listAll (fun p => !Nat.beq p.1 3) sameThreadRsRfPs = true := rfl
            have h1 := listAll_mem_pair hc hat.2.2.1
            exact Bool.noConfusion h1
  have hnhb26 : ¬ hb sameThreadRsGraph 2 6 := fun h =>
    Bool.noConfusion (hb_subset_po_of_no_sw hnoSw hwf.poTrans h)
  have hnhb62 : ¬ hb sameThreadRsGraph 6 2 := fun h =>
    Bool.noConfusion (hb_subset_po_of_no_sw hnoSw hwf.poTrans h)
  have hrace : DataRace sameThreadRsGraph 2 6 := by
    refine ⟨⟨⟨2, some 1, .write locX 42 .nonAtomic⟩, rfl⟩,
      ⟨⟨6, some 2, .read locX 0 .nonAtomic⟩, rfl⟩,
      by decide, ?_, ?_,
      ⟨⟨2, some 1, .write locX 42 .nonAtomic⟩, rfl, rfl⟩,
      ⟨⟨6, some 2, .read locX 0 .nonAtomic⟩, rfl, rfl⟩,
      ⟨⟨2, some 1, .write locX 42 .nonAtomic⟩, ⟨6, some 2, .read locX 0 .nonAtomic⟩,
        locX, rfl, rfl, rfl, rfl⟩,
      Or.inl ⟨⟨2, some 1, .write locX 42 .nonAtomic⟩, rfl, rfl⟩,
      Or.inl ⟨⟨2, some 1, .write locX 42 .nonAtomic⟩, .nonAtomic, rfl, rfl, rfl⟩,
      hnhb26, hnhb62⟩
    · intro hi
      cases hi with
      | intro ev h =>
        dsimp only [sameThreadRsGraph, ExecGraph.findEvent?,
          sameThreadRsEvents, findEventInList] at h
        injection h.1 with q; subst q; exact Bool.noConfusion h.2
    · intro hi
      cases hi with
      | intro ev h =>
        dsimp only [sameThreadRsGraph, ExecGraph.findEvent?,
          sameThreadRsEvents, findEventInList] at h
        injection h.1 with q; subst q; exact Bool.noConfusion h.2
  have hhb_step : ∀ a b,
      Rel.union sameThreadRsGraph.po (sw sameThreadRsGraph) a b → a < b := by
    intro a b h
    cases h with
    | inl hp => exact rank_pairs_lt (fun x => x) rfl hp
    | inr hs => exact False.elim (hnoSw a b hs)
  have heco_step : ∀ a b,
      Rel.union sameThreadRsGraph.rf
        (Rel.union sameThreadRsGraph.mo (rb sameThreadRsGraph)) a b →
      brokenRsEcoRank a < brokenRsEcoRank b := by
    intro a b h
    cases h with
    | inl hrf => exact rank_pairs_lt brokenRsEcoRank rfl hrf
    | inr h =>
      cases h with
      | inl hmo => exact rank_pairs_lt brokenRsEcoRank rfl hmo
      | inr hrb => exact rank_rb_lt brokenRsEcoRank rfl hrb
  have hhbLoc_eco : ∀ a b,
      hb sameThreadRsGraph a b → sameLoc sameThreadRsGraph a b →
      brokenRsEcoRank a < brokenRsEcoRank b := by
    intro a b hhb hsl
    have hpo := hb_subset_po_of_no_sw hnoSw hwf.poTrans hhb
    have hcheck : listAll (fun p =>
      match findEventInList sameThreadRsEvents p.1,
            findEventInList sameThreadRsEvents p.2 with
      | some e1, some e2 =>
        bimpl (optNatEqSome e1.label.loc? e2.label.loc?)
          (Nat.blt (brokenRsEcoRank p.1) (brokenRsEcoRank p.2))
      | _, _ => false) sameThreadRsPoPs = true := rfl
    have hc := listAll_mem_pair hcheck hpo
    cases hsl with
    | intro e1 hsl =>
      cases hsl with
      | intro e2 hsl =>
        cases hsl with
        | intro l hsl =>
          have q1 := hsl.1; have q2 := hsl.2.1
          dsimp only [sameThreadRsGraph, ExecGraph.findEvent?] at q1 q2
          rw [q1, q2] at hc
          dsimp only at hc
          rw [hsl.2.2.1, hsl.2.2.2] at hc
          exact nat_lt_of_blt (bimpl_elim hc optNatEqSome_of_eq)
  refine ⟨?_, hnrs34, hnoSw 3 5, hnhb26, hrace, fun hdrf => hdrf 2 6 hrace⟩
  constructor
  · exact hwf
  · exact coherence_of_ranks hwf (fun x => x) brokenRsEcoRank hhb_step heco_step
      hhbLoc_eco
  · exact atomicity_of_no_rmw hno_rmw
  · exact scConsistent_of_no_sc (no_sc_of_bool rfl)
  · apply acyclic_of_rank (fun x => x)
    intro a b h
    cases h with
    | inl hp => exact rank_pairs_lt (fun x => x) rfl hp
    | inr hr => exact rank_pairs_lt (fun x => x) rfl hr

/-! ## Section 10: `SeqCst` Mixed With `Relaxed` (MP With `SeqCst` Data and
`Relaxed` Flag) -/

/-- MP with `SeqCst` data and `Relaxed` flag, weak outcome
`r_flag = 1, r_data = 0`:
- `0`: `init(x, 0)`, `1`: `init(y, 0)`
- T1: `2`: `write(x, 1, seqCst)` `-po->` `3`: `write(y, 1, relaxed)`
- T2: `4`: `read(y, 1, relaxed)` (`rf 3 4`) `-po->` `5`: `read(x, 0, seqCst)`
  (`rf 0 5`).

`g.sc` orders the stale read before the write (`sc 5 2`). -/
def mpScDataRlxFlagEvents : List Event := [
  ⟨0, none, .init locX 0⟩,
  ⟨1, none, .init locY 0⟩,
  ⟨2, some 1, .write locX 1 .seqCst⟩,
  ⟨3, some 1, .write locY 1 .relaxed⟩,
  ⟨4, some 2, .read locY 1 .relaxed⟩,
  ⟨5, some 2, .read locX 0 .seqCst⟩
]

def mpScRlxPoPs : List (EventId × EventId) := [(2, 3), (4, 5)]
def mpScRlxRfPs : List (EventId × EventId) := [(3, 4), (0, 5)]
def mpScRlxMoPs : List (EventId × EventId) := [(0, 2), (1, 3)]
def mpScRlxScPs : List (EventId × EventId) := [(5, 2)]

def mpScDataRlxFlagGraph : ExecGraph := {
  events := mpScDataRlxFlagEvents
  po := relOfPairs mpScRlxPoPs
  rf := relOfPairs mpScRlxRfPs
  mo := relOfPairs mpScRlxMoPs
  sc := relOfPairs mpScRlxScPs
  futexSw := relOfPairs []
}

/-- `eco` rank: `rb 5 2` places the stale read before the `SeqCst` write. -/
private def mpScRlxEcoRank : EventId → Nat
  | 0 => 0
  | 1 => 0
  | 5 => 1
  | 3 => 1
  | 2 => 2
  | 4 => 2
  | _ => 3

/-- `scb` rank: `po 4 5`, `rb 5 2`, and `po 2 3` all ascend. -/
private def mpScRlxScbRank : EventId → Nat
  | 0 => 0
  | 1 => 0
  | 4 => 0
  | 5 => 1
  | 2 => 2
  | 3 => 3
  | _ => 4

/-- **`SeqCst` data with `Relaxed` flag admits the weak outcome:** the
`Relaxed` `rf 3 4` edge is not `sw`, so there is no `hb` and no `psc` edge
from the `SeqCst` write `2` to the `SeqCst` read `5`. The only `psc` edge
between them is `rb 5 2`, and `r_flag = 1, r_data = 0` is `Rc11Consistent`
and `DataRaceFree` with `sc 5 2`. An operational model that orders `SeqCst`
events by execution cannot produce this execution, because `po ∪ rf` forces
`2` to execute before `5`. -/
theorem mp_sc_data_rlx_flag_allows_weak_drf :
    Rc11Consistent mpScDataRlxFlagGraph ∧
    DataRaceFree mpScDataRlxFlagGraph ∧
    mpScDataRlxFlagGraph.sc 5 2 ∧
    ¬ hb mpScDataRlxFlagGraph 2 5 := by
  have hwf : WellFormedExec mpScDataRlxFlagGraph :=
    wfExec_of_boolCheck mpScDataRlxFlagEvents mpScRlxPoPs mpScRlxRfPs
      mpScRlxMoPs mpScRlxScPs [] rfl
  have hnoFence : ∀ a, ¬ isFence mpScDataRlxFlagGraph a := by
    intro a hf
    cases hf with
    | intro ev h =>
      have hc : listAll (fun e => !e.label.isFence) mpScDataRlxFlagEvents = true := rfl
      have h1 := listAll_findEvent hc h.1
      rw [h.2] at h1; exact Bool.noConfusion h1
  have hnoRmw : ∀ a, ¬ isRmw mpScDataRlxFlagGraph a := no_rmw_of_bool rfl
  have hnoSw : ∀ a b, ¬ sw mpScDataRlxFlagGraph a b := by
    intro a b hsw
    cases hsw with
    | inr hf => exact Bool.noConfusion hf
    | inl hat =>
      cases hat with
      | intro w0 hat =>
        cases hat with
        | intro w hat =>
          cases hat with
          | intro r hat =>
            have ha_eq : w0 = a := by
              cases hat.1.2 with
              | inl h1 => exact h1.2
              | inr h2 => exact False.elim (hnoFence a h2.1)
            have hb_eq : r = b := by
              cases hat.2.2.2.2 with
              | inl h1 => exact h1.2
              | inr h2 => exact False.elim (hnoFence b h2.2.2)
            subst ha_eq; subst hb_eq
            -- The `Relaxed` read `4` is not an acquire event.
            have hr4 : r ≠ 4 := by
              intro hr
              cases hat.2.2.2.1 with
              | intro ev hacq =>
                cases hacq with
                | intro ord hacq =>
                  have hc : listAll (fun e => !evIsAcquire e || !Nat.beq e.id 4)
                      mpScDataRlxFlagEvents = true := rfl
                  have h1 := listAll_findEvent hc hacq.1
                  dsimp only [evIsAcquire] at h1
                  rw [hacq.2.1] at h1; dsimp only at h1; rw [hacq.2.2] at h1
                  have hid : ev.id = r := findEvent_id_eq hacq.1
                  rw [hid, hr] at h1
                  exact Bool.noConfusion h1
            -- So `rf w r` is `rf 0 5`: it reads from `init(x)`.
            have hw0 : w = 0 := by
              have hc : listAll (fun p => Nat.beq p.2 4 || Nat.beq p.1 0)
                  mpScRlxRfPs = true := rfl
              cases bool_or_elim (listAll_mem_pair hc hat.2.2.1) with
              | inl hbeq => exact False.elim (hr4 (nat_eq_of_beq hbeq))
              | inr hbeq => exact nat_eq_of_beq hbeq
            subst hw0
            have hw0_eq : w0 = 0 := by
              cases hat.2.1.2 with
              | inl heq => exact heq
              | inr htc =>
                cases htc with
                | single hst => exact False.elim (hnoRmw _ hst.2)
                | step hst _ => exact False.elim (hnoRmw _ hst.2)
            -- `init(x)` is not a release event.
            cases hat.1.1 with
            | intro ev hrel =>
              cases hrel with
              | intro ord hrel =>
                have hc : listAll (fun e => !evIsRelease e || !Nat.beq e.id 0)
                    mpScDataRlxFlagEvents = true := rfl
                have h1 := listAll_findEvent hc hrel.1
                dsimp only [evIsRelease] at h1
                rw [hrel.2.1] at h1; dsimp only at h1; rw [hrel.2.2] at h1
                have hid : ev.id = w0 := findEvent_id_eq hrel.1
                rw [hid, hw0_eq] at h1
                exact Bool.noConfusion h1
  have hhb_no_sameLoc : ∀ a b,
      hb mpScDataRlxFlagGraph a b → sameLoc mpScDataRlxFlagGraph a b → False :=
    fun a b hhb hsl => no_hb_sameLoc_of_no_sw rfl hnoSw hwf.poTrans rfl hhb hsl
  have hhb_step : ∀ a b,
      Rel.union mpScDataRlxFlagGraph.po (sw mpScDataRlxFlagGraph) a b → a < b := by
    intro a b h
    cases h with
    | inl hp => exact rank_pairs_lt (fun x => x) rfl hp
    | inr hs => exact False.elim (hnoSw a b hs)
  have heco_step : ∀ a b,
      Rel.union mpScDataRlxFlagGraph.rf
        (Rel.union mpScDataRlxFlagGraph.mo (rb mpScDataRlxFlagGraph)) a b →
      mpScRlxEcoRank a < mpScRlxEcoRank b := by
    intro a b h
    cases h with
    | inl hrf => exact rank_pairs_lt mpScRlxEcoRank rfl hrf
    | inr h =>
      cases h with
      | inl hmo => exact rank_pairs_lt mpScRlxEcoRank rfl hmo
      | inr hrb => exact rank_rb_lt mpScRlxEcoRank rfl hrb
  have hscb_lt : ∀ a b, scb mpScDataRlxFlagGraph a b →
      mpScRlxScbRank a < mpScRlxScbRank b := by
    intro a b hscb
    cases hscb with
    | inl hp => exact rank_pairs_lt mpScRlxScbRank rfl hp
    | inr h =>
      cases h with
      | inl hcomp =>
        cases hcomp with
        | intro x hx =>
          cases hx.2 with
          | intro y hy =>
            have hxy : mpScDataRlxFlagGraph.po x y :=
              hb_subset_po_of_no_sw hnoSw hwf.poTrans hy.1
            exact Nat.lt_trans (rank_pairs_lt mpScRlxScbRank rfl hx.1.1)
              (Nat.lt_trans (rank_pairs_lt mpScRlxScbRank rfl hxy)
                (rank_pairs_lt mpScRlxScbRank rfl hy.2.1))
      | inr h =>
        cases h with
        | inl hhbl => exact False.elim (hhb_no_sameLoc a b hhbl.1 hhbl.2)
        | inr h =>
          cases h with
          | inl hmo => exact rank_pairs_lt mpScRlxScbRank rfl hmo
          | inr hrb => exact rank_rb_lt mpScRlxScbRank rfl hrb
  have hpsc_lt : ∀ a b, psc mpScDataRlxFlagGraph a b →
      mpScRlxScbRank a < mpScRlxScbRank b := by
    intro a b hp
    cases hp with
    | inr hf => exact False.elim (hnoFence a hf.1.1)
    | inl hbase =>
      cases hbase with
      | intro x hx =>
        cases hx.2 with
        | intro y hy =>
          have hax : a = x := by
            cases hx.1 with
            | inl h => exact h.2
            | inr h => exact False.elim (hnoFence a h.1.1)
          have hyb : y = b := by
            cases hy.2 with
            | inl h => exact h.2
            | inr h => exact False.elim (hnoFence b h.2.1)
          subst hax; subst hyb
          exact hscb_lt _ _ hy.1
  have hpsc_sub_sc : Rel.sub (psc mpScDataRlxFlagGraph) mpScDataRlxFlagGraph.sc := by
    intro a b hp
    have hlt : mpScRlxScbRank a < mpScRlxScbRank b := hpsc_lt a b hp
    have hne : a ≠ b := fun heq => by
      subst heq; exact Nat.lt_irrefl (mpScRlxScbRank a) hlt
    have hsca : isSeqCst mpScDataRlxFlagGraph a := by
      cases hp with
      | inr hf => exact hf.1.2
      | inl hbase =>
        cases hbase with
        | intro x hx =>
          cases hx.1 with
          | inl h => exact h.1
          | inr h => exact h.1.2
    have hscb : isSeqCst mpScDataRlxFlagGraph b := by
      cases hp with
      | inr hf => exact hf.2.1.2
      | inl hbase =>
        cases hbase with
        | intro x hx =>
          cases hx.2 with
          | intro y hy =>
            cases hy.2 with
            | inl h => exact h.1
            | inr h => exact h.2.2
    cases hwf.scTotal a b hsca hscb hne with
    | inl hab => exact hab
    | inr hba =>
      have hba_lt : mpScRlxScbRank b < mpScRlxScbRank a :=
        rank_pairs_lt mpScRlxScbRank rfl hba
      exact False.elim (Nat.lt_irrefl (mpScRlxScbRank a) (Nat.lt_trans hlt hba_lt))
  have hnhb25 : ¬ hb mpScDataRlxFlagGraph 2 5 := fun h =>
    hhb_no_sameLoc 2 5 h
      ⟨⟨2, some 1, .write locX 1 .seqCst⟩, ⟨5, some 2, .read locX 0 .seqCst⟩,
        locX, rfl, rfl, rfl, rfl⟩
  refine ⟨?_, ?_, rfl, hnhb25⟩
  · constructor
    · exact hwf
    · exact coherence_of_ranks hwf (fun x => x) mpScRlxEcoRank hhb_step heco_step
        (fun a b hhb hsl => False.elim (hhb_no_sameLoc a b hhb hsl))
    · exact atomicity_of_no_rmw hnoRmw
    · exact ⟨acyclic_of_rank mpScRlxScbRank hpsc_lt, hpsc_sub_sc⟩
    · apply acyclic_of_rank (fun x => x)
      intro a b h
      cases h with
      | inl hp => exact rank_pairs_lt (fun x => x) rfl hp
      | inr hr => exact rank_pairs_lt (fun x => x) rfl hr
  · exact drf_of_boolCheck [] (fun _ _ h => Bool.noConfusion h) rfl

end Anneal.MirCorrespondence.Rc11DeclarativeCanaries
