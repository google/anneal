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
public import Anneal.Core.ResPCM
public import Anneal.WeakMem.ViewModel
public import Anneal.WeakMem.VProp
public import Anneal.WeakMem.FenceModalities
public import Anneal.WeakMem.Protocols

public section

namespace Anneal.WeakMem.MirWpBridge

open Trusted.MirAst Trusted.MirSemantics Trusted.Concurrency
open Anneal.Core Anneal.WeakMem

/-!
# Ring-0 Concurrent Operational Bridge (`Anneal.WeakMem.MirWpBridge`)

Zero-TCB Pass-1-portable (`0` `sorry`, `0` banned tactics, `0` `._unsafe_rec`)
theory bridge connecting `Anneal.WeakMem` (`ClockViewModel`, `VProp`,
`ThreadFenceState`, `fslAcqMod`, `fslRelMod`, `naOwnedAtView`,
`rmw_release_seq_chain`) directly onto `Trusted.Concurrency`:

1. **`DenseTime`, `MoView`, `HbClock`, and `ClockViewModel`:** Order/density
   (`stepRight`, `between`), semilattice laws for `moViewJoin` and `hbJoin`,
   exact reflection `ConcHbLe c₁ c₂ ↔ hbLe c₁ c₂ = true`, and lockstep
   `concViewModel : ClockViewModel (MoView × HbClock)`.
2. **Direct `ORC11` Operational Bridges:** Projection `threadFenceStateOf` and
   kernel-checked bridges on `applyFenceOrc11`, `applyLoadViewUpdate` /
   `applyAtomicLoadOrc11`, `commitAtomicStoreMsg` / `applyAtomicStoreOrc11`,
   and `commitAtomicRmwMsg` / `applyAtomicRmwOrc11` (`P0982R1` release chain).
3. **Non-Atomic Cell Ownership & Race Freedom:**
   `naWriteRangeAllowed_of_naOwnedAtView`, `applyNaReadRange_ok_of_allowed`,
   `applyNaWriteRange_ok_of_allowed`, and `applyMemAccesses_ok_of_allowed`.
4. **Core Reachability & Stuck-Thread Decomposition:**
   `concReachesCore_invariant`, `concStepCore_elim`, and fault-freedom /
   postcondition lifting.
-/

/-! ## 1. `DenseTime`, `MoView`, `HbClock`, and `ClockViewModel` -/

@[expose] def ConcDenseLt (a b : DenseTime) : Prop :=
  DenseTime.lt a b = true

@[expose] def ConcDenseLe (a b : DenseTime) : Prop :=
  DenseTime.le a b = true

private theorem posDyadic_beq_refl : ∀ p : PosDyadic, PosDyadic.beq p p = true
  | .mid => rfl
  | .left p => posDyadic_beq_refl p
  | .right p => posDyadic_beq_refl p

private theorem posDyadic_eq_of_beq :
    ∀ {a b : PosDyadic}, PosDyadic.beq a b = true → a = b
  | .mid, .mid, _ => rfl
  | .left _, .left _, h => congrArg PosDyadic.left (posDyadic_eq_of_beq h)
  | .right _, .right _, h => congrArg PosDyadic.right (posDyadic_eq_of_beq h)
  | .mid, .left _, h | .mid, .right _, h
  | .left _, .mid, h | .left _, .right _, h
  | .right _, .mid, h | .right _, .left _, h => by nomatch h

private theorem posDyadic_lt_irrefl : ∀ p : PosDyadic, PosDyadic.lt p p = false
  | .mid => rfl
  | .left p => posDyadic_lt_irrefl p
  | .right p => posDyadic_lt_irrefl p

private theorem posDyadic_lt_trans {a : PosDyadic} :
    ∀ {b c : PosDyadic},
      PosDyadic.lt a b = true → PosDyadic.lt b c = true → PosDyadic.lt a c = true := by
  induction a with
  | mid =>
    intro b c h1 h2
    cases b with
    | mid | left _ => nomatch h1
    | right _ => cases c with | mid | left _ => nomatch h2 | right _ => rfl
  | left a ih =>
    intro b c h1 h2
    cases b with
    | mid | right _ => cases c with | mid | left _ => nomatch h2 | right _ => rfl
    | left _ => cases c with | mid | right _ => rfl | left _ => exact ih h1 h2
  | right a ih =>
    intro b c h1 h2
    cases b with
    | mid | left _ => nomatch h1
    | right _ => cases c with | mid | left _ => nomatch h2 | right _ => exact ih h1 h2

private theorem posDyadic_lt_trichotomy :
    ∀ a b : PosDyadic, PosDyadic.lt a b = true ∨ a = b ∨ PosDyadic.lt b a = true
  | .mid, .mid => Or.inr (Or.inl rfl)
  | .mid, .left _ | .right _, .mid | .right _, .left _ => Or.inr (Or.inr rfl)
  | .mid, .right _ | .left _, .mid | .left _, .right _ => Or.inl rfl
  | .left a, .left b =>
    match posDyadic_lt_trichotomy a b with
    | Or.inl h => Or.inl h
    | Or.inr (Or.inl he) => Or.inr (Or.inl (congrArg PosDyadic.left he))
    | Or.inr (Or.inr h) => Or.inr (Or.inr h)
  | .right a, .right b =>
    match posDyadic_lt_trichotomy a b with
    | Or.inl h => Or.inl h
    | Or.inr (Or.inl he) => Or.inr (Or.inl (congrArg PosDyadic.right he))
    | Or.inr (Or.inr h) => Or.inr (Or.inr h)

private theorem posDyadic_lt_right : ∀ p : PosDyadic, PosDyadic.lt p (.right p) = true
  | .mid | .left _ => rfl
  | .right p => posDyadic_lt_right p

private theorem posDyadic_lt_left : ∀ p : PosDyadic, PosDyadic.lt (.left p) p = true
  | .mid | .right _ => rfl
  | .left p => posDyadic_lt_left p

private theorem posDyadic_lt_between :
    ∀ a b : PosDyadic, PosDyadic.lt a b = true →
      PosDyadic.lt a (PosDyadic.between a b) = true ∧
      PosDyadic.lt (PosDyadic.between a b) b = true
  | .left a, .left b, h => posDyadic_lt_between a b h
  | .right a, .right b, h => posDyadic_lt_between a b h
  | .left a, .mid, _ => ⟨posDyadic_lt_right a, rfl⟩
  | .mid, .right b, _ => ⟨rfl, posDyadic_lt_left b⟩
  | .left _, .right _, _ => ⟨rfl, rfl⟩
  | .mid, .mid, h | .mid, .left _, h
  | .right _, .mid, h | .right _, .left _, h => by nomatch h

private theorem concDenseBeq_refl : ∀ a : DenseTime, DenseTime.beq a a = true
  | .bot => rfl
  | .pos p => posDyadic_beq_refl p

private theorem concDenseEq_of_beq :
    ∀ {a b : DenseTime}, DenseTime.beq a b = true → a = b
  | .bot, .bot, _ => rfl
  | .pos _, .pos _, h => congrArg DenseTime.pos (posDyadic_eq_of_beq h)
  | .bot, .pos _, h | .pos _, .bot, h => by nomatch h

theorem concDenseLt_irrefl : ∀ a : DenseTime, ¬ ConcDenseLt a a
  | .bot, h => by nomatch h
  | .pos p, h => by
    dsimp only [ConcDenseLt, DenseTime.lt] at h
    rw [posDyadic_lt_irrefl p] at h; nomatch h

theorem concDenseLt_trans :
    ∀ {a b c : DenseTime}, ConcDenseLt a b → ConcDenseLt b c → ConcDenseLt a c
  | .bot, .pos _, .pos _, _, _ => rfl
  | .pos _, .pos _, .pos _, h1, h2 => posDyadic_lt_trans h1 h2
  | .bot, .bot, _, h1, _ | .pos _, .bot, _, h1, _
  | .bot, .pos _, .bot, _, h2 | .pos _, .pos _, .bot, _, h2 => by
    first | nomatch h1 | nomatch h2

theorem concDenseLt_trichotomy :
    ∀ a b : DenseTime, ConcDenseLt a b ∨ a = b ∨ ConcDenseLt b a
  | .bot, .bot => Or.inr (Or.inl rfl)
  | .bot, .pos _ => Or.inl rfl
  | .pos _, .bot => Or.inr (Or.inr rfl)
  | .pos pa, .pos pb =>
    match posDyadic_lt_trichotomy pa pb with
    | Or.inl h => Or.inl h
    | Or.inr (Or.inl he) => Or.inr (Or.inl (congrArg DenseTime.pos he))
    | Or.inr (Or.inr h) => Or.inr (Or.inr h)

theorem concDenseLt_stepRight : ∀ a : DenseTime, ConcDenseLt a (DenseTime.stepRight a)
  | .bot => rfl
  | .pos p => posDyadic_lt_right p

theorem concDenseLt_between :
    ∀ a b : DenseTime, ConcDenseLt a b →
      ConcDenseLt a (DenseTime.between a b) ∧ ConcDenseLt (DenseTime.between a b) b
  | .bot, .pos p, _ => ⟨rfl, posDyadic_lt_left p⟩
  | .pos pa, .pos pb, h => posDyadic_lt_between pa pb h
  | .bot, .bot, h | .pos _, .bot, h => by nomatch h

theorem concDenseLe_refl (a : DenseTime) : ConcDenseLe a a := by
  dsimp only [ConcDenseLe, DenseTime.le]
  rw [concDenseBeq_refl a]
  cases DenseTime.lt a a <;> rfl

theorem concDenseLe_of_lt {a b : DenseTime} (h : ConcDenseLt a b) : ConcDenseLe a b := by
  dsimp only [ConcDenseLe, DenseTime.le]; rw [h]; rfl

theorem concDenseLe_bot (a : DenseTime) : ConcDenseLe .bot a := by
  cases a with
  | bot => exact concDenseLe_refl .bot
  | pos _ => exact concDenseLe_of_lt rfl

theorem concDenseLe_trans {a b c : DenseTime}
    (hab : ConcDenseLe a b) (hbc : ConcDenseLe b c) : ConcDenseLe a c := by
  dsimp only [ConcDenseLe, DenseTime.le] at hab hbc
  dsimp only [ConcDenseLe, DenseTime.le]
  cases h1 : DenseTime.lt a b with
  | true =>
    cases h2 : DenseTime.lt b c with
    | true => rw [concDenseLt_trans h1 h2]; rfl
    | false =>
      rw [h2] at hbc; change DenseTime.beq b c = true at hbc
      have heq := concDenseEq_of_beq hbc; subst heq; rw [h1]; rfl
  | false =>
    rw [h1] at hab; change DenseTime.beq a b = true at hab
    have heq := concDenseEq_of_beq hab; subst heq; exact hbc

private theorem dec_ite_pos {α : Type} {p : Prop} [Decidable p] (h : p) (t e : α) :
    (if p then t else e) = t := by
  cases ‹Decidable p› with | isTrue _ => rfl | isFalse hn => exact False.elim (hn h)

private theorem dec_ite_neg {α : Type} {p : Prop} [Decidable p] (h : ¬ p) (t e : α) :
    (if p then t else e) = e := by
  cases ‹Decidable p› with | isTrue hp => exact False.elim (h hp) | isFalse _ => rfl

private theorem ite_true_eq {α : Type} (t e : α) :
    (if (true = true) then t else e) = t := dec_ite_pos rfl t e

private theorem ite_false_eq {α : Type} (t e : α) :
    (if (false = true) then t else e) = e := dec_ite_neg (fun h => by nomatch h) t e

private theorem dec_ite_bool_false {α : Type} {c : Bool} (h : c = false) (t e : α) :
    (if c then t else e) = e := dec_ite_neg (fun ht => by rw [ht] at h; nomatch h) t e

private theorem dec_ite_bool_true {α : Type} {c : Bool} (h : c = true) (t e : α) :
    (if c then t else e) = t := dec_ite_pos h t e

theorem concDenseLe_max_left (a b : DenseTime) : ConcDenseLe a (DenseTime.max a b) := by
  dsimp only [DenseTime.max]
  cases h : DenseTime.lt a b with
  | true => rw [ite_true_eq]; exact concDenseLe_of_lt h
  | false => rw [ite_false_eq]; exact concDenseLe_refl a

theorem concDenseLe_max_right (a b : DenseTime) : ConcDenseLe b (DenseTime.max a b) := by
  dsimp only [DenseTime.max]
  cases h : DenseTime.lt a b with
  | true => rw [ite_true_eq]; exact concDenseLe_refl b
  | false =>
    rw [ite_false_eq]
    cases concDenseLt_trichotomy a b with
    | inl hlt => rw [hlt] at h; nomatch h
    | inr hrest =>
      cases hrest with
      | inl heq => subst heq; exact concDenseLe_refl a
      | inr hgt => exact concDenseLe_of_lt hgt

theorem concDenseLe_max_lub {a b c : DenseTime}
    (ha : ConcDenseLe a c) (hb : ConcDenseLe b c) : ConcDenseLe (DenseTime.max a b) c := by
  dsimp only [DenseTime.max]
  cases DenseTime.lt a b with
  | true => rw [ite_true_eq]; exact hb
  | false => rw [ite_false_eq]; exact ha

private theorem allocAddrBeq_refl (a : AllocAddr) : allocAddrBeq a a = true := by
  dsimp only [allocAddrBeq]; rw [Nat.beq_refl, Nat.beq_refl]; rfl

private theorem allocAddr_eq_of_beq {a b : AllocAddr} (h : allocAddrBeq a b = true) : a = b := by
  dsimp only [allocAddrBeq] at h
  cases h1 : Nat.beq a.1 b.1 with
  | false => rw [h1] at h; nomatch h
  | true =>
    rw [h1] at h
    have e1 := Nat.eq_of_beq_eq_true h1
    have e2 := Nat.eq_of_beq_eq_true h
    cases a; cases b; dsimp only at e1 e2; subst e1; subst e2; rfl

@[expose] def ConcMoViewLe (v1 v2 : MoView) : Prop :=
  ∀ addr : AllocAddr, ConcDenseLe (moViewGet v1 addr) (moViewGet v2 addr)

theorem concMoViewLe_refl (v : MoView) : ConcMoViewLe v v := fun _ => concDenseLe_refl _

theorem concMoViewLe_trans {a b c : MoView}
    (hab : ConcMoViewLe a b) (hbc : ConcMoViewLe b c) : ConcMoViewLe a c :=
  fun addr => concDenseLe_trans (hab addr) (hbc addr)

theorem concMoViewLe_bot (v : MoView) : ConcMoViewLe [] v :=
  fun addr => concDenseLe_bot (moViewGet v addr)

theorem denseLe_moViewGet_moViewSet_same (v : MoView) (addr : AllocAddr) (ts : DenseTime) :
    ConcDenseLe ts (moViewGet (moViewSet v addr ts) addr) := by
  induction v with
  | nil =>
    dsimp only [moViewSet, moViewGet]
    rw [allocAddrBeq_refl addr, ite_true_eq]
    exact concDenseLe_max_left ts .bot
  | cons hd tl ih =>
    cases hd with
    | mk k old =>
      dsimp only [moViewSet]
      cases hEq : allocAddrBeq k addr with
      | true =>
        rw [ite_true_eq]; dsimp only [moViewGet]; rw [hEq, ite_true_eq]
        exact concDenseLe_trans (concDenseLe_max_right old ts) (concDenseLe_max_left _ _)
      | false =>
        rw [ite_false_eq]; dsimp only [moViewGet]; rw [hEq, ite_false_eq]; exact ih

theorem denseLe_moViewGet_moViewSet_mono (v : MoView) (k addr : AllocAddr) (ts : DenseTime) :
    ConcDenseLe (moViewGet v addr) (moViewGet (moViewSet v k ts) addr) := by
  induction v with
  | nil => exact concDenseLe_bot _
  | cons hd tl ih =>
    cases hd with
    | mk k' old =>
      dsimp only [moViewSet]
      cases allocAddrBeq k' k with
      | true =>
        rw [ite_true_eq]; dsimp only [moViewGet]
        cases allocAddrBeq k' addr with
        | true =>
          rw [ite_true_eq, ite_true_eq]
          exact concDenseLe_max_lub
            (concDenseLe_trans (concDenseLe_max_left old ts) (concDenseLe_max_left _ _))
            (concDenseLe_trans ih (concDenseLe_max_right _ _))
        | false => rw [ite_false_eq, ite_false_eq]; exact ih
      | false =>
        rw [ite_false_eq]; dsimp only [moViewGet]
        cases allocAddrBeq k' addr with
        | true =>
          rw [ite_true_eq, ite_true_eq]
          exact concDenseLe_max_lub (concDenseLe_max_left _ _)
            (concDenseLe_trans ih (concDenseLe_max_right _ _))
        | false => rw [ite_false_eq, ite_false_eq]; exact ih

theorem denseLe_moViewGet_moViewSet_lub {v : MoView} {k addr : AllocAddr} {ts ub : DenseTime}
    (hv : ConcDenseLe (moViewGet v addr) ub) (hts : k = addr → ConcDenseLe ts ub) :
    ConcDenseLe (moViewGet (moViewSet v k ts) addr) ub := by
  induction v with
  | nil =>
    dsimp only [moViewSet, moViewGet]
    cases hk : allocAddrBeq k addr with
    | true =>
      rw [ite_true_eq]
      exact concDenseLe_max_lub (hts (allocAddr_eq_of_beq hk)) (concDenseLe_bot ub)
    | false => rw [ite_false_eq]; exact concDenseLe_bot ub
  | cons hd tl ih =>
    cases hd with
    | mk k' old =>
      dsimp only [moViewSet]
      cases hk : allocAddrBeq k' k with
      | true =>
        rw [ite_true_eq]; dsimp only [moViewGet] at hv; dsimp only [moViewGet]
        cases ha : allocAddrBeq k' addr with
        | true =>
          rw [ha, ite_true_eq] at hv; rw [ite_true_eq]
          have hka := (allocAddr_eq_of_beq hk).symm.trans (allocAddr_eq_of_beq ha)
          exact concDenseLe_max_lub
            (concDenseLe_max_lub (concDenseLe_trans (concDenseLe_max_left _ _) hv) (hts hka))
            (ih (concDenseLe_trans (concDenseLe_max_right _ _) hv))
        | false => rw [ha, ite_false_eq] at hv; rw [ite_false_eq]; exact ih hv
      | false =>
        rw [ite_false_eq]; dsimp only [moViewGet] at hv; dsimp only [moViewGet]
        cases ha : allocAddrBeq k' addr with
        | true =>
          rw [ha, ite_true_eq] at hv; rw [ite_true_eq]
          exact concDenseLe_max_lub (concDenseLe_trans (concDenseLe_max_left _ _) hv)
            (ih (concDenseLe_trans (concDenseLe_max_right _ _) hv))
        | false => rw [ha, ite_false_eq] at hv; rw [ite_false_eq]; exact ih hv

theorem concMoViewLe_set_right (v : MoView) (addr : AllocAddr) (ts : DenseTime) :
    ConcMoViewLe v (moViewSet v addr ts) :=
  fun addr' => denseLe_moViewGet_moViewSet_mono v addr addr' ts

theorem concMoViewLe_join_right : ∀ a b : MoView, ConcMoViewLe b (moViewJoin a b)
  | [], b => concMoViewLe_refl b
  | (k, t) :: rest, b =>
    concMoViewLe_trans (concMoViewLe_set_right b k t)
      (concMoViewLe_join_right rest (moViewSet b k t))

theorem concMoViewLe_join_left : ∀ a b : MoView, ConcMoViewLe a (moViewJoin a b)
  | [], _ => concMoViewLe_bot _
  | (k, t) :: rest, b => by
    intro addr; dsimp only [moViewJoin, moViewGet]
    have ih := concMoViewLe_join_left rest (moViewSet b k t) addr
    cases ha : allocAddrBeq k addr with
    | false => exact ih
    | true =>
      have heq := allocAddr_eq_of_beq ha; subst heq
      exact concDenseLe_max_lub
        (concDenseLe_trans (denseLe_moViewGet_moViewSet_same b k t)
          (concMoViewLe_join_right rest (moViewSet b k t) k)) ih

theorem concMoViewLe_join_lub :
    ∀ {a b c : MoView}, ConcMoViewLe a c → ConcMoViewLe b c → ConcMoViewLe (moViewJoin a b) c
  | [], _, _, _, hbc => hbc
  | (k, t) :: rest, b, c, hac, hbc => by
    dsimp only [moViewJoin]
    have hRest : ConcMoViewLe rest c := fun addr => by
      have ha := hac addr; dsimp only [moViewGet] at ha
      cases hEq : allocAddrBeq k addr with
      | false => rw [hEq] at ha; exact ha
      | true => rw [hEq] at ha; exact concDenseLe_trans (concDenseLe_max_right _ _) ha
    have ht : ConcDenseLe t (moViewGet c k) := by
      have ha := hac k; dsimp only [moViewGet] at ha
      rw [allocAddrBeq_refl k] at ha
      exact concDenseLe_trans (concDenseLe_max_left _ _) ha
    exact concMoViewLe_join_lub hRest (fun addr =>
      denseLe_moViewGet_moViewSet_lub (hbc addr) (fun hEq => by subst hEq; exact ht))

/-- `ClockViewModel` instance for `Trusted.Concurrency.MoView`. -/
@[expose] noncomputable def concMoViewModel : ClockViewModel MoView where
  le := ConcMoViewLe
  bot := []
  join := moViewJoin
  le_refl := concMoViewLe_refl
  le_trans := concMoViewLe_trans
  bot_le := concMoViewLe_bot
  le_join_left := concMoViewLe_join_left
  le_join_right := concMoViewLe_join_right
  join_lub := concMoViewLe_join_lub

theorem concMoViewLe_of_moViewLe_true {v1 v2 : MoView}
    (h : moViewLe v1 v2 = true) : ConcMoViewLe v1 v2 := by
  induction v1 with
  | nil => exact concMoViewLe_bot v2
  | cons hd tl ih =>
    cases hd with
    | mk k t =>
      dsimp only [moViewLe, List.all] at h
      cases hHead : DenseTime.le t (moViewGet v2 k) with
      | false => rw [hHead] at h; nomatch h
      | true =>
        rw [hHead] at h
        change tl.all (fun entry => DenseTime.le entry.2 (moViewGet v2 entry.1)) = true at h
        have hTl := ih h
        intro addr; dsimp only [moViewGet]
        cases ha : allocAddrBeq k addr with
        | false => exact hTl addr
        | true =>
          have heq := allocAddr_eq_of_beq ha; subst heq
          exact concDenseLe_max_lub hHead (hTl k)

@[expose] def ConcHbLe (c1 c2 : HbClock) : Prop :=
  ∀ tid : ThreadId, hbGet c1 tid ≤ hbGet c2 tid

theorem hbGet_nil (tid : ThreadId) : hbGet [] tid = 0 := by cases tid <;> rfl
theorem hbGet_cons_zero (x : Nat) (xs : HbClock) : hbGet (x :: xs) 0 = x := rfl
theorem hbGet_cons_succ (x : Nat) (xs : HbClock) (tid : ThreadId) :
    hbGet (x :: xs) (tid + 1) = hbGet xs tid := rfl

theorem hbGet_hbSet_same (clk : HbClock) (tid val : Nat) :
    hbGet (hbSet clk tid val) tid = val := by
  revert tid
  induction clk with
  | nil =>
    intro tid; induction tid with
    | zero => rfl
    | succ k ih => change hbGet (0 :: hbSet [] k val) (k + 1) = val; rw [hbGet_cons_succ]; exact ih
  | cons x xs ih =>
    intro tid; cases tid with
    | zero => rfl
    | succ k => change hbGet (x :: hbSet xs k val) (k + 1) = val; rw [hbGet_cons_succ]; exact ih k

theorem hbGet_hbSet_ne (clk : HbClock) {t1 t2 : ThreadId} (val : Nat) (hne : t1 ≠ t2) :
    hbGet (hbSet clk t1 val) t2 = hbGet clk t2 := by
  revert t1 t2
  induction clk with
  | nil =>
    intro t1; induction t1 with
    | zero =>
      intro t2 hne; cases t2 with
      | zero => exact False.elim (hne rfl)
      | succ _ => rw [hbGet_nil, hbSet, hbGet_cons_succ, hbGet_nil]
    | succ k1 ih =>
      intro t2 hne; cases t2 with
      | zero => rfl
      | succ k2 =>
        change hbGet (0 :: hbSet [] k1 val) (k2 + 1) = hbGet [] (k2 + 1)
        rw [hbGet_cons_succ, hbGet_nil]
        have hEq := ih (fun h => hne (congrArg Nat.succ h))
        rw [hbGet_nil] at hEq; exact hEq
  | cons x xs ih =>
    intro t1 t2 hne; cases t1 with
    | zero => cases t2 with | zero => exact False.elim (hne rfl) | succ _ => rfl
    | succ k1 =>
      cases t2 with
      | zero => rfl
      | succ k2 =>
        change hbGet (x :: hbSet xs k1 val) (k2 + 1) = hbGet (x :: xs) (k2 + 1)
        rw [hbGet_cons_succ, hbGet_cons_succ]
        exact ih (fun h => hne (congrArg Nat.succ h))

private theorem nat_zero_max (a : Nat) : Nat.max 0 a = a := by
  dsimp only [Nat.max, max]
  cases Nat.decLe 0 a with | isTrue _ => rfl | isFalse hne => exact False.elim (hne (Nat.zero_le a))

private theorem nat_max_zero (a : Nat) : Nat.max a 0 = a := by
  dsimp only [Nat.max, max]
  cases Nat.decLe a 0 with | isTrue hle => exact (Nat.le_zero.mp hle).symm | isFalse _ => rfl

private theorem nat_le_max_left (a b : Nat) : a ≤ Nat.max a b := by
  dsimp only [Nat.max, max]
  cases Nat.decLe a b with | isTrue hle => exact hle | isFalse _ => exact Nat.le_refl a

private theorem nat_le_max_right (a b : Nat) : b ≤ Nat.max a b := by
  dsimp only [Nat.max, max]
  cases Nat.decLe a b with
  | isTrue _ => exact Nat.le_refl b
  | isFalse hgt =>
    cases Nat.lt_or_ge b a with
    | inl hlt => exact Nat.le_of_lt hlt
    | inr hge => exact False.elim (hgt hge)

private theorem nat_max_le {a b c : Nat} (ha : a ≤ c) (hb : b ≤ c) : Nat.max a b ≤ c := by
  dsimp only [Nat.max, max]
  cases Nat.decLe a b with | isTrue _ => exact hb | isFalse _ => exact ha

theorem hbGet_hbJoin (a b : HbClock) (tid : ThreadId) :
    hbGet (hbJoin a b) tid = Nat.max (hbGet a tid) (hbGet b tid) := by
  revert b tid
  induction a with
  | nil => intro b tid; rw [hbJoin, hbGet_nil, nat_zero_max]
  | cons x xs ih =>
    intro b tid; cases b with
    | nil =>
      change hbGet (x :: xs) tid = Nat.max (hbGet (x :: xs) tid) (hbGet [] tid)
      rw [hbGet_nil, nat_max_zero]
    | cons y ys =>
      cases tid with
      | zero => rfl
      | succ k =>
        change hbGet (Nat.max x y :: hbJoin xs ys) (k + 1) =
          Nat.max (hbGet (x :: xs) (k + 1)) (hbGet (y :: ys) (k + 1))
        rw [hbGet_cons_succ, hbGet_cons_succ, hbGet_cons_succ]; exact ih ys k

theorem concHbLe_of_hbLeAux : ∀ {c1 c2 : HbClock}, hbLeAux c1 c2 = true → ConcHbLe c1 c2
  | [], _, _ => fun tid => by rw [hbGet_nil]; exact Nat.zero_le _
  | x :: xs, [], h => by
    dsimp only [hbLeAux] at h
    cases hx : Nat.beq x 0 with
    | false => rw [hx] at h; nomatch h
    | true =>
      rw [hx] at h; have ex := Nat.eq_of_beq_eq_true hx; subst ex
      change hbLeAux xs [] = true at h
      have ih := concHbLe_of_hbLeAux h
      intro tid; cases tid with
      | zero => exact Nat.le_refl 0
      | succ k => rw [hbGet_cons_succ, hbGet_nil]; exact ih k
  | x :: xs, y :: ys, h => by
    dsimp only [hbLeAux] at h
    cases hxy : Nat.ble x y with
    | false => rw [hxy] at h; nomatch h
    | true =>
      rw [hxy] at h; change hbLeAux xs ys = true at h
      have ih := concHbLe_of_hbLeAux h
      intro tid; cases tid with
      | zero => exact Nat.le_of_ble_eq_true hxy
      | succ k => rw [hbGet_cons_succ, hbGet_cons_succ]; exact ih k

theorem hbLeAux_of_concHbLe : ∀ {c1 c2 : HbClock}, ConcHbLe c1 c2 → hbLeAux c1 c2 = true
  | [], _, _ => rfl
  | x :: xs, [], h => by
    dsimp only [hbLeAux]
    have h0 := h 0; rw [hbGet_cons_zero, hbGet_nil] at h0
    have ex := Nat.le_zero.mp h0; subst ex; rw [Nat.beq_refl]
    exact hbLeAux_of_concHbLe (fun k => h (k + 1))
  | x :: xs, y :: ys, h => by
    dsimp only [hbLeAux]
    have h0 : x ≤ y := h 0
    rw [Nat.ble_eq_true_of_le h0]
    exact hbLeAux_of_concHbLe (fun k => h (k + 1))

theorem concHbLe_iff_hbLe (c1 c2 : HbClock) : ConcHbLe c1 c2 ↔ hbLe c1 c2 = true :=
  ⟨hbLeAux_of_concHbLe, concHbLe_of_hbLeAux⟩

theorem concHbLe_hbSet_mono_val (clk : HbClock) (tid : ThreadId) (v : Nat)
    (hle : hbGet clk tid ≤ v) : ConcHbLe clk (hbSet clk tid v) := by
  intro t'
  cases Nat.decEq tid t' with
  | isTrue heq => subst heq; rw [hbGet_hbSet_same]; exact hle
  | isFalse hne => rw [hbGet_hbSet_ne clk v hne]; exact Nat.le_refl _

theorem concHbLe_hbTick (clk : HbClock) (tid : ThreadId) : ConcHbLe clk (hbTick clk tid) :=
  concHbLe_hbSet_mono_val clk tid (hbGet clk tid + 1) (Nat.le_succ _)

theorem hbPairLe_iff (pair : ThreadId × Nat) (hb : HbClock) :
    hbPairLe pair hb = true ↔ pair.2 ≤ hbGet hb pair.1 :=
  ⟨Nat.le_of_ble_eq_true, Nat.ble_eq_true_of_le⟩

/-- `ClockViewModel` instance for `Trusted.Concurrency.HbClock`. -/
@[expose] noncomputable def concHbViewModel : ClockViewModel HbClock where
  le := ConcHbLe
  bot := []
  join := hbJoin
  le_refl _ _ := Nat.le_refl _
  le_trans hab hbc tid := Nat.le_trans (hab tid) (hbc tid)
  bot_le c tid := by rw [hbGet_nil]; exact Nat.zero_le (hbGet c tid)
  le_join_left a b tid := by rw [hbGet_hbJoin]; exact nat_le_max_left _ _
  le_join_right a b tid := by rw [hbGet_hbJoin]; exact nat_le_max_right _ _
  join_lub ha hb tid := by rw [hbGet_hbJoin]; exact nat_max_le (ha tid) (hb tid)

/-- Lockstep product view matching `Trusted.Concurrency`
`(MoView × HbClock)`. -/
abbrev ConcView : Type := MoView × HbClock

@[expose] noncomputable def concViewModel : ClockViewModel ConcView :=
  prodViewModel concMoViewModel concHbViewModel

theorem concViewLe_hbTick (v : ConcView) (tid : ThreadId) :
    concViewModel.le v (v.1, hbTick v.2 tid) :=
  ⟨concMoViewLe_refl v.1, concHbLe_hbTick v.2 tid⟩

theorem concViewLe_moViewSet (v : ConcView) (addr : AllocAddr) (ts : DenseTime) :
    concViewModel.le v (moViewSet v.1 addr ts, v.2) :=
  ⟨concMoViewLe_set_right v.1 addr ts, concHbViewModel.le_refl v.2⟩

theorem concViewLe_hbMono {v₁ v₂ : ConcView} (hle : concViewModel.le v₁ v₂) :
    ConcHbLe v₁.2 v₂.2 := hle.2

/-! ## 2. `threadFenceStateOf` & Direct `ORC11` Operational Bridges -/

/-- Project `Trusted.Concurrency.ConcThreadState` into
`WeakMem.ThreadFenceState ConcView`. -/
@[expose] noncomputable def threadFenceStateOf (th : ConcThreadState) :
    ThreadFenceState ConcView where
  cur := (th.moCur, th.hbClocks.hbCur)
  acq := (th.moAcq, th.hbClocks.hbFenceAcq)
  rel := (th.moRel, th.hbClocks.hbFenceRel)

/-- Released `(MoView, HbClock)` view carried by an `AtomicMsgInterval`. -/
@[expose] noncomputable def msgRelView (msg : AtomicMsgInterval) : ConcView :=
  (msg.relMoView, msg.relHbClock)

theorem applyFenceOrc11_relaxed_ub (sGlobalSc : MoView) (th : ConcThreadState) :
    applyFenceOrc11 .relaxed sGlobalSc th = .error .undefined := rfl

/-- Direct bridge for `applyFenceOrc11 .acquire`: discharges `fslAcqMod` into
`P` at the post-fence thread view (and preserves `P` across `tickThreadHb`). -/
theorem applyFenceOrc11_acquire_vprop {M : Type} {pcm : ResPCM M}
    {sGlobalSc g' : MoView} {th th' : ConcThreadState}
    (hFence : applyFenceOrc11 .acquire sGlobalSc th = .ok (th', g'))
    (P : VProp concViewModel pcm) (m : M)
    (hPending : (fslAcqMod (threadFenceStateOf th).acq P).holds (threadFenceStateOf th).cur m) :
    g' = sGlobalSc ∧
    P.holds (threadFenceStateOf th').cur m ∧
    P.holds (threadFenceStateOf (tickThreadHb th')).cur m := by
  dsimp only [applyFenceOrc11] at hFence
  injection hFence with hPair
  injection hPair with hEq hG; subst hEq; subst hG
  have hAcq : P.holds (threadFenceStateOf
      { th with moCur := moViewJoin th.moCur th.moAcq
                sHbCur := moViewJoin th.sHbCur th.sHbAcq
                hbClocks := { th.hbClocks with
                  hbCur := hbJoin th.hbClocks.hbCur th.hbClocks.hbFenceAcq } }).cur m :=
    fslAcq_fence_acquire (threadFenceStateOf th) P m hPending
  exact ⟨rfl, hAcq, P.upClosed _ _ m m (concViewLe_hbTick _ th.tid) (ResSub.refl pcm m) hAcq⟩

/-- Direct bridge for `applyFenceOrc11 .release`: snapshots `cur` into `rel`,
establishing `fslRelMod` for subsequent `Relaxed` stores. -/
theorem applyFenceOrc11_release_fslRel {M : Type} {pcm : ResPCM M}
    {sGlobalSc g' : MoView} {th th' : ConcThreadState}
    (hFence : applyFenceOrc11 .release sGlobalSc th = .ok (th', g'))
    (P : VProp concViewModel pcm) (m : M)
    (hP : P.holds (threadFenceStateOf th).cur m) :
    g' = sGlobalSc ∧
    threadFenceStateOf th' = (threadFenceStateOf th).applyRelFence ∧
    (fslRelMod concViewModel pcm (threadFenceStateOf th').rel P).holds
      (threadFenceStateOf th').cur m := by
  dsimp only [applyFenceOrc11] at hFence
  injection hFence with hPair
  injection hPair with hEq hG; subst hEq; subst hG
  exact ⟨rfl, rfl, fslRel_fence_release (threadFenceStateOf th) P m hP⟩

/-- Direct bridge for `applyFenceOrc11 .acqRel`: discharges `fslAcqMod` and
immediately snapshots the acquired view into `fslRelMod`. -/
theorem applyFenceOrc11_acqRel_vprop {M : Type} {pcm : ResPCM M}
    {sGlobalSc g' : MoView} {th th' : ConcThreadState}
    (hFence : applyFenceOrc11 .acqRel sGlobalSc th = .ok (th', g'))
    (P : VProp concViewModel pcm) (m : M)
    (hPending : (fslAcqMod (threadFenceStateOf th).acq P).holds (threadFenceStateOf th).cur m) :
    g' = sGlobalSc ∧
    P.holds (threadFenceStateOf th').cur m ∧
    (fslRelMod concViewModel pcm (threadFenceStateOf th').rel P).holds
      (threadFenceStateOf th').cur m := by
  dsimp only [applyFenceOrc11] at hFence
  injection hFence with hPair
  injection hPair with hEq hG; subst hEq; subst hG
  have hAcq := fslAcq_fence_acquire (threadFenceStateOf th) P m hPending
  exact ⟨rfl, hAcq, ⟨concViewModel.le_refl _, hAcq⟩⟩

/-- Direct bridge for `applyFenceOrc11 .seqCst`: joins `sGlobalSc`, discharges
`fslAcqMod` into `P`, and snapshots the post-fence view into `fslRelMod`. -/
theorem applyFenceOrc11_seqCst_vprop {M : Type} {pcm : ResPCM M}
    {sGlobalSc g' : MoView} {th th' : ConcThreadState}
    (hFence : applyFenceOrc11 .seqCst sGlobalSc th = .ok (th', g'))
    (P : VProp concViewModel pcm) (m : M)
    (hPending : (fslAcqMod (threadFenceStateOf th).acq P).holds (threadFenceStateOf th).cur m) :
    g' = moViewJoin sGlobalSc (moViewJoin th.moCur th.moAcq) ∧
    P.holds (threadFenceStateOf th').cur m ∧
    (fslRelMod concViewModel pcm (threadFenceStateOf th').rel P).holds
      (threadFenceStateOf th').cur m := by
  dsimp only [applyFenceOrc11] at hFence
  injection hFence with hPair
  injection hPair with hEq hG; subst hEq; subst hG
  have hAcq := fslAcq_fence_acquire (threadFenceStateOf th) P m hPending
  have hLe : concViewModel.le
      ((threadFenceStateOf th).applyAcqFence concViewModel).cur
      (moViewJoin sGlobalSc (moViewJoin th.moCur th.moAcq),
       hbJoin th.hbClocks.hbCur th.hbClocks.hbFenceAcq) :=
    ⟨concMoViewLe_join_right _ _, concHbViewModel.le_refl _⟩
  have hP' := P.upClosed _ _ m m hLe (ResSub.refl pcm m) hAcq
  exact ⟨rfl, hP', ⟨concViewModel.le_refl _, hP'⟩⟩

theorem applyLoadViewUpdate_cur_mono (ord : AtomicOrdering) (addr : AllocAddr)
    (msg : AtomicMsgInterval) (sGlobalSc : MoView) (th : ConcThreadState) :
    concViewModel.le (threadFenceStateOf th).cur
      (threadFenceStateOf (applyLoadViewUpdate ord addr msg sGlobalSc th).1).cur := by
  dsimp only [applyLoadViewUpdate, threadFenceStateOf]
  cases (AtomicOrdering.beq ord .acquire || AtomicOrdering.beq ord .seqCst) with
  | true =>
    rw [ite_true_eq]
    exact ⟨concMoViewLe_trans (concMoViewLe_set_right th.moCur addr msg.toTs)
      (concMoViewLe_join_left _ _), concHbViewModel.le_join_left _ _⟩
  | false =>
    rw [ite_false_eq]
    exact concViewLe_moViewSet (threadFenceStateOf th).cur addr msg.toTs

theorem applyLoadViewUpdate_relaxed_fslAcq {M : Type} {pcm : ResPCM M}
    (addr : AllocAddr) (msg : AtomicMsgInterval) (sGlobalSc : MoView) (th : ConcThreadState)
    (P : VProp concViewModel pcm) (m : M)
    (hMsg : (vAt (msgRelView msg) P).holds (threadFenceStateOf th).cur m) :
    (fslAcqMod (threadFenceStateOf (applyLoadViewUpdate .relaxed addr msg sGlobalSc th).1).acq P).holds
      (threadFenceStateOf (applyLoadViewUpdate .relaxed addr msg sGlobalSc th).1).cur m := by
  intro v' _ hReq
  exact P.upClosed (msgRelView msg) v' m m
    (concViewModel.le_trans (concViewModel.le_join_right (threadFenceStateOf th).acq (msgRelView msg)) hReq)
    (ResSub.refl pcm m) hMsg

theorem applyLoadViewUpdate_acquire_vprop {M : Type} {pcm : ResPCM M}
    (addr : AllocAddr) (msg : AtomicMsgInterval) (sGlobalSc : MoView) (th : ConcThreadState)
    (Inv : VProp concViewModel pcm) (m : M)
    (hMsg : (vAt (msgRelView msg) Inv).holds (threadFenceStateOf th).cur m) :
    Inv.holds (threadFenceStateOf (applyLoadViewUpdate .acquire addr msg sGlobalSc th).1).cur m := by
  dsimp only [applyLoadViewUpdate, threadFenceStateOf]
  have hEq : (AtomicOrdering.beq .acquire .acquire || AtomicOrdering.beq .acquire .seqCst) = true := rfl
  rw [dec_ite_bool_true hEq]
  exact mutex_acquire_transfer (moViewSet th.moCur addr msg.toTs, th.hbClocks.hbCur)
    (msgRelView msg) Inv m hMsg

theorem applyLoadViewUpdate_seqCst_vprop {M : Type} {pcm : ResPCM M}
    (addr : AllocAddr) (msg : AtomicMsgInterval) (sGlobalSc : MoView) (th : ConcThreadState)
    (Inv : VProp concViewModel pcm) (m : M)
    (hMsg : (vAt (msgRelView msg) Inv).holds (threadFenceStateOf th).cur m) :
    Inv.holds (threadFenceStateOf (applyLoadViewUpdate .seqCst addr msg sGlobalSc th).1).cur m := by
  dsimp only [applyLoadViewUpdate, threadFenceStateOf]
  have hEq : (AtomicOrdering.beq .seqCst .acquire || AtomicOrdering.beq .seqCst .seqCst) = true := rfl
  rw [dec_ite_bool_true hEq]
  exact mutex_acquire_transfer (moViewSet th.moCur addr msg.toTs, th.hbClocks.hbCur)
    (msgRelView msg) Inv m hMsg

/-! ### Fail-Closed `SeqCst` Gate (`scGate`) Bridges -/

/-- A successful gated transition is exactly a successful core transition: the
gate adds no successful transition. -/
theorem scGate_ok_elim {α : Type} {mixed fenced : Bool}
    {core demoted : Option (Except FaultKind α)} {x : α}
    (h : scGate mixed fenced core demoted = some (.ok x)) : core = some (.ok x) := by
  cases core with
  | some r =>
    cases mixed with
    | false => exact h
    | true =>
      cases fenced with
      | false => exact h
      | true => nomatch h
  | none =>
    cases mixed with
    | false => nomatch h
    | true =>
      cases fenced with
      | true => nomatch h
      | false =>
        cases demoted with
        | none => nomatch h
        | some _ => nomatch h

/-- While no non-`SeqCst` atomic access is involved, the gate is the identity
(all-`SeqCst` programs keep the exact `Op-SC2'` transitions and never fault
through the gate). -/
theorem scGate_unmixed_eq {α : Type} (fenced : Bool)
    (core demoted : Option (Except FaultKind α)) :
    scGate false fenced core demoted = core := by
  cases core with
  | some _ => rfl
  | none => rfl

/-- Once a non-`SeqCst` atomic access is involved, a rejection that the
`SeqCst`-demoted transition does not share is never silent: it faults. -/
theorem scGate_mixed_reject_faults {α : Type} (fenced : Bool)
    {demoted : Option (Except FaultKind α)} (hDemoted : demoted.isSome = true) :
    scGate true fenced none demoted = some (.error .unsupported) := by
  cases fenced with
  | true => rfl
  | false =>
    cases demoted with
    | none => nomatch hDemoted
    | some _ => rfl

/-- After a view-raising `SeqCst` fence, every atomic access involving a
non-`SeqCst` access faults, whatever the core transition returns. -/
theorem scGate_mixed_fenced_faults {α : Type}
    (core demoted : Option (Except FaultKind α)) :
    scGate true true core demoted = some (.error .unsupported) := rfl

theorem applyAtomicLoadGated_ok_elim {tid : ThreadId} {ord : AtomicOrdering}
    {aid : AllocId} {off sz msgIdx : Nat} {s : ConcurrentState} {th : ConcThreadState}
    {x : List AllocByte × List AllocConcExtra × ConcThreadState × MoView}
    (h : applyAtomicLoadGated tid ord aid off sz msgIdx s th = some (.ok x)) :
    applyAtomicLoadOrc11 tid ord aid off sz msgIdx s th = some (.ok x) :=
  scGate_ok_elim h

theorem applyAtomicStoreGated_ok_elim {tid : ThreadId} {ord : AtomicOrdering}
    {aid : AllocId} {off sz : Nat} {fromTs toTs : DenseTime} {newBytes : List AllocByte}
    {s : ConcurrentState} {th : ConcThreadState}
    {x : MemoryState × List AllocConcExtra × ConcThreadState × MoView}
    (h : applyAtomicStoreGated tid ord aid off sz fromTs toTs newBytes s th = some (.ok x)) :
    applyAtomicStoreOrc11 tid ord aid off sz fromTs toTs newBytes s th = some (.ok x) :=
  scGate_ok_elim h

theorem applyAtomicRmwGated_ok_elim {tid : ThreadId} {ord : AtomicOrdering}
    {aid : AllocId} {off sz msgIdx : Nat} {toTs : DenseTime}
    {computeNext : List AllocByte → Except FaultKind (List AllocByte)}
    {s : ConcurrentState} {th : ConcThreadState}
    {x : List AllocByte × MemoryState × List AllocConcExtra × ConcThreadState × MoView}
    (h : applyAtomicRmwGated tid ord aid off sz msgIdx toTs computeNext s th = some (.ok x)) :
    applyAtomicRmwOrc11 tid ord aid off sz msgIdx toTs computeNext s th = some (.ok x) :=
  scGate_ok_elim h

theorem applyAtomicCasGated_ok_elim {isWeak : Bool} {tid : ThreadId}
    {succOrd failOrd : AtomicOrdering} {aid : AllocId} {off sz msgIdx : Nat}
    {toTs : DenseTime} {spuriousFail : Bool}
    {bytesMatch : List AllocByte → Except FaultKind Bool} {newBytes : List AllocByte}
    {s : ConcurrentState} {th : ConcThreadState}
    {x : Bool × List AllocByte × MemoryState × List AllocConcExtra × ConcThreadState × MoView}
    (h : applyAtomicCasGated isWeak tid succOrd failOrd aid off sz msgIdx toTs spuriousFail
      bytesMatch newBytes s th = some (.ok x)) :
    applyAtomicCasOrc11 isWeak tid succOrd failOrd aid off sz msgIdx toTs spuriousFail
      bytesMatch newBytes s th = some (.ok x) :=
  scGate_ok_elim h

/-- A `SeqCst` load that only the `SeqCst` bounds reject (the `Acquire` load of
the same message is not rejected) faults once any thread has executed a
non-`SeqCst` atomic access. -/
theorem applyAtomicLoadGated_mixed_sc_reject_faults {tid : ThreadId}
    {aid : AllocId} {off sz msgIdx : Nat} {s : ConcurrentState} {th : ConcThreadState}
    (hMixed : scAnyMixed s.threads = true)
    (hCore : applyAtomicLoadOrc11 tid .seqCst aid off sz msgIdx s th = none)
    (hDemoted : (applyAtomicLoadOrc11 tid .acquire aid off sz msgIdx s th).isSome = true) :
    applyAtomicLoadGated tid .seqCst aid off sz msgIdx s th = some (.error .unsupported) := by
  dsimp only [applyAtomicLoadGated, scDemoteLoadOrd]
  rw [hMixed, hCore]
  exact scGate_mixed_reject_faults _ hDemoted

theorem applyAtomicLoadOrc11_release_ub (tid : ThreadId) (aid : AllocId)
    (off sz msgIdx : Nat) (s : ConcurrentState) (th : ConcThreadState) :
    applyAtomicLoadOrc11 tid .release aid off sz msgIdx s th = some (.error .undefined) := rfl

/-- Exact operational decomposition of a successful `applyAtomicLoadOrc11`
transition (including `Op-SC2'` `.seqCst` bounds). -/
theorem applyAtomicLoadOrc11_ok_elim {tid : ThreadId} {ord : AtomicOrdering}
    {aid : AllocId} {off sz msgIdx : Nat} {s : ConcurrentState} {th th' : ConcThreadState}
    {bs : List AllocByte} {exs' : List AllocConcExtra} {g' : MoView}
    (hLoad : applyAtomicLoadOrc11 tid ord aid off sz msgIdx s th = some (.ok (bs, exs', th', g'))) :
    (ord = .relaxed ∨ ord = .acquire ∨ ord = .seqCst) ∧
    ∃ alloc ex1 reframed ex2 pool msg,
      lookupLiveAllocRange s.mem aid off sz = some alloc ∧
      applyAtomicReadRange tid th.hbClocks.hbCur off sz (getExtra s.concExtras aid) =
        .ok (ex1, reframed) ∧
      prepareAtomicPool alloc ex1 reframed off sz = (ex2, pool) ∧
      listGet? pool.msgs msgIdx = some msg ∧
      ConcDenseLe (moViewGet th.moCur (aid, off)) msg.toTs ∧
      (ord = .seqCst →
        ConcDenseLe (moViewGet s.sGlobalSc (aid, off)) msg.toTs ∧
        ConcDenseLe (moViewGet th.sHbCur (aid, off)) msg.toTs) ∧
      bs = msg.bytes ∧
      (th', g') = applyLoadViewUpdate ord (aid, off) msg s.sGlobalSc th := by
  cases ord with
  | release | acqRel => dsimp only [applyAtomicLoadOrc11] at hLoad; nomatch hLoad
  | relaxed | acquire =>
    dsimp only [applyAtomicLoadOrc11] at hLoad
    cases hAlloc : lookupLiveAllocRange s.mem aid off sz with
    | none => rw [hAlloc] at hLoad; nomatch hLoad
    | some alloc =>
      rw [hAlloc] at hLoad; dsimp only at hLoad
      cases hRd : applyAtomicReadRange tid th.hbClocks.hbCur off sz (getExtra s.concExtras aid) with
      | error _ => rw [hRd] at hLoad; nomatch hLoad
      | ok p1 =>
        cases p1 with
        | mk ex1 reframed =>
          rw [hRd] at hLoad; dsimp only at hLoad
          cases hPool : prepareAtomicPool alloc ex1 reframed off sz with
          | mk ex2 pool =>
            rw [hPool] at hLoad; dsimp only at hLoad
            cases hMsg : listGet? pool.msgs msgIdx with
            | none => rw [hMsg] at hLoad; nomatch hLoad
            | some msg =>
              rw [hMsg] at hLoad; dsimp only at hLoad
              cases hLe : DenseTime.le (moViewGet th.moCur (aid, off)) msg.toTs with
              | false => rw [hLe] at hLoad; nomatch hLoad
              | true =>
                rw [hLe] at hLoad
                rw [dec_ite_bool_false (c := AtomicOrdering.beq _ .seqCst) rfl] at hLoad
                rw [dec_ite_bool_false (c := !true || !true) rfl] at hLoad
                cases hUpd : applyLoadViewUpdate _ (aid, off) msg s.sGlobalSc th with
                | mk th1 g1 =>
                  rw [hUpd] at hLoad; dsimp only at hLoad
                  injection hLoad with hOk; injection hOk with hTuple
                  injection hTuple with hBs hRest1
                  injection hRest1 with _ hRest2
                  injection hRest2 with hTh hG
                  subst hTh; subst hG
                  first
                  | exact ⟨Or.inl rfl, alloc, ex1, reframed, ex2, pool, msg,
                      rfl, rfl, hPool, hMsg, hLe, (fun h => by nomatch h), hBs.symm, hUpd.symm⟩
                  | exact ⟨Or.inr (Or.inl rfl), alloc, ex1, reframed, ex2, pool, msg,
                      rfl, rfl, hPool, hMsg, hLe, (fun h => by nomatch h), hBs.symm, hUpd.symm⟩
  | seqCst =>
    dsimp only [applyAtomicLoadOrc11] at hLoad
    cases hAlloc : lookupLiveAllocRange s.mem aid off sz with
    | none => rw [hAlloc] at hLoad; nomatch hLoad
    | some alloc =>
      rw [hAlloc] at hLoad; dsimp only at hLoad
      cases hRd : applyAtomicReadRange tid th.hbClocks.hbCur off sz (getExtra s.concExtras aid) with
      | error _ => rw [hRd] at hLoad; nomatch hLoad
      | ok p1 =>
        cases p1 with
        | mk ex1 reframed =>
          rw [hRd] at hLoad; dsimp only at hLoad
          cases hPool : prepareAtomicPool alloc ex1 reframed off sz with
          | mk ex2 pool =>
            rw [hPool] at hLoad; dsimp only at hLoad
            cases hMsg : listGet? pool.msgs msgIdx with
            | none => rw [hMsg] at hLoad; nomatch hLoad
            | some msg =>
              rw [hMsg] at hLoad; dsimp only at hLoad
              cases hLe : DenseTime.le (moViewGet th.moCur (aid, off)) msg.toTs with
              | false => rw [hLe] at hLoad; nomatch hLoad
              | true =>
                rw [hLe] at hLoad
                cases hSc1 : DenseTime.le (moViewGet s.sGlobalSc (aid, off)) msg.toTs with
                | false => rw [hSc1] at hLoad; nomatch hLoad
                | true =>
                  rw [hSc1] at hLoad
                  cases hSc2 : DenseTime.le (moViewGet th.sHbCur (aid, off)) msg.toTs with
                  | false => rw [hSc2] at hLoad; nomatch hLoad
                  | true =>
                    rw [hSc2] at hLoad
                    rw [dec_ite_bool_true (c := AtomicOrdering.beq .seqCst .seqCst) rfl] at hLoad
                    rw [dec_ite_bool_false (c := !true || !(true && true)) rfl] at hLoad
                    cases hUpd : applyLoadViewUpdate .seqCst (aid, off) msg s.sGlobalSc th with
                    | mk th1 g1 =>
                      rw [hUpd] at hLoad; dsimp only at hLoad
                      injection hLoad with hOk; injection hOk with hTuple
                      injection hTuple with hBs hRest1
                      injection hRest1 with _ hRest2
                      injection hRest2 with hTh hG
                      subst hTh; subst hG
                      exact ⟨Or.inr (Or.inr rfl), alloc, ex1, reframed, ex2, pool, msg,
                        rfl, rfl, hPool, hMsg, hLe, (fun _ => ⟨hSc1, hSc2⟩), hBs.symm, hUpd.symm⟩

/-- Direct operational bridge: an `Acquire` `applyAtomicLoadOrc11` transfers any
message-carried invariant `Inv` into the post-load thread view `th'`. -/
theorem applyAtomicLoadOrc11_acquire_vprop {M : Type} {pcm : ResPCM M}
    {tid : ThreadId} {aid : AllocId} {off sz msgIdx : Nat}
    {s : ConcurrentState} {th th' : ConcThreadState}
    {bs : List AllocByte} {exs' : List AllocConcExtra} {g' : MoView}
    {Inv : VProp concViewModel pcm} {m : M}
    (hLoad : applyAtomicLoadOrc11 tid .acquire aid off sz msgIdx s th =
      some (.ok (bs, exs', th', g')))
    (hPoolInv : ∀ msg : AtomicMsgInterval, msg.bytes = bs →
      (vAt (msgRelView msg) Inv).holds (threadFenceStateOf th).cur m) :
    Inv.holds (threadFenceStateOf th').cur m := by
  let ⟨_, _, _, _, _, _, msg, _, _, _, _, _, _, hBs, hUpd⟩ := applyAtomicLoadOrc11_ok_elim hLoad
  have hTh : th' = (applyLoadViewUpdate .acquire (aid, off) msg s.sGlobalSc th).1 :=
    congrArg Prod.fst hUpd
  rw [hTh]
  exact applyLoadViewUpdate_acquire_vprop (aid, off) msg s.sGlobalSc th Inv m (hPoolInv msg hBs.symm)

/-- Direct operational bridge: a `SeqCst` `applyAtomicLoadOrc11` transfers any
message-carried invariant `Inv` into the post-load thread view `th'`. -/
theorem applyAtomicLoadOrc11_seqCst_vprop {M : Type} {pcm : ResPCM M}
    {tid : ThreadId} {aid : AllocId} {off sz msgIdx : Nat}
    {s : ConcurrentState} {th th' : ConcThreadState}
    {bs : List AllocByte} {exs' : List AllocConcExtra} {g' : MoView}
    {Inv : VProp concViewModel pcm} {m : M}
    (hLoad : applyAtomicLoadOrc11 tid .seqCst aid off sz msgIdx s th =
      some (.ok (bs, exs', th', g')))
    (hPoolInv : ∀ msg : AtomicMsgInterval, msg.bytes = bs →
      (vAt (msgRelView msg) Inv).holds (threadFenceStateOf th).cur m) :
    Inv.holds (threadFenceStateOf th').cur m := by
  let ⟨_, _, _, _, _, _, msg, _, _, _, _, _, _, hBs, hUpd⟩ := applyAtomicLoadOrc11_ok_elim hLoad
  have hTh : th' = (applyLoadViewUpdate .seqCst (aid, off) msg s.sGlobalSc th).1 :=
    congrArg Prod.fst hUpd
  rw [hTh]
  exact applyLoadViewUpdate_seqCst_vprop (aid, off) msg s.sGlobalSc th Inv m (hPoolInv msg hBs.symm)

/-- Direct operational bridge: a `Relaxed` `applyAtomicLoadOrc11` records any
message-carried invariant `P` into `fslAcqMod` at `th'.acq`, ready for
`fence(Acquire)`. -/
theorem applyAtomicLoadOrc11_relaxed_fslAcq {M : Type} {pcm : ResPCM M}
    {tid : ThreadId} {aid : AllocId} {off sz msgIdx : Nat}
    {s : ConcurrentState} {th th' : ConcThreadState}
    {bs : List AllocByte} {exs' : List AllocConcExtra} {g' : MoView}
    {P : VProp concViewModel pcm} {m : M}
    (hLoad : applyAtomicLoadOrc11 tid .relaxed aid off sz msgIdx s th =
      some (.ok (bs, exs', th', g')))
    (hPoolInv : ∀ msg : AtomicMsgInterval, msg.bytes = bs →
      (vAt (msgRelView msg) P).holds (threadFenceStateOf th).cur m) :
    (fslAcqMod (threadFenceStateOf th').acq P).holds (threadFenceStateOf th').cur m := by
  let ⟨_, _, _, _, _, _, msg, _, _, _, _, _, _, hBs, hUpd⟩ := applyAtomicLoadOrc11_ok_elim hLoad
  have hTh : th' = (applyLoadViewUpdate .relaxed (aid, off) msg s.sGlobalSc th).1 :=
    congrArg Prod.fst hUpd
  rw [hTh]
  exact applyLoadViewUpdate_relaxed_fslAcq (aid, off) msg s.sGlobalSc th P m (hPoolInv msg hBs.symm)

/-- Published message constructed by `commitAtomicStoreMsg`. -/
@[expose] noncomputable def storeCommittedMsg (ord : AtomicOrdering) (aid : AllocId)
    (off : Nat) (fromTs toTs : DenseTime) (newBytes : List AllocByte)
    (sGlobalSc : MoView) (th : ConcThreadState) : AtomicMsgInterval :=
  let isSc := AtomicOrdering.beq ord .seqCst
  let writesRel := AtomicOrdering.beq ord .release || isSc
  let moCur' := moViewSet th.moCur (aid, off) toTs
  let sGlobalSc' :=
    if isSc then moViewSet sGlobalSc (aid, off) toTs
    else sGlobalSc
  let sHbCur' :=
    if isSc then moViewSet (moViewJoin th.sHbCur sGlobalSc') (aid, off) toTs
    else th.sHbCur
  let (pubMo, pubHb, pubSRel) :=
    if writesRel then (moCur', th.hbClocks.hbCur, sHbCur')
    else (th.moRel, th.hbClocks.hbFenceRel, th.sHbRel)
  { fromTs := fromTs, toTs := toTs, bytes := newBytes
    relMoView := pubMo, relHbClock := pubHb, sRel := pubSRel }

theorem commitAtomicStoreMsg_eq (ord : AtomicOrdering) (aid : AllocId) (off sz : Nat)
    (fromTs toTs : DenseTime) (newBytes : List AllocByte)
    (mem : MemoryState) (ex : AllocConcExtra) (pool : AtomicPoolEntry)
    (sGlobalSc : MoView) (th : ConcThreadState) :
    let isSc := AtomicOrdering.beq ord .seqCst
    let sGlobalSc' := if isSc then moViewSet sGlobalSc (aid, off) toTs else sGlobalSc
    let sHbCur' := if isSc then moViewSet (moViewJoin th.sHbCur sGlobalSc') (aid, off) toTs else th.sHbCur
    let (mem', ex') := appendAtomicMsg aid off sz
      (storeCommittedMsg ord aid off fromTs toTs newBytes sGlobalSc th) mem ex pool
    commitAtomicStoreMsg ord aid off sz fromTs toTs newBytes mem ex pool sGlobalSc th =
      (mem', ex',
       { th with
         moCur := moViewSet th.moCur (aid, off) toTs, sHbCur := sHbCur'
         scMixed := th.scMixed || !isSc },
       sGlobalSc') :=
  rfl

theorem commitAtomicStoreMsg_cur_mono (ord : AtomicOrdering) (aid : AllocId) (off sz : Nat)
    (fromTs toTs : DenseTime) (newBytes : List AllocByte)
    (mem : MemoryState) (ex : AllocConcExtra) (pool : AtomicPoolEntry)
    (sGlobalSc : MoView) (th : ConcThreadState) :
    concViewModel.le (threadFenceStateOf th).cur
      (threadFenceStateOf
        (commitAtomicStoreMsg ord aid off sz fromTs toTs newBytes mem ex pool sGlobalSc th).2.2.1).cur := by
  rw [commitAtomicStoreMsg_eq]
  exact concViewLe_moViewSet (threadFenceStateOf th).cur (aid, off) toTs

theorem commitAtomicStoreMsg_release_vprop {M : Type} {pcm : ResPCM M}
    (aid : AllocId) (off : Nat) (fromTs toTs : DenseTime) (newBytes : List AllocByte)
    (sGlobalSc : MoView) (th : ConcThreadState) (Inv : VProp concViewModel pcm) (m : M)
    (hInv : Inv.holds (threadFenceStateOf th).cur m) :
    Inv.holds (msgRelView (storeCommittedMsg .release aid off fromTs toTs newBytes sGlobalSc th)) m := by
  dsimp only [storeCommittedMsg, msgRelView]
  have hEq : (AtomicOrdering.beq .release .release || AtomicOrdering.beq .release .seqCst) = true := rfl
  rw [dec_ite_bool_true hEq]
  have hPub := mutex_release_publish (threadFenceStateOf th) Inv m hInv
  exact Inv.upClosed (threadFenceStateOf th).cur _ m m
    (concViewLe_moViewSet (threadFenceStateOf th).cur (aid, off) toTs) (ResSub.refl pcm m) hPub

theorem commitAtomicStoreMsg_seqCst_vprop {M : Type} {pcm : ResPCM M}
    (aid : AllocId) (off : Nat) (fromTs toTs : DenseTime) (newBytes : List AllocByte)
    (sGlobalSc : MoView) (th : ConcThreadState) (Inv : VProp concViewModel pcm) (m : M)
    (hInv : Inv.holds (threadFenceStateOf th).cur m) :
    Inv.holds (msgRelView (storeCommittedMsg .seqCst aid off fromTs toTs newBytes sGlobalSc th)) m := by
  dsimp only [storeCommittedMsg, msgRelView]
  have hEq : (AtomicOrdering.beq .seqCst .release || AtomicOrdering.beq .seqCst .seqCst) = true := rfl
  rw [dec_ite_bool_true hEq]
  have hPub := mutex_release_publish (threadFenceStateOf th) Inv m hInv
  exact Inv.upClosed (threadFenceStateOf th).cur _ m m
    (concViewLe_moViewSet (threadFenceStateOf th).cur (aid, off) toTs) (ResSub.refl pcm m) hPub

theorem commitAtomicStoreMsg_relaxed_fslRel {M : Type} {pcm : ResPCM M}
    (aid : AllocId) (off : Nat) (fromTs toTs : DenseTime) (newBytes : List AllocByte)
    (sGlobalSc : MoView) (th : ConcThreadState) (P : VProp concViewModel pcm) (m : M)
    (hRel : (fslRelMod concViewModel pcm (threadFenceStateOf th).rel P).holds
      (threadFenceStateOf th).cur m) :
    P.holds (msgRelView (storeCommittedMsg .relaxed aid off fromTs toTs newBytes sGlobalSc th)) m := by
  dsimp only [storeCommittedMsg, msgRelView]
  have hEq : (AtomicOrdering.beq .relaxed .release || AtomicOrdering.beq .relaxed .seqCst) = false := rfl
  rw [dec_ite_bool_false hEq]
  exact fslRel_publish_relaxed_store (threadFenceStateOf th) P m hRel

theorem applyAtomicStoreOrc11_acquire_ub (tid : ThreadId) (aid : AllocId)
    (off sz : Nat) (fromTs toTs : DenseTime) (newBytes : List AllocByte)
    (s : ConcurrentState) (th : ConcThreadState) :
    applyAtomicStoreOrc11 tid .acquire aid off sz fromTs toTs newBytes s th =
      some (.error .undefined) := rfl

/-- Exact operational decomposition of a successful `applyAtomicStoreOrc11`
transition (including `Op-SC2'` `.seqCst` bounds). -/
theorem applyAtomicStoreOrc11_ok_elim {tid : ThreadId} {ord : AtomicOrdering}
    {aid : AllocId} {off sz : Nat} {fromTs toTs : DenseTime} {newBytes : List AllocByte}
    {s : ConcurrentState} {th th' : ConcThreadState}
    {mem' : MemoryState} {exs' : List AllocConcExtra} {g' : MoView}
    (hStore : applyAtomicStoreOrc11 tid ord aid off sz fromTs toTs newBytes s th =
      some (.ok (mem', exs', th', g'))) :
    (ord = .relaxed ∨ ord = .release ∨ ord = .seqCst) ∧
    ∃ alloc ex1 reframed ex2 pool ex3,
      lookupLiveAllocRange s.mem aid off sz = some alloc ∧
      applyAtomicWriteRange tid false th.hbClocks.hbCur off sz (getExtra s.concExtras aid) =
        .ok (ex1, reframed) ∧
      prepareAtomicPool alloc ex1 reframed off sz = (ex2, pool) ∧
      ConcDenseLt fromTs toTs ∧
      ConcDenseLt (moViewGet th.moCur (aid, off)) toTs ∧
      disjointFromPool fromTs toTs pool.msgs = true ∧
      (ord = .seqCst → ConcDenseLt (moViewGet s.sGlobalSc (aid, off)) toTs) ∧
      commitAtomicStoreMsg ord aid off sz fromTs toTs newBytes s.mem ex2 pool s.sGlobalSc th =
        (mem', ex3, th', g') ∧
      exs' = setExtra s.concExtras ex3 := by
  cases ord with
  | acquire | acqRel => dsimp only [applyAtomicStoreOrc11] at hStore; nomatch hStore
  | relaxed | release =>
    dsimp only [applyAtomicStoreOrc11] at hStore
    cases hLen : Nat.beq newBytes.length sz with
    | false => rw [hLen] at hStore; nomatch hStore
    | true =>
      rw [hLen] at hStore; rw [dec_ite_bool_false (c := !true) rfl] at hStore
      cases hAlloc : lookupLiveAllocRange s.mem aid off sz with
      | none => rw [hAlloc] at hStore; nomatch hStore
      | some alloc =>
        rw [hAlloc] at hStore; dsimp only at hStore
        cases hWr : applyAtomicWriteRange tid false th.hbClocks.hbCur off sz
            (getExtra s.concExtras aid) with
        | error _ => rw [hWr] at hStore; nomatch hStore
        | ok p1 =>
          cases p1 with
          | mk ex1 reframed =>
            rw [hWr] at hStore; dsimp only at hStore
            cases hPool : prepareAtomicPool alloc ex1 reframed off sz with
            | mk ex2 pool =>
              rw [hPool] at hStore; dsimp only at hStore
              cases hLt1 : DenseTime.lt fromTs toTs with
              | false => rw [hLt1] at hStore; nomatch hStore
              | true =>
                rw [hLt1] at hStore
                cases hLt2 : DenseTime.lt (moViewGet th.moCur (aid, off)) toTs with
                | false => rw [hLt2] at hStore; nomatch hStore
                | true =>
                  rw [hLt2] at hStore
                  cases hDisj : disjointFromPool fromTs toTs pool.msgs with
                  | false => rw [hDisj] at hStore; nomatch hStore
                  | true =>
                    rw [hDisj] at hStore
                    rw [dec_ite_bool_false (c := AtomicOrdering.beq _ .seqCst) rfl] at hStore
                    rw [dec_ite_bool_false (c := !true || !true || !true || !true) rfl] at hStore
                    cases hCom : commitAtomicStoreMsg _ aid off sz fromTs toTs newBytes s.mem ex2 pool s.sGlobalSc th with
                    | mk m1 rest1 =>
                      cases rest1 with
                      | mk ex3 rest2 =>
                        cases rest2 with
                        | mk th1 g1 =>
                          rw [hCom] at hStore; dsimp only at hStore
                          injection hStore with hOk; injection hOk with hTuple
                          injection hTuple with hM hR1; injection hR1 with hE hR2
                          injection hR2 with hT hG
                          subst hM; subst hE; subst hT; subst hG
                          first
                          | exact ⟨Or.inl rfl, alloc, ex1, reframed, ex2, pool, ex3,
                              rfl, rfl, hPool, hLt1, hLt2, hDisj, (fun h => by nomatch h), hCom, rfl⟩
                          | exact ⟨Or.inr (Or.inl rfl), alloc, ex1, reframed, ex2, pool, ex3,
                              rfl, rfl, hPool, hLt1, hLt2, hDisj, (fun h => by nomatch h), hCom, rfl⟩
  | seqCst =>
    dsimp only [applyAtomicStoreOrc11] at hStore
    cases hLen : Nat.beq newBytes.length sz with
    | false => rw [hLen] at hStore; nomatch hStore
    | true =>
      rw [hLen] at hStore; rw [dec_ite_bool_false (c := !true) rfl] at hStore
      cases hAlloc : lookupLiveAllocRange s.mem aid off sz with
      | none => rw [hAlloc] at hStore; nomatch hStore
      | some alloc =>
        rw [hAlloc] at hStore; dsimp only at hStore
        cases hWr : applyAtomicWriteRange tid false th.hbClocks.hbCur off sz
            (getExtra s.concExtras aid) with
        | error _ => rw [hWr] at hStore; nomatch hStore
        | ok p1 =>
          cases p1 with
          | mk ex1 reframed =>
            rw [hWr] at hStore; dsimp only at hStore
            cases hPool : prepareAtomicPool alloc ex1 reframed off sz with
            | mk ex2 pool =>
              rw [hPool] at hStore; dsimp only at hStore
              cases hLt1 : DenseTime.lt fromTs toTs with
              | false => rw [hLt1] at hStore; nomatch hStore
              | true =>
                rw [hLt1] at hStore
                cases hLt2 : DenseTime.lt (moViewGet th.moCur (aid, off)) toTs with
                | false => rw [hLt2] at hStore; nomatch hStore
                | true =>
                  rw [hLt2] at hStore
                  cases hDisj : disjointFromPool fromTs toTs pool.msgs with
                  | false => rw [hDisj] at hStore; nomatch hStore
                  | true =>
                    rw [hDisj] at hStore
                    cases hSc : DenseTime.lt (moViewGet s.sGlobalSc (aid, off)) toTs with
                    | false => rw [hSc] at hStore; nomatch hStore
                    | true =>
                      rw [hSc] at hStore
                      rw [dec_ite_bool_true (c := AtomicOrdering.beq .seqCst .seqCst) rfl] at hStore
                      rw [dec_ite_bool_false (c := !true || !true || !true || !true) rfl] at hStore
                      cases hCom : commitAtomicStoreMsg .seqCst aid off sz fromTs toTs newBytes s.mem ex2 pool s.sGlobalSc th with
                      | mk m1 rest1 =>
                        cases rest1 with
                        | mk ex3 rest2 =>
                          cases rest2 with
                          | mk th1 g1 =>
                            rw [hCom] at hStore; dsimp only at hStore
                            injection hStore with hOk; injection hOk with hTuple
                            injection hTuple with hM hR1; injection hR1 with hE hR2
                            injection hR2 with hT hG
                            subst hM; subst hE; subst hT; subst hG
                            exact ⟨Or.inr (Or.inr rfl), alloc, ex1, reframed, ex2, pool, ex3,
                              rfl, rfl, hPool, hLt1, hLt2, hDisj, (fun _ => hSc), hCom, rfl⟩

/-- Direct operational bridge: a `Release` `applyAtomicStoreOrc11` publishes a
committed message carrying `Inv` at `msgRelView` and monotonically updates
`th'`. -/
theorem applyAtomicStoreOrc11_release_vprop {M : Type} {pcm : ResPCM M}
    {tid : ThreadId} {aid : AllocId} {off sz : Nat} {fromTs toTs : DenseTime}
    {newBytes : List AllocByte} {s : ConcurrentState} {th th' : ConcThreadState}
    {mem' : MemoryState} {exs' : List AllocConcExtra} {g' : MoView}
    (Inv : VProp concViewModel pcm) (m : M)
    (hStore : applyAtomicStoreOrc11 tid .release aid off sz fromTs toTs newBytes s th =
      some (.ok (mem', exs', th', g')))
    (hInv : Inv.holds (threadFenceStateOf th).cur m) :
    let committed := storeCommittedMsg .release aid off fromTs toTs newBytes s.sGlobalSc th
    Inv.holds (msgRelView committed) m ∧
    concViewModel.le (threadFenceStateOf th).cur (threadFenceStateOf th').cur := by
  let ⟨_, _, _, _, ex2, pool, ex3, _, _, _, _, _, _, _, hCom, _⟩ :=
    applyAtomicStoreOrc11_ok_elim hStore
  have hTh : th' = (commitAtomicStoreMsg .release aid off sz fromTs toTs newBytes s.mem ex2 pool s.sGlobalSc th).2.2.1 := by
    rw [hCom]
  rw [hTh]
  exact ⟨commitAtomicStoreMsg_release_vprop aid off fromTs toTs newBytes s.sGlobalSc th Inv m hInv,
    commitAtomicStoreMsg_cur_mono .release aid off sz fromTs toTs newBytes s.mem ex2 pool s.sGlobalSc th⟩

/-- Direct operational bridge: a `SeqCst` `applyAtomicStoreOrc11` publishes a
committed message carrying `Inv` at `msgRelView` and monotonically updates
`th'`. -/
theorem applyAtomicStoreOrc11_seqCst_vprop {M : Type} {pcm : ResPCM M}
    {tid : ThreadId} {aid : AllocId} {off sz : Nat} {fromTs toTs : DenseTime}
    {newBytes : List AllocByte} {s : ConcurrentState} {th th' : ConcThreadState}
    {mem' : MemoryState} {exs' : List AllocConcExtra} {g' : MoView}
    (Inv : VProp concViewModel pcm) (m : M)
    (hStore : applyAtomicStoreOrc11 tid .seqCst aid off sz fromTs toTs newBytes s th =
      some (.ok (mem', exs', th', g')))
    (hInv : Inv.holds (threadFenceStateOf th).cur m) :
    let committed := storeCommittedMsg .seqCst aid off fromTs toTs newBytes s.sGlobalSc th
    Inv.holds (msgRelView committed) m ∧
    concViewModel.le (threadFenceStateOf th).cur (threadFenceStateOf th').cur := by
  let ⟨_, _, _, _, ex2, pool, ex3, _, _, _, _, _, _, _, hCom, _⟩ :=
    applyAtomicStoreOrc11_ok_elim hStore
  have hTh : th' = (commitAtomicStoreMsg .seqCst aid off sz fromTs toTs newBytes s.mem ex2 pool s.sGlobalSc th).2.2.1 := by
    rw [hCom]
  rw [hTh]
  exact ⟨commitAtomicStoreMsg_seqCst_vprop aid off fromTs toTs newBytes s.sGlobalSc th Inv m hInv,
    commitAtomicStoreMsg_cur_mono .seqCst aid off sz fromTs toTs newBytes s.mem ex2 pool s.sGlobalSc th⟩

/-- Direct operational bridge: a `Relaxed` `applyAtomicStoreOrc11` publishes any
`fslRelMod`-prepared `P` from the thread's prior `fence(Release)` snapshot. -/
theorem applyAtomicStoreOrc11_relaxed_fslRel {M : Type} {pcm : ResPCM M}
    {tid : ThreadId} {aid : AllocId} {off sz : Nat} {fromTs toTs : DenseTime}
    {newBytes : List AllocByte} {s : ConcurrentState} {th th' : ConcThreadState}
    {mem' : MemoryState} {exs' : List AllocConcExtra} {g' : MoView}
    (P : VProp concViewModel pcm) (m : M)
    (hStore : applyAtomicStoreOrc11 tid .relaxed aid off sz fromTs toTs newBytes s th =
      some (.ok (mem', exs', th', g')))
    (hRel : (fslRelMod concViewModel pcm (threadFenceStateOf th).rel P).holds
      (threadFenceStateOf th).cur m) :
    let committed := storeCommittedMsg .relaxed aid off fromTs toTs newBytes s.sGlobalSc th
    P.holds (msgRelView committed) m ∧
    concViewModel.le (threadFenceStateOf th).cur (threadFenceStateOf th').cur := by
  let ⟨_, _, _, _, ex2, pool, ex3, _, _, _, _, _, _, _, hCom, _⟩ :=
    applyAtomicStoreOrc11_ok_elim hStore
  have hTh : th' = (commitAtomicStoreMsg .relaxed aid off sz fromTs toTs newBytes s.mem ex2 pool s.sGlobalSc th).2.2.1 := by
    rw [hCom]
  rw [hTh]
  exact ⟨commitAtomicStoreMsg_relaxed_fslRel aid off fromTs toTs newBytes s.sGlobalSc th P m hRel,
    commitAtomicStoreMsg_cur_mono .relaxed aid off sz fromTs toTs newBytes s.mem ex2 pool s.sGlobalSc th⟩

/-- Published message constructed by `commitAtomicRmwMsg` (`P0982R1` release
sequence + `Op-SC2'` `sRel`). -/
@[expose] noncomputable def rmwCommittedMsg (ord : AtomicOrdering) (aid : AllocId)
    (off : Nat) (toTs : DenseTime) (msg : AtomicMsgInterval) (newBytes : List AllocByte)
    (sGlobalSc : MoView) (th : ConcThreadState) : AtomicMsgInterval :=
  let isSc := AtomicOrdering.beq ord .seqCst
  let readsAcq := AtomicOrdering.beq ord .acquire || AtomicOrdering.beq ord .acqRel || isSc
  let writesRel := AtomicOrdering.beq ord .release || AtomicOrdering.beq ord .acqRel || isSc
  let moCurRead := if readsAcq then moViewJoin th.moCur msg.relMoView else th.moCur
  let hbCurRead := if readsAcq then hbJoin th.hbClocks.hbCur msg.relHbClock else th.hbClocks.hbCur
  let sHbCurRead := if readsAcq then moViewJoin th.sHbCur msg.sRel else th.sHbCur
  let moCur' := moViewSet moCurRead (aid, off) toTs
  let sGlobalSc' :=
    if isSc then moViewSet sGlobalSc (aid, off) toTs
    else sGlobalSc
  let sHbCur' :=
    if isSc then moViewSet (moViewJoin sHbCurRead sGlobalSc') (aid, off) toTs
    else sHbCurRead
  let relMo' := moViewJoin msg.relMoView (if writesRel then moCur' else th.moRel)
  let relHb' := hbJoin msg.relHbClock (if writesRel then hbCurRead else th.hbClocks.hbFenceRel)
  let sRel' := moViewJoin msg.sRel (if writesRel then sHbCur' else th.sHbRel)
  { fromTs := msg.toTs, toTs := toTs, bytes := newBytes
    relMoView := relMo', relHbClock := relHb', sRel := sRel' }

theorem commitAtomicRmwMsg_eq (ord : AtomicOrdering) (aid : AllocId) (off sz : Nat)
    (toTs : DenseTime) (msg : AtomicMsgInterval) (newBytes : List AllocByte)
    (mem : MemoryState) (ex : AllocConcExtra) (pool : AtomicPoolEntry)
    (sGlobalSc : MoView) (th : ConcThreadState) :
    let isSc := AtomicOrdering.beq ord .seqCst
    let readsAcq := AtomicOrdering.beq ord .acquire || AtomicOrdering.beq ord .acqRel || isSc
    let moCurRead := if readsAcq then moViewJoin th.moCur msg.relMoView else th.moCur
    let hbCurRead := if readsAcq then hbJoin th.hbClocks.hbCur msg.relHbClock else th.hbClocks.hbCur
    let sHbCurRead := if readsAcq then moViewJoin th.sHbCur msg.sRel else th.sHbCur
    let sGlobalSc' := if isSc then moViewSet sGlobalSc (aid, off) toTs else sGlobalSc
    let sHbCur' := if isSc then moViewSet (moViewJoin sHbCurRead sGlobalSc') (aid, off) toTs else sHbCurRead
    let (mem', ex') := appendAtomicMsg aid off sz
      (rmwCommittedMsg ord aid off toTs msg newBytes sGlobalSc th) mem ex pool
    commitAtomicRmwMsg ord aid off sz toTs msg newBytes mem ex pool sGlobalSc th =
      (mem', ex', { th with
        moCur := moViewSet moCurRead (aid, off) toTs
        moAcq := moViewJoin th.moAcq msg.relMoView
        sHbCur := sHbCur'
        sHbAcq := moViewJoin th.sHbAcq msg.sRel
        hbClocks := { th.hbClocks with
          hbCur := hbCurRead, hbFenceAcq := hbJoin th.hbClocks.hbFenceAcq msg.relHbClock }
        scMixed := th.scMixed || !isSc },
       sGlobalSc') :=
  rfl

/-- `commitAtomicRmwMsg` publishes a view dominating
`ThreadFenceState.rmwPubView` for every `ORC11` + `Op-SC2'` ordering (`P0982R1`
release-sequence preservation). -/
theorem rmwCommittedMsg_dominates_rmwPubView (ord : AtomicOrdering) (aid : AllocId)
    (off : Nat) (toTs : DenseTime) (msg : AtomicMsgInterval) (newBytes : List AllocByte)
    (sGlobalSc : MoView) (th : ConcThreadState) :
    let isRel := AtomicOrdering.beq ord .release || AtomicOrdering.beq ord .acqRel ||
      AtomicOrdering.beq ord .seqCst
    concViewModel.le
      ((threadFenceStateOf th).rmwPubView concViewModel (msgRelView msg) isRel)
      (msgRelView (rmwCommittedMsg ord aid off toTs msg newBytes sGlobalSc th)) := by
  dsimp only [ThreadFenceState.rmwPubView, ThreadFenceState.storePubView,
    rmwCommittedMsg, msgRelView, threadFenceStateOf, concViewModel, prodViewModel]
  have hMoCur : ConcMoViewLe th.moCur
      (moViewSet (if (AtomicOrdering.beq ord .acquire || AtomicOrdering.beq ord .acqRel ||
          AtomicOrdering.beq ord .seqCst) = true
        then moViewJoin th.moCur msg.relMoView else th.moCur) (aid, off) toTs) := by
    cases AtomicOrdering.beq ord .acquire || AtomicOrdering.beq ord .acqRel ||
        AtomicOrdering.beq ord .seqCst with
    | true =>
      rw [ite_true_eq]
      exact concMoViewLe_trans (concMoViewLe_join_left _ _) (concMoViewLe_set_right _ _ _)
    | false =>
      rw [ite_false_eq]
      exact concMoViewLe_set_right _ _ _
  have hHbCur : ConcHbLe th.hbClocks.hbCur
      (if (AtomicOrdering.beq ord .acquire || AtomicOrdering.beq ord .acqRel ||
          AtomicOrdering.beq ord .seqCst) = true
        then hbJoin th.hbClocks.hbCur msg.relHbClock else th.hbClocks.hbCur) := by
    cases AtomicOrdering.beq ord .acquire || AtomicOrdering.beq ord .acqRel ||
        AtomicOrdering.beq ord .seqCst with
    | true => rw [ite_true_eq]; exact concHbViewModel.le_join_left _ _
    | false => rw [ite_false_eq]; exact concHbViewModel.le_refl _
  cases AtomicOrdering.beq ord .release || AtomicOrdering.beq ord .acqRel ||
      AtomicOrdering.beq ord .seqCst with
  | true =>
    rw [ite_true_eq, ite_true_eq, ite_true_eq]
    exact ⟨concMoViewModel.join_mono_right _ hMoCur, concHbViewModel.join_mono_right _ hHbCur⟩
  | false =>
    rw [ite_false_eq, ite_false_eq, ite_false_eq]
    exact ⟨concMoViewLe_refl _, concHbViewModel.le_refl _⟩

/-- Direct operational `P0982R1` release-sequence chain bridge: an RMW
committing `rmwCommittedMsg` extending `msg` (`P₁`) with thread contribution
`P₂` at `storePubView isRel` allows any reader performing
`applyLoadViewUpdate .relaxed` followed by `applyFenceOrc11 .acquire` to
recover `P₁ ∗ P₂`. -/
theorem commitAtomicRmwMsg_release_seq_chain {M : Type} {pcm : ResPCM M}
    (ord : AtomicOrdering) (aid : AllocId) (off : Nat) (toTs : DenseTime)
    (msg : AtomicMsgInterval) (newBytes : List AllocByte) (sGlobalSc : MoView)
    (th reader readerAfterFence : ConcThreadState) (gAfter : MoView)
    (P₁ P₂ : VProp concViewModel pcm) (m₁ m₂ mComb : M)
    (hop : pcm.op m₁ m₂ = some mComb)
    (h₁ : P₁.holds (msgRelView msg) m₁)
    (h₂ : P₂.holds ((threadFenceStateOf th).storePubView
      (AtomicOrdering.beq ord .release || AtomicOrdering.beq ord .acqRel ||
        AtomicOrdering.beq ord .seqCst)) m₂)
    (hFence : applyFenceOrc11 .acquire sGlobalSc
      (applyLoadViewUpdate .relaxed (aid, off)
        (rmwCommittedMsg ord aid off toTs msg newBytes sGlobalSc th) sGlobalSc reader).1 =
        .ok (readerAfterFence, gAfter)) :
    (vSep P₁ P₂).holds (threadFenceStateOf readerAfterFence).cur mComb := by
  let isRel := AtomicOrdering.beq ord .release || AtomicOrdering.beq ord .acqRel ||
    AtomicOrdering.beq ord .seqCst
  let newMsg := rmwCommittedMsg ord aid off toTs msg newBytes sGlobalSc th
  have hSep := rmw_release_seq_chain (threadFenceStateOf th) (msgRelView msg) isRel
    P₁ P₂ m₁ m₂ mComb hop h₁ h₂ (threadFenceStateOf reader)
  dsimp only [applyFenceOrc11, applyLoadViewUpdate] at hFence
  have hEq0 : (AtomicOrdering.beq .relaxed .acquire || AtomicOrdering.beq .relaxed .seqCst) = false := rfl
  rw [dec_ite_bool_false hEq0] at hFence
  injection hFence with hPair; injection hPair with hEq _; subst hEq
  have hDom := rmwCommittedMsg_dominates_rmwPubView ord aid off toTs msg newBytes sGlobalSc th
  have hCurLe : concViewModel.le
      (((threadFenceStateOf reader).accumMsgAcq concViewModel
        ((threadFenceStateOf th).rmwPubView concViewModel (msgRelView msg) isRel)).applyAcqFence
        concViewModel).cur
      (moViewJoin (moViewSet reader.moCur (aid, off) toTs)
        (moViewJoin reader.moAcq newMsg.relMoView),
       hbJoin reader.hbClocks.hbCur (hbJoin reader.hbClocks.hbFenceAcq newMsg.relHbClock)) := by
    have hL : concViewModel.le (threadFenceStateOf reader).cur
        (moViewSet reader.moCur (aid, off) toTs, reader.hbClocks.hbCur) :=
      concViewLe_moViewSet (threadFenceStateOf reader).cur (aid, off) toTs
    have hR : concViewModel.le
        (concViewModel.join (threadFenceStateOf reader).acq
          ((threadFenceStateOf th).rmwPubView concViewModel (msgRelView msg) isRel))
        (concViewModel.join (threadFenceStateOf reader).acq (msgRelView newMsg)) :=
      concViewModel.join_mono_right _ hDom
    exact concViewModel.join_mono hL hR
  exact (vSep P₁ P₂).upClosed _ _ mComb mComb hCurLe (ResSub.refl pcm mComb) hSep

/-- Exact operational decomposition of a successful `applyAtomicRmwOrc11`
transition (including `Op-SC2'` `.seqCst` bounds). -/
theorem applyAtomicRmwOrc11_ok_elim {tid : ThreadId} {ord : AtomicOrdering}
    {aid : AllocId} {off sz msgIdx : Nat} {toTs : DenseTime}
    {computeNext : List AllocByte → Except FaultKind (List AllocByte)}
    {s : ConcurrentState} {th th' : ConcThreadState}
    {oldBytes : List AllocByte} {mem' : MemoryState} {exs' : List AllocConcExtra}
    {g' : MoView}
    (hRmw : applyAtomicRmwOrc11 tid ord aid off sz msgIdx toTs computeNext s th =
      some (.ok (oldBytes, mem', exs', th', g'))) :
    ∃ alloc ex1 reframed ex2 pool msg newBytes ex3,
      lookupLiveAllocRange s.mem aid off sz = some alloc ∧
      applyAtomicWriteRange tid true th.hbClocks.hbCur off sz (getExtra s.concExtras aid) =
        .ok (ex1, reframed) ∧
      prepareAtomicPool alloc ex1 reframed off sz = (ex2, pool) ∧
      listGet? pool.msgs msgIdx = some msg ∧
      ConcDenseLe (moViewGet th.moCur (aid, off)) msg.toTs ∧
      ConcDenseLt msg.toTs toTs ∧
      disjointFromPool msg.toTs toTs pool.msgs = true ∧
      (ord = .seqCst →
        ConcDenseLe (moViewGet s.sGlobalSc (aid, off)) msg.toTs ∧
        ConcDenseLe (moViewGet th.sHbCur (aid, off)) msg.toTs ∧
        ConcDenseLt (moViewGet s.sGlobalSc (aid, off)) toTs) ∧
      computeNext msg.bytes = .ok newBytes ∧
      oldBytes = msg.bytes ∧
      commitAtomicRmwMsg ord aid off sz toTs msg newBytes s.mem ex2 pool s.sGlobalSc th =
        (mem', ex3, th', g') ∧
      exs' = setExtra s.concExtras ex3 := by
  dsimp only [applyAtomicRmwOrc11] at hRmw
  cases hAlloc : lookupLiveAllocRange s.mem aid off sz with
  | none => rw [hAlloc] at hRmw; nomatch hRmw
  | some alloc =>
    rw [hAlloc] at hRmw; dsimp only at hRmw
    cases hWr : applyAtomicWriteRange tid true th.hbClocks.hbCur off sz
        (getExtra s.concExtras aid) with
    | error _ => rw [hWr] at hRmw; nomatch hRmw
    | ok p1 =>
      cases p1 with
      | mk ex1 reframed =>
        rw [hWr] at hRmw; dsimp only at hRmw
        cases hPool : prepareAtomicPool alloc ex1 reframed off sz with
        | mk ex2 pool =>
          rw [hPool] at hRmw; dsimp only at hRmw
          cases hMsg : listGet? pool.msgs msgIdx with
          | none => rw [hMsg] at hRmw; nomatch hRmw
          | some msg =>
            rw [hMsg] at hRmw; dsimp only at hRmw
            cases hLe : DenseTime.le (moViewGet th.moCur (aid, off)) msg.toTs with
            | false => rw [hLe] at hRmw; nomatch hRmw
            | true =>
              rw [hLe] at hRmw
              cases hLt : DenseTime.lt msg.toTs toTs with
              | false => rw [hLt] at hRmw; nomatch hRmw
              | true =>
                rw [hLt] at hRmw
                cases hDisj : disjointFromPool msg.toTs toTs pool.msgs with
                | false => rw [hDisj] at hRmw; nomatch hRmw
                | true =>
                  rw [hDisj] at hRmw
                  cases hOrd : ord with
                  | relaxed | acquire | release | acqRel =>
                    subst hOrd
                    rw [dec_ite_bool_false (c := AtomicOrdering.beq _ .seqCst) rfl] at hRmw
                    rw [dec_ite_bool_false (c := !true || !true || !true || !true) rfl] at hRmw
                    cases hComp : computeNext msg.bytes with
                    | error _ => rw [hComp] at hRmw; nomatch hRmw
                    | ok newBytes =>
                      rw [hComp] at hRmw; dsimp only at hRmw
                      cases hLen : Nat.beq newBytes.length sz with
                      | false => rw [hLen] at hRmw; nomatch hRmw
                      | true =>
                        rw [hLen] at hRmw
                        rw [dec_ite_bool_false (c := !true) rfl] at hRmw
                        cases hCom : commitAtomicRmwMsg _ aid off sz toTs msg newBytes s.mem ex2 pool s.sGlobalSc th with
                        | mk m1 rest1 =>
                          cases rest1 with
                          | mk ex3 rest2 =>
                            cases rest2 with
                            | mk th1 g1 =>
                              rw [hCom] at hRmw; dsimp only at hRmw
                              injection hRmw with hOk; injection hOk with hTuple
                              injection hTuple with hOld hR1; injection hR1 with hM hR2
                              injection hR2 with hE hR3; injection hR3 with hT hG
                              subst hM; subst hE; subst hT; subst hG
                              exact ⟨alloc, ex1, reframed, ex2, pool, msg,
                                newBytes, ex3, rfl, rfl, hPool, hMsg, hLe, hLt, hDisj,
                                (fun h => by nomatch h), hComp, hOld.symm, hCom, rfl⟩
                  | seqCst =>
                    subst hOrd
                    cases hSc1 : DenseTime.le (moViewGet s.sGlobalSc (aid, off)) msg.toTs with
                    | false => rw [hSc1] at hRmw; nomatch hRmw
                    | true =>
                      rw [hSc1] at hRmw
                      cases hSc2 : DenseTime.le (moViewGet th.sHbCur (aid, off)) msg.toTs with
                      | false => rw [hSc2] at hRmw; nomatch hRmw
                      | true =>
                        rw [hSc2] at hRmw
                        cases hSc3 : DenseTime.lt (moViewGet s.sGlobalSc (aid, off)) toTs with
                        | false => rw [hSc3] at hRmw; nomatch hRmw
                        | true =>
                          rw [hSc3] at hRmw
                          rw [dec_ite_bool_true (c := AtomicOrdering.beq .seqCst .seqCst) rfl] at hRmw
                          rw [dec_ite_bool_false (c := !true || !true || !true || !(true && true && true)) rfl] at hRmw
                          cases hComp : computeNext msg.bytes with
                          | error _ => rw [hComp] at hRmw; nomatch hRmw
                          | ok newBytes =>
                            rw [hComp] at hRmw; dsimp only at hRmw
                            cases hLen : Nat.beq newBytes.length sz with
                            | false => rw [hLen] at hRmw; nomatch hRmw
                            | true =>
                              rw [hLen] at hRmw
                              rw [dec_ite_bool_false (c := !true) rfl] at hRmw
                              cases hCom : commitAtomicRmwMsg .seqCst aid off sz toTs msg newBytes s.mem ex2 pool s.sGlobalSc th with
                              | mk m1 rest1 =>
                                cases rest1 with
                                | mk ex3 rest2 =>
                                  cases rest2 with
                                  | mk th1 g1 =>
                                    rw [hCom] at hRmw; dsimp only at hRmw
                                    injection hRmw with hOk; injection hOk with hTuple
                                    injection hTuple with hOld hR1; injection hR1 with hM hR2
                                    injection hR2 with hE hR3; injection hR3 with hT hG
                                    subst hM; subst hE; subst hT; subst hG
                                    exact ⟨alloc, ex1, reframed, ex2, pool, msg,
                                      newBytes, ex3, rfl, rfl, hPool, hMsg, hLe, hLt, hDisj,
                                      (fun _ => ⟨hSc1, hSc2, hSc3⟩), hComp, hOld.symm, hCom, rfl⟩

/-- Direct operational bridge: a successful `applyAtomicRmwOrc11` preserves the
`P0982R1` release sequence, so a subsequent relaxed load + `fence(Acquire)` on
the committed RMW message recovers `P₁ ∗ P₂` via `rmw_release_seq_chain`. -/
theorem applyAtomicRmwOrc11_release_seq_chain {M : Type} {pcm : ResPCM M}
    {tid : ThreadId} {ord : AtomicOrdering} {aid : AllocId} {off sz msgIdx : Nat}
    {toTs : DenseTime} {computeNext : List AllocByte → Except FaultKind (List AllocByte)}
    {s : ConcurrentState} {th th' : ConcThreadState}
    {oldBytes : List AllocByte} {mem' : MemoryState} {exs' : List AllocConcExtra}
    {g' : MoView}
    (reader : ConcThreadState) (P₁ P₂ : VProp concViewModel pcm) (m₁ m₂ mComb : M)
    (hop : pcm.op m₁ m₂ = some mComb)
    (hRmw : applyAtomicRmwOrc11 tid ord aid off sz msgIdx toTs computeNext s th =
      some (.ok (oldBytes, mem', exs', th', g')))
    (hPrev : ∀ msg : AtomicMsgInterval, msg.bytes = oldBytes → P₁.holds (msgRelView msg) m₁)
    (hCur : P₂.holds ((threadFenceStateOf th).storePubView
      (AtomicOrdering.beq ord .release || AtomicOrdering.beq ord .acqRel ||
        AtomicOrdering.beq ord .seqCst)) m₂) :
    ∃ (msg : AtomicMsgInterval) (newBytes : List AllocByte) (readerAfterFence : ConcThreadState),
      msg.bytes = oldBytes ∧
      computeNext msg.bytes = .ok newBytes ∧
      applyFenceOrc11 .acquire s.sGlobalSc
        (applyLoadViewUpdate .relaxed (aid, off)
          (rmwCommittedMsg ord aid off toTs msg newBytes s.sGlobalSc th) s.sGlobalSc reader).1 =
        .ok (readerAfterFence, s.sGlobalSc) ∧
      (vSep P₁ P₂).holds (threadFenceStateOf readerAfterFence).cur mComb := by
  let ⟨_, _, _, _, _, msg, newBytes, _, _, _, _, _, _, _, _, _, hComp, hOld, _, _⟩ :=
    applyAtomicRmwOrc11_ok_elim hRmw
  let r1 := (applyLoadViewUpdate .relaxed (aid, off)
    (rmwCommittedMsg ord aid off toTs msg newBytes s.sGlobalSc th) s.sGlobalSc reader).1
  let r2 : ConcThreadState :=
    { r1 with
      moCur := moViewJoin r1.moCur r1.moAcq
      sHbCur := moViewJoin r1.sHbCur r1.sHbAcq
      hbClocks := { r1.hbClocks with hbCur := hbJoin r1.hbClocks.hbCur r1.hbClocks.hbFenceAcq } }
  refine ⟨msg, newBytes, r2, hOld.symm, hComp, rfl, ?_⟩
  exact commitAtomicRmwMsg_release_seq_chain ord aid off toTs msg newBytes s.sGlobalSc th reader r2
    s.sGlobalSc P₁ P₂ m₁ m₂ mComb hop (hPrev msg hOld.symm) hCur rfl

/-! ## 3. Non-Atomic Cell Ownership & Data-Race Freedom -/

/-- Byte-level race-freedom condition for a non-atomic read at `(ex, b)` by
`hb`. -/
@[expose] def NaReadAllowedAt (hb : HbClock) (ex : AllocConcExtra) (b : Nat) : Prop :=
  let cell := getCellClock ex b
  hbPairLe cell.naWrite hb = true ∧
  ∀ ao : AtomicOpsMeta, cell.atomicOps = some ao → hbLe ao.writeVec hb = true

/-- Byte-level race-freedom condition for a non-atomic write/dealloc at
`(ex, b)` by `hb`. -/
@[expose] def NaWriteAllowedAt (hb : HbClock) (ex : AllocConcExtra) (b : Nat) : Prop :=
  let cell := getCellClock ex b
  hbPairLe cell.naWrite hb = true ∧
  hbLe cell.naRead hb = true ∧
  ∀ ao : AtomicOpsMeta, cell.atomicOps = some ao →
    hbLe ao.writeVec hb = true ∧ hbLe ao.readVec hb = true

/-- Range-level read-safe predicate over `[off .. off + sz)`. -/
@[expose] def NaReadRangeAllowed (hb : HbClock) (ex : AllocConcExtra) (off sz : Nat) : Prop :=
  ∀ b : Nat, off ≤ b → b < off + sz → NaReadAllowedAt hb ex b

/-- Range-level write-safe predicate over `[off .. off + sz)`. -/
@[expose] def NaWriteRangeAllowed (hb : HbClock) (ex : AllocConcExtra) (off sz : Nat) : Prop :=
  ∀ b : Nat, off ≤ b → b < off + sz → NaWriteAllowedAt hb ex b

/-- Bridge from `WeakMem.naOwnedAtView` to `NaWriteRangeAllowed`. -/
theorem naWriteRangeAllowed_of_naOwnedAtView {M : Type} {pcm : ResPCM M}
    {val : Nat} {v : ConcView} {m : M} {ex : AllocConcExtra} {off sz : Nat}
    {P : Nat → Prop}
    (hSync : ∀ b : Nat, off ≤ b → b < off + sz →
      let cell := getCellClock ex b
      let cellView : NaCellView ConcView :=
        { val := val, wrView := ([], hbSet [] cell.naWrite.1 cell.naWrite.2)
          rdView := ([], cell.naRead) }
      (naOwnedAtView concViewModel pcm cellView P).holds v m ∧
      ∀ ao : AtomicOpsMeta, cell.atomicOps = some ao →
        hbLe ao.writeVec v.2 = true ∧ hbLe ao.readVec v.2 = true) :
    NaWriteRangeAllowed v.2 ex off sz := by
  intro b hlo hhi
  have hb := hSync b hlo hhi
  have hWr : hbPairLe (getCellClock ex b).naWrite v.2 = true := by
    rw [hbPairLe_iff]
    have hLe := hb.1.1.2 (getCellClock ex b).naWrite.1
    rw [hbGet_hbSet_same] at hLe; exact hLe
  have hRd : hbLe (getCellClock ex b).naRead v.2 = true := by
    rw [← concHbLe_iff_hbLe]; exact hb.1.2.1.2
  exact ⟨hWr, hRd, hb.2⟩

private theorem listFind_filter_ne {α : Type} (key : α → Nat) {b b' : Nat} (hne : b ≠ b')
    (xs : List α) :
    (xs.filter (fun p => !Nat.beq (key p) b)).find? (fun p => Nat.beq (key p) b') =
      xs.find? (fun p => Nat.beq (key p) b') := by
  induction xs with
  | nil => rfl
  | cons hd tl ih =>
    dsimp only [List.filter]
    cases hFilter : Nat.beq (key hd) b with
    | true =>
      dsimp only [Bool.not, List.find?]
      cases hFind : Nat.beq (key hd) b' with
      | false => dsimp only; exact ih
      | true =>
        exact False.elim (hne ((Nat.eq_of_beq_eq_true hFilter).symm.trans
          (Nat.eq_of_beq_eq_true hFind)))
    | false =>
      dsimp only [Bool.not, List.find?]
      cases Nat.beq (key hd) b' with
      | true => rfl
      | false => dsimp only; exact ih

private theorem getCellClock_setCellClock_eq (ex : AllocConcExtra) (b : Nat)
    (c : MemoryCellClocks) : getCellClock (setCellClock ex b c) b = c := by
  dsimp only [getCellClock, setCellClock, List.find?]; rw [Nat.beq_refl]

private theorem getCellClock_setCellClock_ne (ex : AllocConcExtra)
    {b b' : Nat} (hne : b ≠ b') (c : MemoryCellClocks) :
    getCellClock (setCellClock ex b c) b' = getCellClock ex b' := by
  dsimp only [getCellClock, setCellClock, List.find?]
  have hb : Nat.beq b b' = false := by
    cases h : Nat.beq b b' with
    | false => rfl
    | true => exact False.elim (hne (Nat.eq_of_beq_eq_true h))
  rw [hb]; dsimp only
  rw [listFind_filter_ne Prod.fst hne ex.cellClocks]

private theorem nat_add_succ_eq (off sz : Nat) : off + 1 + sz = off + (sz + 1) := by
  rw [Nat.add_assoc, Nat.add_comm 1 sz]

private theorem natLoop_ok_and_inv {α : Type}
    (step : Nat → α → Except FaultKind α)
    (SafeAt : Nat → α → Prop) (Inv : α → Prop)
    (hStep : ∀ (b : Nat) (st : α), SafeAt b st → Inv st →
      ∃ st' : α, step b st = .ok st' ∧ Inv st' ∧
        ∀ b', b < b' → SafeAt b' st → SafeAt b' st') :
    ∀ (sz off : Nat) (st : α),
      (∀ b : Nat, off ≤ b → b < off + sz → SafeAt b st) → Inv st →
      ∃ st' : α, natLoop step off sz st = .ok st' ∧ Inv st'
  | 0, _, st, _, hInv => ⟨st, rfl, hInv⟩
  | sz + 1, off, st, hAllow, hInv => by
    have hHead := hAllow off (Nat.le_refl off) (Nat.lt_add_of_pos_right (Nat.succ_pos sz))
    let ⟨st1, hOk, hInv1, hPres⟩ := hStep off st hHead hInv
    have hRest : ∀ b : Nat, off + 1 ≤ b → b < off + 1 + sz → SafeAt b st1 := by
      intro b hlo hhi; rw [nat_add_succ_eq] at hhi
      exact hPres b hlo (hAllow b (Nat.le_trans (Nat.le_succ off) hlo) hhi)
    let ⟨stFinal, hRec, hInvF⟩ := natLoop_ok_and_inv step SafeAt Inv hStep sz (off + 1) st1 hRest hInv1
    refine ⟨stFinal, ?_, hInvF⟩
    dsimp only [natLoop]; rw [hOk]; exact hRec

private theorem naReadStep_preserves (tid : ThreadId) (hbCur : HbClock) (b : Nat)
    (st : AllocConcExtra) :
    let st' := setCellClock st b
      { getCellClock st b with naRead := hbSet (getCellClock st b).naRead tid (hbGet hbCur tid) }
    st'.allocId = st.allocId ∧
    (∀ b', NaReadAllowedAt hbCur st b' → NaReadAllowedAt hbCur st' b') ∧
    (∀ b', NaWriteAllowedAt hbCur st b' → NaWriteAllowedAt hbCur st' b') := by
  refine ⟨rfl, ?_, ?_⟩
  · intro b' hR
    cases Nat.decEq b b' with
    | isTrue heq =>
      subst heq; dsimp only [NaReadAllowedAt]; rw [getCellClock_setCellClock_eq]; exact hR
    | isFalse hne =>
      dsimp only [NaReadAllowedAt]; rw [getCellClock_setCellClock_ne st hne]; exact hR
  · intro b' hW
    cases Nat.decEq b b' with
    | isTrue heq =>
      subst heq; dsimp only [NaWriteAllowedAt]; rw [getCellClock_setCellClock_eq]
      refine ⟨hW.1, ?_, hW.2.2⟩
      rw [← concHbLe_iff_hbLe]; intro t
      cases Nat.decEq tid t with
      | isTrue ht => subst ht; rw [hbGet_hbSet_same]; exact Nat.le_refl _
      | isFalse hne =>
        rw [hbGet_hbSet_ne _ _ hne]
        exact (concHbLe_iff_hbLe _ _).mpr hW.2.1 t
    | isFalse hne =>
      dsimp only [NaWriteAllowedAt]; rw [getCellClock_setCellClock_ne st hne]; exact hW

private theorem naWriteStep_preserves (tid : ThreadId) (hbCur : HbClock) (b : Nat)
    (st : AllocConcExtra) :
    let st' := setCellClock st b
      { naWrite := (tid, hbGet hbCur tid), naRead := [], atomicOps := none }
    st'.allocId = st.allocId ∧
    (∀ b', NaReadAllowedAt hbCur st b' → NaReadAllowedAt hbCur st' b') ∧
    (∀ b', NaWriteAllowedAt hbCur st b' → NaWriteAllowedAt hbCur st' b') := by
  have hSelf : hbPairLe (tid, hbGet hbCur tid) hbCur = true :=
    (hbPairLe_iff _ _).mpr (Nat.le_refl _)
  refine ⟨rfl, ?_, ?_⟩
  · intro b' hR
    cases Nat.decEq b b' with
    | isTrue heq =>
      subst heq; dsimp only [NaReadAllowedAt]; rw [getCellClock_setCellClock_eq]
      exact ⟨hSelf, fun _ h => by nomatch h⟩
    | isFalse hne =>
      dsimp only [NaReadAllowedAt]; rw [getCellClock_setCellClock_ne st hne]; exact hR
  · intro b' hW
    cases Nat.decEq b b' with
    | isTrue heq =>
      subst heq; dsimp only [NaWriteAllowedAt]; rw [getCellClock_setCellClock_eq]
      exact ⟨hSelf, rfl, fun _ h => by nomatch h⟩
    | isFalse hne =>
      dsimp only [NaWriteAllowedAt]; rw [getCellClock_setCellClock_ne st hne]; exact hW

private theorem applyNaReadRange_ok_and_preserves (tid : ThreadId) (hbCur : HbClock)
    (sz off : Nat) (ex : AllocConcExtra) (hAllow : NaReadRangeAllowed hbCur ex off sz) :
    ∃ ex' : AllocConcExtra, applyNaReadRange tid hbCur off sz ex = .ok ex' ∧
      ex'.allocId = ex.allocId ∧
      (∀ b, NaReadAllowedAt hbCur ex b → NaReadAllowedAt hbCur ex' b) ∧
      (∀ b, NaWriteAllowedAt hbCur ex b → NaWriteAllowedAt hbCur ex' b) := by
  let Inv : AllocConcExtra → Prop := fun st =>
    st.allocId = ex.allocId ∧
    (∀ b, NaReadAllowedAt hbCur ex b → NaReadAllowedAt hbCur st b) ∧
    (∀ b, NaWriteAllowedAt hbCur ex b → NaWriteAllowedAt hbCur st b)
  refine natLoop_ok_and_inv _ (fun b st => NaReadAllowedAt hbCur st b) Inv
    (fun b st hb hInv => ?_) sz off ex hAllow ⟨rfl, fun _ h => h, fun _ h => h⟩
  have hP := naReadStep_preserves tid hbCur b st
  refine ⟨setCellClock st b
    { getCellClock st b with naRead := hbSet (getCellClock st b).naRead tid (hbGet hbCur tid) },
    ?_, ⟨hP.1.trans hInv.1, fun b' h => hP.2.1 b' (hInv.2.1 b' h),
         fun b' h => hP.2.2 b' (hInv.2.2 b' h)⟩,
    fun b' _ hR => hP.2.1 b' hR⟩
  dsimp only
  cases hao : (getCellClock st b).atomicOps with
  | none => exact dec_ite_bool_false (by rw [hb.1]; rfl) _ _
  | some ao => exact dec_ite_bool_false (by dsimp only; rw [hb.1, hb.2 ao hao]; rfl) _ _

/-- `applyNaReadRange` succeeds (zero `.fault .undefined`) whenever
`NaReadRangeAllowed` holds. -/
theorem applyNaReadRange_ok_of_allowed (tid : ThreadId) (hbCur : HbClock)
    (sz off : Nat) (ex : AllocConcExtra) (hAllow : NaReadRangeAllowed hbCur ex off sz) :
    ∃ ex' : AllocConcExtra, applyNaReadRange tid hbCur off sz ex = .ok ex' :=
  let ⟨ex', hOk, _⟩ := applyNaReadRange_ok_and_preserves tid hbCur sz off ex hAllow
  ⟨ex', hOk⟩

private theorem applyNaWriteRange_ok_and_preserves (tid : ThreadId) (hbCur : HbClock)
    (sz off : Nat) (ex : AllocConcExtra) (hAllow : NaWriteRangeAllowed hbCur ex off sz) :
    ∃ ex' : AllocConcExtra, applyNaWriteRange tid hbCur off sz ex = .ok ex' ∧
      ex'.allocId = ex.allocId ∧
      (∀ b, NaReadAllowedAt hbCur ex b → NaReadAllowedAt hbCur ex' b) ∧
      (∀ b, NaWriteAllowedAt hbCur ex b → NaWriteAllowedAt hbCur ex' b) := by
  let Inv : AllocConcExtra → Prop := fun st =>
    st.allocId = ex.allocId ∧
    (∀ b, NaReadAllowedAt hbCur ex b → NaReadAllowedAt hbCur st b) ∧
    (∀ b, NaWriteAllowedAt hbCur ex b → NaWriteAllowedAt hbCur st b)
  let step : Nat → AllocConcExtra → Except FaultKind AllocConcExtra := fun b st =>
    let cell := getCellClock st b
    let atomicOk := match cell.atomicOps with
      | none => true | some ao => hbLe ao.writeVec hbCur && hbLe ao.readVec hbCur
    if !hbPairLe cell.naWrite hbCur || !hbLe cell.naRead hbCur || !atomicOk then
      .error .undefined
    else .ok (setCellClock st b
      { naWrite := (tid, hbGet hbCur tid), naRead := [], atomicOps := none })
  let ⟨ex1, hLoop, hInv1⟩ := natLoop_ok_and_inv step (fun b st => NaWriteAllowedAt hbCur st b) Inv
    (fun b st hb hInv => by
      have hP := naWriteStep_preserves tid hbCur b st
      refine ⟨setCellClock st b { naWrite := (tid, hbGet hbCur tid), naRead := [], atomicOps := none },
        ?_, ⟨hP.1.trans hInv.1, fun b' h => hP.2.1 b' (hInv.2.1 b' h),
             fun b' h => hP.2.2 b' (hInv.2.2 b' h)⟩,
        fun b' _ hW => hP.2.2 b' hW⟩
      dsimp only [step]
      cases hao : (getCellClock st b).atomicOps with
      | none => exact dec_ite_bool_false (by rw [hb.1, hb.2.1]; rfl) _ _
      | some ao =>
        have hAo := hb.2.2 ao hao
        exact dec_ite_bool_false (by dsimp only; rw [hb.1, hb.2.1, hAo.1, hAo.2]; rfl) _ _)
    sz off ex hAllow ⟨rfl, fun _ h => h, fun _ h => h⟩
  refine ⟨removeOverlappingPools ex1 off sz, ?_, hInv1⟩
  change (match natLoop step off sz ex with
    | Except.error k => Except.error k
    | Except.ok ex' => Except.ok (removeOverlappingPools ex' off sz)) =
      Except.ok (removeOverlappingPools ex1 off sz)
  rw [hLoop]

/-- `applyNaWriteRange` succeeds (zero `.fault .undefined`) whenever
`NaWriteRangeAllowed` holds. -/
theorem applyNaWriteRange_ok_of_allowed (tid : ThreadId) (hbCur : HbClock)
    (sz off : Nat) (ex : AllocConcExtra) (hAllow : NaWriteRangeAllowed hbCur ex off sz) :
    ∃ ex' : AllocConcExtra, applyNaWriteRange tid hbCur off sz ex = .ok ex' :=
  let ⟨ex', hOk, _⟩ := applyNaWriteRange_ok_and_preserves tid hbCur sz off ex hAllow
  ⟨ex', hOk⟩

/-- An individual `MemAccess` is safe under `hbCur` against `extras`. -/
@[expose] def MemAccessAllowed (hbCur : HbClock) (extras : List AllocConcExtra)
    (acc : MemAccess) : Prop :=
  let ex := getExtra extras acc.allocId
  match acc.kind with
  | .read => NaReadRangeAllowed hbCur ex acc.offset acc.size
  | .write | .dealloc => NaWriteRangeAllowed hbCur ex acc.offset acc.size

private theorem getExtra_allocId (extras : List AllocConcExtra) (aid : AllocId) :
    (getExtra extras aid).allocId = aid := by
  dsimp only [getExtra]
  induction extras with
  | nil => rfl
  | cons hd tl ih =>
    dsimp only [List.find?]
    cases h : Nat.beq hd.allocId aid with
    | true => exact Nat.eq_of_beq_eq_true h
    | false => exact ih

private theorem getExtra_setExtra_eq (extras : List AllocConcExtra) (ex : AllocConcExtra) :
    getExtra (setExtra extras ex) ex.allocId = ex := by
  dsimp only [getExtra, setExtra, List.find?]; rw [Nat.beq_refl]

private theorem getExtra_setExtra_ne (extras : List AllocConcExtra) (ex : AllocConcExtra)
    {aid : AllocId} (hne : ex.allocId ≠ aid) :
    getExtra (setExtra extras ex) aid = getExtra extras aid := by
  dsimp only [getExtra, setExtra, List.find?]
  have hb : Nat.beq ex.allocId aid = false := by
    cases h : Nat.beq ex.allocId aid with
    | false => rfl
    | true => exact False.elim (hne (Nat.eq_of_beq_eq_true h))
  rw [hb]; dsimp only
  rw [listFind_filter_ne AllocConcExtra.allocId hne extras]

/-- `applyMemAccesses` succeeds across an entire list of non-atomic accesses
whenever each access satisfies `MemAccessAllowed` under `hbCur`. -/
theorem applyMemAccesses_ok_of_allowed (tid : ThreadId) (hbCur : HbClock) :
    ∀ (accs : List MemAccess) (extras : List AllocConcExtra),
      (∀ acc, acc ∈ accs → MemAccessAllowed hbCur extras acc) →
      ∃ extras' : List AllocConcExtra, applyMemAccesses tid hbCur accs extras = .ok extras'
  | [], extras, _ => ⟨extras, rfl⟩
  | acc :: rest, extras, hAll => by
    have hHead := hAll acc (List.Mem.head rest)
    have hTail : ∀ a, a ∈ rest → MemAccessAllowed hbCur extras a :=
      fun a ha => hAll a (List.Mem.tail acc ha)
    have hStep : ∃ ex' : AllocConcExtra,
        (match acc.kind with
          | .read => applyNaReadRange tid hbCur acc.offset acc.size (getExtra extras acc.allocId)
          | .write | .dealloc =>
            applyNaWriteRange tid hbCur acc.offset acc.size (getExtra extras acc.allocId)) = .ok ex' ∧
        ex'.allocId = acc.allocId ∧
        (∀ b, NaReadAllowedAt hbCur (getExtra extras acc.allocId) b → NaReadAllowedAt hbCur ex' b) ∧
        (∀ b, NaWriteAllowedAt hbCur (getExtra extras acc.allocId) b → NaWriteAllowedAt hbCur ex' b) := by
      cases hk : acc.kind with
      | read =>
        dsimp only [MemAccessAllowed] at hHead; rw [hk] at hHead
        let ⟨ex', hOk, hId, hR, hW⟩ :=
          applyNaReadRange_ok_and_preserves tid hbCur acc.size acc.offset _ hHead
        exact ⟨ex', hOk, hId.trans (getExtra_allocId extras acc.allocId), hR, hW⟩
      | write =>
        dsimp only [MemAccessAllowed] at hHead; rw [hk] at hHead
        let ⟨ex', hOk, hId, hR, hW⟩ :=
          applyNaWriteRange_ok_and_preserves tid hbCur acc.size acc.offset _ hHead
        exact ⟨ex', hOk, hId.trans (getExtra_allocId extras acc.allocId), hR, hW⟩
      | dealloc =>
        dsimp only [MemAccessAllowed] at hHead; rw [hk] at hHead
        let ⟨ex', hOk, hId, hR, hW⟩ :=
          applyNaWriteRange_ok_and_preserves tid hbCur acc.size acc.offset _ hHead
        exact ⟨ex', hOk, hId.trans (getExtra_allocId extras acc.allocId), hR, hW⟩
    let ⟨ex', hOk, hId, hPresR, hPresW⟩ := hStep
    have hRestAllow : ∀ a, a ∈ rest → MemAccessAllowed hbCur (setExtra extras ex') a := by
      intro a ha
      have ha0 := hTail a ha
      cases Nat.decEq ex'.allocId a.allocId with
      | isTrue heq =>
        have hAid : acc.allocId = a.allocId := hId.symm.trans heq
        dsimp only [MemAccessAllowed] at ha0; dsimp only [MemAccessAllowed]
        rw [← heq, getExtra_setExtra_eq]
        cases haKind : a.kind with
        | read =>
          rw [haKind] at ha0; intro b hlo hhi; rw [← hAid] at ha0
          exact hPresR b (ha0 b hlo hhi)
        | write =>
          rw [haKind] at ha0; intro b hlo hhi; rw [← hAid] at ha0
          exact hPresW b (ha0 b hlo hhi)
        | dealloc =>
          rw [haKind] at ha0; intro b hlo hhi; rw [← hAid] at ha0
          exact hPresW b (ha0 b hlo hhi)
      | isFalse hne =>
        dsimp only [MemAccessAllowed] at ha0; dsimp only [MemAccessAllowed]
        rw [getExtra_setExtra_ne extras ex' hne]; exact ha0
    let ⟨extrasFinal, hRec⟩ := applyMemAccesses_ok_of_allowed tid hbCur rest (setExtra extras ex') hRestAllow
    refine ⟨extrasFinal, ?_⟩
    change (match (match acc.kind with
      | .read => applyNaReadRange tid hbCur acc.offset acc.size (getExtra extras acc.allocId)
      | .write | .dealloc =>
        applyNaWriteRange tid hbCur acc.offset acc.size (getExtra extras acc.allocId)) with
      | Except.error k => Except.error k
      | Except.ok ex' => applyMemAccesses tid hbCur rest (setExtra extras ex')) = Except.ok extrasFinal
    rw [hOk]; exact hRec

/-! ## 4. Core Reachability & Stuck-Thread Decomposition -/

/-- Structural invariant induction principle over
`ConcReachesCore step s₀ s`. -/
theorem concReachesCore_invariant
    {step : ConcurrentState → StepResult ConcurrentState TerminalOut → Prop}
    {s₀ : ConcurrentState} (Inv : ConcurrentState → Prop)
    (hInit : Inv s₀) (hStep : ∀ s s', Inv s → step s (.step s') → Inv s') :
    ∀ s : ConcurrentState, ConcReachesCore step s₀ s → Inv s := by
  intro s hReach
  induction hReach with
  | refl => exact hInit
  | tail _ hSt ih => exact hStep _ _ ih hSt

theorem concReachesCore_trans
    {step : ConcurrentState → StepResult ConcurrentState TerminalOut → Prop}
    {s₁ s₂ s₃ : ConcurrentState}
    (h12 : ConcReachesCore step s₁ s₂) (h23 : ConcReachesCore step s₂ s₃) :
    ConcReachesCore step s₁ s₃ := by
  induction h23 with
  | refl => exact h12
  | tail _ hSt ih => exact ConcReachesCore.tail ih hSt

/-- One-step decomposition of `ConcStepCore`: either `tryStep` yields `res`, or
an `.active` thread has zero enabled transitions (failing closed to
`.fault .unsupported`). -/
theorem concStepCore_elim
    {tryStep : ConcurrentState → ConcChoice →
      Option (StepResult ConcurrentState TerminalOut)}
    {s : ConcurrentState} {res : StepResult ConcurrentState TerminalOut}
    (hStep : ConcStepCore tryStep s res) :
    ∃ c : ConcChoice,
      tryStep s c = some res ∨
      (res = .fault .unsupported ∧
        ∃ th, listGet? s.threads c.tid = some th ∧ th.status = .active ∧
          ¬ HasEnabledConcAction tryStep s c.tid ∧ c.action = .stepNormal) := by
  let ⟨c, hc, hEval⟩ := hStep
  refine ⟨c, ?_⟩
  cases hc with
  | inl hSome =>
    cases hTry : tryStep s c with
    | none => rw [hTry] at hSome; nomatch hSome
    | some r =>
      dsimp only [evalConcChoiceCore] at hEval
      rw [hTry] at hEval; rw [← hEval]; exact Or.inl rfl
  | inr hStuck =>
    cases hTry : tryStep s c with
    | some r =>
      dsimp only [evalConcChoiceCore] at hEval
      rw [hTry] at hEval; rw [← hEval]; exact Or.inl rfl
    | none =>
      dsimp only [evalConcChoiceCore] at hEval
      rw [hTry] at hEval; exact Or.inr ⟨hEval.symm, hStuck⟩

/-- Exclude all `.fault k` steps from `ConcStepCore` whenever `tryStep` never
faults and every `.active` thread has an enabled action. -/
theorem concStepCore_no_fault_of_invariant
    {tryStep : ConcurrentState → ConcChoice →
      Option (StepResult ConcurrentState TerminalOut)}
    {s : ConcurrentState} {k : FaultKind}
    (hNoTryFault : ∀ c, tryStep s c ≠ some (.fault k))
    (hNoStuck : ∀ tid th, listGet? s.threads tid = some th → th.status = .active →
      HasEnabledConcAction tryStep s tid) :
    ¬ ConcStepCore tryStep s (.fault k) := by
  intro hStep
  let ⟨c, hCase⟩ := concStepCore_elim hStep
  cases hCase with
  | inl hTry => exact hNoTryFault c hTry
  | inr hStuck =>
    let ⟨_, th, hGet, hAct, hNotEn, _⟩ := hStuck
    exact hNotEn (hNoStuck c.tid th hGet hAct)

/-- Lift a step-preserved invariant to postconditions on finished reachable
states. -/
theorem concAllFinished_of_invariant
    {step : ConcurrentState → StepResult ConcurrentState TerminalOut → Prop}
    {s₀ : ConcurrentState} {post : List TerminalOut → Prop}
    (Inv : ConcurrentState → Prop)
    (hInit : Inv s₀) (hStep : ∀ s s', Inv s → step s (.step s') → Inv s')
    (hPost : ∀ s outs, Inv s → ConcAllFinished s outs → post outs) :
    ∀ s outs, ConcReachesCore step s₀ s → ConcAllFinished s outs → post outs :=
  fun s outs hReach hFin =>
    hPost s outs (concReachesCore_invariant Inv hInit hStep s hReach) hFin

end Anneal.WeakMem.MirWpBridge

end
