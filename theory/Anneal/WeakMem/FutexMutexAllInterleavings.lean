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

public section

namespace Anneal.WeakMem.FutexMutexAllInterleavings

open Trusted.MirAst Trusted.MirSemantics Trusted.Concurrency
open Anneal.WeakMem.FutexMutexProofs
open Anneal.WeakMem.FutexMutexFullProof

/-!
# All-Interleavings Safety for `futexProg`

`Anneal.WeakMem.FutexMutexAllInterleavings` — Step 2b-2a for `futex_mutex.rs`:
proves reachable-state invariant preservation and all-interleavings fault
freedom (including memory safety, data-race freedom on the guarded
`UnsafeCell<u64>` payload, and stuck-thread freedom) for the two-thread model
`futexProg` starting from `s2` (defined in `Anneal.WeakMem.FutexMutexProofs`),
built atop the component-wise step lemmas of
`Anneal.WeakMem.FutexMutexFullProof`.

## What this module proves

1. **Reachable-state invariant (`FutexInv`, `futexInv_init`,
   `futexInv_step`, `futexInv_reaches`).** Over arbitrary symbolic
   `DenseTime` timestamps, all thread interleavings, and arbitrary demonic
   spurious wakeups:
   - Two-allocation memory and `concExtras` shape (`allocId = 1` 8-byte
     payload, `allocId = 2` 4-byte futex word), unfenced non-`SeqCst`
     execution (`sGlobalSc = []`, `scFenced = false`).
   - Contiguous RMW-only message chain on `futexAddr = (2, 0)`, forcing
     every atomic RMW (`bb0` succeeding CAS, `bb4` contended `swap`, `bb8`
     unlock `swap`) to extend the latest message in modification order.
   - Mutual exclusion across critical-section phases (`ThreadPhase.isHolder`),
     synchronized with the top futex word (`UNLOCKED` iff no holder), and
     happens-before clock handoff discharging the `bb8` non-atomic payload
     write without data races.
   - Waiter-queue and contended-message coverage: the waiter queue holds at
     most one thread, matching `.waiting futexAddr`, and any waiting thread
     is covered by the other thread holding with `CONTENDED` or heading to
     `futex_wake` (ready for Step 2b-2b).
2. **All-interleavings fault freedom (`futexInv_no_fault`,
   `futex_mutex_all_interleavings_no_fault`).** Every `ConcStepV2` transition
   from any state reachable from `s2` is fault-free (no faulting transition
   and every `.active` thread has an enabled action).

## What this module does not prove

- **No progress-deadlock freedom yet (Step 2b-2b).**
  `futex_mutex_all_interleavings_deadlock_free` (`DeadlockFreeV2 futexProg s2`)
  is left to Step 2b-2b on top of `FutexInv`.
- The model simplifications of `Anneal.WeakMem.FutexMutexProofs` apply
  unchanged: two threads (`s2`), one inlined body, spin budget `0`, no retry
  `compare_exchange` before the loop, two reference arguments instead of
  `&self`, and the `futex_wait` timeout passed as an argument local.
-/

/-! ## 1. `DenseTime`, `MoView`, `HbClock`, Chain, and `LockWord` Helpers -/

private theorem ite_bool_t {α : Type} {c : Bool} (h : c = true) (a b : α) :
    (if c = true then a else b) = a := by
  cases c with
  | true => rfl
  | false => nomatch h

private theorem ite_bool_f {α : Type} {c : Bool} (h : c = false) (a b : α) :
    (if c = true then a else b) = b := by
  cases c with
  | false => rfl
  | true => nomatch h

private theorem nat_beq_refl_ : ∀ n : Nat, Nat.beq n n = true
  | 0 => rfl
  | n + 1 => nat_beq_refl_ n

private theorem nat_beq_eq_ : ∀ a b : Nat, Nat.beq a b = true → a = b
  | 0, 0, _ => rfl
  | _ + 1, 0, h => nomatch h
  | 0, _ + 1, h => nomatch h
  | a + 1, b + 1, h => congrArg Nat.succ (nat_beq_eq_ a b h)

private theorem nat_beq_ne_ : ∀ a b : Nat, a ≠ b → Nat.beq a b = false
  | 0, 0, h => False.elim (h rfl)
  | _ + 1, 0, _ => rfl
  | 0, _ + 1, _ => rfl
  | a + 1, b + 1, h => nat_beq_ne_ a b (fun e => h (congrArg Nat.succ e))

private theorem ne_of_beq_false {a b : Nat} (h : Nat.beq a b = false) :
    a ≠ b := fun e => by
  rw [e, nat_beq_refl_] at h
  nomatch h

private theorem nat_ble_refl_ : ∀ n : Nat, Nat.ble n n = true
  | 0 => rfl
  | n + 1 => nat_ble_refl_ n

private theorem nat_ble_succ_ : ∀ n : Nat, Nat.ble n (n + 1) = true
  | 0 => rfl
  | n + 1 => nat_ble_succ_ n

private theorem lt2_cases : ∀ i : Nat, i < 2 → i = 0 ∨ i = 1
  | 0, _ => Or.inl rfl
  | 1, _ => Or.inr rfl
  | n + 2, h => False.elim (Nat.not_lt_zero n (Nat.lt_of_succ_lt_succ
      (Nat.lt_of_succ_lt_succ h)))

private theorem lt2_other_eq {a b c : Nat} (ha : a < 2) (hb : b < 2)
    (hc : c < 2) (hab : a ≠ b) (hac : a ≠ c) : b = c := by
  cases lt2_cases a ha with
  | inl ea =>
    subst ea
    cases lt2_cases b hb with
    | inl eb => exact False.elim (hab eb.symm)
    | inr eb =>
      cases lt2_cases c hc with
      | inl ec => exact False.elim (hac ec.symm)
      | inr ec => rw [eb, ec]
  | inr ea =>
    subst ea
    cases lt2_cases b hb with
    | inr eb => exact False.elim (hab eb.symm)
    | inl eb =>
      cases lt2_cases c hc with
      | inr ec => exact False.elim (hac ec.symm)
      | inl ec => rw [eb, ec]

/-- Strict modification-order timestamp inequality. -/
@[expose] def DenseLt (a b : DenseTime) : Prop :=
  DenseTime.lt a b = true

/-- Non-strict modification-order timestamp inequality. -/
@[expose] def DenseLe (a b : DenseTime) : Prop :=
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
  | .right _, .mid, h | .right _, .left _, h => nomatch h

private theorem posDyadic_lt_irrefl :
    ∀ p : PosDyadic, PosDyadic.lt p p = false
  | .mid => rfl
  | .left p => posDyadic_lt_irrefl p
  | .right p => posDyadic_lt_irrefl p

private theorem posDyadic_lt_trans {a : PosDyadic} :
    ∀ {b c : PosDyadic},
      PosDyadic.lt a b = true → PosDyadic.lt b c = true →
      PosDyadic.lt a c = true := by
  induction a with
  | mid =>
    intro b c h1 h2
    cases b with
    | mid | left _ => nomatch h1
    | right _ =>
      cases c with
      | mid | left _ => nomatch h2
      | right _ => rfl
  | left _ ih =>
    intro b c h1 h2
    cases b with
    | mid | right _ =>
      cases c with
      | mid | left _ => nomatch h2
      | right _ => rfl
    | left _ =>
      cases c with
      | mid | right _ => rfl
      | left _ => exact ih h1 h2
  | right _ ih =>
    intro b c h1 h2
    cases b with
    | mid | left _ => nomatch h1
    | right _ =>
      cases c with
      | mid | left _ => nomatch h2
      | right _ => exact ih h1 h2

private theorem posDyadic_lt_trich :
    ∀ a b : PosDyadic,
      PosDyadic.lt a b = true ∨ a = b ∨ PosDyadic.lt b a = true
  | .mid, .mid => Or.inr (Or.inl rfl)
  | .mid, .left _ | .right _, .mid | .right _, .left _ => Or.inr (Or.inr rfl)
  | .mid, .right _ | .left _, .mid | .left _, .right _ => Or.inl rfl
  | .left a, .left b =>
    match posDyadic_lt_trich a b with
    | Or.inl h => Or.inl h
    | Or.inr (Or.inl e) => Or.inr (Or.inl (congrArg PosDyadic.left e))
    | Or.inr (Or.inr h) => Or.inr (Or.inr h)
  | .right a, .right b =>
    match posDyadic_lt_trich a b with
    | Or.inl h => Or.inl h
    | Or.inr (Or.inl e) => Or.inr (Or.inl (congrArg PosDyadic.right e))
    | Or.inr (Or.inr h) => Or.inr (Or.inr h)

private theorem posDyadic_lt_right :
    ∀ p : PosDyadic, PosDyadic.lt p (.right p) = true
  | .mid | .left _ => rfl
  | .right p => posDyadic_lt_right p

private theorem denseBeq_refl : ∀ a : DenseTime, DenseTime.beq a a = true
  | .bot => rfl
  | .pos p => posDyadic_beq_refl p

private theorem denseEq_of_beq :
    ∀ {a b : DenseTime}, DenseTime.beq a b = true → a = b
  | .bot, .bot, _ => rfl
  | .pos _, .pos _, h => congrArg DenseTime.pos (posDyadic_eq_of_beq h)
  | .bot, .pos _, h | .pos _, .bot, h => nomatch h

theorem denseLt_irrefl : ∀ a : DenseTime, ¬ DenseLt a a
  | .bot, h => nomatch h
  | .pos p, h => by
    dsimp only [DenseLt, DenseTime.lt] at h
    rw [posDyadic_lt_irrefl p] at h
    nomatch h

theorem denseLt_trans :
    ∀ {a b c : DenseTime}, DenseLt a b → DenseLt b c → DenseLt a c
  | .bot, .pos _, .pos _, _, _ => rfl
  | .pos _, .pos _, .pos _, h1, h2 => posDyadic_lt_trans h1 h2
  | .bot, .bot, _, h1, _ | .pos _, .bot, _, h1, _
  | .bot, .pos _, .bot, _, h2 | .pos _, .pos _, .bot, _, h2 => by
    first | nomatch h1 | nomatch h2

theorem denseLt_stepRight : ∀ a : DenseTime, DenseLt a (DenseTime.stepRight a)
  | .bot => rfl
  | .pos p => posDyadic_lt_right p

theorem denseLe_refl (a : DenseTime) : DenseLe a a := by
  dsimp only [DenseLe, DenseTime.le]
  rw [denseBeq_refl a]
  cases DenseTime.lt a a with
  | true => rfl
  | false => rfl

theorem denseLe_of_lt {a b : DenseTime} (h : DenseLt a b) : DenseLe a b := by
  dsimp only [DenseLe, DenseTime.le]
  rw [h]
  rfl

theorem denseLe_bot (a : DenseTime) : DenseLe .bot a := by
  cases a with
  | bot => exact denseLe_refl .bot
  | pos _ => exact denseLe_of_lt rfl

theorem denseLe_trans {a b c : DenseTime}
    (hab : DenseLe a b) (hbc : DenseLe b c) : DenseLe a c := by
  dsimp only [DenseLe, DenseTime.le] at hab hbc
  dsimp only [DenseLe, DenseTime.le]
  cases h1 : DenseTime.lt a b with
  | true =>
    cases h2 : DenseTime.lt b c with
    | true => rw [denseLt_trans h1 h2]; rfl
    | false =>
      rw [h2] at hbc
      have heq := denseEq_of_beq hbc
      subst heq
      rw [h1]; rfl
  | false =>
    rw [h1] at hab
    have heq := denseEq_of_beq hab
    subst heq
    exact hbc

theorem denseLt_of_le_of_lt {a b c : DenseTime}
    (hab : DenseLe a b) (hbc : DenseLt b c) : DenseLt a c := by
  dsimp only [DenseLe, DenseTime.le] at hab
  cases h1 : DenseTime.lt a b with
  | true => exact denseLt_trans h1 hbc
  | false =>
    rw [h1] at hab
    have heq := denseEq_of_beq hab
    subst heq
    exact hbc

theorem denseLt_of_lt_of_le {a b c : DenseTime}
    (hab : DenseLt a b) (hbc : DenseLe b c) : DenseLt a c := by
  dsimp only [DenseLe, DenseTime.le] at hbc
  cases h2 : DenseTime.lt b c with
  | true => exact denseLt_trans hab h2
  | false =>
    rw [h2] at hbc
    have heq := denseEq_of_beq hbc
    subst heq
    exact hab

theorem denseLt_false_of_le {a b : DenseTime} (h : DenseLe a b) :
    DenseTime.lt b a = false := by
  cases hlt : DenseTime.lt b a with
  | false => rfl
  | true => exact False.elim (denseLt_irrefl b (denseLt_of_lt_of_le hlt h))

private theorem denseLt_trich :
    ∀ a b : DenseTime, DenseLt a b ∨ a = b ∨ DenseLt b a
  | .bot, .bot => Or.inr (Or.inl rfl)
  | .bot, .pos _ => Or.inl rfl
  | .pos _, .bot => Or.inr (Or.inr rfl)
  | .pos pa, .pos pb =>
    match posDyadic_lt_trich pa pb with
    | Or.inl h => Or.inl h
    | Or.inr (Or.inl e) => Or.inr (Or.inl (congrArg DenseTime.pos e))
    | Or.inr (Or.inr h) => Or.inr (Or.inr h)

theorem denseLe_max_left (a b : DenseTime) : DenseLe a (DenseTime.max a b) := by
  dsimp only [DenseTime.max]
  cases h : DenseTime.lt a b with
  | true => rw [ite_bool_t rfl]; exact denseLe_of_lt h
  | false => rw [ite_bool_f rfl]; exact denseLe_refl a

theorem denseLe_max_right (a b : DenseTime) :
    DenseLe b (DenseTime.max a b) := by
  dsimp only [DenseTime.max]
  cases h : DenseTime.lt a b with
  | true => rw [ite_bool_t rfl]; exact denseLe_refl b
  | false =>
    rw [ite_bool_f rfl]
    cases denseLt_trich a b with
    | inl hlt => rw [hlt] at h; nomatch h
    | inr hr =>
      cases hr with
      | inl heq => subst heq; exact denseLe_refl a
      | inr hgt => exact denseLe_of_lt hgt

theorem denseLe_max_lub {a b c : DenseTime}
    (ha : DenseLe a c) (hb : DenseLe b c) : DenseLe (DenseTime.max a b) c := by
  dsimp only [DenseTime.max]
  cases DenseTime.lt a b with
  | true => rw [ite_bool_t rfl]; exact hb
  | false => rw [ite_bool_f rfl]; exact ha

private theorem allocAddr_eq_of_beq {a b : AllocAddr}
    (h : allocAddrBeq a b = true) : a = b := by
  unfold allocAddrBeq at h
  cases h1 : Nat.beq a.1 b.1 with
  | false => rw [h1] at h; nomatch h
  | true =>
    rw [h1] at h
    cases a with
    | mk a1 a2 =>
      cases b with
      | mk b1 b2 =>
        have e1 := nat_beq_eq_ a1 b1 h1
        have e2 := nat_beq_eq_ a2 b2 h
        subst e1; subst e2; rfl

theorem denseLe_moViewGet_set_same (v : MoView) (addr : AllocAddr)
    (ts : DenseTime) : DenseLe ts (moViewGet (moViewSet v addr ts) addr) := by
  induction v with
  | nil =>
    dsimp only [moViewSet, moViewGet]
    rw [allocAddrBeq_self addr, ite_bool_t rfl]
    exact denseLe_max_left ts .bot
  | cons hd tl ih =>
    cases hd with
    | mk k old =>
      dsimp only [moViewSet]
      cases hEq : allocAddrBeq k addr with
      | true =>
        rw [ite_bool_t rfl]
        dsimp only [moViewGet]
        rw [hEq, ite_bool_t rfl]
        exact denseLe_trans (denseLe_max_right old ts) (denseLe_max_left _ _)
      | false =>
        rw [ite_bool_f rfl]
        dsimp only [moViewGet]
        rw [hEq, ite_bool_f rfl]
        exact ih

theorem denseLe_moViewGet_set_mono (v : MoView) (k addr : AllocAddr)
    (ts : DenseTime) :
    DenseLe (moViewGet v addr) (moViewGet (moViewSet v k ts) addr) := by
  induction v with
  | nil => exact denseLe_bot _
  | cons hd tl ih =>
    cases hd with
    | mk k' old =>
      dsimp only [moViewSet]
      cases allocAddrBeq k' k with
      | true =>
        rw [ite_bool_t rfl]
        dsimp only [moViewGet]
        cases allocAddrBeq k' addr with
        | true =>
          rw [ite_bool_t rfl, ite_bool_t rfl]
          exact denseLe_max_lub
            (denseLe_trans (denseLe_max_left old ts) (denseLe_max_left _ _))
            (denseLe_trans ih (denseLe_max_right _ _))
        | false => rw [ite_bool_f rfl, ite_bool_f rfl]; exact ih
      | false =>
        rw [ite_bool_f rfl]
        dsimp only [moViewGet]
        cases allocAddrBeq k' addr with
        | true =>
          rw [ite_bool_t rfl, ite_bool_t rfl]
          exact denseLe_max_lub (denseLe_max_left _ _)
            (denseLe_trans ih (denseLe_max_right _ _))
        | false => rw [ite_bool_f rfl, ite_bool_f rfl]; exact ih

theorem denseLe_moViewGet_set_lub {v : MoView} {k addr : AllocAddr}
    {ts ub : DenseTime} (hv : DenseLe (moViewGet v addr) ub)
    (hts : k = addr → DenseLe ts ub) :
    DenseLe (moViewGet (moViewSet v k ts) addr) ub := by
  induction v with
  | nil =>
    dsimp only [moViewSet, moViewGet]
    cases hk : allocAddrBeq k addr with
    | true =>
      rw [ite_bool_t rfl]
      exact denseLe_max_lub (hts (allocAddr_eq_of_beq hk)) (denseLe_bot ub)
    | false => rw [ite_bool_f rfl]; exact denseLe_bot ub
  | cons hd tl ih =>
    cases hd with
    | mk k' old =>
      dsimp only [moViewSet]
      cases hk : allocAddrBeq k' k with
      | true =>
        rw [ite_bool_t rfl]
        dsimp only [moViewGet] at hv
        dsimp only [moViewGet]
        cases ha : allocAddrBeq k' addr with
        | true =>
          rw [ha, ite_bool_t rfl] at hv
          rw [ite_bool_t rfl]
          have hka :=
            (allocAddr_eq_of_beq hk).symm.trans (allocAddr_eq_of_beq ha)
          exact denseLe_max_lub
            (denseLe_max_lub
              (denseLe_trans (denseLe_max_left _ _) hv) (hts hka))
            (ih (denseLe_trans (denseLe_max_right _ _) hv))
        | false =>
          rw [ha, ite_bool_f rfl] at hv
          rw [ite_bool_f rfl]
          exact ih hv
      | false =>
        rw [ite_bool_f rfl]
        dsimp only [moViewGet] at hv
        dsimp only [moViewGet]
        cases ha : allocAddrBeq k' addr with
        | true =>
          rw [ha, ite_bool_t rfl] at hv
          rw [ite_bool_t rfl]
          exact denseLe_max_lub
            (denseLe_trans (denseLe_max_left _ _) hv)
            (ih (denseLe_trans (denseLe_max_right _ _) hv))
        | false =>
          rw [ha, ite_bool_f rfl] at hv
          rw [ite_bool_f rfl]
          exact ih hv

theorem denseLe_moViewGet_join_right :
    ∀ (a b : MoView) (addr : AllocAddr),
      DenseLe (moViewGet b addr) (moViewGet (moViewJoin a b) addr)
  | [], _, _ => denseLe_refl _
  | (k, t) :: rest, b, addr =>
    denseLe_trans (denseLe_moViewGet_set_mono b k addr t)
      (denseLe_moViewGet_join_right rest (moViewSet b k t) addr)

theorem denseLe_moViewGet_join_left :
    ∀ (a b : MoView) (addr : AllocAddr),
      DenseLe (moViewGet a addr) (moViewGet (moViewJoin a b) addr)
  | [], _, _ => denseLe_bot _
  | (k, t) :: rest, b, addr => by
    dsimp only [moViewJoin, moViewGet]
    have ih := denseLe_moViewGet_join_left rest (moViewSet b k t) addr
    cases ha : allocAddrBeq k addr with
    | false => rw [ite_bool_f rfl]; exact ih
    | true =>
      rw [ite_bool_t rfl]
      have heq := allocAddr_eq_of_beq ha
      subst heq
      exact denseLe_max_lub
        (denseLe_trans (denseLe_moViewGet_set_same b k t)
          (denseLe_moViewGet_join_right rest (moViewSet b k t) k)) ih

theorem denseLe_moViewGet_join_lub :
    ∀ {a b : MoView} {addr : AllocAddr} {ub : DenseTime},
      DenseLe (moViewGet a addr) ub → DenseLe (moViewGet b addr) ub →
      DenseLe (moViewGet (moViewJoin a b) addr) ub
  | [], _, _, _, _, hb => hb
  | (k, t) :: rest, b, addr, ub, ha, hb => by
    dsimp only [moViewJoin]
    dsimp only [moViewGet] at ha
    cases hk : allocAddrBeq k addr with
    | false =>
      rw [hk, ite_bool_f rfl] at ha
      refine denseLe_moViewGet_join_lub ha
        (denseLe_moViewGet_set_lub hb (fun heq => ?_))
      rw [heq, allocAddrBeq_self] at hk
      nomatch hk
    | true =>
      rw [hk, ite_bool_t rfl] at ha
      have hrest := denseLe_trans (denseLe_max_right _ _) ha
      have ht := denseLe_trans (denseLe_max_left _ _) ha
      exact denseLe_moViewGet_join_lub hrest
        (denseLe_moViewGet_set_lub hb (fun _ => ht))

/-- The three states of the futex word: `0` (`UNLOCKED`), `1` (`LOCKED`),
and `2` (`CONTENDED`). -/
inductive LockWord where
  | unlocked
  | locked
  | contended

@[expose] noncomputable def LockWord.val : LockWord → Val
  | .unlocked => .scalar ⟨.i32, false, BitVec.ofNat 128 0⟩
  | .locked => .scalar ⟨.i32, false, BitVec.ofNat 128 1⟩
  | .contended => .scalar ⟨.i32, false, BitVec.ofNat 128 2⟩

@[expose] noncomputable def LockWord.bytes : LockWord → List AllocByte
  | .unlocked => [.init 0 none, .init 0 none, .init 0 none, .init 0 none]
  | .locked => [.init 1 none, .init 0 none, .init 0 none, .init 0 none]
  | .contended => [.init 2 none, .init 0 none, .init 0 none, .init 0 none]

private theorem lockWord_encode (w : LockWord) :
    encodeValV2 profileV2TargetEndian wordTy w.val = .ok w.bytes := by
  cases w with
  | unlocked => rfl
  | locked => rfl
  | contended => rfl

private theorem lockWord_decode (w : LockWord) :
    decodeValV2 profileV2TargetEndian wordTy w.bytes = .ok (some w.val) := by
  cases w with
  | unlocked => rfl
  | locked => rfl
  | contended => rfl

private theorem lockWord_bytes_len (w : LockWord) : w.bytes.length = 4 := by
  cases w with
  | unlocked => rfl
  | locked => rfl
  | contended => rfl

private theorem lockWord_checkVal (w : LockWord) :
    checkValV2 w.val wordTy = true := by
  cases w with
  | unlocked => rfl
  | locked => rfl
  | contended => rfl

private theorem lockWord_checkOk (w : LockWord) :
    checkValV2 (.adtVal 0 (.tuple [w.val])) resultWordTy = true := by
  cases w with
  | unlocked => rfl
  | locked => rfl
  | contended => rfl

private theorem lockWord_checkErr (w : LockWord) :
    checkValV2 (.adtVal 1 (.tuple [w.val])) resultWordTy = true := by
  cases w with
  | unlocked => rfl
  | locked => rfl
  | contended => rfl

private theorem lockWord_casBytesMatch (w : LockWord) :
    casBytesMatch wordTy LockWord.unlocked.val w.bytes =
      .ok (match w with | .unlocked => true | _ => false) := by
  cases w with
  | unlocked => rfl
  | locked => rfl
  | contended => rfl

private theorem lockWord_eq_contended (w : LockWord) :
    atomicValsEqual w.val LockWord.contended.val =
      some (match w with | .contended => true | _ => false) := by
  cases w with
  | unlocked => rfl
  | locked => rfl
  | contended => rfl

private theorem lockWord_bytes_inj {w1 w2 : LockWord}
    (h : w1.bytes = w2.bytes) : w1 = w2 := by
  cases w1 with
  | unlocked =>
    cases w2 with
    | unlocked => rfl
    | locked => nomatch h
    | contended => nomatch h
  | locked =>
    cases w2 with
    | unlocked => nomatch h
    | locked => rfl
    | contended => nomatch h
  | contended =>
    cases w2 with
    | unlocked => nomatch h
    | locked => nomatch h
    | contended => rfl

/-- Adjacent intervals in a message pool are contiguous (`m2.fromTs = m1.toTs`).
-/
def ChainConnected : List AtomicMsgInterval → Prop
  | [] => True
  | [_] => True
  | m1 :: m2 :: rest => m2.fromTs = m1.toTs ∧ ChainConnected (m2 :: rest)

private theorem chainConnected_append_last :
    ∀ (init : List AtomicMsgInterval) (last nxt : AtomicMsgInterval),
      ChainConnected (init ++ [last]) →
      nxt.fromTs = last.toTs →
      ChainConnected ((init ++ [last]) ++ [nxt])
  | [], _, _, _, hEq => ⟨hEq, trivial⟩
  | [_], _, _, hC, hEq => ⟨hC.1, ⟨hEq, trivial⟩⟩
  | _ :: m2 :: rest, last, nxt, hC, hEq =>
    ⟨hC.1, chainConnected_append_last (m2 :: rest) last nxt hC.2 hEq⟩

private theorem listGet?_mem {α : Type} :
    ∀ {xs : List α} {i : Nat} {x : α}, listGet? xs i = some x → x ∈ xs
  | [], _, _, h => nomatch h
  | _ :: _, 0, _, h =>
    Option.some.inj h ▸ List.Mem.head _
  | _ :: xs, n + 1, x, h =>
    List.Mem.tail _ (listGet?_mem (xs := xs) (i := n) (x := x) h)

private theorem listGet?_append_last {α : Type} :
    ∀ (init : List α) (x : α), listGet? (init ++ [x]) init.length = some x
  | [], _ => rfl
  | _ :: xs, x => listGet?_append_last xs x

private theorem listGet?_eq_last_of_len {α : Type} :
    ∀ (init : List α) (last x : α) (idx : Nat),
      listGet? (init ++ [last]) idx = some x →
      idx + 1 = (init ++ [last]).length →
      x = last
  | [], _, _, 0, hget, _ => (Option.some.inj hget).symm
  | [], _, _, _ + 1, hget, _ => nomatch hget
  | _ :: rest, _, _, 0, _, hlen => by
    cases rest with
    | nil => nomatch hlen
    | cons _ _ => nomatch hlen
  | _ :: rest, last, x, k + 1, hget, hlen =>
    listGet?_eq_last_of_len rest last x k hget (Nat.succ.inj hlen)

private theorem disjointFromPool_tail {a b : DenseTime}
    {m : AtomicMsgInterval} {ms : List AtomicMsgInterval}
    (h : disjointFromPool a b (m :: ms) = true) :
    disjointFromPool a b ms = true := by
  dsimp only [disjointFromPool, List.all] at h
  dsimp only [disjointFromPool, List.all]
  cases h0 : !intervalsOverlap a b m.fromTs m.toTs with
  | false => rw [h0] at h; nomatch h
  | true => rw [h0] at h; exact h

/-- Contiguous chain extension theorem: any RMW extending a message of a
contiguous chain must extend the last message in the list. -/
theorem chain_rmw_must_be_last :
    ∀ (msgs : List AtomicMsgInterval) (idx : Nat) (msg : AtomicMsgInterval)
      (toTs : DenseTime),
      ChainConnected msgs →
      (∀ m, m ∈ msgs → DenseLt m.fromTs m.toTs) →
      listGet? msgs idx = some msg →
      DenseLt msg.toTs toTs →
      disjointFromPool msg.toTs toTs msgs = true →
      idx + 1 = msgs.length
  | [], _, _, _, _, _, hget, _, _ => nomatch hget
  | [_], 0, _, _, _, _, _, _, _ => rfl
  | [_], _ + 1, _, _, _, _, hget, _, _ => nomatch hget
  | m1 :: m2 :: rest, 0, msg, toTs, hConn, hLt, hget, hStep, hDisj => by
    have hm1 : m1 = msg := Option.some.inj hget
    subst hm1
    have hd1 : disjointFromPool m1.toTs toTs (m2 :: rest) = true :=
      disjointFromPool_tail hDisj
    have h2Lt : DenseLt m2.fromTs m2.toTs :=
      hLt m2 (List.Mem.tail _ (List.Mem.head _))
    dsimp only [disjointFromPool, List.all, intervalsOverlap] at hd1
    rw [hConn.1] at h2Lt hd1
    dsimp only [DenseLt] at h2Lt hStep
    rw [h2Lt, hStep] at hd1
    nomatch hd1
  | _ :: m2 :: rest, k + 1, msg, toTs, hConn, hLt, hget, hStep, hDisj =>
    congrArg Nat.succ
      (chain_rmw_must_be_last (m2 :: rest) k msg toTs hConn.2
        (fun m hm => hLt m (List.Mem.tail _ hm)) hget hStep
        (disjointFromPool_tail hDisj))

/-- Any interval `(topTs, toTs]` strictly above every `m.toTs` is disjoint
from the pool. -/
theorem disjointFromPool_of_le (topTs toTs : DenseTime) :
    ∀ (msgs : List AtomicMsgInterval),
      (∀ m, m ∈ msgs → DenseLe m.toTs topTs) →
      disjointFromPool topTs toTs msgs = true
  | [], _ => rfl
  | m :: ms, hle => by
    have hm := denseLt_false_of_le (hle m (List.Mem.head _))
    have hrest := disjointFromPool_of_le topTs toTs ms
      (fun m' hm' => hle m' (List.Mem.tail _ hm'))
    dsimp only [disjointFromPool, List.all, intervalsOverlap]
    rw [hm]
    exact hrest

private theorem mem_append_cases {α : Type} {xs : List α} {y x : α} :
    x ∈ xs ++ [y] → x ∈ xs ∨ x = y := by
  induction xs with
  | nil =>
    intro h
    cases h with
    | head => exact Or.inr rfl
    | tail _ ht => nomatch ht
  | cons a rest ih =>
    intro h
    cases h with
    | head => exact Or.inl (List.Mem.head _)
    | tail _ ht =>
      cases ih ht with
      | inl hm => exact Or.inl (List.Mem.tail _ hm)
      | inr he => exact Or.inr he

private theorem mem_append_left {α : Type} {xs ys : List α} {x : α}
    (h : x ∈ xs) : x ∈ xs ++ ys := by
  induction h with
  | head => exact List.Mem.head _
  | tail _ _ ih => exact List.Mem.tail _ ih

private theorem mem_append_singleton {α : Type} :
    ∀ (xs : List α) (y : α), y ∈ xs ++ [y]
  | [], _ => List.Mem.head _
  | _ :: xs, y => List.Mem.tail _ (mem_append_singleton xs y)

/-! ## 2. Reachable-State Invariant (`FutexInv`) and `futexInv_init` -/

/-- The single MIR body of `futexProg`. -/
@[expose] noncomputable def futexBody : Body :=
  mutexBody (swapAcquire ordAcquire) swapCheck 2

/-- Control-flow phase of a thread executing `futexProg`. -/
inductive ThreadPhase where
  | at0
  | at1_0_ok
  | at1_0_err (w : LockWord)
  | at1_1_ok
  | at1_1_err
  | at2
  | at3 (w : LockWord)
  | at4
  | at5 (w : LockWord)
  | at6
  | waiting
  | at7
  | at8_0
  | at8_1
  | at9 (w : LockWord)
  | at10
  | at11
  | finished

/-- Whether a thread in phase `ph` holds the mutex critical section. -/
@[expose] def ThreadPhase.isHolder : ThreadPhase → Bool
  | .at1_0_ok | .at1_1_ok | .at5 .unlocked | .at7 | .at8_0 | .at8_1 => true
  | _ => false

/-- Block index for active/waiting phases. -/
@[expose] def ThreadPhase.blockIdx : ThreadPhase → BasicBlockId
  | .at0 => 0
  | .at1_0_ok | .at1_0_err _ | .at1_1_ok | .at1_1_err => 1
  | .at2 => 2
  | .at3 _ => 3
  | .at4 => 4
  | .at5 _ => 5
  | .at6 | .waiting => 6
  | .at7 => 7
  | .at8_0 | .at8_1 => 8
  | .at9 _ => 9
  | .at10 => 10
  | .at11 | .finished => 11

/-- Statement index for active/waiting phases. -/
@[expose] def ThreadPhase.stmtIdx : ThreadPhase → Nat
  | .at1_1_ok | .at1_1_err | .at8_1 => 1
  | _ => 0

/-- All 12 locals are `.immediate` with fixed entry arguments `_0.._3`. -/
def LocalsShape (locs : List LocalSlot) : Prop :=
  ∃ o4 o5 o6 o7 o8 o9 o10 o11,
    locs = [
      .immediate (some .unit),
      .immediate (some (ptrTo 2)),
      .immediate (some (ptrTo 1)),
      .immediate (some (.optionVal none)),
      .immediate o4, .immediate o5, .immediate o6, .immediate o7,
      .immediate o8, .immediate o9, .immediate o10, .immediate o11]

/-- Signed `isize` scalar constant used for `Result` discriminants (`_5`). -/
@[expose] noncomputable def isizeVal (n : Nat) : Val :=
  .scalar ⟨.isize, true, BitVec.ofNat 128 n⟩

/-- Phase-specific value constraint on the local read next in `locs`. -/
def LocalsMatch (ph : ThreadPhase) (locs : List LocalSlot) : Prop :=
  LocalsShape locs ∧
  match ph with
  | .at1_0_ok =>
    Trusted.MirSemantics.getElem? locs 4 =
      some (.immediate (some (.adtVal 0 (.tuple [LockWord.unlocked.val]))))
  | .at1_0_err w =>
    Trusted.MirSemantics.getElem? locs 4 =
      some (.immediate (some (.adtVal 1 (.tuple [w.val]))))
  | .at1_1_ok =>
    Trusted.MirSemantics.getElem? locs 5 =
      some (.immediate (some (isizeVal 0)))
  | .at1_1_err =>
    Trusted.MirSemantics.getElem? locs 5 =
      some (.immediate (some (isizeVal 1)))
  | .at3 w =>
    Trusted.MirSemantics.getElem? locs 6 = some (.immediate (some w.val))
  | .at5 w =>
    Trusted.MirSemantics.getElem? locs 7 = some (.immediate (some w.val))
  | .at8_0 =>
    Trusted.MirSemantics.getElem? locs 9 = some (.immediate (some (ptrTo 1)))
  | .at9 w =>
    Trusted.MirSemantics.getElem? locs 10 = some (.immediate (some w.val))
  | _ => True

/-- Per-thread shape and control-flow invariant. -/
def ThreadInv (tid : ThreadId) (ph : ThreadPhase)
    (th : ConcThreadState) : Prop :=
  th.tid = tid ∧
  th.scFenced = false ∧
  th.moRel = [] ∧
  match ph with
  | .finished =>
    th.frames = [] ∧ ∃ out, th.status = .finished out
  | .waiting =>
    th.status = .waiting futexAddr ∧
    ∃ f, th.frames = [f] ∧ f.defId = 0 ∧ f.blockIdx = 6 ∧
      f.stmtIdx = 0 ∧ f.sysrootOp? = none ∧ LocalsShape f.locals
  | _ =>
    th.status = .active ∧
    ∃ f, th.frames = [f] ∧ f.defId = 0 ∧ f.blockIdx = ph.blockIdx ∧
      f.stmtIdx = ph.stmtIdx ∧ f.sysrootOp? = none ∧ LocalsMatch ph f.locals

/-- Payload allocation (`allocId = 1`, live, 8-byte aligned, mutable). -/
def PayloadAllocOk (a : Allocation) : Prop :=
  a.allocId = 1 ∧ a.alignLog2 = 3 ∧ a.mutability = .mut ∧
  a.live = true ∧ a.bytes.length = 8

/-- Futex-word allocation (`allocId = 2`, live, 4-byte aligned, mutable). -/
def FutexAllocOk (a : Allocation) : Prop :=
  a.allocId = 2 ∧ a.alignLog2 = 2 ∧ a.mutability = .mut ∧
  a.live = true ∧ a.bytes.length = 4

/-- Byte-clock invariant on the 4-byte futex word (`allocId = 2`). -/
def FutexCellOk (e2 : AllocConcExtra) : Prop :=
  ∀ b, b < 4 →
    let c := getCellClock e2 b
    c.naWrite = (0, 0) ∧ c.naRead = [] ∧
    (∀ ao, c.atomicOps = some ao →
      ao.byteSize = some 4 ∧ ao.wordBase = 0)

/-- Seeded message pool for the futex word (`allocId = 2`, `[0..4)`). -/
@[expose] noncomputable def effMsgs (a2 : Allocation)
    (e2 : AllocConcExtra) : List AtomicMsgInterval :=
  (ensureSeededPool a2 e2 0 4).2.msgs

/-- Unpacked invariant witness for a reachable `ConcurrentState` of
`futexProg`. -/
structure FutexStateInv (s : ConcurrentState)
    (a1 a2 : Allocation) (e1 e2 : AllocConcExtra)
    (t0 t1 : ConcThreadState) (ph : ThreadId → ThreadPhase)
    (initMsgs : List AtomicMsgInterval) (topMsg : AtomicMsgInterval)
    (topWord : LockWord) : Prop where
  hCallerMem : s.callerMem = futexCm
  hSc : s.sGlobalSc = []
  hMem : s.mem.allocations = [a1, a2]
  hA1 : PayloadAllocOk a1
  hA2 : FutexAllocOk a2
  hExtras : s.concExtras = [e1, e2]
  hE1Id : e1.allocId = 1
  hE2Id : e2.allocId = 2
  hE2Cell : FutexCellOk e2
  hSeed : findPool e2 0 4 = none →
    a2.bytes = LockWord.unlocked.bytes ∧ maxHighWaterRange e2 0 4 = .bot
  hMsgs : effMsgs a2 e2 = initMsgs ++ [topMsg]
  hTopBytes : topMsg.bytes = topWord.bytes
  hConn : ChainConnected (initMsgs ++ [topMsg])
  hMsgProps : ∀ m, m ∈ initMsgs ++ [topMsg] →
    DenseLt m.fromTs m.toTs ∧
    (∃ w : LockWord, m.bytes = w.bytes) ∧
    DenseLe m.toTs topMsg.toTs ∧
    DenseLe (moViewGet m.relMoView futexAddr) topMsg.toTs
  hThreads : s.threads = [t0, t1]
  hThInv : ∀ i th, listGet? s.threads i = some th →
    ThreadInv i (ph i) th ∧
    DenseLe (moViewGet th.moCur futexAddr) topMsg.toTs
  hSlotUb :
    DenseLe (moViewGet (getFutexSlot s.futexTable futexAddr).moView futexAddr)
      topMsg.toTs
  hMutex : ∀ i j, i < 2 → j < 2 →
    (ph i).isHolder = true → (ph j).isHolder = true → i = j
  hTopUnlocked :
    topWord = .unlocked ↔ (∀ i, i < 2 → (ph i).isHolder = false)
  hPayload : ∀ b, b < 8 →
    let c := getCellClock e1 b
    c.naRead = [] ∧ c.atomicOps = none ∧
    (∀ i th, listGet? s.threads i = some th →
      (ph i).isHolder = true →
      hbPairLe c.naWrite th.hbClocks.hbCur = true) ∧
    (topWord = .unlocked → hbPairLe c.naWrite topMsg.relHbClock = true)
  hContended : ∀ m, m ∈ initMsgs ++ [topMsg] →
    m.bytes = LockWord.contended.bytes →
      DenseLt m.toTs
        (moViewGet (getFutexSlot s.futexTable futexAddr).moView futexAddr) ∨
      topWord = .contended ∨
      ∃ i th, listGet? s.threads i = some th ∧
        (ph i = .at9 .contended ∨ ph i = .at10) ∧
        DenseLt m.toTs (moViewGet th.moCur futexAddr)
  hWaiterCov : ∀ w, w < 2 → ph w = .waiting →
    ∃ o, o < 2 ∧ o ≠ w ∧
      (((ph o).isHolder = true ∧ topWord = .contended) ∨
        ph o = .at9 .contended ∨ ph o = .at10)
  hWaiters :
    ((∀ i, i < 2 → ph i ≠ .waiting) ∧
      (getFutexSlot s.futexTable futexAddr).waiters = []) ∨
    (∃ w, w < 2 ∧ ph w = .waiting ∧
      (∀ j, j < 2 → j ≠ w → ph j ≠ .waiting) ∧
      (getFutexSlot s.futexTable futexAddr).waiters = [w])

/-- Reachable-state invariant for the two-thread futex mutex `futexProg`. -/
def FutexInv (s : ConcurrentState) : Prop :=
  ∃ a1 a2 e1 e2 t0 t1 ph initMsgs topMsg topWord,
    FutexStateInv s a1 a2 e1 e2 t0 t1 ph initMsgs topMsg topWord

private theorem entryFrame_localsShape : LocalsShape entryFrame.locals :=
  ⟨none, none, none, none, none, none, none, none, rfl⟩

/-- The initial two-thread state `s2` satisfies `FutexInv`. -/
theorem futexInv_init : FutexInv s2 := by
  let a1 : Allocation :=
    { allocId := 1, alignLog2 := 3, mutability := .mut
      bytes := [.init 0 none, .init 0 none, .init 0 none, .init 0 none,
        .init 0 none, .init 0 none, .init 0 none, .init 0 none]
      live := true }
  let a2 : Allocation :=
    { allocId := 2, alignLog2 := 2, mutability := .mut
      bytes := LockWord.unlocked.bytes, live := true }
  let e1 : AllocConcExtra := AllocConcExtra.emptyFor 1
  let e2 : AllocConcExtra := AllocConcExtra.emptyFor 2
  let t0 : ConcThreadState := initConcThreadState 0 [entryFrame]
  let t1 : ConcThreadState := initConcThreadState 1 [entryFrame]
  let topMsg : AtomicMsgInterval :=
    { fromTs := .bot, toTs := .pos .mid, bytes := LockWord.unlocked.bytes
      relMoView := [], relHbClock := [], sRel := [] }
  refine ⟨a1, a2, e1, e2, t0, t1, (fun _ => .at0), [], topMsg,
    .unlocked, ?_⟩
  refine {
    hCallerMem := rfl
    hSc := rfl
    hMem := rfl
    hA1 := ⟨rfl, rfl, rfl, rfl, rfl⟩
    hA2 := ⟨rfl, rfl, rfl, rfl, rfl⟩
    hExtras := rfl
    hE1Id := rfl
    hE2Id := rfl
    hE2Cell := fun b _ => ⟨rfl, rfl, fun _ h => nomatch h⟩
    hSeed := fun _ => ⟨rfl, rfl⟩
    hMsgs := rfl
    hTopBytes := rfl
    hConn := trivial
    hMsgProps := fun m hm => by
      cases hm with
      | head =>
        exact ⟨rfl, ⟨.unlocked, rfl⟩, denseLe_refl _, denseLe_bot _⟩
      | tail _ ht => nomatch ht
    hThreads := rfl
    hThInv := fun i th hget => by
      cases i with
      | zero =>
        have hth := Option.some.inj hget
        subst hth
        exact ⟨⟨rfl, rfl, rfl, rfl, entryFrame, rfl, rfl, rfl, rfl, rfl,
          entryFrame_localsShape, trivial⟩, denseLe_bot _⟩
      | succ k =>
        cases k with
        | zero =>
          have hth := Option.some.inj hget
          subst hth
          exact ⟨⟨rfl, rfl, rfl, rfl, entryFrame, rfl, rfl, rfl, rfl, rfl,
            entryFrame_localsShape, trivial⟩, denseLe_bot _⟩
        | succ _ => nomatch hget
    hSlotUb := denseLe_bot _
    hMutex := fun _ _ _ _ h1 _ => nomatch h1
    hTopUnlocked := ⟨fun _ _ _ => rfl, fun _ => rfl⟩
    hPayload := fun _ _ =>
      ⟨rfl, rfl, (fun _ _ _ h => nomatch h), (fun _ => rfl)⟩
    hContended := fun m hm hb => by
      cases hm with
      | head => nomatch hb
      | tail _ ht => nomatch ht
    hWaiterCov := fun _ _ hw => nomatch hw
    hWaiters := Or.inl ⟨(fun _ _ h => nomatch h), rfl⟩
  }

/-! ## 3. Allocation, Pool, Atomic-Range, and Local-Slot Helpers -/

private theorem list_drop_eq_nil_of_len {α : Type} :
    ∀ (xs : List α) (n : Nat), xs.length = n → xs.drop n = []
  | [], 0, _ => rfl
  | [], _ + 1, h => nomatch h
  | _ :: _, 0, h => nomatch h
  | _ :: xs, n + 1, h => list_drop_eq_nil_of_len xs n (Nat.succ.inj h)

private theorem findAlloc_1 {a1 a2 : Allocation} (h1 : a1.allocId = 1) :
    findAllocation 1 [a1, a2] = some a1 := by
  unfold findAllocation
  simp only [h1]
  rfl

private theorem findAlloc_2 {a1 a2 : Allocation} (h1 : a1.allocId = 1)
    (h2 : a2.allocId = 2) :
    findAllocation 2 [a1, a2] = some a2 := by
  unfold findAllocation
  rw [h1]
  dsimp only [Nat.beq]
  unfold findAllocation
  rw [h2]
  rfl

private theorem lookupLive_a2 {m : MemoryState} {a1 a2 : Allocation}
    (hm : m.allocations = [a1, a2]) (h1 : PayloadAllocOk a1)
    (h2 : FutexAllocOk a2) :
    lookupLiveAllocRange m 2 0 4 = some a2 := by
  unfold lookupLiveAllocRange
  rw [hm, findAlloc_2 h1.1 h2.1]
  unfold isInBounds
  simp only [h2.2.2.2.1, h2.2.2.2.2]
  rfl

private theorem refValid_atom {m : MemoryState} {a1 a2 : Allocation}
    (hm : m.allocations = [a1, a2]) (h1 : PayloadAllocOk a1)
    (h2 : FutexAllocOk a2) :
    refValidInMem m .shared (.atomic wordTy) (ptrTo 2) = .ok () := by
  unfold refValidInMem ptrTo
  dsimp only [isSupportedV2PointeeTy, isOwnedDataTyV2, layoutOfTyV2,
    UInt64.toNat]
  rw [hm, findAlloc_2 h1.1 h2.1]
  unfold isInBounds isAligned
  simp only [h2.2.1, h2.2.2.2.1, h2.2.2.2.2]
  rfl

private theorem refValid_cell {m : MemoryState} {a1 a2 : Allocation}
    (hm : m.allocations = [a1, a2]) (h1 : PayloadAllocOk a1) :
    refValidInMem m .shared (.unsafeCell payloadTy) (ptrTo 1) = .ok () := by
  unfold refValidInMem ptrTo
  dsimp only [isSupportedV2PointeeTy, isOwnedDataTyV2, layoutOfTyV2,
    UInt64.toNat]
  rw [hm, findAlloc_1 h1.1]
  unfold isInBounds isAligned
  simp only [h1.2.1, h1.2.2.2.1, h1.2.2.2.2]
  rfl

/-- Little-endian encoding of `7_u64`. -/
@[expose] noncomputable def payload7Bytes : List AllocByte :=
  [.init 7 none, .init 0 none, .init 0 none, .init 0 none,
   .init 0 none, .init 0 none, .init 0 none, .init 0 none]

private theorem checkVal_payload7 :
    checkValV2 (.scalar ⟨.i64, false, BitVec.ofNat 128 7⟩) payloadTy =
      true :=
  rfl

private theorem encode_payload7 :
    encodeValV2 profileV2TargetEndian payloadTy
      (.scalar ⟨.i64, false, BitVec.ofNat 128 7⟩) = .ok payload7Bytes :=
  rfl

private theorem writePlace_payload7 {locs : List LocalSlot} {m : MemoryState}
    {a1 a2 : Allocation} (hm : m.allocations = [a1, a2])
    (h1 : PayloadAllocOk a1) :
    writePlaceDestV2 locs m
        (.deref payloadTy { size := 8, alignLog2 := 3 } ⟨some 1, 0, .isize⟩)
        payloadTy (.scalar ⟨.i64, false, BitVec.ofNat 128 7⟩) =
      .ok (locs, { m with allocations := [{ a1 with bytes := payload7Bytes },
        a2] }) := by
  cases a1 with
  | mk id al mt bs lv =>
    have ⟨hid, hal, hmut, hlv, hlen⟩ := h1
    subst hid; subst hal; subst hmut; subst hlv
    unfold writePlaceDestV2 storeIndirectV2 writeBytes
    rw [checkVal_payload7, encode_payload7]
    dsimp only [layoutOfTyV2, UInt64.toNat]
    rw [hm, findAlloc_1 rfl]
    unfold isInBounds isAligned
    simp only [hlen]
    have hdrop : bs.drop 8 = [] := list_drop_eq_nil_of_len bs 8 hlen
    let rep := replaceAllocation
      { allocId := 1, alignLog2 := 3, mutability := .mut,
        bytes := bs.take 0 ++ payload7Bytes ++ bs.drop 8, live := true }
      [{ allocId := 1, alignLog2 := 3, mutability := .mut,
         bytes := bs, live := true }, a2]
    change Except.ok (locs, { m with allocations := rep }) = _
    dsimp only [rep]
    rw [hdrop]
    rfl

private theorem updateAllocBytes_a2 {m : MemoryState} {a1 a2 : Allocation}
    {w : LockWord} (hm : m.allocations = [a1, a2])
    (h1 : PayloadAllocOk a1) (h2 : FutexAllocOk a2) :
    (updateAllocBytes m 2 0 w.bytes).allocations =
      [a1, { a2 with bytes := w.bytes }] := by
  unfold updateAllocBytes
  rw [hm]
  dsimp only [List.map]
  simp only [h1.1, h2.1]
  unfold spliceBytes
  rw [lockWord_bytes_len w, list_drop_eq_nil_of_len _ 4 h2.2.2.2.2]
  cases w with
  | unlocked => rfl
  | locked => rfl
  | contended => rfl

private theorem syncExtras_two_eq {m : MemoryState} {a1 a2 : Allocation}
    {e1 e2 : AllocConcExtra} (hm : m.allocations = [a1, a2])
    (ha1 : a1.allocId = 1) (ha2 : a2.allocId = 2)
    (he1 : e1.allocId = 1) (he2 : e2.allocId = 2) :
    syncExtrasWithMem m [e1, e2] = [e1, e2] := by
  rw [syncExtrasWithMem_two hm, ha1, ha2, ← he1, getExtra_two_0, ← he2]
  rw [getExtra_two_1 (by rw [he1, he2]; rfl)]

private theorem syncExtras_set1 {m : MemoryState} {a1 a2 : Allocation}
    {e1 e1' e2 : AllocConcExtra} (hm : m.allocations = [a1, a2])
    (ha1 : a1.allocId = 1) (ha2 : a2.allocId = 2)
    (he1 : e1.allocId = 1) (he1' : e1'.allocId = 1) (he2 : e2.allocId = 2) :
    syncExtrasWithMem m (setExtra [e1, e2] e1') = [e1', e2] := by
  rw [syncExtrasWithMem_two hm, ha1, ha2, ← he1', getExtra_setExtra_same]
  rw [getExtra_setExtra_ne _ _ (by rw [he1']; rfl), ← he2]
  rw [getExtra_two_1 (by rw [he1, he2]; rfl)]

private theorem syncExtras_set2 {m : MemoryState} {a1 a2 : Allocation}
    {e1 e2 e2' : AllocConcExtra} (hm : m.allocations = [a1, a2])
    (ha1 : a1.allocId = 1) (ha2 : a2.allocId = 2)
    (he1 : e1.allocId = 1) (he2' : e2'.allocId = 2) :
    syncExtrasWithMem m (setExtra [e1, e2] e2') = [e1, e2'] := by
  rw [syncExtrasWithMem_two hm, ha1, ha2, ← he2', getExtra_setExtra_same]
  rw [getExtra_setExtra_ne _ _ (by rw [he2']; rfl), ← he1, getExtra_two_0]

private theorem setCellClock_preserves_futexCell {e : AllocConcExtra}
    {b0 : Nat} {ao : AtomicOpsMeta} (hCell : FutexCellOk e)
    (hsz : ao.byteSize = some 4) (hbase : ao.wordBase = 0) :
    FutexCellOk (setCellClock e b0
      { naWrite := (0, 0), naRead := [], atomicOps := some ao }) := by
  intro b hb
  cases hEq : Nat.beq b0 b with
  | true =>
    have eEq := nat_beq_eq_ _ _ hEq
    subst eEq
    rw [getCellClock_setCellClock_same]
    refine ⟨rfl, rfl, fun ao' hao => ?_⟩
    have eAo := Option.some.inj hao
    subst eAo
    exact ⟨hsz, hbase⟩
  | false =>
    rw [getCellClock_setCellClock_ne e _ hEq]
    exact hCell b hb

private noncomputable def readByteStep (tid : ThreadId) (hbCur : HbClock)
    (b : Nat) (st : AllocConcExtra × Bool) :
    Except FaultKind (AllocConcExtra × Bool) :=
  let (ex, reframed) := st
  let cell := getCellClock ex b
  if !hbPairLe cell.naWrite hbCur then .error .undefined
  else
    let selfVec := hbSet [] tid (hbGet hbCur tid)
    let freshAo : AtomicOpsMeta :=
      { readVec := selfVec, writeVec := [], byteSize := some 4, wordBase := 0 }
    match cell.atomicOps with
    | none => .ok (setCellClock ex b { cell with atomicOps := some freshAo },
        reframed)
    | some ao =>
      if sameAtomicFrame ao 0 4 then
        let ao' := { ao with
          readVec := hbSet ao.readVec tid (hbGet hbCur tid) }
        .ok (setCellClock ex b { cell with atomicOps := some ao' }, reframed)
      else if hbLe ao.writeVec hbCur && hbLe ao.readVec hbCur then
        .ok (setCellClock ex b { cell with atomicOps := some freshAo }, true)
      else if hbLe ao.writeVec hbCur then
        let ao' := { ao with
          readVec := hbSet ao.readVec tid (hbGet hbCur tid),
          byteSize := none }
        .ok (setCellClock ex b { cell with atomicOps := some ao' }, reframed)
      else .error .undefined

private noncomputable def writeByteStep (tid : ThreadId) (hbCur : HbClock)
    (b : Nat) (st : AllocConcExtra × Bool) :
    Except FaultKind (AllocConcExtra × Bool) :=
  let (ex, reframed) := st
  let cell := getCellClock ex b
  if !hbPairLe cell.naWrite hbCur || !hbLe cell.naRead hbCur then
    .error .undefined
  else
    let selfVec := hbSet [] tid (hbGet hbCur tid)
    let freshAo : AtomicOpsMeta :=
      { readVec := selfVec, writeVec := selfVec, byteSize := some 4,
        wordBase := 0 }
    match cell.atomicOps with
    | none => .ok (setCellClock ex b { cell with atomicOps := some freshAo },
        reframed)
    | some ao =>
      if sameAtomicFrame ao 0 4 then
        let ao' := { ao with
          readVec := hbSet ao.readVec tid (hbGet hbCur tid),
          writeVec := hbSet ao.writeVec tid (hbGet hbCur tid) }
        .ok (setCellClock ex b { cell with atomicOps := some ao' }, reframed)
      else if hbLe ao.writeVec hbCur && hbLe ao.readVec hbCur then
        .ok (setCellClock ex b { cell with atomicOps := some freshAo }, true)
      else .error .undefined

private theorem cell_with_ao_eq {c : MemoryCellClocks} {ao : AtomicOpsMeta}
    (hnw : c.naWrite = (0, 0)) (hnr : c.naRead = []) :
    ({ c with atomicOps := some ao } : MemoryCellClocks) =
      { naWrite := (0, 0), naRead := [], atomicOps := some ao } := by
  cases c with
  | mk nw nr _ =>
    dsimp only at hnw hnr
    rw [hnw, hnr]

private theorem atomicReadByte_ok (tid : ThreadId) (hbCur : HbClock)
    {b : Nat} (hb : b < 4) {e : AllocConcExtra} (hCell : FutexCellOk e) :
    ∃ e', readByteStep tid hbCur b (e, false) = .ok (e', false) ∧
      e'.allocId = e.allocId ∧ e'.atomicPools = e.atomicPools ∧
      e'.moHighWater = e.moHighWater ∧ FutexCellOk e' := by
  have hc := hCell b hb
  have hnw : (getCellClock e b).naWrite = (0, 0) := hc.1
  have hnr : (getCellClock e b).naRead = [] := hc.2.1
  have hple : hbPairLe (getCellClock e b).naWrite hbCur = true := by
    rw [hnw]; rfl
  cases hao : (getCellClock e b).atomicOps with
  | none =>
    let freshAo : AtomicOpsMeta :=
      { readVec := hbSet [] tid (hbGet hbCur tid), writeVec := [],
        byteSize := some 4, wordBase := 0 }
    refine ⟨setCellClock e b
      { getCellClock e b with atomicOps := some freshAo },
      ?_, rfl, rfl, rfl, ?_⟩
    · unfold readByteStep
      dsimp only
      rw [hple, hao]
      rfl
    · rw [cell_with_ao_eq hnw hnr]
      exact setCellClock_preserves_futexCell (b0 := b) (ao := freshAo)
        hCell rfl rfl
  | some ao =>
    have ⟨hsz, hbase⟩ := hc.2.2 ao hao
    have hsame : sameAtomicFrame ao 0 4 = true := by
      unfold sameAtomicFrame
      rw [hsz, hbase]
      rfl
    let ao' : AtomicOpsMeta :=
      { ao with readVec := hbSet ao.readVec tid (hbGet hbCur tid) }
    refine ⟨setCellClock e b { getCellClock e b with atomicOps := some ao' },
      ?_, rfl, rfl, rfl, ?_⟩
    · unfold readByteStep
      dsimp only
      rw [hple, hao]
      dsimp only
      rw [hsame]
      rfl
    · rw [cell_with_ao_eq hnw hnr]
      exact setCellClock_preserves_futexCell (b0 := b) (ao := ao')
        hCell hsz hbase

private theorem atomicWriteByte_ok (tid : ThreadId) (hbCur : HbClock)
    {b : Nat} (hb : b < 4) {e : AllocConcExtra} (hCell : FutexCellOk e) :
    ∃ e', writeByteStep tid hbCur b (e, false) = .ok (e', false) ∧
      e'.allocId = e.allocId ∧ e'.atomicPools = e.atomicPools ∧
      e'.moHighWater = e.moHighWater ∧ FutexCellOk e' := by
  have hc := hCell b hb
  have hnw : (getCellClock e b).naWrite = (0, 0) := hc.1
  have hnr : (getCellClock e b).naRead = [] := hc.2.1
  have hple : hbPairLe (getCellClock e b).naWrite hbCur = true := by
    rw [hnw]; rfl
  have hrle : hbLe (getCellClock e b).naRead hbCur = true := by
    rw [hnr]; rfl
  cases hao : (getCellClock e b).atomicOps with
  | none =>
    let selfVec := hbSet [] tid (hbGet hbCur tid)
    let freshAo : AtomicOpsMeta :=
      { readVec := selfVec, writeVec := selfVec, byteSize := some 4,
        wordBase := 0 }
    refine ⟨setCellClock e b
      { getCellClock e b with atomicOps := some freshAo },
      ?_, rfl, rfl, rfl, ?_⟩
    · unfold writeByteStep
      dsimp only
      rw [hple, hrle, hao]
      rfl
    · rw [cell_with_ao_eq hnw hnr]
      exact setCellClock_preserves_futexCell (b0 := b) (ao := freshAo)
        hCell rfl rfl
  | some ao =>
    have ⟨hsz, hbase⟩ := hc.2.2 ao hao
    have hsame : sameAtomicFrame ao 0 4 = true := by
      unfold sameAtomicFrame
      rw [hsz, hbase]
      rfl
    let ao' : AtomicOpsMeta :=
      { ao with
        readVec := hbSet ao.readVec tid (hbGet hbCur tid),
        writeVec := hbSet ao.writeVec tid (hbGet hbCur tid) }
    refine ⟨setCellClock e b { getCellClock e b with atomicOps := some ao' },
      ?_, rfl, rfl, rfl, ?_⟩
    · unfold writeByteStep
      dsimp only
      rw [hple, hrle, hao]
      dsimp only
      rw [hsame]
      rfl
    · rw [cell_with_ao_eq hnw hnr]
      exact setCellClock_preserves_futexCell (b0 := b) (ao := ao')
        hCell hsz hbase

private theorem applyAtomicReadRange_futex_ok (tid : ThreadId)
    (hbCur : HbClock) {e2 : AllocConcExtra} (hCell : FutexCellOk e2) :
    ∃ ex1,
      applyAtomicReadRange tid hbCur 0 4 e2 = .ok (ex1, false) ∧
      ex1.allocId = e2.allocId ∧ ex1.atomicPools = e2.atomicPools ∧
      ex1.moHighWater = e2.moHighWater ∧ FutexCellOk ex1 := by
  let ⟨e1, hs0, hi0, hp0, hw0, hc0⟩ :=
    atomicReadByte_ok tid hbCur (b := 0) (by decide) hCell
  let ⟨e2', hs1, hi1, hp1, hw1, hc1⟩ :=
    atomicReadByte_ok tid hbCur (b := 1) (by decide) hc0
  let ⟨e3, hs2, hi2, hp2, hw2, hc2⟩ :=
    atomicReadByte_ok tid hbCur (b := 2) (by decide) hc1
  let ⟨e4, hs3, hi3, hp3, hw3, hc3⟩ :=
    atomicReadByte_ok tid hbCur (b := 3) (by decide) hc2
  refine ⟨e4, ?_, hi3.trans (hi2.trans (hi1.trans hi0)),
    hp3.trans (hp2.trans (hp1.trans hp0)),
    hw3.trans (hw2.trans (hw1.trans hw0)), hc3⟩
  change natLoop (readByteStep tid hbCur) 0 4 (e2, false) = .ok (e4, false)
  dsimp only [natLoop]; rw [hs0]
  dsimp only [natLoop]; rw [hs1]
  dsimp only [natLoop]; rw [hs2]
  dsimp only [natLoop]; rw [hs3]

private theorem applyAtomicWriteRange_futex_ok (tid : ThreadId)
    (hbCur : HbClock) {e2 : AllocConcExtra} (hCell : FutexCellOk e2) :
    ∃ ex1,
      applyAtomicWriteRange tid true hbCur 0 4 e2 = .ok (ex1, false) ∧
      ex1.allocId = e2.allocId ∧ ex1.atomicPools = e2.atomicPools ∧
      ex1.moHighWater = e2.moHighWater ∧ FutexCellOk ex1 := by
  let ⟨e1, hs0, hi0, hp0, hw0, hc0⟩ :=
    atomicWriteByte_ok tid hbCur (b := 0) (by decide) hCell
  let ⟨e2', hs1, hi1, hp1, hw1, hc1⟩ :=
    atomicWriteByte_ok tid hbCur (b := 1) (by decide) hc0
  let ⟨e3, hs2, hi2, hp2, hw2, hc2⟩ :=
    atomicWriteByte_ok tid hbCur (b := 2) (by decide) hc1
  let ⟨e4, hs3, hi3, hp3, hw3, hc3⟩ :=
    atomicWriteByte_ok tid hbCur (b := 3) (by decide) hc2
  refine ⟨e4, ?_, hi3.trans (hi2.trans (hi1.trans hi0)),
    hp3.trans (hp2.trans (hp1.trans hp0)),
    hw3.trans (hw2.trans (hw1.trans hw0)), hc3⟩
  change natLoop (writeByteStep tid hbCur) 0 4 (e2, false) = .ok (e4, false)
  dsimp only [natLoop]; rw [hs0]
  dsimp only [natLoop]; rw [hs1]
  dsimp only [natLoop]; rw [hs2]
  dsimp only [natLoop]; rw [hs3]

private theorem bumpHighWaterRange_id (ex : AllocConcExtra) (off sz : Nat)
    (ts : DenseTime) :
    (bumpHighWaterRange ex off sz ts).allocId = ex.allocId ∧
    (bumpHighWaterRange ex off sz ts).atomicPools = ex.atomicPools ∧
    (bumpHighWaterRange ex off sz ts).initCell = ex.initCell ∧
    (bumpHighWaterRange ex off sz ts).cellClocks = ex.cellClocks := by
  induction sz generalizing ex off with
  | zero => exact ⟨rfl, rfl, rfl, rfl⟩
  | succ n ih =>
    unfold bumpHighWaterRange
    exact ih (bumpHighWaterByte ex off ts) (off + 1)

private theorem futexCell_of_same_clocks {e1 e2 : AllocConcExtra}
    (hi : e1.initCell = e2.initCell) (hc : e1.cellClocks = e2.cellClocks)
    (hOk : FutexCellOk e2) : FutexCellOk e1 := by
  intro b hb
  have hget : getCellClock e1 b = getCellClock e2 b := by
    unfold getCellClock
    rw [hi, hc]
  rw [hget]
  exact hOk b hb

private theorem findPool_eq_of_pools {e1 e2 : AllocConcExtra}
    (hp : e1.atomicPools = e2.atomicPools) :
    findPool e1 0 4 = findPool e2 0 4 := by
  unfold findPool
  rw [hp]

private theorem maxHighWater_eq_of_hw {e1 e2 : AllocConcExtra}
    (hw : e1.moHighWater = e2.moHighWater) :
    ∀ off sz, maxHighWaterRange e1 off sz = maxHighWaterRange e2 off sz
  | _, 0 => rfl
  | off, n + 1 => by
    unfold maxHighWaterRange getHighWater
    rw [hw]
    exact congrArg (DenseTime.max _) (maxHighWater_eq_of_hw hw (off + 1) n)

private theorem findPool_setPool_same (ex : AllocConcExtra)
    (p : AtomicPoolEntry) (ho : p.off = 0) (hs : p.size = 4) :
    findPool (setPool ex p) 0 4 = some p := by
  unfold findPool setPool List.find?
  rw [ho, hs]
  rfl

private theorem list_find?_pred {α : Type} {p : α → Bool} :
    ∀ {xs : List α} {x : α}, xs.find? p = some x → p x = true
  | [], _, h => nomatch h
  | a :: rest, x, h => by
    dsimp only [List.find?] at h
    cases hp : p a with
    | true =>
      rw [hp] at h
      have heq := Option.some.inj h
      rw [← heq]
      exact hp
    | false =>
      rw [hp] at h
      exact list_find?_pred h

private theorem ensureSeededPool_futex (a2 : Allocation)
    {e2 ex1 : AllocConcExtra}
    (hp : ex1.atomicPools = e2.atomicPools)
    (hw : ex1.moHighWater = e2.moHighWater)
    (hCell : FutexCellOk ex1) :
    let res := ensureSeededPool a2 ex1 0 4
    res.2 = (ensureSeededPool a2 e2 0 4).2 ∧
    res.2.off = 0 ∧ res.2.size = 4 ∧
    res.1.allocId = ex1.allocId ∧
    FutexCellOk res.1 ∧
    findPool res.1 0 4 = some res.2 := by
  dsimp only
  unfold ensureSeededPool
  rw [findPool_eq_of_pools hp]
  cases hf : findPool e2 0 4 with
  | some pool =>
    have hpool : pool.off = 0 ∧ pool.size = 4 := by
      unfold findPool at hf
      have hpred := list_find?_pred hf
      cases ho : Nat.beq pool.off 0 with
      | false => rw [ho] at hpred; nomatch hpred
      | true =>
        rw [ho] at hpred
        exact ⟨nat_beq_eq_ _ _ ho, nat_beq_eq_ _ _ hpred⟩
    refine ⟨rfl, hpool.1, hpool.2, rfl, hCell, ?_⟩
    rw [findPool_eq_of_pools hp, hf]
  | none =>
    rw [maxHighWater_eq_of_hw hw 0 4]
    let hwVal := maxHighWaterRange e2 0 4
    let seedMsg : AtomicMsgInterval :=
      { fromTs := hwVal, toTs := DenseTime.stepRight hwVal,
        bytes := (a2.bytes.drop 0).take 4,
        relMoView := [], relHbClock := [], sRel := [] }
    let seedPool : AtomicPoolEntry :=
      { off := 0, size := 4, msgs := [seedMsg] }
    have hb := bumpHighWaterRange_id
      (setPool ex1 seedPool) 0 4 (DenseTime.stepRight hwVal)
    refine ⟨rfl, rfl, rfl, hb.1,
      futexCell_of_same_clocks hb.2.2.1 hb.2.2.2 hCell, ?_⟩
    rw [findPool_eq_of_pools hb.2.1]
    exact findPool_setPool_same ex1 seedPool rfl rfl

private theorem effMsgs_of_findPool (a2 : Allocation) {e : AllocConcExtra}
    {p : AtomicPoolEntry} (hf : findPool e 0 4 = some p) :
    effMsgs a2 e = p.msgs := by
  unfold effMsgs ensureSeededPool
  rw [hf]

private theorem appendAtomicMsg_futex {m : MemoryState} {a1 a2 : Allocation}
    {ex2 : AllocConcExtra} {pool : AtomicPoolEntry}
    {newMsg : AtomicMsgInterval} {w : LockWord}
    (hm : m.allocations = [a1, a2]) (h1 : PayloadAllocOk a1)
    (h2 : FutexAllocOk a2) (hpo : pool.off = 0) (hps : pool.size = 4)
    (hCell : FutexCellOk ex2) (hbw : newMsg.bytes = w.bytes) :
    let res := appendAtomicMsg 2 0 4 newMsg m ex2 pool
    (∃ a2', res.1.allocations = [a1, a2'] ∧ FutexAllocOk a2') ∧
    res.2.allocId = ex2.allocId ∧
    FutexCellOk res.2 ∧
    findPool res.2 0 4 = some { pool with msgs := pool.msgs ++ [newMsg] } := by
  dsimp only [appendAtomicMsg]
  have hb := bumpHighWaterRange_id
    (setPool ex2 { pool with msgs := pool.msgs ++ [newMsg] }) 0 4 newMsg.toTs
  refine ⟨?_, hb.1, futexCell_of_same_clocks hb.2.2.1 hb.2.2.2 hCell, ?_⟩
  · cases DenseTime.lt (maxPoolToTs pool.msgs) newMsg.toTs with
    | true =>
      rw [ite_bool_t rfl, hbw]
      exact ⟨{ a2 with bytes := w.bytes }, updateAllocBytes_a2 hm h1 h2,
        ⟨h2.1, h2.2.1, h2.2.2.1, h2.2.2.2.1, lockWord_bytes_len w⟩⟩
    | false =>
      rw [ite_bool_f rfl]
      exact ⟨a2, hm, h2⟩
  · rw [findPool_eq_of_pools hb.2.1]
    exact findPool_setPool_same ex2 _ hpo hps

private theorem evalArgs_cas {locs : List LocalSlot} {mem : MemoryState}
    (hL : LocalsShape locs) :
    evalArgOperandsV2 futexBody.locals locs mem
        [.copy ⟨1, []⟩, wordOp 0, wordOp 1, ordAcquire, ordRelaxed] =
      .ok ([(.ref .shared (.atomic wordTy), ptrTo 2),
            (wordTy, LockWord.unlocked.val),
            (wordTy, LockWord.locked.val),
            (.enum ordTy, .enumVal ordTy 2),
            (.enum ordTy, .enumVal ordTy 0)],
        locs, mem) := by
  let ⟨o4, o5, o6, o7, o8, o9, o10, o11, heq⟩ := hL
  subst heq
  rfl

private theorem evalArgs_load {locs : List LocalSlot} {mem : MemoryState}
    (hL : LocalsShape locs) :
    evalArgOperandsV2 futexBody.locals locs mem
        [.copy ⟨1, []⟩, ordRelaxed] =
      .ok ([(.ref .shared (.atomic wordTy), ptrTo 2),
            (.enum ordTy, .enumVal ordTy 0)],
        locs, mem) := by
  let ⟨o4, o5, o6, o7, o8, o9, o10, o11, heq⟩ := hL
  subst heq
  rfl

private theorem evalArgs_swap2 {locs : List LocalSlot} {mem : MemoryState}
    (hL : LocalsShape locs) :
    evalArgOperandsV2 futexBody.locals locs mem
        [.copy ⟨1, []⟩, wordOp 2, ordAcquire] =
      .ok ([(.ref .shared (.atomic wordTy), ptrTo 2),
            (wordTy, LockWord.contended.val),
            (.enum ordTy, .enumVal ordTy 2)],
        locs, mem) := by
  let ⟨o4, o5, o6, o7, o8, o9, o10, o11, heq⟩ := hL
  subst heq
  rfl

private theorem evalArgs_swap0 {locs : List LocalSlot} {mem : MemoryState}
    (hL : LocalsShape locs) :
    evalArgOperandsV2 futexBody.locals locs mem
        [.copy ⟨1, []⟩, wordOp 0, ordRelease] =
      .ok ([(.ref .shared (.atomic wordTy), ptrTo 2),
            (wordTy, LockWord.unlocked.val),
            (.enum ordTy, .enumVal ordTy 1)],
        locs, mem) := by
  let ⟨o4, o5, o6, o7, o8, o9, o10, o11, heq⟩ := hL
  subst heq
  rfl

private theorem evalArgs_wait {locs : List LocalSlot} {mem : MemoryState}
    (hL : LocalsShape locs) :
    evalArgOperandsV2 futexBody.locals locs mem
        [.copy ⟨1, []⟩, wordOp 2, .copy ⟨3, []⟩] =
      .ok ([(.ref .shared (.atomic wordTy), ptrTo 2),
            (wordTy, LockWord.contended.val),
            (timeoutTy, .optionVal none)],
        locs, mem) := by
  let ⟨o4, o5, o6, o7, o8, o9, o10, o11, heq⟩ := hL
  subst heq
  rfl

private theorem evalArgs_wake {locs : List LocalSlot} {mem : MemoryState}
    (hL : LocalsShape locs) :
    evalArgOperandsV2 futexBody.locals locs mem [.copy ⟨1, []⟩] =
      .ok ([(.ref .shared (.atomic wordTy), ptrTo 2)], locs, mem) := by
  let ⟨o4, o5, o6, o7, o8, o9, o10, o11, heq⟩ := hL
  subst heq
  rfl

private theorem evalArgs_cellGet {locs : List LocalSlot} {mem : MemoryState}
    (hL : LocalsShape locs) :
    evalArgOperandsV2 futexBody.locals locs mem [.copy ⟨2, []⟩] =
      .ok ([(.ref .shared (.unsafeCell payloadTy), ptrTo 1)], locs, mem) := by
  let ⟨o4, o5, o6, o7, o8, o9, o10, o11, heq⟩ := hL
  subst heq
  rfl

private theorem accs_copy_atom {locs : List LocalSlot} {mem : MemoryState}
    (hL : LocalsShape locs) :
    operandReadAccesses mutexLocals locs mem (.copy ⟨1, []⟩) = [] := by
  let ⟨o4, o5, o6, o7, o8, o9, o10, o11, heq⟩ := hL
  subst heq
  rfl

private theorem accs_copy_cell {locs : List LocalSlot} {mem : MemoryState}
    (hL : LocalsShape locs) :
    operandReadAccesses mutexLocals locs mem (.copy ⟨2, []⟩) = [] := by
  let ⟨o4, o5, o6, o7, o8, o9, o10, o11, heq⟩ := hL
  subst heq
  rfl

private theorem accs_copy_timeout {locs : List LocalSlot} {mem : MemoryState}
    (hL : LocalsShape locs) :
    operandReadAccesses mutexLocals locs mem (.copy ⟨3, []⟩) = [] := by
  let ⟨o4, o5, o6, o7, o8, o9, o10, o11, heq⟩ := hL
  subst heq
  rfl

private theorem dealloc_locsShape {locs : List LocalSlot} {mem : MemoryState}
    (hL : LocalsShape locs) :
    deallocateFrameAccesses mem locs = [] := by
  let ⟨o4, o5, o6, o7, o8, o9, o10, o11, heq⟩ := hL
  subst heq
  rfl

private theorem scAnyFenced_two {t0 t1 : ConcThreadState}
    (h0 : t0.scFenced = false) (h1 : t1.scFenced = false) :
    scAnyFenced [t0, t1] = false := by
  simp only [scAnyFenced, List.any, h0, h1]
  rfl

private theorem listGet?_two_lt2 {α : Type} {t0 t1 x : α} {tid : Nat}
    (h : listGet? [t0, t1] tid = some x) : tid < 2 := by
  cases tid with
  | zero => decide
  | succ k =>
    cases k with
    | zero => decide
    | succ _ => nomatch h

/-! ## 4. Invariant-Preservation Templates and Per-Block Step Lemmas -/

/-- Pointwise update of the thread-phase map at `tid`. -/
@[expose] def updPh (ph : ThreadId → ThreadPhase) (tid : ThreadId)
    (p : ThreadPhase) : ThreadId → ThreadPhase :=
  fun i => if Nat.beq i tid then p else ph i

private theorem updPh_same (ph : ThreadId → ThreadPhase) (tid : ThreadId)
    (p : ThreadPhase) : updPh ph tid p tid = p := by
  unfold updPh
  rw [nat_beq_refl_ tid]
  rfl

private theorem updPh_ne (ph : ThreadId → ThreadPhase) {tid i : ThreadId}
    (p : ThreadPhase) (hne : i ≠ tid) : updPh ph tid p i = ph i := by
  unfold updPh
  rw [nat_beq_ne_ i tid hne]
  rfl

private theorem listGet?_listSet_cases {α : Type} {xs : List α}
    {tid j : Nat} {old v y : α}
    (htid : listGet? xs tid = some old)
    (hj : listGet? (listSet xs tid v) j = some y) :
    (j = tid ∧ y = v) ∨ (j ≠ tid ∧ listGet? xs j = some y) := by
  cases heq : Nat.beq j tid with
  | true =>
    have ej := nat_beq_eq_ _ _ heq
    subst ej
    rw [listGet?_listSet_same htid] at hj
    exact Or.inl ⟨rfl, (Option.some.inj hj).symm⟩
  | false =>
    have hne : j ≠ tid := fun e => by
      rw [e, nat_beq_refl_] at heq
      nomatch heq
    rw [listGet?_listSet_ne (fun e => hne e.symm)] at hj
    exact Or.inr ⟨hne, hj⟩

private theorem listSet_two_exists {α : Type} (t0 t1 v : α) (tid : Nat) :
    ∃ t0' t1', listSet [t0, t1] tid v = [t0', t1'] := by
  cases tid with
  | zero => exact ⟨v, t1, rfl⟩
  | succ k =>
    cases k with
    | zero => exact ⟨t0, v, rfl⟩
    | succ _ => exact ⟨t0, t1, rfl⟩

private theorem inv_scAnyFenced {s : ConcurrentState} {a1 a2 : Allocation}
    {e1 e2 : AllocConcExtra} {t0 t1 : ConcThreadState}
    {ph : ThreadId → ThreadPhase} {initMsgs : List AtomicMsgInterval}
    {topMsg : AtomicMsgInterval} {topWord : LockWord}
    (h : FutexStateInv s a1 a2 e1 e2 t0 t1 ph initMsgs topMsg topWord) :
    scAnyFenced s.threads = false := by
  have h0 : listGet? s.threads 0 = some t0 := by rw [h.hThreads]; rfl
  have h1 : listGet? s.threads 1 = some t1 := by rw [h.hThreads]; rfl
  rw [h.hThreads]
  exact scAnyFenced_two (h.hThInv 0 t0 h0).1.2.1 (h.hThInv 1 t1 h1).1.2.1

/-- Template A: pure local/control-flow transition preserving memory,
extras, pool, futex table, holder ownership, and wake obligation. -/
private theorem pres_local_step {s : ConcurrentState} {a1 a2 : Allocation}
    {e1 e2 : AllocConcExtra} {t0 t1 : ConcThreadState}
    {ph : ThreadId → ThreadPhase} {initMsgs : List AtomicMsgInterval}
    {topMsg : AtomicMsgInterval} {topWord : LockWord}
    {tid : ThreadId} {th th' : ConcThreadState} {newPh : ThreadPhase}
    (h : FutexStateInv s a1 a2 e1 e2 t0 t1 ph initMsgs topMsg topWord)
    (hth : listGet? s.threads tid = some th)
    (hTh' : ThreadInv tid newPh th')
    (hMo : th'.moCur = th.moCur)
    (hHb : th'.hbClocks.hbCur = hbTick th.hbClocks.hbCur tid)
    (hHold : newPh.isHolder = (ph tid).isHolder)
    (hNW0 : ph tid ≠ .waiting) (hNW1 : newPh ≠ .waiting)
    (hWk : (ph tid = .at9 .contended ∨ ph tid = .at10) →
      (newPh = .at9 .contended ∨ newPh = .at10)) :
    FutexInv { s with
      concExtras := syncExtrasWithMem s.mem s.concExtras
      threads := listSet s.threads tid th' } := by
  let ⟨t0', t1', hTs'⟩ := listSet_two_exists t0 t1 th' tid
  have hThreads' : listSet s.threads tid th' = [t0', t1'] := by
    rw [h.hThreads]; exact hTs'
  have hSync : syncExtrasWithMem s.mem s.concExtras = [e1, e2] := by
    rw [h.hExtras]
    exact syncExtras_two_eq h.hMem h.hA1.1 h.hA2.1 h.hE1Id h.hE2Id
  have hPhHold : ∀ i, (updPh ph tid newPh i).isHolder = (ph i).isHolder := by
    intro i
    cases heq : Nat.beq i tid with
    | true =>
      have ei := nat_beq_eq_ _ _ heq
      subst ei
      rw [updPh_same, hHold]
    | false =>
      have hne : i ≠ tid := ne_of_beq_false heq
      rw [updPh_ne _ _ hne]
  have hPhWait : ∀ i,
      updPh ph tid newPh i = .waiting ↔ ph i = .waiting := by
    intro i
    cases heq : Nat.beq i tid with
    | true =>
      have ei := nat_beq_eq_ _ _ heq
      subst ei
      rw [updPh_same]
      exact ⟨fun h1 => False.elim (hNW1 h1), fun h0 => False.elim (hNW0 h0)⟩
    | false =>
      have hne : i ≠ tid := ne_of_beq_false heq
      rw [updPh_ne _ _ hne]
  refine ⟨a1, a2, e1, e2, t0', t1', updPh ph tid newPh, initMsgs, topMsg,
    topWord, {
      hCallerMem := h.hCallerMem
      hSc := h.hSc
      hMem := h.hMem
      hA1 := h.hA1
      hA2 := h.hA2
      hExtras := hSync
      hE1Id := h.hE1Id
      hE2Id := h.hE2Id
      hE2Cell := h.hE2Cell
      hSeed := h.hSeed
      hMsgs := h.hMsgs
      hTopBytes := h.hTopBytes
      hConn := h.hConn
      hMsgProps := h.hMsgProps
      hThreads := hThreads'
      hThInv := fun j thj hgj => by
        cases listGet?_listSet_cases hth hgj with
        | inl he =>
          have ⟨ej, ey⟩ := he
          subst ey
          rw [ej, updPh_same, hMo]
          exact ⟨hTh', (h.hThInv tid th hth).2⟩
        | inr hne =>
          rw [updPh_ne _ _ hne.1]
          exact h.hThInv j thj hne.2
      hSlotUb := h.hSlotUb
      hMutex := fun i j hi hj h1 h2 => by
        rw [hPhHold] at h1 h2
        exact h.hMutex i j hi hj h1 h2
      hTopUnlocked := ⟨(fun hw i hi => by
          rw [hPhHold]; exact h.hTopUnlocked.1 hw i hi),
        (fun hall => h.hTopUnlocked.2 (fun i hi => by
          rw [← hPhHold i]; exact hall i hi))⟩
      hPayload := fun b hb => by
        have hp := h.hPayload b hb
        refine ⟨hp.1, hp.2.1, (fun j thj hgj hhj => ?_), hp.2.2.2⟩
        rw [hPhHold] at hhj
        cases listGet?_listSet_cases hth hgj with
        | inl he =>
          have ⟨ej, ey⟩ := he
          subst ey
          rw [ej] at hhj
          rw [hHb]
          exact hbPairLe_hbTick (hp.2.2.1 tid th hth hhj)
        | inr hne => exact hp.2.2.1 j thj hne.2 hhj
      hContended := fun m hm hmb => by
        cases h.hContended m hm hmb with
        | inl h1 => exact Or.inl h1
        | inr hrest =>
          cases hrest with
          | inl h2 => exact Or.inr (Or.inl h2)
          | inr h3 =>
            let ⟨i, thi, hgi, hpi, hlt⟩ := h3
            cases heq : Nat.beq i tid with
            | true =>
              have ei := nat_beq_eq_ _ _ heq
              rw [ei] at hgi hpi
              rw [hth] at hgi
              have eth := Option.some.inj hgi
              subst eth
              refine Or.inr (Or.inr ⟨tid, th', listGet?_listSet_same hth,
                ?_, ?_⟩)
              · rw [updPh_same]; exact hWk hpi
              · rw [hMo]; exact hlt
            | false =>
              have hne : i ≠ tid := fun e => by
                rw [e, nat_beq_refl_] at heq; nomatch heq
              refine Or.inr (Or.inr ⟨i, thi, ?_, ?_, hlt⟩)
              · rw [listGet?_listSet_ne (fun e => hne e.symm)]; exact hgi
              · rw [updPh_ne _ _ hne]; exact hpi
      hWaiterCov := fun w hw hww => by
        have hw0 : ph w = .waiting := (hPhWait w).1 hww
        let ⟨o, ho, hne, hcov⟩ := h.hWaiterCov w hw hw0
        refine ⟨o, ho, hne, ?_⟩
        cases hcov with
        | inl hhd =>
          rw [hPhHold]
          exact Or.inl hhd
        | inr hwk =>
          cases heq : Nat.beq o tid with
          | true =>
            have eo := nat_beq_eq_ _ _ heq
            rw [eo, updPh_same]
            rw [eo] at hwk
            cases hWk hwk with
            | inl h9 => exact Or.inr (Or.inl h9)
            | inr h10 => exact Or.inr (Or.inr h10)
          | false =>
            have hneo : o ≠ tid := fun e => by
              rw [e, nat_beq_refl_] at heq; nomatch heq
            rw [updPh_ne _ _ hneo]
            exact Or.inr hwk
      hWaiters := by
        cases h.hWaiters with
        | inl hnone =>
          exact Or.inl ⟨(fun i hi hwi => hnone.1 i hi ((hPhWait i).1 hwi)),
            hnone.2⟩
        | inr hsome =>
          let ⟨w, hw, hww, hoth, hws⟩ := hsome
          exact Or.inr ⟨w, hw, (hPhWait w).2 hww,
            (fun j hj hne hwj => hoth j hj hne ((hPhWait j).1 hwj)), hws⟩
    }⟩

/-- Template B: non-atomic payload write at `bb8, 0` by the unique holder. -/
private theorem pres_payload_write {s : ConcurrentState} {a1 a2 : Allocation}
    {e1 e2 e1' : AllocConcExtra} {t0 t1 : ConcThreadState}
    {ph : ThreadId → ThreadPhase} {initMsgs : List AtomicMsgInterval}
    {topMsg : AtomicMsgInterval} {topWord : LockWord}
    {tid : ThreadId} {th th' : ConcThreadState}
    (h : FutexStateInv s a1 a2 e1 e2 t0 t1 ph initMsgs topMsg topWord)
    (hth : listGet? s.threads tid = some th)
    (hPh : ph tid = .at8_0)
    (hE1'Id : e1'.allocId = 1)
    (hE1'Cells : ∀ b, 0 ≤ b → b < 8 →
      getCellClock e1' b =
        { naWrite := (tid, hbGet th.hbClocks.hbCur tid)
          naRead := [], atomicOps := none })
    (hTh' : ThreadInv tid .at8_1 th')
    (hMo : th'.moCur = th.moCur)
    (hHb : th'.hbClocks.hbCur = hbTick th.hbClocks.hbCur tid) :
    FutexInv { s with
      mem := { s.mem with allocations :=
        [{ a1 with bytes := payload7Bytes }, a2] }
      concExtras := syncExtrasWithMem
        { s.mem with allocations := [{ a1 with bytes := payload7Bytes }, a2] }
        (setExtra s.concExtras e1')
      threads := listSet s.threads tid th' } := by
  let a1' : Allocation := { a1 with bytes := payload7Bytes }
  have hA1' : PayloadAllocOk a1' :=
    ⟨h.hA1.1, h.hA1.2.1, h.hA1.2.2.1, h.hA1.2.2.2.1, rfl⟩
  let ⟨t0', t1', hTs'⟩ := listSet_two_exists t0 t1 th' tid
  have hThreads' : listSet s.threads tid th' = [t0', t1'] := by
    rw [h.hThreads]; exact hTs'
  have hSync : syncExtrasWithMem { s.mem with allocations := [a1', a2] }
      (setExtra s.concExtras e1') = [e1', e2] := by
    rw [h.hExtras]
    exact syncExtras_set1 rfl hA1'.1 h.hA2.1 h.hE1Id hE1'Id h.hE2Id
  have hTidLt : tid < 2 := by
    rw [h.hThreads] at hth
    exact listGet?_two_lt2 hth
  have hTidHold : (ph tid).isHolder = true := by rw [hPh]; rfl
  have hPhHold : ∀ i, (updPh ph tid .at8_1 i).isHolder = (ph i).isHolder := by
    intro i
    cases heq : Nat.beq i tid with
    | true =>
      have ei := nat_beq_eq_ _ _ heq
      subst ei
      rw [updPh_same, hPh]; rfl
    | false =>
      have hne : i ≠ tid := ne_of_beq_false heq
      rw [updPh_ne _ _ hne]
  have hPhWait : ∀ i,
      updPh ph tid .at8_1 i = .waiting ↔ ph i = .waiting := by
    intro i
    cases heq : Nat.beq i tid with
    | true =>
      have ei := nat_beq_eq_ _ _ heq
      rw [ei, updPh_same, hPh]
      exact ⟨(fun hx => nomatch hx), (fun hx => nomatch hx)⟩
    | false =>
      have hne : i ≠ tid := ne_of_beq_false heq
      rw [updPh_ne _ _ hne]
  refine ⟨a1', a2, e1', e2, t0', t1', updPh ph tid .at8_1, initMsgs, topMsg,
    topWord, {
      hCallerMem := h.hCallerMem
      hSc := h.hSc
      hMem := rfl
      hA1 := hA1'
      hA2 := h.hA2
      hExtras := hSync
      hE1Id := hE1'Id
      hE2Id := h.hE2Id
      hE2Cell := h.hE2Cell
      hSeed := h.hSeed
      hMsgs := h.hMsgs
      hTopBytes := h.hTopBytes
      hConn := h.hConn
      hMsgProps := h.hMsgProps
      hThreads := hThreads'
      hThInv := fun j thj hgj => by
        cases listGet?_listSet_cases hth hgj with
        | inl he =>
          have ⟨ej, ey⟩ := he
          subst ey
          rw [ej, updPh_same, hMo]
          exact ⟨hTh', (h.hThInv tid th hth).2⟩
        | inr hne =>
          rw [updPh_ne _ _ hne.1]
          exact h.hThInv j thj hne.2
      hSlotUb := h.hSlotUb
      hMutex := fun i j hi hj h1 h2 => by
        rw [hPhHold] at h1 h2
        exact h.hMutex i j hi hj h1 h2
      hTopUnlocked := ⟨(fun hw i hi => by
          rw [hPhHold]; exact h.hTopUnlocked.1 hw i hi),
        (fun hall => h.hTopUnlocked.2 (fun i hi => by
          rw [← hPhHold i]; exact hall i hi))⟩
      hPayload := fun b hb => by
        have hcell := hE1'Cells b (Nat.zero_le b) hb
        rw [hcell]
        refine ⟨rfl, rfl, (fun j thj hgj hhj => ?_), (fun hun => ?_)⟩
        · rw [hPhHold] at hhj
          cases listGet?_listSet_cases hth hgj with
          | inl he =>
            have ⟨ej, ey⟩ := he
            subst ej; subst ey
            unfold hbPairLe
            rw [hHb, hbGet_hbTick_same]
            exact nat_ble_succ_ _
          | inr hne =>
            have hjLt : j < 2 := by
              rw [h.hThreads] at hne
              exact listGet?_two_lt2 hne.2
            exact False.elim (hne.1 (h.hMutex j tid hjLt hTidLt hhj hTidHold))
        · have hf := h.hTopUnlocked.1 hun tid hTidLt
          rw [hTidHold] at hf
          nomatch hf
      hContended := fun m hm hmb => by
        cases h.hContended m hm hmb with
        | inl h1 => exact Or.inl h1
        | inr hrest =>
          cases hrest with
          | inl h2 => exact Or.inr (Or.inl h2)
          | inr h3 =>
            let ⟨i, thi, hgi, hpi, hlt⟩ := h3
            have hne : i ≠ tid := fun e => by
              rw [e, hPh] at hpi
              cases hpi with
              | inl h9 => nomatch h9
              | inr h10 => nomatch h10
            refine Or.inr (Or.inr ⟨i, thi, ?_, ?_, hlt⟩)
            · rw [listGet?_listSet_ne (fun e => hne e.symm)]; exact hgi
            · rw [updPh_ne _ _ hne]; exact hpi
      hWaiterCov := fun w hw hww => by
        have hw0 : ph w = .waiting := (hPhWait w).1 hww
        let ⟨o, ho, hne, hcov⟩ := h.hWaiterCov w hw hw0
        refine ⟨o, ho, hne, ?_⟩
        cases hcov with
        | inl hhd => rw [hPhHold]; exact Or.inl hhd
        | inr hwk =>
          have hneo : o ≠ tid := fun e => by
            rw [e, hPh] at hwk
            cases hwk with
            | inl h9 => nomatch h9
            | inr h10 => nomatch h10
          rw [updPh_ne _ _ hneo]
          exact Or.inr hwk
      hWaiters := by
        cases h.hWaiters with
        | inl hnone =>
          exact Or.inl ⟨(fun i hi hwi => hnone.1 i hi ((hPhWait i).1 hwi)),
            hnone.2⟩
        | inr hsome =>
          let ⟨w, hw, hww, hoth, hws⟩ := hsome
          exact Or.inr ⟨w, hw, (hPhWait w).2 hww,
            (fun j hj hne hwj => hoth j hj hne ((hPhWait j).1 hwj)), hws⟩
    }⟩

/-- Template C1: read-only atomic step (`bb0` fail, `bb2` load, `bb6`
mismatch) updating `e2` without appending to the pool. -/
private theorem pres_load_active {s : ConcurrentState} {a1 a2 : Allocation}
    {e1 e2 e2' : AllocConcExtra} {pool : AtomicPoolEntry}
    {t0 t1 : ConcThreadState} {ph : ThreadId → ThreadPhase}
    {initMsgs : List AtomicMsgInterval} {topMsg : AtomicMsgInterval}
    {topWord : LockWord} {tid : ThreadId} {th th' : ConcThreadState}
    {newPh : ThreadPhase}
    (h : FutexStateInv s a1 a2 e1 e2 t0 t1 ph initMsgs topMsg topWord)
    (hth : listGet? s.threads tid = some th)
    (hE2'Id : e2'.allocId = 2) (hE2'Cell : FutexCellOk e2')
    (hE2'Pool : findPool e2' 0 4 = some pool)
    (hPoolMsgs : pool.msgs = initMsgs ++ [topMsg])
    (hTh' : ThreadInv tid newPh th')
    (hMo' : DenseLe (moViewGet th'.moCur futexAddr) topMsg.toTs)
    (hNH0 : (ph tid).isHolder = false) (hNH1 : newPh.isHolder = false)
    (hNW0 : ph tid ≠ .waiting) (hNW1 : newPh ≠ .waiting)
    (hNWk : ph tid ≠ .at9 .contended ∧ ph tid ≠ .at10) :
    FutexInv { s with
      concExtras := syncExtrasWithMem s.mem (setExtra s.concExtras e2')
      threads := listSet s.threads tid th' } := by
  let ⟨t0', t1', hTs'⟩ := listSet_two_exists t0 t1 th' tid
  have hThreads' : listSet s.threads tid th' = [t0', t1'] := by
    rw [h.hThreads]; exact hTs'
  have hSync : syncExtrasWithMem s.mem (setExtra s.concExtras e2') =
      [e1, e2'] := by
    rw [h.hExtras]
    exact syncExtras_set2 h.hMem h.hA1.1 h.hA2.1 h.hE1Id hE2'Id
  have hPhHold : ∀ i, (updPh ph tid newPh i).isHolder = (ph i).isHolder := by
    intro i
    cases heq : Nat.beq i tid with
    | true =>
      have ei := nat_beq_eq_ _ _ heq
      subst ei
      rw [updPh_same, hNH0, hNH1]
    | false =>
      have hne : i ≠ tid := ne_of_beq_false heq
      rw [updPh_ne _ _ hne]
  have hPhWait : ∀ i,
      updPh ph tid newPh i = .waiting ↔ ph i = .waiting := by
    intro i
    cases heq : Nat.beq i tid with
    | true =>
      have ei := nat_beq_eq_ _ _ heq
      subst ei
      rw [updPh_same]
      exact ⟨fun h1 => False.elim (hNW1 h1), fun h0 => False.elim (hNW0 h0)⟩
    | false =>
      have hne : i ≠ tid := ne_of_beq_false heq
      rw [updPh_ne _ _ hne]
  refine ⟨a1, a2, e1, e2', t0', t1', updPh ph tid newPh, initMsgs, topMsg,
    topWord, {
      hCallerMem := h.hCallerMem
      hSc := h.hSc
      hMem := h.hMem
      hA1 := h.hA1
      hA2 := h.hA2
      hExtras := hSync
      hE1Id := h.hE1Id
      hE2Id := hE2'Id
      hE2Cell := hE2'Cell
      hSeed := fun hnone => by rw [hE2'Pool] at hnone; nomatch hnone
      hMsgs := by rw [effMsgs_of_findPool a2 hE2'Pool, hPoolMsgs]
      hTopBytes := h.hTopBytes
      hConn := h.hConn
      hMsgProps := h.hMsgProps
      hThreads := hThreads'
      hThInv := fun j thj hgj => by
        cases listGet?_listSet_cases hth hgj with
        | inl he =>
          have ⟨ej, ey⟩ := he
          subst ej; subst ey
          rw [updPh_same]
          exact ⟨hTh', hMo'⟩
        | inr hne =>
          rw [updPh_ne _ _ hne.1]
          exact h.hThInv j thj hne.2
      hSlotUb := h.hSlotUb
      hMutex := fun i j hi hj h1 h2 => by
        rw [hPhHold] at h1 h2
        exact h.hMutex i j hi hj h1 h2
      hTopUnlocked := ⟨(fun hw i hi => by
          rw [hPhHold]; exact h.hTopUnlocked.1 hw i hi),
        (fun hall => h.hTopUnlocked.2 (fun i hi => by
          rw [← hPhHold i]; exact hall i hi))⟩
      hPayload := fun b hb => by
        have hp := h.hPayload b hb
        refine ⟨hp.1, hp.2.1, (fun j thj hgj hhj => ?_), hp.2.2.2⟩
        rw [hPhHold] at hhj
        cases listGet?_listSet_cases hth hgj with
        | inl he =>
          have ⟨ej, _⟩ := he
          subst ej
          rw [hNH0] at hhj
          nomatch hhj
        | inr hne => exact hp.2.2.1 j thj hne.2 hhj
      hContended := fun m hm hmb => by
        cases h.hContended m hm hmb with
        | inl h1 => exact Or.inl h1
        | inr hrest =>
          cases hrest with
          | inl h2 => exact Or.inr (Or.inl h2)
          | inr h3 =>
            let ⟨i, thi, hgi, hpi, hlt⟩ := h3
            have hne : i ≠ tid := fun e => by
              subst e
              cases hpi with
              | inl h9 => exact hNWk.1 h9
              | inr h10 => exact hNWk.2 h10
            refine Or.inr (Or.inr ⟨i, thi, ?_, ?_, hlt⟩)
            · rw [listGet?_listSet_ne (fun e => hne e.symm)]; exact hgi
            · rw [updPh_ne _ _ hne]; exact hpi
      hWaiterCov := fun w hw hww => by
        have hw0 : ph w = .waiting := (hPhWait w).1 hww
        let ⟨o, ho, hne, hcov⟩ := h.hWaiterCov w hw hw0
        refine ⟨o, ho, hne, ?_⟩
        cases hcov with
        | inl hhd => rw [hPhHold]; exact Or.inl hhd
        | inr hwk =>
          have hneo : o ≠ tid := fun e => by
            subst e
            cases hwk with
            | inl h9 => exact hNWk.1 h9
            | inr h10 => exact hNWk.2 h10
          rw [updPh_ne _ _ hneo]
          exact Or.inr hwk
      hWaiters := by
        cases h.hWaiters with
        | inl hnone =>
          exact Or.inl ⟨(fun i hi hwi => hnone.1 i hi ((hPhWait i).1 hwi)),
            hnone.2⟩
        | inr hsome =>
          let ⟨w, hw, hww, hoth, hws⟩ := hsome
          exact Or.inr ⟨w, hw, (hPhWait w).2 hww,
            (fun j hj hne hwj => hoth j hj hne ((hPhWait j).1 hwj)), hws⟩
    }⟩

/-- Template C2: `futex_wait` blocking at `bb6` after observing a `CONTENDED`
message at or above the futex slot's view. -/
private theorem pres_wait_block {s : ConcurrentState} {a1 a2 : Allocation}
    {e1 e2 e2' : AllocConcExtra} {pool : AtomicPoolEntry}
    {t0 t1 : ConcThreadState} {ph : ThreadId → ThreadPhase}
    {initMsgs : List AtomicMsgInterval} {topMsg msg : AtomicMsgInterval}
    {topWord : LockWord} {tid : ThreadId} {th th' : ConcThreadState}
    (h : FutexStateInv s a1 a2 e1 e2 t0 t1 ph initMsgs topMsg topWord)
    (hth : listGet? s.threads tid = some th)
    (hPh : ph tid = .at6)
    (hMsgMem : msg ∈ initMsgs ++ [topMsg])
    (hMsgCont : msg.bytes = LockWord.contended.bytes)
    (hSlotLe : DenseLe
      (moViewGet (getFutexSlot s.futexTable futexAddr).moView futexAddr)
      msg.toTs)
    (hE2'Id : e2'.allocId = 2) (hE2'Cell : FutexCellOk e2')
    (hE2'Pool : findPool e2' 0 4 = some pool)
    (hPoolMsgs : pool.msgs = initMsgs ++ [topMsg])
    (hTh' : ThreadInv tid .waiting th')
    (hMo' : DenseLe (moViewGet th'.moCur futexAddr) topMsg.toTs) :
    FutexInv { s with
      concExtras := syncExtrasWithMem s.mem (setExtra s.concExtras e2')
      threads := listSet s.threads tid th'
      futexTable := setFutexSlot s.futexTable futexAddr
        { getFutexSlot s.futexTable futexAddr with
          waiters := (getFutexSlot s.futexTable futexAddr).waiters ++
            [tid] } } := by
  let ⟨t0', t1', hTs'⟩ := listSet_two_exists t0 t1 th' tid
  have hThreads' : listSet s.threads tid th' = [t0', t1'] := by
    rw [h.hThreads]; exact hTs'
  have hSync : syncExtrasWithMem s.mem (setExtra s.concExtras e2') =
      [e1, e2'] := by
    rw [h.hExtras]
    exact syncExtras_set2 h.hMem h.hA1.1 h.hA2.1 h.hE1Id hE2'Id
  have hTidLt : tid < 2 := by
    rw [h.hThreads] at hth; exact listGet?_two_lt2 hth
  have hNoWait : ∀ i, i < 2 → ph i ≠ .waiting := by
    intro i hi hwi
    have hne : i ≠ tid := fun e => by rw [e, hPh] at hwi; nomatch hwi
    let ⟨o, ho, hneo, hcov⟩ := h.hWaiterCov i hi hwi
    have eo : o = tid := lt2_other_eq hi ho hTidLt hneo.symm hne
    subst eo
    rw [hPh] at hcov
    cases hcov with
    | inl h1 => nomatch h1.1
    | inr h2 =>
      cases h2 with
      | inl h9 => nomatch h9
      | inr h10 => nomatch h10
  have hWsEmpty : (getFutexSlot s.futexTable futexAddr).waiters = [] := by
    cases h.hWaiters with
    | inl hnone => exact hnone.2
    | inr hsome =>
      let ⟨w, hw, hww, _, _⟩ := hsome
      exact False.elim (hNoWait w hw hww)
  have hTidCov : ∃ o, o < 2 ∧ o ≠ tid ∧
      (((ph o).isHolder = true ∧ topWord = .contended) ∨
        ph o = .at9 .contended ∨ ph o = .at10) := by
    cases h.hContended msg hMsgMem hMsgCont with
    | inl hlt =>
      exact False.elim (denseLt_irrefl msg.toTs
        (denseLt_of_lt_of_le hlt hSlotLe))
    | inr hrest =>
      cases hrest with
      | inl htop =>
        have hnotUn : topWord ≠ .unlocked := fun e => by
          rw [htop] at e; nomatch e
        have h0or1 : (ph 0).isHolder = true ∨ (ph 1).isHolder = true := by
          cases h0 : (ph 0).isHolder with
          | true => exact Or.inl rfl
          | false =>
            cases h1 : (ph 1).isHolder with
            | true => exact Or.inr rfl
            | false =>
              refine False.elim (hnotUn (h.hTopUnlocked.2 (fun i hi => ?_)))
              cases lt2_cases i hi with
              | inl e0 => subst e0; exact h0
              | inr e1 => subst e1; exact h1
        cases h0or1 with
        | inl h0 =>
          have hne0 : (0 : Nat) ≠ tid := fun e => by
            rw [e, hPh] at h0; nomatch h0
          exact ⟨0, (by decide), hne0, Or.inl ⟨h0, htop⟩⟩
        | inr h1 =>
          have hne1 : (1 : Nat) ≠ tid := fun e => by
            rw [e, hPh] at h1; nomatch h1
          exact ⟨1, (by decide), hne1, Or.inl ⟨h1, htop⟩⟩
      | inr h3 =>
        let ⟨i, thi, hgi, hpi, _⟩ := h3
        have hiLt : i < 2 := by
          rw [h.hThreads] at hgi; exact listGet?_two_lt2 hgi
        have hne : i ≠ tid := fun e => by
          rw [e, hPh] at hpi
          cases hpi with
          | inl h9 => nomatch h9
          | inr h10 => nomatch h10
        exact ⟨i, hiLt, hne, Or.inr hpi⟩
  have hPhHold : ∀ i,
      (updPh ph tid .waiting i).isHolder = (ph i).isHolder := by
    intro i
    cases heq : Nat.beq i tid with
    | true =>
      have ei := nat_beq_eq_ _ _ heq
      subst ei
      rw [updPh_same, hPh]; rfl
    | false =>
      have hne : i ≠ tid := ne_of_beq_false heq
      rw [updPh_ne _ _ hne]
  refine ⟨a1, a2, e1, e2', t0', t1', updPh ph tid .waiting, initMsgs, topMsg,
    topWord, {
      hCallerMem := h.hCallerMem
      hSc := h.hSc
      hMem := h.hMem
      hA1 := h.hA1
      hA2 := h.hA2
      hExtras := hSync
      hE1Id := h.hE1Id
      hE2Id := hE2'Id
      hE2Cell := hE2'Cell
      hSeed := fun hnone => by rw [hE2'Pool] at hnone; nomatch hnone
      hMsgs := by rw [effMsgs_of_findPool a2 hE2'Pool, hPoolMsgs]
      hTopBytes := h.hTopBytes
      hConn := h.hConn
      hMsgProps := h.hMsgProps
      hThreads := hThreads'
      hThInv := fun j thj hgj => by
        cases listGet?_listSet_cases hth hgj with
        | inl he =>
          have ⟨ej, ey⟩ := he
          subst ej; subst ey
          rw [updPh_same]
          exact ⟨hTh', hMo'⟩
        | inr hne =>
          rw [updPh_ne _ _ hne.1]
          exact h.hThInv j thj hne.2
      hSlotUb := by
        rw [getFutexSlot_setFutexSlot_same]
        exact h.hSlotUb
      hMutex := fun i j hi hj h1 h2 => by
        rw [hPhHold] at h1 h2
        exact h.hMutex i j hi hj h1 h2
      hTopUnlocked := ⟨(fun hw i hi => by
          rw [hPhHold]; exact h.hTopUnlocked.1 hw i hi),
        (fun hall => h.hTopUnlocked.2 (fun i hi => by
          rw [← hPhHold i]; exact hall i hi))⟩
      hPayload := fun b hb => by
        have hp := h.hPayload b hb
        refine ⟨hp.1, hp.2.1, (fun j thj hgj hhj => ?_), hp.2.2.2⟩
        rw [hPhHold] at hhj
        cases listGet?_listSet_cases hth hgj with
        | inl he =>
          have ⟨ej, _⟩ := he
          subst ej
          rw [hPh] at hhj
          nomatch hhj
        | inr hne => exact hp.2.2.1 j thj hne.2 hhj
      hContended := fun m hm hmb => by
        rw [getFutexSlot_setFutexSlot_same]
        cases h.hContended m hm hmb with
        | inl h1 => exact Or.inl h1
        | inr hrest =>
          cases hrest with
          | inl h2 => exact Or.inr (Or.inl h2)
          | inr h3 =>
            let ⟨i, thi, hgi, hpi, hlt⟩ := h3
            have hne : i ≠ tid := fun e => by
              rw [e, hPh] at hpi
              cases hpi with
              | inl h9 => nomatch h9
              | inr h10 => nomatch h10
            refine Or.inr (Or.inr ⟨i, thi, ?_, ?_, hlt⟩)
            · rw [listGet?_listSet_ne (fun e => hne e.symm)]; exact hgi
            · rw [updPh_ne _ _ hne]; exact hpi
      hWaiterCov := fun w hw hww => by
        cases heq : Nat.beq w tid with
        | true =>
          have ew := nat_beq_eq_ _ _ heq
          subst ew
          let ⟨o, ho, hne, hcov⟩ := hTidCov
          refine ⟨o, ho, hne, ?_⟩
          rw [updPh_ne _ _ hne]
          exact hcov
        | false =>
          have hne : w ≠ tid := fun e => by
            rw [e, nat_beq_refl_] at heq; nomatch heq
          rw [updPh_ne _ _ hne] at hww
          exact False.elim (hNoWait w hw hww)
      hWaiters := by
        refine Or.inr ⟨tid, hTidLt, updPh_same ph tid .waiting,
          (fun j hj hne => by
            rw [updPh_ne _ _ hne]; exact hNoWait j hj), ?_⟩
        rw [getFutexSlot_setFutexSlot_same]
        dsimp only
        rw [hWsEmpty]
        rfl
    }⟩

/-- Template D: atomic RMW appending `newMsg` atop `topMsg` (`bb0` CAS
success, `bb4` contended `swap`, `bb8, 1` unlock `swap`). -/
private theorem pres_rmw_step {s : ConcurrentState} {a1 a2 a2' : Allocation}
    {mem' : MemoryState} {e1 e2 e2' : AllocConcExtra}
    {pool' : AtomicPoolEntry} {t0 t1 : ConcThreadState}
    {ph : ThreadId → ThreadPhase} {initMsgs : List AtomicMsgInterval}
    {topMsg newMsg : AtomicMsgInterval} {topWord newW : LockWord}
    {tid : ThreadId} {th th' : ConcThreadState} {newPh : ThreadPhase}
    (h : FutexStateInv s a1 a2 e1 e2 t0 t1 ph initMsgs topMsg topWord)
    (hth : listGet? s.threads tid = some th)
    (hMem' : mem'.allocations = [a1, a2'])
    (hA2' : FutexAllocOk a2')
    (hE2'Id : e2'.allocId = 2) (hE2'Cell : FutexCellOk e2')
    (hE2'Pool : findPool e2' 0 4 = some pool')
    (hPoolMsgs : pool'.msgs = (initMsgs ++ [topMsg]) ++ [newMsg])
    (hFrom : newMsg.fromTs = topMsg.toTs)
    (hTopLt : DenseLt topMsg.toTs newMsg.toTs)
    (hNewBytes : newMsg.bytes = newW.bytes)
    (hNewRelMo : DenseLe (moViewGet newMsg.relMoView futexAddr) newMsg.toTs)
    (hTh' : ThreadInv tid newPh th')
    (hMo' : DenseLe (moViewGet th'.moCur futexAddr) newMsg.toTs)
    (hNW0 : ph tid ≠ .waiting) (hNW1 : newPh ≠ .waiting)
    (hMutex' : ∀ i j, i < 2 → j < 2 →
      (updPh ph tid newPh i).isHolder = true →
      (updPh ph tid newPh j).isHolder = true → i = j)
    (hTopUn' : newW = .unlocked ↔
      (∀ i, i < 2 → (updPh ph tid newPh i).isHolder = false))
    (hPay' : ∀ b, b < 8 →
      let c := getCellClock e1 b
      (∀ i thi, listGet? (listSet s.threads tid th') i = some thi →
        (updPh ph tid newPh i).isHolder = true →
        hbPairLe c.naWrite thi.hbClocks.hbCur = true) ∧
      (newW = .unlocked → hbPairLe c.naWrite newMsg.relHbClock = true))
    (hCont' : ∀ m, m ∈ (initMsgs ++ [topMsg]) ++ [newMsg] →
      m.bytes = LockWord.contended.bytes →
        DenseLt m.toTs
          (moViewGet (getFutexSlot s.futexTable futexAddr).moView futexAddr) ∨
        newW = .contended ∨
        ∃ i thi, listGet? (listSet s.threads tid th') i = some thi ∧
          (updPh ph tid newPh i = .at9 .contended ∨
            updPh ph tid newPh i = .at10) ∧
          DenseLt m.toTs (moViewGet thi.moCur futexAddr))
    (hWaitCov' : ∀ w, w < 2 → updPh ph tid newPh w = .waiting →
      ∃ o, o < 2 ∧ o ≠ w ∧
        (((updPh ph tid newPh o).isHolder = true ∧ newW = .contended) ∨
          updPh ph tid newPh o = .at9 .contended ∨
          updPh ph tid newPh o = .at10)) :
    FutexInv { s with
      mem := mem'
      concExtras := syncExtrasWithMem mem' (setExtra s.concExtras e2')
      threads := listSet s.threads tid th' } := by
  let ⟨t0', t1', hTs'⟩ := listSet_two_exists t0 t1 th' tid
  have hThreads' : listSet s.threads tid th' = [t0', t1'] := by
    rw [h.hThreads]; exact hTs'
  have hSync : syncExtrasWithMem mem' (setExtra s.concExtras e2') =
      [e1, e2'] := by
    rw [h.hExtras]
    exact syncExtras_set2 hMem' h.hA1.1 hA2'.1 h.hE1Id hE2'Id
  have hTopLe : DenseLe topMsg.toTs newMsg.toTs := denseLe_of_lt hTopLt
  have hPhWait : ∀ i,
      updPh ph tid newPh i = .waiting ↔ ph i = .waiting := by
    intro i
    cases heq : Nat.beq i tid with
    | true =>
      have ei := nat_beq_eq_ _ _ heq
      subst ei
      rw [updPh_same]
      exact ⟨fun h1 => False.elim (hNW1 h1), fun h0 => False.elim (hNW0 h0)⟩
    | false =>
      have hne : i ≠ tid := ne_of_beq_false heq
      rw [updPh_ne _ _ hne]
  refine ⟨a1, a2', e1, e2', t0', t1', updPh ph tid newPh,
    initMsgs ++ [topMsg], newMsg, newW, {
      hCallerMem := h.hCallerMem
      hSc := h.hSc
      hMem := hMem'
      hA1 := h.hA1
      hA2 := hA2'
      hExtras := hSync
      hE1Id := h.hE1Id
      hE2Id := hE2'Id
      hE2Cell := hE2'Cell
      hSeed := fun hnone => by rw [hE2'Pool] at hnone; nomatch hnone
      hMsgs := by rw [effMsgs_of_findPool a2' hE2'Pool, hPoolMsgs]
      hTopBytes := hNewBytes
      hConn := chainConnected_append_last initMsgs topMsg newMsg h.hConn hFrom
      hMsgProps := fun m hm => by
        cases mem_append_cases hm with
        | inl hold =>
          have hp := h.hMsgProps m hold
          exact ⟨hp.1, hp.2.1, denseLe_trans hp.2.2.1 hTopLe,
            denseLe_trans hp.2.2.2 hTopLe⟩
        | inr hnew =>
          subst hnew
          exact ⟨by rw [hFrom]; exact hTopLt, ⟨newW, hNewBytes⟩,
            denseLe_refl _, hNewRelMo⟩
      hThreads := hThreads'
      hThInv := fun j thj hgj => by
        cases listGet?_listSet_cases hth hgj with
        | inl he =>
          have ⟨ej, ey⟩ := he
          subst ej; subst ey
          rw [updPh_same]
          exact ⟨hTh', hMo'⟩
        | inr hne =>
          rw [updPh_ne _ _ hne.1]
          have hj := h.hThInv j thj hne.2
          exact ⟨hj.1, denseLe_trans hj.2 hTopLe⟩
      hSlotUb := denseLe_trans h.hSlotUb hTopLe
      hMutex := hMutex'
      hTopUnlocked := hTopUn'
      hPayload := fun b hb => by
        have hp0 := h.hPayload b hb
        have hp1 := hPay' b hb
        exact ⟨hp0.1, hp0.2.1, hp1.1, hp1.2⟩
      hContended := hCont'
      hWaiterCov := hWaitCov'
      hWaiters := by
        cases h.hWaiters with
        | inl hnone =>
          exact Or.inl ⟨(fun i hi hwi => hnone.1 i hi ((hPhWait i).1 hwi)),
            hnone.2⟩
        | inr hsome =>
          let ⟨w, hw, hww, hoth, hws⟩ := hsome
          exact Or.inr ⟨w, hw, (hPhWait w).2 hww,
            (fun j hj hne hwj => hoth j hj hne ((hPhWait j).1 hwj)), hws⟩
    }⟩

/-- Spurious wakeup preservation (`waiting -> at2`, removes `tid` from
`waiters`). -/
private theorem pres_spurious_wake {s : ConcurrentState} {a1 a2 : Allocation}
    {e1 e2 : AllocConcExtra} {t0 t1 : ConcThreadState}
    {ph : ThreadId → ThreadPhase} {initMsgs : List AtomicMsgInterval}
    {topMsg : AtomicMsgInterval} {topWord : LockWord}
    {tid : ThreadId} {th th' : ConcThreadState}
    (h : FutexStateInv s a1 a2 e1 e2 t0 t1 ph initMsgs topMsg topWord)
    (hth : listGet? s.threads tid = some th)
    (hPh : ph tid = .waiting)
    (hTh' : ThreadInv tid .at2 th')
    (hMo : th'.moCur = th.moCur) :
    FutexInv { s with
      concExtras := syncExtrasWithMem s.mem s.concExtras
      threads := listSet s.threads tid th'
      futexTable := setFutexSlot s.futexTable futexAddr
        { getFutexSlot s.futexTable futexAddr with
          waiters := (getFutexSlot s.futexTable futexAddr).waiters.filter
            (fun w => !Nat.beq w tid) } } := by
  let ⟨t0', t1', hTs'⟩ := listSet_two_exists t0 t1 th' tid
  have hThreads' : listSet s.threads tid th' = [t0', t1'] := by
    rw [h.hThreads]; exact hTs'
  have hSync : syncExtrasWithMem s.mem s.concExtras = [e1, e2] := by
    rw [h.hExtras]
    exact syncExtras_two_eq h.hMem h.hA1.1 h.hA2.1 h.hE1Id h.hE2Id
  have hTidLt : tid < 2 := by
    rw [h.hThreads] at hth; exact listGet?_two_lt2 hth
  have hWsInfo :
      (∀ j, j < 2 → j ≠ tid → ph j ≠ .waiting) ∧
      (getFutexSlot s.futexTable futexAddr).waiters = [tid] := by
    cases h.hWaiters with
    | inl hnone => exact False.elim (hnone.1 tid hTidLt hPh)
    | inr hsome =>
      let ⟨w, hw, _, hoth, hws⟩ := hsome
      cases heq : Nat.beq tid w with
      | true =>
        have ew := nat_beq_eq_ _ _ heq
        subst ew
        exact ⟨hoth, hws⟩
      | false =>
        have hne : tid ≠ w := fun e => by
          rw [e, nat_beq_refl_] at heq; nomatch heq
        exact False.elim (hoth tid hTidLt hne hPh)
  have hPhHold : ∀ i, (updPh ph tid .at2 i).isHolder = (ph i).isHolder := by
    intro i
    cases heq : Nat.beq i tid with
    | true =>
      have ei := nat_beq_eq_ _ _ heq
      subst ei
      rw [updPh_same, hPh]; rfl
    | false =>
      have hne : i ≠ tid := ne_of_beq_false heq
      rw [updPh_ne _ _ hne]
  have hNoWait' : ∀ i, i < 2 → updPh ph tid .at2 i ≠ .waiting := by
    intro i hi
    cases heq : Nat.beq i tid with
    | true =>
      have ei := nat_beq_eq_ _ _ heq
      subst ei
      rw [updPh_same]
      intro hw; nomatch hw
    | false =>
      have hne : i ≠ tid := ne_of_beq_false heq
      rw [updPh_ne _ _ hne]
      exact hWsInfo.1 i hi hne
  refine ⟨a1, a2, e1, e2, t0', t1', updPh ph tid .at2, initMsgs, topMsg,
    topWord, {
      hCallerMem := h.hCallerMem
      hSc := h.hSc
      hMem := h.hMem
      hA1 := h.hA1
      hA2 := h.hA2
      hExtras := hSync
      hE1Id := h.hE1Id
      hE2Id := h.hE2Id
      hE2Cell := h.hE2Cell
      hSeed := h.hSeed
      hMsgs := h.hMsgs
      hTopBytes := h.hTopBytes
      hConn := h.hConn
      hMsgProps := h.hMsgProps
      hThreads := hThreads'
      hThInv := fun j thj hgj => by
        cases listGet?_listSet_cases hth hgj with
        | inl he =>
          have ⟨ej, ey⟩ := he
          subst ey
          rw [ej, updPh_same, hMo]
          exact ⟨hTh', (h.hThInv tid th hth).2⟩
        | inr hne =>
          rw [updPh_ne _ _ hne.1]
          exact h.hThInv j thj hne.2
      hSlotUb := by
        rw [getFutexSlot_setFutexSlot_same]
        exact h.hSlotUb
      hMutex := fun i j hi hj h1 h2 => by
        rw [hPhHold] at h1 h2
        exact h.hMutex i j hi hj h1 h2
      hTopUnlocked := ⟨(fun hw i hi => by
          rw [hPhHold]; exact h.hTopUnlocked.1 hw i hi),
        (fun hall => h.hTopUnlocked.2 (fun i hi => by
          rw [← hPhHold i]; exact hall i hi))⟩
      hPayload := fun b hb => by
        have hp := h.hPayload b hb
        refine ⟨hp.1, hp.2.1, (fun j thj hgj hhj => ?_), hp.2.2.2⟩
        rw [hPhHold] at hhj
        cases listGet?_listSet_cases hth hgj with
        | inl he =>
          have ⟨ej, _⟩ := he
          subst ej
          rw [hPh] at hhj; nomatch hhj
        | inr hne => exact hp.2.2.1 j thj hne.2 hhj
      hContended := fun m hm hmb => by
        rw [getFutexSlot_setFutexSlot_same]
        cases h.hContended m hm hmb with
        | inl h1 => exact Or.inl h1
        | inr hrest =>
          cases hrest with
          | inl h2 => exact Or.inr (Or.inl h2)
          | inr h3 =>
            let ⟨i, thi, hgi, hpi, hlt⟩ := h3
            have hne : i ≠ tid := fun e => by
              rw [e, hPh] at hpi
              cases hpi with
              | inl h9 => nomatch h9
              | inr h10 => nomatch h10
            refine Or.inr (Or.inr ⟨i, thi, ?_, ?_, hlt⟩)
            · rw [listGet?_listSet_ne (fun e => hne e.symm)]; exact hgi
            · rw [updPh_ne _ _ hne]; exact hpi
      hWaiterCov := fun w hw hww =>
        False.elim (hNoWait' w hw hww)
      hWaiters := by
        refine Or.inl ⟨hNoWait', ?_⟩
        rw [getFutexSlot_setFutexSlot_same]
        dsimp only
        rw [hWsInfo.2]
        dsimp only [List.filter]
        rw [nat_beq_refl_ tid]
        rfl
    }⟩

/-- `futex_wake` preservation when the waiter queue is empty. -/
private theorem pres_wake_none {s : ConcurrentState} {a1 a2 : Allocation}
    {e1 e2 : AllocConcExtra} {t0 t1 : ConcThreadState}
    {ph : ThreadId → ThreadPhase} {initMsgs : List AtomicMsgInterval}
    {topMsg : AtomicMsgInterval} {topWord : LockWord}
    {tid : ThreadId} {th th' : ConcThreadState}
    (h : FutexStateInv s a1 a2 e1 e2 t0 t1 ph initMsgs topMsg topWord)
    (hth : listGet? s.threads tid = some th)
    (hPh : ph tid = .at10)
    (hWsEmpty : (getFutexSlot s.futexTable futexAddr).waiters = [])
    (hTh' : ThreadInv tid .at11 th')
    (hMo : th'.moCur = th.moCur) :
    FutexInv { s with
      concExtras := syncExtrasWithMem s.mem s.concExtras
      threads := listSet s.threads tid th'
      futexTable := setFutexSlot s.futexTable futexAddr
        { moView :=
            moViewJoin (getFutexSlot s.futexTable futexAddr).moView th.moCur
          hbClock := th.hbClocks.hbCur
          waiters := [] } } := by
  let ⟨t0', t1', hTs'⟩ := listSet_two_exists t0 t1 th' tid
  have hThreads' : listSet s.threads tid th' = [t0', t1'] := by
    rw [h.hThreads]; exact hTs'
  have hSync : syncExtrasWithMem s.mem s.concExtras = [e1, e2] := by
    rw [h.hExtras]
    exact syncExtras_two_eq h.hMem h.hA1.1 h.hA2.1 h.hE1Id h.hE2Id
  have hNoWait : ∀ i, i < 2 → ph i ≠ .waiting := by
    cases h.hWaiters with
    | inl hnone => exact hnone.1
    | inr hsome =>
      let ⟨_, _, _, _, hws⟩ := hsome
      rw [hWsEmpty] at hws
      nomatch hws
  have hNoWait' : ∀ i, i < 2 → updPh ph tid .at11 i ≠ .waiting := by
    intro i hi
    cases heq : Nat.beq i tid with
    | true =>
      have ei := nat_beq_eq_ _ _ heq
      subst ei
      rw [updPh_same]; intro hw; nomatch hw
    | false =>
      have hne : i ≠ tid := ne_of_beq_false heq
      rw [updPh_ne _ _ hne]; exact hNoWait i hi
  have hPhHold : ∀ i, (updPh ph tid .at11 i).isHolder = (ph i).isHolder := by
    intro i
    cases heq : Nat.beq i tid with
    | true =>
      have ei := nat_beq_eq_ _ _ heq
      subst ei
      rw [updPh_same, hPh]; rfl
    | false =>
      have hne : i ≠ tid := ne_of_beq_false heq
      rw [updPh_ne _ _ hne]
  refine ⟨a1, a2, e1, e2, t0', t1', updPh ph tid .at11, initMsgs, topMsg,
    topWord, {
      hCallerMem := h.hCallerMem
      hSc := h.hSc
      hMem := h.hMem
      hA1 := h.hA1
      hA2 := h.hA2
      hExtras := hSync
      hE1Id := h.hE1Id
      hE2Id := h.hE2Id
      hE2Cell := h.hE2Cell
      hSeed := h.hSeed
      hMsgs := h.hMsgs
      hTopBytes := h.hTopBytes
      hConn := h.hConn
      hMsgProps := h.hMsgProps
      hThreads := hThreads'
      hThInv := fun j thj hgj => by
        cases listGet?_listSet_cases hth hgj with
        | inl he =>
          have ⟨ej, ey⟩ := he
          subst ey
          rw [ej, updPh_same, hMo]
          exact ⟨hTh', (h.hThInv tid th hth).2⟩
        | inr hne =>
          rw [updPh_ne _ _ hne.1]
          exact h.hThInv j thj hne.2
      hSlotUb := by
        rw [getFutexSlot_setFutexSlot_same]
        exact denseLe_moViewGet_join_lub h.hSlotUb (h.hThInv tid th hth).2
      hMutex := fun i j hi hj h1 h2 => by
        rw [hPhHold] at h1 h2
        exact h.hMutex i j hi hj h1 h2
      hTopUnlocked := ⟨(fun hw i hi => by
          rw [hPhHold]; exact h.hTopUnlocked.1 hw i hi),
        (fun hall => h.hTopUnlocked.2 (fun i hi => by
          rw [← hPhHold i]; exact hall i hi))⟩
      hPayload := fun b hb => by
        have hp := h.hPayload b hb
        refine ⟨hp.1, hp.2.1, (fun j thj hgj hhj => ?_), hp.2.2.2⟩
        rw [hPhHold] at hhj
        cases listGet?_listSet_cases hth hgj with
        | inl he =>
          have ⟨ej, _⟩ := he
          subst ej
          rw [hPh] at hhj; nomatch hhj
        | inr hne => exact hp.2.2.1 j thj hne.2 hhj
      hContended := fun m hm hmb => by
        rw [getFutexSlot_setFutexSlot_same]
        dsimp only
        cases h.hContended m hm hmb with
        | inl h1 =>
          exact Or.inl (denseLt_of_lt_of_le h1
            (denseLe_moViewGet_join_left _ _ futexAddr))
        | inr hrest =>
          cases hrest with
          | inl h2 => exact Or.inr (Or.inl h2)
          | inr h3 =>
            let ⟨i, thi, hgi, hpi, hlt⟩ := h3
            cases heq : Nat.beq i tid with
            | true =>
              have ei := nat_beq_eq_ _ _ heq
              subst ei
              rw [hth] at hgi
              have eth := Option.some.inj hgi
              subst eth
              exact Or.inl (denseLt_of_lt_of_le hlt
                (denseLe_moViewGet_join_right _ _ futexAddr))
            | false =>
              have hne : i ≠ tid := fun e => by
                rw [e, nat_beq_refl_] at heq; nomatch heq
              refine Or.inr (Or.inr ⟨i, thi, ?_, ?_, hlt⟩)
              · rw [listGet?_listSet_ne (fun e => hne e.symm)]; exact hgi
              · rw [updPh_ne _ _ hne]; exact hpi
      hWaiterCov := fun w hw hww =>
        False.elim (hNoWait' w hw hww)
      hWaiters := by
        refine Or.inl ⟨hNoWait', ?_⟩
        rw [getFutexSlot_setFutexSlot_same]
    }⟩

/-- `futex_wake` preservation when waking the sole waiter `w`. -/
private theorem pres_wake_head {s : ConcurrentState} {a1 a2 : Allocation}
    {e1 e2 : AllocConcExtra} {t0 t1 : ConcThreadState}
    {ph : ThreadId → ThreadPhase} {initMsgs : List AtomicMsgInterval}
    {topMsg : AtomicMsgInterval} {topWord : LockWord}
    {tid w : ThreadId} {th th' wth wth' : ConcThreadState}
    (h : FutexStateInv s a1 a2 e1 e2 t0 t1 ph initMsgs topMsg topWord)
    (hth : listGet? s.threads tid = some th)
    (hwth : listGet? s.threads w = some wth)
    (hneWT : w ≠ tid)
    (hPh : ph tid = .at10) (hPhW : ph w = .waiting)
    (hTh' : ThreadInv tid .at11 th') (hMo : th'.moCur = th.moCur)
    (hWth' : ThreadInv w .at2 wth')
    (hMoW' : DenseLe (moViewGet wth'.moCur futexAddr) topMsg.toTs) :
    FutexInv { s with
      concExtras := syncExtrasWithMem s.mem s.concExtras
      threads := listSet (listSet s.threads w wth') tid th'
      futexTable := setFutexSlot s.futexTable futexAddr
        { moView :=
            moViewJoin (getFutexSlot s.futexTable futexAddr).moView th.moCur
          hbClock := th.hbClocks.hbCur
          waiters := [] } } := by
  let ⟨t0a, t1a, hTsa⟩ := listSet_two_exists t0 t1 wth' w
  let ⟨t0', t1', hTs'⟩ := listSet_two_exists t0a t1a th' tid
  have hThreads' : listSet (listSet s.threads w wth') tid th' = [t0', t1'] := by
    rw [h.hThreads, hTsa]; exact hTs'
  have hSync : syncExtrasWithMem s.mem s.concExtras = [e1, e2] := by
    rw [h.hExtras]
    exact syncExtras_two_eq h.hMem h.hA1.1 h.hA2.1 h.hE1Id h.hE2Id
  have hTidLt : tid < 2 := by
    rw [h.hThreads] at hth; exact listGet?_two_lt2 hth
  have hWLt : w < 2 := by
    rw [h.hThreads] at hwth; exact listGet?_two_lt2 hwth
  have hth1 : listGet? (listSet s.threads w wth') tid = some th := by
    rw [listGet?_listSet_ne hneWT]; exact hth
  let ph' := updPh (updPh ph w .at2) tid .at11
  have hNoWait' : ∀ i, i < 2 → ph' i ≠ .waiting := by
    intro i hi
    cases heq : Nat.beq i tid with
    | true =>
      have ei := nat_beq_eq_ _ _ heq
      subst ei
      dsimp only [ph']
      rw [updPh_same]; intro hw; nomatch hw
    | false =>
      have hne : i ≠ tid := ne_of_beq_false heq
      have eiw : i = w := lt2_other_eq hTidLt hi hWLt hne.symm hneWT.symm
      subst eiw
      dsimp only [ph']
      rw [updPh_ne _ _ hneWT, updPh_same]; intro hw; nomatch hw
  have hPhHold : ∀ i, (ph' i).isHolder = (ph i).isHolder := by
    intro i
    dsimp only [ph']
    cases heq : Nat.beq i tid with
    | true =>
      have ei := nat_beq_eq_ _ _ heq
      rw [ei, updPh_same, hPh]; rfl
    | false =>
      have hne : i ≠ tid := ne_of_beq_false heq
      rw [updPh_ne _ _ hne]
      cases heqw : Nat.beq i w with
      | true =>
        have eiw := nat_beq_eq_ _ _ heqw
        rw [eiw, updPh_same, hPhW]; rfl
      | false =>
        have hnew : i ≠ w := fun e => by
          rw [e, nat_beq_refl_] at heqw; nomatch heqw
        rw [updPh_ne _ _ hnew]
  refine ⟨a1, a2, e1, e2, t0', t1', ph', initMsgs, topMsg, topWord, {
      hCallerMem := h.hCallerMem
      hSc := h.hSc
      hMem := h.hMem
      hA1 := h.hA1
      hA2 := h.hA2
      hExtras := hSync
      hE1Id := h.hE1Id
      hE2Id := h.hE2Id
      hE2Cell := h.hE2Cell
      hSeed := h.hSeed
      hMsgs := h.hMsgs
      hTopBytes := h.hTopBytes
      hConn := h.hConn
      hMsgProps := h.hMsgProps
      hThreads := hThreads'
      hThInv := fun j thj hgj => by
        cases listGet?_listSet_cases hth1 hgj with
        | inl he =>
          have ⟨ej, ey⟩ := he
          subst ey
          dsimp only [ph']
          rw [ej, updPh_same, hMo]
          exact ⟨hTh', (h.hThInv tid th hth).2⟩
        | inr hne =>
          cases listGet?_listSet_cases hwth hne.2 with
          | inl hew =>
            have ⟨ejw, eyw⟩ := hew
            subst eyw
            dsimp only [ph']
            rw [ejw, updPh_ne _ _ hneWT, updPh_same]
            exact ⟨hWth', hMoW'⟩
          | inr hnew =>
            dsimp only [ph']
            rw [updPh_ne _ _ hne.1, updPh_ne _ _ hnew.1]
            exact h.hThInv j thj hnew.2
      hSlotUb := by
        rw [getFutexSlot_setFutexSlot_same]
        exact denseLe_moViewGet_join_lub h.hSlotUb (h.hThInv tid th hth).2
      hMutex := fun i j hi hj h1 h2 => by
        rw [hPhHold] at h1 h2
        exact h.hMutex i j hi hj h1 h2
      hTopUnlocked := ⟨(fun hw i hi => by
          rw [hPhHold]; exact h.hTopUnlocked.1 hw i hi),
        (fun hall => h.hTopUnlocked.2 (fun i hi => by
          rw [← hPhHold i]; exact hall i hi))⟩
      hPayload := fun b hb => by
        have hp := h.hPayload b hb
        refine ⟨hp.1, hp.2.1, (fun j thj hgj hhj => ?_), hp.2.2.2⟩
        rw [hPhHold] at hhj
        cases listGet?_listSet_cases hth1 hgj with
        | inl he =>
          have ⟨ej, _⟩ := he
          subst ej
          rw [hPh] at hhj; nomatch hhj
        | inr hne =>
          cases listGet?_listSet_cases hwth hne.2 with
          | inl hew =>
            have ⟨ejw, _⟩ := hew
            subst ejw
            rw [hPhW] at hhj; nomatch hhj
          | inr hnew => exact hp.2.2.1 j thj hnew.2 hhj
      hContended := fun m hm hmb => by
        rw [getFutexSlot_setFutexSlot_same]
        dsimp only
        cases h.hContended m hm hmb with
        | inl h1 =>
          exact Or.inl (denseLt_of_lt_of_le h1
            (denseLe_moViewGet_join_left _ _ futexAddr))
        | inr hrest =>
          cases hrest with
          | inl h2 => exact Or.inr (Or.inl h2)
          | inr h3 =>
            let ⟨i, thi, hgi, hpi, hlt⟩ := h3
            cases heq : Nat.beq i tid with
            | true =>
              have ei := nat_beq_eq_ _ _ heq
              subst ei
              rw [hth] at hgi
              have eth := Option.some.inj hgi
              subst eth
              exact Or.inl (denseLt_of_lt_of_le hlt
                (denseLe_moViewGet_join_right _ _ futexAddr))
            | false =>
              have hne : i ≠ tid := fun e => by
                rw [e, nat_beq_refl_] at heq; nomatch heq
              have hiLt : i < 2 := by
                rw [h.hThreads] at hgi; exact listGet?_two_lt2 hgi
              have eiw : i = w :=
                lt2_other_eq hTidLt hiLt hWLt hne.symm hneWT.symm
              subst eiw
              rw [hPhW] at hpi
              cases hpi with
              | inl h9 => nomatch h9
              | inr h10 => nomatch h10
      hWaiterCov := fun u hu huw =>
        False.elim (hNoWait' u hu huw)
      hWaiters := by
        refine Or.inl ⟨hNoWait', ?_⟩
        rw [getFutexSlot_setFutexSlot_same]
    }⟩

/-! ### 4.1 Non-Atomic, Spurious Wakeup, and `futex_wake` Step Lemmas -/

private theorem tickSettle_fields (th : ConcThreadState) :
    let th' := tickThreadHb (settleWaitEpisode th)
    th'.tid = th.tid ∧ th'.frames = th.frames ∧ th'.moCur = th.moCur ∧
    th'.moRel = th.moRel ∧ th'.status = th.status ∧
    th'.scFenced = th.scFenced ∧
    th'.hbClocks.hbCur = hbTick th.hbClocks.hbCur th.tid := by
  dsimp only [tickThreadHb, settleWaitEpisode]
  cases th.waitEpisodeDepth with
  | none => exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  | some d =>
    dsimp only
    cases Nat.blt th.frames.length d with
    | true => rw [ite_bool_t rfl]; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    | false =>
      rw [ite_bool_f rfl]
      exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem body_get0 :
    Trusted.MirSemantics.getElem? futexProg.bodies 0 = some futexBody := rfl

private theorem eval_discr_ok {locs : List LocalSlot} {mem : MemoryState}
    (hL : LocalsMatch .at1_0_ok locs) :
    evalRvalueV2 mutexLocals locs mem (.int .isize true)
        (.discriminant ⟨4, []⟩) [] =
      .ok (isizeVal 0, locs, mem) := by
  let ⟨⟨o4, o5, o6, o7, o8, o9, o10, o11, heq⟩, h4⟩ := hL
  subst heq
  have e4 : o4 = some (.adtVal 0 (.tuple [LockWord.unlocked.val])) := by
    injection h4 with hs
    injection hs
  subst e4
  rfl

private theorem eval_discr_err {w : LockWord} {locs : List LocalSlot}
    {mem : MemoryState} (hL : LocalsMatch (.at1_0_err w) locs) :
    evalRvalueV2 mutexLocals locs mem (.int .isize true)
        (.discriminant ⟨4, []⟩) [] =
      .ok (isizeVal 1, locs, mem) := by
  let ⟨⟨o4, o5, o6, o7, o8, o9, o10, o11, heq⟩, h4⟩ := hL
  subst heq
  have e4 : o4 = some (.adtVal 1 (.tuple [w.val])) := by
    injection h4 with hs
    injection hs
  subst e4
  cases w with
  | unlocked => rfl
  | locked => rfl
  | contended => rfl

private theorem step_at1_0 {s : ConcurrentState} {a1 a2 : Allocation}
    {e1 e2 : AllocConcExtra} {t0 t1 : ConcThreadState}
    {ph : ThreadId → ThreadPhase} {initMsgs : List AtomicMsgInterval}
    {topMsg : AtomicMsgInterval} {topWord : LockWord}
    {tid : ThreadId} {th : ConcThreadState} {isOk : Bool} {ew : LockWord}
    (h : FutexStateInv s a1 a2 e1 e2 t0 t1 ph initMsgs topMsg topWord)
    (hth : listGet? s.threads tid = some th)
    (hPh : ph tid = if isOk then .at1_0_ok else .at1_0_err ew) :
    (∃ s', tryConcStepV2 futexProg s ⟨tid, .stepNormal⟩ =
        some (.step s') ∧ FutexInv s') ∧
    (∀ msgIdx lo hi sp,
      tryConcStepV2 futexProg s ⟨tid, .atomicSelect msgIdx lo hi sp⟩ = none)
    := by
  have hTi := (h.hThInv tid th hth).1
  rw [hPh] at hTi
  cases isOk with
  | true =>
    let ⟨htid, hsf, hmr, hst, f, hfr, hdef, hblk, hstmt, hsys, hLm⟩ := hTi
    let ⟨⟨o4, o5, o6, o7, o8, o9, o10, o11, hlocs⟩, h4⟩ := hLm
    have hbb : Trusted.MirSemantics.getElem? futexBody.basicBlocks f.blockIdx =
        some { statements := [.assign ⟨5, []⟩ (.discriminant ⟨4, []⟩)]
               terminator := .switchInt (.copy ⟨5, []⟩)
                 ⟨[(BitVec.ofNat 128 0, 7)], 2⟩ } := by rw [hblk]; rfl
    have hidx : Nat.beq f.stmtIdx 1 = false := by rw [hstmt]; rfl
    refine ⟨?_, fun _ _ _ _ =>
      try_stmt_atomicSelect_none hth hst hfr (by rw [hdef]; rfl) hbb hidx⟩
    have htry := try_stmt_at (p := futexProg) hth hst hfr (by rw [hdef]; rfl)
      hbb hidx
    have hrv := eval_discr_ok (mem := s.mem) ⟨⟨o4, o5, o6, o7, o8, o9, o10,
      o11, hlocs⟩, h4⟩
    let locs2 : List LocalSlot :=
      [.immediate (some .unit), .immediate (some (ptrTo 2)),
       .immediate (some (ptrTo 1)), .immediate (some (.optionVal none)),
       .immediate o4, .immediate (some (isizeVal 0)), .immediate o6,
       .immediate o7, .immediate o8, .immediate o9, .immediate o10,
       .immediate o11]
    have hna := assign_discriminant_imm_at (p := futexProg) (tid := tid)
      (s := s) (th := th) (frame := f) (body := futexBody)
      (dstId := 5) (srcId := 4) (dstTy := .int .isize true)
      (srcTy := resultWordTy) (dstOpt := o5) (srcOpt := o4)
      (val := isizeVal 0) (locals2 := locs2)
      hfr hsys (by rw [hdef]; rfl) hbb hidx (by rw [hstmt]; rfl) rfl rfl
      (by rw [hlocs]; rfl) (by rw [hlocs]; rfl) hrv rfl (by rw [hlocs]; rfl)
    rw [hna] at htry
    refine ⟨_, htry, ?_⟩
    let f' : FrameState := { f with stmtIdx := f.stmtIdx + 1, locals := locs2 }
    let th0 : ConcThreadState := { th with frames := [f'] }
    have htf := tickSettle_fields th0
    refine pres_local_step (newPh := .at1_1_ok) h hth ?_ htf.2.2.1
      (by rw [htf.2.2.2.2.2.2, htid]) (by rw [hPh]; rfl)
      (by rw [hPh]; intro hx; nomatch hx) (fun hx => nomatch hx)
      (by
        rw [hPh]; intro hx
        cases hx with | inl a => nomatch a | inr b => nomatch b)
    exact ⟨htf.1.trans htid, htf.2.2.2.2.2.1.trans hsf,
      htf.2.2.2.1.trans hmr, htf.2.2.2.2.1.trans hst,
      f', htf.2.1, hdef, hblk, (by dsimp only [f']; rw [hstmt]; rfl), hsys,
      ⟨⟨o4, some (isizeVal 0), o6, o7, o8, o9, o10, o11, rfl⟩, rfl⟩⟩
  | false =>
    let ⟨htid, hsf, hmr, hst, f, hfr, hdef, hblk, hstmt, hsys, hLm⟩ := hTi
    let ⟨⟨o4, o5, o6, o7, o8, o9, o10, o11, hlocs⟩, h4⟩ := hLm
    have hbb : Trusted.MirSemantics.getElem? futexBody.basicBlocks f.blockIdx =
        some { statements := [.assign ⟨5, []⟩ (.discriminant ⟨4, []⟩)]
               terminator := .switchInt (.copy ⟨5, []⟩)
                 ⟨[(BitVec.ofNat 128 0, 7)], 2⟩ } := by rw [hblk]; rfl
    have hidx : Nat.beq f.stmtIdx 1 = false := by rw [hstmt]; rfl
    refine ⟨?_, fun _ _ _ _ =>
      try_stmt_atomicSelect_none hth hst hfr (by rw [hdef]; rfl) hbb hidx⟩
    have htry := try_stmt_at (p := futexProg) hth hst hfr (by rw [hdef]; rfl)
      hbb hidx
    have hrv := eval_discr_err (w := ew) (mem := s.mem)
      ⟨⟨o4, o5, o6, o7, o8, o9, o10, o11, hlocs⟩, h4⟩
    let locs2 : List LocalSlot :=
      [.immediate (some .unit), .immediate (some (ptrTo 2)),
       .immediate (some (ptrTo 1)), .immediate (some (.optionVal none)),
       .immediate o4, .immediate (some (isizeVal 1)), .immediate o6,
       .immediate o7, .immediate o8, .immediate o9, .immediate o10,
       .immediate o11]
    have hna := assign_discriminant_imm_at (p := futexProg) (tid := tid)
      (s := s) (th := th) (frame := f) (body := futexBody)
      (dstId := 5) (srcId := 4) (dstTy := .int .isize true)
      (srcTy := resultWordTy) (dstOpt := o5) (srcOpt := o4)
      (val := isizeVal 1) (locals2 := locs2)
      hfr hsys (by rw [hdef]; rfl) hbb hidx (by rw [hstmt]; rfl) rfl rfl
      (by rw [hlocs]; rfl) (by rw [hlocs]; rfl) hrv rfl (by rw [hlocs]; rfl)
    rw [hna] at htry
    refine ⟨_, htry, ?_⟩
    let f' : FrameState := { f with stmtIdx := f.stmtIdx + 1, locals := locs2 }
    let th0 : ConcThreadState := { th with frames := [f'] }
    have htf := tickSettle_fields th0
    refine pres_local_step (newPh := .at1_1_err) h hth ?_ htf.2.2.1
      (by rw [htf.2.2.2.2.2.2, htid]) (by rw [hPh]; rfl)
      (by rw [hPh]; intro hx; nomatch hx) (fun hx => nomatch hx)
      (by
        rw [hPh]; intro hx
        cases hx with | inl a => nomatch a | inr b => nomatch b)
    exact ⟨htf.1.trans htid, htf.2.2.2.2.2.1.trans hsf,
      htf.2.2.2.1.trans hmr, htf.2.2.2.2.1.trans hst,
      f', htf.2.1, hdef, hblk, (by dsimp only [f']; rw [hstmt]; rfl), hsys,
      ⟨⟨o4, some (isizeVal 1), o6, o7, o8, o9, o10, o11, rfl⟩, rfl⟩⟩

/-- Shared helper for `.switchInt` transitions (`bb1_1`, `bb3`, `bb5`, `bb9`).
-/
private theorem step_switch_common {s : ConcurrentState} {a1 a2 : Allocation}
    {e1 e2 : AllocConcExtra} {t0 t1 : ConcThreadState}
    {ph : ThreadId → ThreadPhase} {initMsgs : List AtomicMsgInterval}
    {topMsg : AtomicMsgInterval} {topWord : LockWord}
    {tid : ThreadId} {th : ConcThreadState} {f : FrameState}
    {bb : BasicBlock} {locId : LocalId} {targets : SwitchTargets}
    {sv : ScalarVal} {nextBb : BasicBlockId} {newPh : ThreadPhase}
    (h : FutexStateInv s a1 a2 e1 e2 t0 t1 ph initMsgs topMsg topWord)
    (hth : listGet? s.threads tid = some th)
    (htid : th.tid = tid) (hsf : th.scFenced = false) (hmr : th.moRel = [])
    (hst : th.status = .active) (hfr : th.frames = [f])
    (hdef : f.defId = 0) (hsys : f.sysrootOp? = none)
    (hbb : Trusted.MirSemantics.getElem? futexBody.basicBlocks f.blockIdx =
      some bb)
    (hidx : Nat.beq f.stmtIdx bb.statements.length = true)
    (hstmtNone : Trusted.MirSemantics.getElem? bb.statements f.stmtIdx = none)
    (hterm : bb.terminator = .switchInt (.copy ⟨locId, []⟩) targets)
    (hacc : operandReadAccesses mutexLocals f.locals s.mem
      (.copy ⟨locId, []⟩) = [])
    (hprim : evalPrimitiveOperandV2 mutexLocals f.locals s.mem
      (.copy ⟨locId, []⟩) = .ok (.scalar sv, f.locals, s.mem))
    (htgt : evalSwitchBranches sv.width sv.bits targets.otherwise
      targets.branches = .ok nextBb)
    (hNextBlk : nextBb = newPh.blockIdx) (hNextStmt : (0 : Nat) = newPh.stmtIdx)
    (hNewLocs : LocalsMatch newPh f.locals)
    (hHold : newPh.isHolder = (ph tid).isHolder)
    (hNW0 : ph tid ≠ .waiting) (hNW1 : newPh ≠ .waiting)
    (hWk : (ph tid = .at9 .contended ∨ ph tid = .at10) →
      (newPh = .at9 .contended ∨ newPh = .at10))
    (hNewAct : newPh ≠ .finished) :
    (∃ s', tryConcStepV2 futexProg s ⟨tid, .stepNormal⟩ =
        some (.step s') ∧ FutexInv s') ∧
    (∀ msgIdx lo hi sp,
      tryConcStepV2 futexProg s ⟨tid, .atomicSelect msgIdx lo hi sp⟩ = none)
    := by
  refine ⟨?_, fun _ _ _ _ =>
    try_switchInt_atomicSelect_none hth hst hfr (by rw [hdef]; rfl)
      hbb hidx hterm⟩
  have htry := try_switchInt_at (p := futexProg) hth hst hfr
    (by rw [hdef]; rfl) hbb hidx hterm
  have hacc' : applyMemAccesses tid th.hbClocks.hbCur
      (operandReadAccesses futexBody.locals f.locals s.mem
        (.copy ⟨locId, []⟩)) s.concExtras = .ok s.concExtras := by
    change applyMemAccesses tid th.hbClocks.hbCur
      (operandReadAccesses mutexLocals f.locals s.mem (.copy ⟨locId, []⟩))
      s.concExtras = .ok s.concExtras
    rw [hacc]; rfl
  have hna := evalNonAtomic_switchInt_at (p := futexProg) (tid := tid)
    (s := s) (th := th) (frame := f) (body := futexBody) (bb := bb)
    hfr hsys (by rw [hdef]; rfl) hbb hidx hstmtNone hterm hacc' hprim htgt
  rw [hna] at htry
  refine ⟨_, htry, ?_⟩
  let th0 : ConcThreadState :=
    { th with frames := [{ f with blockIdx := nextBb, stmtIdx := 0 }] }
  have htf := tickSettle_fields th0
  refine pres_local_step (newPh := newPh) h hth ?_ htf.2.2.1
    (by rw [htf.2.2.2.2.2.2, htid]) hHold hNW0 hNW1 hWk
  refine ⟨htf.1.trans htid, htf.2.2.2.2.2.1.trans hsf,
    htf.2.2.2.1.trans hmr, ?_⟩
  have hActiveForm :
      th0.status = .active ∧
      ∃ f', (tickThreadHb (settleWaitEpisode th0)).frames = [f'] ∧
        f'.defId = 0 ∧ f'.blockIdx = newPh.blockIdx ∧
        f'.stmtIdx = newPh.stmtIdx ∧ f'.sysrootOp? = none ∧
        LocalsMatch newPh f'.locals :=
    ⟨hst, { f with blockIdx := nextBb, stmtIdx := 0 }, htf.2.1, hdef,
      hNextBlk, hNextStmt, hsys, hNewLocs⟩
  cases newPh with
  | finished => exact False.elim (hNewAct rfl)
  | waiting => exact False.elim (hNW1 rfl)
  | at0 | at1_0_ok | at1_0_err _ | at1_1_ok | at1_1_err | at2 | at3 _
  | at4 | at5 _ | at6 | at7 | at8_0 | at8_1 | at9 _ | at10 | at11 =>
    exact ⟨htf.2.2.2.2.1.trans hActiveForm.1, hActiveForm.2⟩

private theorem step_at1_1 {s : ConcurrentState} {a1 a2 : Allocation}
    {e1 e2 : AllocConcExtra} {t0 t1 : ConcThreadState}
    {ph : ThreadId → ThreadPhase} {initMsgs : List AtomicMsgInterval}
    {topMsg : AtomicMsgInterval} {topWord : LockWord}
    {tid : ThreadId} {th : ConcThreadState} {isOk : Bool}
    (h : FutexStateInv s a1 a2 e1 e2 t0 t1 ph initMsgs topMsg topWord)
    (hth : listGet? s.threads tid = some th)
    (hPh : ph tid = if isOk then .at1_1_ok else .at1_1_err) :
    (∃ s', tryConcStepV2 futexProg s ⟨tid, .stepNormal⟩ =
        some (.step s') ∧ FutexInv s') ∧
    (∀ msgIdx lo hi sp,
      tryConcStepV2 futexProg s ⟨tid, .atomicSelect msgIdx lo hi sp⟩ = none)
    := by
  have hTi := (h.hThInv tid th hth).1
  rw [hPh] at hTi
  cases isOk with
  | true =>
    let ⟨htid, hsf, hmr, hst, f, hfr, hdef, hblk, hstmt, hsys, hLm⟩ := hTi
    let ⟨⟨o4, o5, o6, o7, o8, o9, o10, o11, hlocs⟩, h5⟩ := hLm
    have e5 : o5 = some (isizeVal 0) := by
      rw [hlocs] at h5; injection h5 with hs; injection hs
    subst e5
    exact step_switch_common (newPh := .at7) h hth htid hsf hmr hst hfr hdef
      hsys (by rw [hblk]; rfl) (by rw [hstmt]; rfl) (by rw [hstmt]; rfl) rfl
      (by rw [hlocs]; rfl) (by rw [hlocs]; rfl) rfl rfl rfl
      ⟨⟨o4, some (isizeVal 0), o6, o7, o8, o9, o10, o11, hlocs⟩,
        trivial⟩
      (by rw [hPh]; rfl) (by rw [hPh]; intro hx; nomatch hx)
      (fun hx => nomatch hx)
      (by
        rw [hPh]; intro hx
        cases hx with | inl a => nomatch a | inr b => nomatch b)
      (fun hx => nomatch hx)
  | false =>
    let ⟨htid, hsf, hmr, hst, f, hfr, hdef, hblk, hstmt, hsys, hLm⟩ := hTi
    let ⟨⟨o4, o5, o6, o7, o8, o9, o10, o11, hlocs⟩, h5⟩ := hLm
    have e5 : o5 = some (isizeVal 1) := by
      rw [hlocs] at h5; injection h5 with hs; injection hs
    subst e5
    exact step_switch_common (newPh := .at2) h hth htid hsf hmr hst hfr hdef
      hsys (by rw [hblk]; rfl) (by rw [hstmt]; rfl) (by rw [hstmt]; rfl) rfl
      (by rw [hlocs]; rfl) (by rw [hlocs]; rfl) rfl rfl rfl
      ⟨⟨o4, some (isizeVal 1), o6, o7, o8, o9, o10, o11, hlocs⟩,
        trivial⟩
      (by rw [hPh]; rfl) (by rw [hPh]; intro hx; nomatch hx)
      (fun hx => nomatch hx)
      (by
        rw [hPh]; intro hx
        cases hx with | inl a => nomatch a | inr b => nomatch b)
      (fun hx => nomatch hx)

private theorem step_at3 {s : ConcurrentState} {a1 a2 : Allocation}
    {e1 e2 : AllocConcExtra} {t0 t1 : ConcThreadState}
    {ph : ThreadId → ThreadPhase} {initMsgs : List AtomicMsgInterval}
    {topMsg : AtomicMsgInterval} {topWord : LockWord}
    {tid : ThreadId} {th : ConcThreadState} {w : LockWord}
    (h : FutexStateInv s a1 a2 e1 e2 t0 t1 ph initMsgs topMsg topWord)
    (hth : listGet? s.threads tid = some th) (hPh : ph tid = .at3 w) :
    (∃ s', tryConcStepV2 futexProg s ⟨tid, .stepNormal⟩ =
        some (.step s') ∧ FutexInv s') ∧
    (∀ msgIdx lo hi sp,
      tryConcStepV2 futexProg s ⟨tid, .atomicSelect msgIdx lo hi sp⟩ = none)
    := by
  have hTi := (h.hThInv tid th hth).1
  rw [hPh] at hTi
  let ⟨htid, hsf, hmr, hst, f, hfr, hdef, hblk, hstmt, hsys, hLm⟩ := hTi
  let ⟨⟨o4, o5, o6, o7, o8, o9, o10, o11, hlocs⟩, h6⟩ := hLm
  have e6 : o6 = some w.val := by
    rw [hlocs] at h6; injection h6 with hs; injection hs
  subst e6
  cases w with
  | contended =>
    exact step_switch_common (newPh := .at6) h hth htid hsf hmr hst hfr hdef
      hsys (by rw [hblk]; rfl) (by rw [hstmt]; rfl) (by rw [hstmt]; rfl) rfl
      (by rw [hlocs]; rfl) (by rw [hlocs]; rfl) rfl rfl rfl
      ⟨⟨o4, o5, some LockWord.contended.val, o7, o8, o9, o10, o11, hlocs⟩,
        trivial⟩
      (by rw [hPh]; rfl) (by rw [hPh]; intro hx; nomatch hx)
      (fun hx => nomatch hx)
      (by
        rw [hPh]; intro hx
        cases hx with | inl a => nomatch a | inr b => nomatch b)
      (fun hx => nomatch hx)
  | unlocked =>
    exact step_switch_common (newPh := .at4) h hth htid hsf hmr hst hfr hdef
      hsys (by rw [hblk]; rfl) (by rw [hstmt]; rfl) (by rw [hstmt]; rfl) rfl
      (by rw [hlocs]; rfl) (by rw [hlocs]; rfl) rfl rfl rfl
      ⟨⟨o4, o5, some LockWord.unlocked.val, o7, o8, o9, o10, o11, hlocs⟩,
        trivial⟩
      (by rw [hPh]; rfl) (by rw [hPh]; intro hx; nomatch hx)
      (fun hx => nomatch hx)
      (by
        rw [hPh]; intro hx
        cases hx with | inl a => nomatch a | inr b => nomatch b)
      (fun hx => nomatch hx)
  | locked =>
    exact step_switch_common (newPh := .at4) h hth htid hsf hmr hst hfr hdef
      hsys (by rw [hblk]; rfl) (by rw [hstmt]; rfl) (by rw [hstmt]; rfl) rfl
      (by rw [hlocs]; rfl) (by rw [hlocs]; rfl) rfl rfl rfl
      ⟨⟨o4, o5, some LockWord.locked.val, o7, o8, o9, o10, o11, hlocs⟩,
        trivial⟩
      (by rw [hPh]; rfl) (by rw [hPh]; intro hx; nomatch hx)
      (fun hx => nomatch hx)
      (by
        rw [hPh]; intro hx
        cases hx with | inl a => nomatch a | inr b => nomatch b)
      (fun hx => nomatch hx)

private theorem step_at5 {s : ConcurrentState} {a1 a2 : Allocation}
    {e1 e2 : AllocConcExtra} {t0 t1 : ConcThreadState}
    {ph : ThreadId → ThreadPhase} {initMsgs : List AtomicMsgInterval}
    {topMsg : AtomicMsgInterval} {topWord : LockWord}
    {tid : ThreadId} {th : ConcThreadState} {w : LockWord}
    (h : FutexStateInv s a1 a2 e1 e2 t0 t1 ph initMsgs topMsg topWord)
    (hth : listGet? s.threads tid = some th) (hPh : ph tid = .at5 w) :
    (∃ s', tryConcStepV2 futexProg s ⟨tid, .stepNormal⟩ =
        some (.step s') ∧ FutexInv s') ∧
    (∀ msgIdx lo hi sp,
      tryConcStepV2 futexProg s ⟨tid, .atomicSelect msgIdx lo hi sp⟩ = none)
    := by
  have hTi := (h.hThInv tid th hth).1
  rw [hPh] at hTi
  let ⟨htid, hsf, hmr, hst, f, hfr, hdef, hblk, hstmt, hsys, hLm⟩ := hTi
  let ⟨⟨o4, o5, o6, o7, o8, o9, o10, o11, hlocs⟩, h7⟩ := hLm
  have e7 : o7 = some w.val := by
    rw [hlocs] at h7; injection h7 with hs; injection hs
  subst e7
  cases w with
  | unlocked =>
    exact step_switch_common (newPh := .at7) h hth htid hsf hmr hst hfr hdef
      hsys (by rw [hblk]; rfl) (by rw [hstmt]; rfl) (by rw [hstmt]; rfl) rfl
      (by rw [hlocs]; rfl) (by rw [hlocs]; rfl) rfl rfl rfl
      ⟨⟨o4, o5, o6, some LockWord.unlocked.val, o8, o9, o10, o11, hlocs⟩,
        trivial⟩
      (by rw [hPh]; rfl) (by rw [hPh]; intro hx; nomatch hx)
      (fun hx => nomatch hx)
      (by
        rw [hPh]; intro hx
        cases hx with | inl a => nomatch a | inr b => nomatch b)
      (fun hx => nomatch hx)
  | locked =>
    exact step_switch_common (newPh := .at6) h hth htid hsf hmr hst hfr hdef
      hsys (by rw [hblk]; rfl) (by rw [hstmt]; rfl) (by rw [hstmt]; rfl) rfl
      (by rw [hlocs]; rfl) (by rw [hlocs]; rfl) rfl rfl rfl
      ⟨⟨o4, o5, o6, some LockWord.locked.val, o8, o9, o10, o11, hlocs⟩,
        trivial⟩
      (by rw [hPh]; rfl) (by rw [hPh]; intro hx; nomatch hx)
      (fun hx => nomatch hx)
      (by
        rw [hPh]; intro hx
        cases hx with | inl a => nomatch a | inr b => nomatch b)
      (fun hx => nomatch hx)
  | contended =>
    exact step_switch_common (newPh := .at6) h hth htid hsf hmr hst hfr hdef
      hsys (by rw [hblk]; rfl) (by rw [hstmt]; rfl) (by rw [hstmt]; rfl) rfl
      (by rw [hlocs]; rfl) (by rw [hlocs]; rfl) rfl rfl rfl
      ⟨⟨o4, o5, o6, some LockWord.contended.val, o8, o9, o10, o11, hlocs⟩,
        trivial⟩
      (by rw [hPh]; rfl) (by rw [hPh]; intro hx; nomatch hx)
      (fun hx => nomatch hx)
      (by
        rw [hPh]; intro hx
        cases hx with | inl a => nomatch a | inr b => nomatch b)
      (fun hx => nomatch hx)

private theorem step_at7 {s : ConcurrentState} {a1 a2 : Allocation}
    {e1 e2 : AllocConcExtra} {t0 t1 : ConcThreadState}
    {ph : ThreadId → ThreadPhase} {initMsgs : List AtomicMsgInterval}
    {topMsg : AtomicMsgInterval} {topWord : LockWord}
    {tid : ThreadId} {th : ConcThreadState}
    (h : FutexStateInv s a1 a2 e1 e2 t0 t1 ph initMsgs topMsg topWord)
    (hth : listGet? s.threads tid = some th) (hPh : ph tid = .at7) :
    (∃ s', tryConcStepV2 futexProg s ⟨tid, .stepNormal⟩ =
        some (.step s') ∧ FutexInv s') ∧
    (∀ msgIdx lo hi sp,
      tryConcStepV2 futexProg s ⟨tid, .atomicSelect msgIdx lo hi sp⟩ = none)
    := by
  have hTi := (h.hThInv tid th hth).1
  rw [hPh] at hTi
  let ⟨htid, hsf, hmr, hst, f, hfr, hdef, hblk, hstmt, hsys, hLm⟩ := hTi
  let ⟨⟨o4, o5, o6, o7, o8, o9, o10, o11, hlocs⟩, _⟩ := hLm
  have hbb : Trusted.MirSemantics.getElem? futexBody.basicBlocks f.blockIdx =
      some { statements := []
             terminator := .coreCall (.unsafeCellGet payloadTy)
               [.copy ⟨2, []⟩] ⟨9, []⟩ (some 8) .continue_ } := by
    rw [hblk]; rfl
  have hidx : Nat.beq f.stmtIdx 0 = true := by rw [hstmt]; rfl
  refine ⟨?_, fun _ _ _ _ =>
    try_call_atomicSelect_none hth hst hfr (by rw [hdef]; rfl)
      hbb hidx rfl rfl⟩
  have htry := try_call_at (p := futexProg) hth hst hfr (by rw [hdef]; rfl)
    hbb hidx rfl rfl
  let locs2 : List LocalSlot :=
    [.immediate (some .unit), .immediate (some (ptrTo 2)),
     .immediate (some (ptrTo 1)), .immediate (some (.optionVal none)),
     .immediate o4, .immediate o5, .immediate o6, .immediate o7,
     .immediate o8, .immediate (some (ptrTo 1)), .immediate o10,
     .immediate o11]
  have hL : LocalsShape f.locals :=
    ⟨o4, o5, o6, o7, o8, o9, o10, o11, hlocs⟩
  have hwp : writePlaceV2 mutexLocals f.locals s.mem ⟨9, []⟩ rawTy
      (ptrTo 1) = .ok (locs2, s.mem) := by
    rw [hlocs]; rfl
  have hacc7 : applyMemAccesses tid th.hbClocks.hbCur
      (operandsReadAccesses futexBody.locals f.locals s.mem [.copy ⟨2, []⟩])
      s.concExtras = .ok s.concExtras := by
    change applyMemAccesses tid th.hbClocks.hbCur
      (operandReadAccesses mutexLocals f.locals s.mem (.copy ⟨2, []⟩) ++ [])
      s.concExtras = .ok s.concExtras
    rw [accs_copy_cell hL]; rfl
  have hna := evalNonAtomic_unsafeCellGet_at (p := futexProg) (tid := tid)
    (s := s) (th := th) (frame := f) (body := futexBody)
    (inner := payloadTy) (argInner := payloadTy) (dstTy := rawTy)
    (dstId := 9) (target := 8) (ptr := ⟨some 1, 0, .isize⟩)
    (dstOpt := o9) (dstOpt1 := o9) (locals1 := f.locals) (locals2 := locs2)
    (mem1 := s.mem) (mem2 := s.mem) (ex1 := s.concExtras)
    hfr hsys (by rw [hdef]; rfl) hbb hidx (by rw [hstmt]; rfl) rfl
    (by rw [hlocs]; rfl) rfl (by rw [hlocs]; rfl) (evalArgs_cellGet hL)
    hacc7 (by rw [hlocs]; rfl) rfl (refValid_cell h.hMem h.hA1) hwp
  rw [hna] at htry
  refine ⟨_, htry, ?_⟩
  let f' : FrameState := { f with blockIdx := 8, stmtIdx := 0, locals := locs2 }
  let th0 : ConcThreadState := { th with frames := [f'] }
  have htf := tickSettle_fields th0
  refine pres_local_step (newPh := .at8_0) h hth ?_ htf.2.2.1
    (by rw [htf.2.2.2.2.2.2, htid]) (by rw [hPh]; rfl)
    (by rw [hPh]; intro hx; nomatch hx) (fun hx => nomatch hx)
    (by
      rw [hPh]; intro hx
      cases hx with | inl a => nomatch a | inr b => nomatch b)
  exact ⟨htf.1.trans htid, htf.2.2.2.2.2.1.trans hsf,
    htf.2.2.2.1.trans hmr, htf.2.2.2.2.1.trans hst,
    f', htf.2.1, hdef, rfl, rfl, hsys,
    ⟨⟨o4, o5, o6, o7, o8, some (ptrTo 1), o10, o11, rfl⟩, rfl⟩⟩

private theorem step_at8_0 {s : ConcurrentState} {a1 a2 : Allocation}
    {e1 e2 : AllocConcExtra} {t0 t1 : ConcThreadState}
    {ph : ThreadId → ThreadPhase} {initMsgs : List AtomicMsgInterval}
    {topMsg : AtomicMsgInterval} {topWord : LockWord}
    {tid : ThreadId} {th : ConcThreadState}
    (h : FutexStateInv s a1 a2 e1 e2 t0 t1 ph initMsgs topMsg topWord)
    (hth : listGet? s.threads tid = some th) (hPh : ph tid = .at8_0) :
    (∃ s', tryConcStepV2 futexProg s ⟨tid, .stepNormal⟩ =
        some (.step s') ∧ FutexInv s') ∧
    (∀ msgIdx lo hi sp,
      tryConcStepV2 futexProg s ⟨tid, .atomicSelect msgIdx lo hi sp⟩ = none)
    := by
  have hTi := (h.hThInv tid th hth).1
  rw [hPh] at hTi
  let ⟨htid, hsf, hmr, hst, f, hfr, hdef, hblk, hstmt, hsys, hLm⟩ := hTi
  let ⟨⟨o4, o5, o6, o7, o8, o9, o10, o11, hlocs⟩, h9⟩ := hLm
  have e9 : o9 = some (ptrTo 1) := by
    rw [hlocs] at h9; injection h9 with hs; injection hs
  subst e9
  have hbb : Trusted.MirSemantics.getElem? futexBody.basicBlocks f.blockIdx =
      some { statements := [.assign ⟨9, [.deref]⟩ (.use (payloadOp 7))]
             terminator := .coreCall (.atomicSwap wordTy)
               [.copy ⟨1, []⟩, wordOp 0, ordRelease] ⟨10, []⟩ (some 9)
               .continue_ } := by rw [hblk]; rfl
  have hidx : Nat.beq f.stmtIdx 1 = false := by rw [hstmt]; rfl
  refine ⟨?_, fun _ _ _ _ =>
    try_stmt_atomicSelect_none hth hst hfr (by rw [hdef]; rfl) hbb hidx⟩
  have htry := try_stmt_at (p := futexProg) hth hst hfr (by rw [hdef]; rfl)
    hbb hidx
  have hNoRace : ∀ k, k < 8 →
      let cell := getCellClock e1 (0 + k)
      hbPairLe cell.naWrite th.hbClocks.hbCur = true ∧
      hbLe cell.naRead th.hbClocks.hbCur = true ∧
      (match cell.atomicOps with
       | none => true
       | some ao => hbLe ao.writeVec th.hbClocks.hbCur &&
           hbLe ao.readVec th.hbClocks.hbCur) = true := by
    intro k hk
    have hk' : 0 + k < 8 := by rw [Nat.zero_add]; exact hk
    have hp := h.hPayload (0 + k) hk'
    refine ⟨hp.2.2.1 tid th hth (by rw [hPh]; rfl), ?_, ?_⟩
    · rw [hp.1]; rfl
    · rw [hp.2.1]
  let ⟨e1', hwr, he1'id, hin, _⟩ :=
    applyNaWriteRange_ok_of_no_race (tid := tid) (hbCur := th.hbClocks.hbCur)
      (off := 0) (sz := 8) (extra := e1) hNoRace
  have hGet1 : getExtra s.concExtras 1 = e1 := by
    rw [h.hExtras, ← h.hE1Id]; exact getExtra_two_0
  have hwr' : applyNaWriteRange tid th.hbClocks.hbCur 0 8
      (getExtra s.concExtras 1) = .ok e1' := by rw [hGet1]; exact hwr
  have hdest : resolvePlaceDestV2 mutexLocals f.locals s.mem ⟨9, [.deref]⟩
      payloadTy =
      .ok (.deref payloadTy { size := 8, alignLog2 := 3 }
        ⟨some 1, 0, .isize⟩) := by rw [hlocs]; rfl
  have hrv : evalRvalueV2 mutexLocals f.locals s.mem payloadTy
      (.use (payloadOp 7)) [] =
      .ok (.scalar ⟨.i64, false, BitVec.ofNat 128 7⟩, f.locals, s.mem) := by
    rw [hlocs]; rfl
  have hna := assign_deref_const_at (p := futexProg) (tid := tid) (s := s)
    (th := th) (frame := f) (body := futexBody) (ptrId := 9)
    (c := ⟨payloadTy, .scalar (BitVec.ofNat 128 7)⟩)
    (ptrTy := rawTy) (dstTy := payloadTy) (pt := payloadTy)
    (ptrOpt := some (ptrTo 1)) (lay := { size := 8, alignLog2 := 3 })
    (pv := ⟨some 1, 0, .isize⟩) (aid := 1)
    (val := .scalar ⟨.i64, false, BitVec.ofNat 128 7⟩)
    (ex' := e1') (locals2 := f.locals)
    (mem2 := { s.mem with allocations :=
      [{ a1 with bytes := payload7Bytes }, a2] })
    hfr hsys (by rw [hdef]; rfl) hbb hidx (by rw [hstmt]; rfl) rfl
    (by rw [hlocs]; rfl) rfl hdest rfl hwr' hrv
    (writePlace_payload7 h.hMem h.hA1)
  rw [hna] at htry
  refine ⟨_, htry, ?_⟩
  let th0 : ConcThreadState :=
    { th with frames := [{ f with stmtIdx := f.stmtIdx + 1 }] }
  have htf := tickSettle_fields th0
  refine pres_payload_write h hth hPh (he1'id.trans h.hE1Id) hin ?_
    htf.2.2.1 (by rw [htf.2.2.2.2.2.2, htid])
  exact ⟨htf.1.trans htid, htf.2.2.2.2.2.1.trans hsf,
    htf.2.2.2.1.trans hmr, htf.2.2.2.2.1.trans hst,
    { f with stmtIdx := f.stmtIdx + 1 }, htf.2.1, hdef, hblk,
    (by rw [hstmt]; rfl), hsys,
    ⟨⟨o4, o5, o6, o7, o8, some (ptrTo 1), o10, o11, hlocs⟩, trivial⟩⟩

private theorem step_at9 {s : ConcurrentState} {a1 a2 : Allocation}
    {e1 e2 : AllocConcExtra} {t0 t1 : ConcThreadState}
    {ph : ThreadId → ThreadPhase} {initMsgs : List AtomicMsgInterval}
    {topMsg : AtomicMsgInterval} {topWord : LockWord}
    {tid : ThreadId} {th : ConcThreadState} {w : LockWord}
    (h : FutexStateInv s a1 a2 e1 e2 t0 t1 ph initMsgs topMsg topWord)
    (hth : listGet? s.threads tid = some th) (hPh : ph tid = .at9 w) :
    (∃ s', tryConcStepV2 futexProg s ⟨tid, .stepNormal⟩ =
        some (.step s') ∧ FutexInv s') ∧
    (∀ msgIdx lo hi sp,
      tryConcStepV2 futexProg s ⟨tid, .atomicSelect msgIdx lo hi sp⟩ = none)
    := by
  have hTi := (h.hThInv tid th hth).1
  rw [hPh] at hTi
  let ⟨htid, hsf, hmr, hst, f, hfr, hdef, hblk, hstmt, hsys, hLm⟩ := hTi
  let ⟨⟨o4, o5, o6, o7, o8, o9, o10, o11, hlocs⟩, h10⟩ := hLm
  have e10 : o10 = some w.val := by
    rw [hlocs] at h10; injection h10 with hs; injection hs
  subst e10
  cases w with
  | contended =>
    exact step_switch_common (newPh := .at10) h hth htid hsf hmr hst hfr hdef
      hsys (by rw [hblk]; rfl) (by rw [hstmt]; rfl) (by rw [hstmt]; rfl) rfl
      (by rw [hlocs]; rfl) (by rw [hlocs]; rfl) rfl rfl rfl
      ⟨⟨o4, o5, o6, o7, o8, o9, some LockWord.contended.val, o11, hlocs⟩,
        trivial⟩
      (by rw [hPh]; rfl) (by rw [hPh]; intro hx; nomatch hx)
      (fun hx => nomatch hx) (fun _ => Or.inr rfl) (fun hx => nomatch hx)
  | unlocked =>
    exact step_switch_common (newPh := .at11) h hth htid hsf hmr hst hfr hdef
      hsys (by rw [hblk]; rfl) (by rw [hstmt]; rfl) (by rw [hstmt]; rfl) rfl
      (by rw [hlocs]; rfl) (by rw [hlocs]; rfl) rfl rfl rfl
      ⟨⟨o4, o5, o6, o7, o8, o9, some LockWord.unlocked.val, o11, hlocs⟩,
        trivial⟩
      (by rw [hPh]; rfl) (by rw [hPh]; intro hx; nomatch hx)
      (fun hx => nomatch hx)
      (by
        rw [hPh]; intro hx
        cases hx with | inl a => nomatch a | inr b => nomatch b)
      (fun hx => nomatch hx)
  | locked =>
    exact step_switch_common (newPh := .at11) h hth htid hsf hmr hst hfr hdef
      hsys (by rw [hblk]; rfl) (by rw [hstmt]; rfl) (by rw [hstmt]; rfl) rfl
      (by rw [hlocs]; rfl) (by rw [hlocs]; rfl) rfl rfl rfl
      ⟨⟨o4, o5, o6, o7, o8, o9, some LockWord.locked.val, o11, hlocs⟩,
        trivial⟩
      (by rw [hPh]; rfl) (by rw [hPh]; intro hx; nomatch hx)
      (fun hx => nomatch hx)
      (by
        rw [hPh]; intro hx
        cases hx with | inl a => nomatch a | inr b => nomatch b)
      (fun hx => nomatch hx)

private theorem step_at11 {s : ConcurrentState} {a1 a2 : Allocation}
    {e1 e2 : AllocConcExtra} {t0 t1 : ConcThreadState}
    {ph : ThreadId → ThreadPhase} {initMsgs : List AtomicMsgInterval}
    {topMsg : AtomicMsgInterval} {topWord : LockWord}
    {tid : ThreadId} {th : ConcThreadState}
    (h : FutexStateInv s a1 a2 e1 e2 t0 t1 ph initMsgs topMsg topWord)
    (hth : listGet? s.threads tid = some th) (hPh : ph tid = .at11) :
    (∃ s', tryConcStepV2 futexProg s ⟨tid, .stepNormal⟩ =
        some (.step s') ∧ FutexInv s') ∧
    (∀ msgIdx lo hi sp,
      tryConcStepV2 futexProg s ⟨tid, .atomicSelect msgIdx lo hi sp⟩ = none)
    := by
  have hTi := (h.hThInv tid th hth).1
  rw [hPh] at hTi
  let ⟨htid, hsf, hmr, hst, f, hfr, hdef, hblk, hstmt, hsys, hLm⟩ := hTi
  let ⟨hL, _⟩ := hLm
  have hbb : Trusted.MirSemantics.getElem? futexBody.basicBlocks f.blockIdx =
      some { statements := [], terminator := .return_ } := by rw [hblk]; rfl
  have hidx : Nat.beq f.stmtIdx 0 = true := by rw [hstmt]; rfl
  refine ⟨?_, fun _ _ _ _ =>
    try_return_atomicSelect_none hth hst hfr (by rw [hdef]; rfl) hbb hidx rfl⟩
  have htry := try_return_at (p := futexProg) hth hst hfr (by rw [hdef]; rfl)
    hbb hidx rfl
  let ⟨o4, o5, o6, o7, o8, o9, o10, o11, hlocs⟩ := hL
  have hna := evalNonAtomic_return_unit_at (p := futexProg) (tid := tid)
    (s := s) (th := th) (frame := f) (body := futexBody)
    hfr hsys (by rw [hdef]; rfl) hbb hidx (by rw [hstmt]; rfl) rfl rfl rfl
    (by rw [hlocs]; rfl)
    (dealloc_locsShape ⟨o4, o5, o6, o7, o8, o9, o10, o11, hlocs⟩)
  rw [hna] at htry
  refine ⟨_, htry, ?_⟩
  let out : TerminalOut := .returned
    ⟨.unit, extractReturnMemoryV2 s.callerMem s.mem f.locals⟩
  let th0 : ConcThreadState := { th with frames := [], status := .finished out }
  have htf := tickSettle_fields th0
  refine pres_local_step (newPh := .finished) h hth ?_ htf.2.2.1
    (by rw [htf.2.2.2.2.2.2, htid]) (by rw [hPh]; rfl)
    (by rw [hPh]; intro hx; nomatch hx) (fun hx => nomatch hx)
    (by
      rw [hPh]; intro hx
      cases hx with | inl a => nomatch a | inr b => nomatch b)
  exact ⟨htf.1.trans htid, htf.2.2.2.2.2.1.trans hsf,
    htf.2.2.2.1.trans hmr, htf.2.1, out, htf.2.2.2.2.1⟩

private theorem resume_waiter_ok {wth : ConcThreadState} {tid : ThreadId}
    {mem : MemoryState} {extras : List AllocConcExtra} {ret : Bool}
    (hInv : ThreadInv tid .waiting wth) :
    ∃ wth', resumeFutexWaitV2 futexProg wth ret mem extras =
        .ok (wth', mem, extras) ∧
      ThreadInv tid .at2 wth' ∧ wth'.moCur = wth.moCur := by
  let ⟨htid, hsf, hmr, hst, f, hfr, hdef, hblk, hstmt, hsys, hL⟩ := hInv
  let ⟨o4, o5, o6, o7, o8, o9, o10, o11, hlocs⟩ := hL
  let locs2 : List LocalSlot :=
    [.immediate (some .unit), .immediate (some (ptrTo 2)),
     .immediate (some (ptrTo 1)), .immediate (some (.optionVal none)),
     .immediate o4, .immediate o5, .immediate o6, .immediate o7,
     .immediate (some (.bool ret)), .immediate o9, .immediate o10,
     .immediate o11]
  have hbb : Trusted.MirSemantics.getElem? futexBody.basicBlocks f.blockIdx =
      some { statements := []
             terminator := .osSync .futexWait
               [.copy ⟨1, []⟩, wordOp 2, .copy ⟨3, []⟩]
               ⟨8, []⟩ (some 2) .continue_ } := by rw [hblk]; rfl
  have hwrite := writeCallResultV2_local_imm_at (body := futexBody) (frame := f)
    (mem := mem) (locals1 := f.locals) (locals2 := locs2) (dstId := 8)
    (dstTy := .bool) (dstOpt := o8) (val := .bool ret) (bbNext := 2)
    rfl rfl rfl (by rw [hlocs]; rfl) (by rw [hlocs]; rfl)
  have hres := resumeFutexWaitV2_at (p := futexProg) (wth := wth)
    (addr := futexAddr) (frame := f) (rest := []) (body := futexBody)
    (ret := ret) (mem := mem) (extras := extras)
    hst hfr (by rw [hdef]; rfl) hbb (by rw [hstmt]; rfl) rfl hwrite rfl
  refine ⟨_, hres, ?_, rfl⟩
  exact ⟨htid, hsf, hmr, rfl,
    { f with blockIdx := 2, stmtIdx := 0, locals := locs2 }, rfl, hdef,
    rfl, rfl, hsys,
    ⟨⟨o4, o5, o6, o7, some (.bool ret), o9, o10, o11, rfl⟩, trivial⟩⟩

private theorem step_waiting {s : ConcurrentState} {a1 a2 : Allocation}
    {e1 e2 : AllocConcExtra} {t0 t1 : ConcThreadState}
    {ph : ThreadId → ThreadPhase} {initMsgs : List AtomicMsgInterval}
    {topMsg : AtomicMsgInterval} {topWord : LockWord}
    {tid : ThreadId} {th : ConcThreadState}
    (h : FutexStateInv s a1 a2 e1 e2 t0 t1 ph initMsgs topMsg topWord)
    (hth : listGet? s.threads tid = some th) (hPh : ph tid = .waiting) :
    (∃ s', tryConcStepV2 futexProg s ⟨tid, .stepNormal⟩ =
        some (.step s') ∧ FutexInv s') ∧
    (∀ msgIdx lo hi sp,
      tryConcStepV2 futexProg s ⟨tid, .atomicSelect msgIdx lo hi sp⟩ = none)
    := by
  have hTi := (h.hThInv tid th hth).1
  rw [hPh] at hTi
  have hst := hTi.2.2.2.1
  refine ⟨?_, fun _ _ _ _ => try_waiting_atomicSelect_none hth hst⟩
  let ⟨th', hres, hTh', hMo⟩ :=
    resume_waiter_ok (mem := s.mem) (extras := s.concExtras) (ret := false) hTi
  have htry := try_spurious_at (p := futexProg) hth hst
  rw [spurious_wake_at hres] at htry
  exact ⟨_, htry, pres_spurious_wake h hth hPh hTh' hMo⟩

private theorem step_at10 {s : ConcurrentState} {a1 a2 : Allocation}
    {e1 e2 : AllocConcExtra} {t0 t1 : ConcThreadState}
    {ph : ThreadId → ThreadPhase} {initMsgs : List AtomicMsgInterval}
    {topMsg : AtomicMsgInterval} {topWord : LockWord}
    {tid : ThreadId} {th : ConcThreadState}
    (h : FutexStateInv s a1 a2 e1 e2 t0 t1 ph initMsgs topMsg topWord)
    (hth : listGet? s.threads tid = some th) (hPh : ph tid = .at10) :
    (∃ s', tryConcStepV2 futexProg s ⟨tid, .stepNormal⟩ =
        some (.step s') ∧ FutexInv s') ∧
    (∀ msgIdx lo hi sp,
      tryConcStepV2 futexProg s ⟨tid, .atomicSelect msgIdx lo hi sp⟩ = none)
    := by
  have hTi := (h.hThInv tid th hth).1
  rw [hPh] at hTi
  let ⟨htid, hsf, hmr, hst, f, hfr, hdef, hblk, hstmt, hsys, hLm⟩ := hTi
  let ⟨hL, _⟩ := hLm
  let ⟨o4, o5, o6, o7, o8, o9, o10, o11, hlocs⟩ := hL
  have hL' : LocalsShape f.locals :=
    ⟨o4, o5, o6, o7, o8, o9, o10, o11, hlocs⟩
  have hbb : Trusted.MirSemantics.getElem? futexBody.basicBlocks f.blockIdx =
      some { statements := []
             terminator := .osSync .futexWake [.copy ⟨1, []⟩] ⟨11, []⟩
               (some 11) .continue_ } := by rw [hblk]; rfl
  have hidx : Nat.beq f.stmtIdx 0 = true := by rw [hstmt]; rfl
  have href := refValid_atom h.hMem h.hA1 h.hA2
  have hlive := lookupLive_a2 h.hMem h.hA1 h.hA2
  have hargs := evalArgs_wake (mem := s.mem) hL'
  have haccs : operandsReadAccesses futexBody.locals f.locals s.mem
      [.copy ⟨1, []⟩] = [] := by
    change operandReadAccesses mutexLocals f.locals s.mem
      (.copy ⟨1, []⟩) ++ [] = []
    rw [accs_copy_atom hL']; rfl
  refine ⟨?_, fun msgIdx lo hi sp => by
    rw [try_osSync_at hth hst hfr (by rw [hdef]; rfl) hbb hidx rfl]
    exact osSync_wake_atomicSelect_none hargs rfl rfl href rfl rfl⟩
  have htry := try_osSync_at (p := futexProg) (act := .stepNormal) hth hst hfr
    (by rw [hdef]; rfl) hbb hidx rfl
  rw [osSync_wake_at hargs rfl rfl href rfl rfl hlive, haccs] at htry
  change tryConcStepV2 futexProg s ⟨tid, .stepNormal⟩ =
    some (evalFutexWakeV2 futexProg tid futexBody f s th f.locals []
      ⟨11, []⟩ (some 11) s.mem futexAddr) at htry
  cases h.hWaiters with
  | inl hnone =>
    let locs2 : List LocalSlot :=
      [.immediate (some .unit), .immediate (some (ptrTo 2)),
       .immediate (some (ptrTo 1)), .immediate (some (.optionVal none)),
       .immediate o4, .immediate o5, .immediate o6, .immediate o7,
       .immediate o8, .immediate o9, .immediate o10,
       .immediate (some (.bool false))]
    have hwr := writeCallResultV2_local_imm_at (body := futexBody) (frame := f)
      (mem := s.mem) (locals1 := f.locals) (locals2 := locs2) (dstId := 11)
      (dstTy := .bool) (dstOpt := o11) (val := .bool false) (bbNext := 11)
      rfl rfl rfl (by rw [hlocs]; rfl) (by rw [hlocs]; rfl)
    rw [futexWake_no_waiter_at hnone.2,
      finishAtomicConcStepV2_empty_accs_at hwr] at htry
    refine ⟨_, htry, ?_⟩
    let f' : FrameState :=
      { f with blockIdx := 11, stmtIdx := 0, locals := locs2 }
    have hTh' : ThreadInv tid .at11
        (tickThreadHb { th with frames := f' :: th.frames.drop 1 }) := by
      rw [hfr]
      exact ⟨htid, hsf, hmr, hst, f', rfl, hdef, rfl, rfl, hsys,
        ⟨⟨o4, o5, o6, o7, o8, o9, o10, some (.bool false), rfl⟩,
          trivial⟩⟩
    exact pres_wake_none h hth hPh hnone.2 hTh' rfl
  | inr hsome =>
    let ⟨w, hw, hww, _, hws⟩ := hsome
    have hneWT : w ≠ tid := fun e => by rw [e, hPh] at hww; nomatch hww
    have hneB : Nat.beq w tid = false := nat_beq_ne_ w tid hneWT
    have ⟨wth, hwth⟩ : ∃ wth, listGet? s.threads w = some wth := by
      rw [h.hThreads]
      cases lt2_cases w hw with
      | inl e0 => subst e0; exact ⟨t0, rfl⟩
      | inr e1 => subst e1; exact ⟨t1, rfl⟩
    have hWInv := (h.hThInv w wth hwth).1
    rw [hww] at hWInv
    let slotRel : FutexSlot :=
      { moView :=
          moViewJoin (getFutexSlot s.futexTable futexAddr).moView th.moCur
        hbClock := th.hbClocks.hbCur
        waiters := [w] }
    have hAcqInv : ThreadInv w .waiting (futexAcquireSlot slotRel wth) :=
      hWInv
    let ⟨wth', hres, hWth', hMoW⟩ :=
      resume_waiter_ok (mem := s.mem) (extras := s.concExtras) (ret := true)
        hAcqInv
    let locs2 : List LocalSlot :=
      [.immediate (some .unit), .immediate (some (ptrTo 2)),
       .immediate (some (ptrTo 1)), .immediate (some (.optionVal none)),
       .immediate o4, .immediate o5, .immediate o6, .immediate o7,
       .immediate o8, .immediate o9, .immediate o10,
       .immediate (some (.bool true))]
    have hwr := writeCallResultV2_local_imm_at (body := futexBody) (frame := f)
      (mem := s.mem) (locals1 := f.locals) (locals2 := locs2) (dstId := 11)
      (dstTy := .bool) (dstOpt := o11) (val := .bool true) (bbNext := 11)
      rfl rfl rfl (by rw [hlocs]; rfl) (by rw [hlocs]; rfl)
    rw [futexWake_head_at hws hneB hwth hres,
      finishAtomicConcStepV2_empty_accs_at hwr] at htry
    refine ⟨_, htry, ?_⟩
    let f' : FrameState :=
      { f with blockIdx := 11, stmtIdx := 0, locals := locs2 }
    have hTh' : ThreadInv tid .at11
        (tickThreadHb { th with frames := f' :: th.frames.drop 1 }) := by
      rw [hfr]
      exact ⟨htid, hsf, hmr, hst, f', rfl, hdef, rfl, rfl, hsys,
        ⟨⟨o4, o5, o6, o7, o8, o9, o10, some (.bool true), rfl⟩,
          trivial⟩⟩
    have hMoW' : DenseLe (moViewGet wth'.moCur futexAddr) topMsg.toTs := by
      rw [hMoW]
      exact denseLe_moViewGet_join_lub (h.hThInv w wth hwth).2
        (denseLe_moViewGet_join_lub h.hSlotUb (h.hThInv tid th hth).2)
    exact pres_wake_head h hth hwth hneWT hPh hww hTh' rfl hWth' hMoW'

/-! ### 4.2 Atomic and `futex_wait` Step & Enabling Lemmas -/

private theorem getExtra_e2 {s : ConcurrentState} {e1 e2 : AllocConcExtra}
    (hex : s.concExtras = [e1, e2]) (he1 : e1.allocId = 1)
    (he2 : e2.allocId = 2) : getExtra s.concExtras 2 = e2 := by
  rw [hex, ← he2]
  exact getExtra_two_1 (by rw [he1, he2]; rfl)

private theorem load_orc11_futex {s : ConcurrentState} {a1 a2 : Allocation}
    {e1 e2 : AllocConcExtra} {t0 t1 : ConcThreadState}
    {ph : ThreadId → ThreadPhase} {initMsgs : List AtomicMsgInterval}
    {topMsg : AtomicMsgInterval} {topWord : LockWord}
    {tid : ThreadId} {th : ConcThreadState} {msgIdx : Nat}
    (h : FutexStateInv s a1 a2 e1 e2 t0 t1 ph initMsgs topMsg topWord)
    (hsf : th.scFenced = false) :
    ∃ ex2 pool,
      ex2.allocId = 2 ∧ FutexCellOk ex2 ∧ findPool ex2 0 4 = some pool ∧
      pool.msgs = initMsgs ++ [topMsg] ∧
      applyAtomicLoadGated tid .relaxed 2 0 4 msgIdx s th =
        match listGet? pool.msgs msgIdx with
        | none => none
        | some msg =>
          if !DenseTime.le (moViewGet th.moCur futexAddr) msg.toTs then none
          else
            let th' := { th with
              moCur := moViewSet th.moCur futexAddr msg.toTs
              moAcq := moViewJoin th.moAcq msg.relMoView
              sHbAcq := moViewJoin th.sHbAcq msg.sRel
              hbClocks := { th.hbClocks with
                hbFenceAcq := hbJoin th.hbClocks.hbFenceAcq msg.relHbClock }
              scMixed := true }
            some (Except.ok (msg.bytes,
              setExtra s.concExtras (bumpHighWaterRange ex2 0 4 msg.toTs),
              th', s.sGlobalSc)) := by
  rw [applyAtomicLoadGated_nonSc_eq (inv_scAnyFenced h) hsf rfl]
  let ⟨ex1, hrr, hid1, hp1, hw1, hc1⟩ :=
    applyAtomicReadRange_futex_ok tid th.hbClocks.hbCur h.hE2Cell
  have hprep := ensureSeededPool_futex a2 hp1 hw1 hc1
  let ex2 := (ensureSeededPool a2 ex1 0 4).1
  let pool := (ensureSeededPool a2 ex1 0 4).2
  have hpoolMsgs : pool.msgs = initMsgs ++ [topMsg] := by
    dsimp only [pool]
    rw [hprep.1]
    exact h.hMsgs
  refine ⟨ex2, pool, hprep.2.2.2.1.trans (hid1.trans h.hE2Id),
    hprep.2.2.2.2.1, hprep.2.2.2.2.2, hpoolMsgs, ?_⟩
  unfold applyAtomicLoadOrc11
  rw [lookupLive_a2 h.hMem h.hA1 h.hA2,
    getExtra_e2 h.hExtras h.hE1Id h.hE2Id, hrr]
  dsimp only [prepareAtomicPool]
  change (match listGet? pool.msgs msgIdx with
    | none => none
    | some msg =>
      if (!DenseTime.le (moViewGet th.moCur futexAddr) msg.toTs || !true) =
          true then none
      else
        let (th', sGlobalSc') :=
          applyLoadViewUpdate .relaxed futexAddr msg s.sGlobalSc th
        some (Except.ok (msg.bytes,
          setExtra s.concExtras (bumpHighWaterRange ex2 0 4 msg.toTs),
          th', sGlobalSc'))) = _
  cases listGet? pool.msgs msgIdx with
  | none => rfl
  | some msg =>
    dsimp only
    cases hle : DenseTime.le (moViewGet th.moCur futexAddr) msg.toTs with
    | false => rfl
    | true =>
      dsimp only [Bool.not_true, Bool.false_or, applyLoadViewUpdate,
        AtomicOrdering.beq]
      cases th.scMixed with
      | true => rfl
      | false => rfl

private theorem step_at2 {s : ConcurrentState} {a1 a2 : Allocation}
    {e1 e2 : AllocConcExtra} {t0 t1 : ConcThreadState}
    {ph : ThreadId → ThreadPhase} {initMsgs : List AtomicMsgInterval}
    {topMsg : AtomicMsgInterval} {topWord : LockWord}
    {tid : ThreadId} {th : ConcThreadState}
    (h : FutexStateInv s a1 a2 e1 e2 t0 t1 ph initMsgs topMsg topWord)
    (hth : listGet? s.threads tid = some th) (hPh : ph tid = .at2) :
    (∀ act r, tryConcStepV2 futexProg s ⟨tid, act⟩ = some r →
      ∃ s', r = .step s' ∧ FutexInv s') ∧
    HasEnabledConcAction (tryConcStepV2 futexProg) s tid := by
  have hTi := (h.hThInv tid th hth).1
  rw [hPh] at hTi
  let ⟨htid, hsf, hmr, hst, f, hfr, hdef, hblk, hstmt, hsys, hLm⟩ := hTi
  let ⟨⟨o4, o5, o6, o7, o8, o9, o10, o11, hlocs⟩, _⟩ := hLm
  have hL : LocalsShape f.locals :=
    ⟨o4, o5, o6, o7, o8, o9, o10, o11, hlocs⟩
  have hbb : Trusted.MirSemantics.getElem? futexBody.basicBlocks f.blockIdx =
      some { statements := []
             terminator := .coreCall (.atomicLoad wordTy)
               [.copy ⟨1, []⟩, ordRelaxed] ⟨6, []⟩ (some 3)
               .continue_ } := by
    rw [hblk]; rfl
  have hidx : Nat.beq f.stmtIdx 0 = true := by rw [hstmt]; rfl
  have hargs := evalArgs_load (mem := s.mem) hL
  have href := refValid_atom h.hMem h.hA1 h.hA2
  have haccs : operandsReadAccesses futexBody.locals f.locals s.mem
      [.copy ⟨1, []⟩, ordRelaxed] = [] := by
    change operandReadAccesses mutexLocals f.locals s.mem (.copy ⟨1, []⟩) ++
      [] = []
    rw [accs_copy_atom hL]; rfl
  have hRun : ∀ msgIdx lo hi sp,
      (tryConcStepV2 futexProg s ⟨tid, .atomicSelect msgIdx lo hi sp⟩ =
        none) ∨
      (∃ s', tryConcStepV2 futexProg s
          ⟨tid, .atomicSelect msgIdx lo hi sp⟩ =
        some (.step s') ∧ FutexInv s') := by
    intro msgIdx lo hi sp
    rw [try_atomic_at hth hst hfr (by rw [hdef]; rfl) hbb hidx rfl rfl]
    let ⟨ex2, pool, hex2id, hex2c, hex2p, hpm, hloadEq⟩ :=
      load_orc11_futex (tid := tid) (msgIdx := msgIdx) h hsf
    cases hmg : listGet? pool.msgs msgIdx with
    | none =>
      rw [hmg] at hloadEq
      exact Or.inl (atomic_load_none_at hargs rfl rfl rfl href rfl rfl hloadEq)
    | some msg =>
      rw [hmg] at hloadEq
      dsimp only at hloadEq
      cases hle : DenseTime.le (moViewGet th.moCur futexAddr) msg.toTs with
      | false =>
        rw [hle] at hloadEq
        exact Or.inl
          (atomic_load_none_at hargs rfl rfl rfl href rfl rfl hloadEq)
      | true =>
        rw [hle] at hloadEq
        have hmem : msg ∈ initMsgs ++ [topMsg] := by
          rw [← hpm]; exact listGet?_mem hmg
        let ⟨_, ⟨w, hmw⟩, htoLe, _⟩ := h.hMsgProps msg hmem
        have hdec : decodeValV2 profileV2TargetEndian wordTy msg.bytes =
            .ok (some w.val) := by rw [hmw]; exact lockWord_decode w
        let locs2 : List LocalSlot :=
          [.immediate (some .unit), .immediate (some (ptrTo 2)),
           .immediate (some (ptrTo 1)), .immediate (some (.optionVal none)),
           .immediate o4, .immediate o5, .immediate (some w.val),
           .immediate o7, .immediate o8, .immediate o9, .immediate o10,
           .immediate o11]
        have hwr := writeCallResultV2_local_imm_at (body := futexBody)
          (frame := f) (mem := s.mem) (locals1 := f.locals) (locals2 := locs2)
          (dstId := 6) (dstTy := wordTy) (dstOpt := o6) (val := w.val)
          (bbNext := 3) rfl rfl (lockWord_checkVal w)
          (by rw [hlocs]; rfl) (by rw [hlocs]; rfl)
        have hstep := atomic_load_at (dst := ⟨6, []⟩) (target := some 3)
          (lo := lo) (hi := hi) (sp := sp) hargs rfl rfl rfl href rfl rfl
          hloadEq hdec
        rw [haccs, finishAtomicConcStepV2_empty_accs_at hwr] at hstep
        refine Or.inr ⟨_, hstep, ?_⟩
        have hbh := bumpHighWaterRange_id ex2 0 4 msg.toTs
        let f' : FrameState :=
          { f with blockIdx := 3, stmtIdx := 0, locals := locs2 }
        have hTh' : ThreadInv tid (.at3 w)
            (tickThreadHb {
              { th with
                moCur := moViewSet th.moCur futexAddr msg.toTs
                moAcq := moViewJoin th.moAcq msg.relMoView
                sHbAcq := moViewJoin th.sHbAcq msg.sRel
                hbClocks := { th.hbClocks with
                  hbFenceAcq := hbJoin th.hbClocks.hbFenceAcq msg.relHbClock }
                scMixed := true } with frames := f' :: th.frames.drop 1 }) := by
          rw [hfr]
          exact ⟨htid, hsf, hmr, hst, f', rfl, hdef, rfl, rfl, hsys,
            ⟨⟨o4, o5, some w.val, o7, o8, o9, o10, o11, rfl⟩, rfl⟩⟩
        have hMo' : DenseLe (moViewGet (moViewSet th.moCur futexAddr msg.toTs)
            futexAddr) topMsg.toTs :=
          denseLe_moViewGet_set_lub (h.hThInv tid th hth).2 (fun _ => htoLe)
        exact pres_load_active (newPh := .at3 w) h hth
          (hbh.1.trans hex2id)
          (futexCell_of_same_clocks hbh.2.2.1 hbh.2.2.2 hex2c)
          (by rw [findPool_eq_of_pools hbh.2.1]; exact hex2p) hpm hTh' hMo'
          (by rw [hPh]; rfl) rfl (by rw [hPh]; intro hx; nomatch hx)
          (fun hx => nomatch hx)
          ⟨(by rw [hPh]; intro hx; nomatch hx),
           (by rw [hPh]; intro hx; nomatch hx)⟩
  refine ⟨fun act r htry => ?_, ?_⟩
  · cases act with
    | stepNormal =>
      rw [try_atomic_at hth hst hfr (by rw [hdef]; rfl) hbb hidx rfl rfl,
        atomic_load_stepNormal_none hargs rfl rfl rfl href rfl rfl] at htry
      nomatch htry
    | atomicSelect msgIdx lo hi sp =>
      cases hRun msgIdx lo hi sp with
      | inl hnone => rw [hnone] at htry; nomatch htry
      | inr hok =>
        let ⟨s', hstep, hInv'⟩ := hok
        rw [hstep] at htry
        exact ⟨s', (Option.some.inj htry).symm, hInv'⟩
  · refine ⟨.atomicSelect initMsgs.length .bot .bot false, ?_⟩
    rw [try_atomic_at hth hst hfr (by rw [hdef]; rfl) hbb hidx rfl rfl]
    let ⟨ex2, pool, _, _, _, hpm, hloadEq⟩ :=
      load_orc11_futex (tid := tid) (msgIdx := initMsgs.length) h hsf
    have hlast : listGet? pool.msgs initMsgs.length = some topMsg := by
      rw [hpm]; exact listGet?_append_last initMsgs topMsg
    have hle : DenseTime.le (moViewGet th.moCur futexAddr) topMsg.toTs =
        true := (h.hThInv tid th hth).2
    rw [hlast] at hloadEq
    dsimp only at hloadEq
    rw [hle] at hloadEq
    have hdec : decodeValV2 profileV2TargetEndian wordTy topMsg.bytes =
        .ok (some topWord.val) := by
      rw [h.hTopBytes]; exact lockWord_decode topWord
    rw [atomic_load_at hargs rfl rfl rfl href rfl rfl hloadEq hdec]
    rfl

private theorem osSync_wait_none_at {p : Program} {tid : ThreadId}
    {body : Body} {frame : FrameState} {s : ConcurrentState}
    {th : ConcThreadState} {args : List Operand} {dst : Place} {target}
    {msgIdx} {lo t f} {inner expTy dstTy : MirTy} {ptr : PtrVal}
    {expVal : Val} {x : MirTy × Val} {locals1 : List LocalSlot}
    {mem1 : MemoryState} {aid : AllocId} {lay : LayoutData}
    (hargs : evalArgOperandsV2 body.locals frame.locals s.mem args =
      .ok ([(.ref .shared (.atomic inner), .ptr ptr), (expTy, expVal), x],
        locals1, mem1))
    (hdst : placeStaticTyV2 body.locals dst = some dstTy)
    (hty : (!MirTy.beq inner futexWordTyV2 || !MirTy.beq expTy inner ||
      !MirTy.beq dstTy .bool) = false)
    (href : refValidInMem mem1 .shared (.atomic inner) (.ptr ptr) = .ok ())
    (haid : ptr.allocId = some aid)
    (hlay : layoutOfTyV2 inner = some lay)
    (hload : applyAtomicLoadGated tid .relaxed aid ptr.offsetBytes.toNat
      lay.size msgIdx { s with mem := mem1 }
      { th with
        moCur := moViewSet th.moCur (aid, ptr.offsetBytes.toNat)
          (DenseTime.max
            (moViewGet th.moCur (aid, ptr.offsetBytes.toNat))
            (moViewGet
              (getFutexSlot s.futexTable
                (aid, ptr.offsetBytes.toNat)).moView
              (aid, ptr.offsetBytes.toNat))) } = none) :
    evalOsSyncConcV2 p tid body frame s th (.atomicSelect msgIdx lo t f)
        .futexWait args dst target = none := by
  unfold evalOsSyncConcV2
  simp only [hargs, hdst]
  rw [ite_bool_f hty]
  simp only [href, haid, hlay, hload]

private theorem step_at6 {s : ConcurrentState} {a1 a2 : Allocation}
    {e1 e2 : AllocConcExtra} {t0 t1 : ConcThreadState}
    {ph : ThreadId → ThreadPhase} {initMsgs : List AtomicMsgInterval}
    {topMsg : AtomicMsgInterval} {topWord : LockWord}
    {tid : ThreadId} {th : ConcThreadState}
    (h : FutexStateInv s a1 a2 e1 e2 t0 t1 ph initMsgs topMsg topWord)
    (hth : listGet? s.threads tid = some th) (hPh : ph tid = .at6) :
    (∀ act r, tryConcStepV2 futexProg s ⟨tid, act⟩ = some r →
      ∃ s', r = .step s' ∧ FutexInv s') ∧
    HasEnabledConcAction (tryConcStepV2 futexProg) s tid := by
  have hTi := (h.hThInv tid th hth).1
  rw [hPh] at hTi
  let ⟨htid, hsf, hmr, hst, f, hfr, hdef, hblk, hstmt, hsys, hLm⟩ := hTi
  let ⟨⟨o4, o5, o6, o7, o8, o9, o10, o11, hlocs⟩, _⟩ := hLm
  have hL : LocalsShape f.locals :=
    ⟨o4, o5, o6, o7, o8, o9, o10, o11, hlocs⟩
  have hbb : Trusted.MirSemantics.getElem? futexBody.basicBlocks f.blockIdx =
      some { statements := []
             terminator := .osSync .futexWait
               [.copy ⟨1, []⟩, wordOp 2, .copy ⟨3, []⟩]
               ⟨8, []⟩ (some 2) .continue_ } := by rw [hblk]; rfl
  have hidx : Nat.beq f.stmtIdx 0 = true := by rw [hstmt]; rfl
  have hargs := evalArgs_wait (mem := s.mem) hL
  have href := refValid_atom h.hMem h.hA1 h.hA2
  have haccs : operandsReadAccesses futexBody.locals f.locals s.mem
      [.copy ⟨1, []⟩, wordOp 2, .copy ⟨3, []⟩] = [] := by
    change operandReadAccesses mutexLocals f.locals s.mem (.copy ⟨1, []⟩) ++
      ([] ++ (operandReadAccesses mutexLocals f.locals s.mem
        (.copy ⟨3, []⟩) ++ [])) = []
    rw [accs_copy_atom hL, accs_copy_timeout hL]; rfl
  let thW : ConcThreadState :=
    { th with
      moCur := moViewSet th.moCur futexAddr
        (DenseTime.max (moViewGet th.moCur futexAddr)
          (moViewGet (getFutexSlot s.futexTable futexAddr).moView futexAddr)) }
  have hWUb : DenseLe (moViewGet thW.moCur futexAddr) topMsg.toTs :=
    denseLe_moViewGet_set_lub (h.hThInv tid th hth).2
      (fun _ => denseLe_max_lub (h.hThInv tid th hth).2 h.hSlotUb)
  have hRun : ∀ msgIdx lo hi sp,
      (tryConcStepV2 futexProg s ⟨tid, .atomicSelect msgIdx lo hi sp⟩ =
        none) ∨
      (∃ s', tryConcStepV2 futexProg s
          ⟨tid, .atomicSelect msgIdx lo hi sp⟩ =
        some (.step s') ∧ FutexInv s') := by
    intro msgIdx lo hi sp
    rw [try_osSync_at hth hst hfr (by rw [hdef]; rfl) hbb hidx rfl]
    let ⟨ex2, pool, hex2id, hex2c, hex2p, hpm, hloadEq⟩ :=
      load_orc11_futex (tid := tid) (th := thW) (msgIdx := msgIdx) h hsf
    cases hmg : listGet? pool.msgs msgIdx with
    | none =>
      rw [hmg] at hloadEq
      exact Or.inl (osSync_wait_none_at hargs rfl rfl href rfl rfl hloadEq)
    | some msg =>
      rw [hmg] at hloadEq
      dsimp only at hloadEq
      cases hle : DenseTime.le (moViewGet thW.moCur futexAddr) msg.toTs with
      | false =>
        rw [hle] at hloadEq
        exact Or.inl (osSync_wait_none_at hargs rfl rfl href rfl rfl hloadEq)
      | true =>
        rw [hle] at hloadEq
        have hmem : msg ∈ initMsgs ++ [topMsg] := by
          rw [← hpm]; exact listGet?_mem hmg
        let ⟨_, ⟨w, hmw⟩, htoLe, _⟩ := h.hMsgProps msg hmem
        have hdec : decodeValV2 profileV2TargetEndian wordTy msg.bytes =
            .ok (some w.val) := by rw [hmw]; exact lockWord_decode w
        have hbh := bumpHighWaterRange_id ex2 0 4 msg.toTs
        have hMo' : DenseLe (moViewGet (moViewSet thW.moCur futexAddr msg.toTs)
            futexAddr) topMsg.toTs :=
          denseLe_moViewGet_set_lub hWUb (fun _ => htoLe)
        cases w with
        | unlocked =>
          let locs2 : List LocalSlot :=
            [.immediate (some .unit), .immediate (some (ptrTo 2)),
             .immediate (some (ptrTo 1)), .immediate (some (.optionVal none)),
             .immediate o4, .immediate o5, .immediate o6, .immediate o7,
             .immediate (some (.bool false)), .immediate o9, .immediate o10,
             .immediate o11]
          have hwr := writeCallResultV2_local_imm_at (body := futexBody)
            (frame := f) (mem := s.mem) (locals1 := f.locals) (locals2 := locs2)
            (dstId := 8) (dstTy := .bool) (dstOpt := o8) (val := .bool false)
            (bbNext := 2) rfl rfl rfl (by rw [hlocs]; rfl) (by rw [hlocs]; rfl)
          have hstep := osSync_wait_mismatch_at (p := futexProg)
            (dst := ⟨8, []⟩) (target := some 2) (lo := lo) (t := hi)
            (f := sp)
            hargs rfl rfl href rfl rfl hloadEq hdec rfl
          rw [haccs, finishAtomicConcStepV2_empty_accs_at hwr] at hstep
          refine Or.inr ⟨_, hstep, ?_⟩
          let f' : FrameState :=
            { f with blockIdx := 2, stmtIdx := 0, locals := locs2 }
          have hTh' : ThreadInv tid .at2
              (tickThreadHb {
                { thW with
                  moCur := moViewSet thW.moCur futexAddr msg.toTs
                  moAcq := moViewJoin thW.moAcq msg.relMoView
                  sHbAcq := moViewJoin thW.sHbAcq msg.sRel
                  hbClocks := { thW.hbClocks with
                    hbFenceAcq :=
                      hbJoin thW.hbClocks.hbFenceAcq msg.relHbClock }
                  scMixed := true } with
                frames := f' :: th.frames.drop 1 }) := by
            rw [hfr]
            exact ⟨htid, hsf, hmr, hst, f', rfl, hdef, rfl, rfl, hsys,
              ⟨⟨o4, o5, o6, o7, some (.bool false), o9, o10, o11, rfl⟩,
                trivial⟩⟩
          exact pres_load_active (newPh := .at2) h hth (hbh.1.trans hex2id)
            (futexCell_of_same_clocks hbh.2.2.1 hbh.2.2.2 hex2c)
            (by rw [findPool_eq_of_pools hbh.2.1]; exact hex2p) hpm hTh' hMo'
            (by rw [hPh]; rfl) rfl (by rw [hPh]; intro hx; nomatch hx)
            (fun hx => nomatch hx)
            ⟨(by rw [hPh]; intro hx; nomatch hx),
             (by rw [hPh]; intro hx; nomatch hx)⟩
        | locked =>
          let locs2 : List LocalSlot :=
            [.immediate (some .unit), .immediate (some (ptrTo 2)),
             .immediate (some (ptrTo 1)), .immediate (some (.optionVal none)),
             .immediate o4, .immediate o5, .immediate o6, .immediate o7,
             .immediate (some (.bool false)), .immediate o9, .immediate o10,
             .immediate o11]
          have hwr := writeCallResultV2_local_imm_at (body := futexBody)
            (frame := f) (mem := s.mem) (locals1 := f.locals) (locals2 := locs2)
            (dstId := 8) (dstTy := .bool) (dstOpt := o8) (val := .bool false)
            (bbNext := 2) rfl rfl rfl (by rw [hlocs]; rfl) (by rw [hlocs]; rfl)
          have hstep := osSync_wait_mismatch_at (p := futexProg)
            (dst := ⟨8, []⟩) (target := some 2) (lo := lo) (t := hi)
            (f := sp)
            hargs rfl rfl href rfl rfl hloadEq hdec rfl
          rw [haccs, finishAtomicConcStepV2_empty_accs_at hwr] at hstep
          refine Or.inr ⟨_, hstep, ?_⟩
          let f' : FrameState :=
            { f with blockIdx := 2, stmtIdx := 0, locals := locs2 }
          have hTh' : ThreadInv tid .at2
              (tickThreadHb {
                { thW with
                  moCur := moViewSet thW.moCur futexAddr msg.toTs
                  moAcq := moViewJoin thW.moAcq msg.relMoView
                  sHbAcq := moViewJoin thW.sHbAcq msg.sRel
                  hbClocks := { thW.hbClocks with
                    hbFenceAcq :=
                      hbJoin thW.hbClocks.hbFenceAcq msg.relHbClock }
                  scMixed := true } with
                frames := f' :: th.frames.drop 1 }) := by
            rw [hfr]
            exact ⟨htid, hsf, hmr, hst, f', rfl, hdef, rfl, rfl, hsys,
              ⟨⟨o4, o5, o6, o7, some (.bool false), o9, o10, o11, rfl⟩,
                trivial⟩⟩
          exact pres_load_active (newPh := .at2) h hth (hbh.1.trans hex2id)
            (futexCell_of_same_clocks hbh.2.2.1 hbh.2.2.2 hex2c)
            (by rw [findPool_eq_of_pools hbh.2.1]; exact hex2p) hpm hTh' hMo'
            (by rw [hPh]; rfl) rfl (by rw [hPh]; intro hx; nomatch hx)
            (fun hx => nomatch hx)
            ⟨(by rw [hPh]; intro hx; nomatch hx),
             (by rw [hPh]; intro hx; nomatch hx)⟩
        | contended =>
          have hstep := osSync_wait_block_at (p := futexProg)
            (dst := ⟨8, []⟩) (target := some 2) (lo := lo) (t := hi)
            (f := sp)
            hargs rfl rfl href rfl rfl hloadEq hdec rfl
          rw [haccs, blockFutexWaitV2_empty_accs_at] at hstep
          refine Or.inr ⟨_, hstep, ?_⟩
          have hSlotLe : DenseLe
              (moViewGet (getFutexSlot s.futexTable futexAddr).moView
                futexAddr) msg.toTs :=
            denseLe_trans (denseLe_max_right _ _)
              (denseLe_trans (denseLe_moViewGet_set_same _ _ _) hle)
          have hTh' : ThreadInv tid .waiting
              (tickThreadHb {
                { thW with
                  moCur := moViewSet thW.moCur futexAddr msg.toTs
                  moAcq := moViewJoin thW.moAcq msg.relMoView
                  sHbAcq := moViewJoin thW.sHbAcq msg.sRel
                  hbClocks := { thW.hbClocks with
                    hbFenceAcq :=
                      hbJoin thW.hbClocks.hbFenceAcq msg.relHbClock }
                  scMixed := true } with
                frames := { f with locals := f.locals } :: th.frames.drop 1
                status := .waiting futexAddr
                waitEpisodeDepth := some
                  (match thW.waitEpisodeDepth with
                   | some d => d
                   | none => th.frames.length) }) := by
            rw [hfr]
            exact ⟨htid, hsf, hmr, rfl, { f with locals := f.locals }, rfl,
              hdef, hblk, hstmt, hsys, hL⟩
          exact pres_wait_block h hth hPh hmem hmw hSlotLe
            (hbh.1.trans hex2id)
            (futexCell_of_same_clocks hbh.2.2.1 hbh.2.2.2 hex2c)
            (by rw [findPool_eq_of_pools hbh.2.1]; exact hex2p) hpm hTh' hMo'
  refine ⟨fun act r htry => ?_, ?_⟩
  · cases act with
    | stepNormal =>
      rw [try_osSync_at hth hst hfr (by rw [hdef]; rfl) hbb hidx rfl,
        osSync_wait_stepNormal_none hargs rfl rfl href rfl rfl] at htry
      nomatch htry
    | atomicSelect msgIdx lo hi sp =>
      cases hRun msgIdx lo hi sp with
      | inl hnone => rw [hnone] at htry; nomatch htry
      | inr hok =>
        let ⟨s', hstep, hInv'⟩ := hok
        rw [hstep] at htry
        exact ⟨s', (Option.some.inj htry).symm, hInv'⟩
  · refine ⟨.atomicSelect initMsgs.length .bot .bot false, ?_⟩
    rw [try_osSync_at hth hst hfr (by rw [hdef]; rfl) hbb hidx rfl]
    let ⟨ex2, pool, _, _, _, hpm, hloadEq⟩ :=
      load_orc11_futex (tid := tid) (th := thW) (msgIdx := initMsgs.length)
        h hsf
    have hlast : listGet? pool.msgs initMsgs.length = some topMsg := by
      rw [hpm]; exact listGet?_append_last initMsgs topMsg
    have hle : DenseTime.le (moViewGet thW.moCur futexAddr) topMsg.toTs =
        true := hWUb
    rw [hlast] at hloadEq
    dsimp only at hloadEq
    rw [hle] at hloadEq
    have hdec : decodeValV2 profileV2TargetEndian wordTy topMsg.bytes =
        .ok (some topWord.val) := by
      rw [h.hTopBytes]; exact lockWord_decode topWord
    cases topWord with
    | unlocked =>
      rw [osSync_wait_mismatch_at (p := futexProg) hargs rfl rfl href rfl rfl
        hloadEq hdec rfl]; rfl
    | locked =>
      rw [osSync_wait_mismatch_at (p := futexProg) hargs rfl rfl href rfl rfl
        hloadEq hdec rfl]; rfl
    | contended =>
      rw [osSync_wait_block_at (p := futexProg) hargs rfl rfl href rfl rfl
        hloadEq hdec rfl]; rfl

private theorem rmw_orc11_futex {s : ConcurrentState} {a1 a2 : Allocation}
    {e1 e2 : AllocConcExtra} {t0 t1 : ConcThreadState}
    {ph : ThreadId → ThreadPhase} {initMsgs : List AtomicMsgInterval}
    {topMsg : AtomicMsgInterval} {topWord : LockWord}
    {tid : ThreadId} {th : ConcThreadState} {ord : AtomicOrdering}
    {newW : LockWord} {msgIdx : Nat} {toTs : DenseTime}
    (h : FutexStateInv s a1 a2 e1 e2 t0 t1 ph initMsgs topMsg topWord)
    (hsf : th.scFenced = false)
    (hNonSc : AtomicOrdering.beq ord .seqCst = false)
    (hDem : scDemoteRmwOrd ord = ord) :
    ∃ ex2 pool,
      ex2.allocId = 2 ∧ FutexCellOk ex2 ∧ findPool ex2 0 4 = some pool ∧
      pool.off = 0 ∧ pool.size = 4 ∧ pool.msgs = initMsgs ++ [topMsg] ∧
      applyAtomicRmwGated tid ord 2 0 4 msgIdx toTs
          (fun _ => .ok newW.bytes) s th =
        match listGet? pool.msgs msgIdx with
        | none => none
        | some msg =>
          if !DenseTime.le (moViewGet th.moCur futexAddr) msg.toTs ||
             !DenseTime.lt msg.toTs toTs ||
             !disjointFromPool msg.toTs toTs pool.msgs then none
          else
            let (mem', ex3, th', sc') :=
              commitAtomicRmwMsg ord 2 0 4 toTs msg newW.bytes s.mem ex2 pool
                s.sGlobalSc th
            some (Except.ok (msg.bytes, mem', setExtra s.concExtras ex3,
              th', sc')) := by
  rw [applyAtomicRmwGated_nonSc_eq (inv_scAnyFenced h) hsf hDem]
  let ⟨ex1, hwr, hid1, hp1, hw1, hc1⟩ :=
    applyAtomicWriteRange_futex_ok tid th.hbClocks.hbCur h.hE2Cell
  have hprep := ensureSeededPool_futex a2 hp1 hw1 hc1
  let ex2 := (ensureSeededPool a2 ex1 0 4).1
  let pool := (ensureSeededPool a2 ex1 0 4).2
  have hpoolMsgs : pool.msgs = initMsgs ++ [topMsg] := by
    dsimp only [pool]; rw [hprep.1]; exact h.hMsgs
  refine ⟨ex2, pool, hprep.2.2.2.1.trans (hid1.trans h.hE2Id),
    hprep.2.2.2.2.1, hprep.2.2.2.2.2, hprep.2.1, hprep.2.2.1, hpoolMsgs, ?_⟩
  unfold applyAtomicRmwOrc11
  rw [lookupLive_a2 h.hMem h.hA1 h.hA2,
    getExtra_e2 h.hExtras h.hE1Id h.hE2Id, hwr]
  dsimp only [prepareAtomicPool]
  change (match listGet? pool.msgs msgIdx with
    | none => none
    | some msg =>
      let scOk :=
        if AtomicOrdering.beq ord .seqCst then
          DenseTime.le (moViewGet s.sGlobalSc futexAddr) msg.toTs &&
            DenseTime.le (moViewGet th.sHbCur futexAddr) msg.toTs &&
            DenseTime.lt (moViewGet s.sGlobalSc futexAddr) toTs
        else true
      if (!DenseTime.le (moViewGet th.moCur futexAddr) msg.toTs ||
          !DenseTime.lt msg.toTs toTs ||
          !disjointFromPool msg.toTs toTs pool.msgs || !scOk) = true then none
      else if !Nat.beq newW.bytes.length 4 then
        some (Except.error FaultKind.unsupported)
      else
        let (mem', ex3, th', sc') :=
          commitAtomicRmwMsg ord 2 0 4 toTs msg newW.bytes s.mem ex2 pool
            s.sGlobalSc th
        some (Except.ok (msg.bytes, mem', setExtra s.concExtras ex3,
          th', sc'))) = _
  rw [hNonSc, lockWord_bytes_len newW]
  cases listGet? pool.msgs msgIdx with
  | none => rfl
  | some msg =>
    dsimp only
    cases DenseTime.le (moViewGet th.moCur futexAddr) msg.toTs with
    | false => rfl
    | true =>
      cases DenseTime.lt msg.toTs toTs with
      | false => rfl
      | true =>
        cases disjointFromPool msg.toTs toTs pool.msgs with
        | false => rfl
        | true => rfl

private theorem step_at4 {s : ConcurrentState} {a1 a2 : Allocation}
    {e1 e2 : AllocConcExtra} {t0 t1 : ConcThreadState}
    {ph : ThreadId → ThreadPhase} {initMsgs : List AtomicMsgInterval}
    {topMsg : AtomicMsgInterval} {topWord : LockWord}
    {tid : ThreadId} {th : ConcThreadState}
    (h : FutexStateInv s a1 a2 e1 e2 t0 t1 ph initMsgs topMsg topWord)
    (hth : listGet? s.threads tid = some th) (hPh : ph tid = .at4) :
    (∀ act r, tryConcStepV2 futexProg s ⟨tid, act⟩ = some r →
      ∃ s', r = .step s' ∧ FutexInv s') ∧
    HasEnabledConcAction (tryConcStepV2 futexProg) s tid := by
  have hTi := (h.hThInv tid th hth).1
  rw [hPh] at hTi
  let ⟨htid, hsf, hmr, hst, f, hfr, hdef, hblk, hstmt, hsys, hLm⟩ := hTi
  let ⟨⟨o4, o5, o6, o7, o8, o9, o10, o11, hlocs⟩, _⟩ := hLm
  have hL : LocalsShape f.locals :=
    ⟨o4, o5, o6, o7, o8, o9, o10, o11, hlocs⟩
  have hbb : Trusted.MirSemantics.getElem? futexBody.basicBlocks f.blockIdx =
      some (swapAcquire ordAcquire) := by rw [hblk]; rfl
  have hidx : Nat.beq f.stmtIdx 0 = true := by rw [hstmt]; rfl
  have hargs := evalArgs_swap2 (mem := s.mem) hL
  have href := refValid_atom h.hMem h.hA1 h.hA2
  have haccs : operandsReadAccesses futexBody.locals f.locals s.mem
      [.copy ⟨1, []⟩, wordOp 2, ordAcquire] = [] := by
    change operandReadAccesses mutexLocals f.locals s.mem (.copy ⟨1, []⟩) ++
      [] = []
    rw [accs_copy_atom hL]; rfl
  have hTidLt : tid < 2 := by rw [h.hThreads] at hth; exact listGet?_two_lt2 hth
  have hRun : ∀ msgIdx lo toTs sp,
      (tryConcStepV2 futexProg s ⟨tid, .atomicSelect msgIdx lo toTs sp⟩ =
        none) ∨
      (∃ s', tryConcStepV2 futexProg s
          ⟨tid, .atomicSelect msgIdx lo toTs sp⟩ =
        some (.step s') ∧ FutexInv s') := by
    intro msgIdx lo toTs sp
    rw [try_atomic_at hth hst hfr (by rw [hdef]; rfl) hbb hidx rfl rfl]
    let ⟨ex2, pool, hex2id, hex2c, _, hpo, hps, hpm, hrmwEq⟩ :=
      rmw_orc11_futex (tid := tid) (ord := .acquire) (newW := .contended)
        (msgIdx := msgIdx) (toTs := toTs) h hsf rfl rfl
    cases hmg : listGet? pool.msgs msgIdx with
    | none =>
      rw [hmg] at hrmwEq
      exact Or.inl (atomic_swap_none_at hargs rfl rfl rfl href rfl rfl rfl
        hrmwEq)
    | some msg =>
      rw [hmg] at hrmwEq
      dsimp only at hrmwEq
      cases hle : DenseTime.le (moViewGet th.moCur futexAddr) msg.toTs with
      | false =>
        rw [hle] at hrmwEq
        exact Or.inl (atomic_swap_none_at hargs rfl rfl rfl href rfl rfl rfl
          hrmwEq)
      | true =>
        rw [hle] at hrmwEq
        cases hlt : DenseTime.lt msg.toTs toTs with
        | false =>
          rw [hlt] at hrmwEq
          exact Or.inl (atomic_swap_none_at hargs rfl rfl rfl href rfl rfl rfl
            hrmwEq)
        | true =>
          rw [hlt] at hrmwEq
          cases hdisj : disjointFromPool msg.toTs toTs pool.msgs with
          | false =>
            rw [hdisj] at hrmwEq
            exact Or.inl (atomic_swap_none_at hargs rfl rfl rfl href rfl rfl
              rfl hrmwEq)
          | true =>
            rw [hdisj] at hrmwEq
            have hlen := chain_rmw_must_be_last pool.msgs msgIdx msg toTs
              (by rw [hpm]; exact h.hConn)
              (fun m hm => (h.hMsgProps m (by rw [← hpm]; exact hm)).1)
              hmg hlt hdisj
            have hEqTop : msg = topMsg :=
              listGet?_eq_last_of_len initMsgs topMsg msg msgIdx
                (by rw [← hpm]; exact hmg) (by rw [← hpm]; exact hlen)
            subst msg
            have hdec : decodeValV2 profileV2TargetEndian wordTy topMsg.bytes =
                .ok (some topWord.val) := by
              rw [h.hTopBytes]; exact lockWord_decode topWord
            let moCurRead := moViewJoin th.moCur topMsg.relMoView
            let hbCurRead := hbJoin th.hbClocks.hbCur topMsg.relHbClock
            let moCur' := moViewSet moCurRead futexAddr toTs
            let newMsg : AtomicMsgInterval :=
              { fromTs := topMsg.toTs, toTs := toTs,
                bytes := LockWord.contended.bytes,
                relMoView := moViewJoin topMsg.relMoView th.moRel,
                relHbClock := hbJoin topMsg.relHbClock th.hbClocks.hbFenceRel,
                sRel := moViewJoin topMsg.sRel th.sHbRel }
            let app := appendAtomicMsg 2 0 4 newMsg s.mem ex2 pool
            let thPost : ConcThreadState :=
              { th with
                moCur := moCur'
                moAcq := moViewJoin th.moAcq topMsg.relMoView
                sHbCur := moViewJoin th.sHbCur topMsg.sRel
                sHbAcq := moViewJoin th.sHbAcq topMsg.sRel
                hbClocks := { th.hbClocks with
                  hbCur := hbCurRead
                  hbFenceAcq := hbJoin th.hbClocks.hbFenceAcq
                    topMsg.relHbClock }
                scMixed := true }
            have hrmwOk : applyAtomicRmwGated tid .acquire 2 0 4 msgIdx toTs
                (fun _ => .ok LockWord.contended.bytes) s th =
                some (.ok (topMsg.bytes, app.1, setExtra s.concExtras app.2,
                  thPost, s.sGlobalSc)) := by
              rw [hrmwEq]
              dsimp only [Bool.not_true, Bool.false_or, commitAtomicRmwMsg,
                AtomicOrdering.beq, app, newMsg, thPost, moCur', moCurRead,
                hbCurRead]
              cases th.scMixed with
              | true => rfl
              | false => rfl
            let locs2 : List LocalSlot :=
              [.immediate (some .unit), .immediate (some (ptrTo 2)),
               .immediate (some (ptrTo 1)),
               .immediate (some (.optionVal none)),
               .immediate o4, .immediate o5, .immediate o6,
               .immediate (some topWord.val), .immediate o8, .immediate o9,
               .immediate o10, .immediate o11]
            have hwr := writeCallResultV2_local_imm_at (body := futexBody)
              (frame := f) (mem := app.1) (locals1 := f.locals)
              (locals2 := locs2) (dstId := 7) (dstTy := wordTy) (dstOpt := o7)
              (val := topWord.val) (bbNext := 5) rfl rfl
              (lockWord_checkVal topWord) (by rw [hlocs]; rfl)
              (by rw [hlocs]; rfl)
            have hstep := atomic_swap_at (dst := ⟨7, []⟩) (target := some 5)
              (lo := lo) (sp := sp) hargs rfl rfl rfl href rfl rfl rfl
              hrmwOk hdec
            rw [haccs, finishAtomicConcStepV2_empty_accs_at hwr] at hstep
            refine Or.inr ⟨_, hstep, ?_⟩
            have happ := appendAtomicMsg_futex (newMsg := newMsg)
              (w := .contended) h.hMem h.hA1 h.hA2 hpo hps hex2c rfl
            let ⟨a2', hMem', hA2'⟩ := happ.1
            have hTopRelMo : DenseLe (moViewGet topMsg.relMoView futexAddr)
                topMsg.toTs :=
              (h.hMsgProps topMsg (mem_append_singleton initMsgs topMsg)).2.2.2
            have hTopLe : DenseLe topMsg.toTs toTs := denseLe_of_lt hlt
            have hNewRelMo : DenseLe (moViewGet newMsg.relMoView futexAddr)
                toTs := by
              dsimp only [newMsg]; rw [hmr]
              exact denseLe_moViewGet_join_lub
                (denseLe_trans hTopRelMo hTopLe) (denseLe_bot _)
            have hMo' : DenseLe (moViewGet moCur' futexAddr) toTs :=
              denseLe_moViewGet_set_lub
                (denseLe_moViewGet_join_lub
                  (denseLe_trans (h.hThInv tid th hth).2 hTopLe)
                  (denseLe_trans hTopRelMo hTopLe)) (fun _ => denseLe_refl _)
            let f' : FrameState :=
              { f with blockIdx := 5, stmtIdx := 0, locals := locs2 }
            let thFin : ConcThreadState :=
              tickThreadHb { thPost with frames := f' :: th.frames.drop 1 }
            have hTh' : ThreadInv tid (.at5 topWord) thFin := by
              dsimp only [thFin, thPost]; rw [hfr]
              exact ⟨htid, hsf, hmr, hst, f', rfl, hdef, rfl, rfl, hsys,
                ⟨⟨o4, o5, o6, some topWord.val, o8, o9, o10, o11, rfl⟩,
                  rfl⟩⟩
            refine pres_rmw_step (newMsg := newMsg) (newW := .contended)
              (newPh := .at5 topWord)
              (pool' := { pool with msgs := pool.msgs ++ [newMsg] })
              h hth hMem' hA2' (happ.2.1.trans hex2id) happ.2.2.1 happ.2.2.2
              (by dsimp only; rw [hpm]) rfl hlt rfl hNewRelMo hTh' hMo'
              (by rw [hPh]; intro hx; nomatch hx) (fun hx => nomatch hx)
              ?_ ?_ ?_ (fun _ _ _ => Or.inr (Or.inl rfl)) ?_
            · intro i j hi hj h1 h2
              cases topWord with
              | unlocked =>
                have hNoOld := h.hTopUnlocked.1 rfl
                have ei : i = tid := by
                  cases heq : Nat.beq i tid with
                  | true => exact nat_beq_eq_ _ _ heq
                  | false =>
                    have hne : i ≠ tid := fun e => by
                      rw [e, nat_beq_refl_] at heq; nomatch heq
                    rw [updPh_ne _ _ hne, hNoOld i hi] at h1; nomatch h1
                have ej : j = tid := by
                  cases heq : Nat.beq j tid with
                  | true => exact nat_beq_eq_ _ _ heq
                  | false =>
                    have hne : j ≠ tid := fun e => by
                      rw [e, nat_beq_refl_] at heq; nomatch heq
                    rw [updPh_ne _ _ hne, hNoOld j hj] at h2; nomatch h2
                rw [ei, ej]
              | locked =>
                have hneI : i ≠ tid := fun e => by
                  rw [e, updPh_same] at h1; nomatch h1
                have hneJ : j ≠ tid := fun e => by
                  rw [e, updPh_same] at h2; nomatch h2
                rw [updPh_ne _ _ hneI] at h1; rw [updPh_ne _ _ hneJ] at h2
                exact h.hMutex i j hi hj h1 h2
              | contended =>
                have hneI : i ≠ tid := fun e => by
                  rw [e, updPh_same] at h1; nomatch h1
                have hneJ : j ≠ tid := fun e => by
                  rw [e, updPh_same] at h2; nomatch h2
                rw [updPh_ne _ _ hneI] at h1; rw [updPh_ne _ _ hneJ] at h2
                exact h.hMutex i j hi hj h1 h2
            · refine ⟨(fun hx => nomatch hx), (fun hall => ?_)⟩
              cases topWord with
              | unlocked =>
                have ht := hall tid hTidLt
                rw [updPh_same] at ht; nomatch ht
              | locked =>
                have hun : LockWord.locked = .unlocked :=
                  h.hTopUnlocked.2 (fun i hi => by
                    cases heq : Nat.beq i tid with
                    | true =>
                      have ei := nat_beq_eq_ _ _ heq
                      rw [ei, hPh]; rfl
                    | false =>
                      have hne : i ≠ tid := fun e => by
                        rw [e, nat_beq_refl_] at heq; nomatch heq
                      have hi' := hall i hi
                      rw [updPh_ne _ _ hne] at hi'; exact hi')
                nomatch hun
              | contended =>
                have hun : LockWord.contended = .unlocked :=
                  h.hTopUnlocked.2 (fun i hi => by
                    cases heq : Nat.beq i tid with
                    | true =>
                      have ei := nat_beq_eq_ _ _ heq
                      rw [ei, hPh]; rfl
                    | false =>
                      have hne : i ≠ tid := fun e => by
                        rw [e, nat_beq_refl_] at heq; nomatch heq
                      have hi' := hall i hi
                      rw [updPh_ne _ _ hne] at hi'; exact hi')
                nomatch hun
            · intro b hb
              have hp := h.hPayload b hb
              refine ⟨(fun j thj hgj hhj => ?_), (fun hx => nomatch hx)⟩
              cases listGet?_listSet_cases hth hgj with
              | inl he =>
                have ⟨ej, ey⟩ := he
                subst ey
                rw [ej, updPh_same] at hhj
                cases topWord with
                | unlocked =>
                  dsimp only [thFin, tickThreadHb, thPost, hbCurRead]
                  rw [htid]
                  exact hbPairLe_hbTick (hbPairLe_hbJoin_right (hp.2.2.2 rfl))
                | locked => nomatch hhj
                | contended => nomatch hhj
              | inr hne =>
                rw [updPh_ne _ _ hne.1] at hhj
                exact hp.2.2.1 j thj hne.2 hhj
            · intro w hw hww
              have hneW : w ≠ tid := fun e => by
                rw [e, updPh_same] at hww; nomatch hww
              rw [updPh_ne _ _ hneW] at hww
              let ⟨o, ho, hneOW, hcov⟩ := h.hWaiterCov w hw hww
              have hneOT : o ≠ tid := fun e => by
                rw [e, hPh] at hcov
                cases hcov with
                | inl a => nomatch a.1
                | inr b =>
                  cases b with | inl c => nomatch c | inr d => nomatch d
              refine ⟨o, ho, hneOW, ?_⟩
              rw [updPh_ne _ _ hneOT]
              cases hcov with
              | inl a => exact Or.inl ⟨a.1, rfl⟩
              | inr b => exact Or.inr b
  refine ⟨fun act r htry => ?_, ?_⟩
  · cases act with
    | stepNormal =>
      rw [try_atomic_at hth hst hfr (by rw [hdef]; rfl) hbb hidx rfl rfl,
        atomic_swap_stepNormal_none hargs rfl rfl rfl href rfl rfl rfl] at htry
      nomatch htry
    | atomicSelect msgIdx lo toTs sp =>
      cases hRun msgIdx lo toTs sp with
      | inl hnone => rw [hnone] at htry; nomatch htry
      | inr hok =>
        let ⟨s', hstep, hInv'⟩ := hok
        rw [hstep] at htry
        exact ⟨s', (Option.some.inj htry).symm, hInv'⟩
  · refine ⟨.atomicSelect initMsgs.length .bot
      (DenseTime.stepRight topMsg.toTs) false, ?_⟩
    rw [try_atomic_at hth hst hfr (by rw [hdef]; rfl) hbb hidx rfl rfl]
    let ⟨ex2, pool, _, _, _, _, _, hpm, hrmwEq⟩ :=
      rmw_orc11_futex (tid := tid) (ord := .acquire) (newW := .contended)
        (msgIdx := initMsgs.length) (toTs := DenseTime.stepRight topMsg.toTs)
        h hsf rfl rfl
    have hlast : listGet? pool.msgs initMsgs.length = some topMsg := by
      rw [hpm]; exact listGet?_append_last initMsgs topMsg
    have hle : DenseTime.le (moViewGet th.moCur futexAddr) topMsg.toTs =
        true := (h.hThInv tid th hth).2
    have hlt : DenseTime.lt topMsg.toTs (DenseTime.stepRight topMsg.toTs) =
        true := denseLt_stepRight topMsg.toTs
    have hdisj : disjointFromPool topMsg.toTs
        (DenseTime.stepRight topMsg.toTs) pool.msgs = true :=
      disjointFromPool_of_le topMsg.toTs (DenseTime.stepRight topMsg.toTs)
        pool.msgs (fun m hm =>
          (h.hMsgProps m (by rw [← hpm]; exact hm)).2.2.1)
    rw [hlast] at hrmwEq
    dsimp only at hrmwEq
    rw [hle, hlt, hdisj] at hrmwEq
    have hdec : decodeValV2 profileV2TargetEndian wordTy topMsg.bytes =
        .ok (some topWord.val) := by
      rw [h.hTopBytes]; exact lockWord_decode topWord
    rw [atomic_swap_at hargs rfl rfl rfl href rfl rfl rfl hrmwEq hdec]
    rfl

private theorem step_at8_1 {s : ConcurrentState} {a1 a2 : Allocation}
    {e1 e2 : AllocConcExtra} {t0 t1 : ConcThreadState}
    {ph : ThreadId → ThreadPhase} {initMsgs : List AtomicMsgInterval}
    {topMsg : AtomicMsgInterval} {topWord : LockWord}
    {tid : ThreadId} {th : ConcThreadState}
    (h : FutexStateInv s a1 a2 e1 e2 t0 t1 ph initMsgs topMsg topWord)
    (hth : listGet? s.threads tid = some th) (hPh : ph tid = .at8_1) :
    (∀ act r, tryConcStepV2 futexProg s ⟨tid, act⟩ = some r →
      ∃ s', r = .step s' ∧ FutexInv s') ∧
    HasEnabledConcAction (tryConcStepV2 futexProg) s tid := by
  have hTi := (h.hThInv tid th hth).1
  rw [hPh] at hTi
  let ⟨htid, hsf, hmr, hst, f, hfr, hdef, hblk, hstmt, hsys, hLm⟩ := hTi
  let ⟨⟨o4, o5, o6, o7, o8, o9, o10, o11, hlocs⟩, _⟩ := hLm
  have hL : LocalsShape f.locals :=
    ⟨o4, o5, o6, o7, o8, o9, o10, o11, hlocs⟩
  have hbb : Trusted.MirSemantics.getElem? futexBody.basicBlocks f.blockIdx =
      some { statements := [.assign ⟨9, [.deref]⟩ (.use (payloadOp 7))]
             terminator := .coreCall (.atomicSwap wordTy)
               [.copy ⟨1, []⟩, wordOp 0, ordRelease] ⟨10, []⟩ (some 9)
               .continue_ } := by rw [hblk]; rfl
  have hidx : Nat.beq f.stmtIdx 1 = true := by rw [hstmt]; rfl
  have hargs := evalArgs_swap0 (mem := s.mem) hL
  have href := refValid_atom h.hMem h.hA1 h.hA2
  have haccs : operandsReadAccesses futexBody.locals f.locals s.mem
      [.copy ⟨1, []⟩, wordOp 0, ordRelease] = [] := by
    change operandReadAccesses mutexLocals f.locals s.mem (.copy ⟨1, []⟩) ++
      [] = []
    rw [accs_copy_atom hL]; rfl
  have hTidLt : tid < 2 := by rw [h.hThreads] at hth; exact listGet?_two_lt2 hth
  have hTidHold : (ph tid).isHolder = true := by rw [hPh]; rfl
  have hRun : ∀ msgIdx lo toTs sp,
      (tryConcStepV2 futexProg s ⟨tid, .atomicSelect msgIdx lo toTs sp⟩ =
        none) ∨
      (∃ s', tryConcStepV2 futexProg s
          ⟨tid, .atomicSelect msgIdx lo toTs sp⟩ =
        some (.step s') ∧ FutexInv s') := by
    intro msgIdx lo toTs sp
    rw [try_atomic_at hth hst hfr (by rw [hdef]; rfl) hbb hidx rfl rfl]
    let ⟨ex2, pool, hex2id, hex2c, _, hpo, hps, hpm, hrmwEq⟩ :=
      rmw_orc11_futex (tid := tid) (ord := .release) (newW := .unlocked)
        (msgIdx := msgIdx) (toTs := toTs) h hsf rfl rfl
    cases hmg : listGet? pool.msgs msgIdx with
    | none =>
      rw [hmg] at hrmwEq
      exact Or.inl (atomic_swap_none_at hargs rfl rfl rfl href rfl rfl rfl
        hrmwEq)
    | some msg =>
      rw [hmg] at hrmwEq
      dsimp only at hrmwEq
      cases hle : DenseTime.le (moViewGet th.moCur futexAddr) msg.toTs with
      | false =>
        rw [hle] at hrmwEq
        exact Or.inl (atomic_swap_none_at hargs rfl rfl rfl href rfl rfl rfl
          hrmwEq)
      | true =>
        rw [hle] at hrmwEq
        cases hlt : DenseTime.lt msg.toTs toTs with
        | false =>
          rw [hlt] at hrmwEq
          exact Or.inl (atomic_swap_none_at hargs rfl rfl rfl href rfl rfl rfl
            hrmwEq)
        | true =>
          rw [hlt] at hrmwEq
          cases hdisj : disjointFromPool msg.toTs toTs pool.msgs with
          | false =>
            rw [hdisj] at hrmwEq
            exact Or.inl (atomic_swap_none_at hargs rfl rfl rfl href rfl rfl
              rfl hrmwEq)
          | true =>
            rw [hdisj] at hrmwEq
            have hlen := chain_rmw_must_be_last pool.msgs msgIdx msg toTs
              (by rw [hpm]; exact h.hConn)
              (fun m hm => (h.hMsgProps m (by rw [← hpm]; exact hm)).1)
              hmg hlt hdisj
            have hEqTop : msg = topMsg :=
              listGet?_eq_last_of_len initMsgs topMsg msg msgIdx
                (by rw [← hpm]; exact hmg) (by rw [← hpm]; exact hlen)
            subst msg
            have hdec : decodeValV2 profileV2TargetEndian wordTy topMsg.bytes =
                .ok (some topWord.val) := by
              rw [h.hTopBytes]; exact lockWord_decode topWord
            let moCur' := moViewSet th.moCur futexAddr toTs
            let newMsg : AtomicMsgInterval :=
              { fromTs := topMsg.toTs, toTs := toTs,
                bytes := LockWord.unlocked.bytes,
                relMoView := moViewJoin topMsg.relMoView moCur',
                relHbClock := hbJoin topMsg.relHbClock th.hbClocks.hbCur,
                sRel := moViewJoin topMsg.sRel th.sHbCur }
            let app := appendAtomicMsg 2 0 4 newMsg s.mem ex2 pool
            let thPost : ConcThreadState :=
              { th with
                moCur := moCur'
                moAcq := moViewJoin th.moAcq topMsg.relMoView
                sHbAcq := moViewJoin th.sHbAcq topMsg.sRel
                hbClocks := { th.hbClocks with
                  hbFenceAcq := hbJoin th.hbClocks.hbFenceAcq
                    topMsg.relHbClock }
                scMixed := true }
            have hrmwOk : applyAtomicRmwGated tid .release 2 0 4 msgIdx toTs
                (fun _ => .ok LockWord.unlocked.bytes) s th =
                some (.ok (topMsg.bytes, app.1, setExtra s.concExtras app.2,
                  thPost, s.sGlobalSc)) := by
              rw [hrmwEq]
              dsimp only [Bool.not_true, Bool.false_or, commitAtomicRmwMsg,
                AtomicOrdering.beq, app, newMsg, thPost, moCur']
              cases th.scMixed with
              | true => rfl
              | false => rfl
            let locs2 : List LocalSlot :=
              [.immediate (some .unit), .immediate (some (ptrTo 2)),
               .immediate (some (ptrTo 1)),
               .immediate (some (.optionVal none)),
               .immediate o4, .immediate o5, .immediate o6, .immediate o7,
               .immediate o8, .immediate o9, .immediate (some topWord.val),
               .immediate o11]
            have hwr := writeCallResultV2_local_imm_at (body := futexBody)
              (frame := f) (mem := app.1) (locals1 := f.locals)
              (locals2 := locs2) (dstId := 10) (dstTy := wordTy) (dstOpt := o10)
              (val := topWord.val) (bbNext := 9) rfl rfl
              (lockWord_checkVal topWord) (by rw [hlocs]; rfl)
              (by rw [hlocs]; rfl)
            have hstep := atomic_swap_at (dst := ⟨10, []⟩)
              (target := some 9)
              (lo := lo) (sp := sp) hargs rfl rfl rfl href rfl rfl rfl
              hrmwOk hdec
            rw [haccs, finishAtomicConcStepV2_empty_accs_at hwr] at hstep
            refine Or.inr ⟨_, hstep, ?_⟩
            have happ := appendAtomicMsg_futex (newMsg := newMsg)
              (w := .unlocked) h.hMem h.hA1 h.hA2 hpo hps hex2c rfl
            let ⟨a2', hMem', hA2'⟩ := happ.1
            have hTopRelMo : DenseLe (moViewGet topMsg.relMoView futexAddr)
                topMsg.toTs :=
              (h.hMsgProps topMsg (mem_append_singleton initMsgs topMsg)).2.2.2
            have hTopLe : DenseLe topMsg.toTs toTs := denseLe_of_lt hlt
            have hMo' : DenseLe (moViewGet moCur' futexAddr) toTs :=
              denseLe_moViewGet_set_lub
                (denseLe_trans (h.hThInv tid th hth).2 hTopLe)
                (fun _ => denseLe_refl _)
            have hNewRelMo : DenseLe (moViewGet newMsg.relMoView futexAddr)
                toTs :=
              denseLe_moViewGet_join_lub (denseLe_trans hTopRelMo hTopLe) hMo'
            let f' : FrameState :=
              { f with blockIdx := 9, stmtIdx := 0, locals := locs2 }
            let thFin : ConcThreadState :=
              tickThreadHb { thPost with frames := f' :: th.frames.drop 1 }
            have hTh' : ThreadInv tid (.at9 topWord) thFin := by
              dsimp only [thFin, thPost]; rw [hfr]
              exact ⟨htid, hsf, hmr, hst, f', rfl, hdef, rfl, rfl, hsys,
                ⟨⟨o4, o5, o6, o7, o8, o9, some topWord.val, o11, rfl⟩,
                  rfl⟩⟩
            have hNoHold' : ∀ i, i < 2 →
                (updPh ph tid (.at9 topWord) i).isHolder = false := by
              intro i hi
              cases heq : Nat.beq i tid with
              | true =>
                have ei := nat_beq_eq_ _ _ heq
                rw [ei, updPh_same]; rfl
              | false =>
                have hne : i ≠ tid := fun e => by
                  rw [e, nat_beq_refl_] at heq; nomatch heq
                rw [updPh_ne _ _ hne]
                cases hih : (ph i).isHolder with
                | false => rfl
                | true =>
                  exact False.elim (hne (h.hMutex i tid hi hTidLt hih hTidHold))
            refine pres_rmw_step (newMsg := newMsg) (newW := .unlocked)
              (newPh := .at9 topWord)
              (pool' := { pool with msgs := pool.msgs ++ [newMsg] })
              h hth hMem' hA2' (happ.2.1.trans hex2id) happ.2.2.1 happ.2.2.2
              (by dsimp only; rw [hpm]) rfl hlt rfl hNewRelMo hTh' hMo'
              (by rw [hPh]; intro hx; nomatch hx) (fun hx => nomatch hx)
              (fun i _ hi _ h1 _ => by rw [hNoHold' i hi] at h1; nomatch h1)
              ⟨(fun _ => hNoHold'), (fun _ => rfl)⟩ ?_ ?_ ?_
            · intro b hb
              have hp := h.hPayload b hb
              refine ⟨(fun j thj hgj hhj => ?_), (fun _ => ?_)⟩
              · have hjLt : j < 2 := by
                  let ⟨t0', t1', hTs'⟩ := listSet_two_exists t0 t1 thFin tid
                  rw [h.hThreads, hTs'] at hgj
                  exact listGet?_two_lt2 hgj
                rw [hNoHold' j hjLt] at hhj; nomatch hhj
              · exact hbPairLe_hbJoin_right (hp.2.2.1 tid th hth hTidHold)
            · intro m hm hmb
              cases mem_append_cases hm with
              | inr hnew => subst hnew; nomatch hmb
              | inl hold =>
                cases topWord with
                | contended =>
                  refine Or.inr (Or.inr ⟨tid, thFin,
                    listGet?_listSet_same hth,
                    Or.inl (updPh_same ph tid (.at9 .contended)), ?_⟩)
                  have hmLe : DenseLe m.toTs topMsg.toTs :=
                    (h.hMsgProps m hold).2.2.1
                  have hmLt : DenseLt m.toTs toTs :=
                    denseLt_of_le_of_lt hmLe hlt
                  exact denseLt_of_lt_of_le hmLt
                    (denseLe_moViewGet_set_same th.moCur futexAddr toTs)
                | unlocked =>
                  have hf := h.hTopUnlocked.1 rfl tid hTidLt
                  rw [hTidHold] at hf; nomatch hf
                | locked =>
                  cases h.hContended m hold hmb with
                  | inl h1 => exact Or.inl h1
                  | inr hrest =>
                    cases hrest with
                    | inl h2 => nomatch h2
                    | inr h3 =>
                      let ⟨i, thi, hgi, hpi, hlti⟩ := h3
                      have hne : i ≠ tid := fun e => by
                        rw [e, hPh] at hpi
                        cases hpi with
                        | inl a => nomatch a
                        | inr b => nomatch b
                      refine Or.inr (Or.inr ⟨i, thi, ?_, ?_, hlti⟩)
                      · rw [listGet?_listSet_ne (fun e => hne e.symm)]
                        exact hgi
                      · rw [updPh_ne _ _ hne]; exact hpi
            · intro w hw hww
              have hneW : w ≠ tid := fun e => by
                rw [e, updPh_same] at hww; nomatch hww
              rw [updPh_ne _ _ hneW] at hww
              let ⟨o, ho, hneOW, hcov⟩ := h.hWaiterCov w hw hww
              refine ⟨o, ho, hneOW, ?_⟩
              cases hcov with
              | inl hhd =>
                have eo : o = tid := h.hMutex o tid ho hTidLt hhd.1 hTidHold
                subst eo
                rw [updPh_same, hhd.2]
                exact Or.inr (Or.inl rfl)
              | inr hwk =>
                have hneOT : o ≠ tid := fun e => by
                  rw [e, hPh] at hwk
                  cases hwk with
                  | inl a => nomatch a
                  | inr b => nomatch b
                rw [updPh_ne _ _ hneOT]
                exact Or.inr hwk
  refine ⟨fun act r htry => ?_, ?_⟩
  · cases act with
    | stepNormal =>
      rw [try_atomic_at hth hst hfr (by rw [hdef]; rfl) hbb hidx rfl rfl,
        atomic_swap_stepNormal_none hargs rfl rfl rfl href rfl rfl rfl] at htry
      nomatch htry
    | atomicSelect msgIdx lo toTs sp =>
      cases hRun msgIdx lo toTs sp with
      | inl hnone => rw [hnone] at htry; nomatch htry
      | inr hok =>
        let ⟨s', hstep, hInv'⟩ := hok
        rw [hstep] at htry
        exact ⟨s', (Option.some.inj htry).symm, hInv'⟩
  · refine ⟨.atomicSelect initMsgs.length .bot
      (DenseTime.stepRight topMsg.toTs) false, ?_⟩
    rw [try_atomic_at hth hst hfr (by rw [hdef]; rfl) hbb hidx rfl rfl]
    let ⟨ex2, pool, _, _, _, _, _, hpm, hrmwEq⟩ :=
      rmw_orc11_futex (tid := tid) (ord := .release) (newW := .unlocked)
        (msgIdx := initMsgs.length) (toTs := DenseTime.stepRight topMsg.toTs)
        h hsf rfl rfl
    have hlast : listGet? pool.msgs initMsgs.length = some topMsg := by
      rw [hpm]; exact listGet?_append_last initMsgs topMsg
    have hle : DenseTime.le (moViewGet th.moCur futexAddr) topMsg.toTs =
        true := (h.hThInv tid th hth).2
    have hlt : DenseTime.lt topMsg.toTs (DenseTime.stepRight topMsg.toTs) =
        true := denseLt_stepRight topMsg.toTs
    have hdisj : disjointFromPool topMsg.toTs
        (DenseTime.stepRight topMsg.toTs) pool.msgs = true :=
      disjointFromPool_of_le topMsg.toTs (DenseTime.stepRight topMsg.toTs)
        pool.msgs (fun m hm =>
          (h.hMsgProps m (by rw [← hpm]; exact hm)).2.2.1)
    rw [hlast] at hrmwEq
    dsimp only at hrmwEq
    rw [hle, hlt, hdisj] at hrmwEq
    have hdec : decodeValV2 profileV2TargetEndian wordTy topMsg.bytes =
        .ok (some topWord.val) := by
      rw [h.hTopBytes]; exact lockWord_decode topWord
    rw [atomic_swap_at hargs rfl rfl rfl href rfl rfl rfl hrmwEq hdec]
    rfl

private theorem cas_orc11_futex {s : ConcurrentState} {a1 a2 : Allocation}
    {e1 e2 : AllocConcExtra} {t0 t1 : ConcThreadState}
    {ph : ThreadId → ThreadPhase} {initMsgs : List AtomicMsgInterval}
    {topMsg : AtomicMsgInterval} {topWord : LockWord}
    {tid : ThreadId} {th : ConcThreadState} {msgIdx : Nat} {toTs : DenseTime}
    {sp : Bool}
    (h : FutexStateInv s a1 a2 e1 e2 t0 t1 ph initMsgs topMsg topWord)
    (hsf : th.scFenced = false) :
    ∃ ex2r ex2w pool,
      ex2r.allocId = 2 ∧ FutexCellOk ex2r ∧
      findPool ex2r 0 4 = some pool ∧
      ex2w.allocId = 2 ∧ FutexCellOk ex2w ∧
      findPool ex2w 0 4 = some pool ∧
      pool.off = 0 ∧ pool.size = 4 ∧ pool.msgs = initMsgs ++ [topMsg] ∧
      applyAtomicCasGated false tid .acquire .relaxed 2 0 4 msgIdx toTs sp
          (casBytesMatch wordTy LockWord.unlocked.val) LockWord.locked.bytes
          s th =
        if sp then none
        else match listGet? pool.msgs msgIdx with
        | none => none
        | some msg =>
          if !DenseTime.le (moViewGet th.moCur futexAddr) msg.toTs then none
          else match casBytesMatch wordTy LockWord.unlocked.val msg.bytes with
          | .error k => some (Except.error k)
          | .ok true =>
            if !DenseTime.lt msg.toTs toTs ||
               !disjointFromPool msg.toTs toTs pool.msgs then none
            else
              let (mem', ex3, th', sc') :=
                commitAtomicRmwMsg .acquire 2 0 4 toTs msg LockWord.locked.bytes
                  s.mem ex2w pool s.sGlobalSc th
              some (Except.ok (true, msg.bytes, mem', setExtra s.concExtras ex3,
                th', sc'))
          | .ok false =>
            let (th', sc') :=
              applyLoadViewUpdate .relaxed futexAddr msg s.sGlobalSc th
            some (Except.ok (false, msg.bytes, s.mem,
              setExtra s.concExtras (bumpHighWaterRange ex2r 0 4 msg.toTs),
              th', sc')) := by
  rw [applyAtomicCasGated_nonSc_eq (inv_scAnyFenced h) hsf rfl rfl]
  let ⟨ex1r, hrr, hid1r, hp1r, hw1r, hc1r⟩ :=
    applyAtomicReadRange_futex_ok tid th.hbClocks.hbCur h.hE2Cell
  have hprepR := ensureSeededPool_futex a2 hp1r hw1r hc1r
  let ex2r := (ensureSeededPool a2 ex1r 0 4).1
  let pool := (ensureSeededPool a2 ex1r 0 4).2
  have hpoolMsgs : pool.msgs = initMsgs ++ [topMsg] := by
    dsimp only [pool]; rw [hprepR.1]; exact h.hMsgs
  let ⟨ex1w, hwr, hid1w, hp1w, hw1w, hc1w⟩ :=
    applyAtomicWriteRange_futex_ok tid th.hbClocks.hbCur hprepR.2.2.2.2.1
  have hfind1w : findPool ex1w 0 4 = some pool := by
    rw [findPool_eq_of_pools hp1w]; exact hprepR.2.2.2.2.2
  have hprepW : prepareAtomicPool a2 ex1w false 0 4 = (ex1w, pool) := by
    unfold prepareAtomicPool
    rw [ite_bool_f rfl]
    unfold ensureSeededPool
    rw [hfind1w]
  refine ⟨ex2r, ex1w, pool,
    hprepR.2.2.2.1.trans (hid1r.trans h.hE2Id), hprepR.2.2.2.2.1,
    hprepR.2.2.2.2.2,
    hid1w.trans (hprepR.2.2.2.1.trans (hid1r.trans h.hE2Id)), hc1w, hfind1w,
    hprepR.2.1, hprepR.2.2.1, hpoolMsgs, ?_⟩
  unfold applyAtomicCasOrc11
  cases sp with
  | true => rfl
  | false =>
    dsimp only [LockWord.bytes, List.length, Nat.beq, Bool.not_true,
      Bool.not_false, Bool.and_false]
    rw [lookupLive_a2 h.hMem h.hA1 h.hA2,
      getExtra_e2 h.hExtras h.hE1Id h.hE2Id, hrr]
    dsimp only [prepareAtomicPool]
    change (match listGet? pool.msgs msgIdx with
      | none => none
      | some msg =>
        if !DenseTime.le (moViewGet th.moCur futexAddr) msg.toTs then none
        else match casBytesMatch wordTy LockWord.unlocked.val msg.bytes with
        | .error k => some (Except.error k)
        | .ok matched =>
          if matched && !false then
            if !true then none
            else match applyAtomicWriteRange tid true th.hbClocks.hbCur 0 4
                ex2r with
            | .error k => some (Except.error k)
            | .ok (ex1w', reframedW) =>
              let (ex2w', poolW) :=
                prepareAtomicPool a2 ex1w' reframedW 0 4
              if !DenseTime.lt msg.toTs toTs ||
                 !disjointFromPool msg.toTs toTs poolW.msgs then none
              else
                let (mem', ex3, th', sc') :=
                  commitAtomicRmwMsg .acquire 2 0 4 toTs msg
                    LockWord.locked.bytes s.mem ex2w' poolW s.sGlobalSc th
                some (Except.ok (true, msg.bytes, mem',
                  setExtra s.concExtras ex3, th', sc'))
          else
            if !true then none
            else
              let (th', sc') :=
                applyLoadViewUpdate .relaxed futexAddr msg s.sGlobalSc th
              some (Except.ok (false, msg.bytes, s.mem,
                setExtra s.concExtras (bumpHighWaterRange ex2r 0 4 msg.toTs),
                th', sc'))) = _
    cases listGet? pool.msgs msgIdx with
    | none => rfl
    | some msg =>
      dsimp only
      cases DenseTime.le (moViewGet th.moCur futexAddr) msg.toTs with
      | false => rfl
      | true =>
        cases casBytesMatch wordTy LockWord.unlocked.val msg.bytes with
        | error _ => rfl
        | ok matched =>
          cases matched with
          | false => rfl
          | true =>
            dsimp only
            rw [hwr]
            dsimp only
            rw [hprepW]
            rfl

private theorem step_at0 {s : ConcurrentState} {a1 a2 : Allocation}
    {e1 e2 : AllocConcExtra} {t0 t1 : ConcThreadState}
    {ph : ThreadId → ThreadPhase} {initMsgs : List AtomicMsgInterval}
    {topMsg : AtomicMsgInterval} {topWord : LockWord}
    {tid : ThreadId} {th : ConcThreadState}
    (h : FutexStateInv s a1 a2 e1 e2 t0 t1 ph initMsgs topMsg topWord)
    (hth : listGet? s.threads tid = some th) (hPh : ph tid = .at0) :
    (∀ act r, tryConcStepV2 futexProg s ⟨tid, act⟩ = some r →
      ∃ s', r = .step s' ∧ FutexInv s') ∧
    HasEnabledConcAction (tryConcStepV2 futexProg) s tid := by
  have hTi := (h.hThInv tid th hth).1
  rw [hPh] at hTi
  let ⟨htid, hsf, hmr, hst, f, hfr, hdef, hblk, hstmt, hsys, hLm⟩ := hTi
  let ⟨⟨o4, o5, o6, o7, o8, o9, o10, o11, hlocs⟩, _⟩ := hLm
  have hL : LocalsShape f.locals :=
    ⟨o4, o5, o6, o7, o8, o9, o10, o11, hlocs⟩
  have hbb : Trusted.MirSemantics.getElem? futexBody.basicBlocks f.blockIdx =
      some { statements := []
             terminator := .coreCall (.atomicCompareExchange wordTy)
               [.copy ⟨1, []⟩, wordOp 0, wordOp 1, ordAcquire, ordRelaxed]
               ⟨4, []⟩ (some 1) .continue_ } := by rw [hblk]; rfl
  have hidx : Nat.beq f.stmtIdx 0 = true := by rw [hstmt]; rfl
  have hargs := evalArgs_cas (mem := s.mem) hL
  have href := refValid_atom h.hMem h.hA1 h.hA2
  have haccs : operandsReadAccesses futexBody.locals f.locals s.mem
      [.copy ⟨1, []⟩, wordOp 0, wordOp 1, ordAcquire, ordRelaxed] = [] := by
    change operandReadAccesses mutexLocals f.locals s.mem (.copy ⟨1, []⟩) ++
      [] = []
    rw [accs_copy_atom hL]; rfl
  have hTidLt : tid < 2 := by rw [h.hThreads] at hth; exact listGet?_two_lt2 hth
  have hRun : ∀ msgIdx lo toTs sp,
      (tryConcStepV2 futexProg s ⟨tid, .atomicSelect msgIdx lo toTs sp⟩ =
        none) ∨
      (∃ s', tryConcStepV2 futexProg s
          ⟨tid, .atomicSelect msgIdx lo toTs sp⟩ =
        some (.step s') ∧ FutexInv s') := by
    intro msgIdx lo toTs sp
    rw [try_atomic_at hth hst hfr (by rw [hdef]; rfl) hbb hidx rfl rfl]
    let ⟨ex2r, ex2w, pool, hex2rid, hex2rc, hex2rp, hex2wid, hex2wc, _,
      hpo, hps, hpm, hcasEq⟩ :=
      cas_orc11_futex (tid := tid) (msgIdx := msgIdx) (toTs := toTs) (sp := sp)
        h hsf
    cases sp with
    | true =>
      exact Or.inl (atomic_cas_none_at hargs rfl rfl rfl rfl href rfl rfl rfl
        hcasEq)
    | false =>
      dsimp only at hcasEq
      cases hmg : listGet? pool.msgs msgIdx with
      | none =>
        rw [hmg] at hcasEq
        exact Or.inl (atomic_cas_none_at hargs rfl rfl rfl rfl href rfl rfl rfl
          hcasEq)
      | some msg =>
        rw [hmg] at hcasEq
        dsimp only at hcasEq
        cases hle : DenseTime.le (moViewGet th.moCur futexAddr) msg.toTs with
        | false =>
          rw [hle] at hcasEq
          exact Or.inl (atomic_cas_none_at hargs rfl rfl rfl rfl href rfl rfl
            rfl hcasEq)
        | true =>
          rw [hle] at hcasEq
          have hmem : msg ∈ initMsgs ++ [topMsg] := by
            rw [← hpm]; exact listGet?_mem hmg
          let ⟨_, ⟨w, hmw⟩, htoLe, _⟩ := h.hMsgProps msg hmem
          have hdec : decodeValV2 profileV2TargetEndian wordTy msg.bytes =
              .ok (some w.val) := by rw [hmw]; exact lockWord_decode w
          have hmatch := Eq.trans
            (congrArg (casBytesMatch wordTy LockWord.unlocked.val) hmw)
            (lockWord_casBytesMatch w)
          rw [hmatch] at hcasEq
          cases w with
          | locked =>
            dsimp only at hcasEq
            let locs2 : List LocalSlot :=
              [.immediate (some .unit), .immediate (some (ptrTo 2)),
               .immediate (some (ptrTo 1)),
               .immediate (some (.optionVal none)),
               .immediate (some (.adtVal 1 (.tuple [LockWord.locked.val]))),
               .immediate o5, .immediate o6, .immediate o7, .immediate o8,
               .immediate o9, .immediate o10, .immediate o11]
            have hwr := writeCallResultV2_local_imm_at (body := futexBody)
              (frame := f) (mem := s.mem) (locals1 := f.locals)
              (locals2 := locs2) (dstId := 4) (dstTy := resultWordTy)
              (dstOpt := o4) (val := .adtVal 1 (.tuple [LockWord.locked.val]))
              (bbNext := 1) rfl rfl (lockWord_checkErr .locked)
              (by rw [hlocs]; rfl) (by rw [hlocs]; rfl)
            have hstep := atomic_cas_fail_at (dst := ⟨4, []⟩)
              (target := some 1) (lo := lo) hargs rfl rfl rfl rfl href rfl rfl
              rfl hcasEq hdec
            rw [haccs, finishAtomicConcStepV2_empty_accs_at hwr] at hstep
            refine Or.inr ⟨_, hstep, ?_⟩
            have hbh := bumpHighWaterRange_id ex2r 0 4 msg.toTs
            let f' : FrameState :=
              { f with blockIdx := 1, stmtIdx := 0, locals := locs2 }
            have hTh' : ThreadInv tid (.at1_0_err .locked)
                (tickThreadHb {
                  (applyLoadViewUpdate .relaxed futexAddr msg s.sGlobalSc th).1
                  with frames := f' :: th.frames.drop 1 }) := by
              rw [hfr]
              exact ⟨htid, hsf, hmr, hst, f', rfl, hdef, rfl, rfl, hsys,
                ⟨⟨some (.adtVal 1 (.tuple [LockWord.locked.val])), o5, o6,
                  o7, o8, o9, o10, o11, rfl⟩, rfl⟩⟩
            have hMo' : DenseLe (moViewGet
                (applyLoadViewUpdate .relaxed futexAddr msg s.sGlobalSc
                  th).1.moCur futexAddr) topMsg.toTs :=
              denseLe_moViewGet_set_lub (h.hThInv tid th hth).2
                (fun _ => htoLe)
            exact pres_load_active (newPh := .at1_0_err .locked) h hth
              (hbh.1.trans hex2rid)
              (futexCell_of_same_clocks hbh.2.2.1 hbh.2.2.2 hex2rc)
              (by rw [findPool_eq_of_pools hbh.2.1]; exact hex2rp) hpm hTh' hMo'
              (by rw [hPh]; rfl) rfl (by rw [hPh]; intro hx; nomatch hx)
              (fun hx => nomatch hx)
              ⟨(by rw [hPh]; intro hx; nomatch hx),
               (by rw [hPh]; intro hx; nomatch hx)⟩
          | contended =>
            dsimp only at hcasEq
            let locs2 : List LocalSlot :=
              [.immediate (some .unit), .immediate (some (ptrTo 2)),
               .immediate (some (ptrTo 1)),
               .immediate (some (.optionVal none)),
               .immediate (some (.adtVal 1 (.tuple [LockWord.contended.val]))),
               .immediate o5, .immediate o6, .immediate o7, .immediate o8,
               .immediate o9, .immediate o10, .immediate o11]
            have hwr := writeCallResultV2_local_imm_at (body := futexBody)
              (frame := f) (mem := s.mem) (locals1 := f.locals)
              (locals2 := locs2) (dstId := 4) (dstTy := resultWordTy)
              (dstOpt := o4)
              (val := .adtVal 1 (.tuple [LockWord.contended.val]))
              (bbNext := 1) rfl rfl (lockWord_checkErr .contended)
              (by rw [hlocs]; rfl) (by rw [hlocs]; rfl)
            have hstep := atomic_cas_fail_at (dst := ⟨4, []⟩)
              (target := some 1) (lo := lo) hargs rfl rfl rfl rfl href rfl rfl
              rfl hcasEq hdec
            rw [haccs, finishAtomicConcStepV2_empty_accs_at hwr] at hstep
            refine Or.inr ⟨_, hstep, ?_⟩
            have hbh := bumpHighWaterRange_id ex2r 0 4 msg.toTs
            let f' : FrameState :=
              { f with blockIdx := 1, stmtIdx := 0, locals := locs2 }
            have hTh' : ThreadInv tid (.at1_0_err .contended)
                (tickThreadHb {
                  (applyLoadViewUpdate .relaxed futexAddr msg s.sGlobalSc th).1
                  with frames := f' :: th.frames.drop 1 }) := by
              rw [hfr]
              exact ⟨htid, hsf, hmr, hst, f', rfl, hdef, rfl, rfl, hsys,
                ⟨⟨some (.adtVal 1 (.tuple [LockWord.contended.val])), o5,
                  o6, o7, o8, o9, o10, o11, rfl⟩, rfl⟩⟩
            have hMo' : DenseLe (moViewGet
                (applyLoadViewUpdate .relaxed futexAddr msg s.sGlobalSc
                  th).1.moCur futexAddr) topMsg.toTs :=
              denseLe_moViewGet_set_lub (h.hThInv tid th hth).2
                (fun _ => htoLe)
            exact pres_load_active (newPh := .at1_0_err .contended) h hth
              (hbh.1.trans hex2rid)
              (futexCell_of_same_clocks hbh.2.2.1 hbh.2.2.2 hex2rc)
              (by rw [findPool_eq_of_pools hbh.2.1]; exact hex2rp) hpm hTh' hMo'
              (by rw [hPh]; rfl) rfl (by rw [hPh]; intro hx; nomatch hx)
              (fun hx => nomatch hx)
              ⟨(by rw [hPh]; intro hx; nomatch hx),
               (by rw [hPh]; intro hx; nomatch hx)⟩
          | unlocked =>
            dsimp only at hcasEq
            cases hlt : DenseTime.lt msg.toTs toTs with
            | false =>
              rw [hlt] at hcasEq
              exact Or.inl (atomic_cas_none_at hargs rfl rfl rfl rfl href rfl
                rfl rfl hcasEq)
            | true =>
              rw [hlt] at hcasEq
              cases hdisj : disjointFromPool msg.toTs toTs pool.msgs with
              | false =>
                rw [hdisj] at hcasEq
                exact Or.inl (atomic_cas_none_at hargs rfl rfl rfl rfl href rfl
                  rfl rfl hcasEq)
              | true =>
                rw [hdisj] at hcasEq
                have hlen := chain_rmw_must_be_last pool.msgs msgIdx msg toTs
                  (by rw [hpm]; exact h.hConn)
                  (fun m hm => (h.hMsgProps m (by rw [← hpm]; exact hm)).1)
                  hmg hlt hdisj
                have hEqTop : msg = topMsg :=
                  listGet?_eq_last_of_len initMsgs topMsg msg msgIdx
                    (by rw [← hpm]; exact hmg) (by rw [← hpm]; exact hlen)
                subst msg
                have hTopUn : topWord = .unlocked :=
                  lockWord_bytes_inj (h.hTopBytes.symm.trans hmw)
                have hNoOld := h.hTopUnlocked.1 hTopUn
                let moCurRead := moViewJoin th.moCur topMsg.relMoView
                let hbCurRead := hbJoin th.hbClocks.hbCur topMsg.relHbClock
                let moCur' := moViewSet moCurRead futexAddr toTs
                let newMsg : AtomicMsgInterval :=
                  { fromTs := topMsg.toTs, toTs := toTs,
                    bytes := LockWord.locked.bytes,
                    relMoView := moViewJoin topMsg.relMoView th.moRel,
                    relHbClock := hbJoin topMsg.relHbClock
                      th.hbClocks.hbFenceRel,
                    sRel := moViewJoin topMsg.sRel th.sHbRel }
                let app := appendAtomicMsg 2 0 4 newMsg s.mem ex2w pool
                let thPost : ConcThreadState :=
                  { th with
                    moCur := moCur'
                    moAcq := moViewJoin th.moAcq topMsg.relMoView
                    sHbCur := moViewJoin th.sHbCur topMsg.sRel
                    sHbAcq := moViewJoin th.sHbAcq topMsg.sRel
                    hbClocks := { th.hbClocks with
                      hbCur := hbCurRead
                      hbFenceAcq := hbJoin th.hbClocks.hbFenceAcq
                        topMsg.relHbClock }
                    scMixed := true }
                have hcasOk : applyAtomicCasGated false tid .acquire .relaxed
                    2 0 4 msgIdx toTs false
                    (casBytesMatch wordTy LockWord.unlocked.val)
                    LockWord.locked.bytes s th =
                    some (.ok (true, topMsg.bytes, app.1,
                      setExtra s.concExtras app.2, thPost, s.sGlobalSc)) := by
                  rw [hcasEq]
                  dsimp only [Bool.not_true, Bool.false_or, commitAtomicRmwMsg,
                    AtomicOrdering.beq, app, newMsg, thPost, moCur', moCurRead,
                    hbCurRead]
                  cases th.scMixed with
                  | true => rfl
                  | false => rfl
                let locs2 : List LocalSlot :=
                  [.immediate (some .unit), .immediate (some (ptrTo 2)),
                   .immediate (some (ptrTo 1)),
                   .immediate (some (.optionVal none)),
                   .immediate (some (.adtVal 0 (.tuple
                     [LockWord.unlocked.val]))),
                   .immediate o5, .immediate o6, .immediate o7, .immediate o8,
                   .immediate o9, .immediate o10, .immediate o11]
                have hwr := writeCallResultV2_local_imm_at (body := futexBody)
                  (frame := f) (mem := app.1) (locals1 := f.locals)
                  (locals2 := locs2) (dstId := 4) (dstTy := resultWordTy)
                  (dstOpt := o4)
                  (val := .adtVal 0 (.tuple [LockWord.unlocked.val]))
                  (bbNext := 1) rfl rfl (lockWord_checkOk .unlocked)
                  (by rw [hlocs]; rfl) (by rw [hlocs]; rfl)
                have hstep := atomic_cas_ok_at (dst := ⟨4, []⟩)
                  (target := some 1) (lo := lo) hargs rfl rfl rfl rfl href rfl
                  rfl rfl hcasOk hdec
                rw [haccs, finishAtomicConcStepV2_empty_accs_at hwr] at hstep
                refine Or.inr ⟨_, hstep, ?_⟩
                have happ := appendAtomicMsg_futex (newMsg := newMsg)
                  (w := .locked) h.hMem h.hA1 h.hA2 hpo hps hex2wc rfl
                let ⟨a2', hMem', hA2'⟩ := happ.1
                have hTopRelMo : DenseLe (moViewGet topMsg.relMoView futexAddr)
                    topMsg.toTs :=
                  (h.hMsgProps topMsg
                    (mem_append_singleton initMsgs topMsg)).2.2.2
                have hTopLe : DenseLe topMsg.toTs toTs := denseLe_of_lt hlt
                have hNewRelMo : DenseLe (moViewGet newMsg.relMoView futexAddr)
                    toTs := by
                  dsimp only [newMsg]; rw [hmr]
                  exact denseLe_moViewGet_join_lub
                    (denseLe_trans hTopRelMo hTopLe) (denseLe_bot _)
                have hMo' : DenseLe (moViewGet moCur' futexAddr) toTs :=
                  denseLe_moViewGet_set_lub
                    (denseLe_moViewGet_join_lub
                      (denseLe_trans (h.hThInv tid th hth).2 hTopLe)
                      (denseLe_trans hTopRelMo hTopLe))
                    (fun _ => denseLe_refl _)
                let f' : FrameState :=
                  { f with blockIdx := 1, stmtIdx := 0, locals := locs2 }
                let thFin : ConcThreadState :=
                  tickThreadHb { thPost with frames := f' :: th.frames.drop 1 }
                have hTh' : ThreadInv tid .at1_0_ok thFin := by
                  dsimp only [thFin, thPost]; rw [hfr]
                  exact ⟨htid, hsf, hmr, hst, f', rfl, hdef, rfl, rfl, hsys,
                    ⟨⟨some (.adtVal 0 (.tuple [LockWord.unlocked.val])), o5,
                      o6, o7, o8, o9, o10, o11, rfl⟩, rfl⟩⟩
                refine pres_rmw_step (newMsg := newMsg) (newW := .locked)
                  (newPh := .at1_0_ok)
                  (pool' := { pool with msgs := pool.msgs ++ [newMsg] })
                  h hth hMem' hA2' (happ.2.1.trans hex2wid) happ.2.2.1
                  happ.2.2.2 (by dsimp only; rw [hpm]) rfl hlt rfl hNewRelMo
                  hTh' hMo' (by rw [hPh]; intro hx; nomatch hx)
                  (fun hx => nomatch hx) ?_ ?_ ?_ ?_ ?_
                · intro i j hi hj h1 h2
                  have ei : i = tid := by
                    cases heq : Nat.beq i tid with
                    | true => exact nat_beq_eq_ _ _ heq
                    | false =>
                      have hne : i ≠ tid := fun e => by
                        rw [e, nat_beq_refl_] at heq; nomatch heq
                      rw [updPh_ne _ _ hne, hNoOld i hi] at h1; nomatch h1
                  have ej : j = tid := by
                    cases heq : Nat.beq j tid with
                    | true => exact nat_beq_eq_ _ _ heq
                    | false =>
                      have hne : j ≠ tid := fun e => by
                        rw [e, nat_beq_refl_] at heq; nomatch heq
                      rw [updPh_ne _ _ hne, hNoOld j hj] at h2; nomatch h2
                  rw [ei, ej]
                · refine ⟨(fun hx => nomatch hx), (fun hall => ?_)⟩
                  have ht := hall tid hTidLt
                  rw [updPh_same] at ht; nomatch ht
                · intro b hb
                  have hp := h.hPayload b hb
                  refine ⟨(fun j thj hgj hhj => ?_), (fun hx => nomatch hx)⟩
                  cases listGet?_listSet_cases hth hgj with
                  | inl he =>
                    have ⟨_, ey⟩ := he
                    subst ey
                    dsimp only [thFin, tickThreadHb, thPost, hbCurRead]
                    rw [htid]
                    exact hbPairLe_hbTick
                      (hbPairLe_hbJoin_right (hp.2.2.2 hTopUn))
                  | inr hne =>
                    have hjLt : j < 2 := by
                      rw [h.hThreads] at hne; exact listGet?_two_lt2 hne.2
                    rw [updPh_ne _ _ hne.1, hNoOld j hjLt] at hhj; nomatch hhj
                · intro m hm hmb
                  cases mem_append_cases hm with
                  | inr hnew => subst hnew; nomatch hmb
                  | inl hold =>
                    cases h.hContended m hold hmb with
                    | inl h1 => exact Or.inl h1
                    | inr hrest =>
                      cases hrest with
                      | inl h2 => rw [hTopUn] at h2; nomatch h2
                      | inr h3 =>
                        let ⟨i, thi, hgi, hpi, hlti⟩ := h3
                        have hne : i ≠ tid := fun e => by
                          rw [e, hPh] at hpi
                          cases hpi with
                          | inl a => nomatch a
                          | inr b => nomatch b
                        refine Or.inr (Or.inr ⟨i, thi, ?_, ?_, hlti⟩)
                        · rw [listGet?_listSet_ne (fun e => hne e.symm)]
                          exact hgi
                        · rw [updPh_ne _ _ hne]; exact hpi
                · intro w hw hww
                  have hneW : w ≠ tid := fun e => by
                    rw [e, updPh_same] at hww; nomatch hww
                  rw [updPh_ne _ _ hneW] at hww
                  let ⟨o, ho, hneOW, hcov⟩ := h.hWaiterCov w hw hww
                  cases hcov with
                  | inl hhd => rw [hTopUn] at hhd; nomatch hhd.2
                  | inr hwk =>
                    have hneOT : o ≠ tid := fun e => by
                      rw [e, hPh] at hwk
                      cases hwk with
                      | inl a => nomatch a
                      | inr b => nomatch b
                    refine ⟨o, ho, hneOW, ?_⟩
                    rw [updPh_ne _ _ hneOT]; exact Or.inr hwk
  refine ⟨fun act r htry => ?_, ?_⟩
  · cases act with
    | stepNormal =>
      rw [try_atomic_at hth hst hfr (by rw [hdef]; rfl) hbb hidx rfl rfl,
        atomic_cas_stepNormal_none hargs rfl rfl rfl rfl href rfl rfl
          rfl] at htry
      nomatch htry
    | atomicSelect msgIdx lo toTs sp =>
      cases hRun msgIdx lo toTs sp with
      | inl hnone => rw [hnone] at htry; nomatch htry
      | inr hok =>
        let ⟨s', hstep, hInv'⟩ := hok
        rw [hstep] at htry
        exact ⟨s', (Option.some.inj htry).symm, hInv'⟩
  · refine ⟨.atomicSelect initMsgs.length .bot
      (DenseTime.stepRight topMsg.toTs) false, ?_⟩
    rw [try_atomic_at hth hst hfr (by rw [hdef]; rfl) hbb hidx rfl rfl]
    let ⟨_, _, pool, _, _, _, _, _, _, _, _, hpm, hcasEq⟩ :=
      cas_orc11_futex (tid := tid) (msgIdx := initMsgs.length)
        (toTs := DenseTime.stepRight topMsg.toTs) (sp := false) h hsf
    dsimp only at hcasEq
    have hlast : listGet? pool.msgs initMsgs.length = some topMsg := by
      rw [hpm]; exact listGet?_append_last initMsgs topMsg
    have hle : DenseTime.le (moViewGet th.moCur futexAddr) topMsg.toTs =
        true := (h.hThInv tid th hth).2
    have hdec : decodeValV2 profileV2TargetEndian wordTy topMsg.bytes =
        .ok (some topWord.val) := by
      rw [h.hTopBytes]; exact lockWord_decode topWord
    have hmatch := Eq.trans
      (congrArg (casBytesMatch wordTy LockWord.unlocked.val) h.hTopBytes)
      (lockWord_casBytesMatch topWord)
    rw [hlast] at hcasEq
    dsimp only at hcasEq
    rw [hle] at hcasEq
    rw [hmatch] at hcasEq
    cases topWord with
    | locked =>
      rw [atomic_cas_fail_at hargs rfl rfl rfl rfl href rfl rfl rfl hcasEq hdec]
      rfl
    | contended =>
      rw [atomic_cas_fail_at hargs rfl rfl rfl rfl href rfl rfl rfl hcasEq hdec]
      rfl
    | unlocked =>
      have hlt : DenseTime.lt topMsg.toTs (DenseTime.stepRight topMsg.toTs) =
          true := denseLt_stepRight topMsg.toTs
      have hdisj : disjointFromPool topMsg.toTs
          (DenseTime.stepRight topMsg.toTs) pool.msgs = true :=
        disjointFromPool_of_le topMsg.toTs (DenseTime.stepRight topMsg.toTs)
          pool.msgs
          (fun m hm => (h.hMsgProps m (by rw [← hpm]; exact hm)).2.2.1)
      dsimp only at hcasEq
      rw [hlt, hdisj] at hcasEq
      rw [atomic_cas_ok_at hargs rfl rfl rfl rfl href rfl rfl rfl hcasEq hdec]
      rfl

/-! ## 5. Preservation and All-Interleavings Fault Freedom -/

private theorem nonAtomic_to_try_and_enabled {s : ConcurrentState}
    {tid : ThreadId}
    (h : (∃ s', tryConcStepV2 futexProg s ⟨tid, .stepNormal⟩ =
          some (.step s') ∧ FutexInv s') ∧
        (∀ msgIdx lo hi sp,
          tryConcStepV2 futexProg s ⟨tid, .atomicSelect msgIdx lo hi sp⟩ =
            none)) :
    (∀ act r, tryConcStepV2 futexProg s ⟨tid, act⟩ = some r →
      ∃ s', r = .step s' ∧ FutexInv s') ∧
    HasEnabledConcAction (tryConcStepV2 futexProg) s tid := by
  let ⟨⟨s', hst, hInv'⟩, hnone⟩ := h
  refine ⟨fun act r htry => ?_, ⟨.stepNormal, by rw [hst]; rfl⟩⟩
  cases act with
  | stepNormal =>
    rw [hst] at htry
    exact ⟨s', (Option.some.inj htry).symm, hInv'⟩
  | atomicSelect m lo hi sp =>
    rw [hnone m lo hi sp] at htry
    nomatch htry

/-- Every `.active` thread under `FutexInv` has an enabled `ConcThreadAction`.
-/
theorem futexInv_active_enabled {s : ConcurrentState} (hInv : FutexInv s)
    {tid : ThreadId} {th : ConcThreadState}
    (hth : listGet? s.threads tid = some th) (hst : th.status = .active) :
    HasEnabledConcAction (tryConcStepV2 futexProg) s tid := by
  let ⟨a1, a2, e1, e2, t0, t1, ph, initMsgs, topMsg, topWord, h⟩ := hInv
  cases hPh : ph tid with
  | at0 => exact (step_at0 h hth hPh).2
  | at1_0_ok =>
    exact (nonAtomic_to_try_and_enabled
      (step_at1_0 (isOk := true) (ew := .unlocked) h hth hPh)).2
  | at1_0_err w =>
    exact (nonAtomic_to_try_and_enabled
      (step_at1_0 (isOk := false) (ew := w) h hth hPh)).2
  | at1_1_ok =>
    exact (nonAtomic_to_try_and_enabled (step_at1_1 (isOk := true) h hth hPh)).2
  | at1_1_err =>
    exact (nonAtomic_to_try_and_enabled
      (step_at1_1 (isOk := false) h hth hPh)).2
  | at2 => exact (step_at2 h hth hPh).2
  | at3 w => exact (nonAtomic_to_try_and_enabled (step_at3 h hth hPh)).2
  | at4 => exact (step_at4 h hth hPh).2
  | at5 w => exact (nonAtomic_to_try_and_enabled (step_at5 h hth hPh)).2
  | at6 => exact (step_at6 h hth hPh).2
  | waiting =>
    have hTi := (h.hThInv tid th hth).1
    rw [hPh] at hTi
    rw [hTi.2.2.2.1] at hst
    nomatch hst
  | at7 => exact (nonAtomic_to_try_and_enabled (step_at7 h hth hPh)).2
  | at8_0 => exact (nonAtomic_to_try_and_enabled (step_at8_0 h hth hPh)).2
  | at8_1 => exact (step_at8_1 h hth hPh).2
  | at9 w => exact (nonAtomic_to_try_and_enabled (step_at9 h hth hPh)).2
  | at10 => exact (nonAtomic_to_try_and_enabled (step_at10 h hth hPh)).2
  | at11 => exact (nonAtomic_to_try_and_enabled (step_at11 h hth hPh)).2
  | finished =>
    have hTi := (h.hThInv tid th hth).1
    rw [hPh] at hTi
    let ⟨_, hout⟩ := hTi.2.2.2.2
    rw [hout] at hst
    nomatch hst

/-- Every accepted `tryConcStepV2` transition from a `FutexInv` state steps
cleanly (never faults) and preserves `FutexInv`. -/
theorem futexInv_try_step {s : ConcurrentState} (hInv : FutexInv s)
    {c : ConcChoice} {r : StepResult ConcurrentState TerminalOut}
    (htry : tryConcStepV2 futexProg s c = some r) :
    ∃ s', r = .step s' ∧ FutexInv s' := by
  let ⟨a1, a2, e1, e2, t0, t1, ph, initMsgs, topMsg, topWord, h⟩ := hInv
  cases c with
  | mk tid act =>
    cases hth : listGet? s.threads tid with
    | none => rw [try_none_tid hth] at htry; nomatch htry
    | some th =>
      cases hPh : ph tid with
      | at0 => exact (step_at0 h hth hPh).1 act r htry
      | at1_0_ok =>
        exact (nonAtomic_to_try_and_enabled
          (step_at1_0 (isOk := true) (ew := .unlocked) h hth hPh)).1 act r htry
      | at1_0_err w =>
        exact (nonAtomic_to_try_and_enabled
          (step_at1_0 (isOk := false) (ew := w) h hth hPh)).1 act r htry
      | at1_1_ok =>
        exact (nonAtomic_to_try_and_enabled
          (step_at1_1 (isOk := true) h hth hPh)).1 act r htry
      | at1_1_err =>
        exact (nonAtomic_to_try_and_enabled
          (step_at1_1 (isOk := false) h hth hPh)).1 act r htry
      | at2 => exact (step_at2 h hth hPh).1 act r htry
      | at3 w =>
        exact (nonAtomic_to_try_and_enabled (step_at3 h hth hPh)).1 act r htry
      | at4 => exact (step_at4 h hth hPh).1 act r htry
      | at5 w =>
        exact (nonAtomic_to_try_and_enabled (step_at5 h hth hPh)).1 act r htry
      | at6 => exact (step_at6 h hth hPh).1 act r htry
      | waiting =>
        exact (nonAtomic_to_try_and_enabled (step_waiting h hth hPh)).1 act r
          htry
      | at7 =>
        exact (nonAtomic_to_try_and_enabled (step_at7 h hth hPh)).1 act r htry
      | at8_0 =>
        exact (nonAtomic_to_try_and_enabled (step_at8_0 h hth hPh)).1 act r htry
      | at8_1 => exact (step_at8_1 h hth hPh).1 act r htry
      | at9 w =>
        exact (nonAtomic_to_try_and_enabled (step_at9 h hth hPh)).1 act r htry
      | at10 =>
        exact (nonAtomic_to_try_and_enabled (step_at10 h hth hPh)).1 act r htry
      | at11 =>
        exact (nonAtomic_to_try_and_enabled (step_at11 h hth hPh)).1 act r htry
      | finished =>
        have hTi := (h.hThInv tid th hth).1
        rw [hPh] at hTi
        let ⟨_, hout⟩ := hTi.2.2.2.2
        rw [try_finished_none hth hout] at htry
        nomatch htry

private theorem concStep_to_try {s : ConcurrentState}
    {r : StepResult ConcurrentState TerminalOut} (hInv : FutexInv s)
    (hStep : ConcStepV2 futexProg s r) :
    ∃ c, tryConcStepV2 futexProg s c = some r := by
  let ⟨c, hValid, hEval⟩ := hStep
  cases hValid with
  | inl hSome =>
    cases hTry : tryConcStepV2 futexProg s c with
    | none => rw [hTry] at hSome; nomatch hSome
    | some r' =>
      dsimp only [evalConcChoiceCore] at hEval
      rw [hTry] at hEval
      subst hEval
      exact ⟨c, hTry⟩
  | inr hStuck =>
    let ⟨th, hth, hst, hNoEn, _⟩ := hStuck
    exact False.elim (hNoEn (futexInv_active_enabled hInv hth hst))

/-- `FutexInv` is preserved by every `ConcStepV2` step of `futexProg`. -/
theorem futexInv_step {s s' : ConcurrentState} (hInv : FutexInv s)
    (hStep : ConcStepV2 futexProg s (.step s')) : FutexInv s' := by
  let ⟨_, hTry⟩ := concStep_to_try hInv hStep
  let ⟨s'', hEq, hInv'⟩ := futexInv_try_step hInv hTry
  have hS : s' = s'' := StepResult.step.inj hEq
  rw [hS]
  exact hInv'

/-- Every state reachable from `s2` under `futexProg` satisfies `FutexInv`. -/
theorem futexInv_reaches {s : ConcurrentState}
    (hReach : ConcReachesV2 futexProg s2 s) : FutexInv s := by
  induction hReach with
  | refl => exact futexInv_init
  | tail _ hStep ih => exact futexInv_step ih hStep

/-- No `ConcStepV2` transition from a `FutexInv` state faults. -/
theorem futexInv_no_fault {s : ConcurrentState}
    {r : StepResult ConcurrentState TerminalOut} (hInv : FutexInv s)
    (hStep : ConcStepV2 futexProg s r) : ∀ k, r ≠ .fault k := by
  intro k hEq
  let ⟨_, hTry⟩ := concStep_to_try hInv hStep
  let ⟨_, hStepEq, _⟩ := futexInv_try_step hInv hTry
  rw [hEq] at hStepEq
  nomatch hStepEq

/-- All-interleavings fault freedom and data-race freedom for the two-thread
futex mutex `futexProg` starting from `s2`, over every interleaving, symbolic
`DenseTime` choice, and demonic spurious wakeup. -/
theorem futex_mutex_all_interleavings_no_fault :
    ∀ s r, ConcReachesV2 futexProg s2 s → ConcStepV2 futexProg s r →
      ∀ k, r ≠ .fault k :=
  fun _ _ hReach hStep => futexInv_no_fault (futexInv_reaches hReach) hStep

/-! ## 6. Progress Witnesses for Deadlock Freedom -/

/-- Remaining steps for the covering active thread `o` to wake a waiter. -/
@[expose] def holderProgressRank : ThreadPhase → Nat
  | .at10 => 0
  | .at9 .contended => 1
  | .at8_1 => 2
  | .at8_0 => 3
  | .at7 => 4
  | .at5 .unlocked => 5
  | .at1_1_ok => 6
  | .at1_0_ok => 7
  | _ => 8

/-- Remaining steps for an unblocked thread (holder or with `UNLOCKED` top
word) to reach `.finished`. -/
@[expose] def finishRank : ThreadPhase → Nat
  | .finished => 0
  | .at11 => 1
  | .at10 => 2
  | .at9 _ => 3
  | .at8_1 => 4
  | .at8_0 => 5
  | .at7 => 6
  | .at5 .unlocked => 7
  | .at1_1_ok => 8
  | .at1_0_ok => 9
  | .at4 => 10
  | .at0 => 10
  | .at3 .unlocked => 11
  | .at3 .locked => 11
  | .at2 => 12
  | .at6 => 13
  | .at1_1_err => 13
  | .at1_0_err _ => 14
  | .at3 .contended => 14
  | .at5 .locked => 14
  | .at5 .contended => 14
  | .waiting => 14

private theorem append_singleton_last_eq {α : Type} :
    ∀ {xs ys : List α} {x y : α}, xs ++ [x] = ys ++ [y] → x = y
  | [], [], _, _, h => by injection h
  | [], _ :: ys, _, _, h => by
    injection h with _ htl
    cases ys with
    | nil => nomatch htl
    | cons _ _ => nomatch htl
  | _ :: xs, [], _, _, h => by
    injection h with _ htl
    cases xs with
    | nil => nomatch htl
    | cons _ _ => nomatch htl
  | _ :: _, _ :: _, _, _, h => by
    injection h with _ htl
    exact append_singleton_last_eq htl

private theorem bv128_ne_of_toNat {a b : Nat}
    (h : BitVec.ofNat 128 a = BitVec.ofNat 128 b)
    (hne : (BitVec.ofNat 128 a).toNat ≠ (BitVec.ofNat 128 b).toNat) : False :=
  hne (congrArg BitVec.toNat h)

private theorem isizeVal_0_ne_1 (h : isizeVal 0 = isizeVal 1) : False := by
  unfold isizeVal at h
  injection h with hs
  injection hs with _ _ hbv
  exact bv128_ne_of_toNat hbv (by decide)

private theorem lockWord_val_inj {w1 w2 : LockWord}
    (h : w1.val = w2.val) : w1 = w2 := by
  cases w1 with
  | unlocked =>
    cases w2 with
    | unlocked => rfl
    | locked =>
      unfold LockWord.val at h
      injection h with hs; injection hs with _ _ hbv
      exact False.elim (bv128_ne_of_toNat hbv (by decide))
    | contended =>
      unfold LockWord.val at h
      injection h with hs; injection hs with _ _ hbv
      exact False.elim (bv128_ne_of_toNat hbv (by decide))
  | locked =>
    cases w2 with
    | unlocked =>
      unfold LockWord.val at h
      injection h with hs; injection hs with _ _ hbv
      exact False.elim (bv128_ne_of_toNat hbv (by decide))
    | locked => rfl
    | contended =>
      unfold LockWord.val at h
      injection h with hs; injection hs with _ _ hbv
      exact False.elim (bv128_ne_of_toNat hbv (by decide))
  | contended =>
    cases w2 with
    | unlocked =>
      unfold LockWord.val at h
      injection h with hs; injection hs with _ _ hbv
      exact False.elim (bv128_ne_of_toNat hbv (by decide))
    | locked =>
      unfold LockWord.val at h
      injection h with hs; injection hs with _ _ hbv
      exact False.elim (bv128_ne_of_toNat hbv (by decide))
    | contended => rfl

private theorem threadInv_active_parts {i : ThreadId} {p : ThreadPhase}
    {th : ConcThreadState} (h : ThreadInv i p th)
    (hnf : p ≠ .finished) (hnw : p ≠ .waiting) :
    th.status = .active ∧
    ∃ f, th.frames = [f] ∧ f.blockIdx = p.blockIdx ∧
      f.stmtIdx = p.stmtIdx ∧ LocalsMatch p f.locals := by
  cases p with
  | finished => exact False.elim (hnf rfl)
  | waiting => exact False.elim (hnw rfl)
  | at0 | at1_0_ok | at1_0_err _ | at1_1_ok | at1_1_err | at2 | at3 _
  | at4 | at5 _ | at6 | at7 | at8_0 | at8_1 | at9 _ | at10 | at11 =>
    let ⟨_, _, _, hst, f, hfr, _, hblk, hstmt, _, hlm⟩ := h
    exact ⟨hst, f, hfr, hblk, hstmt, hlm⟩

private theorem phase_eq_of_active {p1 p2 : ThreadPhase}
    {locs : List LocalSlot}
    (hb : p1.blockIdx = p2.blockIdx) (hs : p1.stmtIdx = p2.stmtIdx)
    (hl1 : LocalsMatch p1 locs) (hl2 : LocalsMatch p2 locs)
    (hnf1 : p1 ≠ .finished) (hnw1 : p1 ≠ .waiting)
    (hnf2 : p2 ≠ .finished) (hnw2 : p2 ≠ .waiting) : p1 = p2 := by
  cases p1 with
  | finished => exact False.elim (hnf1 rfl)
  | waiting => exact False.elim (hnw1 rfl)
  | at0 =>
    cases p2 with
    | at0 => rfl
    | at1_0_ok | at1_0_err _ | at1_1_ok | at1_1_err | at2 | at3 _ | at4
    | at5 _ | at6 | waiting | at7 | at8_0 | at8_1 | at9 _ | at10 | at11
    | finished => nomatch hb
  | at1_0_ok =>
    cases p2 with
    | at1_0_ok => rfl
    | at1_0_err w =>
      have he := hl1.2.symm.trans hl2.2
      injection he with h1; injection h1 with h2; injection h2 with h3
      nomatch h3
    | at1_1_ok | at1_1_err => nomatch hs
    | at0 | at2 | at3 _ | at4 | at5 _ | at6 | waiting | at7 | at8_0 | at8_1
    | at9 _ | at10 | at11 | finished => nomatch hb
  | at1_0_err w1 =>
    cases p2 with
    | at1_0_ok =>
      have he := hl1.2.symm.trans hl2.2
      injection he with h1; injection h1 with h2; injection h2 with h3
      nomatch h3
    | at1_0_err w2 =>
      have he := hl1.2.symm.trans hl2.2
      injection he with h1; injection h1 with h2; injection h2 with h3
      injection h3 with _ h4; injection h4 with h5; injection h5 with h6 _
      exact congrArg ThreadPhase.at1_0_err (lockWord_val_inj h6)
    | at1_1_ok | at1_1_err => nomatch hs
    | at0 | at2 | at3 _ | at4 | at5 _ | at6 | waiting | at7 | at8_0 | at8_1
    | at9 _ | at10 | at11 | finished => nomatch hb
  | at1_1_ok =>
    cases p2 with
    | at1_1_ok => rfl
    | at1_1_err =>
      have he := hl1.2.symm.trans hl2.2
      injection he with h1; injection h1 with h2; injection h2 with h3
      exact False.elim (isizeVal_0_ne_1 h3)
    | at1_0_ok | at1_0_err _ => nomatch hs
    | at0 | at2 | at3 _ | at4 | at5 _ | at6 | waiting | at7 | at8_0 | at8_1
    | at9 _ | at10 | at11 | finished => nomatch hb
  | at1_1_err =>
    cases p2 with
    | at1_1_err => rfl
    | at1_1_ok =>
      have he := hl2.2.symm.trans hl1.2
      injection he with h1; injection h1 with h2; injection h2 with h3
      exact False.elim (isizeVal_0_ne_1 h3)
    | at1_0_ok | at1_0_err _ => nomatch hs
    | at0 | at2 | at3 _ | at4 | at5 _ | at6 | waiting | at7 | at8_0 | at8_1
    | at9 _ | at10 | at11 | finished => nomatch hb
  | at2 =>
    cases p2 with
    | at2 => rfl
    | at0 | at1_0_ok | at1_0_err _ | at1_1_ok | at1_1_err | at3 _ | at4
    | at5 _ | at6 | waiting | at7 | at8_0 | at8_1 | at9 _ | at10 | at11
    | finished => nomatch hb
  | at3 w1 =>
    cases p2 with
    | at3 w2 =>
      have he := hl1.2.symm.trans hl2.2
      injection he with h1; injection h1 with h2; injection h2 with h3
      exact congrArg ThreadPhase.at3 (lockWord_val_inj h3)
    | at0 | at1_0_ok | at1_0_err _ | at1_1_ok | at1_1_err | at2 | at4
    | at5 _ | at6 | waiting | at7 | at8_0 | at8_1 | at9 _ | at10 | at11
    | finished => nomatch hb
  | at4 =>
    cases p2 with
    | at4 => rfl
    | at0 | at1_0_ok | at1_0_err _ | at1_1_ok | at1_1_err | at2 | at3 _
    | at5 _ | at6 | waiting | at7 | at8_0 | at8_1 | at9 _ | at10 | at11
    | finished => nomatch hb
  | at5 w1 =>
    cases p2 with
    | at5 w2 =>
      have he := hl1.2.symm.trans hl2.2
      injection he with h1; injection h1 with h2; injection h2 with h3
      exact congrArg ThreadPhase.at5 (lockWord_val_inj h3)
    | at0 | at1_0_ok | at1_0_err _ | at1_1_ok | at1_1_err | at2 | at3 _ | at4
    | at6 | waiting | at7 | at8_0 | at8_1 | at9 _ | at10 | at11
    | finished => nomatch hb
  | at6 =>
    cases p2 with
    | at6 => rfl
    | waiting => exact False.elim (hnw2 rfl)
    | at0 | at1_0_ok | at1_0_err _ | at1_1_ok | at1_1_err | at2 | at3 _ | at4
    | at5 _ | at7 | at8_0 | at8_1 | at9 _ | at10 | at11
    | finished => nomatch hb
  | at7 =>
    cases p2 with
    | at7 => rfl
    | at0 | at1_0_ok | at1_0_err _ | at1_1_ok | at1_1_err | at2 | at3 _ | at4
    | at5 _ | at6 | waiting | at8_0 | at8_1 | at9 _ | at10 | at11
    | finished => nomatch hb
  | at8_0 =>
    cases p2 with
    | at8_0 => rfl
    | at8_1 => nomatch hs
    | at0 | at1_0_ok | at1_0_err _ | at1_1_ok | at1_1_err | at2 | at3 _ | at4
    | at5 _ | at6 | waiting | at7 | at9 _ | at10 | at11
    | finished => nomatch hb
  | at8_1 =>
    cases p2 with
    | at8_1 => rfl
    | at8_0 => nomatch hs
    | at0 | at1_0_ok | at1_0_err _ | at1_1_ok | at1_1_err | at2 | at3 _ | at4
    | at5 _ | at6 | waiting | at7 | at9 _ | at10 | at11
    | finished => nomatch hb
  | at9 w1 =>
    cases p2 with
    | at9 w2 =>
      have he := hl1.2.symm.trans hl2.2
      injection he with h1; injection h1 with h2; injection h2 with h3
      exact congrArg ThreadPhase.at9 (lockWord_val_inj h3)
    | at0 | at1_0_ok | at1_0_err _ | at1_1_ok | at1_1_err | at2 | at3 _ | at4
    | at5 _ | at6 | waiting | at7 | at8_0 | at8_1 | at10 | at11
    | finished => nomatch hb
  | at10 =>
    cases p2 with
    | at10 => rfl
    | at0 | at1_0_ok | at1_0_err _ | at1_1_ok | at1_1_err | at2 | at3 _ | at4
    | at5 _ | at6 | waiting | at7 | at8_0 | at8_1 | at9 _ | at11
    | finished => nomatch hb
  | at11 =>
    cases p2 with
    | at11 => rfl
    | finished => exact False.elim (hnf2 rfl)
    | at0 | at1_0_ok | at1_0_err _ | at1_1_ok | at1_1_err | at2 | at3 _ | at4
    | at5 _ | at6 | waiting | at7 | at8_0 | at8_1 | at9 _ | at10 => nomatch hb

private theorem phase_eq_of_threadInv {i : ThreadId} {p1 p2 : ThreadPhase}
    {th : ConcThreadState}
    (h1 : ThreadInv i p1 th) (h2 : ThreadInv i p2 th) : p1 = p2 := by
  cases p1 with
  | finished =>
    let ⟨_, _, _, _, out, hst1⟩ := h1
    cases p2 with
    | finished => rfl
    | waiting =>
      have hst2 := h2.2.2.2.1
      rw [hst1] at hst2; nomatch hst2
    | at0 | at1_0_ok | at1_0_err _ | at1_1_ok | at1_1_err | at2 | at3 _ | at4
    | at5 _ | at6 | at7 | at8_0 | at8_1 | at9 _ | at10 | at11 =>
      have hst2 := h2.2.2.2.1
      rw [hst1] at hst2; nomatch hst2
  | waiting =>
    have hst1 := h1.2.2.2.1
    cases p2 with
    | waiting => rfl
    | finished =>
      let ⟨_, _, _, _, _, hst2⟩ := h2
      rw [hst1] at hst2; nomatch hst2
    | at0 | at1_0_ok | at1_0_err _ | at1_1_ok | at1_1_err | at2 | at3 _ | at4
    | at5 _ | at6 | at7 | at8_0 | at8_1 | at9 _ | at10 | at11 =>
      have hst2 := h2.2.2.2.1
      rw [hst1] at hst2; nomatch hst2
  | at0 | at1_0_ok | at1_0_err _ | at1_1_ok | at1_1_err | at2 | at3 _ | at4
  | at5 _ | at6 | at7 | at8_0 | at8_1 | at9 _ | at10 | at11 =>
    have ha1 := threadInv_active_parts h1 (fun hx => nomatch hx)
      (fun hx => nomatch hx)
    cases p2 with
    | finished =>
      let ⟨_, _, _, _, _, hst2⟩ := h2
      rw [ha1.1] at hst2; nomatch hst2
    | waiting =>
      have hst2 := h2.2.2.2.1
      rw [ha1.1] at hst2; nomatch hst2
    | at0 | at1_0_ok | at1_0_err _ | at1_1_ok | at1_1_err | at2 | at3 _ | at4
    | at5 _ | at6 | at7 | at8_0 | at8_1 | at9 _ | at10 | at11 =>
      have ha2 := threadInv_active_parts h2 (fun hx => nomatch hx)
        (fun hx => nomatch hx)
      let ⟨f1, hfr1, hb1, hs1, hl1⟩ := ha1.2
      let ⟨f2, hfr2, hb2, hs2, hl2⟩ := ha2.2
      have hfeq : f1 = f2 := by
        have h := hfr1.symm.trans hfr2
        injection h
      subst hfeq
      exact phase_eq_of_active (hb1.symm.trans hb2) (hs1.symm.trans hs2)
        hl1 hl2 (fun hx => nomatch hx) (fun hx => nomatch hx)
        (fun hx => nomatch hx) (fun hx => nomatch hx)

private theorem inv_thread_exists {s : ConcurrentState} {a1 a2 : Allocation}
    {e1 e2 : AllocConcExtra} {t0 t1 : ConcThreadState}
    {ph : ThreadId → ThreadPhase} {initMsgs : List AtomicMsgInterval}
    {topMsg : AtomicMsgInterval} {topWord : LockWord} {i : ThreadId}
    (h : FutexStateInv s a1 a2 e1 e2 t0 t1 ph initMsgs topMsg topWord)
    (hi : i < 2) : ∃ th, listGet? s.threads i = some th := by
  rw [h.hThreads]
  cases lt2_cases i hi with
  | inl e0 => subst e0; exact ⟨t0, rfl⟩
  | inr e1 => subst e1; exact ⟨t1, rfl⟩

/-- Unpack `FutexInv` into its witness tuple for downstream modules. -/
theorem futexInv_unpack {s : ConcurrentState} (hInv : FutexInv s) :
    ∃ a1 a2 e1 e2 t0 t1 ph initMsgs topMsg topWord,
      FutexStateInv s a1 a2 e1 e2 t0 t1 ph initMsgs topMsg topWord :=
  hInv

/-- Under `FutexStateInv`, a `.finished` thread `tid < 2` has empty frames. -/
theorem frames_nil_of_finished {s : ConcurrentState} {a1 a2 : Allocation}
    {e1 e2 : AllocConcExtra} {t0 t1 : ConcThreadState}
    {ph : ThreadId → ThreadPhase} {initMsgs : List AtomicMsgInterval}
    {topMsg : AtomicMsgInterval} {topWord : LockWord} {tid : ThreadId}
    (h : FutexStateInv s a1 a2 e1 e2 t0 t1 ph initMsgs topMsg topWord)
    (htid : tid < 2) (hFin : ph tid = .finished) :
    ∃ th, listGet? s.threads tid = some th ∧ th.frames = [] := by
  let ⟨th, hth⟩ := inv_thread_exists h htid
  have hTi := (h.hThInv tid th hth).1
  rw [hFin] at hTi
  exact ⟨th, hth, hTi.2.2.2.1⟩

/-- Under `FutexStateInv`, an `.active` thread has a single `futexBody` frame
with fixed entry arguments `_0.._3`. -/
theorem active_frame_locals {s : ConcurrentState} {a1 a2 : Allocation}
    {e1 e2 : AllocConcExtra} {t0 t1 : ConcThreadState}
    {ph : ThreadId → ThreadPhase} {initMsgs : List AtomicMsgInterval}
    {topMsg : AtomicMsgInterval} {topWord : LockWord}
    {tid : ThreadId} {th : ConcThreadState}
    (h : FutexStateInv s a1 a2 e1 e2 t0 t1 ph initMsgs topMsg topWord)
    (hth : listGet? s.threads tid = some th) (hst : th.status = .active) :
    ∃ f o4 o5 o6 o7 o8 o9 o10 o11,
      th.frames = [f] ∧ f.defId = 0 ∧
      f.locals = [
        .immediate (some .unit),
        .immediate (some (ptrTo 2)),
        .immediate (some (ptrTo 1)),
        .immediate (some (.optionVal none)),
        .immediate o4, .immediate o5, .immediate o6, .immediate o7,
        .immediate o8, .immediate o9, .immediate o10, .immediate o11] := by
  have hTi := (h.hThInv tid th hth).1
  cases hph : ph tid with
  | finished =>
    rw [hph] at hTi
    let ⟨_, _, _, _, _, hst'⟩ := hTi
    rw [hst] at hst'; nomatch hst'
  | waiting =>
    rw [hph] at hTi
    have hst' := hTi.2.2.2.1
    rw [hst] at hst'; nomatch hst'
  | at0 | at1_0_ok | at1_0_err _ | at1_1_ok | at1_1_err | at2 | at3 _ | at4
  | at5 _ | at6 | at7 | at8_0 | at8_1 | at9 _ | at10 | at11 =>
    rw [hph] at hTi
    let ⟨_, _, _, _, f, hfr, hdef, _, _, _, hLm⟩ := hTi
    let ⟨o4, o5, o6, o7, o8, o9, o10, o11, hlocs⟩ := hLm.1
    exact ⟨f, o4, o5, o6, o7, o8, o9, o10, o11, hfr, hdef, hlocs⟩

/-- Under `FutexStateInv`, any thread satisfying `IsFutexWaiting` has `w < 2`
and `ph w = .waiting`. -/
theorem phase_eq_waiting_of_isFutexWaiting {s : ConcurrentState}
    {a1 a2 : Allocation} {e1 e2 : AllocConcExtra} {t0 t1 : ConcThreadState}
    {ph : ThreadId → ThreadPhase} {initMsgs : List AtomicMsgInterval}
    {topMsg : AtomicMsgInterval} {topWord : LockWord} {w : ThreadId}
    (h : FutexStateInv s a1 a2 e1 e2 t0 t1 ph initMsgs topMsg topWord)
    (hw : IsFutexWaiting s w) : w < 2 ∧ ph w = .waiting := by
  let ⟨th, addr, hget, hst⟩ := hw
  have hlt : w < 2 := by rw [h.hThreads] at hget; exact listGet?_two_lt2 hget
  refine ⟨hlt, ?_⟩
  have hTi := (h.hThInv w th hget).1
  cases hph : ph w with
  | waiting => rfl
  | finished =>
    rw [hph] at hTi
    let ⟨_, _, _, _, _, hst'⟩ := hTi
    rw [hst] at hst'; nomatch hst'
  | at0 | at1_0_ok | at1_0_err _ | at1_1_ok | at1_1_err | at2 | at3 _ | at4
  | at5 _ | at6 | at7 | at8_0 | at8_1 | at9 _ | at10 | at11 =>
    rw [hph] at hTi
    have hst' := hTi.2.2.2.1
    rw [hst] at hst'; nomatch hst'

/-- Under `FutexStateInv`, a thread not in `.waiting` does not satisfy
`IsFutexWaiting`. -/
theorem not_isFutexWaiting_of_ne_waiting {s : ConcurrentState}
    {a1 a2 : Allocation} {e1 e2 : AllocConcExtra} {t0 t1 : ConcThreadState}
    {ph : ThreadId → ThreadPhase} {initMsgs : List AtomicMsgInterval}
    {topMsg : AtomicMsgInterval} {topWord : LockWord} {w : ThreadId}
    (h : FutexStateInv s a1 a2 e1 e2 t0 t1 ph initMsgs topMsg topWord)
    (hne : ph w ≠ .waiting) : ¬ IsFutexWaiting s w :=
  fun hw => hne (phase_eq_waiting_of_isFutexWaiting h hw).2

private theorem inv_of_try_step {s s' : ConcurrentState} {a1 a2 : Allocation}
    {e1 e2 : AllocConcExtra} {t0 t1 : ConcThreadState}
    {ph : ThreadId → ThreadPhase} {initMsgs : List AtomicMsgInterval}
    {topMsg : AtomicMsgInterval} {topWord : LockWord} {c : ConcChoice}
    (h : FutexStateInv s a1 a2 e1 e2 t0 t1 ph initMsgs topMsg topWord)
    (htry : tryConcStepV2 futexProg s c = some (.step s')) : FutexInv s' := by
  let ⟨s'', hEq, hInv'⟩ :=
    futexInv_try_step ⟨a1, a2, e1, e2, t0, t1, ph, initMsgs, topMsg,
      topWord, h⟩ htry
  have hs : s' = s'' := StepResult.step.inj hEq
  rw [hs]
  exact hInv'

private theorem post_phase_self {s s' : ConcurrentState}
    {a1' a2' : Allocation} {e1' e2' : AllocConcExtra}
    {t0' t1' : ConcThreadState} {ph' : ThreadId → ThreadPhase}
    {initMsgs' : List AtomicMsgInterval} {topMsg' : AtomicMsgInterval}
    {topWord' : LockWord} {tid : ThreadId} {th th' : ConcThreadState}
    {newPh : ThreadPhase}
    (h' : FutexStateInv s' a1' a2' e1' e2' t0' t1' ph' initMsgs' topMsg'
      topWord')
    (hth : listGet? s.threads tid = some th)
    (hTs : s'.threads = listSet s.threads tid th')
    (hTh' : ThreadInv tid newPh th') : ph' tid = newPh := by
  have hgt : listGet? s'.threads tid = some th' := by
    rw [hTs]; exact listGet?_listSet_same hth
  exact phase_eq_of_threadInv (h'.hThInv tid th' hgt).1 hTh'

private theorem post_phase_other {s s' : ConcurrentState}
    {a1 a2 a1' a2' : Allocation} {e1 e2 e1' e2' : AllocConcExtra}
    {t0 t1 t0' t1' : ConcThreadState} {ph ph' : ThreadId → ThreadPhase}
    {initMsgs initMsgs' : List AtomicMsgInterval}
    {topMsg topMsg' : AtomicMsgInterval} {topWord topWord' : LockWord}
    {tid i : ThreadId} {th' : ConcThreadState}
    (h : FutexStateInv s a1 a2 e1 e2 t0 t1 ph initMsgs topMsg topWord)
    (h' : FutexStateInv s' a1' a2' e1' e2' t0' t1' ph' initMsgs' topMsg'
      topWord')
    (hTs : s'.threads = listSet s.threads tid th')
    (hi : i < 2) (hne : i ≠ tid) : ph' i = ph i := by
  let ⟨thi, hgi⟩ := inv_thread_exists h hi
  have hgi' : listGet? s'.threads i = some thi := by
    rw [hTs, listGet?_listSet_ne (fun e => hne e.symm)]; exact hgi
  exact phase_eq_of_threadInv (h'.hThInv i thi hgi').1 (h.hThInv i thi hgi).1

private theorem topWord_eq_of_a2_e2 {s s' : ConcurrentState}
    {a1 a2 a1' a2' a1x : Allocation} {e1 e2 e1' e2' e1x : AllocConcExtra}
    {t0 t1 t0' t1' : ConcThreadState} {ph ph' : ThreadId → ThreadPhase}
    {initMsgs initMsgs' : List AtomicMsgInterval}
    {topMsg topMsg' : AtomicMsgInterval} {topWord topWord' : LockWord}
    (h : FutexStateInv s a1 a2 e1 e2 t0 t1 ph initMsgs topMsg topWord)
    (h' : FutexStateInv s' a1' a2' e1' e2' t0' t1' ph' initMsgs' topMsg'
      topWord')
    (hMem' : s'.mem.allocations = [a1x, a2])
    (hEx' : s'.concExtras = [e1x, e2]) : topWord' = topWord := by
  have hM : [a1', a2'] = [a1x, a2] := h'.hMem.symm.trans hMem'
  have hE : [e1', e2'] = [e1x, e2] := h'.hExtras.symm.trans hEx'
  injection hM with _ hM2
  injection hM2 with ha2 _
  injection hE with _ hE2
  injection hE2 with he2 _
  have heq : initMsgs' ++ [topMsg'] = initMsgs ++ [topMsg] := by
    rw [← h'.hMsgs, ha2, he2, h.hMsgs]
  have htop : topMsg' = topMsg := append_singleton_last_eq heq
  exact lockWord_bytes_inj (h'.hTopBytes.symm.trans
    ((congrArg AtomicMsgInterval.bytes htop).trans h.hTopBytes))

private theorem pack_local_post {s : ConcurrentState} {a1 a2 : Allocation}
    {e1 e2 : AllocConcExtra} {t0 t1 : ConcThreadState}
    {ph : ThreadId → ThreadPhase} {initMsgs : List AtomicMsgInterval}
    {topMsg : AtomicMsgInterval} {topWord : LockWord}
    {tid : ThreadId} {th th' : ConcThreadState} {newPh : ThreadPhase}
    {act : ConcThreadAction}
    (h : FutexStateInv s a1 a2 e1 e2 t0 t1 ph initMsgs topMsg topWord)
    (hth : listGet? s.threads tid = some th)
    (htry : tryConcStepV2 futexProg s ⟨tid, act⟩ = some (.step
      { s with
        concExtras := syncExtrasWithMem s.mem s.concExtras
        threads := listSet s.threads tid th' }))
    (hTh' : ThreadInv tid newPh th') :
    ∃ s' a1' a2' e1' e2' t0' t1' ph' initMsgs' topMsg' topWord',
      tryConcStepV2 futexProg s ⟨tid, act⟩ = some (.step s') ∧
      FutexStateInv s' a1' a2' e1' e2' t0' t1' ph' initMsgs' topMsg'
        topWord' ∧
      ph' tid = newPh ∧
      (∀ i, i < 2 → i ≠ tid → ph' i = ph i) ∧
      topWord' = topWord := by
  let ⟨a1', a2', e1', e2', t0', t1', ph', initMsgs', topMsg', topWord',
    h'⟩ := inv_of_try_step h htry
  have hSync : syncExtrasWithMem s.mem s.concExtras = [e1, e2] := by
    rw [h.hExtras]
    exact syncExtras_two_eq h.hMem h.hA1.1 h.hA2.1 h.hE1Id h.hE2Id
  exact ⟨_, a1', a2', e1', e2', t0', t1', ph', initMsgs', topMsg', topWord',
    htry, h', post_phase_self h' hth rfl hTh',
    (fun i hi hne => post_phase_other h h' rfl hi hne),
    topWord_eq_of_a2_e2 h h' h.hMem hSync⟩

private theorem prog_switch_common {s : ConcurrentState} {a1 a2 : Allocation}
    {e1 e2 : AllocConcExtra} {t0 t1 : ConcThreadState}
    {ph : ThreadId → ThreadPhase} {initMsgs : List AtomicMsgInterval}
    {topMsg : AtomicMsgInterval} {topWord : LockWord}
    {tid : ThreadId} {th : ConcThreadState} {f : FrameState}
    {bb : BasicBlock} {locId : LocalId} {targets : SwitchTargets}
    {sv : ScalarVal} {nextBb : BasicBlockId} {newPh : ThreadPhase}
    (h : FutexStateInv s a1 a2 e1 e2 t0 t1 ph initMsgs topMsg topWord)
    (hth : listGet? s.threads tid = some th)
    (htid : th.tid = tid) (hsf : th.scFenced = false) (hmr : th.moRel = [])
    (hst : th.status = .active) (hfr : th.frames = [f])
    (hdef : f.defId = 0) (hsys : f.sysrootOp? = none)
    (hbb : Trusted.MirSemantics.getElem? futexBody.basicBlocks f.blockIdx =
      some bb)
    (hidx : Nat.beq f.stmtIdx bb.statements.length = true)
    (hstmtNone : Trusted.MirSemantics.getElem? bb.statements f.stmtIdx = none)
    (hterm : bb.terminator = .switchInt (.copy ⟨locId, []⟩) targets)
    (hacc : operandReadAccesses mutexLocals f.locals s.mem
      (.copy ⟨locId, []⟩) = [])
    (hprim : evalPrimitiveOperandV2 mutexLocals f.locals s.mem
      (.copy ⟨locId, []⟩) = .ok (.scalar sv, f.locals, s.mem))
    (htgt : evalSwitchBranches sv.width sv.bits targets.otherwise
      targets.branches = .ok nextBb)
    (hNextBlk : nextBb = newPh.blockIdx) (hNextStmt : (0 : Nat) = newPh.stmtIdx)
    (hNewLocs : LocalsMatch newPh f.locals)
    (hNW1 : newPh ≠ .waiting) (hNewAct : newPh ≠ .finished) :
    ∃ s' a1' a2' e1' e2' t0' t1' ph' initMsgs' topMsg' topWord',
      tryConcStepV2 futexProg s ⟨tid, .stepNormal⟩ = some (.step s') ∧
      FutexStateInv s' a1' a2' e1' e2' t0' t1' ph' initMsgs' topMsg'
        topWord' ∧
      ph' tid = newPh ∧
      (∀ i, i < 2 → i ≠ tid → ph' i = ph i) ∧
      topWord' = topWord := by
  have htry := try_switchInt_at (p := futexProg) hth hst hfr
    (by rw [hdef]; rfl) hbb hidx hterm
  have hacc' : applyMemAccesses tid th.hbClocks.hbCur
      (operandReadAccesses futexBody.locals f.locals s.mem
        (.copy ⟨locId, []⟩)) s.concExtras = .ok s.concExtras := by
    change applyMemAccesses tid th.hbClocks.hbCur
      (operandReadAccesses mutexLocals f.locals s.mem (.copy ⟨locId, []⟩))
      s.concExtras = .ok s.concExtras
    rw [hacc]; rfl
  have hna := evalNonAtomic_switchInt_at (p := futexProg) (tid := tid)
    (s := s) (th := th) (frame := f) (body := futexBody) (bb := bb)
    hfr hsys (by rw [hdef]; rfl) hbb hidx hstmtNone hterm hacc' hprim htgt
  rw [hna] at htry
  let th0 : ConcThreadState :=
    { th with frames := [{ f with blockIdx := nextBb, stmtIdx := 0 }] }
  have htf := tickSettle_fields th0
  have hTh' : ThreadInv tid newPh (tickThreadHb (settleWaitEpisode th0)) := by
    refine ⟨htf.1.trans htid, htf.2.2.2.2.2.1.trans hsf,
      htf.2.2.2.1.trans hmr, ?_⟩
    cases newPh with
    | finished => exact False.elim (hNewAct rfl)
    | waiting => exact False.elim (hNW1 rfl)
    | at0 | at1_0_ok | at1_0_err _ | at1_1_ok | at1_1_err | at2 | at3 _
    | at4 | at5 _ | at6 | at7 | at8_0 | at8_1 | at9 _ | at10 | at11 =>
      exact ⟨htf.2.2.2.2.1.trans hst,
        { f with blockIdx := nextBb, stmtIdx := 0 }, htf.2.1, hdef,
        hNextBlk, hNextStmt, hsys, hNewLocs⟩
  exact pack_local_post h hth htry hTh'

private theorem prog_at1_0 {s : ConcurrentState} {a1 a2 : Allocation}
    {e1 e2 : AllocConcExtra} {t0 t1 : ConcThreadState}
    {ph : ThreadId → ThreadPhase} {initMsgs : List AtomicMsgInterval}
    {topMsg : AtomicMsgInterval} {topWord : LockWord}
    {tid : ThreadId} {th : ConcThreadState} {isOk : Bool} {ew : LockWord}
    (h : FutexStateInv s a1 a2 e1 e2 t0 t1 ph initMsgs topMsg topWord)
    (hth : listGet? s.threads tid = some th)
    (hPh : ph tid = if isOk then .at1_0_ok else .at1_0_err ew) :
    ∃ s' a1' a2' e1' e2' t0' t1' ph' initMsgs' topMsg' topWord',
      tryConcStepV2 futexProg s ⟨tid, .stepNormal⟩ = some (.step s') ∧
      FutexStateInv s' a1' a2' e1' e2' t0' t1' ph' initMsgs' topMsg'
        topWord' ∧
      ph' tid = (if isOk then .at1_1_ok else .at1_1_err) ∧
      (∀ i, i < 2 → i ≠ tid → ph' i = ph i) ∧
      topWord' = topWord := by
  have hTi := (h.hThInv tid th hth).1
  rw [hPh] at hTi
  cases isOk with
  | true =>
    let ⟨htid, hsf, hmr, hst, f, hfr, hdef, hblk, hstmt, hsys, hLm⟩ := hTi
    let ⟨⟨o4, o5, o6, o7, o8, o9, o10, o11, hlocs⟩, h4⟩ := hLm
    have hbb : Trusted.MirSemantics.getElem? futexBody.basicBlocks f.blockIdx =
        some { statements := [.assign ⟨5, []⟩ (.discriminant ⟨4, []⟩)]
               terminator := .switchInt (.copy ⟨5, []⟩)
                 ⟨[(BitVec.ofNat 128 0, 7)], 2⟩ } := by rw [hblk]; rfl
    have hidx : Nat.beq f.stmtIdx 1 = false := by rw [hstmt]; rfl
    have htry := try_stmt_at (p := futexProg) hth hst hfr (by rw [hdef]; rfl)
      hbb hidx
    have hrv := eval_discr_ok (mem := s.mem) ⟨⟨o4, o5, o6, o7, o8, o9, o10,
      o11, hlocs⟩, h4⟩
    let locs2 : List LocalSlot :=
      [.immediate (some .unit), .immediate (some (ptrTo 2)),
       .immediate (some (ptrTo 1)), .immediate (some (.optionVal none)),
       .immediate o4, .immediate (some (isizeVal 0)), .immediate o6,
       .immediate o7, .immediate o8, .immediate o9, .immediate o10,
       .immediate o11]
    have hna := assign_discriminant_imm_at (p := futexProg) (tid := tid)
      (s := s) (th := th) (frame := f) (body := futexBody)
      (dstId := 5) (srcId := 4) (dstTy := .int .isize true)
      (srcTy := resultWordTy) (dstOpt := o5) (srcOpt := o4)
      (val := isizeVal 0) (locals2 := locs2)
      hfr hsys (by rw [hdef]; rfl) hbb hidx (by rw [hstmt]; rfl) rfl rfl
      (by rw [hlocs]; rfl) (by rw [hlocs]; rfl) hrv rfl (by rw [hlocs]; rfl)
    rw [hna] at htry
    let f' : FrameState := { f with stmtIdx := f.stmtIdx + 1, locals := locs2 }
    let th0 : ConcThreadState := { th with frames := [f'] }
    have htf := tickSettle_fields th0
    have hTh' : ThreadInv tid .at1_1_ok
        (tickThreadHb (settleWaitEpisode th0)) :=
      ⟨htf.1.trans htid, htf.2.2.2.2.2.1.trans hsf,
       htf.2.2.2.1.trans hmr, htf.2.2.2.2.1.trans hst,
       f', htf.2.1, hdef, hblk, (by dsimp only [f']; rw [hstmt]; rfl), hsys,
       ⟨⟨o4, some (isizeVal 0), o6, o7, o8, o9, o10, o11, rfl⟩, rfl⟩⟩
    exact pack_local_post h hth htry hTh'
  | false =>
    let ⟨htid, hsf, hmr, hst, f, hfr, hdef, hblk, hstmt, hsys, hLm⟩ := hTi
    let ⟨⟨o4, o5, o6, o7, o8, o9, o10, o11, hlocs⟩, h4⟩ := hLm
    have hbb : Trusted.MirSemantics.getElem? futexBody.basicBlocks f.blockIdx =
        some { statements := [.assign ⟨5, []⟩ (.discriminant ⟨4, []⟩)]
               terminator := .switchInt (.copy ⟨5, []⟩)
                 ⟨[(BitVec.ofNat 128 0, 7)], 2⟩ } := by rw [hblk]; rfl
    have hidx : Nat.beq f.stmtIdx 1 = false := by rw [hstmt]; rfl
    have htry := try_stmt_at (p := futexProg) hth hst hfr (by rw [hdef]; rfl)
      hbb hidx
    have hrv := eval_discr_err (w := ew) (mem := s.mem)
      ⟨⟨o4, o5, o6, o7, o8, o9, o10, o11, hlocs⟩, h4⟩
    let locs2 : List LocalSlot :=
      [.immediate (some .unit), .immediate (some (ptrTo 2)),
       .immediate (some (ptrTo 1)), .immediate (some (.optionVal none)),
       .immediate o4, .immediate (some (isizeVal 1)), .immediate o6,
       .immediate o7, .immediate o8, .immediate o9, .immediate o10,
       .immediate o11]
    have hna := assign_discriminant_imm_at (p := futexProg) (tid := tid)
      (s := s) (th := th) (frame := f) (body := futexBody)
      (dstId := 5) (srcId := 4) (dstTy := .int .isize true)
      (srcTy := resultWordTy) (dstOpt := o5) (srcOpt := o4)
      (val := isizeVal 1) (locals2 := locs2)
      hfr hsys (by rw [hdef]; rfl) hbb hidx (by rw [hstmt]; rfl) rfl rfl
      (by rw [hlocs]; rfl) (by rw [hlocs]; rfl) hrv rfl (by rw [hlocs]; rfl)
    rw [hna] at htry
    let f' : FrameState := { f with stmtIdx := f.stmtIdx + 1, locals := locs2 }
    let th0 : ConcThreadState := { th with frames := [f'] }
    have htf := tickSettle_fields th0
    have hTh' : ThreadInv tid .at1_1_err
        (tickThreadHb (settleWaitEpisode th0)) :=
      ⟨htf.1.trans htid, htf.2.2.2.2.2.1.trans hsf,
       htf.2.2.2.1.trans hmr, htf.2.2.2.2.1.trans hst,
       f', htf.2.1, hdef, hblk, (by dsimp only [f']; rw [hstmt]; rfl), hsys,
       ⟨⟨o4, some (isizeVal 1), o6, o7, o8, o9, o10, o11, rfl⟩, rfl⟩⟩
    exact pack_local_post h hth htry hTh'

private theorem prog_at1_1 {s : ConcurrentState} {a1 a2 : Allocation}
    {e1 e2 : AllocConcExtra} {t0 t1 : ConcThreadState}
    {ph : ThreadId → ThreadPhase} {initMsgs : List AtomicMsgInterval}
    {topMsg : AtomicMsgInterval} {topWord : LockWord}
    {tid : ThreadId} {th : ConcThreadState} {isOk : Bool}
    (h : FutexStateInv s a1 a2 e1 e2 t0 t1 ph initMsgs topMsg topWord)
    (hth : listGet? s.threads tid = some th)
    (hPh : ph tid = if isOk then .at1_1_ok else .at1_1_err) :
    ∃ s' a1' a2' e1' e2' t0' t1' ph' initMsgs' topMsg' topWord',
      tryConcStepV2 futexProg s ⟨tid, .stepNormal⟩ = some (.step s') ∧
      FutexStateInv s' a1' a2' e1' e2' t0' t1' ph' initMsgs' topMsg'
        topWord' ∧
      ph' tid = (if isOk then .at7 else .at2) ∧
      (∀ i, i < 2 → i ≠ tid → ph' i = ph i) ∧
      topWord' = topWord := by
  have hTi := (h.hThInv tid th hth).1
  rw [hPh] at hTi
  cases isOk with
  | true =>
    let ⟨htid, hsf, hmr, hst, f, hfr, hdef, hblk, hstmt, hsys, hLm⟩ := hTi
    let ⟨⟨o4, o5, o6, o7, o8, o9, o10, o11, hlocs⟩, h5⟩ := hLm
    have e5 : o5 = some (isizeVal 0) := by
      rw [hlocs] at h5; injection h5 with hs; injection hs
    subst e5
    exact prog_switch_common (newPh := .at7) h hth htid hsf hmr hst hfr hdef
      hsys (by rw [hblk]; rfl) (by rw [hstmt]; rfl) (by rw [hstmt]; rfl) rfl
      (by rw [hlocs]; rfl) (by rw [hlocs]; rfl) rfl rfl rfl
      ⟨⟨o4, some (isizeVal 0), o6, o7, o8, o9, o10, o11, hlocs⟩,
        trivial⟩
      (fun hx => nomatch hx) (fun hx => nomatch hx)
  | false =>
    let ⟨htid, hsf, hmr, hst, f, hfr, hdef, hblk, hstmt, hsys, hLm⟩ := hTi
    let ⟨⟨o4, o5, o6, o7, o8, o9, o10, o11, hlocs⟩, h5⟩ := hLm
    have e5 : o5 = some (isizeVal 1) := by
      rw [hlocs] at h5; injection h5 with hs; injection hs
    subst e5
    exact prog_switch_common (newPh := .at2) h hth htid hsf hmr hst hfr hdef
      hsys (by rw [hblk]; rfl) (by rw [hstmt]; rfl) (by rw [hstmt]; rfl) rfl
      (by rw [hlocs]; rfl) (by rw [hlocs]; rfl) rfl rfl rfl
      ⟨⟨o4, some (isizeVal 1), o6, o7, o8, o9, o10, o11, hlocs⟩,
        trivial⟩
      (fun hx => nomatch hx) (fun hx => nomatch hx)

private def nextAt3 : LockWord → ThreadPhase
  | .contended => .at6
  | _ => .at4

private theorem prog_at3 {s : ConcurrentState} {a1 a2 : Allocation}
    {e1 e2 : AllocConcExtra} {t0 t1 : ConcThreadState}
    {ph : ThreadId → ThreadPhase} {initMsgs : List AtomicMsgInterval}
    {topMsg : AtomicMsgInterval} {topWord : LockWord}
    {tid : ThreadId} {th : ConcThreadState} {w : LockWord}
    (h : FutexStateInv s a1 a2 e1 e2 t0 t1 ph initMsgs topMsg topWord)
    (hth : listGet? s.threads tid = some th) (hPh : ph tid = .at3 w) :
    ∃ s' a1' a2' e1' e2' t0' t1' ph' initMsgs' topMsg' topWord',
      tryConcStepV2 futexProg s ⟨tid, .stepNormal⟩ = some (.step s') ∧
      FutexStateInv s' a1' a2' e1' e2' t0' t1' ph' initMsgs' topMsg'
        topWord' ∧
      ph' tid = nextAt3 w ∧
      (∀ i, i < 2 → i ≠ tid → ph' i = ph i) ∧
      topWord' = topWord := by
  have hTi := (h.hThInv tid th hth).1
  rw [hPh] at hTi
  let ⟨htid, hsf, hmr, hst, f, hfr, hdef, hblk, hstmt, hsys, hLm⟩ := hTi
  let ⟨⟨o4, o5, o6, o7, o8, o9, o10, o11, hlocs⟩, h6⟩ := hLm
  have e6 : o6 = some w.val := by
    rw [hlocs] at h6; injection h6 with hs; injection hs
  subst e6
  cases w with
  | contended =>
    exact prog_switch_common (newPh := .at6) h hth htid hsf hmr hst hfr hdef
      hsys (by rw [hblk]; rfl) (by rw [hstmt]; rfl) (by rw [hstmt]; rfl) rfl
      (by rw [hlocs]; rfl) (by rw [hlocs]; rfl) rfl rfl rfl
      ⟨⟨o4, o5, some LockWord.contended.val, o7, o8, o9, o10, o11, hlocs⟩,
        trivial⟩ (fun hx => nomatch hx) (fun hx => nomatch hx)
  | unlocked =>
    exact prog_switch_common (newPh := .at4) h hth htid hsf hmr hst hfr hdef
      hsys (by rw [hblk]; rfl) (by rw [hstmt]; rfl) (by rw [hstmt]; rfl) rfl
      (by rw [hlocs]; rfl) (by rw [hlocs]; rfl) rfl rfl rfl
      ⟨⟨o4, o5, some LockWord.unlocked.val, o7, o8, o9, o10, o11, hlocs⟩,
        trivial⟩ (fun hx => nomatch hx) (fun hx => nomatch hx)
  | locked =>
    exact prog_switch_common (newPh := .at4) h hth htid hsf hmr hst hfr hdef
      hsys (by rw [hblk]; rfl) (by rw [hstmt]; rfl) (by rw [hstmt]; rfl) rfl
      (by rw [hlocs]; rfl) (by rw [hlocs]; rfl) rfl rfl rfl
      ⟨⟨o4, o5, some LockWord.locked.val, o7, o8, o9, o10, o11, hlocs⟩,
        trivial⟩ (fun hx => nomatch hx) (fun hx => nomatch hx)

private def nextAt5 : LockWord → ThreadPhase
  | .unlocked => .at7
  | _ => .at6

private theorem prog_at5 {s : ConcurrentState} {a1 a2 : Allocation}
    {e1 e2 : AllocConcExtra} {t0 t1 : ConcThreadState}
    {ph : ThreadId → ThreadPhase} {initMsgs : List AtomicMsgInterval}
    {topMsg : AtomicMsgInterval} {topWord : LockWord}
    {tid : ThreadId} {th : ConcThreadState} {w : LockWord}
    (h : FutexStateInv s a1 a2 e1 e2 t0 t1 ph initMsgs topMsg topWord)
    (hth : listGet? s.threads tid = some th) (hPh : ph tid = .at5 w) :
    ∃ s' a1' a2' e1' e2' t0' t1' ph' initMsgs' topMsg' topWord',
      tryConcStepV2 futexProg s ⟨tid, .stepNormal⟩ = some (.step s') ∧
      FutexStateInv s' a1' a2' e1' e2' t0' t1' ph' initMsgs' topMsg'
        topWord' ∧
      ph' tid = nextAt5 w ∧
      (∀ i, i < 2 → i ≠ tid → ph' i = ph i) ∧
      topWord' = topWord := by
  have hTi := (h.hThInv tid th hth).1
  rw [hPh] at hTi
  let ⟨htid, hsf, hmr, hst, f, hfr, hdef, hblk, hstmt, hsys, hLm⟩ := hTi
  let ⟨⟨o4, o5, o6, o7, o8, o9, o10, o11, hlocs⟩, h7⟩ := hLm
  have e7 : o7 = some w.val := by
    rw [hlocs] at h7; injection h7 with hs; injection hs
  subst e7
  cases w with
  | unlocked =>
    exact prog_switch_common (newPh := .at7) h hth htid hsf hmr hst hfr hdef
      hsys (by rw [hblk]; rfl) (by rw [hstmt]; rfl) (by rw [hstmt]; rfl) rfl
      (by rw [hlocs]; rfl) (by rw [hlocs]; rfl) rfl rfl rfl
      ⟨⟨o4, o5, o6, some LockWord.unlocked.val, o8, o9, o10, o11, hlocs⟩,
        trivial⟩ (fun hx => nomatch hx) (fun hx => nomatch hx)
  | locked =>
    exact prog_switch_common (newPh := .at6) h hth htid hsf hmr hst hfr hdef
      hsys (by rw [hblk]; rfl) (by rw [hstmt]; rfl) (by rw [hstmt]; rfl) rfl
      (by rw [hlocs]; rfl) (by rw [hlocs]; rfl) rfl rfl rfl
      ⟨⟨o4, o5, o6, some LockWord.locked.val, o8, o9, o10, o11, hlocs⟩,
        trivial⟩ (fun hx => nomatch hx) (fun hx => nomatch hx)
  | contended =>
    exact prog_switch_common (newPh := .at6) h hth htid hsf hmr hst hfr hdef
      hsys (by rw [hblk]; rfl) (by rw [hstmt]; rfl) (by rw [hstmt]; rfl) rfl
      (by rw [hlocs]; rfl) (by rw [hlocs]; rfl) rfl rfl rfl
      ⟨⟨o4, o5, o6, some LockWord.contended.val, o8, o9, o10, o11, hlocs⟩,
        trivial⟩ (fun hx => nomatch hx) (fun hx => nomatch hx)

private theorem prog_at7 {s : ConcurrentState} {a1 a2 : Allocation}
    {e1 e2 : AllocConcExtra} {t0 t1 : ConcThreadState}
    {ph : ThreadId → ThreadPhase} {initMsgs : List AtomicMsgInterval}
    {topMsg : AtomicMsgInterval} {topWord : LockWord}
    {tid : ThreadId} {th : ConcThreadState}
    (h : FutexStateInv s a1 a2 e1 e2 t0 t1 ph initMsgs topMsg topWord)
    (hth : listGet? s.threads tid = some th) (hPh : ph tid = .at7) :
    ∃ s' a1' a2' e1' e2' t0' t1' ph' initMsgs' topMsg' topWord',
      tryConcStepV2 futexProg s ⟨tid, .stepNormal⟩ = some (.step s') ∧
      FutexStateInv s' a1' a2' e1' e2' t0' t1' ph' initMsgs' topMsg'
        topWord' ∧
      ph' tid = .at8_0 ∧
      (∀ i, i < 2 → i ≠ tid → ph' i = ph i) ∧
      topWord' = topWord := by
  have hTi := (h.hThInv tid th hth).1
  rw [hPh] at hTi
  let ⟨htid, hsf, hmr, hst, f, hfr, hdef, hblk, hstmt, hsys, hLm⟩ := hTi
  let ⟨⟨o4, o5, o6, o7, o8, o9, o10, o11, hlocs⟩, _⟩ := hLm
  have hbb : Trusted.MirSemantics.getElem? futexBody.basicBlocks f.blockIdx =
      some { statements := []
             terminator := .coreCall (.unsafeCellGet payloadTy)
               [.copy ⟨2, []⟩] ⟨9, []⟩ (some 8) .continue_ } := by
    rw [hblk]; rfl
  have hidx : Nat.beq f.stmtIdx 0 = true := by rw [hstmt]; rfl
  have htry := try_call_at (p := futexProg) hth hst hfr (by rw [hdef]; rfl)
    hbb hidx rfl rfl
  let locs2 : List LocalSlot :=
    [.immediate (some .unit), .immediate (some (ptrTo 2)),
     .immediate (some (ptrTo 1)), .immediate (some (.optionVal none)),
     .immediate o4, .immediate o5, .immediate o6, .immediate o7,
     .immediate o8, .immediate (some (ptrTo 1)), .immediate o10,
     .immediate o11]
  have hL : LocalsShape f.locals :=
    ⟨o4, o5, o6, o7, o8, o9, o10, o11, hlocs⟩
  have hwp : writePlaceV2 mutexLocals f.locals s.mem ⟨9, []⟩ rawTy
      (ptrTo 1) = .ok (locs2, s.mem) := by rw [hlocs]; rfl
  have hacc7 : applyMemAccesses tid th.hbClocks.hbCur
      (operandsReadAccesses futexBody.locals f.locals s.mem [.copy ⟨2, []⟩])
      s.concExtras = .ok s.concExtras := by
    change applyMemAccesses tid th.hbClocks.hbCur
      (operandReadAccesses mutexLocals f.locals s.mem (.copy ⟨2, []⟩) ++ [])
      s.concExtras = .ok s.concExtras
    rw [accs_copy_cell hL]; rfl
  have hna := evalNonAtomic_unsafeCellGet_at (p := futexProg) (tid := tid)
    (s := s) (th := th) (frame := f) (body := futexBody)
    (inner := payloadTy) (argInner := payloadTy) (dstTy := rawTy)
    (dstId := 9) (target := 8) (ptr := ⟨some 1, 0, .isize⟩)
    (dstOpt := o9) (dstOpt1 := o9) (locals1 := f.locals) (locals2 := locs2)
    (mem1 := s.mem) (mem2 := s.mem) (ex1 := s.concExtras)
    hfr hsys (by rw [hdef]; rfl) hbb hidx (by rw [hstmt]; rfl) rfl
    (by rw [hlocs]; rfl) rfl (by rw [hlocs]; rfl) (evalArgs_cellGet hL)
    hacc7 (by rw [hlocs]; rfl) rfl (refValid_cell h.hMem h.hA1) hwp
  rw [hna] at htry
  let f' : FrameState := { f with blockIdx := 8, stmtIdx := 0, locals := locs2 }
  let th0 : ConcThreadState := { th with frames := [f'] }
  have htf := tickSettle_fields th0
  have hTh' : ThreadInv tid .at8_0 (tickThreadHb (settleWaitEpisode th0)) :=
    ⟨htf.1.trans htid, htf.2.2.2.2.2.1.trans hsf,
     htf.2.2.2.1.trans hmr, htf.2.2.2.2.1.trans hst,
     f', htf.2.1, hdef, rfl, rfl, hsys,
     ⟨⟨o4, o5, o6, o7, o8, some (ptrTo 1), o10, o11, rfl⟩, rfl⟩⟩
  exact pack_local_post h hth htry hTh'

private theorem prog_at8_0 {s : ConcurrentState} {a1 a2 : Allocation}
    {e1 e2 : AllocConcExtra} {t0 t1 : ConcThreadState}
    {ph : ThreadId → ThreadPhase} {initMsgs : List AtomicMsgInterval}
    {topMsg : AtomicMsgInterval} {topWord : LockWord}
    {tid : ThreadId} {th : ConcThreadState}
    (h : FutexStateInv s a1 a2 e1 e2 t0 t1 ph initMsgs topMsg topWord)
    (hth : listGet? s.threads tid = some th) (hPh : ph tid = .at8_0) :
    ∃ s' a1' a2' e1' e2' t0' t1' ph' initMsgs' topMsg' topWord',
      tryConcStepV2 futexProg s ⟨tid, .stepNormal⟩ = some (.step s') ∧
      FutexStateInv s' a1' a2' e1' e2' t0' t1' ph' initMsgs' topMsg'
        topWord' ∧
      ph' tid = .at8_1 ∧
      (∀ i, i < 2 → i ≠ tid → ph' i = ph i) ∧
      topWord' = topWord := by
  have hTi := (h.hThInv tid th hth).1
  rw [hPh] at hTi
  let ⟨htid, hsf, hmr, hst, f, hfr, hdef, hblk, hstmt, hsys, hLm⟩ := hTi
  let ⟨⟨o4, o5, o6, o7, o8, o9, o10, o11, hlocs⟩, h9⟩ := hLm
  have e9 : o9 = some (ptrTo 1) := by
    rw [hlocs] at h9; injection h9 with hs; injection hs
  subst e9
  have hbb : Trusted.MirSemantics.getElem? futexBody.basicBlocks f.blockIdx =
      some { statements := [.assign ⟨9, [.deref]⟩ (.use (payloadOp 7))]
             terminator := .coreCall (.atomicSwap wordTy)
               [.copy ⟨1, []⟩, wordOp 0, ordRelease] ⟨10, []⟩ (some 9)
               .continue_ } := by rw [hblk]; rfl
  have hidx : Nat.beq f.stmtIdx 1 = false := by rw [hstmt]; rfl
  have htry := try_stmt_at (p := futexProg) hth hst hfr (by rw [hdef]; rfl)
    hbb hidx
  have hNoRace : ∀ k, k < 8 →
      let cell := getCellClock e1 (0 + k)
      hbPairLe cell.naWrite th.hbClocks.hbCur = true ∧
      hbLe cell.naRead th.hbClocks.hbCur = true ∧
      (match cell.atomicOps with
       | none => true
       | some ao => hbLe ao.writeVec th.hbClocks.hbCur &&
           hbLe ao.readVec th.hbClocks.hbCur) = true := by
    intro k hk
    have hk' : 0 + k < 8 := by rw [Nat.zero_add]; exact hk
    have hp := h.hPayload (0 + k) hk'
    refine ⟨hp.2.2.1 tid th hth (by rw [hPh]; rfl), ?_, ?_⟩
    · rw [hp.1]; rfl
    · rw [hp.2.1]
  let ⟨e1', hwr, he1'id, _, _⟩ :=
    applyNaWriteRange_ok_of_no_race (tid := tid) (hbCur := th.hbClocks.hbCur)
      (off := 0) (sz := 8) (extra := e1) hNoRace
  have hGet1 : getExtra s.concExtras 1 = e1 := by
    rw [h.hExtras, ← h.hE1Id]; exact getExtra_two_0
  have hwr' : applyNaWriteRange tid th.hbClocks.hbCur 0 8
      (getExtra s.concExtras 1) = .ok e1' := by rw [hGet1]; exact hwr
  have hdest : resolvePlaceDestV2 mutexLocals f.locals s.mem ⟨9, [.deref]⟩
      payloadTy =
      .ok (.deref payloadTy { size := 8, alignLog2 := 3 }
        ⟨some 1, 0, .isize⟩) := by rw [hlocs]; rfl
  have hrv : evalRvalueV2 mutexLocals f.locals s.mem payloadTy
      (.use (payloadOp 7)) [] =
      .ok (.scalar ⟨.i64, false, BitVec.ofNat 128 7⟩, f.locals, s.mem) := by
    rw [hlocs]; rfl
  have hna := assign_deref_const_at (p := futexProg) (tid := tid) (s := s)
    (th := th) (frame := f) (body := futexBody) (ptrId := 9)
    (c := ⟨payloadTy, .scalar (BitVec.ofNat 128 7)⟩)
    (ptrTy := rawTy) (dstTy := payloadTy) (pt := payloadTy)
    (ptrOpt := some (ptrTo 1)) (lay := { size := 8, alignLog2 := 3 })
    (pv := ⟨some 1, 0, .isize⟩) (aid := 1)
    (val := .scalar ⟨.i64, false, BitVec.ofNat 128 7⟩)
    (ex' := e1') (locals2 := f.locals)
    (mem2 := { s.mem with allocations :=
      [{ a1 with bytes := payload7Bytes }, a2] })
    hfr hsys (by rw [hdef]; rfl) hbb hidx (by rw [hstmt]; rfl) rfl
    (by rw [hlocs]; rfl) rfl hdest rfl hwr' hrv
    (writePlace_payload7 h.hMem h.hA1)
  rw [hna] at htry
  let th0 : ConcThreadState :=
    { th with frames := [{ f with stmtIdx := f.stmtIdx + 1 }] }
  have htf := tickSettle_fields th0
  have hTh' : ThreadInv tid .at8_1 (tickThreadHb (settleWaitEpisode th0)) :=
    ⟨htf.1.trans htid, htf.2.2.2.2.2.1.trans hsf,
     htf.2.2.2.1.trans hmr, htf.2.2.2.2.1.trans hst,
     { f with stmtIdx := f.stmtIdx + 1 }, htf.2.1, hdef, hblk,
     (by rw [hstmt]; rfl), hsys,
     ⟨⟨o4, o5, o6, o7, o8, some (ptrTo 1), o10, o11, hlocs⟩, trivial⟩⟩
  let ⟨a1', a2', e1'', e2', t0', t1', ph', initMsgs', topMsg', topWord',
    h'⟩ := inv_of_try_step h htry
  have hSync : syncExtrasWithMem
      { s.mem with allocations := [{ a1 with bytes := payload7Bytes }, a2] }
      (setExtra s.concExtras e1') = [e1', e2] := by
    rw [h.hExtras]
    exact syncExtras_set1 rfl h.hA1.1 h.hA2.1 h.hE1Id
      (he1'id.trans h.hE1Id) h.hE2Id
  exact ⟨_, a1', a2', e1'', e2', t0', t1', ph', initMsgs', topMsg', topWord',
    htry, h', post_phase_self h' hth rfl hTh',
    (fun i hi hne => post_phase_other h h' rfl hi hne),
    topWord_eq_of_a2_e2 h h' rfl hSync⟩

private theorem prog_at8_1 {s : ConcurrentState} {a1 a2 : Allocation}
    {e1 e2 : AllocConcExtra} {t0 t1 : ConcThreadState}
    {ph : ThreadId → ThreadPhase} {initMsgs : List AtomicMsgInterval}
    {topMsg : AtomicMsgInterval} {topWord : LockWord}
    {tid : ThreadId} {th : ConcThreadState}
    (h : FutexStateInv s a1 a2 e1 e2 t0 t1 ph initMsgs topMsg topWord)
    (hth : listGet? s.threads tid = some th) (hPh : ph tid = .at8_1) :
    ∃ act s' a1' a2' e1' e2' t0' t1' ph' initMsgs' topMsg' topWord',
      tryConcStepV2 futexProg s ⟨tid, act⟩ = some (.step s') ∧
      FutexStateInv s' a1' a2' e1' e2' t0' t1' ph' initMsgs' topMsg'
        topWord' ∧
      ph' tid = .at9 topWord ∧
      (∀ i, i < 2 → i ≠ tid → ph' i = ph i) ∧
      topWord' = .unlocked := by
  have hTi := (h.hThInv tid th hth).1
  rw [hPh] at hTi
  let ⟨htid, hsf, hmr, hst, f, hfr, hdef, hblk, hstmt, hsys, hLm⟩ := hTi
  let ⟨⟨o4, o5, o6, o7, o8, o9, o10, o11, hlocs⟩, _⟩ := hLm
  have hL : LocalsShape f.locals :=
    ⟨o4, o5, o6, o7, o8, o9, o10, o11, hlocs⟩
  have hbb : Trusted.MirSemantics.getElem? futexBody.basicBlocks f.blockIdx =
      some { statements := [.assign ⟨9, [.deref]⟩ (.use (payloadOp 7))]
             terminator := .coreCall (.atomicSwap wordTy)
               [.copy ⟨1, []⟩, wordOp 0, ordRelease] ⟨10, []⟩ (some 9)
               .continue_ } := by rw [hblk]; rfl
  have hidx : Nat.beq f.stmtIdx 1 = true := by rw [hstmt]; rfl
  have hargs := evalArgs_swap0 (mem := s.mem) hL
  have href := refValid_atom h.hMem h.hA1 h.hA2
  have haccs : operandsReadAccesses futexBody.locals f.locals s.mem
      [.copy ⟨1, []⟩, wordOp 0, ordRelease] = [] := by
    change operandReadAccesses mutexLocals f.locals s.mem (.copy ⟨1, []⟩) ++
      [] = []
    rw [accs_copy_atom hL]; rfl
  have hTidLt : tid < 2 := by rw [h.hThreads] at hth; exact listGet?_two_lt2 hth
  let toTs : DenseTime := DenseTime.stepRight topMsg.toTs
  let act : ConcThreadAction := .atomicSelect initMsgs.length .bot toTs false
  let ⟨ex2, pool, _, _, _, _, _, hpm, hrmwEq⟩ :=
    rmw_orc11_futex (tid := tid) (ord := .release) (newW := .unlocked)
      (msgIdx := initMsgs.length) (toTs := toTs) h hsf rfl rfl
  have hlast : listGet? pool.msgs initMsgs.length = some topMsg := by
    rw [hpm]; exact listGet?_append_last initMsgs topMsg
  have hle : DenseTime.le (moViewGet th.moCur futexAddr) topMsg.toTs = true :=
    (h.hThInv tid th hth).2
  have hlt : DenseTime.lt topMsg.toTs toTs = true :=
    denseLt_stepRight topMsg.toTs
  have hdisj : disjointFromPool topMsg.toTs toTs pool.msgs = true :=
    disjointFromPool_of_le topMsg.toTs toTs pool.msgs
      (fun m hm => (h.hMsgProps m (by rw [← hpm]; exact hm)).2.2.1)
  rw [hlast] at hrmwEq
  dsimp only at hrmwEq
  rw [hle, hlt, hdisj] at hrmwEq
  have hdec : decodeValV2 profileV2TargetEndian wordTy topMsg.bytes =
      .ok (some topWord.val) := by
    rw [h.hTopBytes]; exact lockWord_decode topWord
  let moCur' := moViewSet th.moCur futexAddr toTs
  let newMsg : AtomicMsgInterval :=
    { fromTs := topMsg.toTs, toTs := toTs,
      bytes := LockWord.unlocked.bytes,
      relMoView := moViewJoin topMsg.relMoView moCur',
      relHbClock := hbJoin topMsg.relHbClock th.hbClocks.hbCur,
      sRel := moViewJoin topMsg.sRel th.sHbCur }
  let app := appendAtomicMsg 2 0 4 newMsg s.mem ex2 pool
  let thPost : ConcThreadState :=
    { th with
      moCur := moCur'
      moAcq := moViewJoin th.moAcq topMsg.relMoView
      sHbAcq := moViewJoin th.sHbAcq topMsg.sRel
      hbClocks := { th.hbClocks with
        hbFenceAcq := hbJoin th.hbClocks.hbFenceAcq topMsg.relHbClock }
      scMixed := true }
  have hrmwOk : applyAtomicRmwGated tid .release 2 0 4 initMsgs.length toTs
      (fun _ => .ok LockWord.unlocked.bytes) s th =
      some (.ok (topMsg.bytes, app.1, setExtra s.concExtras app.2,
        thPost, s.sGlobalSc)) := by
    rw [hrmwEq]
    dsimp only [Bool.not_true, Bool.false_or, commitAtomicRmwMsg,
      AtomicOrdering.beq, app, newMsg, thPost, moCur']
    cases th.scMixed with
    | true => rfl
    | false => rfl
  let locs2 : List LocalSlot :=
    [.immediate (some .unit), .immediate (some (ptrTo 2)),
     .immediate (some (ptrTo 1)), .immediate (some (.optionVal none)),
     .immediate o4, .immediate o5, .immediate o6, .immediate o7,
     .immediate o8, .immediate o9, .immediate (some topWord.val),
     .immediate o11]
  have hwr := writeCallResultV2_local_imm_at (body := futexBody)
    (frame := f) (mem := app.1) (locals1 := f.locals) (locals2 := locs2)
    (dstId := 10) (dstTy := wordTy) (dstOpt := o10) (val := topWord.val)
    (bbNext := 9) rfl rfl (lockWord_checkVal topWord)
    (by rw [hlocs]; rfl) (by rw [hlocs]; rfl)
  have htry : tryConcStepV2 futexProg s ⟨tid, act⟩ = some (.step
      { s with
        mem := app.1
        concExtras := syncExtrasWithMem app.1 (setExtra s.concExtras app.2)
        threads := listSet s.threads tid (tickThreadHb
          { thPost with
            frames := { f with blockIdx := 9, stmtIdx := 0, locals := locs2 } ::
              th.frames.drop 1 })
        sGlobalSc := s.sGlobalSc }) := by
    rw [try_atomic_at hth hst hfr (by rw [hdef]; rfl) hbb hidx rfl rfl]
    rw [atomic_swap_at (dst := ⟨10, []⟩) (target := some 9) (lo := .bot)
      (sp := false) hargs rfl rfl rfl href rfl rfl rfl hrmwOk hdec,
      haccs, finishAtomicConcStepV2_empty_accs_at hwr]
  let f' : FrameState := { f with blockIdx := 9, stmtIdx := 0, locals := locs2 }
  let thFin : ConcThreadState :=
    tickThreadHb { thPost with frames := f' :: th.frames.drop 1 }
  have hTh' : ThreadInv tid (.at9 topWord) thFin := by
    dsimp only [thFin, thPost]; rw [hfr]
    exact ⟨htid, hsf, hmr, hst, f', rfl, hdef, rfl, rfl, hsys,
      ⟨⟨o4, o5, o6, o7, o8, o9, some topWord.val, o11, rfl⟩, rfl⟩⟩
  let ⟨a1', a2', e1', e2', t0', t1', ph', initMsgs', topMsg', topWord',
    h'⟩ := inv_of_try_step h htry
  have hSelf : ph' tid = .at9 topWord := post_phase_self h' hth rfl hTh'
  have hOth : ∀ i, i < 2 → i ≠ tid → ph' i = ph i :=
    fun i hi hne => post_phase_other h h' rfl hi hne
  have hTopUn' : topWord' = .unlocked := by
    refine h'.hTopUnlocked.2 (fun i hi => ?_)
    cases heq : Nat.beq i tid with
    | true =>
      have ei := nat_beq_eq_ _ _ heq
      rw [ei, hSelf]; rfl
    | false =>
      have hne : i ≠ tid := ne_of_beq_false heq
      rw [hOth i hi hne]
      cases hih : (ph i).isHolder with
      | false => rfl
      | true =>
        exact False.elim (hne (h.hMutex i tid hi hTidLt hih (by rw [hPh]; rfl)))
  exact ⟨act, _, a1', a2', e1', e2', t0', t1', ph', initMsgs', topMsg',
    topWord', htry, h', hSelf, hOth, hTopUn'⟩

private def nextAt9 : LockWord → ThreadPhase
  | .contended => .at10
  | _ => .at11

private theorem prog_at9 {s : ConcurrentState} {a1 a2 : Allocation}
    {e1 e2 : AllocConcExtra} {t0 t1 : ConcThreadState}
    {ph : ThreadId → ThreadPhase} {initMsgs : List AtomicMsgInterval}
    {topMsg : AtomicMsgInterval} {topWord : LockWord}
    {tid : ThreadId} {th : ConcThreadState} {w : LockWord}
    (h : FutexStateInv s a1 a2 e1 e2 t0 t1 ph initMsgs topMsg topWord)
    (hth : listGet? s.threads tid = some th) (hPh : ph tid = .at9 w) :
    ∃ s' a1' a2' e1' e2' t0' t1' ph' initMsgs' topMsg' topWord',
      tryConcStepV2 futexProg s ⟨tid, .stepNormal⟩ = some (.step s') ∧
      FutexStateInv s' a1' a2' e1' e2' t0' t1' ph' initMsgs' topMsg'
        topWord' ∧
      ph' tid = nextAt9 w ∧
      (∀ i, i < 2 → i ≠ tid → ph' i = ph i) ∧
      topWord' = topWord := by
  have hTi := (h.hThInv tid th hth).1
  rw [hPh] at hTi
  let ⟨htid, hsf, hmr, hst, f, hfr, hdef, hblk, hstmt, hsys, hLm⟩ := hTi
  let ⟨⟨o4, o5, o6, o7, o8, o9, o10, o11, hlocs⟩, h10⟩ := hLm
  have e10 : o10 = some w.val := by
    rw [hlocs] at h10; injection h10 with hs; injection hs
  subst e10
  cases w with
  | contended =>
    exact prog_switch_common (newPh := .at10) h hth htid hsf hmr hst hfr hdef
      hsys (by rw [hblk]; rfl) (by rw [hstmt]; rfl) (by rw [hstmt]; rfl) rfl
      (by rw [hlocs]; rfl) (by rw [hlocs]; rfl) rfl rfl rfl
      ⟨⟨o4, o5, o6, o7, o8, o9, some LockWord.contended.val, o11, hlocs⟩,
        trivial⟩ (fun hx => nomatch hx) (fun hx => nomatch hx)
  | unlocked =>
    exact prog_switch_common (newPh := .at11) h hth htid hsf hmr hst hfr hdef
      hsys (by rw [hblk]; rfl) (by rw [hstmt]; rfl) (by rw [hstmt]; rfl) rfl
      (by rw [hlocs]; rfl) (by rw [hlocs]; rfl) rfl rfl rfl
      ⟨⟨o4, o5, o6, o7, o8, o9, some LockWord.unlocked.val, o11, hlocs⟩,
        trivial⟩ (fun hx => nomatch hx) (fun hx => nomatch hx)
  | locked =>
    exact prog_switch_common (newPh := .at11) h hth htid hsf hmr hst hfr hdef
      hsys (by rw [hblk]; rfl) (by rw [hstmt]; rfl) (by rw [hstmt]; rfl) rfl
      (by rw [hlocs]; rfl) (by rw [hlocs]; rfl) rfl rfl rfl
      ⟨⟨o4, o5, o6, o7, o8, o9, some LockWord.locked.val, o11, hlocs⟩,
        trivial⟩ (fun hx => nomatch hx) (fun hx => nomatch hx)

private theorem prog_at10 {s : ConcurrentState} {a1 a2 : Allocation}
    {e1 e2 : AllocConcExtra} {t0 t1 : ConcThreadState}
    {ph : ThreadId → ThreadPhase} {initMsgs : List AtomicMsgInterval}
    {topMsg : AtomicMsgInterval} {topWord : LockWord}
    {tid : ThreadId} {th : ConcThreadState}
    (h : FutexStateInv s a1 a2 e1 e2 t0 t1 ph initMsgs topMsg topWord)
    (hth : listGet? s.threads tid = some th) (hPh : ph tid = .at10) :
    ∃ s' a1' a2' e1' e2' t0' t1' ph' initMsgs' topMsg' topWord',
      tryConcStepV2 futexProg s ⟨tid, .stepNormal⟩ = some (.step s') ∧
      FutexStateInv s' a1' a2' e1' e2' t0' t1' ph' initMsgs' topMsg'
        topWord' ∧
      ph' tid = .at11 ∧
      (∀ w, w < 2 → ¬ IsFutexWaiting s' w) ∧
      topWord' = topWord := by
  have hTi := (h.hThInv tid th hth).1
  rw [hPh] at hTi
  let ⟨htid, hsf, hmr, hst, f, hfr, hdef, hblk, hstmt, hsys, hLm⟩ := hTi
  let ⟨hL, _⟩ := hLm
  let ⟨o4, o5, o6, o7, o8, o9, o10, o11, hlocs⟩ := hL
  have hL' : LocalsShape f.locals :=
    ⟨o4, o5, o6, o7, o8, o9, o10, o11, hlocs⟩
  have hbb : Trusted.MirSemantics.getElem? futexBody.basicBlocks f.blockIdx =
      some { statements := []
             terminator := .osSync .futexWake [.copy ⟨1, []⟩] ⟨11, []⟩
               (some 11) .continue_ } := by rw [hblk]; rfl
  have hidx : Nat.beq f.stmtIdx 0 = true := by rw [hstmt]; rfl
  have href := refValid_atom h.hMem h.hA1 h.hA2
  have hlive := lookupLive_a2 h.hMem h.hA1 h.hA2
  have hargs := evalArgs_wake (mem := s.mem) hL'
  have haccs : operandsReadAccesses futexBody.locals f.locals s.mem
      [.copy ⟨1, []⟩] = [] := by
    change operandReadAccesses mutexLocals f.locals s.mem
      (.copy ⟨1, []⟩) ++ [] = []
    rw [accs_copy_atom hL']; rfl
  have htry := try_osSync_at (p := futexProg) (act := .stepNormal) hth hst hfr
    (by rw [hdef]; rfl) hbb hidx rfl
  rw [osSync_wake_at hargs rfl rfl href rfl rfl hlive, haccs] at htry
  change tryConcStepV2 futexProg s ⟨tid, .stepNormal⟩ =
    some (evalFutexWakeV2 futexProg tid futexBody f s th f.locals []
      ⟨11, []⟩ (some 11) s.mem futexAddr) at htry
  have hSync : syncExtrasWithMem s.mem s.concExtras = [e1, e2] := by
    rw [h.hExtras]
    exact syncExtras_two_eq h.hMem h.hA1.1 h.hA2.1 h.hE1Id h.hE2Id
  cases h.hWaiters with
  | inl hnone =>
    let locs2 : List LocalSlot :=
      [.immediate (some .unit), .immediate (some (ptrTo 2)),
       .immediate (some (ptrTo 1)), .immediate (some (.optionVal none)),
       .immediate o4, .immediate o5, .immediate o6, .immediate o7,
       .immediate o8, .immediate o9, .immediate o10,
       .immediate (some (.bool false))]
    have hwr := writeCallResultV2_local_imm_at (body := futexBody) (frame := f)
      (mem := s.mem) (locals1 := f.locals) (locals2 := locs2) (dstId := 11)
      (dstTy := .bool) (dstOpt := o11) (val := .bool false) (bbNext := 11)
      rfl rfl rfl (by rw [hlocs]; rfl) (by rw [hlocs]; rfl)
    rw [futexWake_no_waiter_at hnone.2,
      finishAtomicConcStepV2_empty_accs_at hwr] at htry
    let f' : FrameState :=
      { f with blockIdx := 11, stmtIdx := 0, locals := locs2 }
    have hTh' : ThreadInv tid .at11
        (tickThreadHb { th with frames := f' :: th.frames.drop 1 }) := by
      rw [hfr]
      exact ⟨htid, hsf, hmr, hst, f', rfl, hdef, rfl, rfl, hsys,
        ⟨⟨o4, o5, o6, o7, o8, o9, o10, some (.bool false), rfl⟩,
          trivial⟩⟩
    let ⟨a1', a2', e1', e2', t0', t1', ph', initMsgs', topMsg', topWord',
      h'⟩ := inv_of_try_step h htry
    have hSelf : ph' tid = .at11 := post_phase_self h' hth rfl hTh'
    refine ⟨_, a1', a2', e1', e2', t0', t1', ph', initMsgs', topMsg',
      topWord', htry, h', hSelf, (fun w hw => ?_),
      topWord_eq_of_a2_e2 h h' h.hMem hSync⟩
    refine not_isFutexWaiting_of_ne_waiting h' ?_
    cases heq : Nat.beq w tid with
    | true =>
      have ew := nat_beq_eq_ _ _ heq
      rw [ew, hSelf]; intro hx; nomatch hx
    | false =>
      have hne : w ≠ tid := ne_of_beq_false heq
      rw [post_phase_other h h' rfl hw hne]
      exact hnone.1 w hw
  | inr hsome =>
    let ⟨w0, hw0, hww0, _, hws⟩ := hsome
    have hneWT : w0 ≠ tid := fun e => by rw [e, hPh] at hww0; nomatch hww0
    have hneB : Nat.beq w0 tid = false := nat_beq_ne_ w0 tid hneWT
    let ⟨wth, hwth⟩ := inv_thread_exists h hw0
    have hWInv := (h.hThInv w0 wth hwth).1
    rw [hww0] at hWInv
    let slotRel : FutexSlot :=
      { moView :=
          moViewJoin (getFutexSlot s.futexTable futexAddr).moView th.moCur
        hbClock := th.hbClocks.hbCur
        waiters := [w0] }
    let ⟨wth', hres, hWth', _⟩ :=
      resume_waiter_ok (mem := s.mem) (extras := s.concExtras) (ret := true)
        (wth := futexAcquireSlot slotRel wth) hWInv
    let locs2 : List LocalSlot :=
      [.immediate (some .unit), .immediate (some (ptrTo 2)),
       .immediate (some (ptrTo 1)), .immediate (some (.optionVal none)),
       .immediate o4, .immediate o5, .immediate o6, .immediate o7,
       .immediate o8, .immediate o9, .immediate o10,
       .immediate (some (.bool true))]
    have hwr := writeCallResultV2_local_imm_at (body := futexBody) (frame := f)
      (mem := s.mem) (locals1 := f.locals) (locals2 := locs2) (dstId := 11)
      (dstTy := .bool) (dstOpt := o11) (val := .bool true) (bbNext := 11)
      rfl rfl rfl (by rw [hlocs]; rfl) (by rw [hlocs]; rfl)
    rw [futexWake_head_at hws hneB hwth hres,
      finishAtomicConcStepV2_empty_accs_at hwr] at htry
    let f' : FrameState :=
      { f with blockIdx := 11, stmtIdx := 0, locals := locs2 }
    let th' : ConcThreadState :=
      tickThreadHb { th with frames := f' :: th.frames.drop 1 }
    have hTh' : ThreadInv tid .at11 th' := by
      dsimp only [th']; rw [hfr]
      exact ⟨htid, hsf, hmr, hst, f', rfl, hdef, rfl, rfl, hsys,
        ⟨⟨o4, o5, o6, o7, o8, o9, o10, some (.bool true), rfl⟩,
          trivial⟩⟩
    let ⟨a1', a2', e1', e2', t0', t1', ph', initMsgs', topMsg', topWord',
      h'⟩ := inv_of_try_step h htry
    have hth1 : listGet? (listSet s.threads w0 wth') tid = some th := by
      rw [listGet?_listSet_ne hneWT]; exact hth
    have hgtTid :
        listGet? (listSet (listSet s.threads w0 wth') tid th') tid = some th' :=
      listGet?_listSet_same hth1
    have hgtW0 :
        listGet? (listSet (listSet s.threads w0 wth') tid th') w0 =
          some wth' := by
      rw [listGet?_listSet_ne (fun e => hneWT e.symm)]
      exact listGet?_listSet_same hwth
    have hSelf : ph' tid = .at11 :=
      phase_eq_of_threadInv (h'.hThInv tid th' hgtTid).1 hTh'
    have hW0Ph : ph' w0 = .at2 :=
      phase_eq_of_threadInv (h'.hThInv w0 wth' hgtW0).1 hWth'
    have hTidLt : tid < 2 := by
      rw [h.hThreads] at hth; exact listGet?_two_lt2 hth
    refine ⟨_, a1', a2', e1', e2', t0', t1', ph', initMsgs', topMsg',
      topWord', htry, h', hSelf, (fun w hw => ?_),
      topWord_eq_of_a2_e2 h h' h.hMem hSync⟩
    refine not_isFutexWaiting_of_ne_waiting h' ?_
    cases heq : Nat.beq w tid with
    | true =>
      have ew := nat_beq_eq_ _ _ heq
      rw [ew, hSelf]; intro hx; nomatch hx
    | false =>
      have hne : w ≠ tid := ne_of_beq_false heq
      have eww0 : w = w0 := lt2_other_eq hTidLt hw hw0 hne.symm hneWT.symm
      rw [eww0, hW0Ph]; intro hx; nomatch hx

private theorem prog_at11 {s : ConcurrentState} {a1 a2 : Allocation}
    {e1 e2 : AllocConcExtra} {t0 t1 : ConcThreadState}
    {ph : ThreadId → ThreadPhase} {initMsgs : List AtomicMsgInterval}
    {topMsg : AtomicMsgInterval} {topWord : LockWord}
    {tid : ThreadId} {th : ConcThreadState}
    (h : FutexStateInv s a1 a2 e1 e2 t0 t1 ph initMsgs topMsg topWord)
    (hth : listGet? s.threads tid = some th) (hPh : ph tid = .at11) :
    ∃ s' a1' a2' e1' e2' t0' t1' ph' initMsgs' topMsg' topWord',
      tryConcStepV2 futexProg s ⟨tid, .stepNormal⟩ = some (.step s') ∧
      FutexStateInv s' a1' a2' e1' e2' t0' t1' ph' initMsgs' topMsg'
        topWord' ∧
      ph' tid = .finished ∧
      (∀ i, i < 2 → i ≠ tid → ph' i = ph i) ∧
      topWord' = topWord := by
  have hTi := (h.hThInv tid th hth).1
  rw [hPh] at hTi
  let ⟨htid, hsf, hmr, hst, f, hfr, hdef, hblk, hstmt, hsys, hLm⟩ := hTi
  let ⟨hL, _⟩ := hLm
  have hbb : Trusted.MirSemantics.getElem? futexBody.basicBlocks f.blockIdx =
      some { statements := [], terminator := .return_ } := by rw [hblk]; rfl
  have hidx : Nat.beq f.stmtIdx 0 = true := by rw [hstmt]; rfl
  have htry := try_return_at (p := futexProg) hth hst hfr (by rw [hdef]; rfl)
    hbb hidx rfl
  let ⟨o4, o5, o6, o7, o8, o9, o10, o11, hlocs⟩ := hL
  have hna := evalNonAtomic_return_unit_at (p := futexProg) (tid := tid)
    (s := s) (th := th) (frame := f) (body := futexBody)
    hfr hsys (by rw [hdef]; rfl) hbb hidx (by rw [hstmt]; rfl) rfl rfl rfl
    (by rw [hlocs]; rfl)
    (dealloc_locsShape ⟨o4, o5, o6, o7, o8, o9, o10, o11, hlocs⟩)
  rw [hna] at htry
  let out : TerminalOut := .returned
    ⟨.unit, extractReturnMemoryV2 s.callerMem s.mem f.locals⟩
  let th0 : ConcThreadState := { th with frames := [], status := .finished out }
  have htf := tickSettle_fields th0
  have hTh' : ThreadInv tid .finished (tickThreadHb (settleWaitEpisode th0)) :=
    ⟨htf.1.trans htid, htf.2.2.2.2.2.1.trans hsf,
     htf.2.2.2.1.trans hmr, htf.2.1, out, htf.2.2.2.2.1⟩
  exact pack_local_post h hth htry hTh'

private theorem prog_waiting {s : ConcurrentState} {a1 a2 : Allocation}
    {e1 e2 : AllocConcExtra} {t0 t1 : ConcThreadState}
    {ph : ThreadId → ThreadPhase} {initMsgs : List AtomicMsgInterval}
    {topMsg : AtomicMsgInterval} {topWord : LockWord}
    {tid : ThreadId} {th : ConcThreadState}
    (h : FutexStateInv s a1 a2 e1 e2 t0 t1 ph initMsgs topMsg topWord)
    (hth : listGet? s.threads tid = some th) (hPh : ph tid = .waiting) :
    ∃ s' a1' a2' e1' e2' t0' t1' ph' initMsgs' topMsg' topWord',
      tryConcStepV2 futexProg s ⟨tid, .stepNormal⟩ = some (.step s') ∧
      FutexStateInv s' a1' a2' e1' e2' t0' t1' ph' initMsgs' topMsg'
        topWord' ∧
      ph' tid = .at2 ∧
      (∀ i, i < 2 → i ≠ tid → ph' i = ph i) ∧
      topWord' = topWord := by
  have hTi := (h.hThInv tid th hth).1
  rw [hPh] at hTi
  have hst := hTi.2.2.2.1
  let ⟨th', hres, hTh', _⟩ :=
    resume_waiter_ok (mem := s.mem) (extras := s.concExtras) (ret := false) hTi
  have htry := try_spurious_at (p := futexProg) hth hst
  rw [spurious_wake_at hres] at htry
  let ⟨a1', a2', e1', e2', t0', t1', ph', initMsgs', topMsg', topWord',
    h'⟩ := inv_of_try_step h htry
  have hSync : syncExtrasWithMem s.mem s.concExtras = [e1, e2] := by
    rw [h.hExtras]
    exact syncExtras_two_eq h.hMem h.hA1.1 h.hA2.1 h.hE1Id h.hE2Id
  exact ⟨_, a1', a2', e1', e2', t0', t1', ph', initMsgs', topMsg', topWord',
    htry, h', post_phase_self h' hth rfl hTh',
    (fun i hi hne => post_phase_other h h' rfl hi hne),
    topWord_eq_of_a2_e2 h h' h.hMem hSync⟩

private theorem prog_at2_top {s : ConcurrentState} {a1 a2 : Allocation}
    {e1 e2 : AllocConcExtra} {t0 t1 : ConcThreadState}
    {ph : ThreadId → ThreadPhase} {initMsgs : List AtomicMsgInterval}
    {topMsg : AtomicMsgInterval} {topWord : LockWord}
    {tid : ThreadId} {th : ConcThreadState}
    (h : FutexStateInv s a1 a2 e1 e2 t0 t1 ph initMsgs topMsg topWord)
    (hth : listGet? s.threads tid = some th) (hPh : ph tid = .at2) :
    ∃ act s' a1' a2' e1' e2' t0' t1' ph' initMsgs' topMsg' topWord',
      tryConcStepV2 futexProg s ⟨tid, act⟩ = some (.step s') ∧
      FutexStateInv s' a1' a2' e1' e2' t0' t1' ph' initMsgs' topMsg'
        topWord' ∧
      ph' tid = .at3 topWord ∧
      (∀ i, i < 2 → i ≠ tid → ph' i = ph i) := by
  have hTi := (h.hThInv tid th hth).1
  rw [hPh] at hTi
  let ⟨htid, hsf, hmr, hst, f, hfr, hdef, hblk, hstmt, hsys, hLm⟩ := hTi
  let ⟨⟨o4, o5, o6, o7, o8, o9, o10, o11, hlocs⟩, _⟩ := hLm
  have hL : LocalsShape f.locals :=
    ⟨o4, o5, o6, o7, o8, o9, o10, o11, hlocs⟩
  have hbb : Trusted.MirSemantics.getElem? futexBody.basicBlocks f.blockIdx =
      some { statements := []
             terminator := .coreCall (.atomicLoad wordTy)
               [.copy ⟨1, []⟩, ordRelaxed] ⟨6, []⟩ (some 3)
               .continue_ } := by
    rw [hblk]; rfl
  have hidx : Nat.beq f.stmtIdx 0 = true := by rw [hstmt]; rfl
  have hargs := evalArgs_load (mem := s.mem) hL
  have href := refValid_atom h.hMem h.hA1 h.hA2
  have haccs : operandsReadAccesses futexBody.locals f.locals s.mem
      [.copy ⟨1, []⟩, ordRelaxed] = [] := by
    change operandReadAccesses mutexLocals f.locals s.mem (.copy ⟨1, []⟩) ++
      [] = []
    rw [accs_copy_atom hL]; rfl
  let act : ConcThreadAction := .atomicSelect initMsgs.length .bot .bot false
  let ⟨ex2, pool, _, _, _, hpm, hloadEq⟩ :=
    load_orc11_futex (tid := tid) (msgIdx := initMsgs.length) h hsf
  have hlast : listGet? pool.msgs initMsgs.length = some topMsg := by
    rw [hpm]; exact listGet?_append_last initMsgs topMsg
  have hle : DenseTime.le (moViewGet th.moCur futexAddr) topMsg.toTs = true :=
    (h.hThInv tid th hth).2
  rw [hlast] at hloadEq
  dsimp only at hloadEq
  rw [hle] at hloadEq
  have hdec : decodeValV2 profileV2TargetEndian wordTy topMsg.bytes =
      .ok (some topWord.val) := by
    rw [h.hTopBytes]; exact lockWord_decode topWord
  let locs2 : List LocalSlot :=
    [.immediate (some .unit), .immediate (some (ptrTo 2)),
     .immediate (some (ptrTo 1)), .immediate (some (.optionVal none)),
     .immediate o4, .immediate o5, .immediate (some topWord.val),
     .immediate o7, .immediate o8, .immediate o9, .immediate o10,
     .immediate o11]
  have hwr := writeCallResultV2_local_imm_at (body := futexBody)
    (frame := f) (mem := s.mem) (locals1 := f.locals) (locals2 := locs2)
    (dstId := 6) (dstTy := wordTy) (dstOpt := o6) (val := topWord.val)
    (bbNext := 3) rfl rfl (lockWord_checkVal topWord)
    (by rw [hlocs]; rfl) (by rw [hlocs]; rfl)
  let thLoad : ConcThreadState :=
    { th with
      moCur := moViewSet th.moCur futexAddr topMsg.toTs
      moAcq := moViewJoin th.moAcq topMsg.relMoView
      sHbAcq := moViewJoin th.sHbAcq topMsg.sRel
      hbClocks := { th.hbClocks with
        hbFenceAcq := hbJoin th.hbClocks.hbFenceAcq topMsg.relHbClock }
      scMixed := true }
  have htry : tryConcStepV2 futexProg s ⟨tid, act⟩ = some (.step
      { s with
        concExtras := syncExtrasWithMem s.mem
          (setExtra s.concExtras (bumpHighWaterRange ex2 0 4 topMsg.toTs))
        threads := listSet s.threads tid (tickThreadHb
          { thLoad with
            frames := { f with blockIdx := 3, stmtIdx := 0, locals := locs2 } ::
              th.frames.drop 1 })
        sGlobalSc := s.sGlobalSc }) := by
    rw [try_atomic_at hth hst hfr (by rw [hdef]; rfl) hbb hidx rfl rfl]
    rw [atomic_load_at (dst := ⟨6, []⟩) (target := some 3) (lo := .bot)
      (hi := .bot) (sp := false) hargs rfl rfl rfl href rfl rfl hloadEq hdec,
      haccs, finishAtomicConcStepV2_empty_accs_at hwr]
  let f' : FrameState := { f with blockIdx := 3, stmtIdx := 0, locals := locs2 }
  have hTh' : ThreadInv tid (.at3 topWord)
      (tickThreadHb { thLoad with frames := f' :: th.frames.drop 1 }) := by
    dsimp only [thLoad]; rw [hfr]
    exact ⟨htid, hsf, hmr, hst, f', rfl, hdef, rfl, rfl, hsys,
      ⟨⟨o4, o5, some topWord.val, o7, o8, o9, o10, o11, rfl⟩, rfl⟩⟩
  let ⟨a1', a2', e1', e2', t0', t1', ph', initMsgs', topMsg', topWord',
    h'⟩ := inv_of_try_step h htry
  exact ⟨act, _, a1', a2', e1', e2', t0', t1', ph', initMsgs', topMsg',
    topWord', htry, h', post_phase_self h' hth rfl hTh',
    (fun i hi hne => post_phase_other h h' rfl hi hne)⟩

private theorem prog_at6_unlocked {s : ConcurrentState} {a1 a2 : Allocation}
    {e1 e2 : AllocConcExtra} {t0 t1 : ConcThreadState}
    {ph : ThreadId → ThreadPhase} {initMsgs : List AtomicMsgInterval}
    {topMsg : AtomicMsgInterval} {topWord : LockWord}
    {tid : ThreadId} {th : ConcThreadState}
    (h : FutexStateInv s a1 a2 e1 e2 t0 t1 ph initMsgs topMsg topWord)
    (hth : listGet? s.threads tid = some th) (hPh : ph tid = .at6)
    (hUn : topWord = .unlocked) :
    ∃ act s' a1' a2' e1' e2' t0' t1' ph' initMsgs' topMsg' topWord',
      tryConcStepV2 futexProg s ⟨tid, act⟩ = some (.step s') ∧
      FutexStateInv s' a1' a2' e1' e2' t0' t1' ph' initMsgs' topMsg'
        topWord' ∧
      ph' tid = .at2 ∧
      (∀ i, i < 2 → i ≠ tid → ph' i = ph i) := by
  have hTi := (h.hThInv tid th hth).1
  rw [hPh] at hTi
  let ⟨htid, hsf, hmr, hst, f, hfr, hdef, hblk, hstmt, hsys, hLm⟩ := hTi
  let ⟨⟨o4, o5, o6, o7, o8, o9, o10, o11, hlocs⟩, _⟩ := hLm
  have hL : LocalsShape f.locals :=
    ⟨o4, o5, o6, o7, o8, o9, o10, o11, hlocs⟩
  have hbb : Trusted.MirSemantics.getElem? futexBody.basicBlocks f.blockIdx =
      some { statements := []
             terminator := .osSync .futexWait
               [.copy ⟨1, []⟩, wordOp 2, .copy ⟨3, []⟩]
               ⟨8, []⟩ (some 2) .continue_ } := by rw [hblk]; rfl
  have hidx : Nat.beq f.stmtIdx 0 = true := by rw [hstmt]; rfl
  have hargs := evalArgs_wait (mem := s.mem) hL
  have href := refValid_atom h.hMem h.hA1 h.hA2
  have haccs : operandsReadAccesses futexBody.locals f.locals s.mem
      [.copy ⟨1, []⟩, wordOp 2, .copy ⟨3, []⟩] = [] := by
    change operandReadAccesses mutexLocals f.locals s.mem (.copy ⟨1, []⟩) ++
      ([] ++ (operandReadAccesses mutexLocals f.locals s.mem
        (.copy ⟨3, []⟩) ++ [])) = []
    rw [accs_copy_atom hL, accs_copy_timeout hL]; rfl
  let thW : ConcThreadState :=
    { th with
      moCur := moViewSet th.moCur futexAddr
        (DenseTime.max (moViewGet th.moCur futexAddr)
          (moViewGet (getFutexSlot s.futexTable futexAddr).moView futexAddr)) }
  have hWUb : DenseLe (moViewGet thW.moCur futexAddr) topMsg.toTs :=
    denseLe_moViewGet_set_lub (h.hThInv tid th hth).2
      (fun _ => denseLe_max_lub (h.hThInv tid th hth).2 h.hSlotUb)
  let act : ConcThreadAction := .atomicSelect initMsgs.length .bot .bot false
  let ⟨ex2, pool, _, _, _, hpm, hloadEq⟩ :=
    load_orc11_futex (tid := tid) (th := thW) (msgIdx := initMsgs.length) h hsf
  have hlast : listGet? pool.msgs initMsgs.length = some topMsg := by
    rw [hpm]; exact listGet?_append_last initMsgs topMsg
  have hle : DenseTime.le (moViewGet thW.moCur futexAddr) topMsg.toTs = true :=
    hWUb
  rw [hlast] at hloadEq
  dsimp only at hloadEq
  rw [hle] at hloadEq
  have hdec : decodeValV2 profileV2TargetEndian wordTy topMsg.bytes =
      .ok (some LockWord.unlocked.val) := by
    rw [h.hTopBytes, hUn]; exact lockWord_decode .unlocked
  let locs2 : List LocalSlot :=
    [.immediate (some .unit), .immediate (some (ptrTo 2)),
     .immediate (some (ptrTo 1)), .immediate (some (.optionVal none)),
     .immediate o4, .immediate o5, .immediate o6, .immediate o7,
     .immediate (some (.bool false)), .immediate o9, .immediate o10,
     .immediate o11]
  have hwr := writeCallResultV2_local_imm_at (body := futexBody)
    (frame := f) (mem := s.mem) (locals1 := f.locals) (locals2 := locs2)
    (dstId := 8) (dstTy := .bool) (dstOpt := o8) (val := .bool false)
    (bbNext := 2) rfl rfl rfl (by rw [hlocs]; rfl) (by rw [hlocs]; rfl)
  let thLoad : ConcThreadState :=
    { thW with
      moCur := moViewSet thW.moCur futexAddr topMsg.toTs
      moAcq := moViewJoin thW.moAcq topMsg.relMoView
      sHbAcq := moViewJoin thW.sHbAcq topMsg.sRel
      hbClocks := { thW.hbClocks with
        hbFenceAcq := hbJoin thW.hbClocks.hbFenceAcq topMsg.relHbClock }
      scMixed := true }
  have htry : tryConcStepV2 futexProg s ⟨tid, act⟩ = some (.step
      { s with
        concExtras := syncExtrasWithMem s.mem
          (setExtra s.concExtras (bumpHighWaterRange ex2 0 4 topMsg.toTs))
        threads := listSet s.threads tid (tickThreadHb
          { thLoad with
            frames := { f with blockIdx := 2, stmtIdx := 0, locals := locs2 } ::
              th.frames.drop 1 })
        sGlobalSc := s.sGlobalSc }) := by
    rw [try_osSync_at hth hst hfr (by rw [hdef]; rfl) hbb hidx rfl]
    rw [osSync_wait_mismatch_at (p := futexProg) (dst := ⟨8, []⟩)
      (target := some 2) (lo := .bot) (t := .bot) (f := false)
      hargs rfl rfl href rfl rfl hloadEq hdec rfl,
      haccs, finishAtomicConcStepV2_empty_accs_at hwr]
  let f' : FrameState := { f with blockIdx := 2, stmtIdx := 0, locals := locs2 }
  have hTh' : ThreadInv tid .at2
      (tickThreadHb { thLoad with frames := f' :: th.frames.drop 1 }) := by
    dsimp only [thLoad]; rw [hfr]
    exact ⟨htid, hsf, hmr, hst, f', rfl, hdef, rfl, rfl, hsys,
      ⟨⟨o4, o5, o6, o7, some (.bool false), o9, o10, o11, rfl⟩,
        trivial⟩⟩
  let ⟨a1', a2', e1', e2', t0', t1', ph', initMsgs', topMsg', topWord',
    h'⟩ := inv_of_try_step h htry
  exact ⟨act, _, a1', a2', e1', e2', t0', t1', ph', initMsgs', topMsg',
    topWord', htry, h', post_phase_self h' hth rfl hTh',
    (fun i hi hne => post_phase_other h h' rfl hi hne)⟩

private theorem prog_at4_unlocked {s : ConcurrentState} {a1 a2 : Allocation}
    {e1 e2 : AllocConcExtra} {t0 t1 : ConcThreadState}
    {ph : ThreadId → ThreadPhase} {initMsgs : List AtomicMsgInterval}
    {topMsg : AtomicMsgInterval} {topWord : LockWord}
    {tid : ThreadId} {th : ConcThreadState}
    (h : FutexStateInv s a1 a2 e1 e2 t0 t1 ph initMsgs topMsg topWord)
    (hth : listGet? s.threads tid = some th) (hPh : ph tid = .at4)
    (hUn : topWord = .unlocked) :
    ∃ act s' a1' a2' e1' e2' t0' t1' ph' initMsgs' topMsg' topWord',
      tryConcStepV2 futexProg s ⟨tid, act⟩ = some (.step s') ∧
      FutexStateInv s' a1' a2' e1' e2' t0' t1' ph' initMsgs' topMsg'
        topWord' ∧
      ph' tid = .at5 .unlocked := by
  have hTi := (h.hThInv tid th hth).1
  rw [hPh] at hTi
  let ⟨htid, hsf, hmr, hst, f, hfr, hdef, hblk, hstmt, hsys, hLm⟩ := hTi
  let ⟨⟨o4, o5, o6, o7, o8, o9, o10, o11, hlocs⟩, _⟩ := hLm
  have hL : LocalsShape f.locals :=
    ⟨o4, o5, o6, o7, o8, o9, o10, o11, hlocs⟩
  have hbb : Trusted.MirSemantics.getElem? futexBody.basicBlocks f.blockIdx =
      some (swapAcquire ordAcquire) := by rw [hblk]; rfl
  have hidx : Nat.beq f.stmtIdx 0 = true := by rw [hstmt]; rfl
  have hargs := evalArgs_swap2 (mem := s.mem) hL
  have href := refValid_atom h.hMem h.hA1 h.hA2
  have haccs : operandsReadAccesses futexBody.locals f.locals s.mem
      [.copy ⟨1, []⟩, wordOp 2, ordAcquire] = [] := by
    change operandReadAccesses mutexLocals f.locals s.mem (.copy ⟨1, []⟩) ++
      [] = []
    rw [accs_copy_atom hL]; rfl
  let toTs : DenseTime := DenseTime.stepRight topMsg.toTs
  let act : ConcThreadAction := .atomicSelect initMsgs.length .bot toTs false
  let ⟨ex2, pool, _, _, _, _, _, hpm, hrmwEq⟩ :=
    rmw_orc11_futex (tid := tid) (ord := .acquire) (newW := .contended)
      (msgIdx := initMsgs.length) (toTs := toTs) h hsf rfl rfl
  have hlast : listGet? pool.msgs initMsgs.length = some topMsg := by
    rw [hpm]; exact listGet?_append_last initMsgs topMsg
  have hle : DenseTime.le (moViewGet th.moCur futexAddr) topMsg.toTs = true :=
    (h.hThInv tid th hth).2
  have hlt : DenseTime.lt topMsg.toTs toTs = true :=
    denseLt_stepRight topMsg.toTs
  have hdisj : disjointFromPool topMsg.toTs toTs pool.msgs = true :=
    disjointFromPool_of_le topMsg.toTs toTs pool.msgs
      (fun m hm => (h.hMsgProps m (by rw [← hpm]; exact hm)).2.2.1)
  rw [hlast] at hrmwEq
  dsimp only at hrmwEq
  rw [hle, hlt, hdisj] at hrmwEq
  have hdec : decodeValV2 profileV2TargetEndian wordTy topMsg.bytes =
      .ok (some LockWord.unlocked.val) := by
    rw [h.hTopBytes, hUn]; exact lockWord_decode .unlocked
  let moCurRead := moViewJoin th.moCur topMsg.relMoView
  let hbCurRead := hbJoin th.hbClocks.hbCur topMsg.relHbClock
  let moCur' := moViewSet moCurRead futexAddr toTs
  let newMsg : AtomicMsgInterval :=
    { fromTs := topMsg.toTs, toTs := toTs,
      bytes := LockWord.contended.bytes,
      relMoView := moViewJoin topMsg.relMoView th.moRel,
      relHbClock := hbJoin topMsg.relHbClock th.hbClocks.hbFenceRel,
      sRel := moViewJoin topMsg.sRel th.sHbRel }
  let app := appendAtomicMsg 2 0 4 newMsg s.mem ex2 pool
  let thPost : ConcThreadState :=
    { th with
      moCur := moCur'
      moAcq := moViewJoin th.moAcq topMsg.relMoView
      sHbCur := moViewJoin th.sHbCur topMsg.sRel
      sHbAcq := moViewJoin th.sHbAcq topMsg.sRel
      hbClocks := { th.hbClocks with
        hbCur := hbCurRead
        hbFenceAcq := hbJoin th.hbClocks.hbFenceAcq topMsg.relHbClock }
      scMixed := true }
  have hrmwOk : applyAtomicRmwGated tid .acquire 2 0 4 initMsgs.length toTs
      (fun _ => .ok LockWord.contended.bytes) s th =
      some (.ok (topMsg.bytes, app.1, setExtra s.concExtras app.2,
        thPost, s.sGlobalSc)) := by
    rw [hrmwEq]
    dsimp only [Bool.not_true, Bool.false_or, commitAtomicRmwMsg,
      AtomicOrdering.beq, app, newMsg, thPost, moCur', moCurRead, hbCurRead]
    cases th.scMixed with
    | true => rfl
    | false => rfl
  let locs2 : List LocalSlot :=
    [.immediate (some .unit), .immediate (some (ptrTo 2)),
     .immediate (some (ptrTo 1)), .immediate (some (.optionVal none)),
     .immediate o4, .immediate o5, .immediate o6,
     .immediate (some LockWord.unlocked.val), .immediate o8, .immediate o9,
     .immediate o10, .immediate o11]
  have hwr := writeCallResultV2_local_imm_at (body := futexBody)
    (frame := f) (mem := app.1) (locals1 := f.locals) (locals2 := locs2)
    (dstId := 7) (dstTy := wordTy) (dstOpt := o7) (val := LockWord.unlocked.val)
    (bbNext := 5) rfl rfl (lockWord_checkVal .unlocked)
    (by rw [hlocs]; rfl) (by rw [hlocs]; rfl)
  have htry : tryConcStepV2 futexProg s ⟨tid, act⟩ = some (.step
      { s with
        mem := app.1
        concExtras := syncExtrasWithMem app.1 (setExtra s.concExtras app.2)
        threads := listSet s.threads tid (tickThreadHb
          { thPost with
            frames := { f with blockIdx := 5, stmtIdx := 0, locals := locs2 } ::
              th.frames.drop 1 })
        sGlobalSc := s.sGlobalSc }) := by
    rw [try_atomic_at hth hst hfr (by rw [hdef]; rfl) hbb hidx rfl rfl]
    rw [atomic_swap_at (dst := ⟨7, []⟩) (target := some 5) (lo := .bot)
      (sp := false) hargs rfl rfl rfl href rfl rfl rfl hrmwOk hdec,
      haccs, finishAtomicConcStepV2_empty_accs_at hwr]
  let f' : FrameState := { f with blockIdx := 5, stmtIdx := 0, locals := locs2 }
  have hTh' : ThreadInv tid (.at5 .unlocked)
      (tickThreadHb { thPost with frames := f' :: th.frames.drop 1 }) := by
    dsimp only [thPost]; rw [hfr]
    exact ⟨htid, hsf, hmr, hst, f', rfl, hdef, rfl, rfl, hsys,
      ⟨⟨o4, o5, o6, some LockWord.unlocked.val, o8, o9, o10, o11, rfl⟩,
        rfl⟩⟩
  let ⟨a1', a2', e1', e2', t0', t1', ph', initMsgs', topMsg', topWord',
    h'⟩ := inv_of_try_step h htry
  exact ⟨act, _, a1', a2', e1', e2', t0', t1', ph', initMsgs', topMsg',
    topWord', htry, h', post_phase_self h' hth rfl hTh'⟩

private theorem prog_at0_unlocked {s : ConcurrentState} {a1 a2 : Allocation}
    {e1 e2 : AllocConcExtra} {t0 t1 : ConcThreadState}
    {ph : ThreadId → ThreadPhase} {initMsgs : List AtomicMsgInterval}
    {topMsg : AtomicMsgInterval} {topWord : LockWord}
    {tid : ThreadId} {th : ConcThreadState}
    (h : FutexStateInv s a1 a2 e1 e2 t0 t1 ph initMsgs topMsg topWord)
    (hth : listGet? s.threads tid = some th) (hPh : ph tid = .at0)
    (hUn : topWord = .unlocked) :
    ∃ act s' a1' a2' e1' e2' t0' t1' ph' initMsgs' topMsg' topWord',
      tryConcStepV2 futexProg s ⟨tid, act⟩ = some (.step s') ∧
      FutexStateInv s' a1' a2' e1' e2' t0' t1' ph' initMsgs' topMsg'
        topWord' ∧
      ph' tid = .at1_0_ok := by
  have hTi := (h.hThInv tid th hth).1
  rw [hPh] at hTi
  let ⟨htid, hsf, hmr, hst, f, hfr, hdef, hblk, hstmt, hsys, hLm⟩ := hTi
  let ⟨⟨o4, o5, o6, o7, o8, o9, o10, o11, hlocs⟩, _⟩ := hLm
  have hL : LocalsShape f.locals :=
    ⟨o4, o5, o6, o7, o8, o9, o10, o11, hlocs⟩
  have hbb : Trusted.MirSemantics.getElem? futexBody.basicBlocks f.blockIdx =
      some { statements := []
             terminator := .coreCall (.atomicCompareExchange wordTy)
               [.copy ⟨1, []⟩, wordOp 0, wordOp 1, ordAcquire, ordRelaxed]
               ⟨4, []⟩ (some 1) .continue_ } := by rw [hblk]; rfl
  have hidx : Nat.beq f.stmtIdx 0 = true := by rw [hstmt]; rfl
  have hargs := evalArgs_cas (mem := s.mem) hL
  have href := refValid_atom h.hMem h.hA1 h.hA2
  have haccs : operandsReadAccesses futexBody.locals f.locals s.mem
      [.copy ⟨1, []⟩, wordOp 0, wordOp 1, ordAcquire, ordRelaxed] = [] := by
    change operandReadAccesses mutexLocals f.locals s.mem (.copy ⟨1, []⟩) ++
      [] = []
    rw [accs_copy_atom hL]; rfl
  let toTs : DenseTime := DenseTime.stepRight topMsg.toTs
  let act : ConcThreadAction := .atomicSelect initMsgs.length .bot toTs false
  let ⟨_, ex2w, pool, _, _, _, _, _, _, _, _, hpm, hcasEq⟩ :=
    cas_orc11_futex (tid := tid) (msgIdx := initMsgs.length) (toTs := toTs)
      (sp := false) h hsf
  dsimp only at hcasEq
  have hlast : listGet? pool.msgs initMsgs.length = some topMsg := by
    rw [hpm]; exact listGet?_append_last initMsgs topMsg
  have hle : DenseTime.le (moViewGet th.moCur futexAddr) topMsg.toTs = true :=
    (h.hThInv tid th hth).2
  have hlt : DenseTime.lt topMsg.toTs toTs = true :=
    denseLt_stepRight topMsg.toTs
  have hdisj : disjointFromPool topMsg.toTs toTs pool.msgs = true :=
    disjointFromPool_of_le topMsg.toTs toTs pool.msgs
      (fun m hm => (h.hMsgProps m (by rw [← hpm]; exact hm)).2.2.1)
  have hmatch : casBytesMatch wordTy LockWord.unlocked.val topMsg.bytes =
      .ok true := by
    rw [h.hTopBytes, hUn]; exact lockWord_casBytesMatch .unlocked
  have hdec : decodeValV2 profileV2TargetEndian wordTy topMsg.bytes =
      .ok (some LockWord.unlocked.val) := by
    rw [h.hTopBytes, hUn]; exact lockWord_decode .unlocked
  rw [hlast] at hcasEq
  dsimp only at hcasEq
  rw [hle, hmatch] at hcasEq
  dsimp only at hcasEq
  rw [hlt, hdisj] at hcasEq
  let moCurRead := moViewJoin th.moCur topMsg.relMoView
  let hbCurRead := hbJoin th.hbClocks.hbCur topMsg.relHbClock
  let moCur' := moViewSet moCurRead futexAddr toTs
  let newMsg : AtomicMsgInterval :=
    { fromTs := topMsg.toTs, toTs := toTs,
      bytes := LockWord.locked.bytes,
      relMoView := moViewJoin topMsg.relMoView th.moRel,
      relHbClock := hbJoin topMsg.relHbClock th.hbClocks.hbFenceRel,
      sRel := moViewJoin topMsg.sRel th.sHbRel }
  let app := appendAtomicMsg 2 0 4 newMsg s.mem ex2w pool
  let thPost : ConcThreadState :=
    { th with
      moCur := moCur'
      moAcq := moViewJoin th.moAcq topMsg.relMoView
      sHbCur := moViewJoin th.sHbCur topMsg.sRel
      sHbAcq := moViewJoin th.sHbAcq topMsg.sRel
      hbClocks := { th.hbClocks with
        hbCur := hbCurRead
        hbFenceAcq := hbJoin th.hbClocks.hbFenceAcq topMsg.relHbClock }
      scMixed := true }
  have hcasOk : applyAtomicCasGated false tid .acquire .relaxed 2 0 4
      initMsgs.length toTs false
      (casBytesMatch wordTy LockWord.unlocked.val) LockWord.locked.bytes s th =
      some (.ok (true, topMsg.bytes, app.1, setExtra s.concExtras app.2,
        thPost, s.sGlobalSc)) := by
    rw [hcasEq]
    dsimp only [Bool.not_true, Bool.false_or, commitAtomicRmwMsg,
      AtomicOrdering.beq, app, newMsg, thPost, moCur', moCurRead, hbCurRead]
    cases th.scMixed with
    | true => rfl
    | false => rfl
  let locs2 : List LocalSlot :=
    [.immediate (some .unit), .immediate (some (ptrTo 2)),
     .immediate (some (ptrTo 1)), .immediate (some (.optionVal none)),
     .immediate (some (.adtVal 0 (.tuple [LockWord.unlocked.val]))),
     .immediate o5, .immediate o6, .immediate o7, .immediate o8,
     .immediate o9, .immediate o10, .immediate o11]
  have hwr := writeCallResultV2_local_imm_at (body := futexBody)
    (frame := f) (mem := app.1) (locals1 := f.locals) (locals2 := locs2)
    (dstId := 4) (dstTy := resultWordTy) (dstOpt := o4)
    (val := .adtVal 0 (.tuple [LockWord.unlocked.val])) (bbNext := 1)
    rfl rfl (lockWord_checkOk .unlocked)
    (by rw [hlocs]; rfl) (by rw [hlocs]; rfl)
  have htry : tryConcStepV2 futexProg s ⟨tid, act⟩ = some (.step
      { s with
        mem := app.1
        concExtras := syncExtrasWithMem app.1 (setExtra s.concExtras app.2)
        threads := listSet s.threads tid (tickThreadHb
          { thPost with
            frames := { f with blockIdx := 1, stmtIdx := 0, locals := locs2 } ::
              th.frames.drop 1 })
        sGlobalSc := s.sGlobalSc }) := by
    rw [try_atomic_at hth hst hfr (by rw [hdef]; rfl) hbb hidx rfl rfl]
    rw [atomic_cas_ok_at (dst := ⟨4, []⟩) (target := some 1) (lo := .bot)
      hargs rfl rfl rfl rfl href rfl rfl rfl hcasOk hdec,
      haccs, finishAtomicConcStepV2_empty_accs_at hwr]
  let f' : FrameState := { f with blockIdx := 1, stmtIdx := 0, locals := locs2 }
  have hTh' : ThreadInv tid .at1_0_ok
      (tickThreadHb { thPost with frames := f' :: th.frames.drop 1 }) := by
    dsimp only [thPost]; rw [hfr]
    exact ⟨htid, hsf, hmr, hst, f', rfl, hdef, rfl, rfl, hsys,
      ⟨⟨some (.adtVal 0 (.tuple [LockWord.unlocked.val])), o5, o6, o7, o8,
        o9, o10, o11, rfl⟩, rfl⟩⟩
  let ⟨a1', a2', e1', e2', t0', t1', ph', initMsgs', topMsg', topWord',
    h'⟩ := inv_of_try_step h htry
  exact ⟨act, _, a1', a2', e1', e2', t0', t1', ph', initMsgs', topMsg',
    topWord', htry, h', post_phase_self h' hth rfl hTh'⟩

/-- Single progress step for the active thread `o` covering a waiting thread
`w`: either wakes `w` directly (at `.at10`), or strictly reduces
`holderProgressRank (ph o)` while keeping `w` waiting and covered. -/
theorem holder_wake_step {s : ConcurrentState} {a1 a2 : Allocation}
    {e1 e2 : AllocConcExtra} {t0 t1 : ConcThreadState}
    {ph : ThreadId → ThreadPhase} {initMsgs : List AtomicMsgInterval}
    {topMsg : AtomicMsgInterval} {topWord : LockWord} {w o : ThreadId}
    (h : FutexStateInv s a1 a2 e1 e2 t0 t1 ph initMsgs topMsg topWord)
    (hw : w < 2) (hPhW : ph w = .waiting) (ho : o < 2) (hne : o ≠ w)
    (hCov : ((ph o).isHolder = true ∧ topWord = .contended) ∨
      ph o = .at9 .contended ∨ ph o = .at10) :
    (∃ act s', tryConcStepV2 futexProg s ⟨o, act⟩ = some (.step s') ∧
      ¬ IsFutexWaiting s' w) ∨
    (∃ act s' a1' a2' e1' e2' t0' t1' ph' initMsgs' topMsg' topWord',
      tryConcStepV2 futexProg s ⟨o, act⟩ = some (.step s') ∧
      FutexStateInv s' a1' a2' e1' e2' t0' t1' ph' initMsgs' topMsg'
        topWord' ∧
      ph' w = .waiting ∧
      (((ph' o).isHolder = true ∧ topWord' = .contended) ∨
        ph' o = .at9 .contended ∨ ph' o = .at10) ∧
      holderProgressRank (ph' o) < holderProgressRank (ph o)) := by
  let ⟨th, hth⟩ := inv_thread_exists h ho
  cases hCov with
  | inr hwk =>
    cases hwk with
    | inl h9 =>
      let ⟨s', a1', a2', e1', e2', t0', t1', ph', initMsgs', topMsg',
        topWord', htry, h', hself, hoth, _⟩ := prog_at9 h hth h9
      refine Or.inr ⟨.stepNormal, s', a1', a2', e1', e2', t0', t1', ph',
        initMsgs', topMsg', topWord', htry, h', ?_, Or.inr (Or.inr hself), ?_⟩
      · rw [hoth w hw hne.symm]; exact hPhW
      · rw [hself, h9]; decide
    | inr h10 =>
      let ⟨s', _, _, _, _, _, _, _, _, _, _, htry, _, _, hnowait, _⟩ :=
        prog_at10 h hth h10
      exact Or.inl ⟨.stepNormal, s', htry, hnowait w hw⟩
  | inl hhd =>
    let ⟨hHold, hCont⟩ := hhd
    cases hPh : ph o with
    | at1_0_ok =>
      let ⟨s', a1', a2', e1', e2', t0', t1', ph', initMsgs', topMsg',
        topWord', htry, h', hself, hoth, htw⟩ :=
        prog_at1_0 (isOk := true) (ew := .unlocked) h hth hPh
      refine Or.inr ⟨.stepNormal, s', a1', a2', e1', e2', t0', t1', ph',
        initMsgs', topMsg', topWord', htry, h', ?_,
        Or.inl ⟨by rw [hself]; rfl, htw.trans hCont⟩, ?_⟩
      · rw [hoth w hw hne.symm]; exact hPhW
      · rw [hself]; decide
    | at1_1_ok =>
      let ⟨s', a1', a2', e1', e2', t0', t1', ph', initMsgs', topMsg',
        topWord', htry, h', hself, hoth, htw⟩ :=
        prog_at1_1 (isOk := true) h hth hPh
      refine Or.inr ⟨.stepNormal, s', a1', a2', e1', e2', t0', t1', ph',
        initMsgs', topMsg', topWord', htry, h', ?_,
        Or.inl ⟨by rw [hself]; rfl, htw.trans hCont⟩, ?_⟩
      · rw [hoth w hw hne.symm]; exact hPhW
      · rw [hself]; decide
    | at5 w5 =>
      cases w5 with
      | locked | contended => rw [hPh] at hHold; nomatch hHold
      | unlocked =>
        let ⟨s', a1', a2', e1', e2', t0', t1', ph', initMsgs', topMsg',
          topWord', htry, h', hself, hoth, htw⟩ := prog_at5 h hth hPh
        refine Or.inr ⟨.stepNormal, s', a1', a2', e1', e2', t0', t1', ph',
          initMsgs', topMsg', topWord', htry, h', ?_,
          Or.inl ⟨by rw [hself]; rfl, htw.trans hCont⟩, ?_⟩
        · rw [hoth w hw hne.symm]; exact hPhW
        · rw [hself]; decide
    | at7 =>
      let ⟨s', a1', a2', e1', e2', t0', t1', ph', initMsgs', topMsg',
        topWord', htry, h', hself, hoth, htw⟩ := prog_at7 h hth hPh
      refine Or.inr ⟨.stepNormal, s', a1', a2', e1', e2', t0', t1', ph',
        initMsgs', topMsg', topWord', htry, h', ?_,
        Or.inl ⟨by rw [hself]; rfl, htw.trans hCont⟩, ?_⟩
      · rw [hoth w hw hne.symm]; exact hPhW
      · rw [hself]; decide
    | at8_0 =>
      let ⟨s', a1', a2', e1', e2', t0', t1', ph', initMsgs', topMsg',
        topWord', htry, h', hself, hoth, htw⟩ := prog_at8_0 h hth hPh
      refine Or.inr ⟨.stepNormal, s', a1', a2', e1', e2', t0', t1', ph',
        initMsgs', topMsg', topWord', htry, h', ?_,
        Or.inl ⟨by rw [hself]; rfl, htw.trans hCont⟩, ?_⟩
      · rw [hoth w hw hne.symm]; exact hPhW
      · rw [hself]; decide
    | at8_1 =>
      let ⟨act, s', a1', a2', e1', e2', t0', t1', ph', initMsgs', topMsg',
        topWord', htry, h', hself, hoth, _⟩ := prog_at8_1 h hth hPh
      rw [hCont] at hself
      refine Or.inr ⟨act, s', a1', a2', e1', e2', t0', t1', ph',
        initMsgs', topMsg', topWord', htry, h', ?_, Or.inr (Or.inl hself), ?_⟩
      · rw [hoth w hw hne.symm]; exact hPhW
      · rw [hself]; decide
    | at0 | at1_0_err _ | at1_1_err | at2 | at3 _ | at4 | at6 | waiting
    | at9 _ | at10 | at11 | finished =>
      rw [hPh] at hHold; nomatch hHold

private theorem post_unlocked_of_nonholder {s' : ConcurrentState}
    {a1' a2' : Allocation} {e1' e2' : AllocConcExtra}
    {t0' t1' : ConcThreadState} {ph ph' : ThreadId → ThreadPhase}
    {initMsgs' : List AtomicMsgInterval} {topMsg' : AtomicMsgInterval}
    {topWord' : LockWord} {tid : ThreadId}
    (h' : FutexStateInv s' a1' a2' e1' e2' t0' t1' ph' initMsgs' topMsg'
      topWord')
    (hNoOld : ∀ i, i < 2 → (ph i).isHolder = false)
    (hSelfNH : (ph' tid).isHolder = false)
    (hOth : ∀ i, i < 2 → i ≠ tid → ph' i = ph i) :
    topWord' = .unlocked := by
  refine h'.hTopUnlocked.2 (fun i hi => ?_)
  cases heq : Nat.beq i tid with
  | true =>
    have ei := nat_beq_eq_ _ _ heq
    rw [ei]; exact hSelfNH
  | false =>
    have hne : i ≠ tid := ne_of_beq_false heq
    rw [hOth i hi hne]
    exact hNoOld i hi

/-- Single progress step toward `.finished` for a thread `tid` that either
holds the mutex or sees `topWord = .unlocked`, strictly reducing
`finishRank (ph tid)` while preserving `(ph' tid).isHolder = true` or
`topWord' = .unlocked`. -/
theorem finish_progress_step {s : ConcurrentState} {a1 a2 : Allocation}
    {e1 e2 : AllocConcExtra} {t0 t1 : ConcThreadState}
    {ph : ThreadId → ThreadPhase} {initMsgs : List AtomicMsgInterval}
    {topMsg : AtomicMsgInterval} {topWord : LockWord} {tid : ThreadId}
    (h : FutexStateInv s a1 a2 e1 e2 t0 t1 ph initMsgs topMsg topWord)
    (htid : tid < 2)
    (hOwn : (ph tid).isHolder = true ∨ topWord = .unlocked)
    (hNeFin : ph tid ≠ .finished) :
    ∃ act s' a1' a2' e1' e2' t0' t1' ph' initMsgs' topMsg' topWord',
      tryConcStepV2 futexProg s ⟨tid, act⟩ = some (.step s') ∧
      FutexStateInv s' a1' a2' e1' e2' t0' t1' ph' initMsgs' topMsg'
        topWord' ∧
      ((ph' tid).isHolder = true ∨ topWord' = .unlocked) ∧
      finishRank (ph' tid) < finishRank (ph tid) := by
  let ⟨th, hth⟩ := inv_thread_exists h htid
  cases hOwn with
  | inl hHold =>
    cases hPh : ph tid with
    | at1_0_ok =>
      let ⟨s', a1', a2', e1', e2', t0', t1', ph', initMsgs', topMsg',
        topWord', htry, h', hself, _, _⟩ :=
        prog_at1_0 (isOk := true) (ew := .unlocked) h hth hPh
      exact ⟨.stepNormal, s', a1', a2', e1', e2', t0', t1', ph', initMsgs',
        topMsg', topWord', htry, h', Or.inl (by rw [hself]; rfl),
        by rw [hself]; decide⟩
    | at1_1_ok =>
      let ⟨s', a1', a2', e1', e2', t0', t1', ph', initMsgs', topMsg',
        topWord', htry, h', hself, _, _⟩ :=
        prog_at1_1 (isOk := true) h hth hPh
      exact ⟨.stepNormal, s', a1', a2', e1', e2', t0', t1', ph', initMsgs',
        topMsg', topWord', htry, h', Or.inl (by rw [hself]; rfl),
        by rw [hself]; decide⟩
    | at5 w5 =>
      cases w5 with
      | locked | contended => rw [hPh] at hHold; nomatch hHold
      | unlocked =>
        let ⟨s', a1', a2', e1', e2', t0', t1', ph', initMsgs', topMsg',
          topWord', htry, h', hself, _, _⟩ := prog_at5 h hth hPh
        exact ⟨.stepNormal, s', a1', a2', e1', e2', t0', t1', ph', initMsgs',
          topMsg', topWord', htry, h', Or.inl (by rw [hself]; rfl),
          by rw [hself]; decide⟩
    | at7 =>
      let ⟨s', a1', a2', e1', e2', t0', t1', ph', initMsgs', topMsg',
        topWord', htry, h', hself, _, _⟩ := prog_at7 h hth hPh
      exact ⟨.stepNormal, s', a1', a2', e1', e2', t0', t1', ph', initMsgs',
        topMsg', topWord', htry, h', Or.inl (by rw [hself]; rfl),
        by rw [hself]; decide⟩
    | at8_0 =>
      let ⟨s', a1', a2', e1', e2', t0', t1', ph', initMsgs', topMsg',
        topWord', htry, h', hself, _, _⟩ := prog_at8_0 h hth hPh
      exact ⟨.stepNormal, s', a1', a2', e1', e2', t0', t1', ph', initMsgs',
        topMsg', topWord', htry, h', Or.inl (by rw [hself]; rfl),
        by rw [hself]; decide⟩
    | at8_1 =>
      let ⟨act, s', a1', a2', e1', e2', t0', t1', ph', initMsgs', topMsg',
        topWord', htry, h', hself, _, hUn'⟩ := prog_at8_1 h hth hPh
      exact ⟨act, s', a1', a2', e1', e2', t0', t1', ph', initMsgs', topMsg',
        topWord', htry, h', Or.inr hUn',
        by rw [hself]; dsimp only [finishRank]; decide⟩
    | at0 | at1_0_err _ | at1_1_err | at2 | at3 _ | at4 | at6 | waiting
    | at9 _ | at10 | at11 | finished =>
      rw [hPh] at hHold; nomatch hHold
  | inr hUn =>
    have hNoOld := h.hTopUnlocked.1 hUn
    cases hPh : ph tid with
    | finished => exact False.elim (hNeFin hPh)
    | at1_0_ok | at1_1_ok | at7 | at8_0 | at8_1 =>
      have hf := hNoOld tid htid; rw [hPh] at hf; nomatch hf
    | at0 =>
      let ⟨act, s', a1', a2', e1', e2', t0', t1', ph', initMsgs', topMsg',
        topWord', htry, h', hself⟩ := prog_at0_unlocked h hth hPh hUn
      exact ⟨act, s', a1', a2', e1', e2', t0', t1', ph', initMsgs', topMsg',
        topWord', htry, h', Or.inl (by rw [hself]; rfl),
        by rw [hself]; decide⟩
    | at1_0_err w =>
      let ⟨s', a1', a2', e1', e2', t0', t1', ph', initMsgs', topMsg',
        topWord', htry, h', hself, _, htw⟩ :=
        prog_at1_0 (isOk := false) (ew := w) h hth hPh
      exact ⟨.stepNormal, s', a1', a2', e1', e2', t0', t1', ph', initMsgs',
        topMsg', topWord', htry, h', Or.inr (htw.trans hUn),
        by rw [hself]; dsimp only [finishRank]; decide⟩
    | at1_1_err =>
      let ⟨s', a1', a2', e1', e2', t0', t1', ph', initMsgs', topMsg',
        topWord', htry, h', hself, _, htw⟩ :=
        prog_at1_1 (isOk := false) h hth hPh
      exact ⟨.stepNormal, s', a1', a2', e1', e2', t0', t1', ph', initMsgs',
        topMsg', topWord', htry, h', Or.inr (htw.trans hUn),
        by rw [hself]; decide⟩
    | at2 =>
      let ⟨act, s', a1', a2', e1', e2', t0', t1', ph', initMsgs', topMsg',
        topWord', htry, h', hself, hoth⟩ := prog_at2_top h hth hPh
      rw [hUn] at hself
      have hUn' := post_unlocked_of_nonholder h' hNoOld
        (by rw [hself]; rfl) hoth
      exact ⟨act, s', a1', a2', e1', e2', t0', t1', ph', initMsgs', topMsg',
        topWord', htry, h', Or.inr hUn', by rw [hself]; decide⟩
    | at3 w =>
      let ⟨s', a1', a2', e1', e2', t0', t1', ph', initMsgs', topMsg',
        topWord', htry, h', hself, _, htw⟩ := prog_at3 h hth hPh
      refine ⟨.stepNormal, s', a1', a2', e1', e2', t0', t1', ph', initMsgs',
        topMsg', topWord', htry, h', Or.inr (htw.trans hUn), ?_⟩
      cases w with
      | unlocked => rw [hself]; decide
      | locked => rw [hself]; decide
      | contended => rw [hself]; decide
    | at4 =>
      let ⟨act, s', a1', a2', e1', e2', t0', t1', ph', initMsgs', topMsg',
        topWord', htry, h', hself⟩ := prog_at4_unlocked h hth hPh hUn
      exact ⟨act, s', a1', a2', e1', e2', t0', t1', ph', initMsgs', topMsg',
        topWord', htry, h', Or.inl (by rw [hself]; rfl),
        by rw [hself]; decide⟩
    | at5 w =>
      cases w with
      | unlocked =>
        have hf := hNoOld tid htid; rw [hPh] at hf; nomatch hf
      | locked =>
        let ⟨s', a1', a2', e1', e2', t0', t1', ph', initMsgs', topMsg',
          topWord', htry, h', hself, _, htw⟩ := prog_at5 h hth hPh
        exact ⟨.stepNormal, s', a1', a2', e1', e2', t0', t1', ph', initMsgs',
          topMsg', topWord', htry, h', Or.inr (htw.trans hUn),
          by rw [hself]; decide⟩
      | contended =>
        let ⟨s', a1', a2', e1', e2', t0', t1', ph', initMsgs', topMsg',
          topWord', htry, h', hself, _, htw⟩ := prog_at5 h hth hPh
        exact ⟨.stepNormal, s', a1', a2', e1', e2', t0', t1', ph', initMsgs',
          topMsg', topWord', htry, h', Or.inr (htw.trans hUn),
          by rw [hself]; decide⟩
    | at6 =>
      let ⟨act, s', a1', a2', e1', e2', t0', t1', ph', initMsgs', topMsg',
        topWord', htry, h', hself, hoth⟩ := prog_at6_unlocked h hth hPh hUn
      have hUn' := post_unlocked_of_nonholder h' hNoOld
        (by rw [hself]; rfl) hoth
      exact ⟨act, s', a1', a2', e1', e2', t0', t1', ph', initMsgs', topMsg',
        topWord', htry, h', Or.inr hUn', by rw [hself]; decide⟩
    | waiting =>
      let ⟨s', a1', a2', e1', e2', t0', t1', ph', initMsgs', topMsg',
        topWord', htry, h', hself, _, htw⟩ := prog_waiting h hth hPh
      exact ⟨.stepNormal, s', a1', a2', e1', e2', t0', t1', ph', initMsgs',
        topMsg', topWord', htry, h', Or.inr (htw.trans hUn),
        by rw [hself]; decide⟩
    | at9 w =>
      let ⟨s', a1', a2', e1', e2', t0', t1', ph', initMsgs', topMsg',
        topWord', htry, h', hself, _, htw⟩ := prog_at9 h hth hPh
      refine ⟨.stepNormal, s', a1', a2', e1', e2', t0', t1', ph', initMsgs',
        topMsg', topWord', htry, h', Or.inr (htw.trans hUn), ?_⟩
      cases w with
      | unlocked => rw [hself]; decide
      | locked => rw [hself]; decide
      | contended => rw [hself]; decide
    | at10 =>
      let ⟨s', a1', a2', e1', e2', t0', t1', ph', initMsgs', topMsg',
        topWord', htry, h', hself, _, htw⟩ := prog_at10 h hth hPh
      exact ⟨.stepNormal, s', a1', a2', e1', e2', t0', t1', ph', initMsgs',
        topMsg', topWord', htry, h', Or.inr (htw.trans hUn),
        by rw [hself]; decide⟩
    | at11 =>
      let ⟨s', a1', a2', e1', e2', t0', t1', ph', initMsgs', topMsg',
        topWord', htry, h', hself, _, htw⟩ := prog_at11 h hth hPh
      exact ⟨.stepNormal, s', a1', a2', e1', e2', t0', t1', ph', initMsgs',
        topMsg', topWord', htry, h', Or.inr (htw.trans hUn),
        by rw [hself]; decide⟩

end Anneal.WeakMem.FutexMutexAllInterleavings

end
