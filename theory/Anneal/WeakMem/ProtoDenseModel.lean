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
public import Anneal.Core.ResPCM
public import Anneal.WeakMem.ViewModel
public import Anneal.WeakMem.VProp
public import Anneal.WeakMem.FenceModalities
public import Anneal.WeakMem.Protocols

public section

namespace Anneal.WeakMem

open Anneal.Core

/-!
# Standalone `DenseTime` `ORC11` + `MemoryCellClocks` + `FutexSlot` Prototype
(`Anneal.WeakMem.ProtoDenseModel`)

Zero-TCB Pass-1-portable (`0` `Trusted.*` imports, `0` `sorry`, `0` banned
tactics, `0` `._unsafe_rec`) prototype exercising the operational weak-memory
model and instantiating `ClockViewModel`:

1. **`DenseTime` (`PosDyadic` + `DenseTime`):** Quotient-free dense binary
   timestamps with total strict order `DenseLt`, `stepRight`
   (`a < stepRight a`), and `between` (`a < b → a < between a b < b`).
2. **`MoView` & Lockstep `(MoView × HbClock)` `ClockViewModel`:** Instantiates
   `ClockViewModel MoView` and
   `orc11ViewModel : ClockViewModel (MoView × HbClock)`.
3. **`ORC11` + `MemoryCellClocks` + `moHighWater` + `FutexSlot` Machine:**
   - Interior `mo` insertion `(fromTs, toTs]` (`2+2W-RMW` witness);
   - All-location `fence(Release)` `moRel` snapshot
     (`fence(Release)` + `store(Relaxed)`);
   - `P0982R1` multi-RMW release sequences (`Arc::drop` chain witness);
   - Symmetric `MemoryCellClocks` (`naWrite`, `naRead`, `atomicRd`, `atomicWr`)
     and monotone `moHighWater` re-seeding (`stepRight hw`);
   - Per-futex `FutexSlot` lockstep `(MoView, HbClock)` transfer + demonic
     spurious wakeup witness.
-/

/-! ## 1. Countable Dense Timestamps (`PosDyadic` / `DenseTime`) -/

/-- Binary-tree positive dyadic timestamps (`left < mid < right`,
quotient-free). -/
inductive PosDyadic where
  | mid
  | left (p : PosDyadic)
  | right (p : PosDyadic)

/-- Modification-order timestamp (`bot < pos p`). -/
inductive DenseTime where
  | bot
  | pos (p : PosDyadic)

@[expose] noncomputable def posDyadicBeq : PosDyadic → PosDyadic → Bool
  | .mid, .mid => true
  | .left a, .left b => posDyadicBeq a b
  | .right a, .right b => posDyadicBeq a b
  | _, _ => false

@[expose] noncomputable def denseBeq : DenseTime → DenseTime → Bool
  | .bot, .bot => true
  | .pos a, .pos b => posDyadicBeq a b
  | _, _ => false

@[expose] noncomputable def posDyadicLt : PosDyadic → PosDyadic → Bool
  | .left _, .mid => true
  | .left _, .right _ => true
  | .mid, .right _ => true
  | .left a, .left b => posDyadicLt a b
  | .right a, .right b => posDyadicLt a b
  | _, _ => false

@[expose] noncomputable def denseLt : DenseTime → DenseTime → Bool
  | .bot, .pos _ => true
  | .pos a, .pos b => posDyadicLt a b
  | _, _ => false

@[expose] noncomputable def denseLe (a b : DenseTime) : Bool :=
  denseLt a b || denseBeq a b

@[expose] noncomputable def denseMax (a b : DenseTime) : DenseTime :=
  match denseLt a b with
  | true => b
  | false => a

@[expose] def DenseLt (a b : DenseTime) : Prop :=
  denseLt a b = true

@[expose] def DenseLe (a b : DenseTime) : Prop :=
  denseLe a b = true

@[expose] def stepRight : DenseTime → DenseTime
  | .bot => .pos .mid
  | .pos p => .pos (.right p)

@[expose] noncomputable def betweenPos : PosDyadic → PosDyadic → PosDyadic
  | .left a, .left b => .left (betweenPos a b)
  | .right a, .right b => .right (betweenPos a b)
  | .left a, .mid => .left (.right a)
  | .mid, .right b => .right (.left b)
  | .left _, .right _ => .mid
  | _, _ => .mid

@[expose] noncomputable def between (a b : DenseTime) : DenseTime :=
  match a, b with
  | .bot, .pos p => .pos (.left p)
  | .pos pa, .pos pb => .pos (betweenPos pa pb)
  | _, _ => stepRight a

private theorem posDyadicBeq_refl : ∀ p : PosDyadic, posDyadicBeq p p = true
  | .mid => rfl
  | .left p => posDyadicBeq_refl p
  | .right p => posDyadicBeq_refl p

private theorem posDyadic_eq_of_beq :
    ∀ {a b : PosDyadic}, posDyadicBeq a b = true → a = b
  | .mid, .mid, _ => rfl
  | .left _, .left _, h => congrArg PosDyadic.left (posDyadic_eq_of_beq h)
  | .right _, .right _, h => congrArg PosDyadic.right (posDyadic_eq_of_beq h)
  | .mid, .left _, h | .mid, .right _, h
  | .left _, .mid, h | .left _, .right _, h
  | .right _, .mid, h | .right _, .left _, h => by nomatch h

theorem denseBeq_refl : ∀ a : DenseTime, denseBeq a a = true
  | .bot => rfl
  | .pos p => posDyadicBeq_refl p

theorem dense_eq_of_beq : ∀ {a b : DenseTime}, denseBeq a b = true → a = b
  | .bot, .bot, _ => rfl
  | .pos _, .pos _, h => congrArg DenseTime.pos (posDyadic_eq_of_beq h)
  | .bot, .pos _, h | .pos _, .bot, h => by nomatch h

private theorem posDyadicLt_irrefl : ∀ p : PosDyadic, posDyadicLt p p = false
  | .mid => rfl
  | .left p => posDyadicLt_irrefl p
  | .right p => posDyadicLt_irrefl p

theorem denseLt_irrefl : ∀ a : DenseTime, ¬ DenseLt a a
  | .bot, h => by nomatch h
  | .pos p, h => by
    dsimp only [DenseLt, denseLt] at h
    rw [posDyadicLt_irrefl p] at h
    nomatch h

private theorem posDyadicLt_trans (a b c : PosDyadic)
    (h1 : posDyadicLt a b = true) (h2 : posDyadicLt b c = true) :
    posDyadicLt a c = true := by
  induction a generalizing b c with
  | mid =>
    cases b with
    | mid | left _ => nomatch h1
    | right _ =>
      cases c with
      | mid | left _ => nomatch h2
      | right _ => rfl
  | left a ih =>
    cases b with
    | left b' =>
      cases c with
      | mid | right _ => rfl
      | left c' => exact ih b' c' h1 h2
    | mid | right _ =>
      cases c with
      | left _ | mid => nomatch h2
      | right _ => rfl
  | right a ih =>
    cases b with
    | left _ | mid => nomatch h1
    | right b' =>
      cases c with
      | left _ | mid => nomatch h2
      | right c' => exact ih b' c' h1 h2

theorem denseLt_trans :
    ∀ {a b c : DenseTime}, DenseLt a b → DenseLt b c → DenseLt a c
  | .bot, .pos _, .pos _, _, _ => rfl
  | .pos _, .pos _, .pos _, h1, h2 => posDyadicLt_trans _ _ _ h1 h2
  | .bot, .bot, _, h1, _ => by nomatch h1
  | .pos _, .bot, _, h1, _ => by nomatch h1
  | .bot, .pos _, .bot, _, h2 => by nomatch h2
  | .pos _, .pos _, .bot, _, h2 => by nomatch h2

private theorem posDyadicLt_trichotomy :
    ∀ a b : PosDyadic,
      posDyadicLt a b = true ∨ a = b ∨ posDyadicLt b a = true
  | .mid, .mid => Or.inr (Or.inl rfl)
  | .mid, .left _ => Or.inr (Or.inr rfl)
  | .mid, .right _ => Or.inl rfl
  | .left _, .mid => Or.inl rfl
  | .left _, .right _ => Or.inl rfl
  | .right _, .mid => Or.inr (Or.inr rfl)
  | .right _, .left _ => Or.inr (Or.inr rfl)
  | .left a, .left b =>
    match posDyadicLt_trichotomy a b with
    | Or.inl h => Or.inl h
    | Or.inr (Or.inl he) => Or.inr (Or.inl (congrArg PosDyadic.left he))
    | Or.inr (Or.inr h) => Or.inr (Or.inr h)
  | .right a, .right b =>
    match posDyadicLt_trichotomy a b with
    | Or.inl h => Or.inl h
    | Or.inr (Or.inl he) => Or.inr (Or.inl (congrArg PosDyadic.right he))
    | Or.inr (Or.inr h) => Or.inr (Or.inr h)

theorem denseLt_trichotomy :
    ∀ a b : DenseTime, DenseLt a b ∨ a = b ∨ DenseLt b a
  | .bot, .bot => Or.inr (Or.inl rfl)
  | .bot, .pos _ => Or.inl rfl
  | .pos _, .bot => Or.inr (Or.inr rfl)
  | .pos pa, .pos pb =>
    match posDyadicLt_trichotomy pa pb with
    | Or.inl h => Or.inl h
    | Or.inr (Or.inl he) => Or.inr (Or.inl (congrArg DenseTime.pos he))
    | Or.inr (Or.inr h) => Or.inr (Or.inr h)

private theorem posDyadicLt_right : ∀ p : PosDyadic, posDyadicLt p (.right p) = true
  | .mid => rfl
  | .left _ => rfl
  | .right p => posDyadicLt_right p

private theorem posDyadicLt_left : ∀ p : PosDyadic, posDyadicLt (.left p) p = true
  | .mid => rfl
  | .left p => posDyadicLt_left p
  | .right _ => rfl

theorem denseLt_stepRight : ∀ a : DenseTime, DenseLt a (stepRight a)
  | .bot => rfl
  | .pos p => posDyadicLt_right p

private theorem posDyadicLt_betweenPos :
    ∀ a b : PosDyadic, posDyadicLt a b = true →
      posDyadicLt a (betweenPos a b) = true ∧
      posDyadicLt (betweenPos a b) b = true
  | .left a, .left b, h => posDyadicLt_betweenPos a b h
  | .right a, .right b, h => posDyadicLt_betweenPos a b h
  | .left a, .mid, _ => ⟨posDyadicLt_right a, rfl⟩
  | .mid, .right b, _ => ⟨rfl, posDyadicLt_left b⟩
  | .left _, .right _, _ => ⟨rfl, rfl⟩
  | .mid, .mid, h | .mid, .left _, h
  | .right _, .mid, h | .right _, .left _, h => by nomatch h

theorem denseLt_between :
    ∀ a b : DenseTime, DenseLt a b →
      DenseLt a (between a b) ∧ DenseLt (between a b) b
  | .bot, .pos p, _ => ⟨rfl, posDyadicLt_left p⟩
  | .pos pa, .pos pb, h => posDyadicLt_betweenPos pa pb h
  | .bot, .bot, h | .pos _, .bot, h => by nomatch h

theorem denseLe_refl (a : DenseTime) : DenseLe a a := by
  dsimp only [DenseLe, denseLe]
  rw [denseBeq_refl a]
  cases denseLt a a <;> rfl

theorem denseLe_of_lt {a b : DenseTime} (h : DenseLt a b) : DenseLe a b := by
  dsimp only [DenseLe, denseLe]
  rw [h]
  rfl

theorem denseLe_trans {a b c : DenseTime} (hab : DenseLe a b) (hbc : DenseLe b c) :
    DenseLe a c := by
  dsimp only [DenseLe, denseLe] at hab hbc
  dsimp only [DenseLe, denseLe]
  cases h1 : denseLt a b with
  | true =>
    cases h2 : denseLt b c with
    | true => rw [denseLt_trans h1 h2]; rfl
    | false =>
      rw [h2] at hbc
      change denseBeq b c = true at hbc
      have heq := dense_eq_of_beq hbc
      subst heq
      rw [h1]; rfl
  | false =>
    rw [h1] at hab
    change denseBeq a b = true at hab
    have heq := dense_eq_of_beq hab
    subst heq
    exact hbc

theorem denseLe_max_left (a b : DenseTime) : DenseLe a (denseMax a b) := by
  dsimp only [denseMax]
  cases h : denseLt a b with
  | true => exact denseLe_of_lt h
  | false => exact denseLe_refl a

theorem denseLe_max_right (a b : DenseTime) : DenseLe b (denseMax a b) := by
  dsimp only [denseMax]
  cases h : denseLt a b with
  | true => exact denseLe_refl b
  | false =>
    cases denseLt_trichotomy a b with
    | inl hlt => rw [hlt] at h; nomatch h
    | inr hrest =>
      cases hrest with
      | inl heq => subst heq; exact denseLe_refl a
      | inr hgt => exact denseLe_of_lt hgt

theorem denseLe_max_lub {a b c : DenseTime}
    (ha : DenseLe a c) (hb : DenseLe b c) : DenseLe (denseMax a b) c := by
  dsimp only [denseMax]
  cases denseLt a b with
  | true => exact hb
  | false => exact ha

/-! ## 2. Per-Location Coherence Views (`MoView`) & `ClockViewModel` -/

/-- Per-location modification-order coherence view (`List (Nat × DenseTime)`),
defaulting absent locations to `.bot`. -/
abbrev MoView : Type := List (Nat × DenseTime)

@[expose] noncomputable def moViewGet (v : MoView) (loc : Nat) : DenseTime :=
  match v with
  | [] => .bot
  | (k, ts) :: rest =>
    match Nat.beq k loc with
    | true => denseMax ts (moViewGet rest loc)
    | false => moViewGet rest loc

@[expose] noncomputable def moViewSet (v : MoView) (loc : Nat)
    (ts : DenseTime) : MoView :=
  (loc, ts) :: v

@[expose] noncomputable def moViewJoin (a b : MoView) : MoView :=
  a ++ b

@[expose] def MoViewLe (a b : MoView) : Prop :=
  ∀ loc : Nat, DenseLe (moViewGet a loc) (moViewGet b loc)

private theorem moViewGet_append (a b : MoView) (loc : Nat) :
    moViewGet (a ++ b) loc = denseMax (moViewGet a loc) (moViewGet b loc) := by
  induction a with
  | nil =>
    change moViewGet b loc = denseMax .bot (moViewGet b loc)
    dsimp only [denseMax]
    cases h : moViewGet b loc with
    | bot => rfl
    | pos _ => rfl
  | cons hd tl ih =>
    cases hd with
    | mk k ts =>
      dsimp only [List.cons_append, moViewGet]
      cases Nat.beq k loc with
      | false => exact ih
      | true =>
        rw [ih]
        dsimp only [denseMax]
        cases h1 : denseLt (moViewGet tl loc) (moViewGet b loc) with
        | true =>
          cases h2 : denseLt ts (moViewGet b loc) with
          | true =>
            cases denseLt ts (moViewGet tl loc) with
            | true => dsimp only; rw [h1]
            | false => dsimp only; rw [h2]
          | false =>
            cases h3' : denseLt ts (moViewGet tl loc) with
            | true =>
              have hlt := denseLt_trans h3' h1
              rw [hlt] at h2
              nomatch h2
            | false => dsimp only; rw [h2]
        | false =>
          cases h2 : denseLt ts (moViewGet tl loc) with
          | true => dsimp only; rw [h1]
          | false =>
            cases denseLt_trichotomy (moViewGet tl loc) (moViewGet b loc) with
            | inl hlt => rw [hlt] at h1; nomatch h1
            | inr hrest =>
              cases hrest with
              | inl heq => rw [← heq, h2]
              | inr hgt =>
                cases h3 : denseLt ts (moViewGet b loc) with
                | true =>
                  have hlt := denseLt_trans h3 hgt
                  rw [hlt] at h2
                  nomatch h2
                | false => rfl

/-- `ClockViewModel` instance for `DenseTime` per-location `MoView`. -/
@[expose] noncomputable def moViewModel : ClockViewModel MoView where
  le := MoViewLe
  bot := []
  join := moViewJoin
  le_refl a _ := denseLe_refl _
  le_trans hab hbc loc := denseLe_trans (hab loc) (hbc loc)
  bot_le v loc := by
    change DenseLe .bot (moViewGet v loc)
    cases moViewGet v loc with
    | bot => exact denseLe_refl .bot
    | pos _ => exact denseLe_of_lt rfl
  le_join_left a b loc := by
    dsimp only [moViewJoin]
    rw [moViewGet_append]
    exact denseLe_max_left _ _
  le_join_right a b loc := by
    dsimp only [moViewJoin]
    rw [moViewGet_append]
    exact denseLe_max_right _ _
  join_lub ha hb loc := by
    dsimp only [moViewJoin]
    rw [moViewGet_append]
    exact denseLe_max_lub (ha loc) (hb loc)

/-- Lockstep `(MoView × HbClock)` `ClockViewModel` matching Ring-0 `ORC11`. -/
@[expose] noncomputable def orc11ViewModel :
    ClockViewModel (MoView × VClock) :=
  prodViewModel moViewModel vclockViewModel

/-! ## 3. `ORC11` + `MemoryCellClocks` + `moHighWater` + `FutexSlot` Machine -/

inductive MemOrdering where
  | rlx | acq | rel | acqRel | sc

@[expose] def MemOrdering.readsAcq : MemOrdering → Bool
  | .acq | .acqRel | .sc => true
  | _ => false

@[expose] def MemOrdering.writesRel : MemOrdering → Bool
  | .rel | .acqRel | .sc => true
  | _ => false

/-- Modification-order interval message `(fromTs, toTs]`. -/
structure AtomicMsgInterval where
  fromTs : DenseTime
  toTs : DenseTime
  val : Nat
  relMo : MoView
  relHb : VClock

/-- Symmetric per-cell non-atomic & atomic happens-before race clocks. -/
structure MemoryCellClocks where
  naWrTid : Nat := 0
  naWrTs : Nat := 0
  naRd : VClock := []
  atomicRd : VClock := []
  atomicWr : VClock := []

/-- Unified memory cell: active atomic pool + latest physical value +
symmetric race clocks + monotone `moHighWater` (preserved across NA writes). -/
structure MemCell where
  msgs : List AtomicMsgInterval
  latestVal : Nat := 0
  clocks : MemoryCellClocks := ⟨0, 0, [], [], []⟩
  moHighWater : DenseTime := .bot

/-- Per-futex kernel synchronization slot (`(MoView, HbClock)` + queues). -/
structure FutexSlot where
  moView : MoView := []
  hbClock : VClock := []
  waiters : List Nat := []
  woken : List Nat := []

/-- Per-thread view triple (`moCur, moAcq, moRel` paired with
`hbCur, hbAcq, hbRel`). -/
structure ProtoThread where
  moCur : MoView := []
  moAcq : MoView := []
  moRel : MoView := []
  hbCur : VClock := []
  hbAcq : VClock := []
  hbRel : VClock := []

structure ProtoState where
  threads : List ProtoThread
  cells : List MemCell
  futexes : List (Nat × FutexSlot) := []
  globalFutexSc : MoView × VClock := ([], [])

inductive ProtoFault where
  | badIdx
  | dataRace
  | invalidOrdering
  | coherenceErr
  | protocolErr

inductive ProtoOut where
  | ok (st : ProtoState) (ret : Nat)
  | fault (k : ProtoFault)

@[expose] noncomputable def getThread? : List ProtoThread → Nat → Option ProtoThread
  | [], _ => none
  | t :: _, 0 => some t
  | _ :: ts, n + 1 => getThread? ts n

@[expose] noncomputable def setThread : List ProtoThread → Nat → ProtoThread → List ProtoThread
  | [], _, _ => []
  | _ :: ts, 0, t => t :: ts
  | hd :: ts, n + 1, t => hd :: setThread ts n t

@[expose] noncomputable def getCell? : List MemCell → Nat → Option MemCell
  | [], _ => none
  | c :: _, 0 => some c
  | _ :: cs, n + 1 => getCell? cs n

@[expose] noncomputable def setCell : List MemCell → Nat → MemCell → List MemCell
  | [], _, _ => []
  | _ :: cs, 0, c => c :: cs
  | hd :: cs, n + 1, c => hd :: setCell cs n c

@[expose] noncomputable def getFutex : List (Nat × FutexSlot) → Nat → FutexSlot
  | [], _ => ⟨[], [], [], []⟩
  | (k, s) :: rest, loc => if Nat.beq k loc then s else getFutex rest loc

@[expose] noncomputable def setFutex : List (Nat × FutexSlot) → Nat → FutexSlot → List (Nat × FutexSlot)
  | [], loc, s => [(loc, s)]
  | (k, old) :: rest, loc, s =>
    if Nat.beq k loc then (loc, s) :: rest else (k, old) :: setFutex rest loc s

@[expose] noncomputable def vclockLeBoolAux : List Nat → List Nat → Bool
  | [], _ => true
  | x :: xt, [] => Nat.ble x 0 && vclockLeBoolAux xt []
  | x :: xt, y :: yt => Nat.ble x y && vclockLeBoolAux xt yt

@[expose] noncomputable def vclockLeBool (a b : VClock) : Bool :=
  vclockLeBoolAux a b

@[expose] noncomputable def vclockLeExceptAux : List Nat → List Nat → Nat → Nat → Bool
  | [], _, _, _ => true
  | x :: xt, [], i, tid =>
    (Nat.beq i tid || Nat.ble x 0) && vclockLeExceptAux xt [] (i + 1) tid
  | x :: xt, y :: yt, i, tid =>
    (Nat.beq i tid || Nat.ble x y) && vclockLeExceptAux xt yt (i + 1) tid

@[expose] noncomputable def vclockLeExcept (a b : VClock) (tid : Nat) : Bool :=
  vclockLeExceptAux a b 0 tid

@[expose] noncomputable def bumpHb (hb : VClock) (tid : Nat) : VClock × Nat :=
  let next := vclockGet hb tid + 1
  (vclockSet hb tid next, next)

/-- Interval disjointness: `(f₁, t₁]` and `(f₂, t₂]` are disjoint iff `t₁ ≤ f₂`
or `t₂ ≤ f₁`. -/
@[expose] noncomputable def intervalDisjoint (f₁ t₁ f₂ t₂ : DenseTime) : Bool :=
  denseLe t₁ f₂ || denseLe t₂ f₁

@[expose] noncomputable def intervalDisjointAll (f t : DenseTime) :
    List AtomicMsgInterval → Bool
  | [] => true
  | m :: ms => intervalDisjoint f t m.fromTs m.toTs && intervalDisjointAll f t ms

@[expose] noncomputable def maxMsgToTs : List AtomicMsgInterval → DenseTime
  | [] => .bot
  | m :: ms => denseMax m.toTs (maxMsgToTs ms)

/-- Monotone `moHighWater` re-seeding when a cell's `atomicPool` was cleared
by an earlier non-atomic write: inserts `(hw, stepRight hw]` with
`latestVal`. -/
@[expose] noncomputable def reseedCell (c : MemCell) : MemCell :=
  match c.msgs with
  | _ :: _ => c
  | [] =>
    let seedTo := stepRight c.moHighWater
    let baseMsg : AtomicMsgInterval :=
      { fromTs := c.moHighWater, toTs := seedTo, val := c.latestVal, relMo := [], relHb := [] }
    { c with msgs := [baseMsg], moHighWater := seedTo }

/-- Symmetric non-atomic read: checks `naWr ≤ hbCur` AND `atomicWr ≤ hbCur`. -/
@[expose] noncomputable def protoNaRead (st : ProtoState) (tid loc : Nat) :
    ProtoOut :=
  match getThread? st.threads tid, getCell? st.cells loc with
  | some tv, some cell =>
    if Nat.ble cell.clocks.naWrTs (vclockGet tv.hbCur cell.clocks.naWrTid) &&
       vclockLeBool cell.clocks.atomicWr tv.hbCur then
      let (hb', myTs) := bumpHb tv.hbCur tid
      let tv' := { tv with hbCur := hb', hbAcq := vclockSet tv.hbAcq tid myTs }
      let cl' := { cell.clocks with naRd := vclockSet cell.clocks.naRd tid myTs }
      .ok { st with
        threads := setThread st.threads tid tv'
        cells := setCell st.cells loc { cell with clocks := cl' } } cell.latestVal
    else
      .fault .dataRace
  | _, _ => .fault .badIdx

/-- Symmetric non-atomic write: checks `naWr`, `naRd`, `atomicWr`, AND
`atomicRd ≤ hbCur`; clears `msgs`, `atomicRd`, `atomicWr` while preserving
`moHighWater`. -/
@[expose] noncomputable def protoNaWrite (st : ProtoState) (tid loc newVal : Nat) :
    ProtoOut :=
  match getThread? st.threads tid, getCell? st.cells loc with
  | some tv, some cell =>
    if Nat.ble cell.clocks.naWrTs (vclockGet tv.hbCur cell.clocks.naWrTid) &&
       vclockLeExcept cell.clocks.naRd tv.hbCur tid &&
       vclockLeBool cell.clocks.atomicWr tv.hbCur &&
       vclockLeBool cell.clocks.atomicRd tv.hbCur then
      let (hb', myTs) := bumpHb tv.hbCur tid
      let tv' := { tv with hbCur := hb', hbAcq := vclockSet tv.hbAcq tid myTs }
      let cl' : MemoryCellClocks :=
        { naWrTid := tid, naWrTs := myTs, naRd := [], atomicRd := [], atomicWr := [] }
      let cell' : MemCell :=
        { msgs := [], latestVal := newVal, clocks := cl', moHighWater := cell.moHighWater }
      .ok { st with
        threads := setThread st.threads tid tv'
        cells := setCell st.cells loc cell' } 0
    else
      .fault .dataRace
  | _, _ => .fault .badIdx

/-- Atomic load from message `msgIdx` (after `reseedCell`): checks
`naWr ≤ hbCur`, enforces `moCur[loc] ≤ msg.toTs`, and updates `moAcq`/`hbAcq`
(and `moCur`/`hbCur` if `Acquire`). -/
@[expose] noncomputable def protoAtomicLoadAt (st : ProtoState)
    (tid loc msgIdx : Nat) (ord : MemOrdering) : ProtoOut :=
  match ord with
  | .rel | .acqRel => .fault .invalidOrdering
  | _ =>
    match getThread? st.threads tid, getCell? st.cells loc with
    | some tv, some rawCell =>
      let cell := reseedCell rawCell
      if !Nat.ble cell.clocks.naWrTs (vclockGet tv.hbCur cell.clocks.naWrTid) then
        .fault .dataRace
      else
        match cell.msgs[msgIdx]? with
        | none => .fault .badIdx
        | some msg =>
          if !denseLe (moViewGet tv.moCur loc) msg.toTs then
            .fault .coherenceErr
          else
            let (hb0, myTs) := bumpHb tv.hbCur tid
            let moCur0 := moViewSet tv.moCur loc msg.toTs
            let moAcq0 := moViewJoin tv.moAcq msg.relMo
            let hbAcq0 := vclockJoin (vclockSet tv.hbAcq tid myTs) msg.relHb
            let moCur1 := if ord.readsAcq then moViewJoin moCur0 msg.relMo else moCur0
            let hbCur1 := if ord.readsAcq then vclockJoin hb0 msg.relHb else hb0
            let cl' := { cell.clocks with atomicRd := vclockSet cell.clocks.atomicRd tid myTs }
            let tv' := { tv with moCur := moCur1, moAcq := moAcq0, hbCur := hbCur1, hbAcq := hbAcq0 }
            .ok { st with
              threads := setThread st.threads tid tv'
              cells := setCell st.cells loc { cell with clocks := cl' } } msg.val

    | _, _ => .fault .badIdx

/-- Atomic plain store inserting interval `(fromTs, toTs]` (supporting
interior `mo` insertion): checks `naWr` and `naRd`, checks `fromTs < toTs`,
`moCur[loc] < toTs`, and disjointness from `cell.msgs`, advances
`moCur'[loc] := toTs`, and publishes `(moCur', hbCur')` on `Release` or
`(moRel, hbRel)` on `Relaxed`. -/
@[expose] noncomputable def protoAtomicStore (st : ProtoState)
    (tid loc newVal : Nat) (ord : MemOrdering)
    (fromTs toTs : DenseTime) : ProtoOut :=
  match ord with
  | .acq | .acqRel => .fault .invalidOrdering
  | _ =>
    match getThread? st.threads tid, getCell? st.cells loc with
    | some tv, some rawCell =>
      let cell := reseedCell rawCell
      if !Nat.ble cell.clocks.naWrTs (vclockGet tv.hbCur cell.clocks.naWrTid) ||
         !vclockLeExcept cell.clocks.naRd tv.hbCur tid then
        .fault .dataRace
      else if !denseLt fromTs toTs || !denseLt (moViewGet tv.moCur loc) toTs ||
              !intervalDisjointAll fromTs toTs cell.msgs then
        .fault .coherenceErr
      else
        let (hb', myTs) := bumpHb tv.hbCur tid
        let moCur' := moViewSet tv.moCur loc toTs
        let pubMo := if ord.writesRel then moCur' else tv.moRel
        let pubHb := if ord.writesRel then hb' else tv.hbRel
        let msg : AtomicMsgInterval :=
          { fromTs := fromTs, toTs := toTs, val := newVal, relMo := pubMo, relHb := pubHb }
        let isTop := denseLt (maxMsgToTs cell.msgs) toTs
        let latest' := if isTop then newVal else cell.latestVal
        let hw' := denseMax cell.moHighWater toTs
        let cl' := { cell.clocks with atomicWr := vclockSet cell.clocks.atomicWr tid myTs }
        let tv' := { tv with moCur := moCur', hbCur := hb', hbAcq := vclockSet tv.hbAcq tid myTs }
        let cell' :=
          { msgs := msg :: cell.msgs, latestVal := latest', clocks := cl', moHighWater := hw' }
        .ok { st with
          threads := setThread st.threads tid tv'
          cells := setCell st.cells loc cell' } 0
    | _, _ => .fault .badIdx

/-- Atomic RMW attaching left-adjacently `(msg.toTs, toTs]` onto
`cell.msgs[msgIdx]` (supporting `2+2W-RMW` interior attachment and `P0982R1`
release-sequence extension `moViewJoin msg.relMo ...` /
`vclockJoin msg.relHb ...`). -/
@[expose] noncomputable def protoAtomicRmw (st : ProtoState)
    (tid loc msgIdx : Nat) (ord : MemOrdering)
    (toTs : DenseTime) (f : Nat → Nat) : ProtoOut :=
  match getThread? st.threads tid, getCell? st.cells loc with
  | some tv, some rawCell =>
    let cell := reseedCell rawCell
    if !Nat.ble cell.clocks.naWrTs (vclockGet tv.hbCur cell.clocks.naWrTid) ||
       !vclockLeExcept cell.clocks.naRd tv.hbCur tid then
      .fault .dataRace
    else
      match cell.msgs[msgIdx]? with
      | none => .fault .badIdx
      | some msg =>
        if !denseLe (moViewGet tv.moCur loc) msg.toTs ||
           !denseLt msg.toTs toTs ||
           !intervalDisjointAll msg.toTs toTs cell.msgs then
          .fault .coherenceErr
        else
          let (hb0, myTs) := bumpHb tv.hbCur tid
          let moCur0 := moViewSet tv.moCur loc toTs
          let moAcq1 := moViewJoin tv.moAcq msg.relMo
          let hbAcq1 := vclockJoin (vclockSet tv.hbAcq tid myTs) msg.relHb
          let moCur1 := if ord.readsAcq then moViewJoin moCur0 msg.relMo else moCur0
          let hbCur1 := if ord.readsAcq then vclockJoin hb0 msg.relHb else hb0
          let newRelMo := moViewJoin msg.relMo (if ord.writesRel then moCur1 else tv.moRel)
          let newRelHb := vclockJoin msg.relHb (if ord.writesRel then hbCur1 else tv.hbRel)
          let nextVal := f msg.val
          let newMsg : AtomicMsgInterval :=
            { fromTs := msg.toTs, toTs := toTs, val := nextVal,
              relMo := newRelMo, relHb := newRelHb }
          let isTop := denseLt (maxMsgToTs cell.msgs) toTs
          let latest' := if isTop then nextVal else cell.latestVal
          let hw' := denseMax cell.moHighWater toTs
          let cl' :=
            { cell.clocks with
              atomicRd := vclockSet cell.clocks.atomicRd tid myTs
              atomicWr := vclockSet cell.clocks.atomicWr tid myTs }
          let tv' := { tv with moCur := moCur1, moAcq := moAcq1, hbCur := hbCur1, hbAcq := hbAcq1 }
          let cell' :=
            { msgs := newMsg :: cell.msgs, latestVal := latest', clocks := cl', moHighWater := hw' }
          .ok { st with
            threads := setThread st.threads tid tv'
            cells := setCell st.cells loc cell' } msg.val
  | _, _ => .fault .badIdx

/-- Atomic fence: `Release`/`AcqRel` snapshots `moRel := moCur` and
`hbRel := hbCur` across all locations; `Acquire`/`AcqRel` promotes
`moAcq`/`hbAcq`. -/
@[expose] noncomputable def protoAtomicFence (st : ProtoState)
    (tid : Nat) (ord : MemOrdering) : ProtoOut :=
  match ord with
  | .rlx => .fault .invalidOrdering
  | _ =>
    match getThread? st.threads tid with
    | none => .fault .badIdx
    | some tv =>
      let (hb0, myTs) := bumpHb tv.hbCur tid
      let hbAcq0 := vclockSet tv.hbAcq tid myTs
      let moCur1 := if ord.readsAcq then moViewJoin tv.moCur tv.moAcq else tv.moCur
      let hbCur1 := if ord.readsAcq then vclockJoin hb0 hbAcq0 else hb0
      let moRel1 := if ord.writesRel then moCur1 else tv.moRel
      let hbRel1 := if ord.writesRel then hbCur1 else tv.hbRel
      let tv' := { tv with moCur := moCur1, hbCur := hbCur1, moRel := moRel1, hbRel := hbRel1 }
      .ok { st with threads := setThread st.threads tid tv' } 0

@[expose] noncomputable def removeNatOnce : List Nat → Nat → Option (List Nat)
  | [], _ => none
  | x :: xs, target =>
    if Nat.beq x target then some xs
    else
      match removeNatOnce xs target with
      | none => none
      | some rest => some (x :: rest)

/-- `futex_wait`: checks `naWr`, performs `Relaxed` atomic load (zero `Acquire`
transfer), updates `globalFutexSc`, parks `tid` if `msg.val == expected`. -/
@[expose] noncomputable def protoFutexWait (st : ProtoState)
    (tid loc msgIdx expected : Nat) : ProtoOut :=
  match getThread? st.threads tid, getCell? st.cells loc with
  | some tv, some rawCell =>
    let cell := reseedCell rawCell
    if !Nat.ble cell.clocks.naWrTs (vclockGet tv.hbCur cell.clocks.naWrTid) then
      .fault .dataRace
    else
      match cell.msgs[msgIdx]? with
      | none => .fault .badIdx
      | some msg =>
        if !denseLe (moViewGet tv.moCur loc) msg.toTs then
          .fault .coherenceErr
        else
          let (hb', myTs) := bumpHb tv.hbCur tid
          let moCur' := moViewSet tv.moCur loc msg.toTs
          let moAcq' := moViewJoin tv.moAcq msg.relMo
          let hbAcq' := vclockJoin (vclockSet tv.hbAcq tid myTs) msg.relHb
          let tv' := { tv with moCur := moCur', moAcq := moAcq', hbCur := hb', hbAcq := hbAcq' }
          let cl' := { cell.clocks with atomicRd := vclockSet cell.clocks.atomicRd tid myTs }
          let gsc' := (moViewJoin st.globalFutexSc.1 moCur', vclockJoin st.globalFutexSc.2 hb')
          let slot := getFutex st.futexes loc
          let futexes' :=
            if Nat.beq msg.val expected then
              setFutex st.futexes loc { slot with waiters := slot.waiters ++ [tid] }
            else
              st.futexes
          let ret := if Nat.beq msg.val expected then 0 else 1
          .ok { st with
            threads := setThread st.threads tid tv'
            cells := setCell st.cells loc { cell with clocks := cl' }
            futexes := futexes'
            globalFutexSc := gsc' } ret
  | _, _ => .fault .badIdx

/-- `futex_wake`: unconditionally overwrites `FutexSlot.{moView, hbClock}` with
waker's `(moCur, hbCur)` and wakes one waiter (if any). -/
@[expose] noncomputable def protoFutexWake (st : ProtoState) (tid loc : Nat) :
    ProtoOut :=
  match getThread? st.threads tid with
  | none => .fault .badIdx
  | some tv =>
    let (hb', myTs) := bumpHb tv.hbCur tid
    let tv' := { tv with hbCur := hb', hbAcq := vclockSet tv.hbAcq tid myTs }
    let slot := getFutex st.futexes loc
    let gsc' := (moViewJoin st.globalFutexSc.1 tv'.moCur, vclockJoin st.globalFutexSc.2 hb')
    match slot.waiters with
    | [] =>
      let slot' := { slot with moView := tv'.moCur, hbClock := hb' }
      .ok { st with
        threads := setThread st.threads tid tv'
        futexes := setFutex st.futexes loc slot'
        globalFutexSc := gsc' } 0
    | w :: rest =>
      let slot' := { moView := tv'.moCur, hbClock := hb', waiters := rest, woken := slot.woken ++ [w] }
      .ok { st with
        threads := setThread st.threads tid tv'
        futexes := setFutex st.futexes loc slot'
        globalFutexSc := gsc' } 1

/-- Resume `futex_wait`: matched (`spurious = false`) transfers per-futex
`FutexSlot.{moView, hbClock}` in lockstep; spurious (`spurious = true`) removes
from `waiters` with zero clock transfer. -/
@[expose] noncomputable def protoFutexResume (st : ProtoState)
    (tid loc : Nat) (spurious : Bool) : ProtoOut :=
  match getThread? st.threads tid with
  | none => .fault .badIdx
  | some tv =>
    let (hb0, myTs) := bumpHb tv.hbCur tid
    let slot := getFutex st.futexes loc
    if spurious then
      match removeNatOnce slot.waiters tid with
      | none => .fault .protocolErr
      | some restWaiters =>
        let tv' := { tv with hbCur := hb0, hbAcq := vclockSet tv.hbAcq tid myTs }
        .ok { st with
          threads := setThread st.threads tid tv'
          futexes := setFutex st.futexes loc { slot with waiters := restWaiters } } 0
    else
      match removeNatOnce slot.woken tid with
      | none => .fault .protocolErr
      | some restWoken =>
        let moCur1 := moViewJoin tv.moCur slot.moView
        let moAcq1 := moViewJoin tv.moAcq slot.moView
        let hbCur1 := vclockJoin hb0 slot.hbClock
        let hbAcq1 := vclockJoin (vclockSet tv.hbAcq tid myTs) slot.hbClock
        let tv' := { tv with moCur := moCur1, moAcq := moAcq1, hbCur := hbCur1, hbAcq := hbAcq1 }
        .ok { st with
          threads := setThread st.threads tid tv'
          futexes := setFutex st.futexes loc { slot with woken := restWoken } } 0

@[expose] noncomputable def bindProto (res : ProtoOut)
    (k : ProtoState → Nat → ProtoOut) : ProtoOut :=
  match res with
  | .fault e => .fault e
  | .ok st ret => k st ret

/-! ## 4. Kernel-Checked `ORC11` / `MemoryCellClocks` / `FutexSlot` Witnesses -/

@[expose] def tMid : DenseTime := .pos .mid
@[expose] def tLeftMid : DenseTime := .pos (.left .mid)
@[expose] def tRightMid : DenseTime := .pos (.right .mid)
@[expose] def tLeftLeftMid : DenseTime := .pos (.left (.left .mid))
@[expose] def tLeftRightMid : DenseTime := .pos (.left (.right .mid))

/-- Witness 1 (`2+2W-RMW` interior `mo` insertion):
- Loc `0` (`x`) and Loc `1` (`y`) start with initial message
  `(.bot, tLeftMid]`, `val = 0`.
- `T0` inserts a plain store on `x` at `(tMid, tRightMid]` (`val := 1`), and
  `T1` inserts a plain store on `y` at `(tMid, tRightMid]` (`val := 1`),
  leaving the interior gap `(tLeftMid, tMid]` open on both locations.
- `T1` performs an RMW on `x` and `T0` performs an RMW on `y`, each attaching
  left-adjacently to the initial message at `(tLeftMid, tLeftRightMid]`
  (`val := 2`) before the plain stores at `tRightMid`.
- Both threads subsequently observe `1` on their own locations, an outcome
  impossible under tail-only RMWs. -/
@[expose] noncomputable def run2Plus2WRmw : ProtoOut :=
  let initCell : MemCell :=
    { msgs := [{ fromTs := .bot, toTs := tLeftMid, val := 0, relMo := [], relHb := [] }]
      latestVal := 0, moHighWater := tLeftMid }
  let s0 : ProtoState :=
    { threads := [{ moCur := [(0, tLeftMid), (1, tLeftMid)], hbCur := [1, 0] },
                  { moCur := [(0, tLeftMid), (1, tLeftMid)], hbCur := [0, 1] }]
      cells := [initCell, initCell] }
  -- T0 stores x at (tMid, tRightMid], leaving gap (tLeftMid, tMid].
  bindProto (protoAtomicStore s0 0 0 1 .rlx tMid tRightMid) fun s1 _ =>
  -- T1 stores y at (tMid, tRightMid], leaving gap (tLeftMid, tMid].
  bindProto (protoAtomicStore s1 1 1 1 .rlx tMid tRightMid) fun s2 _ =>
  -- T1 RMWs x, attaching left-adjacently to initial msg (idx 1) at
  -- (tLeftMid, tLeftRightMid].
  bindProto (protoAtomicRmw s2 1 0 1 .rlx tLeftRightMid (fun _ => 2)) fun s3 prevX1 =>
  -- T0 RMWs y, attaching left-adjacently to initial msg (idx 1) at
  -- (tLeftMid, tLeftRightMid].
  bindProto (protoAtomicRmw s3 0 1 1 .rlx tLeftRightMid (fun _ => 2)) fun s4 prevY0 =>
  -- T0 loads x (sees its latest 1 at idx 1); T1 loads y (sees 1 at idx 1).
  bindProto (protoAtomicLoadAt s4 0 0 1 .rlx) fun s5 obsX0 =>
  bindProto (protoAtomicLoadAt s5 1 1 1 .rlx) fun s6 obsY1 =>
  .ok s6 (prevX1 * 1000 + prevY0 * 100 + obsX0 * 10 + obsY1)

theorem witness_2plus2W_rmw_interior_mo : ∃ s, run2Plus2WRmw = .ok s 11 :=
  ⟨_, rfl⟩

/-- Witness 2 (`fence(Release)` all-location `moRel` + `store(Relaxed)` vs
missing fence): `T0` writes `naWrite(data := 42)`, optionally executes
`fence(Release)` (snapshotting `moRel` and `hbRel`), and executes
`flag.store(1, Relaxed)`; `T1` loads `flag(Acquire)` and reads `data`
non-atomically. -/
@[expose] noncomputable def runFenceReleaseStoreRlx (withFence : Bool) : ProtoOut :=
  let dataCell : MemCell :=
    { msgs := [], latestVal := 0, clocks := { naWrTid := 0, naWrTs := 1 }, moHighWater := .bot }
  let flagCell : MemCell :=
    { msgs := [{ fromTs := .bot, toTs := tLeftMid, val := 0, relMo := [], relHb := [] }]
      latestVal := 0, moHighWater := tLeftMid }
  let s0 : ProtoState :=
    { threads := [{ moCur := [(1, tLeftMid)], hbCur := [1, 0] },
                  { moCur := [(1, tLeftMid)], hbCur := [1, 0] }]
      cells := [dataCell, flagCell] }
  bindProto (protoNaWrite s0 0 0 42) fun s1 _ =>
  let sAfterFence :=
    if withFence then protoAtomicFence s1 0 .rel else .ok s1 0
  bindProto sAfterFence fun s2 _ =>
  bindProto (protoAtomicStore s2 0 1 1 .rlx tLeftMid tMid) fun s3 _ =>
  bindProto (protoAtomicLoadAt s3 1 1 0 .acq) fun s4 flagVal =>
  bindProto (protoNaRead s4 1 0) fun s5 dataVal =>
  .ok s5 (flagVal * 100 + dataVal)

theorem witness_fence_release_store_relaxed_ok :
    ∃ s, runFenceReleaseStoreRlx true = .ok s 142 :=
  ⟨_, rfl⟩

theorem witness_missing_fence_store_relaxed_race :
    runFenceReleaseStoreRlx false = .fault .dataRace :=
  rfl

/-- Witness 3 (`P0982R1` `Arc::drop` multi-RMW release sequence across 3
threads): `T0` writes `payload := 99` non-atomically and executes
`fetch_sub(Release)` (`3 -> 2`); `T1` executes `fetch_sub(Relaxed)` (`2 -> 1`,
extending `T0`'s release sequence); `T2` executes `fetch_sub(Relaxed)`
(`1 -> 0`) + `fence(Acquire)` and reads `payload` race-free. -/
@[expose] noncomputable def runP0982R1Arc3Thread (withAcqFence : Bool) : ProtoOut :=
  let dataCell : MemCell :=
    { msgs := [], latestVal := 0, clocks := { naWrTid := 0, naWrTs := 1 }, moHighWater := .bot }
  let rcCell : MemCell :=
    { msgs := [{ fromTs := .bot, toTs := tLeftMid, val := 3, relMo := [], relHb := [1, 0, 0] }]
      latestVal := 3, moHighWater := tLeftMid }
  let s0 : ProtoState :=
    { threads := [{ moCur := [(1, tLeftMid)], hbCur := [1, 0, 0] },
                  { moCur := [(1, tLeftMid)], hbCur := [1, 0, 0] },
                  { moCur := [(1, tLeftMid)], hbCur := [1, 0, 0] }]
      cells := [dataCell, rcCell] }
  bindProto (protoNaWrite s0 0 0 99) fun s1 _ =>
  bindProto (protoAtomicRmw s1 0 1 0 .rel tLeftRightMid (fun x => x - 1)) fun s2 _ =>
  bindProto (protoAtomicRmw s2 1 1 0 .rlx tMid (fun x => x - 1)) fun s3 _ =>
  bindProto (protoAtomicRmw s3 2 1 0 .rlx tRightMid (fun x => x - 1)) fun s4 _ =>
  let sAfterFence :=
    if withAcqFence then protoAtomicFence s4 2 .acq else .ok s4 0
  bindProto sAfterFence fun s5 _ =>
  protoNaRead s5 2 0

theorem witness_p0982r1_arc_with_fence_ok :
    ∃ s, runP0982R1Arc3Thread true = .ok s 99 :=
  ⟨_, rfl⟩

theorem witness_p0982r1_arc_missing_fence_race :
    runP0982R1Arc3Thread false = .fault .dataRace :=
  rfl

/-- Witness 4 (`MemoryCellClocks` symmetric race detection & `moHighWater`
re-seeding):
- `atomicLoad(.rlx)` on `x`, synchronized to `T1` via `flag`, followed by
  `T1`'s `naWrite(x, 77)` (clearing `x.msgs` while preserving
  `moHighWater = tLeftMid`), synchronized back to `T0`, followed by `T0`'s
  `atomicLoad(.rlx)` on `x`: `reseedCell` allocates
  `stepRight tLeftMid > tLeftMid` so `T0` reads `77` without getting stuck.
- Removing either synchronization edge catches both symmetric races:
  `atomicRd -> unsync naWrite` and `naWr -> unsync atomicLoad`. -/
@[expose] noncomputable def runSymmetricReseed (syncBeforeNa : Bool) (syncAfterNa : Bool) : ProtoOut :=
  let xCell : MemCell :=
    { msgs := [{ fromTs := .bot, toTs := tLeftMid, val := 10, relMo := [], relHb := [1, 0] }]
      latestVal := 10, moHighWater := tLeftMid }
  let flagCell : MemCell :=
    { msgs := [{ fromTs := .bot, toTs := tLeftMid, val := 0, relMo := [], relHb := [1, 0] }]
      latestVal := 0, moHighWater := tLeftMid }
  let s0 : ProtoState :=
    { threads := [{ moCur := [(0, tLeftMid), (1, tLeftMid)], hbCur := [1, 0] },
                  { moCur := [(0, tLeftMid), (1, tLeftMid)], hbCur := [1, 0] }]
      cells := [xCell, flagCell] }
  bindProto (protoAtomicLoadAt s0 0 0 0 .rlx) fun s1 _ =>
  let sSync1 :=
    if syncBeforeNa then
      bindProto (protoAtomicStore s1 0 1 1 .rel tLeftMid tMid) fun sa _ =>
      protoAtomicLoadAt sa 1 1 0 .acq
    else .ok s1 0
  bindProto sSync1 fun s2 _ =>
  bindProto (protoNaWrite s2 1 0 77) fun s3 _ =>
  let sSync2 :=
    if syncAfterNa then
      bindProto (protoAtomicStore s3 1 1 2 .rel tMid tRightMid) fun sb _ =>
      protoAtomicLoadAt sb 0 1 0 .acq
    else .ok s3 0
  bindProto sSync2 fun s4 _ =>
  protoAtomicLoadAt s4 0 0 0 .rlx

theorem witness_moHighWater_reseed_ok :
    ∃ s, runSymmetricReseed true true = .ok s 77 :=
  ⟨_, rfl⟩

theorem witness_symmetric_naWrite_vs_atomicRd_race :
    runSymmetricReseed false true = .fault .dataRace :=
  rfl

theorem witness_symmetric_atomicLoad_vs_naWr_race :
    runSymmetricReseed true false = .fault .dataRace :=
  rfl

/-- Witness 5 (Per-futex `FutexSlot` isolation & spurious wakeup):
- `T0` writes `dataA := 55`, wakes `futexA` (loc 2, transferring `T0`'s
  `(moView, hbClock)` only to `futexA`'s `FutexSlot`), then writes
  `dataB := 66` and publishes it only to `futexB` (loc 3).
- A matched wake on `futexA` lets `T1`'s `naRead(dataA)` succeed (`55`), while
  `naRead(dataB)` triggers `.fault .dataRace`.
- A spurious wake on `futexA` transfers zero clocks, so `naRead(dataA)` faults
  with `.fault .dataRace`. -/
@[expose] noncomputable def runFutexIsolation (spurious : Bool) (readWrongLoc : Bool) : ProtoOut :=
  let dataA : MemCell :=
    { msgs := [], latestVal := 0, clocks := { naWrTid := 0, naWrTs := 1 }, moHighWater := .bot }
  let dataB : MemCell :=
    { msgs := [], latestVal := 0, clocks := { naWrTid := 0, naWrTs := 1 }, moHighWater := .bot }
  let futexA : MemCell :=
    { msgs := [{ fromTs := .bot, toTs := tLeftMid, val := 1, relMo := [], relHb := [1, 0] }]
      latestVal := 1, moHighWater := tLeftMid }
  let futexB : MemCell :=
    { msgs := [{ fromTs := .bot, toTs := tLeftMid, val := 1, relMo := [], relHb := [1, 0] }]
      latestVal := 1, moHighWater := tLeftMid }
  let s0 : ProtoState :=
    { threads := [{ moCur := [(2, tLeftMid), (3, tLeftMid)], hbCur := [1, 0] },
                  { moCur := [(2, tLeftMid), (3, tLeftMid)], hbCur := [1, 0] }]
      cells := [dataA, dataB, futexA, futexB] }
  bindProto (protoFutexWait s0 1 2 0 1) fun s1 _ =>
  bindProto (protoNaWrite s1 0 0 55) fun s2 _ =>
  bindProto (if spurious then .ok s2 0 else protoFutexWake s2 0 2) fun s3 _ =>
  bindProto (protoNaWrite s3 0 1 66) fun s4 _ =>
  bindProto (protoFutexWake s4 0 3) fun s5 _ =>
  bindProto (protoFutexResume s5 1 2 spurious) fun s6 _ =>
  protoNaRead s6 1 (if readWrongLoc then 1 else 0)

theorem witness_futexSlot_matched_ok :
    ∃ s, runFutexIsolation false false = .ok s 55 :=
  ⟨_, rfl⟩

theorem witness_futexSlot_cross_futex_isolated_race :
    runFutexIsolation false true = .fault .dataRace :=
  rfl

theorem witness_futexSlot_spurious_zero_transfer_race :
    runFutexIsolation true false = .fault .dataRace :=
  rfl

end Anneal.WeakMem

end
