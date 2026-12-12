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
import Trusted.MirAst
import Trusted.MirSemantics
import Trusted.Concurrency
import Miri.Concurrency.VectorClock
import Miri.Concurrency.GlobalState
import Anneal.MirCorrespondence.ConcRc11Sim

namespace Anneal.MirCorrespondence.ConcMiriScSim

open Trusted.MirAst
open Trusted.MirSemantics
open Trusted.Concurrency
open Anneal.MirCorrespondence.ConcRc11Sim
  (EntriesSat entriesSat_mono moViewGet_sat moViewSet_sat moViewJoin_sat)

/-!
# SC Pool and Top-Message Foundation for the Miri SC Simulation
(`Anneal.MirCorrespondence.ConcMiriScSim`)

Pass-2 groundwork for relating the operational `ORC11` + `Op-SC2'` machine
(`Trusted.Concurrency`) to the vendored Miri concurrency model
(`Miri.Concurrency`) with weak-memory emulation disabled
(`weakMemory := false`). In that configuration Miri reads and writes flat
memory, so the trusted machine is driven along its sequentially consistent
runs: every access uses the message at the top of the pool.

This is Step 1 of 2. It is single-step groundwork only.

## What Is Proved (kernel-checked)

1. **`DenseTime` order facts** (`dt_*`): reflexivity, transitivity,
   totality, and `stepRight` freshness for the timestamp order.
2. **Pool invariant (`ScPoolInvariant`)** and
   `sc_append_updates_top_and_flat_bytes`: appending a message whose
   interval lies above the pool frontier `maxPoolToTs` passes
   `disjointFromPool`, becomes the new frontier, updates the flat
   `Allocation.bytes` of the word to the message bytes, and re-establishes
   the invariant.
3. **Top-message load** (`sc_load_guard_at_top`,
   `sc_load_enabled_at_top`): under the frontier bounds `ScFrontier`, the
   `moCur` guard and the `Op-SC2'` guard on `sGlobalSc` / `sHbCur` hold at
   the top message for all five orderings, and `applyAtomicLoadOrc11`
   returns the top message bytes for `Relaxed`, `Acquire`, and `SeqCst`.
   The trusted machine rejects `Release` and `AcqRel` loads with
   `.undefined` before any guard is consulted
   (`sc_load_release_acqRel_rejected`), so there is no successful load to
   characterize for those two orderings.
4. **Top-message store** (`sc_store_enabled_at_top`,
   `sc_store_preserves_sc_bounds`): a store at an interval above the
   frontier is enabled for `Relaxed`, `Release`, and `SeqCst`, and the
   post-state views are bounded by any frontier that dominates the old one
   and admits the new timestamp.
5. **Fence** (`sc_fence_enabled`, `sc_fence_preserves_sc_bounds`):
   `applyFenceOrc11` at `Acquire`, `Release`, `AcqRel`, and `SeqCst` keeps
   `moCur`, `moAcq`, `moRel`, `sGlobalSc`, `sHbCur`, `sHbAcq`, and `sHbRel`
   bounded by the frontier.
6. **Clock embedding (`HbLeMiriVClock`)**: a trusted `HbClock` lies
   pointwise below the decoded times of a vendored `VClock`. Proved:
   reflexivity on projected clocks, the empty clock, monotonicity, and
   that `hbJoin` of two embedded clocks is embedded in any Miri clock whose
   projection dominates both (`hbLeMiriVClock_join`).

## What Is NOT Proved Here

- **The vendored `VClock.join` itself.** `hbLeMiriVClock_join` takes as
  hypotheses that the target Miri clock dominates both operands. That
  `VClock.join` produces such a clock is not proved: `VClock.join` is built
  from definitions that are private to `Miri.Concurrency.VectorClock`, one
  of them by well-founded recursion, and that module exports no lemma
  about the result.
- **Frontier preservation by loads.** A load joins the release views stored
  in the message, which requires bounds on message views that
  `ScPoolInvariant` does not yet carry.
- **Layer checks.** Allocation lookup (`lookupLiveAllocRange`), the race
  detector (`applyAtomicReadRange` / `applyAtomicWriteRange`), and pool
  preparation (`prepareAtomicPool`) are explicit hypotheses.
- **No relation to a Miri run.** Nothing here relates a `ConcurrentState`
  to a `Miri.Concurrency.GlobalState` beyond the clock embedding and the
  configuration predicate `MiriScGlobal`.

## Deferred to Step 2

`applyAtomicRmwOrc11` and `applyAtomicCasOrc11` at the top message, the
`DataRace` cell-clock monotonicity argument, multi-step run induction, and
`FutexRuntime` once `T2` lands.
-/

/-! ## 1. Boolean and `DenseTime` Order Helpers -/

private theorem band_left {x y : Bool} (h : (x && y) = true) : x = true := by
  cases x with
  | true => rfl
  | false => exact Bool.noConfusion h

private theorem band_right {x y : Bool} (h : (x && y) = true) :
    y = true := by
  cases x with
  | true => exact h
  | false => exact Bool.noConfusion h

private theorem band_intro {x y : Bool} (hx : x = true) (hy : y = true) :
    (x && y) = true := by
  subst hx; subst hy; rfl

private theorem pos_beq_eq :
    ∀ {a b : PosDyadic}, PosDyadic.beq a b = true → a = b
  | .mid, .mid, _ => rfl
  | .left a, .left b, h =>
    congrArg PosDyadic.left (pos_beq_eq (a := a) (b := b) h)
  | .right a, .right b, h =>
    congrArg PosDyadic.right (pos_beq_eq (a := a) (b := b) h)
  | .mid, .left _, h => nomatch h
  | .mid, .right _, h => nomatch h
  | .left _, .mid, h => nomatch h
  | .left _, .right _, h => nomatch h
  | .right _, .mid, h => nomatch h
  | .right _, .left _, h => nomatch h

private theorem pos_beq_refl : ∀ a : PosDyadic, PosDyadic.beq a a = true
  | .mid => rfl
  | .left a => pos_beq_refl a
  | .right a => pos_beq_refl a

private theorem pos_lt_irrefl : ∀ a : PosDyadic, PosDyadic.lt a a = false
  | .mid => rfl
  | .left a => pos_lt_irrefl a
  | .right a => pos_lt_irrefl a

private theorem pos_lt_trans :
    ∀ {a b c : PosDyadic}, PosDyadic.lt a b = true →
      PosDyadic.lt b c = true → PosDyadic.lt a c = true
  | .left a, .left b, .left c, h1, h2 =>
    pos_lt_trans (a := a) (b := b) (c := c) h1 h2
  | .left _, .left _, .mid, _, _ => rfl
  | .left _, .left _, .right _, _, _ => rfl
  | .left _, .mid, .right _, _, _ => rfl
  | .left _, .right _, .right _, _, _ => rfl
  | .mid, .right _, .right _, _, _ => rfl
  | .right a, .right b, .right c, h1, h2 =>
    pos_lt_trans (a := a) (b := b) (c := c) h1 h2
  | .mid, .mid, _, h1, _ => nomatch h1
  | .mid, .left _, _, h1, _ => nomatch h1
  | .right _, .mid, _, h1, _ => nomatch h1
  | .right _, .left _, _, h1, _ => nomatch h1
  | _, .mid, .mid, _, h2 => nomatch h2
  | _, .mid, .left _, _, h2 => nomatch h2
  | _, .right _, .mid, _, h2 => nomatch h2
  | _, .right _, .left _, _, h2 => nomatch h2

private theorem pos_le_of_not_lt :
    ∀ a b : PosDyadic, PosDyadic.lt a b = false →
      (PosDyadic.lt b a || PosDyadic.beq b a) = true
  | .left a, .left b, h => pos_le_of_not_lt a b h
  | .right a, .right b, h => pos_le_of_not_lt a b h
  | .mid, .mid, _ => rfl
  | .mid, .left _, _ => rfl
  | .right _, .mid, _ => rfl
  | .right _, .left _, _ => rfl
  | .left _, .mid, h => nomatch h
  | .left _, .right _, h => nomatch h
  | .mid, .right _, h => nomatch h

private theorem pos_lt_right :
    ∀ p : PosDyadic, PosDyadic.lt p (.right p) = true
  | .mid => rfl
  | .left _ => rfl
  | .right p => pos_lt_right p

/-- `DenseTime.beq` decides equality. -/
theorem dt_beq_eq : ∀ {a b : DenseTime}, DenseTime.beq a b = true → a = b
  | .bot, .bot, _ => rfl
  | .pos a, .pos b, h =>
    congrArg DenseTime.pos (pos_beq_eq (a := a) (b := b) h)
  | .bot, .pos _, h => nomatch h
  | .pos _, .bot, h => nomatch h

theorem dt_lt_irrefl : ∀ a : DenseTime, DenseTime.lt a a = false
  | .bot => rfl
  | .pos p => pos_lt_irrefl p

theorem dt_lt_trans :
    ∀ {a b c : DenseTime}, DenseTime.lt a b = true →
      DenseTime.lt b c = true → DenseTime.lt a c = true
  | .bot, .bot, _, h1, _ => nomatch h1
  | .pos _, .bot, _, h1, _ => nomatch h1
  | _, .pos _, .bot, _, h2 => nomatch h2
  | .bot, .pos _, .pos _, _, _ => rfl
  | .pos a, .pos b, .pos c, h1, h2 =>
    pos_lt_trans (a := a) (b := b) (c := c) h1 h2

theorem dt_bot_le : ∀ a : DenseTime, DenseTime.le .bot a = true
  | .bot => rfl
  | .pos _ => rfl

theorem dt_le_refl : ∀ a : DenseTime, DenseTime.le a a = true
  | .bot => rfl
  | .pos p => by
    change (PosDyadic.lt p p || PosDyadic.beq p p) = true
    rw [pos_lt_irrefl, pos_beq_refl]
    rfl

theorem dt_le_of_lt {a b : DenseTime} (h : DenseTime.lt a b = true) :
    DenseTime.le a b = true := by
  unfold DenseTime.le
  rw [h]
  rfl

/-- `le` is `lt` or equality. -/
theorem dt_le_cases {a b : DenseTime} (h : DenseTime.le a b = true) :
    DenseTime.lt a b = true ∨ a = b := by
  unfold DenseTime.le at h
  cases hlt : DenseTime.lt a b with
  | true => exact Or.inl rfl
  | false =>
    rw [hlt] at h
    exact Or.inr (dt_beq_eq h)

theorem dt_le_lt_trans {a b c : DenseTime} (h1 : DenseTime.le a b = true)
    (h2 : DenseTime.lt b c = true) : DenseTime.lt a c = true := by
  cases dt_le_cases h1 with
  | inl h => exact dt_lt_trans h h2
  | inr h => subst h; exact h2

theorem dt_lt_le_trans {a b c : DenseTime} (h1 : DenseTime.lt a b = true)
    (h2 : DenseTime.le b c = true) : DenseTime.lt a c = true := by
  cases dt_le_cases h2 with
  | inl h => exact dt_lt_trans h1 h
  | inr h => subst h; exact h1

theorem dt_le_trans {a b c : DenseTime} (h1 : DenseTime.le a b = true)
    (h2 : DenseTime.le b c = true) : DenseTime.le a c = true := by
  cases dt_le_cases h1 with
  | inl h => exact dt_le_of_lt (dt_lt_le_trans h h2)
  | inr h => subst h; exact h2

/-- `le` excludes the converse strict order. -/
theorem dt_not_lt_of_le {a b : DenseTime} (h : DenseTime.le a b = true) :
    DenseTime.lt b a = false := by
  cases hba : DenseTime.lt b a with
  | false => rfl
  | true =>
    have haa : DenseTime.lt a a = true := dt_le_lt_trans h hba
    rw [dt_lt_irrefl] at haa
    exact Bool.noConfusion haa

/-- Totality: a failed strict comparison gives the converse `le`. -/
theorem dt_le_of_not_lt :
    ∀ a b : DenseTime, DenseTime.lt a b = false → DenseTime.le b a = true
  | .bot, .bot, _ => rfl
  | .pos _, .bot, _ => rfl
  | .bot, .pos _, h => nomatch h
  | .pos a, .pos b, h => pos_le_of_not_lt a b h

theorem dt_le_max_left (a b : DenseTime) :
    DenseTime.le a (DenseTime.max a b) = true := by
  unfold DenseTime.max
  cases h : DenseTime.lt a b with
  | true => exact dt_le_of_lt h
  | false => exact dt_le_refl a

theorem dt_le_max_right (a b : DenseTime) :
    DenseTime.le b (DenseTime.max a b) = true := by
  unfold DenseTime.max
  cases h : DenseTime.lt a b with
  | true => exact dt_le_refl b
  | false => exact dt_le_of_not_lt a b h

theorem dt_max_eq_right {a b : DenseTime} (h : DenseTime.lt a b = true) :
    DenseTime.max a b = b := by
  unfold DenseTime.max
  rw [h]
  rfl

private theorem dt_max_bot_right :
    ∀ t : DenseTime, DenseTime.max t DenseTime.bot = t
  | .bot => rfl
  | .pos _ => rfl

/-- `stepRight` is a strict successor. -/
theorem dt_lt_stepRight :
    ∀ a : DenseTime, DenseTime.lt a (DenseTime.stepRight a) = true
  | .bot => rfl
  | .pos p => pos_lt_right p

/-! ## 2. Message Pools: Frontier, Disjointness, and Flat Bytes -/

/-- Every message interval in the list is nonempty and ends at or below
`top`. -/
def MsgsBoundedBy (top : DenseTime) : List AtomicMsgInterval → Prop
  | [] => True
  | m :: ms =>
    (DenseTime.lt m.fromTs m.toTs = true ∧
      DenseTime.le m.toTs top = true) ∧ MsgsBoundedBy top ms

theorem msgsBoundedBy_mono {top top' : DenseTime}
    (h : DenseTime.le top top' = true) :
    ∀ ms : List AtomicMsgInterval,
      MsgsBoundedBy top ms → MsgsBoundedBy top' ms
  | [], _ => True.intro
  | _ :: ms, hb =>
    And.intro
      (And.intro (And.left (And.left hb))
        (dt_le_trans (And.right (And.left hb)) h))
      (msgsBoundedBy_mono h ms (And.right hb))

theorem msgsBoundedBy_append {top : DenseTime} (n : AtomicMsgInterval)
    (hn : DenseTime.lt n.fromTs n.toTs = true ∧
      DenseTime.le n.toTs top = true) :
    ∀ ms : List AtomicMsgInterval,
      MsgsBoundedBy top ms → MsgsBoundedBy top (ms ++ [n])
  | [], _ => And.intro hn True.intro
  | _ :: ms, hb =>
    And.intro (And.left hb) (msgsBoundedBy_append n hn ms (And.right hb))

/-- Appending a message strictly above the frontier makes it the frontier. -/
theorem maxPoolToTs_append_top :
    ∀ (ms : List AtomicMsgInterval) (n : AtomicMsgInterval),
      DenseTime.lt (maxPoolToTs ms) n.toTs = true →
      maxPoolToTs (ms ++ [n]) = n.toTs
  | [], n, _ => dt_max_bot_right n.toTs
  | m :: ms, n, h => by
    have h' : DenseTime.lt (DenseTime.max m.toTs (maxPoolToTs ms)) n.toTs
        = true := h
    have h1 : DenseTime.lt (maxPoolToTs ms) n.toTs = true :=
      dt_le_lt_trans (dt_le_max_right _ _) h'
    have h2 : DenseTime.lt m.toTs n.toTs = true :=
      dt_le_lt_trans (dt_le_max_left _ _) h'
    change DenseTime.max m.toTs (maxPoolToTs (ms ++ [n])) = n.toTs
    rw [maxPoolToTs_append_top ms n h1]
    exact dt_max_eq_right h2

/-- An interval starting at or above the frontier is disjoint from every
message in the pool. -/
theorem disjointFromPool_above_top :
    ∀ (ms : List AtomicMsgInterval) (fromTs toTs : DenseTime),
      DenseTime.le (maxPoolToTs ms) fromTs = true →
      disjointFromPool fromTs toTs ms = true
  | [], _, _, _ => rfl
  | m :: ms, fromTs, toTs, h => by
    have h' : DenseTime.le (DenseTime.max m.toTs (maxPoolToTs ms)) fromTs
        = true := h
    have hm : DenseTime.le m.toTs fromTs = true :=
      dt_le_trans (dt_le_max_left _ _) h'
    have hrest : DenseTime.le (maxPoolToTs ms) fromTs = true :=
      dt_le_trans (dt_le_max_right _ _) h'
    have hno : DenseTime.lt fromTs m.toTs = false := dt_not_lt_of_le hm
    have ih := disjointFromPool_above_top ms fromTs toTs hrest
    change (!(DenseTime.lt fromTs m.toTs && DenseTime.lt m.fromTs toTs) &&
      disjointFromPool fromTs toTs ms) = true
    rw [hno, ih]
    rfl

private theorem listGet?_append_last {α : Type} :
    ∀ (ms : List α) (n : α), listGet? (ms ++ [n]) ms.length = some n
  | [], _ => rfl
  | _ :: ms, n => listGet?_append_last ms n

/-- Flat-memory bytes of the atomic word `[off .. off + sz)` of `alloc`,
as read by `ensureSeededPool` when it seeds a pool. -/
def flatWord (alloc : Allocation) (off sz : Nat) : List AllocByte :=
  (alloc.bytes.drop off).take sz

/-- SC pool invariant for the word `[off .. off + sz)` of `alloc`: message
intervals are nonempty and bounded by the frontier `maxPoolToTs msgs`, and
some message at the frontier carries the flat-memory bytes of the word. -/
structure ScPoolInvariant (alloc : Allocation) (off sz : Nat)
    (msgs : List AtomicMsgInterval) : Prop where
  bounded : MsgsBoundedBy (maxPoolToTs msgs) msgs
  top : ∃ idx mTop, listGet? msgs idx = some mTop ∧
    mTop.toTs = maxPoolToTs msgs ∧ mTop.bytes = flatWord alloc off sz

private theorem take_append_self :
    ∀ (rep rest : List AllocByte), (rep ++ rest).take rep.length = rep
  | [], _ => rfl
  | b :: rep, rest => congrArg (List.cons b) (take_append_self rep rest)

private theorem drop_take_append :
    ∀ (orig : List AllocByte) (off : Nat) (tail : List AllocByte),
      off ≤ orig.length → (orig.take off ++ tail).drop off = tail
  | _, 0, _, _ => rfl
  | [], _ + 1, _, h => absurd h (Nat.not_succ_le_zero _)
  | _ :: orig, off + 1, tail, h =>
    drop_take_append orig off tail (Nat.le_of_succ_le_succ h)

/-- Reading back the spliced range returns the replacement bytes. -/
theorem flat_spliceBytes (orig : List AllocByte) (off : Nat)
    (rep : List AllocByte) (h : off ≤ orig.length) :
    ((spliceBytes orig off rep).drop off).take rep.length = rep := by
  unfold spliceBytes
  rw [List.append_assoc, drop_take_append orig off _ h]
  exact take_append_self rep _

/-- The per-allocation update performed by `updateAllocBytes`. -/
private noncomputable def spliceAlloc (aid : AllocId) (off : Nat)
    (rep : List AllocByte) (a : Allocation) : Allocation :=
  if Nat.beq a.allocId aid then
    { a with bytes := spliceBytes a.bytes off rep }
  else a

private theorem spliceAlloc_hit {aid : AllocId} {off : Nat}
    {rep : List AllocByte} {a : Allocation}
    (h : Nat.beq a.allocId aid = true) :
    spliceAlloc aid off rep a =
      { a with bytes := spliceBytes a.bytes off rep } := by
  unfold spliceAlloc
  rw [h]
  rfl

private theorem spliceAlloc_miss {aid : AllocId} {off : Nat}
    {rep : List AllocByte} {a : Allocation}
    (h : Nat.beq a.allocId aid = false) :
    spliceAlloc aid off rep a = a := by
  unfold spliceAlloc
  rw [h]
  rfl

private theorem findAllocation_cons_hit {aid : AllocId} {a : Allocation}
    {rest : List Allocation} (h : Nat.beq a.allocId aid = true) :
    findAllocation aid (a :: rest) = some a := by
  change (if Nat.beq a.allocId aid = true then some a
    else findAllocation aid rest) = some a
  rw [h]
  rfl

private theorem findAllocation_cons_miss {aid : AllocId} {a : Allocation}
    {rest : List Allocation} (h : Nat.beq a.allocId aid = false) :
    findAllocation aid (a :: rest) = findAllocation aid rest := by
  change (if Nat.beq a.allocId aid = true then some a
    else findAllocation aid rest) = findAllocation aid rest
  rw [h]
  rfl

private theorem findAllocation_map_splice (aid : AllocId) (off : Nat)
    (rep : List AllocByte) :
    ∀ (allocs : List Allocation) (alloc : Allocation),
      findAllocation aid allocs = some alloc →
      findAllocation aid (allocs.map (spliceAlloc aid off rep)) =
        some { alloc with bytes := spliceBytes alloc.bytes off rep }
  | [], _, h => nomatch h
  | a :: rest, alloc, h => by
    change findAllocation aid
      (spliceAlloc aid off rep a :: rest.map (spliceAlloc aid off rep)) = _
    cases hb : Nat.beq a.allocId aid with
    | true =>
      rw [findAllocation_cons_hit hb] at h
      have ha : a = alloc := Option.some.inj h
      subst ha
      rw [spliceAlloc_hit hb]
      exact findAllocation_cons_hit hb
    | false =>
      rw [findAllocation_cons_miss hb] at h
      rw [spliceAlloc_miss hb, findAllocation_cons_miss hb]
      exact findAllocation_map_splice aid off rep rest alloc h

/-- Appending strictly above the frontier writes the message bytes to flat
memory. -/
theorem appendAtomicMsg_mem_top {aid : AllocId} {off sz : Nat}
    {newMsg : AtomicMsgInterval} {mem : MemoryState} {ex : AllocConcExtra}
    {pool : AtomicPoolEntry}
    (h : DenseTime.lt (maxPoolToTs pool.msgs) newMsg.toTs = true) :
    (appendAtomicMsg aid off sz newMsg mem ex pool).1 =
      updateAllocBytes mem aid off newMsg.bytes := by
  unfold Trusted.Concurrency.appendAtomicMsg
  simp only [h]
  rfl

/-- Appending a fresh top message: an interval `(fromTs, toTs]` starting at
or above the frontier is disjoint from the pool, becomes the new frontier,
updates the flat bytes of the word to the message bytes, and re-establishes
`ScPoolInvariant`. -/
theorem sc_append_updates_top_and_flat_bytes {aid : AllocId} {off sz : Nat}
    {mem : MemoryState} {ex : AllocConcExtra} {alloc : Allocation}
    {pool : AtomicPoolEntry} {newMsg : AtomicMsgInterval}
    (hinv : ScPoolInvariant alloc off sz pool.msgs)
    (hfrom : DenseTime.le (maxPoolToTs pool.msgs) newMsg.fromTs = true)
    (hlt : DenseTime.lt newMsg.fromTs newMsg.toTs = true)
    (hfind : findAllocation aid mem.allocations = some alloc)
    (hlen : newMsg.bytes.length = sz)
    (hoff : off ≤ alloc.bytes.length) :
    disjointFromPool newMsg.fromTs newMsg.toTs pool.msgs = true ∧
    maxPoolToTs (pool.msgs ++ [newMsg]) = newMsg.toTs ∧
    ∃ alloc',
      findAllocation aid
        (appendAtomicMsg aid off sz newMsg mem ex pool).1.allocations =
          some alloc' ∧
      flatWord alloc' off sz = newMsg.bytes ∧
      ScPoolInvariant alloc' off sz (pool.msgs ++ [newMsg]) := by
  have htop : DenseTime.lt (maxPoolToTs pool.msgs) newMsg.toTs = true :=
    dt_le_lt_trans hfrom hlt
  have hmax : maxPoolToTs (pool.msgs ++ [newMsg]) = newMsg.toTs :=
    maxPoolToTs_append_top pool.msgs newMsg htop
  have hmem : (appendAtomicMsg aid off sz newMsg mem ex pool).1 =
      updateAllocBytes mem aid off newMsg.bytes :=
    appendAtomicMsg_mem_top htop
  subst hlen
  have hflat : flatWord
      { alloc with bytes := spliceBytes alloc.bytes off newMsg.bytes }
      off newMsg.bytes.length = newMsg.bytes :=
    flat_spliceBytes alloc.bytes off newMsg.bytes hoff
  refine ⟨disjointFromPool_above_top pool.msgs _ _ hfrom, hmax,
    { alloc with bytes := spliceBytes alloc.bytes off newMsg.bytes },
    ?_, hflat, ?_, pool.msgs.length, newMsg,
    listGet?_append_last pool.msgs newMsg, hmax.symm, hflat.symm⟩
  · rw [hmem]
    exact findAllocation_map_splice aid off newMsg.bytes mem.allocations
      alloc hfind
  · rw [hmax]
    exact msgsBoundedBy_append newMsg ⟨hlt, dt_le_refl _⟩ pool.msgs
      (msgsBoundedBy_mono (dt_le_of_lt htop) pool.msgs hinv.bounded)

/-! ## 3. SC Frontier Bounds on Views -/

/-- Every entry of `v` is at or below the frontier `front` of its address. -/
abbrev ViewBounded (front : AllocAddr → DenseTime) (v : MoView) : Prop :=
  EntriesSat (fun k t => DenseTime.le t (front k) = true) v

theorem viewBounded_get {front : AllocAddr → DenseTime} {v : MoView}
    (h : ViewBounded front v) (x : AllocAddr) :
    DenseTime.le (moViewGet v x) (front x) = true := by
  cases moViewGet_sat v x h with
  | inl h0 => rw [h0]; exact dt_bot_le _
  | inr hq => exact hq

theorem viewBounded_set {front : AllocAddr → DenseTime} {v : MoView}
    {a : AllocAddr} {t : DenseTime} (hv : ViewBounded front v)
    (ht : DenseTime.le t (front a) = true) :
    ViewBounded front (moViewSet v a t) :=
  moViewSet_sat v a t hv ht

theorem viewBounded_join {front : AllocAddr → DenseTime} {v1 v2 : MoView}
    (h1 : ViewBounded front v1) (h2 : ViewBounded front v2) :
    ViewBounded front (moViewJoin v1 v2) :=
  moViewJoin_sat v1 v2 h1 h2

theorem viewBounded_mono {front front' : AllocAddr → DenseTime}
    (hmono : ∀ k, DenseTime.le (front k) (front' k) = true) {v : MoView}
    (h : ViewBounded front v) : ViewBounded front' v :=
  entriesSat_mono (fun k _ ht => dt_le_trans ht (hmono k)) v h

/-- SC frontier bounds: the global `Op-SC2'` view `g` and all six
per-thread modification-order views of `th` are bounded by `front`, the
map from an atomic word to the `maxPoolToTs` of its pool. -/
structure ScFrontier (front : AllocAddr → DenseTime) (g : MoView)
    (th : ConcThreadState) : Prop where
  moCur : ViewBounded front th.moCur
  moAcq : ViewBounded front th.moAcq
  moRel : ViewBounded front th.moRel
  sGlobalSc : ViewBounded front g
  sHbCur : ViewBounded front th.sHbCur
  sHbAcq : ViewBounded front th.sHbAcq
  sHbRel : ViewBounded front th.sHbRel

theorem scFrontier_mono {front front' : AllocAddr → DenseTime}
    (hmono : ∀ k, DenseTime.le (front k) (front' k) = true) {g : MoView}
    {th : ConcThreadState} (h : ScFrontier front g th) :
    ScFrontier front' g th :=
  ⟨viewBounded_mono hmono h.moCur, viewBounded_mono hmono h.moAcq,
    viewBounded_mono hmono h.moRel, viewBounded_mono hmono h.sGlobalSc,
    viewBounded_mono hmono h.sHbCur, viewBounded_mono hmono h.sHbAcq,
    viewBounded_mono hmono h.sHbRel⟩

/-! ## 4. Top-Message Loads -/

/-- Under the SC frontier bounds, the `moCur` guard and the `Op-SC2'` guard
of a load hold at a top message, for every ordering. -/
theorem sc_load_guard_at_top (ord : AtomicOrdering)
    {front : AllocAddr → DenseTime} {g : MoView} {th : ConcThreadState}
    {addr : AllocAddr} {msgs : List AtomicMsgInterval}
    {mTop : AtomicMsgInterval}
    (hfr : ScFrontier front g th)
    (hfront : front addr = maxPoolToTs msgs)
    (htop : mTop.toTs = maxPoolToTs msgs) :
    DenseTime.le (moViewGet th.moCur addr) mTop.toTs = true ∧
    (if AtomicOrdering.beq ord .seqCst then
      DenseTime.le (moViewGet g addr) mTop.toTs &&
        DenseTime.le (moViewGet th.sHbCur addr) mTop.toTs
    else true) = true := by
  have h1 : DenseTime.le (moViewGet th.moCur addr) mTop.toTs = true := by
    rw [htop, ← hfront]; exact viewBounded_get hfr.moCur addr
  have h2 : DenseTime.le (moViewGet g addr) mTop.toTs = true := by
    rw [htop, ← hfront]; exact viewBounded_get hfr.sGlobalSc addr
  have h3 : DenseTime.le (moViewGet th.sHbCur addr) mTop.toTs = true := by
    rw [htop, ← hfront]; exact viewBounded_get hfr.sHbCur addr
  refine ⟨h1, ?_⟩
  cases ord with
  | seqCst =>
    change (DenseTime.le (moViewGet g addr) mTop.toTs &&
      DenseTime.le (moViewGet th.sHbCur addr) mTop.toTs) = true
    exact band_intro h2 h3
  | relaxed => rfl
  | release => rfl
  | acquire => rfl
  | acqRel => rfl

/-- The trusted machine rejects `Release` and `AcqRel` loads as undefined
before consulting any pool or view. -/
theorem sc_load_release_acqRel_rejected {tid aid off sz msgIdx : Nat}
    {ord : AtomicOrdering} (s : ConcurrentState) (th : ConcThreadState)
    (hord : ord = .release ∨ ord = .acqRel) :
    applyAtomicLoadOrc11 tid ord aid off sz msgIdx s th =
      some (.error .undefined) := by
  cases hord with
  | inl h => subst h; rfl
  | inr h => subst h; rfl

/-- Reading the top message is enabled under the SC frontier bounds: for
each load ordering the machine admits (`Relaxed`, `Acquire`, `SeqCst`),
`applyAtomicLoadOrc11` succeeds at a top message and returns its bytes. -/
theorem sc_load_enabled_at_top {tid aid off sz msgIdx : Nat}
    {ord : AtomicOrdering} {front : AllocAddr → DenseTime}
    {s : ConcurrentState} {th : ConcThreadState} {alloc : Allocation}
    {ex1 ex2 : AllocConcExtra} {reframed : Bool} {pool : AtomicPoolEntry}
    {mTop : AtomicMsgInterval}
    (hord : ord = .relaxed ∨ ord = .acquire ∨ ord = .seqCst)
    (hfr : ScFrontier front s.sGlobalSc th)
    (hfront : front (aid, off) = maxPoolToTs pool.msgs)
    (halloc : lookupLiveAllocRange s.mem aid off sz = some alloc)
    (hrace : applyAtomicReadRange tid th.hbClocks.hbCur off sz
      (getExtra s.concExtras aid) = .ok (ex1, reframed))
    (hprep : prepareAtomicPool alloc ex1 reframed off sz = (ex2, pool))
    (hmsg : listGet? pool.msgs msgIdx = some mTop)
    (htop : mTop.toTs = maxPoolToTs pool.msgs) :
    applyAtomicLoadOrc11 tid ord aid off sz msgIdx s th =
      some (.ok (mTop.bytes,
        setExtra s.concExtras (bumpHighWaterRange ex2 off sz mTop.toTs),
        (applyLoadViewUpdate ord (aid, off) mTop s.sGlobalSc th).1,
        (applyLoadViewUpdate ord (aid, off) mTop s.sGlobalSc th).2)) := by
  have h1 : DenseTime.le (moViewGet th.moCur (aid, off)) mTop.toTs
      = true := by
    rw [htop, ← hfront]; exact viewBounded_get hfr.moCur (aid, off)
  have h2 : DenseTime.le (moViewGet s.sGlobalSc (aid, off)) mTop.toTs
      = true := by
    rw [htop, ← hfront]; exact viewBounded_get hfr.sGlobalSc (aid, off)
  have h3 : DenseTime.le (moViewGet th.sHbCur (aid, off)) mTop.toTs
      = true := by
    rw [htop, ← hfront]; exact viewBounded_get hfr.sHbCur (aid, off)
  cases hord with
  | inl h =>
    subst h
    unfold Trusted.Concurrency.applyAtomicLoadOrc11
    simp only [halloc, hrace, hprep, hmsg, h1]
    rfl
  | inr hord' =>
    cases hord' with
    | inl h =>
      subst h
      unfold Trusted.Concurrency.applyAtomicLoadOrc11
      simp only [halloc, hrace, hprep, hmsg, h1]
      rfl
    | inr h =>
      subst h
      unfold Trusted.Concurrency.applyAtomicLoadOrc11
      simp only [halloc, hrace, hprep, hmsg, h1, h2, h3]
      rfl

/-! ## 5. Top-Message Stores -/

/-- Storing at a fresh top interval is enabled under the SC frontier
bounds: for each store ordering the machine admits (`Relaxed`, `Release`,
`SeqCst`), `applyAtomicStoreOrc11` succeeds at any interval `(fromTs, toTs]`
that starts at or above the pool frontier. -/
theorem sc_store_enabled_at_top {tid aid off sz : Nat}
    {ord : AtomicOrdering} {front : AllocAddr → DenseTime}
    {s : ConcurrentState} {th : ConcThreadState} {alloc : Allocation}
    {ex1 ex2 : AllocConcExtra} {reframed : Bool} {pool : AtomicPoolEntry}
    {fromTs toTs : DenseTime} {newBytes : List AllocByte}
    (hord : ord = .relaxed ∨ ord = .release ∨ ord = .seqCst)
    (hfr : ScFrontier front s.sGlobalSc th)
    (hfront : front (aid, off) = maxPoolToTs pool.msgs)
    (hlen : Nat.beq newBytes.length sz = true)
    (halloc : lookupLiveAllocRange s.mem aid off sz = some alloc)
    (hrace : applyAtomicWriteRange tid false th.hbClocks.hbCur off sz
      (getExtra s.concExtras aid) = .ok (ex1, reframed))
    (hprep : prepareAtomicPool alloc ex1 reframed off sz = (ex2, pool))
    (hfrom : DenseTime.le (maxPoolToTs pool.msgs) fromTs = true)
    (hlt : DenseTime.lt fromTs toTs = true) :
    applyAtomicStoreOrc11 tid ord aid off sz fromTs toTs newBytes s th =
      some (.ok
        ((commitAtomicStoreMsg ord aid off sz fromTs toTs newBytes s.mem
            ex2 pool s.sGlobalSc th).1,
         setExtra s.concExtras
           (commitAtomicStoreMsg ord aid off sz fromTs toTs newBytes s.mem
             ex2 pool s.sGlobalSc th).2.1,
         (commitAtomicStoreMsg ord aid off sz fromTs toTs newBytes s.mem
            ex2 pool s.sGlobalSc th).2.2.1,
         (commitAtomicStoreMsg ord aid off sz fromTs toTs newBytes s.mem
            ex2 pool s.sGlobalSc th).2.2.2)) := by
  have hg2 : DenseTime.lt (moViewGet th.moCur (aid, off)) toTs = true := by
    refine dt_le_lt_trans (dt_le_trans ?_ hfrom) hlt
    rw [← hfront]; exact viewBounded_get hfr.moCur (aid, off)
  have hg3 : disjointFromPool fromTs toTs pool.msgs = true :=
    disjointFromPool_above_top pool.msgs fromTs toTs hfrom
  have hg4 : DenseTime.lt (moViewGet s.sGlobalSc (aid, off)) toTs
      = true := by
    refine dt_le_lt_trans (dt_le_trans ?_ hfrom) hlt
    rw [← hfront]; exact viewBounded_get hfr.sGlobalSc (aid, off)
  cases hord with
  | inl h =>
    subst h
    unfold Trusted.Concurrency.applyAtomicStoreOrc11
    simp only [hlen, halloc, hrace, hprep, hlt, hg2, hg3]
    rfl
  | inr hord' =>
    cases hord' with
    | inl h =>
      subst h
      unfold Trusted.Concurrency.applyAtomicStoreOrc11
      simp only [hlen, halloc, hrace, hprep, hlt, hg2, hg3]
      rfl
    | inr h =>
      subst h
      unfold Trusted.Concurrency.applyAtomicStoreOrc11
      simp only [hlen, halloc, hrace, hprep, hlt, hg2, hg3, hg4]
      rfl

/-- A committed store keeps every view bounded by any frontier `front'`
that dominates the old frontier and admits the new timestamp at the
stored word. -/
theorem sc_store_preserves_sc_bounds (ord : AtomicOrdering)
    (aid : AllocId) (off sz : Nat) (fromTs toTs : DenseTime)
    (newBytes : List AllocByte) (mem : MemoryState) (ex : AllocConcExtra)
    (pool : AtomicPoolEntry) {front front' : AllocAddr → DenseTime}
    {g : MoView} {th : ConcThreadState}
    (hfr : ScFrontier front g th)
    (hmono : ∀ k, DenseTime.le (front k) (front' k) = true)
    (hnew : DenseTime.le toTs (front' (aid, off)) = true) :
    ScFrontier front'
      (commitAtomicStoreMsg ord aid off sz fromTs toTs newBytes mem ex
        pool g th).2.2.2
      (commitAtomicStoreMsg ord aid off sz fromTs toTs newBytes mem ex
        pool g th).2.2.1 := by
  have h : ScFrontier front' g th := scFrontier_mono hmono hfr
  have hg : ViewBounded front' (moViewSet g (aid, off) toTs) :=
    viewBounded_set h.sGlobalSc hnew
  cases ord
  case seqCst =>
    exact ⟨viewBounded_set h.moCur hnew, h.moAcq, h.moRel, hg,
      viewBounded_set (viewBounded_join h.sHbCur hg) hnew, h.sHbAcq,
      h.sHbRel⟩
  all_goals
    exact ⟨viewBounded_set h.moCur hnew, h.moAcq, h.moRel, h.sGlobalSc,
      h.sHbCur, h.sHbAcq, h.sHbRel⟩

/-! ## 6. Fences -/

/-- Every fence ordering other than `Relaxed` steps successfully. -/
theorem sc_fence_enabled {ord : AtomicOrdering} (hord : ord ≠ .relaxed)
    (g : MoView) (th : ConcThreadState) :
    ∃ r, applyFenceOrc11 ord g th = .ok r := by
  cases ord with
  | relaxed => exact absurd rfl hord
  | release => exact ⟨_, rfl⟩
  | acquire => exact ⟨_, rfl⟩
  | acqRel => exact ⟨_, rfl⟩
  | seqCst => exact ⟨_, rfl⟩

/-- `applyFenceOrc11` preserves the SC frontier bounds at every ordering,
including `SeqCst`, whose fence joins `sGlobalSc` into the thread views. -/
theorem sc_fence_preserves_sc_bounds {ord : AtomicOrdering}
    {front : AllocAddr → DenseTime} {g g' : MoView}
    {th th' : ConcThreadState}
    (hfr : ScFrontier front g th)
    (hstep : applyFenceOrc11 ord g th = .ok (th', g')) :
    ScFrontier front g' th' := by
  have hmc : ViewBounded front (moViewJoin th.moCur th.moAcq) :=
    viewBounded_join hfr.moCur hfr.moAcq
  have hsc : ViewBounded front (moViewJoin th.sHbCur th.sHbAcq) :=
    viewBounded_join hfr.sHbCur hfr.sHbAcq
  cases ord with
  | relaxed => exact nomatch hstep
  | acquire =>
    injection hstep with hstep
    injection hstep with hth hg
    subst hth; subst hg
    exact ⟨hmc, hfr.moAcq, hfr.moRel, hfr.sGlobalSc, hsc, hfr.sHbAcq,
      hfr.sHbRel⟩
  | release =>
    injection hstep with hstep
    injection hstep with hth hg
    subst hth; subst hg
    exact ⟨hfr.moCur, hfr.moAcq, hfr.moCur, hfr.sGlobalSc, hfr.sHbCur,
      hfr.sHbAcq, hfr.sHbCur⟩
  | acqRel =>
    injection hstep with hstep
    injection hstep with hth hg
    subst hth; subst hg
    exact ⟨hmc, hfr.moAcq, hmc, hfr.sGlobalSc, hsc, hfr.sHbAcq, hsc⟩
  | seqCst =>
    injection hstep with hstep
    injection hstep with hth hg
    subst hth; subst hg
    have hg' : ViewBounded front
        (moViewJoin g (moViewJoin th.moCur th.moAcq)) :=
      viewBounded_join hfr.sGlobalSc hmc
    have hsc' : ViewBounded front
        (moViewJoin (moViewJoin th.sHbCur th.sHbAcq)
          (moViewJoin g (moViewJoin th.moCur th.moAcq))) :=
      viewBounded_join hsc hg'
    exact ⟨hg', hfr.moAcq, hg', hg', hsc', hfr.sHbAcq, hsc'⟩

/-! ## 7. Clock Embedding into the Vendored Miri `VClock` -/

/-- The vendored Miri global state runs without weak-memory emulation, so
atomic accesses read and write flat memory. -/
def MiriScGlobal (g : Miri.Concurrency.GlobalState) : Prop :=
  g.weakMemory = false

theorem miriScGlobal_initial (trackOutdatedLoads : Bool) :
    MiriScGlobal
      (Miri.Concurrency.GlobalState.initial trackOutdatedLoads false) :=
  rfl

/-- Decoded per-thread times of a vendored Miri vector clock. The packed
read/retag bit of each `VTimestamp` is dropped. -/
def miriClockTimes (vc : Miri.Concurrency.VClock) : HbClock :=
  vc.asList.map (fun t => t.time)

/-- Clock embedding: the trusted `HbClock` `hb` is pointwise at or below
the decoded times of the Miri clock `vc` (absent entries are `0` on both
sides). -/
def HbLeMiriVClock (hb : HbClock) (vc : Miri.Concurrency.VClock) : Prop :=
  hbLe hb (miriClockTimes vc) = true

private theorem hbLeAux_refl : ∀ c : HbClock, hbLeAux c c = true
  | [] => rfl
  | x :: xs =>
    band_intro (Nat.ble_eq_true_of_le (Nat.le_refl x)) (hbLeAux_refl xs)

private theorem hbLeAux_of_nil :
    ∀ (xs zs : HbClock), hbLeAux xs [] = true → hbLeAux xs zs = true
  | [], _, _ => rfl
  | _ :: _, [], h => h
  | x :: xs, z :: zs, h => by
    have hx : x = 0 := Nat.eq_of_beq_eq_true (band_left h)
    subst hx
    exact band_intro (Nat.ble_eq_true_of_le (Nat.zero_le z))
      (hbLeAux_of_nil xs zs (band_right h))

private theorem hbLeAux_trans :
    ∀ (a b c : HbClock), hbLeAux a b = true → hbLeAux b c = true →
      hbLeAux a c = true
  | [], _, _, _, _ => rfl
  | x :: xs, [], c, h1, _ => hbLeAux_of_nil (x :: xs) c h1
  | x :: xs, y :: ys, [], h1, h2 => by
    have hy : y = 0 := Nat.eq_of_beq_eq_true (band_left h2)
    subst hy
    have hx : x = 0 :=
      Nat.eq_zero_of_le_zero (Nat.le_of_ble_eq_true (band_left h1))
    subst hx
    exact band_intro rfl
      (hbLeAux_trans xs ys [] (band_right h1) (band_right h2))
  | x :: xs, y :: ys, z :: zs, h1, h2 =>
    band_intro
      (Nat.ble_eq_true_of_le
        (Nat.le_trans (Nat.le_of_ble_eq_true (band_left h1))
          (Nat.le_of_ble_eq_true (band_left h2))))
      (hbLeAux_trans xs ys zs (band_right h1) (band_right h2))

private theorem nat_max_le {x y z : Nat} (hx : x ≤ z) (hy : y ≤ z) :
    Nat.max x y ≤ z :=
  Nat.max_le.mpr ⟨hx, hy⟩

/-- `hbJoin` is below every common upper bound of its operands. -/
private theorem hbLeAux_join :
    ∀ (a b c : HbClock), hbLeAux a c = true → hbLeAux b c = true →
      hbLeAux (hbJoin a b) c = true
  | [], _, _, _, hb => hb
  | _ :: _, [], _, ha, _ => ha
  | x :: xs, y :: ys, [], ha, hb => by
    have hx : x = 0 := Nat.eq_of_beq_eq_true (band_left ha)
    have hy : y = 0 := Nat.eq_of_beq_eq_true (band_left hb)
    subst hx; subst hy
    exact band_intro rfl
      (hbLeAux_join xs ys [] (band_right ha) (band_right hb))
  | x :: xs, y :: ys, z :: zs, ha, hb =>
    band_intro
      (Nat.ble_eq_true_of_le
        (nat_max_le (Nat.le_of_ble_eq_true (band_left ha))
          (Nat.le_of_ble_eq_true (band_left hb))))
      (hbLeAux_join xs ys zs (band_right ha) (band_right hb))

/-- Reflexivity: the decoded times of a Miri clock embed into that clock. -/
theorem hbLeMiriVClock_refl (vc : Miri.Concurrency.VClock) :
    HbLeMiriVClock (miriClockTimes vc) vc :=
  hbLeAux_refl (miriClockTimes vc)

/-- The empty trusted clock embeds into every Miri clock. -/
theorem hbLeMiriVClock_nil (vc : Miri.Concurrency.VClock) :
    HbLeMiriVClock [] vc :=
  rfl

/-- The embedding is monotone in the Miri clock, ordered by decoded
times. -/
theorem hbLeMiriVClock_mono {hb : HbClock}
    {vc vc' : Miri.Concurrency.VClock} (h : HbLeMiriVClock hb vc)
    (hle : hbLe (miriClockTimes vc) (miriClockTimes vc') = true) :
    HbLeMiriVClock hb vc' :=
  hbLeAux_trans hb (miriClockTimes vc) (miriClockTimes vc') h hle

/-- Join preservation against a common Miri upper bound: if `a` and `b`
both embed into `vc`, so does `hbJoin a b`. -/
theorem hbLeMiriVClock_hbJoin {a b : HbClock}
    {vc : Miri.Concurrency.VClock} (ha : HbLeMiriVClock a vc)
    (hb : HbLeMiriVClock b vc) : HbLeMiriVClock (hbJoin a b) vc :=
  hbLeAux_join a b (miriClockTimes vc) ha hb

/-- Join preservation: if `a` embeds into `va` and `b` into `vb`, then
`hbJoin a b` embeds into any Miri clock `vj` whose decoded times dominate
those of `va` and `vb`. The two domination hypotheses are what a join on
the Miri side has to provide; they are not established here for the
vendored `VClock.join`. -/
theorem hbLeMiriVClock_join {a b : HbClock}
    {va vb vj : Miri.Concurrency.VClock} (ha : HbLeMiriVClock a va)
    (hb : HbLeMiriVClock b vb)
    (hva : hbLe (miriClockTimes va) (miriClockTimes vj) = true)
    (hvb : hbLe (miriClockTimes vb) (miriClockTimes vj) = true) :
    HbLeMiriVClock (hbJoin a b) vj :=
  hbLeMiriVClock_hbJoin (hbLeMiriVClock_mono ha hva)
    (hbLeMiriVClock_mono hb hvb)

end Anneal.MirCorrespondence.ConcMiriScSim
