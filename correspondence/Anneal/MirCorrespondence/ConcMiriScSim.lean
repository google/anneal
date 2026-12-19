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

/-!
# Miri SC Simulation: Top-Message Steps, SC Runs, and Data Races
(`Anneal.MirCorrespondence.ConcMiriScSim`)

Pass-2 groundwork for relating the operational `ORC11` + `Op-SC2'` machine
(`Trusted.Concurrency`) to the vendored Miri concurrency model
(`Miri.Concurrency`) with weak-memory emulation disabled
(`weakMemory := false`). In that configuration Miri reads and writes flat
memory, so the trusted machine is driven along its sequentially consistent
runs: every access uses the message at the top of the pool.

Sections 1-7 (Step 1) are single-step groundwork. Sections 8-13 (Step 2)
add frontier preservation by loads, RMW and compare-exchange at the top
message, an invariant preserved along finite SC runs of one atomic word,
and a comparison of the non-atomic race guards with the vendored detector.

## What Is Proved (kernel-checked)

### Step 1 (Sections 1-7)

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

### Step 2 (Sections 8-13)

7. **Message view bounds and loads** (`MsgViewsBounded`,
   `sc_load_preserves_sc_bounds`): when the message that is read has a
   timestamp and release views bounded by the frontier,
   `applyLoadViewUpdate` keeps `ScFrontier` at every ordering.
8. **Top-message RMW** (`sc_rmw_enabled_at_top`,
   `sc_rmw_preserves_sc_bounds`, `commitAtomicRmwMsg_append`,
   `sc_append_keeps_word_in_bounds`): at all five orderings, reading the
   top message and extending it by a fresh top interval makes
   `applyAtomicRmwOrc11` succeed. The commit goes through
   `appendAtomicMsg`, so it updates the flat `Allocation.bytes`,
   re-establishes `ScPoolInvariant`, and keeps `ScFrontier` under the
   advanced frontier.
9. **Top-message compare-exchange** (`sc_cas_enabled_at_top_succ`,
   `sc_cas_enabled_at_top_fail`, `sc_cas_preserves_sc_bounds`): for every
   success ordering and every failure ordering the machine admits
   (`Relaxed`, `Acquire`, `SeqCst`), weak or strong, a matching exchange
   commits the RMW message, and a mismatching or spuriously failing one
   applies the load view update at the failure ordering. Both outcomes
   keep `ScFrontier`.
10. **SC runs of one atomic word** (`ScOpStep`, `ScRun`, `ScWordInv`,
    `sc_step_preserves_inv`, `sc_run_preserves_inv`,
    `sc_run_top_carries_flat_bytes`, `scWordInv_seed`): `ScOpStep` covers
    top-message load, store, RMW, compare-exchange success and failure,
    and fence, by any thread, with post-states given by the trusted view
    updates and commits. `ScWordInv` bundles flat-memory agreement,
    `ScPoolInvariant`, the bound on message views, and `ScFrontier` for
    every thread. It holds for a freshly seeded pool and is preserved, by
    induction, along every finite `ScRun`.
11. **Non-atomic data races** (`miriVClock_le_of_times_le`,
    `naReadGuard_of_ok`, `naWriteGuard_of_ok`,
    `miri_na_write_ok_of_anneal_guard`,
    `miri_na_read_no_race_of_anneal_guard`,
    `race_miriSc_implies_race_annealConc_write`,
    `race_miriSc_implies_race_annealConc_read`): the vendored `VClock.le`
    holds whenever the decoded times are ordered by `hbLe`. If the trusted
    thread clock embeds into the Miri clock (`HbLeMiriVClock`), the Miri
    cell records no more than the trusted cell (`MiriCellBelow`), and the
    trusted per-byte guard passes, then the vendored
    `nonAtomicWriteDetect` returns `.ok` and `nonAtomicReadDetect` does not
    return `.race`. Contrapositively, a race reported by the vendored
    detector makes `applyNaWriteRange` / `applyNaReadRange` starting at
    that byte fail.

## What Is NOT Proved Here

- **The vendored `VClock.join` and `VClock.index`.** `hbLeMiriVClock_join`
  takes as hypotheses that the target Miri clock dominates both operands,
  and the race theorems take the read-back property `MiriIndexDecodes` as
  a hypothesis. Both vendored operations are built from definitions that
  are private to `Miri.Concurrency.VectorClock` and use well-founded
  recursion, and that module exports no lemma about them.
- **Read tagging.** `nonAtomicReadDetect` compares against the clock
  returned by `VClock.applyReadType`. The read theorems assume the
  embedding for that tagged clock; that tagging preserves decoded times is
  not proved, for the same reason.
- **Maintenance of the cell and clock relations.** `MiriCellBelow` and
  `HbLeMiriVClock` are hypotheses of the race theorems. That the two
  detectors keep them related along a run is not proved.
- **Whole ranges.** `naReadGuard_of_ok` and `naWriteGuard_of_ok` extract
  the guard at the first byte of a nonempty range only.
- **Lifting `ScOpStep` from the machine.** `ScOpStep` is stated over
  `ScState`, an abstraction of one atomic word, and takes the trusted
  commit functions as given. The `sc_*_enabled_at_top` theorems identify
  those post-states with the outputs of `applyAtomic*Orc11`, but no
  theorem yet derives an `ScOpStep` from a `ConcurrentState` transition:
  that `prepareAtomicPool` returns the pool written by the previous step
  (`pool.msgs = σ.msgs`, and `hpoolW` for the write side of a
  compare-exchange) is an explicit hypothesis, and other atomic words and
  non-atomic writes to the word are outside the relation.
- **Layer checks.** Allocation lookup (`lookupLiveAllocRange`), the atomic
  race detector (`applyAtomicReadRange` / `applyAtomicWriteRange`), and
  pool preparation (`prepareAtomicPool`) are explicit hypotheses of the
  enabledness theorems.
- **No relation to a Miri run.** Nothing here relates a `ConcurrentState`
  to a `Miri.Concurrency.GlobalState` beyond the clock embedding, the
  per-cell race comparison, and the configuration predicate
  `MiriScGlobal`.

## Queued after `T2`

The `FutexRuntime` wait/wake simulation, and lifting `ScOpStep` to full
`ConcStepV2` MIR instruction steps.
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
  Anneal.MirCorrespondence.ConcRc11Sim.EntriesSat (fun k t => DenseTime.le t (front k) = true) v

theorem viewBounded_get {front : AllocAddr → DenseTime} {v : MoView}
    (h : ViewBounded front v) (x : AllocAddr) :
    DenseTime.le (moViewGet v x) (front x) = true := by
  cases Anneal.MirCorrespondence.ConcRc11Sim.moViewGet_sat v x h with
  | inl h0 => rw [h0]; exact dt_bot_le _
  | inr hq => exact hq

theorem viewBounded_set {front : AllocAddr → DenseTime} {v : MoView}
    {a : AllocAddr} {t : DenseTime} (hv : ViewBounded front v)
    (ht : DenseTime.le t (front a) = true) :
    ViewBounded front (moViewSet v a t) :=
  Anneal.MirCorrespondence.ConcRc11Sim.moViewSet_sat v a t hv ht

theorem viewBounded_join {front : AllocAddr → DenseTime} {v1 v2 : MoView}
    (h1 : ViewBounded front v1) (h2 : ViewBounded front v2) :
    ViewBounded front (moViewJoin v1 v2) :=
  Anneal.MirCorrespondence.ConcRc11Sim.moViewJoin_sat v1 v2 h1 h2

theorem viewBounded_mono {front front' : AllocAddr → DenseTime}
    (hmono : ∀ k, DenseTime.le (front k) (front' k) = true) {v : MoView}
    (h : ViewBounded front v) : ViewBounded front' v :=
  Anneal.MirCorrespondence.ConcRc11Sim.entriesSat_mono (fun k _ ht => dt_le_trans ht (hmono k)) v h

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
  cases ord with
  | seqCst =>
    exact ⟨viewBounded_set h.moCur hnew, h.moAcq, h.moRel, hg,
      viewBounded_set (viewBounded_join h.sHbCur hg) hnew, h.sHbAcq,
      h.sHbRel⟩
  | relaxed =>
    exact ⟨viewBounded_set h.moCur hnew, h.moAcq, h.moRel, h.sGlobalSc,
      h.sHbCur, h.sHbAcq, h.sHbRel⟩
  | acquire =>
    exact ⟨viewBounded_set h.moCur hnew, h.moAcq, h.moRel, h.sGlobalSc,
      h.sHbCur, h.sHbAcq, h.sHbRel⟩
  | release =>
    exact ⟨viewBounded_set h.moCur hnew, h.moAcq, h.moRel, h.sGlobalSc,
      h.sHbCur, h.sHbAcq, h.sHbRel⟩
  | acqRel =>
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

/-! ## 8. Message View Bounds and Frontier Preservation by Loads -/

/-- Every message in the list publishes release views bounded by `front`. -/
def MsgViewsBounded (front : AllocAddr → DenseTime) :
    List AtomicMsgInterval → Prop
  | [] => True
  | m :: ms =>
    (ViewBounded front m.relMoView ∧ ViewBounded front m.sRel) ∧
      MsgViewsBounded front ms

theorem msgViewsBounded_mono {front front' : AllocAddr → DenseTime}
    (hmono : ∀ k, DenseTime.le (front k) (front' k) = true) :
    ∀ ms : List AtomicMsgInterval,
      MsgViewsBounded front ms → MsgViewsBounded front' ms
  | [], _ => True.intro
  | _ :: ms, h =>
    And.intro
      (And.intro (viewBounded_mono hmono (And.left (And.left h)))
        (viewBounded_mono hmono (And.right (And.left h))))
      (msgViewsBounded_mono hmono ms (And.right h))

theorem msgViewsBounded_append {front : AllocAddr → DenseTime}
    (n : AtomicMsgInterval)
    (hn : ViewBounded front n.relMoView ∧ ViewBounded front n.sRel) :
    ∀ ms : List AtomicMsgInterval,
      MsgViewsBounded front ms → MsgViewsBounded front (ms ++ [n])
  | [], _ => And.intro hn True.intro
  | _ :: ms, h =>
    And.intro (And.left h) (msgViewsBounded_append n hn ms (And.right h))

theorem msgViewsBounded_get {front : AllocAddr → DenseTime} :
    ∀ (ms : List AtomicMsgInterval) (idx : Nat) (m : AtomicMsgInterval),
      MsgViewsBounded front ms → listGet? ms idx = some m →
      ViewBounded front m.relMoView ∧ ViewBounded front m.sRel
  | [], _, _, _, h => nomatch h
  | _ :: _, 0, _, hb, h => by
    injection h with h
    subst h
    exact And.left hb
  | _ :: ms, idx + 1, m, hb, h =>
    msgViewsBounded_get ms idx m (And.right hb) h

private theorem viewBounded_ite {front : AllocAddr → DenseTime} {c : Bool}
    {a b : MoView} (ha : ViewBounded front a) (hb : ViewBounded front b) :
    ViewBounded front (if c then a else b) := by
  cases c with
  | true => exact ha
  | false => exact hb

/-- A load of a message whose timestamp and release views are bounded by
the frontier keeps every view bounded by the frontier, at every ordering.
This is the bound on message views that Step 1 left open. -/
theorem sc_load_preserves_sc_bounds (ord : AtomicOrdering)
    (addr : AllocAddr) (msg : AtomicMsgInterval)
    {front : AllocAddr → DenseTime} {g : MoView} {th : ConcThreadState}
    (hfr : ScFrontier front g th)
    (hmo : ViewBounded front msg.relMoView)
    (hs : ViewBounded front msg.sRel)
    (hts : DenseTime.le msg.toTs (front addr) = true) :
    ScFrontier front (applyLoadViewUpdate ord addr msg g th).2
      (applyLoadViewUpdate ord addr msg g th).1 := by
  have hcur : ViewBounded front (moViewSet th.moCur addr msg.toTs) :=
    viewBounded_set hfr.moCur hts
  have hacq : ViewBounded front (moViewJoin th.moAcq msg.relMoView) :=
    viewBounded_join hfr.moAcq hmo
  have hsacq : ViewBounded front (moViewJoin th.sHbAcq msg.sRel) :=
    viewBounded_join hfr.sHbAcq hs
  cases ord with
  | acquire =>
    exact ⟨viewBounded_join hcur hmo, hacq, hfr.moRel, hfr.sGlobalSc,
      viewBounded_join hfr.sHbCur hs, hsacq, hfr.sHbRel⟩
  | seqCst =>
    exact ⟨viewBounded_join hcur hmo, hacq, hfr.moRel,
      viewBounded_set hfr.sGlobalSc hts,
      viewBounded_set
        (viewBounded_join (viewBounded_join hfr.sHbCur hs) hfr.sGlobalSc)
        hts,
      hsacq, hfr.sHbRel⟩
  | relaxed =>
    exact ⟨hcur, hacq, hfr.moRel, hfr.sGlobalSc, hfr.sHbCur, hsacq,
      hfr.sHbRel⟩
  | release =>
    exact ⟨hcur, hacq, hfr.moRel, hfr.sGlobalSc, hfr.sHbCur, hsacq,
      hfr.sHbRel⟩
  | acqRel =>
    exact ⟨hcur, hacq, hfr.moRel, hfr.sGlobalSc, hfr.sHbCur, hsacq,
      hfr.sHbRel⟩

/-! ## 9. Top-Message RMW -/

/-- Whether an RMW at `ord` publishes the writer's current views. -/
noncomputable def rmwWritesRel (ord : AtomicOrdering) : Bool :=
  AtomicOrdering.beq ord .release || AtomicOrdering.beq ord .acqRel ||
    AtomicOrdering.beq ord .seqCst

/-- The message appended by `commitAtomicRmwMsg`, in terms of the reading
thread `th` and the post-state thread `th'`. -/
noncomputable def rmwMsgOf (ord : AtomicOrdering) (toTs : DenseTime)
    (msg : AtomicMsgInterval) (newBytes : List AllocByte)
    (th th' : ConcThreadState) : AtomicMsgInterval :=
  { fromTs := msg.toTs, toTs := toTs, bytes := newBytes
    relMoView := moViewJoin msg.relMoView
      (if rmwWritesRel ord then th'.moCur else th.moRel)
    relHbClock := hbJoin msg.relHbClock
      (if rmwWritesRel ord then th'.hbClocks.hbCur
        else th.hbClocks.hbFenceRel)
    sRel := moViewJoin msg.sRel
      (if rmwWritesRel ord then th'.sHbCur else th.sHbRel) }

/-- `commitAtomicRmwMsg` appends `rmwMsgOf` through `appendAtomicMsg`. -/
theorem commitAtomicRmwMsg_append (ord : AtomicOrdering) (aid : AllocId)
    (off sz : Nat) (toTs : DenseTime) (msg : AtomicMsgInterval)
    (newBytes : List AllocByte) (mem : MemoryState) (ex : AllocConcExtra)
    (pool : AtomicPoolEntry) (g : MoView) (th : ConcThreadState) :
    (commitAtomicRmwMsg ord aid off sz toTs msg newBytes mem ex pool g
        th).1 =
      (appendAtomicMsg aid off sz
        (rmwMsgOf ord toTs msg newBytes th
          (commitAtomicRmwMsg ord aid off sz toTs msg newBytes mem ex pool
            g th).2.2.1) mem ex pool).1 ∧
    (commitAtomicRmwMsg ord aid off sz toTs msg newBytes mem ex pool g
        th).2.1 =
      (appendAtomicMsg aid off sz
        (rmwMsgOf ord toTs msg newBytes th
          (commitAtomicRmwMsg ord aid off sz toTs msg newBytes mem ex pool
            g th).2.2.1) mem ex pool).2 := by
  cases ord <;> exact ⟨rfl, rfl⟩

/-- Reading the top message and extending it by a fresh top interval
`(mTop.toTs, toTs]` is enabled under the SC frontier bounds at all five
orderings: `applyAtomicRmwOrc11` succeeds and returns the top message
bytes together with the `commitAtomicRmwMsg` post-state. -/
theorem sc_rmw_enabled_at_top {tid aid off sz msgIdx : Nat}
    (ord : AtomicOrdering) {front : AllocAddr → DenseTime}
    {s : ConcurrentState} {th : ConcThreadState} {alloc : Allocation}
    {ex1 ex2 : AllocConcExtra} {reframed : Bool} {pool : AtomicPoolEntry}
    {mTop : AtomicMsgInterval} {toTs : DenseTime}
    {newBytes : List AllocByte}
    {computeNext : List AllocByte → Except FaultKind (List AllocByte)}
    (hfr : ScFrontier front s.sGlobalSc th)
    (hfront : front (aid, off) = maxPoolToTs pool.msgs)
    (halloc : lookupLiveAllocRange s.mem aid off sz = some alloc)
    (hrace : applyAtomicWriteRange tid true th.hbClocks.hbCur off sz
      (getExtra s.concExtras aid) = .ok (ex1, reframed))
    (hprep : prepareAtomicPool alloc ex1 reframed off sz = (ex2, pool))
    (hmsg : listGet? pool.msgs msgIdx = some mTop)
    (htop : mTop.toTs = maxPoolToTs pool.msgs)
    (hlt : DenseTime.lt mTop.toTs toTs = true)
    (hnext : computeNext mTop.bytes = .ok newBytes)
    (hlen : Nat.beq newBytes.length sz = true) :
    applyAtomicRmwOrc11 tid ord aid off sz msgIdx toTs computeNext s th =
      some (.ok (mTop.bytes,
        (commitAtomicRmwMsg ord aid off sz toTs mTop newBytes s.mem ex2
            pool s.sGlobalSc th).1,
        setExtra s.concExtras
          (commitAtomicRmwMsg ord aid off sz toTs mTop newBytes s.mem ex2
            pool s.sGlobalSc th).2.1,
        (commitAtomicRmwMsg ord aid off sz toTs mTop newBytes s.mem ex2
            pool s.sGlobalSc th).2.2.1,
        (commitAtomicRmwMsg ord aid off sz toTs mTop newBytes s.mem ex2
            pool s.sGlobalSc th).2.2.2)) := by
  have h1 : DenseTime.le (moViewGet th.moCur (aid, off)) mTop.toTs
      = true := by
    rw [htop, ← hfront]; exact viewBounded_get hfr.moCur (aid, off)
  have h2 : DenseTime.le (moViewGet s.sGlobalSc (aid, off)) mTop.toTs
      = true := by
    rw [htop, ← hfront]; exact viewBounded_get hfr.sGlobalSc (aid, off)
  have h3 : DenseTime.le (moViewGet th.sHbCur (aid, off)) mTop.toTs
      = true := by
    rw [htop, ← hfront]; exact viewBounded_get hfr.sHbCur (aid, off)
  have h4 : DenseTime.lt (moViewGet s.sGlobalSc (aid, off)) toTs = true :=
    dt_le_lt_trans h2 hlt
  have hdisj : disjointFromPool mTop.toTs toTs pool.msgs = true :=
    disjointFromPool_above_top pool.msgs mTop.toTs toTs
      (by rw [htop]; exact dt_le_refl _)
  cases ord with
  | seqCst =>
    unfold Trusted.Concurrency.applyAtomicRmwOrc11
    simp only [halloc, hrace, hprep, hmsg, h1, h2, h3, h4, hlt, hdisj,
      hnext, hlen]
    rfl
  | relaxed =>
    unfold Trusted.Concurrency.applyAtomicRmwOrc11
    simp only [halloc, hrace, hprep, hmsg, h1, hlt, hdisj, hnext, hlen]
    rfl
  | acquire =>
    unfold Trusted.Concurrency.applyAtomicRmwOrc11
    simp only [halloc, hrace, hprep, hmsg, h1, hlt, hdisj, hnext, hlen]
    rfl
  | release =>
    unfold Trusted.Concurrency.applyAtomicRmwOrc11
    simp only [halloc, hrace, hprep, hmsg, h1, hlt, hdisj, hnext, hlen]
    rfl
  | acqRel =>
    unfold Trusted.Concurrency.applyAtomicRmwOrc11
    simp only [halloc, hrace, hprep, hmsg, h1, hlt, hdisj, hnext, hlen]
    rfl

/-- A committed RMW keeps every view bounded by any frontier `front'` that
dominates the old one and admits the new timestamp at the word, at all
five orderings. The read message must publish views bounded by the old
frontier. -/
theorem sc_rmw_preserves_sc_bounds (ord : AtomicOrdering) (aid : AllocId)
    (off sz : Nat) (toTs : DenseTime) (msg : AtomicMsgInterval)
    (newBytes : List AllocByte) (mem : MemoryState) (ex : AllocConcExtra)
    (pool : AtomicPoolEntry) {front front' : AllocAddr → DenseTime}
    {g : MoView} {th : ConcThreadState}
    (hfr : ScFrontier front g th)
    (hmo : ViewBounded front msg.relMoView)
    (hs : ViewBounded front msg.sRel)
    (hmono : ∀ k, DenseTime.le (front k) (front' k) = true)
    (hnew : DenseTime.le toTs (front' (aid, off)) = true) :
    ScFrontier front'
      (commitAtomicRmwMsg ord aid off sz toTs msg newBytes mem ex pool g
        th).2.2.2
      (commitAtomicRmwMsg ord aid off sz toTs msg newBytes mem ex pool g
        th).2.2.1 := by
  have h : ScFrontier front' g th := scFrontier_mono hmono hfr
  have hm : ViewBounded front' msg.relMoView := viewBounded_mono hmono hmo
  have hs' : ViewBounded front' msg.sRel := viewBounded_mono hmono hs
  have hacq : ViewBounded front' (moViewJoin th.moAcq msg.relMoView) :=
    viewBounded_join h.moAcq hm
  have hsacq : ViewBounded front' (moViewJoin th.sHbAcq msg.sRel) :=
    viewBounded_join h.sHbAcq hs'
  have hg : ViewBounded front' (moViewSet g (aid, off) toTs) :=
    viewBounded_set h.sGlobalSc hnew
  have hrd : ViewBounded front'
      (moViewSet (moViewJoin th.moCur msg.relMoView) (aid, off) toTs) :=
    viewBounded_set (viewBounded_join h.moCur hm) hnew
  have hsrd : ViewBounded front' (moViewJoin th.sHbCur msg.sRel) :=
    viewBounded_join h.sHbCur hs'
  cases ord with
  | acquire =>
    exact ⟨hrd, hacq, h.moRel, h.sGlobalSc, hsrd, hsacq, h.sHbRel⟩
  | acqRel =>
    exact ⟨hrd, hacq, h.moRel, h.sGlobalSc, hsrd, hsacq, h.sHbRel⟩
  | seqCst =>
    exact ⟨hrd, hacq, h.moRel, hg,
      viewBounded_set (viewBounded_join hsrd hg) hnew, hsacq, h.sHbRel⟩
  | relaxed =>
    exact ⟨viewBounded_set h.moCur hnew, hacq, h.moRel, h.sGlobalSc,
      h.sHbCur, hsacq, h.sHbRel⟩
  | release =>
    exact ⟨viewBounded_set h.moCur hnew, hacq, h.moRel, h.sGlobalSc,
      h.sHbCur, hsacq, h.sHbRel⟩

private theorem le_length_take_append :
    ∀ (orig : List AllocByte) (off : Nat) (tail : List AllocByte),
      off ≤ orig.length → off ≤ (orig.take off ++ tail).length
  | _, 0, _, _ => Nat.zero_le _
  | [], _ + 1, _, h => absurd h (Nat.not_succ_le_zero _)
  | _ :: orig, off + 1, tail, h =>
    Nat.succ_le_succ
      (le_length_take_append orig off tail (Nat.le_of_succ_le_succ h))

private theorem le_length_spliceBytes (orig : List AllocByte) (off : Nat)
    (rep : List AllocByte) (h : off ≤ orig.length) :
    off ≤ (spliceBytes orig off rep).length := by
  unfold spliceBytes
  rw [List.append_assoc]
  exact le_length_take_append orig off _ h

/-- `sc_append_updates_top_and_flat_bytes`, additionally keeping the word
offset inside the updated allocation so the append can be iterated. -/
theorem sc_append_keeps_word_in_bounds {aid : AllocId} {off sz : Nat}
    {mem : MemoryState} {ex : AllocConcExtra} {alloc : Allocation}
    {pool : AtomicPoolEntry} {newMsg : AtomicMsgInterval}
    (hinv : ScPoolInvariant alloc off sz pool.msgs)
    (hfrom : DenseTime.le (maxPoolToTs pool.msgs) newMsg.fromTs = true)
    (hlt : DenseTime.lt newMsg.fromTs newMsg.toTs = true)
    (hfind : findAllocation aid mem.allocations = some alloc)
    (hlen : newMsg.bytes.length = sz)
    (hoff : off ≤ alloc.bytes.length) :
    ∃ alloc',
      findAllocation aid
        (appendAtomicMsg aid off sz newMsg mem ex pool).1.allocations =
          some alloc' ∧
      off ≤ alloc'.bytes.length ∧
      flatWord alloc' off sz = newMsg.bytes ∧
      ScPoolInvariant alloc' off sz (pool.msgs ++ [newMsg]) := by
  have htop : DenseTime.lt (maxPoolToTs pool.msgs) newMsg.toTs = true :=
    dt_le_lt_trans hfrom hlt
  have hfind' : findAllocation aid
      (appendAtomicMsg aid off sz newMsg mem ex pool).1.allocations =
      some { alloc with
        bytes := spliceBytes alloc.bytes off newMsg.bytes } := by
    rw [appendAtomicMsg_mem_top htop]
    exact findAllocation_map_splice aid off newMsg.bytes mem.allocations
      alloc hfind
  cases (sc_append_updates_top_and_flat_bytes (ex := ex) hinv hfrom hlt
    hfind hlen hoff).2.2 with
  | intro alloc' h =>
    have he : alloc' = { alloc with
        bytes := spliceBytes alloc.bytes off newMsg.bytes } :=
      Option.some.inj (h.1.symm.trans hfind')
    refine ⟨alloc', h.1, ?_, h.2.1, h.2.2⟩
    rw [he]
    exact le_length_spliceBytes alloc.bytes off newMsg.bytes hoff

/-! ## 10. Top-Message Compare-Exchange -/

private theorem loadOrd_cases {P : AtomicOrdering → Prop}
    {ord : AtomicOrdering}
    (hord : ord = .relaxed ∨ ord = .acquire ∨ ord = .seqCst)
    (h1 : P .relaxed) (h2 : P .acquire) (h3 : P .seqCst) : P ord := by
  cases hord with
  | inl h => subst h; exact h1
  | inr h =>
    cases h with
    | inl h => subst h; exact h2
    | inr h => subst h; exact h3

/-- A successful compare-exchange at the top message is enabled under the
SC frontier bounds for every success ordering and every failure ordering
the machine admits (`Relaxed`, `Acquire`, `SeqCst`), weak or strong: with
no spurious failure and matching bytes, `applyAtomicCasOrc11` commits the
RMW message at `(mTop.toTs, toTs]`. The pool prepared for the write side
must carry the same messages as the pool that was read (`hpoolW`). -/
theorem sc_cas_enabled_at_top_succ {isWeak : Bool}
    {tid aid off sz msgIdx : Nat} (succOrd : AtomicOrdering)
    {failOrd : AtomicOrdering} {front : AllocAddr → DenseTime}
    {s : ConcurrentState} {th : ConcThreadState} {alloc : Allocation}
    {ex1r ex2r ex1w ex2w : AllocConcExtra} {reframedR reframedW : Bool}
    {pool poolW : AtomicPoolEntry} {mTop : AtomicMsgInterval}
    {toTs : DenseTime} {newBytes : List AllocByte}
    {bytesMatch : List AllocByte → Except FaultKind Bool}
    (hfail : failOrd = .relaxed ∨ failOrd = .acquire ∨ failOrd = .seqCst)
    (hfr : ScFrontier front s.sGlobalSc th)
    (hfront : front (aid, off) = maxPoolToTs pool.msgs)
    (hlen : Nat.beq newBytes.length sz = true)
    (halloc : lookupLiveAllocRange s.mem aid off sz = some alloc)
    (hraceR : applyAtomicReadRange tid th.hbClocks.hbCur off sz
      (getExtra s.concExtras aid) = .ok (ex1r, reframedR))
    (hprepR : prepareAtomicPool alloc ex1r reframedR off sz = (ex2r, pool))
    (hmsg : listGet? pool.msgs msgIdx = some mTop)
    (htop : mTop.toTs = maxPoolToTs pool.msgs)
    (hmatch : bytesMatch mTop.bytes = .ok true)
    (hraceW : applyAtomicWriteRange tid true th.hbClocks.hbCur off sz
      ex2r = .ok (ex1w, reframedW))
    (hprepW : prepareAtomicPool alloc ex1w reframedW off sz =
      (ex2w, poolW))
    (hpoolW : poolW.msgs = pool.msgs)
    (hlt : DenseTime.lt mTop.toTs toTs = true) :
    applyAtomicCasOrc11 isWeak tid succOrd failOrd aid off sz msgIdx toTs
        false bytesMatch newBytes s th =
      some (.ok (true, mTop.bytes,
        (commitAtomicRmwMsg succOrd aid off sz toTs mTop newBytes s.mem
            ex2w poolW s.sGlobalSc th).1,
        setExtra s.concExtras
          (commitAtomicRmwMsg succOrd aid off sz toTs mTop newBytes s.mem
            ex2w poolW s.sGlobalSc th).2.1,
        (commitAtomicRmwMsg succOrd aid off sz toTs mTop newBytes s.mem
            ex2w poolW s.sGlobalSc th).2.2.1,
        (commitAtomicRmwMsg succOrd aid off sz toTs mTop newBytes s.mem
            ex2w poolW s.sGlobalSc th).2.2.2)) := by
  have h1 : DenseTime.le (moViewGet th.moCur (aid, off)) mTop.toTs
      = true := by
    rw [htop, ← hfront]; exact viewBounded_get hfr.moCur (aid, off)
  have h2 : DenseTime.le (moViewGet s.sGlobalSc (aid, off)) mTop.toTs
      = true := by
    rw [htop, ← hfront]; exact viewBounded_get hfr.sGlobalSc (aid, off)
  have h3 : DenseTime.le (moViewGet th.sHbCur (aid, off)) mTop.toTs
      = true := by
    rw [htop, ← hfront]; exact viewBounded_get hfr.sHbCur (aid, off)
  have h4 : DenseTime.lt (moViewGet s.sGlobalSc (aid, off)) toTs = true :=
    dt_le_lt_trans h2 hlt
  have hdisj : disjointFromPool mTop.toTs toTs poolW.msgs = true :=
    disjointFromPool_above_top poolW.msgs mTop.toTs toTs
      (by rw [hpoolW, htop]; exact dt_le_refl _)
  apply loadOrd_cases hfail <;> cases isWeak <;> cases succOrd <;>
    (unfold Trusted.Concurrency.applyAtomicCasOrc11
     simp only [hlen, halloc, hraceR, hprepR, hmsg, h1, h2, h3, h4,
       hmatch, hraceW, hprepW, hlt, hdisj]
     rfl)

/-- A failed compare-exchange at the top message is enabled under the SC
frontier bounds for every failure ordering the machine admits (`Relaxed`,
`Acquire`, `SeqCst`), whether the bytes mismatch or a weak exchange fails
spuriously: `applyAtomicCasOrc11` leaves memory unchanged and applies the
load view update at the failure ordering. -/
theorem sc_cas_enabled_at_top_fail {isWeak : Bool}
    {tid aid off sz msgIdx : Nat} (succOrd : AtomicOrdering)
    {failOrd : AtomicOrdering} {front : AllocAddr → DenseTime}
    {s : ConcurrentState} {th : ConcThreadState} {alloc : Allocation}
    {ex1 ex2 : AllocConcExtra} {reframed : Bool} {pool : AtomicPoolEntry}
    {mTop : AtomicMsgInterval} (toTs : DenseTime)
    {spuriousFail matched : Bool} {newBytes : List AllocByte}
    {bytesMatch : List AllocByte → Except FaultKind Bool}
    (hfail : failOrd = .relaxed ∨ failOrd = .acquire ∨ failOrd = .seqCst)
    (hfr : ScFrontier front s.sGlobalSc th)
    (hfront : front (aid, off) = maxPoolToTs pool.msgs)
    (hlen : Nat.beq newBytes.length sz = true)
    (hweak : (!isWeak && spuriousFail) = false)
    (halloc : lookupLiveAllocRange s.mem aid off sz = some alloc)
    (hrace : applyAtomicReadRange tid th.hbClocks.hbCur off sz
      (getExtra s.concExtras aid) = .ok (ex1, reframed))
    (hprep : prepareAtomicPool alloc ex1 reframed off sz = (ex2, pool))
    (hmsg : listGet? pool.msgs msgIdx = some mTop)
    (htop : mTop.toTs = maxPoolToTs pool.msgs)
    (hmatch : bytesMatch mTop.bytes = .ok matched)
    (hfailed : (matched && !spuriousFail) = false) :
    applyAtomicCasOrc11 isWeak tid succOrd failOrd aid off sz msgIdx toTs
        spuriousFail bytesMatch newBytes s th =
      some (.ok (false, mTop.bytes, s.mem,
        setExtra s.concExtras (bumpHighWaterRange ex2 off sz mTop.toTs),
        (applyLoadViewUpdate failOrd (aid, off) mTop s.sGlobalSc th).1,
        (applyLoadViewUpdate failOrd (aid, off) mTop s.sGlobalSc
          th).2)) := by
  have h1 : DenseTime.le (moViewGet th.moCur (aid, off)) mTop.toTs
      = true := by
    rw [htop, ← hfront]; exact viewBounded_get hfr.moCur (aid, off)
  have h2 : DenseTime.le (moViewGet s.sGlobalSc (aid, off)) mTop.toTs
      = true := by
    rw [htop, ← hfront]; exact viewBounded_get hfr.sGlobalSc (aid, off)
  have h3 : DenseTime.le (moViewGet th.sHbCur (aid, off)) mTop.toTs
      = true := by
    rw [htop, ← hfront]; exact viewBounded_get hfr.sHbCur (aid, off)
  apply loadOrd_cases hfail <;>
    (unfold Trusted.Concurrency.applyAtomicCasOrc11
     simp only [hlen, hweak, halloc, hrace, hprep, hmsg, h1, h2, h3,
       hmatch, hfailed]
     rfl)

/-- Both outcomes of a compare-exchange at a top message keep every view
bounded, for every pair of orderings including `SeqCst`. Success commits
the RMW message at `succOrd` and is bounded by any frontier `front'` that
dominates the old one and admits the new timestamp. Failure, spurious or
not, applies the load view update at `failOrd` and stays bounded by the
unchanged frontier. -/
theorem sc_cas_preserves_sc_bounds (succOrd failOrd : AtomicOrdering)
    (aid : AllocId) (off sz : Nat) (toTs : DenseTime)
    (msg : AtomicMsgInterval) (newBytes : List AllocByte)
    (mem : MemoryState) (ex : AllocConcExtra) (pool : AtomicPoolEntry)
    {front front' : AllocAddr → DenseTime} {g : MoView}
    {th : ConcThreadState}
    (hfr : ScFrontier front g th)
    (hmo : ViewBounded front msg.relMoView)
    (hs : ViewBounded front msg.sRel)
    (hts : DenseTime.le msg.toTs (front (aid, off)) = true)
    (hmono : ∀ k, DenseTime.le (front k) (front' k) = true)
    (hnew : DenseTime.le toTs (front' (aid, off)) = true) :
    ScFrontier front'
      (commitAtomicRmwMsg succOrd aid off sz toTs msg newBytes mem ex pool
        g th).2.2.2
      (commitAtomicRmwMsg succOrd aid off sz toTs msg newBytes mem ex pool
        g th).2.2.1 ∧
    ScFrontier front
      (applyLoadViewUpdate failOrd (aid, off) msg g th).2
      (applyLoadViewUpdate failOrd (aid, off) msg g th).1 :=
  ⟨sc_rmw_preserves_sc_bounds succOrd aid off sz toTs msg newBytes mem ex
      pool hfr hmo hs hmono hnew,
    sc_load_preserves_sc_bounds failOrd (aid, off) msg hfr hmo hs hts⟩

/-! ## 11. Stores as Appended Messages -/

/-- Whether a store at `ord` publishes the writer's current views. -/
noncomputable def storeWritesRel (ord : AtomicOrdering) : Bool :=
  AtomicOrdering.beq ord .release || AtomicOrdering.beq ord .seqCst

/-- The message appended by `commitAtomicStoreMsg`, in terms of the
writing thread `th` and the post-state thread `th'`. -/
noncomputable def storeMsgOf (ord : AtomicOrdering)
    (fromTs toTs : DenseTime) (newBytes : List AllocByte)
    (th th' : ConcThreadState) : AtomicMsgInterval :=
  { fromTs := fromTs, toTs := toTs, bytes := newBytes
    relMoView := if storeWritesRel ord then th'.moCur else th.moRel
    relHbClock :=
      if storeWritesRel ord then th.hbClocks.hbCur
      else th.hbClocks.hbFenceRel
    sRel := if storeWritesRel ord then th'.sHbCur else th.sHbRel }

/-- `commitAtomicStoreMsg` appends `storeMsgOf` through
`appendAtomicMsg`, at every ordering. -/
theorem commitAtomicStoreMsg_append (ord : AtomicOrdering) (aid : AllocId)
    (off sz : Nat) (fromTs toTs : DenseTime) (newBytes : List AllocByte)
    (mem : MemoryState) (ex : AllocConcExtra) (pool : AtomicPoolEntry)
    (g : MoView) (th : ConcThreadState) :
    (commitAtomicStoreMsg ord aid off sz fromTs toTs newBytes mem ex pool
        g th).1 =
      (appendAtomicMsg aid off sz
        (storeMsgOf ord fromTs toTs newBytes th
          (commitAtomicStoreMsg ord aid off sz fromTs toTs newBytes mem ex
            pool g th).2.2.1) mem ex pool).1 ∧
    (commitAtomicStoreMsg ord aid off sz fromTs toTs newBytes mem ex pool
        g th).2.1 =
      (appendAtomicMsg aid off sz
        (storeMsgOf ord fromTs toTs newBytes th
          (commitAtomicStoreMsg ord aid off sz fromTs toTs newBytes mem ex
            pool g th).2.2.1) mem ex pool).2 := by
  cases ord <;> exact ⟨rfl, rfl⟩

/-! ## 12. Multi-Step SC Runs of One Atomic Word -/

/-- Raise the frontier of `addr` to `t`, leaving other words unchanged. -/
noncomputable def bumpFront (front : AllocAddr → DenseTime)
    (addr : AllocAddr) (t : DenseTime) (k : AllocAddr) : DenseTime :=
  if allocAddrBeq k addr then t else front k

private theorem nat_beq_self : ∀ n : Nat, Nat.beq n n = true
  | 0 => rfl
  | n + 1 => nat_beq_self n

private theorem allocAddr_eq_of_beq {a b : AllocAddr}
    (h : allocAddrBeq a b = true) : a = b := by
  cases a with
  | mk a1 a2 =>
    cases b with
    | mk b1 b2 =>
      have h1 : a1 = b1 := Nat.eq_of_beq_eq_true (band_left h)
      have h2 : a2 = b2 := Nat.eq_of_beq_eq_true (band_right h)
      subst h1; subst h2; rfl

theorem bumpFront_self (front : AllocAddr → DenseTime) (addr : AllocAddr)
    (t : DenseTime) : bumpFront front addr t addr = t := by
  have h : allocAddrBeq addr addr = true :=
    band_intro (nat_beq_self addr.1) (nat_beq_self addr.2)
  unfold bumpFront
  rw [h]
  rfl

theorem bumpFront_mono {front : AllocAddr → DenseTime} {addr : AllocAddr}
    {t : DenseTime} (ht : DenseTime.le (front addr) t = true)
    (k : AllocAddr) :
    DenseTime.le (front k) (bumpFront front addr t k) = true := by
  unfold bumpFront
  cases h : allocAddrBeq k addr with
  | true =>
    have hk : k = addr := allocAddr_eq_of_beq h
    subst hk
    exact ht
  | false => exact dt_le_refl _

private theorem listGet?_listSet {α : Type} (v : α) :
    ∀ (xs : List α) (i j : Nat) (x : α),
      listGet? (listSet xs i v) j = some x →
      x = v ∨ listGet? xs j = some x
  | [], _, _, _, h => nomatch h
  | _ :: _, 0, 0, _, h => by
    injection h with h
    exact Or.inl h.symm
  | _ :: _, 0, _ + 1, _, h => Or.inr h
  | _ :: _, _ + 1, 0, _, h => Or.inr h
  | _ :: ys, i + 1, j + 1, x, h => listGet?_listSet v ys i j x h

/-- A thread that did not step stays bounded once the frontier grows and
the new global `SeqCst` view is bounded. -/
theorem scFrontier_other {front front' : AllocAddr → DenseTime}
    (hmono : ∀ k, DenseTime.le (front k) (front' k) = true)
    {g g' : MoView} {th : ConcThreadState} (h : ScFrontier front g th)
    (hg : ViewBounded front' g') : ScFrontier front' g' th :=
  ⟨viewBounded_mono hmono h.moCur, viewBounded_mono hmono h.moAcq,
    viewBounded_mono hmono h.moRel, hg, viewBounded_mono hmono h.sHbCur,
    viewBounded_mono hmono h.sHbAcq, viewBounded_mono hmono h.sHbRel⟩

private theorem threads_frontier_update
    {front front' : AllocAddr → DenseTime} {g g' : MoView}
    {threads : List ConcThreadState} {i : Nat} {th' : ConcThreadState}
    (hall : ∀ j th, listGet? threads j = some th → ScFrontier front g th)
    (hmono : ∀ k, DenseTime.le (front k) (front' k) = true)
    (hnew : ScFrontier front' g' th') :
    ∀ j th, listGet? (listSet threads i th') j = some th →
      ScFrontier front' g' th := by
  intro j th h
  cases listGet?_listSet th' threads i j th h with
  | inl hh => rw [hh]; exact hnew
  | inr hh => exact scFrontier_other hmono (hall j th hh) hnew.sGlobalSc

/-- SC view of one atomic word: flat memory, the message pool of the word,
the global `SeqCst` view, and the per-thread states. -/
structure ScState where
  mem : MemoryState
  msgs : List AtomicMsgInterval
  g : MoView
  threads : List ConcThreadState

/-- Invariant of SC runs of the word `[off .. off + sz)` of allocation
`aid` under the frontier `front`: flat memory agrees with a top message
(`ScPoolInvariant`), the frontier of the word is the pool frontier, every
message publishes views bounded by the frontier, and every thread and the
global `SeqCst` view satisfy the frontier bounds (`ScFrontier`). -/
structure ScWordInv (aid : AllocId) (off sz : Nat)
    (front : AllocAddr → DenseTime) (σ : ScState) : Prop where
  flat : ∃ alloc, findAllocation aid σ.mem.allocations = some alloc ∧
    off ≤ alloc.bytes.length ∧ ScPoolInvariant alloc off sz σ.msgs
  frontEq : front (aid, off) = maxPoolToTs σ.msgs
  msgViews : MsgViewsBounded front σ.msgs
  threads : ∀ i th, listGet? σ.threads i = some th →
    ScFrontier front σ.g th
  global : ViewBounded front σ.g

/-- One SC step of the word `[off .. off + sz)` of allocation `aid`:
thread `i` reads the top message or appends a fresh top interval, with
post-states given by the trusted view updates and commits. The source
state is a parameter; the constructors are the successful outcomes
characterized by `sc_load_enabled_at_top`, `sc_store_enabled_at_top`,
`sc_rmw_enabled_at_top`, `sc_cas_enabled_at_top_succ`,
`sc_cas_enabled_at_top_fail`, and `sc_fence_enabled`. -/
inductive ScOpStep (aid : AllocId) (off sz : Nat) (σ : ScState) :
    ScState → Prop where
  | load (ord : AtomicOrdering) (i idx : Nat) (th : ConcThreadState)
      (mTop : AtomicMsgInterval)
      (hord : ord = .relaxed ∨ ord = .acquire ∨ ord = .seqCst)
      (hth : listGet? σ.threads i = some th)
      (hmsg : listGet? σ.msgs idx = some mTop)
      (htop : mTop.toTs = maxPoolToTs σ.msgs) :
      ScOpStep aid off sz σ
        { σ with
          g := (applyLoadViewUpdate ord (aid, off) mTop σ.g th).2
          threads := listSet σ.threads i
            (applyLoadViewUpdate ord (aid, off) mTop σ.g th).1 }
  | store (ord : AtomicOrdering) (i : Nat) (th : ConcThreadState)
      (fromTs toTs : DenseTime) (newBytes : List AllocByte)
      (ex : AllocConcExtra) (pool : AtomicPoolEntry)
      (hord : ord = .relaxed ∨ ord = .release ∨ ord = .seqCst)
      (hth : listGet? σ.threads i = some th)
      (hpool : pool.msgs = σ.msgs)
      (hlen : newBytes.length = sz)
      (hfrom : DenseTime.le (maxPoolToTs σ.msgs) fromTs = true)
      (hlt : DenseTime.lt fromTs toTs = true) :
      ScOpStep aid off sz σ
        { mem := (commitAtomicStoreMsg ord aid off sz fromTs toTs newBytes
            σ.mem ex pool σ.g th).1
          msgs := σ.msgs ++ [storeMsgOf ord fromTs toTs newBytes th
            (commitAtomicStoreMsg ord aid off sz fromTs toTs newBytes
              σ.mem ex pool σ.g th).2.2.1]
          g := (commitAtomicStoreMsg ord aid off sz fromTs toTs newBytes
            σ.mem ex pool σ.g th).2.2.2
          threads := listSet σ.threads i
            (commitAtomicStoreMsg ord aid off sz fromTs toTs newBytes
              σ.mem ex pool σ.g th).2.2.1 }
  | rmw (ord : AtomicOrdering) (i idx : Nat) (th : ConcThreadState)
      (mTop : AtomicMsgInterval) (toTs : DenseTime)
      (newBytes : List AllocByte) (ex : AllocConcExtra)
      (pool : AtomicPoolEntry)
      (hth : listGet? σ.threads i = some th)
      (hpool : pool.msgs = σ.msgs)
      (hmsg : listGet? σ.msgs idx = some mTop)
      (htop : mTop.toTs = maxPoolToTs σ.msgs)
      (hlen : newBytes.length = sz)
      (hlt : DenseTime.lt mTop.toTs toTs = true) :
      ScOpStep aid off sz σ
        { mem := (commitAtomicRmwMsg ord aid off sz toTs mTop newBytes
            σ.mem ex pool σ.g th).1
          msgs := σ.msgs ++ [rmwMsgOf ord toTs mTop newBytes th
            (commitAtomicRmwMsg ord aid off sz toTs mTop newBytes σ.mem
              ex pool σ.g th).2.2.1]
          g := (commitAtomicRmwMsg ord aid off sz toTs mTop newBytes
            σ.mem ex pool σ.g th).2.2.2
          threads := listSet σ.threads i
            (commitAtomicRmwMsg ord aid off sz toTs mTop newBytes σ.mem
              ex pool σ.g th).2.2.1 }
  | casSucc (succOrd : AtomicOrdering) (i idx : Nat)
      (th : ConcThreadState) (mTop : AtomicMsgInterval) (toTs : DenseTime)
      (newBytes : List AllocByte) (ex : AllocConcExtra)
      (poolW : AtomicPoolEntry)
      (hth : listGet? σ.threads i = some th)
      (hpool : poolW.msgs = σ.msgs)
      (hmsg : listGet? σ.msgs idx = some mTop)
      (htop : mTop.toTs = maxPoolToTs σ.msgs)
      (hlen : newBytes.length = sz)
      (hlt : DenseTime.lt mTop.toTs toTs = true) :
      ScOpStep aid off sz σ
        { mem := (commitAtomicRmwMsg succOrd aid off sz toTs mTop newBytes
            σ.mem ex poolW σ.g th).1
          msgs := σ.msgs ++ [rmwMsgOf succOrd toTs mTop newBytes th
            (commitAtomicRmwMsg succOrd aid off sz toTs mTop newBytes
              σ.mem ex poolW σ.g th).2.2.1]
          g := (commitAtomicRmwMsg succOrd aid off sz toTs mTop newBytes
            σ.mem ex poolW σ.g th).2.2.2
          threads := listSet σ.threads i
            (commitAtomicRmwMsg succOrd aid off sz toTs mTop newBytes
              σ.mem ex poolW σ.g th).2.2.1 }
  | casFail (failOrd : AtomicOrdering) (i idx : Nat)
      (th : ConcThreadState) (mTop : AtomicMsgInterval)
      (hord : failOrd = .relaxed ∨ failOrd = .acquire ∨
        failOrd = .seqCst)
      (hth : listGet? σ.threads i = some th)
      (hmsg : listGet? σ.msgs idx = some mTop)
      (htop : mTop.toTs = maxPoolToTs σ.msgs) :
      ScOpStep aid off sz σ
        { σ with
          g := (applyLoadViewUpdate failOrd (aid, off) mTop σ.g th).2
          threads := listSet σ.threads i
            (applyLoadViewUpdate failOrd (aid, off) mTop σ.g th).1 }
  | fence (ord : AtomicOrdering) (i : Nat) (th th' : ConcThreadState)
      (g' : MoView)
      (hth : listGet? σ.threads i = some th)
      (hstep : applyFenceOrc11 ord σ.g th = .ok (th', g')) :
      ScOpStep aid off sz σ
        { σ with g := g', threads := listSet σ.threads i th' }

/-- Finite runs of `ScOpStep`. -/
inductive ScRun (aid : AllocId) (off sz : Nat) : ScState → ScState → Prop
    where
  | refl (σ : ScState) : ScRun aid off sz σ σ
  | step {σ₁ σ₂ σ₃ : ScState} (h : ScOpStep aid off sz σ₁ σ₂)
      (rest : ScRun aid off sz σ₂ σ₃) : ScRun aid off sz σ₁ σ₃

private theorem scWordInv_load {aid : AllocId} {off sz : Nat}
    {front : AllocAddr → DenseTime} {σ : ScState} (ord : AtomicOrdering)
    {i idx : Nat} {th : ConcThreadState} {mTop : AtomicMsgInterval}
    (hinv : ScWordInv aid off sz front σ)
    (hth : listGet? σ.threads i = some th)
    (hmsg : listGet? σ.msgs idx = some mTop)
    (htop : mTop.toTs = maxPoolToTs σ.msgs) :
    ScWordInv aid off sz front
      { σ with
        g := (applyLoadViewUpdate ord (aid, off) mTop σ.g th).2
        threads := listSet σ.threads i
          (applyLoadViewUpdate ord (aid, off) mTop σ.g th).1 } := by
  have hv := msgViewsBounded_get σ.msgs idx mTop hinv.msgViews hmsg
  have hts : DenseTime.le mTop.toTs (front (aid, off)) = true := by
    rw [htop, hinv.frontEq]; exact dt_le_refl _
  have hfr' := sc_load_preserves_sc_bounds ord (aid, off) mTop
    (hinv.threads i th hth) hv.1 hv.2 hts
  exact ⟨hinv.flat, hinv.frontEq, hinv.msgViews,
    threads_frontier_update hinv.threads (fun _ => dt_le_refl _) hfr',
    hfr'.sGlobalSc⟩

private theorem scWordInv_append {aid : AllocId} {off sz : Nat}
    {front : AllocAddr → DenseTime} {σ : ScState} {i : Nat}
    {th' : ConcThreadState} {g' : MoView} {mem' : MemoryState}
    {ex : AllocConcExtra} {pool : AtomicPoolEntry}
    {n : AtomicMsgInterval}
    (hinv : ScWordInv aid off sz front σ)
    (hpool : pool.msgs = σ.msgs)
    (hmem : mem' = (appendAtomicMsg aid off sz n σ.mem ex pool).1)
    (hlen : n.bytes.length = sz)
    (hfrom : DenseTime.le (maxPoolToTs σ.msgs) n.fromTs = true)
    (hlt : DenseTime.lt n.fromTs n.toTs = true)
    (hfr' : ScFrontier (bumpFront front (aid, off) n.toTs) g' th')
    (hviews :
      ViewBounded (bumpFront front (aid, off) n.toTs) n.relMoView ∧
        ViewBounded (bumpFront front (aid, off) n.toTs) n.sRel) :
    ScWordInv aid off sz (bumpFront front (aid, off) n.toTs)
      { mem := mem', msgs := σ.msgs ++ [n], g := g'
        threads := listSet σ.threads i th' } := by
  subst hmem
  have htop : DenseTime.lt (maxPoolToTs σ.msgs) n.toTs = true :=
    dt_le_lt_trans hfrom hlt
  have hmax : maxPoolToTs (σ.msgs ++ [n]) = n.toTs :=
    maxPoolToTs_append_top σ.msgs n htop
  have hle : DenseTime.le (front (aid, off)) n.toTs = true := by
    rw [hinv.frontEq]; exact dt_le_of_lt htop
  have hmono : ∀ k, DenseTime.le (front k)
      (bumpFront front (aid, off) n.toTs k) = true :=
    bumpFront_mono hle
  cases hinv.flat with
  | intro alloc ha =>
    have hpinv : ScPoolInvariant alloc off sz pool.msgs := by
      rw [hpool]; exact ha.2.2
    have hfrom' : DenseTime.le (maxPoolToTs pool.msgs) n.fromTs
        = true := by
      rw [hpool]; exact hfrom
    cases sc_append_keeps_word_in_bounds (ex := ex) hpinv hfrom' hlt ha.1
      hlen ha.2.1 with
    | intro alloc' h' =>
      have hp' : ScPoolInvariant alloc' off sz (σ.msgs ++ [n]) := by
        rw [← hpool]; exact h'.2.2.2
      exact ⟨⟨alloc', h'.1, h'.2.1, hp'⟩,
        (bumpFront_self front (aid, off) n.toTs).trans hmax.symm,
        msgViewsBounded_append n hviews σ.msgs
          (msgViewsBounded_mono hmono σ.msgs hinv.msgViews),
        threads_frontier_update hinv.threads hmono hfr',
        hfr'.sGlobalSc⟩

private theorem scWordInv_rmw {aid : AllocId} {off sz : Nat}
    {front : AllocAddr → DenseTime} {σ : ScState} (ord : AtomicOrdering)
    {i idx : Nat} {th : ConcThreadState} {mTop : AtomicMsgInterval}
    {toTs : DenseTime} {newBytes : List AllocByte} (ex : AllocConcExtra)
    {pool : AtomicPoolEntry}
    (hinv : ScWordInv aid off sz front σ)
    (hth : listGet? σ.threads i = some th)
    (hpool : pool.msgs = σ.msgs)
    (hmsg : listGet? σ.msgs idx = some mTop)
    (htop : mTop.toTs = maxPoolToTs σ.msgs)
    (hlen : newBytes.length = sz)
    (hlt : DenseTime.lt mTop.toTs toTs = true) :
    ScWordInv aid off sz (bumpFront front (aid, off) toTs)
      { mem := (commitAtomicRmwMsg ord aid off sz toTs mTop newBytes
          σ.mem ex pool σ.g th).1
        msgs := σ.msgs ++ [rmwMsgOf ord toTs mTop newBytes th
          (commitAtomicRmwMsg ord aid off sz toTs mTop newBytes σ.mem ex
            pool σ.g th).2.2.1]
        g := (commitAtomicRmwMsg ord aid off sz toTs mTop newBytes σ.mem
          ex pool σ.g th).2.2.2
        threads := listSet σ.threads i
          (commitAtomicRmwMsg ord aid off sz toTs mTop newBytes σ.mem ex
            pool σ.g th).2.2.1 } := by
  have hv := msgViewsBounded_get σ.msgs idx mTop hinv.msgViews hmsg
  have hfrom : DenseTime.le (maxPoolToTs σ.msgs) mTop.toTs = true := by
    rw [htop]; exact dt_le_refl _
  have hle : DenseTime.le (front (aid, off)) toTs = true := by
    rw [hinv.frontEq, ← htop]; exact dt_le_of_lt hlt
  have hmono : ∀ k, DenseTime.le (front k)
      (bumpFront front (aid, off) toTs k) = true :=
    bumpFront_mono hle
  have hnew : DenseTime.le toTs
      (bumpFront front (aid, off) toTs (aid, off)) = true := by
    rw [bumpFront_self]; exact dt_le_refl _
  have hfr := hinv.threads i th hth
  have hfr' := sc_rmw_preserves_sc_bounds ord aid off sz toTs mTop
    newBytes σ.mem ex pool hfr hv.1 hv.2 hmono hnew
  have h0 := scFrontier_mono hmono hfr
  exact scWordInv_append hinv hpool
    (commitAtomicRmwMsg_append ord aid off sz toTs mTop newBytes σ.mem ex
      pool σ.g th).1 hlen hfrom hlt hfr'
    ⟨viewBounded_join (viewBounded_mono hmono hv.1)
        (viewBounded_ite hfr'.moCur h0.moRel),
      viewBounded_join (viewBounded_mono hmono hv.2)
        (viewBounded_ite hfr'.sHbCur h0.sHbRel)⟩

/-- Every `ScOpStep` re-establishes `ScWordInv` under a frontier that
dominates the old one. -/
theorem sc_step_preserves_inv {aid : AllocId} {off sz : Nat}
    {front : AllocAddr → DenseTime} {σ σ' : ScState}
    (hinv : ScWordInv aid off sz front σ)
    (hstep : ScOpStep aid off sz σ σ') :
    ∃ front', (∀ k, DenseTime.le (front k) (front' k) = true) ∧
      ScWordInv aid off sz front' σ' := by
  cases hstep with
  | load ord i idx th mTop _ hth hmsg htop =>
    exact ⟨front, fun _ => dt_le_refl _,
      scWordInv_load ord hinv hth hmsg htop⟩
  | casFail failOrd i idx th mTop _ hth hmsg htop =>
    exact ⟨front, fun _ => dt_le_refl _,
      scWordInv_load failOrd hinv hth hmsg htop⟩
  | rmw ord i idx th mTop toTs newBytes ex pool hth hpool hmsg htop hlen
      hlt =>
    have hle : DenseTime.le (front (aid, off)) toTs = true := by
      rw [hinv.frontEq, ← htop]; exact dt_le_of_lt hlt
    exact ⟨bumpFront front (aid, off) toTs, bumpFront_mono hle,
      scWordInv_rmw ord ex hinv hth hpool hmsg htop hlen hlt⟩
  | casSucc succOrd i idx th mTop toTs newBytes ex poolW hth hpool hmsg
      htop hlen hlt =>
    have hle : DenseTime.le (front (aid, off)) toTs = true := by
      rw [hinv.frontEq, ← htop]; exact dt_le_of_lt hlt
    exact ⟨bumpFront front (aid, off) toTs, bumpFront_mono hle,
      scWordInv_rmw succOrd ex hinv hth hpool hmsg htop hlen hlt⟩
  | store ord i th fromTs toTs newBytes ex pool _ hth hpool hlen hfrom
      hlt =>
    have hle : DenseTime.le (front (aid, off)) toTs = true := by
      rw [hinv.frontEq]; exact dt_le_of_lt (dt_le_lt_trans hfrom hlt)
    have hmono : ∀ k, DenseTime.le (front k)
        (bumpFront front (aid, off) toTs k) = true :=
      bumpFront_mono hle
    have hnew : DenseTime.le toTs
        (bumpFront front (aid, off) toTs (aid, off)) = true := by
      rw [bumpFront_self]; exact dt_le_refl _
    have hfr := hinv.threads i th hth
    have hfr' := sc_store_preserves_sc_bounds ord aid off sz fromTs toTs
      newBytes σ.mem ex pool hfr hmono hnew
    have h0 := scFrontier_mono hmono hfr
    exact ⟨bumpFront front (aid, off) toTs, hmono,
      scWordInv_append hinv hpool
        (commitAtomicStoreMsg_append ord aid off sz fromTs toTs newBytes
          σ.mem ex pool σ.g th).1 hlen hfrom hlt hfr'
        ⟨viewBounded_ite hfr'.moCur h0.moRel,
          viewBounded_ite hfr'.sHbCur h0.sHbRel⟩⟩
  | fence ord i th th' g' hth hstep =>
    have hfr' := sc_fence_preserves_sc_bounds (hinv.threads i th hth)
      hstep
    exact ⟨front, fun _ => dt_le_refl _, hinv.flat, hinv.frontEq,
      hinv.msgViews,
      threads_frontier_update hinv.threads (fun _ => dt_le_refl _) hfr',
      hfr'.sGlobalSc⟩

/-- Multi-step SC run induction: `ScWordInv` (flat-memory agreement,
`ScPoolInvariant`, and `ScFrontier` for every thread) is preserved along
every finite `ScRun`, under a frontier that dominates the initial one. -/
theorem sc_run_preserves_inv {aid : AllocId} {off sz : Nat}
    {σ σ' : ScState} (hrun : ScRun aid off sz σ σ') :
    ∀ front, ScWordInv aid off sz front σ →
      ∃ front', (∀ k, DenseTime.le (front k) (front' k) = true) ∧
        ScWordInv aid off sz front' σ' := by
  induction hrun with
  | refl σ => exact fun front h => ⟨front, fun _ => dt_le_refl _, h⟩
  | step hstep _ ih =>
    intro front hinv
    cases sc_step_preserves_inv hinv hstep with
    | intro f1 h1 =>
      cases ih f1 h1.2 with
      | intro f2 h2 =>
        exact ⟨f2, fun k => dt_le_trans (h1.1 k) (h2.1 k), h2.2⟩

/-- Flat-memory agreement along SC runs: after any finite `ScRun` from a
state satisfying `ScWordInv`, some message at the pool frontier carries
the flat-memory bytes of the word. -/
theorem sc_run_top_carries_flat_bytes {aid : AllocId} {off sz : Nat}
    {front : AllocAddr → DenseTime} {σ σ' : ScState}
    (hinv : ScWordInv aid off sz front σ)
    (hrun : ScRun aid off sz σ σ') :
    ∃ alloc idx mTop,
      findAllocation aid σ'.mem.allocations = some alloc ∧
      listGet? σ'.msgs idx = some mTop ∧
      mTop.toTs = maxPoolToTs σ'.msgs ∧
      mTop.bytes = flatWord alloc off sz := by
  cases sc_run_preserves_inv hrun front hinv with
  | intro front' h =>
    cases h.2.flat with
    | intro alloc ha =>
      cases ha.2.2.top with
      | intro idx ht =>
        cases ht with
        | intro mTop hm =>
          exact ⟨alloc, idx, mTop, ha.1, hm.1, hm.2.1, hm.2.2⟩

/-- The message with which `ensureSeededPool` seeds a pool at high-water
mark `hw`. -/
noncomputable def seedMsg (alloc : Allocation) (off sz : Nat)
    (hw : DenseTime) : AtomicMsgInterval :=
  { fromTs := hw, toTs := DenseTime.stepRight hw
    bytes := flatWord alloc off sz
    relMoView := [], relHbClock := [], sRel := [] }

/-- `ScWordInv` holds for a freshly seeded pool when no thread has
observed any atomic word yet, so the invariant is satisfiable. -/
theorem scWordInv_seed {aid : AllocId} {off sz : Nat} {mem : MemoryState}
    {alloc : Allocation} (hw : DenseTime)
    {threads : List ConcThreadState}
    (hfind : findAllocation aid mem.allocations = some alloc)
    (hoff : off ≤ alloc.bytes.length)
    (hths : ∀ i th, listGet? threads i = some th →
      ScFrontier (fun _ => DenseTime.bot) [] th) :
    ScWordInv aid off sz
      (bumpFront (fun _ => DenseTime.bot) (aid, off)
        (DenseTime.stepRight hw))
      { mem := mem, msgs := [seedMsg alloc off sz hw], g := []
        threads := threads } := by
  have hmax : maxPoolToTs [seedMsg alloc off sz hw] =
      DenseTime.stepRight hw :=
    dt_max_bot_right _
  have hb : MsgsBoundedBy (maxPoolToTs [seedMsg alloc off sz hw])
      [seedMsg alloc off sz hw] := by
    rw [hmax]
    exact ⟨⟨dt_lt_stepRight hw, dt_le_refl _⟩, True.intro⟩
  exact ⟨⟨alloc, hfind, hoff, hb, 0, seedMsg alloc off sz hw, rfl,
      hmax.symm, rfl⟩,
    (bumpFront_self _ _ _).trans hmax.symm,
    ⟨⟨True.intro, True.intro⟩, True.intro⟩,
    fun j th h =>
      scFrontier_other (fun _ => dt_bot_le _) (hths j th h) True.intro,
    True.intro⟩

/-! ## 13. Non-Atomic Data Races against the Vendored Detector -/

private theorem hbLeAux_get :
    ∀ (a b : HbClock) (i : Nat), hbLeAux a b = true →
      hbGet a i ≤ hbGet b i
  | [], _, _, _ => Nat.zero_le _
  | _ :: _, [], 0, h =>
    Nat.le_of_eq (Nat.eq_of_beq_eq_true (band_left h))
  | _ :: xs, [], i + 1, h => hbLeAux_get xs [] i (band_right h)
  | _ :: _, _ :: _, 0, h => Nat.le_of_ble_eq_true (band_left h)
  | _ :: xs, _ :: ys, i + 1, h => hbLeAux_get xs ys i (band_right h)

/-- Pointwise reading of the clock embedding: every entry of the trusted
clock is at or below the decoded Miri time of the same thread. -/
theorem hbLeMiriVClock_get {hb : HbClock} {vc : Miri.Concurrency.VClock}
    (h : HbLeMiriVClock hb vc) (i : Nat) :
    hbGet hb i ≤ hbGet (miriClockTimes vc) i :=
  hbLeAux_get hb (miriClockTimes vc) i h

private theorem allLE_of_times_le
    (f : List Miri.Concurrency.VTimestamp → List Miri.Concurrency.VTimestamp → Bool)
    (h1 : ∀ r, f [] r = true) (h2 : ∀ l ls, f (l :: ls) [] = true)
    (h3 : ∀ l ls r rs, f (l :: ls) (r :: rs) =
      (decide (l.time ≤ r.time) && f ls rs)) :
    ∀ ls rs : List Miri.Concurrency.VTimestamp,
      hbLeAux (ls.map (fun t => t.time)) (rs.map (fun t => t.time))
        = true → f ls rs = true
  | [], rs, _ => h1 rs
  | l :: ls, [], _ => h2 l ls
  | l :: ls, r :: rs, h => by
    rw [h3]
    exact band_intro
      (decide_eq_true (Nat.le_of_ble_eq_true (band_left h)))
      (allLE_of_times_le f h1 h2 h3 ls rs (band_right h))

private theorem lt_length_of_hbLeAux_snoc :
    ∀ (e : List Nat) (x : Nat) (ys : List Nat), x ≠ 0 →
      hbLeAux (e ++ [x]) ys = true → e.length < ys.length
  | [], _, [], hx, h =>
    absurd (Nat.eq_of_beq_eq_true (band_left h)) hx
  | [], _, _ :: _, _, _ => Nat.succ_le_succ (Nat.zero_le _)
  | _ :: e, x, [], hx, h =>
    absurd (lt_length_of_hbLeAux_snoc e x [] hx (band_right h))
      (Nat.not_succ_le_zero _)
  | _ :: e, x, _ :: ys, hx, h =>
    Nat.succ_le_succ (lt_length_of_hbLeAux_snoc e x ys hx (band_right h))

private theorem miriVClock_length_le {l r : Miri.Concurrency.VClock}
    (h : hbLe (miriClockTimes l) (miriClockTimes r) = true) :
    l.length ≤ r.length := by
  cases l with
  | zero => exact Nat.zero_le _
  | nonzero earlier last hne =>
    have e : List.map (fun t : Miri.Concurrency.VTimestamp => t.time) (earlier ++ [last]) =
        List.map (fun t : Miri.Concurrency.VTimestamp => t.time) earlier ++ [last.time] :=
      List.map_append
    have h' : hbLeAux
        (List.map (fun t : Miri.Concurrency.VTimestamp => t.time) (earlier ++ [last]))
        (List.map (fun t : Miri.Concurrency.VTimestamp => t.time) r.asList) = true := h
    rw [e] at h'
    have hlt := lt_length_of_hbLeAux_snoc _ _ _ hne h'
    rw [List.length_map, List.length_map] at hlt
    have hlen : (earlier ++ [last]).length ≤ r.asList.length := by
      rw [List.length_append]
      exact hlt
    exact hlen

/-- The vendored `VClock.le` holds whenever the decoded times are ordered
by the trusted `hbLe`. The canonical trailing-nonzero shape of `VClock`
supplies the length comparison. -/
theorem miriVClock_le_of_times_le {l r : Miri.Concurrency.VClock}
    (h : hbLe (miriClockTimes l) (miriClockTimes r) = true) :
    l.le r = true := by
  unfold Miri.Concurrency.VClock.le
  apply band_intro
  · exact decide_eq_true (miriVClock_length_le h)
  · apply allLE_of_times_le
    · intro _; rfl
    · intro _ _; rfl
    · intro _ _ _ _; rfl
    · exact h

/-- Read-back hypothesis for the vendored `VClock.index`: the decoded time
at `i` is the `i`-th entry of the decoded time list. It is a hypothesis
of the race theorems below, not a proved fact: `VClock.index` is defined
through a lookup that is private to `Miri.Concurrency.VectorClock` and
uses well-founded recursion, and that module exports no lemma about it. -/
def MiriIndexDecodes (vc : Miri.Concurrency.VClock) (i : Miri.Concurrency.VectorIdx) : Prop :=
  (vc.index i).time = hbGet (miriClockTimes vc) i.toNat

/-- The vendored Miri cell `m` records no more than the trusted cell
`cell`: the same last non-atomic writer at an epoch that is not later,
and read and atomic clocks pointwise at or below the trusted ones. Both
detectors stamp a cell with the accessing thread's own clock entry, so
the relation holds with equality when the two sides agree on each
thread's own entry. That agreement is not established here. -/
structure MiriCellBelow (m : Miri.Concurrency.MemoryCellClocks)
    (cell : MemoryCellClocks) : Prop where
  writeIdx : m.write.1.toNat = cell.naWrite.1
  writeTime : m.write.2.time ≤ cell.naWrite.2
  read : hbLe (miriClockTimes m.read) cell.naRead = true
  atomic : ∀ ma, m.atomicOps = some ma → ∃ ao, cell.atomicOps = some ao ∧
    hbLe (miriClockTimes ma.writeVector) ao.writeVec = true ∧
    hbLe (miriClockTimes ma.readVector) ao.readVec = true

/-- The per-byte race guard of `applyNaReadRange`. -/
structure NaReadGuard (cell : MemoryCellClocks) (hbCur : HbClock) :
    Prop where
  naWrite : hbPairLe cell.naWrite hbCur = true
  atomicWrite : ∀ ao, cell.atomicOps = some ao →
    hbLe ao.writeVec hbCur = true

/-- The per-byte race guard of `applyNaWriteRange`. -/
structure NaWriteGuard (cell : MemoryCellClocks) (hbCur : HbClock) :
    Prop where
  naWrite : hbPairLe cell.naWrite hbCur = true
  naRead : hbLe cell.naRead hbCur = true
  atomicWrite : ∀ ao, cell.atomicOps = some ao →
    hbLe ao.writeVec hbCur = true
  atomicRead : ∀ ao, cell.atomicOps = some ao →
    hbLe ao.readVec hbCur = true

private theorem natLoop_succ_ok {α : Type}
    {f : Nat → α → Except FaultKind α} {off n : Nat} {st st' : α}
    (h : natLoop f off (n + 1) st = .ok st') :
    ∃ st1, f off st = .ok st1 := by
  cases hf : f off st with
  | ok st1 => exact ⟨st1, rfl⟩
  | error k =>
    unfold Trusted.Concurrency.natLoop at h
    rw [hf] at h
    exact nomatch h

private theorem guard2_of_ite {α : Type} {a b : Bool} {x y : α}
    (h : (if (!a || !b) = true then
        (Except.error FaultKind.undefined : Except FaultKind α)
      else Except.ok x) = Except.ok y) :
    a = true ∧ b = true := by
  cases a with
  | false => exact nomatch h
  | true =>
    cases b with
    | false => exact nomatch h
    | true => exact ⟨rfl, rfl⟩

private theorem guard3_of_ite {α : Type} {a b c : Bool} {x y : α}
    (h : (if (!a || !b || !c) = true then
        (Except.error FaultKind.undefined : Except FaultKind α)
      else Except.ok x) = Except.ok y) :
    a = true ∧ b = true ∧ c = true := by
  cases a with
  | false => exact nomatch h
  | true =>
    cases b with
    | false => exact nomatch h
    | true =>
      cases c with
      | false => exact nomatch h
      | true => exact ⟨rfl, rfl, rfl⟩

/-- A successful `applyNaReadRange` over a nonempty range passed the race
guard at the first byte of the range. -/
theorem naReadGuard_of_ok {tid : ThreadId} {hbCur : HbClock}
    {off n : Nat} {extra extra' : AllocConcExtra}
    (h : applyNaReadRange tid hbCur off (n + 1) extra = .ok extra') :
    NaReadGuard (getCellClock extra off) hbCur := by
  unfold Trusted.Concurrency.applyNaReadRange at h
  cases natLoop_succ_ok h with
  | intro st1 hf =>
    have hg := guard2_of_ite hf
    refine ⟨hg.1, ?_⟩
    intro ao hao
    have hc := hg.2
    rw [hao] at hc
    exact hc

/-- A successful `applyNaWriteRange` over a nonempty range passed the
race guard at the first byte of the range. -/
theorem naWriteGuard_of_ok {tid : ThreadId} {hbCur : HbClock}
    {off n : Nat} {extra extra' : AllocConcExtra}
    (h : applyNaWriteRange tid hbCur off (n + 1) extra = .ok extra') :
    NaWriteGuard (getCellClock extra off) hbCur := by
  let step : Nat → AllocConcExtra → Except FaultKind AllocConcExtra := fun b ex =>
    let cell := getCellClock ex b
    let atomicOk := match cell.atomicOps with
      | none => true | some ao => hbLe ao.writeVec hbCur && hbLe ao.readVec hbCur
    if !hbPairLe cell.naWrite hbCur || !hbLe cell.naRead hbCur || !atomicOk then
      .error .undefined
    else .ok (setCellClock ex b
      { naWrite := (tid, hbGet hbCur tid), naRead := [], atomicOps := none })
  have hmatch :
      (match natLoop step off (n + 1) extra with
      | Except.error k => (Except.error k : Except FaultKind AllocConcExtra)
      | Except.ok ex' => Except.ok (removeOverlappingPools ex' off (n + 1))) = Except.ok extra' := h
  cases hl : natLoop step off (n + 1) extra with
  | error k =>
    rw [hl] at hmatch
    exact nomatch hmatch
  | ok ex' =>
    cases natLoop_succ_ok hl with
    | intro st1 hf =>
      have hg := guard3_of_ite hf
      refine ⟨hg.1, hg.2.1, ?_, ?_⟩
      · intro ao hao
        have hc := hg.2.2
        rw [hao] at hc
        exact band_left hc
      · intro ao hao
        have hc := hg.2.2
        rw [hao] at hc
        exact band_right hc

private theorem miri_writeWasBefore
    {m : Miri.Concurrency.MemoryCellClocks} {cell : MemoryCellClocks}
    {vc : Miri.Concurrency.VClock} {hbCur : HbClock}
    (hrel : MiriCellBelow m cell) (hclk : HbLeMiriVClock hbCur vc)
    (hidx : MiriIndexDecodes vc m.write.1)
    (hw : hbPairLe cell.naWrite hbCur = true) :
    m.writeWasBefore vc = true := by
  unfold Miri.Concurrency.MemoryCellClocks.writeWasBefore
  apply decide_eq_true
  have hi : (vc.index m.write.1).time =
      hbGet (miriClockTimes vc) m.write.1.toNat := hidx
  rw [hi, hrel.writeIdx]
  exact Nat.le_trans hrel.writeTime
    (Nat.le_trans (Nat.le_of_ble_eq_true hw)
      (hbLeMiriVClock_get hclk cell.naWrite.1))

private theorem miriVClock_le_of_below {a : Miri.Concurrency.VClock} {b hbCur : HbClock}
    {vc : Miri.Concurrency.VClock} (hab : hbLe (miriClockTimes a) b = true)
    (hb : hbLe b hbCur = true) (hclk : HbLeMiriVClock hbCur vc) :
    a.le vc = true :=
  miriVClock_le_of_times_le
    (hbLeAux_trans _ _ _ hab (hbLeAux_trans _ _ _ hb hclk))

/-- Non-atomic read, check level: if the trusted read guard passes and
the trusted thread clock embeds into the Miri clock `tagged` that the
vendored detector compares against, both race checks of
`nonAtomicReadDetect` pass. -/
theorem miri_na_read_checks_of_anneal_guard
    {m : Miri.Concurrency.MemoryCellClocks} {cell : MemoryCellClocks}
    {tagged : Miri.Concurrency.VClock} {hbCur : HbClock}
    (hrel : MiriCellBelow m cell) (hclk : HbLeMiriVClock hbCur tagged)
    (hidx : MiriIndexDecodes tagged m.write.1)
    (hguard : NaReadGuard cell hbCur) :
    m.writeWasBefore tagged = true ∧
    m.atomicOps.all (fun atomic => atomic.writeVector.le tagged)
      = true := by
  refine ⟨miri_writeWasBefore hrel hclk hidx hguard.naWrite, ?_⟩
  cases hm : m.atomicOps with
  | none => rfl
  | some ma =>
    cases hrel.atomic ma hm with
    | intro ao hao =>
      exact miriVClock_le_of_below hao.2.1 (hguard.atomicWrite ao hao.1)
        hclk

/-- Non-atomic write, transition level: if the trusted write guard passes
and the trusted thread clock embeds into the Miri thread clock, the
vendored `nonAtomicWriteDetect` reports no race. -/
theorem miri_na_write_ok_of_anneal_guard
    {m : Miri.Concurrency.MemoryCellClocks} {cell : MemoryCellClocks}
    {thread : Miri.Concurrency.ThreadClockSet} {hbCur : HbClock}
    (index : Miri.Concurrency.VectorIdx) (writeType : Miri.Concurrency.NaWriteType)
    (hrel : MiriCellBelow m cell)
    (hclk : HbLeMiriVClock hbCur thread.clock)
    (hidx : MiriIndexDecodes thread.clock m.write.1)
    (hguard : NaWriteGuard cell hbCur) :
    (m.nonAtomicWriteDetect thread index writeType).result = .ok := by
  have h1 : m.writeWasBefore thread.clock = true :=
    miri_writeWasBefore hrel hclk hidx hguard.naWrite
  have h2 : m.read.le thread.clock = true :=
    miriVClock_le_of_below hrel.read hguard.naRead hclk
  have h3 : m.atomicOps.all (fun atomic =>
      atomic.writeVector.le thread.clock &&
        atomic.readVector.le thread.clock) = true := by
    cases hm : m.atomicOps with
    | none => rfl
    | some ma =>
      cases hrel.atomic ma hm with
      | intro ao hao =>
        exact band_intro
          (miriVClock_le_of_below hao.2.1 (hguard.atomicWrite ao hao.1)
            hclk)
          (miriVClock_le_of_below hao.2.2 (hguard.atomicRead ao hao.1)
            hclk)
  unfold Miri.Concurrency.MemoryCellClocks.nonAtomicWriteDetect
  simp only [h1, h2, h3]
  rfl

/-- Non-atomic read, transition level: if the trusted read guard passes
and the trusted thread clock embeds into the read-tagged Miri clock, the
vendored `nonAtomicReadDetect` does not report a race. -/
theorem miri_na_read_no_race_of_anneal_guard
    {m : Miri.Concurrency.MemoryCellClocks} {cell : MemoryCellClocks}
    {thread : Miri.Concurrency.ThreadClockSet} {tagged : Miri.Concurrency.VClock}
    {hbCur : HbClock} (index : Miri.Concurrency.VectorIdx) (readType : Miri.Concurrency.NaReadType)
    (htag : thread.clock.applyReadType index readType = .ok tagged)
    (hrel : MiriCellBelow m cell) (hclk : HbLeMiriVClock hbCur tagged)
    (hidx : MiriIndexDecodes tagged m.write.1)
    (hguard : NaReadGuard cell hbCur) :
    (m.nonAtomicReadDetect thread index readType).result ≠ .race := by
  have hchk := miri_na_read_checks_of_anneal_guard hrel hclk hidx hguard
  have h1 := hchk.1
  have h3 := hchk.2
  unfold Miri.Concurrency.MemoryCellClocks.nonAtomicReadDetect
  cases hs : m.read.setAtIndex tagged index with
  | error e =>
    simp only [htag, h1, h3, hs]
    exact fun hc => nomatch hc
  | ok rc =>
    simp only [htag, h1, h3, hs]
    exact fun hc => nomatch hc

/-- `Race_MiriSC ⇒ Race_AnnealConc` for non-atomic writes: if the vendored
detector reports a race on a byte whose Miri cell is below the trusted
cell, and the trusted thread clock embeds into the Miri thread clock, then
the trusted `applyNaWriteRange` starting at that byte does not succeed. -/
theorem race_miriSc_implies_race_annealConc_write {tid : ThreadId}
    {hbCur : HbClock} {off n : Nat} {extra : AllocConcExtra}
    {m : Miri.Concurrency.MemoryCellClocks}
    {thread : Miri.Concurrency.ThreadClockSet}
    (index : Miri.Concurrency.VectorIdx) (writeType : Miri.Concurrency.NaWriteType)
    (hrel : MiriCellBelow m (getCellClock extra off))
    (hclk : HbLeMiriVClock hbCur thread.clock)
    (hidx : MiriIndexDecodes thread.clock m.write.1)
    (hrace : (m.nonAtomicWriteDetect thread index writeType).result
      = .race) :
    ∀ extra', applyNaWriteRange tid hbCur off (n + 1) extra ≠
      .ok extra' := by
  intro extra' hok
  have hres := miri_na_write_ok_of_anneal_guard index writeType hrel hclk
    hidx (naWriteGuard_of_ok hok)
  rw [hres] at hrace
  exact nomatch hrace

/-- `Race_MiriSC ⇒ Race_AnnealConc` for non-atomic reads: if the vendored
detector reports a race on a byte whose Miri cell is below the trusted
cell, and the trusted thread clock embeds into the read-tagged Miri clock,
then the trusted `applyNaReadRange` starting at that byte does not
succeed. -/
theorem race_miriSc_implies_race_annealConc_read {tid : ThreadId}
    {hbCur : HbClock} {off n : Nat} {extra : AllocConcExtra}
    {m : Miri.Concurrency.MemoryCellClocks}
    {thread : Miri.Concurrency.ThreadClockSet} {tagged : Miri.Concurrency.VClock}
    (index : Miri.Concurrency.VectorIdx) (readType : Miri.Concurrency.NaReadType)
    (htag : thread.clock.applyReadType index readType = .ok tagged)
    (hrel : MiriCellBelow m (getCellClock extra off))
    (hclk : HbLeMiriVClock hbCur tagged)
    (hidx : MiriIndexDecodes tagged m.write.1)
    (hrace : (m.nonAtomicReadDetect thread index readType).result
      = .race) :
    ∀ extra', applyNaReadRange tid hbCur off (n + 1) extra ≠
      .ok extra' := by
  intro extra' hok
  exact miri_na_read_no_race_of_anneal_guard index readType htag hrel hclk
    hidx (naReadGuard_of_ok hok) hrace

end Anneal.MirCorrespondence.ConcMiriScSim
