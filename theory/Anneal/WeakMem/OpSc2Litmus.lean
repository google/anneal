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
public import Anneal.WeakMem.MirWpBridge

public section

namespace Anneal.WeakMem.OpSc2Litmus

open Trusted.MirAst Trusted.MirSemantics Trusted.Concurrency
open Anneal.WeakMem.MirWpBridge

/-!
# Kernel-Checked `Op-SC2'` Litmus Gate (`Anneal.WeakMem.OpSc2Litmus`)

Direct operational litmus verification over `Trusted.Concurrency`'s real
`ORC11` + `Op-SC2'` transitions behind the fail-closed `SeqCst` gate
(`applyAtomicLoadGated`, `applyAtomicStoreGated`, `applyAtomicRmwGated`,
`applyFenceOrc11`,
`applyNaWriteRange`, `applyNaReadRange`, `ConcurrentState`, `ConcThreadState`).
Zero toy copies, zero `sorry`, zero banned tactics, zero `._unsafe_rec`,
standard axioms only.

## Coverage

1. **Allowed weak / synchronized outcomes (concrete reachable traces):**
   - `rwc_sc_acq_allowed`: `RWC+sc+acq` `(1, 0, 0)` (proving `Acquire` load
     does not consult `sGlobalSc`/`sHbCur`, preserving C++20 `P0668R5`).
   - `p4_acqrel_fence_iriw_allowed`: 4-thread `W_sc` + `fence(AcqRel)` IRIW
     `(1, 0, 1, 0)` allowed (contrasted with `iriw_sc_fence_forbidden`).
   - `p4_acqrel_fence_sync_chain_allowed`: 4-thread synchronized `fence(AcqRel)`
     relay propagating non-atomic payload ownership race-free (`(1, 1, 1, 42)`).
   - `two_plus_two_w_rmw_rlx_interior_allowed`: `2+2W-RMW+rlx` interior RMW
     attachment before plain stores.
   - `sb_rlx_allowed`, `mp_rlx_allowed`: `Relaxed` baseline sanity witnesses.
2. **Forbidden outcomes (exhaustive across ALL interleavings, ALL `DenseTime`
   timestamps, and ALL `msgIdx` choices):**
   - `sb_sc_forbidden`: `SB+sc` `(0, 0)` forbidden.
   - `iriw_sc_forbidden` & `iriw_rlx_writes_sc_reads_forbidden`: `IRIW+sc` and
     `IRIW+rlx_writes+sc_reads` `(1, 0, 1, 0)` forbidden.
   - `iriw_sc_fence_forbidden`: 4-thread `IRIW+sc_fence` `(1, 0, 1, 0)`
     forbidden.
   - `rwc_sc_forbidden`: all-`SeqCst` `RWC+sc` `(1, 0, 0)` forbidden.
   - `mp_rel_acq_forbidden` & `mp_sc_forbidden`: `MP` `(1, 0)` forbidden.
   - `two_plus_two_w_sc_forbidden` & `two_plus_two_w_rmw_sc_forbidden`:
     `2+2W+sc` and `2+2W-RMW+sc` cyclic MO order `(2 <mo 1)` on both locations
     forbidden.
   - `wrc_rel_acq_forbidden` & `wrc_sc_forbidden`: `WRC` `(1, 1, 0)` forbidden.
   - `lb_rlx_forbidden`: `LB+rlx` out-of-thin-air `(1, 1)` forbidden.
3. **Fail-closed `SeqCst` gate (`scGate`) canaries:** `Op-SC2'` orders `SeqCst`
   accesses by execution, which RC11 does not require once `SeqCst` is mixed
   with other orderings. Section 6 checks that such executions fault instead
   of being dropped:
   - `mp_sc_data_rlx_flag_stale_sc_load_faults`: after `r0 = 1`, the stale
     `R_sc(x)` of the RC11-allowed `(r0 = 1, r1 = 0)` execution
     (`Rc11DeclarativeCanaries.mp_sc_data_rlx_flag_allows_weak_drf`) is
     rejected by the core load and faults through `applyAtomicLoadGated`.
   - `iriw_rlx_writes_sc_reads_stale_sc_load_faults`: the last stale `R_sc(x)`
     of `IRIW+rlx_writes+sc_reads` `(1, 0, 1, 0)` faults likewise. That
     outcome is unreachable here (`iriw_rlx_writes_sc_reads_forbidden`), but
     `Trusted.Correspondence.Rc11Declarative` relates `SeqCst` events on one
     location through `mo ∪ rb` only, and `R_sc ; rb ; W_rlx ; rf ; R_sc` is
     not such an edge.
   - `sb_rlx_sc_fence_raised_view_faults` and
     `rlx_chain_sc_fence_stale_load_faults`: a `fence(SeqCst)` that raises its
     thread's view above what the thread itself observed, combined with
     `Relaxed` accesses, faults at the next atomic access.
   - `sb_sc_stale_sc_load_rejects_without_fault` and
     `mp_sc_data_rlx_flag_fresh_allowed`: all-`SeqCst` rejections stay silent
     and non-rejected mixed paths stay reachable.
-/

/-! ## 1. `DenseTime`, `List`, and Pool Helpers -/

@[expose] def tInit : DenseTime := .pos .mid
@[expose] def tStep1 : DenseTime := .pos (.right .mid)
@[expose] def tStep2 : DenseTime := .pos (.right (.right .mid))
@[expose] def tStepMid1 : DenseTime := .pos (.right (.left .mid))
@[expose] def tStepMid2 : DenseTime := .pos (.right (.right (.left .mid)))

@[expose] def bVal (n : UInt8) : List AllocByte := [.init n none]

@[expose] def msgVal (m : AtomicMsgInterval) : Option UInt8 :=
  match m.bytes with
  | [.init v _] => some v
  | _ => none

@[expose] def initZeroMsg : AtomicMsgInterval :=
  { fromTs := .bot, toTs := tInit, bytes := bVal 0
    relMoView := [], relHbClock := [], sRel := [] }

private theorem posDyadic_eq_of_beq_lit :
    ∀ (a b : PosDyadic), PosDyadic.beq a b = true → a = b
  | .mid, .mid, _ => rfl
  | .left a, .left b, h => congrArg PosDyadic.left (posDyadic_eq_of_beq_lit a b h)
  | .right a, .right b, h => congrArg PosDyadic.right (posDyadic_eq_of_beq_lit a b h)
  | .mid, .left _, h | .mid, .right _, h
  | .left _, .mid, h | .left _, .right _, h
  | .right _, .mid, h | .right _, .left _, h => by nomatch h

private theorem denseTime_eq_of_beq :
    ∀ {a b : DenseTime}, DenseTime.beq a b = true → a = b
  | .bot, .bot, _ => rfl
  | .pos pa, .pos pb, h => congrArg DenseTime.pos (posDyadic_eq_of_beq_lit pa pb h)
  | .bot, .pos _, h | .pos _, .bot, h => by nomatch h

theorem concDenseLt_of_le_of_lt {a b c : DenseTime}
    (hab : ConcDenseLe a b) (hbc : ConcDenseLt b c) : ConcDenseLt a c := by
  dsimp only [ConcDenseLe, DenseTime.le] at hab
  cases h1 : DenseTime.lt a b with
  | true => exact concDenseLt_trans h1 hbc
  | false =>
    rw [h1] at hab
    change DenseTime.beq a b = true at hab
    have heq := denseTime_eq_of_beq hab
    subst heq; exact hbc

theorem concDenseLt_of_lt_of_le {a b c : DenseTime}
    (hab : ConcDenseLt a b) (hbc : ConcDenseLe b c) : ConcDenseLt a c := by
  dsimp only [ConcDenseLe, DenseTime.le] at hbc
  cases h2 : DenseTime.lt b c with
  | true => exact concDenseLt_trans hab h2
  | false =>
    rw [h2] at hbc
    change DenseTime.beq b c = true at hbc
    have heq := denseTime_eq_of_beq hbc
    subst heq; exact hab

theorem concDenseLt_not_le {a b : DenseTime}
    (hlt : ConcDenseLt a b) (hle : ConcDenseLe b a) : False :=
  concDenseLt_irrefl a (concDenseLt_of_lt_of_le hlt hle)

private theorem listAll_mem {α : Type} {p : α → Bool} {xs : List α} {x : α}
    (hall : xs.all p = true) (hmem : x ∈ xs) : p x = true := by
  induction xs with
  | nil => nomatch hmem
  | cons hd tl ih =>
    dsimp only [List.all] at hall
    cases h1 : p hd with
    | false => rw [h1] at hall; nomatch hall
    | true =>
      rw [h1] at hall
      cases hmem with
      | head => exact h1
      | tail _ hm => exact ih hall hm

private theorem listGet?_mem {α : Type} :
    ∀ {xs : List α} {i : Nat} {x : α}, listGet? xs i = some x → x ∈ xs
  | [], _, _, h => by nomatch h
  | hd :: _, 0, _, h => by
    dsimp only [listGet?] at h; injection h with heq; subst heq; exact List.Mem.head _
  | _ :: tl, n + 1, x, h => List.Mem.tail _ (listGet?_mem h)

private theorem listMem_append_left {α : Type} {x : α} {xs ys : List α}
    (h : x ∈ xs) : x ∈ xs ++ ys := by
  induction xs with
  | nil => nomatch h
  | cons _ _ ih =>
    cases h with
    | head => exact List.Mem.head _
    | tail _ hm => exact List.Mem.tail _ (ih hm)

private theorem listMem_append_elim {α : Type} {x : α} {xs ys : List α}
    (h : x ∈ xs ++ ys) : x ∈ xs ∨ x ∈ ys := by
  induction xs with
  | nil => exact Or.inr h
  | cons _ _ ih =>
    cases h with
    | head => exact Or.inl (List.Mem.head _)
    | tail _ hm =>
      cases ih hm with
      | inl hl => exact Or.inl (List.Mem.tail _ hl)
      | inr hr => exact Or.inr hr

private theorem listMem_singleton_eq {α : Type} {x y : α} (h : x ∈ [y]) : x = y := by
  cases h with
  | head => rfl
  | tail _ hm => nomatch hm

private theorem listGet?_listSet_eq {α : Type} :
    ∀ (xs : List α) (i : Nat) (v : α) (old : α),
      listGet? xs i = some old → listGet? (listSet xs i v) i = some v
  | [], _, _, _, h => by nomatch h
  | _ :: _, 0, _, _, _ => rfl
  | _ :: tl, n + 1, v, old, h => listGet?_listSet_eq tl n v old h

private theorem listGet?_listSet_ne {α : Type} :
    ∀ (xs : List α) (i j : Nat) (v : α),
      i ≠ j → listGet? (listSet xs i v) j = listGet? xs j
  | [], _, _, _, _ => rfl
  | _ :: _, 0, 0, _, hne => False.elim (hne rfl)
  | _ :: _, 0, _ + 1, _, _ => rfl
  | _ :: _, _ + 1, 0, _, _ => rfl
  | _ :: tl, n + 1, m + 1, v, hne =>
    listGet?_listSet_ne tl n m v (fun h => hne (congrArg Nat.succ h))

private theorem disjointFromPool_init_gt {fromTs toTs : DenseTime}
    {msgs : List AtomicMsgInterval}
    (hInit : initZeroMsg ∈ msgs)
    (hLt : ConcDenseLt fromTs toTs)
    (hDisj : disjointFromPool fromTs toTs msgs = true) :
    ConcDenseLt tInit toTs := by
  dsimp only [disjointFromPool] at hDisj
  have hNoOv : (!intervalsOverlap fromTs toTs .bot tInit) = true :=
    listAll_mem (p := fun m => !intervalsOverlap fromTs toTs m.fromTs m.toTs) hDisj hInit
  have hBotTo : DenseTime.lt .bot toTs = true := by
    cases toTs with
    | bot =>
      cases fromTs with
      | bot => nomatch hLt
      | pos _ => nomatch hLt
    | pos _ => rfl
  have hNotLt : DenseTime.lt fromTs tInit = false := by
    dsimp only [intervalsOverlap] at hNoOv
    rw [hBotTo] at hNoOv
    cases h : DenseTime.lt fromTs tInit with
    | false => rfl
    | true => rw [h] at hNoOv; nomatch hNoOv
  cases concDenseLt_trichotomy fromTs tInit with
  | inl hlt => rw [hlt] at hNotLt; nomatch hNotLt
  | inr hrest =>
    cases hrest with
    | inl heq => subst heq; exact hLt
    | inr hgt => exact concDenseLt_trans hgt hLt

private theorem listFind_filter_ne_lit {α : Type} (key : α → Nat) {a b : Nat} (hne : a ≠ b)
    (xs : List α) :
    (xs.filter (fun p => !Nat.beq (key p) a)).find? (fun p => Nat.beq (key p) b) =
      xs.find? (fun p => Nat.beq (key p) b) := by
  induction xs with
  | nil => rfl
  | cons hd tl ih =>
    dsimp only [List.filter]
    cases h1 : Nat.beq (key hd) a with
    | true =>
      dsimp only [Bool.not, List.find?]
      cases h2 : Nat.beq (key hd) b with
      | false => dsimp only; exact ih
      | true =>
        exact False.elim (hne ((Nat.eq_of_beq_eq_true h1).symm.trans
          (Nat.eq_of_beq_eq_true h2)))
    | false =>
      dsimp only [Bool.not, List.find?]
      cases Nat.beq (key hd) b with
      | true => rfl
      | false => dsimp only; exact ih

private theorem getExtra_setExtra_eq_lit (extras : List AllocConcExtra) (ex : AllocConcExtra) :
    getExtra (setExtra extras ex) ex.allocId = ex := by
  dsimp only [getExtra, setExtra, List.find?]; rw [Nat.beq_refl]

private theorem getExtra_setExtra_ne_lit (extras : List AllocConcExtra) (ex : AllocConcExtra)
    {aid : AllocId} (hne : ex.allocId ≠ aid) :
    getExtra (setExtra extras ex) aid = getExtra extras aid := by
  dsimp only [getExtra, setExtra, List.find?]
  have hb : Nat.beq ex.allocId aid = false := by
    cases h : Nat.beq ex.allocId aid with
    | false => rfl
    | true => exact False.elim (hne (Nat.eq_of_beq_eq_true h))
  rw [hb]; dsimp only
  rw [listFind_filter_ne_lit AllocConcExtra.allocId hne extras]

private theorem findPool_setPool_same (ex : AllocConcExtra) (p : AtomicPoolEntry) :
    findPool (setPool ex p) p.off p.size = some p := by
  dsimp only [findPool, setPool, List.find?]
  rw [Nat.beq_refl, Nat.beq_refl]; rfl

private theorem findPool_bumpHighWaterRange (ex : AllocConcExtra) (off sz : Nat)
    (ts : DenseTime) (pOff pSz : Nat) :
    findPool (bumpHighWaterRange ex off sz ts) pOff pSz = findPool ex pOff pSz := by
  revert ex off
  induction sz with
  | zero => intro _ _; rfl
  | succ n ih =>
    intro ex off
    exact ih (bumpHighWaterByte ex off ts) (off + 1)

private theorem getCellClock_bumpHighWaterRange (ex : AllocConcExtra) (off sz : Nat)
    (ts : DenseTime) (b : Nat) :
    getCellClock (bumpHighWaterRange ex off sz ts) b = getCellClock ex b := by
  revert ex off
  induction sz with
  | zero => intro _ _; rfl
  | succ n ih =>
    intro ex off
    exact ih (bumpHighWaterByte ex off ts) (off + 1)

private theorem allocId_bumpHighWaterRange (ex : AllocConcExtra) (off sz : Nat)
    (ts : DenseTime) :
    (bumpHighWaterRange ex off sz ts).allocId = ex.allocId := by
  revert ex off
  induction sz with
  | zero => intro _ _; rfl
  | succ n ih =>
    intro ex off
    exact ih (bumpHighWaterByte ex off ts) (off + 1)

private theorem getCellClock_setCellClock_eq_lit (ex : AllocConcExtra) (b : Nat)
    (c : MemoryCellClocks) : getCellClock (setCellClock ex b c) b = c := by
  dsimp only [getCellClock, setCellClock, List.find?]; rw [Nat.beq_refl]

private theorem dec_ite_bool_true_lit {α : Type} {c : Bool} (h : c = true) (t e : α) :
    (if c then t else e) = t := by
  subst h; rfl

private theorem dec_ite_bool_false_lit {α : Type} {c : Bool} (h : c = false) (t e : α) :
    (if c then t else e) = e := by
  subst h; rfl

/-! ## 2. Direct `Trusted.Concurrency` Litmus Machine -/

/-- Atomic instruction executed directly on `Trusted.Concurrency`. -/
inductive LitmusInstr where
  | load (ord : AtomicOrdering) (aid : AllocId) (reg : Nat)
  | store (ord : AtomicOrdering) (aid : AllocId) (val : UInt8)
  | rmwSwap (ord : AtomicOrdering) (aid : AllocId) (val : UInt8) (reg : Nat)
  | fence (ord : AtomicOrdering)

/-- Per-thread register lookup (`none` if unwritten). -/
@[expose] noncomputable def regGet (regs : List (Nat × UInt8)) (r : Nat) : Option UInt8 :=
  match regs.find? (fun p => Nat.beq p.1 r) with
  | some (_, v) => some v
  | none => none

/-- Per-thread register update (preserves other registers). -/
@[expose] noncomputable def regSet (regs : List (Nat × UInt8)) (r : Nat) (v : UInt8) :
    List (Nat × UInt8) :=
  (r, v) :: regs.filter (fun p => !Nat.beq p.1 r)

private theorem regGet_regSet_eq (regs : List (Nat × UInt8)) (r : Nat) (v : UInt8) :
    regGet (regSet regs r v) r = some v := by
  dsimp only [regGet, regSet, List.find?]; rw [Nat.beq_refl]

private theorem regGet_regSet_ne (regs : List (Nat × UInt8)) {r r' : Nat} (hne : r ≠ r')
    (v : UInt8) : regGet (regSet regs r v) r' = regGet regs r' := by
  dsimp only [regGet, regSet, List.find?]
  have hb : Nat.beq r r' = false := by
    cases h : Nat.beq r r' with
    | false => rfl
    | true => exact False.elim (hne (Nat.eq_of_beq_eq_true h))
  rw [hb]; dsimp only
  rw [listFind_filter_ne_lit Prod.fst hne regs]

/-- Direct litmus execution state wrapping
`Trusted.Concurrency.ConcurrentState`. -/
structure LitmusState where
  conc : ConcurrentState
  pcs : List Nat
  regs : List (List (Nat × UInt8))

@[expose] noncomputable def getPc (s : LitmusState) (tid : ThreadId) : Nat :=
  (listGet? s.pcs tid).getD 0

@[expose] noncomputable def getReg (s : LitmusState) (tid : ThreadId) (r : Nat) : Option UInt8 :=
  match listGet? s.regs tid with
  | some rs => regGet rs r
  | none => none

@[expose] noncomputable def getThreadMoCur (s : LitmusState) (tid : ThreadId) : MoView :=
  match listGet? s.conc.threads tid with
  | some th => th.moCur
  | none => []

@[expose] noncomputable def poolMsgsOf (s : ConcurrentState) (aid : AllocId) :
    List AtomicMsgInterval :=
  match findPool (getExtra s.concExtras aid) 0 1 with
  | some p => p.msgs
  | none => [initZeroMsg]

@[expose] def mkAtomicAlloc (aid : AllocId) : Allocation :=
  { allocId := aid, alignLog2 := 0, mutability := .mut, bytes := bVal 0, live := true }

@[expose] noncomputable def mkLitmusAllocsAux : Nat → Nat → List Allocation
  | _, 0 => []
  | nextId, n + 1 => mkAtomicAlloc nextId :: mkLitmusAllocsAux (nextId + 1) n

@[expose] noncomputable def mkLitmusThreadsAux : Nat → Nat → List ConcThreadState
  | _, 0 => []
  | tid, n + 1 => initConcThreadState tid [] :: mkLitmusThreadsAux (tid + 1) n

@[expose] noncomputable def replicateNat : Nat → Nat → List Nat
  | _, 0 => []
  | v, n + 1 => v :: replicateNat v n

@[expose] noncomputable def replicateEmptyRegs : Nat → List (List (Nat × UInt8))
  | 0 => []
  | n + 1 => [] :: replicateEmptyRegs n

/-- Construct an initial `LitmusState` backed by a live 1-byte `Allocation`
for each atomic location `1 .. numLocs` and `numThreads` freshly initialized
`ConcThreadState`s (all `sGlobalSc = []`, `moCur = []`, `sHbCur = []`). -/
@[expose] noncomputable def initLitmusState (numThreads numLocs : Nat) : LitmusState :=
  let allocs := mkLitmusAllocsAux 1 numLocs
  let cm : CallerMemory := { allocations := allocs }
  let mem0 := entryMemoryWithCaller cm
  { conc :=
      { mem := mem0
        callerMem := cm
        concExtras := syncExtrasWithMem mem0 []
        threads := mkLitmusThreadsAux 0 numThreads
        sGlobalSc := []
        futexTable := [] }
    pcs := replicateNat 0 numThreads
    regs := replicateEmptyRegs numThreads }

/-- Single operational litmus step invoking `Trusted.Concurrency`'s real
`ORC11` + `Op-SC2'` transitions behind the fail-closed `SeqCst` gate
(`applyAtomicLoadGated`, `applyAtomicStoreGated`, `applyAtomicRmwGated`,
`applyFenceOrc11`). A faulting transition has no successor state. -/
@[expose] noncomputable def litmusStep (prog : List (List LitmusInstr))
    (s : LitmusState) (tid : ThreadId) (act : ConcThreadAction) : Option LitmusState :=
  match listGet? prog tid, listGet? s.pcs tid, listGet? s.conc.threads tid, listGet? s.regs tid with
  | some instrs, some pc, some th, some thRegs =>
    match listGet? instrs pc with
    | none => none
    | some (.load ord aid reg) =>
      match act with
      | .atomicSelect msgIdx _ _ _ =>
        match applyAtomicLoadGated tid ord aid 0 1 msgIdx s.conc th with
        | some (.ok ([.init v _], exs', th', g')) =>
          some
            { conc := { s.conc with
                concExtras := exs'
                threads := listSet s.conc.threads tid (tickThreadHb th')
                sGlobalSc := g' }
              pcs := listSet s.pcs tid (pc + 1)
              regs := listSet s.regs tid (regSet thRegs reg v) }
        | _ => none
      | _ => none
    | some (.store ord aid val) =>
      match act with
      | .atomicSelect _ fromTs toTs _ =>
        match applyAtomicStoreGated tid ord aid 0 1 fromTs toTs (bVal val) s.conc th with
        | some (.ok (mem', exs', th', g')) =>
          some
            { conc := { s.conc with
                mem := mem'
                concExtras := exs'
                threads := listSet s.conc.threads tid (tickThreadHb th')
                sGlobalSc := g' }
              pcs := listSet s.pcs tid (pc + 1)
              regs := s.regs }
        | _ => none
      | _ => none
    | some (.rmwSwap ord aid val reg) =>
      match act with
      | .atomicSelect msgIdx _ toTs _ =>
        match applyAtomicRmwGated tid ord aid 0 1 msgIdx toTs
            (fun _ => .ok (bVal val)) s.conc th with
        | some (.ok ([.init oldV _], mem', exs', th', g')) =>
          some
            { conc := { s.conc with
                mem := mem'
                concExtras := exs'
                threads := listSet s.conc.threads tid (tickThreadHb th')
                sGlobalSc := g' }
              pcs := listSet s.pcs tid (pc + 1)
              regs := listSet s.regs tid (regSet thRegs reg oldV) }
        | _ => none
      | _ => none
    | some (.fence ord) =>
      match act with
      | .stepNormal =>
        match applyFenceOrc11 ord s.conc.sGlobalSc th with
        | .ok (th', g') =>
          some
            { conc := { s.conc with
                threads := listSet s.conc.threads tid (tickThreadHb th')
                sGlobalSc := g' }
              pcs := listSet s.pcs tid (pc + 1)
              regs := s.regs }
        | .error _ => none
      | _ => none
  | _, _, _, _ => none

/-- Reflexive-transitive closure of `litmusStep` over ALL thread schedules,
ALL `DenseTime` timestamps, and ALL `msgIdx` choices. -/
inductive LitmusReaches (prog : List (List LitmusInstr)) :
    LitmusState → LitmusState → Prop where
  | refl (s : LitmusState) : LitmusReaches prog s s
  | tail {s₁ s₂ s₃ : LitmusState} (tid : ThreadId) (act : ConcThreadAction) :
      LitmusReaches prog s₁ s₂ →
      litmusStep prog s₂ tid act = some s₃ →
      LitmusReaches prog s₁ s₃

theorem litmusReaches_inv {prog : List (List LitmusInstr)} {s₀ : LitmusState}
    (Inv : LitmusState → Prop)
    (hInit : Inv s₀)
    (hStep : ∀ s s' tid act, Inv s → litmusStep prog s tid act = some s' → Inv s') :
    ∀ s, LitmusReaches prog s₀ s → Inv s := by
  intro s hR
  induction hR with
  | refl => exact hInit
  | tail tid act _ hSt ih => exact hStep _ _ tid act ih hSt

/-- Concrete trace runner for positive reachability witnesses. -/
@[expose] noncomputable def runLitmusTrace (prog : List (List LitmusInstr))
    (s : LitmusState) : List (ThreadId × ConcThreadAction) → Option LitmusState
  | [] => some s
  | (tid, act) :: rest =>
    match litmusStep prog s tid act with
    | some s' => runLitmusTrace prog s' rest
    | none => none

private theorem litmusReaches_trans {prog : List (List LitmusInstr)}
    {a b c : LitmusState} (h1 : LitmusReaches prog a b) (h2 : LitmusReaches prog b c) :
    LitmusReaches prog a c := by
  induction h2 with
  | refl => exact h1
  | tail t a' _ hs ih => exact LitmusReaches.tail t a' ih hs

theorem litmusReaches_of_runTrace {prog : List (List LitmusInstr)} :
    ∀ (trace : List (ThreadId × ConcThreadAction)) {s s' : LitmusState},
      runLitmusTrace prog s trace = some s' → LitmusReaches prog s s'
  | [], s, s', h => by
    dsimp only [runLitmusTrace] at h; injection h with heq; subst heq
    exact LitmusReaches.refl s
  | (tid, act) :: rest, s, s', h => by
    dsimp only [runLitmusTrace] at h
    cases hSt : litmusStep prog s tid act with
    | none => rw [hSt] at h; nomatch h
    | some s1 =>
      rw [hSt] at h
      have hTail := litmusReaches_of_runTrace rest h
      exact litmusReaches_trans (LitmusReaches.tail tid act (LitmusReaches.refl s) hSt) hTail

/-! ## 3. Core Operational Invariants of `Trusted.Concurrency` Primitives -/

/-- Structural 1-byte atomic pool well-formedness for a location `aid`:
either untouched (empty pool, zero high-water, initial `0` byte in flat mem),
or framed at `(off = 0, size = 1)` with a seeded pool containing
`initZeroMsg`. -/
@[expose] def LocPoolWf (s : ConcurrentState) (aid : AllocId) : Prop :=
  let ex := getExtra s.concExtras aid
  ex.allocId = aid ∧
  (match (getCellClock ex 0).atomicOps with
   | none =>
     findPool ex 0 1 = none ∧
     getHighWater ex 0 = .bot ∧
     ∀ alloc, lookupLiveAllocRange s.mem aid 0 1 = some alloc →
       (alloc.bytes.drop 0).take 1 = bVal 0
   | some ao =>
     ao.byteSize = some 1 ∧ ao.wordBase = 0 ∧
     ∃ p, findPool ex 0 1 = some p ∧ initZeroMsg ∈ p.msgs)

private theorem applyAtomicReadRange_one_wf {tid : ThreadId} {hb : HbClock}
    {ex ex1 : AllocConcExtra} {reframed : Bool}
    (hFrame : match (getCellClock ex 0).atomicOps with
      | none => True
      | some ao => ao.byteSize = some 1 ∧ ao.wordBase = 0)
    (hRd : applyAtomicReadRange tid hb 0 1 ex = .ok (ex1, reframed)) :
    reframed = false ∧
    ex1.allocId = ex.allocId ∧
    ex1.atomicPools = ex.atomicPools ∧
    ex1.moHighWater = ex.moHighWater ∧
    ∃ ao', (getCellClock ex1 0).atomicOps = some ao' ∧
      ao'.byteSize = some 1 ∧ ao'.wordBase = 0 := by
  dsimp only [applyAtomicReadRange, natLoop] at hRd
  cases hNa : hbPairLe (getCellClock ex 0).naWrite hb with
  | false =>
    rw [hNa] at hRd; rw [dec_ite_bool_true_lit (c := !false) rfl] at hRd; nomatch hRd
  | true =>
    rw [hNa] at hRd; rw [dec_ite_bool_false_lit (c := !true) rfl] at hRd
    cases hAo : (getCellClock ex 0).atomicOps with
    | none =>
      rw [hAo] at hRd; dsimp only at hRd
      injection hRd with hPair; injection hPair with hEx hRef
      subst hEx; subst hRef
      refine ⟨rfl, rfl, rfl, rfl,
        { readVec := hbSet [] tid (hbGet hb tid), writeVec := [], byteSize := some 1, wordBase := 0 },
        ?_, rfl, rfl⟩
      rw [getCellClock_setCellClock_eq_lit]
    | some ao =>
      rw [hAo] at hFrame
      rw [hAo] at hRd; dsimp only at hRd
      have hSame : sameAtomicFrame ao 0 1 = true := by
        dsimp only [sameAtomicFrame]; rw [hFrame.1, hFrame.2]; rfl
      rw [dec_ite_bool_true_lit hSame] at hRd
      injection hRd with hPair; injection hPair with hEx hRef
      subst hEx; subst hRef
      refine ⟨rfl, rfl, rfl, rfl,
        { ao with readVec := hbSet ao.readVec tid (hbGet hb tid) },
        ?_, hFrame.1, hFrame.2⟩
      rw [getCellClock_setCellClock_eq_lit]

private theorem applyAtomicWriteRange_one_wf {tid : ThreadId} {isRmw : Bool} {hb : HbClock}
    {ex ex1 : AllocConcExtra} {reframed : Bool}
    (hFrame : match (getCellClock ex 0).atomicOps with
      | none => True
      | some ao => ao.byteSize = some 1 ∧ ao.wordBase = 0)
    (hWr : applyAtomicWriteRange tid isRmw hb 0 1 ex = .ok (ex1, reframed)) :
    reframed = false ∧
    ex1.allocId = ex.allocId ∧
    ex1.atomicPools = ex.atomicPools ∧
    ex1.moHighWater = ex.moHighWater ∧
    ∃ ao', (getCellClock ex1 0).atomicOps = some ao' ∧
      ao'.byteSize = some 1 ∧ ao'.wordBase = 0 := by
  dsimp only [applyAtomicWriteRange, natLoop] at hWr
  cases hNa : hbPairLe (getCellClock ex 0).naWrite hb with
  | false =>
    rw [hNa] at hWr; rw [dec_ite_bool_true_lit (c := !false || !_) rfl] at hWr; nomatch hWr
  | true =>
    rw [hNa] at hWr
    cases hNaR : hbLe (getCellClock ex 0).naRead hb with
    | false =>
      rw [hNaR] at hWr; rw [dec_ite_bool_true_lit (c := !true || !false) rfl] at hWr; nomatch hWr
    | true =>
      rw [hNaR] at hWr; rw [dec_ite_bool_false_lit (c := !true || !true) rfl] at hWr
      cases hAo : (getCellClock ex 0).atomicOps with
      | none =>
        rw [hAo] at hWr; dsimp only at hWr
        injection hWr with hPair; injection hPair with hEx hRef
        subst hEx; subst hRef
        refine ⟨rfl, rfl, rfl, rfl,
          { readVec := if isRmw then hbSet [] tid (hbGet hb tid) else []
            writeVec := hbSet [] tid (hbGet hb tid), byteSize := some 1, wordBase := 0 },
          ?_, rfl, rfl⟩
        rw [getCellClock_setCellClock_eq_lit]
      | some ao =>
        rw [hAo] at hFrame
        rw [hAo] at hWr; dsimp only at hWr
        have hSame : sameAtomicFrame ao 0 1 = true := by
          dsimp only [sameAtomicFrame]; rw [hFrame.1, hFrame.2]; rfl
        rw [dec_ite_bool_true_lit hSame] at hWr
        injection hWr with hPair; injection hPair with hEx hRef
        subst hEx; subst hRef
        refine ⟨rfl, rfl, rfl, rfl,
          { ao with
            readVec := if isRmw then hbSet ao.readVec tid (hbGet hb tid) else ao.readVec
            writeVec := hbSet ao.writeVec tid (hbGet hb tid) },
          ?_, hFrame.1, hFrame.2⟩
        rw [getCellClock_setCellClock_eq_lit]

private theorem findPool_off_sz {ps : List AtomicPoolEntry} {p : AtomicPoolEntry}
    (h : ps.find? (fun e => Nat.beq e.off 0 && Nat.beq e.size 1) = some p) :
    p.off = 0 ∧ p.size = 1 := by
  induction ps with
  | nil => nomatch h
  | cons hd tl ih =>
    dsimp only [List.find?] at h
    cases h1 : Nat.beq hd.off 0 with
    | false => rw [h1] at h; exact ih h
    | true =>
      rw [h1] at h
      cases h2 : Nat.beq hd.size 1 with
      | false => rw [h2] at h; exact ih h
      | true =>
        rw [h2] at h; injection h with heq; subst heq
        exact ⟨Nat.eq_of_beq_eq_true h1, Nat.eq_of_beq_eq_true h2⟩

private theorem prepareAtomicPool_one_wf {s : ConcurrentState} {aid : AllocId}
    {alloc : Allocation} {ex1 ex2 : AllocConcExtra} {pool : AtomicPoolEntry}
    (hWf : LocPoolWf s aid)
    (hAlloc : lookupLiveAllocRange s.mem aid 0 1 = some alloc)
    (hId : ex1.allocId = aid)
    (hPools : ex1.atomicPools = (getExtra s.concExtras aid).atomicPools)
    (hHw : ex1.moHighWater = (getExtra s.concExtras aid).moHighWater)
    (hAo1 : ∃ ao', (getCellClock ex1 0).atomicOps = some ao' ∧
      ao'.byteSize = some 1 ∧ ao'.wordBase = 0)
    (hPrep : prepareAtomicPool alloc ex1 false 0 1 = (ex2, pool)) :
    ex2.allocId = aid ∧
    pool.off = 0 ∧ pool.size = 1 ∧
    pool.msgs = poolMsgsOf s aid ∧
    initZeroMsg ∈ pool.msgs ∧
    findPool ex2 0 1 = some pool ∧
    ∃ ao', (getCellClock ex2 0).atomicOps = some ao' ∧
      ao'.byteSize = some 1 ∧ ao'.wordBase = 0 := by
  dsimp only [prepareAtomicPool, ensureSeededPool] at hPrep
  rw [dec_ite_bool_false_lit rfl] at hPrep
  have hFindEq : findPool ex1 0 1 = findPool (getExtra s.concExtras aid) 0 1 := by
    dsimp only [findPool]; rw [hPools]
  dsimp only [LocPoolWf] at hWf
  cases hAo0 : (getCellClock (getExtra s.concExtras aid) 0).atomicOps with
  | none =>
    rw [hAo0] at hWf
    have hNone : findPool ex1 0 1 = none := hFindEq.trans hWf.2.1
    rw [hNone] at hPrep; dsimp only at hPrep
    have hHw0 : maxHighWaterRange ex1 0 1 = .bot := by
      dsimp only [maxHighWaterRange, getHighWater]
      rw [hHw]
      change DenseTime.max (getHighWater (getExtra s.concExtras aid) 0) .bot = .bot
      rw [hWf.2.2.1]; rfl
    have hBytes0 : (alloc.bytes.drop 0).take 1 = bVal 0 := hWf.2.2.2 alloc hAlloc
    injection hPrep with hEx2 hPool
    subst hEx2; subst hPool
    have hPoolMsgs :
        [{ fromTs := maxHighWaterRange ex1 0 1
           toTs := DenseTime.stepRight (maxHighWaterRange ex1 0 1)
           bytes := (alloc.bytes.drop 0).take 1
           relMoView := [], relHbClock := [], sRel := [] }] = [initZeroMsg] := by
      rw [hHw0, hBytes0]; rfl
    have hPoolEq : poolMsgsOf s aid = [initZeroMsg] := by
      dsimp only [poolMsgsOf]; rw [hWf.2.1]
    refine ⟨(allocId_bumpHighWaterRange _ 0 1 _).trans hId, rfl, rfl, ?_, ?_, ?_, ?_⟩
    · rw [hPoolMsgs, hPoolEq]
    · rw [hPoolMsgs]; exact List.Mem.head _
    · rw [findPool_bumpHighWaterRange]; exact findPool_setPool_same ex1 _
    · rw [getCellClock_bumpHighWaterRange]; exact hAo1
  | some ao0 =>
    rw [hAo0] at hWf
    let ⟨p, hFindP, hInitMem⟩ := hWf.2.2.2
    have hSome : findPool ex1 0 1 = some p := hFindEq.trans hFindP
    rw [hSome] at hPrep; dsimp only at hPrep
    injection hPrep with hEx2 hPool
    subst hEx2; subst hPool
    have hOffSz : p.off = 0 ∧ p.size = 1 := findPool_off_sz hFindP
    have hPoolEq : poolMsgsOf s aid = p.msgs := by
      dsimp only [poolMsgsOf]; rw [hFindP]
    exact ⟨hId, hOffSz.1, hOffSz.2, hPoolEq.symm, hInitMem, hSome, hAo1⟩

private theorem updateAllocBytes_findAllocation_ne_aux (aid aid' : AllocId)
    (off : Nat) (rep : List AllocByte) (hne : aid ≠ aid') :
    ∀ xs : List Allocation,
      findAllocation aid'
        (xs.map (fun a => if Nat.beq a.allocId aid then { a with bytes := spliceBytes a.bytes off rep } else a)) =
        findAllocation aid' xs
  | [] => rfl
  | hd :: tl => by
    dsimp only [List.map]
    cases h1 : Nat.beq hd.allocId aid with
    | true =>
      rw [dec_ite_bool_true_lit (c := true) rfl]; dsimp only [findAllocation]
      have hEq := Nat.eq_of_beq_eq_true h1
      have hNe : Nat.beq hd.allocId aid' = false := by
        cases h2 : Nat.beq hd.allocId aid' with
        | false => rfl
        | true => exact False.elim (hne (hEq.symm.trans (Nat.eq_of_beq_eq_true h2)))
      rw [hNe, dec_ite_bool_false_lit (c := false) rfl]
      exact updateAllocBytes_findAllocation_ne_aux aid aid' off rep hne tl
    | false =>
      rw [dec_ite_bool_false_lit (c := false) rfl]; dsimp only [findAllocation]
      cases h2 : Nat.beq hd.allocId aid' with
      | true => rw [dec_ite_bool_true_lit (c := true) rfl]; rfl
      | false =>
        rw [dec_ite_bool_false_lit (c := false) rfl]
        exact updateAllocBytes_findAllocation_ne_aux aid aid' off rep hne tl

private theorem updateAllocBytes_findAllocation_ne (m : MemoryState) (aid aid' : AllocId)
    (off : Nat) (rep : List AllocByte) (hne : aid ≠ aid') :
    findAllocation aid' (updateAllocBytes m aid off rep).allocations =
      findAllocation aid' m.allocations :=
  updateAllocBytes_findAllocation_ne_aux aid aid' off rep hne m.allocations

private theorem applyLoadViewUpdate_sGlobalSc_mono (ord : AtomicOrdering) (addr : AllocAddr)
    (msg : AtomicMsgInterval) (g : MoView) (th : ConcThreadState) :
    ConcMoViewLe g (applyLoadViewUpdate ord addr msg g th).2 := by
  dsimp only [applyLoadViewUpdate]
  cases AtomicOrdering.beq ord .seqCst with
  | true => rw [dec_ite_bool_true_lit rfl]; exact concMoViewLe_set_right g addr msg.toTs
  | false => rw [dec_ite_bool_false_lit rfl]; exact concMoViewLe_refl g

private theorem commitAtomicStoreMsg_sGlobalSc_mono (ord : AtomicOrdering) (aid : AllocId)
    (off sz : Nat) (fromTs toTs : DenseTime) (bs : List AllocByte)
    (mem : MemoryState) (ex : AllocConcExtra) (pool : AtomicPoolEntry)
    (g : MoView) (th : ConcThreadState) :
    ConcMoViewLe g (commitAtomicStoreMsg ord aid off sz fromTs toTs bs mem ex pool g th).2.2.2 := by
  dsimp only [commitAtomicStoreMsg]
  cases AtomicOrdering.beq ord .seqCst with
  | true => rw [dec_ite_bool_true_lit rfl]; exact concMoViewLe_set_right g (aid, off) toTs
  | false => rw [dec_ite_bool_false_lit rfl]; exact concMoViewLe_refl g

private theorem commitAtomicRmwMsg_sGlobalSc_mono (ord : AtomicOrdering) (aid : AllocId)
    (off sz : Nat) (toTs : DenseTime) (msg : AtomicMsgInterval) (bs : List AllocByte)
    (mem : MemoryState) (ex : AllocConcExtra) (pool : AtomicPoolEntry)
    (g : MoView) (th : ConcThreadState) :
    ConcMoViewLe g (commitAtomicRmwMsg ord aid off sz toTs msg bs mem ex pool g th).2.2.2 := by
  dsimp only [commitAtomicRmwMsg]
  cases AtomicOrdering.beq ord .seqCst with
  | true => rw [dec_ite_bool_true_lit rfl]; exact concMoViewLe_set_right g (aid, off) toTs
  | false => rw [dec_ite_bool_false_lit rfl]; exact concMoViewLe_refl g

private theorem commitAtomicRmwMsg_cur_mono (ord : AtomicOrdering) (aid : AllocId)
    (off sz : Nat) (toTs : DenseTime) (msg : AtomicMsgInterval) (bs : List AllocByte)
    (mem : MemoryState) (ex : AllocConcExtra) (pool : AtomicPoolEntry)
    (g : MoView) (th : ConcThreadState) :
    ConcMoViewLe th.moCur
      (commitAtomicRmwMsg ord aid off sz toTs msg bs mem ex pool g th).2.2.1.moCur := by
  dsimp only [commitAtomicRmwMsg]
  cases (AtomicOrdering.beq ord .acquire || AtomicOrdering.beq ord .acqRel ||
      AtomicOrdering.beq ord .seqCst) with
  | true =>
    rw [dec_ite_bool_true_lit rfl]
    exact concMoViewLe_trans (concMoViewLe_join_left _ _) (concMoViewLe_set_right _ _ _)
  | false =>
    rw [dec_ite_bool_false_lit rfl]
    exact concMoViewLe_set_right _ _ _

private theorem getExtra_sync_empty_aux (aid : AllocId) :
    ∀ (xs : List Allocation),
      (match (xs.map (fun a => getExtra [] a.allocId)).find? (fun e => Nat.beq e.allocId aid) with
       | some e => e
       | none => AllocConcExtra.emptyFor aid) = AllocConcExtra.emptyFor aid
  | [] => rfl
  | hd :: tl => by
    dsimp only [List.map, List.find?, getExtra, AllocConcExtra.emptyFor]
    cases h : Nat.beq hd.allocId aid with
    | true =>
      have heq := Nat.eq_of_beq_eq_true h; subst heq; rfl
    | false => exact getExtra_sync_empty_aux aid tl

private theorem findAllocation_mkLitmus_bytes :
    ∀ (base n : Nat) (aid : AllocId) (a : Allocation),
      findAllocation aid (mkLitmusAllocsAux base n) = some a → a.bytes = bVal 0
  | _, 0, _, _, h => by nomatch h
  | base, n + 1, aid, a, h => by
    dsimp only [mkLitmusAllocsAux, findAllocation, mkAtomicAlloc] at h
    cases hb : Nat.beq base aid with
    | true =>
      rw [hb] at h; rw [dec_ite_bool_true_lit (c := true) rfl] at h; injection h with heq; subst heq; rfl
    | false =>
      rw [hb] at h; rw [dec_ite_bool_false_lit (c := false) rfl] at h
      exact findAllocation_mkLitmus_bytes (base + 1) n aid a h

private theorem initLitmusState_locPoolWf (numThreads numLocs : Nat) (loc : AllocId) :
    LocPoolWf (initLitmusState numThreads numLocs).conc loc := by
  dsimp only [LocPoolWf, initLitmusState]
  have hEx : getExtra (syncExtrasWithMem (entryMemoryWithCaller { allocations := mkLitmusAllocsAux 1 numLocs }) []) loc =
      AllocConcExtra.emptyFor loc :=
    getExtra_sync_empty_aux loc _
  rw [hEx]
  refine ⟨rfl, rfl, rfl, ?_⟩
  intro alloc hLk
  dsimp only [lookupLiveAllocRange, entryMemoryWithCaller] at hLk
  cases hFind : findAllocation loc (mkLitmusAllocsAux 1 numLocs) with
  | none => rw [hFind] at hLk; nomatch hLk
  | some a =>
    rw [hFind] at hLk; dsimp only at hLk
    cases hCond : (a.live && isInBounds a 0 1) with
    | false => rw [hCond] at hLk; rw [dec_ite_bool_false_lit (c := false) rfl] at hLk; nomatch hLk
    | true =>
      rw [hCond] at hLk; rw [dec_ite_bool_true_lit (c := true) rfl] at hLk
      injection hLk with heq; subst heq
      have hBytes := findAllocation_mkLitmus_bytes 1 numLocs loc a hFind
      rw [hBytes]; rfl

private theorem litmusStep_load_props {prog : List (List LitmusInstr)}
    {s s' : LitmusState} {tid : ThreadId} {act : ConcThreadAction}
    {instrs : List LitmusInstr} {pc : Nat} {th : ConcThreadState} {thRegs : List (Nat × UInt8)}
    {ord : AtomicOrdering} {aid : AllocId} {reg : Nat}
    (hProg : listGet? prog tid = some instrs)
    (hPc : listGet? s.pcs tid = some pc)
    (hTh : listGet? s.conc.threads tid = some th)
    (hRegs : listGet? s.regs tid = some thRegs)
    (hInstr : listGet? instrs pc = some (.load ord aid reg))
    (hWfAll : ∀ loc, LocPoolWf s.conc loc)
    (hStep : litmusStep prog s tid act = some s') :
    ∃ (msg : AtomicMsgInterval) (v : UInt8) (th' : ConcThreadState),
      msg ∈ poolMsgsOf s.conc aid ∧
      msgVal msg = some v ∧
      ConcDenseLe (moViewGet th.moCur (aid, 0)) msg.toTs ∧
      (ord = .seqCst →
        ConcDenseLe (moViewGet s.conc.sGlobalSc (aid, 0)) msg.toTs ∧
        ConcDenseLe (moViewGet th.sHbCur (aid, 0)) msg.toTs) ∧
      (th', s'.conc.sGlobalSc) = applyLoadViewUpdate ord (aid, 0) msg s.conc.sGlobalSc th ∧
      ConcMoViewLe s.conc.sGlobalSc s'.conc.sGlobalSc ∧
      ConcMoViewLe th.moCur th'.moCur ∧
      s'.conc.threads = listSet s.conc.threads tid (tickThreadHb th') ∧
      s'.pcs = listSet s.pcs tid (pc + 1) ∧
      s'.regs = listSet s.regs tid (regSet thRegs reg v) ∧
      (∀ loc, LocPoolWf s'.conc loc) ∧
      (∀ loc, poolMsgsOf s'.conc loc = poolMsgsOf s.conc loc) := by
  dsimp only [litmusStep] at hStep
  rw [hProg, hPc, hTh, hRegs] at hStep; dsimp only at hStep
  rw [hInstr] at hStep; dsimp only at hStep
  cases act with
  | stepNormal => nomatch hStep
  | atomicSelect msgIdx _ _ _ =>
    dsimp only at hStep
    cases hG : applyAtomicLoadGated tid ord aid 0 1 msgIdx s.conc th with
    | none => rw [hG] at hStep; nomatch hStep
    | some r =>
      cases r with
      | error _ => rw [hG] at hStep; nomatch hStep
      | ok tup =>
        cases tup with
        | mk bs rest1 =>
          cases rest1 with
          | mk exs' rest2 =>
            cases rest2 with
            | mk th' g' =>
              rw [hG] at hStep
              have hLd := applyAtomicLoadGated_ok_elim hG
              cases bs with
              | nil => nomatch hStep
              | cons b0 restB =>
                cases b0 with
                | uninit => nomatch hStep
                | init v prov =>
                  cases restB with
                  | cons _ _ => nomatch hStep
                  | nil =>
                    injection hStep with hEq; subst hEq
                    let ⟨_, alloc, ex1, reframed, ex2, pool, msg,
                      hAlloc, hRd, hPrep, hMsg, hLe, hSc, hBs, hUpd⟩ :=
                      applyAtomicLoadOrc11_ok_elim hLd
                    have hWfAid := hWfAll aid
                    have hFrame : match (getCellClock (getExtra s.conc.concExtras aid) 0).atomicOps with
                        | none => True
                        | some ao => ao.byteSize = some 1 ∧ ao.wordBase = 0 := by
                      dsimp only [LocPoolWf] at hWfAid
                      cases hAo : (getCellClock (getExtra s.conc.concExtras aid) 0).atomicOps with
                      | none => exact True.intro
                      | some ao => rw [hAo] at hWfAid; exact ⟨hWfAid.2.1, hWfAid.2.2.1⟩
                    let ⟨hRefF, hId1, hPools1, hHw1, hAo1⟩ := applyAtomicReadRange_one_wf hFrame hRd
                    subst hRefF
                    let ⟨hId2, hOff, hSz, hPMsgs, hInitMem, hFind2, hAo2⟩ :=
                      prepareAtomicPool_one_wf hWfAid hAlloc (hId1.trans hWfAid.1) hPools1 hHw1 hAo1 hPrep
                    have hExsEq : exs' = setExtra s.conc.concExtras (bumpHighWaterRange ex2 0 1 msg.toTs) := by
                      cases ord with
                      | release | acqRel => dsimp only [applyAtomicLoadOrc11] at hLd; nomatch hLd
                      | relaxed | acquire =>
                        dsimp only [applyAtomicLoadOrc11] at hLd
                        rw [hAlloc] at hLd; dsimp only at hLd
                        rw [hRd] at hLd; dsimp only at hLd
                        rw [hPrep] at hLd; dsimp only at hLd
                        rw [hMsg] at hLd; dsimp only at hLd
                        rw [hLe] at hLd
                        rw [dec_ite_bool_false_lit (c := AtomicOrdering.beq _ .seqCst) rfl] at hLd
                        rw [dec_ite_bool_false_lit (c := !true || !true) rfl] at hLd
                        rw [← hUpd] at hLd; dsimp only at hLd
                        injection hLd with h1; injection h1 with h2
                        injection h2 with _ h3; injection h3 with h4 _; exact h4.symm
                      | seqCst =>
                        let ⟨hs1, hs2⟩ := hSc rfl
                        dsimp only [applyAtomicLoadOrc11] at hLd
                        rw [hAlloc] at hLd; dsimp only at hLd
                        rw [hRd] at hLd; dsimp only at hLd
                        rw [hPrep] at hLd; dsimp only at hLd
                        rw [hMsg] at hLd; dsimp only at hLd
                        rw [hLe, hs1, hs2] at hLd
                        rw [dec_ite_bool_true_lit (c := AtomicOrdering.beq .seqCst .seqCst) rfl] at hLd
                        rw [dec_ite_bool_false_lit (c := !true || !(true && true)) rfl] at hLd
                        rw [← hUpd] at hLd; dsimp only at hLd
                        injection hLd with h1; injection h1 with h2
                        injection h2 with _ h3; injection h3 with h4 _; exact h4.symm
                    have hMsgVal : msgVal msg = some v := by
                      dsimp only [msgVal]; rw [← hBs]
                    have hMsgMem : msg ∈ poolMsgsOf s.conc aid := by
                      rw [← hPMsgs]; exact listGet?_mem hMsg
                    have hGMono : ConcMoViewLe s.conc.sGlobalSc g' := by
                      have hGeq : g' = (applyLoadViewUpdate ord (aid, 0) msg s.conc.sGlobalSc th).2 :=
                        congrArg Prod.snd hUpd
                      rw [hGeq]; exact applyLoadViewUpdate_sGlobalSc_mono ord (aid, 0) msg s.conc.sGlobalSc th
                    have hCurMono : ConcMoViewLe th.moCur th'.moCur := by
                      have hTeq : th' = (applyLoadViewUpdate ord (aid, 0) msg s.conc.sGlobalSc th).1 :=
                        congrArg Prod.fst hUpd
                      rw [hTeq]
                      exact (applyLoadViewUpdate_cur_mono ord (aid, 0) msg s.conc.sGlobalSc th).1
                    have hExId : (bumpHighWaterRange ex2 0 1 msg.toTs).allocId = aid :=
                      (allocId_bumpHighWaterRange ex2 0 1 msg.toTs).trans hId2
                    refine ⟨msg, v, th', hMsgMem, hMsgVal, hLe, hSc, hUpd, hGMono, hCurMono,
                      rfl, rfl, rfl, ?_, ?_⟩
                    · intro loc
                      dsimp only [LocPoolWf]
                      rw [hExsEq]
                      cases Nat.decEq aid loc with
                      | isTrue heq =>
                        subst heq
                        have hGe : getExtra (setExtra s.conc.concExtras (bumpHighWaterRange ex2 0 1 msg.toTs)) aid =
                            bumpHighWaterRange ex2 0 1 msg.toTs := by
                          rw [← hExId]; exact getExtra_setExtra_eq_lit _ _
                        rw [hGe, getCellClock_bumpHighWaterRange, findPool_bumpHighWaterRange]
                        let ⟨ao', hAoEq, hBsz, hWb⟩ := hAo2
                        rw [hAoEq]
                        exact ⟨hExId, hBsz, hWb, pool, hFind2, hInitMem⟩
                      | isFalse hne =>
                        have hNe' : (bumpHighWaterRange ex2 0 1 msg.toTs).allocId ≠ loc := by
                          rw [hExId]; exact hne
                        rw [getExtra_setExtra_ne_lit _ _ hNe']
                        exact hWfAll loc
                    · intro loc
                      dsimp only [poolMsgsOf]
                      rw [hExsEq]
                      cases Nat.decEq aid loc with
                      | isTrue heq =>
                        subst heq
                        have hGe : getExtra (setExtra s.conc.concExtras (bumpHighWaterRange ex2 0 1 msg.toTs)) aid =
                            bumpHighWaterRange ex2 0 1 msg.toTs := by
                          rw [← hExId]; exact getExtra_setExtra_eq_lit _ _
                        rw [hGe, findPool_bumpHighWaterRange, hFind2]
                        exact hPMsgs
                      | isFalse hne =>
                        have hNe' : (bumpHighWaterRange ex2 0 1 msg.toTs).allocId ≠ loc := by
                          rw [hExId]; exact hne
                        rw [getExtra_setExtra_ne_lit _ _ hNe']

private theorem litmusStep_store_props {prog : List (List LitmusInstr)}
    {s s' : LitmusState} {tid : ThreadId} {act : ConcThreadAction}
    {instrs : List LitmusInstr} {pc : Nat} {th : ConcThreadState} {thRegs : List (Nat × UInt8)}
    {ord : AtomicOrdering} {aid : AllocId} {val : UInt8}
    (hProg : listGet? prog tid = some instrs)
    (hPc : listGet? s.pcs tid = some pc)
    (hTh : listGet? s.conc.threads tid = some th)
    (hRegs : listGet? s.regs tid = some thRegs)
    (hInstr : listGet? instrs pc = some (.store ord aid val))
    (hWfAll : ∀ loc, LocPoolWf s.conc loc)
    (hStep : litmusStep prog s tid act = some s') :
    ∃ (fromTs toTs : DenseTime) (th' : ConcThreadState),
      let newMsg := storeCommittedMsg ord aid 0 fromTs toTs (bVal val) s.conc.sGlobalSc th
      ConcDenseLt fromTs toTs ∧
      ConcDenseLt tInit toTs ∧
      ConcDenseLt (moViewGet th.moCur (aid, 0)) toTs ∧
      (ord = .seqCst → ConcDenseLt (moViewGet s.conc.sGlobalSc (aid, 0)) toTs) ∧
      th'.moCur = moViewSet th.moCur (aid, 0) toTs ∧
      s'.conc.sGlobalSc = (if AtomicOrdering.beq ord .seqCst then moViewSet s.conc.sGlobalSc (aid, 0) toTs else s.conc.sGlobalSc) ∧
      ConcMoViewLe s.conc.sGlobalSc s'.conc.sGlobalSc ∧
      ConcMoViewLe th.moCur th'.moCur ∧
      s'.conc.threads = listSet s.conc.threads tid (tickThreadHb th') ∧
      s'.pcs = listSet s.pcs tid (pc + 1) ∧
      s'.regs = s.regs ∧
      (∀ loc, LocPoolWf s'.conc loc) ∧
      poolMsgsOf s'.conc aid = poolMsgsOf s.conc aid ++ [newMsg] ∧
      (∀ loc, loc ≠ aid → poolMsgsOf s'.conc loc = poolMsgsOf s.conc loc) := by
  dsimp only [litmusStep] at hStep
  rw [hProg, hPc, hTh, hRegs] at hStep; dsimp only at hStep
  rw [hInstr] at hStep; dsimp only at hStep
  cases act with
  | stepNormal => nomatch hStep
  | atomicSelect _ fromTs toTs _ =>
    dsimp only at hStep
    cases hG : applyAtomicStoreGated tid ord aid 0 1 fromTs toTs (bVal val) s.conc th with
    | none => rw [hG] at hStep; nomatch hStep
    | some r =>
      cases r with
      | error _ => rw [hG] at hStep; nomatch hStep
      | ok tup =>
        cases tup with
        | mk mem' rest1 =>
          cases rest1 with
          | mk exs' rest2 =>
            cases rest2 with
            | mk th' g' =>
              rw [hG] at hStep; dsimp only at hStep
              have hSt := applyAtomicStoreGated_ok_elim hG
              injection hStep with hEq; subst hEq
              let ⟨_, alloc, ex1, reframed, ex2, pool, ex3,
                hAlloc, hWr, hPrep, hLt1, hLt2, hDisj, hSc, hCom, hExsEq⟩ :=
                applyAtomicStoreOrc11_ok_elim hSt
              have hWfAid := hWfAll aid
              have hFrame : match (getCellClock (getExtra s.conc.concExtras aid) 0).atomicOps with
                  | none => True
                  | some ao => ao.byteSize = some 1 ∧ ao.wordBase = 0 := by
                dsimp only [LocPoolWf] at hWfAid
                cases hAo : (getCellClock (getExtra s.conc.concExtras aid) 0).atomicOps with
                | none => exact True.intro
                | some ao => rw [hAo] at hWfAid; exact ⟨hWfAid.2.1, hWfAid.2.2.1⟩
              let ⟨hRefF, hId1, hPools1, hHw1, hAo1⟩ := applyAtomicWriteRange_one_wf hFrame hWr
              subst hRefF
              let ⟨hId2, hOff, hSz, hPMsgs, hInitMem, hFind2, hAo2⟩ :=
                prepareAtomicPool_one_wf hWfAid hAlloc (hId1.trans hWfAid.1) hPools1 hHw1 hAo1 hPrep
              have hInitGt : ConcDenseLt tInit toTs :=
                disjointFromPool_init_gt hInitMem hLt1 hDisj
              have hComEq := commitAtomicStoreMsg_eq ord aid 0 1 fromTs toTs (bVal val) s.conc.mem ex2 pool s.conc.sGlobalSc th
              rw [hCom] at hComEq
              dsimp only [appendAtomicMsg] at hComEq
              injection hComEq with hMemEq hR1
              injection hR1 with hEx3Eq hR2
              injection hR2 with hThEq hGEq
              have hCurMono : ConcMoViewLe th.moCur th'.moCur := by
                rw [hThEq]; exact concMoViewLe_set_right th.moCur (aid, 0) toTs
              have hGMono : ConcMoViewLe s.conc.sGlobalSc g' := by
                rw [hGEq]
                cases AtomicOrdering.beq ord .seqCst with
                | true => rw [dec_ite_bool_true_lit rfl]; exact concMoViewLe_set_right _ _ _
                | false => rw [dec_ite_bool_false_lit rfl]; exact concMoViewLe_refl _
              let newMsg := storeCommittedMsg ord aid 0 fromTs toTs (bVal val) s.conc.sGlobalSc th
              let pool' : AtomicPoolEntry := { pool with msgs := pool.msgs ++ [newMsg] }
              have hEx3Id : ex3.allocId = aid := by
                rw [hEx3Eq]; exact (allocId_bumpHighWaterRange _ 0 1 toTs).trans hId2
              have hFindEx3 : findPool ex3 0 1 = some pool' := by
                rw [hEx3Eq, findPool_bumpHighWaterRange]
                have hP := findPool_setPool_same ex2 pool'
                have hP'Off : pool'.off = 0 := hOff
                have hP'Sz : pool'.size = 1 := hSz
                rw [hP'Off, hP'Sz] at hP
                exact hP
              refine ⟨fromTs, toTs, th', hLt1, hInitGt, hLt2, hSc, ?_, hGEq, hGMono, hCurMono,
                rfl, rfl, rfl, ?_, ?_, ?_⟩
              · rw [hThEq]
              · intro loc
                dsimp only [LocPoolWf]
                rw [hExsEq]
                cases Nat.decEq aid loc with
                | isTrue heq =>
                  subst heq
                  have hGe : getExtra (setExtra s.conc.concExtras ex3) aid = ex3 := by
                    rw [← hEx3Id]; exact getExtra_setExtra_eq_lit _ _
                  rw [hGe, hEx3Eq, getCellClock_bumpHighWaterRange]
                  let ⟨ao', hAoEq, hBsz, hWb⟩ := hAo2
                  change (setPool ex2 pool').allocId = aid ∧ _
                  have hCellSet : getCellClock (setPool ex2 pool') 0 = getCellClock ex2 0 := rfl
                  rw [hCellSet, hAoEq]
                  refine ⟨hId2, hBsz, hWb, pool', ?_, listMem_append_left hInitMem⟩
                  rw [← hEx3Eq]; exact hFindEx3
                | isFalse hne =>
                  have hNe' : ex3.allocId ≠ loc := by rw [hEx3Id]; exact hne
                  rw [getExtra_setExtra_ne_lit _ _ hNe']
                  have hWfLoc := hWfAll loc
                  dsimp only [LocPoolWf] at hWfLoc
                  refine ⟨hWfLoc.1, ?_⟩
                  cases hAoL : (getCellClock (getExtra s.conc.concExtras loc) 0).atomicOps with
                  | none =>
                    rw [hAoL] at hWfLoc
                    refine ⟨hWfLoc.2.1, hWfLoc.2.2.1, ?_⟩
                    intro a' hLk'
                    have hLkOld : lookupLiveAllocRange s.conc.mem loc 0 1 = some a' := by
                      dsimp only [lookupLiveAllocRange] at hLk'; dsimp only [lookupLiveAllocRange]
                      rw [hMemEq] at hLk'
                      cases hCmp : DenseTime.lt (maxPoolToTs pool.msgs)
                          (storeCommittedMsg ord aid 0 fromTs toTs (bVal val) s.conc.sGlobalSc th).toTs with
                      | true =>
                        rw [dec_ite_bool_true_lit hCmp] at hLk'
                        rw [updateAllocBytes_findAllocation_ne s.conc.mem aid loc 0 _ hne] at hLk'
                        exact hLk'
                      | false =>
                        rw [dec_ite_bool_false_lit hCmp] at hLk'
                        exact hLk'
                    exact hWfLoc.2.2.2 a' hLkOld
                  | some aoL =>
                    rw [hAoL] at hWfLoc; exact hWfLoc.2
              · dsimp only [poolMsgsOf]
                rw [hExsEq]
                have hGe : getExtra (setExtra s.conc.concExtras ex3) aid = ex3 := by
                  rw [← hEx3Id]; exact getExtra_setExtra_eq_lit _ _
                rw [hGe, hFindEx3]
                dsimp only [pool']
                rw [hPMsgs]; rfl
              · intro loc hne
                dsimp only [poolMsgsOf]
                rw [hExsEq]
                have hNe' : ex3.allocId ≠ loc := by rw [hEx3Id]; exact fun h => hne h.symm
                rw [getExtra_setExtra_ne_lit _ _ hNe']

private theorem litmusStep_rmw_props {prog : List (List LitmusInstr)}
    {s s' : LitmusState} {tid : ThreadId} {act : ConcThreadAction}
    {instrs : List LitmusInstr} {pc : Nat} {th : ConcThreadState} {thRegs : List (Nat × UInt8)}
    {ord : AtomicOrdering} {aid : AllocId} {val : UInt8} {reg : Nat}
    (hProg : listGet? prog tid = some instrs)
    (hPc : listGet? s.pcs tid = some pc)
    (hTh : listGet? s.conc.threads tid = some th)
    (hRegs : listGet? s.regs tid = some thRegs)
    (hInstr : listGet? instrs pc = some (.rmwSwap ord aid val reg))
    (hWfAll : ∀ loc, LocPoolWf s.conc loc)
    (hStep : litmusStep prog s tid act = some s') :
    ∃ (msg : AtomicMsgInterval) (oldV : UInt8) (toTs : DenseTime) (th' : ConcThreadState),
      let newMsg := rmwCommittedMsg ord aid 0 toTs msg (bVal val) s.conc.sGlobalSc th
      msg ∈ poolMsgsOf s.conc aid ∧
      msgVal msg = some oldV ∧
      ConcDenseLe (moViewGet th.moCur (aid, 0)) msg.toTs ∧
      ConcDenseLt msg.toTs toTs ∧
      ConcDenseLt tInit toTs ∧
      (ord = .seqCst →
        ConcDenseLe (moViewGet s.conc.sGlobalSc (aid, 0)) msg.toTs ∧
        ConcDenseLe (moViewGet th.sHbCur (aid, 0)) msg.toTs ∧
        ConcDenseLt (moViewGet s.conc.sGlobalSc (aid, 0)) toTs) ∧
      s'.conc.sGlobalSc = (if AtomicOrdering.beq ord .seqCst then moViewSet s.conc.sGlobalSc (aid, 0) toTs else s.conc.sGlobalSc) ∧
      ConcMoViewLe s.conc.sGlobalSc s'.conc.sGlobalSc ∧
      ConcMoViewLe th.moCur th'.moCur ∧
      s'.conc.threads = listSet s.conc.threads tid (tickThreadHb th') ∧
      s'.pcs = listSet s.pcs tid (pc + 1) ∧
      s'.regs = listSet s.regs tid (regSet thRegs reg oldV) ∧
      (∀ loc, LocPoolWf s'.conc loc) ∧
      poolMsgsOf s'.conc aid = poolMsgsOf s.conc aid ++ [newMsg] ∧
      (∀ loc, loc ≠ aid → poolMsgsOf s'.conc loc = poolMsgsOf s.conc loc) := by
  dsimp only [litmusStep] at hStep
  rw [hProg, hPc, hTh, hRegs] at hStep; dsimp only at hStep
  rw [hInstr] at hStep; dsimp only at hStep
  cases act with
  | stepNormal => nomatch hStep
  | atomicSelect msgIdx _ toTs _ =>
    dsimp only at hStep
    cases hG : applyAtomicRmwGated tid ord aid 0 1 msgIdx toTs
        (fun _ => .ok (bVal val)) s.conc th with
    | none => rw [hG] at hStep; nomatch hStep
    | some r =>
      cases r with
      | error _ => rw [hG] at hStep; nomatch hStep
      | ok tup =>
        cases tup with
        | mk oldBs rest1 =>
          cases rest1 with
          | mk mem' rest2 =>
            cases rest2 with
            | mk exs' rest3 =>
              cases rest3 with
              | mk th' g' =>
                rw [hG] at hStep
                have hRmw := applyAtomicRmwGated_ok_elim hG
                cases oldBs with
                | nil => nomatch hStep
                | cons b0 restB =>
                  cases b0 with
                  | uninit => nomatch hStep
                  | init oldV prov =>
                    cases restB with
                    | cons _ _ => nomatch hStep
                    | nil =>
                      injection hStep with hEq; subst hEq
                      let ⟨alloc, ex1, reframed, ex2, pool, msg, newBytes, ex3,
                        hAlloc, hWr, hPrep, hMsg, hLe, hLt, hDisj, hSc, hComp, hOld, hCom, hExsEq⟩ :=
                        applyAtomicRmwOrc11_ok_elim hRmw
                      injection hComp with hNewB; subst hNewB
                      have hWfAid := hWfAll aid
                      have hFrame : match (getCellClock (getExtra s.conc.concExtras aid) 0).atomicOps with
                          | none => True
                          | some ao => ao.byteSize = some 1 ∧ ao.wordBase = 0 := by
                        dsimp only [LocPoolWf] at hWfAid
                        cases hAo : (getCellClock (getExtra s.conc.concExtras aid) 0).atomicOps with
                        | none => exact True.intro
                        | some ao => rw [hAo] at hWfAid; exact ⟨hWfAid.2.1, hWfAid.2.2.1⟩
                      let ⟨hRefF, hId1, hPools1, hHw1, hAo1⟩ := applyAtomicWriteRange_one_wf hFrame hWr
                      subst hRefF
                      let ⟨hId2, hOff, hSz, hPMsgs, hInitMem, hFind2, hAo2⟩ :=
                        prepareAtomicPool_one_wf hWfAid hAlloc (hId1.trans hWfAid.1) hPools1 hHw1 hAo1 hPrep
                      have hInitGt : ConcDenseLt tInit toTs :=
                        disjointFromPool_init_gt hInitMem hLt hDisj
                      have hComEq := commitAtomicRmwMsg_eq ord aid 0 1 toTs msg (bVal val) s.conc.mem ex2 pool s.conc.sGlobalSc th
                      rw [hCom] at hComEq
                      dsimp only [appendAtomicMsg] at hComEq
                      injection hComEq with hMemEq hR1
                      injection hR1 with hEx3Eq hR2
                      injection hR2 with hThEq hGEq
                      have hCurMono : ConcMoViewLe th.moCur th'.moCur := by
                        have hT := congrArg (fun x => x.2.2.1.moCur) hCom
                        rw [← hT]
                        exact commitAtomicRmwMsg_cur_mono ord aid 0 1 toTs msg (bVal val) s.conc.mem ex2 pool s.conc.sGlobalSc th
                      have hGMono : ConcMoViewLe s.conc.sGlobalSc g' := by
                        rw [hGEq]
                        cases AtomicOrdering.beq ord .seqCst with
                        | true => rw [dec_ite_bool_true_lit rfl]; exact concMoViewLe_set_right _ _ _
                        | false => rw [dec_ite_bool_false_lit rfl]; exact concMoViewLe_refl _
                      let newMsg := rmwCommittedMsg ord aid 0 toTs msg (bVal val) s.conc.sGlobalSc th
                      let pool' : AtomicPoolEntry := { pool with msgs := pool.msgs ++ [newMsg] }
                      have hEx3Id : ex3.allocId = aid := by
                        rw [hEx3Eq]; exact (allocId_bumpHighWaterRange _ 0 1 toTs).trans hId2
                      have hFindEx3 : findPool ex3 0 1 = some pool' := by
                        rw [hEx3Eq, findPool_bumpHighWaterRange]
                        have hP := findPool_setPool_same ex2 pool'
                        have hP'Off : pool'.off = 0 := hOff
                        have hP'Sz : pool'.size = 1 := hSz
                        rw [hP'Off, hP'Sz] at hP
                        exact hP
                      have hMsgVal : msgVal msg = some oldV := by
                        dsimp only [msgVal]; rw [← hOld]
                      have hMsgMem : msg ∈ poolMsgsOf s.conc aid := by
                        rw [← hPMsgs]; exact listGet?_mem hMsg
                      refine ⟨msg, oldV, toTs, th', hMsgMem, hMsgVal, hLe, hLt, hInitGt, hSc,
                        hGEq, hGMono, hCurMono, rfl, rfl, rfl, ?_, ?_, ?_⟩
                      · intro loc
                        dsimp only [LocPoolWf]
                        rw [hExsEq]
                        cases Nat.decEq aid loc with
                        | isTrue heq =>
                          subst heq
                          have hGe : getExtra (setExtra s.conc.concExtras ex3) aid = ex3 := by
                            rw [← hEx3Id]; exact getExtra_setExtra_eq_lit _ _
                          rw [hGe, hEx3Eq, getCellClock_bumpHighWaterRange]
                          let ⟨ao', hAoEq, hBsz, hWb⟩ := hAo2
                          have hCellSet : getCellClock (setPool ex2 pool') 0 = getCellClock ex2 0 := rfl
                          change (setPool ex2 pool').allocId = aid ∧ _
                          rw [hCellSet, hAoEq]
                          refine ⟨hId2, hBsz, hWb, pool', ?_, listMem_append_left hInitMem⟩
                          rw [← hEx3Eq]; exact hFindEx3
                        | isFalse hne =>
                          have hNe' : ex3.allocId ≠ loc := by rw [hEx3Id]; exact hne
                          rw [getExtra_setExtra_ne_lit _ _ hNe']
                          have hWfLoc := hWfAll loc
                          dsimp only [LocPoolWf] at hWfLoc
                          refine ⟨hWfLoc.1, ?_⟩
                          cases hAoL : (getCellClock (getExtra s.conc.concExtras loc) 0).atomicOps with
                          | none =>
                            rw [hAoL] at hWfLoc
                            refine ⟨hWfLoc.2.1, hWfLoc.2.2.1, ?_⟩
                            intro a' hLk'
                            have hLkOld : lookupLiveAllocRange s.conc.mem loc 0 1 = some a' := by
                              dsimp only [lookupLiveAllocRange] at hLk'; dsimp only [lookupLiveAllocRange]
                              rw [hMemEq] at hLk'
                              cases hCmp : DenseTime.lt (maxPoolToTs pool.msgs)
                                  (rmwCommittedMsg ord aid 0 toTs msg (bVal val) s.conc.sGlobalSc th).toTs with
                              | true =>
                                rw [dec_ite_bool_true_lit hCmp] at hLk'
                                rw [updateAllocBytes_findAllocation_ne s.conc.mem aid loc 0 _ hne] at hLk'
                                exact hLk'
                              | false =>
                                rw [dec_ite_bool_false_lit hCmp] at hLk'
                                exact hLk'
                            exact hWfLoc.2.2.2 a' hLkOld
                          | some aoL =>
                            rw [hAoL] at hWfLoc; exact hWfLoc.2
                      · dsimp only [poolMsgsOf]
                        rw [hExsEq]
                        have hGe : getExtra (setExtra s.conc.concExtras ex3) aid = ex3 := by
                          rw [← hEx3Id]; exact getExtra_setExtra_eq_lit _ _
                        rw [hGe, hFindEx3]
                        dsimp only [pool']
                        rw [hPMsgs]; rfl
                      · intro loc hne
                        dsimp only [poolMsgsOf]
                        rw [hExsEq]
                        have hNe' : ex3.allocId ≠ loc := by rw [hEx3Id]; exact fun h => hne h.symm
                        rw [getExtra_setExtra_ne_lit _ _ hNe']

private theorem litmusStep_fence_props {prog : List (List LitmusInstr)}
    {s s' : LitmusState} {tid : ThreadId} {act : ConcThreadAction}
    {instrs : List LitmusInstr} {pc : Nat} {th : ConcThreadState} {thRegs : List (Nat × UInt8)}
    {ord : AtomicOrdering}
    (hProg : listGet? prog tid = some instrs)
    (hPc : listGet? s.pcs tid = some pc)
    (hTh : listGet? s.conc.threads tid = some th)
    (hRegs : listGet? s.regs tid = some thRegs)
    (hInstr : listGet? instrs pc = some (.fence ord))
    (hWfAll : ∀ loc, LocPoolWf s.conc loc)
    (hStep : litmusStep prog s tid act = some s') :
    ∃ th' : ConcThreadState,
      applyFenceOrc11 ord s.conc.sGlobalSc th = .ok (th', s'.conc.sGlobalSc) ∧
      ConcMoViewLe s.conc.sGlobalSc s'.conc.sGlobalSc ∧
      ConcMoViewLe th.moCur th'.moCur ∧
      s'.conc.threads = listSet s.conc.threads tid (tickThreadHb th') ∧
      s'.pcs = listSet s.pcs tid (pc + 1) ∧
      s'.regs = s.regs ∧
      (∀ loc, LocPoolWf s'.conc loc) ∧
      (∀ loc, poolMsgsOf s'.conc loc = poolMsgsOf s.conc loc) := by
  dsimp only [litmusStep] at hStep
  rw [hProg, hPc, hTh, hRegs] at hStep; dsimp only at hStep
  rw [hInstr] at hStep; dsimp only at hStep
  cases act with
  | atomicSelect _ _ _ _ => nomatch hStep
  | stepNormal =>
    dsimp only at hStep
    cases hF : applyFenceOrc11 ord s.conc.sGlobalSc th with
    | error _ => rw [hF] at hStep; nomatch hStep
    | ok pair =>
      cases pair with
      | mk th' g' =>
        rw [hF] at hStep; dsimp only at hStep
        injection hStep with hEq; subst hEq
        have hMono : ConcMoViewLe s.conc.sGlobalSc g' ∧ ConcMoViewLe th.moCur th'.moCur := by
          cases ord with
          | relaxed => dsimp only [applyFenceOrc11] at hF; nomatch hF
          | acquire =>
            dsimp only [applyFenceOrc11] at hF
            injection hF with hp; injection hp with ht hg; subst ht; subst hg
            exact ⟨concMoViewLe_refl _, concMoViewLe_join_left _ _⟩
          | release =>
            dsimp only [applyFenceOrc11] at hF
            injection hF with hp; injection hp with ht hg; subst ht; subst hg
            exact ⟨concMoViewLe_refl _, concMoViewLe_refl _⟩
          | acqRel =>
            dsimp only [applyFenceOrc11] at hF
            injection hF with hp; injection hp with ht hg; subst ht; subst hg
            exact ⟨concMoViewLe_refl _, concMoViewLe_join_left _ _⟩
          | seqCst =>
            dsimp only [applyFenceOrc11] at hF
            injection hF with hp; injection hp with ht hg; subst ht; subst hg
            exact ⟨concMoViewLe_join_left _ _,
              concMoViewLe_trans (concMoViewLe_join_left _ _) (concMoViewLe_join_right _ _)⟩
        exact ⟨th', rfl, hMono.1, hMono.2, rfl, rfl, rfl, hWfAll, fun _ => rfl⟩

/-! ## 4. Positive Reachability Witnesses (Allowed Outcomes) -/

@[expose] def locX : AllocId := 1
@[expose] def locY : AllocId := 2
@[expose] def locZ : AllocId := 3

/-- `RWC+sc+acq`:
- `T0`: `W_sc(x, 1)`
- `T1`: `r0 = R_sc(x); r1 = R_sc(y)`
- `T2`: `W_sc(y, 1); r2 = R_acq(x)`

Weak outcome `(r0 = 1, r1 = 0, r2 = 0)` IS allowed under C++20 `P0668R5` /
`Op-SC2'` because `T2`'s `Acquire` load does NOT consult `sGlobalSc` or
`th2.sHbCur` (even though both already record `x -> tStep1 > tInit`). -/
@[expose] def progRwcScAcq : List (List LitmusInstr) :=
  [ [.store .seqCst locX 1],
    [.load .seqCst locX 0, .load .seqCst locY 1],
    [.store .seqCst locY 1, .load .acquire locX 0] ]

@[expose] noncomputable def traceRwcScAcq : List (ThreadId × ConcThreadAction) :=
  [ (0, .atomicSelect 0 tInit tStep1 false),
    (1, .atomicSelect 1 .bot .bot false),
    (1, .atomicSelect 0 .bot .bot false),
    (2, .atomicSelect 0 tInit tStep1 false),
    (2, .atomicSelect 0 .bot .bot false) ]

theorem rwc_sc_acq_allowed :
    ∃ s, LitmusReaches progRwcScAcq (initLitmusState 3 2) s ∧
      getReg s 1 0 = some 1 ∧
      getReg s 1 1 = some 0 ∧
      getReg s 2 0 = some 0 := by
  refine ⟨_, litmusReaches_of_runTrace traceRwcScAcq rfl, rfl, rfl, rfl⟩

/-- `P_4_acqrel_fence` (4-thread `W_sc` + `fence(AcqRel)` IRIW):
- `T0`: `W_sc(x, 1)`
- `T1`: `W_sc(y, 1)`
- `T2`: `a = R_rlx(x); fence(AcqRel); b = R_rlx(y)`
- `T3`: `c = R_rlx(y); fence(AcqRel); d = R_rlx(x)`

Outcome `(1, 0, 1, 0)` IS allowed under `fence(AcqRel)` (because `AcqRel`
fences synchronize `mo`/`sHb`/`hb` without merging `sGlobalSc` into `moCur`),
contrasted with `iriw_sc_fence_forbidden` below where upgrading `fence(AcqRel)`
to `fence(SeqCst)` forbids `(1, 0, 1, 0)`. -/
@[expose] def progP4AcqRelFenceIriw : List (List LitmusInstr) :=
  [ [.store .seqCst locX 1],
    [.store .seqCst locY 1],
    [.load .relaxed locX 0, .fence .acqRel, .load .relaxed locY 1],
    [.load .relaxed locY 0, .fence .acqRel, .load .relaxed locX 1] ]

@[expose] noncomputable def traceP4AcqRelFenceIriw : List (ThreadId × ConcThreadAction) :=
  [ (0, .atomicSelect 0 tInit tStep1 false),
    (1, .atomicSelect 0 tInit tStep1 false),
    (2, .atomicSelect 1 .bot .bot false),
    (2, .stepNormal),
    (2, .atomicSelect 0 .bot .bot false),
    (3, .atomicSelect 1 .bot .bot false),
    (3, .stepNormal),
    (3, .atomicSelect 0 .bot .bot false) ]

theorem p4_acqrel_fence_iriw_allowed :
    ∃ s, LitmusReaches progP4AcqRelFenceIriw (initLitmusState 4 2) s ∧
      getReg s 2 0 = some 1 ∧ getReg s 2 1 = some 0 ∧
      getReg s 3 0 = some 1 ∧ getReg s 3 1 = some 0 := by
  refine ⟨_, litmusReaches_of_runTrace traceP4AcqRelFenceIriw rfl, rfl, rfl, rfl, rfl⟩

/-- `P_4_acqrel_fence` synchronized 4-thread relay:
`T0` writes non-atomic `data := 42`, executes `fence(AcqRel)`, stores `x := 1`
(`Relaxed`); `T1` loads `x = 1` (`Relaxed`), `fence(AcqRel)`, stores `y := 1`;
`T2` loads `y = 1` (`Relaxed`), `fence(AcqRel)`, stores `z := 1`; `T3` loads
`z = 1` (`Relaxed`), `fence(AcqRel)`, and performs a race-free non-atomic read
of `data` directly through `Trusted.Concurrency`'s `applyNaWriteRange`,
`applyNaReadRange`, `applyFenceOrc11`, `applyAtomicStoreOrc11`, and
`applyAtomicLoadOrc11`. -/
@[expose] noncomputable def runP4AcqRelSyncChain : Except FaultKind (UInt8 × UInt8 × UInt8 × UInt8) :=
  let s0 := (initLitmusState 4 4).conc -- locs 1=x, 2=y, 3=z, 4=data
  match listGet? s0.threads 0, listGet? s0.threads 1,
        listGet? s0.threads 2, listGet? s0.threads 3 with
  | some th0, some th1, some th2, some th3 =>
    -- T0: non-atomic write data := 42
    match applyNaWriteRange 0 th0.hbClocks.hbCur 0 1 (getExtra s0.concExtras 4) with
    | .error k => .error k
    | .ok exD0 =>
      let s1 : ConcurrentState :=
        { s0 with
          mem := updateAllocBytes s0.mem 4 0 (bVal 42)
          concExtras := setExtra s0.concExtras exD0 }
      -- T0: fence(AcqRel) + store(x, 1, Relaxed)
      match applyFenceOrc11 .acqRel s1.sGlobalSc th0 with
      | .error k => .error k
      | .ok (th0f, g1) =>
        let s2 := { s1 with sGlobalSc := g1 }
        match applyAtomicStoreOrc11 0 .relaxed 1 0 1 tInit tStep1 (bVal 1) s2 th0f with
        | some (.ok (mem2, exs2, _, g2)) =>
          let s3 := { s2 with mem := mem2, concExtras := exs2, sGlobalSc := g2 }
          -- T1: load(x, Relaxed) = 1 + fence(AcqRel) + store(y, 1, Relaxed)
          match applyAtomicLoadOrc11 1 .relaxed 1 0 1 1 s3 th1 with
          | some (.ok ([.init v1 _], exs3, th1l, g3)) =>
            let s4 := { s3 with concExtras := exs3, sGlobalSc := g3 }
            match applyFenceOrc11 .acqRel s4.sGlobalSc th1l with
            | .error k => .error k
            | .ok (th1f, g4) =>
              let s5 := { s4 with sGlobalSc := g4 }
              match applyAtomicStoreOrc11 1 .relaxed 2 0 1 tInit tStep1 (bVal 1) s5 th1f with
              | some (.ok (mem5, exs5, _, g5)) =>
                let s6 := { s5 with mem := mem5, concExtras := exs5, sGlobalSc := g5 }
                -- T2: load(y, Relaxed) = 1 + fence(AcqRel) +
                -- store(z, 1, Relaxed)
                match applyAtomicLoadOrc11 2 .relaxed 2 0 1 1 s6 th2 with
                | some (.ok ([.init v2 _], exs6, th2l, g6)) =>
                  let s7 := { s6 with concExtras := exs6, sGlobalSc := g6 }
                  match applyFenceOrc11 .acqRel s7.sGlobalSc th2l with
                  | .error k => .error k
                  | .ok (th2f, g7) =>
                    let s8 := { s7 with sGlobalSc := g7 }
                    match applyAtomicStoreOrc11 2 .relaxed 3 0 1 tInit tStep1 (bVal 1) s8 th2f with
                    | some (.ok (mem8, exs8, _, g8)) =>
                      let s9 := { s8 with mem := mem8, concExtras := exs8, sGlobalSc := g8 }
                      -- T3: load(z, Relaxed) = 1 + fence(AcqRel) +
                      -- non-atomic read(data)
                      match applyAtomicLoadOrc11 3 .relaxed 3 0 1 1 s9 th3 with
                      | some (.ok ([.init v3 _], exs9, th3l, g9)) =>
                        let s10 := { s9 with concExtras := exs9, sGlobalSc := g9 }
                        match applyFenceOrc11 .acqRel s10.sGlobalSc th3l with
                        | .error k => .error k
                        | .ok (th3f, _) =>
                          match applyNaReadRange 3 th3f.hbClocks.hbCur 0 1 (getExtra s10.concExtras 4) with
                          | .error k => .error k
                          | .ok _ =>
                            match lookupLiveAllocRange s10.mem 4 0 1 with
                            | some alloc =>
                              match alloc.bytes with
                              | [.init d _] => .ok (v1, v2, v3, d)
                              | _ => .error .undefined
                            | none => .error .undefined
                      | _ => .error .unsupported
                    | _ => .error .unsupported
                | _ => .error .unsupported
              | _ => .error .unsupported
          | _ => .error .unsupported
        | _ => .error .unsupported
  | _, _, _, _ => .error .unsupported

theorem p4_acqrel_fence_sync_chain_allowed :
    runP4AcqRelSyncChain = .ok (1, 1, 1, 42) := rfl

/-- `2+2W-RMW+rlx` interior `mo` attachment witness directly on
`Trusted.Concurrency`: both threads insert plain `Relaxed` stores at
`(tStep1, tStep2]` leaving the interior gap `(tInit, tStep1]`, and each
thread's `Relaxed` RMW attaches left-adjacently to `initZeroMsg` at
`(tInit, tStepMid1]` before the plain stores. -/
@[expose] def prog2Plus2WRmwRlx : List (List LitmusInstr) :=
  [ [.store .relaxed locX 1, .rmwSwap .relaxed locY 2 0, .load .relaxed locX 1],
    [.store .relaxed locY 1, .rmwSwap .relaxed locX 2 0, .load .relaxed locY 1] ]

@[expose] noncomputable def trace2Plus2WRmwRlx : List (ThreadId × ConcThreadAction) :=
  [ (0, .atomicSelect 0 tStep1 tStep2 false),
    (1, .atomicSelect 0 tStep1 tStep2 false),
    (1, .atomicSelect 0 .bot tStepMid1 false),
    (0, .atomicSelect 0 .bot tStepMid1 false),
    (0, .atomicSelect 1 .bot .bot false),
    (1, .atomicSelect 1 .bot .bot false) ]

theorem two_plus_two_w_rmw_rlx_interior_allowed :
    ∃ s, LitmusReaches prog2Plus2WRmwRlx (initLitmusState 2 2) s ∧
      getReg s 0 0 = some 0 ∧ getReg s 0 1 = some 1 ∧
      getReg s 1 0 = some 0 ∧ getReg s 1 1 = some 1 := by
  refine ⟨_, litmusReaches_of_runTrace trace2Plus2WRmwRlx rfl, rfl, rfl, rfl, rfl⟩

/-- `SB+rlx` baseline sanity witness: weak outcome `(0, 0)` IS allowed under
`Relaxed` orderings. -/
@[expose] def progSbRlx : List (List LitmusInstr) :=
  [ [.store .relaxed locX 1, .load .relaxed locY 0],
    [.store .relaxed locY 1, .load .relaxed locX 0] ]

@[expose] noncomputable def traceSbRlx : List (ThreadId × ConcThreadAction) :=
  [ (0, .atomicSelect 0 tInit tStep1 false),
    (1, .atomicSelect 0 tInit tStep1 false),
    (0, .atomicSelect 0 .bot .bot false),
    (1, .atomicSelect 0 .bot .bot false) ]

theorem sb_rlx_allowed :
    ∃ s, LitmusReaches progSbRlx (initLitmusState 2 2) s ∧
      getReg s 0 0 = some 0 ∧ getReg s 1 0 = some 0 := by
  refine ⟨_, litmusReaches_of_runTrace traceSbRlx rfl, rfl, rfl⟩

/-- `MP+rlx+rlx` baseline sanity witness: weak outcome `(flag=1, data=0)` IS
allowed under `Relaxed` orderings. -/
@[expose] def progMpRlx : List (List LitmusInstr) :=
  [ [.store .relaxed locX 1, .store .relaxed locY 1],
    [.load .relaxed locY 0, .load .relaxed locX 1] ]

@[expose] noncomputable def traceMpRlx : List (ThreadId × ConcThreadAction) :=
  [ (0, .atomicSelect 0 tInit tStep1 false),
    (0, .atomicSelect 0 tInit tStep1 false),
    (1, .atomicSelect 1 .bot .bot false),
    (1, .atomicSelect 0 .bot .bot false) ]

theorem mp_rlx_allowed :
    ∃ s, LitmusReaches progMpRlx (initLitmusState 2 2) s ∧
      getReg s 1 0 = some 1 ∧ getReg s 1 1 = some 0 := by
  refine ⟨_, litmusReaches_of_runTrace traceMpRlx rfl, rfl, rfl⟩

/-! ## 5. Exhaustive Impossibility Proofs Across All Interleavings & Timestamps -/

private theorem getPc_set_eq {s s' : LitmusState} {tid pc : Nat}
    (hPc : listGet? s.pcs tid = some pc) (hPcs : s'.pcs = listSet s.pcs tid (pc + 1)) :
    getPc s' tid = pc + 1 := by
  dsimp only [getPc]; rw [hPcs, listGet?_listSet_eq s.pcs tid (pc + 1) pc hPc]; rfl

private theorem getPc_set_ne {s s' : LitmusState} {tid tid' pc : Nat}
    (hne : tid ≠ tid') (hPcs : s'.pcs = listSet s.pcs tid (pc + 1)) :
    getPc s' tid' = getPc s tid' := by
  dsimp only [getPc]; rw [hPcs, listGet?_listSet_ne s.pcs tid tid' (pc + 1) hne]

private theorem getReg_set_same {s s' : LitmusState} {tid reg : Nat} {v : UInt8}
    {thRegs : List (Nat × UInt8)}
    (hRegs : listGet? s.regs tid = some thRegs)
    (hSet : s'.regs = listSet s.regs tid (regSet thRegs reg v)) :
    getReg s' tid reg = some v := by
  dsimp only [getReg]; rw [hSet, listGet?_listSet_eq s.regs tid _ thRegs hRegs]
  exact regGet_regSet_eq thRegs reg v

private theorem getReg_set_other_reg {s s' : LitmusState} {tid reg reg' : Nat} {v : UInt8}
    {thRegs : List (Nat × UInt8)} (hne : reg ≠ reg')
    (hRegs : listGet? s.regs tid = some thRegs)
    (hSet : s'.regs = listSet s.regs tid (regSet thRegs reg v)) :
    getReg s' tid reg' = getReg s tid reg' := by
  dsimp only [getReg]; rw [hSet, listGet?_listSet_eq s.regs tid _ thRegs hRegs, hRegs]
  exact regGet_regSet_ne thRegs hne v

private theorem getReg_set_other_tid {s s' : LitmusState} {tid tid' reg reg' : Nat} {v : UInt8}
    {thRegs : List (Nat × UInt8)} (hne : tid ≠ tid')
    (hSet : s'.regs = listSet s.regs tid (regSet thRegs reg v)) :
    getReg s' tid' reg' = getReg s tid' reg' := by
  dsimp only [getReg]; rw [hSet, listGet?_listSet_ne s.regs tid tid' _ hne]

private theorem getReg_same_regs {s s' : LitmusState} (hEq : s'.regs = s.regs) (tid r : Nat) :
    getReg s' tid r = getReg s tid r := by
  dsimp only [getReg]; rw [hEq]

private theorem getThreadMoCur_set_same {s s' : LitmusState} {tid : Nat}
    {th th' : ConcThreadState}
    (hTh : listGet? s.conc.threads tid = some th)
    (hSet : s'.conc.threads = listSet s.conc.threads tid (tickThreadHb th')) :
    getThreadMoCur s' tid = th'.moCur := by
  dsimp only [getThreadMoCur]
  rw [hSet, listGet?_listSet_eq s.conc.threads tid _ th hTh]; rfl

private theorem getThreadMoCur_set_ne {s s' : LitmusState} {tid tid' : Nat}
    {th' : ConcThreadState} (hne : tid ≠ tid')
    (hSet : s'.conc.threads = listSet s.conc.threads tid (tickThreadHb th')) :
    getThreadMoCur s' tid' = getThreadMoCur s tid' := by
  dsimp only [getThreadMoCur]
  rw [hSet, listGet?_listSet_ne s.conc.threads tid tid' _ hne]

private theorem litmusStep_active_elim {prog : List (List LitmusInstr)}
    {s s' : LitmusState} {tid : ThreadId} {act : ConcThreadAction}
    (hStep : litmusStep prog s tid act = some s') :
    ∃ instrs pc th thRegs instr,
      listGet? prog tid = some instrs ∧
      listGet? s.pcs tid = some pc ∧
      listGet? s.conc.threads tid = some th ∧
      listGet? s.regs tid = some thRegs ∧
      listGet? instrs pc = some instr := by
  dsimp only [litmusStep] at hStep
  cases h1 : listGet? prog tid with
  | none => rw [h1] at hStep; nomatch hStep
  | some instrs =>
    rw [h1] at hStep
    cases h2 : listGet? s.pcs tid with
    | none => rw [h2] at hStep; nomatch hStep
    | some pc =>
      rw [h2] at hStep
      cases h3 : listGet? s.conc.threads tid with
      | none => rw [h3] at hStep; nomatch hStep
      | some th =>
        rw [h3] at hStep
        cases h4 : listGet? s.regs tid with
        | none => rw [h4] at hStep; nomatch hStep
        | some thRegs =>
          rw [h4] at hStep; dsimp only at hStep
          cases h5 : listGet? instrs pc with
          | none => rw [h5] at hStep; nomatch hStep
          | some instr => exact ⟨instrs, pc, th, thRegs, instr, rfl, rfl, rfl, rfl, h5⟩

private theorem getPc_eq_of_listGet {s : LitmusState} {tid pc : Nat}
    (h : listGet? s.pcs tid = some pc) : getPc s tid = pc := by
  dsimp only [getPc]; rw [h]; rfl

private theorem getThreadMoCur_eq_of_listGet {s : LitmusState} {tid : Nat} {th : ConcThreadState}
    (h : listGet? s.conc.threads tid = some th) : getThreadMoCur s tid = th.moCur := by
  dsimp only [getThreadMoCur]; rw [h]

private theorem poolMsgsOf_init (nt nl : Nat) (loc : AllocId) :
    poolMsgsOf (initLitmusState nt nl).conc loc = [initZeroMsg] := by
  dsimp only [poolMsgsOf, initLitmusState]
  have hEx : getExtra (syncExtrasWithMem (entryMemoryWithCaller { allocations := mkLitmusAllocsAux 1 nl }) []) loc =
      AllocConcExtra.emptyFor loc := getExtra_sync_empty_aux loc _
  rw [hEx]; rfl

/-! ### 5.1 `SB+sc`: `(0, 0)` Forbidden Across All Interleavings -/

@[expose] def progSbSc : List (List LitmusInstr) :=
  [ [.store .seqCst locX 1, .load .seqCst locY 0],
    [.store .seqCst locY 1, .load .seqCst locX 0] ]

private def InvSbSc (s : LitmusState) : Prop :=
  (∀ loc, LocPoolWf s.conc loc) ∧
  (∀ loc m, m ∈ poolMsgsOf s.conc loc → msgVal m = some 0 → m.toTs = tInit) ∧
  (1 ≤ getPc s 0 → ConcDenseLt tInit (moViewGet s.conc.sGlobalSc (locX, 0))) ∧
  (1 ≤ getPc s 1 → ConcDenseLt tInit (moViewGet s.conc.sGlobalSc (locY, 0))) ∧
  (getReg s 0 0 = some 0 → 2 ≤ getPc s 0) ∧
  (getReg s 1 0 = some 0 → 2 ≤ getPc s 1) ∧
  ¬ (getReg s 0 0 = some 0 ∧ getReg s 1 0 = some 0)

theorem sb_sc_forbidden :
    ∀ s, LitmusReaches progSbSc (initLitmusState 2 2) s →
      ¬ (getReg s 0 0 = some 0 ∧ getReg s 1 0 = some 0) := by
  intro s hReach
  have hInv : InvSbSc s := litmusReaches_inv InvSbSc ?_ ?_ s hReach
  · exact hInv.2.2.2.2.2.2
  · refine ⟨initLitmusState_locPoolWf 2 2, ?_,
      (fun h => by nomatch h), (fun h => by nomatch h),
      (fun h => by nomatch h), (fun h => by nomatch h),
      (fun ⟨h, _⟩ => by nomatch h)⟩
    intro loc m hm _
    rw [poolMsgsOf_init] at hm
    rw [listMem_singleton_eq hm]; rfl
  · intro st st' tid act ⟨hWf, hZero, hScX, hScY, hR0Pc, hR1Pc, hNoBoth⟩ hStep
    let ⟨instrs, pc, th, thRegs, instr, hProg, hPc, hTh, hRegs, hInstr⟩ :=
      litmusStep_active_elim hStep
    have hPcEq := getPc_eq_of_listGet hPc
    cases tid with
    | zero =>
      dsimp only [progSbSc, listGet?] at hProg; injection hProg with hI; subst hI
      cases pc with
      | zero =>
        dsimp only [listGet?] at hInstr; injection hInstr with hIn; subst hIn
        let ⟨_, toTs, th', _, hInitGt, _, _, _, hGEq, hGMono, _, _, hPcs', hRegs', hWf', hPoolX, hPoolOth⟩ :=
          litmusStep_store_props rfl hPc hTh hRegs rfl hWf hStep
        refine ⟨hWf', ?_, ?_, ?_, ?_, ?_, ?_⟩
        · intro loc m hm hmv
          cases Nat.decEq loc locX with
          | isTrue heq =>
            subst heq; rw [hPoolX] at hm
            cases listMem_append_elim hm with
            | inl ho => exact hZero locX m ho hmv
            | inr hn => rw [listMem_singleton_eq hn] at hmv; nomatch hmv
          | isFalse hne => rw [hPoolOth loc hne] at hm; exact hZero loc m hm hmv
        · intro _
          rw [hGEq, dec_ite_bool_true_lit (c := AtomicOrdering.beq .seqCst .seqCst) rfl]
          exact concDenseLt_of_lt_of_le hInitGt (denseLe_moViewGet_moViewSet_same _ _ _)
        · intro h1
          rw [getPc_set_ne (by intro h; nomatch h) hPcs'] at h1
          exact concDenseLt_of_lt_of_le (hScY h1) (hGMono (locY, 0))
        · intro hr; rw [getReg_same_regs hRegs'] at hr
          have h2 := hR0Pc hr; rw [hPcEq] at h2; nomatch h2
        · intro hr; rw [getReg_same_regs hRegs'] at hr
          rw [getPc_set_ne (by intro h; nomatch h) hPcs']; exact hR1Pc hr
        · intro ⟨h0, h1⟩; rw [getReg_same_regs hRegs'] at h0 h1; exact hNoBoth ⟨h0, h1⟩
      | succ pc1 =>
        cases pc1 with
        | zero =>
          dsimp only [listGet?] at hInstr; injection hInstr with hIn; subst hIn
          let ⟨msg, v, th', hMem, hVal, _, hSc, _, hGMono, _, _, hPcs', hRegs', hWf', hPoolEq⟩ :=
            litmusStep_load_props rfl hPc hTh hRegs rfl hWf hStep
          refine ⟨hWf', ?_, ?_, ?_, ?_, ?_, ?_⟩
          · intro loc m hm hmv; rw [hPoolEq loc] at hm; exact hZero loc m hm hmv
          · intro _
            exact concDenseLt_of_lt_of_le (hScX (by rw [hPcEq]; exact Nat.le_refl 1)) (hGMono (locX, 0))
          · intro h1
            rw [getPc_set_ne (by intro h; nomatch h) hPcs'] at h1
            exact concDenseLt_of_lt_of_le (hScY h1) (hGMono (locY, 0))
          · intro _; rw [getPc_set_eq hPc hPcs']; exact Nat.le_refl 2
          · intro hr
            rw [getReg_set_other_tid (by intro h; nomatch h) hRegs'] at hr
            rw [getPc_set_ne (by intro h; nomatch h) hPcs']; exact hR1Pc hr
          · intro ⟨h0, h1⟩
            rw [getReg_set_same hRegs hRegs'] at h0; injection h0 with hv; subst hv
            rw [getReg_set_other_tid (by intro h; nomatch h) hRegs'] at h1
            have hT1Pc := hR1Pc h1
            have hScYGt := hScY (Nat.le_trans (Nat.le_succ 1) hT1Pc)
            have hMsgTs := hZero locY msg hMem hVal
            have hScLe := (hSc rfl).1
            rw [hMsgTs] at hScLe
            exact concDenseLt_not_le hScYGt hScLe
        | succ _ => dsimp only [listGet?] at hInstr; nomatch hInstr
    | succ t1 =>
      cases t1 with
      | zero =>
        dsimp only [progSbSc, listGet?] at hProg; injection hProg with hI; subst hI
        cases pc with
        | zero =>
          dsimp only [listGet?] at hInstr; injection hInstr with hIn; subst hIn
          let ⟨_, toTs, th', _, hInitGt, _, _, _, hGEq, hGMono, _, _, hPcs', hRegs', hWf', hPoolY, hPoolOth⟩ :=
            litmusStep_store_props rfl hPc hTh hRegs rfl hWf hStep
          refine ⟨hWf', ?_, ?_, ?_, ?_, ?_, ?_⟩
          · intro loc m hm hmv
            cases Nat.decEq loc locY with
            | isTrue heq =>
              subst heq; rw [hPoolY] at hm
              cases listMem_append_elim hm with
              | inl ho => exact hZero locY m ho hmv
              | inr hn => rw [listMem_singleton_eq hn] at hmv; nomatch hmv
            | isFalse hne => rw [hPoolOth loc hne] at hm; exact hZero loc m hm hmv
          · intro h1
            rw [getPc_set_ne (by intro h; nomatch h) hPcs'] at h1
            exact concDenseLt_of_lt_of_le (hScX h1) (hGMono (locX, 0))
          · intro _
            rw [hGEq, dec_ite_bool_true_lit (c := AtomicOrdering.beq .seqCst .seqCst) rfl]
            exact concDenseLt_of_lt_of_le hInitGt (denseLe_moViewGet_moViewSet_same _ _ _)
          · intro hr; rw [getReg_same_regs hRegs'] at hr
            rw [getPc_set_ne (by intro h; nomatch h) hPcs']; exact hR0Pc hr
          · intro hr; rw [getReg_same_regs hRegs'] at hr
            have h2 := hR1Pc hr; rw [hPcEq] at h2; nomatch h2
          · intro ⟨h0, h1⟩; rw [getReg_same_regs hRegs'] at h0 h1; exact hNoBoth ⟨h0, h1⟩
        | succ pc1 =>
          cases pc1 with
          | zero =>
            dsimp only [listGet?] at hInstr; injection hInstr with hIn; subst hIn
            let ⟨msg, v, th', hMem, hVal, _, hSc, _, hGMono, _, _, hPcs', hRegs', hWf', hPoolEq⟩ :=
              litmusStep_load_props rfl hPc hTh hRegs rfl hWf hStep
            refine ⟨hWf', ?_, ?_, ?_, ?_, ?_, ?_⟩
            · intro loc m hm hmv; rw [hPoolEq loc] at hm; exact hZero loc m hm hmv
            · intro h1
              rw [getPc_set_ne (by intro h; nomatch h) hPcs'] at h1
              exact concDenseLt_of_lt_of_le (hScX h1) (hGMono (locX, 0))
            · intro _
              exact concDenseLt_of_lt_of_le (hScY (by rw [hPcEq]; exact Nat.le_refl 1)) (hGMono (locY, 0))
            · intro hr
              rw [getReg_set_other_tid (by intro h; nomatch h) hRegs'] at hr
              rw [getPc_set_ne (by intro h; nomatch h) hPcs']; exact hR0Pc hr
            · intro _; rw [getPc_set_eq hPc hPcs']; exact Nat.le_refl 2
            · intro ⟨h0, h1⟩
              rw [getReg_set_same hRegs hRegs'] at h1; injection h1 with hv; subst hv
              rw [getReg_set_other_tid (by intro h; nomatch h) hRegs'] at h0
              have hT0Pc := hR0Pc h0
              have hScXGt := hScX (Nat.le_trans (Nat.le_succ 1) hT0Pc)
              have hMsgTs := hZero locX msg hMem hVal
              have hScLe := (hSc rfl).1
              rw [hMsgTs] at hScLe
              exact concDenseLt_not_le hScXGt hScLe
          | succ _ => dsimp only [listGet?] at hInstr; nomatch hInstr
      | succ _ => dsimp only [progSbSc, listGet?] at hProg; nomatch hProg

/-! ### 5.2 `IRIW+sc` & `IRIW+rlx_writes+sc_reads`: `(1, 0, 1, 0)` Forbidden -/

@[expose] def progIriw (ordW : AtomicOrdering) : List (List LitmusInstr) :=
  [ [.store ordW locX 1],
    [.store ordW locY 1],
    [.load .seqCst locX 0, .load .seqCst locY 1],
    [.load .seqCst locY 0, .load .seqCst locX 1] ]

private def InvIriw (s : LitmusState) : Prop :=
  (∀ loc, LocPoolWf s.conc loc) ∧
  (∀ loc m, m ∈ poolMsgsOf s.conc loc → msgVal m = some 0 → m.toTs = tInit) ∧
  (∀ loc m, m ∈ poolMsgsOf s.conc loc → msgVal m = some 1 → ConcDenseLt tInit m.toTs) ∧
  (getReg s 2 0 = some 1 → ConcDenseLt tInit (moViewGet s.conc.sGlobalSc (locX, 0))) ∧
  (getReg s 3 0 = some 1 → ConcDenseLt tInit (moViewGet s.conc.sGlobalSc (locY, 0))) ∧
  (getReg s 2 1 = some 0 → 2 ≤ getPc s 2) ∧
  (getReg s 3 1 = some 0 → 2 ≤ getPc s 3) ∧
  ¬ (getReg s 2 0 = some 1 ∧ getReg s 2 1 = some 0 ∧
     getReg s 3 0 = some 1 ∧ getReg s 3 1 = some 0)

theorem iriw_sc_reads_forbidden (ordW : AtomicOrdering) :
    ∀ s, LitmusReaches (progIriw ordW) (initLitmusState 4 2) s →
      ¬ (getReg s 2 0 = some 1 ∧ getReg s 2 1 = some 0 ∧
         getReg s 3 0 = some 1 ∧ getReg s 3 1 = some 0) := by
  intro s hReach
  have hInv : InvIriw s := litmusReaches_inv InvIriw ?_ ?_ s hReach
  · exact hInv.2.2.2.2.2.2.2
  · refine ⟨initLitmusState_locPoolWf 4 2, ?_, ?_,
      (fun h => by nomatch h), (fun h => by nomatch h),
      (fun h => by nomatch h), (fun h => by nomatch h),
      (fun ⟨h, _⟩ => by nomatch h)⟩
    · intro loc m hm _; rw [poolMsgsOf_init] at hm; rw [listMem_singleton_eq hm]; rfl
    · intro loc m hm h1; rw [poolMsgsOf_init] at hm; rw [listMem_singleton_eq hm] at h1; nomatch h1
  · intro st st' tid act ⟨hWf, hZero, hOne, hSc2, hSc3, hPc2, hPc3, hNoWeak⟩ hStep
    let ⟨instrs, pc, th, thRegs, instr, hProg, hPc, hTh, hRegs, hInstr⟩ :=
      litmusStep_active_elim hStep
    have hPcEq := getPc_eq_of_listGet hPc
    cases tid with
    | zero =>
      dsimp only [progIriw, listGet?] at hProg; injection hProg with hI; subst hI
      cases pc with
      | zero =>
        dsimp only [listGet?] at hInstr; injection hInstr with hIn; subst hIn
        let ⟨_, toTs, _, _, hInitGt, _, _, _, _, hGMono, _, _, hPcs', hRegs', hWf', hPoolX, hPoolOth⟩ :=
          litmusStep_store_props rfl hPc hTh hRegs rfl hWf hStep
        refine ⟨hWf', ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · intro loc m hm hmv
          cases Nat.decEq loc locX with
          | isTrue heq =>
            subst heq; rw [hPoolX] at hm
            cases listMem_append_elim hm with
            | inl ho => exact hZero locX m ho hmv
            | inr hn => rw [listMem_singleton_eq hn] at hmv; nomatch hmv
          | isFalse hne => rw [hPoolOth loc hne] at hm; exact hZero loc m hm hmv
        · intro loc m hm hmv
          cases Nat.decEq loc locX with
          | isTrue heq =>
            subst heq; rw [hPoolX] at hm
            cases listMem_append_elim hm with
            | inl ho => exact hOne locX m ho hmv
            | inr hn => rw [listMem_singleton_eq hn]; exact hInitGt
          | isFalse hne => rw [hPoolOth loc hne] at hm; exact hOne loc m hm hmv
        · intro hr; rw [getReg_same_regs hRegs'] at hr
          exact concDenseLt_of_lt_of_le (hSc2 hr) (hGMono (locX, 0))
        · intro hr; rw [getReg_same_regs hRegs'] at hr
          exact concDenseLt_of_lt_of_le (hSc3 hr) (hGMono (locY, 0))
        · intro hr; rw [getReg_same_regs hRegs'] at hr
          rw [getPc_set_ne (by intro h; nomatch h) hPcs']; exact hPc2 hr
        · intro hr; rw [getReg_same_regs hRegs'] at hr
          rw [getPc_set_ne (by intro h; nomatch h) hPcs']; exact hPc3 hr
        · intro ⟨a, b, c, d⟩; rw [getReg_same_regs hRegs'] at a b c d; exact hNoWeak ⟨a, b, c, d⟩
      | succ _ => dsimp only [listGet?] at hInstr; nomatch hInstr
    | succ t1 =>
      cases t1 with
      | zero =>
        dsimp only [progIriw, listGet?] at hProg; injection hProg with hI; subst hI
        cases pc with
        | zero =>
          dsimp only [listGet?] at hInstr; injection hInstr with hIn; subst hIn
          let ⟨_, toTs, _, _, hInitGt, _, _, _, _, hGMono, _, _, hPcs', hRegs', hWf', hPoolY, hPoolOth⟩ :=
            litmusStep_store_props rfl hPc hTh hRegs rfl hWf hStep
          refine ⟨hWf', ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
          · intro loc m hm hmv
            cases Nat.decEq loc locY with
            | isTrue heq =>
              subst heq; rw [hPoolY] at hm
              cases listMem_append_elim hm with
              | inl ho => exact hZero locY m ho hmv
              | inr hn => rw [listMem_singleton_eq hn] at hmv; nomatch hmv
            | isFalse hne => rw [hPoolOth loc hne] at hm; exact hZero loc m hm hmv
          · intro loc m hm hmv
            cases Nat.decEq loc locY with
            | isTrue heq =>
              subst heq; rw [hPoolY] at hm
              cases listMem_append_elim hm with
              | inl ho => exact hOne locY m ho hmv
              | inr hn => rw [listMem_singleton_eq hn]; exact hInitGt
            | isFalse hne => rw [hPoolOth loc hne] at hm; exact hOne loc m hm hmv
          · intro hr; rw [getReg_same_regs hRegs'] at hr
            exact concDenseLt_of_lt_of_le (hSc2 hr) (hGMono (locX, 0))
          · intro hr; rw [getReg_same_regs hRegs'] at hr
            exact concDenseLt_of_lt_of_le (hSc3 hr) (hGMono (locY, 0))
          · intro hr; rw [getReg_same_regs hRegs'] at hr
            rw [getPc_set_ne (by intro h; nomatch h) hPcs']; exact hPc2 hr
          · intro hr; rw [getReg_same_regs hRegs'] at hr
            rw [getPc_set_ne (by intro h; nomatch h) hPcs']; exact hPc3 hr
          · intro ⟨a, b, c, d⟩; rw [getReg_same_regs hRegs'] at a b c d; exact hNoWeak ⟨a, b, c, d⟩
        | succ _ => dsimp only [listGet?] at hInstr; nomatch hInstr
      | succ t2 =>
        cases t2 with
        | zero =>
          dsimp only [progIriw, listGet?] at hProg; injection hProg with hI; subst hI
          cases pc with
          | zero =>
            dsimp only [listGet?] at hInstr; injection hInstr with hIn; subst hIn
            let ⟨msg, v, th', hMem, hVal, _, _, hUpd, hGMono, _, _, hPcs', hRegs', hWf', hPoolEq⟩ :=
              litmusStep_load_props rfl hPc hTh hRegs rfl hWf hStep
            refine ⟨hWf', ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
            · intro loc m hm hmv; rw [hPoolEq loc] at hm; exact hZero loc m hm hmv
            · intro loc m hm hmv; rw [hPoolEq loc] at hm; exact hOne loc m hm hmv
            · intro hr
              rw [getReg_set_same hRegs hRegs'] at hr; injection hr with hv; subst hv
              have hMsgGt := hOne locX msg hMem hVal
              have hGEq : st'.conc.sGlobalSc = moViewSet st.conc.sGlobalSc (locX, 0) msg.toTs := by
                have h2 := congrArg Prod.snd hUpd
                dsimp only [applyLoadViewUpdate] at h2
                rw [dec_ite_bool_true_lit (c := AtomicOrdering.beq .seqCst .seqCst) rfl] at h2
                exact h2
              rw [hGEq]
              exact concDenseLt_of_lt_of_le hMsgGt (denseLe_moViewGet_moViewSet_same _ _ _)
            · intro hr
              rw [getReg_set_other_tid (by intro h; nomatch h) hRegs'] at hr
              exact concDenseLt_of_lt_of_le (hSc3 hr) (hGMono (locY, 0))
            · intro hr
              rw [getReg_set_other_reg (by intro h; nomatch h) hRegs hRegs'] at hr
              have h2 := hPc2 hr; rw [hPcEq] at h2; nomatch h2
            · intro hr
              rw [getReg_set_other_tid (by intro h; nomatch h) hRegs'] at hr
              rw [getPc_set_ne (by intro h; nomatch h) hPcs']; exact hPc3 hr
            · intro ⟨_, b, _, _⟩
              rw [getReg_set_other_reg (by intro h; nomatch h) hRegs hRegs'] at b
              have h2 := hPc2 b; rw [hPcEq] at h2; nomatch h2
          | succ pc1 =>
            cases pc1 with
            | zero =>
              dsimp only [listGet?] at hInstr; injection hInstr with hIn; subst hIn
              let ⟨msg, v, th', hMem, hVal, _, hSc, _, hGMono, _, _, hPcs', hRegs', hWf', hPoolEq⟩ :=
                litmusStep_load_props rfl hPc hTh hRegs rfl hWf hStep
              refine ⟨hWf', ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
              · intro loc m hm hmv; rw [hPoolEq loc] at hm; exact hZero loc m hm hmv
              · intro loc m hm hmv; rw [hPoolEq loc] at hm; exact hOne loc m hm hmv
              · intro hr
                rw [getReg_set_other_reg (by intro h; nomatch h) hRegs hRegs'] at hr
                exact concDenseLt_of_lt_of_le (hSc2 hr) (hGMono (locX, 0))
              · intro hr
                rw [getReg_set_other_tid (by intro h; nomatch h) hRegs'] at hr
                exact concDenseLt_of_lt_of_le (hSc3 hr) (hGMono (locY, 0))
              · intro _; rw [getPc_set_eq hPc hPcs']; exact Nat.le_refl 2
              · intro hr
                rw [getReg_set_other_tid (by intro h; nomatch h) hRegs'] at hr
                rw [getPc_set_ne (by intro h; nomatch h) hPcs']; exact hPc3 hr
              · intro ⟨_, b, c, _⟩
                rw [getReg_set_same hRegs hRegs'] at b; injection b with hv; subst hv
                rw [getReg_set_other_tid (by intro h; nomatch h) hRegs'] at c
                have hScYGt := hSc3 c
                have hMsgTs := hZero locY msg hMem hVal
                have hScLe := (hSc rfl).1
                rw [hMsgTs] at hScLe
                exact concDenseLt_not_le hScYGt hScLe
            | succ _ => dsimp only [listGet?] at hInstr; nomatch hInstr
        | succ t3 =>
          cases t3 with
          | zero =>
            dsimp only [progIriw, listGet?] at hProg; injection hProg with hI; subst hI
            cases pc with
            | zero =>
              dsimp only [listGet?] at hInstr; injection hInstr with hIn; subst hIn
              let ⟨msg, v, th', hMem, hVal, _, _, hUpd, hGMono, _, _, hPcs', hRegs', hWf', hPoolEq⟩ :=
                litmusStep_load_props rfl hPc hTh hRegs rfl hWf hStep
              refine ⟨hWf', ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
              · intro loc m hm hmv; rw [hPoolEq loc] at hm; exact hZero loc m hm hmv
              · intro loc m hm hmv; rw [hPoolEq loc] at hm; exact hOne loc m hm hmv
              · intro hr
                rw [getReg_set_other_tid (by intro h; nomatch h) hRegs'] at hr
                exact concDenseLt_of_lt_of_le (hSc2 hr) (hGMono (locX, 0))
              · intro hr
                rw [getReg_set_same hRegs hRegs'] at hr; injection hr with hv; subst hv
                have hMsgGt := hOne locY msg hMem hVal
                have hGEq : st'.conc.sGlobalSc = moViewSet st.conc.sGlobalSc (locY, 0) msg.toTs := by
                  have h2 := congrArg Prod.snd hUpd
                  dsimp only [applyLoadViewUpdate] at h2
                  rw [dec_ite_bool_true_lit (c := AtomicOrdering.beq .seqCst .seqCst) rfl] at h2
                  exact h2
                rw [hGEq]
                exact concDenseLt_of_lt_of_le hMsgGt (denseLe_moViewGet_moViewSet_same _ _ _)
              · intro hr
                rw [getReg_set_other_tid (by intro h; nomatch h) hRegs'] at hr
                rw [getPc_set_ne (by intro h; nomatch h) hPcs']; exact hPc2 hr
              · intro hr
                rw [getReg_set_other_reg (by intro h; nomatch h) hRegs hRegs'] at hr
                have h2 := hPc3 hr; rw [hPcEq] at h2; nomatch h2
              · intro ⟨_, _, _, d⟩
                rw [getReg_set_other_reg (by intro h; nomatch h) hRegs hRegs'] at d
                have h2 := hPc3 d; rw [hPcEq] at h2; nomatch h2
            | succ pc1 =>
              cases pc1 with
              | zero =>
                dsimp only [listGet?] at hInstr; injection hInstr with hIn; subst hIn
                let ⟨msg, v, th', hMem, hVal, _, hSc, _, hGMono, _, _, hPcs', hRegs', hWf', hPoolEq⟩ :=
                  litmusStep_load_props rfl hPc hTh hRegs rfl hWf hStep
                refine ⟨hWf', ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
                · intro loc m hm hmv; rw [hPoolEq loc] at hm; exact hZero loc m hm hmv
                · intro loc m hm hmv; rw [hPoolEq loc] at hm; exact hOne loc m hm hmv
                · intro hr
                  rw [getReg_set_other_tid (by intro h; nomatch h) hRegs'] at hr
                  exact concDenseLt_of_lt_of_le (hSc2 hr) (hGMono (locX, 0))
                · intro hr
                  rw [getReg_set_other_reg (by intro h; nomatch h) hRegs hRegs'] at hr
                  exact concDenseLt_of_lt_of_le (hSc3 hr) (hGMono (locY, 0))
                · intro hr
                  rw [getReg_set_other_tid (by intro h; nomatch h) hRegs'] at hr
                  rw [getPc_set_ne (by intro h; nomatch h) hPcs']; exact hPc2 hr
                · intro _; rw [getPc_set_eq hPc hPcs']; exact Nat.le_refl 2
                · intro ⟨a, _, _, d⟩
                  rw [getReg_set_same hRegs hRegs'] at d; injection d with hv; subst hv
                  rw [getReg_set_other_tid (by intro h; nomatch h) hRegs'] at a
                  have hScXGt := hSc2 a
                  have hMsgTs := hZero locX msg hMem hVal
                  have hScLe := (hSc rfl).1
                  rw [hMsgTs] at hScLe
                  exact concDenseLt_not_le hScXGt hScLe
              | succ _ => dsimp only [listGet?] at hInstr; nomatch hInstr
          | succ _ => dsimp only [progIriw, listGet?] at hProg; nomatch hProg

theorem iriw_sc_forbidden :
    ∀ s, LitmusReaches (progIriw .seqCst) (initLitmusState 4 2) s →
      ¬ (getReg s 2 0 = some 1 ∧ getReg s 2 1 = some 0 ∧
         getReg s 3 0 = some 1 ∧ getReg s 3 1 = some 0) :=
  iriw_sc_reads_forbidden .seqCst

theorem iriw_rlx_writes_sc_reads_forbidden :
    ∀ s, LitmusReaches (progIriw .relaxed) (initLitmusState 4 2) s →
      ¬ (getReg s 2 0 = some 1 ∧ getReg s 2 1 = some 0 ∧
         getReg s 3 0 = some 1 ∧ getReg s 3 1 = some 0) :=
  iriw_sc_reads_forbidden .relaxed

/-! ### 5.3 `IRIW+sc_fence`: `(1, 0, 1, 0)` Forbidden (Contrasting `P_4_acqrel_fence`) -/

@[expose] def progIriwScFence : List (List LitmusInstr) :=
  [ [.store .relaxed locX 1],
    [.store .relaxed locY 1],
    [.load .relaxed locX 0, .fence .seqCst, .load .relaxed locY 1],
    [.load .relaxed locY 0, .fence .seqCst, .load .relaxed locX 1] ]

private def InvIriwScFence (s : LitmusState) : Prop :=
  (∀ loc, LocPoolWf s.conc loc) ∧
  (∀ loc m, m ∈ poolMsgsOf s.conc loc → msgVal m = some 0 → m.toTs = tInit) ∧
  (∀ loc m, m ∈ poolMsgsOf s.conc loc → msgVal m = some 1 → ConcDenseLt tInit m.toTs) ∧
  (getReg s 2 0 = some 1 → ConcDenseLt tInit (moViewGet (getThreadMoCur s 2) (locX, 0))) ∧
  (getReg s 3 0 = some 1 → ConcDenseLt tInit (moViewGet (getThreadMoCur s 3) (locY, 0))) ∧
  (getReg s 2 0 = some 1 → 2 ≤ getPc s 2 → ConcDenseLt tInit (moViewGet s.conc.sGlobalSc (locX, 0))) ∧
  (getReg s 3 0 = some 1 → 2 ≤ getPc s 3 → ConcDenseLt tInit (moViewGet s.conc.sGlobalSc (locY, 0))) ∧
  (getReg s 2 0 = some 1 → 2 ≤ getPc s 2 → getReg s 3 0 = some 1 → 2 ≤ getPc s 3 →
    ConcDenseLt tInit (moViewGet (getThreadMoCur s 2) (locY, 0)) ∨
    ConcDenseLt tInit (moViewGet (getThreadMoCur s 3) (locX, 0))) ∧
  (getReg s 2 1 = some 0 → 3 ≤ getPc s 2) ∧
  (getReg s 3 1 = some 0 → 3 ≤ getPc s 3) ∧
  (getReg s 2 1 = some 0 → getReg s 2 0 = some 1 → getReg s 3 0 = some 1 → 2 ≤ getPc s 3 →
    ConcDenseLt tInit (moViewGet (getThreadMoCur s 3) (locX, 0))) ∧
  (getReg s 3 1 = some 0 → getReg s 3 0 = some 1 → getReg s 2 0 = some 1 → 2 ≤ getPc s 2 →
    ConcDenseLt tInit (moViewGet (getThreadMoCur s 2) (locY, 0))) ∧
  ¬ (getReg s 2 0 = some 1 ∧ getReg s 2 1 = some 0 ∧
     getReg s 3 0 = some 1 ∧ getReg s 3 1 = some 0)

theorem iriw_sc_fence_forbidden :
    ∀ s, LitmusReaches progIriwScFence (initLitmusState 4 2) s →
      ¬ (getReg s 2 0 = some 1 ∧ getReg s 2 1 = some 0 ∧
         getReg s 3 0 = some 1 ∧ getReg s 3 1 = some 0) := by
  intro s hReach
  have hInv : InvIriwScFence s := litmusReaches_inv InvIriwScFence ?_ ?_ s hReach
  · exact hInv.2.2.2.2.2.2.2.2.2.2.2.2
  · refine ⟨initLitmusState_locPoolWf 4 2, ?_, ?_,
      (fun h => by nomatch h), (fun h => by nomatch h),
      (fun h => by nomatch h), (fun h => by nomatch h),
      (fun h => by nomatch h),
      (fun h => by nomatch h), (fun h => by nomatch h),
      (fun h => by nomatch h), (fun h => by nomatch h),
      (fun ⟨h, _⟩ => by nomatch h)⟩
    · intro loc m hm _; rw [poolMsgsOf_init] at hm; rw [listMem_singleton_eq hm]; rfl
    · intro loc m hm h1; rw [poolMsgsOf_init] at hm; rw [listMem_singleton_eq hm] at h1; nomatch h1
  · intro st st' tid act ⟨hWf, hZero, hOne, hM2, hM3, hG2, hG3, hBothF, hPc2, hPc3, hAfter2, hAfter3, hNoW⟩ hStep
    let ⟨instrs, pc, th, thRegs, instr, hProg, hPc, hTh, hRegs, hInstr⟩ :=
      litmusStep_active_elim hStep
    have hPcEq := getPc_eq_of_listGet hPc
    have hThEq := getThreadMoCur_eq_of_listGet hTh
    cases tid with
    | zero =>
      dsimp only [progIriwScFence, listGet?] at hProg; injection hProg with hI; subst hI
      cases pc with
      | zero =>
        dsimp only [listGet?] at hInstr; injection hInstr with hIn; subst hIn
        let ⟨_, toTs, _, _, hInitGt, _, _, _, _, hGMono, _, hThs', hPcs', hRegs', hWf', hPoolX, hPoolOth⟩ :=
          litmusStep_store_props rfl hPc hTh hRegs rfl hWf hStep
        have hM2Eq : getThreadMoCur st' 2 = getThreadMoCur st 2 := getThreadMoCur_set_ne (by intro h; nomatch h) hThs'
        have hM3Eq : getThreadMoCur st' 3 = getThreadMoCur st 3 := getThreadMoCur_set_ne (by intro h; nomatch h) hThs'
        have hP2Eq : getPc st' 2 = getPc st 2 := getPc_set_ne (by intro h; nomatch h) hPcs'
        have hP3Eq : getPc st' 3 = getPc st 3 := getPc_set_ne (by intro h; nomatch h) hPcs'
        refine ⟨hWf', ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · intro loc m hm hmv
          cases Nat.decEq loc locX with
          | isTrue heq =>
            subst heq; rw [hPoolX] at hm
            cases listMem_append_elim hm with
            | inl ho => exact hZero locX m ho hmv
            | inr hn => rw [listMem_singleton_eq hn] at hmv; nomatch hmv
          | isFalse hne => rw [hPoolOth loc hne] at hm; exact hZero loc m hm hmv
        · intro loc m hm hmv
          cases Nat.decEq loc locX with
          | isTrue heq =>
            subst heq; rw [hPoolX] at hm
            cases listMem_append_elim hm with
            | inl ho => exact hOne locX m ho hmv
            | inr hn => rw [listMem_singleton_eq hn]; exact hInitGt
          | isFalse hne => rw [hPoolOth loc hne] at hm; exact hOne loc m hm hmv
        · intro hr; rw [getReg_same_regs hRegs'] at hr; rw [hM2Eq]; exact hM2 hr
        · intro hr; rw [getReg_same_regs hRegs'] at hr; rw [hM3Eq]; exact hM3 hr
        · intro hr hp; rw [getReg_same_regs hRegs'] at hr; rw [hP2Eq] at hp
          exact concDenseLt_of_lt_of_le (hG2 hr hp) (hGMono (locX, 0))
        · intro hr hp; rw [getReg_same_regs hRegs'] at hr; rw [hP3Eq] at hp
          exact concDenseLt_of_lt_of_le (hG3 hr hp) (hGMono (locY, 0))
        · intro a b c d; rw [getReg_same_regs hRegs'] at a c; rw [hP2Eq] at b; rw [hP3Eq] at d
          rw [hM2Eq, hM3Eq]; exact hBothF a b c d
        · intro hr; rw [getReg_same_regs hRegs'] at hr; rw [hP2Eq]; exact hPc2 hr
        · intro hr; rw [getReg_same_regs hRegs'] at hr; rw [hP3Eq]; exact hPc3 hr
        · intro a b c d; rw [getReg_same_regs hRegs'] at a b c; rw [hP3Eq] at d; rw [hM3Eq]; exact hAfter2 a b c d
        · intro a b c d; rw [getReg_same_regs hRegs'] at a b c; rw [hP2Eq] at d; rw [hM2Eq]; exact hAfter3 a b c d
        · intro ⟨a, b, c, d⟩; rw [getReg_same_regs hRegs'] at a b c d; exact hNoW ⟨a, b, c, d⟩
      | succ _ => dsimp only [listGet?] at hInstr; nomatch hInstr
    | succ t1 =>
      cases t1 with
      | zero =>
        dsimp only [progIriwScFence, listGet?] at hProg; injection hProg with hI; subst hI
        cases pc with
        | zero =>
          dsimp only [listGet?] at hInstr; injection hInstr with hIn; subst hIn
          let ⟨_, toTs, _, _, hInitGt, _, _, _, _, hGMono, _, hThs', hPcs', hRegs', hWf', hPoolY, hPoolOth⟩ :=
            litmusStep_store_props rfl hPc hTh hRegs rfl hWf hStep
          have hM2Eq : getThreadMoCur st' 2 = getThreadMoCur st 2 := getThreadMoCur_set_ne (by intro h; nomatch h) hThs'
          have hM3Eq : getThreadMoCur st' 3 = getThreadMoCur st 3 := getThreadMoCur_set_ne (by intro h; nomatch h) hThs'
          have hP2Eq : getPc st' 2 = getPc st 2 := getPc_set_ne (by intro h; nomatch h) hPcs'
          have hP3Eq : getPc st' 3 = getPc st 3 := getPc_set_ne (by intro h; nomatch h) hPcs'
          refine ⟨hWf', ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
          · intro loc m hm hmv
            cases Nat.decEq loc locY with
            | isTrue heq =>
              subst heq; rw [hPoolY] at hm
              cases listMem_append_elim hm with
              | inl ho => exact hZero locY m ho hmv
              | inr hn => rw [listMem_singleton_eq hn] at hmv; nomatch hmv
            | isFalse hne => rw [hPoolOth loc hne] at hm; exact hZero loc m hm hmv
          · intro loc m hm hmv
            cases Nat.decEq loc locY with
            | isTrue heq =>
              subst heq; rw [hPoolY] at hm
              cases listMem_append_elim hm with
              | inl ho => exact hOne locY m ho hmv
              | inr hn => rw [listMem_singleton_eq hn]; exact hInitGt
            | isFalse hne => rw [hPoolOth loc hne] at hm; exact hOne loc m hm hmv
          · intro hr; rw [getReg_same_regs hRegs'] at hr; rw [hM2Eq]; exact hM2 hr
          · intro hr; rw [getReg_same_regs hRegs'] at hr; rw [hM3Eq]; exact hM3 hr
          · intro hr hp; rw [getReg_same_regs hRegs'] at hr; rw [hP2Eq] at hp
            exact concDenseLt_of_lt_of_le (hG2 hr hp) (hGMono (locX, 0))
          · intro hr hp; rw [getReg_same_regs hRegs'] at hr; rw [hP3Eq] at hp
            exact concDenseLt_of_lt_of_le (hG3 hr hp) (hGMono (locY, 0))
          · intro a b c d; rw [getReg_same_regs hRegs'] at a c; rw [hP2Eq] at b; rw [hP3Eq] at d
            rw [hM2Eq, hM3Eq]; exact hBothF a b c d
          · intro hr; rw [getReg_same_regs hRegs'] at hr; rw [hP2Eq]; exact hPc2 hr
          · intro hr; rw [getReg_same_regs hRegs'] at hr; rw [hP3Eq]; exact hPc3 hr
          · intro a b c d; rw [getReg_same_regs hRegs'] at a b c; rw [hP3Eq] at d; rw [hM3Eq]; exact hAfter2 a b c d
          · intro a b c d; rw [getReg_same_regs hRegs'] at a b c; rw [hP2Eq] at d; rw [hM2Eq]; exact hAfter3 a b c d
          · intro ⟨a, b, c, d⟩; rw [getReg_same_regs hRegs'] at a b c d; exact hNoW ⟨a, b, c, d⟩
        | succ _ => dsimp only [listGet?] at hInstr; nomatch hInstr
      | succ t2 =>
        cases t2 with
        | zero =>
          dsimp only [progIriwScFence, listGet?] at hProg; injection hProg with hI; subst hI
          cases pc with
          | zero =>
            dsimp only [listGet?] at hInstr; injection hInstr with hIn; subst hIn
            let ⟨msg, v, th', hMem, hVal, _, _, hUpd, hGMono, hCurMono, hThs', hPcs', hRegs', hWf', hPoolEq⟩ :=
              litmusStep_load_props rfl hPc hTh hRegs rfl hWf hStep
            have hM2Eq := getThreadMoCur_set_same hTh hThs'
            have hM3Eq : getThreadMoCur st' 3 = getThreadMoCur st 3 := getThreadMoCur_set_ne (by intro h; nomatch h) hThs'
            have hP2Eq := getPc_set_eq hPc hPcs'
            have hP3Eq : getPc st' 3 = getPc st 3 := getPc_set_ne (by intro h; nomatch h) hPcs'
            refine ⟨hWf', ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
            · intro loc m hm hmv; rw [hPoolEq loc] at hm; exact hZero loc m hm hmv
            · intro loc m hm hmv; rw [hPoolEq loc] at hm; exact hOne loc m hm hmv
            · intro hr
              rw [getReg_set_same hRegs hRegs'] at hr; injection hr with hv; subst hv
              have hMsgGt := hOne locX msg hMem hVal
              have hCur : th'.moCur = moViewSet th.moCur (locX, 0) msg.toTs := by
                have h1 := congrArg Prod.fst hUpd
                dsimp only [applyLoadViewUpdate] at h1
                rw [dec_ite_bool_false_lit (c := AtomicOrdering.beq .relaxed .acquire || AtomicOrdering.beq .relaxed .seqCst) rfl] at h1
                rw [h1]
              rw [hM2Eq, hCur]
              exact concDenseLt_of_lt_of_le hMsgGt (denseLe_moViewGet_moViewSet_same _ _ _)
            · intro hr; rw [getReg_set_other_tid (by intro h; nomatch h) hRegs'] at hr
              rw [hM3Eq]; exact hM3 hr
            · intro _ hp; rw [hP2Eq] at hp; cases hp with | step h => nomatch h
            · intro hr hp; rw [getReg_set_other_tid (by intro h; nomatch h) hRegs'] at hr
              rw [hP3Eq] at hp; exact concDenseLt_of_lt_of_le (hG3 hr hp) (hGMono (locY, 0))
            · intro _ hp _ _; rw [hP2Eq] at hp; cases hp with | step h => nomatch h
            · intro hr; rw [getReg_set_other_reg (by intro h; nomatch h) hRegs hRegs'] at hr
              have h3 := hPc2 hr; rw [hPcEq] at h3; nomatch h3
            · intro hr; rw [getReg_set_other_tid (by intro h; nomatch h) hRegs'] at hr
              rw [hP3Eq]; exact hPc3 hr
            · intro hr _ _ _; rw [getReg_set_other_reg (by intro h; nomatch h) hRegs hRegs'] at hr
              have h3 := hPc2 hr; rw [hPcEq] at h3; nomatch h3
            · intro _ _ _ hp; rw [hP2Eq] at hp; cases hp with | step h => nomatch h
            · intro ⟨_, b, _, _⟩
              rw [getReg_set_other_reg (by intro h; nomatch h) hRegs hRegs'] at b
              have h3 := hPc2 b; rw [hPcEq] at h3; nomatch h3
          | succ pc1 =>
            cases pc1 with
            | zero =>
              dsimp only [listGet?] at hInstr; injection hInstr with hIn; subst hIn
              let ⟨th', hF, hGMono, hCurMono, hThs', hPcs', hRegs', hWf', hPoolEq⟩ :=
                litmusStep_fence_props rfl hPc hTh hRegs rfl hWf hStep
              dsimp only [applyFenceOrc11] at hF
              injection hF with hPair; injection hPair with hThF hGF
              have hM2Eq := getThreadMoCur_set_same hTh hThs'
              have hM3Eq : getThreadMoCur st' 3 = getThreadMoCur st 3 := getThreadMoCur_set_ne (by intro h; nomatch h) hThs'
              have hP2Eq := getPc_set_eq hPc hPcs'
              have hP3Eq : getPc st' 3 = getPc st 3 := getPc_set_ne (by intro h; nomatch h) hPcs'
              have hThCurF : th'.moCur = st'.conc.sGlobalSc := by rw [← hThF, ← hGF]
              have hGGeTh : ConcMoViewLe th.moCur st'.conc.sGlobalSc := by
                rw [← hGF]
                exact concMoViewLe_trans (concMoViewLe_join_left _ _) (concMoViewLe_join_right _ _)
              refine ⟨hWf', ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
              · intro loc m hm hmv; rw [hPoolEq loc] at hm; exact hZero loc m hm hmv
              · intro loc m hm hmv; rw [hPoolEq loc] at hm; exact hOne loc m hm hmv
              · intro hr; rw [getReg_same_regs hRegs'] at hr
                rw [hM2Eq]
                exact concDenseLt_of_lt_of_le (by rw [← hThEq]; exact hM2 hr) (hCurMono (locX, 0))
              · intro hr; rw [getReg_same_regs hRegs'] at hr; rw [hM3Eq]; exact hM3 hr
              · intro hr _; rw [getReg_same_regs hRegs'] at hr
                exact concDenseLt_of_lt_of_le (by rw [← hThEq]; exact hM2 hr) (hGGeTh (locX, 0))
              · intro hr hp; rw [getReg_same_regs hRegs'] at hr; rw [hP3Eq] at hp
                exact concDenseLt_of_lt_of_le (hG3 hr hp) (hGMono (locY, 0))
              · intro _ _ hr3 hp3
                rw [getReg_same_regs hRegs'] at hr3; rw [hP3Eq] at hp3
                exact Or.inl (by
                  rw [hM2Eq, hThCurF]
                  exact concDenseLt_of_lt_of_le (hG3 hr3 hp3) (hGMono (locY, 0)))
              · intro hr; rw [getReg_same_regs hRegs'] at hr
                have h3 := hPc2 hr; rw [hPcEq] at h3; cases h3 with | step h => nomatch h
              · intro hr; rw [getReg_same_regs hRegs'] at hr; rw [hP3Eq]; exact hPc3 hr
              · intro hr _ _ _; rw [getReg_same_regs hRegs'] at hr
                have h3 := hPc2 hr; rw [hPcEq] at h3; cases h3 with | step h => nomatch h
              · intro h31 h30 _ _
                rw [getReg_same_regs hRegs'] at h31 h30
                have h3Pc := hPc3 h31
                rw [hM2Eq, hThCurF]
                exact concDenseLt_of_lt_of_le (hG3 h30 (Nat.le_trans (Nat.le_succ 2) h3Pc)) (hGMono (locY, 0))
              · intro ⟨a, b, c, d⟩; rw [getReg_same_regs hRegs'] at a b c d; exact hNoW ⟨a, b, c, d⟩
            | succ pc2 =>
              cases pc2 with
              | zero =>
                dsimp only [listGet?] at hInstr; injection hInstr with hIn; subst hIn
                let ⟨msg, v, th', hMem, hVal, hLe, _, _, hGMono, hCurMono, hThs', hPcs', hRegs', hWf', hPoolEq⟩ :=
                  litmusStep_load_props rfl hPc hTh hRegs rfl hWf hStep
                have hM2Eq := getThreadMoCur_set_same hTh hThs'
                have hM3Eq : getThreadMoCur st' 3 = getThreadMoCur st 3 := getThreadMoCur_set_ne (by intro h; nomatch h) hThs'
                have hP2Eq := getPc_set_eq hPc hPcs'
                have hP3Eq : getPc st' 3 = getPc st 3 := getPc_set_ne (by intro h; nomatch h) hPcs'
                refine ⟨hWf', ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
                · intro loc m hm hmv; rw [hPoolEq loc] at hm; exact hZero loc m hm hmv
                · intro loc m hm hmv; rw [hPoolEq loc] at hm; exact hOne loc m hm hmv
                · intro hr; rw [getReg_set_other_reg (by intro h; nomatch h) hRegs hRegs'] at hr
                  rw [hM2Eq]; exact concDenseLt_of_lt_of_le (by rw [← hThEq]; exact hM2 hr) (hCurMono (locX, 0))
                · intro hr; rw [getReg_set_other_tid (by intro h; nomatch h) hRegs'] at hr
                  rw [hM3Eq]; exact hM3 hr
                · intro hr _; rw [getReg_set_other_reg (by intro h; nomatch h) hRegs hRegs'] at hr
                  exact concDenseLt_of_lt_of_le (hG2 hr (by rw [hPcEq]; exact Nat.le_refl 2)) (hGMono (locX, 0))
                · intro hr hp; rw [getReg_set_other_tid (by intro h; nomatch h) hRegs'] at hr
                  rw [hP3Eq] at hp; exact concDenseLt_of_lt_of_le (hG3 hr hp) (hGMono (locY, 0))
                · intro hr2 _ hr3 hp3
                  rw [getReg_set_other_reg (by intro h; nomatch h) hRegs hRegs'] at hr2
                  rw [getReg_set_other_tid (by intro h; nomatch h) hRegs'] at hr3
                  rw [hP3Eq] at hp3
                  cases hBothF hr2 (by rw [hPcEq]; exact Nat.le_refl 2) hr3 hp3 with
                  | inl hl =>
                    exact Or.inl (by rw [hM2Eq]; exact concDenseLt_of_lt_of_le (by rw [← hThEq]; exact hl) (hCurMono (locY, 0)))
                  | inr hr => exact Or.inr (by rw [hM3Eq]; exact hr)
                · intro _; rw [hP2Eq]; exact Nat.le_refl 3
                · intro hr; rw [getReg_set_other_tid (by intro h; nomatch h) hRegs'] at hr
                  rw [hP3Eq]; exact hPc3 hr
                · intro h21 h20 h30 hp3
                  rw [getReg_set_same hRegs hRegs'] at h21; injection h21 with hv; subst hv
                  rw [getReg_set_other_reg (by intro h; nomatch h) hRegs hRegs'] at h20
                  rw [getReg_set_other_tid (by intro h; nomatch h) hRegs'] at h30
                  rw [hP3Eq] at hp3
                  cases hBothF h20 (by rw [hPcEq]; exact Nat.le_refl 2) h30 hp3 with
                  | inl hl =>
                    rw [hThEq] at hl
                    have hTs := hZero locY msg hMem hVal
                    rw [hTs] at hLe
                    exact False.elim (concDenseLt_not_le hl hLe)
                  | inr hr => rw [hM3Eq]; exact hr
                · intro h31 h30 h20 _
                  rw [getReg_set_other_tid (by intro h; nomatch h) hRegs'] at h31 h30
                  rw [getReg_set_other_reg (by intro h; nomatch h) hRegs hRegs'] at h20
                  rw [hM2Eq]
                  exact concDenseLt_of_lt_of_le
                    (by rw [← hThEq]; exact hAfter3 h31 h30 h20 (by rw [hPcEq]; exact Nat.le_refl 2))
                    (hCurMono (locY, 0))
                · intro ⟨h20, h21, h30, h31⟩
                  rw [getReg_set_same hRegs hRegs'] at h21; injection h21 with hv; subst hv
                  rw [getReg_set_other_reg (by intro h; nomatch h) hRegs hRegs'] at h20
                  rw [getReg_set_other_tid (by intro h; nomatch h) hRegs'] at h30 h31
                  have hM2Y := hAfter3 h31 h30 h20 (by rw [hPcEq]; exact Nat.le_refl 2)
                  rw [hThEq] at hM2Y
                  have hTs := hZero locY msg hMem hVal
                  rw [hTs] at hLe
                  exact concDenseLt_not_le hM2Y hLe
              | succ _ => dsimp only [listGet?] at hInstr; nomatch hInstr
        | succ t3 =>
          cases t3 with
          | zero =>
            dsimp only [progIriwScFence, listGet?] at hProg; injection hProg with hI; subst hI
            cases pc with
            | zero =>
              dsimp only [listGet?] at hInstr; injection hInstr with hIn; subst hIn
              let ⟨msg, v, th', hMem, hVal, _, _, hUpd, hGMono, _, hThs', hPcs', hRegs', hWf', hPoolEq⟩ :=
                litmusStep_load_props rfl hPc hTh hRegs rfl hWf hStep
              have hM2Eq : getThreadMoCur st' 2 = getThreadMoCur st 2 := getThreadMoCur_set_ne (by intro h; nomatch h) hThs'
              have hM3Eq := getThreadMoCur_set_same hTh hThs'
              have hP2Eq : getPc st' 2 = getPc st 2 := getPc_set_ne (by intro h; nomatch h) hPcs'
              have hP3Eq := getPc_set_eq hPc hPcs'
              refine ⟨hWf', ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
              · intro loc m hm hmv; rw [hPoolEq loc] at hm; exact hZero loc m hm hmv
              · intro loc m hm hmv; rw [hPoolEq loc] at hm; exact hOne loc m hm hmv
              · intro hr; rw [getReg_set_other_tid (by intro h; nomatch h) hRegs'] at hr
                rw [hM2Eq]; exact hM2 hr
              · intro hr
                rw [getReg_set_same hRegs hRegs'] at hr; injection hr with hv; subst hv
                have hMsgGt := hOne locY msg hMem hVal
                have hCur : th'.moCur = moViewSet th.moCur (locY, 0) msg.toTs := by
                  have h1 := congrArg Prod.fst hUpd
                  dsimp only [applyLoadViewUpdate] at h1
                  rw [dec_ite_bool_false_lit (c := AtomicOrdering.beq .relaxed .acquire || AtomicOrdering.beq .relaxed .seqCst) rfl] at h1
                  rw [h1]
                rw [hM3Eq, hCur]
                exact concDenseLt_of_lt_of_le hMsgGt (denseLe_moViewGet_moViewSet_same _ _ _)
              · intro hr hp; rw [getReg_set_other_tid (by intro h; nomatch h) hRegs'] at hr
                rw [hP2Eq] at hp; exact concDenseLt_of_lt_of_le (hG2 hr hp) (hGMono (locX, 0))
              · intro _ hp; rw [hP3Eq] at hp; cases hp with | step h => nomatch h
              · intro _ _ _ hp; rw [hP3Eq] at hp; cases hp with | step h => nomatch h
              · intro hr; rw [getReg_set_other_tid (by intro h; nomatch h) hRegs'] at hr
                rw [hP2Eq]; exact hPc2 hr
              · intro hr; rw [getReg_set_other_reg (by intro h; nomatch h) hRegs hRegs'] at hr
                have h3 := hPc3 hr; rw [hPcEq] at h3; nomatch h3
              · intro _ _ _ hp; rw [hP3Eq] at hp; cases hp with | step h => nomatch h
              · intro hr _ _ _; rw [getReg_set_other_reg (by intro h; nomatch h) hRegs hRegs'] at hr
                have h3 := hPc3 hr; rw [hPcEq] at h3; nomatch h3
              · intro ⟨_, _, _, d⟩
                rw [getReg_set_other_reg (by intro h; nomatch h) hRegs hRegs'] at d
                have h3 := hPc3 d; rw [hPcEq] at h3; nomatch h3
            | succ pc1 =>
              cases pc1 with
              | zero =>
                dsimp only [listGet?] at hInstr; injection hInstr with hIn; subst hIn
                let ⟨th', hF, hGMono, hCurMono, hThs', hPcs', hRegs', hWf', hPoolEq⟩ :=
                  litmusStep_fence_props rfl hPc hTh hRegs rfl hWf hStep
                dsimp only [applyFenceOrc11] at hF
                injection hF with hPair; injection hPair with hThF hGF
                have hM2Eq : getThreadMoCur st' 2 = getThreadMoCur st 2 := getThreadMoCur_set_ne (by intro h; nomatch h) hThs'
                have hM3Eq := getThreadMoCur_set_same hTh hThs'
                have hP2Eq : getPc st' 2 = getPc st 2 := getPc_set_ne (by intro h; nomatch h) hPcs'
                have hP3Eq := getPc_set_eq hPc hPcs'
                have hThCurF : th'.moCur = st'.conc.sGlobalSc := by rw [← hThF, ← hGF]
                have hGGeTh : ConcMoViewLe th.moCur st'.conc.sGlobalSc := by
                  rw [← hGF]
                  exact concMoViewLe_trans (concMoViewLe_join_left _ _) (concMoViewLe_join_right _ _)
                refine ⟨hWf', ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
                · intro loc m hm hmv; rw [hPoolEq loc] at hm; exact hZero loc m hm hmv
                · intro loc m hm hmv; rw [hPoolEq loc] at hm; exact hOne loc m hm hmv
                · intro hr; rw [getReg_same_regs hRegs'] at hr; rw [hM2Eq]; exact hM2 hr
                · intro hr; rw [getReg_same_regs hRegs'] at hr
                  rw [hM3Eq]; exact concDenseLt_of_lt_of_le (by rw [← hThEq]; exact hM3 hr) (hCurMono (locY, 0))
                · intro hr hp; rw [getReg_same_regs hRegs'] at hr; rw [hP2Eq] at hp
                  exact concDenseLt_of_lt_of_le (hG2 hr hp) (hGMono (locX, 0))
                · intro hr _; rw [getReg_same_regs hRegs'] at hr
                  exact concDenseLt_of_lt_of_le (by rw [← hThEq]; exact hM3 hr) (hGGeTh (locY, 0))
                · intro hr2 hp2 _ _
                  rw [getReg_same_regs hRegs'] at hr2; rw [hP2Eq] at hp2
                  exact Or.inr (by
                    rw [hM3Eq, hThCurF]
                    exact concDenseLt_of_lt_of_le (hG2 hr2 hp2) (hGMono (locX, 0)))
                · intro hr; rw [getReg_same_regs hRegs'] at hr; rw [hP2Eq]; exact hPc2 hr
                · intro hr; rw [getReg_same_regs hRegs'] at hr
                  have h3 := hPc3 hr; rw [hPcEq] at h3; cases h3 with | step h => nomatch h
                · intro h21 h20 _ _
                  rw [getReg_same_regs hRegs'] at h21 h20
                  have h2Pc := hPc2 h21
                  rw [hM3Eq, hThCurF]
                  exact concDenseLt_of_lt_of_le (hG2 h20 (Nat.le_trans (Nat.le_succ 2) h2Pc)) (hGMono (locX, 0))
                · intro hr _ _ _; rw [getReg_same_regs hRegs'] at hr
                  have h3 := hPc3 hr; rw [hPcEq] at h3; cases h3 with | step h => nomatch h
                · intro ⟨a, b, c, d⟩; rw [getReg_same_regs hRegs'] at a b c d; exact hNoW ⟨a, b, c, d⟩
              | succ pc2 =>
                cases pc2 with
                | zero =>
                  dsimp only [listGet?] at hInstr; injection hInstr with hIn; subst hIn
                  let ⟨msg, v, th', hMem, hVal, hLe, _, _, hGMono, hCurMono, hThs', hPcs', hRegs', hWf', hPoolEq⟩ :=
                    litmusStep_load_props rfl hPc hTh hRegs rfl hWf hStep
                  have hM2Eq : getThreadMoCur st' 2 = getThreadMoCur st 2 := getThreadMoCur_set_ne (by intro h; nomatch h) hThs'
                  have hM3Eq := getThreadMoCur_set_same hTh hThs'
                  have hP2Eq : getPc st' 2 = getPc st 2 := getPc_set_ne (by intro h; nomatch h) hPcs'
                  have hP3Eq := getPc_set_eq hPc hPcs'
                  refine ⟨hWf', ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
                  · intro loc m hm hmv; rw [hPoolEq loc] at hm; exact hZero loc m hm hmv
                  · intro loc m hm hmv; rw [hPoolEq loc] at hm; exact hOne loc m hm hmv
                  · intro hr; rw [getReg_set_other_tid (by intro h; nomatch h) hRegs'] at hr
                    rw [hM2Eq]; exact hM2 hr
                  · intro hr; rw [getReg_set_other_reg (by intro h; nomatch h) hRegs hRegs'] at hr
                    rw [hM3Eq]; exact concDenseLt_of_lt_of_le (by rw [← hThEq]; exact hM3 hr) (hCurMono (locY, 0))
                  · intro hr hp; rw [getReg_set_other_tid (by intro h; nomatch h) hRegs'] at hr
                    rw [hP2Eq] at hp; exact concDenseLt_of_lt_of_le (hG2 hr hp) (hGMono (locX, 0))
                  · intro hr _; rw [getReg_set_other_reg (by intro h; nomatch h) hRegs hRegs'] at hr
                    exact concDenseLt_of_lt_of_le (hG3 hr (by rw [hPcEq]; exact Nat.le_refl 2)) (hGMono (locY, 0))
                  · intro hr2 hp2 hr3 _
                    rw [getReg_set_other_tid (by intro h; nomatch h) hRegs'] at hr2
                    rw [getReg_set_other_reg (by intro h; nomatch h) hRegs hRegs'] at hr3
                    rw [hP2Eq] at hp2
                    cases hBothF hr2 hp2 hr3 (by rw [hPcEq]; exact Nat.le_refl 2) with
                    | inl hl => exact Or.inl (by rw [hM2Eq]; exact hl)
                    | inr hr =>
                      exact Or.inr (by rw [hM3Eq]; exact concDenseLt_of_lt_of_le (by rw [← hThEq]; exact hr) (hCurMono (locX, 0)))
                  · intro hr; rw [getReg_set_other_tid (by intro h; nomatch h) hRegs'] at hr
                    rw [hP2Eq]; exact hPc2 hr
                  · intro _; rw [hP3Eq]; exact Nat.le_refl 3
                  · intro h21 h20 h30 _
                    rw [getReg_set_other_tid (by intro h; nomatch h) hRegs'] at h21 h20
                    rw [getReg_set_other_reg (by intro h; nomatch h) hRegs hRegs'] at h30
                    rw [hM3Eq]
                    exact concDenseLt_of_lt_of_le
                      (by rw [← hThEq]; exact hAfter2 h21 h20 h30 (by rw [hPcEq]; exact Nat.le_refl 2))
                      (hCurMono (locX, 0))
                  · intro h31 h30 h20 hp2
                    rw [getReg_set_same hRegs hRegs'] at h31; injection h31 with hv; subst hv
                    rw [getReg_set_other_reg (by intro h; nomatch h) hRegs hRegs'] at h30
                    rw [getReg_set_other_tid (by intro h; nomatch h) hRegs'] at h20
                    rw [hP2Eq] at hp2
                    cases hBothF h20 hp2 h30 (by rw [hPcEq]; exact Nat.le_refl 2) with
                    | inl hl => rw [hM2Eq]; exact hl
                    | inr hr =>
                      rw [hThEq] at hr
                      have hTs := hZero locX msg hMem hVal
                      rw [hTs] at hLe
                      exact False.elim (concDenseLt_not_le hr hLe)
                  · intro ⟨h20, h21, h30, h31⟩
                    rw [getReg_set_same hRegs hRegs'] at h31; injection h31 with hv; subst hv
                    rw [getReg_set_other_reg (by intro h; nomatch h) hRegs hRegs'] at h30
                    rw [getReg_set_other_tid (by intro h; nomatch h) hRegs'] at h20 h21
                    have hM3X := hAfter2 h21 h20 h30 (by rw [hPcEq]; exact Nat.le_refl 2)
                    rw [hThEq] at hM3X
                    have hTs := hZero locX msg hMem hVal
                    rw [hTs] at hLe
                    exact concDenseLt_not_le hM3X hLe
                | succ _ => dsimp only [listGet?] at hInstr; nomatch hInstr
          | succ _ => dsimp only [progIriwScFence, listGet?] at hProg; nomatch hProg

/-! ### 5.4 `RWC+sc`: All-`SeqCst` `(1, 0, 0)` Forbidden (Contrasting `RWC+sc+acq`) -/

@[expose] def progRwcSc : List (List LitmusInstr) :=
  [ [.store .seqCst locX 1],
    [.load .seqCst locX 0, .load .seqCst locY 1],
    [.store .seqCst locY 1, .load .seqCst locX 0] ]

private def InvRwcSc (s : LitmusState) : Prop :=
  (∀ loc, LocPoolWf s.conc loc) ∧
  (∀ loc m, m ∈ poolMsgsOf s.conc loc → msgVal m = some 0 → m.toTs = tInit) ∧
  (∀ loc m, m ∈ poolMsgsOf s.conc loc → msgVal m = some 1 → ConcDenseLt tInit m.toTs) ∧
  (getReg s 1 0 = some 1 → ConcDenseLt tInit (moViewGet s.conc.sGlobalSc (locX, 0))) ∧
  (1 ≤ getPc s 2 → ConcDenseLt tInit (moViewGet s.conc.sGlobalSc (locY, 0))) ∧
  (getReg s 1 1 = some 0 → 2 ≤ getPc s 1) ∧
  (getReg s 2 0 = some 0 → 2 ≤ getPc s 2) ∧
  ¬ (getReg s 1 0 = some 1 ∧ getReg s 1 1 = some 0 ∧ getReg s 2 0 = some 0)

theorem rwc_sc_forbidden :
    ∀ s, LitmusReaches progRwcSc (initLitmusState 3 2) s →
      ¬ (getReg s 1 0 = some 1 ∧ getReg s 1 1 = some 0 ∧ getReg s 2 0 = some 0) := by
  intro s hReach
  have hInv : InvRwcSc s := litmusReaches_inv InvRwcSc ?_ ?_ s hReach
  · exact hInv.2.2.2.2.2.2.2
  · refine ⟨initLitmusState_locPoolWf 3 2, ?_, ?_,
      (fun h => by nomatch h), (fun h => by nomatch h),
      (fun h => by nomatch h), (fun h => by nomatch h),
      (fun ⟨h, _⟩ => by nomatch h)⟩
    · intro loc m hm _; rw [poolMsgsOf_init] at hm; rw [listMem_singleton_eq hm]; rfl
    · intro loc m hm h1; rw [poolMsgsOf_init] at hm; rw [listMem_singleton_eq hm] at h1; nomatch h1
  · intro st st' tid act ⟨hWf, hZero, hOne, hScX, hScY, hPc1, hPc2, hNoW⟩ hStep
    let ⟨instrs, pc, th, thRegs, instr, hProg, hPc, hTh, hRegs, hInstr⟩ :=
      litmusStep_active_elim hStep
    have hPcEq := getPc_eq_of_listGet hPc
    cases tid with
    | zero =>
      dsimp only [progRwcSc, listGet?] at hProg; injection hProg with hI; subst hI
      cases pc with
      | zero =>
        dsimp only [listGet?] at hInstr; injection hInstr with hIn; subst hIn
        let ⟨_, toTs, _, _, hInitGt, _, _, _, _, hGMono, _, _, hPcs', hRegs', hWf', hPoolX, hPoolOth⟩ :=
          litmusStep_store_props rfl hPc hTh hRegs rfl hWf hStep
        refine ⟨hWf', ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · intro loc m hm hmv
          cases Nat.decEq loc locX with
          | isTrue heq =>
            subst heq; rw [hPoolX] at hm
            cases listMem_append_elim hm with
            | inl ho => exact hZero locX m ho hmv
            | inr hn => rw [listMem_singleton_eq hn] at hmv; nomatch hmv
          | isFalse hne => rw [hPoolOth loc hne] at hm; exact hZero loc m hm hmv
        · intro loc m hm hmv
          cases Nat.decEq loc locX with
          | isTrue heq =>
            subst heq; rw [hPoolX] at hm
            cases listMem_append_elim hm with
            | inl ho => exact hOne locX m ho hmv
            | inr hn => rw [listMem_singleton_eq hn]; exact hInitGt
          | isFalse hne => rw [hPoolOth loc hne] at hm; exact hOne loc m hm hmv
        · intro hr; rw [getReg_same_regs hRegs'] at hr
          exact concDenseLt_of_lt_of_le (hScX hr) (hGMono (locX, 0))
        · intro hp; rw [getPc_set_ne (by intro h; nomatch h) hPcs'] at hp
          exact concDenseLt_of_lt_of_le (hScY hp) (hGMono (locY, 0))
        · intro hr; rw [getReg_same_regs hRegs'] at hr
          rw [getPc_set_ne (by intro h; nomatch h) hPcs']; exact hPc1 hr
        · intro hr; rw [getReg_same_regs hRegs'] at hr
          rw [getPc_set_ne (by intro h; nomatch h) hPcs']; exact hPc2 hr
        · intro ⟨a, b, c⟩; rw [getReg_same_regs hRegs'] at a b c; exact hNoW ⟨a, b, c⟩
      | succ _ => dsimp only [listGet?] at hInstr; nomatch hInstr
    | succ t1 =>
      cases t1 with
      | zero =>
        dsimp only [progRwcSc, listGet?] at hProg; injection hProg with hI; subst hI
        cases pc with
        | zero =>
          dsimp only [listGet?] at hInstr; injection hInstr with hIn; subst hIn
          let ⟨msg, v, _, hMem, hVal, _, _, hUpd, hGMono, _, _, hPcs', hRegs', hWf', hPoolEq⟩ :=
            litmusStep_load_props rfl hPc hTh hRegs rfl hWf hStep
          refine ⟨hWf', ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
          · intro loc m hm hmv; rw [hPoolEq loc] at hm; exact hZero loc m hm hmv
          · intro loc m hm hmv; rw [hPoolEq loc] at hm; exact hOne loc m hm hmv
          · intro hr
            rw [getReg_set_same hRegs hRegs'] at hr; injection hr with hv; subst hv
            have hMsgGt := hOne locX msg hMem hVal
            have hGEq : st'.conc.sGlobalSc = moViewSet st.conc.sGlobalSc (locX, 0) msg.toTs := by
              have h2 := congrArg Prod.snd hUpd
              dsimp only [applyLoadViewUpdate] at h2
              rw [dec_ite_bool_true_lit (c := AtomicOrdering.beq .seqCst .seqCst) rfl] at h2
              exact h2
            rw [hGEq]
            exact concDenseLt_of_lt_of_le hMsgGt (denseLe_moViewGet_moViewSet_same _ _ _)
          · intro hp; rw [getPc_set_ne (by intro h; nomatch h) hPcs'] at hp
            exact concDenseLt_of_lt_of_le (hScY hp) (hGMono (locY, 0))
          · intro hr; rw [getReg_set_other_reg (by intro h; nomatch h) hRegs hRegs'] at hr
            have h2 := hPc1 hr; rw [hPcEq] at h2; nomatch h2
          · intro hr; rw [getReg_set_other_tid (by intro h; nomatch h) hRegs'] at hr
            rw [getPc_set_ne (by intro h; nomatch h) hPcs']; exact hPc2 hr
          · intro ⟨_, b, _⟩
            rw [getReg_set_other_reg (by intro h; nomatch h) hRegs hRegs'] at b
            have h2 := hPc1 b; rw [hPcEq] at h2; nomatch h2
        | succ pc1 =>
          cases pc1 with
          | zero =>
            dsimp only [listGet?] at hInstr; injection hInstr with hIn; subst hIn
            let ⟨msg, v, _, hMem, hVal, _, hSc, _, hGMono, _, _, hPcs', hRegs', hWf', hPoolEq⟩ :=
              litmusStep_load_props rfl hPc hTh hRegs rfl hWf hStep
            refine ⟨hWf', ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
            · intro loc m hm hmv; rw [hPoolEq loc] at hm; exact hZero loc m hm hmv
            · intro loc m hm hmv; rw [hPoolEq loc] at hm; exact hOne loc m hm hmv
            · intro hr; rw [getReg_set_other_reg (by intro h; nomatch h) hRegs hRegs'] at hr
              exact concDenseLt_of_lt_of_le (hScX hr) (hGMono (locX, 0))
            · intro hp; rw [getPc_set_ne (by intro h; nomatch h) hPcs'] at hp
              exact concDenseLt_of_lt_of_le (hScY hp) (hGMono (locY, 0))
            · intro _; rw [getPc_set_eq hPc hPcs']; exact Nat.le_refl 2
            · intro hr; rw [getReg_set_other_tid (by intro h; nomatch h) hRegs'] at hr
              rw [getPc_set_ne (by intro h; nomatch h) hPcs']; exact hPc2 hr
            · intro ⟨_, b, c⟩
              rw [getReg_set_same hRegs hRegs'] at b; injection b with hv; subst hv
              rw [getReg_set_other_tid (by intro h; nomatch h) hRegs'] at c
              have hScYGt := hScY (Nat.le_trans (Nat.le_succ 1) (hPc2 c))
              have hMsgTs := hZero locY msg hMem hVal
              have hScLe := (hSc rfl).1
              rw [hMsgTs] at hScLe
              exact concDenseLt_not_le hScYGt hScLe
          | succ _ => dsimp only [listGet?] at hInstr; nomatch hInstr
      | succ t2 =>
        cases t2 with
        | zero =>
          dsimp only [progRwcSc, listGet?] at hProg; injection hProg with hI; subst hI
          cases pc with
          | zero =>
            dsimp only [listGet?] at hInstr; injection hInstr with hIn; subst hIn
            let ⟨_, toTs, _, _, hInitGt, _, _, _, hGEq, hGMono, _, _, hPcs', hRegs', hWf', hPoolY, hPoolOth⟩ :=
              litmusStep_store_props rfl hPc hTh hRegs rfl hWf hStep
            refine ⟨hWf', ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
            · intro loc m hm hmv
              cases Nat.decEq loc locY with
              | isTrue heq =>
                subst heq; rw [hPoolY] at hm
                cases listMem_append_elim hm with
                | inl ho => exact hZero locY m ho hmv
                | inr hn => rw [listMem_singleton_eq hn] at hmv; nomatch hmv
              | isFalse hne => rw [hPoolOth loc hne] at hm; exact hZero loc m hm hmv
            · intro loc m hm hmv
              cases Nat.decEq loc locY with
              | isTrue heq =>
                subst heq; rw [hPoolY] at hm
                cases listMem_append_elim hm with
                | inl ho => exact hOne locY m ho hmv
                | inr hn => rw [listMem_singleton_eq hn]; exact hInitGt
              | isFalse hne => rw [hPoolOth loc hne] at hm; exact hOne loc m hm hmv
            · intro hr; rw [getReg_same_regs hRegs'] at hr
              exact concDenseLt_of_lt_of_le (hScX hr) (hGMono (locX, 0))
            · intro _
              rw [hGEq, dec_ite_bool_true_lit (c := AtomicOrdering.beq .seqCst .seqCst) rfl]
              exact concDenseLt_of_lt_of_le hInitGt (denseLe_moViewGet_moViewSet_same _ _ _)
            · intro hr; rw [getReg_same_regs hRegs'] at hr
              rw [getPc_set_ne (by intro h; nomatch h) hPcs']; exact hPc1 hr
            · intro hr; rw [getReg_same_regs hRegs'] at hr
              have h2 := hPc2 hr; rw [hPcEq] at h2; nomatch h2
            · intro ⟨a, b, c⟩; rw [getReg_same_regs hRegs'] at a b c; exact hNoW ⟨a, b, c⟩
          | succ pc1 =>
            cases pc1 with
            | zero =>
              dsimp only [listGet?] at hInstr; injection hInstr with hIn; subst hIn
              let ⟨msg, v, _, hMem, hVal, _, hSc, _, hGMono, _, _, hPcs', hRegs', hWf', hPoolEq⟩ :=
                litmusStep_load_props rfl hPc hTh hRegs rfl hWf hStep
              refine ⟨hWf', ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
              · intro loc m hm hmv; rw [hPoolEq loc] at hm; exact hZero loc m hm hmv
              · intro loc m hm hmv; rw [hPoolEq loc] at hm; exact hOne loc m hm hmv
              · intro hr; rw [getReg_set_other_tid (by intro h; nomatch h) hRegs'] at hr
                exact concDenseLt_of_lt_of_le (hScX hr) (hGMono (locX, 0))
              · intro _
                exact concDenseLt_of_lt_of_le (hScY (by rw [hPcEq]; exact Nat.le_refl 1)) (hGMono (locY, 0))
              · intro hr; rw [getReg_set_other_tid (by intro h; nomatch h) hRegs'] at hr
                rw [getPc_set_ne (by intro h; nomatch h) hPcs']; exact hPc1 hr
              · intro _; rw [getPc_set_eq hPc hPcs']; exact Nat.le_refl 2
              · intro ⟨a, _, c⟩
                rw [getReg_set_same hRegs hRegs'] at c; injection c with hv; subst hv
                rw [getReg_set_other_tid (by intro h; nomatch h) hRegs'] at a
                have hScXGt := hScX a
                have hMsgTs := hZero locX msg hMem hVal
                have hScLe := (hSc rfl).1
                rw [hMsgTs] at hScLe
                exact concDenseLt_not_le hScXGt hScLe
            | succ _ => dsimp only [listGet?] at hInstr; nomatch hInstr
        | succ _ => dsimp only [progRwcSc, listGet?] at hProg; nomatch hProg

/-! ### 5.5 `MP`: `MP+rel+acq` and `MP+sc+sc` `(flag = 1, data = 0)` Forbidden -/

@[expose] def progMp (ordW ordR : AtomicOrdering) : List (List LitmusInstr) :=
  [ [.store .relaxed locX 1, .store ordW locY 1],
    [.load ordR locY 0, .load .relaxed locX 1] ]

private def InvMp (s : LitmusState) : Prop :=
  (∀ loc, LocPoolWf s.conc loc) ∧
  (∀ loc m, m ∈ poolMsgsOf s.conc loc → msgVal m = some 0 → m.toTs = tInit) ∧
  (1 ≤ getPc s 0 → ConcDenseLt tInit (moViewGet (getThreadMoCur s 0) (locX, 0))) ∧
  (∀ m, m ∈ poolMsgsOf s.conc locY → msgVal m = some 1 →
    ConcDenseLt tInit (moViewGet m.relMoView (locX, 0))) ∧
  (getReg s 1 0 = some 1 → ConcDenseLt tInit (moViewGet (getThreadMoCur s 1) (locX, 0))) ∧
  (getReg s 1 1 = some 0 → 2 ≤ getPc s 1) ∧
  ¬ (getReg s 1 0 = some 1 ∧ getReg s 1 1 = some 0)

theorem mp_rel_acq_or_sc_forbidden {ordW ordR : AtomicOrdering}
    (hRelW : (AtomicOrdering.beq ordW .release || AtomicOrdering.beq ordW .seqCst) = true)
    (hAcqR : (AtomicOrdering.beq ordR .acquire || AtomicOrdering.beq ordR .seqCst) = true) :
    ∀ s, LitmusReaches (progMp ordW ordR) (initLitmusState 2 2) s →
      ¬ (getReg s 1 0 = some 1 ∧ getReg s 1 1 = some 0) := by
  intro s hReach
  have hInv : InvMp s := litmusReaches_inv InvMp ?_ ?_ s hReach
  · exact hInv.2.2.2.2.2.2
  · refine ⟨initLitmusState_locPoolWf 2 2, ?_,
      (fun h => by nomatch h), ?_,
      (fun h => by nomatch h), (fun h => by nomatch h),
      (fun ⟨h, _⟩ => by nomatch h)⟩
    · intro loc m hm _; rw [poolMsgsOf_init] at hm; rw [listMem_singleton_eq hm]; rfl
    · intro m hm h1; rw [poolMsgsOf_init] at hm; rw [listMem_singleton_eq hm] at h1; nomatch h1
  · intro st st' tid act ⟨hWf, hZero, hT0X, hFlagRel, hT1X, hT1Pc, hNoW⟩ hStep
    let ⟨instrs, pc, th, thRegs, instr, hProg, hPc, hTh, hRegs, hInstr⟩ :=
      litmusStep_active_elim hStep
    have hPcEq := getPc_eq_of_listGet hPc
    have hThEq := getThreadMoCur_eq_of_listGet hTh
    cases tid with
    | zero =>
      dsimp only [progMp, listGet?] at hProg; injection hProg with hI; subst hI
      cases pc with
      | zero =>
        dsimp only [listGet?] at hInstr; injection hInstr with hIn; subst hIn
        let ⟨_, toTs, th', _, hInitGt, _, _, hThCur, _, _, _, hThs', hPcs', hRegs', hWf', hPoolX, hPoolOth⟩ :=
          litmusStep_store_props rfl hPc hTh hRegs rfl hWf hStep
        have hM0Eq := getThreadMoCur_set_same hTh hThs'
        have hM1Eq : getThreadMoCur st' 1 = getThreadMoCur st 1 := getThreadMoCur_set_ne (by intro h; nomatch h) hThs'
        refine ⟨hWf', ?_, ?_, ?_, ?_, ?_, ?_⟩
        · intro loc m hm hmv
          cases Nat.decEq loc locX with
          | isTrue heq =>
            subst heq; rw [hPoolX] at hm
            cases listMem_append_elim hm with
            | inl ho => exact hZero locX m ho hmv
            | inr hn => rw [listMem_singleton_eq hn] at hmv; nomatch hmv
          | isFalse hne => rw [hPoolOth loc hne] at hm; exact hZero loc m hm hmv
        · intro _
          rw [hM0Eq, hThCur]
          exact concDenseLt_of_lt_of_le hInitGt (denseLe_moViewGet_moViewSet_same _ _ _)
        · intro m hm h1
          rw [hPoolOth locY (by intro h; nomatch h)] at hm; exact hFlagRel m hm h1
        · intro hr; rw [getReg_same_regs hRegs'] at hr; rw [hM1Eq]; exact hT1X hr
        · intro hr; rw [getReg_same_regs hRegs'] at hr
          rw [getPc_set_ne (by intro h; nomatch h) hPcs']; exact hT1Pc hr
        · intro ⟨a, b⟩; rw [getReg_same_regs hRegs'] at a b; exact hNoW ⟨a, b⟩
      | succ pc1 =>
        cases pc1 with
        | zero =>
          dsimp only [listGet?] at hInstr; injection hInstr with hIn; subst hIn
          let ⟨fromTs, toTs, th', _, _, _, _, _, _, _, hCurMono, hThs', hPcs', hRegs', hWf', hPoolY, hPoolOth⟩ :=
            litmusStep_store_props rfl hPc hTh hRegs rfl hWf hStep
          have hM0Eq := getThreadMoCur_set_same hTh hThs'
          have hM1Eq : getThreadMoCur st' 1 = getThreadMoCur st 1 := getThreadMoCur_set_ne (by intro h; nomatch h) hThs'
          have hT0Old : ConcDenseLt tInit (moViewGet th.moCur (locX, 0)) := by
            rw [← hThEq]; exact hT0X (by rw [hPcEq]; exact Nat.le_refl 1)
          refine ⟨hWf', ?_, ?_, ?_, ?_, ?_, ?_⟩
          · intro loc m hm hmv
            cases Nat.decEq loc locY with
            | isTrue heq =>
              subst heq; rw [hPoolY] at hm
              cases listMem_append_elim hm with
              | inl ho => exact hZero locY m ho hmv
              | inr hn => rw [listMem_singleton_eq hn] at hmv; nomatch hmv
            | isFalse hne => rw [hPoolOth loc hne] at hm; exact hZero loc m hm hmv
          · intro _; rw [hM0Eq]; exact concDenseLt_of_lt_of_le hT0Old (hCurMono (locX, 0))
          · intro m hm h1
            rw [hPoolY] at hm
            cases listMem_append_elim hm with
            | inl ho => exact hFlagRel m ho h1
            | inr hn =>
              rw [listMem_singleton_eq hn]
              dsimp only [storeCommittedMsg]
              rw [dec_ite_bool_true_lit hRelW]
              exact concDenseLt_of_lt_of_le hT0Old (denseLe_moViewGet_moViewSet_mono _ _ _ _)
          · intro hr; rw [getReg_same_regs hRegs'] at hr; rw [hM1Eq]; exact hT1X hr
          · intro hr; rw [getReg_same_regs hRegs'] at hr
            rw [getPc_set_ne (by intro h; nomatch h) hPcs']; exact hT1Pc hr
          · intro ⟨a, b⟩; rw [getReg_same_regs hRegs'] at a b; exact hNoW ⟨a, b⟩
        | succ _ => dsimp only [listGet?] at hInstr; nomatch hInstr
    | succ t1 =>
      cases t1 with
      | zero =>
        dsimp only [progMp, listGet?] at hProg; injection hProg with hI; subst hI
        cases pc with
        | zero =>
          dsimp only [listGet?] at hInstr; injection hInstr with hIn; subst hIn
          let ⟨msg, v, th', hMem, hVal, _, _, hUpd, _, _, hThs', hPcs', hRegs', hWf', hPoolEq⟩ :=
            litmusStep_load_props rfl hPc hTh hRegs rfl hWf hStep
          have hM0Eq : getThreadMoCur st' 0 = getThreadMoCur st 0 := getThreadMoCur_set_ne (by intro h; nomatch h) hThs'
          have hM1Eq := getThreadMoCur_set_same hTh hThs'
          refine ⟨hWf', ?_, ?_, ?_, ?_, ?_, ?_⟩
          · intro loc m hm hmv; rw [hPoolEq loc] at hm; exact hZero loc m hm hmv
          · intro hp; rw [getPc_set_ne (by intro h; nomatch h) hPcs'] at hp; rw [hM0Eq]; exact hT0X hp
          · intro m hm h1; rw [hPoolEq locY] at hm; exact hFlagRel m hm h1
          · intro hr
            rw [getReg_set_same hRegs hRegs'] at hr; injection hr with hv; subst hv
            have hRelX := hFlagRel msg hMem hVal
            have hCur : th'.moCur = moViewJoin (moViewSet th.moCur (locY, 0) msg.toTs) msg.relMoView := by
              have h1 := congrArg Prod.fst hUpd
              dsimp only [applyLoadViewUpdate] at h1
              rw [dec_ite_bool_true_lit hAcqR] at h1
              rw [h1]
            rw [hM1Eq, hCur]
            exact concDenseLt_of_lt_of_le hRelX (concMoViewLe_join_right _ _ (locX, 0))
          · intro hr; rw [getReg_set_other_reg (by intro h; nomatch h) hRegs hRegs'] at hr
            have h2 := hT1Pc hr; rw [hPcEq] at h2; nomatch h2
          · intro ⟨_, b⟩
            rw [getReg_set_other_reg (by intro h; nomatch h) hRegs hRegs'] at b
            have h2 := hT1Pc b; rw [hPcEq] at h2; nomatch h2
        | succ pc1 =>
          cases pc1 with
          | zero =>
            dsimp only [listGet?] at hInstr; injection hInstr with hIn; subst hIn
            let ⟨msg, v, th', hMem, hVal, hLe, _, _, _, hCurMono, hThs', hPcs', hRegs', hWf', hPoolEq⟩ :=
              litmusStep_load_props rfl hPc hTh hRegs rfl hWf hStep
            have hM0Eq : getThreadMoCur st' 0 = getThreadMoCur st 0 := getThreadMoCur_set_ne (by intro h; nomatch h) hThs'
            have hM1Eq := getThreadMoCur_set_same hTh hThs'
            refine ⟨hWf', ?_, ?_, ?_, ?_, ?_, ?_⟩
            · intro loc m hm hmv; rw [hPoolEq loc] at hm; exact hZero loc m hm hmv
            · intro hp; rw [getPc_set_ne (by intro h; nomatch h) hPcs'] at hp; rw [hM0Eq]; exact hT0X hp
            · intro m hm h1; rw [hPoolEq locY] at hm; exact hFlagRel m hm h1
            · intro hr; rw [getReg_set_other_reg (by intro h; nomatch h) hRegs hRegs'] at hr
              rw [hM1Eq]
              exact concDenseLt_of_lt_of_le (by rw [← hThEq]; exact hT1X hr) (hCurMono (locX, 0))
            · intro _; rw [getPc_set_eq hPc hPcs']; exact Nat.le_refl 2
            · intro ⟨a, b⟩
              rw [getReg_set_other_reg (by intro h; nomatch h) hRegs hRegs'] at a
              rw [getReg_set_same hRegs hRegs'] at b; injection b with hv; subst hv
              have hX1 := hT1X a; rw [hThEq] at hX1
              have hTs := hZero locX msg hMem hVal
              rw [hTs] at hLe
              exact concDenseLt_not_le hX1 hLe
          | succ _ => dsimp only [listGet?] at hInstr; nomatch hInstr
      | succ _ => dsimp only [progMp, listGet?] at hProg; nomatch hProg

theorem mp_rel_acq_forbidden :
    ∀ s, LitmusReaches (progMp .release .acquire) (initLitmusState 2 2) s →
      ¬ (getReg s 1 0 = some 1 ∧ getReg s 1 1 = some 0) :=
  mp_rel_acq_or_sc_forbidden rfl rfl

theorem mp_sc_forbidden :
    ∀ s, LitmusReaches (progMp .seqCst .seqCst) (initLitmusState 2 2) s →
      ¬ (getReg s 1 0 = some 1 ∧ getReg s 1 1 = some 0) :=
  mp_rel_acq_or_sc_forbidden rfl rfl

/-! ### 5.6 `2+2W+sc` & `2+2W-RMW+sc`: Cyclic MO `(2 <mo 1)` Forbidden -/

@[expose] def prog2Plus2WSc (useRmw : Bool) : List (List LitmusInstr) :=
  [ [.store .seqCst locX 1, if useRmw then .rmwSwap .seqCst locY 2 0 else .store .seqCst locY 2],
    [.store .seqCst locY 1, if useRmw then .rmwSwap .seqCst locX 2 0 else .store .seqCst locX 2] ]

private def Inv2Plus2WSc (s : LitmusState) : Prop :=
  (∀ loc, LocPoolWf s.conc loc) ∧
  (∀ m, m ∈ poolMsgsOf s.conc locX → msgVal m = some 1 →
    ConcDenseLe m.toTs (moViewGet s.conc.sGlobalSc (locX, 0))) ∧
  (∀ m, m ∈ poolMsgsOf s.conc locY → msgVal m = some 1 →
    ConcDenseLe m.toTs (moViewGet s.conc.sGlobalSc (locY, 0))) ∧
  (∀ m, m ∈ poolMsgsOf s.conc locX → msgVal m = some 1 → 1 ≤ getPc s 0) ∧
  (∀ m, m ∈ poolMsgsOf s.conc locY → msgVal m = some 1 → 1 ≤ getPc s 1) ∧
  (∀ m, m ∈ poolMsgsOf s.conc locY → msgVal m = some 2 → 2 ≤ getPc s 0) ∧
  (∀ m, m ∈ poolMsgsOf s.conc locX → msgVal m = some 2 → 2 ≤ getPc s 1) ∧
  (∀ mx2, mx2 ∈ poolMsgsOf s.conc locX → msgVal mx2 = some 2 →
    (∀ mx1, mx1 ∈ poolMsgsOf s.conc locX → msgVal mx1 = some 1 → ConcDenseLt mx1.toTs mx2.toTs) ∨
    (∀ my1 my2, my1 ∈ poolMsgsOf s.conc locY → msgVal my1 = some 1 →
      my2 ∈ poolMsgsOf s.conc locY → msgVal my2 = some 2 → ConcDenseLt my1.toTs my2.toTs))

private theorem two_plus_two_w_sc_core (useRmw : Bool) :
    ∀ s, LitmusReaches (prog2Plus2WSc useRmw) (initLitmusState 2 2) s →
      ¬ ((∃ mx1 mx2, mx1 ∈ poolMsgsOf s.conc locX ∧ mx2 ∈ poolMsgsOf s.conc locX ∧
            msgVal mx1 = some 1 ∧ msgVal mx2 = some 2 ∧ ConcDenseLt mx2.toTs mx1.toTs) ∧
         (∃ my1 my2, my1 ∈ poolMsgsOf s.conc locY ∧ my2 ∈ poolMsgsOf s.conc locY ∧
            msgVal my1 = some 1 ∧ msgVal my2 = some 2 ∧ ConcDenseLt my2.toTs my1.toTs)) := by
  intro s hReach
  have hInv : Inv2Plus2WSc s := litmusReaches_inv Inv2Plus2WSc ?_ ?_ s hReach
  · intro ⟨⟨mx1, mx2, hmx1, hmx2, hvx1, hvx2, hltX⟩, ⟨my1, my2, hmy1, hmy2, hvy1, hvy2, hltY⟩⟩
    cases hInv.2.2.2.2.2.2.2 mx2 hmx2 hvx2 with
    | inl hX => exact concDenseLt_irrefl _ (concDenseLt_trans hltX (hX mx1 hmx1 hvx1))
    | inr hY => exact concDenseLt_irrefl _ (concDenseLt_trans hltY (hY my1 my2 hmy1 hvy1 hmy2 hvy2))
  · refine ⟨initLitmusState_locPoolWf 2 2, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro m hm h1; rw [poolMsgsOf_init] at hm; rw [listMem_singleton_eq hm] at h1; nomatch h1
    · intro m hm h1; rw [poolMsgsOf_init] at hm; rw [listMem_singleton_eq hm] at h1; nomatch h1
    · intro m hm h1; rw [poolMsgsOf_init] at hm; rw [listMem_singleton_eq hm] at h1; nomatch h1
    · intro m hm h1; rw [poolMsgsOf_init] at hm; rw [listMem_singleton_eq hm] at h1; nomatch h1
    · intro m hm h2; rw [poolMsgsOf_init] at hm; rw [listMem_singleton_eq hm] at h2; nomatch h2
    · intro m hm h2; rw [poolMsgsOf_init] at hm; rw [listMem_singleton_eq hm] at h2; nomatch h2
    · intro m hm h2; rw [poolMsgsOf_init] at hm; rw [listMem_singleton_eq hm] at h2; nomatch h2
  · intro st st' tid act ⟨hWf, hX1Sc, hY1Sc, hX1Pc, hY1Pc, hY2Pc, hX2Pc, hOrder⟩ hStep
    let ⟨instrs, pc, th, thRegs, instr, hProg, hPc, hTh, hRegs, hInstr⟩ :=
      litmusStep_active_elim hStep
    have hPcEq := getPc_eq_of_listGet hPc
    cases tid with
    | zero =>
      dsimp only [prog2Plus2WSc, listGet?] at hProg; injection hProg with hI; subst hI
      cases pc with
      | zero =>
        dsimp only [listGet?] at hInstr; injection hInstr with hIn; subst hIn
        let ⟨_, toTs, _, _, _, _, _, _, hGEq, hGMono, _, _, hPcs', _, hWf', hPoolX, hPoolOth⟩ :=
          litmusStep_store_props rfl hPc hTh hRegs rfl hWf hStep
        have hP0' := getPc_set_eq hPc hPcs'
        have hP1' : getPc st' 1 = getPc st 1 := getPc_set_ne (by intro h; nomatch h) hPcs'
        have hPoolY : poolMsgsOf st'.conc locY = poolMsgsOf st.conc locY :=
          hPoolOth locY (by intro h; nomatch h)
        refine ⟨hWf', ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · intro m hm hv1
          rw [hPoolX] at hm
          cases listMem_append_elim hm with
          | inl ho => exact concDenseLe_trans (hX1Sc m ho hv1) (hGMono (locX, 0))
          | inr hn =>
            rw [listMem_singleton_eq hn, hGEq, dec_ite_bool_true_lit (c := AtomicOrdering.beq .seqCst .seqCst) rfl]
            exact denseLe_moViewGet_moViewSet_same _ _ _
        · intro m hm hv1; rw [hPoolY] at hm
          exact concDenseLe_trans (hY1Sc m hm hv1) (hGMono (locY, 0))
        · intro _ _ _; rw [hP0']; exact Nat.le_refl 1
        · intro m hm hv1; rw [hPoolY] at hm; rw [hP1']; exact hY1Pc m hm hv1
        · intro m hm hv2; rw [hPoolY] at hm
          have h2 := hY2Pc m hm hv2; rw [hPcEq] at h2; nomatch h2
        · intro m hm hv2
          rw [hPoolX] at hm
          cases listMem_append_elim hm with
          | inl ho => rw [hP1']; exact hX2Pc m ho hv2
          | inr hn => rw [listMem_singleton_eq hn] at hv2; nomatch hv2
        · intro mx2 hmx2 hvx2
          right
          intro _ my2 _ _ hmy2 hvy2
          rw [hPoolY] at hmy2
          have h2 := hY2Pc my2 hmy2 hvy2; rw [hPcEq] at h2; nomatch h2
      | succ pc1 =>
        cases pc1 with
        | zero =>
          have hStepY2 :
              ∃ toTs : DenseTime,
                ConcDenseLt (moViewGet st.conc.sGlobalSc (locY, 0)) toTs ∧
                ConcMoViewLe st.conc.sGlobalSc st'.conc.sGlobalSc ∧
                st'.pcs = listSet st.pcs 0 2 ∧
                (∀ loc, LocPoolWf st'.conc loc) ∧
                (∃ newMsg, newMsg.toTs = toTs ∧ msgVal newMsg = some 2 ∧
                  poolMsgsOf st'.conc locY = poolMsgsOf st.conc locY ++ [newMsg]) ∧
                poolMsgsOf st'.conc locX = poolMsgsOf st.conc locX := by
            cases useRmw with
            | false =>
              dsimp only [listGet?] at hInstr; injection hInstr with hIn; subst hIn
              let ⟨fromTs, toTs, _, _, _, _, hSc, _, _, hGMono, _, _, hPcs', _, hWf', hPoolY, hPoolOth⟩ :=
                litmusStep_store_props rfl hPc hTh hRegs rfl hWf hStep
              exact ⟨toTs, hSc rfl, hGMono, hPcs', hWf',
                ⟨_, rfl, rfl, hPoolY⟩, hPoolOth locX (by intro h; nomatch h)⟩
            | true =>
              dsimp only [listGet?] at hInstr; injection hInstr with hIn; subst hIn
              let ⟨msg, _, toTs, _, _, _, _, _, _, hSc, _, hGMono, _, _, hPcs', _, hWf', hPoolY, hPoolOth⟩ :=
                litmusStep_rmw_props rfl hPc hTh hRegs rfl hWf hStep
              exact ⟨toTs, (hSc rfl).2.2, hGMono, hPcs', hWf',
                ⟨_, rfl, rfl, hPoolY⟩, hPoolOth locX (by intro h; nomatch h)⟩
          let ⟨toTs, hScY, hGMono, hPcs', hWf', ⟨newMsg, hNewTs, hNewV, hPoolY⟩, hPoolX⟩ := hStepY2
          have hP0' := getPc_set_eq hPc hPcs'
          have hP1' : getPc st' 1 = getPc st 1 := getPc_set_ne (by intro h; nomatch h) hPcs'
          refine ⟨hWf', ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
          · intro m hm hv1; rw [hPoolX] at hm; exact concDenseLe_trans (hX1Sc m hm hv1) (hGMono (locX, 0))
          · intro m hm hv1
            rw [hPoolY] at hm
            cases listMem_append_elim hm with
            | inl ho => exact concDenseLe_trans (hY1Sc m ho hv1) (hGMono (locY, 0))
            | inr hn => rw [listMem_singleton_eq hn, hNewV] at hv1; nomatch hv1
          · intro _ _ _; rw [hP0']; exact Nat.le_succ 1
          · intro m hm hv1
            rw [hPoolY] at hm
            cases listMem_append_elim hm with
            | inl ho => rw [hP1']; exact hY1Pc m ho hv1
            | inr hn => rw [listMem_singleton_eq hn, hNewV] at hv1; nomatch hv1
          · intro _ _ _; rw [hP0']; exact Nat.le_refl 2
          · intro m hm hv2; rw [hPoolX] at hm; rw [hP1']; exact hX2Pc m hm hv2
          · intro mx2 hmx2 hvx2
            rw [hPoolX] at hmx2
            cases hOrder mx2 hmx2 hvx2 with
            | inl hX =>
              left; intro mx1 hmx1 hvx1; rw [hPoolX] at hmx1; exact hX mx1 hmx1 hvx1
            | inr hY =>
              right
              intro my1 my2 hmy1 hvy1 hmy2 hvy2
              rw [hPoolY] at hmy1 hmy2
              have hmy1Old : my1 ∈ poolMsgsOf st.conc locY := by
                cases listMem_append_elim hmy1 with
                | inl ho => exact ho
                | inr hn => rw [listMem_singleton_eq hn, hNewV] at hvy1; nomatch hvy1
              cases listMem_append_elim hmy2 with
              | inl ho => exact hY my1 my2 hmy1Old hvy1 ho hvy2
              | inr hn =>
                rw [listMem_singleton_eq hn, hNewTs]
                exact concDenseLt_of_le_of_lt (hY1Sc my1 hmy1Old hvy1) hScY
        | succ _ => dsimp only [listGet?] at hInstr; nomatch hInstr
    | succ t1 =>
      cases t1 with
      | zero =>
        dsimp only [prog2Plus2WSc, listGet?] at hProg; injection hProg with hI; subst hI
        cases pc with
        | zero =>
          dsimp only [listGet?] at hInstr; injection hInstr with hIn; subst hIn
          let ⟨_, toTs, _, _, _, _, _, _, hGEq, hGMono, _, _, hPcs', _, hWf', hPoolY, hPoolOth⟩ :=
            litmusStep_store_props rfl hPc hTh hRegs rfl hWf hStep
          have hP0' : getPc st' 0 = getPc st 0 := getPc_set_ne (by intro h; nomatch h) hPcs'
          have hP1' := getPc_set_eq hPc hPcs'
          have hPoolX : poolMsgsOf st'.conc locX = poolMsgsOf st.conc locX :=
            hPoolOth locX (by intro h; nomatch h)
          refine ⟨hWf', ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
          · intro m hm hv1; rw [hPoolX] at hm
            exact concDenseLe_trans (hX1Sc m hm hv1) (hGMono (locX, 0))
          · intro m hm hv1
            rw [hPoolY] at hm
            cases listMem_append_elim hm with
            | inl ho => exact concDenseLe_trans (hY1Sc m ho hv1) (hGMono (locY, 0))
            | inr hn =>
              rw [listMem_singleton_eq hn, hGEq, dec_ite_bool_true_lit (c := AtomicOrdering.beq .seqCst .seqCst) rfl]
              exact denseLe_moViewGet_moViewSet_same _ _ _
          · intro m hm hv1; rw [hPoolX] at hm; rw [hP0']; exact hX1Pc m hm hv1
          · intro _ _ _; rw [hP1']; exact Nat.le_refl 1
          · intro m hm hv2
            rw [hPoolY] at hm
            cases listMem_append_elim hm with
            | inl ho => rw [hP0']; exact hY2Pc m ho hv2
            | inr hn => rw [listMem_singleton_eq hn] at hv2; nomatch hv2
          · intro m hm hv2; rw [hPoolX] at hm
            have h2 := hX2Pc m hm hv2; rw [hPcEq] at h2; nomatch h2
          · intro mx2 hmx2 hvx2; rw [hPoolX] at hmx2
            have h2 := hX2Pc mx2 hmx2 hvx2; rw [hPcEq] at h2; nomatch h2
        | succ pc1 =>
          cases pc1 with
          | zero =>
            have hStepX2 :
                ∃ toTs : DenseTime,
                  ConcDenseLt (moViewGet st.conc.sGlobalSc (locX, 0)) toTs ∧
                  ConcMoViewLe st.conc.sGlobalSc st'.conc.sGlobalSc ∧
                  st'.pcs = listSet st.pcs 1 2 ∧
                  (∀ loc, LocPoolWf st'.conc loc) ∧
                  (∃ newMsg, newMsg.toTs = toTs ∧ msgVal newMsg = some 2 ∧
                    poolMsgsOf st'.conc locX = poolMsgsOf st.conc locX ++ [newMsg]) ∧
                  poolMsgsOf st'.conc locY = poolMsgsOf st.conc locY := by
              cases useRmw with
              | false =>
                dsimp only [listGet?] at hInstr; injection hInstr with hIn; subst hIn
                let ⟨fromTs, toTs, _, _, _, _, hSc, _, _, hGMono, _, _, hPcs', _, hWf', hPoolX, hPoolOth⟩ :=
                  litmusStep_store_props rfl hPc hTh hRegs rfl hWf hStep
                exact ⟨toTs, hSc rfl, hGMono, hPcs', hWf',
                  ⟨_, rfl, rfl, hPoolX⟩, hPoolOth locY (by intro h; nomatch h)⟩
              | true =>
                dsimp only [listGet?] at hInstr; injection hInstr with hIn; subst hIn
                let ⟨msg, _, toTs, _, _, _, _, _, _, hSc, _, hGMono, _, _, hPcs', _, hWf', hPoolX, hPoolOth⟩ :=
                  litmusStep_rmw_props rfl hPc hTh hRegs rfl hWf hStep
                exact ⟨toTs, (hSc rfl).2.2, hGMono, hPcs', hWf',
                  ⟨_, rfl, rfl, hPoolX⟩, hPoolOth locY (by intro h; nomatch h)⟩
            let ⟨toTs, hScX, hGMono, hPcs', hWf', ⟨newMsg, hNewTs, hNewV, hPoolX⟩, hPoolY⟩ := hStepX2
            have hP0' : getPc st' 0 = getPc st 0 := getPc_set_ne (by intro h; nomatch h) hPcs'
            have hP1' := getPc_set_eq hPc hPcs'
            refine ⟨hWf', ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
            · intro m hm hv1
              rw [hPoolX] at hm
              cases listMem_append_elim hm with
              | inl ho => exact concDenseLe_trans (hX1Sc m ho hv1) (hGMono (locX, 0))
              | inr hn => rw [listMem_singleton_eq hn, hNewV] at hv1; nomatch hv1
            · intro m hm hv1; rw [hPoolY] at hm; exact concDenseLe_trans (hY1Sc m hm hv1) (hGMono (locY, 0))
            · intro m hm hv1
              rw [hPoolX] at hm
              cases listMem_append_elim hm with
              | inl ho => rw [hP0']; exact hX1Pc m ho hv1
              | inr hn => rw [listMem_singleton_eq hn, hNewV] at hv1; nomatch hv1
            · intro _ _ _; rw [hP1']; exact Nat.le_succ 1
            · intro m hm hv2; rw [hPoolY] at hm; rw [hP0']; exact hY2Pc m hm hv2
            · intro _ _ _; rw [hP1']; exact Nat.le_refl 2
            · intro mx2 hmx2 hvx2
              rw [hPoolX] at hmx2
              cases listMem_append_elim hmx2 with
              | inl ho =>
                have h2 := hX2Pc mx2 ho hvx2; rw [hPcEq] at h2; cases h2 with | step h => nomatch h
              | inr hn =>
                rw [listMem_singleton_eq hn, hNewTs]
                left
                intro mx1 hmx1 hvx1
                rw [hPoolX] at hmx1
                cases listMem_append_elim hmx1 with
                | inl ho => exact concDenseLt_of_le_of_lt (hX1Sc mx1 ho hvx1) hScX
                | inr hn1 => rw [listMem_singleton_eq hn1, hNewV] at hvx1; nomatch hvx1
          | succ _ => dsimp only [listGet?] at hInstr; nomatch hInstr
      | succ _ => dsimp only [prog2Plus2WSc, listGet?] at hProg; nomatch hProg

theorem two_plus_two_w_sc_forbidden :
    ∀ s, LitmusReaches (prog2Plus2WSc false) (initLitmusState 2 2) s →
      ¬ ((∃ mx1 mx2, mx1 ∈ poolMsgsOf s.conc locX ∧ mx2 ∈ poolMsgsOf s.conc locX ∧
            msgVal mx1 = some 1 ∧ msgVal mx2 = some 2 ∧ ConcDenseLt mx2.toTs mx1.toTs) ∧
         (∃ my1 my2, my1 ∈ poolMsgsOf s.conc locY ∧ my2 ∈ poolMsgsOf s.conc locY ∧
            msgVal my1 = some 1 ∧ msgVal my2 = some 2 ∧ ConcDenseLt my2.toTs my1.toTs)) :=
  two_plus_two_w_sc_core false

theorem two_plus_two_w_rmw_sc_forbidden :
    ∀ s, LitmusReaches (prog2Plus2WSc true) (initLitmusState 2 2) s →
      ¬ ((∃ mx1 mx2, mx1 ∈ poolMsgsOf s.conc locX ∧ mx2 ∈ poolMsgsOf s.conc locX ∧
            msgVal mx1 = some 1 ∧ msgVal mx2 = some 2 ∧ ConcDenseLt mx2.toTs mx1.toTs) ∧
         (∃ my1 my2, my1 ∈ poolMsgsOf s.conc locY ∧ my2 ∈ poolMsgsOf s.conc locY ∧
            msgVal my1 = some 1 ∧ msgVal my2 = some 2 ∧ ConcDenseLt my2.toTs my1.toTs)) :=
  two_plus_two_w_sc_core true

/-! ### 5.7 `WRC`: `WRC+rel+acq` and `WRC+sc` `(1, 1, 0)` Forbidden -/

@[expose] def progWrc (ordW ordR : AtomicOrdering) : List (List LitmusInstr) :=
  [ [.store .relaxed locX 1],
    [.load ordR locX 0, .store ordW locY 1],
    [.load ordR locY 0, .load .relaxed locX 1] ]

private def InvWrc (s : LitmusState) : Prop :=
  (∀ loc, LocPoolWf s.conc loc) ∧
  (∀ loc m, m ∈ poolMsgsOf s.conc loc → msgVal m = some 0 → m.toTs = tInit) ∧
  (∀ loc m, m ∈ poolMsgsOf s.conc loc → msgVal m = some 1 → ConcDenseLt tInit m.toTs) ∧
  (getReg s 1 0 = some 1 → ConcDenseLt tInit (moViewGet (getThreadMoCur s 1) (locX, 0))) ∧
  (∀ m, m ∈ poolMsgsOf s.conc locY → msgVal m = some 1 → 2 ≤ getPc s 1) ∧
  (getReg s 2 0 = some 1 → 2 ≤ getPc s 1) ∧
  (getReg s 1 0 = some 1 → ∀ m, m ∈ poolMsgsOf s.conc locY → msgVal m = some 1 →
    ConcDenseLt tInit (moViewGet m.relMoView (locX, 0))) ∧
  (getReg s 1 0 = some 1 → getReg s 2 0 = some 1 →
    ConcDenseLt tInit (moViewGet (getThreadMoCur s 2) (locX, 0))) ∧
  (getReg s 2 1 = some 0 → 2 ≤ getPc s 2) ∧
  ¬ (getReg s 1 0 = some 1 ∧ getReg s 2 0 = some 1 ∧ getReg s 2 1 = some 0)

theorem wrc_rel_acq_or_sc_forbidden {ordW ordR : AtomicOrdering}
    (hRelW : (AtomicOrdering.beq ordW .release || AtomicOrdering.beq ordW .seqCst) = true)
    (hAcqR : (AtomicOrdering.beq ordR .acquire || AtomicOrdering.beq ordR .seqCst) = true) :
    ∀ s, LitmusReaches (progWrc ordW ordR) (initLitmusState 3 2) s →
      ¬ (getReg s 1 0 = some 1 ∧ getReg s 2 0 = some 1 ∧ getReg s 2 1 = some 0) := by
  intro s hReach
  have hInv : InvWrc s := litmusReaches_inv InvWrc ?_ ?_ s hReach
  · exact hInv.2.2.2.2.2.2.2.2.2
  · refine ⟨initLitmusState_locPoolWf 3 2, ?_, ?_,
      (fun h => by nomatch h), ?_, (fun h => by nomatch h),
      (fun h => by nomatch h), (fun h => by nomatch h),
      (fun h => by nomatch h), (fun ⟨h, _⟩ => by nomatch h)⟩
    · intro loc m hm _; rw [poolMsgsOf_init] at hm; rw [listMem_singleton_eq hm]; rfl
    · intro loc m hm h1; rw [poolMsgsOf_init] at hm; rw [listMem_singleton_eq hm] at h1; nomatch h1
    · intro m hm h1; rw [poolMsgsOf_init] at hm; rw [listMem_singleton_eq hm] at h1; nomatch h1
  · intro st st' tid act ⟨hWf, hZero, hOne, hT1X, hY1Pc, hR20Pc, hYRel, hT2X, hT2Pc, hNoW⟩ hStep
    let ⟨instrs, pc, th, thRegs, instr, hProg, hPc, hTh, hRegs, hInstr⟩ :=
      litmusStep_active_elim hStep
    have hPcEq := getPc_eq_of_listGet hPc
    have hThEq := getThreadMoCur_eq_of_listGet hTh
    cases tid with
    | zero =>
      dsimp only [progWrc, listGet?] at hProg; injection hProg with hI; subst hI
      cases pc with
      | zero =>
        dsimp only [listGet?] at hInstr; injection hInstr with hIn; subst hIn
        let ⟨_, toTs, _, _, hInitGt, _, _, _, _, _, _, hThs', hPcs', hRegs', hWf', hPoolX, hPoolOth⟩ :=
          litmusStep_store_props rfl hPc hTh hRegs rfl hWf hStep
        have hM1Eq : getThreadMoCur st' 1 = getThreadMoCur st 1 := getThreadMoCur_set_ne (by intro h; nomatch h) hThs'
        have hM2Eq : getThreadMoCur st' 2 = getThreadMoCur st 2 := getThreadMoCur_set_ne (by intro h; nomatch h) hThs'
        have hPoolY : poolMsgsOf st'.conc locY = poolMsgsOf st.conc locY :=
          hPoolOth locY (by intro h; nomatch h)
        refine ⟨hWf', ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · intro loc m hm hmv
          cases Nat.decEq loc locX with
          | isTrue heq =>
            subst heq; rw [hPoolX] at hm
            cases listMem_append_elim hm with
            | inl ho => exact hZero locX m ho hmv
            | inr hn => rw [listMem_singleton_eq hn] at hmv; nomatch hmv
          | isFalse hne => rw [hPoolOth loc hne] at hm; exact hZero loc m hm hmv
        · intro loc m hm hmv
          cases Nat.decEq loc locX with
          | isTrue heq =>
            subst heq; rw [hPoolX] at hm
            cases listMem_append_elim hm with
            | inl ho => exact hOne locX m ho hmv
            | inr hn => rw [listMem_singleton_eq hn]; exact hInitGt
          | isFalse hne => rw [hPoolOth loc hne] at hm; exact hOne loc m hm hmv
        · intro hr; rw [getReg_same_regs hRegs'] at hr; rw [hM1Eq]; exact hT1X hr
        · intro m hm h1; rw [hPoolY] at hm
          rw [getPc_set_ne (by intro h; nomatch h) hPcs']; exact hY1Pc m hm h1
        · intro hr; rw [getReg_same_regs hRegs'] at hr
          rw [getPc_set_ne (by intro h; nomatch h) hPcs']; exact hR20Pc hr
        · intro hr m hm h1; rw [getReg_same_regs hRegs'] at hr; rw [hPoolY] at hm; exact hYRel hr m hm h1
        · intro h1 h2; rw [getReg_same_regs hRegs'] at h1 h2; rw [hM2Eq]; exact hT2X h1 h2
        · intro hr; rw [getReg_same_regs hRegs'] at hr
          rw [getPc_set_ne (by intro h; nomatch h) hPcs']; exact hT2Pc hr
        · intro ⟨a, b, c⟩; rw [getReg_same_regs hRegs'] at a b c; exact hNoW ⟨a, b, c⟩
      | succ _ => dsimp only [listGet?] at hInstr; nomatch hInstr
    | succ t1 =>
      cases t1 with
      | zero =>
        dsimp only [progWrc, listGet?] at hProg; injection hProg with hI; subst hI
        cases pc with
        | zero =>
          dsimp only [listGet?] at hInstr; injection hInstr with hIn; subst hIn
          let ⟨msg, v, th', hMem, hVal, _, _, hUpd, _, _, hThs', hPcs', hRegs', hWf', hPoolEq⟩ :=
            litmusStep_load_props rfl hPc hTh hRegs rfl hWf hStep
          have hM1Eq := getThreadMoCur_set_same hTh hThs'
          refine ⟨hWf', ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
          · intro loc m hm hmv; rw [hPoolEq loc] at hm; exact hZero loc m hm hmv
          · intro loc m hm hmv; rw [hPoolEq loc] at hm; exact hOne loc m hm hmv
          · intro hr
            rw [getReg_set_same hRegs hRegs'] at hr; injection hr with hv; subst hv
            have hMsgGt := hOne locX msg hMem hVal
            have hCur : th'.moCur = moViewJoin (moViewSet th.moCur (locX, 0) msg.toTs) msg.relMoView := by
              have h1 := congrArg Prod.fst hUpd
              dsimp only [applyLoadViewUpdate] at h1
              rw [dec_ite_bool_true_lit hAcqR] at h1
              rw [h1]
            rw [hM1Eq, hCur]
            exact concDenseLt_of_lt_of_le hMsgGt
              (concDenseLe_trans (denseLe_moViewGet_moViewSet_same _ _ _)
                (concMoViewLe_join_left _ _ (locX, 0)))
          · intro m hm h1; rw [hPoolEq locY] at hm
            have h2 := hY1Pc m hm h1; rw [hPcEq] at h2; nomatch h2
          · intro hr; rw [getReg_set_other_tid (by intro h; nomatch h) hRegs'] at hr
            have h2 := hR20Pc hr; rw [hPcEq] at h2; nomatch h2
          · intro _ m hm h1; rw [hPoolEq locY] at hm
            have h2 := hY1Pc m hm h1; rw [hPcEq] at h2; nomatch h2
          · intro _ h2
            rw [getReg_set_other_tid (by intro h; nomatch h) hRegs'] at h2
            have hp := hR20Pc h2; rw [hPcEq] at hp; nomatch hp
          · intro hr; rw [getReg_set_other_tid (by intro h; nomatch h) hRegs'] at hr
            rw [getPc_set_ne (by intro h; nomatch h) hPcs']; exact hT2Pc hr
          · intro ⟨_, b, _⟩
            rw [getReg_set_other_tid (by intro h; nomatch h) hRegs'] at b
            have hp := hR20Pc b; rw [hPcEq] at hp; nomatch hp
        | succ pc1 =>
          cases pc1 with
          | zero =>
            dsimp only [listGet?] at hInstr; injection hInstr with hIn; subst hIn
            let ⟨fromTs, toTs, th', _, hInitGt, _, _, _, _, _, hCurMono, hThs', hPcs', hRegs', hWf', hPoolY, hPoolOth⟩ :=
              litmusStep_store_props rfl hPc hTh hRegs rfl hWf hStep
            have hM1Eq := getThreadMoCur_set_same hTh hThs'
            have hM2Eq : getThreadMoCur st' 2 = getThreadMoCur st 2 := getThreadMoCur_set_ne (by intro h; nomatch h) hThs'
            refine ⟨hWf', ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
            · intro loc m hm hmv
              cases Nat.decEq loc locY with
              | isTrue heq =>
                subst heq; rw [hPoolY] at hm
                cases listMem_append_elim hm with
                | inl ho => exact hZero locY m ho hmv
                | inr hn => rw [listMem_singleton_eq hn] at hmv; nomatch hmv
              | isFalse hne => rw [hPoolOth loc hne] at hm; exact hZero loc m hm hmv
            · intro loc m hm hmv
              cases Nat.decEq loc locY with
              | isTrue heq =>
                subst heq; rw [hPoolY] at hm
                cases listMem_append_elim hm with
                | inl ho => exact hOne locY m ho hmv
                | inr hn => rw [listMem_singleton_eq hn]; exact hInitGt
              | isFalse hne => rw [hPoolOth loc hne] at hm; exact hOne loc m hm hmv
            · intro hr; rw [getReg_same_regs hRegs'] at hr
              rw [hM1Eq]; exact concDenseLt_of_lt_of_le (by rw [← hThEq]; exact hT1X hr) (hCurMono (locX, 0))
            · intro _ _ _; rw [getPc_set_eq hPc hPcs']; exact Nat.le_refl 2
            · intro _; rw [getPc_set_eq hPc hPcs']; exact Nat.le_refl 2
            · intro hr m hm h1
              rw [getReg_same_regs hRegs'] at hr
              rw [hPoolY] at hm
              cases listMem_append_elim hm with
              | inl ho => exact hYRel hr m ho h1
              | inr hn =>
                rw [listMem_singleton_eq hn]
                dsimp only [storeCommittedMsg]
                rw [dec_ite_bool_true_lit hRelW]
                exact concDenseLt_of_lt_of_le (by rw [← hThEq]; exact hT1X hr)
                  (denseLe_moViewGet_moViewSet_mono _ _ _ _)
            · intro h1 h2; rw [getReg_same_regs hRegs'] at h1 h2; rw [hM2Eq]; exact hT2X h1 h2
            · intro hr; rw [getReg_same_regs hRegs'] at hr
              rw [getPc_set_ne (by intro h; nomatch h) hPcs']; exact hT2Pc hr
            · intro ⟨a, b, c⟩; rw [getReg_same_regs hRegs'] at a b c; exact hNoW ⟨a, b, c⟩
          | succ _ => dsimp only [listGet?] at hInstr; nomatch hInstr
      | succ t2 =>
        cases t2 with
        | zero =>
          dsimp only [progWrc, listGet?] at hProg; injection hProg with hI; subst hI
          cases pc with
          | zero =>
            dsimp only [listGet?] at hInstr; injection hInstr with hIn; subst hIn
            let ⟨msg, v, th', hMem, hVal, _, _, hUpd, _, _, hThs', hPcs', hRegs', hWf', hPoolEq⟩ :=
              litmusStep_load_props rfl hPc hTh hRegs rfl hWf hStep
            have hM1Eq : getThreadMoCur st' 1 = getThreadMoCur st 1 := getThreadMoCur_set_ne (by intro h; nomatch h) hThs'
            have hM2Eq := getThreadMoCur_set_same hTh hThs'
            refine ⟨hWf', ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
            · intro loc m hm hmv; rw [hPoolEq loc] at hm; exact hZero loc m hm hmv
            · intro loc m hm hmv; rw [hPoolEq loc] at hm; exact hOne loc m hm hmv
            · intro hr; rw [getReg_set_other_tid (by intro h; nomatch h) hRegs'] at hr
              rw [hM1Eq]; exact hT1X hr
            · intro m hm h1; rw [hPoolEq locY] at hm
              rw [getPc_set_ne (by intro h; nomatch h) hPcs']; exact hY1Pc m hm h1
            · intro hr
              rw [getReg_set_same hRegs hRegs'] at hr; injection hr with hv; subst hv
              rw [getPc_set_ne (by intro h; nomatch h) hPcs']; exact hY1Pc msg hMem hVal
            · intro hr m hm h1
              rw [getReg_set_other_tid (by intro h; nomatch h) hRegs'] at hr
              rw [hPoolEq locY] at hm; exact hYRel hr m hm h1
            · intro h1 h2
              rw [getReg_set_other_tid (by intro h; nomatch h) hRegs'] at h1
              rw [getReg_set_same hRegs hRegs'] at h2; injection h2 with hv; subst hv
              have hRelX := hYRel h1 msg hMem hVal
              have hCur : th'.moCur = moViewJoin (moViewSet th.moCur (locY, 0) msg.toTs) msg.relMoView := by
                have h1' := congrArg Prod.fst hUpd
                dsimp only [applyLoadViewUpdate] at h1'
                rw [dec_ite_bool_true_lit hAcqR] at h1'
                rw [h1']
              rw [hM2Eq, hCur]
              exact concDenseLt_of_lt_of_le hRelX (concMoViewLe_join_right _ _ (locX, 0))
            · intro hr; rw [getReg_set_other_reg (by intro h; nomatch h) hRegs hRegs'] at hr
              have h2 := hT2Pc hr; rw [hPcEq] at h2; nomatch h2
            · intro ⟨_, _, c⟩
              rw [getReg_set_other_reg (by intro h; nomatch h) hRegs hRegs'] at c
              have h2 := hT2Pc c; rw [hPcEq] at h2; nomatch h2
          | succ pc1 =>
            cases pc1 with
            | zero =>
              dsimp only [listGet?] at hInstr; injection hInstr with hIn; subst hIn
              let ⟨msg, v, th', hMem, hVal, hLe, _, _, _, hCurMono, hThs', hPcs', hRegs', hWf', hPoolEq⟩ :=
                litmusStep_load_props rfl hPc hTh hRegs rfl hWf hStep
              have hM1Eq : getThreadMoCur st' 1 = getThreadMoCur st 1 := getThreadMoCur_set_ne (by intro h; nomatch h) hThs'
              have hM2Eq := getThreadMoCur_set_same hTh hThs'
              refine ⟨hWf', ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
              · intro loc m hm hmv; rw [hPoolEq loc] at hm; exact hZero loc m hm hmv
              · intro loc m hm hmv; rw [hPoolEq loc] at hm; exact hOne loc m hm hmv
              · intro hr; rw [getReg_set_other_tid (by intro h; nomatch h) hRegs'] at hr
                rw [hM1Eq]; exact hT1X hr
              · intro m hm h1; rw [hPoolEq locY] at hm
                rw [getPc_set_ne (by intro h; nomatch h) hPcs']; exact hY1Pc m hm h1
              · intro hr; rw [getReg_set_other_reg (by intro h; nomatch h) hRegs hRegs'] at hr
                rw [getPc_set_ne (by intro h; nomatch h) hPcs']; exact hR20Pc hr
              · intro hr m hm h1
                rw [getReg_set_other_tid (by intro h; nomatch h) hRegs'] at hr
                rw [hPoolEq locY] at hm; exact hYRel hr m hm h1
              · intro h1 h2
                rw [getReg_set_other_tid (by intro h; nomatch h) hRegs'] at h1
                rw [getReg_set_other_reg (by intro h; nomatch h) hRegs hRegs'] at h2
                rw [hM2Eq]
                exact concDenseLt_of_lt_of_le (by rw [← hThEq]; exact hT2X h1 h2) (hCurMono (locX, 0))
              · intro _; rw [getPc_set_eq hPc hPcs']; exact Nat.le_refl 2
              · intro ⟨a, b, c⟩
                rw [getReg_set_other_tid (by intro h; nomatch h) hRegs'] at a
                rw [getReg_set_other_reg (by intro h; nomatch h) hRegs hRegs'] at b
                rw [getReg_set_same hRegs hRegs'] at c; injection c with hv; subst hv
                have hX2 := hT2X a b; rw [hThEq] at hX2
                have hTs := hZero locX msg hMem hVal
                rw [hTs] at hLe
                exact concDenseLt_not_le hX2 hLe
            | succ _ => dsimp only [listGet?] at hInstr; nomatch hInstr
        | succ _ => dsimp only [progWrc, listGet?] at hProg; nomatch hProg

theorem wrc_rel_acq_forbidden :
    ∀ s, LitmusReaches (progWrc .release .acquire) (initLitmusState 3 2) s →
      ¬ (getReg s 1 0 = some 1 ∧ getReg s 2 0 = some 1 ∧ getReg s 2 1 = some 0) :=
  wrc_rel_acq_or_sc_forbidden rfl rfl

theorem wrc_sc_forbidden :
    ∀ s, LitmusReaches (progWrc .seqCst .seqCst) (initLitmusState 3 2) s →
      ¬ (getReg s 1 0 = some 1 ∧ getReg s 2 0 = some 1 ∧ getReg s 2 1 = some 0) :=
  wrc_rel_acq_or_sc_forbidden rfl rfl

/-! ### 5.8 `LB+rlx`: Out-of-Thin-Air `(1, 1)` Forbidden -/

@[expose] def progLbRlx : List (List LitmusInstr) :=
  [ [.load .relaxed locX 0, .store .relaxed locY 1],
    [.load .relaxed locY 0, .store .relaxed locX 1] ]

private def InvLbRlx (s : LitmusState) : Prop :=
  (∀ loc, LocPoolWf s.conc loc) ∧
  (∀ m, m ∈ poolMsgsOf s.conc locY → msgVal m = some 1 → 2 ≤ getPc s 0) ∧
  (∀ m, m ∈ poolMsgsOf s.conc locX → msgVal m = some 1 → 2 ≤ getPc s 1) ∧
  (getReg s 0 0 = some 1 → 2 ≤ getPc s 1) ∧
  (getReg s 1 0 = some 1 → 2 ≤ getPc s 0) ∧
  ¬ (getReg s 0 0 = some 1 ∧ getReg s 1 0 = some 1)

theorem lb_rlx_forbidden :
    ∀ s, LitmusReaches progLbRlx (initLitmusState 2 2) s →
      ¬ (getReg s 0 0 = some 1 ∧ getReg s 1 0 = some 1) := by
  intro s hReach
  have hInv : InvLbRlx s := litmusReaches_inv InvLbRlx ?_ ?_ s hReach
  · exact hInv.2.2.2.2.2
  · refine ⟨initLitmusState_locPoolWf 2 2, ?_, ?_,
      (fun h => by nomatch h), (fun h => by nomatch h),
      (fun ⟨h, _⟩ => by nomatch h)⟩
    · intro m hm h1; rw [poolMsgsOf_init] at hm; rw [listMem_singleton_eq hm] at h1; nomatch h1
    · intro m hm h1; rw [poolMsgsOf_init] at hm; rw [listMem_singleton_eq hm] at h1; nomatch h1
  · intro st st' tid act ⟨hWf, hYPc, hXPc, hR0Pc, hR1Pc, hNoBoth⟩ hStep
    let ⟨instrs, pc, th, thRegs, instr, hProg, hPc, hTh, hRegs, hInstr⟩ :=
      litmusStep_active_elim hStep
    have hPcEq := getPc_eq_of_listGet hPc
    cases tid with
    | zero =>
      dsimp only [progLbRlx, listGet?] at hProg; injection hProg with hI; subst hI
      cases pc with
      | zero =>
        dsimp only [listGet?] at hInstr; injection hInstr with hIn; subst hIn
        let ⟨msg, v, _, hMem, hVal, _, _, _, _, _, _, hPcs', hRegs', hWf', hPoolEq⟩ :=
          litmusStep_load_props rfl hPc hTh hRegs rfl hWf hStep
        have hP1' : getPc st' 1 = getPc st 1 := getPc_set_ne (by intro h; nomatch h) hPcs'
        refine ⟨hWf', ?_, ?_, ?_, ?_, ?_⟩
        · intro m hm h1; rw [hPoolEq locY] at hm
          have h2 := hYPc m hm h1; rw [hPcEq] at h2; nomatch h2
        · intro m hm h1; rw [hPoolEq locX] at hm; rw [hP1']; exact hXPc m hm h1
        · intro hr
          rw [getReg_set_same hRegs hRegs'] at hr; injection hr with hv; subst hv
          rw [hP1']; exact hXPc msg hMem hVal
        · intro hr
          rw [getReg_set_other_tid (by intro h; nomatch h) hRegs'] at hr
          have h2 := hR1Pc hr; rw [hPcEq] at h2; nomatch h2
        · intro ⟨_, h1⟩
          rw [getReg_set_other_tid (by intro h; nomatch h) hRegs'] at h1
          have h2 := hR1Pc h1; rw [hPcEq] at h2; nomatch h2
      | succ pc1 =>
        cases pc1 with
        | zero =>
          dsimp only [listGet?] at hInstr; injection hInstr with hIn; subst hIn
          let ⟨_, _, _, _, _, _, _, _, _, _, _, _, hPcs', hRegs', hWf', hPoolY, hPoolOth⟩ :=
            litmusStep_store_props rfl hPc hTh hRegs rfl hWf hStep
          have hP0' := getPc_set_eq hPc hPcs'
          have hP1' : getPc st' 1 = getPc st 1 := getPc_set_ne (by intro h; nomatch h) hPcs'
          have hPoolX : poolMsgsOf st'.conc locX = poolMsgsOf st.conc locX :=
            hPoolOth locX (by intro h; nomatch h)
          refine ⟨hWf', ?_, ?_, ?_, ?_, ?_⟩
          · intro _ _ _; rw [hP0']; exact Nat.le_refl 2
          · intro m hm h1; rw [hPoolX] at hm; rw [hP1']; exact hXPc m hm h1
          · intro hr; rw [getReg_same_regs hRegs'] at hr; rw [hP1']; exact hR0Pc hr
          · intro _; rw [hP0']; exact Nat.le_refl 2
          · intro ⟨a, b⟩; rw [getReg_same_regs hRegs'] at a b; exact hNoBoth ⟨a, b⟩
        | succ _ => dsimp only [listGet?] at hInstr; nomatch hInstr
    | succ t1 =>
      cases t1 with
      | zero =>
        dsimp only [progLbRlx, listGet?] at hProg; injection hProg with hI; subst hI
        cases pc with
        | zero =>
          dsimp only [listGet?] at hInstr; injection hInstr with hIn; subst hIn
          let ⟨msg, v, _, hMem, hVal, _, _, _, _, _, _, hPcs', hRegs', hWf', hPoolEq⟩ :=
            litmusStep_load_props rfl hPc hTh hRegs rfl hWf hStep
          have hP0' : getPc st' 0 = getPc st 0 := getPc_set_ne (by intro h; nomatch h) hPcs'
          refine ⟨hWf', ?_, ?_, ?_, ?_, ?_⟩
          · intro m hm h1; rw [hPoolEq locY] at hm; rw [hP0']; exact hYPc m hm h1
          · intro m hm h1; rw [hPoolEq locX] at hm
            have h2 := hXPc m hm h1; rw [hPcEq] at h2; nomatch h2
          · intro hr
            rw [getReg_set_other_tid (by intro h; nomatch h) hRegs'] at hr
            have h2 := hR0Pc hr; rw [hPcEq] at h2; nomatch h2
          · intro hr
            rw [getReg_set_same hRegs hRegs'] at hr; injection hr with hv; subst hv
            rw [hP0']; exact hYPc msg hMem hVal
          · intro ⟨h0, _⟩
            rw [getReg_set_other_tid (by intro h; nomatch h) hRegs'] at h0
            have h2 := hR0Pc h0; rw [hPcEq] at h2; nomatch h2
        | succ pc1 =>
          cases pc1 with
          | zero =>
            dsimp only [listGet?] at hInstr; injection hInstr with hIn; subst hIn
            let ⟨_, _, _, _, _, _, _, _, _, _, _, _, hPcs', hRegs', hWf', hPoolX, hPoolOth⟩ :=
              litmusStep_store_props rfl hPc hTh hRegs rfl hWf hStep
            have hP0' : getPc st' 0 = getPc st 0 := getPc_set_ne (by intro h; nomatch h) hPcs'
            have hP1' := getPc_set_eq hPc hPcs'
            have hPoolY : poolMsgsOf st'.conc locY = poolMsgsOf st.conc locY :=
              hPoolOth locY (by intro h; nomatch h)
            refine ⟨hWf', ?_, ?_, ?_, ?_, ?_⟩
            · intro m hm h1; rw [hPoolY] at hm; rw [hP0']; exact hYPc m hm h1
            · intro _ _ _; rw [hP1']; exact Nat.le_refl 2
            · intro _; rw [hP1']; exact Nat.le_refl 2
            · intro hr; rw [getReg_same_regs hRegs'] at hr; rw [hP0']; exact hR1Pc hr
            · intro ⟨a, b⟩; rw [getReg_same_regs hRegs'] at a b; exact hNoBoth ⟨a, b⟩
          | succ _ => dsimp only [listGet?] at hInstr; nomatch hInstr
      | succ _ => dsimp only [progLbRlx, listGet?] at hProg; nomatch hProg

/-! ## 6. Fail-Closed `SeqCst` Gate Canaries (`scGate`) -/

/-- `MP+sc_data+rlx_flag` (`x = y = 0`):
- `T0`: `W_sc(x, 1); W_rlx(y, 1)`
- `T1`: `r0 = R_rlx(y); r1 = R_sc(x)`

RC11 allows `(r0 = 1, r1 = 0)`: the `Relaxed` `rf` edge on `y` creates no `hb`
or `psc` edge from `W_sc(x)` to `R_sc(x)`
(`Rc11DeclarativeCanaries.mp_sc_data_rlx_flag_allows_weak_drf`). `Op-SC2'`
orders `SeqCst` accesses
by execution, and `r0 = 1` forces `W_sc(x)` to execute before `R_sc(x)`, so the
core load rejects the stale message. The gated load must fault rather than
drop the execution. -/
@[expose] def progMpScDataRlxFlag : List (List LitmusInstr) :=
  [ [.store .seqCst locX 1, .store .relaxed locY 1],
    [.load .relaxed locY 0, .load .seqCst locX 1] ]

/-- `T0` runs to completion, then `T1` reads `y = 1`. -/
@[expose] noncomputable def traceMpScDataRlxFlagPrefix : List (ThreadId × ConcThreadAction) :=
  [ (0, .atomicSelect 0 tInit tStep1 false),
    (0, .atomicSelect 0 tInit tStep1 false),
    (1, .atomicSelect 1 .bot .bot false) ]

/-- `traceMpScDataRlxFlagPrefix` followed by `T1` reading the fresh `x = 1`. -/
@[expose] noncomputable def traceMpScDataRlxFlagFresh : List (ThreadId × ConcThreadAction) :=
  [ (0, .atomicSelect 0 tInit tStep1 false),
    (0, .atomicSelect 0 tInit tStep1 false),
    (1, .atomicSelect 1 .bot .bot false),
    (1, .atomicSelect 1 .bot .bot false) ]

/-- After `r0 = 1`, selecting the stale `x = 0` message for `R_sc(x)` is
rejected by the core load (`none`) and faults through the gated load
(`.error .unsupported`): the RC11-allowed `(r0 = 1, r1 = 0)` execution is
never dropped silently. -/
theorem mp_sc_data_rlx_flag_stale_sc_load_faults :
    ∃ s th, LitmusReaches progMpScDataRlxFlag (initLitmusState 2 2) s ∧
      getReg s 1 0 = some 1 ∧
      listGet? s.conc.threads 1 = some th ∧
      applyAtomicLoadOrc11 1 .seqCst locX 0 1 0 s.conc th = none ∧
      applyAtomicLoadGated 1 .seqCst locX 0 1 0 s.conc th = some (.error .unsupported) := by
  refine ⟨_, _, litmusReaches_of_runTrace traceMpScDataRlxFlagPrefix rfl, rfl, rfl, rfl, rfl⟩

/-- The gate does not disturb the non-rejected path: `(r0 = 1, r1 = 1)` stays
reachable. -/
theorem mp_sc_data_rlx_flag_fresh_allowed :
    ∃ s, LitmusReaches progMpScDataRlxFlag (initLitmusState 2 2) s ∧
      getReg s 1 0 = some 1 ∧ getReg s 1 1 = some 1 := by
  refine ⟨_, litmusReaches_of_runTrace traceMpScDataRlxFlagFresh rfl, rfl, rfl⟩

/-- `IRIW+rlx_writes+sc_reads` prefix: both `Relaxed` stores, `T2` reads
`x = 1, y = 0`, and `T3` reads `y = 1`. -/
@[expose] noncomputable def traceIriwRlxWritesScReadsPrefix :
    List (ThreadId × ConcThreadAction) :=
  [ (0, .atomicSelect 0 tInit tStep1 false),
    (1, .atomicSelect 0 tInit tStep1 false),
    (2, .atomicSelect 1 .bot .bot false),
    (2, .atomicSelect 0 .bot .bot false),
    (3, .atomicSelect 1 .bot .bot false) ]

/-- The last stale `R_sc(x)` of `IRIW+rlx_writes+sc_reads` `(1, 0, 1, 0)` is
rejected by the core load and faults through the gated load. -/
theorem iriw_rlx_writes_sc_reads_stale_sc_load_faults :
    ∃ s th, LitmusReaches (progIriw .relaxed) (initLitmusState 4 2) s ∧
      getReg s 2 0 = some 1 ∧ getReg s 2 1 = some 0 ∧ getReg s 3 0 = some 1 ∧
      listGet? s.conc.threads 3 = some th ∧
      applyAtomicLoadOrc11 3 .seqCst locX 0 1 0 s.conc th = none ∧
      applyAtomicLoadGated 3 .seqCst locX 0 1 0 s.conc th = some (.error .unsupported) := by
  refine ⟨_, _, litmusReaches_of_runTrace traceIriwRlxWritesScReadsPrefix rfl,
    rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- All-`SeqCst` contrast: in `SB+sc`, after both stores, the stale `R_sc(y)`
is rejected without a fault. Execution order is a valid `SeqCst` order for
all-`SeqCst` programs, so the gate stays the identity. -/
theorem sb_sc_stale_sc_load_rejects_without_fault :
    ∃ s th, LitmusReaches progSbSc (initLitmusState 2 2) s ∧
      listGet? s.conc.threads 0 = some th ∧
      applyAtomicLoadGated 0 .seqCst locY 0 1 0 s.conc th = none := by
  refine ⟨_, _, litmusReaches_of_runTrace
    [(0, .atomicSelect 0 tInit tStep1 false), (1, .atomicSelect 0 tInit tStep1 false)] rfl,
    rfl, rfl⟩

/-- `SB+rlx+sc_fence`:
- `T0`: `W_rlx(x, 1); fence(SeqCst); r0 = R_rlx(y)`
- `T1`: `W_rlx(y, 1); fence(SeqCst); r1 = R_rlx(x)` -/
@[expose] def progSbRlxScFence : List (List LitmusInstr) :=
  [ [.store .relaxed locX 1, .fence .seqCst, .load .relaxed locY 0],
    [.store .relaxed locY 1, .fence .seqCst, .load .relaxed locX 0] ]

/-- `T1`'s `fence(SeqCst)` runs after `T0`'s and joins `sGlobalSc` (`x -> 1`)
into a view that did not contain it. With `Relaxed` accesses present, that
raised view may reject loads RC11 allows in another `SeqCst` order, so every
later atomic access faults, whichever message it selects. -/
theorem sb_rlx_sc_fence_raised_view_faults :
    ∃ s th, LitmusReaches progSbRlxScFence (initLitmusState 2 2) s ∧
      listGet? s.conc.threads 1 = some th ∧
      th.scFenced = true ∧
      applyAtomicLoadGated 1 .relaxed locX 0 1 0 s.conc th = some (.error .unsupported) ∧
      applyAtomicLoadGated 1 .relaxed locX 0 1 1 s.conc th = some (.error .unsupported) := by
  refine ⟨_, _, litmusReaches_of_runTrace
    [(0, .atomicSelect 0 tInit tStep1 false), (0, .stepNormal),
     (1, .atomicSelect 0 tInit tStep1 false), (1, .stepNormal)] rfl,
    rfl, rfl, rfl, rfl⟩

/-- `WRC+rlx+sc_fence` chain (all accesses `Relaxed`):
- `T0`: `W(z, 1); fence(SeqCst); W(x, 1)`
- `T1`: `a = R(x); W(y, 1)`
- `T2`: `b = R(y); fence(SeqCst); c = R(z)` -/
@[expose] def progRlxChainScFence : List (List LitmusInstr) :=
  [ [.store .relaxed locZ 1, .fence .seqCst, .store .relaxed locX 1],
    [.load .relaxed locX 0, .store .relaxed locY 1],
    [.load .relaxed locY 0, .fence .seqCst, .load .relaxed locZ 1] ]

/-- `a = 1, b = 1` forces `T2`'s `fence(SeqCst)` to execute after `T0`'s, and
the fence then raises `T2`'s view past `z = 0`: the core load rejects the
stale `z = 0` message through the ordinary coherence check. No `psc` path
leads from `T0`'s fence to `T2`'s (`hb ; eco ; hb ; eco ; hb` is not a
`psc_f` edge), so RC11 does not require that order; the gated load faults. -/
theorem rlx_chain_sc_fence_stale_load_faults :
    ∃ s th, LitmusReaches progRlxChainScFence (initLitmusState 3 3) s ∧
      getReg s 1 0 = some 1 ∧ getReg s 2 0 = some 1 ∧
      listGet? s.conc.threads 2 = some th ∧
      applyAtomicLoadOrc11 2 .relaxed locZ 0 1 0 s.conc th = none ∧
      applyAtomicLoadGated 2 .relaxed locZ 0 1 0 s.conc th = some (.error .unsupported) := by
  refine ⟨_, _, litmusReaches_of_runTrace
    [(0, .atomicSelect 0 tInit tStep1 false), (0, .stepNormal),
     (0, .atomicSelect 0 tInit tStep1 false),
     (1, .atomicSelect 1 .bot .bot false), (1, .atomicSelect 0 tInit tStep1 false),
     (2, .atomicSelect 1 .bot .bot false), (2, .stepNormal)] rfl,
    rfl, rfl, rfl, rfl, rfl⟩

end Anneal.WeakMem.OpSc2Litmus

end