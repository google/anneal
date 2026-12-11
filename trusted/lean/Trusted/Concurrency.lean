-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

-- anneal-trust-tier: candidate:mir_semantics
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

@[expose] public section

namespace Trusted.Concurrency

open Trusted.MirAst
open Trusted.MirSemantics

/-!
# Core Weak-Memory Concurrency Machine (`Trusted.Concurrency`)

Standalone Ring-0 operational weak-memory foundation (Wave 1, Layer 1 `T1a`):
- `ORC11` orderings (`Relaxed`/`Acquire`/`Release`/`AcqRel` + fences; `SeqCst`
  fails closed with `.unsupported` until `T1c` adds `Op-SC2'`).
- Quotient-free dense timestamps (`PosDyadic`/`DenseTime`), coherence views
  (`MoView`), and happens-before vector clocks (`HbClock`, `ThreadClockSet`).
- Symmetric per-byte race clocks (`MemoryCellClocks`), atomic word pools, and
  monotone `moHighWater` re-seeding (`(hw, stepRight hw]`).
- Core `ConcurrentState` and `ORC11` fence/load/store/RMW/CAS transitions plus
  fail-closed stuck-thread step and reachability predicates (`ConcStepCore`,
  `ConcReachesCore`, `ConcAllFinished`).

Pure tactic-free kernel definitions: zero `by`, zero `termination_by`, zero
`partial`, zero `sorry`, zero `._unsafe_rec`, and zero `Anneal.*`/`Miri.*`
imports. OS `futex` (`FutexSlot`, `waitEpisodeDepth`, deadlock predicates) and
`MirAst`/`TrustedBoundary` wiring are staged in follow-up layers.
-/

/-! ## 1. Shared Identifiers, List Primitives, and `ORC11` Orderings -/

/-- Thread identifier (`0`-based index into `ConcurrentState.threads`). -/
abbrev ThreadId := Nat

/-- Physical byte address `(allocId, byteOffset)` inside `MemoryState`. -/
abbrev AllocAddr := AllocId × Nat

noncomputable def allocAddrBeq (a b : AllocAddr) : Bool :=
  Nat.beq a.1 b.1 && Nat.beq a.2 b.2

/-- Total `0`-based list lookup (structural on `xs`). -/
noncomputable def listGet? {α : Type} : List α → Nat → Option α
  | [], _ => none
  | x :: _, 0 => some x
  | _ :: xs, n + 1 => listGet? xs n

/-- Total `0`-based list update (no-op if out of bounds). -/
noncomputable def listSet {α : Type} : List α → Nat → α → List α
  | [], _, _ => []
  | _ :: xs, 0, val => val :: xs
  | x :: xs, n + 1, val => x :: listSet xs n val

/-- Atomic memory ordering corresponding to `core::sync::atomic::Ordering`. -/
inductive AtomicOrdering where
  | relaxed | release | acquire | acqRel | seqCst

noncomputable def AtomicOrdering.beq : AtomicOrdering → AtomicOrdering → Bool
  | .relaxed, .relaxed | .release, .release | .acquire, .acquire
  | .acqRel, .acqRel | .seqCst, .seqCst => true
  | _, _ => false

/-- Kind of atomic synchronization operation. -/
inductive AtomicOpKind where
  | load | store | rmw | fence

/-- Valid Rust/C++20 memory-ordering combinations per `AtomicOpKind`. -/
noncomputable def atomicOpValidOrderings : AtomicOpKind → AtomicOrdering → Bool
  | .load, .relaxed | .load, .acquire | .load, .seqCst => true
  | .store, .relaxed | .store, .release | .store, .seqCst => true
  | .rmw, .relaxed | .rmw, .acquire | .rmw, .release
  | .rmw, .acqRel | .rmw, .seqCst => true
  | .fence, .acquire | .fence, .release | .fence, .acqRel | .fence, .seqCst => true
  | _, _ => false

/-- Combined `ORC11` validity & `T1a` support (`.seqCst` waits for `T1c`). -/
noncomputable def orc11OpAdmitted (op : AtomicOpKind) : AtomicOrdering → Bool
  | .seqCst => false
  | ord => atomicOpValidOrderings op ord

theorem orc11_rejects_seqCst (op : AtomicOpKind) :
    orc11OpAdmitted op .seqCst = false := rfl

/-! ## 2. Countable Dense Timestamps (`DenseTime`), `MoView`, and `HbClock` -/

/-- Positive dyadic timestamps (`left < mid < right`, zero quotients). -/
inductive PosDyadic where
  | mid | left (p : PosDyadic) | right (p : PosDyadic)

/-- Modification-order timestamp with least element `.bot`. -/
inductive DenseTime where
  | bot | pos (p : PosDyadic)

noncomputable def PosDyadic.beq : PosDyadic → PosDyadic → Bool
  | .mid, .mid => true
  | .left a, .left b => PosDyadic.beq a b
  | .right a, .right b => PosDyadic.beq a b
  | _, _ => false

noncomputable def PosDyadic.lt : PosDyadic → PosDyadic → Bool
  | .left a, .left b => PosDyadic.lt a b
  | .left _, .mid | .left _, .right _ | .mid, .right _ => true
  | .right a, .right b => PosDyadic.lt a b
  | _, _ => false

/-- Midpoint witness strictly between `a` and `b` when `PosDyadic.lt a b`. -/
noncomputable def PosDyadic.between : PosDyadic → PosDyadic → PosDyadic
  | .left a, .left b => .left (PosDyadic.between a b)
  | .left a, .mid => .left (.right a)
  | .left _, .right _ => .mid
  | .mid, .right b => .right (.left b)
  | .right a, .right b => .right (PosDyadic.between a b)
  | _, _ => .mid

noncomputable def DenseTime.beq : DenseTime → DenseTime → Bool
  | .bot, .bot => true
  | .pos a, .pos b => PosDyadic.beq a b
  | _, _ => false
noncomputable def DenseTime.lt : DenseTime → DenseTime → Bool
  | .bot, .pos _ => true
  | .pos a, .pos b => PosDyadic.lt a b
  | _, _ => false
noncomputable def DenseTime.le (a b : DenseTime) : Bool := DenseTime.lt a b || DenseTime.beq a b
noncomputable def DenseTime.max (a b : DenseTime) : DenseTime := if DenseTime.lt a b then b else a
/-- Strict right successor (`a < DenseTime.stepRight a`). -/
noncomputable def DenseTime.stepRight : DenseTime → DenseTime
  | .bot => .pos .mid
  | .pos p => .pos (.right p)
/-- Witness strictly between `a` and `b` whenever `DenseTime.lt a b = true`. -/
noncomputable def DenseTime.between : DenseTime → DenseTime → DenseTime
  | .bot, .pos b => .pos (.left b)
  | .pos a, .pos b => .pos (PosDyadic.between a b)
  | _, _ => .bot

/-- Finite association list mapping atomic addresses to observed `DenseTime`
coherence views (absent entries default to `.bot`). -/
abbrev MoView := List (AllocAddr × DenseTime)

noncomputable def moViewGet (v : MoView) (addr : AllocAddr) : DenseTime :=
  match v with
  | [] => .bot
  | (k, t) :: rest =>
    if allocAddrBeq k addr then DenseTime.max t (moViewGet rest addr) else moViewGet rest addr
noncomputable def moViewSet (v : MoView) (addr : AllocAddr) (t : DenseTime) : MoView :=
  match v with
  | [] => [(addr, t)]
  | (k, old) :: rest =>
    if allocAddrBeq k addr then (k, DenseTime.max old t) :: moViewSet rest addr t
    else (k, old) :: moViewSet rest addr t
noncomputable def moViewJoin : MoView → MoView → MoView
  | [], v2 => v2
  | (k, t) :: rest, v2 => moViewJoin rest (moViewSet v2 k t)
noncomputable def moViewLe (v1 v2 : MoView) : Bool :=
  v1.all (fun entry => DenseTime.le entry.2 (moViewGet v2 entry.1))

/-- Thread-indexed happens-before vector clock (absent entries are `0`). -/
abbrev HbClock := List Nat

noncomputable def hbGet (clk : HbClock) (tid : ThreadId) : Nat := (listGet? clk tid).getD 0
/-- Update thread `tid`'s entry in `clk` to `val` (structural on `tid`). -/
noncomputable def hbSet (clk : HbClock) (tid val : Nat) : HbClock :=
  match tid with
  | 0 => match clk with | [] => [val] | _ :: xs => val :: xs
  | n + 1 => match clk with | [] => 0 :: hbSet [] n val | x :: xs => x :: hbSet xs n val
noncomputable def hbJoin : HbClock → HbClock → HbClock
  | [], ys => ys
  | x :: xs, [] => x :: xs
  | x :: xs, y :: ys => Nat.max x y :: hbJoin xs ys
noncomputable def hbLeAux : HbClock → HbClock → Bool
  | [], _ => true
  | x :: xs, [] => Nat.beq x 0 && hbLeAux xs []
  | x :: xs, y :: ys => Nat.ble x y && hbLeAux xs ys
noncomputable def hbLe (c1 c2 : HbClock) : Bool := hbLeAux c1 c2
noncomputable def hbTick (clk : HbClock) (tid : ThreadId) : HbClock :=
  hbSet clk tid (hbGet clk tid + 1)
noncomputable def hbPairLe (pair : ThreadId × Nat) (hbCur : HbClock) : Bool :=
  Nat.ble pair.2 (hbGet hbCur pair.1)

/-- Per-thread happens-before clocks (`hbCur`, `hbFenceAcq`, `hbFenceRel`). -/
structure ThreadClockSet where
  hbCur : HbClock
  hbFenceAcq : HbClock
  hbFenceRel : HbClock

/-- Initial `ThreadClockSet` for `tid` (`hbCur[tid] := 1` > `(0, 0)`). -/
noncomputable def initThreadClockSet (tid : ThreadId) : ThreadClockSet :=
  { hbCur := hbSet [] tid 1, hbFenceAcq := [], hbFenceRel := [] }

/-! ## 3. Symmetric `MemoryCellClocks`, Atomic Pools, and `moHighWater` -/

/-- Per-byte atomic race metadata and active frame `(wordBase, byteSize)`. -/
structure AtomicOpsMeta where
  readVec : HbClock
  writeVec : HbClock
  byteSize : Option Nat
  wordBase : Nat

/-- Symmetric per-byte race clock for non-atomic and atomic accesses. -/
structure MemoryCellClocks where
  naWrite : ThreadId × Nat
  naRead : HbClock
  atomicOps : Option AtomicOpsMeta

noncomputable def MemoryCellClocks.empty : MemoryCellClocks :=
  { naWrite := (0, 0), naRead := [], atomicOps := none }

/-- Half-open modification-order message interval `(fromTs, toTs]`. -/
structure AtomicMsgInterval where
  fromTs : DenseTime
  toTs : DenseTime
  bytes : List AllocByte
  relMoView : MoView
  relHbClock : HbClock

/-- Modification-order message pool for atomic word `[off .. off + size)`. -/
structure AtomicPoolEntry where
  off : Nat
  size : Nat
  msgs : List AtomicMsgInterval

/-- Per-allocation concurrency shadow metadata paired with `MemoryState`.
`moHighWater` stays monotonically non-decreasing per byte even when overlapping
`atomicPools` are cleared by non-atomic writes or mixed-size reframing. -/
structure AllocConcExtra where
  allocId : AllocId
  initCell : MemoryCellClocks
  cellClocks : List (Nat × MemoryCellClocks)
  atomicPools : List AtomicPoolEntry
  moHighWater : List (Nat × DenseTime)

noncomputable def AllocConcExtra.emptyFor (aid : AllocId) : AllocConcExtra :=
  { allocId := aid, initCell := MemoryCellClocks.empty
    cellClocks := [], atomicPools := [], moHighWater := [] }

noncomputable def getCellClock (extra : AllocConcExtra) (b : Nat) : MemoryCellClocks :=
  match extra.cellClocks.find? (fun p => Nat.beq p.1 b) with | some (_, c) => c | none => extra.initCell
noncomputable def setCellClock (extra : AllocConcExtra) (b : Nat) (c : MemoryCellClocks) : AllocConcExtra :=
  { extra with cellClocks := (b, c) :: extra.cellClocks.filter (fun p => !Nat.beq p.1 b) }
noncomputable def getHighWater (extra : AllocConcExtra) (b : Nat) : DenseTime :=
  match extra.moHighWater.find? (fun p => Nat.beq p.1 b) with | some (_, ts) => ts | none => .bot
noncomputable def bumpHighWaterByte (extra : AllocConcExtra) (b : Nat) (ts : DenseTime) : AllocConcExtra :=
  let next := DenseTime.max (getHighWater extra b) ts
  { extra with moHighWater := (b, next) :: extra.moHighWater.filter (fun p => !Nat.beq p.1 b) }

/-- Structurally recursive range fold over `[off .. off + sz)`. -/
noncomputable def natLoop {α : Type} (f : Nat → α → Except FaultKind α) :
    Nat → Nat → α → Except FaultKind α
  | _, 0, st => .ok st
  | off, n + 1, st =>
    match f off st with
    | .error k => .error k
    | .ok st' => natLoop f (off + 1) n st'

noncomputable def rangeOverlaps (off1 sz1 off2 sz2 : Nat) : Bool :=
  Nat.blt 0 sz1 && Nat.blt 0 sz2 &&
    Nat.blt off1 (off2 + sz2) && Nat.blt off2 (off1 + sz1)

/-- Drop pools overlapping `[off .. off + sz)` while keeping `moHighWater`. -/
noncomputable def removeOverlappingPools (extra : AllocConcExtra)
    (off sz : Nat) : AllocConcExtra :=
  { extra with
    atomicPools := extra.atomicPools.filter (fun p => !rangeOverlaps p.off p.size off sz) }

noncomputable def maxHighWaterRange (extra : AllocConcExtra) : Nat → Nat → DenseTime
  | _, 0 => .bot
  | off, n + 1 => DenseTime.max (getHighWater extra off) (maxHighWaterRange extra (off + 1) n)

noncomputable def bumpHighWaterRange (extra : AllocConcExtra) (off sz : Nat)
    (ts : DenseTime) : AllocConcExtra :=
  match sz with
  | 0 => extra
  | n + 1 => bumpHighWaterRange (bumpHighWaterByte extra off ts) (off + 1) n ts

noncomputable def sameAtomicFrame (ao : AtomicOpsMeta) (off sz : Nat) : Bool :=
  match ao.byteSize with
  | some prevSz => Nat.beq prevSz sz && Nat.beq ao.wordBase off
  | none => false

/-- Non-atomic read race check and clock update across `[off .. off + sz)`. -/
noncomputable def applyNaReadRange (tid : ThreadId) (hbCur : HbClock)
    (off sz : Nat) (extra : AllocConcExtra) : Except FaultKind AllocConcExtra :=
  natLoop (fun b ex =>
    let cell := getCellClock ex b
    let atomicWriteOk := match cell.atomicOps with
      | none => true | some ao => hbLe ao.writeVec hbCur
    if !hbPairLe cell.naWrite hbCur || !atomicWriteOk then .error .undefined
    else .ok (setCellClock ex b
      { cell with naRead := hbSet cell.naRead tid (hbGet hbCur tid) }))
    off sz extra

/-- Non-atomic write / dealloc race check across `[off .. off + sz)`, clearing
overlapping atomic pools while preserving `moHighWater`. -/
noncomputable def applyNaWriteRange (tid : ThreadId) (hbCur : HbClock)
    (off sz : Nat) (extra : AllocConcExtra) : Except FaultKind AllocConcExtra :=
  match natLoop (fun b ex =>
    let cell := getCellClock ex b
    let atomicOk := match cell.atomicOps with
      | none => true | some ao => hbLe ao.writeVec hbCur && hbLe ao.readVec hbCur
    if !hbPairLe cell.naWrite hbCur || !hbLe cell.naRead hbCur || !atomicOk then
      .error .undefined
    else .ok (setCellClock ex b
      { naWrite := (tid, hbGet hbCur tid), naRead := [], atomicOps := none }))
    off sz extra with
  | .error k => .error k
  | .ok ex' => .ok (removeOverlappingPools ex' off sz)

/-- Atomic read race and mixed-size framing check across `[off .. off + sz)`. -/
noncomputable def applyAtomicReadRange (tid : ThreadId) (hbCur : HbClock)
    (off sz : Nat) (extra : AllocConcExtra) : Except FaultKind (AllocConcExtra × Bool) :=
  natLoop (fun b (ex, reframed) =>
    let cell := getCellClock ex b
    if !hbPairLe cell.naWrite hbCur then .error .undefined
    else
      let selfVec := hbSet [] tid (hbGet hbCur tid)
      let freshAo : AtomicOpsMeta :=
        { readVec := selfVec, writeVec := [], byteSize := some sz, wordBase := off }
      match cell.atomicOps with
      | none => .ok (setCellClock ex b { cell with atomicOps := some freshAo }, reframed)
      | some ao =>
        if sameAtomicFrame ao off sz then
          let ao' := { ao with readVec := hbSet ao.readVec tid (hbGet hbCur tid) }
          .ok (setCellClock ex b { cell with atomicOps := some ao' }, reframed)
        else if hbLe ao.writeVec hbCur && hbLe ao.readVec hbCur then
          .ok (setCellClock ex b { cell with atomicOps := some freshAo }, true)
        else if hbLe ao.writeVec hbCur then
          let ao' := { ao with
            readVec := hbSet ao.readVec tid (hbGet hbCur tid), byteSize := none }
          .ok (setCellClock ex b { cell with atomicOps := some ao' }, reframed)
        else .error .undefined)
    off sz (extra, false)

/-- Atomic write/RMW race & mixed-size check across `[off .. off + sz)`. -/
noncomputable def applyAtomicWriteRange (tid : ThreadId) (isRmw : Bool)
    (hbCur : HbClock) (off sz : Nat) (extra : AllocConcExtra) :
    Except FaultKind (AllocConcExtra × Bool) :=
  natLoop (fun b (ex, reframed) =>
    let cell := getCellClock ex b
    if !hbPairLe cell.naWrite hbCur || !hbLe cell.naRead hbCur then .error .undefined
    else
      let selfVec := hbSet [] tid (hbGet hbCur tid)
      let freshAo : AtomicOpsMeta :=
        { readVec := if isRmw then selfVec else [], writeVec := selfVec
          byteSize := some sz, wordBase := off }
      match cell.atomicOps with
      | none => .ok (setCellClock ex b { cell with atomicOps := some freshAo }, reframed)
      | some ao =>
        if sameAtomicFrame ao off sz then
          let ao' := { ao with
            readVec := if isRmw then hbSet ao.readVec tid (hbGet hbCur tid) else ao.readVec
            writeVec := hbSet ao.writeVec tid (hbGet hbCur tid) }
          .ok (setCellClock ex b { cell with atomicOps := some ao' }, reframed)
        else if hbLe ao.writeVec hbCur && hbLe ao.readVec hbCur then
          .ok (setCellClock ex b { cell with atomicOps := some freshAo }, true)
        else .error .undefined)
    off sz (extra, false)

noncomputable def findPool (extra : AllocConcExtra) (off sz : Nat) :
    Option AtomicPoolEntry :=
  extra.atomicPools.find? (fun p => Nat.beq p.off off && Nat.beq p.size sz)

noncomputable def setPool (extra : AllocConcExtra) (entry : AtomicPoolEntry) :
    AllocConcExtra :=
  let rest := extra.atomicPools.filter
    (fun p => !(Nat.beq p.off entry.off && Nat.beq p.size entry.size))
  { extra with atomicPools := entry :: rest }

/-- Ensure an `AtomicPoolEntry` exists for `[off .. off + sz)`, seeding from
`alloc.bytes` at `(hw, stepRight hw]` whenever absent so re-seeded timestamps
stay strictly above all prior modification-order history. -/
noncomputable def ensureSeededPool (alloc : Allocation)
    (extra : AllocConcExtra) (off sz : Nat) : AllocConcExtra × AtomicPoolEntry :=
  match findPool extra off sz with
  | some p => (extra, p)
  | none =>
    let hw := maxHighWaterRange extra off sz
    let seedTo := DenseTime.stepRight hw
    let msg : AtomicMsgInterval :=
      { fromTs := hw, toTs := seedTo, bytes := (alloc.bytes.drop off).take sz
        relMoView := [], relHbClock := [] }
    let pool : AtomicPoolEntry := { off := off, size := sz, msgs := [msg] }
    (bumpHighWaterRange (setPool extra pool) off sz seedTo, pool)

noncomputable def prepareAtomicPool (alloc : Allocation)
    (extra : AllocConcExtra) (reframed : Bool) (off sz : Nat) :
    AllocConcExtra × AtomicPoolEntry :=
  ensureSeededPool alloc (if reframed then removeOverlappingPools extra off sz else extra) off sz

noncomputable def intervalsOverlap (a1 b1 a2 b2 : DenseTime) : Bool :=
  DenseTime.lt a1 b2 && DenseTime.lt a2 b1
noncomputable def disjointFromPool (fromTs toTs : DenseTime) (msgs : List AtomicMsgInterval) : Bool :=
  msgs.all (fun m => !intervalsOverlap fromTs toTs m.fromTs m.toTs)
noncomputable def maxPoolToTs : List AtomicMsgInterval → DenseTime
  | [] => .bot
  | m :: ms => DenseTime.max m.toTs (maxPoolToTs ms)
noncomputable def spliceBytes (orig : List AllocByte) (off : Nat) (rep : List AllocByte) : List AllocByte :=
  orig.take off ++ rep ++ orig.drop (off + rep.length)
noncomputable def updateAllocBytes (m : MemoryState) (aid : AllocId) (off : Nat) (rep : List AllocByte) : MemoryState :=
  { m with allocations := m.allocations.map (fun a =>
      if Nat.beq a.allocId aid then { a with bytes := spliceBytes a.bytes off rep } else a) }
noncomputable def getExtra (extras : List AllocConcExtra) (aid : AllocId) : AllocConcExtra :=
  match extras.find? (fun e => Nat.beq e.allocId aid) with | some e => e | none => AllocConcExtra.emptyFor aid
noncomputable def setExtra (extras : List AllocConcExtra) (ex : AllocConcExtra) : List AllocConcExtra :=
  ex :: extras.filter (fun e => !Nat.beq e.allocId ex.allocId)
noncomputable def syncExtrasWithMem (m : MemoryState) (extras : List AllocConcExtra) : List AllocConcExtra :=
  m.allocations.map (fun a => getExtra extras a.allocId)

inductive MemAccessKind where
  | read | write | dealloc

structure MemAccess where
  kind : MemAccessKind
  allocId : AllocId
  offset : Nat
  size : Nat

/-- Check and record non-atomic accesses against `extras` under `hbCur`. -/
noncomputable def applyMemAccesses (tid : ThreadId) (hbCur : HbClock) :
    List MemAccess → List AllocConcExtra → Except FaultKind (List AllocConcExtra)
  | [], extras => .ok extras
  | acc :: rest, extras =>
    let ex := getExtra extras acc.allocId
    let stepRes := match acc.kind with
      | .read => applyNaReadRange tid hbCur acc.offset acc.size ex
      | .write | .dealloc => applyNaWriteRange tid hbCur acc.offset acc.size ex
    match stepRes with
    | .error k => .error k
    | .ok ex' => applyMemAccesses tid hbCur rest (setExtra extras ex')

/-! ## 4. Core `ConcurrentState` Machine & `ORC11` Transition Primitives -/

/-- Thread status in `T1a` core machine (OS futex blocking waits for `T2`). -/
inductive ConcThreadStatus where
  | active
  | finished (out : TerminalOut)

/-- Per-thread machine state in `ConcurrentState`. -/
structure ConcThreadState where
  tid : ThreadId
  frames : List FrameState
  moCur : MoView
  moAcq : MoView
  moRel : MoView
  hbClocks : ThreadClockSet
  status : ConcThreadStatus

/-- Core multi-thread weak-memory state combining Profile v2 `MemoryState`
with per-allocation `ORC11` race/pool metadata and per-thread views/clocks
(`SeqCst` `S`-bounds wait for `T1c`; `FutexSlot` waits for `T2`). -/
structure ConcurrentState where
  mem : MemoryState
  callerMem : CallerMemory
  concExtras : List AllocConcExtra
  threads : List ConcThreadState

/-- Nondeterministic thread-action choice payload for core `ORC11` steps. -/
inductive ConcThreadAction where
  | stepNormal
  | atomicSelect (msgIdx : Nat) (fromTs toTs : DenseTime) (spuriousFail : Bool)

/-- Scheduler step choice: target thread `tid` and action `action`. -/
structure ConcChoice where
  tid : ThreadId
  action : ConcThreadAction

noncomputable def tickThreadHb (th : ConcThreadState) : ConcThreadState :=
  { th with hbClocks := { th.hbClocks with hbCur := hbTick th.hbClocks.hbCur th.tid } }

noncomputable def initConcThreadState (tid : ThreadId)
    (frames : List FrameState) : ConcThreadState :=
  { tid := tid, frames := frames, moCur := [], moAcq := [], moRel := []
    hbClocks := initThreadClockSet tid, status := .active }

noncomputable def initConcThreadsAux : Nat → List (List FrameState) → List ConcThreadState
  | _, [] => []
  | tid, fs :: rest => initConcThreadState tid fs :: initConcThreadsAux (tid + 1) rest

/-- Construct initial `ConcurrentState` from `CallerMemory` and frames. -/
noncomputable def initConcStateCore (cm : CallerMemory)
    (threadFrames : List (List FrameState)) : Except FaultKind ConcurrentState :=
  if !validCallerMemory cm || threadFrames.isEmpty then .error .unsupported
  else
    let mem0 := entryMemoryWithCaller cm
    .ok { mem := mem0, callerMem := cm, concExtras := syncExtrasWithMem mem0 []
          threads := initConcThreadsAux 0 threadFrames }

noncomputable def lookupLiveAllocRange (m : MemoryState) (aid : AllocId)
    (off sz : Nat) : Option Allocation :=
  match findAllocation aid m.allocations with
  | none => none
  | some alloc => if alloc.live && isInBounds alloc off sz then some alloc else none

/-- Core `ORC11` hardware fence (`core::sync::atomic::fence`): rejects
`.relaxed` (`.undefined`) and fails closed on `.seqCst` (`.unsupported`). -/
noncomputable def applyFenceOrc11 (ord : AtomicOrdering) (th : ConcThreadState) :
    Except FaultKind ConcThreadState :=
  match ord with
  | .relaxed => .error .undefined
  | .seqCst => .error .unsupported
  | .acquire =>
    .ok { th with
      moCur := moViewJoin th.moCur th.moAcq
      hbClocks := { th.hbClocks with hbCur := hbJoin th.hbClocks.hbCur th.hbClocks.hbFenceAcq } }
  | .release =>
    .ok { th with moRel := th.moCur, hbClocks := { th.hbClocks with hbFenceRel := th.hbClocks.hbCur } }
  | .acqRel =>
    let mc := moViewJoin th.moCur th.moAcq
    let hc := hbJoin th.hbClocks.hbCur th.hbClocks.hbFenceAcq
    .ok { th with moCur := mc, moRel := mc
                  hbClocks := { th.hbClocks with hbCur := hc, hbFenceRel := hc } }

/-- Core `ORC11` compiler fence: validates ordering, no cross-thread sync. -/
noncomputable def applyCompilerFenceOrc11 (ord : AtomicOrdering)
    (th : ConcThreadState) : Except FaultKind ConcThreadState :=
  match ord with
  | .relaxed => .error .undefined
  | .seqCst => .error .unsupported
  | .acquire | .release | .acqRel => .ok th

/-- Apply `ORC11` load view/clock update after reading `msg` at `addr`. -/
noncomputable def applyLoadViewUpdate (ord : AtomicOrdering) (addr : AllocAddr)
    (msg : AtomicMsgInterval) (th : ConcThreadState) : ConcThreadState :=
  let moCur0 := moViewSet th.moCur addr msg.toTs
  let moAcq' := moViewJoin th.moAcq msg.relMoView
  let hbAcq' := hbJoin th.hbClocks.hbFenceAcq msg.relHbClock
  let (moCur', hbCur') :=
    if AtomicOrdering.beq ord .acquire then
      (moViewJoin moCur0 msg.relMoView, hbJoin th.hbClocks.hbCur msg.relHbClock)
    else (moCur0, th.hbClocks.hbCur)
  { th with moCur := moCur', moAcq := moAcq'
            hbClocks := { th.hbClocks with hbCur := hbCur', hbFenceAcq := hbAcq' } }

/-- Append `newMsg` to `pool`, sync flat bytes if MO max, bump high-water. -/
noncomputable def appendAtomicMsg (aid : AllocId) (off sz : Nat)
    (newMsg : AtomicMsgInterval) (mem : MemoryState) (ex : AllocConcExtra)
    (pool : AtomicPoolEntry) : MemoryState × AllocConcExtra :=
  let mem' :=
    if DenseTime.lt (maxPoolToTs pool.msgs) newMsg.toTs then
      updateAllocBytes mem aid off newMsg.bytes
    else mem
  let pool' := { pool with msgs := pool.msgs ++ [newMsg] }
  (mem', bumpHighWaterRange (setPool ex pool') off sz newMsg.toTs)

/-- Commit an `ORC11` atomic store message `(fromTs, toTs]` at `ord`. -/
noncomputable def commitAtomicStoreMsg (ord : AtomicOrdering) (aid : AllocId)
    (off sz : Nat) (fromTs toTs : DenseTime) (newBytes : List AllocByte)
    (mem : MemoryState) (ex : AllocConcExtra) (pool : AtomicPoolEntry)
    (th : ConcThreadState) : MemoryState × AllocConcExtra × ConcThreadState :=
  let moCur' := moViewSet th.moCur (aid, off) toTs
  let (pubMo, pubHb) :=
    if AtomicOrdering.beq ord .release then (moCur', th.hbClocks.hbCur)
    else (th.moRel, th.hbClocks.hbFenceRel)
  let newMsg : AtomicMsgInterval :=
    { fromTs := fromTs, toTs := toTs, bytes := newBytes
      relMoView := pubMo, relHbClock := pubHb }
  let (mem', ex') := appendAtomicMsg aid off sz newMsg mem ex pool
  (mem', ex', { th with moCur := moCur' })

/-- Commit an `ORC11` atomic RMW extending `msg` at `(msg.toTs, toTs]` with
`P0982R1` release-sequence preservation. -/
noncomputable def commitAtomicRmwMsg (ord : AtomicOrdering) (aid : AllocId)
    (off sz : Nat) (toTs : DenseTime) (msg : AtomicMsgInterval)
    (newBytes : List AllocByte) (mem : MemoryState) (ex : AllocConcExtra)
    (pool : AtomicPoolEntry) (th : ConcThreadState) :
    MemoryState × AllocConcExtra × ConcThreadState :=
  let readsAcq := AtomicOrdering.beq ord .acquire || AtomicOrdering.beq ord .acqRel
  let writesRel := AtomicOrdering.beq ord .release || AtomicOrdering.beq ord .acqRel
  let moAcq' := moViewJoin th.moAcq msg.relMoView
  let hbAcq' := hbJoin th.hbClocks.hbFenceAcq msg.relHbClock
  let moCurRead := if readsAcq then moViewJoin th.moCur msg.relMoView else th.moCur
  let hbCurRead := if readsAcq then hbJoin th.hbClocks.hbCur msg.relHbClock else th.hbClocks.hbCur
  let moCur' := moViewSet moCurRead (aid, off) toTs
  let relMo' := moViewJoin msg.relMoView (if writesRel then moCur' else th.moRel)
  let relHb' := hbJoin msg.relHbClock (if writesRel then hbCurRead else th.hbClocks.hbFenceRel)
  let newMsg : AtomicMsgInterval :=
    { fromTs := msg.toTs, toTs := toTs, bytes := newBytes
      relMoView := relMo', relHbClock := relHb' }
  let (mem', ex') := appendAtomicMsg aid off sz newMsg mem ex pool
  (mem', ex', { th with moCur := moCur', moAcq := moAcq'
                        hbClocks := { th.hbClocks with hbCur := hbCurRead, hbFenceAcq := hbAcq' } })

/-- Core `ORC11` atomic load on `[aid, off .. off + sz)` selecting `msgIdx`. -/
noncomputable def applyAtomicLoadOrc11 (tid : ThreadId) (ord : AtomicOrdering)
    (aid : AllocId) (off sz msgIdx : Nat) (s : ConcurrentState)
    (th : ConcThreadState) :
    Option (Except FaultKind (List AllocByte × List AllocConcExtra × ConcThreadState)) :=
  match ord with
  | .release | .acqRel => some (.error .undefined)
  | .seqCst => some (.error .unsupported)
  | .relaxed | .acquire =>
    match lookupLiveAllocRange s.mem aid off sz with
    | none => some (.error .undefined)
    | some alloc =>
      match applyAtomicReadRange tid th.hbClocks.hbCur off sz (getExtra s.concExtras aid) with
      | .error k => some (.error k)
      | .ok (ex1, reframed) =>
        let (ex2, pool) := prepareAtomicPool alloc ex1 reframed off sz
        match listGet? pool.msgs msgIdx with
        | none => none
        | some msg =>
          if !DenseTime.le (moViewGet th.moCur (aid, off)) msg.toTs then none
          else some (.ok (msg.bytes,
            setExtra s.concExtras (bumpHighWaterRange ex2 off sz msg.toTs),
            applyLoadViewUpdate ord (aid, off) msg th))

/-- Core `ORC11` atomic store on `[aid, off..off+sz)` at `(fromTs, toTs]`. -/
noncomputable def applyAtomicStoreOrc11 (tid : ThreadId) (ord : AtomicOrdering)
    (aid : AllocId) (off sz : Nat) (fromTs toTs : DenseTime)
    (newBytes : List AllocByte) (s : ConcurrentState) (th : ConcThreadState) :
    Option (Except FaultKind (MemoryState × List AllocConcExtra × ConcThreadState)) :=
  match ord with
  | .acquire | .acqRel => some (.error .undefined)
  | .seqCst => some (.error .unsupported)
  | .relaxed | .release =>
    if !Nat.beq newBytes.length sz then some (.error .unsupported)
    else match lookupLiveAllocRange s.mem aid off sz with
    | none => some (.error .undefined)
    | some alloc =>
      match applyAtomicWriteRange tid false th.hbClocks.hbCur off sz (getExtra s.concExtras aid) with
      | .error k => some (.error k)
      | .ok (ex1, reframed) =>
        let (ex2, pool) := prepareAtomicPool alloc ex1 reframed off sz
        if !DenseTime.lt fromTs toTs || !DenseTime.lt (moViewGet th.moCur (aid, off)) toTs ||
           !disjointFromPool fromTs toTs pool.msgs then none
        else
          let (mem', ex3, th') :=
            commitAtomicStoreMsg ord aid off sz fromTs toTs newBytes s.mem ex2 pool th
          some (.ok (mem', setExtra s.concExtras ex3, th'))

/-- Core `ORC11` atomic RMW extending `pool.msgs[msgIdx]` at `toTs`. -/
noncomputable def applyAtomicRmwOrc11 (tid : ThreadId) (ord : AtomicOrdering)
    (aid : AllocId) (off sz msgIdx : Nat) (toTs : DenseTime)
    (computeNext : List AllocByte → Except FaultKind (List AllocByte))
    (s : ConcurrentState) (th : ConcThreadState) :
    Option (Except FaultKind
      (List AllocByte × MemoryState × List AllocConcExtra × ConcThreadState)) :=
  match ord with
  | .seqCst => some (.error .unsupported)
  | .relaxed | .acquire | .release | .acqRel =>
    match lookupLiveAllocRange s.mem aid off sz with
    | none => some (.error .undefined)
    | some alloc =>
      match applyAtomicWriteRange tid true th.hbClocks.hbCur off sz (getExtra s.concExtras aid) with
      | .error k => some (.error k)
      | .ok (ex1, reframed) =>
        let (ex2, pool) := prepareAtomicPool alloc ex1 reframed off sz
        match listGet? pool.msgs msgIdx with
        | none => none
        | some msg =>
          if !DenseTime.le (moViewGet th.moCur (aid, off)) msg.toTs ||
             !DenseTime.lt msg.toTs toTs ||
             !disjointFromPool msg.toTs toTs pool.msgs then none
          else match computeNext msg.bytes with
          | .error k => some (.error k)
          | .ok newBytes =>
            if !Nat.beq newBytes.length sz then some (.error .unsupported)
            else
              let (mem', ex3, th') :=
                commitAtomicRmwMsg ord aid off sz toTs msg newBytes s.mem ex2 pool th
              some (.ok (msg.bytes, mem', setExtra s.concExtras ex3, th'))

/-- Core `ORC11` atomic compare-exchange (strong when `isWeak = false`). -/
noncomputable def applyAtomicCasOrc11 (isWeak : Bool) (tid : ThreadId)
    (succOrd failOrd : AtomicOrdering) (aid : AllocId) (off sz msgIdx : Nat)
    (toTs : DenseTime) (spuriousFail : Bool)
    (bytesMatch : List AllocByte → Except FaultKind Bool)
    (newBytes : List AllocByte) (s : ConcurrentState) (th : ConcThreadState) :
    Option (Except FaultKind
      (Bool × List AllocByte × MemoryState × List AllocConcExtra × ConcThreadState)) :=
  match succOrd, failOrd with
  | _, .release | _, .acqRel => some (.error .undefined)
  | .seqCst, _ | _, .seqCst => some (.error .unsupported)
  | _, _ =>
    if !Nat.beq newBytes.length sz then some (.error .unsupported)
    else if !isWeak && spuriousFail then none
    else match lookupLiveAllocRange s.mem aid off sz with
    | none => some (.error .undefined)
    | some alloc =>
      let ex0 := getExtra s.concExtras aid
      match applyAtomicReadRange tid th.hbClocks.hbCur off sz ex0 with
      | .error k => some (.error k)
      | .ok (ex1r, reframedR) =>
        let (ex2r, pool) := prepareAtomicPool alloc ex1r reframedR off sz
        match listGet? pool.msgs msgIdx with
        | none => none
        | some msg =>
          if !DenseTime.le (moViewGet th.moCur (aid, off)) msg.toTs then none
          else match bytesMatch msg.bytes with
          | .error k => some (.error k)
          | .ok matched =>
            if matched && !spuriousFail then
              match applyAtomicWriteRange tid true th.hbClocks.hbCur off sz ex0 with
              | .error k => some (.error k)
              | .ok (ex1w, reframedW) =>
                let (ex2w, poolW) := prepareAtomicPool alloc ex1w reframedW off sz
                if !DenseTime.lt msg.toTs toTs ||
                   !disjointFromPool msg.toTs toTs poolW.msgs then none
                else
                  let (mem', ex3, th') :=
                    commitAtomicRmwMsg succOrd aid off sz toTs msg newBytes s.mem ex2w poolW th
                  some (.ok (true, msg.bytes, mem', setExtra s.concExtras ex3, th'))
            else some (.ok (false, msg.bytes, s.mem,
              setExtra s.concExtras (bumpHighWaterRange ex2r off sz msg.toTs),
              applyLoadViewUpdate failOrd (aid, off) msg th))

/-! ## 5. Fail-Closed Core Scheduler Step & Reachability Relations -/

/-- Whether thread `tid` has an enabled `ConcThreadAction` at `s`. -/
def HasEnabledConcAction
    (tryStep : ConcurrentState → ConcChoice →
      Option (StepResult ConcurrentState TerminalOut))
    (s : ConcurrentState) (tid : ThreadId) : Prop :=
  ∃ act : ConcThreadAction, (tryStep s ⟨tid, act⟩).isSome = true

/-- Admissible scheduler choice at `s`: either `tryStep` accepts `c`, or an
`.active` thread has zero enabled transitions (failing closed to
`.fault .unsupported`). -/
def ValidConcChoice
    (tryStep : ConcurrentState → ConcChoice →
      Option (StepResult ConcurrentState TerminalOut))
    (s : ConcurrentState) (c : ConcChoice) : Prop :=
  (tryStep s c).isSome = true ∨
  (∃ th, listGet? s.threads c.tid = some th ∧ th.status = .active ∧
    ¬ HasEnabledConcAction tryStep s c.tid ∧ c.action = .stepNormal)

/-- Totalized choice evaluator: maps stuck choices to `.fault .unsupported`. -/
noncomputable def evalConcChoiceCore
    (tryStep : ConcurrentState → ConcChoice →
      Option (StepResult ConcurrentState TerminalOut))
    (c : ConcChoice) (s : ConcurrentState) : StepResult ConcurrentState TerminalOut :=
  match tryStep s c with
  | some res => res
  | none => .fault .unsupported

/-- Single-step concurrent relation with fail-closed stuck-thread check. -/
def ConcStepCore
    (tryStep : ConcurrentState → ConcChoice →
      Option (StepResult ConcurrentState TerminalOut))
    (s : ConcurrentState) (res : StepResult ConcurrentState TerminalOut) : Prop :=
  ∃ c : ConcChoice, ValidConcChoice tryStep s c ∧ evalConcChoiceCore tryStep c s = res

/-- All threads in `s` have terminated with outputs `outs` in thread order. -/
def ConcAllFinished (s : ConcurrentState) (outs : List TerminalOut) : Prop :=
  s.threads.map (fun th =>
    match th.status with | .finished o => some o | .active => none) = outs.map some

/-- Reflexive-transitive closure of `.step` transitions under `step`. -/
inductive ConcReachesCore
    (step : ConcurrentState → StepResult ConcurrentState TerminalOut → Prop) :
    ConcurrentState → ConcurrentState → Prop where
  | refl (s : ConcurrentState) : ConcReachesCore step s s
  | tail {s₁ s₂ s₃ : ConcurrentState} :
      ConcReachesCore step s₁ s₂ →
      step s₂ (.step s₃) →
      ConcReachesCore step s₁ s₃

end Trusted.Concurrency

end
