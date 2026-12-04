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

@[expose] public section

namespace Anneal.WmmIsa

/-!
# Multi-ISA Weak-Memory Effect Schema (`Anneal.WmmIsa.EffectModel`)

Zero-TCB (`theory/`) `EffectTree` and `AdmitsTrace` model for weak-memory
`fence.tso`, `NoRet`, and `LR/SC` reservation fidelity across `x86-64`,
`AArch64`, and `RISC-V 64`:

1. **`BarrierKind`:** Distinguishes `x86` fences/hints (`PAUSE`), `ARMv8`
   domain/access-parameterized `DMB`/`DSB` (`OSH`/`ISH`/`SY` × `LD`/`ST`/`ALL`),
   `ISB`, `YIELD`, and RISC-V `rvFence (fm pred succ : UInt8)` (`fm = 0b0000`
   vs. `fm = 0b1000` `fence.tso`).
2. **`AccessAttr`:** Separates `armAcqStrong` (`LDAR`, `LDAXR`, LSE `A` with
   `Rt != ZR`), `armAcqPc` (`LDAPR`), `armRel` (`STLR`), `armAcqRel`, and
   `armLseNoRet (rel : Bool)` (LSE `Rt = WZR/XZR`, which drops acquire/read
   ordering while still preserving release `rel` for `ST<op>L`), alongside
   `x86Atomic`/`x86Locked` and `rvOrder (aq rl)`.
3. **Single Atomic `EffectReq.rmwMem`:** Models RMWs as one indivisible
   `rmwMem` request carrying explicit `failAttr` (e.g. `Zacas` `.rl`-stripping
   on CAS failure) and `DepTag` (`addr`/`data`/`ctrl`).
4. **Privileged `SysState` & `applyXret`:** Models architecture-specific
   `LR/SC` reservation invalidation on exception return (on RISC-V `sret`/
   `mret`, `xRET` may clear the reservation but is not required to, so the model
   conservatively retains it via `invalidateOnXret = false`; on AArch64 `eret`,
   `reserved` is cleared unconditionally).

## Relation to `Anneal.IsaCore.Core`

`Anneal.IsaCore.Core` is the existing sequential/bundle-pinned ISA effect
schema (`MemOrd`, coarse barriers, and single-threaded handlers) and is left
unchanged. `Anneal.WmmIsa.EffectModel` provides the weak-memory-refined effect
algebra needed for multi-copy-atomic / weak-memory proofs (`AccessAttr`
distinguishing `LDAR`/`LDAPR`/LSE `NoRet`/`rvOrder`, domain/access-parameterized
`BarrierKind`, `failAttr`-carrying `rmwMem`, `DepTag`, and `SysState`
reservation tracking). New weak-memory ISA decoders should target
`Anneal.WmmIsa`; modules importing both `Anneal.IsaCore` and `Anneal.WmmIsa`
should qualify overlapping names (`Anneal.WmmIsa.EffectReq` vs.
`Anneal.IsaCore.EffectReq`) rather than opening both namespaces together.
-/

/-! ## 1. Ordering, Barrier, Dependency, and RMW Primitives -/

/-- Shareable AArch64 `DMB`/`DSB` domains (`OSH`, `ISH`, `SY`). Non-shareable
(`NSH`, `CRm 0b01xx`) provides no cross-core ordering and fails closed in the
decoder. -/
inductive ArmBarrierDomain where
  | osh
  | ish
  | sy

/-- Structural equality on `ArmBarrierDomain`. -/
def ArmBarrierDomain.beq : ArmBarrierDomain → ArmBarrierDomain → Bool
  | .osh, .osh | .ish, .ish | .sy, .sy => true
  | _, _ => false

/-- AArch64 `DMB`/`DSB` access filter (`LD`, `ST`, `ALL`). -/
inductive ArmBarrierAccess where
  | ld
  | st
  | all

/-- Structural equality on `ArmBarrierAccess`. -/
def ArmBarrierAccess.beq : ArmBarrierAccess → ArmBarrierAccess → Bool
  | .ld, .ld | .st, .st | .all, .all => true
  | _, _ => false

/-- Architectural memory barrier kinds across `x86-64`, `AArch64`, and
`RISC-V 64`. -/
inductive BarrierKind where
  | x86Mfence
  | x86Lfence
  | x86Sfence
  | x86LockImplicit
  | x86Pause
  | armDmb (domain : ArmBarrierDomain) (access : ArmBarrierAccess)
  | armDsb (domain : ArmBarrierDomain) (access : ArmBarrierAccess)
  | armIsb
  | armYield
  | rvFence (fm pred succ : UInt8)
  | rvFenceI

/-- Structural equality on `BarrierKind`. -/
def BarrierKind.beq (a b : BarrierKind) : Bool :=
  match a, b with
  | .x86Mfence, .x86Mfence => true
  | .x86Lfence, .x86Lfence => true
  | .x86Sfence, .x86Sfence => true
  | .x86LockImplicit, .x86LockImplicit => true
  | .x86Pause, .x86Pause => true
  | .armDmb d1 a1, .armDmb d2 a2 =>
    ArmBarrierDomain.beq d1 d2 && ArmBarrierAccess.beq a1 a2
  | .armDsb d1 a1, .armDsb d2 a2 =>
    ArmBarrierDomain.beq d1 d2 && ArmBarrierAccess.beq a1 a2
  | .armIsb, .armIsb => true
  | .armYield, .armYield => true
  | .rvFence fm1 p1 s1, .rvFence fm2 p2 s2 =>
    Nat.beq fm1.toNat fm2.toNat &&
    Nat.beq p1.toNat p2.toNat &&
    Nat.beq s1.toNat s2.toNat
  | .rvFenceI, .rvFenceI => true
  | _, _ => false

/-- True iff `(fm, pred, succ)` is a legal RISC-V `FENCE` encoding
(`fm = 0b0000`, or `fm = 0b1000` with `pred = 0b0011` and `succ = 0b0011` for
`fence.tso`). -/
def isValidRvFenceFields (fm pred succ : UInt8) : Bool :=
  Nat.beq fm.toNat 0 ||
  (Nat.beq fm.toNat 8 && Nat.beq pred.toNat 3 && Nat.beq succ.toNat 3)

/-- Architecture-faithful memory-access ordering attributes. -/
inductive AccessAttr where
  | plain
  | x86Atomic
  | x86Locked
  | armAcqStrong
  | armAcqPc
  | armRel
  | armAcqRel
  | armLseNoRet (rel : Bool)
  | rvOrder (aq rl : Bool)

/-- Structural equality on `AccessAttr`. -/
def AccessAttr.beq (a b : AccessAttr) : Bool :=
  match a, b with
  | .plain, .plain => true
  | .x86Atomic, .x86Atomic => true
  | .x86Locked, .x86Locked => true
  | .armAcqStrong, .armAcqStrong => true
  | .armAcqPc, .armAcqPc => true
  | .armRel, .armRel => true
  | .armAcqRel, .armAcqRel => true
  | .armLseNoRet r1, .armLseNoRet r2 => r1 == r2
  | .rvOrder aq1 rl1, .rvOrder aq2 rl2 => (aq1 == aq2) && (rl1 == rl2)
  | _, _ => false

/-- Syntactic register dependency tags carried into axiomatic `addr`/`data`/
`ctrl` preservation checks. -/
structure DepTag where
  hasAddr : Bool := false
  hasData : Bool := false
  hasCtrl : Bool := false

/-- Structural equality on `DepTag`. -/
def DepTag.beq (a b : DepTag) : Bool :=
  (a.hasAddr == b.hasAddr) &&
  (a.hasData == b.hasData) &&
  (a.hasCtrl == b.hasCtrl)

/-- Empty dependency mask (`0` tracked dependencies). -/
def DepTag.none : DepTag := { hasAddr := false, hasData := false, hasCtrl := false }

/-- Hardware atomic read-modify-write operation descriptor. -/
inductive RmwOp where
  | add
  | clr
  | eor
  | set
  | swp
  | cas (expected : UInt64)
  | inc
  | dec
  | bts
  | btr
  | btc
  | notOp
  | negOp

/-- Integer tag for `RmwOp` structural equality without quadratic match
splitters. -/
def RmwOp.tag : RmwOp → Nat
  | .add => 0   | .clr => 1   | .eor => 2   | .set => 3
  | .swp => 4   | .cas _ => 5 | .inc => 6   | .dec => 7
  | .bts => 8   | .btr => 9   | .btc => 10  | .notOp => 11
  | .negOp => 12

/-- Structural equality on `RmwOp`. -/
def RmwOp.beq (a b : RmwOp) : Bool :=
  match a, b with
  | .cas e1, .cas e2 => Nat.beq e1.toNat e2.toNat
  | _, _ => Nat.beq a.tag b.tag

/-! ## 2. Effect Requests, Events, `EffectTree`, and `AdmitsTrace` -/

/-- Effect requests emitted by a single decoded instruction. Single-instruction
RMWs emit one indivisible `.rmwMem` carrying both success `attr` and failure
`failAttr` (for `Zacas` `.rl`-stripping and LSE `NoRet`). -/
inductive EffectReq where
  | readMem (addr : UInt64) (width : Nat) (attr : AccessAttr) (depMask : DepTag)
  | writeMem (addr : UInt64) (width : Nat) (val : UInt64) (attr : AccessAttr)
      (depMask : DepTag)
  | rmwMem (addr : UInt64) (width : Nat) (op : RmwOp) (arg : UInt64)
      (attr : AccessAttr) (failAttr : AccessAttr) (depMask : DepTag)
  | lrRead (addr : UInt64) (width : Nat) (attr : AccessAttr) (depMask : DepTag)
  | scWrite (addr : UInt64) (width : Nat) (val : UInt64) (attr : AccessAttr)
      (depMask : DepTag)
  | barrier (kind : BarrierKind)
  | tlbOp (asid : UInt16) (vaddr : UInt64)
  | cacheOp (addr : UInt64)
  | xret (privLevel : Nat)
  | mmioRead (addr : UInt64) (width : Nat)
  | mmioWrite (addr : UInt64) (width : Nat) (val : UInt64)

/-- Recorded concrete memory/synchronization event emitted on an execution
trace. -/
inductive AccessEvent where
  | readMem (addr : UInt64) (width : Nat) (val : UInt64) (attr : AccessAttr)
      (depMask : DepTag)
  | writeMem (addr : UInt64) (width : Nat) (val : UInt64) (attr : AccessAttr)
      (depMask : DepTag)
  | rmwMem (addr : UInt64) (width : Nat) (op : RmwOp) (arg oldVal newVal : UInt64)
      (ok : Bool) (attr : AccessAttr) (failAttr : AccessAttr) (depMask : DepTag)
  | lrRead (addr : UInt64) (width : Nat) (val : UInt64) (attr : AccessAttr)
      (depMask : DepTag)
  | scWrite (addr : UInt64) (width : Nat) (val : UInt64) (ok : Bool)
      (attr : AccessAttr) (depMask : DepTag)
  | barrier (kind : BarrierKind)
  | tlbOp (asid : UInt16) (vaddr : UInt64)
  | cacheOp (addr : UInt64)
  | xret (privLevel : Nat)
  | mmioRead (addr : UInt64) (width : Nat) (val : UInt64)
  | mmioWrite (addr : UInt64) (width : Nat) (val : UInt64)

/-- Reducible response type indexed by `EffectReq`. -/
abbrev EffectResp : EffectReq → Type
  | .readMem _ _ _ _ => UInt64
  | .writeMem _ _ _ _ _ => Unit
  | .rmwMem _ _ _ _ _ _ _ => UInt64 × UInt64 × Bool
  | .lrRead _ _ _ _ => UInt64
  | .scWrite _ _ _ _ _ => Bool
  | .barrier _ => Unit
  | .tlbOp _ _ => Unit
  | .cacheOp _ => Unit
  | .xret _ => Unit
  | .mmioRead _ _ => UInt64
  | .mmioWrite _ _ _ => Unit

/-- Strictly positive, finite-depth instruction effect tree (`FreeM`). -/
inductive EffectTree (α : Type) where
  | pure (a : α)
  | call (req : EffectReq) (k : EffectResp req → EffectTree α)

/-- Sequential/oracle state handler folding `EffectTree` into a step and
trace. -/
structure MemHandler (Mem : Type) where
  handle : Mem → ∀ req : EffectReq, EffectResp req × Mem

/-- Pair an effect request and observed response into an `AccessEvent`. -/
def recordEvent (req : EffectReq) (resp : EffectResp req) : AccessEvent :=
  match req, resp with
  | .readMem a w attr dep, v => .readMem a w v attr dep
  | .writeMem a w v attr dep, () => .writeMem a w v attr dep
  | .rmwMem a w op arg attr failAttr dep, (oldV, newV, ok) =>
    .rmwMem a w op arg oldV newV ok attr failAttr dep
  | .lrRead a w attr dep, v => .lrRead a w v attr dep
  | .scWrite a w v attr dep, ok => .scWrite a w v ok attr dep
  | .barrier k, () => .barrier k
  | .tlbOp asid va, () => .tlbOp asid va
  | .cacheOp a, () => .cacheOp a
  | .xret p, () => .xret p
  | .mmioRead a w, v => .mmioRead a w v
  | .mmioWrite a w v, () => .mmioWrite a w v

/-- Structural interpreter from `EffectTree` to `(result, nextMem, trace)`. -/
def runEffectTree {Mem α : Type} (H : MemHandler Mem) :
    Mem → EffectTree α → α × Mem × List AccessEvent
  | m, .pure a => (a, m, [])
  | m, .call req k =>
    let pair := H.handle m req
    let ev := recordEvent req pair.1
    let res := runEffectTree H pair.2 (k pair.1)
    (res.1, res.2.1, ev :: res.2.2)

/-- Pure instructions reduce definitionally with zero memory events. -/
theorem runEffectTree_pure {Mem α : Type} (H : MemHandler Mem) (m : Mem) (a : α) :
    runEffectTree H m (.pure a) = (a, m, []) := rfl

/-- Weak-memory trace membership: `tr` is admitted by `t` iff some sequence of
effect responses realizes `(tr, a)`. -/
inductive AdmitsTrace {α : Type} :
    EffectTree α → List AccessEvent → α → Prop where
  | pure (a : α) : AdmitsTrace (.pure a) [] a
  | call (req : EffectReq) (k : EffectResp req → EffectTree α)
      (resp : EffectResp req) (rest : List AccessEvent) (a : α) :
      AdmitsTrace (k resp) rest a →
      AdmitsTrace (.call req k) (recordEvent req resp :: rest) a

/-- Every sequential `MemHandler` run produces a trace admitted by
`AdmitsTrace`. -/
theorem runEffectTree_admitsTrace {Mem α : Type} (H : MemHandler Mem) :
    ∀ (t : EffectTree α) (m : Mem),
      AdmitsTrace t (runEffectTree H m t).2.2 (runEffectTree H m t).1
  | .pure a, _ => .pure a
  | .call req k, m =>
    AdmitsTrace.call req k (H.handle m req).1
      (runEffectTree H (H.handle m req).2 (k (H.handle m req).1)).2.2
      (runEffectTree H (H.handle m req).2 (k (H.handle m req).1)).1
      (runEffectTree_admitsTrace H (k (H.handle m req).1) (H.handle m req).2)

/-- Extract the access attribute of a single `AccessEvent` when present. -/
def AccessEvent.attr? : AccessEvent → Option AccessAttr
  | .readMem _ _ _ attr _ => some attr
  | .writeMem _ _ _ attr _ => some attr
  | .rmwMem _ _ _ _ _ _ ok attr failAttr _ => some (if ok then attr else failAttr)
  | .lrRead _ _ _ attr _ => some attr
  | .scWrite _ _ _ _ attr _ => some attr
  | .barrier _ => none
  | .tlbOp _ _ => none
  | .cacheOp _ => none
  | .xret _ => none
  | .mmioRead _ _ _ => none
  | .mmioWrite _ _ _ => none

/-! ## 3. Architectural `SysState` & `xret` Reservation Discipline -/

/-- Architectural fault classification for WMM-ISA instruction evaluation. -/
inductive IsaFault where
  | ud
  | unaligned
  | constrainedUnpredictable
  | unsupported

/-- True iff `addr` is naturally aligned to `width` bytes (`width > 0` and
`addr mod width = 0`). -/
def isNaturallyAligned (addr : UInt64) (width : Nat) : Bool :=
  !Nat.beq width 0 && Nat.beq (Nat.mod addr.toNat width) 0

/-- Single-step ISA outcome. -/
inductive IsaOutcome (State : Type) where
  | step (next : State)
  | fault (kind : IsaFault)

/-- Privileged/OS system state wrapper carrying active TLB entries, non-coherent
I/D addresses, optional `LR/SC` reservation `(addr, width)` (actively checked
for both address and access width by `SC`/`STXR`/`STLXR` lowering), and `xret`
clearing policy (`false` on RISC-V `sret`/`mret` as a sound over-approximation
since `xRET` is not required to clear the reservation; `true` on AArch64 `eret`,
where `evalA64WmmTree .eret` clears `reserved` unconditionally). -/
structure SysState where
  tlbEntries : List (UInt16 × UInt64 × UInt64)
  xAddrs : List UInt64
  reserved : Option (UInt64 × Nat)
  invalidateOnXret : Bool

/-- Apply `xret` reservation clearing according to `invalidateOnXret`. On
RISC-V, `xRET` may clear an outstanding reservation but is not required to; the
model conservatively retains `reserved` (`invalidateOnXret = false`, a superset
of behaviors), so software must execute a dummy `SC` (`REG_SC`) to guarantee
clearing. -/
def SysState.applyXret (st : SysState) : SysState :=
  if st.invalidateOnXret then { st with reserved := none } else st

/-- Explicit dummy `SC` (`REG_SC`) executed in RISC-V trap handlers to clear
any pending `LR/SC` reservation before returning via `sret`/`mret`. -/
def SysState.clearReservationDummySc (st : SysState) : SysState :=
  { st with reserved := none }

theorem sysState_riscv_xret_retains_reservation (st : SysState)
    (hRv : st.invalidateOnXret = false) :
    (st.applyXret).reserved = st.reserved := by
  dsimp only [SysState.applyXret]
  rw [hRv]
  rfl

theorem sysState_arm_xret_clears_reservation (st : SysState)
    (hArm : st.invalidateOnXret = true) :
    (st.applyXret).reserved = none := by
  dsimp only [SysState.applyXret]
  rw [hArm]
  rfl

theorem sysState_regSc_then_xret_clears (st : SysState) :
    ((st.clearReservationDummySc).applyXret).reserved = none := by
  dsimp only [SysState.applyXret, SysState.clearReservationDummySc]
  cases st.invalidateOnXret <;> rfl

end Anneal.WmmIsa

end
