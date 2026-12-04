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
public import Init.Data.Nat.Basic
public import Init.Data.Nat.Div.Basic
public import Init.Data.List.Basic
public import Init.Data.Option.Basic
public import Anneal.InitLemmas

public section

/-!
# License-Clean Parametric ISA Core (`Anneal.IsaCore.Core`)

Pass-1-pure (`prelude` + locked `Init.*` + `Anneal.InitLemmas`, zero `sorryAx`,
zero `._unsafe_rec`, zero `_sparseCasesOn`, axioms `⊆ {propext}`) parametric
ISA specification algebra shared across `x86_64`, `aarch64`, `riscv64`, and
`i686`:

1. **Outcomes, Memory Ordering & Effect Trees (`FaultKind`, `StepOutcome`,
   `DecodeResult`, `MemOrd`, `AccessEvent`, `LeakObs`, `EffectReq`,
   `EffectTree`, `MemHandler`, `runEffectTree`):** Finite-depth strictly
   positive effect trees (`FreeM`) that decouple per-instruction architectural
   semantics from sequential/LL-SC/axiomatic memory handlers.
2. **Stratified Instruction Metadata (`FamilyId`, `VspTier`, `OpDesc`,
   `DescCoherent`):** Flat `O(1)` descriptor records decoupled from semantic
   AST size so per-ISA modules stay under `<= 50` constructors per family.
3. **Parametric Flag/Mask Liveness (`MaskAlgebra`, `MaskEffect`,
   `backwardMaskStep`, `backwardMaskCollapse`, `backwardMaskStep_sound`):**
   Generic backward dead-flag collapse instantiated by 6-bit `RFlags`, 4-bit
   `NZCV`, and `Unit`.
4. **Universal Safety, Noninterference & Prefix Uniqueness (`IsaSpec`,
   `evalStep`, `SoftwareStepSafe`, `HardwareRefinesSpec`,
   `silicon_safe_of_hardwareRefines_and_softwareSafe`, `DualChoiceLeakNI`,
   `hw_leak_ni_of_dualChoiceLeakNI`, `PrefixUniqueDecode`):** Proved once
   generically over arbitrary concrete ISA instances.
5. **Pure-`Nat` Word, Bitwise & 128-Bit SIMD Helpers (`word32`, `word64`,
   `natBitAnd`, `natBitOr`, `natBitXor`, `Simd128`, `MemState`,
   `seqMemHandler`):** Zero `UInt`/`Quot.sound` dependencies with explicit
   LL/SC reservation tracking.
-/

namespace Anneal.IsaCore

open Anneal.InitLemmas

/-! ## 1. Pure-Nat Word, Sign-Extension, Bitwise, and 128-Bit SIMD Helpers -/

/-- Exact power-of-two moduli kept symbolic to avoid unary kernel expansion. -/
@[expose] def mod2_8 : Nat := 256
@[expose] def mod2_16 : Nat := 65536
@[expose] def mod2_32 : Nat := 4294967296
@[expose] def mod2_64 : Nat := mod2_32 * mod2_32

@[expose] def word8 (x : Nat) : Nat := Nat.mod x mod2_8
@[expose] def word16 (x : Nat) : Nat := Nat.mod x mod2_16
@[expose] def word32 (x : Nat) : Nat := Nat.mod x mod2_32
@[expose] def word64 (x : Nat) : Nat := Nat.mod x mod2_64

/-- Modular subtraction `(a - b) mod m` on reduced `Nat` words. -/
@[expose] def wordSub (m a b : Nat) : Nat :=
  Nat.mod (Nat.mod a m + (m - Nat.mod b m)) m

/-- Sign-extends an 8-bit unsigned immediate `b < 256` to a 64-bit word. -/
@[expose] def signExt8To64 (b : Nat) : Nat :=
  let v := word8 b
  if Nat.blt v 128 then v else mod2_64 - (256 - v)

/-- Sign-extends an 8-bit unsigned immediate `b < 256` to a 32-bit word. -/
@[expose] def signExt8To32 (b : Nat) : Nat :=
  let v := word8 b
  if Nat.blt v 128 then v else mod2_32 - (256 - v)

/-- Sign-extends a 12-bit unsigned immediate `imm < 4096` to a 64-bit word. -/
@[expose] def signExt12To64 (imm : Nat) : Nat :=
  let v := Nat.mod imm 4096
  if Nat.blt v 2048 then v else mod2_64 - (4096 - v)

/-- Sign-extends a 6-bit unsigned immediate `imm < 64` to a 64-bit word. -/
@[expose] def signExt6To64 (imm : Nat) : Nat :=
  let v := Nat.mod imm 64
  if Nat.blt v 32 then v else mod2_64 - (64 - v)

/-- Structural bitwise operator over `bits` bits via `@Nat.rec` (`0`
`._unsafe_rec`, zero `Quot.sound`). -/
@[expose] def natBitwiseFuel (f : Bool → Bool → Bool) (bits : Nat)
    (a b : Nat) : Nat :=
  @Nat.rec (fun _ => Nat → Nat → Nat)
    (fun _ _ => 0)
    (fun _ ih x y =>
      let bx := Nat.beq (Nat.mod x 2) 1
      let by_ := Nat.beq (Nat.mod y 2) 1
      let bit := if f bx by_ then 1 else 0
      bit + 2 * ih (Nat.div x 2) (Nat.div y 2))
    bits a b

@[expose] def natBitAnd (bits a b : Nat) : Nat :=
  natBitwiseFuel (fun x y => x && y) bits a b

@[expose] def natBitOr (bits a b : Nat) : Nat :=
  natBitwiseFuel (fun x y => x || y) bits a b

@[expose] def natBitXor (bits a b : Nat) : Nat :=
  natBitwiseFuel (fun x y => x != y) bits a b

/-- Little-endian 16-bit word assembly from 2 bytes. -/
@[expose] def leU16 (b0 b1 : Nat) : Nat :=
  b0 + 256 * b1

/-- Little-endian 32-bit word assembly from 4 bytes. -/
@[expose] def leU32 (b0 b1 b2 b3 : Nat) : Nat :=
  b0 + 256 * (b1 + 256 * (b2 + 256 * b3))

/-- 128-bit SIMD register stored as four 32-bit unsigned lanes (`w0` = LSBs).
-/
structure Simd128 where
  w0 : Nat
  w1 : Nat
  w2 : Nat
  w3 : Nat

@[expose] def Simd128.zero : Simd128 :=
  { w0 := 0, w1 := 0, w2 := 0, w3 := 0 }

@[expose] def Simd128.add4x32 (a b : Simd128) : Simd128 :=
  { w0 := word32 (a.w0 + b.w0)
  , w1 := word32 (a.w1 + b.w1)
  , w2 := word32 (a.w2 + b.w2)
  , w3 := word32 (a.w3 + b.w3) }

@[expose] def Simd128.sub4x32 (a b : Simd128) : Simd128 :=
  { w0 := wordSub mod2_32 a.w0 b.w0
  , w1 := wordSub mod2_32 a.w1 b.w1
  , w2 := wordSub mod2_32 a.w2 b.w2
  , w3 := wordSub mod2_32 a.w3 b.w3 }

@[expose] def Simd128.xor4x32 (a b : Simd128) : Simd128 :=
  { w0 := natBitXor 32 a.w0 b.w0
  , w1 := natBitXor 32 a.w1 b.w1
  , w2 := natBitXor 32 a.w2 b.w2
  , w3 := natBitXor 32 a.w3 b.w3 }

/-- Structural `List.take` (`0` `._unsafe_rec`, `0` `_sparseCasesOn`). -/
@[expose] def listTake {α : Type} : Nat → List α → List α
  | 0, _ => []
  | n + 1, xs =>
    match xs with
    | [] => []
    | y :: rest => y :: listTake n rest

theorem listTake_zero {α : Type} (xs : List α) : listTake 0 xs = [] := rfl

theorem listTake_succ_cons {α : Type} (n : Nat) (x : α) (xs : List α) :
    listTake (n + 1) (x :: xs) = x :: listTake n xs := rfl

theorem ite_bool_true {α : Type} (a b : α) :
    (if true = true then a else b) = a := rfl

theorem ite_bool_false {α : Type} (a b : α) :
    (if false = true then a else b) = b := rfl

/-! ## 2. Outcomes, Memory Ordering, Access Events, and Effect Trees -/

/-- Closed architectural fault classification across x86-64, i686, AArch64, and
RISC-V. -/
inductive FaultKind where
  | ud
  | gp0
  | constrainedUnpredictable
  | unaligned
  | unsupported

/-- Single-step architectural execution outcome. -/
inductive StepOutcome (State : Type) where
  | step (next : State)
  | trap (code : Nat)
  | halted (ret : Nat)
  | fault (kind : FaultKind)

/-- Result of decoding one instruction from an opaque byte stream. -/
inductive DecodeResult (Insn : Type) where
  | ok (insn : Insn) (len : Nat)
  | fault (kind : FaultKind)

/-- Architectural memory ordering tags consumed by sequential and axiomatic
weak-memory models. -/
inductive MemOrd where
  | plain
  | acquire
  | release
  | acqRel
  | seqCst

/-- Concrete recorded memory/system event emitted during instruction execution.
-/
inductive AccessEvent where
  | readMem (addr : Nat) (width : Nat) (val : Nat) (ord : MemOrd)
  | writeMem (addr : Nat) (width : Nat) (val : Nat) (ord : MemOrd)
  | lrRead (addr : Nat) (width : Nat) (val : Nat) (ord : MemOrd)
  | scWrite (addr : Nat) (width : Nat) (val : Nat) (ok : Bool) (ord : MemOrd)
  | atomicRmw (addr : Nat) (width : Nat) (oldVal newVal : Nat) (ord : MemOrd)
  | ifetch (pc : Nat) (word : Nat)
  | barrier (ord : MemOrd)
  | tlbOp (asid : Nat) (vaddr : Nat)
  | cacheOp (addr : Nat)
  | xret (privLevel : Nat)
  | mmioRead (addr : Nat) (width : Nat) (val : Nat)

/-- Microarchitectural timing-leakage observation channels for constant-time
contracts. -/
inductive LeakObs where
  | branchPc (pc : Nat)
  | memAddr (addr : Nat)
  | varTimeOp

/-- Atomic read-modify-write operation descriptor handled atomically by
`MemHandler`. -/
inductive RmwOp where
  | add (delta : Nat)
  | xchg (newVal : Nat)
  | cas (expected desired : Nat) (writeBackOnMismatch : Bool)

/-- Effect requests emitted by a single instruction (weak-memory / MMIO / OS
seam). -/
inductive EffectReq where
  | readMem (addr : Nat) (width : Nat) (ord : MemOrd)
  | writeMem (addr : Nat) (width : Nat) (val : Nat) (ord : MemOrd)
  | lrRead (addr : Nat) (width : Nat) (ord : MemOrd)
  | scWrite (addr : Nat) (width : Nat) (val : Nat) (ord : MemOrd)
      (allowSuccess : Bool)
  | atomicRmw (addr : Nat) (width : Nat) (op : RmwOp) (ord : MemOrd)
  | barrier (ord : MemOrd)
  | tlbOp (asid : Nat) (vaddr : Nat)
  | cacheOp (addr : Nat)
  | xret (privLevel : Nat)
  | mmioRead (addr : Nat) (width : Nat)

/-- Reducible response type indexed by `EffectReq`. -/
abbrev EffectResp : EffectReq → Type
  | .readMem _ _ _ => Nat
  | .writeMem _ _ _ _ => Unit
  | .lrRead _ _ _ => Nat
  | .scWrite _ _ _ _ _ => Bool
  | .atomicRmw _ _ _ _ => Nat × Nat
  | .barrier _ => Unit
  | .tlbOp _ _ => Unit
  | .cacheOp _ => Unit
  | .xret _ => Unit
  | .mmioRead _ _ => Nat

/-- Strictly positive, finite-depth instruction effect tree (`FreeM`, `0`
`._unsafe_rec`). -/
inductive EffectTree (α : Type) where
  | pure (a : α)
  | call (req : EffectReq) (k : EffectResp req → EffectTree α)

/-- Sequential or oracle state handler folding `EffectTree` into a flat step
and recorded event trace. -/
structure MemHandler (Mem : Type) where
  handle : Mem → ∀ (req : EffectReq), EffectResp req × Mem

/-- Modulus `256^width` for `width`-byte little-endian accesses. -/
@[expose] def byteWidthMod : Nat → Nat
  | 0 => 1
  | w + 1 => 256 * byteWidthMod w

/-- Pairs an effect request and observed response into an `AccessEvent`.
For `.atomicRmw`, a non-writeback failed `CAS` (`writeBackOnMismatch = false`
with `oldVal ≠ expected mod byteWidthMod width`, as in AArch64 `CASAL`) is
recorded as a read-only `.readMem` with acquire-downgraded ordering so
axiomatic weak-memory models do not see a fabricated store-release write event.
-/
@[expose] def downgradeReadOrd : MemOrd → MemOrd
  | .plain => .plain
  | .acquire => .acquire
  | .release => .plain
  | .acqRel => .acquire
  | .seqCst => .seqCst

@[expose] def recordEvent (req : EffectReq) (resp : EffectResp req) :
    AccessEvent :=
  match req, resp with
  | .readMem a w o, v => .readMem a w v o
  | .writeMem a w v o, () => .writeMem a w v o
  | .lrRead a w o, v => .lrRead a w v o
  | .scWrite a w v o _, ok => .scWrite a w v ok o
  | .atomicRmw a w op o, p =>
    match op with
    | .add _ => .atomicRmw a w p.1 p.2 o
    | .xchg _ => .atomicRmw a w p.1 p.2 o
    | .cas expected _ writeBackOnMismatch =>
      let expMod := Nat.mod expected (byteWidthMod w)
      if writeBackOnMismatch ||
         Nat.beq (Nat.mod p.1 (byteWidthMod w)) expMod then
        .atomicRmw a w p.1 p.2 o
      else
        .readMem a w p.1 (downgradeReadOrd o)
  | .barrier o, () => .barrier o
  | .tlbOp asid va, () => .tlbOp asid va
  | .cacheOp a, () => .cacheOp a
  | .xret pl, () => .xret pl
  | .mmioRead a w, v => .mmioRead a w v

/-- Structurally recursive interpreter folding an `EffectTree` through `H`. -/
@[expose] def runEffectTree {Mem α : Type} (H : MemHandler Mem)
    (m : Mem) : EffectTree α → α × Mem × List AccessEvent
  | .pure a => (a, m, [])
  | .call req k =>
    let pair := H.handle m req
    let res := runEffectTree H pair.2 (k pair.1)
    (res.1, res.2.1, recordEvent req pair.1 :: res.2.2)

/-- Sequential bind over `EffectTree` (`0` `._unsafe_rec`). -/
@[expose] def EffectTree.bind {α β : Type} :
    EffectTree α → (α → EffectTree β) → EffectTree β
  | .pure a, f => f a
  | .call req k, f => .call req (fun r => EffectTree.bind (k r) f)

theorem runEffectTree_pure {Mem α : Type} (H : MemHandler Mem) (m : Mem)
    (a : α) :
    runEffectTree H m (.pure a) = (a, m, []) := rfl

theorem runEffectTree_bind {Mem α β : Type} (H : MemHandler Mem) :
    ∀ (m : Mem) (t : EffectTree α) (f : α → EffectTree β),
      let r1 := runEffectTree H m t
      let r2 := runEffectTree H r1.2.1 (f r1.1)
      runEffectTree H m (EffectTree.bind t f) = (r2.1, r2.2.1, r1.2.2 ++ r2.2.2)
  | m, .pure a, f => by
    dsimp only [EffectTree.bind, runEffectTree, List.nil_append]
  | m, .call req k, f => by
    dsimp only [EffectTree.bind, runEffectTree]
    have ih := runEffectTree_bind H (H.handle m req).2 (k (H.handle m req).1) f
    dsimp only at ih
    rw [ih]
    rfl

/-! ## 3. Byte-Addressed Sequential Memory Model with LL/SC Tracking -/

/-- Tri-state LL/SC reservation granule:
- `.none`: no active reservation (or cleared by `scWrite`),
- `.active addr width`: untainted reservation established by `lrRead`,
- `.tainted addr width`: reservation overlapped by an intervening same-core
  store or RMW, or tainted unconditionally by `.tlbOp`, `.cacheOp`, or `.xret`
  (where ARMv8-A local monitor clearing on same-PE stores, `TLBI`,
  `ISB`/cache maintenance, and exception returns is `IMPLEMENTATION DEFINED`
  and RISC-V unconstrained same-hart stores, `SFENCE.VMA`, `FENCE.I`, and
  `SRET`/`MRET` between `LR` and `SC` may either succeed or fail on compliant
  silicon, modeled by demonic `allowSuccess`). -/
inductive LlScReservation where
  | none
  | active (addr width : Nat)
  | tainted (addr width : Nat)

/-- Flat byte-addressed memory (`mem addr % 256` per byte) with a tri-state
LL/SC reservation granule and MMIO read oracle. -/
structure MemState where
  mem : Nat → Nat
  reservation : LlScReservation
  mmio : Nat → Nat

/-- Updates one byte address slot in `mem` (normalized modulo `256`). -/
@[expose] def writeMemSlot (mem : Nat → Nat) (addr val : Nat) : Nat → Nat :=
  fun a =>
    match Nat.beq a addr with
    | true => Nat.mod val 256
    | false => mem a

theorem writeMemSlot_same (mem : Nat → Nat) (addr val : Nat) :
    writeMemSlot mem addr val addr = Nat.mod val 256 := by
  dsimp only [writeMemSlot]
  rw [nat_beq_refl]

theorem writeMemSlot_other (mem : Nat → Nat) {addr a : Nat}
    (hNe : a ≠ addr) (val : Nat) :
    writeMemSlot mem addr val a = mem a := by
  dsimp only [writeMemSlot]
  cases hEq : Nat.beq a addr with
  | false => rfl
  | true => exact False.elim (hNe (nat_eq_of_beq hEq))

/-- Structural little-endian read of `width` bytes starting at byte address
`addr`. -/
@[expose] def readLeBytes (mem : Nat → Nat) : Nat → Nat → Nat
  | _, 0 => 0
  | addr, w + 1 =>
    Nat.mod (mem addr) 256 + 256 * readLeBytes mem (addr + 1) w

/-- Structural little-endian write of `width` bytes starting at byte address
`addr`. -/
@[expose] def writeLeBytes (mem : Nat → Nat) : Nat → Nat → Nat → (Nat → Nat)
  | _, 0, _ => mem
  | addr, w + 1, val =>
    writeLeBytes (writeMemSlot mem addr val) (addr + 1) w (Nat.div val 256)

/-- Checks whether two non-empty byte intervals `[a1, a1 + w1)` and
`[a2, a2 + w2)` overlap (returns `false` when either interval is empty). -/
@[expose] def rangesOverlap (a1 w1 a2 w2 : Nat) : Bool :=
  Nat.blt 0 w1 && Nat.blt 0 w2 &&
  !(Nat.ble (a1 + w1) a2 || Nat.ble (a2 + w2) a1)

theorem rangesOverlap_zero_left (a1 a2 w2 : Nat) :
    rangesOverlap a1 0 a2 w2 = false := rfl

theorem rangesOverlap_zero_right (a1 w1 a2 : Nat) :
    rangesOverlap a1 w1 a2 0 = false := by
  dsimp only [rangesOverlap]
  cases Nat.blt 0 w1 <;> rfl

/-- Taints an active LL/SC reservation unconditionally (used for `.tlbOp`,
`.cacheOp`, and `.xret`, where ARMv8 `TLBI`/`ISB` and RISC-V
`SFENCE.VMA`/`FENCE.I`/`SRET`/`MRET` are not architecturally guaranteed to
either preserve or clear an active reservation on all silicon). -/
@[expose] def taintReservation (res : LlScReservation) : LlScReservation :=
  match res with
  | .none => .none
  | .active rAddr rWidth => .tainted rAddr rWidth
  | .tainted rAddr rWidth => .tainted rAddr rWidth

/-- Taints an active LL/SC reservation if a same-core plain or atomic store
overlaps its address granule, preserving `.tainted` so `scWrite` can model both
implementations that clear the local monitor and implementations that retain it
via demonic `allowSuccess`. -/
@[expose] def taintReservationOnOverlap (res : LlScReservation)
    (addr width : Nat) : LlScReservation :=
  match res with
  | .none => .none
  | .active rAddr rWidth =>
    if rangesOverlap rAddr rWidth addr width then .tainted rAddr rWidth
    else .active rAddr rWidth
  | .tainted rAddr rWidth => .tainted rAddr rWidth

/-- Canonical sequential `MemHandler` over byte-addressed `MemState` supporting
little-endian reads, stores (tainting overlapping LL/SC reservations),
`LR`/`SC` reservation tracking with demonic `allowSuccess` gating across
matched, same-ERG/cache-line mismatched, and tainted reservations (while
deterministically failing when `reservation = .none`), atomic RMWs, barriers,
and MMIO reads. -/
@[expose] def seqMemHandler : MemHandler MemState where
  handle m req :=
    match req with
    | .readMem addr width _ => (readLeBytes m.mem addr width, m)
    | .writeMem addr width val _ =>
      ((),
       { mem := writeLeBytes m.mem addr width val
       , reservation := taintReservationOnOverlap m.reservation addr width
       , mmio := m.mmio })
    | .lrRead addr width _ =>
      (readLeBytes m.mem addr width, { m with reservation := .active addr width })
    | .scWrite addr width val _ allowSuccess =>
      match m.reservation with
      | .none => (false, { m with reservation := .none })
      | .active _ _ =>
        if allowSuccess then
          (true,
           { mem := writeLeBytes m.mem addr width val
           , reservation := .none
           , mmio := m.mmio })
        else
          (false, { m with reservation := .none })
      | .tainted _ _ =>
        if allowSuccess then
          (true,
           { mem := writeLeBytes m.mem addr width val
           , reservation := .none
           , mmio := m.mmio })
        else
          (false, { m with reservation := .none })
    | .atomicRmw addr width op _ =>
      let oldVal := readLeBytes m.mem addr width
      let modulus := byteWidthMod width
      match op with
      | .add delta =>
        let newVal := Nat.mod (oldVal + delta) modulus
        ((oldVal, newVal),
         { mem := writeLeBytes m.mem addr width newVal
         , reservation := taintReservationOnOverlap m.reservation addr width
         , mmio := m.mmio })
      | .xchg newValRaw =>
        let newVal := Nat.mod newValRaw modulus
        ((oldVal, newVal),
         { mem := writeLeBytes m.mem addr width newVal
         , reservation := taintReservationOnOverlap m.reservation addr width
         , mmio := m.mmio })
      | .cas expected desired writeBackOnMismatch =>
        let expMod := Nat.mod expected modulus
        if Nat.beq oldVal expMod then
          let newVal := Nat.mod desired modulus
          ((oldVal, newVal),
           { mem := writeLeBytes m.mem addr width newVal
           , reservation := taintReservationOnOverlap m.reservation addr width
           , mmio := m.mmio })
        else if writeBackOnMismatch then
          ((oldVal, oldVal),
           { mem := writeLeBytes m.mem addr width oldVal
           , reservation := taintReservationOnOverlap m.reservation addr width
           , mmio := m.mmio })
        else
          ((oldVal, oldVal), m)
    | .barrier _ => ((), m)
    | .tlbOp _ _ => ((), { m with reservation := taintReservation m.reservation })
    | .cacheOp _ => ((), { m with reservation := taintReservation m.reservation })
    | .xret _ => ((), { m with reservation := taintReservation m.reservation })
    | .mmioRead addr _ => (m.mmio addr, m)

/-! ## 4. Stratified Instruction Metadata (`FamilyId`, `VspTier`, `OpDesc`) -/

/-- Stratified semantic family tag (`<= 12` families keeps top-level wrapper
small and avoids quadratic elaboration). -/
inductive FamilyId where
  | baseAlu
  | controlFlow
  | memLoadStore
  | atomics
  | simd128
  | vector
  | crypto
  | privTraps
  | system

/-- Verification Safety Profile tier used by bounded admission gates. -/
inductive VspTier where
  | vsp0
  | vsp1
  | vsp2
  | banned

/-- Flat `O(1)` instruction metadata record decoupled from semantic AST size.
-/
structure OpDesc where
  opcodeId : Nat
  family : FamilyId
  vspTier : VspTier
  ctSafe : Bool
  hasUndefFlags : Bool
  isBranch : Bool
  isMem : Bool
  isLockable : Bool

/-- Default fail-closed banned descriptor for unsupported encodings. -/
@[expose] def OpDesc.bannedDefault : OpDesc :=
  { opcodeId := 0
  , family := .system
  , vspTier := .banned
  , ctSafe := false
  , hasUndefFlags := true
  , isBranch := false
  , isMem := false
  , isLockable := false }

/-- Coherence law binding the flat `OpDesc` metadata table to each instruction's
stratified semantic family. -/
@[expose] def DescCoherent {Insn : Type}
    (familyOf : Insn → FamilyId) (descOf : Insn → OpDesc) : Prop :=
  ∀ i, (descOf i).family = familyOf i

/-! ## 5. Parametric Flag/Mask Liveness Algebra (`MaskAlgebra`) -/

/-- ISA-parametric status/flag mask algebra for backward dead-mask collapse.
Instantiates to 6-bit `RFlags` (x86-64/i686), 4-bit `NZCV` (AArch64), or `Unit`
(RISC-V). -/
structure MaskAlgebra (MaskVal MaskBits : Type) where
  empty : MaskBits
  union : MaskBits → MaskBits → MaskBits
  andNot : MaskBits → MaskBits → MaskBits
  disjoint : MaskBits → MaskBits → Bool
  agree : MaskBits → MaskVal → MaskVal → Prop
  agree_empty : ∀ f1 f2, agree empty f1 f2
  agree_refl : ∀ m f, agree m f f
  agree_sub_left : ∀ m1 m2 f1 f2, agree (union m1 m2) f1 f2 → agree m1 f1 f2
  agree_sub_right : ∀ m1 m2 f1 f2, agree (union m1 m2) f1 f2 → agree m2 f1 f2

/-- Abstract per-instruction flag/mask effect summary. -/
structure MaskEffect (MaskBits : Type) where
  readMask : MaskBits
  definedMask : MaskBits
  undefMask : MaskBits

/-- Backward dead-mask liveness step over one instruction summary. -/
@[expose] def backwardMaskStep {MaskVal MaskBits : Type}
    (alg : MaskAlgebra MaskVal MaskBits)
    (eff : MaskEffect MaskBits) (liveOut : MaskBits) : Option MaskBits :=
  if alg.disjoint liveOut eff.undefMask then
    some (alg.union eff.readMask
      (alg.andNot liveOut (alg.union eff.definedMask eff.undefMask)))
  else
    none

/-- Backward dead-mask collapse across a straight-line instruction list. -/
@[expose] noncomputable def backwardMaskCollapse {MaskVal MaskBits : Type}
    (alg : MaskAlgebra MaskVal MaskBits)
    (effs : List (MaskEffect MaskBits)) (liveOut : MaskBits) : Option MaskBits :=
  List.foldr
    (fun eff acc =>
      match acc with
      | none => none
      | some liveAfter => backwardMaskStep alg eff liveAfter)
    (some liveOut)
    effs

/-- Single-step mask transfer soundness: given a flag transition relation
`stepRel : MaskVal → MaskVal → Prop`, if `stepRel` preserves agreement on
`liveOut` whenever `liveOut` is disjoint from `eff.undefMask` and inputs agree
on `readMask` and preserved bits, then agreement on `liveIn` guarantees
agreement on `liveOut` across any two valid transitions `f1 → f1'` and
`f2 → f2'`. -/
theorem backwardMaskStep_sound {MaskVal MaskBits : Type}
    (alg : MaskAlgebra MaskVal MaskBits)
    (eff : MaskEffect MaskBits)
    (stepRel : MaskVal → MaskVal → Prop)
    (liveIn liveOut : MaskBits)
    (hStep : backwardMaskStep alg eff liveOut = some liveIn)
    (stepOk : ∀ f1 f2 f1' f2',
      alg.disjoint liveOut eff.undefMask = true →
      alg.agree eff.readMask f1 f2 →
      alg.agree (alg.andNot liveOut (alg.union eff.definedMask eff.undefMask))
        f1 f2 →
      stepRel f1 f1' →
      stepRel f2 f2' →
      alg.agree liveOut f1' f2')
    (f1 f2 f1' f2' : MaskVal)
    (hIn : alg.agree liveIn f1 f2)
    (hRel1 : stepRel f1 f1')
    (hRel2 : stepRel f2 f2') :
    alg.agree liveOut f1' f2' := by
  dsimp only [backwardMaskStep] at hStep
  cases hDisj : alg.disjoint liveOut eff.undefMask with
  | false =>
    rw [hDisj] at hStep
    nomatch hStep
  | true =>
    rw [hDisj] at hStep
    cases hStep
    exact stepOk f1 f2 f1' f2' hDisj
      (alg.agree_sub_left _ _ _ _ hIn)
      (alg.agree_sub_right _ _ _ _ hIn)
      hRel1 hRel2

/-- Trivial `Unit` flag algebra for flagless ISAs (RISC-V). -/
@[expose] def unitMaskAlgebra : MaskAlgebra Unit Unit where
  empty := ()
  union _ _ := ()
  andNot _ _ := ()
  disjoint _ _ := true
  agree _ _ _ := True
  agree_empty _ _ := True.intro
  agree_refl _ _ := True.intro
  agree_sub_left _ _ _ _ _ := True.intro
  agree_sub_right _ _ _ _ _ := True.intro

/-! ## 6. Core Parametric `IsaSpec` and Universal Transfer Theorems -/

/-- Core parametric ISA specification record over register state `Regs`, memory
state `Mem`, stratified instruction `Insn`, and demonic choice `Choice`. -/
structure IsaSpec (Regs Mem Insn Choice : Type) where
  decodeTotal : List Nat → DecodeResult Insn
  opDescOf : Insn → OpDesc
  validChoice : Regs → Insn → Choice → Prop
  choiceNonEmpty : ∀ r i, ∃ c, validChoice r i c
  evalTree : Regs → Insn → Choice →
    EffectTree (StepOutcome Regs × List LeakObs)
  memHandler : MemHandler Mem

/-- Evaluates one instruction against `(Regs × Mem)` by folding `evalTree`
through `memHandler`. -/
@[expose] def evalStep {Regs Mem Insn Choice : Type}
    (spec : IsaSpec Regs Mem Insn Choice)
    (s : Regs × Mem) (i : Insn) (c : Choice) :
    StepOutcome (Regs × Mem) × List AccessEvent × List LeakObs :=
  let res := runEffectTree spec.memHandler s.2 (spec.evalTree s.1 i c)
  let out :=
    match res.1.1 with
    | .step r' => .step (r', res.2.1)
    | .trap code => .trap code
    | .halted ret => .halted ret
    | .fault k => .fault k
  (out, res.2.2, res.1.2)

/-- Demonic 1-safety step predicate over any `IsaSpec`. -/
@[expose] def SoftwareStepSafe {Regs Mem Insn Choice : Type}
    (spec : IsaSpec Regs Mem Insn Choice) (post : Regs × Mem → Prop)
    (s : Regs × Mem) (i : Insn) : Prop :=
  ∀ c, spec.validChoice s.1 i c →
    match (evalStep spec s i c).1 with
    | .step s' => post s'
    | .trap _ => True
    | .halted _ => True
    | .fault _ => False

/-- Non-faulting architectural specification contract at `(s, i)`: every valid
demonic choice yields `.step`, `.trap`, or `.halted` rather than a fail-closed
`.fault`. -/
@[expose] def SpecNonFaulting {Regs Mem Insn Choice : Type}
    (spec : IsaSpec Regs Mem Insn Choice)
    (s : Regs × Mem) (i : Insn) : Prop :=
  ∀ c, spec.validChoice s.1 i c →
    match (evalStep spec s i c).1 with
    | .step _ => True
    | .trap _ => True
    | .halted _ => True
    | .fault _ => False

theorem specNonFaulting_of_softwareStepSafe {Regs Mem Insn Choice : Type}
    (spec : IsaSpec Regs Mem Insn Choice) (post : Regs × Mem → Prop)
    (s : Regs × Mem) (i : Insn)
    (hSafe : SoftwareStepSafe spec post s i) :
    SpecNonFaulting spec s i := by
  intro c hc
  have h := hSafe c hc
  cases hOut : (evalStep spec s i c).1 with
  | step _ => exact True.intro
  | trap _ => exact True.intro
  | halted _ => exact True.intro
  | fault _ =>
    rw [hOut] at h
    exact h

/-- One-way hardware-to-spec refinement (`I_hw ⊆ I_spec` on all non-faulting
architectural states `SpecNonFaulting spec s i`). Real silicon is unconstrained
on states where the specification fails closed with `.fault` (such as
`CONSTRAINED UNPREDICTABLE` or unaligned atomic accesses). -/
@[expose] def HardwareRefinesSpec {Regs Mem Insn Choice : Type}
    (spec : IsaSpec Regs Mem Insn Choice)
    (hwObs : Regs × Mem → Insn →
      StepOutcome (Regs × Mem) × List AccessEvent × List LeakObs) : Prop :=
  ∀ s i, SpecNonFaulting spec s i →
    ∃ c, spec.validChoice s.1 i c ∧ evalStep spec s i c = hwObs s i

/-- **Universal Safety Transfer
(`silicon_safe_of_hardwareRefines_and_softwareSafe`):** Any concrete hardware
observation refining `spec` inherits `SoftwareStepSafe` for every ISA. -/
theorem silicon_safe_of_hardwareRefines_and_softwareSafe
    {Regs Mem Insn Choice : Type}
    (spec : IsaSpec Regs Mem Insn Choice)
    (hwObs : Regs × Mem → Insn →
      StepOutcome (Regs × Mem) × List AccessEvent × List LeakObs)
    (post : Regs × Mem → Prop) (s : Regs × Mem) (i : Insn)
    (hRef : HardwareRefinesSpec spec hwObs)
    (hSafe : SoftwareStepSafe spec post s i) :
    match (hwObs s i).1 with
    | .step s' => post s'
    | .trap _ => True
    | .halted _ => True
    | .fault _ => False := by
  have ⟨c, hcValid, hcEq⟩ :=
    hRef s i (specNonFaulting_of_softwareStepSafe spec post s i hSafe)
  have hC := hSafe c hcValid
  rw [← hcEq]
  exact hC

/-- Dual-choice constant-time noninterference (`DualChoiceLeakNI`) over any
`IsaSpec`. -/
@[expose] def DualChoiceLeakNI {Regs Mem Insn Choice Pub : Type}
    (spec : IsaSpec Regs Mem Insn Choice)
    (pubProj : Regs × Mem → Pub) (s1 s2 : Regs × Mem) (i : Insn) : Prop :=
  pubProj s1 = pubProj s2 →
  ∀ c1 c2, spec.validChoice s1.1 i c1 → spec.validChoice s2.1 i c2 →
    (evalStep spec s1 i c1).2.2 = (evalStep spec s2 i c2).2.2

/-- **Universal Leakage Noninterference Transfer
(`hw_leak_ni_of_dualChoiceLeakNI`):** Hardware leakage noninterference
transfers across arbitrary refining silicon on non-faulting states. -/
theorem hw_leak_ni_of_dualChoiceLeakNI
    {Regs Mem Insn Choice Pub : Type}
    (spec : IsaSpec Regs Mem Insn Choice)
    (hwObs : Regs × Mem → Insn →
      StepOutcome (Regs × Mem) × List AccessEvent × List LeakObs)
    (pubProj : Regs × Mem → Pub) (s1 s2 : Regs × Mem) (i : Insn)
    (hRef : HardwareRefinesSpec spec hwObs)
    (hNF1 : SpecNonFaulting spec s1 i)
    (hNF2 : SpecNonFaulting spec s2 i)
    (hNI : DualChoiceLeakNI spec pubProj s1 s2 i)
    (hPub : pubProj s1 = pubProj s2) :
    (hwObs s1 i).2.2 = (hwObs s2 i).2.2 := by
  have ⟨c1, hv1, heq1⟩ := hRef s1 i hNF1
  have ⟨c2, hv2, heq2⟩ := hRef s2 i hNF2
  have hLeak := hNI hPub c1 c2 hv1 hv2
  rw [← heq1, ← heq2]
  exact hLeak

/-- **Prefix Uniqueness Gate (`PrefixUniqueDecode`):** If a byte stream
decodes to `(insn, len)`, then `0 < len ≤ xs.length` and replacing any suffix
past `len` yields the exact same `(insn, len)`. -/
@[expose] def PrefixUniqueDecode {Insn : Type}
    (decode : List Nat → DecodeResult Insn) : Prop :=
  ∀ xs insn len ys,
    decode xs = .ok insn len →
    0 < len ∧ len ≤ xs.length ∧ decode (listTake len xs ++ ys) = .ok insn len

/-- Generic 1..5-byte prefix-free cascade decoder (`0` `._unsafe_rec`, `0`
`_sparseCasesOn`). Every concrete byte decoder built with `lenCascade5`
automatically satisfies `PrefixUniqueDecode`. -/
@[expose] def lenCascade5 {Insn : Type}
    (f1 : Nat → Option Insn)
    (f2 : Nat → Nat → Option Insn)
    (f3 : Nat → Nat → Nat → Option Insn)
    (f4 : Nat → Nat → Nat → Nat → Option Insn)
    (f5 : Nat → Nat → Nat → Nat → Nat → Option Insn)
    (xs : List Nat) : DecodeResult Insn :=
  match xs with
  | [] => .fault .ud
  | b0 :: t0 =>
    match f1 b0 with
    | some insn => .ok insn 1
    | none =>
      match t0 with
      | [] => .fault .ud
      | b1 :: t1 =>
        match f2 b0 b1 with
        | some insn => .ok insn 2
        | none =>
          match t1 with
          | [] => .fault .ud
          | b2 :: t2 =>
            match f3 b0 b1 b2 with
            | some insn => .ok insn 3
            | none =>
              match t2 with
              | [] => .fault .ud
              | b3 :: t3 =>
                match f4 b0 b1 b2 b3 with
                | some insn => .ok insn 4
                | none =>
                  match t3 with
                  | [] => .fault .ud
                  | b4 :: _ =>
                    match f5 b0 b1 b2 b3 b4 with
                    | some insn => .ok insn 5
                    | none => .fault .ud

/-- Universal `PrefixUniqueDecode` theorem for any 1..5-byte `lenCascade5`
decoder. -/
theorem prefixUnique_of_lenCascade5 {Insn : Type}
    (f1 : Nat → Option Insn)
    (f2 : Nat → Nat → Option Insn)
    (f3 : Nat → Nat → Nat → Option Insn)
    (f4 : Nat → Nat → Nat → Nat → Option Insn)
    (f5 : Nat → Nat → Nat → Nat → Nat → Option Insn) :
    PrefixUniqueDecode (lenCascade5 f1 f2 f3 f4 f5) := by
  intro xs insn len ys hDec
  cases xs with
  | nil => nomatch hDec
  | cons b0 t0 =>
    dsimp only [lenCascade5] at hDec
    cases h1 : f1 b0 with
    | some i1 =>
      rw [h1] at hDec
      cases hDec
      refine ⟨by decide, Nat.succ_le_succ (Nat.zero_le _), ?_⟩
      dsimp only [listTake, List.cons_append, List.nil_append, lenCascade5]
      rw [h1]
    | none =>
      rw [h1] at hDec
      cases t0 with
      | nil => nomatch hDec
      | cons b1 t1 =>
        dsimp only at hDec
        cases h2 : f2 b0 b1 with
        | some i2 =>
          rw [h2] at hDec
          cases hDec
          refine ⟨by decide,
            Nat.succ_le_succ (Nat.succ_le_succ (Nat.zero_le _)), ?_⟩
          dsimp only [listTake, List.cons_append, List.nil_append, lenCascade5]
          rw [h1]
          dsimp only
          rw [h2]
        | none =>
          rw [h2] at hDec
          cases t1 with
          | nil => nomatch hDec
          | cons b2 t2 =>
            dsimp only at hDec
            cases h3 : f3 b0 b1 b2 with
            | some i3 =>
              rw [h3] at hDec
              cases hDec
              refine ⟨by decide,
                Nat.succ_le_succ (Nat.succ_le_succ
                  (Nat.succ_le_succ (Nat.zero_le _))), ?_⟩
              dsimp only [listTake, List.cons_append, List.nil_append,
                lenCascade5]
              rw [h1]; dsimp only; rw [h2]; dsimp only; rw [h3]
            | none =>
              rw [h3] at hDec
              cases t2 with
              | nil => nomatch hDec
              | cons b3 t3 =>
                dsimp only at hDec
                cases h4 : f4 b0 b1 b2 b3 with
                | some i4 =>
                  rw [h4] at hDec
                  cases hDec
                  refine ⟨by decide,
                    Nat.succ_le_succ (Nat.succ_le_succ
                      (Nat.succ_le_succ (Nat.succ_le_succ (Nat.zero_le _)))), ?_⟩
                  dsimp only [listTake, List.cons_append, List.nil_append,
                    lenCascade5]
                  rw [h1]; dsimp only; rw [h2]; dsimp only; rw [h3]
                  dsimp only; rw [h4]
                | none =>
                  rw [h4] at hDec
                  cases t3 with
                  | nil => nomatch hDec
                  | cons b4 t4 =>
                    dsimp only at hDec
                    cases h5 : f5 b0 b1 b2 b3 b4 with
                    | none => rw [h5] at hDec; nomatch hDec
                    | some i5 =>
                      rw [h5] at hDec
                      cases hDec
                      refine ⟨by decide,
                        Nat.succ_le_succ (Nat.succ_le_succ
                          (Nat.succ_le_succ (Nat.succ_le_succ
                            (Nat.succ_le_succ (Nat.zero_le _))))), ?_⟩
                      dsimp only [listTake, List.cons_append, List.nil_append,
                        lenCascade5]
                      rw [h1]; dsimp only; rw [h2]; dsimp only; rw [h3]
                      dsimp only; rw [h4]; dsimp only; rw [h5]

/-- Fixed 4-byte little-endian decoder wrapper (`0` `._unsafe_rec`, fails
closed on `< 4` bytes or any byte `≥ 256`). -/
@[expose] def fixed4Decode {Insn : Type} (fWord : Nat → Option Insn)
    (xs : List Nat) : DecodeResult Insn :=
  lenCascade5
    (fun _ => none)
    (fun _ _ => none)
    (fun _ _ _ => none)
    (fun b0 b1 b2 b3 =>
      if Nat.blt b0 256 && Nat.blt b1 256 &&
         Nat.blt b2 256 && Nat.blt b3 256 then
        fWord (leU32 b0 b1 b2 b3)
      else none)
    (fun _ _ _ _ _ => none)
    xs

theorem prefixUnique_of_fixed4 {Insn : Type} (fWord : Nat → Option Insn) :
    PrefixUniqueDecode (fixed4Decode fWord) :=
  prefixUnique_of_lenCascade5 _ _ _ _ _

end Anneal.IsaCore

end
