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
public import Init.Data.UInt.BasicAux
public import Anneal.WmmIsa.EffectModel

@[expose] public section

namespace Anneal.WmmIsa.RiscvDecode

open Anneal.WmmIsa

/-!
# RISC-V 64 WMM-ISA Decoder & Effect Semantics

Pass-1-pure (`prelude` + `Init.*` + `Anneal.WmmIsa.EffectModel`, zero `sorry`,
`allowedTheoryTacticKinds` only) decoder and `EffectTree` semantics for RISC-V
weak-memory primitives:

1. **Exact `RV64I` `LW` Sign-Extension (`sext32To64`):** Sign-extends 32-bit
   loads (`LW`, `LR.W`, `AMO*.W`, `AMOCAS.W`) to 64 bits
   (`0x80000000 -> 0xFFFFFFFF80000000`, `0x7FFFFFFF -> 0x000000007FFFFFFF`).
2. **Fail-Closed `FENCE` (`fm`, `pred`, `succ`):** Accepts `fm = 0b0000` and
   `fm = 0b1000` with `pred = rw, succ = rw` (`fence.tso`, `0x8330000f`), and
   fails closed (`none`) on any reserved `fm` (e.g., `0x5330000f`).
3. **Single Atomic `EffectReq.rmwMem` + `Zacas` `failAttr` + `AMO rd=x0`:**
   Emits one indivisible `rmwMem` for `AMO*` and `AMOCAS.{W,D}`, strips `.rl`
   on `Zacas` failure (`failAttr := .rvOrder aq false`), and preserves
   `.aq`/`.rl`
   when `rd = x0`.
4. **Trap-Return Reservation Retention (`SRET`/`MRET`):** Per the RISC-V
   privileged specification, `xRET` may clear an outstanding reservation but is
   not required to; the model conservatively retains `reserved` across `xret`
   (`invalidateOnXret = false`, a superset of behaviors), so software must use
   a dummy `SC` (`REG_SC`) to guarantee clearing.
-/

/-! ## 1. Bitfield, Sign-Extension, and State Primitives -/

/-- Exact 12-bit signed immediate extension to 64 bits. -/
def sext12To64 (imm12 : Nat) : UInt64 :=
  let v := Nat.mod imm12 4096
  if v >= 2048 then
    UInt64.ofNat (0xFFFFFFFFFFFFF000 + v)
  else
    UInt64.ofNat v

/-- Exact 32-bit to 64-bit sign extension (`RV64I` `LW`, `.W` atomics). -/
def sext32To64 (w : UInt32) : UInt64 :=
  if w.toNat >= 0x80000000 then
    UInt64.ofNat (0xFFFFFFFF00000000 + w.toNat)
  else
    w.toUInt64

theorem sext32To64_signBit :
    sext32To64 0x80000000 = 0xFFFFFFFF80000000 := rfl

theorem sext32To64_nonneg :
    sext32To64 0x7FFFFFFF = 0x000000007FFFFFFF := rfl

/-- Zero-extends the low 32 bits of a 64-bit value (`LWU`). -/
def zext32To64 (v : UInt64) : UInt64 :=
  v.toUInt32.toUInt64

/-- Extend a 32- or 64-bit loaded word according to `w32`. -/
def extendLoadedWord (w32 : Bool) (v : UInt64) : UInt64 :=
  if w32 then sext32To64 v.toUInt32 else v

/-- RISC-V 64 architectural state with `SysState` and trap-return targets. -/
structure RvState where
  gprs : Nat → UInt64
  pc : UInt64
  sepc : UInt64 := 0
  mepc : UInt64 := 0
  sys : SysState

/-- Initial RISC-V `SysState` (`invalidateOnXret := false`, conservatively
retaining any reservation across `xRET` since clearing is not required by the
RISC-V privileged specification). -/
def initRvSysState : SysState :=
  { tlbEntries := []
  , xAddrs := []
  , reserved := none
  , invalidateOnXret := false }

/-- Read architectural register `r` with `x0` hardwired to zero. -/
def readReg (s : RvState) (r : Nat) : UInt64 :=
  if Nat.beq r 0 then 0 else s.gprs r

/-- Write architectural register `r`, discarding writes to `x0`. -/
def writeReg (s : RvState) (r : Nat) (v : UInt64) : RvState :=
  if Nat.beq r 0 then s
  else
    { s with
      gprs := fun r' =>
        if Nat.beq r' r then v else s.gprs r' }

theorem writeReg_x0_eq (s : RvState) (v : UInt64) :
    writeReg s 0 v = s := rfl

/-- Exact 64-bit modular addition via `Init.Data.UInt.BasicAux`. -/
def rvAdd64 (a b : UInt64) : UInt64 :=
  UInt64.ofNat (a.toNat + b.toNat)

def advancePc (s : RvState) (step : UInt64) : RvState :=
  { s with pc := rvAdd64 s.pc step }

/-! ## 2. WMM-Relevant RISC-V Instruction AST & Fail-Closed Decoder -/

/-- WMM-ISA RISC-V 64 instruction subset covering scalar loads/stores,
`FENCE`/`FENCE.TSO`/`FENCE.I`, `Zalrsc` (`LR`/`SC`), `Zaamo` (`AMO*`), `Zacas`
(`AMOCAS.{W,D}`), and privileged `SRET`/`MRET`. -/
inductive RvWmmInsn where
  | lw (rd rs1 imm12 : Nat)
  | lwu (rd rs1 imm12 : Nat)
  | ld (rd rs1 imm12 : Nat)
  | sw (rs2 rs1 imm12 : Nat)
  | sd (rs2 rs1 imm12 : Nat)
  | lr (w32 : Bool) (rd rs1 : Nat) (aq rl : Bool)
  | sc (w32 : Bool) (rd rs2 rs1 : Nat) (aq rl : Bool)
  | amo (op : RmwOp) (w32 : Bool) (rd rs2 rs1 : Nat) (aq rl : Bool)
  | amocas (w32 : Bool) (rd rs2 rs1 : Nat) (aq rl : Bool)
  | fence (fm pred succ : UInt8)
  | fenceI
  | sret
  | mret

/-- Structural equality on `RvWmmInsn`. -/
def RvWmmInsn.beq (a b : RvWmmInsn) : Bool :=
  match a, b with
  | .lw rd1 rs1 a1, .lw rd2 rs2 a2 =>
    Nat.beq rd1 rd2 && Nat.beq rs1 rs2 && Nat.beq a1 a2
  | .lwu rd1 rs1 a1, .lwu rd2 rs2 a2 =>
    Nat.beq rd1 rd2 && Nat.beq rs1 rs2 && Nat.beq a1 a2
  | .ld rd1 rs1 a1, .ld rd2 rs2 a2 =>
    Nat.beq rd1 rd2 && Nat.beq rs1 rs2 && Nat.beq a1 a2
  | .sw r1 s1 a1, .sw r2 s2 a2 =>
    Nat.beq r1 r2 && Nat.beq s1 s2 && Nat.beq a1 a2
  | .sd r1 s1 a1, .sd r2 s2 a2 =>
    Nat.beq r1 r2 && Nat.beq s1 s2 && Nat.beq a1 a2
  | .lr w1 rd1 s1 aq1 rl1, .lr w2 rd2 s2 aq2 rl2 =>
    (w1 == w2) && Nat.beq rd1 rd2 && Nat.beq s1 s2 &&
    (aq1 == aq2) && (rl1 == rl2)
  | .sc w1 rd1 r1 s1 aq1 rl1, .sc w2 rd2 r2 s2 aq2 rl2 =>
    (w1 == w2) && Nat.beq rd1 rd2 && Nat.beq r1 r2 &&
    Nat.beq s1 s2 && (aq1 == aq2) && (rl1 == rl2)
  | .amo op1 w1 rd1 r1 s1 aq1 rl1, .amo op2 w2 rd2 r2 s2 aq2 rl2 =>
    RmwOp.beq op1 op2 && (w1 == w2) && Nat.beq rd1 rd2 &&
    Nat.beq r1 r2 && Nat.beq s1 s2 && (aq1 == aq2) && (rl1 == rl2)
  | .amocas w1 rd1 r1 s1 aq1 rl1, .amocas w2 rd2 r2 s2 aq2 rl2 =>
    (w1 == w2) && Nat.beq rd1 rd2 && Nat.beq r1 r2 &&
    Nat.beq s1 s2 && (aq1 == aq2) && (rl1 == rl2)
  | .fence fm1 p1 s1, .fence fm2 p2 s2 =>
    Nat.beq fm1.toNat fm2.toNat &&
    Nat.beq p1.toNat p2.toNat &&
    Nat.beq s1.toNat s2.toNat
  | .fenceI, .fenceI => true
  | .sret, .sret => true
  | .mret, .mret => true
  | _, _ => false

/-- Little-endian 32-bit word from four bytes. -/
def leU32 (b0 b1 b2 b3 : UInt8) : UInt32 :=
  UInt32.ofNat
    (b0.toNat + 256 * (b1.toNat + 256 * (b2.toNat + 256 * b3.toNat)))

/-- Decode a 32-bit `FENCE` instruction, failing closed on any unsupported
`fm` field. -/
def decodeRvFenceWord (w : UInt32) : Option RvWmmInsn :=
  let wn := w.toNat
  if Nat.beq wn 0x0000100F then
    some .fenceI
  else if Nat.beq (Nat.mod wn 1048576) 0x0000F then
    let fm := UInt8.ofNat (Nat.div wn 268435456)
    let pred := UInt8.ofNat (Nat.mod (Nat.div wn 16777216) 16)
    let succ := UInt8.ofNat (Nat.mod (Nat.div wn 1048576) 16)
    if isValidRvFenceFields fm pred succ then
      some (.fence fm pred succ)
    else
      none
  else
    none

/-- Decode a 32-bit little-endian RISC-V instruction word. -/
def decodeRv32Wmm (w : UInt32) : Option RvWmmInsn :=
  let wn := w.toNat
  let opcode := Nat.mod wn 128
  let rd := Nat.mod (Nat.div wn 128) 32
  let funct3 := Nat.mod (Nat.div wn 4096) 8
  let rs1 := Nat.mod (Nat.div wn 32768) 32
  let rs2 := Nat.mod (Nat.div wn 1048576) 32
  let funct7 := Nat.div wn 33554432
  let imm12I := Nat.div wn 1048576
  let imm12S := funct7 * 32 + rd
  if Nat.beq wn 0x10200073 then
    some .sret
  else if Nat.beq wn 0x30200073 then
    some .mret
  else if Nat.beq opcode 0x03 then
    if Nat.beq funct3 2 then some (.lw rd rs1 imm12I)
    else if Nat.beq funct3 3 then some (.ld rd rs1 imm12I)
    else if Nat.beq funct3 6 then some (.lwu rd rs1 imm12I)
    else none
  else if Nat.beq opcode 0x23 then
    if Nat.beq funct3 2 then some (.sw rs2 rs1 imm12S)
    else if Nat.beq funct3 3 then some (.sd rs2 rs1 imm12S)
    else none
  else if Nat.beq opcode 0x0F then
    decodeRvFenceWord w
  else if Nat.beq opcode 0x2F && (Nat.beq funct3 2 || Nat.beq funct3 3) then
    let w32 := Nat.beq funct3 2
    let funct5 := Nat.div funct7 4
    let aq := Nat.beq (Nat.mod (Nat.div funct7 2) 2) 1
    let rl := Nat.beq (Nat.mod funct7 2) 1
    if Nat.beq funct5 0x02 && Nat.beq rs2 0 then
      some (.lr w32 rd rs1 aq rl)
    else if Nat.beq funct5 0x03 then
      some (.sc w32 rd rs2 rs1 aq rl)
    else if Nat.beq funct5 0x00 then
      some (.amo .add w32 rd rs2 rs1 aq rl)
    else if Nat.beq funct5 0x01 then
      some (.amo .swp w32 rd rs2 rs1 aq rl)
    else if Nat.beq funct5 0x04 then
      some (.amo .eor w32 rd rs2 rs1 aq rl)
    else if Nat.beq funct5 0x08 then
      some (.amo .set w32 rd rs2 rs1 aq rl)
    else if Nat.beq funct5 0x05 then
      some (.amocas w32 rd rs2 rs1 aq rl)
    else
      none
  else
    none

/-- Decode a 4-byte little-endian RISC-V instruction stream prefix. -/
def decodeRvWmmBytes : List UInt8 → Option (RvWmmInsn × List UInt8)
  | b0 :: b1 :: b2 :: b3 :: rest =>
    if Nat.beq (Nat.mod b0.toNat 4) 3 then
      match decodeRv32Wmm (leU32 b0 b1 b2 b3) with
      | some ins => some (ins, rest)
      | none => none
    else
      none
  | _ => none

/-! ## 3. EffectTree Lowering & Invariant Theorems -/

def widthOfW32 (w32 : Bool) : Nat :=
  if w32 then 4 else 8

/-- RISC-V A-extension `LR` ordering normalization: `LR.rl` (`aq = false`,
`rl = true`) is not guaranteed stronger than unordered; `aq` (and `rl` when
paired with `aq`) carries ordering. -/
def rvLrAccessAttr (aq rl : Bool) : AccessAttr :=
  .rvOrder aq (aq && rl)

/-- RISC-V A-extension `SC` ordering normalization: `SC.aq` (`aq = true`,
`rl = false`) is not guaranteed stronger than unordered; `rl` (and `aq` when
paired with `rl`) carries ordering. -/
def rvScAccessAttr (aq rl : Bool) : AccessAttr :=
  .rvOrder (aq && rl) rl

/-- Execute one decoded `RvWmmInsn` into an `EffectTree (IsaOutcome RvState)`.
Single-instruction AMOs and `AMOCAS` emit one `EffectReq.rmwMem` with explicit
`failAttr` (`Zacas` strips `.rl` on failure) and preserve `.aq`/`.rl` even when
`rd = x0`. `LR.rl` without `aq` and `SC.aq` without `rl` normalize to their
guaranteed architecture ordering. `SRET`/`MRET` jump to `sepc`/`mepc` and
respect `s.sys.invalidateOnXret`. -/
def evalRvWmmTree (s : RvState) : RvWmmInsn → EffectTree (IsaOutcome RvState)
  | .lw rd rs1 imm12 =>
    let addr := rvAdd64 (readReg s rs1) (sext12To64 imm12)
    .call (.readMem addr 4 .plain DepTag.none) fun resp =>
      .pure (.step (advancePc (writeReg s rd (sext32To64 resp.toUInt32)) 4))
  | .lwu rd rs1 imm12 =>
    let addr := rvAdd64 (readReg s rs1) (sext12To64 imm12)
    .call (.readMem addr 4 .plain DepTag.none) fun resp =>
      .pure (.step (advancePc (writeReg s rd (zext32To64 resp)) 4))
  | .ld rd rs1 imm12 =>
    let addr := rvAdd64 (readReg s rs1) (sext12To64 imm12)
    .call (.readMem addr 8 .plain DepTag.none) fun resp =>
      .pure (.step (advancePc (writeReg s rd resp) 4))
  | .sw rs2 rs1 imm12 =>
    let addr := rvAdd64 (readReg s rs1) (sext12To64 imm12)
    let val := zext32To64 (readReg s rs2)
    .call (.writeMem addr 4 val .plain DepTag.none) fun _ =>
      .pure (.step (advancePc s 4))
  | .sd rs2 rs1 imm12 =>
    let addr := rvAdd64 (readReg s rs1) (sext12To64 imm12)
    let val := readReg s rs2
    .call (.writeMem addr 8 val .plain DepTag.none) fun _ =>
      .pure (.step (advancePc s 4))
  | .lr w32 rd rs1 aq rl =>
    let addr := readReg s rs1
    let w := widthOfW32 w32
    match isNaturallyAligned addr w with
    | false => .pure (.fault .unaligned)
    | true =>
      .call (.lrRead addr w (rvLrAccessAttr aq rl) DepTag.none) fun resp =>
        let s1 := writeReg s rd (extendLoadedWord w32 resp)
        let s2 := { s1 with sys := { s1.sys with reserved := some (addr, w) } }
        .pure (.step (advancePc s2 4))
  | .sc w32 rd rs2 rs1 aq rl =>
    let addr := readReg s rs1
    let val := if w32 then zext32To64 (readReg s rs2) else readReg s rs2
    let w := widthOfW32 w32
    match isNaturallyAligned addr w with
    | false => .pure (.fault .unaligned)
    | true =>
      match s.sys.reserved with
      | none =>
        let s1 := writeReg s rd 1
        let s2 := { s1 with sys := s1.sys.clearReservationDummySc }
        .pure (.step (advancePc s2 4))
      | some (rAddr, rWidth) =>
        match (rAddr == addr) && Nat.beq rWidth w with
        | true =>
          .call (.scWrite addr w val (rvScAccessAttr aq rl) DepTag.none) fun ok =>
            let resReg : UInt64 := if ok then 0 else 1
            let s1 := writeReg s rd resReg
            let s2 := { s1 with sys := s1.sys.clearReservationDummySc }
            .pure (.step (advancePc s2 4))
        | false =>
          .pure (.fault .unsupported)
  | .amo op w32 rd rs2 rs1 aq rl =>
    let addr := readReg s rs1
    let arg := if w32 then zext32To64 (readReg s rs2) else readReg s rs2
    let w := widthOfW32 w32
    let ord := AccessAttr.rvOrder aq rl
    match isNaturallyAligned addr w with
    | false => .pure (.fault .unaligned)
    | true =>
      .call (.rmwMem addr w op arg ord ord DepTag.none) fun resp =>
        .pure (.step (advancePc (writeReg s rd (extendLoadedWord w32 resp.1)) 4))
  | .amocas w32 rd rs2 rs1 aq rl =>
    let addr := readReg s rs1
    let expected := if w32 then zext32To64 (readReg s rd) else readReg s rd
    let swapVal := if w32 then zext32To64 (readReg s rs2) else readReg s rs2
    let w := widthOfW32 w32
    let succAttr := AccessAttr.rvOrder aq rl
    let failAttr := AccessAttr.rvOrder aq false
    match isNaturallyAligned addr w with
    | false => .pure (.fault .unaligned)
    | true =>
      .call (.rmwMem addr w (.cas expected) swapVal succAttr failAttr DepTag.none)
        fun resp =>
          .pure (.step (advancePc (writeReg s rd (extendLoadedWord w32 resp.1)) 4))
  | .fence fm pred succ =>
    .call (.barrier (.rvFence fm pred succ)) fun _ =>
      .pure (.step (advancePc s 4))
  | .fenceI =>
    .call (.barrier .rvFenceI) fun _ =>
      .pure (.step (advancePc s 4))
  | .sret =>
    .call (.xret 1) fun _ =>
      .pure (.step { s with pc := s.sepc, sys := s.sys.applyXret })
  | .mret =>
    .call (.xret 3) fun _ =>
      .pure (.step { s with pc := s.mepc, sys := s.sys.applyXret })

/-- Extract the emitted `EffectReq` of any single-effect instruction tree. -/
def firstEffectReq {α : Type} : EffectTree α → Option EffectReq
  | .pure _ => none
  | .call req _ => some req

/-- `AMO` with `rd = x0` emits the exact same atomic `rmwMem` request (with
identical `.aq`/`.rl` ordering) as `AMO` with non-zero `rd`. -/
theorem amo_x0_retains_aq_rl (s : RvState) (op : RmwOp) (w32 : Bool)
    (rd rs2 rs1 : Nat) (aq rl : Bool) :
    firstEffectReq (evalRvWmmTree s (.amo op w32 0 rs2 rs1 aq rl)) =
    firstEffectReq (evalRvWmmTree s (.amo op w32 rd rs2 rs1 aq rl)) := by
  dsimp only [evalRvWmmTree, firstEffectReq]
  cases isNaturallyAligned (readReg s rs1) (widthOfW32 w32) <;> rfl

/-- `AMOCAS` preserves `.rl` on success and strips `.rl` on failure
(`Zacas` failure-ordering rule) when naturally aligned. -/
theorem amocas_failAttr_strips_rl (s : RvState) (w32 : Bool)
    (rd rs2 rs1 : Nat) (aq rl : Bool)
    (hAlign : isNaturallyAligned (readReg s rs1) (widthOfW32 w32) = true) :
    ∃ addr exp arg,
      firstEffectReq (evalRvWmmTree s (.amocas w32 rd rs2 rs1 aq rl)) =
      some (.rmwMem addr (widthOfW32 w32) (.cas exp) arg
        (.rvOrder aq rl) (.rvOrder aq false) DepTag.none) := by
  refine ⟨readReg s rs1,
    if w32 then zext32To64 (readReg s rd) else readReg s rd,
    if w32 then zext32To64 (readReg s rs2) else readReg s rs2, ?_⟩
  dsimp only [evalRvWmmTree, firstEffectReq]
  rw [hAlign]

/-- Constant memory handler returning `v` on scalar/LR reads for unit proofs. -/
def rvConstReadHandler (v : UInt64) : MemHandler Unit where
  handle m
    | .readMem _ _ _ _ => (v, m)
    | .writeMem _ _ _ _ _ => ((), m)
    | .rmwMem _ _ _ _ _ _ _ => ((v, v, true), m)
    | .lrRead _ _ _ _ => (v, m)
    | .scWrite _ _ _ _ _ => (true, m)
    | .barrier _ => ((), m)
    | .tlbOp _ _ => ((), m)
    | .cacheOp _ => ((), m)
    | .xret _ => ((), m)
    | .mmioRead _ _ => (v, m)
    | .mmioWrite _ _ _ => ((), m)

private theorem nat_beq_self : ∀ n : Nat, Nat.beq n n = true
  | 0 => rfl
  | n + 1 => nat_beq_self n

/-- Kernel-checked `LW` sign-extension on `0x80000000`. -/
theorem rv_lw_sign_extends_neg (s : RvState) (rd rs1 imm12 : Nat)
    (hrd : Nat.beq rd 0 = false) :
    ∃ s', (runEffectTree (rvConstReadHandler 0x0000000080000000) ()
        (evalRvWmmTree s (.lw rd rs1 imm12))).1 = .step s' ∧
      s'.gprs rd = 0xFFFFFFFF80000000 := by
  refine ⟨_, rfl, ?_⟩
  change (writeReg s rd (sext32To64 0x80000000)).gprs rd =
    0xFFFFFFFF80000000
  dsimp only [writeReg]
  rw [hrd]
  change (if Nat.beq rd rd then sext32To64 0x80000000 else s.gprs rd) =
    0xFFFFFFFF80000000
  rw [nat_beq_self rd]
  rfl

/-- `SRET` retains any active `LR/SC` reservation when `invalidateOnXret` is
`false` (`initRvSysState`). -/
theorem rv_sret_retains_reservation (s : RvState)
    (hRv : s.sys.invalidateOnXret = false)
    (res : Option (UInt64 × Nat)) (hRes : s.sys.reserved = res) :
    (s.sys.applyXret).reserved = res := by
  rw [← hRes]
  exact sysState_riscv_xret_retains_reservation s.sys hRv

/-- `REG_SC` dummy `SC` before `SRET` clears any active `LR/SC` reservation. -/
theorem rv_reg_sc_then_sret_clears (s : RvState) :
    ((s.sys.clearReservationDummySc).applyXret).reserved = none :=
  sysState_regSc_then_xret_clears s.sys

/-- `SRET` transfers control to `s.sepc` instead of falling through to
`pc + 4`. -/
theorem rv_sret_jumps_to_sepc (s : RvState) :
    (runEffectTree (rvConstReadHandler 0) () (evalRvWmmTree s .sret)).1 =
      .step { s with pc := s.sepc, sys := s.sys.applyXret } := rfl

/-- `MRET` transfers control to `s.mepc` instead of falling through to
`pc + 4`. -/
theorem rv_mret_jumps_to_mepc (s : RvState) :
    (runEffectTree (rvConstReadHandler 0) () (evalRvWmmTree s .mret)).1 =
      .step { s with pc := s.mepc, sys := s.sys.applyXret } := rfl

/-- RISC-V `LR.rl` (`aq = false, rl = true`) drops the unguaranteed `rl` bit
when naturally aligned. -/
theorem rv_lr_rl_only_drops_rl (s : RvState) (w32 : Bool) (rd rs1 : Nat)
    (hAlign : isNaturallyAligned (readReg s rs1) (widthOfW32 w32) = true) :
    firstEffectReq (evalRvWmmTree s (.lr w32 rd rs1 false true)) =
      some (.lrRead (readReg s rs1) (widthOfW32 w32) (.rvOrder false false)
        DepTag.none) := by
  dsimp only [evalRvWmmTree, firstEffectReq]
  rw [hAlign]
  rfl

/-- RISC-V `SC.aq` (`aq = true, rl = false`) with an active matching
`(addr, width)` reservation drops the unguaranteed `aq` bit when emitting
`.scWrite`. -/
theorem rv_sc_aq_only_drops_aq (s : RvState) (w32 : Bool) (rd rs2 rs1 : Nat)
    (hAlign : isNaturallyAligned (readReg s rs1) (widthOfW32 w32) = true) :
    let res : UInt64 × Nat := (readReg s rs1, widthOfW32 w32)
    let sRes : RvState := { s with sys := { s.sys with reserved := some res } }
    firstEffectReq (evalRvWmmTree sRes (.sc w32 rd rs2 rs1 true false)) =
      some (.scWrite (readReg s rs1) (widthOfW32 w32)
        (if w32 then zext32To64 (readReg s rs2) else readReg s rs2)
        (.rvOrder false false) DepTag.none) := by
  dsimp only [evalRvWmmTree, firstEffectReq]
  change firstEffectReq (match isNaturallyAligned (readReg s rs1) (widthOfW32 w32) with
    | false => _
    | true => match (readReg s rs1 == readReg s rs1) &&
          Nat.beq (widthOfW32 w32) (widthOfW32 w32) with
      | true => _
      | false => _) = _
  rw [hAlign, beq_self_eq_true, nat_beq_self]
  rfl

/-- RISC-V `LR.aqrl` (`aq = true, rl = true`) retains both ordering bits when
naturally aligned. -/
theorem rv_lr_aqrl_keeps_aqrl (s : RvState) (w32 : Bool) (rd rs1 : Nat)
    (hAlign : isNaturallyAligned (readReg s rs1) (widthOfW32 w32) = true) :
    firstEffectReq (evalRvWmmTree s (.lr w32 rd rs1 true true)) =
      some (.lrRead (readReg s rs1) (widthOfW32 w32) (.rvOrder true true)
        DepTag.none) := by
  dsimp only [evalRvWmmTree, firstEffectReq]
  rw [hAlign]
  rfl

/-- Clearing the reservation (e.g. via `REG_SC` before `SRET`) forces any
subsequent aligned `SC` to fail purely with status `1` and an empty effect trace
`[]` (emitting no `scWrite` memory effect). -/
theorem rv_reg_sc_then_sret_forces_sc_fail (s : RvState) (w32 : Bool)
    (rd rs2 rs1 : Nat) (aq rl : Bool) (hrd : Nat.beq rd 0 = false)
    (hAlign : isNaturallyAligned (readReg s rs1) (widthOfW32 w32) = true) :
    let s1 : RvState :=
      { s with sys := (s.sys.clearReservationDummySc).applyXret }
    firstEffectReq (evalRvWmmTree s1 (.sc w32 rd rs2 rs1 aq rl)) = none ∧
    ∃ s',
      AdmitsTrace (evalRvWmmTree s1 (.sc w32 rd rs2 rs1 aq rl)) [] (.step s') ∧
      (runEffectTree (rvConstReadHandler 0) ()
        (evalRvWmmTree s1 (.sc w32 rd rs2 rs1 aq rl))).1 = .step s' ∧
      s'.gprs rd = 1 := by
  have hResNone : ((s.sys.clearReservationDummySc).applyXret).reserved = none :=
    sysState_regSc_then_xret_clears s.sys
  let s1 : RvState :=
    { s with sys := (s.sys.clearReservationDummySc).applyXret }
  let sOut : RvState :=
    advancePc
      { writeReg s1 rd 1 with
        sys := (writeReg s1 rd 1).sys.clearReservationDummySc } 4
  have hTree :
      evalRvWmmTree s1 (.sc w32 rd rs2 rs1 aq rl) = .pure (.step sOut) := by
    dsimp only [evalRvWmmTree, s1, sOut]
    change (match isNaturallyAligned (readReg s rs1) (widthOfW32 w32) with
      | false => _
      | true => match ((s.sys.clearReservationDummySc).applyXret).reserved with
        | none => EffectTree.pure (IsaOutcome.step sOut)
        | some (_, _) => _) = EffectTree.pure (IsaOutcome.step sOut)
    rw [hAlign, hResNone]
  refine ⟨?_, sOut, ?_, ?_, ?_⟩
  · change firstEffectReq (evalRvWmmTree s1 (.sc w32 rd rs2 rs1 aq rl)) = none
    rw [hTree]; rfl
  · change AdmitsTrace (evalRvWmmTree s1 (.sc w32 rd rs2 rs1 aq rl)) [] (.step sOut)
    rw [hTree]; exact AdmitsTrace.pure _
  · change (runEffectTree (rvConstReadHandler 0) ()
        (evalRvWmmTree s1 (.sc w32 rd rs2 rs1 aq rl))).1 = .step sOut
    rw [hTree]; rfl
  · dsimp only [sOut, s1, advancePc, writeReg]
    rw [hrd]
    change (if Nat.beq rd rd then 1 else s.gprs rd) = 1
    rw [nat_beq_self rd]
    rfl

/-- Aligned `SC` with an active reservation whose address or width mismatches
fails closed (`.fault .unsupported`) rather than under-approximating
implementation-defined reservation-set granularity or `LR.W`/`SC.D` pairing. -/
theorem rv_sc_mismatched_reservation_faults (s : RvState) (w32 : Bool)
    (rd rs2 rs1 : Nat) (aq rl : Bool) (rAddr : UInt64) (rWidth : Nat)
    (hAlign : isNaturallyAligned (readReg s rs1) (widthOfW32 w32) = true)
    (hMismatch :
      ((rAddr == readReg s rs1) && Nat.beq rWidth (widthOfW32 w32)) = false) :
    evalRvWmmTree
      { s with sys := { s.sys with reserved := some (rAddr, rWidth) } }
      (.sc w32 rd rs2 rs1 aq rl) = .pure (.fault .unsupported) := by
  dsimp only [evalRvWmmTree]
  change (match isNaturallyAligned (readReg s rs1) (widthOfW32 w32) with
    | false => _
    | true => match (rAddr == readReg s rs1) &&
          Nat.beq rWidth (widthOfW32 w32) with
      | true => _
      | false => EffectTree.pure (IsaOutcome.fault IsaFault.unsupported)) =
    EffectTree.pure (IsaOutcome.fault IsaFault.unsupported)
  rw [hAlign, hMismatch]

/-- Same-address width mismatch (`LR.W` reservation of width `4` followed by
`SC.D` of width `8`) fails closed with `.fault .unsupported`. -/
theorem rv_sc_mismatched_width_reservation_faults :
    let s : RvState :=
      { gprs := fun _ => 0x1000, pc := 0, sepc := 0, mepc := 0,
        sys := { initRvSysState with reserved := some (0x1000, 4) } }
    evalRvWmmTree s (.sc false 10 11 12 true true) =
      .pure (.fault .unsupported) := rfl

/-- Misaligned `LR`/`SC`/`AMO`/`AMOCAS` raises `.fault .unaligned`. -/
theorem rv_lr_unaligned_faults (s : RvState) (w32 : Bool) (rd rs1 : Nat)
    (aq rl : Bool)
    (hMis : isNaturallyAligned (readReg s rs1) (widthOfW32 w32) = false) :
    evalRvWmmTree s (.lr w32 rd rs1 aq rl) = .pure (.fault .unaligned) := by
  dsimp only [evalRvWmmTree]
  rw [hMis]

end Anneal.WmmIsa.RiscvDecode

end
