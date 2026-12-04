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

namespace Anneal.WmmIsa.AArch64Decode

open Anneal.WmmIsa

/-!
# AArch64 WMM-ISA Decoder & Effect Semantics

Pass-1-pure (`prelude` + `Init.*` + `Anneal.WmmIsa.EffectModel`, zero `sorry`,
`allowedTheoryTacticKinds` only) decoder and `EffectTree` semantics for AArch64
memory-ordering primitives:

1. **Barriers & Hints:** `DMB` / `DSB` parameterized by shareable domain
   (`OSH` / `ISH` / `SY`) and access filter (`LD` / `ST` / `ALL`), failing
   closed on reserved `CRm` (`CRm mod 4 = 0`) and non-shareable `NSH`
   (`CRm 0b01xx`), plus `ISB`, `CLREX`, `YIELD`, and `ERET`
   (`invalidateOnXret = true`, jumping to `ELR`).
2. **Acquire / Release / RCPC & Byte Widths:** `LDAR*` (`.armAcqStrong`),
   `LDAPR*` (`.armAcqPc`), and `STLR*` (`.armRel`) preserving explicit byte
   widths `1`/`2`/`4`/`8` (`STLRB` vs. `STLRH` vs. `STLR`).
3. **LL/SC Exclusives (`LDAXR*`, `LDXR*`, `STLXR*`, `STXR*`):** `LDAXR WZR`
   retains `.armAcqStrong` (never downgraded to `.armLseNoRet`).
4. **`ARMv8.1-LSE` Atomics (`LDADD*`, `LDCLR*`, `LDEOR*`, `LDSET*`, `SWP*`,
   `CAS*`):** Single atomic `EffectReq.rmwMem`, tagging `Rt == 31` (`WZR`/`XZR`
   on `LD<op>`/`SWP`) with `AccessAttr.armLseNoRet rel` (preserving `rel` on
   `ST<op>L`), keeping acquire ordering on `CAS*` even when `Rs == 31` (per
   Arm ARM `C6.2.45`), rejecting `STXR`/`STLXR` register overlaps
   (`Rs == Rt` or `Rs == Rn` with `Rn != 31`) as
   `IsaFault.constrainedUnpredictable`, and failing closed on register-pair
   `CASP*` until 64/128-bit pair `rmwMem` support is added.
-/

/-! ## 1. Architectural Register File and Width Helpers -/

/-- AArch64 architectural state with separate `SP` (`31` as base) vs. `ZR`
(`31` as general-purpose source/dest), `ELR` trap-return target, and `SysState`.
-/
structure A64State where
  gprs : Nat → UInt64
  sp : UInt64
  pc : UInt64
  elr : UInt64 := 0
  sys : SysState

/-- Initial AArch64 `SysState` (`invalidateOnXret := true` per ARMv8 `ERET`). -/
def initA64SysState : SysState :=
  { tlbEntries := []
  , xAddrs := []
  , reserved := none
  , invalidateOnXret := true }

/-- Read general-purpose register `r` (`r = 31` reads `ZR = 0`). -/
def readGpr (s : A64State) (r : Nat) : UInt64 :=
  if Nat.beq r 31 then 0 else s.gprs r

/-- Read base address register `rn` (`rn = 31` reads `SP`). -/
def readBase (s : A64State) (rn : Nat) : UInt64 :=
  if Nat.beq rn 31 then s.sp else s.gprs rn

/-- Mask a 64-bit register value to `1`/`2`/`4`/`8` bytes. -/
def maskByWidth (width : Nat) (v : UInt64) : UInt64 :=
  if Nat.beq width 1 then UInt64.ofNat (Nat.mod v.toNat 256)
  else if Nat.beq width 2 then UInt64.ofNat (Nat.mod v.toNat 65536)
  else if Nat.beq width 4 then v.toUInt32.toUInt64
  else v

/-- Write general-purpose register `r` (`r = 31` discards writes to `ZR`),
zero-extending sub-64-bit writes (`B`/`H`/`W`). -/
def writeGpr (s : A64State) (r width : Nat) (v : UInt64) : A64State :=
  if Nat.beq r 31 then s
  else
    let masked := maskByWidth width v
    { s with
      gprs := fun r' =>
        if Nat.beq r' r then masked else s.gprs r' }

theorem writeGpr_zr_eq (s : A64State) (w : Nat) (v : UInt64) :
    writeGpr s 31 w v = s := rfl

def a64Add64 (a b : UInt64) : UInt64 :=
  UInt64.ofNat (a.toNat + b.toNat)

def advancePc (s : A64State) (step : UInt64) : A64State :=
  { s with pc := a64Add64 s.pc step }

/-- Convert 2-bit AArch64 `size` field (`0..3`) to byte width `1/2/4/8`. -/
def sizeToWidth (sz : Nat) : Nat :=
  if Nat.beq sz 0 then 1
  else if Nat.beq sz 1 then 2
  else if Nat.beq sz 2 then 4
  else 8

/-! ## 2. WMM-Relevant AArch64 Instruction AST & Decoder -/

/-- WMM-ISA AArch64 instruction subset (`DMB`/`DSB`/`ISB`/`CLREX`/`YIELD`/
`ERET`, `LDAR*`/`LDAPR*`/`STLR*`, `LDAXR*`/`LDXR*`/`STLXR*`/`STXR*`, and
`ARMv8.1-LSE` `LD<OP>*`/`SWP*`/`CAS*`; `CASP*` fails closed until register-pair
`rmwMem` support is added). -/
inductive A64WmmInsn where
  | dmb (crm : Nat)
  | dsb (crm : Nat)
  | isb
  | clrex
  | yield
  | eret
  | ldar (width rt rn : Nat)
  | ldapr (width rt rn : Nat)
  | stlr (width rt rn : Nat)
  | ldaxr (width rt rn : Nat)
  | ldxr (width rt rn : Nat)
  | stlxr (width rs rt rn : Nat)
  | stxr (width rs rt rn : Nat)
  | lseOp (op : RmwOp) (width : Nat) (acq rel : Bool)
      (rs rn rt : Nat) (noRet : Bool)
  | cas (width : Nat) (acq rel : Bool) (rs rn rt : Nat)

/-- Structural equality on `A64WmmInsn`. -/
def A64WmmInsn.beq (a b : A64WmmInsn) : Bool :=
  match a, b with
  | .dmb c1, .dmb c2 => Nat.beq c1 c2
  | .dsb c1, .dsb c2 => Nat.beq c1 c2
  | .isb, .isb => true
  | .clrex, .clrex => true
  | .yield, .yield => true
  | .eret, .eret => true
  | .ldar w1 t1 n1, .ldar w2 t2 n2 =>
    Nat.beq w1 w2 && Nat.beq t1 t2 && Nat.beq n1 n2
  | .ldapr w1 t1 n1, .ldapr w2 t2 n2 =>
    Nat.beq w1 w2 && Nat.beq t1 t2 && Nat.beq n1 n2
  | .stlr w1 t1 n1, .stlr w2 t2 n2 =>
    Nat.beq w1 w2 && Nat.beq t1 t2 && Nat.beq n1 n2
  | .ldaxr w1 t1 n1, .ldaxr w2 t2 n2 =>
    Nat.beq w1 w2 && Nat.beq t1 t2 && Nat.beq n1 n2
  | .ldxr w1 t1 n1, .ldxr w2 t2 n2 =>
    Nat.beq w1 w2 && Nat.beq t1 t2 && Nat.beq n1 n2
  | .stlxr w1 s1 t1 n1, .stlxr w2 s2 t2 n2 =>
    Nat.beq w1 w2 && Nat.beq s1 s2 && Nat.beq t1 t2 && Nat.beq n1 n2
  | .stxr w1 s1 t1 n1, .stxr w2 s2 t2 n2 =>
    Nat.beq w1 w2 && Nat.beq s1 s2 && Nat.beq t1 t2 && Nat.beq n1 n2
  | .lseOp op1 w1 a1 r1 s1 n1 t1 nr1, .lseOp op2 w2 a2 r2 s2 n2 t2 nr2 =>
    RmwOp.beq op1 op2 && Nat.beq w1 w2 && (a1 == a2) && (r1 == r2) &&
    Nat.beq s1 s2 && Nat.beq n1 n2 && Nat.beq t1 t2 && (nr1 == nr2)
  | .cas w1 a1 r1 s1 n1 t1, .cas w2 a2 r2 s2 n2 t2 =>
    Nat.beq w1 w2 && (a1 == a2) && (r1 == r2) &&
    Nat.beq s1 s2 && Nat.beq n1 n2 && Nat.beq t1 t2
  | _, _ => false

/-- Valid shareable AArch64 `DMB`/`DSB` `CRm` encodings: rejects reserved
multiples of 4 (`CRm mod 4 = 0`) and non-shareable `NSH` (`CRm 0b01xx`), which
provide zero cross-core ordering. -/
def isValidShareableCrm (crm : Nat) : Bool :=
  Nat.blt crm 16 &&
  !(Nat.beq (Nat.mod crm 4) 0) &&
  !(Nat.beq (Nat.div crm 4) 1)

/-- Map shareable AArch64 `DMB`/`DSB` `CRm` domain bits (`CRm[3:2]`) to
`ArmBarrierDomain` (`0b00 = OSH`, `0b10 = ISH`, `0b11 = SY`). -/
def armBarrierDomainOfCrm (crm : Nat) : ArmBarrierDomain :=
  let dom := Nat.div crm 4
  if Nat.beq dom 0 then .osh
  else if Nat.beq dom 2 then .ish
  else .sy

/-- Map AArch64 `DMB`/`DSB` `CRm` access bits (`CRm[1:0]`) to
`ArmBarrierAccess` (`0b01 = LD`, `0b10 = ST`, `0b11 = ALL`). -/
def armBarrierAccessOfCrm (crm : Nat) : ArmBarrierAccess :=
  let acc := Nat.mod crm 4
  if Nat.beq acc 1 then .ld
  else if Nat.beq acc 2 then .st
  else .all

/-- Structural `@Nat.rec` bitwise AND over `bits` bits. -/
def natBitAnd (bits a b : Nat) : Nat :=
  @Nat.rec (fun _ => Nat → Nat → Nat)
    (fun _ _ => 0)
    (fun _ ih x y =>
      let bx := Nat.beq (Nat.mod x 2) 1
      let by_ := Nat.beq (Nat.mod y 2) 1
      let bit := if bx && by_ then 1 else 0
      bit + 2 * ih (Nat.div x 2) (Nat.div y 2))
    bits a b

/-- Little-endian 32-bit word from four bytes. -/
def leU32 (b0 b1 b2 b3 : UInt8) : UInt32 :=
  UInt32.ofNat
    (b0.toNat + 256 * (b1.toNat + 256 * (b2.toNat + 256 * b3.toNat)))

def bitNat (wn pow2 : Nat) : Bool :=
  Nat.beq (Nat.mod (Nat.div wn pow2) 2) 1

def a64Bits (wn pow2 modVal : Nat) : Nat :=
  Nat.mod (Nat.div wn pow2) modVal

def lseOpcToRmwOp (opc : Nat) : Option RmwOp :=
  if Nat.beq opc 0 then some .add
  else if Nat.beq opc 1 then some .clr
  else if Nat.beq opc 2 then some .eor
  else if Nat.beq opc 3 then some .set
  else none

/-- Decode a 32-bit little-endian AArch64 instruction word. -/
def decodeA64WmmWord (w : UInt32) : Option A64WmmInsn :=
  let wn := w.toNat
  let rt := Nat.mod wn 32
  let rn := a64Bits wn 32 32
  let rs := a64Bits wn 65536 32
  let width := sizeToWidth (Nat.div wn 1073741824)
  let crm := a64Bits wn 256 16
  if Nat.beq (natBitAnd 32 wn 0xFFFFF0FF) 0xD50330BF then
    if isValidShareableCrm crm then some (.dmb crm) else none
  else if Nat.beq (natBitAnd 32 wn 0xFFFFF0FF) 0xD503309F then
    if isValidShareableCrm crm then some (.dsb crm) else none
  else if Nat.beq (natBitAnd 32 wn 0xFFFFF0FF) 0xD50330DF then
    some .isb
  else if Nat.beq (natBitAnd 32 wn 0xFFFFF0FF) 0xD503305F then
    some .clrex
  else if Nat.beq wn 0xD503203F then
    some .yield
  else if Nat.beq wn 0xD69F03E0 then
    some .eret
  else if Nat.beq (natBitAnd 30 wn 0x3FFFFC00) 0x08DFFC00 then
    some (.ldar width rt rn)
  else if Nat.beq (natBitAnd 30 wn 0x3FFFFC00) 0x38BFC000 then
    some (.ldapr width rt rn)
  else if Nat.beq (natBitAnd 30 wn 0x3FFFFC00) 0x089FFC00 then
    some (.stlr width rt rn)
  else if Nat.beq (natBitAnd 30 wn 0x3FFFFC00) 0x085FFC00 then
    some (.ldaxr width rt rn)
  else if Nat.beq (natBitAnd 30 wn 0x3FFFFC00) 0x085F7C00 then
    some (.ldxr width rt rn)
  else if Nat.beq (natBitAnd 30 wn 0x3FE0FC00) 0x0800FC00 then
    some (.stlxr width rs rt rn)
  else if Nat.beq (natBitAnd 30 wn 0x3FE0FC00) 0x08007C00 then
    some (.stxr width rs rt rn)
  else if Nat.beq (natBitAnd 30 wn 0x3F20FC00) 0x38208000 then
    let acq := bitNat wn 8388608
    let rel := bitNat wn 4194304
    some (.lseOp .swp width acq rel rs rn rt (Nat.beq rt 31))
  else if Nat.beq (natBitAnd 30 wn 0x3F208C00) 0x38200000 then
    let opc := a64Bits wn 4096 8
    let acq := bitNat wn 8388608
    let rel := bitNat wn 4194304
    match lseOpcToRmwOp opc with
    | some op => some (.lseOp op width acq rel rs rn rt (Nat.beq rt 31))
    | none => none
  else if Nat.beq (natBitAnd 30 wn 0x3FA07C00) 0x08A07C00 then
    let acq := bitNat wn 4194304
    let rel := bitNat wn 32768
    some (.cas width acq rel rs rn rt)
  else
    none

/-- Decode a 4-byte little-endian AArch64 instruction stream prefix. -/
def decodeA64WmmBytes : List UInt8 → Option (A64WmmInsn × List UInt8)
  | b0 :: b1 :: b2 :: b3 :: rest =>
    match decodeA64WmmWord (leU32 b0 b1 b2 b3) with
    | some ins => some (ins, rest)
    | none => none
  | _ => none

/-! ## 3. EffectTree Lowering & Invariant Theorems -/

/-- LSE access attribute selection: any LSE op with destination `ZR`
(`noRet = true`) is tagged `.armLseNoRet rel`, preserving `rel` for
`ST<op>L` vs. non-release `ST<op>`. -/
def lseAccessAttr (acq rel noRet : Bool) : AccessAttr :=
  if noRet then .armLseNoRet rel
  else if acq && rel then .armAcqRel
  else if acq then .armAcqStrong
  else if rel then .armRel
  else .plain

/-- Arm ARM `STXR`/`STLXR` register-overlap predicate: `Rs == Rt` or
`Rs == Rn` with `Rn != 31` (`SP`) is CONSTRAINED UNPREDICTABLE (`C6.2.368`). -/
def isStxrUnpredictable (rs rt rn : Nat) : Bool :=
  Nat.beq rs rt || (Nat.beq rs rn && !(Nat.beq rn 31))

/-- Execute one `A64WmmInsn` into an `EffectTree` (`IsaOutcome A64State`).
LSE `LD<op>`/`SWP` emit a single atomic `EffectReq.rmwMem` tagging `WZR`/`XZR`
destinations (`Rt == 31`) with `.armLseNoRet rel`; `CAS*` keeps `acquire`
whenever `L = 1` regardless of `Rs == 31`; `LDAXR WZR` retains `.armAcqStrong`;
and overlapping `STXR`/`STLXR` status registers fail closed with
`.fault .constrainedUnpredictable`. -/
def evalA64WmmTree (s : A64State) : A64WmmInsn → EffectTree (IsaOutcome A64State)
  | .dmb crm =>
    .call (.barrier (.armDmb (armBarrierDomainOfCrm crm)
        (armBarrierAccessOfCrm crm))) fun _ =>
      .pure (.step (advancePc s 4))
  | .dsb crm =>
    .call (.barrier (.armDsb (armBarrierDomainOfCrm crm)
        (armBarrierAccessOfCrm crm))) fun _ =>
      .pure (.step (advancePc s 4))
  | .isb =>
    .call (.barrier .armIsb) fun _ =>
      .pure (.step (advancePc s 4))
  | .clrex =>
    .pure (.step (advancePc { s with sys := { s.sys with reserved := none } } 4))
  | .yield =>
    .call (.barrier .armYield) fun _ =>
      .pure (.step (advancePc s 4))
  | .eret =>
    .call (.xret 1) fun _ =>
      .pure (.step { s with pc := s.elr, sys := { s.sys with reserved := none } })
  | .ldar width rt rn =>
    let addr := readBase s rn
    match isNaturallyAligned addr width with
    | false => .pure (.fault .unaligned)
    | true =>
      .call (.readMem addr width .armAcqStrong DepTag.none) fun resp =>
        .pure (.step (advancePc (writeGpr s rt width resp) 4))
  | .ldapr width rt rn =>
    let addr := readBase s rn
    match isNaturallyAligned addr width with
    | false => .pure (.fault .unaligned)
    | true =>
      .call (.readMem addr width .armAcqPc DepTag.none) fun resp =>
        .pure (.step (advancePc (writeGpr s rt width resp) 4))
  | .stlr width rt rn =>
    let addr := readBase s rn
    let val := maskByWidth width (readGpr s rt)
    match isNaturallyAligned addr width with
    | false => .pure (.fault .unaligned)
    | true =>
      .call (.writeMem addr width val .armRel DepTag.none) fun _ =>
        .pure (.step (advancePc s 4))
  | .ldaxr width rt rn =>
    let addr := readBase s rn
    match isNaturallyAligned addr width with
    | false => .pure (.fault .unaligned)
    | true =>
      .call (.lrRead addr width .armAcqStrong DepTag.none) fun resp =>
        let s1 := writeGpr s rt width resp
        let s2 :=
          { s1 with sys := { s1.sys with reserved := some (addr, width) } }
        .pure (.step (advancePc s2 4))
  | .ldxr width rt rn =>
    let addr := readBase s rn
    match isNaturallyAligned addr width with
    | false => .pure (.fault .unaligned)
    | true =>
      .call (.lrRead addr width .plain DepTag.none) fun resp =>
        let s1 := writeGpr s rt width resp
        let s2 :=
          { s1 with sys := { s1.sys with reserved := some (addr, width) } }
        .pure (.step (advancePc s2 4))
  | .stlxr width rs rt rn =>
    if isStxrUnpredictable rs rt rn then
      .pure (.fault .constrainedUnpredictable)
    else
      let addr := readBase s rn
      let val := maskByWidth width (readGpr s rt)
      match isNaturallyAligned addr width with
      | false => .pure (.fault .unaligned)
      | true =>
        match s.sys.reserved with
        | none =>
          let s1 := writeGpr s rs 4 1
          let s2 := { s1 with sys := { s1.sys with reserved := none } }
          .pure (.step (advancePc s2 4))
        | some (rAddr, rWidth) =>
          match (rAddr == addr) && Nat.beq rWidth width with
          | true =>
            .call (.scWrite addr width val .armRel DepTag.none) fun ok =>
              let stVal : UInt64 := if ok then 0 else 1
              let s1 := writeGpr s rs 4 stVal
              let s2 := { s1 with sys := { s1.sys with reserved := none } }
              .pure (.step (advancePc s2 4))
          | false =>
            .pure (.fault .constrainedUnpredictable)
  | .stxr width rs rt rn =>
    if isStxrUnpredictable rs rt rn then
      .pure (.fault .constrainedUnpredictable)
    else
      let addr := readBase s rn
      let val := maskByWidth width (readGpr s rt)
      match isNaturallyAligned addr width with
      | false => .pure (.fault .unaligned)
      | true =>
        match s.sys.reserved with
        | none =>
          let s1 := writeGpr s rs 4 1
          let s2 := { s1 with sys := { s1.sys with reserved := none } }
          .pure (.step (advancePc s2 4))
        | some (rAddr, rWidth) =>
          match (rAddr == addr) && Nat.beq rWidth width with
          | true =>
            .call (.scWrite addr width val .plain DepTag.none) fun ok =>
              let stVal : UInt64 := if ok then 0 else 1
              let s1 := writeGpr s rs 4 stVal
              let s2 := { s1 with sys := { s1.sys with reserved := none } }
              .pure (.step (advancePc s2 4))
          | false =>
            .pure (.fault .constrainedUnpredictable)
  | .lseOp op width acq rel rs rn rt noRet =>
    let addr := readBase s rn
    let arg := maskByWidth width (readGpr s rs)
    let attr := lseAccessAttr acq rel noRet
    match isNaturallyAligned addr width with
    | false => .pure (.fault .unaligned)
    | true =>
      .call (.rmwMem addr width op arg attr attr DepTag.none) fun resp =>
        .pure (.step (advancePc (writeGpr s rt width resp.1) 4))
  | .cas width acq rel rs rn rt =>
    let addr := readBase s rn
    let exp := maskByWidth width (readGpr s rs)
    let arg := maskByWidth width (readGpr s rt)
    let attr := lseAccessAttr acq rel false
    let failAttr := if acq then AccessAttr.armAcqStrong else AccessAttr.plain
    match isNaturallyAligned addr width with
    | false => .pure (.fault .unaligned)
    | true =>
      .call (.rmwMem addr width (.cas exp) arg attr failAttr DepTag.none) fun resp =>
        .pure (.step (advancePc (writeGpr s rs width resp.1) 4))

def firstEffectReq {α : Type} : EffectTree α → Option EffectReq
  | .pure _ => none
  | .call req _ => some req

/-- `LDAXR WZR` retains `.armAcqStrong` (LL/SC never drops acquire ordering)
when naturally aligned. -/
theorem ldaxr_wzr_retains_acqStrong (s : A64State) (width rn : Nat)
    (hAlign : isNaturallyAligned (readBase s rn) width = true) :
    firstEffectReq (evalA64WmmTree s (.ldaxr width 31 rn)) =
    some (.lrRead (readBase s rn) width .armAcqStrong DepTag.none) := by
  dsimp only [evalA64WmmTree, firstEffectReq]
  rw [hAlign]

/-- LSE `SWPA WZR` (`noRet = true`) is explicitly tagged `.armLseNoRet rel`
when naturally aligned. -/
theorem lse_noret_tagged (s : A64State) (op : RmwOp) (width : Nat)
    (acq rel : Bool) (rs rn rt : Nat)
    (hAlign : isNaturallyAligned (readBase s rn) width = true) :
    firstEffectReq (evalA64WmmTree s (.lseOp op width acq rel rs rn rt true)) =
    some (.rmwMem (readBase s rn) width op (maskByWidth width (readGpr s rs))
      (.armLseNoRet rel) (.armLseNoRet rel) DepTag.none) := by
  dsimp only [evalA64WmmTree, firstEffectReq]
  rw [hAlign]
  rfl

/-- `STLRB` vs. `STLR` emit distinct byte widths (`1` vs. `4`) when naturally
aligned. -/
theorem stlrb_vs_stlr_width (s : A64State) (rt rn : Nat)
    (hA1 : isNaturallyAligned (readBase s rn) 1 = true)
    (hA4 : isNaturallyAligned (readBase s rn) 4 = true) :
    decodeA64WmmWord 0x089FFC08 = some (.stlr 1 8 0) ∧
    decodeA64WmmWord 0x889FFC08 = some (.stlr 4 8 0) ∧
    firstEffectReq (evalA64WmmTree s (.stlr 1 rt rn)) ≠
      firstEffectReq (evalA64WmmTree s (.stlr 4 rt rn)) := by
  refine ⟨rfl, rfl, ?_⟩
  dsimp only [evalA64WmmTree, firstEffectReq]
  rw [hA1, hA4]
  intro hEq
  injection hEq with hReq
  injection hReq with _ hW
  nomatch hW

/-- `LDAR` (`.armAcqStrong`) vs. `LDAPR` (`.armAcqPc`) emit distinct
attributes when naturally aligned. -/
theorem ldar_vs_ldapr_attr (s : A64State) (w rt rn : Nat)
    (hAlign : isNaturallyAligned (readBase s rn) w = true) :
    firstEffectReq (evalA64WmmTree s (.ldar w rt rn)) ≠
    firstEffectReq (evalA64WmmTree s (.ldapr w rt rn)) := by
  dsimp only [evalA64WmmTree, firstEffectReq]
  rw [hAlign]
  intro hEq
  injection hEq with hReq
  injection hReq with _ _ hAttr
  nomatch hAttr

/-- `STADD` (`rel = false`) vs. `STADDL` (`rel = true`) preserve distinct
`armLseNoRet` release attributes when naturally aligned. -/
theorem stadd_vs_staddl_attr (s : A64State)
    (hAlign : isNaturallyAligned (readBase s 0) 4 = true) :
    decodeA64WmmWord 0xB828001F = some (.lseOp .add 4 false false 8 0 31 true) ∧
    decodeA64WmmWord 0xB868001F = some (.lseOp .add 4 false true 8 0 31 true) ∧
    firstEffectReq (evalA64WmmTree s (.lseOp .add 4 false false 8 0 31 true)) ≠
      firstEffectReq (evalA64WmmTree s (.lseOp .add 4 false true 8 0 31 true)) := by
  refine ⟨rfl, rfl, ?_⟩
  dsimp only [evalA64WmmTree, firstEffectReq]
  rw [hAlign]
  intro hEq
  injection hEq with hReq
  injection hReq with _ _ _ _ hAttr
  injection hAttr with hRel
  exact Bool.noConfusion hRel

/-- `DMB ISH` vs. `DMB SY` emit distinct `ArmBarrierDomain` barriers. -/
theorem dmb_ish_vs_sy_distinct (s : A64State) :
    firstEffectReq (evalA64WmmTree s (.dmb 11)) ≠
      firstEffectReq (evalA64WmmTree s (.dmb 15)) := by
  intro hEq
  injection hEq with hReq
  injection hReq with hBar
  injection hBar with hDom
  nomatch hDom

/-- `DSB ISHLD` (`CRm = 9`) vs. `DSB ISH` (`CRm = 11`) emit distinct
`ArmBarrierAccess` barriers. -/
theorem dsb_ishld_vs_ish_distinct (s : A64State) :
    firstEffectReq (evalA64WmmTree s (.dsb 9)) ≠
      firstEffectReq (evalA64WmmTree s (.dsb 11)) := by
  intro hEq
  injection hEq with hReq
  injection hReq with hBar
  injection hBar with _ hAcc
  nomatch hAcc

/-- `SysState.applyXret` clears any active exclusive reservation when
`s.sys.invalidateOnXret = true` (`initA64SysState`). -/
theorem a64_applyXret_clears_reservation (s : A64State)
    (hArm : s.sys.invalidateOnXret = true) :
    (s.sys.applyXret).reserved = none :=
  sysState_arm_xret_clears_reservation s.sys hArm

/-- `ERET` unconditionally transfers control to `s.elr` (instead of `pc + 4`)
and clears any active local exclusive reservation, regardless of
`s.sys.invalidateOnXret`. -/
theorem a64_eret_jumps_to_elr (s : A64State) :
    evalA64WmmTree s .eret =
      .call (.xret 1) (fun _ =>
        .pure (.step
          { s with pc := s.elr, sys := { s.sys with reserved := none } })) :=
  rfl

/-- Constant memory handler returning `ok = true` on `scWrite` for unit
reservation-gating proofs. -/
def a64AlwaysOkHandler : MemHandler Unit where
  handle m
    | .readMem _ _ _ _ => (0, m)
    | .writeMem _ _ _ _ _ => ((), m)
    | .rmwMem _ _ _ _ _ _ _ => ((0, 0, true), m)
    | .lrRead _ _ _ _ => (0, m)
    | .scWrite _ _ _ _ _ => (true, m)
    | .barrier _ => ((), m)
    | .tlbOp _ _ => ((), m)
    | .cacheOp _ => ((), m)
    | .xret _ => ((), m)
    | .mmioRead _ _ => (0, m)
    | .mmioWrite _ _ _ => ((), m)

/-- Executing `evalA64WmmTree s .eret` unconditionally clears `sys.reserved`
regardless of `s.sys.invalidateOnXret`. -/
theorem a64_eret_clears_reservation (s : A64State) :
    ∃ s',
      (runEffectTree a64AlwaysOkHandler () (evalA64WmmTree s .eret)).1 =
        .step s' ∧
      s'.sys.reserved = none :=
  ⟨_, rfl, rfl⟩

/-- Executing `ERET` clears `reserved` unconditionally and forces a subsequent
aligned `STLXR W9, W8, [X0]` to fail purely with status `1` in `X9` and an
empty effect trace `[]` (emitting no `scWrite` memory effect). -/
theorem a64_eret_then_stlxr_fails (s : A64State)
    (hAlign : isNaturallyAligned (readBase s 0) 4 = true) :
    let s1 : A64State :=
      { s with pc := s.elr, sys := { s.sys with reserved := none } }
    (runEffectTree a64AlwaysOkHandler () (evalA64WmmTree s .eret)).1 =
      .step s1 ∧
    firstEffectReq (evalA64WmmTree s1 (.stlxr 4 9 8 0)) = none ∧
    ∃ s2,
      AdmitsTrace (evalA64WmmTree s1 (.stlxr 4 9 8 0)) [] (.step s2) ∧
      (runEffectTree a64AlwaysOkHandler ()
        (evalA64WmmTree s1 (.stlxr 4 9 8 0))).1 = .step s2 ∧
      s2.gprs 9 = 1 := by
  let s1 : A64State :=
    { s with pc := s.elr, sys := { s.sys with reserved := none } }
  let sOut : A64State :=
    advancePc { writeGpr s1 9 4 1 with
      sys := { (writeGpr s1 9 4 1).sys with reserved := none } } 4
  have hTree : evalA64WmmTree s1 (.stlxr 4 9 8 0) = .pure (.step sOut) := by
    dsimp only [evalA64WmmTree, isStxrUnpredictable, s1, sOut]
    change (match isNaturallyAligned (readBase s 0) 4 with
      | false => _
      | true => EffectTree.pure (IsaOutcome.step sOut)) =
      EffectTree.pure (IsaOutcome.step sOut)
    rw [hAlign]
  refine ⟨rfl, ?_, sOut, ?_, ?_, rfl⟩
  · change firstEffectReq (evalA64WmmTree s1 (.stlxr 4 9 8 0)) = none
    rw [hTree]; rfl
  · change AdmitsTrace (evalA64WmmTree s1 (.stlxr 4 9 8 0)) [] (.step sOut)
    rw [hTree]; exact AdmitsTrace.pure _
  · change (runEffectTree a64AlwaysOkHandler ()
        (evalA64WmmTree s1 (.stlxr 4 9 8 0))).1 = .step sOut
    rw [hTree]; rfl

/-- Aligned `STLXR` with an active reservation whose address or width
mismatches fails closed (`.fault .constrainedUnpredictable`) per Arm ARM B2.9.2
rather than under-approximating Exclusives Reservation Granule or transaction
size matching. -/
theorem a64_stlxr_mismatched_reservation_faults (s : A64State)
    (rAddr : UInt64) (rWidth : Nat)
    (hAlign : isNaturallyAligned (readBase s 0) 4 = true)
    (hMismatch : ((rAddr == readBase s 0) && Nat.beq rWidth 4) = false) :
    evalA64WmmTree
      { s with sys := { s.sys with reserved := some (rAddr, rWidth) } }
      (.stlxr 4 9 8 0) = .pure (.fault .constrainedUnpredictable) := by
  dsimp only [evalA64WmmTree, isStxrUnpredictable]
  change (match isNaturallyAligned (readBase s 0) 4 with
    | false => _
    | true => match (rAddr == readBase s 0) && Nat.beq rWidth 4 with
      | true => _
      | false =>
        EffectTree.pure (IsaOutcome.fault IsaFault.constrainedUnpredictable)) =
    EffectTree.pure (IsaOutcome.fault IsaFault.constrainedUnpredictable)
  rw [hAlign, hMismatch]

/-- Same-address width mismatch (`LDAXRB` reservation of width `1` followed by
8-byte `STLXR`) fails closed with `.fault .constrainedUnpredictable`. -/
theorem a64_stlxr_mismatched_width_reservation_faults :
    let s : A64State :=
      { gprs := fun _ => 0x1000, sp := 0x2000, pc := 0, elr := 0,
        sys := { initA64SysState with reserved := some (0x1000, 1) } }
    evalA64WmmTree s (.stlxr 8 9 8 0) =
      .pure (.fault .constrainedUnpredictable) := rfl

/-- Misaligned AArch64 exclusive/atomic access raises `.fault .unaligned`. -/
theorem a64_ldaxr_unaligned_faults (s : A64State) (width rt rn : Nat)
    (hMis : isNaturallyAligned (readBase s rn) width = false) :
    evalA64WmmTree s (.ldaxr width rt rn) = .pure (.fault .unaligned) := by
  dsimp only [evalA64WmmTree]
  rw [hMis]

end Anneal.WmmIsa.AArch64Decode

end
