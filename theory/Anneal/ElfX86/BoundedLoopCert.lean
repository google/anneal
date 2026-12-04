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
public import Init.SimpLemmas
public import Anneal.ElfX86.PrefixDecode
public import Anneal.ElfX86.DeadFlagAndSfi
public import Anneal.ElfX86.RelocAndElf
public import Anneal.ElfX86.WordSimd

public section
namespace Anneal.ElfX86

/-!
# Bounded-Loop Leaf ABI Certificates & Soundness
(`Anneal.ElfX86.BoundedLoopCert`)

Pure Pass-1 (`0` `._unsafe_rec`, `0` `partial`, `0` `noncomputable`,
`0` `Nat.land`, `[]` axioms) CFG-aware ABI/SFI verifier generalizing
`StraightLineLeafAbiCert` to bounded-loop and branched AVX2/x86-64 kernels:

1. **Branch-target & fallthrough boundary confinement:** Every decoded `jccRel`
   and `jmpRel` target lands on a decoded instruction boundary within
   `[0, textLen)`, and every non-`ret`, non-`jmpRel` instruction falls through
   to a valid decoded instruction boundary.
2. **Loop-sound upper-`YMM` cleanliness (`ymmInvariantOk`):** Computes and
   checks a CFG fixed-point invariant proving that NO reachable path from entry
   `0` (including loop back-edges and conditional skips) can reach any `ret`
   with dirty upper-`YMM` state (`ymmInvariantOk_cfg_sound`).
3. **Two-tier store-base discipline across loops:**
   - `BoundedLoopLeafAbiFixedBasesCert` (alias `BoundedLoopLeafAbiCert`):
     never writes any `allowedStoreBases` register anywhere in the stream and
     forbids indexed stores.
   - `BoundedLoopLeafAbiStoreBaseNamesOnlyCert`: permits loop pointer bumps
     (`add rdi, stride`) and scaled indices while requiring every memory store
     to name a base register in `allowedStoreBases`.
   Both tiers enforce zero callee-saved clobbers (`rbx, rbp, r12..r15`,
   including `bh` via `GpOpnd.highByte`), zero `rsp`/`rbp` stack/frame touches,
   zero `FS:`/`GS:`, zero `0x67`, zero base-less addressing, and zero
   forbidden traps/syscalls/calls/indirect jumps.
4. **Unit canaries:** Positive looped `cmp + jz + movsxd + vpaddw` kernel,
   negative `mov r8d` zero-extension rejection, CFG `vzeroupper` skip
   rejection, mid-instruction/out-of-bounds branch rejection, and 16-bit word
   SIMD ISA coverage.
-/

/-! ## 1. Per-Instruction Flag, GPR, Stack, and Store Observers -/

/-- Exact Intel SDM 8-bit shift-count status-flag effect (`cnt % 32`; `0`
preserves all flags; `≥ 8` leaves `CF`/`AF`/`OF` undefined; `1` defines `OF`).
-/
@[expose] def shiftFlagEffect8 (cnt : Nat) : InsnFlagEffect :=
  let maskedCnt := Nat.mod cnt 32
  if Nat.beq maskedCnt 0 then
    ⟨FlagMask.dead, FlagMask.dead, FlagMask.dead⟩
  else if Nat.ble 8 maskedCnt then
    ⟨FlagMask.dead,
     ⟨false, true, false, true, true, false⟩,
     ⟨true, false, true, false, false, true⟩⟩
  else if Nat.beq maskedCnt 1 then
    ⟨FlagMask.dead,
     ⟨true, true, false, true, true, true⟩,
     ⟨false, false, true, false, false, false⟩⟩
  else
    ⟨FlagMask.dead,
     ⟨true, true, false, true, true, false⟩,
     ⟨false, false, true, false, false, true⟩⟩

/-- Exact architectural status-flag summary for `WordSimdInsn` (`0` wildcard).
-/
@[expose] def wordInsnFlagEffect (ins : WordSimdInsn) : InsnFlagEffect :=
  match ins with
  | .base b => insnFlagEffect b
  | .vbinWord _ _ _ _ _ => ⟨FlagMask.dead, FlagMask.dead, FlagMask.dead⟩
  | .vshiftImm _ _ _ _ _ => ⟨FlagMask.dead, FlagMask.dead, FlagMask.dead⟩
  | .vunaryWord _ _ _ _ => ⟨FlagMask.dead, FlagMask.dead, FlagMask.dead⟩
  | .vpalignr _ _ _ _ _ => ⟨FlagMask.dead, FlagMask.dead, FlagMask.dead⟩
  | .vpblendw _ _ _ _ _ => ⟨FlagMask.dead, FlagMask.dead, FlagMask.dead⟩
  | .vpblendvb _ _ _ _ _ => ⟨FlagMask.dead, FlagMask.dead, FlagMask.dead⟩
  | .vmovdToXmm _ _ _ => ⟨FlagMask.dead, FlagMask.dead, FlagMask.dead⟩
  | .vmovdFromXmm _ _ _ => ⟨FlagMask.dead, FlagMask.dead, FlagMask.dead⟩
  | .vpinsrw _ _ _ _ => ⟨FlagMask.dead, FlagMask.dead, FlagMask.dead⟩
  | .vpextrw _ _ _ => ⟨FlagMask.dead, FlagMask.dead, FlagMask.dead⟩
  | .vmovVecReg _ _ _ _ => ⟨FlagMask.dead, FlagMask.dead, FlagMask.dead⟩
  | .vmovqReg _ _ => ⟨FlagMask.dead, FlagMask.dead, FlagMask.dead⟩
  | .jccRel cc _ =>
    ⟨condCodeReadsFlags cc, FlagMask.dead, FlagMask.dead⟩
  | .cmovcc cc _ _ _ =>
    ⟨condCodeReadsFlags cc, FlagMask.dead, FlagMask.dead⟩
  | .aluRmReg8 _ op _ _ => aluFlagEffect op
  | .aluRegRm8 op _ _ => aluFlagEffect op
  | .aluRmImm8 _ op _ _ => aluFlagEffect op
  | .aluRmImm32 _ _ op _ _ => aluFlagEffect op
  | .aluAccImm _ op _ => aluFlagEffect op
  | .movRegRm8 _ _ => ⟨FlagMask.dead, FlagMask.dead, FlagMask.dead⟩
  | .movRmReg8 _ _ => ⟨FlagMask.dead, FlagMask.dead, FlagMask.dead⟩
  | .movRmImm _ _ _ => ⟨FlagMask.dead, FlagMask.dead, FlagMask.dead⟩
  | .movImm8 _ _ => ⟨FlagMask.dead, FlagMask.dead, FlagMask.dead⟩
  | .incDec _ _ _ _ =>
    -- Intel SDM: INC/DEC define PF, AF, ZF, SF, OF and preserve CF.
    ⟨FlagMask.dead,
     ⟨false, true, true, true, true, true⟩,
     FlagMask.dead⟩
  | .negNot isNeg _ _ _ =>
    if isNeg then ⟨FlagMask.dead, FlagMask.all, FlagMask.dead⟩
    else ⟨FlagMask.dead, FlagMask.dead, FlagMask.dead⟩
  | .shiftRmOne sz _ _ =>
    let opSz := match sz with
      | .s8 | .s16 => .s16
      | .s32 => .s32
      | .s64 => .s64
    shiftFlagEffect opSz 1
  | .shiftRmCl _ _ _ =>
    -- Shift by CL may be 0 (preserves flags) or >= 1 (modifies/undefines).
    ⟨FlagMask.dead, FlagMask.dead, FlagMask.all⟩
  | .shiftRmImm8 _ _ cnt => shiftFlagEffect8 cnt
  | .movzx _ _ _ _ => ⟨FlagMask.dead, FlagMask.dead, FlagMask.dead⟩
  | .movsx _ _ _ _ => ⟨FlagMask.dead, FlagMask.dead, FlagMask.dead⟩

/-- All GPR destinations written by `ins` (wildcard-free compile-time guard). -/
@[expose] def wordInsnWritesGprs (ins : WordSimdInsn) : List Gpr :=
  match ins with
  | .base b => insnWritesGprs b
  | .vbinWord _ _ _ _ _ => []
  | .vshiftImm _ _ _ _ _ => []
  | .vunaryWord _ _ _ _ => []
  | .vpalignr _ _ _ _ _ => []
  | .vpblendw _ _ _ _ _ => []
  | .vpblendvb _ _ _ _ _ => []
  | .vmovdToXmm _ _ _ => []
  | .vmovdFromXmm _ dst _ =>
    match dst with
    | .reg g => [g]
    | .highByte h => [h.parentGpr]
    | .mem _ => []
  | .vpinsrw _ _ _ _ => []
  | .vpextrw dst _ _ =>
    match dst with
    | .reg g => [g]
    | .highByte h => [h.parentGpr]
    | .mem _ => []
  | .vmovVecReg _ _ _ _ => []
  | .vmovqReg _ _ => []
  | .jccRel _ _ => []
  | .cmovcc _ _ dst _ => [dst]
  | .aluRmReg8 _ op dst _ =>
    match op with
    | .cmp | .test => []
    | _ =>
      match dst with
      | .reg g => [g]
      | .highByte h => [h.parentGpr]
      | .mem _ => []
  | .aluRegRm8 op dst _ =>
    match op with
    | .cmp | .test => []
    | _ =>
      match dst with
      | .reg g => [g]
      | .highByte h => [h.parentGpr]
      | .mem _ => []
  | .aluRmImm8 _ op dst _ =>
    match op with
    | .cmp | .test => []
    | _ =>
      match dst with
      | .reg g => [g]
      | .highByte h => [h.parentGpr]
      | .mem _ => []
  | .aluRmImm32 _ _ op dst _ =>
    match op with
    | .cmp | .test => []
    | _ =>
      match dst with
      | .reg g => [g]
      | .highByte h => [h.parentGpr]
      | .mem _ => []
  | .aluAccImm _ op _ =>
    match op with
    | .cmp | .test => []
    | _ => [.rax]
  | .movRegRm8 dst _ =>
    match dst with
    | .reg g => [g]
    | .highByte h => [h.parentGpr]
    | .mem _ => []
  | .movRmReg8 dst _ =>
    match dst with
    | .reg g => [g]
    | .highByte h => [h.parentGpr]
    | .mem _ => []
  | .movRmImm _ dst _ =>
    match dst with
    | .reg g => [g]
    | .highByte h => [h.parentGpr]
    | .mem _ => []
  | .movImm8 dst _ =>
    match dst with
    | .reg g => [g]
    | .highByte h => [h.parentGpr]
    | .mem _ => []
  | .incDec _ _ _ dst =>
    match dst with
    | .reg g => [g]
    | .highByte h => [h.parentGpr]
    | .mem _ => []
  | .negNot _ _ _ dst =>
    match dst with
    | .reg g => [g]
    | .highByte h => [h.parentGpr]
    | .mem _ => []
  | .shiftRmOne _ _ dst =>
    match dst with
    | .reg g => [g]
    | .highByte h => [h.parentGpr]
    | .mem _ => []
  | .shiftRmCl _ _ dst =>
    match dst with
    | .reg g => [g]
    | .highByte h => [h.parentGpr]
    | .mem _ => []
  | .shiftRmImm8 _ dst _ =>
    match dst with
    | .reg g => [g]
    | .highByte h => [h.parentGpr]
    | .mem _ => []
  | .movzx _ _ dst _ => [dst]
  | .movsx _ _ dst _ => [dst]

/-- Memory address written by `ins`, if `ins` performs a memory store (excludes
pure loads, `lea`, `cmp`, and `test`). -/
@[expose] def wordInsnStoreAddr? (ins : WordSimdInsn) : Option MemAddr :=
  match ins with
  | .base b => insnStoreAddr? b
  | .vmovdFromXmm _ (.mem m) _ => some m
  | .vpextrw (.mem m) _ _ => some m
  | .aluRmReg8 _ op (.mem m) _ =>
    match op with
    | .cmp | .test => none
    | _ => some m
  | .aluRmImm8 _ op (.mem m) _ =>
    match op with
    | .cmp | .test => none
    | _ => some m
  | .aluRmImm32 _ _ op (.mem m) _ =>
    match op with
    | .cmp | .test => none
    | _ => some m
  | .movRmReg8 (.mem m) _ => some m
  | .movRmImm _ (.mem m) _ => some m
  | .incDec _ _ _ (.mem m) => some m
  | .negNot _ _ _ (.mem m) => some m
  | .shiftRmOne _ _ (.mem m) => some m
  | .shiftRmCl _ _ (.mem m) => some m
  | .shiftRmImm8 _ (.mem m) _ => some m
  | _ => none

@[expose] def wordInsnHasSegEscape (ins : WordSimdInsn) : Bool :=
  match wordInsnMemOperandWithSize? ins with
  | some (m, _) => memAddrHasSegEscape m
  | none => false

@[expose] def wordInsnHasAddr32 (ins : WordSimdInsn) : Bool :=
  match wordInsnMemOperandWithSize? ins with
  | some (m, _) => memAddrHasAddr32 m
  | none => false

@[expose] def wordInsnHasBaselessMem (ins : WordSimdInsn) : Bool :=
  match wordInsnMemOperandWithSize? ins with
  | some (m, _) => memAddrIsBaseless m
  | none => false

/-- True iff `ins` mutates/accesses `rsp` or `rbp` (`push`/`pop`/`call`/any
`rsp` or `rbp` direct or memory operand). -/
@[expose] def wordInsnTouchesStackOrFrame (ins : WordSimdInsn) : Bool :=
  match ins with
  | .base b => insnTouchesStackOrFrame b
  | .vbinWord _ _ _ _ (.mem m)
  | .vunaryWord _ _ _ (.mem m)
  | .vpalignr _ _ _ (.mem m) _
  | .vpblendw _ _ _ (.mem m) _
  | .vpblendvb _ _ _ (.mem m) _ => memAddrTouchesStackOrFrame m
  | .vbinWord _ _ _ _ (.reg _)
  | .vshiftImm _ _ _ _ _
  | .vunaryWord _ _ _ (.reg _)
  | .vpalignr _ _ _ (.reg _) _
  | .vpblendw _ _ _ (.reg _) _
  | .vpblendvb _ _ _ (.reg _) _
  | .vmovVecReg _ _ _ _
  | .vmovqReg _ _
  | .jccRel _ _
  | .aluAccImm _ _ _ => false
  | .vmovdToXmm _ _ src => gpOpndTouchesStackOrFrame src
  | .vmovdFromXmm _ dst _ => gpOpndTouchesStackOrFrame dst
  | .vpinsrw _ _ src _ => gpOpndTouchesStackOrFrame src
  | .vpextrw dst _ _ => gpOpndTouchesStackOrFrame dst
  | .cmovcc _ _ dst src =>
    dst.isStackOrFramePtr || gpOpndTouchesStackOrFrame src
  | .aluRmReg8 _ _ dst src =>
    gpOpndTouchesStackOrFrame dst || gpOpndTouchesStackOrFrame src
  | .aluRegRm8 _ dst src =>
    gpOpndTouchesStackOrFrame dst || gpOpndTouchesStackOrFrame src
  | .aluRmImm8 _ _ dst _ => gpOpndTouchesStackOrFrame dst
  | .aluRmImm32 _ _ _ dst _ => gpOpndTouchesStackOrFrame dst
  | .movRegRm8 dst src =>
    gpOpndTouchesStackOrFrame dst || gpOpndTouchesStackOrFrame src
  | .movRmReg8 dst src =>
    gpOpndTouchesStackOrFrame dst || gpOpndTouchesStackOrFrame src
  | .movRmImm _ dst _ => gpOpndTouchesStackOrFrame dst
  | .movImm8 dst _ => gpOpndTouchesStackOrFrame dst
  | .incDec _ _ _ dst => gpOpndTouchesStackOrFrame dst
  | .negNot _ _ _ dst => gpOpndTouchesStackOrFrame dst
  | .shiftRmOne _ _ dst => gpOpndTouchesStackOrFrame dst
  | .shiftRmCl _ _ dst => gpOpndTouchesStackOrFrame dst
  | .shiftRmImm8 _ dst _ => gpOpndTouchesStackOrFrame dst
  | .movzx _ _ dst src =>
    dst.isStackOrFramePtr || gpOpndTouchesStackOrFrame src
  | .movsx _ _ dst src =>
    dst.isStackOrFramePtr || gpOpndTouchesStackOrFrame src

/-- True iff `ins` is a forbidden syscall, interrupt, trap, `call`, or
indirect jump (relative `jmpRel` and `jccRel` are permitted when targets are
validated by CFG boundary checks). -/
@[expose] def wordInsnIsForbiddenControlOrTrap (ins : WordSimdInsn) : Bool :=
  match ins with
  | .base .syscall | .base .sysenter | .base (.intImm _)
  | .base .int3 | .base .ud2 | .base (.callRel _)
  | .base (.jmpInd _) | .base (.callInd _) => true
  | _ => false

@[expose] def wordInsnPreservesCalleeSaved (ins : WordSimdInsn) : Bool :=
  listAll (fun g => !g.isCalleeSaved) (wordInsnWritesGprs ins)

@[expose] def wordInsnPreservesRegs (protectedBases : List Gpr)
    (ins : WordSimdInsn) : Bool :=
  listAll (fun g => !gprInList g protectedBases) (wordInsnWritesGprs ins)

@[expose] def wordInsnStoreBaseNameOnly (allowedStoreBases : List Gpr)
    (ins : WordSimdInsn) : Bool :=
  match wordInsnStoreAddr? ins with
  | none => true
  | some m => memAddrBaseNameIn allowedStoreBases m

@[expose] def wordInsnStoreFixedBaseNoIndex (allowedStoreBases : List Gpr)
    (ins : WordSimdInsn) : Bool :=
  match wordInsnStoreAddr? ins with
  | none => true
  | some m => memAddrFixedBaseNoIndexIn allowedStoreBases m

/-! ## 2. CFG Branch Target, Fallthrough, & Loop-Sound YMM Checks -/

@[expose] def isWordJmpRel (ins : WordSimdInsn) : Bool :=
  match ins with
  | .base (.jmpRel _) => true
  | _ => false

@[expose] def insnHasFallthrough (ins : WordSimdInsn) : Bool :=
  !(isWordRetInsn ins || isWordJmpRel ins)

@[expose] def insnBranchTarget? (off len : Nat) (ins : WordSimdInsn) :
    Option Int :=
  match ins with
  | .base (.jmpRel disp) => some (Int.ofNat (off + len) + disp)
  | .base (.jneRel disp) => some (Int.ofNat (off + len) + disp)
  | .jccRel _ disp => some (Int.ofNat (off + len) + disp)
  | _ => none

@[expose] def intToBoundNat? (bound : Nat) (x : Int) : Option Nat :=
  match x with
  | Int.ofNat n => if Nat.blt n bound then some n else none
  | Int.negSucc _ => none

@[expose] def traceStarts (trace : List (Nat × Nat × WordSimdInsn)) :
    List Nat :=
  trace.map (fun e => e.1)

@[expose] def entryBranchTargetOk (textLen : Nat) (starts : List Nat)
    (e : Nat × Nat × WordSimdInsn) : Bool :=
  match insnBranchTarget? e.1 e.2.1 e.2.2 with
  | none => true
  | some tgt =>
    match intToBoundNat? textLen tgt with
    | some t => natListContains starts t
    | none => false

@[expose] def entryFallthroughOk (starts : List Nat)
    (e : Nat × Nat × WordSimdInsn) : Bool :=
  if insnHasFallthrough e.2.2 then natListContains starts (e.1 + e.2.1)
  else true

@[expose] def hasAtLeastOneRet (trace : List (Nat × Nat × WordSimdInsn)) :
    Bool :=
  listAny (fun e => isWordRetInsn e.2.2) trace

@[expose] def hasEntryAtZero (trace : List (Nat × Nat × WordSimdInsn)) :
    Bool :=
  listAny (fun e => Nat.beq e.1 0) trace

/-- Look up the upper-`YMM` dirty bit at instruction offset `off`. -/
@[expose] def lookupDirty (st : List (Nat × Bool)) (off : Nat) : Bool :=
  match listFind? (fun p => Nat.beq p.1 off) st with
  | some (_, d) => d
  | none => false

/-- Mark `off` dirty in `st`, returning `(updatedSt, newlyDirtied)`. -/
@[expose] def setDirty (st : List (Nat × Bool)) (off : Nat) :
    List (Nat × Bool) × Bool :=
  Anneal.InitLemmas.listFoldrComp
    (fun p acc =>
      if Nat.beq p.1 off then
        ((p.1, true) :: acc.1, acc.2 || !p.2)
      else (p :: acc.1, acc.2))
    ([], false) st

/-- Propagate one CFG instruction's upper-`YMM` dirty output to its fallthrough
and/or branch target. -/
@[expose] def ymmPropagateEntry (textLen : Nat)
    (acc : List (Nat × Bool) × Bool) (e : Nat × Nat × WordSimdInsn) :
    List (Nat × Bool) × Bool :=
  let st := acc.1
  let chg := acc.2
  let dIn := lookupDirty st e.1
  let dOut :=
    if isWordVzeroupperInsn e.2.2 then false
    else dIn || wordInsnTouchesUpperYmm e.2.2
  if !dOut then (st, chg)
  else
    let res1 :=
      if insnHasFallthrough e.2.2 then
        let r := setDirty st (e.1 + e.2.1)
        (r.1, chg || r.2)
      else (st, chg)
    match insnBranchTarget? e.1 e.2.1 e.2.2 with
    | none => res1
    | some tgt =>
      match intToBoundNat? textLen tgt with
      | none => res1
      | some t =>
        let r2 := setDirty res1.1 t
        (r2.1, res1.2 || r2.2)

/-- Fixed-point upper-`YMM` dirty-map computation (`@Nat.rec` with early stop
when `!changed`, `0` `._unsafe_rec`). -/
@[expose] def computeYmmDirtyMap (textLen : Nat)
    (trace : List (Nat × Nat × WordSimdInsn)) : List (Nat × Bool) :=
  let init : List (Nat × Bool) := trace.map (fun e => (e.1, false))
  @Nat.rec (fun _ => List (Nat × Bool) → List (Nat × Bool))
    (fun st => st)
    (fun _ ih st =>
      let step := List.foldl (ymmPropagateEntry textLen) (st, false) trace
      if !step.2 then step.1 else ih step.1)
    (trace.length + 1) init

/-- Local CFG certificate check for `dirtyMap` at a single instruction entry:
(1) every `ret` sees `dIn = false`; (2) `dOut` propagates to fallthrough and
branch targets. -/
@[expose] def ymmEntryInvariantOk (textLen : Nat) (starts : List Nat)
    (dirtyMap : List (Nat × Bool)) (e : Nat × Nat × WordSimdInsn) : Bool :=
  let dIn := lookupDirty dirtyMap e.1
  let dOut :=
    if isWordVzeroupperInsn e.2.2 then false
    else dIn || wordInsnTouchesUpperYmm e.2.2
  let retOk := if isWordRetInsn e.2.2 then !dIn else true
  let fallOk :=
    if insnHasFallthrough e.2.2 then
      natListContains starts (e.1 + e.2.1) &&
      (!dOut || lookupDirty dirtyMap (e.1 + e.2.1))
    else true
  let brOk :=
    match insnBranchTarget? e.1 e.2.1 e.2.2 with
    | none => true
    | some tgt =>
      match intToBoundNat? textLen tgt with
      | none => false
      | some t =>
        natListContains starts t && (!dOut || lookupDirty dirtyMap t)
  retOk && fallOk && brOk

/-- Whole-trace path-sound upper-`YMM` invariant check. -/
@[expose] def ymmInvariantOk (textLen : Nat)
    (trace : List (Nat × Nat × WordSimdInsn))
    (dirtyMap : List (Nat × Bool)) : Bool :=
  let starts := traceStarts trace
  listAll (ymmEntryInvariantOk textLen starts dirtyMap) trace

/-- Contiguous, prefix-local full-buffer coverage for extended `WordSimdInsn`
traces with exact 1-to-1 relocation consumption. -/
@[expose] def localDecodeCoverageOkWordSimd (cfg : DecodeConfig)
    (relocs : List PcRelReloc) (bs : List UInt8) : Bool :=
  match decodeStreamWordSimd cfg relocs bs with
  | none => false
  | some trace =>
    let allLocal := listAll (fun entry =>
      let off := entry.1
      let len := entry.2.1
      let ins := entry.2.2
      match decodeOneWordSimd cfg relocs off
          (listTake len (listDrop off bs)) with
      | some (ins', len') => WordSimdInsn.beq ins ins' && Nat.beq len len'
      | none => false) trace
    let contigEnd := List.foldl (fun acc entry =>
      match acc with
      | none => none
      | some cur =>
        if Nat.beq cur entry.1 then some (cur + entry.2.1) else none)
      (some 0) trace
    let coversAll := match contigEnd with
      | some n => Nat.beq n bs.length
      | none => false
    let relocsOk :=
      natListBijection (consumedRelocOffsetsWordSimd trace)
        (relocs.map (fun r => r.offset))
    allLocal && coversAll && relocsOk &&
    hasEntryAtZero trace && hasAtLeastOneRet trace

/-! ## 3. Whole-Function Bounded-Loop ABI & SFI Verifiers -/

@[expose] def insnBoundedLoopAbiSfiStoreBaseNamesOnlyOk
    (allowedStoreBases : List Gpr) (ins : WordSimdInsn) : Bool :=
  !wordInsnIsForbiddenControlOrTrap ins &&
  !wordInsnHasSegEscape ins &&
  !wordInsnHasAddr32 ins &&
  !wordInsnHasBaselessMem ins &&
  !wordInsnTouchesStackOrFrame ins &&
  wordInsnPreservesCalleeSaved ins &&
  wordInsnStoreBaseNameOnly allowedStoreBases ins

@[expose] def insnBoundedLoopAbiSfiFixedBasesOk
    (allowedStoreBases : List Gpr) (ins : WordSimdInsn) : Bool :=
  !wordInsnIsForbiddenControlOrTrap ins &&
  !wordInsnHasSegEscape ins &&
  !wordInsnHasAddr32 ins &&
  !wordInsnHasBaselessMem ins &&
  !wordInsnTouchesStackOrFrame ins &&
  wordInsnPreservesCalleeSaved ins &&
  wordInsnPreservesRegs allowedStoreBases ins &&
  wordInsnStoreFixedBaseNoIndex allowedStoreBases ins

/-- Decidable CFG-aware bounded-loop ABI/SFI verifier (base-name-only store
tier for loop-bumped destination pointers or scaled index stores). -/
@[expose] def checkBoundedLoopAbiSfiStoreBaseNamesOnly
    (allowedStoreBases : List Gpr) (textLen : Nat)
    (trace : List (Nat × Nat × WordSimdInsn)) : Bool :=
  let starts := traceStarts trace
  let dirtyMap := computeYmmDirtyMap textLen trace
  hasAtLeastOneRet trace &&
  hasEntryAtZero trace &&
  listAll (fun e =>
    insnBoundedLoopAbiSfiStoreBaseNamesOnlyOk allowedStoreBases e.2.2 &&
    entryBranchTargetOk textLen starts e &&
    entryFallthroughOk starts e) trace &&
  ymmInvariantOk textLen trace dirtyMap

/-- Decidable CFG-aware bounded-loop ABI/SFI verifier (strict fixed entry-base
tier: `allowedStoreBases` are never modified across any loop back-edge and
every memory store uses `[base + disp]` with `index = none`). -/
@[expose] def checkBoundedLoopAbiSfiFixedBases
    (allowedStoreBases : List Gpr) (textLen : Nat)
    (trace : List (Nat × Nat × WordSimdInsn)) : Bool :=
  let starts := traceStarts trace
  let dirtyMap := computeYmmDirtyMap textLen trace
  hasAtLeastOneRet trace &&
  hasEntryAtZero trace &&
  listAll (fun e =>
    insnBoundedLoopAbiSfiFixedBasesOk allowedStoreBases e.2.2 &&
    entryBranchTargetOk textLen starts e &&
    entryFallthroughOk starts e) trace &&
  ymmInvariantOk textLen trace dirtyMap

/-- Strict System V pointer-arg bounded-loop verifier (`[.rdi, .rsi]`). -/
@[expose] def checkBoundedLoopAbiSfiArgStores (textLen : Nat)
    (trace : List (Nat × Nat × WordSimdInsn)) : Bool :=
  checkBoundedLoopAbiSfiFixedBases [.rdi, .rsi] textLen trace

/-- Policy check rejecting every 32-bit-destination memory-source GPR load
(`isZeroExtendingDwordMemLoad`: `mov`/`cmovcc`/register-writing ALU/`imul`/
bit-scan/`div`/`movzx`/`movsx` into `r32` from `[mem]`) so offset loads must
sign-extend via `movsxd` (`REX.W + 0x63`) rather than zero-extend. -/
@[expose] def allDwordOffsetLoadsSignExtended
    (insns : List WordSimdInsn) : Bool :=
  listAll (fun ins => !isZeroExtendingDwordMemLoad ins) insns

/-! ## 4. Explicit Kernel-Checked Certificates & Soundness (`[]` Axioms) -/

/-- Explicit kernel-checked bounded-loop leaf ABI certificate (base-name-only
store tier). -/
structure BoundedLoopLeafAbiStoreBaseNamesOnlyCert
    (allowedStoreBases : List Gpr) (textLen : Nat)
    (trace : List (Nat × Nat × WordSimdInsn)) : Prop where
  hasRet : ∃ e, e ∈ trace ∧ isWordRetInsn e.2.2 = true
  entryAtZero : ∃ e, e ∈ trace ∧ e.1 = 0
  noCalleeSavedWrite : ∀ e, e ∈ trace →
    ∀ g, g ∈ wordInsnWritesGprs e.2.2 → g.isCalleeSaved = false
  noStackOrFrameTouch : ∀ e, e ∈ trace →
    wordInsnTouchesStackOrFrame e.2.2 = false
  storeBaseNamesOnly : ∀ e, e ∈ trace →
    ∀ m, wordInsnStoreAddr? e.2.2 = some m →
      memAddrBaseNameIn allowedStoreBases m = true
  noForbiddenControlOrTrap : ∀ e, e ∈ trace →
    wordInsnIsForbiddenControlOrTrap e.2.2 = false
  noSegEscape : ∀ e, e ∈ trace → wordInsnHasSegEscape e.2.2 = false
  noAddr32 : ∀ e, e ∈ trace → wordInsnHasAddr32 e.2.2 = false
  noBaselessMem : ∀ e, e ∈ trace → wordInsnHasBaselessMem e.2.2 = false
  branchTargetsValid : ∀ e, e ∈ trace →
    ∀ tgt, insnBranchTarget? e.1 e.2.1 e.2.2 = some tgt →
      ∃ t, intToBoundNat? textLen tgt = some t ∧
        ∃ e', e' ∈ trace ∧ e'.1 = t
  fallthroughsValid : ∀ e, e ∈ trace →
    insnHasFallthrough e.2.2 = true →
      ∃ e', e' ∈ trace ∧ e'.1 = e.1 + e.2.1
  ymmCleanBeforeEveryRet : ∃ dirtyMap : List (Nat × Bool),
    ymmInvariantOk textLen trace dirtyMap = true

/-- Explicit kernel-checked bounded-loop leaf ABI certificate (strict fixed
entry-base tier: every allowed store base retains its entry value across every
loop back-edge and every store has `index = none`). -/
structure BoundedLoopLeafAbiFixedBasesCert
    (allowedStoreBases : List Gpr) (textLen : Nat)
    (trace : List (Nat × Nat × WordSimdInsn)) : Prop where
  hasRet : ∃ e, e ∈ trace ∧ isWordRetInsn e.2.2 = true
  entryAtZero : ∃ e, e ∈ trace ∧ e.1 = 0
  noCalleeSavedWrite : ∀ e, e ∈ trace →
    ∀ g, g ∈ wordInsnWritesGprs e.2.2 → g.isCalleeSaved = false
  storeBasesNeverWritten : ∀ e, e ∈ trace →
    ∀ g, g ∈ wordInsnWritesGprs e.2.2 →
      gprInList g allowedStoreBases = false
  noStackOrFrameTouch : ∀ e, e ∈ trace →
    wordInsnTouchesStackOrFrame e.2.2 = false
  storesFixedBaseNoIndex : ∀ e, e ∈ trace →
    ∀ m, wordInsnStoreAddr? e.2.2 = some m →
      memAddrFixedBaseNoIndexIn allowedStoreBases m = true
  noForbiddenControlOrTrap : ∀ e, e ∈ trace →
    wordInsnIsForbiddenControlOrTrap e.2.2 = false
  noSegEscape : ∀ e, e ∈ trace → wordInsnHasSegEscape e.2.2 = false
  noAddr32 : ∀ e, e ∈ trace → wordInsnHasAddr32 e.2.2 = false
  noBaselessMem : ∀ e, e ∈ trace → wordInsnHasBaselessMem e.2.2 = false
  branchTargetsValid : ∀ e, e ∈ trace →
    ∀ tgt, insnBranchTarget? e.1 e.2.1 e.2.2 = some tgt →
      ∃ t, intToBoundNat? textLen tgt = some t ∧
        ∃ e', e' ∈ trace ∧ e'.1 = t
  fallthroughsValid : ∀ e, e ∈ trace →
    insnHasFallthrough e.2.2 = true →
      ∃ e', e' ∈ trace ∧ e'.1 = e.1 + e.2.1
  ymmCleanBeforeEveryRet : ∃ dirtyMap : List (Nat × Bool),
    ymmInvariantOk textLen trace dirtyMap = true

/-- Primary bounded-loop leaf ABI certificate alias. -/
abbrev BoundedLoopLeafAbiCert := BoundedLoopLeafAbiFixedBasesCert

private theorem blListAll_mem {α : Type} (p : α → Bool) :
    ∀ (xs : List α), listAll p xs = true → ∀ x, x ∈ xs → p x = true := by
  intro xs hAll x hMem
  induction xs with
  | nil => nomatch hMem
  | cons y ys ih =>
    dsimp only [listAll] at hAll
    rw [Anneal.InitLemmas.listFoldrComp_cons] at hAll
    cases hMem with
    | head _ => exact wsBandLeft hAll
    | tail _ htl => exact ih (wsBandRight hAll) htl

private theorem blListAny_exists {α : Type} (p : α → Bool) :
    ∀ (xs : List α), listAny p xs = true → ∃ x, x ∈ xs ∧ p x = true := by
  intro xs hAny
  induction xs with
  | nil =>
    dsimp only [listAny, Anneal.InitLemmas.listFoldrComp] at hAny
    exact Bool.noConfusion hAny
  | cons y ys ih =>
    dsimp only [listAny] at hAny
    rw [Anneal.InitLemmas.listFoldrComp_cons] at hAny
    cases hp : p y with
    | true => exact ⟨y, List.Mem.head _, hp⟩
    | false =>
      rw [hp] at hAny
      have ⟨x, hxMem, hxP⟩ := ih hAny
      exact ⟨x, List.Mem.tail _ hxMem, hxP⟩

private theorem blNatEqOfBeq {a b : Nat} (h : Nat.beq a b = true) : a = b :=
  Nat.eq_of_beq_eq_true h

private theorem mem_map_fst_exists
    (trace : List (Nat × Nat × WordSimdInsn)) (t : Nat)
    (hxMem : t ∈ trace.map (fun e => e.1)) :
    ∃ e, e ∈ trace ∧ e.1 = t := by
  induction trace with
  | nil => nomatch hxMem
  | cons hd tl ih =>
    dsimp only [List.map] at hxMem
    cases hxMem with
    | head _ => exact ⟨hd, List.Mem.head _, rfl⟩
    | tail _ htl =>
      have ⟨e, heMem, heEq⟩ := ih htl
      exact ⟨e, List.Mem.tail _ heMem, heEq⟩

private theorem natListContains_traceStarts_exists
    (trace : List (Nat × Nat × WordSimdInsn)) (t : Nat)
    (h : natListContains (traceStarts trace) t = true) :
    ∃ e, e ∈ trace ∧ e.1 = t := by
  dsimp only [natListContains, traceStarts] at h
  have ⟨x, hxMem, hxEq⟩ := blListAny_exists (fun x => Nat.beq x t)
    (trace.map (fun e => e.1)) h
  have hXeqT : x = t := blNatEqOfBeq hxEq
  subst hXeqT
  exact mem_map_fst_exists trace x hxMem

private theorem entryBranchTargetOk_sound (textLen : Nat)
    (trace : List (Nat × Nat × WordSimdInsn))
    (e : Nat × Nat × WordSimdInsn)
    (h : entryBranchTargetOk textLen (traceStarts trace) e = true) :
    ∀ tgt, insnBranchTarget? e.1 e.2.1 e.2.2 = some tgt →
      ∃ t, intToBoundNat? textLen tgt = some t ∧
        ∃ e', e' ∈ trace ∧ e'.1 = t := by
  intro tgt hTgt
  dsimp only [entryBranchTargetOk] at h
  rw [hTgt] at h
  dsimp only at h
  cases hBound : intToBoundNat? textLen tgt with
  | none =>
    rw [hBound] at h
    exact Bool.noConfusion h
  | some t =>
    rw [hBound] at h
    exact ⟨t, rfl, natListContains_traceStarts_exists trace t h⟩

private theorem entryFallthroughOk_sound
    (trace : List (Nat × Nat × WordSimdInsn))
    (e : Nat × Nat × WordSimdInsn)
    (h : entryFallthroughOk (traceStarts trace) e = true) :
    insnHasFallthrough e.2.2 = true →
      ∃ e', e' ∈ trace ∧ e'.1 = e.1 + e.2.1 := by
  intro hFall
  dsimp only [entryFallthroughOk] at h
  rw [wsIteTrue hFall] at h
  exact natListContains_traceStarts_exists trace (e.1 + e.2.1) h

/-- Soundness theorem (`[]` axioms) for the base-name-only bounded-loop tier.
-/
theorem checkBoundedLoopAbiSfiStoreBaseNamesOnly_sound
    (allowedStoreBases : List Gpr) (textLen : Nat)
    (trace : List (Nat × Nat × WordSimdInsn))
    (h : checkBoundedLoopAbiSfiStoreBaseNamesOnly allowedStoreBases textLen
      trace = true) :
    BoundedLoopLeafAbiStoreBaseNamesOnlyCert allowedStoreBases textLen trace := by
  dsimp only [checkBoundedLoopAbiSfiStoreBaseNamesOnly] at h
  have h1 := wsBandLeft h
  have hYmm := wsBandRight h
  have h2 := wsBandLeft h1
  have hAll := wsBandRight h1
  have hRetB := wsBandLeft h2
  have hZeroB := wsBandRight h2
  dsimp only [hasAtLeastOneRet] at hRetB
  dsimp only [hasEntryAtZero] at hZeroB
  have hRetEx := blListAny_exists (fun e => isWordRetInsn e.2.2) trace hRetB
  have hZeroEx := blListAny_exists (fun e => Nat.beq e.1 0) trace hZeroB
  have hMemOk := blListAll_mem _ trace hAll
  refine ⟨hRetEx, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ⟨computeYmmDirtyMap textLen trace, hYmm⟩⟩
  · cases hZeroEx with
    | intro e he => exact ⟨e, he.1, blNatEqOfBeq he.2⟩
  · intro e hMem g hInWr
    have hOk := wsBandLeft (wsBandLeft (hMemOk e hMem))
    dsimp only [insnBoundedLoopAbiSfiStoreBaseNamesOnlyOk] at hOk
    have hCs := wsBandRight (wsBandLeft hOk)
    dsimp only [wordInsnPreservesCalleeSaved] at hCs
    exact wsBoolFalseOfNotTrue
      (blListAll_mem (fun (r : Gpr) => !r.isCalleeSaved)
        (wordInsnWritesGprs e.2.2) hCs g hInWr)
  · intro e hMem
    have hOk := wsBandLeft (wsBandLeft (hMemOk e hMem))
    dsimp only [insnBoundedLoopAbiSfiStoreBaseNamesOnlyOk] at hOk
    exact wsBoolFalseOfNotTrue (wsBandRight (wsBandLeft (wsBandLeft hOk)))
  · intro e hMem m hSt
    have hOk := wsBandLeft (wsBandLeft (hMemOk e hMem))
    dsimp only [insnBoundedLoopAbiSfiStoreBaseNamesOnlyOk] at hOk
    have hConf := wsBandRight hOk
    dsimp only [wordInsnStoreBaseNameOnly] at hConf
    rw [hSt] at hConf
    exact hConf
  · intro e hMem
    have hOk := wsBandLeft (wsBandLeft (hMemOk e hMem))
    dsimp only [insnBoundedLoopAbiSfiStoreBaseNamesOnlyOk] at hOk
    have h5 := wsBandLeft
      (wsBandLeft (wsBandLeft (wsBandLeft (wsBandLeft hOk))))
    exact wsBoolFalseOfNotTrue (wsBandLeft h5)
  · intro e hMem
    have hOk := wsBandLeft (wsBandLeft (hMemOk e hMem))
    dsimp only [insnBoundedLoopAbiSfiStoreBaseNamesOnlyOk] at hOk
    have h5 := wsBandLeft
      (wsBandLeft (wsBandLeft (wsBandLeft (wsBandLeft hOk))))
    exact wsBoolFalseOfNotTrue (wsBandRight h5)
  · intro e hMem
    have hOk := wsBandLeft (wsBandLeft (hMemOk e hMem))
    dsimp only [insnBoundedLoopAbiSfiStoreBaseNamesOnlyOk] at hOk
    have h4 := wsBandLeft (wsBandLeft (wsBandLeft (wsBandLeft hOk)))
    exact wsBoolFalseOfNotTrue (wsBandRight h4)
  · intro e hMem
    have hOk := wsBandLeft (wsBandLeft (hMemOk e hMem))
    dsimp only [insnBoundedLoopAbiSfiStoreBaseNamesOnlyOk] at hOk
    have h3 := wsBandLeft (wsBandLeft (wsBandLeft hOk))
    exact wsBoolFalseOfNotTrue (wsBandRight h3)
  · intro e hMem
    exact entryBranchTargetOk_sound textLen trace e
      (wsBandRight (wsBandLeft (hMemOk e hMem)))
  · intro e hMem
    exact entryFallthroughOk_sound trace e (wsBandRight (hMemOk e hMem))

/-- Soundness theorem (`[]` axioms) for the strict fixed entry-base
bounded-loop tier. -/
theorem checkBoundedLoopAbiSfiFixedBases_sound
    (allowedStoreBases : List Gpr) (textLen : Nat)
    (trace : List (Nat × Nat × WordSimdInsn))
    (h : checkBoundedLoopAbiSfiFixedBases allowedStoreBases textLen trace =
      true) :
    BoundedLoopLeafAbiFixedBasesCert allowedStoreBases textLen trace := by
  dsimp only [checkBoundedLoopAbiSfiFixedBases] at h
  have h1 := wsBandLeft h
  have hYmm := wsBandRight h
  have h2 := wsBandLeft h1
  have hAll := wsBandRight h1
  have hRetB := wsBandLeft h2
  have hZeroB := wsBandRight h2
  dsimp only [hasAtLeastOneRet] at hRetB
  dsimp only [hasEntryAtZero] at hZeroB
  have hRetEx := blListAny_exists (fun e => isWordRetInsn e.2.2) trace hRetB
  have hZeroEx := blListAny_exists (fun e => Nat.beq e.1 0) trace hZeroB
  have hMemOk := blListAll_mem _ trace hAll
  refine ⟨hRetEx, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ⟨computeYmmDirtyMap textLen trace, hYmm⟩⟩
  · cases hZeroEx with
    | intro e he => exact ⟨e, he.1, blNatEqOfBeq he.2⟩
  · intro e hMem g hInWr
    have hOk := wsBandLeft (wsBandLeft (hMemOk e hMem))
    dsimp only [insnBoundedLoopAbiSfiFixedBasesOk] at hOk
    have hCs := wsBandRight (wsBandLeft (wsBandLeft hOk))
    dsimp only [wordInsnPreservesCalleeSaved] at hCs
    exact wsBoolFalseOfNotTrue
      (blListAll_mem (fun (r : Gpr) => !r.isCalleeSaved)
        (wordInsnWritesGprs e.2.2) hCs g hInWr)
  · intro e hMem g hInWr
    have hOk := wsBandLeft (wsBandLeft (hMemOk e hMem))
    dsimp only [insnBoundedLoopAbiSfiFixedBasesOk] at hOk
    have hPr := wsBandRight (wsBandLeft hOk)
    dsimp only [wordInsnPreservesRegs] at hPr
    exact wsBoolFalseOfNotTrue
      (blListAll_mem (fun (r : Gpr) => !gprInList r allowedStoreBases)
        (wordInsnWritesGprs e.2.2) hPr g hInWr)
  · intro e hMem
    have hOk := wsBandLeft (wsBandLeft (hMemOk e hMem))
    dsimp only [insnBoundedLoopAbiSfiFixedBasesOk] at hOk
    have hL3 := wsBandLeft (wsBandLeft (wsBandLeft hOk))
    exact wsBoolFalseOfNotTrue (wsBandRight hL3)
  · intro e hMem m hSt
    have hOk := wsBandLeft (wsBandLeft (hMemOk e hMem))
    dsimp only [insnBoundedLoopAbiSfiFixedBasesOk] at hOk
    have hConf := wsBandRight hOk
    dsimp only [wordInsnStoreFixedBaseNoIndex] at hConf
    rw [hSt] at hConf
    exact hConf
  · intro e hMem
    have hOk := wsBandLeft (wsBandLeft (hMemOk e hMem))
    dsimp only [insnBoundedLoopAbiSfiFixedBasesOk] at hOk
    have hL6 := wsBandLeft (wsBandLeft
      (wsBandLeft (wsBandLeft (wsBandLeft (wsBandLeft hOk)))))
    exact wsBoolFalseOfNotTrue (wsBandLeft hL6)
  · intro e hMem
    have hOk := wsBandLeft (wsBandLeft (hMemOk e hMem))
    dsimp only [insnBoundedLoopAbiSfiFixedBasesOk] at hOk
    have hL6 := wsBandLeft (wsBandLeft
      (wsBandLeft (wsBandLeft (wsBandLeft (wsBandLeft hOk)))))
    exact wsBoolFalseOfNotTrue (wsBandRight hL6)
  · intro e hMem
    have hOk := wsBandLeft (wsBandLeft (hMemOk e hMem))
    dsimp only [insnBoundedLoopAbiSfiFixedBasesOk] at hOk
    have hL5 := wsBandLeft
      (wsBandLeft (wsBandLeft (wsBandLeft (wsBandLeft hOk))))
    exact wsBoolFalseOfNotTrue (wsBandRight hL5)
  · intro e hMem
    have hOk := wsBandLeft (wsBandLeft (hMemOk e hMem))
    dsimp only [insnBoundedLoopAbiSfiFixedBasesOk] at hOk
    have hL4 := wsBandLeft (wsBandLeft (wsBandLeft (wsBandLeft hOk)))
    exact wsBoolFalseOfNotTrue (wsBandRight hL4)
  · intro e hMem
    exact entryBranchTargetOk_sound textLen trace e
      (wsBandRight (wsBandLeft (hMemOk e hMem)))
  · intro e hMem
    exact entryFallthroughOk_sound trace e (wsBandRight (hMemOk e hMem))

/-- Soundness of `allDwordOffsetLoadsSignExtended` (`[]` axioms): no
instruction in `insns` is a zero-extending 32-bit-destination memory-source GPR
load (`isZeroExtendingDwordMemLoad`). -/
theorem allDwordOffsetLoadsSignExtended_sound (insns : List WordSimdInsn)
    (h : allDwordOffsetLoadsSignExtended insns = true) :
    ∀ ins, ins ∈ insns → isZeroExtendingDwordMemLoad ins = false := by
  intro ins hMem
  exact wsBoolFalseOfNotTrue
    (blListAll_mem (fun i => !isZeroExtendingDwordMemLoad i) insns h ins hMem)

/-! ## 5. Arbitrary-Length CFG Path Soundness for `ymmInvariantOk` (`[]`) -/

/-- One-step YMM dirty-state transition for instruction `ins`. -/
@[expose] def stepYmmDirty (ins : WordSimdInsn) (d : Bool) : Bool :=
  if isWordVzeroupperInsn ins then false
  else d || wordInsnTouchesUpperYmm ins

/-- Inductive reachability relation along arbitrary-length CFG paths (including
loop back-edges and conditional branches) starting from entry `(0, false)`. -/
inductive CfgYmmReachable (textLen : Nat)
    (trace : List (Nat × Nat × WordSimdInsn)) : Nat → Bool → Prop where
  | entry : CfgYmmReachable textLen trace 0 false
  | fallthrough (e : Nat × Nat × WordSimdInsn) (d : Bool)
      (hReach : CfgYmmReachable textLen trace e.1 d)
      (hInTrace : e ∈ trace)
      (hFall : insnHasFallthrough e.2.2 = true) :
      CfgYmmReachable textLen trace (e.1 + e.2.1) (stepYmmDirty e.2.2 d)
  | branch (e : Nat × Nat × WordSimdInsn) (d : Bool)
      (tgt : Int) (t : Nat)
      (hReach : CfgYmmReachable textLen trace e.1 d)
      (hInTrace : e ∈ trace)
      (hTgt : insnBranchTarget? e.1 e.2.1 e.2.2 = some tgt)
      (hBound : intToBoundNat? textLen tgt = some t) :
      CfgYmmReachable textLen trace t (stepYmmDirty e.2.2 d)

private theorem stepYmmDirty_mono (ins : WordSimdInsn) (d m : Bool)
    (hdm : d = true → m = true) :
    stepYmmDirty ins d = true →
      (if isWordVzeroupperInsn ins then false
       else m || wordInsnTouchesUpperYmm ins) = true := by
  intro hdOut
  dsimp only [stepYmmDirty] at hdOut
  cases hVz : isWordVzeroupperInsn ins with
  | true =>
    rw [wsIteTrue hVz] at hdOut
    exact Bool.noConfusion hdOut
  | false =>
    rw [wsIteFalse hVz] at hdOut
    rw [wsIteFalse (rfl : false = false)]
    cases d with
    | false =>
      cases hU : wordInsnTouchesUpperYmm ins with
      | false =>
        rw [hU] at hdOut
        exact Bool.noConfusion hdOut
      | true => cases m <;> rfl
    | true =>
      have hm : m = true := hdm rfl
      rw [hm]
      rfl

/-- Arbitrary-length CFG path soundness (`[]` axioms): whenever
`ymmInvariantOk textLen trace dirtyMap = true`, EVERY CFG path from `(0, false)`
through any number of loop iterations reaches every `ret` instruction with
clean upper-`YMM` state (`d = false`). -/
theorem ymmInvariantOk_cfg_sound (textLen : Nat)
    (trace : List (Nat × Nat × WordSimdInsn))
    (dirtyMap : List (Nat × Bool))
    (hInv : ymmInvariantOk textLen trace dirtyMap = true) :
    (∀ pc d, CfgYmmReachable textLen trace pc d →
      d = true → lookupDirty dirtyMap pc = true) ∧
    (∀ e d, e ∈ trace → isWordRetInsn e.2.2 = true →
      CfgYmmReachable textLen trace e.1 d → d = false) := by
  have hMemInv := blListAll_mem
    (ymmEntryInvariantOk textLen (traceStarts trace) dirtyMap) trace hInv
  have hReachSound :
      ∀ pc d, CfgYmmReachable textLen trace pc d →
        d = true → lookupDirty dirtyMap pc = true := by
    intro pc d hReach
    induction hReach with
    | entry => intro hFalse; exact Bool.noConfusion hFalse
    | fallthrough e d _ hInTrace hFall ih =>
      intro hdOut
      have hEnt := hMemInv e hInTrace
      dsimp only [ymmEntryInvariantOk] at hEnt
      have hFallOk := wsBandRight (wsBandLeft hEnt)
      rw [wsIteTrue hFall] at hFallOk
      have hImp := wsBandRight hFallOk
      have hMapOut := stepYmmDirty_mono e.2.2 d (lookupDirty dirtyMap e.1) ih hdOut
      rw [hMapOut] at hImp
      exact hImp
    | branch e d tgt t _ hInTrace hTgt hBound ih =>
      intro hdOut
      have hEnt := hMemInv e hInTrace
      dsimp only [ymmEntryInvariantOk] at hEnt
      have hBrOk := wsBandRight hEnt
      rw [hTgt] at hBrOk
      dsimp only at hBrOk
      rw [hBound] at hBrOk
      dsimp only at hBrOk
      have hImp := wsBandRight hBrOk
      have hMapOut := stepYmmDirty_mono e.2.2 d (lookupDirty dirtyMap e.1) ih hdOut
      rw [hMapOut] at hImp
      exact hImp
  refine ⟨hReachSound, ?_⟩
  intro e d hInTrace hRet hReach
  have hEnt := hMemInv e hInTrace
  dsimp only [ymmEntryInvariantOk] at hEnt
  have hRetOk := wsBandLeft (wsBandLeft hEnt)
  rw [wsIteTrue hRet] at hRetOk
  have hMapFalse : lookupDirty dirtyMap e.1 = false :=
    wsBoolFalseOfNotTrue hRetOk
  cases d with
  | false => rfl
  | true =>
    have hMapTrue := hReachSound e.1 true hReach rfl
    rw [hMapFalse] at hMapTrue
    exact Bool.noConfusion hMapTrue

/-! ## 6. Positive & Negative Unit Canaries (`[]` Axioms) -/

@[expose] def canaryWordCfg : DecodeConfig :=
  { requireRelocForRip := true, bmi1 := false }

/-- Positive looped AVX2 16-bit word kernel (34 bytes, chunked `≤ 32` per
literal for Pass-1 compatibility):
`loop_top: cmp byte [r8], 0; jz skip_block; movsxd rax, dword [rsi];`
`vpaddw ymm0, ymm0, ymmword [rdi+rax]; vmovdqu ymmword [rdi], ymm0;`
`skip_block: add r8, 1; add rsi, 4; dec ecx; jnz loop_top; vzeroupper; ret`.
-/
@[expose] def canaryLoopedWordKernelBytes : List UInt8 :=
  [ 0x41, 0x80, 0x38, 0x00,
    0x74, 0x0C,
    0x48, 0x63, 0x06,
    0xC5, 0xFD, 0xFD, 0x04, 0x07,
    0xC5, 0xFE, 0x7F, 0x07 ] ++
  [ 0x49, 0x83, 0xC0, 0x01,
    0x48, 0x83, 0xC6, 0x04,
    0xFF, 0xC9,
    0x75, 0xE2,
    0xC5, 0xF8, 0x77,
    0xC3 ]

@[expose] def canaryLoopedWordTrace : List (Nat × Nat × WordSimdInsn) :=
  match decodeStreamWordSimd canaryWordCfg [] canaryLoopedWordKernelBytes with
  | some tr => tr
  | none => []

theorem canary_looped_word_kernel_coverage :
    localDecodeCoverageOkWordSimd canaryWordCfg []
      canaryLoopedWordKernelBytes = true := rfl

theorem canary_looped_word_kernel_abi_ok :
    checkBoundedLoopAbiSfiFixedBases [.rdi]
      canaryLoopedWordKernelBytes.length canaryLoopedWordTrace = true := rfl

theorem canary_looped_word_kernel_cert :
    BoundedLoopLeafAbiCert [.rdi]
      canaryLoopedWordKernelBytes.length canaryLoopedWordTrace :=
  checkBoundedLoopAbiSfiFixedBases_sound [.rdi]
    canaryLoopedWordKernelBytes.length canaryLoopedWordTrace
    canary_looped_word_kernel_abi_ok

theorem canary_looped_word_kernel_signed_offsets :
    allDwordOffsetLoadsSignExtended
      (canaryLoopedWordTrace.map (fun e => e.2.2)) = true := rfl

/-- Zero-extending 32-bit dword load regression guard: `44 8B 46 04`
(`mov r8d, dword [rsi+4]`) decodes as zero-extending `.movRegRm .s32` and is
explicitly rejected by `allDwordOffsetLoadsSignExtended`, whereas
`4C 63 46 04` (`movsxd r8, dword [rsi+4]`) decodes as `.movsxd` and is
accepted. -/
theorem canary_mov_r8d_zero_ext_vs_movsxd :
    let badBytes : List UInt8 := [0x44, 0x8B, 0x46, 0x04, 0xC3]
    let goodBytes : List UInt8 := [0x4C, 0x63, 0x46, 0x04, 0xC3]
    let badIns := decodeOneWordSimd canaryWordCfg [] 0 badBytes
    let goodIns := decodeOneWordSimd canaryWordCfg [] 0 goodBytes
    badIns = some (.base (.movRegRm .s32 .r8
      (.mem (.gpr none false (some .rsi) none 4))), 4) ∧
    goodIns = some (.base (.movsxd .r8
      (.mem (.gpr none false (some .rsi) none 4))), 4) ∧
    (match badIns with
     | some (i, _) =>
       isZeroExtendingDwordMemLoad i = true ∧
       isSignExtendingDwordMemLoad i = false ∧
       allDwordOffsetLoadsSignExtended [i] = false
     | none => False) ∧
    (match goodIns with
     | some (i, _) =>
       isZeroExtendingDwordMemLoad i = false ∧
       isSignExtendingDwordMemLoad i = true ∧
       allDwordOffsetLoadsSignExtended [i] = true
     | none => False) :=
  ⟨rfl, rfl, ⟨rfl, rfl, rfl⟩, ⟨rfl, rfl, rfl⟩⟩

/-- Regression guard for non-`mov` 32-bit-destination memory-source GPR loads:
`44 0F 45 46 04` (`cmovne r8d, dword [rsi+4]`) and `44 03 46 04`
(`add r8d, dword [rsi+4]`) both zero-extend into `r8` and are rejected by
`allDwordOffsetLoadsSignExtended`. -/
theorem canary_cmovcc_and_alu_r32_zero_ext_rejected :
    let cmovBytes : List UInt8 := [0x44, 0x0F, 0x45, 0x46, 0x04, 0xC3]
    let addBytes : List UInt8 := [0x44, 0x03, 0x46, 0x04, 0xC3]
    let cmovIns := decodeOneWordSimd canaryWordCfg [] 0 cmovBytes
    let addIns := decodeOneWordSimd canaryWordCfg [] 0 addBytes
    cmovIns = some (.cmovcc .ne .s32 .r8
      (.mem (.gpr none false (some .rsi) none 4)), 5) ∧
    addIns = some (.base (.aluRegRm .s32 .add .r8
      (.mem (.gpr none false (some .rsi) none 4))), 4) ∧
    (match cmovIns with
     | some (i, _) =>
       isZeroExtendingDwordMemLoad i = true ∧
       allDwordOffsetLoadsSignExtended [i] = false
     | none => False) ∧
    (match addIns with
     | some (i, _) =>
       isZeroExtendingDwordMemLoad i = true ∧
       allDwordOffsetLoadsSignExtended [i] = false
     | none => False) :=
  ⟨rfl, rfl, ⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩

/-- High-byte vs low-byte 8-bit AST preservation canary: without an active
`REX` prefix, `AH`/`CH`/`DH`/`BH` decode to `.highByte` rather than collapsing
into `.reg .rax`/`.rcx`/`.rdx`/`.rbx` (`AL`/`CL`/`DL`/`BL`). -/
theorem canary_high_byte_distinct_from_low_byte :
    decodeOneWordSimd canaryWordCfg [] 0 [0xB0, 0x12] =
      some (.movImm8 (.reg .rax) 0x12, 2) ∧
    decodeOneWordSimd canaryWordCfg [] 0 [0xB4, 0x12] =
      some (.movImm8 (.highByte .ah) 0x12, 2) ∧
    decodeOneWordSimd canaryWordCfg [] 0 [0x0F, 0xB6, 0xC0] =
      some (.movzx .s32 .s8 .rax (.reg .rax), 3) ∧
    decodeOneWordSimd canaryWordCfg [] 0 [0x0F, 0xB6, 0xC4] =
      some (.movzx .s32 .s8 .rax (.highByte .ah), 3) ∧
    decodeOneWordSimd canaryWordCfg [] 0 [0x00, 0xC0] =
      some (.aluRmReg8 false .add (.reg .rax) (.reg .rax), 2) ∧
    decodeOneWordSimd canaryWordCfg [] 0 [0x00, 0xC4] =
      some (.aluRmReg8 false .add (.highByte .ah) (.reg .rax), 2) :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Negative CFG and SFI single-cause rejections:
1. `jz` jumping over `vzeroupper` to `ret` leaves upper-YMM dirty on the
   taken path and is rejected by `checkBoundedLoopAbiSfiFixedBases`;
2. Mid-instruction jump (`jz +1` landing at offset `3` inside `48 83 C0 01`
   at offsets `2..5`) is rejected;
3. Out-of-bounds jump (`jz +100` past `textLen`) is rejected;
4. Loop pointer bump `add rdi, 32` is rejected by `FixedBases` while accepted
   by `StoreBaseNamesOnly`;
5. High-byte `mov bh, 0` (clobbers `.rbx` without REX) and `mov bpl, 0` (with
   REX `0x40`) are both rejected;
6. Falling off the end of `.text` without `ret` is rejected. -/
theorem canary_negative_cfg_and_sfi_rejections :
    let bypassVzuBytes : List UInt8 :=
      [ 0xC5, 0xF5, 0xFD, 0xC2,
        0x74, 0x03,
        0xC5, 0xF8, 0x77,
        0xC3 ]
    let bypassTrace := match decodeStreamWordSimd canaryWordCfg []
        bypassVzuBytes with | some t => t | none => []
    let midJumpBytes : List UInt8 :=
      [ 0x74, 0x01, 0x48, 0x83, 0xC0, 0x01, 0xC3 ]
    let midTrace := match decodeStreamWordSimd canaryWordCfg []
        midJumpBytes with | some t => t | none => []
    let oobJumpBytes : List UInt8 := [ 0x74, 0x40, 0xC3 ]
    let oobTrace := match decodeStreamWordSimd canaryWordCfg []
        oobJumpBytes with | some t => t | none => []
    let bumpLoopBytes : List UInt8 :=
      [ 0xC5, 0xFE, 0x7F, 0x07,
        0x48, 0x83, 0xC7, 0x20,
        0xFF, 0xC9,
        0x75, 0xF4,
        0xC5, 0xF8, 0x77,
        0xC3 ]
    let bumpTrace := match decodeStreamWordSimd canaryWordCfg []
        bumpLoopBytes with | some t => t | none => []
    let bhClobberTrace := match decodeStreamWordSimd canaryWordCfg []
        [ 0xB7, 0x00, 0xC3 ] with | some t => t | none => []
    let bplClobberTrace := match decodeStreamWordSimd canaryWordCfg []
        [ 0x40, 0xB5, 0x00, 0xC3 ] with | some t => t | none => []
    let falloffTrace := match decodeStreamWordSimd canaryWordCfg []
        [ 0xC3, 0x90 ] with | some t => t | none => []
    bypassTrace.length = 4 ∧
    checkBoundedLoopAbiSfiFixedBases [.rdi] bypassVzuBytes.length
      bypassTrace = false ∧
    midTrace.length = 3 ∧
    checkBoundedLoopAbiSfiFixedBases [.rdi] midJumpBytes.length
      midTrace = false ∧
    oobTrace.length = 2 ∧
    checkBoundedLoopAbiSfiFixedBases [.rdi] oobJumpBytes.length
      oobTrace = false ∧
    bumpTrace.length = 6 ∧
    checkBoundedLoopAbiSfiFixedBases [.rdi] bumpLoopBytes.length
      bumpTrace = false ∧
    checkBoundedLoopAbiSfiStoreBaseNamesOnly [.rdi] bumpLoopBytes.length
      bumpTrace = true ∧
    bhClobberTrace.length = 2 ∧
    checkBoundedLoopAbiSfiFixedBases [.rdi] 3 bhClobberTrace = false ∧
    bplClobberTrace.length = 2 ∧
    checkBoundedLoopAbiSfiFixedBases [.rdi] 4 bplClobberTrace = false ∧
    falloffTrace.length = 2 ∧
    checkBoundedLoopAbiSfiFixedBases [.rdi] 2 falloffTrace = false :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Comprehensive VEX 16-bit word/byte SIMD + extended scalar ISA decode
canaries verified against GNU `as`. -/
theorem canary_word_simd_isa_decode :
    decodeOneWordSimd canaryWordCfg [] 0 [0xC5, 0xED, 0xF9, 0xCB] =
      some (.vbinWord .vpsubw true 1 2 (.reg 3), 4) ∧
    decodeOneWordSimd canaryWordCfg [] 0 [0xC5, 0xED, 0xD9, 0xCB] =
      some (.vbinWord .vpsubusw true 1 2 (.reg 3), 4) ∧
    decodeOneWordSimd canaryWordCfg [] 0 [0xC5, 0xED, 0xE3, 0xCB] =
      some (.vbinWord .vpavgw true 1 2 (.reg 3), 4) ∧
    decodeOneWordSimd canaryWordCfg [] 0 [0xC4, 0xE2, 0x7D, 0x1D, 0xCA] =
      some (.vunaryWord .vpabsw true 1 (.reg 2), 5) ∧
    decodeOneWordSimd canaryWordCfg [] 0 [0xC5, 0xED, 0xDF, 0xCB] =
      some (.vbinWord .vpandn true 1 2 (.reg 3), 4) ∧
    decodeOneWordSimd canaryWordCfg [] 0 [0xC5, 0xF5, 0x71, 0xD2, 0x03] =
      some (.vshiftImm .vpsrlw true 1 2 3, 5) ∧
    decodeOneWordSimd canaryWordCfg [] 0 [0xC5, 0xF5, 0x71, 0xE2, 0x03] =
      some (.vshiftImm .vpsraw true 1 2 3, 5) ∧
    decodeOneWordSimd canaryWordCfg [] 0 [0xC5, 0xF5, 0x71, 0xF2, 0x03] =
      some (.vshiftImm .vpsllw true 1 2 3, 5) ∧
    decodeOneWordSimd canaryWordCfg [] 0 [0xC5, 0xF5, 0x73, 0xFA, 0x04] =
      some (.vshiftImm .vpslldq true 1 2 4, 5) ∧
    decodeOneWordSimd canaryWordCfg [] 0 [0xC5, 0xF5, 0x73, 0xDA, 0x04] =
      some (.vshiftImm .vpsrldq true 1 2 4, 5) ∧
    decodeOneWordSimd canaryWordCfg [] 0 [0xC5, 0xED, 0x61, 0xCB] =
      some (.vbinWord .vpunpcklwd true 1 2 (.reg 3), 4) ∧
    decodeOneWordSimd canaryWordCfg [] 0 [0xC5, 0xED, 0x69, 0xCB] =
      some (.vbinWord .vpunpckhwd true 1 2 (.reg 3), 4) ∧
    decodeOneWordSimd canaryWordCfg [] 0 [0xC5, 0xED, 0x60, 0xCB] =
      some (.vbinWord .vpunpcklbw true 1 2 (.reg 3), 4) ∧
    decodeOneWordSimd canaryWordCfg [] 0 [0xC5, 0xED, 0x68, 0xCB] =
      some (.vbinWord .vpunpckhbw true 1 2 (.reg 3), 4) ∧
    decodeOneWordSimd canaryWordCfg [] 0
        [0xC4, 0xE3, 0x6D, 0x0F, 0xCB, 0x05] =
      some (.vpalignr true 1 2 (.reg 3) 5, 6) ∧
    decodeOneWordSimd canaryWordCfg [] 0 [0xC5, 0xFF, 0x70, 0xCA, 0x1B] =
      some (.vunaryWord (.vpshuflw 0x1B) true 1 (.reg 2), 5) ∧
    decodeOneWordSimd canaryWordCfg [] 0 [0xC5, 0xFE, 0x70, 0xCA, 0x1B] =
      some (.vunaryWord (.vpshufhw 0x1B) true 1 (.reg 2), 5) ∧
    decodeOneWordSimd canaryWordCfg [] 0 [0xC4, 0xE2, 0x6D, 0x00, 0xCB] =
      some (.vbinWord .vpshufb true 1 2 (.reg 3), 5) ∧
    decodeOneWordSimd canaryWordCfg [] 0 [0xC4, 0xE2, 0x7D, 0x79, 0x0F] =
      some (.vunaryWord .vpbroadcastw true 1
        (.mem (.gpr none false (some .rdi) none 0)), 5) ∧
    decodeOneWordSimd canaryWordCfg [] 0 [0xC5, 0xED, 0x67, 0xCB] =
      some (.vbinWord .vpackuswb true 1 2 (.reg 3), 4) ∧
    decodeOneWordSimd canaryWordCfg [] 0 [0xC5, 0xED, 0xF5, 0xCB] =
      some (.vbinWord .vpmaddwd true 1 2 (.reg 3), 4) ∧
    decodeOneWordSimd canaryWordCfg [] 0 [0xC5, 0xED, 0xD5, 0xCB] =
      some (.vbinWord .vpmullw true 1 2 (.reg 3), 4) ∧
    decodeOneWordSimd canaryWordCfg [] 0 [0xC5, 0xED, 0xE5, 0xCB] =
      some (.vbinWord .vpmulhw true 1 2 (.reg 3), 4) ∧
    decodeOneWordSimd canaryWordCfg [] 0 [0xC5, 0xED, 0x65, 0xCB] =
      some (.vbinWord .vpcmpgtw true 1 2 (.reg 3), 4) ∧
    decodeOneWordSimd canaryWordCfg [] 0 [0xC5, 0xED, 0x75, 0xCB] =
      some (.vbinWord .vpcmpeqw true 1 2 (.reg 3), 4) ∧
    decodeOneWordSimd canaryWordCfg [] 0
        [0xC4, 0xE3, 0x6D, 0x4C, 0xCB, 0x40] =
      some (.vpblendvb true 1 2 (.reg 3) 4, 6) ∧
    decodeOneWordSimd canaryWordCfg [] 0 [0xC5, 0xF9, 0x6E, 0xC8] =
      some (.vmovdToXmm false 1 (.reg .rax), 4) ∧
    decodeOneWordSimd canaryWordCfg [] 0 [0xC4, 0xE1, 0xF9, 0x7E, 0xC8] =
      some (.vmovdFromXmm true (.reg .rax) 1, 5) ∧
    decodeOneWordSimd canaryWordCfg [] 0
        [0x0F, 0x84, 0xDA, 0x00, 0x00, 0x00] =
      some (.jccRel .e (Int.ofNat 0xDA), 6) ∧
    decodeOneWordSimd canaryWordCfg [] 0 [0x49, 0xF7, 0xD8] =
      some (.base (.negRm .s64 false (.reg .r8)), 3) ∧
    decodeOneWordSimd canaryWordCfg [] 0 [0x49, 0x0F, 0xB6, 0x40, 0x01] =
      some (.movzx .s64 .s8 .rax
        (.mem (.gpr none false (some .r8) none 1)), 5) ∧
    decodeOneWordSimd canaryWordCfg [] 0 [0x49, 0x0F, 0xBF, 0x40, 0x02] =
      some (.movsx .s64 .s16 .rax
        (.mem (.gpr none false (some .r8) none 2)), 5) ∧
    decodeOneWordSimd canaryWordCfg [] 0 [0xC7, 0x07, 0x00, 0x00, 0x00, 0x00] =
      some (.movRmImm .s32
        (.mem (.gpr none false (some .rdi) none 0)) (Int.ofNat 0), 6) ∧
    decodeOneWordSimd canaryWordCfg [] 0 [0xC5, 0xE9, 0xC4, 0xC8, 0x03] =
      some (.vpinsrw 1 2 (.reg .rax) 3, 5) ∧
    decodeOneWordSimd canaryWordCfg [] 0 [0xC5, 0xF9, 0xC5, 0xC1, 0x03] =
      some (.vpextrw (.reg .rax) 1 3, 5) ∧
    decodeOneWordSimd canaryWordCfg [] 0 [0xC4, 0xE3, 0x79, 0x15, 0x0F, 0x03] =
      some (.vpextrw (.mem (.gpr none false (some .rdi) none 0)) 1 3, 6) ∧
    decodeOneWordSimd canaryWordCfg [] 0 [0xC4, 0xE2, 0x6D, 0x01, 0xCB] =
      some (.vbinWord .vphaddw true 1 2 (.reg 3), 5) ∧
    decodeOneWordSimd canaryWordCfg [] 0 [0xC4, 0xE2, 0x6D, 0x3E, 0xCB] =
      some (.vbinWord .vpmaxuw true 1 2 (.reg 3), 5) ∧
    decodeOneWordSimd canaryWordCfg [] 0 [0xC4, 0xE2, 0x6D, 0x3B, 0xCB] =
      none :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
   rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
   rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Flag liveness sanity check over `wordInsnFlagEffect`: `cmp byte [r8], 0; jz`
satisfies `backwardLiveFlagsStep` with `CF`/`PF`/`AF`/`ZF`/`SF`/`OF` defined
by `cmp`, whereas 8-bit `shl al, 8; jb` leaves `CF` undefined and is rejected
(`none`). -/
theorem canary_word_flag_effect_cmp_jz :
    let cmpEff := wordInsnFlagEffect
      (.aluRmImm8 false .cmp (.mem (.gpr none false (some .r8) none 0)) 0)
    let jzEff := wordInsnFlagEffect (.jccRel .e 12)
    let shl8Eff := wordInsnFlagEffect (.shiftRmImm8 .shl (.reg .rax) 8)
    let jcEff := wordInsnFlagEffect (.jccRel .b 12)
    (match backwardLiveFlagsStep jzEff FlagMask.dead with
     | none => none
     | some mid => backwardLiveFlagsStep cmpEff mid) = some FlagMask.dead ∧
    (match backwardLiveFlagsStep jcEff FlagMask.dead with
     | none => none
     | some mid => backwardLiveFlagsStep shl8Eff mid) = none :=
  ⟨rfl, rfl⟩

end Anneal.ElfX86
end
