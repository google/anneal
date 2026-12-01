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

public section
namespace Anneal.ElfX86

/-!
# VEX-Only 16-Bit Word/Byte SIMD, `jcc`, & Scalar Extensions
(`Anneal.ElfX86.WordSimd`)

Zero-TCB, Pass-1-portable (`0` `._unsafe_rec`, `0` `partial`,
`0` `noncomputable`, `0` `Nat.land`, `[]` axioms on structural theorems)
extension of `Anneal.ElfX86` covering:

1. **VEX-only AVX2 16-bit word & 8-bit byte SIMD opcodes:**
   `vpaddw`, `vpsubw`, `vpsubusw`, `vpaddusw`, `vpavgw`, `vpavgb`, `vpandn`,
   `vpaddb`, `vpsubb`, `vpsubusb`, `vpaddusb`, `vpsrlw`/`vpsraw`/`vpsllw`
   (both immediate and XMM/mem128 count forms), `vpslldq`/`vpsrldq`,
   `vpsrlq`/`vpsllq`, `vpunpcklwd`/`vpunpckhwd`/`vpunpcklbw`/`vpunpckhbw`,
   `vpalignr`, `vpshuflw`/`vpshufhw`, `vpshufb`, `vpbroadcastb`/`vpbroadcastw`,
   `vpackuswb`/`vpacksswb`, `vpmaddwd`/`vpmaddubsw`,
   `vpmullw`/`vpmulhw`/`vpmulhuw`/`vpmulhrsw`,
   `vpcmpgtw`/`vpcmpeqw`/`vpcmpgtb`/`vpcmpeqb`/`vpcmpgtd`/`vpcmpeqd`,
   `vpblendvb`/`vpblendw`, `vpmaxuw`, `vpabsb`/`vpabsw`/`vpabsd`,
   `vpmovsxbw`/`vpmovsxbd`/`vpmovsxwd`/`vpmovzxbw`/`vpmovzxbd`,
   `vmovd`/`vmovq` (GPR↔XMM), and register-to-register `vmovdqa`/`vmovdqu`/
   `vmovq`.
2. **Conditional branches & scalar loop/offset instructions:**
   `jccRel` (`0x70..0x7F` rel8 + `0x0F 0x80..0x8F` rel32), `cmovcc`,
   8/16/32/64-bit `cmp`/`test`/`alu` (`0x80`, `0x81`, `0x84`, `0x00..0x3D`,
   `0xA8..0xA9`), `inc`/`dec`, `neg`/`not`, shift-by-1/`cl`/`imm8`,
   `mov r8/r/m8`, `mov r/m, imm`, `movzx`, `movsx`, while keeping
   sign-extending `movsxd` (`REX.W + 0x63`) explicitly distinct from
   zero-extending `mov r32, r/m32` (`0x8B`).
-/

/-! ## 1. Condition Codes, Extended Sizes, & AST -/

/-- x86-64 architectural condition codes (`0x0..0xF`). -/
inductive CondCode where
  | o | no | b | ae | e | ne | be | a
  | s | ns | p | np | l | ge | le | g

@[expose] def condCodeToNat (cc : CondCode) : Nat :=
  match cc with
  | .o => 0  | .no => 1 | .b => 2   | .ae => 3
  | .e => 4  | .ne => 5 | .be => 6  | .a => 7
  | .s => 8  | .ns => 9 | .p => 10  | .np => 11
  | .l => 12 | .ge => 13 | .le => 14 | .g => 15

@[expose] def condCodeOfNat (n : Nat) : Option CondCode :=
  match n with
  | 0  => some .o  | 1  => some .no | 2  => some .b  | 3  => some .ae
  | 4  => some .e  | 5  => some .ne | 6  => some .be | 7  => some .a
  | 8  => some .s  | 9  => some .ns | 10 => some .p  | 11 => some .np
  | 12 => some .l  | 13 => some .ge | 14 => some .le | 15 => some .g
  | _  => none

@[expose] def CondCode.beq (x y : CondCode) : Bool :=
  Nat.beq (condCodeToNat x) (condCodeToNat y)

/-- Exact status flags read by `cc`. -/
@[expose] def condCodeReadsFlags (cc : CondCode) : FlagMask :=
  match cc with
  | .o | .no   => ⟨false, false, false, false, false, true⟩
  | .b | .ae   => ⟨true, false, false, false, false, false⟩
  | .e | .ne   => ⟨false, false, false, true, false, false⟩
  | .be | .a   => ⟨true, false, false, true, false, false⟩
  | .s | .ns   => ⟨false, false, false, false, true, false⟩
  | .p | .np   => ⟨false, true, false, false, false, false⟩
  | .l | .ge   => ⟨false, false, false, false, true, true⟩
  | .le | .g   => ⟨false, false, false, true, true, true⟩

/-- Scalar operand size including 8-bit byte operations. -/
inductive ScalarOpSize where
  | s8 | s16 | s32 | s64

@[expose] def scalarOpSizeToNat (sz : ScalarOpSize) : Nat :=
  match sz with
  | .s8 => 0 | .s16 => 1 | .s32 => 2 | .s64 => 3

@[expose] def ScalarOpSize.beq (a b : ScalarOpSize) : Bool :=
  Nat.beq (scalarOpSizeToNat a) (scalarOpSizeToNat b)

@[expose] def ScalarOpSize.ofOpSize (sz : OpSize) : ScalarOpSize :=
  match sz with
  | .s16 => .s16
  | .s32 => .s32
  | .s64 => .s64

@[expose] def ScalarOpSize.byteWidth (sz : ScalarOpSize) : Nat :=
  match sz with
  | .s8 => 1
  | .s16 => 2
  | .s32 => 4
  | .s64 => 8

/-- Architectural 8-bit register mapping preserving `HighByteReg`
(`AH`/`CH`/`DH`/`BH`): without an active `REX` prefix, indices `4..7` map to
`.highByte .ah/.ch/.dh/.bh` (distinct from `AL`/`CL`/`DL`/`BL`); with an
active `REX` prefix, `4..7` map to `.reg .rsp/.rbp/.rsi/.rdi`
(`SPL`/`BPL`/`SIL`/`DIL`). -/
@[expose] def gpByteRegOfNat (hasActiveRex : Bool) (n : Nat) : GpOpnd :=
  let m := Nat.mod n 16
  if !hasActiveRex && Nat.ble 4 m && Nat.blt m 8 then
    if Nat.beq m 4 then .highByte .ah
    else if Nat.beq m 5 then .highByte .ch
    else if Nat.beq m 6 then .highByte .dh
    else .highByte .bh
  else .reg (gprOfNat m)

/-- Three-operand VEX word/byte/shift AVX2 lane operations. -/
inductive WordVBinOp where
  | vpaddw | vpsubw | vpsubusw | vpaddusw | vpavgw | vpavgb | vpandn
  | vpaddb | vpsubb | vpsubusb | vpaddusb
  | vpunpcklwd | vpunpckhwd | vpunpcklbw | vpunpckhbw
  | vpackuswb | vpacksswb
  | vpmaddwd | vpmaddubsw | vpmullw | vpmulhw | vpmulhuw | vpmulhrsw
  | vphaddw | vphaddd
  | vpcmpgtw | vpcmpeqw | vpcmpgtb | vpcmpeqb | vpcmpgtd | vpcmpeqd
  | vpshufb | vpmaxuw
  | vpsrlwVec | vpsrawVec | vpsllwVec | vpsrldVec | vpsradVec | vpslldVec

@[expose] def wordVBinToNat (op : WordVBinOp) : Nat :=
  match op with
  | .vpaddw => 0     | .vpsubw => 1     | .vpsubusw => 2   | .vpaddusw => 3
  | .vpavgw => 4     | .vpavgb => 5     | .vpandn => 6     | .vpaddb => 7
  | .vpsubb => 8     | .vpsubusb => 9   | .vpaddusb => 10  | .vpunpcklwd => 11
  | .vpunpckhwd => 12 | .vpunpcklbw => 13 | .vpunpckhbw => 14 | .vpackuswb => 15
  | .vpacksswb => 16 | .vpmaddwd => 17  | .vpmaddubsw => 18 | .vpmullw => 19
  | .vpmulhw => 20   | .vpmulhuw => 21  | .vpmulhrsw => 22 | .vphaddw => 23
  | .vphaddd => 24   | .vpcmpgtw => 25  | .vpcmpeqw => 26  | .vpcmpgtb => 27
  | .vpcmpeqb => 28  | .vpcmpgtd => 29  | .vpcmpeqd => 30  | .vpshufb => 31
  | .vpmaxuw => 32   | .vpsrlwVec => 33 | .vpsrawVec => 34 | .vpsllwVec => 35
  | .vpsrldVec => 36 | .vpsradVec => 37 | .vpslldVec => 38

@[expose] def WordVBinOp.beq (a b : WordVBinOp) : Bool :=
  Nat.beq (wordVBinToNat a) (wordVBinToNat b)

/-- Architectural memory access width for `WordVBinOp` when `src2` is `.mem m`
(XMM/mem128 shift-count forms always read 16 bytes, even in 256-bit mode). -/
@[expose] def WordVBinOp.memBytes (op : WordVBinOp) (is256 : Bool) : Nat :=
  match op with
  | .vpsrlwVec | .vpsrawVec | .vpsllwVec
  | .vpsrldVec | .vpsradVec | .vpslldVec => 16
  | _ => if is256 then 32 else 16

/-- Immediate-count word, byte-lane, and qword VEX shifts. -/
inductive WordVShiftImmOp where
  | vpsrlw | vpsraw | vpsllw | vpsrldq | vpslldq | vpsrlq | vpsllq

@[expose] def wordVShiftImmToNat (op : WordVShiftImmOp) : Nat :=
  match op with
  | .vpsrlw => 0 | .vpsraw => 1 | .vpsllw => 2
  | .vpsrldq => 3 | .vpslldq => 4 | .vpsrlq => 5 | .vpsllq => 6

@[expose] def WordVShiftImmOp.beq (a b : WordVShiftImmOp) : Bool :=
  Nat.beq (wordVShiftImmToNat a) (wordVShiftImmToNat b)

/-- Two-operand VEX word/byte unary, broadcast, widen, and word-shuffle ops. -/
inductive WordVUnaryOp where
  | vpabsb | vpabsw | vpabsd
  | vpmovsxbw | vpmovsxbd | vpmovsxwd | vpmovzxbw | vpmovzxbd
  | vpbroadcastb | vpbroadcastw
  | vpshuflw (imm : Nat)
  | vpshufhw (imm : Nat)

@[expose] def WordVUnaryOp.beq (a b : WordVUnaryOp) : Bool :=
  match a, b with
  | .vpabsb, .vpabsb => true
  | .vpabsw, .vpabsw => true
  | .vpabsd, .vpabsd => true
  | .vpmovsxbw, .vpmovsxbw => true
  | .vpmovsxbd, .vpmovsxbd => true
  | .vpmovsxwd, .vpmovsxwd => true
  | .vpmovzxbw, .vpmovzxbw => true
  | .vpmovzxbd, .vpmovzxbd => true
  | .vpbroadcastb, .vpbroadcastb => true
  | .vpbroadcastw, .vpbroadcastw => true
  | .vpshuflw i1, .vpshuflw i2 => Nat.beq i1 i2
  | .vpshufhw i1, .vpshufhw i2 => Nat.beq i1 i2
  | _, _ => false

/-- Architectural memory access width for `WordVUnaryOp` when `src` is `.mem m`.
-/
@[expose] def WordVUnaryOp.memBytes (op : WordVUnaryOp) (is256 : Bool) : Nat :=
  match op with
  | .vpbroadcastb => 1
  | .vpbroadcastw => 2
  | .vpmovsxbd | .vpmovzxbd => if is256 then 8 else 4
  | .vpmovsxbw | .vpmovsxwd | .vpmovzxbw => if is256 then 16 else 8
  | .vpabsb | .vpabsw | .vpabsd | .vpshuflw _ | .vpshufhw _ =>
    if is256 then 32 else 16

/-- Extended instruction AST composing `Anneal.ElfX86.DecodedInsn` with
VEX-only word/byte AVX2, `jccRel`, `cmovcc`, and scalar loop/offset ops. -/
inductive WordSimdInsn where
  | base (ins : DecodedInsn)
  | vbinWord (op : WordVBinOp) (is256 : Bool) (dst src1 : Nat)
      (src2 : VecOpnd)
  | vshiftImm (op : WordVShiftImmOp) (is256 : Bool) (dst src : Nat)
      (imm : Nat)
  | vunaryWord (op : WordVUnaryOp) (is256 : Bool) (dst : Nat)
      (src : VecOpnd)
  | vpalignr (is256 : Bool) (dst src1 : Nat) (src2 : VecOpnd) (imm : Nat)
  | vpblendw (is256 : Bool) (dst src1 : Nat) (src2 : VecOpnd) (imm : Nat)
  | vpblendvb (is256 : Bool) (dst src1 : Nat) (src2 : VecOpnd)
      (maskReg : Nat)
  | vmovdToXmm (is64 : Bool) (dst : Nat) (src : GpOpnd)
  | vmovdFromXmm (is64 : Bool) (dst : GpOpnd) (src : Nat)
  | vpinsrw (dst src1 : Nat) (src2 : GpOpnd) (imm : Nat)
  | vpextrw (dst : GpOpnd) (src : Nat) (imm : Nat)
  | vmovVecReg (is256 aligned : Bool) (dst src : Nat)
  | vmovqReg (dst src : Nat)
  | jccRel (cc : CondCode) (disp : Int)
  | cmovcc (cc : CondCode) (sz : OpSize) (dst : Gpr) (src : GpOpnd)
  | aluRmReg8 (locked : Bool) (op : GpAluOp) (dst : GpOpnd) (src : GpOpnd)
  | aluRegRm8 (op : GpAluOp) (dst : GpOpnd) (src : GpOpnd)
  | aluRmImm8 (locked : Bool) (op : GpAluOp) (dst : GpOpnd) (imm : Int)
  | aluRmImm32 (sz : OpSize) (locked : Bool) (op : GpAluOp) (dst : GpOpnd)
      (imm : Int)
  | aluAccImm (sz : ScalarOpSize) (op : GpAluOp) (imm : Int)
  | movRegRm8 (dst : GpOpnd) (src : GpOpnd)
  | movRmReg8 (dst : GpOpnd) (src : GpOpnd)
  | movRmImm (sz : ScalarOpSize) (dst : GpOpnd) (imm : Int)
  | movImm8 (dst : GpOpnd) (imm : Nat)
  | incDec (isDec : Bool) (sz : ScalarOpSize) (locked : Bool) (dst : GpOpnd)
  | negNot (isNeg : Bool) (sz : ScalarOpSize) (locked : Bool) (dst : GpOpnd)
  | shiftRmOne (sz : ScalarOpSize) (op : GpShiftOp) (dst : GpOpnd)
  | shiftRmCl (sz : ScalarOpSize) (op : GpShiftOp) (dst : GpOpnd)
  | shiftRmImm8 (op : GpShiftOp) (dst : GpOpnd) (cnt : Nat)
  | movzx (dstSz : OpSize) (srcSz : ScalarOpSize) (dst : Gpr) (src : GpOpnd)
  | movsx (dstSz : OpSize) (srcSz : ScalarOpSize) (dst : Gpr) (src : GpOpnd)

@[expose] def WordSimdInsn.beq (a b : WordSimdInsn) : Bool :=
  match a, b with
  | .base i1, .base i2 => DecodedInsn.beq i1 i2
  | .vbinWord o1 l1 d1 s1 x1, .vbinWord o2 l2 d2 s2 x2 =>
    WordVBinOp.beq o1 o2 && (l1 == l2) && Nat.beq d1 d2 &&
    Nat.beq s1 s2 && VecOpnd.beq x1 x2
  | .vshiftImm o1 l1 d1 s1 i1, .vshiftImm o2 l2 d2 s2 i2 =>
    WordVShiftImmOp.beq o1 o2 && (l1 == l2) && Nat.beq d1 d2 &&
    Nat.beq s1 s2 && Nat.beq i1 i2
  | .vunaryWord o1 l1 d1 x1, .vunaryWord o2 l2 d2 x2 =>
    WordVUnaryOp.beq o1 o2 && (l1 == l2) && Nat.beq d1 d2 && VecOpnd.beq x1 x2
  | .vpalignr l1 d1 s1 x1 i1, .vpalignr l2 d2 s2 x2 i2 =>
    (l1 == l2) && Nat.beq d1 d2 && Nat.beq s1 s2 &&
    VecOpnd.beq x1 x2 && Nat.beq i1 i2
  | .vpblendw l1 d1 s1 x1 i1, .vpblendw l2 d2 s2 x2 i2 =>
    (l1 == l2) && Nat.beq d1 d2 && Nat.beq s1 s2 &&
    VecOpnd.beq x1 x2 && Nat.beq i1 i2
  | .vpblendvb l1 d1 s1 x1 m1, .vpblendvb l2 d2 s2 x2 m2 =>
    (l1 == l2) && Nat.beq d1 d2 && Nat.beq s1 s2 &&
    VecOpnd.beq x1 x2 && Nat.beq m1 m2
  | .vmovdToXmm w1 d1 s1, .vmovdToXmm w2 d2 s2 =>
    (w1 == w2) && Nat.beq d1 d2 && GpOpnd.beq s1 s2
  | .vmovdFromXmm w1 d1 s1, .vmovdFromXmm w2 d2 s2 =>
    (w1 == w2) && GpOpnd.beq d1 d2 && Nat.beq s1 s2
  | .vpinsrw d1 s1 x1 i1, .vpinsrw d2 s2 x2 i2 =>
    Nat.beq d1 d2 && Nat.beq s1 s2 && GpOpnd.beq x1 x2 && Nat.beq i1 i2
  | .vpextrw d1 s1 i1, .vpextrw d2 s2 i2 =>
    GpOpnd.beq d1 d2 && Nat.beq s1 s2 && Nat.beq i1 i2
  | .vmovVecReg l1 a1 d1 s1, .vmovVecReg l2 a2 d2 s2 =>
    (l1 == l2) && (a1 == a2) && Nat.beq d1 d2 && Nat.beq s1 s2
  | .vmovqReg d1 s1, .vmovqReg d2 s2 =>
    Nat.beq d1 d2 && Nat.beq s1 s2
  | .jccRel c1 d1, .jccRel c2 d2 => CondCode.beq c1 c2 && intBeq d1 d2
  | .cmovcc c1 z1 d1 s1, .cmovcc c2 z2 d2 s2 =>
    CondCode.beq c1 c2 && OpSize.beq z1 z2 && Gpr.beq d1 d2 &&
    GpOpnd.beq s1 s2
  | .aluRmReg8 lk1 o1 d1 s1, .aluRmReg8 lk2 o2 d2 s2 =>
    (lk1 == lk2) && GpAluOp.beq o1 o2 && GpOpnd.beq d1 d2 && GpOpnd.beq s1 s2
  | .aluRegRm8 o1 d1 s1, .aluRegRm8 o2 d2 s2 =>
    GpAluOp.beq o1 o2 && GpOpnd.beq d1 d2 && GpOpnd.beq s1 s2
  | .aluRmImm8 lk1 o1 d1 i1, .aluRmImm8 lk2 o2 d2 i2 =>
    (lk1 == lk2) && GpAluOp.beq o1 o2 && GpOpnd.beq d1 d2 && intBeq i1 i2
  | .aluRmImm32 z1 lk1 o1 d1 i1, .aluRmImm32 z2 lk2 o2 d2 i2 =>
    OpSize.beq z1 z2 && (lk1 == lk2) && GpAluOp.beq o1 o2 &&
    GpOpnd.beq d1 d2 && intBeq i1 i2
  | .aluAccImm z1 o1 i1, .aluAccImm z2 o2 i2 =>
    ScalarOpSize.beq z1 z2 && GpAluOp.beq o1 o2 && intBeq i1 i2
  | .movRegRm8 d1 s1, .movRegRm8 d2 s2 => GpOpnd.beq d1 d2 && GpOpnd.beq s1 s2
  | .movRmReg8 d1 s1, .movRmReg8 d2 s2 => GpOpnd.beq d1 d2 && GpOpnd.beq s1 s2
  | .movRmImm z1 d1 i1, .movRmImm z2 d2 i2 =>
    ScalarOpSize.beq z1 z2 && GpOpnd.beq d1 d2 && intBeq i1 i2
  | .movImm8 d1 i1, .movImm8 d2 i2 => GpOpnd.beq d1 d2 && Nat.beq i1 i2
  | .incDec dec1 z1 lk1 d1, .incDec dec2 z2 lk2 d2 =>
    (dec1 == dec2) && ScalarOpSize.beq z1 z2 && (lk1 == lk2) &&
    GpOpnd.beq d1 d2
  | .negNot neg1 z1 lk1 d1, .negNot neg2 z2 lk2 d2 =>
    (neg1 == neg2) && ScalarOpSize.beq z1 z2 && (lk1 == lk2) &&
    GpOpnd.beq d1 d2
  | .shiftRmOne z1 o1 d1, .shiftRmOne z2 o2 d2 =>
    ScalarOpSize.beq z1 z2 && GpShiftOp.beq o1 o2 && GpOpnd.beq d1 d2
  | .shiftRmCl z1 o1 d1, .shiftRmCl z2 o2 d2 =>
    ScalarOpSize.beq z1 z2 && GpShiftOp.beq o1 o2 && GpOpnd.beq d1 d2
  | .shiftRmImm8 o1 d1 c1, .shiftRmImm8 o2 d2 c2 =>
    GpShiftOp.beq o1 o2 && GpOpnd.beq d1 d2 && Nat.beq c1 c2
  | .movzx dz1 sz1 d1 s1, .movzx dz2 sz2 d2 s2 =>
    OpSize.beq dz1 dz2 && ScalarOpSize.beq sz1 sz2 && Gpr.beq d1 d2 &&
    GpOpnd.beq s1 s2
  | .movsx dz1 sz1 d1 s1, .movsx dz2 sz2 d2 s2 =>
    OpSize.beq dz1 dz2 && ScalarOpSize.beq sz1 sz2 && Gpr.beq d1 d2 &&
    GpOpnd.beq s1 s2
  | _, _ => false

/-- Optional memory operand and exact byte access width of `ins`. -/
@[expose] def wordInsnMemOperandWithSize? (ins : WordSimdInsn) :
    Option (MemAddr × Nat) :=
  match ins with
  | .base b => insnMemOperandWithSize? b
  | .vbinWord op is256 _ _ (.mem m) => some (m, op.memBytes is256)
  | .vunaryWord op is256 _ (.mem m) => some (m, op.memBytes is256)
  | .vpalignr is256 _ _ (.mem m) _ => some (m, if is256 then 32 else 16)
  | .vpblendw is256 _ _ (.mem m) _ => some (m, if is256 then 32 else 16)
  | .vpblendvb is256 _ _ (.mem m) _ => some (m, if is256 then 32 else 16)
  | .vmovdToXmm is64 _ (.mem m) => some (m, if is64 then 8 else 4)
  | .vmovdFromXmm is64 (.mem m) _ => some (m, if is64 then 8 else 4)
  | .vpinsrw _ _ (.mem m) _ => some (m, 2)
  | .vpextrw (.mem m) _ _ => some (m, 2)
  | .cmovcc _ sz _ (.mem m) => some (m, sz.byteWidth)
  | .aluRmReg8 _ _ (.mem m) _ => some (m, 1)
  | .aluRegRm8 _ _ (.mem m) => some (m, 1)
  | .aluRmImm8 _ _ (.mem m) _ => some (m, 1)
  | .aluRmImm32 sz _ _ (.mem m) _ => some (m, sz.byteWidth)
  | .movRegRm8 _ (.mem m) => some (m, 1)
  | .movRmReg8 (.mem m) _ => some (m, 1)
  | .movRmImm sz (.mem m) _ => some (m, sz.byteWidth)
  | .incDec _ sz _ (.mem m) => some (m, sz.byteWidth)
  | .negNot _ sz _ (.mem m) => some (m, sz.byteWidth)
  | .shiftRmOne sz _ (.mem m) => some (m, sz.byteWidth)
  | .shiftRmCl sz _ (.mem m) => some (m, sz.byteWidth)
  | .shiftRmImm8 _ (.mem m) _ => some (m, 1)
  | .movzx _ srcSz _ (.mem m) => some (m, srcSz.byteWidth)
  | .movsx _ srcSz _ (.mem m) => some (m, srcSz.byteWidth)
  | _ => none

/-- Relocation offset consumed by `ins`, if `ins` has a relocated `.ripRel`
operand. -/
@[expose] def wordInsnConsumedRelocOff? (ins : WordSimdInsn) : Option Nat :=
  match wordInsnMemOperandWithSize? ins with
  | some (.ripRel _ _ _ relocOff _, _) => relocOff
  | _ => none

/-- Collect all relocation offsets consumed by an extended decoded trace. -/
@[expose] def consumedRelocOffsetsWordSimd
    (trace : List (Nat × Nat × WordSimdInsn)) : List Nat :=
  List.foldr
    (fun entry acc =>
      match wordInsnConsumedRelocOff? entry.2.2 with
      | some off => off :: acc
      | none => acc)
    [] trace

/-- True iff `ins` writes or touches upper 128-bit `YMM` state (VEX.256). -/
@[expose] def wordInsnTouchesUpperYmm (ins : WordSimdInsn) : Bool :=
  match ins with
  | .base b => insnTouchesUpperYmm b
  | .vbinWord _ is256 _ _ _ => is256
  | .vshiftImm _ is256 _ _ _ => is256
  | .vunaryWord _ is256 _ _ => is256
  | .vpalignr is256 _ _ _ _ => is256
  | .vpblendw is256 _ _ _ _ => is256
  | .vpblendvb is256 _ _ _ _ => is256
  | .vmovVecReg is256 _ _ _ => is256
  | .vmovdToXmm _ _ _ => false
  | .vmovdFromXmm _ _ _ => false
  | .vpinsrw _ _ _ _ => false
  | .vpextrw _ _ _ => false
  | .vmovqReg _ _ => false
  | _ => false

/-- True iff `ins` is a `ret` instruction. -/
@[expose] def isWordRetInsn (ins : WordSimdInsn) : Bool :=
  match ins with
  | .base .ret => true
  | _ => false

/-- True iff `ins` is a `vzeroupper` instruction. -/
@[expose] def isWordVzeroupperInsn (ins : WordSimdInsn) : Bool :=
  match ins with
  | .base .vzeroupper => true
  | _ => false

/-- True iff `ins` is a sign-extending 32-to-64 `movsxd` load from memory. -/
@[expose] def isSignExtendingDwordMemLoad (ins : WordSimdInsn) : Bool :=
  match ins with
  | .base (.movsxd _ (.mem _)) => true
  | _ => false

/-- True iff `ins` loads from memory into a 32-bit GPR destination (which
zero-extends into the 64-bit register rather than sign-extending negative
32-bit offsets via `movsxd`), covering `mov r32, [mem]`, `cmovcc r32, [mem]`,
register-writing 32-bit ALU `r32, [mem]` (excluding read-only `cmp`/`test`),
`imul r32, [mem]`, `bsf`/`tzcnt`/`popcnt`/`lzcnt r32, [mem]`, 32-bit
`div`/`idiv [mem]`, and `movzx`/`movsx r32, [mem]`. -/
@[expose] def isZeroExtendingDwordMemLoad (ins : WordSimdInsn) : Bool :=
  match ins with
  | .base (.movRegRm .s32 _ (.mem _)) => true
  | .cmovcc _ .s32 _ (.mem _) => true
  | .base (.aluRegRm .s32 op _ (.mem _)) =>
    match op with
    | .cmp | .test => false
    | _ => true
  | .base (.imulRegRm .s32 _ (.mem _)) => true
  | .base (.bsf .s32 _ (.mem _)) => true
  | .base (.tzcnt .s32 _ (.mem _)) => true
  | .base (.popcnt .s32 _ (.mem _)) => true
  | .base (.lzcnt .s32 _ (.mem _)) => true
  | .base (.div _ false .s32 (.mem _)) => true
  | .movzx .s32 _ _ (.mem _) => true
  | .movsx .s32 _ _ (.mem _) => true
  | _ => false

/-! ## 2. Extended VEX & Scalar Decoder (`0` `._unsafe_rec`) -/

@[expose] def resolveGpOpnd8 (cfg : DecodeConfig) (relocs : List PcRelReloc)
    (hasRex : Bool) (insnEnd : Nat) (rm : RawRm) : Option GpOpnd :=
  resolveGpByteOpnd cfg relocs insnEnd hasRex rm

/-- Decode extended VEX-only word/byte AVX2 instructions when
`Anneal.ElfX86.PrefixDecode.decodeOne` returns `none`. -/
@[expose] def decodeVexWordSimd (cfg : DecodeConfig) (relocs : List PcRelReloc)
    (seg : Option SegReg) (addr32 : Bool) (v : VexFields)
    (insnPos baseLen : Nat) (rest : List UInt8) :
    Option (WordSimdInsn × Nat) :=
  match rest with
  | [] => none
  | opc :: afterOpc =>
    let o := opc.toNat
    match parseModRm (insnPos + baseLen + 1) seg addr32
        v.rBit v.xBit v.bBit afterOpc with
    | none => none
    | some (regIdx, rm, mlen, postMrm) =>
      let len0 := baseLen + 1 + mlen
      let len1 := len0 + 1
      let reg3 := Nat.mod regIdx 8
      let mkWBin (op : WordVBinOp) : Option (WordSimdInsn × Nat) :=
        match resolveVecOpnd cfg relocs (insnPos + len0) rm with
        | some s => some (.vbinWord op v.is256 regIdx v.vvvv s, len0)
        | none => none
      let mkWUnary (op : WordVUnaryOp) : Option (WordSimdInsn × Nat) :=
        if !Nat.beq v.vvvv 0 then none
        else match resolveVecOpnd cfg relocs (insnPos + len0) rm with
          | some s => some (.vunaryWord op v.is256 regIdx s, len0)
          | none => none
      if Nat.beq v.mapSel 1 then
        if Nat.beq v.pp 1 then
          if Nat.beq o 0xFD then mkWBin .vpaddw
          else if Nat.beq o 0xF9 then mkWBin .vpsubw
          else if Nat.beq o 0xD9 then mkWBin .vpsubusw
          else if Nat.beq o 0xDD then mkWBin .vpaddusw
          else if Nat.beq o 0xE3 then mkWBin .vpavgw
          else if Nat.beq o 0xE0 then mkWBin .vpavgb
          else if Nat.beq o 0xDF then mkWBin .vpandn
          else if Nat.beq o 0xFC then mkWBin .vpaddb
          else if Nat.beq o 0xF8 then mkWBin .vpsubb
          else if Nat.beq o 0xD8 then mkWBin .vpsubusb
          else if Nat.beq o 0xDC then mkWBin .vpaddusb
          else if Nat.beq o 0x61 then mkWBin .vpunpcklwd
          else if Nat.beq o 0x69 then mkWBin .vpunpckhwd
          else if Nat.beq o 0x60 then mkWBin .vpunpcklbw
          else if Nat.beq o 0x68 then mkWBin .vpunpckhbw
          else if Nat.beq o 0x67 then mkWBin .vpackuswb
          else if Nat.beq o 0x63 then mkWBin .vpacksswb
          else if Nat.beq o 0xF5 then mkWBin .vpmaddwd
          else if Nat.beq o 0xD5 then mkWBin .vpmullw
          else if Nat.beq o 0xE5 then mkWBin .vpmulhw
          else if Nat.beq o 0xE4 then mkWBin .vpmulhuw
          else if Nat.beq o 0x65 then mkWBin .vpcmpgtw
          else if Nat.beq o 0x75 then mkWBin .vpcmpeqw
          else if Nat.beq o 0x64 then mkWBin .vpcmpgtb
          else if Nat.beq o 0x74 then mkWBin .vpcmpeqb
          else if Nat.beq o 0x66 then mkWBin .vpcmpgtd
          else if Nat.beq o 0x76 then mkWBin .vpcmpeqd
          else if Nat.beq o 0xD1 then mkWBin .vpsrlwVec
          else if Nat.beq o 0xE1 then mkWBin .vpsrawVec
          else if Nat.beq o 0xF1 then mkWBin .vpsllwVec
          else if Nat.beq o 0xD2 then mkWBin .vpsrldVec
          else if Nat.beq o 0xE2 then mkWBin .vpsradVec
          else if Nat.beq o 0xF2 then mkWBin .vpslldVec
          else if Nat.beq o 0x71 then
            if seg.isSome || addr32 then none
            else match rm, postMrm with
              | .reg r, immB :: _ =>
                if Nat.beq reg3 2 then
                  some (.vshiftImm .vpsrlw v.is256 v.vvvv r immB.toNat, len1)
                else if Nat.beq reg3 4 then
                  some (.vshiftImm .vpsraw v.is256 v.vvvv r immB.toNat, len1)
                else if Nat.beq reg3 6 then
                  some (.vshiftImm .vpsllw v.is256 v.vvvv r immB.toNat, len1)
                else none
              | _, _ => none
          else if Nat.beq o 0x73 then
            if seg.isSome || addr32 then none
            else match rm, postMrm with
              | .reg r, immB :: _ =>
                if Nat.beq reg3 3 then
                  some (.vshiftImm .vpsrldq v.is256 v.vvvv r immB.toNat, len1)
                else if Nat.beq reg3 7 then
                  some (.vshiftImm .vpslldq v.is256 v.vvvv r immB.toNat, len1)
                else if Nat.beq reg3 2 then
                  some (.vshiftImm .vpsrlq v.is256 v.vvvv r immB.toNat, len1)
                else if Nat.beq reg3 6 then
                  some (.vshiftImm .vpsllq v.is256 v.vvvv r immB.toNat, len1)
                else none
              | _, _ => none
          else if Nat.beq o 0x6E then
            if !Nat.beq v.vvvv 0 || v.is256 then none
            else match resolveGpOpnd cfg relocs (insnPos + len0) rm with
              | some s => some (.vmovdToXmm v.wBit regIdx s, len0)
              | none => none
          else if Nat.beq o 0x7E then
            if !Nat.beq v.vvvv 0 || v.is256 then none
            else match resolveGpOpnd cfg relocs (insnPos + len0) rm with
              | some d => some (.vmovdFromXmm v.wBit d regIdx, len0)
              | none => none
          else if Nat.beq o 0x6F then
            if !Nat.beq v.vvvv 0 || seg.isSome || addr32 then none
            else match rm with
              | .reg r => some (.vmovVecReg v.is256 true regIdx r, len0)
              | _ => none
          else if Nat.beq o 0x7F then
            if !Nat.beq v.vvvv 0 || seg.isSome || addr32 then none
            else match rm with
              | .reg r => some (.vmovVecReg v.is256 true r regIdx, len0)
              | _ => none
          else if Nat.beq o 0xD6 then
            if !Nat.beq v.vvvv 0 || v.is256 || seg.isSome || addr32 then none
            else match rm with
              | .reg r => some (.vmovqReg r regIdx, len0)
              | _ => none
          else if Nat.beq o 0xC4 then
            if v.is256 then none
            else match postMrm, resolveGpOpnd cfg relocs (insnPos + len1) rm with
              | immB :: _, some s =>
                some (.vpinsrw regIdx v.vvvv s immB.toNat, len1)
              | _, _ => none
          else if Nat.beq o 0xC5 then
            if !Nat.beq v.vvvv 0 || v.is256 || seg.isSome || addr32 then none
            else match rm, postMrm with
              | .reg r, immB :: _ =>
                some (.vpextrw (.reg (gprOfNat regIdx)) r immB.toNat, len1)
              | _, _ => none
          else none
        else if Nat.beq v.pp 2 then
          if Nat.beq o 0x70 then
            if !Nat.beq v.vvvv 0 then none
            else match postMrm with
              | immB :: _ =>
                match resolveVecOpnd cfg relocs (insnPos + len1) rm with
                | some s =>
                  some (.vunaryWord (.vpshufhw immB.toNat) v.is256 regIdx s,
                        len1)
                | none => none
              | [] => none
          else if Nat.beq o 0x6F then
            if !Nat.beq v.vvvv 0 || seg.isSome || addr32 then none
            else match rm with
              | .reg r => some (.vmovVecReg v.is256 false regIdx r, len0)
              | _ => none
          else if Nat.beq o 0x7F then
            if !Nat.beq v.vvvv 0 || seg.isSome || addr32 then none
            else match rm with
              | .reg r => some (.vmovVecReg v.is256 false r regIdx, len0)
              | _ => none
          else if Nat.beq o 0x7E then
            if !Nat.beq v.vvvv 0 || v.is256 || seg.isSome || addr32 then none
            else match rm with
              | .reg r => some (.vmovqReg regIdx r, len0)
              | _ => none
          else none
        else if Nat.beq v.pp 3 then
          if Nat.beq o 0x70 then
            if !Nat.beq v.vvvv 0 then none
            else match postMrm with
              | immB :: _ =>
                match resolveVecOpnd cfg relocs (insnPos + len1) rm with
                | some s =>
                  some (.vunaryWord (.vpshuflw immB.toNat) v.is256 regIdx s,
                        len1)
                | none => none
              | [] => none
          else none
        else none
      else if Nat.beq v.mapSel 2 && Nat.beq v.pp 1 then
        if Nat.beq o 0x00 then mkWBin .vpshufb
        else if Nat.beq o 0x01 then mkWBin .vphaddw
        else if Nat.beq o 0x02 then mkWBin .vphaddd
        else if Nat.beq o 0x04 then mkWBin .vpmaddubsw
        else if Nat.beq o 0x0B then mkWBin .vpmulhrsw
        else if Nat.beq o 0x3E then mkWBin .vpmaxuw
        else if Nat.beq o 0x1C then mkWUnary .vpabsb
        else if Nat.beq o 0x1D then mkWUnary .vpabsw
        else if Nat.beq o 0x1E then mkWUnary .vpabsd
        else if Nat.beq o 0x20 && !v.wBit then mkWUnary .vpmovsxbw
        else if Nat.beq o 0x21 && !v.wBit then mkWUnary .vpmovsxbd
        else if Nat.beq o 0x23 && !v.wBit then mkWUnary .vpmovsxwd
        else if Nat.beq o 0x30 && !v.wBit then mkWUnary .vpmovzxbw
        else if Nat.beq o 0x31 && !v.wBit then mkWUnary .vpmovzxbd
        else if Nat.beq o 0x78 && !v.wBit then mkWUnary .vpbroadcastb
        else if Nat.beq o 0x79 && !v.wBit then mkWUnary .vpbroadcastw
        else none
      else if Nat.beq v.mapSel 3 && Nat.beq v.pp 1 then
        match postMrm with
        | [] => none
        | immB :: _ =>
          let imm := immB.toNat
          if Nat.beq o 0x0F then
            match resolveVecOpnd cfg relocs (insnPos + len1) rm with
            | some s => some (.vpalignr v.is256 regIdx v.vvvv s imm, len1)
            | none => none
          else if Nat.beq o 0x0E then
            match resolveVecOpnd cfg relocs (insnPos + len1) rm with
            | some s => some (.vpblendw v.is256 regIdx v.vvvv s imm, len1)
            | none => none
          else if Nat.beq o 0x4C && !v.wBit then
            match resolveVecOpnd cfg relocs (insnPos + len1) rm with
            | some s =>
              some (.vpblendvb v.is256 regIdx v.vvvv s (Nat.div imm 16), len1)
            | none => none
          else if Nat.beq o 0x15 then
            if !Nat.beq v.vvvv 0 || v.is256 then none
            else match resolveGpOpnd cfg relocs (insnPos + len1) rm with
              | some d => some (.vpextrw d regIdx imm, len1)
              | none => none
          else none
      else none

/-- Decode extended two-byte `0x0F` escape opcodes (`jccRel` rel32, `cmovcc`,
`movzx`, `movsx`). -/
@[expose] def decodeEsc0FWordSimd (cfg : DecodeConfig)
    (relocs : List PcRelReloc) (pfx : PrefixState) (insnPos : Nat)
    (after0F : List UInt8) : Option (WordSimdInsn × Nat) :=
  match after0F with
  | [] => none
  | opc2 :: rest2 =>
    let o2 := opc2.toNat
    if pfx.hasLock || pfx.hasRepConflict || !RepPrefix.beq pfx.rep .none then
      none
    else if Nat.ble 0x80 o2 && Nat.ble o2 0x8F then
      if pfx.has66 || pfx.segOverride.isSome || pfx.has67 then none
      else match condCodeOfNat (o2 - 0x80), rest2 with
        | some cc, b0 :: b1 :: b2 :: b3 :: _ =>
          some (.jccRel cc (sext32 (le32Nat b0 b1 b2 b3)), pfx.count + 6)
        | _, _ => none
    else
      let rBit := rexR pfx.rex
      let xBit := rexX pfx.rex
      let bBit := rexB pfx.rex
      let sz := opSizeOf pfx
      let hasRex := pfx.rex.isSome
      match parseModRm (insnPos + pfx.count + 2) pfx.segOverride pfx.has67
          rBit xBit bBit rest2 with
      | none => none
      | some (regIdx, rm, mlen, _) =>
        let len2 := pfx.count + 2 + mlen
        let dstG := gprOfNat regIdx
        if Nat.ble 0x40 o2 && Nat.ble o2 0x4F then
          match condCodeOfNat (o2 - 0x40),
                resolveGpOpnd cfg relocs (insnPos + len2) rm with
          | some cc, some s => some (.cmovcc cc sz dstG s, len2)
          | _, _ => none
        else if Nat.beq o2 0xB6 then
          match resolveGpOpnd8 cfg relocs hasRex (insnPos + len2) rm with
          | some s => some (.movzx sz .s8 dstG s, len2)
          | none => none
        else if Nat.beq o2 0xB7 then
          match resolveGpOpnd cfg relocs (insnPos + len2) rm with
          | some s => some (.movzx sz .s16 dstG s, len2)
          | none => none
        else if Nat.beq o2 0xBE then
          match resolveGpOpnd8 cfg relocs hasRex (insnPos + len2) rm with
          | some s => some (.movsx sz .s8 dstG s, len2)
          | none => none
        else if Nat.beq o2 0xBF then
          match resolveGpOpnd cfg relocs (insnPos + len2) rm with
          | some s => some (.movsx sz .s16 dstG s, len2)
          | none => none
        else none

/-- Sign-extend an unsigned 16-bit integer to `Int`. -/
@[expose] def sext16 (n : Nat) : Int :=
  if Nat.blt n 32768 then Int.ofNat n
  else Int.ofNat n - Int.ofNat 65536

/-- Read a `d32` immediate (`2` bytes if `.s16`, `4` bytes if `.s32`/`.s64`). -/
@[expose] def readImmD32 (sz : OpSize) (bs : List UInt8) :
    Option (Int × Nat) :=
  match sz with
  | .s16 =>
    match bs with
    | b0 :: b1 :: _ => some (sext16 (le16Nat b0 b1), 2)
    | _ => none
  | .s32 | .s64 =>
    match bs with
    | b0 :: b1 :: b2 :: b3 :: _ => some (sext32 (le32Nat b0 b1 b2 b3), 4)
    | _ => none

/-- Decode extended single instruction prior to the 15-byte `#GP(0)` cap. -/
@[expose] def decodeOneWordSimdRaw (cfg : DecodeConfig)
    (relocs : List PcRelReloc) (insnPos : Nat) (window : List UInt8) :
    Option (WordSimdInsn × Nat) :=
  match decodeOne cfg relocs insnPos window with
  | some (baseInsn, len) => some (.base baseInsn, len)
  | none =>
    let (pfx, rem) := scanPrefixes 16 PrefixState.empty window
    if Nat.ble 16 pfx.count || pfx.hasLockRepHle || pfx.hasRepConflict then
      none
    else match rem with
      | [] => none
      | opc :: afterOpc =>
        let o := opc.toNat
        if Nat.beq o 0xC5 then
          if pfx.hasLock || pfx.has66 || !RepPrefix.beq pfx.rep .none ||
             pfx.seenRex then none
          else match afterOpc with
            | b1 :: rest =>
              let x := b1.toNat
              let v : VexFields := {
                mapSel := 1
                pp := Nat.mod x 4
                is256 := Nat.beq (Nat.mod (Nat.div x 4) 2) 1
                wBit := false
                vvvv := 15 - Nat.mod (Nat.div x 8) 16
                rBit := Nat.beq (Nat.div x 128) 0
                xBit := false
                bBit := false
              }
              decodeVexWordSimd cfg relocs pfx.segOverride pfx.has67 v
                insnPos (pfx.count + 2) rest
            | [] => none
        else if Nat.beq o 0xC4 then
          if pfx.hasLock || pfx.has66 || !RepPrefix.beq pfx.rep .none ||
             pfx.seenRex then none
          else match afterOpc with
            | b1 :: b2 :: rest =>
              let x := b1.toNat
              let y := b2.toNat
              let v : VexFields := {
                mapSel := Nat.mod x 32
                pp := Nat.mod y 4
                is256 := Nat.beq (Nat.mod (Nat.div y 4) 2) 1
                wBit := Nat.beq (Nat.div y 128) 1
                vvvv := 15 - Nat.mod (Nat.div y 8) 16
                rBit := Nat.beq (Nat.div x 128) 0
                xBit := Nat.beq (Nat.mod (Nat.div x 64) 2) 0
                bBit := Nat.beq (Nat.mod (Nat.div x 32) 2) 0
              }
              decodeVexWordSimd cfg relocs pfx.segOverride pfx.has67 v
                insnPos (pfx.count + 3) rest
            | _ => none
        else if Nat.beq o 0x0F then
          decodeEsc0FWordSimd cfg relocs pfx insnPos afterOpc
        else if !RepPrefix.beq pfx.rep .none then none
        else
          let rBit := rexR pfx.rex
          let xBit := rexX pfx.rex
          let bBit := rexB pfx.rex
          let sz := opSizeOf pfx
          let hasRex := pfx.rex.isSome
          let noSegA32 := pfx.segOverride.isNone && !pfx.has67
          if Nat.ble 0x70 o && Nat.ble o 0x7F then
            if pfx.hasLock || pfx.has66 || !noSegA32 then none
            else match condCodeOfNat (o - 0x70), afterOpc with
              | some cc, d8 :: _ => some (.jccRel cc (sext8 d8), pfx.count + 2)
              | _, _ => none
          else if Nat.ble 0xB0 o && Nat.ble o 0xB7 then
            if pfx.hasLock || pfx.has66 || !noSegA32 then none
            else
              let dst := gpByteRegOfNat hasRex ((Nat.mod o 8) + (if bBit then 8 else 0))
              match afterOpc with
              | immB :: _ => some (.movImm8 dst immB.toNat, pfx.count + 2)
              | [] => none
          else if Nat.beq (Nat.mod o 8) 4 && Nat.blt o 0x40 then
            if pfx.hasLock || pfx.has66 || !noSegA32 then none
            else match gpAluOfExt (Nat.div o 8), afterOpc with
              | some aop, immB :: _ =>
                some (.aluAccImm .s8 aop (sext8 immB), pfx.count + 2)
              | _, _ => none
          else if Nat.beq (Nat.mod o 8) 5 && Nat.blt o 0x40 then
            if pfx.hasLock || !noSegA32 then none
            else match gpAluOfExt (Nat.div o 8), readImmD32 sz afterOpc with
              | some aop, some (imm, ilen) =>
                some (.aluAccImm (ScalarOpSize.ofOpSize sz) aop imm,
                      pfx.count + 1 + ilen)
              | _, _ => none
          else if Nat.beq o 0xA8 then
            if pfx.hasLock || pfx.has66 || !noSegA32 then none
            else match afterOpc with
              | immB :: _ => some (.aluAccImm .s8 .test (sext8 immB), pfx.count + 2)
              | [] => none
          else if Nat.beq o 0xA9 then
            if pfx.hasLock || !noSegA32 then none
            else match readImmD32 sz afterOpc with
              | some (imm, ilen) =>
                some (.aluAccImm (ScalarOpSize.ofOpSize sz) .test imm,
                      pfx.count + 1 + ilen)
              | none => none
          else
            match parseModRm (insnPos + pfx.count + 1) pfx.segOverride
                pfx.has67 rBit xBit bBit afterOpc with
            | none => none
            | some (regIdx, rm, mlen, postMrm) =>
              let len1 := pfx.count + 1 + mlen
              let reg3 := Nat.mod regIdx 8
              let regG8 := gpByteRegOfNat hasRex regIdx
              if Nat.beq (Nat.mod o 8) 0 && Nat.blt o 0x40 then
                if pfx.has66 then none
                else match gpAluOfExt (Nat.div o 8) with
                  | none => none
                  | some aop =>
                    if pfx.hasLock then
                      if GpAluOp.beq aop .cmp then none
                      else match resolveMemAddr cfg relocs (insnPos + len1) rm with
                        | some m => some (.aluRmReg8 true aop (.mem m) regG8, len1)
                        | none => none
                    else match resolveGpOpnd8 cfg relocs hasRex (insnPos + len1) rm with
                      | some d => some (.aluRmReg8 false aop d regG8, len1)
                      | none => none
              else if Nat.beq (Nat.mod o 8) 2 && Nat.blt o 0x40 then
                if pfx.hasLock || pfx.has66 then none
                else match gpAluOfExt (Nat.div o 8),
                           resolveGpOpnd8 cfg relocs hasRex (insnPos + len1) rm with
                  | some aop, some s => some (.aluRegRm8 aop regG8 s, len1)
                  | _, _ => none
              else if Nat.beq o 0x84 then
                if pfx.hasLock || pfx.has66 then none
                else match resolveGpOpnd8 cfg relocs hasRex (insnPos + len1) rm with
                  | some d => some (.aluRmReg8 false .test d regG8, len1)
                  | none => none
              else if Nat.beq o 0x88 then
                if pfx.hasLock || pfx.has66 then none
                else match resolveGpOpnd8 cfg relocs hasRex (insnPos + len1) rm with
                  | some d => some (.movRmReg8 d regG8, len1)
                  | none => none
              else if Nat.beq o 0x8A then
                if pfx.hasLock || pfx.has66 then none
                else match resolveGpOpnd8 cfg relocs hasRex (insnPos + len1) rm with
                  | some s => some (.movRegRm8 regG8 s, len1)
                  | none => none
              else if Nat.beq o 0x80 then
                if pfx.has66 then none
                else match gpAluOfExt reg3, postMrm with
                  | some aop, immB :: _ =>
                    let lenImm := len1 + 1
                    if pfx.hasLock then
                      if GpAluOp.beq aop .cmp then none
                      else match resolveMemAddr cfg relocs
                          (insnPos + lenImm) rm with
                        | some m =>
                          some (.aluRmImm8 true aop (.mem m) (sext8 immB),
                                lenImm)
                        | none => none
                    else match resolveGpOpnd8 cfg relocs hasRex
                        (insnPos + lenImm) rm with
                      | some d =>
                        some (.aluRmImm8 false aop d (sext8 immB), lenImm)
                      | none => none
                  | _, _ => none
              else if Nat.beq o 0x81 then
                match gpAluOfExt reg3, readImmD32 sz postMrm with
                | some aop, some (imm, ilen) =>
                  let lenImm := len1 + ilen
                  if pfx.hasLock then
                    if GpAluOp.beq aop .cmp then none
                    else match resolveMemAddr cfg relocs
                        (insnPos + lenImm) rm with
                      | some m =>
                        some (.aluRmImm32 sz true aop (.mem m) imm, lenImm)
                      | none => none
                  else match resolveGpOpnd cfg relocs (insnPos + lenImm) rm with
                    | some d =>
                      some (.aluRmImm32 sz false aop d imm, lenImm)
                    | none => none
                | _, _ => none
              else if Nat.beq o 0xC6 && Nat.beq reg3 0 then
                if pfx.hasLock || pfx.has66 then none
                else match postMrm with
                  | immB :: _ =>
                    let lenImm := len1 + 1
                    match resolveGpOpnd8 cfg relocs hasRex
                        (insnPos + lenImm) rm with
                    | some d => some (.movRmImm .s8 d (sext8 immB), lenImm)
                    | none => none
                  | [] => none
              else if Nat.beq o 0xC7 && Nat.beq reg3 0 then
                if pfx.hasLock then none
                else match readImmD32 sz postMrm with
                  | some (imm, ilen) =>
                    let lenImm := len1 + ilen
                    match resolveGpOpnd cfg relocs (insnPos + lenImm) rm with
                    | some d =>
                      some (.movRmImm (ScalarOpSize.ofOpSize sz) d imm, lenImm)
                    | none => none
                  | none => none
              else if Nat.beq o 0xFE && (Nat.beq reg3 0 || Nat.beq reg3 1) then
                if pfx.has66 then none
                else
                  let isDec := Nat.beq reg3 1
                  if pfx.hasLock then
                    match resolveMemAddr cfg relocs (insnPos + len1) rm with
                    | some m => some (.incDec isDec .s8 true (.mem m), len1)
                    | none => none
                  else match resolveGpOpnd8 cfg relocs hasRex
                      (insnPos + len1) rm with
                    | some d => some (.incDec isDec .s8 false d, len1)
                    | none => none
              else if Nat.beq o 0xFF && (Nat.beq reg3 0 || Nat.beq reg3 1) then
                let isDec := Nat.beq reg3 1
                let ssz := ScalarOpSize.ofOpSize sz
                if pfx.hasLock then
                  match resolveMemAddr cfg relocs (insnPos + len1) rm with
                  | some m => some (.incDec isDec ssz true (.mem m), len1)
                  | none => none
                else match resolveGpOpnd cfg relocs (insnPos + len1) rm with
                  | some d => some (.incDec isDec ssz false d, len1)
                  | none => none
              else if Nat.beq o 0xF6 then
                if pfx.has66 then none
                else if Nat.beq reg3 0 then
                  if pfx.hasLock then none
                  else match postMrm with
                    | immB :: _ =>
                      let lenImm := len1 + 1
                      match resolveGpOpnd8 cfg relocs hasRex
                          (insnPos + lenImm) rm with
                      | some d =>
                        some (.aluRmImm8 false .test d (sext8 immB), lenImm)
                      | none => none
                    | [] => none
                else if Nat.beq reg3 2 || Nat.beq reg3 3 then
                  let isNeg := Nat.beq reg3 3
                  if pfx.hasLock then
                    match resolveMemAddr cfg relocs (insnPos + len1) rm with
                    | some m => some (.negNot isNeg .s8 true (.mem m), len1)
                    | none => none
                  else match resolveGpOpnd8 cfg relocs hasRex
                      (insnPos + len1) rm with
                    | some d => some (.negNot isNeg .s8 false d, len1)
                    | none => none
                else none
              else if Nat.beq o 0xF7 then
                if Nat.beq reg3 0 then
                  if pfx.hasLock then none
                  else match readImmD32 sz postMrm with
                    | some (imm, ilen) =>
                      let lenImm := len1 + ilen
                      match resolveGpOpnd cfg relocs (insnPos + lenImm) rm with
                      | some d =>
                        some (.aluRmImm32 sz false .test d imm, lenImm)
                      | none => none
                    | none => none
                else if Nat.beq reg3 2 || Nat.beq reg3 3 then
                  let isNeg := Nat.beq reg3 3
                  let ssz := ScalarOpSize.ofOpSize sz
                  if pfx.hasLock then
                    match resolveMemAddr cfg relocs (insnPos + len1) rm with
                    | some m => some (.negNot isNeg ssz true (.mem m), len1)
                    | none => none
                  else match resolveGpOpnd cfg relocs (insnPos + len1) rm with
                    | some d => some (.negNot isNeg ssz false d, len1)
                    | none => none
                else none
              else if Nat.beq o 0xD0 || Nat.beq o 0xD1 ||
                      Nat.beq o 0xD2 || Nat.beq o 0xD3 then
                if pfx.hasLock then none
                else
                  let isByte := Nat.beq o 0xD0 || Nat.beq o 0xD2
                  let isCl := Nat.beq o 0xD2 || Nat.beq o 0xD3
                  if isByte && pfx.has66 then none
                  else
                    let sop? : Option GpShiftOp :=
                      if Nat.beq reg3 4 then some .shl
                      else if Nat.beq reg3 5 then some .shr
                      else if Nat.beq reg3 7 then some .sar
                      else none
                    let opnd? :=
                      if isByte then
                        resolveGpOpnd8 cfg relocs hasRex (insnPos + len1) rm
                      else resolveGpOpnd cfg relocs (insnPos + len1) rm
                    let ssz :=
                      if isByte then .s8 else ScalarOpSize.ofOpSize sz
                    match sop?, opnd? with
                    | some sop, some d =>
                      if isCl then some (.shiftRmCl ssz sop d, len1)
                      else some (.shiftRmOne ssz sop d, len1)
                    | _, _ => none
              else if Nat.beq o 0xC0 then
                if pfx.hasLock || pfx.has66 then none
                else match postMrm with
                  | immB :: _ =>
                    let lenImm := len1 + 1
                    let sop? : Option GpShiftOp :=
                      if Nat.beq reg3 4 then some .shl
                      else if Nat.beq reg3 5 then some .shr
                      else if Nat.beq reg3 7 then some .sar
                      else none
                    match sop?, resolveGpOpnd8 cfg relocs hasRex
                        (insnPos + lenImm) rm with
                    | some sop, some d =>
                      some (.shiftRmImm8 sop d immB.toNat, lenImm)
                    | _, _ => none
                  | [] => none
              else none

/-- Total extended single-instruction decoder enforcing the 16-byte fetch
window and architectural 15-byte (`#GP(0)`) cap. -/
@[expose] def decodeOneWordSimd (cfg : DecodeConfig) (relocs : List PcRelReloc)
    (pos : Nat) (bs : List UInt8) : Option (WordSimdInsn × Nat) :=
  let win := listTake 16 bs
  match decodeOneWordSimdRaw cfg relocs pos win with
  | none => none
  | some (ins, len) =>
    if Nat.ble 1 len && Nat.ble len 15 && Nat.ble len win.length then
      some (ins, len)
    else none

/-- Total `@Nat.rec` extended byte-stream decoder producing
`(offset, len, insn)`. -/
@[expose] def decodeStreamWordSimdFuel (cfg : DecodeConfig)
    (relocs : List PcRelReloc) (fuel pos : Nat) (bs : List UInt8) :
    Option (List (Nat × Nat × WordSimdInsn)) :=
  @Nat.rec
    (fun _ => Nat → List UInt8 → Option (List (Nat × Nat × WordSimdInsn)))
    (fun _ rem =>
      match rem with
      | [] => some []
      | _ :: _ => none)
    (fun _ ih curPos rem =>
      match rem with
      | [] => some []
      | _ :: _ =>
        match decodeOneWordSimd cfg relocs curPos rem with
        | none => none
        | some (ins, len) =>
          if Nat.beq len 0 then none
          else
            match ih (curPos + len) (listDrop len rem) with
            | none => none
            | some tl => some ((curPos, len, ins) :: tl))
    fuel pos bs

/-- Decode an entire `.text` buffer starting at offset `0`. -/
@[expose] def decodeStreamWordSimd (cfg : DecodeConfig)
    (relocs : List PcRelReloc) (bs : List UInt8) :
    Option (List (Nat × Nat × WordSimdInsn)) :=
  decodeStreamWordSimdFuel cfg relocs bs.length 0 bs

/-! ## 3. Structural Decoder Theorems (`[]` Axioms) -/

theorem wsBandLeft {a b : Bool} (h : (a && b) = true) : a = true := by
  cases a with
  | false => exact Bool.noConfusion h
  | true => rfl

theorem wsBandRight {a b : Bool} (h : (a && b) = true) : b = true := by
  cases a with
  | false => exact Bool.noConfusion h
  | true => exact h

theorem wsIteTrue {α : Type} {b : Bool} {t e : α}
    (hb : b = true) : (if b then t else e) = t := by
  subst hb
  rfl

theorem wsIteFalse {α : Type} {b : Bool} {t e : α}
    (hb : b = false) : (if b then t else e) = e := by
  subst hb
  rfl

theorem wsBoolFalseOfNotTrue {b : Bool} (h : (!b) = true) :
    b = false := by
  cases b with
  | false => rfl
  | true => exact Bool.noConfusion h

theorem wsBoolTrueOfNotFalse {b : Bool} (h : (!b) = false) :
    b = true := by
  cases b with
  | false => exact Bool.noConfusion h
  | true => rfl

private theorem wsListTake_idemp {α : Type} (n : Nat) :
    ∀ (xs : List α), listTake n (listTake n xs) = listTake n xs := by
  induction n with
  | zero => intro xs; rfl
  | succ k ih =>
    intro xs
    cases xs with
    | nil => rfl
    | cons x rest => exact congrArg (List.cons x) (ih rest)

/-- `decodeOneWordSimd` is functional and unique (`[]` axioms). -/
theorem decodeOneWordSimd_deterministic (cfg : DecodeConfig)
    (relocs : List PcRelReloc) (pos : Nat) (bs : List UInt8)
    (a b : WordSimdInsn × Nat)
    (ha : decodeOneWordSimd cfg relocs pos bs = some a)
    (hb : decodeOneWordSimd cfg relocs pos bs = some b) : a = b := by
  rw [ha] at hb
  exact Option.some.inj hb

/-- Every successful `decodeOneWordSimd` result obeys `1 ≤ len ∧ len ≤ 15`
(`[]` axioms). -/
theorem decodeOneWordSimd_len_bounds (cfg : DecodeConfig)
    (relocs : List PcRelReloc) (pos : Nat) (bs : List UInt8)
    (insn : WordSimdInsn) (len : Nat)
    (h : decodeOneWordSimd cfg relocs pos bs = some (insn, len)) :
    1 ≤ len ∧ len ≤ 15 := by
  dsimp only [decodeOneWordSimd] at h
  cases hRaw : decodeOneWordSimdRaw cfg relocs pos (listTake 16 bs) with
  | none =>
    rw [hRaw] at h
    nomatch h
  | some p =>
    rw [hRaw] at h
    cases p with
    | mk ins' len' =>
      dsimp only at h
      cases hCond :
          (Nat.ble 1 len' && Nat.ble len' 15 &&
            Nat.ble len' (listTake 16 bs).length) with
      | false =>
        rw [wsIteFalse hCond] at h
        nomatch h
      | true =>
        rw [wsIteTrue hCond] at h
        injection h with hPair
        have hLenEq : len' = len := congrArg Prod.snd hPair
        subst hLenEq
        have h12 : (Nat.ble 1 len' && Nat.ble len' 15) = true :=
          wsBandLeft hCond
        exact ⟨Nat.le_of_ble_eq_true (wsBandLeft h12),
               Nat.le_of_ble_eq_true (wsBandRight h12)⟩

/-- `decodeOneWordSimd` depends strictly on the 16-byte architectural fetch
window (`listTake 16 bs`) (`[]` axioms). -/
theorem decodeOneWordSimd_window_local (cfg : DecodeConfig)
    (relocs : List PcRelReloc) (pos : Nat) (bs : List UInt8) :
    decodeOneWordSimd cfg relocs pos (listTake 16 bs) =
      decodeOneWordSimd cfg relocs pos bs := by
  dsimp only [decodeOneWordSimd]
  rw [wsListTake_idemp 16 bs]

end Anneal.ElfX86
end
