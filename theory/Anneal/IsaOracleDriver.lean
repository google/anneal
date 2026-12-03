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
public import Anneal.ElfX86.WordSimd
public import Anneal.ElfAArch64.Decode

public section
namespace Anneal.IsaOracleDriver

/-!
# Pure Pass-1 Dual-ISA Batch Decoder Driver (`Anneal.IsaOracleDriver`)

Zero-TCB, Pass-1-portable (`0` `._unsafe_rec`, `0` `partial`,
`0` `noncomputable`, `0` `Nat.land`, `[]` axioms) batch decoder and canonical
mnemonic classifier for differential oracle comparison of `Anneal.ElfX86`
(including `Anneal.ElfX86.WordSimd`) and `Anneal.ElfAArch64.Decode` against
external disassemblers (`llvm-objdump` and GNU `objdump`).
-/

/-! ## 1. Canonical x86-64 Mnemonic Classification -/

@[expose] def x86VBinMnemonic (op : Anneal.ElfX86.VBinOp) : String :=
  match op with
  | .paddd => "vpaddd"           | .psubd => "vpsubd"
  | .pxor => "vpxor"             | .pand => "vpand"
  | .por => "vpor"               | .punpckldq => "vpunpckldq"
  | .punpckhdq => "vpunpckhdq"   | .punpcklqdq => "vpunpcklqdq"
  | .punpckhqdq => "vpunpckhqdq" | .psravd => "vpsravd"
  | .psrlvd => "vpsrlvd"         | .psllvd => "vpsllvd"
  | .pmaxsd => "vpmaxsd"         | .pminsd => "vpminsd"
  | .packusdw => "vpackusdw"     | .packssdw => "vpackssdw"
  | .pmaxsw => "vpmaxsw"         | .pminsw => "vpminsw"
  | .pminuw => "vpminuw"         | .paddsw => "vpaddsw"

@[expose] def x86VShiftMnemonic (op : Anneal.ElfX86.VShiftOp) : String :=
  match op with
  | .psrad => "vpsrad"
  | .psrld => "vpsrld"
  | .pslld => "vpslld"

@[expose] def x86VLoadMnemonic (k : Anneal.ElfX86.VLoadKind)
    (aligned : Bool) : String :=
  match k with
  | .ymm | .xmm => if aligned then "vmovdqa" else "vmovdqu"
  | .q => "vmovq"
  | .sd => "vmovsd"
  | .bcastd => "vpbroadcastd"
  | .bcastq => "vpbroadcastq"
  | .bcast128 => "vbroadcasti128"

@[expose] def x86VStoreMnemonic (k : Anneal.ElfX86.VStoreKind)
    (aligned : Bool) : String :=
  match k with
  | .ymm | .xmm => if aligned then "vmovdqa" else "vmovdqu"
  | .lo64 => "vmovq"
  | .hi64 => "vmovhps"

@[expose] def x86GpAluMnemonic (op : Anneal.ElfX86.GpAluOp) : String :=
  match op with
  | .add => "add"   | .or => "or"   | .adc => "adc"
  | .sbb => "sbb"   | .and => "and" | .sub => "sub"
  | .xor => "xor"   | .cmp => "cmp" | .test => "test"

@[expose] def x86GpShiftMnemonic (op : Anneal.ElfX86.GpShiftOp) : String :=
  match op with
  | .shl => "shl" | .shr => "shr" | .sar => "sar"

@[expose] def x86GpRotateMnemonic (op : Anneal.ElfX86.GpRotateOp) : String :=
  match op with
  | .rol => "rol" | .ror => "ror"

@[expose] def x86JccMnemonic (cc : Anneal.ElfX86.CondCode) : String :=
  match cc with
  | .o => "jo"   | .no => "jno" | .b => "jb"   | .ae => "jae"
  | .e => "je"   | .ne => "jne" | .be => "jbe" | .a => "ja"
  | .s => "js"   | .ns => "jns" | .p => "jp"   | .np => "jnp"
  | .l => "jl"   | .ge => "jge" | .le => "jle" | .g => "jg"

@[expose] def x86CmovccMnemonic (cc : Anneal.ElfX86.CondCode) : String :=
  match cc with
  | .o => "cmovo"   | .no => "cmovno" | .b => "cmovb"   | .ae => "cmovae"
  | .e => "cmove"   | .ne => "cmovne" | .be => "cmovbe" | .a => "cmova"
  | .s => "cmovs"   | .ns => "cmovns" | .p => "cmovp"   | .np => "cmovnp"
  | .l => "cmovl"   | .ge => "cmovge" | .le => "cmovle" | .g => "cmovg"

@[expose] def x86WordVBinMnemonic (op : Anneal.ElfX86.WordVBinOp) : String :=
  match op with
  | .vpaddw => "vpaddw"           | .vpsubw => "vpsubw"
  | .vpsubusw => "vpsubusw"       | .vpaddusw => "vpaddusw"
  | .vpavgw => "vpavgw"           | .vpavgb => "vpavgb"
  | .vpandn => "vpandn"           | .vpaddb => "vpaddb"
  | .vpsubb => "vpsubb"           | .vpsubusb => "vpsubusb"
  | .vpaddusb => "vpaddusb"       | .vpunpcklwd => "vpunpcklwd"
  | .vpunpckhwd => "vpunpckhwd"   | .vpunpcklbw => "vpunpcklbw"
  | .vpunpckhbw => "vpunpckhbw"   | .vpackuswb => "vpackuswb"
  | .vpacksswb => "vpacksswb"     | .vpmaddwd => "vpmaddwd"
  | .vpmaddubsw => "vpmaddubsw"   | .vpmullw => "vpmullw"
  | .vpmulhw => "vpmulhw"         | .vpmulhuw => "vpmulhuw"
  | .vpmulhrsw => "vpmulhrsw"     | .vphaddw => "vphaddw"
  | .vphaddd => "vphaddd"         | .vpcmpgtw => "vpcmpgtw"
  | .vpcmpeqw => "vpcmpeqw"       | .vpcmpgtb => "vpcmpgtb"
  | .vpcmpeqb => "vpcmpeqb"       | .vpcmpgtd => "vpcmpgtd"
  | .vpcmpeqd => "vpcmpeqd"       | .vpshufb => "vpshufb"
  | .vpmaxuw => "vpmaxuw"         | .vpsrlwVec => "vpsrlw"
  | .vpsrawVec => "vpsraw"        | .vpsllwVec => "vpsllw"
  | .vpsrldVec => "vpsrld"        | .vpsradVec => "vpsrad"
  | .vpslldVec => "vpslld"

@[expose] def x86WordVShiftImmMnemonic
    (op : Anneal.ElfX86.WordVShiftImmOp) : String :=
  match op with
  | .vpsrlw => "vpsrlw"   | .vpsraw => "vpsraw"   | .vpsllw => "vpsllw"
  | .vpsrldq => "vpsrldq" | .vpslldq => "vpslldq" | .vpsrlq => "vpsrlq"
  | .vpsllq => "vpsllq"

@[expose] def x86WordVUnaryMnemonic
    (op : Anneal.ElfX86.WordVUnaryOp) : String :=
  match op with
  | .vpabsb => "vpabsb"             | .vpabsw => "vpabsw"
  | .vpabsd => "vpabsd"             | .vpmovsxbw => "vpmovsxbw"
  | .vpmovsxbd => "vpmovsxbd"       | .vpmovsxwd => "vpmovsxwd"
  | .vpmovzxbw => "vpmovzxbw"       | .vpmovzxbd => "vpmovzxbd"
  | .vpbroadcastb => "vpbroadcastb" | .vpbroadcastw => "vpbroadcastw"
  | .vpshuflw _ => "vpshuflw"       | .vpshufhw _ => "vpshufhw"

@[expose] def vexTag (is256 : Bool) : String :=
  if is256 then "vex=256" else "vex=128"

@[expose] def lockTag (locked : Bool) : String :=
  if locked then "lock" else ""

/-- Canonical mnemonic and semantic detail tag for
`Anneal.ElfX86.DecodedInsn`. -/
@[expose] def x86BaseMnemonicDetail
    (ins : Anneal.ElfX86.DecodedInsn) : String × String :=
  match ins with
  | .vbin op is256 _ _ _ => (x86VBinMnemonic op, vexTag is256)
  | .vshift op is256 _ _ _ => (x86VShiftMnemonic op, vexTag is256)
  | .vload k aligned _ _ =>
    let tag := match k with
      | .ymm | .bcastd | .bcastq | .bcast128 => "vex=256"
      | _ => "vex=128"
    (x86VLoadMnemonic k aligned, tag)
  | .vmovhps _ _ _ => ("vmovhps", "vex=128")
  | .vstore k aligned _ _ =>
    let tag := match k with
      | .ymm => "vex=256"
      | _ => "vex=128"
    (x86VStoreMnemonic k aligned, tag)
  | .vpmovzxwd is256 _ _ => ("vpmovzxwd", vexTag is256)
  | .vperm2i128 _ _ _ _ => ("vperm2i128", "vex=256")
  | .vinserti128 _ _ _ _ => ("vinserti128", "vex=256")
  | .vextracti128 _ _ _ => ("vextracti128", "vex=256")
  | .vpermq _ _ _ => ("vpermq", "vex=256")
  | .vpshufd is256 _ _ _ => ("vpshufd", vexTag is256)
  | .vpblendd is256 _ _ _ _ => ("vpblendd", vexTag is256)
  | .vzeroupper => ("vzeroupper", "")
  | .lea _ _ _ => ("lea", "")
  | .movsxd _ _ => ("movsxd", "sext32")
  | .movRegRm _ _ _ => ("mov", "")
  | .movRmReg _ _ _ => ("mov", "")
  | .movImm sz _ _ =>
    match sz with
    | .s64 => ("movabs", "")
    | _ => ("mov", "")
  | .aluRmReg _ locked op _ _ => (x86GpAluMnemonic op, lockTag locked)
  | .aluRegRm _ op _ _ => (x86GpAluMnemonic op, "")
  | .aluRmImm _ locked op _ _ => (x86GpAluMnemonic op, lockTag locked)
  | .shiftRmImm _ op _ _ => (x86GpShiftMnemonic op, "")
  | .shiftRmCl _ op _ => (x86GpShiftMnemonic op, "")
  | .rotateRmImm _ op _ _ => (x86GpRotateMnemonic op, "")
  | .rotateRmCl _ op _ => (x86GpRotateMnemonic op, "")
  | .notRm _ locked _ => ("not", lockTag locked)
  | .negRm _ locked _ => ("neg", lockTag locked)
  | .imulRegRm _ _ _ => ("imul", "")
  | .imulRegRmImm _ _ _ _ => ("imul", "")
  | .bsf _ _ _ => ("bsf", "")
  | .tzcnt _ _ _ => ("tzcnt", "")
  | .popcnt _ _ _ => ("popcnt", "")
  | .lzcnt _ _ _ => ("lzcnt", "")
  | .div isSigned _ _ _ => (if isSigned then "idiv" else "div", "")
  | .xchgAx _ _ => ("xchg", "")
  | .pushReg _ _ => ("push", "")
  | .popReg _ _ => ("pop", "")
  | .endbr64 => ("endbr64", "")
  | .nop => ("nop", "")
  | .ret => ("ret", "")
  | .leave => ("leave", "")
  | .syscall => ("syscall", "")
  | .sysenter => ("sysenter", "")
  | .intImm _ => ("int", "")
  | .int3 => ("int3", "")
  | .ud2 => ("ud2", "")
  | .jmpRel _ => ("jmp", "")
  | .jneRel _ => ("jne", "")
  | .callRel _ => ("call", "")
  | .jmpInd _ => ("jmp", "")
  | .callInd _ => ("call", "")

/-- Canonical mnemonic and semantic detail tag for
`Anneal.ElfX86.WordSimdInsn`. -/
@[expose] def x86WordSimdMnemonicDetail
    (ins : Anneal.ElfX86.WordSimdInsn) : String × String :=
  match ins with
  | .base b => x86BaseMnemonicDetail b
  | .vbinWord op is256 _ _ _ => (x86WordVBinMnemonic op, vexTag is256)
  | .vshiftImm op is256 _ _ _ => (x86WordVShiftImmMnemonic op, vexTag is256)
  | .vunaryWord op is256 _ _ => (x86WordVUnaryMnemonic op, vexTag is256)
  | .vpalignr is256 _ _ _ _ => ("vpalignr", vexTag is256)
  | .vpblendw is256 _ _ _ _ => ("vpblendw", vexTag is256)
  | .vpblendvb is256 _ _ _ _ => ("vpblendvb", vexTag is256)
  | .vmovdToXmm is64 _ _ => (if is64 then "vmovq" else "vmovd", "vex=128")
  | .vmovdFromXmm is64 _ _ => (if is64 then "vmovq" else "vmovd", "vex=128")
  | .vpinsrw _ _ _ _ => ("vpinsrw", "vex=128")
  | .vpextrw _ _ _ => ("vpextrw", "vex=128")
  | .vmovVecReg is256 aligned _ _ =>
    (if aligned then "vmovdqa" else "vmovdqu", vexTag is256)
  | .vmovqReg _ _ => ("vmovq", "vex=128")
  | .jccRel cc _ => (x86JccMnemonic cc, "")
  | .cmovcc cc _ _ _ => (x86CmovccMnemonic cc, "")
  | .aluRmReg8 locked op _ _ => (x86GpAluMnemonic op, lockTag locked)
  | .aluRegRm8 op _ _ => (x86GpAluMnemonic op, "")
  | .aluRmImm8 locked op _ _ => (x86GpAluMnemonic op, lockTag locked)
  | .aluRmImm32 _ locked op _ _ => (x86GpAluMnemonic op, lockTag locked)
  | .aluAccImm _ op _ => (x86GpAluMnemonic op, "")
  | .movRegRm8 _ _ => ("mov", "")
  | .movRmReg8 _ _ => ("mov", "")
  | .movRmImm _ _ _ => ("mov", "")
  | .movImm8 _ _ => ("mov", "")
  | .incDec isDec _ locked _ =>
    (if isDec then "dec" else "inc", lockTag locked)
  | .negNot isNeg _ locked _ =>
    (if isNeg then "neg" else "not", lockTag locked)
  | .shiftRmOne _ op _ => (x86GpShiftMnemonic op, "")
  | .shiftRmCl _ op _ => (x86GpShiftMnemonic op, "")
  | .shiftRmImm8 op _ _ => (x86GpShiftMnemonic op, "")
  | .movzx _ _ _ _ => ("movzx", "")
  | .movsx _ _ _ _ => ("movsx", "")

/-! ## 2. Canonical AArch64 Mnemonic Classification -/

@[expose] def a64BranchCondMnemonic (c : Anneal.ElfAArch64.Cond) : String :=
  match c with
  | .eq => "b.eq" | .ne => "b.ne" | .cs => "b.cs" | .cc => "b.cc"
  | .mi => "b.mi" | .pl => "b.pl" | .vs => "b.vs" | .vc => "b.vc"
  | .hi => "b.hi" | .ls => "b.ls" | .ge => "b.ge" | .lt => "b.lt"
  | .gt => "b.gt" | .le => "b.le" | .al => "b.al" | .nv => "b.nv"

@[expose] def a64LogicMnemonic (op : Anneal.ElfAArch64.LogicOp) : String :=
  match op with
  | .and_ => "and"   | .orr => "orr"   | .eor => "eor"   | .ands => "ands"
  | .bic => "bic"    | .orn => "orn"   | .eon => "eon"   | .bics => "bics"

@[expose] def a64MoveWideMnemonic
    (op : Anneal.ElfAArch64.MoveWideOp) : String :=
  match op with
  | .movn => "movn" | .movz => "movz" | .movk => "movk"

@[expose] def a64BitfieldMnemonic
    (op : Anneal.ElfAArch64.BitfieldOp) : String :=
  match op with
  | .sbfm => "sbfm" | .bfm => "bfm" | .ubfm => "ubfm"

@[expose] def a64CondSelMnemonic
    (op : Anneal.ElfAArch64.CondSelOp) : String :=
  match op with
  | .csel => "csel" | .csinc => "csinc" | .csinv => "csinv" | .csneg => "csneg"

@[expose] def a64SimdShiftMnemonic
    (op : Anneal.ElfAArch64.SimdShiftOp) : String :=
  match op with
  | .fcvtzs => "fcvtzs"   | .sqrshrn => "sqrshrn" | .sqshrun => "sqshrun"
  | .sri => "sri"         | .shl => "shl"         | .sshr => "sshr"
  | .ushr => "ushr"       | .srshr => "srshr"

@[expose] def a64SimdThreeSameMnemonic
    (op : Anneal.ElfAArch64.SimdThreeSameOp) : String :=
  match op with
  | .uqadd => "uqadd" | .uqsub => "uqsub" | .umin => "umin" | .umax => "umax"
  | .add => "add"     | .sub => "sub"     | .and_ => "and"  | .bic => "bic"
  | .orr => "orr"     | .eor => "eor"

@[expose] def a64SimdPermMnemonic
    (op : Anneal.ElfAArch64.SimdPermOp) : String :=
  match op with
  | .uzp1 => "uzp1" | .uzp2 => "uzp2" | .trn1 => "trn1"
  | .trn2 => "trn2" | .zip1 => "zip1" | .zip2 => "zip2"

@[expose] def a64RegOrSpTag (rdIsZr : Bool)
    (rd rn : Anneal.ElfAArch64.RegOrSp) : String :=
  match rdIsZr, rd, rn with
  | true, _, .sp => "rd=zr,rn=sp"
  | true, _, .gpr _ => "rd=zr"
  | false, .sp, .sp => "rd=sp,rn=sp"
  | false, .sp, .gpr _ => "rd=sp"
  | false, .gpr _, .sp => "rn=sp"
  | false, .gpr _, .gpr _ => ""

/-- Canonical mnemonic and semantic detail tag for
`Anneal.ElfAArch64.DecodedInsn`. -/
@[expose] def aarch64MnemonicDetail
    (ins : Anneal.ElfAArch64.DecodedInsn) : String × String :=
  match ins with
  | .addSubImm _ isSub setFlags rd rdIsZr rn _ _ =>
    let mn :=
      if isSub then (if setFlags then "subs" else "sub")
      else (if setFlags then "adds" else "add")
    (mn, a64RegOrSpTag rdIsZr rd rn)
  | .logicImm _ op rd rdIsZr _ _ _ _ =>
    let tag := if rdIsZr then "rd=zr"
      else match rd with | .sp => "rd=sp" | .gpr _ => ""
    (a64LogicMnemonic op, tag)
  | .moveWide _ op _ _ _ => (a64MoveWideMnemonic op, "")
  | .bitfield _ op _ _ _ _ => (a64BitfieldMnemonic op, "")
  | .pcRelAddr isAdrp _ _ _ => (if isAdrp then "adrp" else "adr", "")
  | .addSubShift _ isSub setFlags _ _ rd _ _ =>
    let mn :=
      if isSub then (if setFlags then "subs" else "sub")
      else (if setFlags then "adds" else "add")
    let tag := match rd with | .zr => "rd=zr" | .gpr _ => ""
    (mn, tag)
  | .addSubExt _ isSub setFlags _ _ rd rdIsZr rn _ =>
    let mn :=
      if isSub then (if setFlags then "subs" else "sub")
      else (if setFlags then "adds" else "add")
    (mn, a64RegOrSpTag rdIsZr rd rn)
  | .logicShift _ op _ _ rd _ _ =>
    let tag := match rd with | .zr => "rd=zr" | .gpr _ => ""
    (a64LogicMnemonic op, tag)
  | .condSel _ op _ _ _ _ => (a64CondSelMnemonic op, "")
  | .maddSub _ isSub _ _ _ _ => (if isSub then "msub" else "madd", "")
  | .div _ isSigned _ _ _ => (if isSigned then "sdiv" else "udiv", "")
  | .branch isLink _ => (if isLink then "bl" else "b", "")
  | .branchCond c _ => (a64BranchCondMnemonic c, "")
  | .cbz _ isNz _ _ => (if isNz then "cbnz" else "cbz", "")
  | .tbz isNz _ _ _ => (if isNz then "tbnz" else "tbz", "")
  | .ret _ => ("ret", "")
  | .branchReg isLink _ => (if isLink then "blr" else "br", "")
  | .nop => ("nop", "")
  | .bti _ => ("bti", "")
  | .msrDit _ => ("msr", "dit")
  | .sysImm ll _ =>
    if Nat.beq ll 1 then ("svc", "")
    else if Nat.beq ll 2 then ("hvc", "")
    else if Nat.beq ll 3 then ("smc", "")
    else ("sys", "")
  | .trapOrSys => ("trap", "")
  | .gpLoadStore isLoad bytes signExt destW _ _ _ _ =>
    let mn :=
      if isLoad then
        if signExt then
          if Nat.beq bytes 1 then "ldrsb"
          else if Nat.beq bytes 2 then "ldrsh"
          else "ldrsw"
        else
          if Nat.beq bytes 1 then "ldrb"
          else if Nat.beq bytes 2 then "ldrh"
          else "ldr"
      else
        if Nat.beq bytes 1 then "strb"
        else if Nat.beq bytes 2 then "strh"
        else "str"
    let tag := match destW with | .x64 => "w=64" | .w32 => "w=32"
    (mn, tag)
  | .gpLoadStorePair isLoad _ _ _ _ _ =>
    (if isLoad then "ldp" else "stp", "")
  | .simdLoadStore isLoad _ _ _ _ _ =>
    (if isLoad then "ldr" else "str", "simd")
  | .simdLoadStorePair isLoad _ _ _ _ _ =>
    (if isLoad then "ldp" else "stp", "simd")
  | .simdLdSt1 isLoad _ _ _ _ _ _ =>
    (if isLoad then "ld1" else "st1", "simd")
  | .simdShiftImm op _ _ _ _ _ => (a64SimdShiftMnemonic op, "simd")
  | .simdThreeSame op _ _ _ _ _ => (a64SimdThreeSameMnemonic op, "simd")
  | .simdCmeqZero _ _ _ _ => ("cmeq", "simd")
  | .simdPerm op _ _ _ _ _ => (a64SimdPermMnemonic op, "simd")

/-! ## 3. Structured Batch Oracle Queries & Results -/

/-- Decoder lane selector for batch differential queries. -/
inductive OracleLane where
  | x86BaseStream
  | x86WordSimdStream
  | aarch64Stream
  | x86BaseOne
  | x86WordSimdOne
  | aarch64One

/-- Single differential oracle query evaluated by Lean. -/
structure OracleQuery where
  id : String
  lane : OracleLane
  pos : Nat
  requireReloc : Bool
  bmi1 : Bool
  popcnt : Bool
  lzcnt : Bool
  bytes : List UInt8

/-- Single decoded instruction record emitted by the oracle driver. -/
structure DecodedEntry where
  offset : Nat
  len : Nat
  mnemonic : String
  detail : String

/-- Result of evaluating one `OracleQuery`. -/
inductive OracleStatus where
  | decodeNone
  | ok (entries : List DecodedEntry)

/-- Named result pairing a query identifier with its decoded status. -/
structure OracleResult where
  id : String
  status : OracleStatus

@[expose] def evalQuery (q : OracleQuery) : OracleResult :=
  let x86Cfg : Anneal.ElfX86.DecodeConfig := {
    requireRelocForRip := q.requireReloc
    bmi1 := q.bmi1
    popcnt := q.popcnt
    lzcnt := q.lzcnt
  }
  let a64Cfg : Anneal.ElfAArch64.DecodeConfig := {
    requireRelocForPcRel := q.requireReloc
  }
  let st : OracleStatus :=
    match q.lane with
    | .x86BaseStream =>
      match Anneal.ElfX86.decodeStream x86Cfg [] q.bytes with
      | none => .decodeNone
      | some tr =>
        .ok (tr.map (fun (e : Nat × Nat × Anneal.ElfX86.DecodedInsn) =>
          let md := x86BaseMnemonicDetail e.2.2
          { offset := e.1, len := e.2.1, mnemonic := md.1, detail := md.2 }))
    | .x86WordSimdStream =>
      match Anneal.ElfX86.decodeStreamWordSimd x86Cfg [] q.bytes with
      | none => .decodeNone
      | some tr =>
        .ok (tr.map (fun (e : Nat × Nat × Anneal.ElfX86.WordSimdInsn) =>
          let md := x86WordSimdMnemonicDetail e.2.2
          { offset := e.1, len := e.2.1, mnemonic := md.1, detail := md.2 }))
    | .aarch64Stream =>
      match Anneal.ElfAArch64.decodeStream a64Cfg [] q.bytes with
      | none => .decodeNone
      | some tr =>
        .ok (tr.map (fun (e : Nat × Anneal.ElfAArch64.DecodedInsn) =>
          let md := aarch64MnemonicDetail e.2
          { offset := e.1, len := 4, mnemonic := md.1, detail := md.2 }))
    | .x86BaseOne =>
      match Anneal.ElfX86.decodeOne x86Cfg [] q.pos q.bytes with
      | none => .decodeNone
      | some (ins, len) =>
        let md := x86BaseMnemonicDetail ins
        .ok [{ offset := q.pos, len := len, mnemonic := md.1, detail := md.2 }]
    | .x86WordSimdOne =>
      match Anneal.ElfX86.decodeOneWordSimd x86Cfg [] q.pos q.bytes with
      | none => .decodeNone
      | some (ins, len) =>
        let md := x86WordSimdMnemonicDetail ins
        .ok [{ offset := q.pos, len := len, mnemonic := md.1, detail := md.2 }]
    | .aarch64One =>
      match q.bytes with
      | b0 :: b1 :: b2 :: b3 :: _ =>
        let w := Anneal.ElfAArch64.le32Nat b0 b1 b2 b3
        match Anneal.ElfAArch64.decodeWord a64Cfg [] q.pos w with
        | none => .decodeNone
        | some ins =>
          let md := aarch64MnemonicDetail ins
          .ok [{ offset := q.pos, len := 4, mnemonic := md.1, detail := md.2 }]
      | _ => .decodeNone
  { id := q.id, status := st }

/-- Evaluate a batch of oracle queries into structured results. -/
@[expose] def evalBatch (qs : List OracleQuery) : List OracleResult :=
  qs.map evalQuery

/-! ## 4. Structural Theorems & Self-Canaries (`[]` Axioms) -/

/-- `evalQuery` is purely functional and deterministic (`[]` axioms). -/
theorem evalQuery_deterministic (q : OracleQuery) (r1 r2 : OracleResult)
    (h1 : evalQuery q = r1) (h2 : evalQuery q = r2) : r1 = r2 :=
  Eq.trans h1.symm h2

/-- Self-canaries verifying adversarial x86-64 and AArch64 driver outputs:
`41 90` (`xchg`), `>15 B` (`decodeNone`), `LOCK` on register (`decodeNone`),
VEX `L=0/1` `vpaddw`, `movsxd`, `0x6B` `imul imm8` (`imul` vs `LOCK imul`
`decodeNone`), `0xF7 /3` (`neg`), `0xD3 /4` (`shl`), `0xC9` (`leave`),
AArch64 `ldp` overlap (`decodeNone`), and `x31` `SP` vs `XZR` disambiguation. -/
theorem canary_driver_adversarial_sequences :
    (evalQuery {
      id := "x86_41_90", lane := .x86WordSimdOne, pos := 0,
      requireReloc := false, bmi1 := false, popcnt := false, lzcnt := false,
      bytes := [0x41, 0x90]
    }).status = .ok [{ offset := 0, len := 2, mnemonic := "xchg",
                       detail := "" }] ∧
    (evalQuery {
      id := "x86_over15", lane := .x86WordSimdOne, pos := 0,
      requireReloc := false, bmi1 := false, popcnt := false, lzcnt := false,
      bytes := [0x66, 0x66, 0x66, 0x66, 0x66, 0x66, 0x66, 0x66,
                0x66, 0x66, 0x66, 0x66, 0x66, 0x66, 0x66, 0x90]
    }).status = .decodeNone ∧
    (evalQuery {
      id := "x86_lock_reg", lane := .x86WordSimdOne, pos := 0,
      requireReloc := false, bmi1 := false, popcnt := false, lzcnt := false,
      bytes := [0xF0, 0x01, 0xC0]
    }).status = .decodeNone ∧
    (evalQuery {
      id := "x86_vex_l0", lane := .x86WordSimdOne, pos := 0,
      requireReloc := false, bmi1 := false, popcnt := false, lzcnt := false,
      bytes := [0xC5, 0xE9, 0xFD, 0xCB]
    }).status = .ok [{ offset := 0, len := 4, mnemonic := "vpaddw",
                       detail := "vex=128" }] ∧
    (evalQuery {
      id := "x86_vex_l1", lane := .x86WordSimdOne, pos := 0,
      requireReloc := false, bmi1 := false, popcnt := false, lzcnt := false,
      bytes := [0xC5, 0xED, 0xFD, 0xCB]
    }).status = .ok [{ offset := 0, len := 4, mnemonic := "vpaddw",
                       detail := "vex=256" }] ∧
    (evalQuery {
      id := "x86_movsxd", lane := .x86WordSimdOne, pos := 0,
      requireReloc := false, bmi1 := false, popcnt := false, lzcnt := false,
      bytes := [0x48, 0x63, 0x06]
    }).status = .ok [{ offset := 0, len := 3, mnemonic := "movsxd",
                       detail := "sext32" }] ∧
    (evalQuery {
      id := "x86_imul_6b", lane := .x86WordSimdOne, pos := 0,
      requireReloc := false, bmi1 := false, popcnt := false, lzcnt := false,
      bytes := [0x6B, 0xC0, 0x02]
    }).status = .ok [{ offset := 0, len := 3, mnemonic := "imul",
                       detail := "" }] ∧
    (evalQuery {
      id := "x86_lock_imul_6b", lane := .x86WordSimdOne, pos := 0,
      requireReloc := false, bmi1 := false, popcnt := false, lzcnt := false,
      bytes := [0xF0, 0x6B, 0xC0, 0x02]
    }).status = .decodeNone ∧
    (evalQuery {
      id := "x86_neg_rsi", lane := .x86WordSimdOne, pos := 0,
      requireReloc := false, bmi1 := false, popcnt := false, lzcnt := false,
      bytes := [0x48, 0xF7, 0xDE]
    }).status = .ok [{ offset := 0, len := 3, mnemonic := "neg",
                       detail := "" }] ∧
    (evalQuery {
      id := "x86_shl_cl", lane := .x86WordSimdOne, pos := 0,
      requireReloc := false, bmi1 := false, popcnt := false, lzcnt := false,
      bytes := [0x48, 0xD3, 0xE7]
    }).status = .ok [{ offset := 0, len := 3, mnemonic := "shl",
                       detail := "" }] ∧
    (evalQuery {
      id := "x86_leave", lane := .x86WordSimdOne, pos := 0,
      requireReloc := false, bmi1 := false, popcnt := false, lzcnt := false,
      bytes := [0xC9]
    }).status = .ok [{ offset := 0, len := 1, mnemonic := "leave",
                       detail := "" }] ∧
    (evalQuery {
      id := "a64_ldp_overlap", lane := .aarch64One, pos := 0,
      requireReloc := false, bmi1 := false, popcnt := false, lzcnt := false,
      bytes := [0x00, 0x00, 0x40, 0xA9]
    }).status = .decodeNone ∧
    (evalQuery {
      id := "a64_add_sp", lane := .aarch64One, pos := 0,
      requireReloc := false, bmi1 := false, popcnt := false, lzcnt := false,
      bytes := [0xFF, 0x43, 0x00, 0x91]
    }).status = .ok [{ offset := 0, len := 4, mnemonic := "add",
                       detail := "rd=sp,rn=sp" }] ∧
    (evalQuery {
      id := "a64_adds_xzr", lane := .aarch64One, pos := 0,
      requireReloc := false, bmi1 := false, popcnt := false, lzcnt := false,
      bytes := [0x1F, 0x00, 0x00, 0xB1]
    }).status = .ok [{ offset := 0, len := 4, mnemonic := "adds",
                       detail := "rd=zr" }] ∧
    (evalQuery {
      id := "x86_vpbcastd_256", lane := .x86WordSimdOne, pos := 0,
      requireReloc := false, bmi1 := false, popcnt := false, lzcnt := false,
      bytes := [0xC4, 0xE2, 0x7D, 0x58, 0x07]
    }).status = .ok [{ offset := 0, len := 5, mnemonic := "vpbroadcastd",
                       detail := "vex=256" }] ∧
    (evalQuery {
      id := "x86_vpmaxuw_3e", lane := .x86WordSimdOne, pos := 0,
      requireReloc := false, bmi1 := false, popcnt := false, lzcnt := false,
      bytes := [0xC4, 0xE2, 0x6D, 0x3E, 0xCB]
    }).status = .ok [{ offset := 0, len := 5, mnemonic := "vpmaxuw",
                       detail := "vex=256" }] ∧
    (evalQuery {
      id := "a64_ands_shift_xzr", lane := .aarch64One, pos := 0,
      requireReloc := false, bmi1 := false, popcnt := false, lzcnt := false,
      bytes := [0x1F, 0x00, 0x01, 0xEA]
    }).status = .ok [{ offset := 0, len := 4, mnemonic := "ands",
                       detail := "rd=zr" }] :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
   rfl, rfl, rfl, rfl⟩

end Anneal.IsaOracleDriver
end
