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
public import Anneal.IsaCore.Core

public section

/-!
# License-Clean x86-64 ISA Specification (`Anneal.IsaCore.X86_64`)

Pass-1-pure (`prelude` + locked `Init.*` + `Anneal.InitLemmas`, zero `sorryAx`,
zero `._unsafe_rec`, zero `_sparseCasesOn`, axioms `⊆ {propext}`) clean-room
x86-64 architectural slice over `Anneal.IsaCore.Core`:

1. **Stratified `X86Insn` (`18` constructors across 4 families):** Covers core
   64-bit ALU (`nop`, `addReg64`, `subReg64`, `xorReg64`, `movReg64`,
   `addImm8_64`), control flow (`ret`, `jmpRel8`, `jzRel8`), atomics and fences
   (`mfence`, `lfence`, `sfence`, `lockXadd64`, `lockCmpxchg64`, `xchgMem64`),
   and SSE2 128-bit SIMD (`paddd`, `psubd`, `pxor`).
2. **Exact Intel-SDM Byte Decoder & Prefix Uniqueness (`decodeX86`,
   `decodeX86_prefixUnique`):** Decodes real x86-64 byte encodings (`REX.W`,
   `LOCK 0xF0`, `0x66 0x0F`, ModRM register-direct and `[base]` avoiding SIB
   `rm=4` and RIP-relative `rm=5`), rejecting non-byte `Nat ≥ 256` inputs and
   proving `PrefixUniqueDecode` via `prefixUnique_of_lenCascade5`.
3. **6-Bit `RFlags` `MaskAlgebra` (`RFlags`, `RFlagsMask`,
   `rflagsMaskAlgebra`):** Concrete flag-liveness algebra over `CF`/`PF`/`AF`/
   `ZF`/`SF`/`OF` satisfying all four `MaskAlgebra` laws.
4. **Effect-Tree & Flat-Step Equivalence (`evalX86Tree`, `x86_64IsaSpec`,
   `x86_descCoherent`, `evalX86LockXaddFlat_eq_runEffectTree`,
   `evalX86LockCmpxchgFlat_eq_runEffectTree`):** Proves zero-gap equivalence
   between `EffectTree` memory traces and flat sequential execution.
-/

namespace Anneal.IsaCore.X86_64

open Anneal.InitLemmas Anneal.IsaCore

/-! ## 1. Architectural State and 6-Bit `RFlags` `MaskAlgebra` -/

/-- Six arithmetic status flags in x86-64 `RFLAGS`. -/
structure RFlags where
  cf : Bool
  pf : Bool
  af : Bool
  zf : Bool
  sf : Bool
  of : Bool

/-- Six-bit mask selecting subsets of `RFlags`. -/
structure RFlagsMask where
  cf : Bool
  pf : Bool
  af : Bool
  zf : Bool
  sf : Bool
  of : Bool

@[expose] def RFlagsMask.empty : RFlagsMask :=
  { cf := false, pf := false, af := false, zf := false, sf := false
  , of := false }

@[expose] def RFlagsMask.zfOnly : RFlagsMask :=
  { cf := false, pf := false, af := false, zf := true, sf := false
  , of := false }

@[expose] def RFlagsMask.allArith : RFlagsMask :=
  { cf := true, pf := true, af := true, zf := true, sf := true, of := true }

@[expose] def RFlagsMask.union (a b : RFlagsMask) : RFlagsMask :=
  { cf := a.cf || b.cf
  , pf := a.pf || b.pf
  , af := a.af || b.af
  , zf := a.zf || b.zf
  , sf := a.sf || b.sf
  , of := a.of || b.of }

@[expose] def RFlagsMask.andNot (a b : RFlagsMask) : RFlagsMask :=
  { cf := a.cf && !b.cf
  , pf := a.pf && !b.pf
  , af := a.af && !b.af
  , zf := a.zf && !b.zf
  , sf := a.sf && !b.sf
  , of := a.of && !b.of }

@[expose] def RFlagsMask.disjoint (a b : RFlagsMask) : Bool :=
  !(a.cf && b.cf) && !(a.pf && b.pf) && !(a.af && b.af) &&
  !(a.zf && b.zf) && !(a.sf && b.sf) && !(a.of && b.of)

@[expose] def RFlagsMask.agree (m : RFlagsMask) (f1 f2 : RFlags) : Prop :=
  (m.cf = true → f1.cf = f2.cf) ∧
  (m.pf = true → f1.pf = f2.pf) ∧
  (m.af = true → f1.af = f2.af) ∧
  (m.zf = true → f1.zf = f2.zf) ∧
  (m.sf = true → f1.sf = f2.sf) ∧
  (m.of = true → f1.of = f2.of)

theorem bool_or_true_left {a b : Bool} (h : a = true) :
    (a || b) = true := by
  rw [h]; rfl

theorem bool_or_true_right {a b : Bool} (h : b = true) :
    (a || b) = true := by
  rw [h]; cases a <;> rfl

/-- Verified 6-bit `RFlags` `MaskAlgebra` instance (`0` `Quot.sound`). -/
@[expose] def rflagsMaskAlgebra : MaskAlgebra RFlags RFlagsMask where
  empty := RFlagsMask.empty
  union := RFlagsMask.union
  andNot := RFlagsMask.andNot
  disjoint := RFlagsMask.disjoint
  agree := RFlagsMask.agree
  agree_empty _ _ :=
    ⟨(fun h => nomatch h), (fun h => nomatch h), (fun h => nomatch h),
     (fun h => nomatch h), (fun h => nomatch h), (fun h => nomatch h)⟩
  agree_refl _ _ :=
    ⟨fun _ => rfl, fun _ => rfl, fun _ => rfl,
     fun _ => rfl, fun _ => rfl, fun _ => rfl⟩
  agree_sub_left _ _ _ _ h :=
    ⟨fun hm => h.1 (bool_or_true_left hm),
     fun hm => h.2.1 (bool_or_true_left hm),
     fun hm => h.2.2.1 (bool_or_true_left hm),
     fun hm => h.2.2.2.1 (bool_or_true_left hm),
     fun hm => h.2.2.2.2.1 (bool_or_true_left hm),
     fun hm => h.2.2.2.2.2 (bool_or_true_left hm)⟩
  agree_sub_right _ _ _ _ h :=
    ⟨fun hm => h.1 (bool_or_true_right hm),
     fun hm => h.2.1 (bool_or_true_right hm),
     fun hm => h.2.2.1 (bool_or_true_right hm),
     fun hm => h.2.2.2.1 (bool_or_true_right hm),
     fun hm => h.2.2.2.2.1 (bool_or_true_right hm),
     fun hm => h.2.2.2.2.2 (bool_or_true_right hm)⟩

/-- x86-64 architectural register file (`16` 64-bit GPRs `0..15`, `8` SSE2
128-bit `xmm0..xmm7`, `rip`, and 6-bit `rflags`). -/
structure X86Regs where
  gprs : Nat → Nat
  xmms : Nat → Simd128
  rip : Nat
  rflags : RFlags

@[expose] def x86ReadGpr (s : X86Regs) (r : Nat) : Nat :=
  word64 (s.gprs r)

@[expose] def x86WriteGpr (s : X86Regs) (r v : Nat) : X86Regs :=
  { s with
    gprs := fun r' =>
      match Nat.beq r' r with
      | true => word64 v
      | false => s.gprs r' }

@[expose] def x86WriteXmm (s : X86Regs) (r : Nat) (v : Simd128) : X86Regs :=
  { s with
    xmms := fun r' =>
      match Nat.beq r' r with
      | true => v
      | false => s.xmms r' }

@[expose] def x86AdvanceRip (s : X86Regs) (n : Nat) : X86Regs :=
  { s with rip := word64 (s.rip + n) }

@[expose] def x86SetZf (s : X86Regs) (zfVal : Bool) : X86Regs :=
  { s with rflags := { s.rflags with zf := zfVal } }

@[expose] def x86BoolEq (a b : Bool) : Bool :=
  match a, b with
  | true, true => true
  | false, false => true
  | true, false => false
  | false, true => false

/-- Architectural x86 low-byte even parity (`PF = 1` iff low 8 bits have an
even number of 1-bits). -/
@[expose] def x86EvenParity8 (v : Nat) : Bool :=
  let b0 := Nat.mod v 2
  let b1 := Nat.mod (Nat.div v 2) 2
  let b2 := Nat.mod (Nat.div v 4) 2
  let b3 := Nat.mod (Nat.div v 8) 2
  let b4 := Nat.mod (Nat.div v 16) 2
  let b5 := Nat.mod (Nat.div v 32) 2
  let b6 := Nat.mod (Nat.div v 64) 2
  let b7 := Nat.mod (Nat.div v 128) 2
  Nat.beq (Nat.mod (b0 + b1 + b2 + b3 + b4 + b5 + b6 + b7) 2) 0

@[expose] def signBit64 : Nat := 9223372036854775808
@[expose] def signBit32 : Nat := 2147483648

/-- Architectural x86 `ADD` 6-flag calculation (`CF`, `PF`, `AF`, `ZF`, `SF`,
`OF`). -/
@[expose] def x86AddFlags (modulus signBit a b : Nat) : RFlags :=
  let a' := Nat.mod a modulus
  let b' := Nat.mod b modulus
  let raw := a' + b'
  let res := Nat.mod raw modulus
  let sa := Nat.ble signBit a'
  let sb := Nat.ble signBit b'
  let sr := Nat.ble signBit res
  { cf := Nat.ble modulus raw
  , pf := x86EvenParity8 res
  , af := Nat.ble 16 (Nat.mod a' 16 + Nat.mod b' 16)
  , zf := Nat.beq res 0
  , sf := sr
  , of := x86BoolEq sa sb && !x86BoolEq sa sr }

/-- Architectural x86 `SUB`/`CMP` 6-flag calculation (`CF`, `PF`, `AF`, `ZF`,
`SF`, `OF`). -/
@[expose] def x86SubFlags (modulus signBit a b : Nat) : RFlags :=
  let a' := Nat.mod a modulus
  let b' := Nat.mod b modulus
  let res := wordSub modulus a' b'
  let sa := Nat.ble signBit a'
  let sb := Nat.ble signBit b'
  let sr := Nat.ble signBit res
  { cf := Nat.blt a' b'
  , pf := x86EvenParity8 res
  , af := Nat.blt (Nat.mod a' 16) (Nat.mod b' 16)
  , zf := Nat.beq res 0
  , sf := sr
  , of := !x86BoolEq sa sb && !x86BoolEq sa sr }

/-- Architectural x86 `XOR` 6-flag calculation (`CF := false`, `OF := false`,
`PF`, `ZF`, `SF` defined; `AF` is architecturally undefined and supplied by
demonic `Choice`). -/
@[expose] def x86XorFlags (modulus signBit res : Nat) (undefAf : Bool) :
    RFlags :=
  let r := Nat.mod res modulus
  { cf := false
  , pf := x86EvenParity8 r
  , af := undefAf
  , zf := Nat.beq r 0
  , sf := Nat.ble signBit r
  , of := false }

/-! ## 2. Stratified `X86Insn` AST and Flat `OpDesc` Table -/

/-- Stratified x86-64 instruction slice (`18` constructors across 4 families,
zero `_sparseCasesOn`). -/
inductive X86Insn where
  | nop
  | addReg64 (dst src : Nat)
  | subReg64 (dst src : Nat)
  | xorReg64 (dst src : Nat)
  | movReg64 (dst src : Nat)
  | addImm8_64 (dst imm8 : Nat)
  | ret
  | jmpRel8 (disp8 : Nat)
  | jzRel8 (disp8 : Nat)
  | mfence
  | lfence
  | sfence
  | lockXadd64 (baseReg valReg : Nat)
  | lockCmpxchg64 (baseReg srcReg : Nat)
  | xchgMem64 (baseReg reg : Nat)
  | paddd (dst src : Nat)
  | psubd (dst src : Nat)
  | pxor (dst src : Nat)

@[expose] def x86FamilyOf : X86Insn → FamilyId
  | .nop => .baseAlu
  | .addReg64 _ _ => .baseAlu
  | .subReg64 _ _ => .baseAlu
  | .xorReg64 _ _ => .baseAlu
  | .movReg64 _ _ => .baseAlu
  | .addImm8_64 _ _ => .baseAlu
  | .ret => .controlFlow
  | .jmpRel8 _ => .controlFlow
  | .jzRel8 _ => .controlFlow
  | .mfence => .atomics
  | .lfence => .atomics
  | .sfence => .atomics
  | .lockXadd64 _ _ => .atomics
  | .lockCmpxchg64 _ _ => .atomics
  | .xchgMem64 _ _ => .atomics
  | .paddd _ _ => .simd128
  | .psubd _ _ => .simd128
  | .pxor _ _ => .simd128

@[expose] def x86OpDescOf : X86Insn → OpDesc
  | .nop =>
    { opcodeId := 1, family := .baseAlu, vspTier := .vsp0, ctSafe := true
    , hasUndefFlags := false, isBranch := false, isMem := false
    , isLockable := false }
  | .addReg64 _ _ =>
    { opcodeId := 2, family := .baseAlu, vspTier := .vsp0, ctSafe := true
    , hasUndefFlags := false, isBranch := false, isMem := false
    , isLockable := false }
  | .subReg64 _ _ =>
    { opcodeId := 3, family := .baseAlu, vspTier := .vsp0, ctSafe := true
    , hasUndefFlags := false, isBranch := false, isMem := false
    , isLockable := false }
  | .xorReg64 _ _ =>
    { opcodeId := 4, family := .baseAlu, vspTier := .vsp0, ctSafe := true
    , hasUndefFlags := true, isBranch := false, isMem := false
    , isLockable := false }
  | .movReg64 _ _ =>
    { opcodeId := 5, family := .baseAlu, vspTier := .vsp0, ctSafe := true
    , hasUndefFlags := false, isBranch := false, isMem := false
    , isLockable := false }
  | .addImm8_64 _ _ =>
    { opcodeId := 6, family := .baseAlu, vspTier := .vsp0, ctSafe := true
    , hasUndefFlags := false, isBranch := false, isMem := false
    , isLockable := false }
  | .ret =>
    { opcodeId := 7, family := .controlFlow, vspTier := .vsp0, ctSafe := true
    , hasUndefFlags := false, isBranch := true, isMem := true
    , isLockable := false }
  | .jmpRel8 _ =>
    { opcodeId := 8, family := .controlFlow, vspTier := .vsp0, ctSafe := true
    , hasUndefFlags := false, isBranch := true, isMem := false
    , isLockable := false }
  | .jzRel8 _ =>
    { opcodeId := 9, family := .controlFlow, vspTier := .vsp0, ctSafe := false
    , hasUndefFlags := false, isBranch := true, isMem := false
    , isLockable := false }
  | .mfence =>
    { opcodeId := 10, family := .atomics, vspTier := .vsp1, ctSafe := true
    , hasUndefFlags := false, isBranch := false, isMem := true
    , isLockable := false }
  | .lfence =>
    { opcodeId := 11, family := .atomics, vspTier := .vsp1, ctSafe := true
    , hasUndefFlags := false, isBranch := false, isMem := true
    , isLockable := false }
  | .sfence =>
    { opcodeId := 12, family := .atomics, vspTier := .vsp1, ctSafe := true
    , hasUndefFlags := false, isBranch := false, isMem := true
    , isLockable := false }
  | .lockXadd64 _ _ =>
    { opcodeId := 13, family := .atomics, vspTier := .vsp1, ctSafe := true
    , hasUndefFlags := false, isBranch := false, isMem := true
    , isLockable := true }
  | .lockCmpxchg64 _ _ =>
    { opcodeId := 14, family := .atomics, vspTier := .vsp1, ctSafe := true
    , hasUndefFlags := false, isBranch := false, isMem := true
    , isLockable := true }
  | .xchgMem64 _ _ =>
    { opcodeId := 15, family := .atomics, vspTier := .vsp1, ctSafe := true
    , hasUndefFlags := false, isBranch := false, isMem := true
    , isLockable := true }
  | .paddd _ _ =>
    { opcodeId := 16, family := .simd128, vspTier := .vsp0, ctSafe := true
    , hasUndefFlags := false, isBranch := false, isMem := false
    , isLockable := false }
  | .psubd _ _ =>
    { opcodeId := 17, family := .simd128, vspTier := .vsp0, ctSafe := true
    , hasUndefFlags := false, isBranch := false, isMem := false
    , isLockable := false }
  | .pxor _ _ =>
    { opcodeId := 18, family := .simd128, vspTier := .vsp0, ctSafe := true
    , hasUndefFlags := false, isBranch := false, isMem := false
    , isLockable := false }

theorem x86_descCoherent : DescCoherent x86FamilyOf x86OpDescOf := by
  intro i
  cases i <;> rfl

/-! ## 3. Exact Byte Decoder and `PrefixUniqueDecode` Proof -/

/-- Checks whether `rex` is a valid `REX.W` prefix with `REX.X = 0`
(`0x48`, `0x49`, `0x4C`, `0x4D`). -/
@[expose] def isRexWNoX (rex : Nat) : Bool :=
  Nat.beq rex 0x48 || Nat.beq rex 0x49 || Nat.beq rex 0x4C || Nat.beq rex 0x4D

@[expose] def rexRBit (rex : Nat) : Nat :=
  Nat.mod (Nat.div rex 4) 2

@[expose] def rexBBit (rex : Nat) : Nat :=
  Nat.mod rex 2

/-- Decodes a ModRM `[base]` indirect memory operand (`mod = 00`, excluding
SIB `rm = 4` and RIP-relative `rm = 5`). -/
@[expose] def decodeModRmBase (rex modrm : Nat) : Option (Nat × Nat) :=
  if Nat.blt modrm 256 then
    let modBits := Nat.div modrm 64
    let regLow := Nat.mod (Nat.div modrm 8) 8
    let rmLow := Nat.mod modrm 8
    if Nat.beq modBits 0 && !Nat.beq rmLow 4 && !Nat.beq rmLow 5 then
      some (rexBBit rex * 8 + rmLow, rexRBit rex * 8 + regLow)
    else none
  else none

/-- Decodes a ModRM register-direct operand (`mod = 11`). -/
@[expose] def decodeModRmRegReg (rex modrm : Nat) : Option (Nat × Nat) :=
  if Nat.blt modrm 256 then
    let modBits := Nat.div modrm 64
    let regLow := Nat.mod (Nat.div modrm 8) 8
    let rmLow := Nat.mod modrm 8
    if Nat.beq modBits 3 then
      some (rexBBit rex * 8 + rmLow, rexRBit rex * 8 + regLow)
    else none
  else none

@[expose] def decodeX86Len1 (b0 : Nat) : Option X86Insn :=
  if Nat.beq b0 0x90 then some .nop
  else if Nat.beq b0 0xC3 then some .ret
  else none

@[expose] def decodeX86Len2 (b0 b1 : Nat) : Option X86Insn :=
  if Nat.blt b1 256 then
    if Nat.beq b0 0xEB then some (.jmpRel8 b1)
    else if Nat.beq b0 0x74 then some (.jzRel8 b1)
    else none
  else none

@[expose] def decodeX86Len3 (b0 b1 b2 : Nat) : Option X86Insn :=
  if Nat.beq b0 0x0F && Nat.beq b1 0xAE then
    if Nat.beq b2 0xF0 then some .mfence
    else if Nat.beq b2 0xE8 then some .lfence
    else if Nat.beq b2 0xF8 then some .sfence
    else none
  else if isRexWNoX b0 then
    if Nat.beq b1 0x01 then
      match decodeModRmRegReg b0 b2 with
      | none => none
      | some p => some (.addReg64 p.1 p.2)
    else if Nat.beq b1 0x29 then
      match decodeModRmRegReg b0 b2 with
      | none => none
      | some p => some (.subReg64 p.1 p.2)
    else if Nat.beq b1 0x31 then
      match decodeModRmRegReg b0 b2 with
      | none => none
      | some p => some (.xorReg64 p.1 p.2)
    else if Nat.beq b1 0x89 then
      match decodeModRmRegReg b0 b2 with
      | none => none
      | some p => some (.movReg64 p.1 p.2)
    else if Nat.beq b1 0x87 then
      match decodeModRmBase b0 b2 with
      | none => none
      | some p => some (.xchgMem64 p.1 p.2)
    else none
  else none

@[expose] def decodeX86Len4 (b0 b1 b2 b3 : Nat) : Option X86Insn :=
  if Nat.beq b0 0x66 && Nat.beq b1 0x0F && Nat.blt b3 256 &&
     Nat.beq (Nat.div b3 64) 3 then
    let dst := Nat.mod (Nat.div b3 8) 8
    let src := Nat.mod b3 8
    if Nat.beq b2 0xFE then some (.paddd dst src)
    else if Nat.beq b2 0xFA then some (.psubd dst src)
    else if Nat.beq b2 0xEF then some (.pxor dst src)
    else none
  else if isRexWNoX b0 && Nat.beq b1 0x83 && Nat.blt b2 256 &&
          Nat.blt b3 256 && Nat.beq (Nat.div b2 64) 3 &&
          Nat.beq (Nat.mod (Nat.div b2 8) 8) 0 && Nat.beq (rexRBit b0) 0 then
    some (.addImm8_64 (rexBBit b0 * 8 + Nat.mod b2 8) b3)
  else none

@[expose] def decodeX86Len5 (b0 b1 b2 b3 b4 : Nat) : Option X86Insn :=
  if Nat.beq b0 0xF0 && isRexWNoX b1 && Nat.beq b2 0x0F then
    match decodeModRmBase b1 b4 with
    | none => none
    | some p =>
      if Nat.beq b3 0xC1 then some (.lockXadd64 p.1 p.2)
      else if Nat.beq b3 0xB1 then some (.lockCmpxchg64 p.1 p.2)
      else none
  else none

/-- Exact total x86-64 byte decoder (`0` `_sparseCasesOn`, `0` `._unsafe_rec`,
fails closed on truncated streams, unknown opcodes, SIB/RIP-rel ModRM, or
non-byte inputs `≥ 256`). -/
@[expose] def decodeX86 (xs : List Nat) : DecodeResult X86Insn :=
  lenCascade5 decodeX86Len1 decodeX86Len2 decodeX86Len3 decodeX86Len4
    decodeX86Len5 xs

/-- **x86-64 Prefix Uniqueness (`decodeX86_prefixUnique`):** Every successful
decode inspects strictly its first `len` bytes (`1 ≤ len ≤ xs.length`). -/
theorem decodeX86_prefixUnique : PrefixUniqueDecode decodeX86 :=
  prefixUnique_of_lenCascade5 decodeX86Len1 decodeX86Len2 decodeX86Len3
    decodeX86Len4 decodeX86Len5

/-! ## 4. Effect-Tree Semantics, Flat Equivalence, and `IsaSpec` -/

/-- Effect-tree semantics for `X86Insn`: ALU and atomic instructions compute
all six architectural `RFlags` (`XOR` takes demonic `undefAf : Bool` for its
undefined `AF` flag), and atomic RMWs emit a single atomic `.atomicRmw` effect
at 8-byte alignment (with Intel-SDM unconditional write-back on `LOCK CMPXCHG`
mismatch). -/
@[expose] def evalX86Tree (s : X86Regs) (insn : X86Insn) (undefAf : Bool) :
    EffectTree (StepOutcome X86Regs × List LeakObs) :=
  match insn with
  | .nop => .pure (.step (x86AdvanceRip s 1), [])
  | .addReg64 dst src =>
    let a := x86ReadGpr s dst
    let b := x86ReadGpr s src
    let res := word64 (a + b)
    let fl := x86AddFlags mod2_64 signBit64 a b
    let s1 := { x86WriteGpr s dst res with rflags := fl }
    .pure (.step (x86AdvanceRip s1 3), [])
  | .subReg64 dst src =>
    let a := x86ReadGpr s dst
    let b := x86ReadGpr s src
    let res := wordSub mod2_64 a b
    let fl := x86SubFlags mod2_64 signBit64 a b
    let s1 := { x86WriteGpr s dst res with rflags := fl }
    .pure (.step (x86AdvanceRip s1 3), [])
  | .xorReg64 dst src =>
    let res := natBitXor 64 (x86ReadGpr s dst) (x86ReadGpr s src)
    let fl := x86XorFlags mod2_64 signBit64 res undefAf
    let s1 := { x86WriteGpr s dst res with rflags := fl }
    .pure (.step (x86AdvanceRip s1 3), [])
  | .movReg64 dst src =>
    .pure (.step (x86AdvanceRip (x86WriteGpr s dst (x86ReadGpr s src)) 3), [])
  | .addImm8_64 dst imm8 =>
    let a := x86ReadGpr s dst
    let b := signExt8To64 imm8
    let res := word64 (a + b)
    let fl := x86AddFlags mod2_64 signBit64 a b
    let s1 := { x86WriteGpr s dst res with rflags := fl }
    .pure (.step (x86AdvanceRip s1 4), [])
  | .ret =>
    let sp := x86ReadGpr s 4
    if !Nat.beq (Nat.mod sp 8) 0 then
      .pure (.fault .unaligned, [.memAddr sp])
    else
      .call (.readMem sp 8 .plain) fun retAddr =>
        let s1 := { x86WriteGpr s 4 (word64 (sp + 8)) with rip := word64 retAddr }
        .pure (.step s1, [.memAddr sp, .branchPc (word64 retAddr)])
  | .jmpRel8 disp8 =>
    let nextRip := word64 (s.rip + 2 + signExt8To64 disp8)
    .pure (.step { s with rip := nextRip }, [.branchPc nextRip])
  | .jzRel8 disp8 =>
    let nextRip :=
      if s.rflags.zf then word64 (s.rip + 2 + signExt8To64 disp8)
      else word64 (s.rip + 2)
    .pure (.step { s with rip := nextRip }, [.branchPc nextRip])
  | .mfence =>
    .call (.barrier .seqCst) fun () =>
      .pure (.step (x86AdvanceRip s 3), [])
  | .lfence =>
    .call (.barrier .acquire) fun () =>
      .pure (.step (x86AdvanceRip s 3), [])
  | .sfence =>
    .call (.barrier .release) fun () =>
      .pure (.step (x86AdvanceRip s 3), [])
  | .lockXadd64 baseReg valReg =>
    let addr := x86ReadGpr s baseReg
    if !Nat.beq (Nat.mod addr 8) 0 then
      .pure (.fault .unaligned, [.memAddr addr])
    else
      let delta := x86ReadGpr s valReg
      .call (.atomicRmw addr 8 (.add delta) .seqCst) fun p =>
        let old64 := word64 p.1
        let fl := x86AddFlags mod2_64 signBit64 old64 delta
        let s1 := { x86WriteGpr s valReg old64 with rflags := fl }
        .pure (.step (x86AdvanceRip s1 5), [.memAddr addr])
  | .lockCmpxchg64 baseReg srcReg =>
    let addr := x86ReadGpr s baseReg
    if !Nat.beq (Nat.mod addr 8) 0 then
      .pure (.fault .unaligned, [.memAddr addr])
    else
      let acc := x86ReadGpr s 0
      let desired := x86ReadGpr s srcReg
      .call (.atomicRmw addr 8 (.cas acc desired true) .seqCst) fun p =>
        let old64 := word64 p.1
        let fl := x86SubFlags mod2_64 signBit64 acc old64
        let sBase := if Nat.beq old64 acc then s else x86WriteGpr s 0 old64
        let s1 := { sBase with rflags := fl }
        .pure (.step (x86AdvanceRip s1 5), [.memAddr addr])
  | .xchgMem64 baseReg reg =>
    let addr := x86ReadGpr s baseReg
    if !Nat.beq (Nat.mod addr 8) 0 then
      .pure (.fault .unaligned, [.memAddr addr])
    else
      let newVal := x86ReadGpr s reg
      .call (.atomicRmw addr 8 (.xchg newVal) .seqCst) fun p =>
        let s1 := x86WriteGpr s reg (word64 p.1)
        .pure (.step (x86AdvanceRip s1 3), [.memAddr addr])
  | .paddd dst src =>
    let v := Simd128.add4x32 (s.xmms dst) (s.xmms src)
    .pure (.step (x86AdvanceRip (x86WriteXmm s dst v) 4), [])
  | .psubd dst src =>
    let v := Simd128.sub4x32 (s.xmms dst) (s.xmms src)
    .pure (.step (x86AdvanceRip (x86WriteXmm s dst v) 4), [])
  | .pxor dst src =>
    let v := Simd128.xor4x32 (s.xmms dst) (s.xmms src)
    .pure (.step (x86AdvanceRip (x86WriteXmm s dst v) 4), [])

/-- Direct flat interpreter for `LOCK XADD` proving zero-gap equivalence to
`evalX86Tree`. -/
@[expose] def evalX86LockXaddFlat (H : MemHandler MemState) (m : MemState)
    (s : X86Regs) (baseReg valReg : Nat) :
    (StepOutcome X86Regs × List LeakObs) × MemState × List AccessEvent :=
  let addr := x86ReadGpr s baseReg
  if !Nat.beq (Nat.mod addr 8) 0 then
    ((.fault .unaligned, [.memAddr addr]), m, [])
  else
    let delta := x86ReadGpr s valReg
    let r1 := H.handle m (.atomicRmw addr 8 (.add delta) .seqCst)
    let old64 := word64 r1.1.1
    let fl := x86AddFlags mod2_64 signBit64 old64 delta
    let s1 := { x86WriteGpr s valReg old64 with rflags := fl }
    ((.step (x86AdvanceRip s1 5), [.memAddr addr]),
     r1.2,
     [.atomicRmw addr 8 r1.1.1 r1.1.2 .seqCst])

theorem evalX86LockXaddFlat_eq_runEffectTree (H : MemHandler MemState)
    (m : MemState) (s : X86Regs) (baseReg valReg : Nat) (c : Bool) :
    evalX86LockXaddFlat H m s baseReg valReg =
      runEffectTree H m (evalX86Tree s (.lockXadd64 baseReg valReg) c) := by
  dsimp only [evalX86LockXaddFlat, evalX86Tree]
  cases (!Nat.beq (Nat.mod (x86ReadGpr s baseReg) 8) 0) <;> rfl

/-- Direct flat interpreter for `LOCK CMPXCHG` proving zero-gap equivalence to
`evalX86Tree`. -/
@[expose] def evalX86LockCmpxchgFlat (H : MemHandler MemState) (m : MemState)
    (s : X86Regs) (baseReg srcReg : Nat) :
    (StepOutcome X86Regs × List LeakObs) × MemState × List AccessEvent :=
  let addr := x86ReadGpr s baseReg
  if !Nat.beq (Nat.mod addr 8) 0 then
    ((.fault .unaligned, [.memAddr addr]), m, [])
  else
    let acc := x86ReadGpr s 0
    let desired := x86ReadGpr s srcReg
    let r1 := H.handle m (.atomicRmw addr 8 (.cas acc desired true) .seqCst)
    let old64 := word64 r1.1.1
    let fl := x86SubFlags mod2_64 signBit64 acc old64
    let sBase := if Nat.beq old64 acc then s else x86WriteGpr s 0 old64
    let s1 := { sBase with rflags := fl }
    ((.step (x86AdvanceRip s1 5), [.memAddr addr]),
     r1.2,
     [.atomicRmw addr 8 r1.1.1 r1.1.2 .seqCst])

theorem evalX86LockCmpxchgFlat_eq_runEffectTree (H : MemHandler MemState)
    (m : MemState) (s : X86Regs) (baseReg srcReg : Nat) (c : Bool) :
    evalX86LockCmpxchgFlat H m s baseReg srcReg =
      runEffectTree H m (evalX86Tree s (.lockCmpxchg64 baseReg srcReg) c) := by
  dsimp only [evalX86LockCmpxchgFlat, evalX86Tree]
  cases (!Nat.beq (Nat.mod (x86ReadGpr s baseReg) 8) 0) <;> rfl

/-- Instantiated `IsaSpec` for x86-64 (`Choice := Bool` supplies demonic
undefined `AF` for `XOR`). -/
@[expose] def x86_64IsaSpec : IsaSpec X86Regs MemState X86Insn Bool where
  decodeTotal := decodeX86
  opDescOf := x86OpDescOf
  validChoice _ _ _ := True
  choiceNonEmpty _ _ := ⟨false, True.intro⟩
  evalTree := evalX86Tree
  memHandler := seqMemHandler

end Anneal.IsaCore.X86_64

end
