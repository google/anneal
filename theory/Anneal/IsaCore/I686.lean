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
public import Anneal.IsaCore.X86_64

public section

/-!
# License-Clean 32-Bit x86 (`i686` `+x87,+sse2`) ISA Specification
# (`Anneal.IsaCore.I686`)

Pass-1-pure (`prelude` + locked `Init.*` + `Anneal.InitLemmas`, zero `sorryAx`,
zero `._unsafe_rec`, zero `_sparseCasesOn`, axioms `⊆ {propext}`) clean-room
32-bit `i686` (`+x87,+sse2`) architectural slice over `Anneal.IsaCore.Core`:

1. **`i686` Non-Natural ABI Layout Contract (`I686ScalarKind`, `i686TypeSize`,
   `i686TypeAlign`):** Explicitly captures `i686` System V 4-byte alignment for
   64-bit scalars (`u64`/`i64`/`f64`) versus 16-byte alignment for 128-bit SSE2
   vectors (`m128`).
2. **Stratified `I686Insn` (`14` constructors across 4 families):** Covers
   32-bit GPR ALU (`nop`, `addReg32`, `subReg32`, `xorReg32`, `movReg32`,
   `addImm8_32`), control flow (`ret`), 32/64-bit atomics & barriers
   (`mfence`, `lockXadd32`, `lockCmpxchg32`, `lockCmpxchg8b` operating on
   `EDX:EAX` / `ECX:EBX` pairs), and SSE2 SIMD128 (`paddd`, `psubd`, `pxor`).
3. **Exact 32-Bit x86 Byte Decoder & Prefix Uniqueness (`decodeI686`,
   `decodeI686_prefixUnique`):** Decodes real `i686` byte encodings via
   `lenCascade5` and proves `PrefixUniqueDecode` in one step.
4. **Effect-Tree & Flat-Step Equivalence (`evalI686Tree`, `i686IsaSpec`,
   `i686_descCoherent`, `evalI686Cmpxchg8bFlat_eq_runEffectTree`):** Proves
   zero-gap equivalence between `EffectTree` memory traces and flat sequential
   execution for 64-bit `LOCK CMPXCHG8B`.
-/

namespace Anneal.IsaCore.I686

open Anneal.InitLemmas Anneal.IsaCore Anneal.IsaCore.X86_64

/-! ## 1. `i686` Non-Natural ABI Layout Contract and Register State -/

/-- Scalar/vector ABI alignment classes for 32-bit `i686` (`+x87,+sse2`). -/
inductive I686ScalarKind where
  | u8
  | u16
  | u32
  | u64
  | f64
  | m128

@[expose] def i686TypeSize : I686ScalarKind → Nat
  | .u8 => 1
  | .u16 => 2
  | .u32 => 4
  | .u64 => 8
  | .f64 => 8
  | .m128 => 16

/-- ABI alignment on 32-bit `i686` System V (`u64` and `f64` are 4-byte
aligned, not 8-byte aligned; `m128` is 16-byte aligned). -/
@[expose] def i686TypeAlign : I686ScalarKind → Nat
  | .u8 => 1
  | .u16 => 2
  | .u32 => 4
  | .u64 => 4
  | .f64 => 4
  | .m128 => 16

/-- 32-bit `i686` register file (`eax=0, ecx=1, edx=2, ebx=3`,
`esp=4, ebp=5, esi=6, edi=7`, `xmm0..xmm7`, 32-bit `eip`, and 6-bit `eflags`).
-/
structure I686Regs where
  gprs : Nat → Nat
  xmms : Nat → Simd128
  eip : Nat
  eflags : RFlags

@[expose] def i686ReadGpr (s : I686Regs) (r : Nat) : Nat :=
  word32 (s.gprs r)

@[expose] def i686WriteGpr (s : I686Regs) (r v : Nat) : I686Regs :=
  { s with
    gprs := fun r' =>
      match Nat.beq r' r with
      | true => word32 v
      | false => s.gprs r' }

@[expose] def i686WriteXmm (s : I686Regs) (r : Nat) (v : Simd128) : I686Regs :=
  { s with
    xmms := fun r' =>
      match Nat.beq r' r with
      | true => v
      | false => s.xmms r' }

@[expose] def i686AdvanceEip (s : I686Regs) (n : Nat) : I686Regs :=
  { s with eip := word32 (s.eip + n) }

@[expose] def i686SetZf (s : I686Regs) (zfVal : Bool) : I686Regs :=
  { s with eflags := { s.eflags with zf := zfVal } }

/-! ## 2. Stratified `I686Insn` AST and Flat `OpDesc` Table -/

/-- Stratified 32-bit `i686` (`+sse2`) instruction slice (`14` constructors
across 4 families, zero `_sparseCasesOn`). -/
inductive I686Insn where
  | nop
  | addReg32 (dst src : Nat)
  | subReg32 (dst src : Nat)
  | xorReg32 (dst src : Nat)
  | movReg32 (dst src : Nat)
  | addImm8_32 (dst imm8 : Nat)
  | ret
  | mfence
  | lockXadd32 (baseReg valReg : Nat)
  | lockCmpxchg32 (baseReg srcReg : Nat)
  | lockCmpxchg8b (baseReg : Nat)
  | paddd (dst src : Nat)
  | psubd (dst src : Nat)
  | pxor (dst src : Nat)

@[expose] def i686FamilyOf : I686Insn → FamilyId
  | .nop => .baseAlu
  | .addReg32 _ _ => .baseAlu
  | .subReg32 _ _ => .baseAlu
  | .xorReg32 _ _ => .baseAlu
  | .movReg32 _ _ => .baseAlu
  | .addImm8_32 _ _ => .baseAlu
  | .ret => .controlFlow
  | .mfence => .atomics
  | .lockXadd32 _ _ => .atomics
  | .lockCmpxchg32 _ _ => .atomics
  | .lockCmpxchg8b _ => .atomics
  | .paddd _ _ => .simd128
  | .psubd _ _ => .simd128
  | .pxor _ _ => .simd128

@[expose] def i686OpDescOf : I686Insn → OpDesc
  | .nop =>
    { opcodeId := 1, family := .baseAlu, vspTier := .vsp0, ctSafe := true
    , hasUndefFlags := false, isBranch := false, isMem := false
    , isLockable := false }
  | .addReg32 _ _ =>
    { opcodeId := 2, family := .baseAlu, vspTier := .vsp0, ctSafe := true
    , hasUndefFlags := false, isBranch := false, isMem := false
    , isLockable := false }
  | .subReg32 _ _ =>
    { opcodeId := 3, family := .baseAlu, vspTier := .vsp0, ctSafe := true
    , hasUndefFlags := false, isBranch := false, isMem := false
    , isLockable := false }
  | .xorReg32 _ _ =>
    { opcodeId := 4, family := .baseAlu, vspTier := .vsp0, ctSafe := true
    , hasUndefFlags := true, isBranch := false, isMem := false
    , isLockable := false }
  | .movReg32 _ _ =>
    { opcodeId := 5, family := .baseAlu, vspTier := .vsp0, ctSafe := true
    , hasUndefFlags := false, isBranch := false, isMem := false
    , isLockable := false }
  | .addImm8_32 _ _ =>
    { opcodeId := 6, family := .baseAlu, vspTier := .vsp0, ctSafe := true
    , hasUndefFlags := false, isBranch := false, isMem := false
    , isLockable := false }
  | .ret =>
    { opcodeId := 7, family := .controlFlow, vspTier := .vsp0, ctSafe := true
    , hasUndefFlags := false, isBranch := true, isMem := true
    , isLockable := false }
  | .mfence =>
    { opcodeId := 8, family := .atomics, vspTier := .vsp1, ctSafe := true
    , hasUndefFlags := false, isBranch := false, isMem := true
    , isLockable := false }
  | .lockXadd32 _ _ =>
    { opcodeId := 9, family := .atomics, vspTier := .vsp1, ctSafe := true
    , hasUndefFlags := false, isBranch := false, isMem := true
    , isLockable := true }
  | .lockCmpxchg32 _ _ =>
    { opcodeId := 10, family := .atomics, vspTier := .vsp1, ctSafe := true
    , hasUndefFlags := false, isBranch := false, isMem := true
    , isLockable := true }
  | .lockCmpxchg8b _ =>
    { opcodeId := 11, family := .atomics, vspTier := .vsp1, ctSafe := true
    , hasUndefFlags := false, isBranch := false, isMem := true
    , isLockable := true }
  | .paddd _ _ =>
    { opcodeId := 12, family := .simd128, vspTier := .vsp0, ctSafe := true
    , hasUndefFlags := false, isBranch := false, isMem := false
    , isLockable := false }
  | .psubd _ _ =>
    { opcodeId := 13, family := .simd128, vspTier := .vsp0, ctSafe := true
    , hasUndefFlags := false, isBranch := false, isMem := false
    , isLockable := false }
  | .pxor _ _ =>
    { opcodeId := 14, family := .simd128, vspTier := .vsp0, ctSafe := true
    , hasUndefFlags := false, isBranch := false, isMem := false
    , isLockable := false }

theorem i686_descCoherent : DescCoherent i686FamilyOf i686OpDescOf := by
  intro i
  cases i <;> rfl

/-! ## 3. Exact 32-Bit Byte Decoder and `PrefixUniqueDecode` -/

/-- Decodes 32-bit ModRM `[base]` (`mod = 00`, excluding SIB `rm = 4` and
disp32 `rm = 5`). -/
@[expose] def decodeI686ModRmBase (modrm : Nat) : Option (Nat × Nat) :=
  if Nat.blt modrm 256 then
    let modBits := Nat.div modrm 64
    let regField := Nat.mod (Nat.div modrm 8) 8
    let rmField := Nat.mod modrm 8
    if Nat.beq modBits 0 && !Nat.beq rmField 4 && !Nat.beq rmField 5 then
      some (rmField, regField)
    else none
  else none

/-- Decodes 32-bit ModRM register-direct (`mod = 11`). -/
@[expose] def decodeI686ModRmRegReg (modrm : Nat) : Option (Nat × Nat) :=
  if Nat.blt modrm 256 then
    let modBits := Nat.div modrm 64
    let regField := Nat.mod (Nat.div modrm 8) 8
    let rmField := Nat.mod modrm 8
    if Nat.beq modBits 3 then some (rmField, regField)
    else none
  else none

@[expose] def decodeI686Len1 (b0 : Nat) : Option I686Insn :=
  if Nat.beq b0 0x90 then some .nop
  else if Nat.beq b0 0xC3 then some .ret
  else none

@[expose] def decodeI686Len2 (b0 b1 : Nat) : Option I686Insn :=
  if Nat.beq b0 0x01 then
    match decodeI686ModRmRegReg b1 with
    | none => none
    | some p => some (.addReg32 p.1 p.2)
  else if Nat.beq b0 0x29 then
    match decodeI686ModRmRegReg b1 with
    | none => none
    | some p => some (.subReg32 p.1 p.2)
  else if Nat.beq b0 0x31 then
    match decodeI686ModRmRegReg b1 with
    | none => none
    | some p => some (.xorReg32 p.1 p.2)
  else if Nat.beq b0 0x89 then
    match decodeI686ModRmRegReg b1 with
    | none => none
    | some p => some (.movReg32 p.1 p.2)
  else none

@[expose] def decodeI686Len3 (b0 b1 b2 : Nat) : Option I686Insn :=
  if Nat.beq b0 0x83 && Nat.blt b1 256 && Nat.blt b2 256 &&
     Nat.beq (Nat.div b1 64) 3 && Nat.beq (Nat.mod (Nat.div b1 8) 8) 0 then
    some (.addImm8_32 (Nat.mod b1 8) b2)
  else if Nat.beq b0 0x0F && Nat.beq b1 0xAE && Nat.beq b2 0xF0 then
    some .mfence
  else none

@[expose] def decodeI686Len4 (b0 b1 b2 b3 : Nat) : Option I686Insn :=
  if Nat.beq b0 0x66 && Nat.beq b1 0x0F && Nat.blt b3 256 &&
     Nat.beq (Nat.div b3 64) 3 then
    let dst := Nat.mod (Nat.div b3 8) 8
    let src := Nat.mod b3 8
    if Nat.beq b2 0xFE then some (.paddd dst src)
    else if Nat.beq b2 0xFA then some (.psubd dst src)
    else if Nat.beq b2 0xEF then some (.pxor dst src)
    else none
  else if Nat.beq b0 0xF0 && Nat.beq b1 0x0F then
    match decodeI686ModRmBase b3 with
    | none => none
    | some p =>
      if Nat.beq b2 0xC1 then some (.lockXadd32 p.1 p.2)
      else if Nat.beq b2 0xB1 then some (.lockCmpxchg32 p.1 p.2)
      else if Nat.beq b2 0xC7 && Nat.beq p.2 1 then some (.lockCmpxchg8b p.1)
      else none
  else none

/-- Exact total 32-bit `i686` byte decoder (`0` `_sparseCasesOn`, fails closed
on non-byte `Nat ≥ 256`, truncated inputs, or SIB/disp32 ModRM). -/
@[expose] def decodeI686 (xs : List Nat) : DecodeResult I686Insn :=
  lenCascade5 decodeI686Len1 decodeI686Len2 decodeI686Len3 decodeI686Len4
    (fun _ _ _ _ _ => none) xs

/-- **`i686` Prefix Uniqueness (`decodeI686_prefixUnique`):** Every successful
decode inspects strictly its first `len` bytes regardless of trailing bytes. -/
theorem decodeI686_prefixUnique : PrefixUniqueDecode decodeI686 :=
  prefixUnique_of_lenCascade5 decodeI686Len1 decodeI686Len2 decodeI686Len3
    decodeI686Len4 _

/-! ## 4. Effect-Tree Semantics, Flat Equivalence, and `IsaSpec` -/

/-- Effect-tree semantics for 32-bit `i686`: 32-bit ALU, `LOCK XADD`, and
`LOCK CMPXCHG` compute all six architectural `EFLAGS` (`XOR` takes demonic
`undefAf : Bool` for its undefined `AF`), atomic RMWs emit single `.atomicRmw`
effects (with Intel-SDM unconditional write-back on `CMPXCHG`/`CMPXCHG8B`
mismatch), and `LOCK CMPXCHG8B` operates atomically on `EDX:EAX` / `ECX:EBX`
updating only `ZF` per the Intel SDM. -/
@[expose] def evalI686Tree (s : I686Regs) (insn : I686Insn) (undefAf : Bool) :
    EffectTree (StepOutcome I686Regs × List LeakObs) :=
  match insn with
  | .nop => .pure (.step (i686AdvanceEip s 1), [])
  | .addReg32 dst src =>
    let a := i686ReadGpr s dst
    let b := i686ReadGpr s src
    let res := word32 (a + b)
    let fl := x86AddFlags mod2_32 signBit32 a b
    let s1 := { i686WriteGpr s dst res with eflags := fl }
    .pure (.step (i686AdvanceEip s1 2), [])
  | .subReg32 dst src =>
    let a := i686ReadGpr s dst
    let b := i686ReadGpr s src
    let res := wordSub mod2_32 a b
    let fl := x86SubFlags mod2_32 signBit32 a b
    let s1 := { i686WriteGpr s dst res with eflags := fl }
    .pure (.step (i686AdvanceEip s1 2), [])
  | .xorReg32 dst src =>
    let res := natBitXor 32 (i686ReadGpr s dst) (i686ReadGpr s src)
    let fl := x86XorFlags mod2_32 signBit32 res undefAf
    let s1 := { i686WriteGpr s dst res with eflags := fl }
    .pure (.step (i686AdvanceEip s1 2), [])
  | .movReg32 dst src =>
    .pure (.step (i686AdvanceEip (i686WriteGpr s dst (i686ReadGpr s src)) 2), [])
  | .addImm8_32 dst imm8 =>
    let a := i686ReadGpr s dst
    let b := signExt8To32 imm8
    let res := word32 (a + b)
    let fl := x86AddFlags mod2_32 signBit32 a b
    let s1 := { i686WriteGpr s dst res with eflags := fl }
    .pure (.step (i686AdvanceEip s1 3), [])
  | .ret =>
    let sp := i686ReadGpr s 4
    if !Nat.beq (Nat.mod sp 4) 0 then
      .pure (.fault .unaligned, [.memAddr sp])
    else
      .call (.readMem sp 4 .plain) fun retAddr =>
        let s1 := { i686WriteGpr s 4 (word32 (sp + 4)) with eip := word32 retAddr }
        .pure (.step s1, [.memAddr sp, .branchPc (word32 retAddr)])
  | .mfence =>
    .call (.barrier .seqCst) fun () =>
      .pure (.step (i686AdvanceEip s 3), [])
  | .lockXadd32 baseReg valReg =>
    let addr := i686ReadGpr s baseReg
    if !Nat.beq (Nat.mod addr 4) 0 then
      .pure (.fault .unaligned, [.memAddr addr])
    else
      let delta := i686ReadGpr s valReg
      .call (.atomicRmw addr 4 (.add delta) .seqCst) fun p =>
        let old32 := word32 p.1
        let fl := x86AddFlags mod2_32 signBit32 old32 delta
        let s1 := { i686WriteGpr s valReg old32 with eflags := fl }
        .pure (.step (i686AdvanceEip s1 4), [.memAddr addr])
  | .lockCmpxchg32 baseReg srcReg =>
    let addr := i686ReadGpr s baseReg
    if !Nat.beq (Nat.mod addr 4) 0 then
      .pure (.fault .unaligned, [.memAddr addr])
    else
      let acc := i686ReadGpr s 0
      let desired := i686ReadGpr s srcReg
      .call (.atomicRmw addr 4 (.cas acc desired true) .seqCst) fun p =>
        let old32 := word32 p.1
        let fl := x86SubFlags mod2_32 signBit32 acc old32
        let sBase := if Nat.beq old32 acc then s else i686WriteGpr s 0 old32
        let s1 := { sBase with eflags := fl }
        .pure (.step (i686AdvanceEip s1 4), [.memAddr addr])
  | .lockCmpxchg8b baseReg =>
    let addr := i686ReadGpr s baseReg
    if !Nat.beq (Nat.mod addr 8) 0 then
      .pure (.fault .unaligned, [.memAddr addr])
    else
      let expected := i686ReadGpr s 0 + mod2_32 * i686ReadGpr s 2
      let desired := i686ReadGpr s 3 + mod2_32 * i686ReadGpr s 1
      .call (.atomicRmw addr 8 (.cas expected desired true) .seqCst) fun p =>
        let old64 := word64 p.1
        if Nat.beq old64 expected then
          .pure (.step (i686AdvanceEip (i686SetZf s true) 4), [.memAddr addr])
        else
          let lo32 := word32 old64
          let hi32 := word32 (Nat.div old64 mod2_32)
          let s1 := i686SetZf (i686WriteGpr (i686WriteGpr s 0 lo32) 2 hi32) false
          .pure (.step (i686AdvanceEip s1 4), [.memAddr addr])
  | .paddd dst src =>
    let v := Simd128.add4x32 (s.xmms dst) (s.xmms src)
    .pure (.step (i686AdvanceEip (i686WriteXmm s dst v) 4), [])
  | .psubd dst src =>
    let v := Simd128.sub4x32 (s.xmms dst) (s.xmms src)
    .pure (.step (i686AdvanceEip (i686WriteXmm s dst v) 4), [])
  | .pxor dst src =>
    let v := Simd128.xor4x32 (s.xmms dst) (s.xmms src)
    .pure (.step (i686AdvanceEip (i686WriteXmm s dst v) 4), [])

/-- Direct flat interpreter for 64-bit `LOCK CMPXCHG8B` proving zero-gap
equivalence to `evalI686Tree`. -/
@[expose] def evalI686Cmpxchg8bFlat (H : MemHandler MemState) (m : MemState)
    (s : I686Regs) (baseReg : Nat) :
    (StepOutcome I686Regs × List LeakObs) × MemState × List AccessEvent :=
  let addr := i686ReadGpr s baseReg
  if !Nat.beq (Nat.mod addr 8) 0 then
    ((.fault .unaligned, [.memAddr addr]), m, [])
  else
    let expected := i686ReadGpr s 0 + mod2_32 * i686ReadGpr s 2
    let desired := i686ReadGpr s 3 + mod2_32 * i686ReadGpr s 1
    let r1 := H.handle m (.atomicRmw addr 8 (.cas expected desired true) .seqCst)
    let old64 := word64 r1.1.1
    let sOut :=
      if Nat.beq old64 expected then
        i686AdvanceEip (i686SetZf s true) 4
      else
        let lo32 := word32 old64
        let hi32 := word32 (Nat.div old64 mod2_32)
        let s1 := i686SetZf (i686WriteGpr (i686WriteGpr s 0 lo32) 2 hi32) false
        i686AdvanceEip s1 4
    ((.step sOut, [.memAddr addr]),
     r1.2,
     [.atomicRmw addr 8 r1.1.1 r1.1.2 .seqCst])

theorem evalI686Cmpxchg8bFlat_eq_runEffectTree (H : MemHandler MemState)
    (m : MemState) (s : I686Regs) (baseReg : Nat) (c : Bool) :
    evalI686Cmpxchg8bFlat H m s baseReg =
      runEffectTree H m (evalI686Tree s (.lockCmpxchg8b baseReg) c) := by
  dsimp only [evalI686Cmpxchg8bFlat, evalI686Tree]
  cases (!Nat.beq (Nat.mod (i686ReadGpr s baseReg) 8) 0) with
  | true => rfl
  | false =>
    rw [ite_bool_false, ite_bool_false]
    dsimp only [runEffectTree]
    cases Nat.beq
        (word64 (H.handle m (.atomicRmw (i686ReadGpr s baseReg) 8
          (.cas (i686ReadGpr s 0 + mod2_32 * i686ReadGpr s 2)
                (i686ReadGpr s 3 + mod2_32 * i686ReadGpr s 1) true)
          .seqCst)).1.1)
        (i686ReadGpr s 0 + mod2_32 * i686ReadGpr s 2) <;> rfl

/-- Instantiated `IsaSpec` for 32-bit `i686` (`+x87,+sse2`; `Choice := Bool`
supplies demonic undefined `AF` for `XOR`). -/
@[expose] def i686IsaSpec : IsaSpec I686Regs MemState I686Insn Bool where
  decodeTotal := decodeI686
  opDescOf := i686OpDescOf
  validChoice _ _ _ := True
  choiceNonEmpty _ _ := ⟨false, True.intro⟩
  evalTree := evalI686Tree
  memHandler := seqMemHandler

end Anneal.IsaCore.I686

end
