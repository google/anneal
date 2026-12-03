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
public import Init.Data.List.Basic
public import Init.Data.Option.Basic
public import Anneal.InitLemmas
public import Anneal.IsaCore

public section

/-!
# Cross-ISA Positive and Negative Controls (`Anneal.IsaCore.Canaries`)

Pass-1-pure (`prelude`, zero `sorryAx`, zero `._unsafe_rec`, zero
`_sparseCasesOn`, axioms `⊆ {propext}`) verification controls across all four
ISA specifications (`X86_64`, `AArch64`, `Riscv64`, `I686`):

1. **x86-64 Controls:** Real Intel-SDM byte decodes (`addq %rsi, %rdi`,
   `lock xaddq`, `lock cmpxchgq`, `xchgq`, `mfence`/`lfence`/`sfence`, SSE2
   `paddd`/`psubd`/`pxor`), full 6-flag `ADD`/`SUB`/`XOR` semantics (including
   demonic undefined `AF` on `XOR`), `LOCK XADD` and `LOCK CMPXCHG` match and
   mismatch execution with `.atomicRmw` events and write-back reservation
   tainting, `RFlags` backward dead-flag collapse plus non-vacuous
   `backwardMaskStep_sound` instantiation, and negative controls rejecting
   SIB/RIP-rel ModRM, truncated encodings, non-byte inputs, and unaligned
   atomic addresses.
2. **AArch64 Controls:** Real ARMv8.1-A (+LSE, +NEON) little-endian byte
   decodes (`add`, `ldr`, `ldaxr`, `stlxr`, `ldaddal`, `casal`, `dmb ish`,
   `isb`, `add v0.4s`, `eor v0.16b`), LL/SC reservation success,
   intervening-store tainting (with demonic failure/success choices),
   mismatched-address ERG/cache-line demonic choices, guaranteed failure when
   `reservation = .none`, `STLXR` `CONSTRAINED UNPREDICTABLE` register-overlap
   faults (`rs = rt`, `rs = rn`), LSE `LDADDAL`/`CASAL` execution, `XZR` vs.
   `SP` discipline, `NZCV` backward mask collapse, and unaligned atomic fault.
3. **RISC-V 64 Controls:** Real mixed 16/32-bit `RV64IMA`+`RVC` decodes
   (`addi`, `add`, `lr.d.aqrl`, `sc.d.aqrl`, `amoadd.d.aqrl`, `amoswap.d.aqrl`,
   `fence rw, rw`, `fence.i`, `c.addi`, `c.mv`, `c.add`, `c.jr`), fail-closed
   rejection of weak/no-op `FENCE` encodings (`fence 0,0`, `PAUSE`,
   `fence w,w`, `fence r,r`), `x0` hardwired-zero invariant, `LR.D`/`SC.D`
   success and demonic spurious failure with arbitrary non-zero failure codes,
   and invalid `LR.D` non-zero `rs2` rejection.
4. **`i686`, Mixed-Width Memory & Universal Transfer:** Real 32-bit `i686`
   (`+sse2`) decodes (`addl`, `lock xaddl`, `lock cmpxchg8b`, `paddd`),
   non-natural 4-byte `u64`/`f64` alignment vs. 16-byte `m128`, byte-addressed
   mixed-width aliasing between 4-byte `lockXadd32` and 8-byte `lockCmpxchg8b`,
   empty-interval `rangesOverlap` negative control, 64-bit `LOCK CMPXCHG8B`
   match/mismatch execution, plus universal safety (`silicon_safe_of_...`) and
   constant-time (`hw_leak_ni_of_...`) transfer instantiations.
-/

namespace Anneal.IsaCore.Canaries

open Anneal.InitLemmas Anneal.IsaCore
open Anneal.IsaCore.X86_64 Anneal.IsaCore.AArch64
open Anneal.IsaCore.Riscv64 Anneal.IsaCore.I686

/-! ## 1. x86-64 Controls and Non-Vacuous `backwardMaskStep_sound` -/

@[expose] def zeroRFlags : RFlags :=
  { cf := false, pf := false, af := false, zf := false, sf := false
  , of := false }

@[expose] def sampleMem (addr width val : Nat) : MemState :=
  { mem := writeLeBytes (fun _ => 0) addr width val
  , reservation := .none
  , mmio := fun _ => 0 }

@[expose] def isUnalignedFault {α : Type} : StepOutcome α → Bool
  | .fault .unaligned => true
  | .fault .ud => false
  | .fault .gp0 => false
  | .fault .constrainedUnpredictable => false
  | .fault .unsupported => false
  | .step _ => false
  | .trap _ => false
  | .halted _ => false

@[expose] def isConstrainedUnpredFault {α : Type} : StepOutcome α → Bool
  | .fault .constrainedUnpredictable => true
  | .fault .ud => false
  | .fault .gp0 => false
  | .fault .unaligned => false
  | .fault .unsupported => false
  | .step _ => false
  | .trap _ => false
  | .halted _ => false

@[expose] def checkStep {α : Type} (out : StepOutcome α) (p : α → Bool) :
    Bool :=
  match out with
  | .step a => p a
  | .trap _ => false
  | .halted _ => false
  | .fault _ => false

@[expose] def ordBeq : MemOrd → MemOrd → Bool
  | .plain, .plain => true
  | .acquire, .acquire => true
  | .release, .release => true
  | .acqRel, .acqRel => true
  | .seqCst, .seqCst => true
  | .plain, .acquire => false
  | .plain, .release => false
  | .plain, .acqRel => false
  | .plain, .seqCst => false
  | .acquire, .plain => false
  | .acquire, .release => false
  | .acquire, .acqRel => false
  | .acquire, .seqCst => false
  | .release, .plain => false
  | .release, .acquire => false
  | .release, .acqRel => false
  | .release, .seqCst => false
  | .acqRel, .plain => false
  | .acqRel, .acquire => false
  | .acqRel, .release => false
  | .acqRel, .seqCst => false
  | .seqCst, .plain => false
  | .seqCst, .acquire => false
  | .seqCst, .release => false
  | .seqCst, .acqRel => false

@[expose] def isSingleAtomicRmw (addr width oldV newV : Nat) (ord : MemOrd) :
    List AccessEvent → Bool
  | [.atomicRmw a w o n r] =>
    Nat.beq a addr && Nat.beq w width && Nat.beq o oldV && Nat.beq n newV &&
    ordBeq r ord
  | [] => false
  | .readMem _ _ _ _ :: _ => false
  | .writeMem _ _ _ _ :: _ => false
  | .lrRead _ _ _ _ :: _ => false
  | .scWrite _ _ _ _ _ :: _ => false
  | .atomicRmw _ _ _ _ _ :: _ :: _ => false
  | .ifetch _ _ :: _ => false
  | .barrier _ :: _ => false
  | .tlbOp _ _ :: _ => false
  | .cacheOp _ :: _ => false
  | .xret _ :: _ => false
  | .mmioRead _ _ _ :: _ => false

@[expose] def isSingleReadMem (addr width val : Nat) (ord : MemOrd) :
    List AccessEvent → Bool
  | [.readMem a w v r] =>
    Nat.beq a addr && Nat.beq w width && Nat.beq v val && ordBeq r ord
  | [] => false
  | .readMem _ _ _ _ :: _ :: _ => false
  | .writeMem _ _ _ _ :: _ => false
  | .lrRead _ _ _ _ :: _ => false
  | .scWrite _ _ _ _ _ :: _ => false
  | .atomicRmw _ _ _ _ _ :: _ => false
  | .ifetch _ _ :: _ => false
  | .barrier _ :: _ => false
  | .tlbOp _ _ :: _ => false
  | .cacheOp _ :: _ => false
  | .xret _ :: _ => false
  | .mmioRead _ _ _ :: _ => false

theorem canary_x86_decode_and_exec :
    -- Real llvm-mc-verified x86-64 encodings
    decodeX86 [0x90] = .ok .nop 1 ∧
    decodeX86 [0xC3] = .ok .ret 1 ∧
    decodeX86 [0x48, 0x01, 0xF7] = .ok (.addReg64 7 6) 3 ∧
    decodeX86 [0x48, 0x83, 0xC7, 0x07] = .ok (.addImm8_64 7 7) 4 ∧
    decodeX86 [0x0F, 0xAE, 0xF0] = .ok .mfence 3 ∧
    decodeX86 [0x0F, 0xAE, 0xE8] = .ok .lfence 3 ∧
    decodeX86 [0x0F, 0xAE, 0xF8] = .ok .sfence 3 ∧
    decodeX86 [0xF0, 0x48, 0x0F, 0xC1, 0x37] = .ok (.lockXadd64 7 6) 5 ∧
    decodeX86 [0xF0, 0x48, 0x0F, 0xB1, 0x37] = .ok (.lockCmpxchg64 7 6) 5 ∧
    decodeX86 [0x48, 0x87, 0x37] = .ok (.xchgMem64 7 6) 3 ∧
    decodeX86 [0x66, 0x0F, 0xFE, 0xC1] = .ok (.paddd 0 1) 4 ∧
    decodeX86 [0x66, 0x0F, 0xEF, 0xC1] = .ok (.pxor 0 1) 4 ∧
    decodeX86 [0x66, 0x0F, 0xFA, 0xC1] = .ok (.psubd 0 1) 4 ∧
    -- Negative controls: SIB rm=4, RIP-rel rm=5, truncated, non-byte >= 256
    decodeX86 [0xF0, 0x48, 0x0F, 0xC1, 0x34] = .fault .ud ∧
    decodeX86 [0xF0, 0x48, 0x0F, 0xC1, 0x35] = .fault .ud ∧
    decodeX86 [0xF0, 0x48, 0x0F, 0xC1] = .fault .ud ∧
    decodeX86 [256] = .fault .ud ∧
    -- RFlags backward dead-flag collapse rejects live undef flag, accepts clean
    backwardMaskStep rflagsMaskAlgebra
      { readMask := RFlagsMask.empty
      , definedMask := RFlagsMask.zfOnly
      , undefMask := { RFlagsMask.empty with cf := true } }
      RFlagsMask.zfOnly = some RFlagsMask.empty ∧
    backwardMaskStep rflagsMaskAlgebra
      { readMask := RFlagsMask.empty
      , definedMask := RFlagsMask.zfOnly
      , undefMask := { RFlagsMask.empty with cf := true } }
      RFlagsMask.allArith = none := by
  refine
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
     rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Non-vacuous instantiation of `backwardMaskStep_sound` over
`rflagsMaskAlgebra` for `XOR` (which writes `CF/PF/ZF/SF/OF` and leaves `AF`
demonic): for non-empty `liveOut = {cf, pf, zf, sf, of}`, two `XOR` steps with
different demonic `AF` choices still agree on `liveOut`. -/
theorem canary_backwardMaskStep_sound_nonvacuous
    (f1 f2 : RFlags) (af1 af2 : Bool) :
    let liveOut : RFlagsMask :=
      { cf := true, pf := true, af := false, zf := true, sf := true
      , of := true }
    rflagsMaskAlgebra.agree liveOut
      (x86XorFlags mod2_64 signBit64 0 af1)
      (x86XorFlags mod2_64 signBit64 0 af2) := by
  let liveOut : RFlagsMask :=
    { cf := true, pf := true, af := false, zf := true, sf := true
    , of := true }
  let xorEff : MaskEffect RFlagsMask :=
    { readMask := RFlagsMask.empty
    , definedMask := liveOut
    , undefMask := { RFlagsMask.empty with af := true } }
  let xorRel : RFlags → RFlags → Prop :=
    fun _ f' => ∃ u : Bool, f' = x86XorFlags mod2_64 signBit64 0 u
  have hStep :
      backwardMaskStep rflagsMaskAlgebra xorEff liveOut =
        some RFlagsMask.empty := rfl
  have hOk :
      ∀ a b a' b',
        rflagsMaskAlgebra.disjoint liveOut xorEff.undefMask = true →
        rflagsMaskAlgebra.agree xorEff.readMask a b →
        rflagsMaskAlgebra.agree
          (rflagsMaskAlgebra.andNot liveOut
            (rflagsMaskAlgebra.union xorEff.definedMask xorEff.undefMask))
          a b →
        xorRel a a' →
        xorRel b b' →
        rflagsMaskAlgebra.agree liveOut a' b' := by
    intro _ _ a' b' _ _ _ hA hB
    cases hA with
    | intro _ h1 =>
      cases hB with
      | intro _ h2 =>
        rw [h1, h2]
        exact
          ⟨fun _ => rfl, fun _ => rfl, (fun h => nomatch h),
           fun _ => rfl, fun _ => rfl, fun _ => rfl⟩
  exact backwardMaskStep_sound rflagsMaskAlgebra xorEff xorRel
    RFlagsMask.empty liveOut hStep hOk f1 f2
    (x86XorFlags mod2_64 signBit64 0 af1)
    (x86XorFlags mod2_64 signBit64 0 af2)
    (rflagsMaskAlgebra.agree_empty f1 f2)
    ⟨af1, rfl⟩ ⟨af2, rfl⟩

theorem canary_x86_atomic_flags_and_simd :
    let regs0 : X86Regs :=
      { gprs := fun r =>
          if Nat.beq r 7 then 0x1000
          else if Nat.beq r 6 then 5
          else if Nat.beq r 0 then 10
          else 0
      , xmms := fun r =>
          if Nat.beq r 0 then { w0 := 10, w1 := 20, w2 := 30, w3 := 40 }
          else if Nat.beq r 1 then { w0 := 1, w1 := 2, w2 := 3, w3 := 4 }
          else Simd128.zero
      , rip := 0x4000
      , rflags := zeroRFlags }
    let m0 := sampleMem 0x1000 8 10
    -- LOCK XADD [rdi], rsi: old=10 -> rsi, 10+5=15 -> mem[0x1000], atomicRmw
    (let res := evalStep x86_64IsaSpec (regs0, m0) (.lockXadd64 7 6) false
     isSingleAtomicRmw 0x1000 8 10 15 .seqCst res.2.1 &&
     checkStep res.1 fun p =>
       Nat.beq (x86ReadGpr p.1 6) 10 &&
       Nat.beq (readLeBytes p.2.mem 0x1000 8) 15 &&
       Nat.beq p.1.rip 0x4005 &&
       !p.1.rflags.zf && p.1.rflags.pf && !p.1.rflags.cf) = true ∧
    -- LOCK CMPXCHG match: rax=10 == mem[0x1000] -> writes 5, ZF=true, PF=true
    (let res := evalStep x86_64IsaSpec (regs0, m0) (.lockCmpxchg64 7 6) false
     isSingleAtomicRmw 0x1000 8 10 5 .seqCst res.2.1 &&
     checkStep res.1 fun p =>
       Nat.beq (readLeBytes p.2.mem 0x1000 8) 5 &&
       p.1.rflags.zf && p.1.rflags.pf && !p.1.rflags.cf) = true ∧
    -- LOCK CMPXCHG mismatch: rax=3 < 10 -> loads 10, CF=true, ZF=false,
    -- Intel-SDM unconditional write-back taints overlapping reservation
    (let regsMiss := x86WriteGpr regs0 0 3
     let mRes := { m0 with reservation := .active 0x1000 8 }
     let res := evalStep x86_64IsaSpec (regsMiss, mRes)
       (.lockCmpxchg64 7 6) false
     isSingleAtomicRmw 0x1000 8 10 10 .seqCst res.2.1 &&
     checkStep res.1 fun p =>
       Nat.beq (x86ReadGpr p.1 0) 10 &&
       Nat.beq (readLeBytes p.2.mem 0x1000 8) 10 &&
       !p.1.rflags.zf && p.1.rflags.cf && p.1.rflags.sf &&
       (match p.2.reservation with
        | .tainted a w => Nat.beq a 0x1000 && Nat.beq w 8
        | .none => false
        | .active _ _ => false)) = true ∧
    -- XOR clears CF/OF, computes ZF/PF/SF, propagates demonic undef AF choice
    (let rF := evalStep x86_64IsaSpec (regs0, m0) (.xorReg64 6 6) false
     let rT := evalStep x86_64IsaSpec (regs0, m0) (.xorReg64 6 6) true
     checkStep rF.1 (fun pF =>
       pF.1.rflags.zf && pF.1.rflags.pf && !pF.1.rflags.cf &&
       !pF.1.rflags.of && !pF.1.rflags.af) &&
     checkStep rT.1 (fun pT => pT.1.rflags.af) &&
     (x86OpDescOf (.xorReg64 6 6)).hasUndefFlags) = true ∧
    -- SSE2 PADDD xmm0, xmm1: 4x32 lane sum [11, 22, 33, 44]
    (checkStep (evalStep x86_64IsaSpec (regs0, m0) (.paddd 0 1) false).1
      fun p =>
        let v := p.1.xmms 0
        Nat.beq v.w0 11 && Nat.beq v.w1 22 &&
        Nat.beq v.w2 33 && Nat.beq v.w3 44) = true ∧
    -- Negative: unaligned atomic address faults with .unaligned
    (let regsBad := x86WriteGpr regs0 7 0x1004
     isUnalignedFault
       (evalStep x86_64IsaSpec (regsBad, m0) (.lockXadd64 7 6) false).1) = true :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

/-! ## 2. AArch64 Controls -/

@[expose] def zeroNzcv : NzcvFlags :=
  { n := false, z := false, c := false, v := false }

theorem canary_a64_decode_llsc_lse_and_negatives :
    -- Real llvm-mc-verified AArch64 (+lse, +neon) little-endian bytes
    decodeA64 [0x1F, 0x20, 0x03, 0xD5] = .ok .nop 4 ∧
    decodeA64 [0xC0, 0x03, 0x5F, 0xD6] = .ok (.ret 30) 4 ∧
    decodeA64 [0x20, 0x00, 0x02, 0x8B] = .ok (.addReg 0 1 2) 4 ∧
    decodeA64 [0x20, 0x1C, 0x00, 0x91] = .ok (.addImm12 0 1 7) 4 ∧
    decodeA64 [0x20, 0x00, 0x40, 0xF9] = .ok (.ldr64 0 1 0) 4 ∧
    decodeA64 [0x20, 0xFC, 0x5F, 0xC8] = .ok (.ldaxr64 0 1) 4 ∧
    decodeA64 [0x20, 0xFC, 0x02, 0xC8] = .ok (.stlxr64 2 0 1) 4 ∧
    decodeA64 [0x20, 0x00, 0xE2, 0xF8] = .ok (.ldaddal64 2 0 1) 4 ∧
    decodeA64 [0x20, 0xFC, 0xE2, 0xC8] = .ok (.casal64 2 0 1) 4 ∧
    decodeA64 [0xBF, 0x3B, 0x03, 0xD5] = .ok .dmbIsh 4 ∧
    decodeA64 [0x9F, 0x3B, 0x03, 0xD5] = .ok .dsbIsh 4 ∧
    decodeA64 [0xDF, 0x3F, 0x03, 0xD5] = .ok .isb 4 ∧
    decodeA64 [0x20, 0x84, 0xA2, 0x4E] = .ok (.addV4s 0 1 2) 4 ∧
    decodeA64 [0x20, 0x1C, 0x22, 0x6E] = .ok (.eorV16b 0 1 2) 4 ∧
    -- Negative: truncated 3-byte word and unknown word rejected
    decodeA64 [0x1F, 0x20, 0x03] = .fault .ud ∧
    decodeA64 [0x00, 0x00, 0x00, 0x00] = .fault .ud ∧
    -- NZCV backward mask collapse accepts clean, rejects live undef
    backwardMaskStep nzcvMaskAlgebra
      { readMask := NzcvMask.empty
      , definedMask := NzcvMask.all
      , undefMask := NzcvMask.empty }
      NzcvMask.all = some NzcvMask.empty ∧
    backwardMaskStep nzcvMaskAlgebra
      { readMask := NzcvMask.empty
      , definedMask := NzcvMask.empty
      , undefMask := { NzcvMask.empty with v := true } }
      NzcvMask.all = none ∧
    -- LL/SC reservation match succeeds (status=0), intervening store taints
    -- reservation (.tainted) allowing both demonic failure (status=1) and
    -- success (status=0), mismatched-address STLXR in same ERG allows both
    -- demonic outcomes, and STLXR with reservation = .none deterministically
    -- fails (status=1) even when spuriousFail = false
    (let regs0 : A64Regs :=
      { gprs := fun r =>
          if Nat.beq r 1 then 0x2000
          else if Nat.beq r 5 then 0x2008
          else if Nat.beq r 0 then 99
          else if Nat.beq r 2 then 7
          else 0
      , sp := 0x8000
      , vregs := fun _ => Simd128.zero
      , pc := 0x1000
      , nzcv := zeroNzcv }
     let m0 := sampleMem 0x2000 8 42
     checkStep (evalStep aarch64IsaSpec (regs0, m0) (.stlxr64 4 0 1) false).1
       (fun pNoRes =>
         Nat.beq (a64ReadGprOrZr pNoRes.1 4) 1 &&
         Nat.beq (readLeBytes pNoRes.2.mem 0x2000 8) 42) &&
     checkStep (evalStep aarch64IsaSpec (regs0, m0) (.ldaxr64 3 1) false).1
       fun p1 =>
         checkStep (evalStep aarch64IsaSpec p1 (.stlxr64 4 0 1) false).1
           (fun p2 =>
             Nat.beq (a64ReadGprOrZr p1.1 3) 42 &&
             Nat.beq (a64ReadGprOrZr p2.1 4) 0 &&
             Nat.beq (readLeBytes p2.2.mem 0x2000 8) 99) &&
         checkStep (evalStep aarch64IsaSpec p1 (.stlxr64 4 0 1) true).1
           (fun pSpur =>
             Nat.beq (a64ReadGprOrZr pSpur.1 4) 1 &&
             Nat.beq (readLeBytes pSpur.2.mem 0x2000 8) 42) &&
         checkStep (evalStep aarch64IsaSpec p1 (.stlxr64 4 0 5) true).1
           (fun pMisFail =>
             Nat.beq (a64ReadGprOrZr pMisFail.1 4) 1 &&
             Nat.beq (readLeBytes pMisFail.2.mem 0x2008 8) 0) &&
         checkStep (evalStep aarch64IsaSpec p1 (.stlxr64 4 0 5) false).1
           (fun pMisSucc =>
             Nat.beq (a64ReadGprOrZr pMisSucc.1 4) 0 &&
             Nat.beq (readLeBytes pMisSucc.2.mem 0x2008 8) 99) &&
         checkStep (evalStep aarch64IsaSpec p1 .isb false).1
           (fun pIsb =>
             match pIsb.2.reservation with
             | .tainted a w => Nat.beq a 0x2000 && Nat.beq w 8
             | .none => false
             | .active _ _ => false) &&
         checkStep (evalStep aarch64IsaSpec p1 (.str64 2 1 0) false).1
           (fun pI =>
             (match pI.2.reservation with
              | .tainted a w => Nat.beq a 0x2000 && Nat.beq w 8
              | .none => false
              | .active _ _ => false) &&
             checkStep (evalStep aarch64IsaSpec pI (.stlxr64 4 0 1) true).1
               (fun pFail =>
                 Nat.beq (a64ReadGprOrZr pFail.1 4) 1 &&
                 Nat.beq (readLeBytes pFail.2.mem 0x2000 8) 7) &&
             checkStep (evalStep aarch64IsaSpec pI (.stlxr64 4 0 1) false).1
               fun pSucc =>
                 Nat.beq (a64ReadGprOrZr pSucc.1 4) 0 &&
                 Nat.beq (readLeBytes pSucc.2.mem 0x2000 8) 99)) = true ∧
    -- LSE LDADDAL and CASAL execution (atomicRmw) + unaligned fault +
    -- STLXR CONSTRAINED UNPREDICTABLE (rs = rt, rs = rn)
    (let regsLse : A64Regs :=
      { gprs := fun r =>
          if Nat.beq r 1 then 0x2000
          else if Nat.beq r 2 then 10
          else if Nat.beq r 3 then 42
          else if Nat.beq r 4 then 77
          else 0
      , sp := 0x8000
      , vregs := fun _ => Simd128.zero
      , pc := 0x1000
      , nzcv := zeroNzcv }
     let m0 := sampleMem 0x2000 8 42
     let rAdd := evalStep aarch64IsaSpec (regsLse, m0) (.ldaddal64 2 5 1) false
     let rAddXzr := evalStep aarch64IsaSpec (regsLse, m0) (.ldaddal64 2 31 1) false
     let rCas := evalStep aarch64IsaSpec (regsLse, m0) (.casal64 3 4 1) false
     let rCasMiss := evalStep aarch64IsaSpec (regsLse, m0) (.casal64 2 4 1) false
     let regsUnal := a64WriteGprOrZr regsLse 1 0x2004
     let rUnal := evalStep aarch64IsaSpec (regsUnal, m0) (.ldaddal64 2 5 1) false
     let regsSpBad := { regsLse with sp := 0x8008 }
     let rSpUnal := evalStep aarch64IsaSpec (regsSpBad, m0) (.ldr64 0 31 1) false
     let rCu1 := evalStep aarch64IsaSpec (regsLse, m0) (.stlxr64 0 0 1) false
     let rCu2 := evalStep aarch64IsaSpec (regsLse, m0) (.stlxr64 1 0 1) false
     let rCu31 := evalStep aarch64IsaSpec (regsLse, m0) (.stlxr64 31 31 1) false
     let rOk31Sp := evalStep aarch64IsaSpec (regsLse, m0) (.stlxr64 31 0 31) false
     isSingleAtomicRmw 0x2000 8 42 52 .acqRel rAdd.2.1 &&
     isSingleAtomicRmw 0x2000 8 42 52 .release rAddXzr.2.1 &&
     checkStep rAdd.1 (fun p =>
       Nat.beq (a64ReadGprOrZr p.1 5) 42 &&
       Nat.beq (readLeBytes p.2.mem 0x2000 8) 52) &&
     isSingleAtomicRmw 0x2000 8 42 77 .acqRel rCas.2.1 &&
     checkStep rCas.1 (fun p =>
       Nat.beq (a64ReadGprOrZr p.1 3) 42 &&
       Nat.beq (readLeBytes p.2.mem 0x2000 8) 77) &&
     -- Failed CASAL emits read-only .readMem .acquire event (no store-release)
     isSingleReadMem 0x2000 8 42 .acquire rCasMiss.2.1 &&
     checkStep rCasMiss.1 (fun p =>
       Nat.beq (a64ReadGprOrZr p.1 2) 42 &&
       Nat.beq (readLeBytes p.2.mem 0x2000 8) 42) &&
     isUnalignedFault rUnal.1 &&
     -- CheckSPAlignment(): sp = 0x8008 with rn = 31 faults even at imm12 = 1
     isUnalignedFault rSpUnal.1 &&
     isConstrainedUnpredFault rCu1.1 &&
     isConstrainedUnpredFault rCu2.1 &&
     isConstrainedUnpredFault rCu31.1 &&
     checkStep rOk31Sp.1 (fun _ => true)) = true ∧
    -- Base register 31 reads SP (0x8000), while data operand 31 reads XZR (0)
    (let regsSp : A64Regs :=
      { gprs := fun _ => 0xDEAD, sp := 0x8000
      , vregs := fun _ => Simd128.zero, pc := 0, nzcv := zeroNzcv }
     Nat.beq (a64ReadBaseOrSp regsSp 31) 0x8000 &&
     Nat.beq (a64ReadGprOrZr regsSp 31) 0) = true := by
  refine
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
     rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-! ## 3. RISC-V 64 Controls -/

theorem canary_riscv_decode_and_exec :
    -- Real llvm-mc-verified RV64IMA + RVC little-endian bytes
    decodeRv [0x13, 0x85, 0x75, 0x00] = .ok (.addi 10 11 7) 4 ∧
    decodeRv [0x33, 0x85, 0xC5, 0x00] = .ok (.add 10 11 12) 4 ∧
    decodeRv [0x33, 0x85, 0xC5, 0x40] = .ok (.sub 10 11 12) 4 ∧
    decodeRv [0x2F, 0xB5, 0x05, 0x16] = .ok (.lrD 10 11 .acqRel) 4 ∧
    decodeRv [0x2F, 0xB5, 0xC5, 0x1E] = .ok (.scD 10 12 11 .acqRel) 4 ∧
    decodeRv [0x2F, 0xB5, 0xC5, 0x06] = .ok (.amoaddD 10 12 11 .acqRel) 4 ∧
    decodeRv [0x2F, 0xB5, 0xC5, 0x0E] = .ok (.amoswapD 10 12 11 .acqRel) 4 ∧
    decodeRv [0x0F, 0x00, 0x30, 0x03] = .ok (.fence .seqCst) 4 ∧
    decodeRv [0x0F, 0x10, 0x00, 0x00] = .ok .fenceI 4 ∧
    decodeRv [0x01, 0x00] = .ok .cNop 2 ∧
    decodeRv [0x1D, 0x05] = .ok (.cAddi 10 7) 2 ∧
    decodeRv [0x2E, 0x85] = .ok (.cMv 10 11) 2 ∧
    decodeRv [0x2E, 0x95] = .ok (.cAdd 10 11) 2 ∧
    decodeRv [0x82, 0x80] = .ok (.cJr 1) 2 ∧
    -- Negative: LR.D non-zero rs2, c.jr x0, and weak/no-op FENCE encodings
    -- (fence 0,0; PAUSE; fence w,w; fence r,r) all fail closed to .fault .ud
    decodeRv [0x2F, 0xB5, 0xC5, 0x16] = .fault .ud ∧
    decodeRv [0x02, 0x80] = .fault .ud ∧
    decodeRv [0x0F, 0x00, 0x00, 0x00] = .fault .ud ∧
    decodeRv [0x0F, 0x00, 0x00, 0x01] = .fault .ud ∧
    decodeRv [0x0F, 0x00, 0x10, 0x01] = .fault .ud ∧
    decodeRv [0x0F, 0x00, 0x20, 0x02] = .fault .ud ∧
    -- AMOADD.D.AQRL (atomicRmw), LR.D/SC.D success & demonic spurious failure
    -- with non-zero code 7, plus x0 hardwired-zero invariant
    (let regs0 : RvRegs :=
      { gprs := fun r =>
          if Nat.beq r 11 then 0x3000
          else if Nat.beq r 12 then 8
          else 0
      , pc := 0x100 }
     let m0 := sampleMem 0x3000 8 100
     let cOk : RvChoice := { spuriousFail := false, scFailCodeMinus1 := 0 }
     let cSpur : RvChoice := { spuriousFail := true, scFailCodeMinus1 := 6 }
     let rAmo := evalStep riscv64IsaSpec (regs0, m0)
       (.amoaddD 10 12 11 .acqRel) cOk
     let rLr := evalStep riscv64IsaSpec (regs0, m0)
       (.lrD 10 11 .acqRel) cOk
     isSingleAtomicRmw 0x3000 8 100 108 .acqRel rAmo.2.1 &&
     checkStep rAmo.1 (fun p =>
       Nat.beq (rvReadReg p.1 10) 100 &&
       Nat.beq (readLeBytes p.2.mem 0x3000 8) 108 &&
       Nat.beq (rvReadReg (rvWriteReg p.1 0 999) 0) 0) &&
     checkStep rLr.1 fun p1 =>
       Nat.beq (rvReadReg p1.1 10) 100 &&
       checkStep (evalStep riscv64IsaSpec p1 (.scD 10 12 11 .acqRel) cOk).1
         (fun pOk =>
           Nat.beq (rvReadReg pOk.1 10) 0 &&
           Nat.beq (readLeBytes pOk.2.mem 0x3000 8) 8) &&
       checkStep (evalStep riscv64IsaSpec p1 .fenceI cOk).1
         (fun pFenceI =>
           match pFenceI.2.reservation with
           | .tainted a w => Nat.beq a 0x3000 && Nat.beq w 8
           | .none => false
           | .active _ _ => false) &&
       checkStep (evalStep riscv64IsaSpec p1 (.scD 10 12 11 .acqRel) cSpur).1
         (fun pFail =>
           Nat.beq (rvReadReg pFail.1 10) 7 &&
           Nat.beq (readLeBytes pFail.2.mem 0x3000 8) 100)) = true := by
  refine
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
     rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-! ## 4. `i686`, Mixed-Width Byte Aliasing, and Universal Transfer -/

theorem canary_i686_and_mixed_width_memory :
    -- Non-natural i686 System V ABI alignment: u64/f64 = 4B, m128 = 16B
    i686TypeSize .u64 = 8 ∧
    i686TypeAlign .u64 = 4 ∧
    i686TypeAlign .f64 = 4 ∧
    i686TypeAlign .m128 = 16 ∧
    -- Empty-width rangesOverlap negative control
    rangesOverlap 5 0 0 10 = false ∧
    rangesOverlap 0 10 5 0 = false ∧
    -- Real llvm-mc-verified i686 (+sse2) bytes
    decodeI686 [0x01, 0xF0] = .ok (.addReg32 0 6) 2 ∧
    decodeI686 [0x83, 0xC0, 0x07] = .ok (.addImm8_32 0 7) 3 ∧
    decodeI686 [0x0F, 0xAE, 0xF0] = .ok .mfence 3 ∧
    decodeI686 [0xF0, 0x0F, 0xC1, 0x37] = .ok (.lockXadd32 7 6) 4 ∧
    decodeI686 [0xF0, 0x0F, 0xB1, 0x37] = .ok (.lockCmpxchg32 7 6) 4 ∧
    decodeI686 [0xF0, 0x0F, 0xC7, 0x0F] = .ok (.lockCmpxchg8b 7) 4 ∧
    decodeI686 [0x66, 0x0F, 0xFE, 0xC1] = .ok (.paddd 0 1) 4 ∧
    -- Negative: CMPXCHG8B with wrong /reg != 1 (0x07 -> /0) rejected
    decodeI686 [0xF0, 0x0F, 0xC7, 0x07] = .fault .ud ∧
    -- LOCK CMPXCHG8B match + mismatch + mixed-width 4B/8B byte-aliasing
    (let regs0 : I686Regs :=
      { gprs := fun r =>
          if Nat.beq r 7 then 0x4000
          else if Nat.beq r 6 then 2
          else if Nat.beq r 0 then 0x11111111
          else if Nat.beq r 2 then 0x22222222
          else if Nat.beq r 3 then 0x33333333
          else if Nat.beq r 1 then 0x44444444
          else 0
      , xmms := fun _ => Simd128.zero
      , eip := 0x200
      , eflags := zeroRFlags }
     let old64 := 0x11111111 + mod2_32 * 0x22222222
     let new64 := 0x33333333 + mod2_32 * 0x44444444
     let m0 := sampleMem 0x4000 8 old64
     let rMatch := evalStep i686IsaSpec (regs0, m0) (.lockCmpxchg8b 7) false
     let regsMiss := i686WriteGpr regs0 0 0x99999999
     let rMiss := evalStep i686IsaSpec (regsMiss, m0) (.lockCmpxchg8b 7) false
     let rXadd := evalStep i686IsaSpec (regs0, m0) (.lockXadd32 7 6) false
     isSingleAtomicRmw 0x4000 8 old64 new64 .seqCst rMatch.2.1 &&
     checkStep rMatch.1 (fun p =>
       Nat.beq (readLeBytes p.2.mem 0x4000 8) new64 && p.1.eflags.zf) &&
     isSingleAtomicRmw 0x4000 8 old64 old64 .seqCst rMiss.2.1 &&
     checkStep rMiss.1 (fun p =>
       Nat.beq (i686ReadGpr p.1 0) 0x11111111 &&
       Nat.beq (i686ReadGpr p.1 2) 0x22222222 &&
       Nat.beq (readLeBytes p.2.mem 0x4000 8) old64 &&
       !p.1.eflags.zf) &&
     -- 4-byte lockXadd32 updates [0x4000..0x4004), preserves [0x4004..0x4008)
     checkStep rXadd.1 fun p =>
       Nat.beq (readLeBytes p.2.mem 0x4000 4) 0x11111113 &&
       Nat.beq (readLeBytes p.2.mem 0x4004 4) 0x22222222) = true := by
  refine
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Concrete hardware observation model that steps as a NOP when the spec fails
closed with `.fault` (modeling real silicon behavior on
`CONSTRAINED UNPREDICTABLE` or unaligned accesses), while matching `evalStep`
on all non-faulting states. -/
@[expose] def realisticX86HwObs (s : X86Regs × MemState) (i : X86Insn) :
    StepOutcome (X86Regs × MemState) × List AccessEvent × List LeakObs :=
  let res := evalStep x86_64IsaSpec s i false
  match res.1 with
  | .step _ => res
  | .trap _ => res
  | .halted _ => res
  | .fault _ => (.step s, [], [])

/-- Exercises universal `silicon_safe_of_hardwareRefines_and_softwareSafe` and
`hw_leak_ni_of_dualChoiceLeakNI` over `x86_64IsaSpec` with `realisticX86HwObs`
(which steps rather than faulting on fail-closed `.fault` states). -/
theorem canary_universal_safety_and_ct_transfer (s1 s2 : X86Regs × MemState) :
    (match (realisticX86HwObs s1 (.paddd 0 1)).1 with
      | .step _ => True
      | .trap _ => True
      | .halted _ => True
      | .fault _ => False) ∧
    (realisticX86HwObs s1 (.paddd 0 1)).2.2 =
      (realisticX86HwObs s2 (.paddd 0 1)).2.2 := by
  have hRef : HardwareRefinesSpec x86_64IsaSpec realisticX86HwObs := by
    intro s i hNF
    refine ⟨false, True.intro, ?_⟩
    have hNoFault := hNF false True.intro
    dsimp only [realisticX86HwObs]
    cases hOut : (evalStep x86_64IsaSpec s i false).1 with
    | step _ => rfl
    | trap _ => rfl
    | halted _ => rfl
    | fault _ =>
      rw [hOut] at hNoFault
      exact False.elim hNoFault
  have hSafe1 :
      SoftwareStepSafe x86_64IsaSpec (fun _ => True) s1 (.paddd 0 1) := by
    intro _ _
    exact True.intro
  have hSafe2 :
      SoftwareStepSafe x86_64IsaSpec (fun _ => True) s2 (.paddd 0 1) := by
    intro _ _
    exact True.intro
  have hNI : DualChoiceLeakNI x86_64IsaSpec (fun _ => ()) s1 s2 (.paddd 0 1) := by
    intro _ _ _ _ _
    rfl
  exact
    ⟨silicon_safe_of_hardwareRefines_and_softwareSafe x86_64IsaSpec
       realisticX86HwObs (fun _ => True) s1 (.paddd 0 1) hRef hSafe1,
     hw_leak_ni_of_dualChoiceLeakNI x86_64IsaSpec realisticX86HwObs
       (fun _ => ()) s1 s2 (.paddd 0 1) hRef
       (specNonFaulting_of_softwareStepSafe x86_64IsaSpec (fun _ => True)
         s1 (.paddd 0 1) hSafe1)
       (specNonFaulting_of_softwareStepSafe x86_64IsaSpec (fun _ => True)
         s2 (.paddd 0 1) hSafe2)
       hNI rfl⟩

end Anneal.IsaCore.Canaries

end
