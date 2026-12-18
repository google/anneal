-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

import Experimental.IsaGenericLiveJit.X86_64

/-!
Concrete Milestone 3 x86-64 `CertifiedStencil` for the exact 29-byte
`clang-19 -O2` `zc_validate_pow2` layout-validation stencil:

    0:  83 e7 <mA>       andl  $mA, %edi         ; slot 2  X86Imm8Sx
    3:  89 f1            movl  %esi, %ecx
    5:  83 e1 <mE>       andl  $mE, %ecx         ; slot 7  X86Imm8Sx
    8:  31 c0            xorl  %eax, %eax
    10: 48 09 f9         orq   %rdi, %rcx
    13: 74 01            je    +1                ; -> 16 if valid
    15: c3               retq                    ; invalid: rax=0, mem unchanged
    16: 48 c1 ee <sh>    shrq  $sh, %rsi         ; slot 19 X86Shift8
    20: 48 89 32         movq  %rsi, (%rdx)      ; *out_count = len >> sh
    23: b8 01 00 00 00   movl  $1, %eax
    28: c3               retq                    ; valid: rax=1

Proves both the early-return rejection path (unmodified memory, `rax = 0`) and
the success path (`mem[rdx] = len >> sh`, `rax = 1`) for all `mA < 128`,
`mE < 128`, `sh < 64`, plus `trapSafe` (zero `syscall`/`sysenter`/`int 0x80`
byte pairs across the entire parameter domain) and end-to-end generic gate,
fallback, and hardware-transfer theorems.
-/

namespace Experimental.IsaGenericLiveJit.X86_64Stencil
open Anneal.Backend Experimental.IsaGenericLiveJit.IsaCore
open Experimental.IsaGenericLiveJit.Generic Experimental.IsaGenericLiveJit.X86_64

def template : List UInt8 :=
  [0x83, 0xe7, 0x0f,
   0x89, 0xf1,
   0x83, 0xe1, 0x07,
   0x31, 0xc0,
   0x48, 0x09, 0xf9,
   0x74, 0x01,
   0xc3,
   0x48, 0xc1, 0xee, 0x03,
   0x48, 0x89, 0x32,
   0xb8, 0x01, 0x00, 0x00, 0x00,
   0xc3]

def slots : List (PatchSlotDesc SlotKind) :=
  [⟨2, .imm8sx⟩, ⟨7, .imm8sx⟩, ⟨19, .shift8⟩]

def imageOf (mA mE sh : Nat) : List UInt8 :=
  [0x83, 0xe7, UInt8.ofNat mA,
   0x89, 0xf1,
   0x83, 0xe1, UInt8.ofNat mE,
   0x31, 0xc0,
   0x48, 0x09, 0xf9,
   0x74, 0x01,
   0xc3,
   0x48, 0xc1, 0xee, UInt8.ofNat sh,
   0x48, 0x89, 0x32,
   0xb8, 0x01, 0x00, 0x00, 0x00,
   0xc3]

def sideCond (p : List Nat) : Bool :=
  match p with
  | [] => false
  | mA :: t0 => match t0 with
    | [] => false
    | mE :: t1 => match t1 with
      | [] => false
      | sh :: t2 => match t2 with
        | [] => Nat.blt mA 128 && Nat.blt mE 128 && Nat.blt sh 64
        | _ :: _ => false

def entryPre (_p : List Nat) (q : Img) : Prop := q.1.pc = 0

def validCond (addr len : UInt64) (mA mE : Nat) : Bool :=
  let a := band64 (zext32 addr) (sext8to32 mA)
  let e := band64 (zext32 len) (sext8to32 mE)
  Nat.beq (bor64 e a).toNat 0

/-- Bit-exact source specification matching `zc_validate_pow2` on both valid
and invalid inputs (including unmodified memory on invalid inputs). -/
def sourceSem3 (mA mE sh : Nat) (q : Img) (o : ExecOutcome Regs Mem) : Prop :=
  ∃ r' m', o = .returned r' m' ∧
    cond (validCond q.1.rdi q.1.rsi mA mE)
      (r'.rax = 1 ∧ m' = memWrite q.2 q.1.rdx (q.1.rsi >>> UInt64.ofNat (sh % 64)))
      (r'.rax = 0 ∧ m' = q.2)

def sourceSem (p : List Nat) : Img → ExecOutcome Regs Mem → Prop :=
  match p with
  | [] => fun _ _ => False
  | mA :: t0 => match t0 with
    | [] => fun _ _ => False
    | mE :: t1 => match t1 with
      | [] => fun _ _ => False
      | sh :: t2 => match t2 with
        | [] => sourceSem3 mA mE sh
        | _ :: _ => fun _ _ => False

/-! Trap-window safety and slot-decode lemmas (`0` axioms). -/

private theorem foldl_safe_right (b0 b1 : UInt8) (t : List UInt8)
    (h1 : Nat.beq b1.toNat 0x05 = false) (h2 : Nat.beq b1.toNat 0x34 = false)
    (h3 : Nat.beq b1.toNat 0x80 = false) :
    List.foldl pairStep (.prev b0) (b1 :: t) = List.foldl pairStep (.prev b1) t := by
  dsimp only [List.foldl, pairStep, isTrapPair]
  rw [h1, h2, h3]
  cases Nat.beq b0.toNat 0x0f <;> cases Nat.beq b0.toNat 0xcd <;> rfl

theorem trapSafe_imageOf (mA mE sh : Nat) :
    noTrapBytes (imageOf mA mE sh) = true := by
  change pairPhaseOk (List.foldl pairStep (.prev (UInt8.ofNat mA))
    (0x89 :: 0xf1 :: 0x83 :: 0xe1 :: UInt8.ofNat mE ::
     0x31 :: 0xc0 :: 0x48 :: 0x09 :: 0xf9 :: 0x74 :: 0x01 :: 0xc3 :: 0x48 :: 0xc1 :: 0xee ::
     UInt8.ofNat sh :: 0x48 :: 0x89 :: 0x32 :: 0xb8 :: 0x01 :: 0x00 :: 0x00 :: 0x00 ::
     [0xc3])) = true
  rw [foldl_safe_right (UInt8.ofNat mA) 0x89 _ rfl rfl rfl]
  change pairPhaseOk (List.foldl pairStep (.prev (UInt8.ofNat mE))
    (0x31 :: 0xc0 :: 0x48 :: 0x09 :: 0xf9 :: 0x74 :: 0x01 :: 0xc3 :: 0x48 :: 0xc1 :: 0xee ::
     UInt8.ofNat sh :: 0x48 :: 0x89 :: 0x32 :: 0xb8 :: 0x01 :: 0x00 :: 0x00 :: 0x00 ::
     [0xc3])) = true
  rw [foldl_safe_right (UInt8.ofNat mE) 0x31 _ rfl rfl rfl]
  change pairPhaseOk (List.foldl pairStep (.prev (UInt8.ofNat sh))
    (0x48 :: 0x89 :: 0x32 :: 0xb8 :: 0x01 :: 0x00 :: 0x00 :: 0x00 :: [0xc3])) = true
  rw [foldl_safe_right (UInt8.ofNat sh) 0x48 _ rfl rfl rfl]
  rfl

theorem lt_of_blt {a b : Nat} (h : Nat.blt a b = true) : a < b := Nat.le_of_ble_eq_true h
theorem blt_of_lt {a b : Nat} (h : a < b) : Nat.blt a b = true := Nat.ble_eq_true_of_le h

theorem inst_eq (mA mE sh : Nat) (hA : mA < 128) (hE : mE < 128) (hS : sh < 64) :
    instantiateBytes x86_64 template slots [mA, mE, sh] = some (imageOf mA mE sh) := by
  have hA' : Nat.blt mA 128 = true := blt_of_lt hA
  have hE' : Nat.blt mE 128 = true := blt_of_lt hE
  have hS' : Nat.blt sh 64 = true := blt_of_lt hS
  dsimp only [instantiateBytes, patchAt, x86_64, encodeSlot, bound, template, slots,
    List.length, List.zip, List.zipWith, List.foldl, List.drop, List.take, Nat.beq, cond]
  rw [hA', hE', hS']
  rfl

theorem dec_andEdi (m : Nat) (h : m < 128) (r : List UInt8) :
    decodeTotal (0x83 :: 0xe7 :: UInt8.ofNat m :: r) = .ok (.andEdiImm8 m) 3 := by
  have hm : (UInt8.ofNat m).toNat = m := Nat.mod_eq_of_lt (Nat.lt_trans h (by decide))
  change DecodeResult.ok (Insn.andEdiImm8 (UInt8.ofNat m).toNat) 3 = .ok (.andEdiImm8 m) 3
  rw [hm]

theorem dec_andEcx (m : Nat) (h : m < 128) (r : List UInt8) :
    decodeTotal (0x83 :: 0xe1 :: UInt8.ofNat m :: r) = .ok (.andEcxImm8 m) 3 := by
  have hm : (UInt8.ofNat m).toNat = m := Nat.mod_eq_of_lt (Nat.lt_trans h (by decide))
  change DecodeResult.ok (Insn.andEcxImm8 (UInt8.ofNat m).toNat) 3 = .ok (.andEcxImm8 m) 3
  rw [hm]

theorem dec_shrRsi (s : Nat) (h : s < 64) (r : List UInt8) :
    decodeTotal (0x48 :: 0xc1 :: 0xee :: UInt8.ofNat s :: r) = .ok (.shrRsiImm8 s) 4 := by
  have hs : (UInt8.ofNat s).toNat = s := Nat.mod_eq_of_lt (Nat.lt_trans h (by decide))
  change DecodeResult.ok (Insn.shrRsiImm8 (UInt8.ofNat s).toNat) 4 = .ok (.shrRsiImm8 s) 4
  rw [hs]

def s1 (r : Regs) (mA : Nat) : Regs :=
  let v := band64 (zext32 r.rdi) (sext8to32 mA)
  { r with pc := 3, rdi := v, zf := Nat.beq v.toNat 0 }

def s2 (r : Regs) (mA : Nat) : Regs :=
  let r' := s1 r mA
  { r' with pc := 5, rcx := zext32 r'.rsi }

def s3 (r : Regs) (mA mE : Nat) : Regs :=
  let r' := s2 r mA
  let v := band64 (zext32 r'.rcx) (sext8to32 mE)
  { r' with pc := 8, rcx := v, zf := Nat.beq v.toNat 0 }

def s4 (r : Regs) (mA mE : Nat) : Regs :=
  { (s3 r mA mE) with pc := 10, rax := 0, zf := true }

def s5 (r : Regs) (mA mE : Nat) : Regs :=
  let r' := s4 r mA mE
  let v := bor64 r'.rcx r'.rdi
  { r' with pc := 13, rcx := v, zf := Nat.beq v.toNat 0 }

def s6 (r : Regs) (mA mE : Nat) : Regs :=
  let r' := s5 r mA mE
  { r' with pc := cond r'.zf 16 15 }

def s7 (r : Regs) (mA mE sh : Nat) : Regs :=
  let r' := { (s5 r mA mE) with pc := 16 }
  let cnt := sh % 64
  let v := r'.rsi >>> UInt64.ofNat cnt
  let zf' := cond (Nat.beq cnt 0) r'.zf (Nat.beq v.toNat 0)
  { r' with pc := 20, rsi := v, zf := zf' }

def s8 (r : Regs) (mA mE sh : Nat) : Regs :=
  { (s7 r mA mE sh) with pc := 23 }

def s9 (r : Regs) (mA mE sh : Nat) : Regs :=
  { (s8 r mA mE sh) with pc := 28, rax := UInt64.ofNat 1 }

theorem zext32_idempotent (x : UInt64) : zext32 (zext32 x) = zext32 x := by
  unfold zext32
  have h1 : (UInt64.ofNat (x.toNat % 4294967296)).toNat = x.toNat % 4294967296 := by
    change (x.toNat % 4294967296) % 18446744073709551616 = x.toNat % 4294967296
    exact Nat.mod_eq_of_lt (Nat.lt_trans (Nat.mod_lt _ (by decide)) (by decide))
  rw [h1, Nat.mod_mod]

theorem s5_zf_eq (r : Regs) (mA mE : Nat) :
    (s5 r mA mE).zf = validCond r.rdi r.rsi mA mE := by
  unfold s5 s4 s3 s2 s1 validCond
  dsimp only
  rw [zext32_idempotent r.rsi]

theorem evalImage_imageOf (r : Regs) (m : Mem) (hpc : r.pc = 0) (mA mE sh : Nat)
    (hA : mA < 128) (hE : mE < 128) (hS : sh < 64) :
    cond (validCond r.rdi r.rsi mA mE)
      (run 29 (imageOf mA mE sh) (r, m) =
        .returned (s9 r mA mE sh) (memWrite m r.rdx (r.rsi >>> UInt64.ofNat (sh % 64))))
      (run 29 (imageOf mA mE sh) (r, m) = .returned { (s5 r mA mE) with pc := 15 } m) := by
  rcases r with ⟨pc, rax, rdi, rsi, rdx, rcx, zf⟩
  change pc = 0 at hpc
  subst hpc
  let r0 : Regs := ⟨0, rax, rdi, rsi, rdx, rcx, zf⟩
  have e1 : run 29 (imageOf mA mE sh) (r0, m) = run 28 (imageOf mA mE sh) (s1 r0 mA, m) := by
    apply run_step _ _ _ _ (.andEdiImm8 mA) 3
    · exact dec_andEdi mA hA _
    · rfl
  have e2 : run 28 (imageOf mA mE sh) (s1 r0 mA, m) = run 27 (imageOf mA mE sh) (s2 r0 mA, m) := by
    apply run_step _ _ _ _ .movEcxEsi 2 <;> rfl
  have e3 : run 27 (imageOf mA mE sh) (s2 r0 mA, m) = run 26 (imageOf mA mE sh) (s3 r0 mA mE, m) := by
    apply run_step _ _ _ _ (.andEcxImm8 mE) 3
    · exact dec_andEcx mE hE _
    · rfl
  have e4 : run 26 (imageOf mA mE sh) (s3 r0 mA mE, m) = run 25 (imageOf mA mE sh) (s4 r0 mA mE, m) := by
    apply run_step _ _ _ _ .xorEaxEax 2 <;> rfl
  have e5 : run 25 (imageOf mA mE sh) (s4 r0 mA mE, m) = run 24 (imageOf mA mE sh) (s5 r0 mA mE, m) := by
    apply run_step _ _ _ _ .orRcxRdi 3 <;> rfl
  have e6 : run 24 (imageOf mA mE sh) (s5 r0 mA mE, m) = run 23 (imageOf mA mE sh) (s6 r0 mA mE, m) := by
    apply run_step _ _ _ _ (.jeRel8 1) 2 <;> rfl
  have hzf : (s5 r0 mA mE).zf = validCond rdi rsi mA mE := s5_zf_eq r0 mA mE
  cases hv : validCond rdi rsi mA mE
  · -- Invalid path: `je +1` not taken -> `pc = 15` -> `retq` (`rax = 0`, `m` unchanged)
    have hzf' : (s5 r0 mA mE).zf = false := by rw [hzf, hv]
    have hs6 : s6 r0 mA mE = { (s5 r0 mA mE) with pc := 15 } := by
      unfold s6; dsimp only; rw [hzf']; rfl
    have e7 : run 23 (imageOf mA mE sh) ({ (s5 r0 mA mE) with pc := 15 }, m) =
        .returned { (s5 r0 mA mE) with pc := 15 } m := by
      apply run_halt _ _ _ 0 <;> rfl
    dsimp only [cond]
    rw [e1, e2, e3, e4, e5, e6, hs6, e7]
  · -- Valid path: `je +1` taken -> `pc = 16` -> `shr` -> `mov [rdx], rsi` -> `mov eax, 1` -> `retq`
    have hzf' : (s5 r0 mA mE).zf = true := by rw [hzf, hv]
    have hs6 : s6 r0 mA mE = { (s5 r0 mA mE) with pc := 16 } := by
      unfold s6; dsimp only; rw [hzf']; rfl
    have e7 : run 23 (imageOf mA mE sh) ({ (s5 r0 mA mE) with pc := 16 }, m) =
        run 22 (imageOf mA mE sh) (s7 r0 mA mE sh, m) := by
      apply run_step _ _ _ _ (.shrRsiImm8 sh) 4
      · exact dec_shrRsi sh hS _
      · rfl
    have e8 : run 22 (imageOf mA mE sh) (s7 r0 mA mE sh, m) =
        run 21 (imageOf mA mE sh) (s8 r0 mA mE sh, memWrite m rdx (rsi >>> UInt64.ofNat (sh % 64))) := by
      apply run_step _ _ _ _ .movMemRdxRsi 3 <;> rfl
    have e9 : run 21 (imageOf mA mE sh) (s8 r0 mA mE sh, memWrite m rdx (rsi >>> UInt64.ofNat (sh % 64))) =
        run 20 (imageOf mA mE sh) (s9 r0 mA mE sh, memWrite m rdx (rsi >>> UInt64.ofNat (sh % 64))) := by
      apply run_step _ _ _ _ (.movEaxImm32 1) 5 <;> rfl
    have e10 : run 20 (imageOf mA mE sh) (s9 r0 mA mE sh, memWrite m rdx (rsi >>> UInt64.ofNat (sh % 64))) =
        .returned (s9 r0 mA mE sh) (memWrite m rdx (rsi >>> UInt64.ofNat (sh % 64))) := by
      apply run_halt _ _ _ (UInt64.ofNat 1) <;> rfl
    dsimp only [cond]
    rw [e1, e2, e3, e4, e5, e6, hs6, e7, e8, e9, e10]

def q0 : Img := (⟨0, 0, 0, 0, 0, 0, false⟩, fun _ => 0)

def zcStencil : CertifiedStencil x86_64 where
  cfiCfg := ()
  templateBytes := template
  slots := slots
  sideCond := sideCond
  sourceSem := sourceSem
  entryPre := entryPre
  slotsValid := by decide
  headerValid := rfl
  antiVacuity := ⟨[15, 7, 3], imageOf 15 7 3, q0, rfl, rfl, rfl, rfl, fun ⟨_, _, h, _⟩ => nomatch h⟩
  noDiv := by
    intro p q _
    rcases p with _ | ⟨mA, _ | ⟨mE, _ | ⟨sh, _ | ⟨_, _⟩⟩⟩⟩
    · exact fun h => h.elim
    · exact fun h => h.elim
    · exact fun h => h.elim
    · exact fun ⟨_, _, h, _⟩ => nomatch h
    · exact fun h => h.elim
  refines := by
    intro p bytes hSide hInst
    rcases p with _ | ⟨mA, _ | ⟨mE, _ | ⟨sh, _ | ⟨_, _⟩⟩⟩⟩
    · cases hSide
    · cases hSide
    · cases hSide
    · have ⟨hAE, hS⟩ := and_true_split hSide
      have ⟨hA, hE⟩ := and_true_split hAE
      have hA := lt_of_blt hA; have hE := lt_of_blt hE; have hS := lt_of_blt hS
      rw [inst_eq mA mE sh hA hE hS] at hInst
      cases hInst
      refine ⟨rfl, trapSafe_imageOf mA mE sh, ?_⟩
      intro q hPre _
      rcases q with ⟨r, m⟩
      have hRun := evalImage_imageOf r m hPre mA mE sh hA hE hS
      cases hv : validCond r.rdi r.rsi mA mE <;> rw [hv] at hRun <;> dsimp only [cond] at hRun
      · refine ⟨?_, ?_⟩
        · intro hc
          have := sem_to_run (imageOf mA mE sh) 29 (r, m) .faultUB hc
          rw [hRun] at this; cases this
        · intro o hc
          have := sem_to_run (imageOf mA mE sh) 29 (r, m) o hc
          rw [hRun] at this; subst this
          refine ⟨{ (s5 r mA mE) with pc := 15 }, m, rfl, ?_⟩
          rw [hv]; exact ⟨rfl, rfl⟩
      · refine ⟨?_, ?_⟩
        · intro hc
          have := sem_to_run (imageOf mA mE sh) 29 (r, m) .faultUB hc
          rw [hRun] at this; cases this
        · intro o hc
          have := sem_to_run (imageOf mA mE sh) 29 (r, m) o hc
          rw [hRun] at this; subst this
          refine ⟨s9 r mA mE sh, memWrite m r.rdx (r.rsi >>> UInt64.ofNat (sh % 64)), rfl, ?_⟩
          rw [hv]; exact ⟨rfl, rfl⟩
    · cases hSide

/-! ### End-to-end specializations of generic theorems -/

theorem zc_gate_sound {E : Type} (p : List Nat) (raw : Anneal.Hybrid.RawOutcome E (List UInt8) Unit)
    (bytes : List UInt8) (h : Anneal.Hybrid.evalGate (liveJitGate zcStencil) p raw = .ok bytes) :
    StencilSpec zcStencil p bytes :=
  liveJitGate_sound zcStencil p raw bytes h

theorem zc_fallback_sound {E : Type} (p : List Nat) (raw : Anneal.Hybrid.RawOutcome E LiveImage Unit) :
    TaggedSpec zcStencil p
      (Anneal.Hybrid.withFallback p (Anneal.Hybrid.evalGate (liveJitGateTagged zcStencil) p raw)
        (fun _ => .aot)) :=
  liveJitWithFallback_total_sound_tagged zcStencil p raw

noncomputable def hwSpec : HwObs x86_64 := fun s i => evalStep spec s i ()
theorem hwSpec_refines : HardwareRefinesSpec x86_64.spec hwSpec := fun _ _ => ⟨(), trivial, rfl⟩

theorem zc_hw_transfer (p : List Nat) (bytes : List UInt8) (h : StencilSpec zcStencil p bytes) :
    SemRefinesUnder (zcStencil.entryPre p) (zcStencil.sourceSem p) (x86_64.hwImageSem hwSpec bytes) :=
  liveJitHardware_transfer zcStencil p bytes hwSpec hwSpec_refines h

theorem zc_hw_transfer_unbounded (p : List Nat) (bytes : List UInt8)
    (h : StencilSpec zcStencil p bytes) (q : Img) (hPre : zcStencil.entryPre p q)
    (hNoUb : ¬ zcStencil.sourceSem p q .faultUB)
    (n : Nat) (o : ExecOutcome Regs Mem) (hRun : hwRunFuel x86_64 hwSpec bytes n q = o)
    (hTerm : isDiverged o = false) : zcStencil.sourceSem p q o :=
  liveJitHardware_transfer_unbounded zcStencil p bytes hwSpec hwSpec_refines h q hPre hNoUb n o hRun hTerm

/-! ### Live gate sanity and boundary facts -/

theorem zc_gate_accepts_32_16 : liveJitCheck zcStencil [31, 15, 4] (imageOf 31 15 4) = true := by decide

theorem zc_gate_rejects_flip :
    liveJitCheck zcStencil [31, 15, 4] ((imageOf 31 15 4).set 14 0x02) = false := by decide

theorem zc_gate_rejects_domain :
    liveJitCheck zcStencil [128, 15, 4] (imageOf 128 15 4) = false := by decide

def int3Slab : List UInt8 := List.replicate 29 0xcc

theorem int3Slab_decode (n : Nat) : decodeTotal (int3Slab.drop n) = .fault .ud := by
  have : ∀ k : Nat, decodeTotal (List.replicate k (0xcc : UInt8)) = .fault .ud := by
    intro k
    rcases k with _ | _ | _ | _ | _ | k <;> rfl
  rw [show int3Slab.drop n = List.replicate (29 - n) 0xcc from List.drop_replicate]
  exact this _

theorem int3_image_uncertifiable (S : CertifiedStencil x86_64) (p : List Nat) (q : Img)
    (hSide : S.sideCond p = true)
    (hInst : instantiateBytes x86_64 S.templateBytes S.slots p = some int3Slab)
    (hPre : S.entryPre p q) (hNoUb : ¬ S.sourceSem p q .faultUB) : False := by
  have hUb : x86_64.imageSem int3Slab q .faultUB := by
    show x86_64.imageSemFuel int3Slab 29 q .faultUB
    rw [imageSemFuel_succ]; dsimp only [x86_64, spec]; rw [int3Slab_decode q.1.pc]
  exact ((S.refines p int3Slab hSide hInst).2.2 q hPre hNoUb).1 hUb

end Experimental.IsaGenericLiveJit.X86_64Stencil
