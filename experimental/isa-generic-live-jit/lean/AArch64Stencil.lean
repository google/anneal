-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

import Experimental.IsaGenericLiveJit.AArch64

/-!
Concrete Milestone 3 AArch64 `CertifiedStencil` for the exact 36-byte
`clang-19 -O2` `zc_validate_pow2` layout-validation stencil:

    0:  1f 0c 00 72   tst   w0, #maskA        ; slot 0  bitmaskLow (immsA)
    4:  e0 03 1f 2a   mov   w0, wzr
    8:  c1 00 00 54   b.ne  +24               ; -> 32 (invalid addr)
    12: 28 08 40 92   and   x8, x1, #maskE    ; slot 12 bitmaskLow (immsE)
    16: 88 00 00 b5   cbnz  x8, +16           ; -> 32 (invalid len)
    20: 28 fc 43 d3   lsr   x8, x1, #sh       ; slot 20 shift6     (sh)
    24: 20 00 80 52   mov   w0, #1
    28: 48 00 00 f9   str   x8, [x2]
    32: c0 03 5f d6   ret

Proves both early-return failure branches (unmodified memory, `x0 = 0`) and the
success branch (`mem[x2] = x1 >>> sh`, `x0 = 1`) for all `immsA < 12`,
`immsE < 12`, `sh < 64` (covering alignments and element sizes `2..=4096`),
plus `trapSafe`, end-to-end gate/fallback/hardware-transfer theorems, and
`zeros_image_uncertifiable`.
-/

namespace Experimental.IsaGenericLiveJit.AArch64Stencil
open Anneal.Backend Experimental.IsaGenericLiveJit.IsaCore
open Experimental.IsaGenericLiveJit.Generic Experimental.IsaGenericLiveJit.AArch64

def template : List UInt8 :=
  [0x1f, 0x0c, 0x00, 0x72,
   0xe0, 0x03, 0x1f, 0x2a,
   0xc1, 0x00, 0x00, 0x54,
   0x28, 0x08, 0x40, 0x92,
   0x88, 0x00, 0x00, 0xb5,
   0x28, 0xfc, 0x43, 0xd3,
   0x20, 0x00, 0x80, 0x52,
   0x48, 0x00, 0x00, 0xf9,
   0xc0, 0x03, 0x5f, 0xd6]

def slots : List (PatchSlotDesc SlotKind) :=
  [⟨0, .bitmaskLow⟩, ⟨12, .bitmaskLow⟩, ⟨20, .shift6⟩]

def imageOf (immsA immsE sh : Nat) : List UInt8 :=
  [0x1f, p1Mask 0x0c immsA, 0x00, 0x72,
   0xe0, 0x03, 0x1f, 0x2a,
   0xc1, 0x00, 0x00, 0x54,
   0x28, p1Mask 0x08 immsE, 0x40, 0x92,
   0x88, 0x00, 0x00, 0xb5,
   0x28, 0xfc, p2Shift 0x43 sh, 0xd3,
   0x20, 0x00, 0x80, 0x52,
   0x48, 0x00, 0x00, 0xf9,
   0xc0, 0x03, 0x5f, 0xd6]

def sideCond (p : List Nat) : Bool :=
  match p with
  | [] => false
  | immsA :: t0 => match t0 with
    | [] => false
    | immsE :: t1 => match t1 with
      | [] => false
      | sh :: t2 => match t2 with
        | [] => Nat.blt immsA 12 && Nat.blt immsE 12 && Nat.blt sh 64
        | _ :: _ => false

def entryPre (_p : List Nat) (q : Img) : Prop := q.1.pc = 0

def addrOk (addr : UInt64) (immsA : Nat) : Bool :=
  Nat.beq (band64 (zext32 addr) (lowMask immsA)).toNat 0

def lenOk (len : UInt64) (immsE : Nat) : Bool :=
  Nat.beq (band64 len (lowMask immsE)).toNat 0

def sourceSem3 (immsA immsE sh : Nat) (q : Img) (o : ExecOutcome Regs Mem) : Prop :=
  ∃ r' m', o = .returned r' m' ∧
    cond (addrOk q.1.x0 immsA && lenOk q.1.x1 immsE)
      (r'.x0 = 1 ∧ m' = memWrite q.2 q.1.x2 (q.1.x1 >>> UInt64.ofNat (sh % 64)))
      (r'.x0 = 0 ∧ m' = q.2)

def sourceSem (p : List Nat) : Img → ExecOutcome Regs Mem → Prop :=
  match p with
  | [] => fun _ _ => False
  | immsA :: t0 => match t0 with
    | [] => fun _ _ => False
    | immsE :: t1 => match t1 with
      | [] => fun _ _ => False
      | sh :: t2 => match t2 with
        | [] => sourceSem3 immsA immsE sh
        | _ :: _ => fun _ _ => False

/-! Algebraic slot-decode lemmas (`0` axioms). -/

theorem lt_of_blt {a b : Nat} (h : Nat.blt a b = true) : a < b := Nat.le_of_ble_eq_true h
theorem blt_of_lt {a b : Nat} (h : a < b) : Nat.blt a b = true := Nat.ble_eq_true_of_le h

private theorem p1Mask_low_toNat (b1 : UInt8) (hb : b1.toNat % 4 = 0) (m : Nat) (hm : m < 12) :
    (p1Mask b1 m).toNat = m * 4 := by
  unfold p1Mask
  rw [hb, Nat.add_zero, Nat.mod_eq_of_lt (Nat.lt_trans hm (by decide))]
  have hlt : m * 4 < 256 := Nat.lt_trans (Nat.mul_lt_mul_of_pos_right hm (by decide)) (by decide)
  exact Nat.mod_eq_of_lt hlt

theorem decA (m : Nat) (hm : m < 12) :
    decodeInsn 0x1f (p1Mask 0x0c m) 0x00 0x72 = some (.tstW0Bitmask m) := by
  have hto : (p1Mask 0x0c m).toNat = m * 4 := p1Mask_low_toNat 0x0c rfl m hm
  have hmod : (m * 4) % 4 = 0 := Nat.mul_mod_left m 4
  have hdiv : (m * 4) / 4 = m := Nat.mul_div_cancel m (by decide)
  have hlt : Nat.blt m 31 = true := blt_of_lt (Nat.lt_trans hm (by decide))
  unfold decodeInsn; dsimp only
  rw [hto, hmod, hdiv, hlt]; rfl

theorem decE (m : Nat) (hm : m < 12) :
    decodeInsn 0x28 (p1Mask 0x08 m) 0x40 0x92 = some (.andX8X1Mask m) := by
  have hto : (p1Mask 0x08 m).toNat = m * 4 := p1Mask_low_toNat 0x08 rfl m hm
  have hmod : (m * 4) % 4 = 0 := Nat.mul_mod_left m 4
  have hdiv : (m * 4) / 4 = m := Nat.mul_div_cancel m (by decide)
  have hlt : Nat.blt m 63 = true := blt_of_lt (Nat.lt_trans hm (by decide))
  unfold decodeInsn; dsimp only
  rw [hto, hmod, hdiv, hlt]; rfl

theorem decS (s : Nat) (hs : s < 64) :
    decodeInsn 0x28 0xfc (p2Shift 0x43 s) 0xd3 = some (.lsrX8X1 s) := by
  have hto : (p2Shift 0x43 s).toNat = 64 + s := by
    unfold p2Shift
    rw [Nat.mod_eq_of_lt hs]
    change (64 + s) % 256 = 64 + s
    exact Nat.mod_eq_of_lt (Nat.lt_trans (Nat.add_lt_add_left hs 64) (by decide))
  have hdiv : (64 + s) / 64 = 1 := by
    rw [Nat.add_comm 64 s, show (64 : Nat) = 1 * 64 from rfl,
      Nat.add_mul_div_right s 1 (by decide), Nat.div_eq_of_lt hs]
  have hmod : (64 + s) % 64 = s := by
    rw [Nat.add_comm 64 s, show (64 : Nat) = 1 * 64 from rfl,
      Nat.add_mul_mod_self_right s 1 64, Nat.mod_eq_of_lt hs]
  unfold decodeInsn; dsimp only
  rw [hto, hdiv, hmod]; rfl

theorem trapSafe_imageOf (immsA immsE sh : Nat) :
    noTrapWords (imageOf immsA immsE sh) = true := rfl

theorem inst_eq (immsA immsE sh : Nat) (hA : immsA < 12) (hE : immsE < 12) (hS : sh < 64) :
    instantiateBytes aarch64 template slots [immsA, immsE, sh] = some (imageOf immsA immsE sh) := by
  have hA' : Nat.blt immsA 31 = true := blt_of_lt (Nat.lt_trans hA (by decide))
  have hE' : Nat.blt immsE 31 = true := blt_of_lt (Nat.lt_trans hE (by decide))
  have hS' : Nat.blt sh 64 = true := blt_of_lt hS
  dsimp only [instantiateBytes, patchAt, aarch64, encodeSlot, bound, template, slots,
    List.length, List.zip, List.zipWith, List.foldl, List.drop, List.take, Nat.beq, cond]
  rw [hA', hE', hS']
  rfl

def r1 (r : Regs) (immsA : Nat) : Regs :=
  { r with pc := 4, z := addrOk r.x0 immsA }

def r2 (r : Regs) (immsA : Nat) : Regs :=
  { (r1 r immsA) with pc := 8, x0 := 0 }

def r3 (r : Regs) (immsA : Nat) : Regs :=
  let r' := r2 r immsA
  { r' with pc := cond r'.z 12 32 }

def r4 (r : Regs) (immsA immsE : Nat) : Regs :=
  let r' := { (r2 r immsA) with pc := 12 }
  { r' with pc := 16, x8 := band64 r'.x1 (lowMask immsE) }

def r5 (r : Regs) (immsA immsE : Nat) : Regs :=
  let r' := r4 r immsA immsE
  { r' with pc := cond (Nat.beq r'.x8.toNat 0) 20 32 }

def r6 (r : Regs) (immsA immsE sh : Nat) : Regs :=
  let r' := { (r4 r immsA immsE) with pc := 20 }
  { r' with pc := 24, x8 := r'.x1 >>> UInt64.ofNat (sh % 64) }

def r7 (r : Regs) (immsA immsE sh : Nat) : Regs :=
  { (r6 r immsA immsE sh) with pc := 28, x0 := 1 }

def r8 (r : Regs) (immsA immsE sh : Nat) : Regs :=
  { (r7 r immsA immsE sh) with pc := 32 }

theorem evalImage_imageOf (r : Regs) (m : Mem) (hpc : r.pc = 0) (immsA immsE sh : Nat)
    (hA : immsA < 12) (hE : immsE < 12) (hS : sh < 64) :
    ∃ r' m',
      run 36 (imageOf immsA immsE sh) (r, m) = .returned r' m' ∧
      cond (addrOk r.x0 immsA && lenOk r.x1 immsE)
        (r'.x0 = 1 ∧ m' = memWrite m r.x2 (r.x1 >>> UInt64.ofNat (sh % 64)))
        (r'.x0 = 0 ∧ m' = m) := by
  rcases r with ⟨pc, x0, x1, x2, x8, z⟩
  change pc = 0 at hpc
  subst hpc
  let r0 : Regs := ⟨0, x0, x1, x2, x8, z⟩
  have e1 : run 36 (imageOf immsA immsE sh) (r0, m) =
      run 35 (imageOf immsA immsE sh) (r1 r0 immsA, m) := by
    apply run_step _ _ _ _ (.tstW0Bitmask immsA) 4
    · show wrap (decodeInsn 0x1f (p1Mask 0x0c immsA) 0x00 0x72) = _
      rw [decA immsA hA]; rfl
    · rfl
  have e2 : run 35 (imageOf immsA immsE sh) (r1 r0 immsA, m) =
      run 34 (imageOf immsA immsE sh) (r2 r0 immsA, m) := by
    apply run_step _ _ _ _ .movW0Wzr 4 <;> rfl
  have e3 : run 34 (imageOf immsA immsE sh) (r2 r0 immsA, m) =
      run 33 (imageOf immsA immsE sh) (r3 r0 immsA, m) := by
    apply run_step _ _ _ _ (.bneRel 24) 4 <;> rfl
  cases ha : addrOk x0 immsA
  · -- Early return: misaligned address -> `pc = 32` -> `ret` (`x0 = 0`, `m` unchanged)
    have hr3 : r3 r0 immsA = { (r2 r0 immsA) with pc := 32 } := by
      unfold r3 r2 r1; dsimp only; rw [ha]; rfl
    have e4 : run 33 (imageOf immsA immsE sh) ({ (r2 r0 immsA) with pc := 32 }, m) =
        .returned { (r2 r0 immsA) with pc := 32 } m := by
      apply run_halt _ _ _ 0 <;> rfl
    refine ⟨{ (r2 r0 immsA) with pc := 32 }, m, ?_, ?_⟩
    · rw [e1, e2, e3, hr3, e4]
    · dsimp only [Bool.and, cond]; exact ⟨rfl, rfl⟩
  · -- Address aligned -> fall through to `pc = 12` (`and x8, x1, #maskE`)
    have hr3 : r3 r0 immsA = { (r2 r0 immsA) with pc := 12 } := by
      unfold r3 r2 r1; dsimp only; rw [ha]; rfl
    have e4 : run 33 (imageOf immsA immsE sh) ({ (r2 r0 immsA) with pc := 12 }, m) =
        run 32 (imageOf immsA immsE sh) (r4 r0 immsA immsE, m) := by
      apply run_step _ _ _ _ (.andX8X1Mask immsE) 4
      · show wrap (decodeInsn 0x28 (p1Mask 0x08 immsE) 0x40 0x92) = _
        rw [decE immsE hE]; rfl
      · rfl
    have e5 : run 32 (imageOf immsA immsE sh) (r4 r0 immsA immsE, m) =
        run 31 (imageOf immsA immsE sh) (r5 r0 immsA immsE, m) := by
      apply run_step _ _ _ _ (.cbnzX8Rel 16) 4 <;> rfl
    cases he : lenOk x1 immsE
    · -- Early return: misaligned length -> `pc = 32` -> `ret` (`x0 = 0`, `m` unchanged)
      have hr5 : r5 r0 immsA immsE = { (r4 r0 immsA immsE) with pc := 32 } := by
        unfold r5 r4; dsimp only; change { (r4 r0 immsA immsE) with pc := cond (lenOk x1 immsE) 20 32 } = _
        rw [he]; rfl
      have e6 : run 31 (imageOf immsA immsE sh) ({ (r4 r0 immsA immsE) with pc := 32 }, m) =
          .returned { (r4 r0 immsA immsE) with pc := 32 } m := by
        apply run_halt _ _ _ 0 <;> rfl
      refine ⟨{ (r4 r0 immsA immsE) with pc := 32 }, m, ?_, ?_⟩
      · rw [e1, e2, e3, hr3, e4, e5, hr5, e6]
      · dsimp only [Bool.and, cond]; exact ⟨rfl, rfl⟩
    · -- Valid: `lsr` -> `mov w0, #1` -> `str x8, [x2]` -> `ret`
      have hr5 : r5 r0 immsA immsE = { (r4 r0 immsA immsE) with pc := 20 } := by
        unfold r5 r4; dsimp only; change { (r4 r0 immsA immsE) with pc := cond (lenOk x1 immsE) 20 32 } = _
        rw [he]; rfl
      have e6 : run 31 (imageOf immsA immsE sh) ({ (r4 r0 immsA immsE) with pc := 20 }, m) =
          run 30 (imageOf immsA immsE sh) (r6 r0 immsA immsE sh, m) := by
        apply run_step _ _ _ _ (.lsrX8X1 sh) 4
        · show wrap (decodeInsn 0x28 0xfc (p2Shift 0x43 sh) 0xd3) = _
          rw [decS sh hS]; rfl
        · rfl
      have e7 : run 30 (imageOf immsA immsE sh) (r6 r0 immsA immsE sh, m) =
          run 29 (imageOf immsA immsE sh) (r7 r0 immsA immsE sh, m) := by
        apply run_step _ _ _ _ .movW0One 4 <;> rfl
      have e8 : run 29 (imageOf immsA immsE sh) (r7 r0 immsA immsE sh, m) =
          run 28 (imageOf immsA immsE sh) (r8 r0 immsA immsE sh, memWrite m x2 (x1 >>> UInt64.ofNat (sh % 64))) := by
        apply run_step _ _ _ _ .strX8X2 4 <;> rfl
      have e9 : run 28 (imageOf immsA immsE sh) (r8 r0 immsA immsE sh, memWrite m x2 (x1 >>> UInt64.ofNat (sh % 64))) =
          .returned (r8 r0 immsA immsE sh) (memWrite m x2 (x1 >>> UInt64.ofNat (sh % 64))) := by
        apply run_halt _ _ _ 1 <;> rfl
      refine ⟨r8 r0 immsA immsE sh, memWrite m x2 (x1 >>> UInt64.ofNat (sh % 64)), ?_, ?_⟩
      · rw [e1, e2, e3, hr3, e4, e5, hr5, e6, e7, e8, e9]
      · dsimp only [Bool.and, cond]; exact ⟨rfl, rfl⟩

def q0 : Img := (⟨0, 0, 0, 0, 0, false⟩, fun _ => 0)

def zcStencil : CertifiedStencil aarch64 where
  cfiCfg := ()
  templateBytes := template
  slots := slots
  sideCond := sideCond
  sourceSem := sourceSem
  entryPre := entryPre
  slotsValid := by decide
  headerValid := rfl
  antiVacuity := ⟨[3, 2, 3], imageOf 3 2 3, q0, rfl, rfl, rfl, rfl, fun ⟨_, _, h, _⟩ => nomatch h⟩
  noDiv := by
    intro p q _
    rcases p with _ | ⟨immsA, _ | ⟨immsE, _ | ⟨sh, _ | ⟨_, _⟩⟩⟩⟩
    · exact fun h => h.elim
    · exact fun h => h.elim
    · exact fun h => h.elim
    · exact fun ⟨_, _, h, _⟩ => nomatch h
    · exact fun h => h.elim
  refines := by
    intro p bytes hSide hInst
    rcases p with _ | ⟨immsA, _ | ⟨immsE, _ | ⟨sh, _ | ⟨_, _⟩⟩⟩⟩
    · cases hSide
    · cases hSide
    · cases hSide
    · have ⟨hAE, hS⟩ := and_true_split hSide
      have ⟨hA, hE⟩ := and_true_split hAE
      have hA := lt_of_blt hA; have hE := lt_of_blt hE; have hS := lt_of_blt hS
      rw [inst_eq immsA immsE sh hA hE hS] at hInst
      cases hInst
      refine ⟨rfl, trapSafe_imageOf immsA immsE sh, ?_⟩
      intro q hPre _
      rcases q with ⟨r, m⟩
      have ⟨r', m', hRun, hPost⟩ := evalImage_imageOf r m hPre immsA immsE sh hA hE hS
      refine ⟨?_, ?_⟩
      · intro hc
        have := sem_to_run (imageOf immsA immsE sh) 36 (r, m) .faultUB hc
        rw [hRun] at this; cases this
      · intro o hc
        have := sem_to_run (imageOf immsA immsE sh) 36 (r, m) o hc
        rw [hRun] at this; subst this
        exact ⟨r', m', rfl, hPost⟩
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

noncomputable def hwSpec : HwObs aarch64 := fun s i => evalStep spec s i ()
theorem hwSpec_refines : HardwareRefinesSpec aarch64.spec hwSpec := fun _ _ => ⟨(), trivial, rfl⟩

theorem zc_hw_transfer (p : List Nat) (bytes : List UInt8) (h : StencilSpec zcStencil p bytes) :
    SemRefinesUnder (zcStencil.entryPre p) (zcStencil.sourceSem p) (aarch64.hwImageSem hwSpec bytes) :=
  liveJitHardware_transfer zcStencil p bytes hwSpec hwSpec_refines h

theorem zc_hw_transfer_unbounded (p : List Nat) (bytes : List UInt8)
    (h : StencilSpec zcStencil p bytes) (q : Img) (hPre : zcStencil.entryPre p q)
    (hNoUb : ¬ zcStencil.sourceSem p q .faultUB)
    (n : Nat) (o : ExecOutcome Regs Mem) (hRun : hwRunFuel aarch64 hwSpec bytes n q = o)
    (hTerm : isDiverged o = false) : zcStencil.sourceSem p q o :=
  liveJitHardware_transfer_unbounded zcStencil p bytes hwSpec hwSpec_refines h q hPre hNoUb n o hRun hTerm

/-! ### Live gate sanity and boundary facts -/

theorem zc_gate_accepts_16_32 : liveJitCheck zcStencil [3, 4, 5] (imageOf 3 4 5) = true := by decide

theorem zc_gate_rejects_flip :
    liveJitCheck zcStencil [3, 4, 5] ((imageOf 3 4 5).set 8 0xc0) = false := by decide

theorem zc_gate_rejects_domain :
    liveJitCheck zcStencil [12, 4, 5] (imageOf 12 4 5) = false := by decide

def zeros : List UInt8 := List.replicate 36 0

theorem zeros_decode (n : Nat) : decodeTotal (zeros.drop n) = .fault .ud := by
  have : ∀ k : Nat, decodeTotal (List.replicate k (0 : UInt8)) = .fault .ud := by
    intro k
    rcases k with _ | _ | _ | _ | k <;> rfl
  rw [show zeros.drop n = List.replicate (36 - n) 0 from List.drop_replicate]
  exact this _

theorem zeros_image_uncertifiable (S : CertifiedStencil aarch64) (p : List Nat) (q : Img)
    (hSide : S.sideCond p = true)
    (hInst : instantiateBytes aarch64 S.templateBytes S.slots p = some zeros)
    (hPre : S.entryPre p q) (hNoUb : ¬ S.sourceSem p q .faultUB) : False := by
  have hUb : aarch64.imageSem zeros q .faultUB := by
    show aarch64.imageSemFuel zeros 36 q .faultUB
    rw [imageSemFuel_succ]; dsimp only [aarch64, spec]; rw [zeros_decode q.1.pc]
  exact ((S.refines p zeros hSide hInst).2.2 q hPre hNoUb).1 hUb

end Experimental.IsaGenericLiveJit.AArch64Stencil
