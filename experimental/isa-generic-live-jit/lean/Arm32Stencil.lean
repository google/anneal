-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

import Experimental.IsaGenericLiveJit.Arm32

/-!
Concrete Milestone 3 ARM32 `CertifiedStencil` for the exact 32-byte
`clang-19 -O2` predicated `zc_validate_pow2` layout-validation stencil:

    0:  0f 00 00 e2   and   r0, r0, #imm12A   ; slot 0  modImm12
    4:  07 30 01 e2   and   r3, r1, #imm12E   ; slot 4  modImm12
    8:  00 00 93 e1   orrs  r0, r3, r0        ; sets Z flag
    12: 00 00 a0 e3   mov   r0, #0            ; preserves Z flag
    16: a1 01 a0 01   lsreq r0, r1, #sh       ; slot 16 shift5 (predicated EQ)
    20: 00 00 82 05   streq r0, [r2]          ; predicated EQ store
    24: 01 00 a0 03   moveq r0, #1            ; predicated EQ return 1
    28: 1e ff 2f e1   bx    lr

Proves both predicated paths (`Z = false` -> `r0 = 0`, memory unchanged;
`Z = true` -> `mem[r2] = lsr32 r1 sh`, `r0 = 1`) across `imm12A < 4096`,
`imm12E < 4096`, `1 <= sh < 32`, plus `trapSafe`, end-to-end generic gate,
fallback, and hardware-transfer theorems, and `udf_image_uncertifiable`.
-/

namespace Experimental.IsaGenericLiveJit.Arm32Stencil
open Anneal.Backend Experimental.IsaGenericLiveJit.IsaCore
open Experimental.IsaGenericLiveJit.Generic Experimental.IsaGenericLiveJit.Arm32

def template : List UInt8 :=
  [0x0f, 0x00, 0x00, 0xe2,
   0x07, 0x30, 0x01, 0xe2,
   0x00, 0x00, 0x93, 0xe1,
   0x00, 0x00, 0xa0, 0xe3,
   0xa1, 0x01, 0xa0, 0x01,
   0x00, 0x00, 0x82, 0x05,
   0x01, 0x00, 0xa0, 0x03,
   0x1e, 0xff, 0x2f, 0xe1]

def slots : List (PatchSlotDesc SlotKind) :=
  [⟨0, .modImm12⟩, ⟨4, .modImm12⟩, ⟨16, .shift5⟩]

def imageOf (mA mE sh : Nat) : List UInt8 :=
  [p0Imm mA, p1Imm 0x00 mA, 0x00, 0xe2,
   p0Imm mE, p1Imm 0x30 mE, 0x01, 0xe2,
   0x00, 0x00, 0x93, 0xe1,
   0x00, 0x00, 0xa0, 0xe3,
   p0Sh 0xa1 sh, p1Sh 0x01 sh, 0xa0, 0x01,
   0x00, 0x00, 0x82, 0x05,
   0x01, 0x00, 0xa0, 0x03,
   0x1e, 0xff, 0x2f, 0xe1]

def sideCond (p : List Nat) : Bool :=
  match p with
  | [] => false
  | mA :: t0 => match t0 with
    | [] => false
    | mE :: t1 => match t1 with
      | [] => false
      | sh :: t2 => match t2 with
        | [] => Nat.blt mA 4096 && Nat.blt mE 4096 && Nat.blt 0 sh && Nat.blt sh 32
        | _ :: _ => false

def entryPre (_p : List Nat) (q : Img) : Prop := q.1.pc = 0

def validCond (addr len : UInt32) (mA mE : Nat) : Bool :=
  Nat.beq (bor32 (band32 len (armModImm mE)) (band32 addr (armModImm mA))).toNat 0

def sourceSem3 (mA mE sh : Nat) (q : Img) (o : ExecOutcome Regs Mem) : Prop :=
  ∃ r' m', o = .returned r' m' ∧
    cond (validCond q.1.r0 q.1.r1 mA mE)
      (r'.r0 = UInt32.ofNat 1 ∧ m' = memWrite q.2 q.1.r2 (lsr32 q.1.r1 sh))
      (r'.r0 = 0 ∧ m' = q.2)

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

/-! Algebraic slot-decode lemmas (`0` axioms). -/

theorem lt_of_blt {a b : Nat} (h : Nat.blt a b = true) : a < b := Nat.le_of_ble_eq_true h
theorem blt_of_lt {a b : Nat} (h : a < b) : Nat.blt a b = true := Nat.ble_eq_true_of_le h

private theorem p0Imm_toNat (m : Nat) : (p0Imm m).toNat = m % 256 :=
  Nat.mod_eq_of_lt (Nat.mod_lt m (by decide))

private theorem lt_or_ge_clean : ∀ a b : Nat, a < b ∨ b ≤ a
  | 0, 0 => Or.inr (Nat.le_refl 0)
  | 0, _ + 1 => Or.inl (Nat.zero_lt_succ _)
  | _ + 1, 0 => Or.inr (Nat.zero_le _)
  | a + 1, b + 1 =>
    match lt_or_ge_clean a b with
    | Or.inl h => Or.inl (Nat.succ_lt_succ h)
    | Or.inr h => Or.inr (Nat.succ_le_succ h)

private theorem div_lt_of_lt_mul_clean {m d k : Nat} (h : m < d * k) : m / d < k := by
  have hle : d * (m / d) ≤ m := by
    have h1 := Nat.le_add_left (d * (m / d)) (m % d)
    rw [Nat.mod_add_div] at h1
    exact h1
  have hlt : d * (m / d) < d * k := Nat.lt_of_le_of_lt hle h
  cases lt_or_ge_clean (m / d) k with
  | inl ha => exact ha
  | inr hge =>
    exact False.elim (Nat.lt_irrefl _ (Nat.lt_of_lt_of_le hlt (Nat.mul_le_mul_left d hge)))

private theorem div256_lt16 (m : Nat) (hm : m < 4096) : m / 256 < 16 :=
  div_lt_of_lt_mul_clean (d := 256) (k := 16) hm

private theorem mod_add_div_256 (m : Nat) : m % 256 + (m / 256) * 256 = m := by
  rw [Nat.mul_comm]; exact Nat.mod_add_div m 256

theorem decA (m : Nat) (hm : m < 4096) :
    decodeInsn (p0Imm m) (p1Imm 0x00 m) 0x00 0xe2 = some (.andR0Imm12 m) := by
  have hq : m / 256 < 16 := div256_lt16 m hm
  have h0 : (p0Imm m).toNat = m % 256 := p0Imm_toNat m
  have h1 : (p1Imm 0x00 m).toNat = m / 256 := by
    unfold p1Imm
    rw [Nat.mod_eq_of_lt hq]
    change (0 + m / 256) % 256 = m / 256
    rw [Nat.zero_add]
    exact Nat.mod_eq_of_lt (Nat.lt_trans hq (by decide))
  have hdiv : (m / 256) / 16 = 0 := Nat.div_eq_of_lt hq
  have hmod : (m / 256) % 16 = m / 256 := Nat.mod_eq_of_lt hq
  unfold decodeInsn; dsimp only
  rw [h0, h1, hdiv, hmod, mod_add_div_256 m]; rfl

theorem decE (m : Nat) (hm : m < 4096) :
    decodeInsn (p0Imm m) (p1Imm 0x30 m) 0x01 0xe2 = some (.andR3R1Imm12 m) := by
  have hq : m / 256 < 16 := div256_lt16 m hm
  have h0 : (p0Imm m).toNat = m % 256 := p0Imm_toNat m
  have h1 : (p1Imm 0x30 m).toNat = 48 + m / 256 := by
    unfold p1Imm
    rw [Nat.mod_eq_of_lt hq]
    change (48 + m / 256) % 256 = 48 + m / 256
    exact Nat.mod_eq_of_lt (Nat.lt_trans (Nat.add_lt_add_left hq 48) (by decide))
  have hdiv : (48 + m / 256) / 16 = 3 := by
    rw [Nat.add_comm 48 (m / 256), show (48 : Nat) = 3 * 16 from rfl,
      Nat.add_mul_div_right (m / 256) 3 (by decide), Nat.div_eq_of_lt hq]
  have hmod : (48 + m / 256) % 16 = m / 256 := by
    rw [Nat.add_comm 48 (m / 256), show (48 : Nat) = 3 * 16 from rfl,
      Nat.add_mul_mod_self_right (m / 256) 3 16, Nat.mod_eq_of_lt hq]
  unfold decodeInsn; dsimp only
  rw [h0, h1, hdiv, hmod, mod_add_div_256 m]; rfl

theorem decS (s : Nat) (h0 : 0 < s) (hs : s < 32) :
    decodeInsn (p0Sh 0xa1 s) (p1Sh 0x01 s) 0xa0 0x01 = some (.lsreqR0R1 s) := by
  have hq : s / 2 < 16 := div_lt_of_lt_mul_clean (d := 2) (k := 16) hs
  have hr : s % 2 < 2 := Nat.mod_lt s (by decide)
  have hb0 : (p0Sh 0xa1 s).toNat = 0x21 + (s % 2) * 128 := by
    unfold p0Sh
    change (0x21 + (s % 2) * 128) % 256 = 0x21 + (s % 2) * 128
    have hle : s % 2 ≤ 1 := Nat.le_of_lt_succ hr
    have hmul : (s % 2) * 128 ≤ 128 := Nat.mul_le_mul_right 128 hle
    have hlt : 0x21 + (s % 2) * 128 < 256 :=
      Nat.lt_of_le_of_lt (Nat.add_le_add_left hmul 0x21) (by decide)
    exact Nat.mod_eq_of_lt hlt
  have hb1 : (p1Sh 0x01 s).toNat = s / 2 := by
    unfold p1Sh
    rw [Nat.mod_eq_of_lt hq]
    change (0 + s / 2) % 256 = s / 2
    rw [Nat.zero_add]
    exact Nat.mod_eq_of_lt (Nat.lt_trans hq (by decide))
  have hne0 : Nat.beq (0x21 + (s % 2) * 128) 0 = false := by
    rw [Nat.add_comm]; rfl
  have hmod0 : (0x21 + (s % 2) * 128) % 128 = 0x21 := by
    rw [Nat.add_mul_mod_self_right 0x21 (s % 2) 128]
  have hdiv0 : (0x21 + (s % 2) * 128) / 128 = s % 2 := by
    rw [Nat.add_mul_div_right 0x21 (s % 2) (by decide)]
    change 0 + s % 2 = s % 2
    exact Nat.zero_add _
  have hdiv1 : (s / 2) / 16 = 0 := Nat.div_eq_of_lt hq
  have hmod1 : (s / 2) % 16 = s / 2 := Nat.mod_eq_of_lt hq
  have hrec : s % 2 + (s / 2) * 2 = s := by rw [Nat.mul_comm]; exact Nat.mod_add_div s 2
  have hgt : Nat.blt 0 s = true := blt_of_lt h0
  unfold decodeInsn; dsimp only
  rw [hb0, hb1, hne0, hmod0, hdiv0, hdiv1, hmod1, hrec, hgt]; rfl

private theorem noTrapWords_safe_b3 (b0 b1 b2 b3 : UInt8) (rest : List UInt8)
    (h1 : (Nat.blt (b3.toNat / 16) 15 && Nat.beq (b3.toNat % 16) 0x0f) = false)
    (h2 : (Nat.blt (b3.toNat / 16) 15 && Nat.beq (b3.toNat % 16) 0x01) = false)
    (hr : noTrapWords rest = true) : noTrapWords (b0 :: b1 :: b2 :: b3 :: rest) = true := by
  have hw : isTrapWord b0 b1 b2 b3 = false := by
    unfold isTrapWord; dsimp only; rw [h1, h2]; rfl
  unfold noTrapWords; dsimp only [List.foldl, wordStep]; rw [hw]; exact hr

private theorem noTrapWords_safe_b2 (b0 b1 b2 b3 : UInt8) (rest : List UInt8)
    (h1 : (Nat.blt (b3.toNat / 16) 15 && Nat.beq (b3.toNat % 16) 0x0f) = false)
    (h2 : (Nat.beq (b2.toNat / 16) 0 || Nat.beq (b2.toNat / 16) 2 ||
           Nat.beq (b2.toNat / 16) 4 || Nat.beq (b2.toNat / 16) 6) = false)
    (hr : noTrapWords rest = true) : noTrapWords (b0 :: b1 :: b2 :: b3 :: rest) = true := by
  have hw : isTrapWord b0 b1 b2 b3 = false := by
    unfold isTrapWord; dsimp only; rw [h1, h2, Bool.and_false]; rfl
  unfold noTrapWords; dsimp only [List.foldl, wordStep]; rw [hw]; exact hr

theorem trapSafe_imageOf (mA mE sh : Nat) :
    noTrapWords (imageOf mA mE sh) = true := by
  unfold imageOf
  apply noTrapWords_safe_b3 _ _ _ _ _ rfl rfl
  apply noTrapWords_safe_b3 _ _ _ _ _ rfl rfl
  apply noTrapWords_safe_b2 _ _ _ _ _ rfl rfl
  apply noTrapWords_safe_b3 _ _ _ _ _ rfl rfl
  apply noTrapWords_safe_b2 _ _ _ _ _ rfl rfl
  rfl

theorem inst_eq (mA mE sh : Nat) (hA : mA < 4096) (hE : mE < 4096)
    (hS0 : 0 < sh) (hS : sh < 32) :
    instantiateBytes arm32 template slots [mA, mE, sh] = some (imageOf mA mE sh) := by
  have hA' : Nat.blt mA 4096 = true := blt_of_lt hA
  have hE' : Nat.blt mE 4096 = true := blt_of_lt hE
  have hS0' : Nat.blt 0 sh = true := blt_of_lt hS0
  have hS' : Nat.blt sh 32 = true := blt_of_lt hS
  dsimp only [instantiateBytes, patchAt, arm32, encodeSlot, validVal, template, slots,
    List.length, List.zip, List.zipWith, List.foldl, List.drop, List.take, Nat.beq, cond]
  rw [hA', hE', hS0', hS']
  rfl

def s1 (r : Regs) (mA : Nat) : Regs :=
  { r with pc := 4, r0 := band32 r.r0 (armModImm mA) }

def s2 (r : Regs) (mA mE : Nat) : Regs :=
  let r' := s1 r mA
  { r' with pc := 8, r3 := band32 r'.r1 (armModImm mE) }

def s3 (r : Regs) (mA mE : Nat) : Regs :=
  let r' := s2 r mA mE
  let v := bor32 r'.r3 r'.r0
  { r' with pc := 12, r0 := v, z := Nat.beq v.toNat 0 }

def s4 (r : Regs) (mA mE : Nat) : Regs :=
  { (s3 r mA mE) with pc := 16, r0 := 0 }

def s5 (r : Regs) (mA mE sh : Nat) : Regs :=
  let r' := s4 r mA mE
  { r' with pc := 20, r0 := cond r'.z (lsr32 r'.r1 sh) r'.r0 }

def s6 (r : Regs) (mA mE sh : Nat) : Regs :=
  { (s5 r mA mE sh) with pc := 24 }

def s7 (r : Regs) (mA mE sh : Nat) : Regs :=
  let r' := s6 r mA mE sh
  { r' with pc := 28, r0 := cond r'.z (UInt32.ofNat 1) r'.r0 }

theorem u32_ofNat_u64_ofNat (x : UInt32) : UInt32.ofNat (UInt64.ofNat x.toNat).toNat = x := by
  have h1 : (UInt64.ofNat x.toNat).toNat = x.toNat := by
    change x.toNat % 18446744073709551616 = x.toNat
    exact Nat.mod_eq_of_lt (Nat.lt_trans x.toBitVec.isLt (by decide))
  rw [h1]
  exact UInt32.ofNat_toNat

theorem evalImage_imageOf (r : Regs) (m : Mem) (hpc : r.pc = 0) (mA mE sh : Nat)
    (hA : mA < 4096) (hE : mE < 4096) (hS0 : 0 < sh) (hS : sh < 32) :
    ∃ r' m',
      run 32 (imageOf mA mE sh) (r, m) = .returned r' m' ∧
      cond (validCond r.r0 r.r1 mA mE)
        (r'.r0 = UInt32.ofNat 1 ∧ m' = memWrite m r.r2 (lsr32 r.r1 sh))
        (r'.r0 = 0 ∧ m' = m) := by
  rcases r with ⟨pc, r0, r1, r2, r3, z⟩
  change pc = 0 at hpc
  subst hpc
  let st0 : Regs := ⟨0, r0, r1, r2, r3, z⟩
  have e1 : run 32 (imageOf mA mE sh) (st0, m) = run 31 (imageOf mA mE sh) (s1 st0 mA, m) := by
    apply run_step _ _ _ _ (.andR0Imm12 mA) 4
    · show wrap (decodeInsn (p0Imm mA) (p1Imm 0x00 mA) 0x00 0xe2) = _
      rw [decA mA hA]; rfl
    · rfl
  have e2 : run 31 (imageOf mA mE sh) (s1 st0 mA, m) =
      run 30 (imageOf mA mE sh) (s2 st0 mA mE, m) := by
    apply run_step _ _ _ _ (.andR3R1Imm12 mE) 4
    · show wrap (decodeInsn (p0Imm mE) (p1Imm 0x30 mE) 0x01 0xe2) = _
      rw [decE mE hE]; rfl
    · rfl
  have e3 : run 30 (imageOf mA mE sh) (s2 st0 mA mE, m) =
      run 29 (imageOf mA mE sh) (s3 st0 mA mE, m) := by
    apply run_step _ _ _ _ .orrsR0R3R0 4 <;> rfl
  have e4 : run 29 (imageOf mA mE sh) (s3 st0 mA mE, m) =
      run 28 (imageOf mA mE sh) (s4 st0 mA mE, m) := by
    apply run_step _ _ _ _ .movR0Zero 4 <;> rfl
  have e5 : run 28 (imageOf mA mE sh) (s4 st0 mA mE, m) =
      run 27 (imageOf mA mE sh) (s5 st0 mA mE sh, m) := by
    apply run_step _ _ _ _ (.lsreqR0R1 sh) 4
    · show wrap (decodeInsn (p0Sh 0xa1 sh) (p1Sh 0x01 sh) 0xa0 0x01) = _
      rw [decS sh hS0 hS]; rfl
    · rfl
  have hz : (s5 st0 mA mE sh).z = validCond r0 r1 mA mE := rfl
  cases hv : validCond r0 r1 mA mE
  · -- Predicated-off (`Z = false`): `streq` is a no-op, `moveq` leaves `r0 = 0`
    have hz' : (s5 st0 mA mE sh).z = false := by rw [hz, hv]
    have e6 : run 27 (imageOf mA mE sh) (s5 st0 mA mE sh, m) =
        run 26 (imageOf mA mE sh) (s6 st0 mA mE sh, m) := by
      apply run_step _ _ _ _ .streqR0R2 4
      · rfl
      · unfold evalStep spec evalTree s6; dsimp only; rw [hz']; dsimp only [cond, runEffectTree]; rfl
    have e7 : run 26 (imageOf mA mE sh) (s6 st0 mA mE sh, m) =
        run 25 (imageOf mA mE sh) (s7 st0 mA mE sh, m) := by
      apply run_step _ _ _ _ .moveqR0One 4 <;> rfl
    have e8 : run 25 (imageOf mA mE sh) (s7 st0 mA mE sh, m) =
        .returned (s7 st0 mA mE sh) m := by
      apply run_halt _ _ _ (UInt64.ofNat (s7 st0 mA mE sh).r0.toNat) <;> rfl
    refine ⟨s7 st0 mA mE sh, m, ?_, ?_⟩
    · rw [e1, e2, e3, e4, e5, e6, e7, e8]
    · dsimp only [cond]
      refine ⟨?_, rfl⟩
      unfold s7 s6 s5 s4; dsimp only
      change cond (validCond r0 r1 mA mE) (UInt32.ofNat 1)
        (cond (validCond r0 r1 mA mE) (lsr32 r1 sh) 0) = 0
      rw [hv]; rfl
  · -- Predicated-on (`Z = true`): `streq` writes `lsr32 r1 sh`, `moveq` sets `r0 = 1`
    have hz' : (s5 st0 mA mE sh).z = true := by rw [hz, hv]
    have hr0 : (s5 st0 mA mE sh).r0 = lsr32 r1 sh := by
      unfold s5 s4; dsimp only
      change cond (validCond r0 r1 mA mE) (lsr32 r1 sh) 0 = lsr32 r1 sh
      rw [hv]; rfl
    have hr2 : (s5 st0 mA mE sh).r2 = r2 := rfl
    have e6 : run 27 (imageOf mA mE sh) (s5 st0 mA mE sh, m) =
        run 26 (imageOf mA mE sh) (s6 st0 mA mE sh, memWrite m r2 (lsr32 r1 sh)) := by
      apply run_step _ _ _ _ .streqR0R2 4
      · rfl
      · unfold evalStep spec evalTree wordMem s6; dsimp only
        rw [hz']; dsimp only [cond, runEffectTree]
        rw [hr0, hr2, u32_ofNat_u64_ofNat r2, u32_ofNat_u64_ofNat (lsr32 r1 sh)]
        rfl
    have e7 : run 26 (imageOf mA mE sh) (s6 st0 mA mE sh, memWrite m r2 (lsr32 r1 sh)) =
        run 25 (imageOf mA mE sh) (s7 st0 mA mE sh, memWrite m r2 (lsr32 r1 sh)) := by
      apply run_step _ _ _ _ .moveqR0One 4 <;> rfl
    have e8 : run 25 (imageOf mA mE sh) (s7 st0 mA mE sh, memWrite m r2 (lsr32 r1 sh)) =
        .returned (s7 st0 mA mE sh) (memWrite m r2 (lsr32 r1 sh)) := by
      apply run_halt _ _ _ (UInt64.ofNat (s7 st0 mA mE sh).r0.toNat) <;> rfl
    refine ⟨s7 st0 mA mE sh, memWrite m r2 (lsr32 r1 sh), ?_, ?_⟩
    · rw [e1, e2, e3, e4, e5, e6, e7, e8]
    · dsimp only [cond]
      refine ⟨?_, rfl⟩
      unfold s7 s6 s5 s4; dsimp only
      change cond (validCond r0 r1 mA mE) (UInt32.ofNat 1)
        (cond (validCond r0 r1 mA mE) (lsr32 r1 sh) 0) = UInt32.ofNat 1
      rw [hv]; rfl

def q0 : Img := (⟨0, 0, 0, 0, 0, false⟩, fun _ => 0)

def zcStencil : CertifiedStencil arm32 where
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
    · have ⟨hAES0, hS⟩ := and_true_split hSide
      have ⟨hAE, hS0⟩ := and_true_split hAES0
      have ⟨hA, hE⟩ := and_true_split hAE
      have hA := lt_of_blt hA; have hE := lt_of_blt hE
      have hS0 := lt_of_blt hS0; have hS := lt_of_blt hS
      rw [inst_eq mA mE sh hA hE hS0 hS] at hInst
      cases hInst
      refine ⟨rfl, trapSafe_imageOf mA mE sh, ?_⟩
      intro q hPre _
      rcases q with ⟨r, m⟩
      have ⟨r', m', hRun, hPost⟩ := evalImage_imageOf r m hPre mA mE sh hA hE hS0 hS
      refine ⟨?_, ?_⟩
      · intro hc
        have := sem_to_run (imageOf mA mE sh) 32 (r, m) .faultUB hc
        rw [hRun] at this; cases this
      · intro o hc
        have := sem_to_run (imageOf mA mE sh) 32 (r, m) o hc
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

noncomputable def hwSpec : HwObs arm32 := fun s i => evalStep spec s i ()
theorem hwSpec_refines : HardwareRefinesSpec arm32.spec hwSpec := fun _ _ => ⟨(), trivial, rfl⟩

theorem zc_hw_transfer (p : List Nat) (bytes : List UInt8) (h : StencilSpec zcStencil p bytes) :
    SemRefinesUnder (zcStencil.entryPre p) (zcStencil.sourceSem p) (arm32.hwImageSem hwSpec bytes) :=
  liveJitHardware_transfer zcStencil p bytes hwSpec hwSpec_refines h

theorem zc_hw_transfer_unbounded (p : List Nat) (bytes : List UInt8)
    (h : StencilSpec zcStencil p bytes) (q : Img) (hPre : zcStencil.entryPre p q)
    (hNoUb : ¬ zcStencil.sourceSem p q .faultUB)
    (n : Nat) (o : ExecOutcome Regs Mem) (hRun : hwRunFuel arm32 hwSpec bytes n q = o)
    (hTerm : isDiverged o = false) : zcStencil.sourceSem p q o :=
  liveJitHardware_transfer_unbounded zcStencil p bytes hwSpec hwSpec_refines h q hPre hNoUb n o hRun hTerm

/-! ### Live gate sanity and boundary facts -/

theorem zc_gate_accepts_32_16 : liveJitCheck zcStencil [31, 15, 4] (imageOf 31 15 4) = true := by decide

theorem zc_gate_rejects_flip :
    liveJitCheck zcStencil [31, 15, 4] ((imageOf 31 15 4).set 8 0x01) = false := by decide

theorem zc_gate_rejects_domain :
    liveJitCheck zcStencil [31, 15, 0] (imageOf 31 15 0) = false := by decide

/-- ARM32 A1 `UDF #0` (`0xe7f0_00f0` LE = `[0xf0, 0x00, 0xf0, 0xe7]`). -/
def udfSlab : List UInt8 :=
  [0xf0, 0x00, 0xf0, 0xe7, 0xf0, 0x00, 0xf0, 0xe7,
   0xf0, 0x00, 0xf0, 0xe7, 0xf0, 0x00, 0xf0, 0xe7,
   0xf0, 0x00, 0xf0, 0xe7, 0xf0, 0x00, 0xf0, 0xe7,
   0xf0, 0x00, 0xf0, 0xe7, 0xf0, 0x00, 0xf0, 0xe7]

theorem udfSlab_decode (n : Nat) : decodeTotal (udfSlab.drop n) = .fault .ud := by
  rcases n with
    _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ |
    _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | k
  all_goals first
    | rfl
    | (change decodeTotal (List.drop k []) = .fault .ud; rw [List.drop_nil]; rfl)

theorem udf_image_uncertifiable (S : CertifiedStencil arm32) (p : List Nat) (q : Img)
    (hSide : S.sideCond p = true)
    (hInst : instantiateBytes arm32 S.templateBytes S.slots p = some udfSlab)
    (hPre : S.entryPre p q) (hNoUb : ¬ S.sourceSem p q .faultUB) : False := by
  have hUb : arm32.imageSem udfSlab q .faultUB := by
    show arm32.imageSemFuel udfSlab 32 q .faultUB
    rw [imageSemFuel_succ]; dsimp only [arm32, spec]; rw [udfSlab_decode q.1.pc]
  exact ((S.refines p udfSlab hSide hInst).2.2 q hPre hNoUb).1 hUb

end Experimental.IsaGenericLiveJit.Arm32Stencil
