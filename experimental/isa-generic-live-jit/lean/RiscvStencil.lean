-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

import Experimental.IsaGenericLiveJit.Riscv

/-!
Concrete Milestone 0 RV64I `CertifiedStencil` for a branch-free
`zc_validate_pow2`-shaped layout validation stencil:

    0:  andi  a3, a0, MASK_A    ; slot 0  RiscvImm12  (addr & (align - 1))
    4:  andi  a4, a1, MASK_E    ; slot 4  RiscvImm12  (len  & (elem  - 1))
    8:  or    a3, a3, a4
    12: sltiu a0, a3, 1         ; a0 := (a3 == 0)
    16: srli  a1, a1, SHIFT     ; slot 16 RiscvShamt  (len >> log2(elem))
    20: ret

Also contains end-to-end specializations of the generic gate, fallback, and
bounded/unbounded hardware-transfer theorems, live kernel-evaluated gate sanity
checks, and boundary proofs (`zeros_image_uncertifiable` and slot-validator
rejections).
-/

namespace Experimental.IsaGenericLiveJit.RiscvStencil
open Anneal.Backend Experimental.IsaGenericLiveJit.IsaCore
open Experimental.IsaGenericLiveJit.Generic Experimental.IsaGenericLiveJit.Riscv

def template : List UInt8 :=
  [0x93, 0x76, 0x05, 0x00,   -- andi  a3, a0, 0
   0x13, 0xF7, 0x05, 0x00,   -- andi  a4, a1, 0
   0xB3, 0xE6, 0xE6, 0x00,   -- or    a3, a3, a4
   0x13, 0xB5, 0x16, 0x00,   -- sltiu a0, a3, 1
   0x93, 0xD5, 0x05, 0x00,   -- srli  a1, a1, 0
   0x67, 0x80, 0x00, 0x00]   -- ret

def slots : List (PatchSlotDesc SlotKind) :=
  [⟨0, .imm12⟩, ⟨4, .imm12⟩, ⟨16, .shamt6⟩]

def imageOf (mA mE sh : Nat) : List UInt8 :=
  [0x93, 0x76, p2 0x05 mA, p3imm mA,
   0x13, 0xF7, p2 0x05 mE, p3imm mE,
   0xB3, 0xE6, 0xE6, 0x00,
   0x13, 0xB5, 0x16, 0x00,
   0x93, 0xD5, p2 0x05 sh, p3sh 0x00 sh,
   0x67, 0x80, 0x00, 0x00]

theorem imageOf_length (mA mE sh : Nat) : (imageOf mA mE sh).length = 24 := rfl

/-- Nested full constructor matches (zero `_sparseCasesOn`). -/
def sideCond (p : List Nat) : Bool :=
  match p with
  | [] => false
  | mA :: t0 => match t0 with
    | [] => false
    | mE :: t1 => match t1 with
      | [] => false
      | sh :: t2 => match t2 with
        | [] => Nat.blt mA 2048 && Nat.blt mE 2048 && Nat.blt sh 64
        | _ :: _ => false

def entryPre (_p : List Nat) (q : Img) : Prop := q.1.pc = 0

def okVal (a l mA mE : UInt64) : UInt64 := cond (decide (bor (band a mA) (band l mE) < 1)) 1 0

/-- Bit-level source spec: `a0` holds the validity flag and `a1` holds
`len >> sh`. -/
def sourceSem3 (mA mE sh : Nat) (q : Img) (o : ExecOutcome Regs Unit) : Prop :=
  ∃ r', o = .returned r' () ∧
    r'.x 10 = okVal (q.1.x 10) (q.1.x 11) (sext12 mA) (sext12 mE) ∧
    r'.x 11 = q.1.x 11 >>> UInt64.ofNat sh

def sourceSem (p : List Nat) : Img → ExecOutcome Regs Unit → Prop :=
  match p with
  | [] => fun _ _ => False
  | mA :: t0 => match t0 with
    | [] => fun _ _ => False
    | mE :: t1 => match t1 with
      | [] => fun _ _ => False
      | sh :: t2 => match t2 with
        | [] => sourceSem3 mA mE sh
        | _ :: _ => fun _ _ => False

/-! Slot-decode lemmas: exhaustive over the entire parameter domain
(`decide +kernel`). -/

theorem decA : ∀ m, m < 2048 → decodeInsn 0x93 0x76 (p2 0x05 m) (p3imm m) = some (.andi 13 10 m) := by
  decide +kernel
theorem decE : ∀ m, m < 2048 → decodeInsn 0x13 0xF7 (p2 0x05 m) (p3imm m) = some (.andi 14 11 m) := by
  decide +kernel
theorem decS : ∀ m, m < 64 → decodeInsn 0x93 0xD5 (p2 0x05 m) (p3sh 0x00 m) = some (.srli 11 11 m) := by
  decide +kernel

theorem lt_of_blt {a b : Nat} (h : Nat.blt a b = true) : a < b := Nat.le_of_ble_eq_true h
theorem blt_of_lt {a b : Nat} (h : a < b) : Nat.blt a b = true := Nat.ble_eq_true_of_le h

theorem inst_eq (mA mE sh : Nat) (hA : mA < 2048) (hE : mE < 2048) (hS : sh < 64) :
    instantiateBytes rv64 template slots [mA, mE, sh] = some (imageOf mA mE sh) := by
  have hA' : Nat.blt mA 4096 = true := blt_of_lt (Nat.lt_trans hA (by decide))
  have hE' : Nat.blt mE 4096 = true := blt_of_lt (Nat.lt_trans hE (by decide))
  have hS' : Nat.blt sh 64 = true := blt_of_lt hS
  -- Avoid `simp` (which introduces `funext` / `Quot.sound`); reduce explicitly.
  dsimp only [instantiateBytes, patchAt, rv64, encodeSlot, bound, template, slots,
    List.length, List.zip, List.zipWith, List.foldl, List.drop, List.take, Nat.beq, cond]
  rw [hA', hE', hS']
  rfl

def r1 (r : Regs) (mA : Nat) : Regs := { pc := 4, x := upd r.x 13 (band (r.x 10) (sext12 mA)) }
def r2 (r : Regs) (mA mE : Nat) : Regs :=
  { pc := 8, x := upd (r1 r mA).x 14 (band ((r1 r mA).x 11) (sext12 mE)) }
def r3 (r : Regs) (mA mE : Nat) : Regs :=
  { pc := 12, x := upd (r2 r mA mE).x 13 (bor ((r2 r mA mE).x 13) ((r2 r mA mE).x 14)) }
def r4 (r : Regs) (mA mE : Nat) : Regs :=
  { pc := 16, x := upd (r3 r mA mE).x 10
      (cond (decide ((r3 r mA mE).x 13 < sext12 1)) 1 0) }
def r5 (r : Regs) (mA mE sh : Nat) : Regs :=
  { pc := 20, x := upd (r4 r mA mE).x 11 ((r4 r mA mE).x 11 >>> UInt64.ofNat sh) }

theorem evalImage_imageOf (r : Regs) (hpc : r.pc = 0) (mA mE sh : Nat)
    (hA : mA < 2048) (hE : mE < 2048) (hS : sh < 64) :
    run 24 (imageOf mA mE sh) (r, ()) = .returned (r5 r mA mE sh) () := by
  rcases r with ⟨pc, x⟩
  change pc = 0 at hpc
  subst hpc
  have e1 : run 24 (imageOf mA mE sh) (⟨0, x⟩, ()) = run 23 (imageOf mA mE sh) (r1 ⟨0, x⟩ mA, ()) := by
    apply run_step _ _ _ _ (.andi 13 10 mA) 4
    · show wrap (decodeInsn 0x93 0x76 (p2 0x05 mA) (p3imm mA)) = _
      rw [decA mA hA]; rfl
    · rfl
  have e2 : run 23 (imageOf mA mE sh) (r1 ⟨0, x⟩ mA, ()) =
      run 22 (imageOf mA mE sh) (r2 ⟨0, x⟩ mA mE, ()) := by
    apply run_step _ _ _ _ (.andi 14 11 mE) 4
    · show wrap (decodeInsn 0x13 0xF7 (p2 0x05 mE) (p3imm mE)) = _
      rw [decE mE hE]; rfl
    · rfl
  have e3 : run 22 (imageOf mA mE sh) (r2 ⟨0, x⟩ mA mE, ()) =
      run 21 (imageOf mA mE sh) (r3 ⟨0, x⟩ mA mE, ()) := by
    apply run_step _ _ _ _ (.or_ 13 13 14) 4
    · rfl
    · rfl
  have e4 : run 21 (imageOf mA mE sh) (r3 ⟨0, x⟩ mA mE, ()) =
      run 20 (imageOf mA mE sh) (r4 ⟨0, x⟩ mA mE, ()) := by
    apply run_step _ _ _ _ (.sltiu 10 13 1) 4
    · rfl
    · rfl
  have e5 : run 20 (imageOf mA mE sh) (r4 ⟨0, x⟩ mA mE, ()) =
      run 19 (imageOf mA mE sh) (r5 ⟨0, x⟩ mA mE sh, ()) := by
    apply run_step _ _ _ _ (.srli 11 11 sh) 4
    · show wrap (decodeInsn 0x93 0xD5 (p2 0x05 sh) (p3sh 0x00 sh)) = _
      rw [decS sh hS]; rfl
    · rfl
  have e6 : run 19 (imageOf mA mE sh) (r5 ⟨0, x⟩ mA mE sh, ()) = .returned (r5 ⟨0, x⟩ mA mE sh) () := by
    apply run_halt _ _ _ ((r5 ⟨0, x⟩ mA mE sh).x 10)
    · rfl
    · rfl
  rw [e1, e2, e3, e4, e5, e6]

theorem final_a0 (r : Regs) (mA mE sh : Nat) :
    (r5 r mA mE sh).x 10 = okVal (r.x 10) (r.x 11) (sext12 mA) (sext12 mE) := rfl
theorem final_a1 (r : Regs) (mA mE sh : Nat) :
    (r5 r mA mE sh).x 11 = r.x 11 >>> UInt64.ofNat sh := rfl

def q0 : Img := (⟨0, fun _ => 0⟩, ())

def zcStencil : CertifiedStencil rv64 where
  cfiCfg := ()
  templateBytes := template
  slots := slots
  sideCond := sideCond
  sourceSem := sourceSem
  entryPre := entryPre
  slotsValid := by decide
  headerValid := rfl
  antiVacuity := ⟨[15, 7, 3], imageOf 15 7 3, q0, rfl, rfl, rfl, rfl, fun ⟨_, h, _, _⟩ => nomatch h⟩
  noDiv := by
    intro p q _
    rcases p with _ | ⟨mA, _ | ⟨mE, _ | ⟨sh, _ | ⟨_, _⟩⟩⟩⟩
    · exact fun h => h.elim
    · exact fun h => h.elim
    · exact fun h => h.elim
    · exact fun ⟨_, h, _, _⟩ => nomatch h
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
      refine ⟨rfl, by show Nat.beq ((imageOf mA mE sh).length % 4) 0 = true; rw [imageOf_length]; decide, ?_⟩
      intro q hPre _
      rcases q with ⟨r, u⟩
      cases u
      have hRun : run 24 (imageOf mA mE sh) (r, ()) = .returned (r5 r mA mE sh) () :=
        evalImage_imageOf r hPre mA mE sh hA hE hS
      refine ⟨?_, ?_⟩
      · intro hc
        have := sem_to_run (imageOf mA mE sh) 24 (r, ()) .faultUB hc
        rw [hRun] at this
        cases this
      · intro o hc
        have := sem_to_run (imageOf mA mE sh) 24 (r, ()) o hc
        rw [hRun] at this
        subst this
        exact ⟨r5 r mA mE sh, rfl, final_a0 r mA mE sh, final_a1 r mA mE sh⟩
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

noncomputable def hwSpec : HwObs rv64 := fun s i => evalStep spec s i ()
theorem hwSpec_refines : HardwareRefinesSpec rv64.spec hwSpec := fun _ _ => ⟨(), trivial, rfl⟩

theorem zc_hw_transfer (p : List Nat) (bytes : List UInt8) (h : StencilSpec zcStencil p bytes) :
    SemRefinesUnder (zcStencil.entryPre p) (zcStencil.sourceSem p) (rv64.hwImageSem hwSpec bytes) :=
  liveJitHardware_transfer zcStencil p bytes hwSpec hwSpec_refines h

theorem zc_hw_transfer_unbounded (p : List Nat) (bytes : List UInt8)
    (h : StencilSpec zcStencil p bytes) (q : Img) (hPre : zcStencil.entryPre p q)
    (hNoUb : ¬ zcStencil.sourceSem p q .faultUB)
    (n : Nat) (o : ExecOutcome Regs Unit) (hRun : hwRunFuel rv64 hwSpec bytes n q = o)
    (hTerm : isDiverged o = false) : zcStencil.sourceSem p q o :=
  liveJitHardware_transfer_unbounded zcStencil p bytes hwSpec hwSpec_refines h q hPre hNoUb n o hRun hTerm

/-! ### Live gate sanity and boundary facts -/

theorem zc_gate_accepts : liveJitCheck zcStencil [15, 7, 3] (imageOf 15 7 3) = true := by decide

theorem zc_gate_rejects_flip :
    liveJitCheck zcStencil [15, 7, 3] ((imageOf 15 7 3).set 14 0x26) = false := by decide

theorem zc_gate_rejects_domain :
    liveJitCheck zcStencil [2048, 7, 3] (imageOf 2048 7 3) = false := by decide

def zeros : List UInt8 := List.replicate 24 0

theorem zeros_decode (n : Nat) : decodeTotal (zeros.drop n) = .fault .ud := by
  have : ∀ k : Nat, decodeTotal (List.replicate k (0 : UInt8)) = .fault .ud := by
    intro k
    rcases k with _ | _ | _ | _ | k
    · rfl
    · rfl
    · rfl
    · rfl
    · rfl
  rw [show zeros.drop n = List.replicate (24 - n) 0 from List.drop_replicate]
  exact this _

theorem imageSemFuel_decodeFault {A : PatchableIsa} (bytes : List UInt8) (n : Nat)
    (s : A.Regs × A.Mem) (k : FaultKind)
    (hd : A.spec.decodeTotal (bytes.drop (A.pcOf s.1)) = .fault k) :
    A.imageSemFuel bytes (n + 1) s .faultUB := by
  rw [imageSemFuel_succ, hd]

theorem zeros_imageSem_ub (q : Img) : rv64.imageSem zeros q .faultUB :=
  imageSemFuel_decodeFault (A := rv64) zeros 23 q .ud (zeros_decode q.1.pc)

/-- No stencil with a satisfiable non-UB entry point can certify the
always-UB `zeros` image. -/
theorem zeros_image_uncertifiable (S : CertifiedStencil rv64) (p : List Nat) (q : Img)
    (hSide : S.sideCond p = true)
    (hInst : instantiateBytes rv64 S.templateBytes S.slots p = some zeros)
    (hPre : S.entryPre p q) (hNoUb : ¬ S.sourceSem p q .faultUB) : False :=
  ((S.refines p zeros hSide hInst).2.2 q hPre hNoUb).1 (zeros_imageSem_ub q)

/-- Exact aligned overlap (passes alignment and bounds; fails only
disjointness). -/
theorem overlap_rejected :
    slotsSortedDisjointAligned rv64 24 [⟨0, .imm12⟩, ⟨0, .imm12⟩] = false := by decide

abbrev rv64Align2 : PatchableIsa := { rv64 with slotAlign := fun _ => 2 }

/-- Strict partial overlap with 2-byte alignment (passes alignment and bounds;
fails only disjointness). -/
theorem partial_overlap_rejected :
    slotsSortedDisjointAligned rv64Align2 24 [⟨0, .imm12⟩, ⟨2, .imm12⟩] = false := by decide

theorem misaligned_rejected :
    slotsSortedDisjointAligned rv64 24 [⟨2, .imm12⟩] = false := by decide
theorem oob_rejected :
    slotsSortedDisjointAligned rv64 24 [⟨24, .imm12⟩] = false := by decide
theorem unsorted_rejected :
    slotsSortedDisjointAligned rv64 24 [⟨4, .imm12⟩, ⟨0, .imm12⟩] = false := by decide
theorem real_accepted :
    slotsSortedDisjointAligned rv64 24 slots = true := by decide

end Experimental.IsaGenericLiveJit.RiscvStencil
