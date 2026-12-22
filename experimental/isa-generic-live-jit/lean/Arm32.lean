-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

import Experimental.IsaGenericLiveJit.Generic

/-!
Isolated Milestone 3 ARM32 (A32) `PatchableIsa` cartridge.

Instantiates `PatchableIsa` with an 8-constructor fixed-width (4 B) ARM32
subset covering the exact `clang-19 -O2` `zc_validate_pow2` machine-code
stencil (`and r0, r0, #imm12`, `and r3, r1, #imm12`, `orrs r0, r3, r0`,
`mov r0, #0`, predicated `lsreq r0, r1, #sh`, `streq r0, [r2]`, `moveq r0, #1`,
and `bx lr`), real `EffectTree.call (.writeMem ...)` 32-bit memory effects,
`PrefixUniqueDecode`, `Arm32ModImm12` (rotated 8-bit immediate) and
`Arm32Shift5` codecs, and a trap-window scanner rejecting ARM32
`SVC`/`HVC`/`SMC`/`BKPT`/`HLT`.

Strictly isolated: imports only `Experimental.IsaGenericLiveJit.Generic` (never
sibling ISA cartridges).
-/

namespace Experimental.IsaGenericLiveJit.Arm32
open Anneal.Backend Experimental.IsaGenericLiveJit.IsaCore Experimental.IsaGenericLiveJit.Generic

structure Regs where
  pc : Nat
  r0 : UInt32
  r1 : UInt32
  r2 : UInt32
  r3 : UInt32
  z  : Bool

abbrev Mem : Type := UInt32 → UInt32

def memWrite (m : Mem) (addr val : UInt32) : Mem :=
  fun a => cond (Nat.beq a.toNat addr.toNat) val (m a)

inductive Insn where
  | andR0Imm12 (imm12 : Nat)
  | andR3R1Imm12 (imm12 : Nat)
  | orrsR0R3R0
  | movR0Zero
  | lsreqR0R1  (sh : Nat)
  | streqR0R2
  | moveqR0One
  | bxLr

/-- Bitwise AND/OR/shift via `Nat` operations (zero `Quot.sound`). -/
def band32 (a b : UInt32) : UInt32 := UInt32.ofNat (Nat.land a.toNat b.toNat)
def bor32 (a b : UInt32) : UInt32 := UInt32.ofNat (Nat.lor a.toNat b.toNat)
def lsr32 (a : UInt32) (sh : Nat) : UInt32 := UInt32.ofNat (a.toNat / 2 ^ sh)

/-- ARM32 modified 12-bit immediate (`ror32(imm8, 2 * rot)`). -/
def armModImm (imm12 : Nat) : UInt32 :=
  let rot := 2 * ((imm12 / 256) % 16)
  let imm8 := imm12 % 256
  cond (Nat.beq rot 0)
    (UInt32.ofNat imm8)
    (UInt32.ofNat (imm8 / 2 ^ rot + (imm8 % 2 ^ rot) * 2 ^ (32 - rot)))

/-- Field decode for the 8-instruction ARM32 subset from little-endian bytes
`b0..b3`. -/
def decodeInsn (b0 b1 b2 b3 : UInt8) : Option Insn :=
  let n0 := b0.toNat; let n1 := b1.toNat; let n2 := b2.toNat; let n3 := b3.toNat
  -- `and r0, r0, #imm12`: 0xe200_0000 | imm12
  cond (Nat.beq n3 0xe2 && Nat.beq n2 0x00 && Nat.beq (n1 / 16) 0)
    (some (.andR0Imm12 (n0 + (n1 % 16) * 256)))
    -- `and r3, r1, #imm12`: 0xe201_3000 | imm12
    (cond (Nat.beq n3 0xe2 && Nat.beq n2 0x01 && Nat.beq (n1 / 16) 3)
      (some (.andR3R1Imm12 (n0 + (n1 % 16) * 256)))
      -- `orrs r0, r3, r0`: 0xe193_0000
      (cond (Nat.beq n0 0x00 && Nat.beq n1 0x00 && Nat.beq n2 0x93 && Nat.beq n3 0xe1)
        (some .orrsR0R3R0)
        -- `mov r0, #0`: 0xe3a0_0000
        (cond (Nat.beq n0 0x00 && Nat.beq n1 0x00 && Nat.beq n2 0xa0 && Nat.beq n3 0xe3)
          (some .movR0Zero)
          -- `lsreq r0, r1, #sh`: 0x01a0_0021 | (sh << 7)  (1 <= sh < 32)
          (cond (Nat.beq n3 0x01 && Nat.beq n2 0xa0 && Nat.beq (n1 / 16) 0 &&
                 Nat.beq (n0 % 128) 0x21 && Nat.blt 0 ((n0 / 128) + (n1 % 16) * 2))
            (some (.lsreqR0R1 ((n0 / 128) + (n1 % 16) * 2)))
            -- `streq r0, [r2]`: 0x0582_0000
            (cond (Nat.beq n0 0x00 && Nat.beq n1 0x00 && Nat.beq n2 0x82 && Nat.beq n3 0x05)
              (some .streqR0R2)
              -- `moveq r0, #1`: 0x03a0_0001
              (cond (Nat.beq n0 0x01 && Nat.beq n1 0x00 && Nat.beq n2 0xa0 && Nat.beq n3 0x03)
                (some .moveqR0One)
                -- `bx lr`: 0xe12f_ff1e
                (cond (Nat.beq n0 0x1e && Nat.beq n1 0xff && Nat.beq n2 0x2f && Nat.beq n3 0xe1)
                  (some .bxLr)
                  none)))))))

def wrap : Option Insn → DecodeResult Insn
  | some i => .ok i 4
  | none => .fault .ud

/-- Total nested constructor match (zero `_sparseCasesOn`). -/
def decodeTotal (bs : List UInt8) : DecodeResult Insn :=
  match bs with
  | [] => .fault .ud
  | b0 :: t0 => match t0 with
    | [] => .fault .ud
    | b1 :: t1 => match t1 with
      | [] => .fault .ud
      | b2 :: t2 => match t2 with
        | [] => .fault .ud
        | b3 :: _ => wrap (decodeInsn b0 b1 b2 b3)

theorem decodeTotal_cons4 (b0 b1 b2 b3 : UInt8) (r : List UInt8) :
    decodeTotal (b0 :: b1 :: b2 :: b3 :: r) = wrap (decodeInsn b0 b1 b2 b3) := rfl

def evalTree (r : Regs) : Insn → Unit → EffectTree (StepOutcome Regs × List LeakObs)
  | .andR0Imm12 imm12, _ =>
    .pure (.step { r with pc := r.pc + 4, r0 := band32 r.r0 (armModImm imm12) }, [])
  | .andR3R1Imm12 imm12, _ =>
    .pure (.step { r with pc := r.pc + 4, r3 := band32 r.r1 (armModImm imm12) }, [])
  | .orrsR0R3R0, _ =>
    let v := bor32 r.r3 r.r0
    .pure (.step { r with pc := r.pc + 4, r0 := v, z := Nat.beq v.toNat 0 }, [])
  | .movR0Zero, _ =>
    .pure (.step { r with pc := r.pc + 4, r0 := 0 }, [])
  | .lsreqR0R1 sh, _ =>
    let v := cond r.z (lsr32 r.r1 sh) r.r0
    .pure (.step { r with pc := r.pc + 4, r0 := v }, [])
  | .streqR0R2, _ =>
    cond r.z
      (.call (.writeMem (UInt64.ofNat r.r2.toNat) 4 (UInt64.ofNat r.r0.toNat) .plain)
        (fun _ => .pure (.step { r with pc := r.pc + 4 }, [])))
      (.pure (.step { r with pc := r.pc + 4 }, []))
  | .moveqR0One, _ =>
    let v := cond r.z (UInt32.ofNat 1) r.r0
    .pure (.step { r with pc := r.pc + 4, r0 := v }, [])
  | .bxLr, _ =>
    .pure (.halted (UInt64.ofNat r.r0.toNat), [])

def wordMem : MemHandler Mem where
  handle m req := match req with
    | .readMem a _ _ => (UInt64.ofNat (m (UInt32.ofNat a.toNat)).toNat, m)
    | .writeMem a _ v _ => ((), memWrite m (UInt32.ofNat a.toNat) (UInt32.ofNat v.toNat))
    | .lrRead a _ _ => (UInt64.ofNat (m (UInt32.ofNat a.toNat)).toNat, m)
    | .scWrite a _ v _ => (true, memWrite m (UInt32.ofNat a.toNat) (UInt32.ofNat v.toNat))
    | .barrier _ => ((), m)
    | .tlbOp _ _ => ((), m)
    | .cacheOp _ => ((), m)
    | .xret _ => ((), m)
    | .mmioRead _ _ => (0, m)

def familyOf : Insn → FamilyId
  | .andR0Imm12 _ => .baseAlu
  | .andR3R1Imm12 _ => .baseAlu
  | .orrsR0R3R0 => .baseAlu
  | .movR0Zero => .baseAlu
  | .lsreqR0R1 _ => .baseAlu
  | .streqR0R2 => .memLoadStore
  | .moveqR0One => .baseAlu
  | .bxLr => .controlFlow

def opDescOf : Insn → OpDesc
  | .andR0Imm12 _ =>
    { opcodeId := 1, family := .baseAlu, vspTier := .vsp0, ctSafe := true,
      hasUndefFlags := false, isBranch := false, isMem := false, isLockable := false }
  | .andR3R1Imm12 _ =>
    { opcodeId := 2, family := .baseAlu, vspTier := .vsp0, ctSafe := true,
      hasUndefFlags := false, isBranch := false, isMem := false, isLockable := false }
  | .orrsR0R3R0 =>
    { opcodeId := 3, family := .baseAlu, vspTier := .vsp0, ctSafe := true,
      hasUndefFlags := false, isBranch := false, isMem := false, isLockable := false }
  | .movR0Zero =>
    { opcodeId := 4, family := .baseAlu, vspTier := .vsp0, ctSafe := true,
      hasUndefFlags := false, isBranch := false, isMem := false, isLockable := false }
  | .lsreqR0R1 _ =>
    { opcodeId := 5, family := .baseAlu, vspTier := .vsp0, ctSafe := true,
      hasUndefFlags := false, isBranch := false, isMem := false, isLockable := false }
  | .streqR0R2 =>
    { opcodeId := 6, family := .memLoadStore, vspTier := .vsp0, ctSafe := false,
      hasUndefFlags := false, isBranch := false, isMem := true, isLockable := false }
  | .moveqR0One =>
    { opcodeId := 7, family := .baseAlu, vspTier := .vsp0, ctSafe := true,
      hasUndefFlags := false, isBranch := false, isMem := false, isLockable := false }
  | .bxLr =>
    { opcodeId := 8, family := .controlFlow, vspTier := .vsp0, ctSafe := true,
      hasUndefFlags := false, isBranch := true, isMem := false, isLockable := false }

theorem opDesc_coherent : DescCoherent familyOf opDescOf := by
  intro i
  cases i <;> rfl

def spec : IsaSpec Regs Mem Insn Unit where
  decodeTotal := decodeTotal
  opDescOf := opDescOf
  validChoice _ _ _ := True
  choiceNonEmpty _ _ := ⟨(), trivial⟩
  evalTree := evalTree
  memHandler := wordMem

/-! ### Prefix uniqueness (`0` axioms) -/

theorem decodeTotal_ok_shape (bs : List UInt8) (i : Insn) (l : Nat)
    (h : decodeTotal bs = .ok i l) :
    ∃ b0 b1 b2 b3 r, bs = b0 :: b1 :: b2 :: b3 :: r ∧
      decodeInsn b0 b1 b2 b3 = some i ∧ l = 4 := by
  rcases bs with _ | ⟨b0, _ | ⟨b1, _ | ⟨b2, _ | ⟨b3, r⟩⟩⟩⟩
  · cases h
  · cases h
  · cases h
  · cases h
  · rw [decodeTotal_cons4] at h
    cases hd : decodeInsn b0 b1 b2 b3 with
    | none => rw [hd] at h; cases h
    | some i' => rw [hd] at h; cases h; exact ⟨b0, b1, b2, b3, r, rfl, hd, rfl⟩

theorem take4_shape (b0 b1 b2 b3 : UInt8) (bs : List UInt8)
    (h : [b0, b1, b2, b3] = listTake 4 bs) : ∃ r, bs = b0 :: b1 :: b2 :: b3 :: r := by
  rcases bs with _ | ⟨c0, _ | ⟨c1, _ | ⟨c2, _ | ⟨c3, r⟩⟩⟩⟩
  · cases h
  · injection h with _ h; cases h
  · injection h with _ h; injection h with _ h; cases h
  · injection h with _ h; injection h with _ h; injection h with _ h; cases h
  · injection h with h0 h; injection h with h1 h; injection h with h2 h
    injection h with h3 _
    subst h0 h1 h2 h3
    exact ⟨r, rfl⟩

theorem prefixUniq : PrefixUniqueDecode decodeTotal := by
  intro bs1 bs2 insn len h _ ht
  have ⟨b0, b1, b2, b3, r, hbs, hd, hl⟩ := decodeTotal_ok_shape bs1 insn len h
  subst hbs hl
  have ⟨r2, hbs2⟩ := take4_shape b0 b1 b2 b3 bs2 ht
  subst hbs2
  rw [decodeTotal_cons4, hd]
  rfl

/-! ### Patch-slot codecs (`Arm32ModImm12`, `Arm32Shift5`) -/

inductive SlotKind where
  | modImm12
  | shift5

def validVal : SlotKind → Nat → Bool
  | .modImm12, v => Nat.blt v 4096
  | .shift5, v => Nat.blt 0 v && Nat.blt v 32

def p0Imm (v : Nat) : UInt8 := UInt8.ofNat (v % 256)
def p1Imm (b1 : UInt8) (v : Nat) : UInt8 := UInt8.ofNat ((b1.toNat / 16) * 16 + (v / 256) % 16)
def p0Sh (b0 : UInt8) (sh : Nat) : UInt8 := UInt8.ofNat ((b0.toNat % 128) + (sh % 2) * 128)
def p1Sh (b1 : UInt8) (sh : Nat) : UInt8 := UInt8.ofNat ((b1.toNat / 16) * 16 + (sh / 2) % 16)

def encodeSlot (k : SlotKind) (orig : List UInt8) (v : Nat) : Option (List UInt8) :=
  match orig with
  | [] => none
  | b0 :: t0 => match t0 with
    | [] => none
    | b1 :: t1 => match t1 with
      | [] => none
      | b2 :: t2 => match t2 with
        | [] => none
        | b3 :: t3 => match t3 with
          | [] =>
            cond (validVal k v)
              (some (match k with
                | .modImm12 => [p0Imm v, p1Imm b1 v, b2, b3]
                | .shift5 => [p0Sh b0 v, p1Sh b1 v, b2, b3]))
              none
          | _ :: _ => none

theorem encodeLen : ∀ k orig v out, encodeSlot k orig v = some out → out.length = orig.length := by
  intro k orig v out h
  rcases orig with _ | ⟨b0, _ | ⟨b1, _ | ⟨b2, _ | ⟨b3, _ | ⟨b4, r⟩⟩⟩⟩⟩
  · cases h
  · cases h
  · cases h
  · cases h
  · unfold encodeSlot at h; dsimp only at h
    cases hb : validVal k v <;> rw [hb] at h
    · cases h
    · cases h; cases k <;> rfl
  · cases h

/-- 4-byte chunk phase for zero-`_unsafe_rec` ARM32 trap-word scanning. -/
inductive WordPhase where
  | p0
  | p1 (b0 : UInt8)
  | p2 (b0 b1 : UInt8)
  | p3 (b0 b1 b2 : UInt8)
  | bad

def isTrapWord (b0 _b1 b2 b3 : UInt8) : Bool :=
  let condOk := Nat.blt (b3.toNat / 16) 15
  let isSvc := condOk && Nat.beq (b3.toNat % 16) 0x0f
  let b2hi := b2.toNat / 16
  let isSys := condOk && Nat.beq (b3.toNat % 16) 0x01 &&
    Nat.beq (b0.toNat / 16) 0x07 &&
    (Nat.beq b2hi 0 || Nat.beq b2hi 2 || Nat.beq b2hi 4 || Nat.beq b2hi 6)
  isSvc || isSys

def wordStep (st : WordPhase) (b : UInt8) : WordPhase :=
  match st with
  | .p0 => .p1 b
  | .p1 b0 => .p2 b0 b
  | .p2 b0 b1 => .p3 b0 b1 b
  | .p3 b0 b1 b2 => cond (isTrapWord b0 b1 b2 b) .bad .p0
  | .bad => .bad

def wordPhaseOk : WordPhase → Bool
  | .p0 => true
  | .p1 _ => false
  | .p2 _ _ => false
  | .p3 _ _ _ => false
  | .bad => false

/-- Structural 4-byte word trap scan rejecting misaligned lengths and ARM32
`SVC`/`HVC`/`SMC`/`BKPT`/`HLT` instructions (`0` `._unsafe_rec`). -/
def noTrapWords (bs : List UInt8) : Bool :=
  wordPhaseOk (bs.foldl wordStep .p0)

abbrev Img : Type := Regs × Mem

noncomputable def runStep (bytes : List UInt8) (k : Img → ExecOutcome Regs Mem) (s : Img) :
    ExecOutcome Regs Mem :=
  match decodeTotal (bytes.drop s.1.pc) with
  | .fault _ => .faultUB
  | .ok i _ =>
    match (evalStep spec s i ()).1 with
    | .step s' => k s'
    | .halted _ => .returned s.1 s.2
    | .trap _ => .aborted s.2
    | .fault _ => .faultUB

noncomputable def run (fuel : Nat) (bytes : List UInt8) : Img → ExecOutcome Regs Mem :=
  @Nat.rec (fun _ => Img → ExecOutcome Regs Mem) (fun _ => .diverged)
    (fun _ ih => runStep bytes ih) fuel

abbrev arm32 : PatchableIsa where
  Regs := Regs
  Mem := Mem
  Insn := Insn
  Choice := Unit
  SlotKind := SlotKind
  HoleVal := Nat
  CfiCfg := Unit
  spec := spec
  prefixUniq := prefixUniq
  slotWidth _ := 4
  slotAlign _ := 4
  encodeSlot := encodeSlot
  encodeLen := encodeLen
  trapSafe _ bytes _ := noTrapWords bytes
  cfiHeader _ _ := true
  pcOf r := r.pc
  fuelOf bytes := bytes.length

theorem sem_to_run (bytes : List UInt8) :
    ∀ n s o, arm32.imageSemFuel bytes n s o → run n bytes s = o := by
  intro n
  induction n with
  | zero => intro s o h; have h' : o = .diverged := h; exact h'.symm
  | succ n ih =>
    intro s o h
    have h' := h
    rw [imageSemFuel_succ] at h'
    show (match arm32.spec.decodeTotal (bytes.drop (arm32.pcOf s.1)) with
      | .fault _ => .faultUB
      | .ok i _ =>
        match (evalStep arm32.spec s i ()).1 with
        | .step s' => run n bytes s'
        | .halted _ => .returned s.1 s.2
        | .trap _ => .aborted s.2
        | .fault _ => .faultUB) = o
    revert h'
    cases arm32.spec.decodeTotal (bytes.drop (arm32.pcOf s.1)) with
    | fault k => intro hc; exact hc.symm
    | ok i l =>
      intro ⟨c, _, hc⟩
      cases c
      revert hc
      dsimp only
      cases (evalStep arm32.spec s i ()).1 with
      | step s' => intro hc; exact ih s' o hc
      | halted v => intro hc; exact hc.symm
      | trap t => intro hc; exact hc.symm
      | fault k => intro hc; exact hc.symm

theorem run_step (n : Nat) (bytes : List UInt8) (s s' : Img) (i : Insn) (l : Nat)
    (hd : decodeTotal (bytes.drop s.1.pc) = .ok i l)
    (he : (evalStep spec s i ()).1 = .step s') : run (n + 1) bytes s = run n bytes s' := by
  show runStep bytes (run n bytes) s = _
  unfold runStep
  rw [hd]; dsimp only; rw [he]

theorem run_halt (n : Nat) (bytes : List UInt8) (s : Img) (v : UInt64)
    (hd : decodeTotal (bytes.drop s.1.pc) = .ok .bxLr 4)
    (he : (evalStep spec s .bxLr ()).1 = .halted v) : run (n + 1) bytes s = .returned s.1 s.2 := by
  show runStep bytes (run n bytes) s = _
  unfold runStep
  rw [hd]; dsimp only; rw [he]

end Experimental.IsaGenericLiveJit.Arm32
