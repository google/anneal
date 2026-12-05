-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

import Experimental.IsaGenericLiveJit.Generic

/-!
Isolated Milestone 3 AArch64 `PatchableIsa` cartridge.

Instantiates `PatchableIsa` with a 9-constructor fixed-width (4 B) AArch64
subset covering the exact `clang-19 -O2` `zc_validate_pow2` machine-code
stencil (`tst w0, #mask`, `mov w0, wzr`, `b.ne`, `and x8, x1, #mask`,
`cbnz x8`, `lsr x8, x1, #sh`, `mov w0, #1`, `str x8, [x2]`, `ret`), real
`EffectTree.call (.writeMem ...)` memory effects, `PrefixUniqueDecode`,
contiguous power-of-two `AArch64Bitmask13` and `AArch64Shift6` codecs, and a
trap-window scanner rejecting AArch64 `SVC`/`HVC`/`SMC`/`BRK`/`HLT` words.

Strictly isolated: imports only `Experimental.IsaGenericLiveJit.Generic` (never
sibling ISA cartridges).
-/

namespace Experimental.IsaGenericLiveJit.AArch64
open Anneal.Backend Experimental.IsaGenericLiveJit.IsaCore Experimental.IsaGenericLiveJit.Generic

structure Regs where
  pc : Nat
  x0 : UInt64
  x1 : UInt64
  x2 : UInt64
  x8 : UInt64
  z  : Bool

abbrev Mem : Type := UInt64 → UInt64

def memWrite (m : Mem) (addr val : UInt64) : Mem :=
  fun a => cond (Nat.beq a.toNat addr.toNat) val (m a)

inductive Insn where
  | tstW0Bitmask (imms : Nat)
  | movW0Wzr
  | bneRel       (bytes : Nat)
  | andX8X1Mask  (imms : Nat)
  | cbnzX8Rel    (bytes : Nat)
  | lsrX8X1      (sh : Nat)
  | movW0One
  | strX8X2
  | ret

/-- Bitwise AND / low-32 mask via `Nat.land` (zero `Quot.sound`). -/
def band64 (a b : UInt64) : UInt64 := UInt64.ofNat (Nat.land a.toNat b.toNat)
def zext32 (a : UInt64) : UInt64 := UInt64.ofNat (a.toNat % 4294967296)

/-- Contiguous low-bit mask decoded from `immr = 0, imms` (`2^(imms+1) - 1`). -/
def lowMask (imms : Nat) : UInt64 := UInt64.ofNat (2 ^ (imms + 1) - 1)

/-- Field decode for the 9-instruction AArch64 subset from little-endian bytes
`b0..b3`. -/
def decodeInsn (b0 b1 b2 b3 : UInt8) : Option Insn :=
  let n0 := b0.toNat; let n1 := b1.toNat; let n2 := b2.toNat; let n3 := b3.toNat
  -- `tst w0, #mask`: 0x7200_001f | (imms << 10)  (N=0, immr=0, imms < 31)
  cond (Nat.beq n3 0x72 && Nat.beq n2 0x00 && Nat.beq n0 0x1f &&
        Nat.beq (n1 % 4) 0 && Nat.blt (n1 / 4) 31)
    (some (.tstW0Bitmask (n1 / 4)))
    -- `mov w0, wzr`: 0x2a1f_03e0
    (cond (Nat.beq n0 0xe0 && Nat.beq n1 0x03 && Nat.beq n2 0x1f && Nat.beq n3 0x2a)
      (some .movW0Wzr)
      -- `b.ne +imm19*4`: 0x5400_0001 | ((imm19 & 0x7f) << 5)
      (cond (Nat.beq n3 0x54 && Nat.beq n2 0x00 && Nat.beq n1 0x00 &&
             Nat.beq (n0 % 32) 1)
        (some (.bneRel ((n0 / 32) * 4)))
        -- `and x8, x1, #mask`: 0x9240_0028 | (imms << 10), N=1, imms < 63
        (cond (Nat.beq n3 0x92 && Nat.beq n2 0x40 && Nat.beq n0 0x28 &&
               Nat.beq (n1 % 4) 0 && Nat.blt (n1 / 4) 63)
          (some (.andX8X1Mask (n1 / 4)))
          -- `cbnz x8, +imm19*4`: 0xb500_0008 | ((imm19 & 0x7f) << 5)
          (cond (Nat.beq n3 0xb5 && Nat.beq n2 0x00 && Nat.beq n1 0x00 &&
                 Nat.beq (n0 % 32) 8)
            (some (.cbnzX8Rel ((n0 / 32) * 4)))
            -- `lsr x8, x1, #sh`: 0xd340_fc28 | (sh << 16) (sh < 64)
            (cond (Nat.beq n3 0xd3 && Nat.beq n1 0xfc && Nat.beq n0 0x28 &&
                   Nat.beq (n2 / 64) 1)
              (some (.lsrX8X1 (n2 % 64)))
              -- `mov w0, #1`: 0x5280_0020
              (cond (Nat.beq n0 0x20 && Nat.beq n1 0x00 && Nat.beq n2 0x80 && Nat.beq n3 0x52)
                (some .movW0One)
                -- `str x8, [x2]`: 0xf900_0048
                (cond (Nat.beq n0 0x48 && Nat.beq n1 0x00 && Nat.beq n2 0x00 && Nat.beq n3 0xf9)
                  (some .strX8X2)
                  -- `ret`: 0xd65f_03c0
                  (cond (Nat.beq n0 0xc0 && Nat.beq n1 0x03 && Nat.beq n2 0x5f && Nat.beq n3 0xd6)
                    (some .ret)
                    none))))))))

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
  | .tstW0Bitmask imms, _ =>
    let v := band64 (zext32 r.x0) (lowMask imms)
    .pure (.step { r with pc := r.pc + 4, z := Nat.beq v.toNat 0 }, [])
  | .movW0Wzr, _ =>
    .pure (.step { r with pc := r.pc + 4, x0 := 0 }, [])
  | .bneRel bytes, _ =>
    let nextPc := cond r.z (r.pc + 4) (r.pc + bytes)
    .pure (.step { r with pc := nextPc }, [])
  | .andX8X1Mask imms, _ =>
    let v := band64 r.x1 (lowMask imms)
    .pure (.step { r with pc := r.pc + 4, x8 := v }, [])
  | .cbnzX8Rel bytes, _ =>
    let nextPc := cond (Nat.beq r.x8.toNat 0) (r.pc + 4) (r.pc + bytes)
    .pure (.step { r with pc := nextPc }, [])
  | .lsrX8X1 sh, _ =>
    let v := r.x1 >>> UInt64.ofNat (sh % 64)
    .pure (.step { r with pc := r.pc + 4, x8 := v }, [])
  | .movW0One, _ =>
    .pure (.step { r with pc := r.pc + 4, x0 := 1 }, [])
  | .strX8X2, _ =>
    .call (.writeMem r.x2 8 r.x8 .plain)
      (fun _ => .pure (.step { r with pc := r.pc + 4 }, []))
  | .ret, _ =>
    .pure (.halted r.x0, [])

def wordMem : MemHandler Mem where
  handle m req := match req with
    | .readMem a _ _ => (m a, m)
    | .writeMem a _ v _ => ((), memWrite m a v)
    | .lrRead a _ _ => (m a, m)
    | .scWrite a _ v _ => (true, memWrite m a v)
    | .barrier _ => ((), m)
    | .tlbOp _ _ => ((), m)
    | .cacheOp _ => ((), m)
    | .xret _ => ((), m)
    | .mmioRead _ _ => (0, m)

def familyOf : Insn → FamilyId
  | .tstW0Bitmask _ => .baseAlu
  | .movW0Wzr => .baseAlu
  | .bneRel _ => .controlFlow
  | .andX8X1Mask _ => .baseAlu
  | .cbnzX8Rel _ => .controlFlow
  | .lsrX8X1 _ => .baseAlu
  | .movW0One => .baseAlu
  | .strX8X2 => .memLoadStore
  | .ret => .controlFlow

def opDescOf : Insn → OpDesc
  | .tstW0Bitmask _ =>
    { opcodeId := 1, family := .baseAlu, vspTier := .vsp0, ctSafe := true,
      hasUndefFlags := false, isBranch := false, isMem := false, isLockable := false }
  | .movW0Wzr =>
    { opcodeId := 2, family := .baseAlu, vspTier := .vsp0, ctSafe := true,
      hasUndefFlags := false, isBranch := false, isMem := false, isLockable := false }
  | .bneRel _ =>
    { opcodeId := 3, family := .controlFlow, vspTier := .vsp0, ctSafe := false,
      hasUndefFlags := false, isBranch := true, isMem := false, isLockable := false }
  | .andX8X1Mask _ =>
    { opcodeId := 4, family := .baseAlu, vspTier := .vsp0, ctSafe := true,
      hasUndefFlags := false, isBranch := false, isMem := false, isLockable := false }
  | .cbnzX8Rel _ =>
    { opcodeId := 5, family := .controlFlow, vspTier := .vsp0, ctSafe := false,
      hasUndefFlags := false, isBranch := true, isMem := false, isLockable := false }
  | .lsrX8X1 _ =>
    { opcodeId := 6, family := .baseAlu, vspTier := .vsp0, ctSafe := true,
      hasUndefFlags := false, isBranch := false, isMem := false, isLockable := false }
  | .movW0One =>
    { opcodeId := 7, family := .baseAlu, vspTier := .vsp0, ctSafe := true,
      hasUndefFlags := false, isBranch := false, isMem := false, isLockable := false }
  | .strX8X2 =>
    { opcodeId := 8, family := .memLoadStore, vspTier := .vsp0, ctSafe := true,
      hasUndefFlags := false, isBranch := false, isMem := true, isLockable := false }
  | .ret =>
    { opcodeId := 9, family := .controlFlow, vspTier := .vsp0, ctSafe := true,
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

/-! ### Patch-slot codecs (`AArch64Bitmask13` low-mask & `AArch64Shift6`) -/

inductive SlotKind where
  | bitmaskLow   -- `imms ∈ 0..30` (mask `2^(imms+1) - 1`; 31 is UNALLOCATED)
  | shift6       -- `sh ∈ 0..63` (`ubfm` `immr = sh`)

def bound : SlotKind → Nat
  | .bitmaskLow => 31
  | .shift6 => 64

/-- Patch `imms` (bits `[15:10]`, preserving bits `[9:8]` in `b1`). -/
def p1Mask (b1 : UInt8) (imms : Nat) : UInt8 := UInt8.ofNat ((imms % 64) * 4 + b1.toNat % 4)

/-- Patch `immr` (bits `[21:16]`, preserving `N` bit `[22]` in `b2`). -/
def p2Shift (b2 : UInt8) (sh : Nat) : UInt8 := UInt8.ofNat ((b2.toNat / 64) * 64 + sh % 64)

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
            cond (Nat.blt v (bound k))
              (some (match k with
                | .bitmaskLow => [b0, p1Mask b1 v, b2, b3]
                | .shift6 => [b0, b1, p2Shift b2 v, b3]))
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
    cases hb : Nat.blt v (bound k) <;> rw [hb] at h
    · cases h
    · cases h; cases k <;> rfl
  · cases h

/-- 4-byte chunk phase for zero-`_unsafe_rec` AArch64 trap-word scanning. -/
inductive WordPhase where
  | p0
  | p1 (b0 : UInt8)
  | p2 (b0 b1 : UInt8)
  | p3 (b0 b1 b2 : UInt8)
  | bad

def isTrapWord (_b0 _b1 b2 b3 : UInt8) : Bool :=
  Nat.beq b3.toNat 0xd4 && Nat.blt b2.toNat 0x60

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

/-- Structural 4-byte word trap scan rejecting misaligned lengths and AArch64
`SVC`/`HVC`/`SMC`/`BRK`/`HLT` (`0xd400_0000 .. 0xd45f_ffff`, zero
`._unsafe_rec`). -/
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

abbrev aarch64 : PatchableIsa where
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
    ∀ n s o, aarch64.imageSemFuel bytes n s o → run n bytes s = o := by
  intro n
  induction n with
  | zero => intro s o h; have h' : o = .diverged := h; exact h'.symm
  | succ n ih =>
    intro s o h
    have h' := h
    rw [imageSemFuel_succ] at h'
    show (match aarch64.spec.decodeTotal (bytes.drop (aarch64.pcOf s.1)) with
      | .fault _ => .faultUB
      | .ok i _ =>
        match (evalStep aarch64.spec s i ()).1 with
        | .step s' => run n bytes s'
        | .halted _ => .returned s.1 s.2
        | .trap _ => .aborted s.2
        | .fault _ => .faultUB) = o
    revert h'
    cases aarch64.spec.decodeTotal (bytes.drop (aarch64.pcOf s.1)) with
    | fault k => intro hc; exact hc.symm
    | ok i l =>
      intro ⟨c, _, hc⟩
      cases c
      revert hc
      dsimp only
      cases (evalStep aarch64.spec s i ()).1 with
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
    (hd : decodeTotal (bytes.drop s.1.pc) = .ok .ret 4)
    (he : (evalStep spec s .ret ()).1 = .halted v) : run (n + 1) bytes s = .returned s.1 s.2 := by
  show runStep bytes (run n bytes) s = _
  unfold runStep
  rw [hd]; dsimp only; rw [he]

end Experimental.IsaGenericLiveJit.AArch64
