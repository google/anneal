-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

import Experimental.IsaGenericLiveJit.Generic

/-!
Isolated Milestone 3 variable-width x86-64 `PatchableIsa` cartridge.

Instantiates `PatchableIsa` with a 10-constructor variable-width (1/2/3/4/5 B)
x86-64 subset covering the exact `clang-19 -O2` `zc_validate_pow2` machine-code
stencil (`andl`, `movl`, `xorl`, `orq`, `je`, `shrq`, `movq [rdx], rsi`,
`movl $imm32, %eax`, `retq`), real `EffectTree.call (.writeMem ...)` memory
effects, `PrefixUniqueDecode` for variable-length x86 prefixes, `X86Imm8Sx` /
`X86Shift8` codecs, and a trap-window scanner rejecting `syscall` (`0f 05`),
`sysenter` (`0f 34`), and `int 0x80` (`cd 80`).

Strictly isolated: imports only `Experimental.IsaGenericLiveJit.Generic` (never
sibling ISA cartridges).
-/

namespace Experimental.IsaGenericLiveJit.X86_64
open Anneal.Backend Experimental.IsaGenericLiveJit.IsaCore Experimental.IsaGenericLiveJit.Generic

structure Regs where
  pc  : Nat
  rax : UInt64
  rdi : UInt64
  rsi : UInt64
  rdx : UInt64
  rcx : UInt64
  zf  : Bool

abbrev Mem : Type := UInt64 → UInt64

def memWrite (m : Mem) (addr val : UInt64) : Mem :=
  fun a => cond (Nat.beq a.toNat addr.toNat) val (m a)

inductive Insn where
  | andEdiImm8   (imm : Nat)
  | movEcxEsi
  | andEcxImm8   (imm : Nat)
  | xorEaxEax
  | orRcxRdi
  | jeRel8       (disp : Nat)
  | shrRsiImm8   (sh : Nat)
  | movMemRdxRsi
  | movEaxImm32  (imm : Nat)
  | ret

def decode1 (b0 : UInt8) : Option Insn :=
  cond (Nat.beq b0.toNat 0xc3) (some .ret) none

def decode2 (b0 b1 : UInt8) : Option Insn :=
  cond (Nat.beq b0.toNat 0x89 && Nat.beq b1.toNat 0xf1) (some .movEcxEsi)
    (cond (Nat.beq b0.toNat 0x31 && Nat.beq b1.toNat 0xc0) (some .xorEaxEax)
      (cond (Nat.beq b0.toNat 0x74) (some (.jeRel8 b1.toNat)) none))

def decode3 (b0 b1 b2 : UInt8) : Option Insn :=
  cond (Nat.beq b0.toNat 0x83 && Nat.beq b1.toNat 0xe7) (some (.andEdiImm8 b2.toNat))
    (cond (Nat.beq b0.toNat 0x83 && Nat.beq b1.toNat 0xe1) (some (.andEcxImm8 b2.toNat))
      (cond (Nat.beq b0.toNat 0x48 && Nat.beq b1.toNat 0x09 && Nat.beq b2.toNat 0xf9)
        (some .orRcxRdi)
        (cond (Nat.beq b0.toNat 0x48 && Nat.beq b1.toNat 0x89 && Nat.beq b2.toNat 0x32)
          (some .movMemRdxRsi) none)))

def decode4 (b0 b1 b2 b3 : UInt8) : Option Insn :=
  cond (Nat.beq b0.toNat 0x48 && Nat.beq b1.toNat 0xc1 && Nat.beq b2.toNat 0xee)
    (some (.shrRsiImm8 b3.toNat)) none

def decode5 (b0 b1 b2 b3 b4 : UInt8) : Option Insn :=
  cond (Nat.beq b0.toNat 0xb8)
    (some (.movEaxImm32 (b1.toNat + b2.toNat * 256 +
      b3.toNat * 65536 + b4.toNat * 16777216))) none

/-- Variable-width (1..5 B) x86-64 decoder with total nested matches (zero
`_sparseCasesOn`). -/
def decodeTotal : List UInt8 → DecodeResult Insn
  | [] => .fault .ud
  | b0 :: t0 =>
    match decode1 b0 with
    | some i => .ok i 1
    | none => match t0 with
      | [] => .fault .ud
      | b1 :: t1 =>
        match decode2 b0 b1 with
        | some i => .ok i 2
        | none => match t1 with
          | [] => .fault .ud
          | b2 :: t2 =>
            match decode3 b0 b1 b2 with
            | some i => .ok i 3
            | none => match t2 with
              | [] => .fault .ud
              | b3 :: t3 =>
                match decode4 b0 b1 b2 b3 with
                | some i => .ok i 4
                | none => match t3 with
                  | [] => .fault .ud
                  | b4 :: _ =>
                    match decode5 b0 b1 b2 b3 b4 with
                    | some i => .ok i 5
                    | none => .fault .ud

/-- Bitwise AND/OR/zero-ext-32 via `Nat.land`/`Nat.lor` (zero `Quot.sound`). -/
def band64 (a b : UInt64) : UInt64 := UInt64.ofNat (Nat.land a.toNat b.toNat)
def bor64 (a b : UInt64) : UInt64 := UInt64.ofNat (Nat.lor a.toNat b.toNat)
def zext32 (a : UInt64) : UInt64 := UInt64.ofNat (a.toNat % 4294967296)

/-- Sign-extend an 8-bit immediate to 32 bits (zero-extended to 64 bits for
32-bit `andl` destination write). -/
def sext8to32 (imm : Nat) : UInt64 :=
  cond (Nat.blt imm 128) (UInt64.ofNat imm) (UInt64.ofNat (imm + (4294967296 - 256)))

def evalTree (r : Regs) : Insn → Unit → EffectTree (StepOutcome Regs × List LeakObs)
  | .andEdiImm8 imm, _ =>
    let v := band64 (zext32 r.rdi) (sext8to32 imm)
    .pure (.step { r with pc := r.pc + 3, rdi := v, zf := Nat.beq v.toNat 0 }, [])
  | .movEcxEsi, _ =>
    .pure (.step { r with pc := r.pc + 2, rcx := zext32 r.rsi }, [])
  | .andEcxImm8 imm, _ =>
    let v := band64 (zext32 r.rcx) (sext8to32 imm)
    .pure (.step { r with pc := r.pc + 3, rcx := v, zf := Nat.beq v.toNat 0 }, [])
  | .xorEaxEax, _ =>
    .pure (.step { r with pc := r.pc + 2, rax := 0, zf := true }, [])
  | .orRcxRdi, _ =>
    let v := bor64 r.rcx r.rdi
    .pure (.step { r with pc := r.pc + 3, rcx := v, zf := Nat.beq v.toNat 0 }, [])
  | .jeRel8 disp, _ =>
    let d := disp % 256
    let back := 256 - d
    cond (Nat.blt d 128)
      (.pure (.step { r with pc := cond r.zf (r.pc + 2 + d) (r.pc + 2) }, []))
      (cond r.zf
        (cond (Nat.ble back (r.pc + 2))
          (.pure (.step { r with pc := r.pc + 2 - back }, []))
          (.pure (.fault .gp0, [])))
        (.pure (.step { r with pc := r.pc + 2 }, [])))
  | .shrRsiImm8 sh, _ =>
    let cnt := sh % 64
    let v := r.rsi >>> UInt64.ofNat cnt
    let zf' := cond (Nat.beq cnt 0) r.zf (Nat.beq v.toNat 0)
    .pure (.step { r with pc := r.pc + 4, rsi := v, zf := zf' }, [])
  | .movMemRdxRsi, _ =>
    .call (.writeMem r.rdx 8 r.rsi .plain)
      (fun _ => .pure (.step { r with pc := r.pc + 3 }, []))
  | .movEaxImm32 imm, _ =>
    .pure (.step { r with pc := r.pc + 5, rax := UInt64.ofNat imm }, [])
  | .ret, _ =>
    .pure (.halted r.rax, [])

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
  | .andEdiImm8 _ => .baseAlu
  | .movEcxEsi => .baseAlu
  | .andEcxImm8 _ => .baseAlu
  | .xorEaxEax => .baseAlu
  | .orRcxRdi => .baseAlu
  | .jeRel8 _ => .controlFlow
  | .shrRsiImm8 _ => .baseAlu
  | .movMemRdxRsi => .memLoadStore
  | .movEaxImm32 _ => .baseAlu
  | .ret => .controlFlow

def opDescOf : Insn → OpDesc
  | .andEdiImm8 _ =>
    { opcodeId := 1, family := .baseAlu, vspTier := .vsp0, ctSafe := true,
      hasUndefFlags := false, isBranch := false, isMem := false, isLockable := false }
  | .movEcxEsi =>
    { opcodeId := 2, family := .baseAlu, vspTier := .vsp0, ctSafe := true,
      hasUndefFlags := false, isBranch := false, isMem := false, isLockable := false }
  | .andEcxImm8 _ =>
    { opcodeId := 3, family := .baseAlu, vspTier := .vsp0, ctSafe := true,
      hasUndefFlags := false, isBranch := false, isMem := false, isLockable := false }
  | .xorEaxEax =>
    { opcodeId := 4, family := .baseAlu, vspTier := .vsp0, ctSafe := true,
      hasUndefFlags := false, isBranch := false, isMem := false, isLockable := false }
  | .orRcxRdi =>
    { opcodeId := 5, family := .baseAlu, vspTier := .vsp0, ctSafe := true,
      hasUndefFlags := false, isBranch := false, isMem := false, isLockable := false }
  | .jeRel8 _ =>
    { opcodeId := 6, family := .controlFlow, vspTier := .vsp0, ctSafe := false,
      hasUndefFlags := false, isBranch := true, isMem := false, isLockable := false }
  | .shrRsiImm8 _ =>
    { opcodeId := 7, family := .baseAlu, vspTier := .vsp0, ctSafe := true,
      hasUndefFlags := false, isBranch := false, isMem := false, isLockable := false }
  | .movMemRdxRsi =>
    { opcodeId := 8, family := .memLoadStore, vspTier := .vsp0, ctSafe := true,
      hasUndefFlags := false, isBranch := false, isMem := true, isLockable := false }
  | .movEaxImm32 _ =>
    { opcodeId := 9, family := .baseAlu, vspTier := .vsp0, ctSafe := true,
      hasUndefFlags := false, isBranch := false, isMem := false, isLockable := false }
  | .ret =>
    { opcodeId := 10, family := .controlFlow, vspTier := .vsp0, ctSafe := true,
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

/-! ### Variable-width `PrefixUniqueDecode` (`0` axioms) -/

private theorem take1_shape (b0 : UInt8) (bs : List UInt8)
    (h : [b0] = listTake 1 bs) : ∃ r, bs = b0 :: r := by
  rcases bs with _ | ⟨c0, r⟩
  · cases h
  · injection h with h0 _; subst h0; exact ⟨r, rfl⟩

private theorem take2_shape (b0 b1 : UInt8) (bs : List UInt8)
    (h : [b0, b1] = listTake 2 bs) : ∃ r, bs = b0 :: b1 :: r := by
  rcases bs with _ | ⟨c0, _ | ⟨c1, r⟩⟩
  · cases h
  · injection h with _ h; cases h
  · injection h with h0 h; injection h with h1 _; subst h0 h1; exact ⟨r, rfl⟩

private theorem take3_shape (b0 b1 b2 : UInt8) (bs : List UInt8)
    (h : [b0, b1, b2] = listTake 3 bs) : ∃ r, bs = b0 :: b1 :: b2 :: r := by
  rcases bs with _ | ⟨c0, _ | ⟨c1, _ | ⟨c2, r⟩⟩⟩
  · cases h
  · injection h with _ h; cases h
  · injection h with _ h; injection h with _ h; cases h
  · injection h with h0 h; injection h with h1 h; injection h with h2 _
    subst h0 h1 h2; exact ⟨r, rfl⟩

private theorem take4_shape (b0 b1 b2 b3 : UInt8) (bs : List UInt8)
    (h : [b0, b1, b2, b3] = listTake 4 bs) : ∃ r, bs = b0 :: b1 :: b2 :: b3 :: r := by
  rcases bs with _ | ⟨c0, _ | ⟨c1, _ | ⟨c2, _ | ⟨c3, r⟩⟩⟩⟩
  · cases h
  · injection h with _ h; cases h
  · injection h with _ h; injection h with _ h; cases h
  · injection h with _ h; injection h with _ h; injection h with _ h; cases h
  · injection h with h0 h; injection h with h1 h; injection h with h2 h
    injection h with h3 _; subst h0 h1 h2 h3; exact ⟨r, rfl⟩

private theorem take5_shape (b0 b1 b2 b3 b4 : UInt8) (bs : List UInt8)
    (h : [b0, b1, b2, b3, b4] = listTake 5 bs) :
    ∃ r, bs = b0 :: b1 :: b2 :: b3 :: b4 :: r := by
  rcases bs with _ | ⟨c0, _ | ⟨c1, _ | ⟨c2, _ | ⟨c3, _ | ⟨c4, r⟩⟩⟩⟩⟩
  · cases h
  · injection h with _ h; cases h
  · injection h with _ h; injection h with _ h; cases h
  · injection h with _ h; injection h with _ h; injection h with _ h; cases h
  · injection h with _ h; injection h with _ h; injection h with _ h
    injection h with _ h; cases h
  · injection h with h0 h; injection h with h1 h; injection h with h2 h
    injection h with h3 h; injection h with h4 _
    subst h0 h1 h2 h3 h4; exact ⟨r, rfl⟩

theorem decodeTotal_cons (b0 : UInt8) (t0 : List UInt8) :
    decodeTotal (b0 :: t0) =
    match decode1 b0 with
    | some i => .ok i 1
    | none => match t0 with
      | [] => .fault .ud
      | b1 :: t1 =>
        match decode2 b0 b1 with
        | some i => .ok i 2
        | none => match t1 with
          | [] => .fault .ud
          | b2 :: t2 =>
            match decode3 b0 b1 b2 with
            | some i => .ok i 3
            | none => match t2 with
              | [] => .fault .ud
              | b3 :: t3 =>
                match decode4 b0 b1 b2 b3 with
                | some i => .ok i 4
                | none => match t3 with
                  | [] => .fault .ud
                  | b4 :: _ =>
                    match decode5 b0 b1 b2 b3 b4 with
                    | some i => .ok i 5
                    | none => .fault .ud := rfl

theorem prefixUniq : PrefixUniqueDecode decodeTotal := by
  intro bs1 bs2 insn len h _ ht
  rcases bs1 with _ | ⟨b0, t0⟩
  · cases h
  · rw [decodeTotal_cons] at h
    cases h1 : decode1 b0 with
    | some i =>
      rw [h1] at h; cases h
      have ⟨r2, hr2⟩ := take1_shape b0 bs2 ht
      subst hr2; rw [decodeTotal_cons, h1]
    | none =>
      rw [h1] at h; dsimp only at h
      rcases t0 with _ | ⟨b1, t1⟩
      · cases h
      · dsimp only at h
        cases h2 : decode2 b0 b1 with
        | some i =>
          rw [h2] at h; cases h
          have ⟨r2, hr2⟩ := take2_shape b0 b1 bs2 ht
          subst hr2; rw [decodeTotal_cons, h1]; dsimp only; rw [h2]
        | none =>
          rw [h2] at h; dsimp only at h
          rcases t1 with _ | ⟨b2, t2⟩
          · cases h
          · dsimp only at h
            cases h3 : decode3 b0 b1 b2 with
            | some i =>
              rw [h3] at h; cases h
              have ⟨r2, hr2⟩ := take3_shape b0 b1 b2 bs2 ht
              subst hr2
              rw [decodeTotal_cons, h1]; dsimp only; rw [h2]; dsimp only; rw [h3]
            | none =>
              rw [h3] at h; dsimp only at h
              rcases t2 with _ | ⟨b3, t3⟩
              · cases h
              · dsimp only at h
                cases h4 : decode4 b0 b1 b2 b3 with
                | some i =>
                  rw [h4] at h; cases h
                  have ⟨r2, hr2⟩ := take4_shape b0 b1 b2 b3 bs2 ht
                  subst hr2
                  rw [decodeTotal_cons, h1]; dsimp only; rw [h2]; dsimp only
                  rw [h3]; dsimp only; rw [h4]
                | none =>
                  rw [h4] at h; dsimp only at h
                  rcases t3 with _ | ⟨b4, t4⟩
                  · cases h
                  · dsimp only at h
                    cases h5 : decode5 b0 b1 b2 b3 b4 with
                    | some i =>
                      rw [h5] at h; cases h
                      have ⟨r2, hr2⟩ := take5_shape b0 b1 b2 b3 b4 bs2 ht
                      subst hr2
                      rw [decodeTotal_cons, h1]; dsimp only; rw [h2]; dsimp only
                      rw [h3]; dsimp only; rw [h4]; dsimp only; rw [h5]
                    | none => rw [h5] at h; cases h

/-! ### Patch-slot codecs (`X86Imm8Sx`, `X86Shift8`) and trap-window scan -/

inductive SlotKind where
  | imm8sx
  | shift8

def bound : SlotKind → Nat
  | .imm8sx => 128
  | .shift8 => 64

def encodeSlot (k : SlotKind) (orig : List UInt8) (v : Nat) : Option (List UInt8) :=
  match orig with
  | [] => none
  | _ :: t0 => match t0 with
    | [] => cond (Nat.blt v (bound k)) (some [UInt8.ofNat v]) none
    | _ :: _ => none

theorem encodeLen : ∀ k orig v out, encodeSlot k orig v = some out → out.length = orig.length := by
  intro k orig v out h
  rcases orig with _ | ⟨b0, _ | ⟨b1, r⟩⟩
  · cases h
  · unfold encodeSlot at h; dsimp only at h
    cases hb : Nat.blt v (bound k) <;> rw [hb] at h
    · cases h
    · cases h; rfl
  · cases h

/-- 2-byte sliding phase for computable, zero-`_unsafe_rec` pair scanning. -/
inductive PairPhase where
  | start
  | prev (b : UInt8)
  | bad

def isTrapPair (b0 b1 : UInt8) : Bool :=
  (Nat.beq b0.toNat 0x0f && (Nat.beq b1.toNat 0x05 || Nat.beq b1.toNat 0x34)) ||
  (Nat.beq b0.toNat 0xcd && Nat.beq b1.toNat 0x80)

def pairStep (st : PairPhase) (b : UInt8) : PairPhase :=
  match st with
  | .start => .prev b
  | .prev b0 => cond (isTrapPair b0 b) .bad (.prev b)
  | .bad => .bad

def pairPhaseOk : PairPhase → Bool
  | .start => true
  | .prev _ => true
  | .bad => false

/-- Structural byte-pair trap scan rejecting `syscall` (`0f 05`), `sysenter`
(`0f 34`), and `int 0x80` (`cd 80`) (`List.foldl`, zero `._unsafe_rec`). -/
def noTrapBytes (bs : List UInt8) : Bool :=
  pairPhaseOk (bs.foldl pairStep .start)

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

abbrev x86_64 : PatchableIsa where
  Regs := Regs
  Mem := Mem
  Insn := Insn
  Choice := Unit
  SlotKind := SlotKind
  HoleVal := Nat
  CfiCfg := Unit
  spec := spec
  prefixUniq := prefixUniq
  slotWidth _ := 1
  slotAlign _ := 1
  encodeSlot := encodeSlot
  encodeLen := encodeLen
  trapSafe _ bytes _ := noTrapBytes bytes
  cfiHeader _ _ := true
  pcOf r := r.pc
  fuelOf bytes := bytes.length

theorem sem_to_run (bytes : List UInt8) :
    ∀ n s o, x86_64.imageSemFuel bytes n s o → run n bytes s = o := by
  intro n
  induction n with
  | zero => intro s o h; have h' : o = .diverged := h; exact h'.symm
  | succ n ih =>
    intro s o h
    have h' := h
    rw [imageSemFuel_succ] at h'
    show (match x86_64.spec.decodeTotal (bytes.drop (x86_64.pcOf s.1)) with
      | .fault _ => .faultUB
      | .ok i _ =>
        match (evalStep x86_64.spec s i ()).1 with
        | .step s' => run n bytes s'
        | .halted _ => .returned s.1 s.2
        | .trap _ => .aborted s.2
        | .fault _ => .faultUB) = o
    revert h'
    cases x86_64.spec.decodeTotal (bytes.drop (x86_64.pcOf s.1)) with
    | fault k => intro hc; exact hc.symm
    | ok i l =>
      intro ⟨c, _, hc⟩
      cases c
      revert hc
      dsimp only
      cases (evalStep x86_64.spec s i ()).1 with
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
    (hd : decodeTotal (bytes.drop s.1.pc) = .ok .ret 1)
    (he : (evalStep spec s .ret ()).1 = .halted v) : run (n + 1) bytes s = .returned s.1 s.2 := by
  show runStep bytes (run n bytes) s = _
  unfold runStep
  rw [hd]; dsimp only; rw [he]

end Experimental.IsaGenericLiveJit.X86_64
