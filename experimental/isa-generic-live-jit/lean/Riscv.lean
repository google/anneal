-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

import Experimental.IsaGenericLiveJit.Generic

/-!
Concrete Milestone 0 RV64I `PatchableIsa` cartridge.

Instantiates `PatchableIsa` with a 5-constructor stratified RV64I instruction
subset (`andi`, `or_`, `sltiu`, `srli`, `ret`) using real RV64I little-endian
machine encodings, architectural `x0 = 0` hardwiring (RISC-V §2.1), coherent
`OpDesc` metadata, `PrefixUniqueDecode`, `RiscvImm12` / `RiscvShamt` codecs,
and the `sem_to_run` bridge from derived relational `imageSemFuel` to
deterministic execution `run`.

Model scope for Milestone 0: register-only (`Mem = Unit`), deterministic
(`Choice = Unit`), `trapSafe` checks 4-byte length alignment, and `cfiHeader`
is trivially true. Full multi-ISA decoders, memory/branch semantics, trap
windows, and CFI preambles land in subsequent milestones.
-/

namespace Experimental.IsaGenericLiveJit.Riscv
open Anneal.Backend Experimental.IsaGenericLiveJit.IsaCore Experimental.IsaGenericLiveJit.Generic

structure Regs where
  pc : Nat
  x  : Nat → UInt64

inductive Insn where
  | andi  (rd rs1 imm : Nat)
  | or_   (rd rs1 rs2 : Nat)
  | sltiu (rd rs1 imm : Nat)
  | srli  (rd rs1 sh : Nat)
  | ret
  deriving DecidableEq

/-- Sign-extend a 12-bit immediate field to 64 bits. -/
def sext12 (imm : Nat) : UInt64 :=
  cond (Nat.blt imm 2048) (UInt64.ofNat imm) (UInt64.ofNat (imm + (18446744073709551616 - 4096)))

/-- Field decode for the 5-instruction RV64I subset from little-endian bytes
`b0..b3`. -/
def decodeInsn (b0 b1 b2 b3 : UInt8) : Option Insn :=
  let n0 := b0.toNat; let n1 := b1.toNat; let n2 := b2.toNat; let n3 := b3.toNat
  let opc := n0 % 128
  let rd := n0 / 128 + (n1 % 16) * 2
  let f3 := (n1 / 16) % 8
  let rs1 := n1 / 128 + (n2 % 16) * 2
  let imm := n2 / 16 + n3 * 16
  let rs2 := n2 / 16 + (n3 % 2) * 16
  let f7 := n3 / 2
  let sh := n2 / 16 + (n3 % 4) * 16
  let f6 := n3 / 4
  cond (Nat.beq opc 0x13)
    (cond (Nat.beq f3 7) (some (.andi rd rs1 imm))
      (cond (Nat.beq f3 3) (some (.sltiu rd rs1 imm))
        (cond (Nat.beq f3 5 && Nat.beq f6 0) (some (.srli rd rs1 sh)) none)))
    (cond (Nat.beq opc 0x33)
      (cond (Nat.beq f3 6 && Nat.beq f7 0) (some (.or_ rd rs1 rs2)) none)
      (cond (Nat.beq opc 0x67 && Nat.beq rd 0 && Nat.beq f3 0 && Nat.beq rs1 1 &&
             Nat.beq imm 0) (some .ret) none))

def wrap : Option Insn → DecodeResult Insn
  | some i => .ok i 4
  | none => .fault .ud

/-- Total nested constructor match (zero wildcards, zero `_sparseCasesOn`). -/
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

/-- Bitwise AND/OR via `Nat.land`/`Nat.lor` + `UInt64.ofNat` (avoids
`Quot.sound`). -/
def band (a b : UInt64) : UInt64 := UInt64.ofNat (Nat.land a.toNat b.toNat)
def bor (a b : UInt64) : UInt64 := UInt64.ofNat (Nat.lor a.toNat b.toNat)

/-- Architectural RV64I register read: `x0` is hardwired to `0`
(RISC-V §2.1). -/
def regRead (x : Nat → UInt64) (rs : Nat) : UInt64 :=
  cond (Nat.beq rs 0) 0 (x rs)

/-- Architectural RV64I register write: writes to `rd = 0` are ignored. -/
def upd (x : Nat → UInt64) (rd : Nat) (v : UInt64) : Nat → UInt64 :=
  cond (Nat.beq rd 0) x (fun i => cond (Nat.beq i rd) v (x i))

theorem regRead_zero (x : Nat → UInt64) : regRead x 0 = 0 := rfl

theorem upd_zero (x : Nat → UInt64) (v : UInt64) : upd x 0 v = x := rfl

theorem regRead_upd_zero (x : Nat → UInt64) (rd : Nat) (v : UInt64) :
    regRead (upd x rd v) 0 = 0 := rfl

def stepRegs (r : Regs) (rd : Nat) (v : UInt64) : StepOutcome Regs :=
  .step { pc := r.pc + 4, x := upd r.x rd v }

def evalTree (r : Regs) : Insn → Unit → EffectTree (StepOutcome Regs × List LeakObs)
  | .andi rd rs1 imm, _ => .pure (stepRegs r rd (band (regRead r.x rs1) (sext12 imm)), [])
  | .or_ rd rs1 rs2, _ => .pure (stepRegs r rd (bor (regRead r.x rs1) (regRead r.x rs2)), [])
  | .sltiu rd rs1 imm, _ =>
    .pure (stepRegs r rd (cond (decide (regRead r.x rs1 < sext12 imm)) 1 0), [])
  | .srli rd rs1 sh, _ => .pure (stepRegs r rd (regRead r.x rs1 >>> UInt64.ofNat sh), [])
  | .ret, _ => .pure (.halted (regRead r.x 10), [])

def unitMem : MemHandler Unit where
  handle m req := match req with
    | .readMem _ _ _ => ((0 : UInt64), m)
    | .writeMem _ _ _ _ => ((), m)
    | .lrRead _ _ _ => ((0 : UInt64), m)
    | .scWrite _ _ _ _ => (false, m)
    | .barrier _ => ((), m)
    | .tlbOp _ _ => ((), m)
    | .cacheOp _ => ((), m)
    | .xret _ => ((), m)
    | .mmioRead _ _ => ((0 : UInt64), m)

def familyOf : Insn → FamilyId
  | .andi _ _ _ => .baseAlu
  | .or_ _ _ _ => .baseAlu
  | .sltiu _ _ _ => .baseAlu
  | .srli _ _ _ => .baseAlu
  | .ret => .controlFlow

def opDescOf : Insn → OpDesc
  | .andi _ _ _ =>
    { opcodeId := 1, family := .baseAlu, vspTier := .vsp0, ctSafe := true,
      hasUndefFlags := false, isBranch := false, isMem := false, isLockable := false }
  | .or_ _ _ _ =>
    { opcodeId := 2, family := .baseAlu, vspTier := .vsp0, ctSafe := true,
      hasUndefFlags := false, isBranch := false, isMem := false, isLockable := false }
  | .sltiu _ _ _ =>
    { opcodeId := 3, family := .baseAlu, vspTier := .vsp0, ctSafe := true,
      hasUndefFlags := false, isBranch := false, isMem := false, isLockable := false }
  | .srli _ _ _ =>
    { opcodeId := 4, family := .baseAlu, vspTier := .vsp0, ctSafe := true,
      hasUndefFlags := false, isBranch := false, isMem := false, isLockable := false }
  | .ret =>
    { opcodeId := 5, family := .controlFlow, vspTier := .vsp0, ctSafe := true,
      hasUndefFlags := false, isBranch := true, isMem := false, isLockable := false }

theorem opDesc_coherent : DescCoherent familyOf opDescOf := by
  intro i
  cases i <;> rfl

def spec : IsaSpec Regs Unit Insn Unit where
  decodeTotal := decodeTotal
  opDescOf := opDescOf
  validChoice _ _ _ := True
  choiceNonEmpty _ _ := ⟨(), trivial⟩
  evalTree := evalTree
  memHandler := unitMem

/-! ### Prefix uniqueness -/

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

/-! ### Patch-slot codecs (`RiscvImm12`, `RiscvShamt`) -/

inductive SlotKind where
  | imm12
  | shamt6

def bound : SlotKind → Nat
  | .imm12 => 4096
  | .shamt6 => 64

/-- Byte 2 high nibble := `v[3:0]`; low nibble (`rs1[4:1]`) preserved. -/
def p2 (b2 : UInt8) (v : Nat) : UInt8 := UInt8.ofNat ((v % 16) * 16 + b2.toNat % 16)
/-- Byte 3 := `imm[11:4]`. -/
def p3imm (v : Nat) : UInt8 := UInt8.ofNat (v / 16)
/-- Byte 3 low 2 bits := `shamt[5:4]`; `funct6` (bits 7:2) preserved. -/
def p3sh (b3 : UInt8) (v : Nat) : UInt8 := UInt8.ofNat ((b3.toNat / 4) * 4 + (v / 16) % 4)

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
                | .imm12 => [b0, b1, p2 b2 v, p3imm v]
                | .shamt6 => [b0, b1, p2 b2 v, p3sh b3 v]))
              none
          | _ :: _ => none

theorem encodeLen : ∀ k orig v out, encodeSlot k orig v = some out → out.length = orig.length := by
  intro k orig v out h
  rcases orig with _ | ⟨b0, _ | ⟨b1, _ | ⟨b2, _ | ⟨b3, _ | ⟨b4, r⟩⟩⟩⟩⟩
  · cases h
  · cases h
  · cases h
  · cases h
  · unfold encodeSlot at h
    dsimp only at h
    cases hb : Nat.blt v (bound k) <;> rw [hb] at h
    · cases h
    · cases h; cases k <;> rfl
  · cases h

abbrev Img : Type := Regs × Unit

/-- One fetch-decode-execute step; `k` continues from the next state. -/
noncomputable def runStep (bytes : List UInt8) (k : Img → ExecOutcome Regs Unit) (s : Img) :
    ExecOutcome Regs Unit :=
  match decodeTotal (bytes.drop s.1.pc) with
  | .fault _ => .faultUB
  | .ok i _ =>
    match (evalStep spec s i ()).1 with
    | .step s' => k s'
    | .halted _ => .returned s.1 s.2
    | .trap _ => .aborted s.2
    | .fault _ => .faultUB

/-- Fuel-bounded deterministic image execution via `@Nat.rec`
(`0` `._unsafe_rec`). -/
noncomputable def run (fuel : Nat) (bytes : List UInt8) : Img → ExecOutcome Regs Unit :=
  @Nat.rec (fun _ => Img → ExecOutcome Regs Unit) (fun _ => .diverged)
    (fun _ ih => runStep bytes ih) fuel

abbrev rv64 : PatchableIsa where
  Regs := Regs
  Mem := Unit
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
  trapSafe _ bytes _ := Nat.beq (bytes.length % 4) 0
  cfiHeader _ _ := true
  pcOf r := r.pc
  fuelOf bytes := bytes.length

/-- Bridge: derived relational `imageSemFuel` is contained in functional
`run`. -/
theorem sem_to_run (bytes : List UInt8) :
    ∀ n s o, rv64.imageSemFuel bytes n s o → run n bytes s = o := by
  intro n
  induction n with
  | zero => intro s o h; have h' : o = .diverged := h; exact h'.symm
  | succ n ih =>
    intro s o h
    have h' := h
    rw [imageSemFuel_succ] at h'
    show (match rv64.spec.decodeTotal (bytes.drop (rv64.pcOf s.1)) with
      | .fault _ => .faultUB
      | .ok i _ =>
        match (evalStep rv64.spec s i ()).1 with
        | .step s' => run n bytes s'
        | .halted _ => .returned s.1 s.2
        | .trap _ => .aborted s.2
        | .fault _ => .faultUB) = o
    revert h'
    cases rv64.spec.decodeTotal (bytes.drop (rv64.pcOf s.1)) with
    | fault k => intro hc; exact hc.symm
    | ok i l =>
      intro ⟨c, _, hc⟩
      cases c
      revert hc
      dsimp only
      cases (evalStep rv64.spec s i ()).1 with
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

end Experimental.IsaGenericLiveJit.Riscv
