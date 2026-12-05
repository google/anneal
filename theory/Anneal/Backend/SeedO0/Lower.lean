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
public import Anneal.Backend.SeedO0.Core

public section

/-!
# Total `-O0` Lowerer and Lockstep Simulation (`Anneal.Backend.SeedO0.Lower`)

Pass-1-pure (`prelude` + locked `Init.*` + `Anneal.InitLemmas`, zero `sorryAx`,
zero `._unsafe_rec`, zero `_sparseCasesOn`, axioms `⊆ {propext}`) total `-O0`
SSA-to-machine code generator and exact semantic preservation proofs:

1. **Total `-O0` Lowerer (`lowerO0Inst`, `lowerO0Insts`, `lowerO0Term`,
   `lowerO0Block`, `lowerO0Prog`):** Deterministic stack-slot code generator
   with zero failure paths (`O0SsaProg → O0MachProg`).
2. **Instruction & Block Simulation (`lowerO0Inst_simulates`,
   `lowerO0Insts_simulates`, `findO0MachBlock_lowerO0Blocks`):** Proves that
   every lowered instruction sequence either traps with the exact same code or
   steps to a machine state whose `slots` equal the updated SSA register file.
3. **Whole-Program Semantic Preservation (`lowerO0Prog_preserves_eval_state`,
   `lowerO0Prog_preserves_eval`):** Proves exact equality between
   `evalO0MachFuel (lowerO0Prog prog) fuel label st` and
   `evalO0SsaFuel prog fuel label st.slots` for arbitrary fuel, basic-block
   graphs, and initial register/slot files.
-/

namespace Anneal.Backend.SeedO0

open Anneal.InitLemmas

/-! ## 1. Total `-O0` Instruction, Block, and Program Lowerer -/

/-- Lowers a single `O0SsaInst` into a sequence of stack-slot machine ops. -/
@[expose] def lowerO0Inst (inst : O0SsaInst) : List O0MachOp :=
  let dst := inst.dst
  match inst.op with
  | .const64 val => [.movImmR0 val, .spillR0 dst]
  | .copy src => [.reloadR0 src, .spillR0 dst]
  | .add lhs rhs =>
    [.reloadR0 lhs, .reloadR1 rhs, .addR2R0R1, .spillR2 dst]
  | .sub lhs rhs =>
    [.reloadR0 lhs, .reloadR1 rhs, .subR2R0R1, .spillR2 dst]
  | .mul lhs rhs =>
    [.reloadR0 lhs, .reloadR1 rhs, .mulR2R0R1, .spillR2 dst]
  | .neg src => [.reloadR0 src, .negR2R0, .spillR2 dst]
  | .not src => [.reloadR0 src, .notR2R0, .spillR2 dst]
  | .bitAnd lhs rhs =>
    [.reloadR0 lhs, .reloadR1 rhs, .andR2R0R1, .spillR2 dst]
  | .bitOr lhs rhs =>
    [.reloadR0 lhs, .reloadR1 rhs, .orR2R0R1, .spillR2 dst]
  | .bitXor lhs rhs =>
    [.reloadR0 lhs, .reloadR1 rhs, .xorR2R0R1, .spillR2 dst]
  | .udiv lhs rhs trapCode =>
    [.reloadR0 lhs, .reloadR1 rhs, .udivR2R0R1 trapCode, .spillR2 dst]

/-- Lowers a list of `O0SsaInst`s by concatenation via `List.foldr` (`0`
`._unsafe_rec`). -/
@[expose] noncomputable def lowerO0Insts (insts : List O0SsaInst) : List O0MachOp :=
  List.foldr (fun inst acc => lowerO0Inst inst ++ acc) [] insts

theorem lowerO0Insts_cons (inst : O0SsaInst) (rest : List O0SsaInst) :
    lowerO0Insts (inst :: rest) = lowerO0Inst inst ++ lowerO0Insts rest := rfl

/-- Lowers an `O0SsaTerm` to its stack-slot `O0MachTerm` counterpart. -/
@[expose] def lowerO0Term : O0SsaTerm → O0MachTerm
  | .ret src => .retSlot src
  | .trap code => .trap code
  | .jmp target => .jmp target
  | .brNz cond tNz tZ => .brSlotNz cond tNz tZ
  | .trapIfZero cond code cont => .trapIfSlotZero cond code cont

/-- Lowers one `O0SsaBlock` into an `O0MachBlock`. -/
@[expose] noncomputable def lowerO0Block (b : O0SsaBlock) : O0MachBlock :=
  { label := b.label
  , ops := lowerO0Insts b.insts
  , term := lowerO0Term b.term }

/-- Lowers a list of `O0SsaBlock`s via `List.foldr` (`0` `._unsafe_rec`). -/
@[expose] noncomputable def lowerO0Blocks (blks : List O0SsaBlock) : List O0MachBlock :=
  List.foldr (fun b acc => lowerO0Block b :: acc) [] blks

theorem lowerO0Blocks_cons (b : O0SsaBlock) (rest : List O0SsaBlock) :
    lowerO0Blocks (b :: rest) = lowerO0Block b :: lowerO0Blocks rest := rfl

/-- Total `-O0` program lowerer (`0` failure paths). -/
@[expose] noncomputable def lowerO0Prog (prog : O0SsaProg) : O0MachProg :=
  { entry := prog.entry
  , blocks := lowerO0Blocks prog.blocks }

/-! ## 2. Single-Instruction Simulation -/

/-- Single-instruction simulation: executing `lowerO0Inst inst` from any
`st : O0MachState` matches `evalO0SsaOp st.slots inst.op`, either trapping with
the identical code or updating `st1.slots = writeSlot st.slots inst.dst val`. -/
theorem lowerO0Inst_simulates (inst : O0SsaInst) (st : O0MachState) :
    match evalO0SsaOp st.slots inst.op with
    | .inl code => execO0MachOps (lowerO0Inst inst) st = .inl code
    | .inr val =>
      ∃ st1,
        execO0MachOps (lowerO0Inst inst) st = .inr st1 ∧
        st1.slots = writeSlot st.slots inst.dst val := by
  cases st with
  | mk r0 r1 r2 slots =>
    cases inst with
    | mk dst op =>
      cases op with
      | const64 _ => exact ⟨_, rfl, rfl⟩
      | copy _ => exact ⟨_, rfl, rfl⟩
      | add _ _ => exact ⟨_, rfl, rfl⟩
      | sub _ _ => exact ⟨_, rfl, rfl⟩
      | mul _ _ => exact ⟨_, rfl, rfl⟩
      | neg _ => exact ⟨_, rfl, rfl⟩
      | not _ => exact ⟨_, rfl, rfl⟩
      | bitAnd _ _ =>
        dsimp only [evalO0SsaOp, lowerO0Inst, execO0MachOps, List.foldr,
          stepO0MachOp]
        exact ⟨_, rfl, rfl⟩
      | bitOr _ _ =>
        dsimp only [evalO0SsaOp, lowerO0Inst, execO0MachOps, List.foldr,
          stepO0MachOp]
        exact ⟨_, rfl, rfl⟩
      | bitXor _ _ =>
        dsimp only [evalO0SsaOp, lowerO0Inst, execO0MachOps, List.foldr,
          stepO0MachOp]
        exact ⟨_, rfl, rfl⟩
      | udiv lhs rhs trapCode =>
        dsimp only [evalO0SsaOp, lowerO0Inst, execO0MachOps, List.foldr,
          stepO0MachOp]
        cases Nat.beq (word64 (slots rhs)) 0 with
        | true => rfl
        | false => exact ⟨_, rfl, rfl⟩

/-! ## 3. Multi-Instruction, Block Lookup, and Whole-Program Simulation -/

/-- Multi-instruction simulation across an arbitrary basic-block body. -/
theorem lowerO0Insts_simulates :
    ∀ (insts : List O0SsaInst) (st : O0MachState),
      match execO0SsaInsts insts st.slots with
      | .inl code => execO0MachOps (lowerO0Insts insts) st = .inl code
      | .inr regs1 =>
        ∃ st1,
          execO0MachOps (lowerO0Insts insts) st = .inr st1 ∧
          st1.slots = regs1
  | [], st => ⟨st, rfl, rfl⟩
  | inst :: rest, st => by
    rw [execO0SsaInsts_cons, lowerO0Insts_cons, execO0MachOps_append]
    have hOne := lowerO0Inst_simulates inst st
    cases hOp : evalO0SsaOp st.slots inst.op with
    | inl code =>
      rw [hOp] at hOne
      dsimp only at hOne
      rw [hOne]
    | inr val =>
      rw [hOp] at hOne
      dsimp only at hOne
      cases hOne with
      | intro stMid hMid =>
        rw [hMid.1]
        dsimp only
        have hRest := lowerO0Insts_simulates rest stMid
        rw [hMid.2] at hRest
        exact hRest

/-- Block-lookup commutation: `findO0MachBlock` on `lowerO0Blocks` finds the
exact lowered block. -/
theorem findO0MachBlock_lowerO0Blocks (label : Nat) :
    ∀ (blks : List O0SsaBlock),
      findO0MachBlock label (lowerO0Blocks blks) =
        match findO0SsaBlock label blks with
        | none => none
        | some b => some (lowerO0Block b)
  | [] => rfl
  | b :: rest => by
    rw [lowerO0Blocks_cons, findO0MachBlock_cons, findO0SsaBlock_cons]
    dsimp only [lowerO0Block]
    cases Nat.beq b.label label with
    | true => rfl
    | false => exact findO0MachBlock_lowerO0Blocks label rest

theorem lowerO0Prog_blocks (prog : O0SsaProg) :
    (lowerO0Prog prog).blocks = lowerO0Blocks prog.blocks := rfl

theorem ite_bool_false {α : Type} (t e : α) :
    (if false = true then t else e) = e := rfl

/-- Lockstep CFG simulation at arbitrary fuel and machine state `st`. -/
theorem lowerO0Prog_preserves_eval_state (prog : O0SsaProg) :
    ∀ (fuel label : Nat) (st : O0MachState),
      evalO0MachFuel (lowerO0Prog prog) fuel label st =
        evalO0SsaFuel prog fuel label st.slots
  | 0, _, _ => rfl
  | fuel + 1, label, st => by
    rw [evalO0MachFuel_succ, evalO0SsaFuel_succ, lowerO0Prog_blocks,
        findO0MachBlock_lowerO0Blocks label prog.blocks]
    cases findO0SsaBlock label prog.blocks with
    | none => rfl
    | some blk =>
      dsimp only [lowerO0Block]
      have hInsts := lowerO0Insts_simulates blk.insts st
      cases hSsa : execO0SsaInsts blk.insts st.slots with
      | inl code =>
        rw [hSsa] at hInsts
        dsimp only at hInsts
        rw [hInsts]
      | inr regs1 =>
        rw [hSsa] at hInsts
        dsimp only at hInsts
        cases hInsts with
        | intro st1 hSt1 =>
          rw [hSt1.1]
          dsimp only
          cases blk.term with
          | ret src =>
            dsimp only [lowerO0Term]
            rw [hSt1.2]
          | trap code => rfl
          | jmp target =>
            dsimp only [lowerO0Term]
            rw [lowerO0Prog_preserves_eval_state prog fuel target st1, hSt1.2]
          | brNz cond tNz tZ =>
            dsimp only [lowerO0Term]
            rw [hSt1.2,
                lowerO0Prog_preserves_eval_state prog fuel
                  (if Nat.beq (word64 (regs1 cond)) 0 then tZ else tNz) st1,
                hSt1.2]
          | trapIfZero cond code cont =>
            dsimp only [lowerO0Term]
            rw [hSt1.2]
            cases Nat.beq (word64 (regs1 cond)) 0 with
            | true => rfl
            | false =>
              rw [ite_bool_false, ite_bool_false,
                  lowerO0Prog_preserves_eval_state prog fuel cont st1,
                  hSt1.2]

/-- Initial machine state seeding `slots := env` and zeroed scratch registers.
-/
@[expose] def initO0MachState (env : Nat → Nat) : O0MachState :=
  { r0 := 0, r1 := 0, r2 := 0, slots := env }

/-- **Main `-O0` Seed Correctness Theorem (`lowerO0Prog_preserves_eval`):**
For every `prog : O0SsaProg`, `fuel : Nat`, and initial environment
`env : Nat → Nat`, executing `lowerO0Prog prog` from `prog.entry` produces the
exact same `O0Outcome` (`ok`, `trap`, or `exhausted`) as `evalO0SsaFuel`. -/
theorem lowerO0Prog_preserves_eval (prog : O0SsaProg) (fuel : Nat)
    (env : Nat → Nat) :
    evalO0MachFuel (lowerO0Prog prog) fuel prog.entry (initO0MachState env) =
      evalO0SsaFuel prog fuel prog.entry env :=
  lowerO0Prog_preserves_eval_state prog fuel prog.entry (initO0MachState env)

end Anneal.Backend.SeedO0

end
