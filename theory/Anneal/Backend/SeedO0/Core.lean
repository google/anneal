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
public import Init.Data.Nat.Div.Basic
public import Init.Data.List.Basic
public import Init.Data.Option.Basic
public import Anneal.InitLemmas

public section

/-!
# Zero-TCB `-O0` SSA and Stack-Slot Machine IR (`Anneal.Backend.SeedO0.Core`)

Pass-1-pure (`prelude` + locked `Init.*` + `Anneal.InitLemmas`, zero `sorryAx`,
zero `._unsafe_rec`, zero `_sparseCasesOn`, axioms `⊆ {propext}`) source and
target operational semantics for the total `-O0` fallback code generator:

1. **Source `-O0` SSA IR (`O0SsaOp`, `O0SsaInst`, `O0SsaTerm`, `O0SsaBlock`,
   `O0SsaProg`, `evalO0SsaFuel`):** 64-bit modular arithmetic, bitwise logic,
   checked division (`.udiv`, trapping on divisor `0`), explicit `.trap`,
   unconditional `.jmp`, and conditional `.brNz` / `.trapIfZero`.
2. **Target `-O0` Stack-Slot Machine IR (`O0MachOp`, `O0MachTerm`,
   `O0MachBlock`, `O0MachProg`, `evalO0MachFuel`):** 3-scratch-register
   (`r0`, `r1`, `r2`) stack-frame machine where every SSA virtual register `v`
   maps deterministically to dedicated spill slot `v`.
3. **Slot Non-Interference (`writeSlot_same`, `writeSlot_other`):** Exact
   read-after-write and frame-preservation lemmas for stack spill slots.
-/

namespace Anneal.Backend.SeedO0

open Anneal.InitLemmas

/-! ## 1. 64-Bit Modular Arithmetic and Outcome Algebra -/

/-- Modulus `2^64` for 64-bit machine words. -/
@[expose] def mod64 : Nat := 18446744073709551616

/-- All-ones 64-bit mask `2^64 - 1`. -/
@[expose] def max64 : Nat := 18446744073709551615

@[expose] def word64 (n : Nat) : Nat :=
  Nat.mod n mod64

@[expose] def add64 (a b : Nat) : Nat :=
  word64 (a + b)

@[expose] def sub64 (a b : Nat) : Nat :=
  word64 (mod64 + word64 a - word64 b)

@[expose] def mul64 (a b : Nat) : Nat :=
  word64 (a * b)

@[expose] def neg64 (a : Nat) : Nat :=
  word64 (mod64 - word64 a)

@[expose] def not64 (a : Nat) : Nat :=
  max64 - word64 a

/-- Bitwise binary combiner over `width` bits via `@Nat.rec` (`0`
`._unsafe_rec`). -/
@[expose] def bitCombine (op : Bool → Bool → Bool) (width a0 b0 : Nat) : Nat :=
  @Nat.rec (fun _ => Nat)
    0
    (fun i acc =>
      let p2 := Nat.pow 2 i
      let bitA := Nat.beq (Nat.mod (Nat.div a0 p2) 2) 1
      let bitB := Nat.beq (Nat.mod (Nat.div b0 p2) 2) 1
      let bitOut := if op bitA bitB then p2 else 0
      acc + bitOut)
    width

@[expose] def and64 (a b : Nat) : Nat :=
  bitCombine Bool.and 64 (word64 a) (word64 b)

@[expose] def or64 (a b : Nat) : Nat :=
  bitCombine Bool.or 64 (word64 a) (word64 b)

@[expose] def boolXor (a b : Bool) : Bool :=
  match a, b with
  | true, false => true
  | false, true => true
  | true, true => false
  | false, false => false

@[expose] def xor64 (a b : Nat) : Nat :=
  bitCombine boolXor 64 (word64 a) (word64 b)

/-- Observable execution outcome of a fuel-bounded `-O0` program. -/
inductive O0Outcome where
  | ok (val : Nat)
  | trap (code : Nat)
  | exhausted

@[expose] def O0Outcome.beq : O0Outcome → O0Outcome → Bool
  | .ok v1, .ok v2 => Nat.beq v1 v2
  | .trap c1, .trap c2 => Nat.beq c1 c2
  | .exhausted, .exhausted => true
  | .ok _, .trap _ => false
  | .ok _, .exhausted => false
  | .trap _, .ok _ => false
  | .trap _, .exhausted => false
  | .exhausted, .ok _ => false
  | .exhausted, .trap _ => false

theorem o0Outcome_eq_of_beq :
    ∀ {a b : O0Outcome}, O0Outcome.beq a b = true → a = b
  | .ok v1, .ok v2, h => by
    dsimp only [O0Outcome.beq] at h
    rw [nat_eq_of_beq h]
  | .trap c1, .trap c2, h => by
    dsimp only [O0Outcome.beq] at h
    rw [nat_eq_of_beq h]
  | .exhausted, .exhausted, _ => rfl
  | .ok _, .trap _, h => nomatch h
  | .ok _, .exhausted, h => nomatch h
  | .trap _, .ok _, h => nomatch h
  | .trap _, .exhausted, h => nomatch h
  | .exhausted, .ok _, h => nomatch h
  | .exhausted, .trap _, h => nomatch h

/-- Functional table write used for both SSA register files and stack slots. -/
@[expose] def writeSlot (slots : Nat → Nat) (idx val : Nat) : Nat → Nat :=
  fun k =>
    match Nat.beq k idx with
    | true => val
    | false => slots k

theorem writeSlot_same (slots : Nat → Nat) (idx val : Nat) :
    writeSlot slots idx val idx = val := by
  dsimp only [writeSlot]
  rw [nat_beq_refl]

theorem writeSlot_other (slots : Nat → Nat) {idx k : Nat}
    (hNe : k ≠ idx) (val : Nat) :
    writeSlot slots idx val k = slots k := by
  dsimp only [writeSlot]
  cases hEq : Nat.beq k idx with
  | false => rfl
  | true => exact False.elim (hNe (nat_eq_of_beq hEq))

/-! ## 2. Source `-O0` SSA IR and Operational Semantics -/

/-- Source `-O0` SSA right-hand-side expression (`11` constructors, `0`
`_sparseCasesOn`). -/
inductive O0SsaOp where
  | const64 (val : Nat)
  | copy (src : Nat)
  | add (lhs rhs : Nat)
  | sub (lhs rhs : Nat)
  | mul (lhs rhs : Nat)
  | neg (src : Nat)
  | not (src : Nat)
  | bitAnd (lhs rhs : Nat)
  | bitOr (lhs rhs : Nat)
  | bitXor (lhs rhs : Nat)
  | udiv (lhs rhs : Nat) (trapCode : Nat)

/-- Single `-O0` SSA assignment `dst := op`. -/
structure O0SsaInst where
  dst : Nat
  op : O0SsaOp

/-- Block terminator for `-O0` SSA basic blocks (`5` constructors, `0`
`_sparseCasesOn`). -/
inductive O0SsaTerm where
  | ret (src : Nat)
  | trap (code : Nat)
  | jmp (target : Nat)
  | brNz (cond : Nat) (nonZeroTarget zeroTarget : Nat)
  | trapIfZero (cond : Nat) (trapCode : Nat) (contTarget : Nat)

/-- Basic block in an `O0SsaProg`. -/
structure O0SsaBlock where
  label : Nat
  insts : List O0SsaInst
  term : O0SsaTerm

/-- Complete `-O0` SSA function body. -/
structure O0SsaProg where
  entry : Nat
  blocks : List O0SsaBlock

/-- Result of evaluating one `O0SsaOp`: either `.inr val` or `.inl trapCode`. -/
@[expose] def evalO0SsaOp (regs : Nat → Nat) : O0SsaOp → Sum Nat Nat
  | .const64 val => .inr (word64 val)
  | .copy src => .inr (word64 (regs src))
  | .add lhs rhs => .inr (add64 (regs lhs) (regs rhs))
  | .sub lhs rhs => .inr (sub64 (regs lhs) (regs rhs))
  | .mul lhs rhs => .inr (mul64 (regs lhs) (regs rhs))
  | .neg src => .inr (neg64 (regs src))
  | .not src => .inr (not64 (regs src))
  | .bitAnd lhs rhs => .inr (and64 (regs lhs) (regs rhs))
  | .bitOr lhs rhs => .inr (or64 (regs lhs) (regs rhs))
  | .bitXor lhs rhs => .inr (xor64 (regs lhs) (regs rhs))
  | .udiv lhs rhs trapCode =>
    let d := word64 (regs rhs)
    if Nat.beq d 0 then .inl trapCode
    else .inr (word64 (Nat.div (word64 (regs lhs)) d))

/-- Evaluates a sequence of `O0SsaInst`s via `List.foldr` (`0` `._unsafe_rec`).
-/
@[expose] noncomputable def execO0SsaInsts (insts : List O0SsaInst)
    (regs0 : Nat → Nat) : Sum Nat (Nat → Nat) :=
  List.foldr
    (fun inst ih regs =>
      match evalO0SsaOp regs inst.op with
      | .inl code => .inl code
      | .inr val => ih (writeSlot regs inst.dst val))
    (fun regs => .inr regs)
    insts regs0

theorem execO0SsaInsts_cons (inst : O0SsaInst) (rest : List O0SsaInst)
    (regs : Nat → Nat) :
    execO0SsaInsts (inst :: rest) regs =
      match evalO0SsaOp regs inst.op with
      | .inl code => .inl code
      | .inr val => execO0SsaInsts rest (writeSlot regs inst.dst val) := rfl

/-- Looks up an `O0SsaBlock` by label via `List.foldr` (`0` `._unsafe_rec`). -/
@[expose] noncomputable def findO0SsaBlock (label : Nat)
    (blks : List O0SsaBlock) : Option O0SsaBlock :=
  List.foldr
    (fun b ih =>
      match Nat.beq b.label label with
      | true => some b
      | false => ih)
    none blks

theorem findO0SsaBlock_cons (label : Nat) (b : O0SsaBlock)
    (rest : List O0SsaBlock) :
    findO0SsaBlock label (b :: rest) =
      match Nat.beq b.label label with
      | true => some b
      | false => findO0SsaBlock label rest := rfl

/-- Fuel-bounded `-O0` SSA CFG interpreter via `@Nat.rec` (`0` `._unsafe_rec`).
-/
@[expose] noncomputable def evalO0SsaFuel (prog : O0SsaProg) (fuel : Nat)
    (curLabel0 : Nat) (regs00 : Nat → Nat) : O0Outcome :=
  @Nat.rec (fun _ => Nat → (Nat → Nat) → O0Outcome)
    (fun _ _ => .exhausted)
    (fun _ ih curLabel regs0 =>
      match findO0SsaBlock curLabel prog.blocks with
      | none => .trap 0xDEAD
      | some blk =>
        match execO0SsaInsts blk.insts regs0 with
        | .inl code => .trap code
        | .inr regs1 =>
          match blk.term with
          | .ret src => .ok (word64 (regs1 src))
          | .trap code => .trap code
          | .jmp target => ih target regs1
          | .brNz cond tNz tZ =>
            let next :=
              if Nat.beq (word64 (regs1 cond)) 0 then tZ else tNz
            ih next regs1
          | .trapIfZero cond code cont =>
            if Nat.beq (word64 (regs1 cond)) 0 then .trap code
            else ih cont regs1)
    fuel curLabel0 regs00

theorem evalO0SsaFuel_succ (prog : O0SsaProg) (fuel curLabel : Nat)
    (regs0 : Nat → Nat) :
    evalO0SsaFuel prog (fuel + 1) curLabel regs0 =
      match findO0SsaBlock curLabel prog.blocks with
      | none => .trap 0xDEAD
      | some blk =>
        match execO0SsaInsts blk.insts regs0 with
        | .inl code => .trap code
        | .inr regs1 =>
          match blk.term with
          | .ret src => .ok (word64 (regs1 src))
          | .trap code => .trap code
          | .jmp target => evalO0SsaFuel prog fuel target regs1
          | .brNz cond tNz tZ =>
            let next :=
              if Nat.beq (word64 (regs1 cond)) 0 then tZ else tNz
            evalO0SsaFuel prog fuel next regs1
          | .trapIfZero cond code cont =>
            if Nat.beq (word64 (regs1 cond)) 0 then .trap code
            else evalO0SsaFuel prog fuel cont regs1 := rfl

/-! ## 3. Target `-O0` Stack-Slot Machine IR and Operational Semantics -/

/-- Machine state with 3 physical scratch registers (`r0`, `r1`, `r2`) and a
stack-frame spill-slot file `slots : Nat → Nat`. -/
structure O0MachState where
  r0 : Nat
  r1 : Nat
  r2 : Nat
  slots : Nat → Nat

/-- Stack-allocated `-O0` machine micro-operations (`14` constructors, `0`
`_sparseCasesOn`). Every SSA register `v` lives in stack spill slot `v`. -/
inductive O0MachOp where
  | movImmR0 (imm : Nat)
  | reloadR0 (slot : Nat)
  | reloadR1 (slot : Nat)
  | spillR0 (slot : Nat)
  | spillR2 (slot : Nat)
  | addR2R0R1
  | subR2R0R1
  | mulR2R0R1
  | negR2R0
  | notR2R0
  | andR2R0R1
  | orR2R0R1
  | xorR2R0R1
  | udivR2R0R1 (trapCode : Nat)

/-- Machine block terminator (`5` constructors, `0` `_sparseCasesOn`). -/
inductive O0MachTerm where
  | retSlot (slot : Nat)
  | trap (code : Nat)
  | jmp (target : Nat)
  | brSlotNz (slot : Nat) (nonZeroTarget zeroTarget : Nat)
  | trapIfSlotZero (slot : Nat) (trapCode : Nat) (contTarget : Nat)

/-- Machine basic block in `O0MachProg`. -/
structure O0MachBlock where
  label : Nat
  ops : List O0MachOp
  term : O0MachTerm

/-- Complete `-O0` machine program. -/
structure O0MachProg where
  entry : Nat
  blocks : List O0MachBlock

/-- Executes one `O0MachOp` over `O0MachState`. -/
@[expose] def stepO0MachOp (st : O0MachState) (op : O0MachOp) :
    Sum Nat O0MachState :=
  match st with
  | ⟨r0, r1, r2, slots⟩ =>
    match op with
    | .movImmR0 imm => .inr ⟨imm, r1, r2, slots⟩
    | .reloadR0 slot => .inr ⟨slots slot, r1, r2, slots⟩
    | .reloadR1 slot => .inr ⟨r0, slots slot, r2, slots⟩
    | .spillR0 slot => .inr ⟨r0, r1, r2, writeSlot slots slot (word64 r0)⟩
    | .spillR2 slot => .inr ⟨r0, r1, r2, writeSlot slots slot r2⟩
    | .addR2R0R1 => .inr ⟨r0, r1, add64 r0 r1, slots⟩
    | .subR2R0R1 => .inr ⟨r0, r1, sub64 r0 r1, slots⟩
    | .mulR2R0R1 => .inr ⟨r0, r1, mul64 r0 r1, slots⟩
    | .negR2R0 => .inr ⟨r0, r1, neg64 r0, slots⟩
    | .notR2R0 => .inr ⟨r0, r1, not64 r0, slots⟩
    | .andR2R0R1 => .inr ⟨r0, r1, and64 r0 r1, slots⟩
    | .orR2R0R1 => .inr ⟨r0, r1, or64 r0 r1, slots⟩
    | .xorR2R0R1 => .inr ⟨r0, r1, xor64 r0 r1, slots⟩
    | .udivR2R0R1 trapCode =>
      let d := word64 r1
      if Nat.beq d 0 then .inl trapCode
      else .inr ⟨r0, r1, word64 (Nat.div (word64 r0) d), slots⟩

/-- Executes a list of `O0MachOp`s via `List.foldr` (`0` `._unsafe_rec`). -/
@[expose] noncomputable def execO0MachOps (ops : List O0MachOp)
    (st0 : O0MachState) : Sum Nat O0MachState :=
  List.foldr
    (fun op ih st =>
      match stepO0MachOp st op with
      | .inl code => .inl code
      | .inr st1 => ih st1)
    (fun st => .inr st)
    ops st0

theorem execO0MachOps_cons (op : O0MachOp) (rest : List O0MachOp)
    (st : O0MachState) :
    execO0MachOps (op :: rest) st =
      match stepO0MachOp st op with
      | .inl code => .inl code
      | .inr st1 => execO0MachOps rest st1 := rfl

theorem execO0MachOps_append :
    ∀ (xs ys : List O0MachOp) (st : O0MachState),
      execO0MachOps (xs ++ ys) st =
        match execO0MachOps xs st with
        | .inl code => .inl code
        | .inr st1 => execO0MachOps ys st1
  | [], _, _ => rfl
  | op :: rest, ys, st => by
    rw [List.cons_append, execO0MachOps_cons, execO0MachOps_cons]
    cases stepO0MachOp st op with
    | inl _ => rfl
    | inr st1 => exact execO0MachOps_append rest ys st1

/-- Looks up an `O0MachBlock` by label via `List.foldr` (`0` `._unsafe_rec`). -/
@[expose] noncomputable def findO0MachBlock (label : Nat)
    (blks : List O0MachBlock) : Option O0MachBlock :=
  List.foldr
    (fun b ih =>
      match Nat.beq b.label label with
      | true => some b
      | false => ih)
    none blks

theorem findO0MachBlock_cons (label : Nat) (b : O0MachBlock)
    (rest : List O0MachBlock) :
    findO0MachBlock label (b :: rest) =
      match Nat.beq b.label label with
      | true => some b
      | false => findO0MachBlock label rest := rfl

/-- Fuel-bounded `-O0` machine interpreter via `@Nat.rec` (`0` `._unsafe_rec`).
-/
@[expose] noncomputable def evalO0MachFuel (prog : O0MachProg) (fuel : Nat)
    (curLabel0 : Nat) (st00 : O0MachState) : O0Outcome :=
  @Nat.rec (fun _ => Nat → O0MachState → O0Outcome)
    (fun _ _ => .exhausted)
    (fun _ ih curLabel st0 =>
      match findO0MachBlock curLabel prog.blocks with
      | none => .trap 0xDEAD
      | some blk =>
        match execO0MachOps blk.ops st0 with
        | .inl code => .trap code
        | .inr st1 =>
          match blk.term with
          | .retSlot slot => .ok (word64 (st1.slots slot))
          | .trap code => .trap code
          | .jmp target => ih target st1
          | .brSlotNz slot tNz tZ =>
            let next :=
              if Nat.beq (word64 (st1.slots slot)) 0 then tZ else tNz
            ih next st1
          | .trapIfSlotZero slot code cont =>
            if Nat.beq (word64 (st1.slots slot)) 0 then .trap code
            else ih cont st1)
    fuel curLabel0 st00

theorem evalO0MachFuel_succ (prog : O0MachProg) (fuel curLabel : Nat)
    (st0 : O0MachState) :
    evalO0MachFuel prog (fuel + 1) curLabel st0 =
      match findO0MachBlock curLabel prog.blocks with
      | none => .trap 0xDEAD
      | some blk =>
        match execO0MachOps blk.ops st0 with
        | .inl code => .trap code
        | .inr st1 =>
          match blk.term with
          | .retSlot slot => .ok (word64 (st1.slots slot))
          | .trap code => .trap code
          | .jmp target => evalO0MachFuel prog fuel target st1
          | .brSlotNz slot tNz tZ =>
            let next :=
              if Nat.beq (word64 (st1.slots slot)) 0 then tZ else tNz
            evalO0MachFuel prog fuel next st1
          | .trapIfSlotZero slot code cont =>
            if Nat.beq (word64 (st1.slots slot)) 0 then .trap code
            else evalO0MachFuel prog fuel cont st1 := rfl

end Anneal.Backend.SeedO0

end
