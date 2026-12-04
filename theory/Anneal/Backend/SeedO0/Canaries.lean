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
public import Anneal.Backend.SeedO0.Lower
public import Anneal.Backend.SeedO0.Fallback

public section

/-!
# Positive and Negative Controls for `Anneal.Backend.SeedO0`
# (`Anneal.Backend.SeedO0.Canaries`)

Pass-1-pure (`prelude` + locked `Init.*` + `Anneal.InitLemmas`, zero `sorryAx`,
zero `._unsafe_rec`, zero `_sparseCasesOn`, axioms `⊆ {propext}`) verification
canaries exercising `lowerO0Prog` and `compileO0WithFallback` on standalone
synthetic `-O0` SSA models inspired by `zerocopy` scalar layout helpers:

1. **Synthetic Alignment-Padding Multi-Block Model
   (`zcPaddingO0Prog`, `canary_zcPadding_o0_lower_and_exec`):** Standalone
   2-block CFG checking `align != 0` (`trapIfZero` with code `0xA110`) and
   computing `((len + (align - 1)) & !(align - 1)) - len`, proving exact match
   between `O0SsaProg` and `lowerO0Prog` across normal execution
   (`len = 13, align = 8 -> .ok 3`), zero-alignment trap
   (`len = 13, align = 0 -> .trap 0xA110`), and fuel exhaustion
   (`fuel = 1 -> .exhausted`).
2. **Synthetic `mul_add`, `from_elem_count`, and Multi-Block `brNz`/`jmp` Models
   (`zcMulAddO0Prog`, `zcFromElemO0Prog`, `zcBranchJmpO0Prog`,
   `canary_zcMulAdd_and_fromElem_o0`):** Verifies `-O0` lowering for linear
   arithmetic (`3 * x + y`), checked division (`total_bytes / elem_size` via
   `udiv`, trapping on `elem_size = 0`), and multi-block `.brNz` + `.jmp`
   control flow.
3. **Non-Vacuous Sound Certificate Checkers (`usedOptimized = true` & `false`),
   Jump-Threaded CFG Reduction (`O0MachConvergesEquivSsa`), and Adversarial
   Buggy-Optimizer `withFallback` Recovery
   (`canary_withFallback_recovers_from_buggy_optimizer`,
   `canary_convergent_jmpThread_and_diverge_neg`):** Implements a sound
   decidable structural checker (`checkLoweredMachProgCert`, with reflection
   theorem `checkLoweredMachProgCert_sound`) that accepts `lowerO0Prog`
   candidates (`usedOptimized = true`) and rejects `buggyOptMachProg` even when
   an attacker attempts to pass `()` (`usedOptimized = false`), plus a sound
   jump-threading certificate checker (`checkJmpThreadCert`,
   `checkJmpThreadCert_sound`) exercising 2-block-to-1-block CFG reduction under
   bidirectional `O0MachConvergesEquivSsa` and
   `compileO0ConvergentWithFallback_always_sound`, and a negative control
   refuting a terminating target against a diverging 1-block loop!
-/

namespace Anneal.Backend.SeedO0.Canaries

open Anneal.InitLemmas Anneal.Backend.SeedO0

/-! ## 1. Synthetic Alignment-Padding Multi-Block `-O0` Lowering Canary -/

/-- Standalone synthetic `-O0` SSA model of power-of-two alignment padding
`((len + (align - 1)) & !(align - 1)) - len` with input registers `0 = len`,
`1 = align`:
- Block `0` guards `align != 0` via `.trapIfZero 1 0xA110 1`.
- Block `1` computes `v2 := 1`, `v3 := align - 1`, `v4 := len + v3`,
  `v5 := !v3`, `v6 := v4 & v5`, `v7 := v6 - len`, and returns `v7`. -/
@[expose] def zcPaddingO0Prog : O0SsaProg :=
  { entry := 0
  , blocks :=
      [ { label := 0
        , insts := []
        , term := .trapIfZero 1 0xA110 1 }
      , { label := 1
        , insts :=
            [ { dst := 2, op := .const64 1 }
            , { dst := 3, op := .sub 1 2 }
            , { dst := 4, op := .add 0 3 }
            , { dst := 5, op := .not 3 }
            , { dst := 6, op := .bitAnd 4 5 }
            , { dst := 7, op := .sub 6 0 } ]
        , term := .ret 7 } ] }

/-- Environment binding `r0 := len`, `r1 := align`. -/
@[expose] def zcEnv (len align : Nat) : Nat → Nat :=
  fun r =>
    if Nat.beq r 0 then len
    else if Nat.beq r 1 then align
    else 0

theorem canary_zcPadding_o0_lower_and_exec :
    -- 1. Universal semantic equivalence for all fuel and environments
    O0MachEquivSsa zcPaddingO0Prog (lowerO0Prog zcPaddingO0Prog) ∧
    -- 2. Concrete normal run: len=13, align=8 -> padding = 3
    evalO0MachFuel (lowerO0Prog zcPaddingO0Prog) 4 0
      (initO0MachState (zcEnv 13 8)) = .ok 3 ∧
    -- 3. Concrete normal run: len=16, align=8 -> padding = 0
    evalO0MachFuel (lowerO0Prog zcPaddingO0Prog) 4 0
      (initO0MachState (zcEnv 16 8)) = .ok 0 ∧
    -- 4. Concrete trap run: len=13, align=0 -> traps at block 0 with 0xA110
    evalO0MachFuel (lowerO0Prog zcPaddingO0Prog) 4 0
      (initO0MachState (zcEnv 13 0)) = .trap 0xA110 ∧
    -- 5. Fuel-exhaustion control: 2-block path at fuel = 1 returns .exhausted
    evalO0MachFuel (lowerO0Prog zcPaddingO0Prog) 1 0
      (initO0MachState (zcEnv 13 8)) = .exhausted :=
  ⟨lowerO0Prog_equiv_ssa zcPaddingO0Prog, rfl, rfl, rfl, rfl⟩

/-! ## 2. Synthetic `mul_add`, `from_elem_count` (`udiv`), and `brNz`/`jmp` -/

/-- Standalone synthetic `-O0` SSA model `mul_add(x, y) = 3 * x + y`
(`r0 = x`, `r1 = y`). -/
@[expose] def zcMulAddO0Prog : O0SsaProg :=
  { entry := 0
  , blocks :=
      [ { label := 0
        , insts :=
            [ { dst := 2, op := .const64 3 }
            , { dst := 3, op := .mul 0 2 }
            , { dst := 4, op := .add 1 3 } ]
        , term := .ret 4 } ] }

/-- Standalone synthetic `-O0` SSA model
`from_elem_count(total_bytes, elem_size)` (`= total_bytes / elem_size`) with
division-by-zero trap code `0xD170`. -/
@[expose] def zcFromElemO0Prog : O0SsaProg :=
  { entry := 0
  , blocks :=
      [ { label := 0
        , insts := [ { dst := 2, op := .udiv 0 1 0xD170 } ]
        , term := .ret 2 } ] }

/-- Multi-block synthetic `-O0` SSA program exercising conditional `.brNz` and
unconditional `.jmp`:
- Block `0`: `.brNz 0 1 2` (if `r0 != 0` branch to `1`, else `2`).
- Block `1`: `.jmp 3`.
- Block `2`: sets `r3 := 99`, `.ret 3`.
- Block `3`: sets `r3 := 42`, `.ret 3`. -/
@[expose] def zcBranchJmpO0Prog : O0SsaProg :=
  { entry := 0
  , blocks :=
      [ { label := 0, insts := [], term := .brNz 0 1 2 }
      , { label := 1, insts := [], term := .jmp 3 }
      , { label := 2
        , insts := [ { dst := 3, op := .const64 99 } ]
        , term := .ret 3 }
      , { label := 3
        , insts := [ { dst := 3, op := .const64 42 } ]
        , term := .ret 3 } ] }

theorem canary_zcMulAdd_and_fromElem_o0 :
    O0MachEquivSsa zcMulAddO0Prog (lowerO0Prog zcMulAddO0Prog) ∧
    O0MachEquivSsa zcFromElemO0Prog (lowerO0Prog zcFromElemO0Prog) ∧
    O0MachEquivSsa zcBranchJmpO0Prog (lowerO0Prog zcBranchJmpO0Prog) ∧
    -- mul_add(7, 10) = 3 * 7 + 10 = 31
    evalO0MachFuel (lowerO0Prog zcMulAddO0Prog) 2 0
      (initO0MachState (zcEnv 7 10)) = .ok 31 ∧
    -- from_elem_count(64, 8) = 8
    evalO0MachFuel (lowerO0Prog zcFromElemO0Prog) 2 0
      (initO0MachState (zcEnv 64 8)) = .ok 8 ∧
    -- from_elem_count(64, 0) traps with 0xD170
    evalO0MachFuel (lowerO0Prog zcFromElemO0Prog) 2 0
      (initO0MachState (zcEnv 64 0)) = .trap 0xD170 ∧
    -- brNz non-zero -> jmp -> block 3 (.ok 42)
    evalO0MachFuel (lowerO0Prog zcBranchJmpO0Prog) 4 0
      (initO0MachState (zcEnv 5 0)) = .ok 42 ∧
    -- brNz zero -> block 2 (.ok 99)
    evalO0MachFuel (lowerO0Prog zcBranchJmpO0Prog) 4 0
      (initO0MachState (zcEnv 0 0)) = .ok 99 :=
  ⟨lowerO0Prog_equiv_ssa zcMulAddO0Prog,
   lowerO0Prog_equiv_ssa zcFromElemO0Prog,
   lowerO0Prog_equiv_ssa zcBranchJmpO0Prog,
   rfl, rfl, rfl, rfl, rfl⟩

/-! ## 3. Non-Vacuous Sound Checkers, Jump-Threading, & Fallback Recovery -/

/-- Total scalar `(tag, payload)` encoding of `O0MachOp` (`0`
`_sparseCasesOn`). -/
@[expose] def o0MachOpTag : O0MachOp → Nat
  | .movImmR0 _ => 0
  | .reloadR0 _ => 1
  | .reloadR1 _ => 2
  | .spillR0 _ => 3
  | .spillR2 _ => 4
  | .addR2R0R1 => 5
  | .subR2R0R1 => 6
  | .mulR2R0R1 => 7
  | .negR2R0 => 8
  | .notR2R0 => 9
  | .andR2R0R1 => 10
  | .orR2R0R1 => 11
  | .xorR2R0R1 => 12
  | .udivR2R0R1 _ => 13

@[expose] def o0MachOpArg : O0MachOp → Nat
  | .movImmR0 v => v
  | .reloadR0 s => s
  | .reloadR1 s => s
  | .spillR0 s => s
  | .spillR2 s => s
  | .addR2R0R1 => 0
  | .subR2R0R1 => 0
  | .mulR2R0R1 => 0
  | .negR2R0 => 0
  | .notR2R0 => 0
  | .andR2R0R1 => 0
  | .orR2R0R1 => 0
  | .xorR2R0R1 => 0
  | .udivR2R0R1 c => c

@[expose] def o0MachOpBeq (a b : O0MachOp) : Bool :=
  Nat.beq (o0MachOpTag a) (o0MachOpTag b) &&
  Nat.beq (o0MachOpArg a) (o0MachOpArg b)

theorem eq_of_o0MachOpBeq {a b : O0MachOp} (h : o0MachOpBeq a b = true) :
    a = b := by
  cases a <;> cases b <;>
  · have hT := nat_eq_of_beq (bool_and_left h)
    have hA := nat_eq_of_beq (bool_and_right h)
    first | rfl | exact congrArg _ hA | nomatch hT

@[expose] noncomputable def o0MachOpsBeq (xs ys : List O0MachOp) : Bool :=
  List.foldr
    (fun x ih ys' =>
      match ys' with
      | [] => false
      | y :: rest => o0MachOpBeq x y && ih rest)
    (fun ys' =>
      match ys' with
      | [] => true
      | _ :: _ => false)
    xs ys

theorem eq_of_o0MachOpsBeq :
    ∀ {xs ys : List O0MachOp}, o0MachOpsBeq xs ys = true → xs = ys
  | [], [], _ => rfl
  | [], _ :: _, h => nomatch h
  | _ :: _, [], h => nomatch h
  | x :: xs, y :: ys, h => by
    dsimp only [o0MachOpsBeq, List.foldr] at h
    have hTail : o0MachOpsBeq xs ys = true := bool_and_right h
    rw [eq_of_o0MachOpBeq (bool_and_left h),
        eq_of_o0MachOpsBeq hTail]

@[expose] def o0MachTermTag : O0MachTerm → Nat
  | .retSlot _ => 0
  | .trap _ => 1
  | .jmp _ => 2
  | .brSlotNz _ _ _ => 3
  | .trapIfSlotZero _ _ _ => 4

@[expose] def o0MachTermA0 : O0MachTerm → Nat
  | .retSlot s => s
  | .trap c => c
  | .jmp t => t
  | .brSlotNz s _ _ => s
  | .trapIfSlotZero s _ _ => s

@[expose] def o0MachTermA1 : O0MachTerm → Nat
  | .retSlot _ => 0
  | .trap _ => 0
  | .jmp _ => 0
  | .brSlotNz _ t1 _ => t1
  | .trapIfSlotZero _ c _ => c

@[expose] def o0MachTermA2 : O0MachTerm → Nat
  | .retSlot _ => 0
  | .trap _ => 0
  | .jmp _ => 0
  | .brSlotNz _ _ t2 => t2
  | .trapIfSlotZero _ _ t2 => t2

@[expose] def o0MachTermBeq (a b : O0MachTerm) : Bool :=
  Nat.beq (o0MachTermTag a) (o0MachTermTag b) &&
  Nat.beq (o0MachTermA0 a) (o0MachTermA0 b) &&
  Nat.beq (o0MachTermA1 a) (o0MachTermA1 b) &&
  Nat.beq (o0MachTermA2 a) (o0MachTermA2 b)

theorem eq_of_o0MachTermBeq {a b : O0MachTerm}
    (h : o0MachTermBeq a b = true) : a = b := by
  cases a <;> cases b <;>
  · have h2 := nat_eq_of_beq (bool_and_right h)
    have c2 := bool_and_left h
    have h1 := nat_eq_of_beq (bool_and_right c2)
    have c1 := bool_and_left c2
    have h0 := nat_eq_of_beq (bool_and_right c1)
    have hT := nat_eq_of_beq (bool_and_left c1)
    first
    | rfl
    | exact congrArg _ h0
    | (dsimp only [o0MachTermA0, o0MachTermA1, o0MachTermA2] at h0 h1 h2
       cases h0; cases h1; cases h2; rfl)
    | nomatch hT

@[expose] noncomputable def o0MachBlockBeq (a b : O0MachBlock) : Bool :=
  Nat.beq a.label b.label &&
  o0MachOpsBeq a.ops b.ops &&
  o0MachTermBeq a.term b.term

theorem eq_of_o0MachBlockBeq {a b : O0MachBlock}
    (h : o0MachBlockBeq a b = true) : a = b := by
  cases a with
  | mk la oa ta =>
    cases b with
    | mk lb ob tb =>
      have hTerm := eq_of_o0MachTermBeq (bool_and_right h)
      have c1 := bool_and_left h
      have hOps := eq_of_o0MachOpsBeq (bool_and_right c1)
      have hLbl := nat_eq_of_beq (bool_and_left c1)
      dsimp only at hLbl hOps hTerm
      rw [hLbl, hOps, hTerm]

@[expose] noncomputable def o0MachBlocksBeq (xs ys : List O0MachBlock) : Bool :=
  List.foldr
    (fun x ih ys' =>
      match ys' with
      | [] => false
      | y :: rest => o0MachBlockBeq x y && ih rest)
    (fun ys' =>
      match ys' with
      | [] => true
      | _ :: _ => false)
    xs ys

theorem eq_of_o0MachBlocksBeq :
    ∀ {xs ys : List O0MachBlock}, o0MachBlocksBeq xs ys = true → xs = ys
  | [], [], _ => rfl
  | [], _ :: _, h => nomatch h
  | _ :: _, [], h => nomatch h
  | x :: xs, y :: ys, h => by
    dsimp only [o0MachBlocksBeq, List.foldr] at h
    have hTail : o0MachBlocksBeq xs ys = true := bool_and_right h
    rw [eq_of_o0MachBlockBeq (bool_and_left h),
        eq_of_o0MachBlocksBeq hTail]

@[expose] noncomputable def o0MachProgBeq (a b : O0MachProg) : Bool :=
  Nat.beq a.entry b.entry && o0MachBlocksBeq a.blocks b.blocks

theorem eq_of_o0MachProgBeq {a b : O0MachProg}
    (h : o0MachProgBeq a b = true) : a = b := by
  cases a with
  | mk ea ba =>
    cases b with
    | mk eb bb =>
      have hE := nat_eq_of_beq (bool_and_left h)
      have hB := eq_of_o0MachBlocksBeq (bool_and_right h)
      dsimp only at hE hB
      rw [hE, hB]

/-- Planted buggy machine program that drops the `.notR2R0` mask step and
returns `len + (align - 1)` (`20` instead of `3` on `len = 13, align = 8`). -/
@[expose] def buggyOptMachProg : O0MachProg :=
  { entry := 0
  , blocks :=
      [ { label := 0
        , ops :=
            [ .movImmR0 1, .spillR0 2
            , .reloadR0 1, .reloadR1 2, .subR2R0R1, .spillR2 3
            , .reloadR0 0, .reloadR1 3, .addR2R0R1, .spillR2 7 ]
        , term := .retSlot 7 } ] }

/-- Genuinely sound structural certificate checker inspecting `src` and `tgt`:
verifies `tgt = lowerO0Prog src` via `o0MachProgBeq`. -/
@[expose] noncomputable def checkLoweredMachProgCert (src : O0SsaProg) (tgt : O0MachProg)
    (_cert : Unit) : Bool :=
  o0MachProgBeq tgt (lowerO0Prog src)

theorem checkLoweredMachProgCert_sound (src : O0SsaProg) (tgt : O0MachProg)
    (cert : Unit) (h : checkLoweredMachProgCert src tgt cert = true) :
    O0MachEquivSsa src tgt := by
  rw [eq_of_o0MachProgBeq h]
  exact lowerO0Prog_equiv_ssa src

theorem canary_withFallback_recovers_from_buggy_optimizer :
    -- 1. The planted buggy optimizer output produces wrong answer (.ok 20)
    evalO0MachFuel buggyOptMachProg 4 0 (initO0MachState (zcEnv 13 8)) =
      .ok 20 ∧
    -- 2. checkLoweredMachProgCert accepts valid candidate
    (compileO0WithFallback (fun s => (lowerO0Prog s, ()))
      checkLoweredMachProgCert zcPaddingO0Prog).usedOptimized = true ∧
    -- 3. checkLoweredMachProgCert rejects buggyOptMachProg
    (compileO0WithFallback (fun _ => (buggyOptMachProg, ()))
      checkLoweredMachProgCert zcPaddingO0Prog).usedOptimized = false ∧
    -- 4. The fallback-compiled program recovers exact .ok 3 on (13, 8)
    evalO0MachFuel
      (compileO0WithFallback (fun _ => (buggyOptMachProg, ()))
        checkLoweredMachProgCert zcPaddingO0Prog).compiled
      4 0 (initO0MachState (zcEnv 13 8)) = .ok 3 ∧
    -- 5. Universal O0MachEquivSsa instantiated with checkLoweredMachProgCert
    O0MachEquivSsa zcPaddingO0Prog
      (compileO0WithFallback (fun _ => (buggyOptMachProg, ()))
        checkLoweredMachProgCert zcPaddingO0Prog).compiled :=
  ⟨rfl, rfl, rfl, rfl,
   compileO0WithFallback_always_equiv_ssa
     (fun _ => (buggyOptMachProg, ()))
     checkLoweredMachProgCert
     checkLoweredMachProgCert_sound
     zcPaddingO0Prog⟩

/-! ## 4. Jump-Threaded CFG Reduction (`O0MachConvergesEquivSsa`) & Negative -/

/-- Source 2-block SSA program (`B0: jmp B1; B1: r0 := 42, ret r0`). -/
@[expose] def jmpThreadSrcProg : O0SsaProg :=
  { entry := 0
  , blocks :=
      [ { label := 0, insts := [], term := .jmp 1 }
      , { label := 1
        , insts := [ { dst := 0, op := .const64 42 } ]
        , term := .ret 0 } ] }

/-- Jump-threaded 1-block target machine program
(`B0: r0 := 42, spill 0, ret 0`), which terminates at `fuel = 1` where
`jmpThreadSrcProg` requires `fuel = 2`. -/
@[expose] def jmpThreadOptMachProg : O0MachProg :=
  { entry := 0
  , blocks :=
      [ { label := 0
        , ops := [ .movImmR0 42, .spillR0 0 ]
        , term := .retSlot 0 } ] }

/-- Diverging 1-block SSA self-loop (`B0: jmp B0`). -/
@[expose] def divergingLoopSrcProg : O0SsaProg :=
  { entry := 0
  , blocks := [ { label := 0, insts := [], term := .jmp 0 } ] }

theorem divergingLoopSrcProg_always_exhausted :
    ∀ (f : Nat) (env : Nat → Nat),
      evalO0SsaFuel divergingLoopSrcProg f 0 env = .exhausted
  | 0, _ => rfl
  | f + 1, env => divergingLoopSrcProg_always_exhausted f env

/-- Jump-threaded 1-block `jmpThreadOptMachProg` satisfies bidirectional
`O0MachConvergesEquivSsa` with 2-block `jmpThreadSrcProg`. -/
theorem jmpThreadOpt_converges_equiv_ssa :
    O0MachConvergesEquivSsa jmpThreadSrcProg jmpThreadOptMachProg := by
  constructor
  · intro fSrc env
    cases fSrc with
    | zero => exact ⟨0, rfl⟩
    | succ f1 =>
      cases f1 with
      | zero => exact ⟨0, rfl⟩
      | succ _ => exact ⟨1, rfl⟩
  · intro fTgt env
    cases fTgt with
    | zero => exact ⟨0, rfl⟩
    | succ _ => exact ⟨2, rfl⟩

/-- Sound certificate checker for `jmpThreadSrcProg -> jmpThreadOptMachProg`. -/
@[expose] noncomputable def checkJmpThreadCert (src : O0SsaProg) (tgt : O0MachProg)
    (_cert : Unit) : Bool :=
  o0MachProgBeq (lowerO0Prog src) (lowerO0Prog jmpThreadSrcProg) &&
  o0MachProgBeq tgt jmpThreadOptMachProg

theorem evalO0SsaFuel_eq_of_lowerO0Prog_eq {s1 s2 : O0SsaProg}
    (hLow : lowerO0Prog s1 = lowerO0Prog s2) (f : Nat) (env : Nat → Nat) :
    evalO0SsaFuel s1 f s1.entry env = evalO0SsaFuel s2 f s2.entry env := by
  have hEnt : s1.entry = s2.entry := congrArg O0MachProg.entry hLow
  rw [← lowerO0Prog_preserves_eval s1 f env,
      ← lowerO0Prog_preserves_eval s2 f env,
      hLow, hEnt]

theorem checkJmpThreadCert_sound (src : O0SsaProg) (tgt : O0MachProg)
    (cert : Unit) (h : checkJmpThreadCert src tgt cert = true) :
    O0MachConvergesEquivSsa src tgt := by
  have hLow := eq_of_o0MachProgBeq (bool_and_left h)
  have hTgt := eq_of_o0MachProgBeq (bool_and_right h)
  rw [hTgt]
  constructor
  · intro fSrc env
    rw [evalO0SsaFuel_eq_of_lowerO0Prog_eq hLow fSrc env]
    exact jmpThreadOpt_converges_equiv_ssa.1 fSrc env
  · intro fTgt env
    cases jmpThreadOpt_converges_equiv_ssa.2 fTgt env with
    | intro fSrc hEq =>
      refine ⟨fSrc, ?_⟩
      rw [evalO0SsaFuel_eq_of_lowerO0Prog_eq hLow fSrc env]
      exact hEq

/-- Positive control for jump-threaded CFG reduction (`usedOptimized = true`)
under `compileO0ConvergentWithFallback_always_sound`, plus negative control
proving that a terminating target (`jmpThreadOptMachProg`) does NOT satisfy
bidirectional `O0MachConvergesEquivSsa` against a diverging source
(`divergingLoopSrcProg`). -/
theorem canary_convergent_jmpThread_and_diverge_neg :
    -- 1. checkJmpThreadCert accepts jump-threaded 1-block target
    (compileO0WithFallback (fun _ => (jmpThreadOptMachProg, ()))
      checkJmpThreadCert jmpThreadSrcProg).usedOptimized = true ∧
    -- 2. And satisfies bidirectional O0MachConvergesEquivSsa
    O0MachConvergesEquivSsa jmpThreadSrcProg
      (compileO0WithFallback (fun _ => (jmpThreadOptMachProg, ()))
        checkJmpThreadCert jmpThreadSrcProg).compiled ∧
    -- 3. Negative control: terminating target does NOT match diverging source
    ¬ O0MachConvergesEquivSsa divergingLoopSrcProg jmpThreadOptMachProg := by
  refine ⟨rfl,
    compileO0ConvergentWithFallback_always_sound
      (fun _ => (jmpThreadOptMachProg, ()))
      checkJmpThreadCert
      checkJmpThreadCert_sound
      jmpThreadSrcProg,
    ?_⟩
  intro hConv
  cases hConv.2 1 (fun _ => 0) with
  | intro fSrc hEq =>
    have hD : divergingLoopSrcProg.entry = 0 := rfl
    rw [hD, divergingLoopSrcProg_always_exhausted fSrc (fun _ => 0)] at hEq
    nomatch hEq

end Anneal.Backend.SeedO0.Canaries

end
