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
public import Anneal.Backend.RegAlloc.LaneView

public section

/-!
# Repaired Forward Symbolic Register-Allocation Checker (`Anneal.Backend.RegAlloc.Checker`)

Linear single-pass translation-validation checker for register allocation over
multi-block control-flow graphs with width-tagged GPR sub-registers, call
clobbers, split `Early`/`Late` instruction operands, and compact trace
certificates:

1. **Gap 1 Fix (Untracked `EditMove` Kills Destination):** `updateEditMove`
   unconditionally calls `killAllocFamily st m.into` before copying any
   width-matching bindings from `m.from_`, eliminating stale bindings when the
   move source is untracked, and rejects stack-to-stack moves.
2. **Gap 2 Fix (No `has_reused_input` Early-Return):** `checkMExtOp` always
   verifies every `Late` `Use` and every `Late` `Def` operand constraint
   (`Reg`, `Stack`, `FixedReg`, `Reuse`, `Limit`) even when an operand carries
   `OperandConstraint.reuse`.
3. **Gap 3 Fix (Split `Early`/`Late` Phases and Duplicate-`Def` Check):**
   Separates `Early` reads, `Early` defs + clobbers, `Late` reads, and `Late`
   defs; rejects any `Early` `Def` aliasing an `Early` `Use` and rejects any
   pair of distinct `Def`s targeting the same physical allocation family
   (`noDupAllocs`).
4. **Gap 4 Fix (Exact Entry Bindings Instead of `Top`):** Eliminates the `Top`
   entry lattice element by checking `subState blockIn[entry] abi.entryBindings`
   directly, preventing loop back-edges into the entry block from forging
   unseeded live-in bindings.
5. **Soundness and Compact Trace Validation (`checkRegAlloc_sound`,
   `checkRegAllocCompact_sound`, `checkCompactTrace_sound`):** Proves forward
   behavioral refinement (`Refines` and `RefinesWith`) across arbitrary
   multi-block CFGs and linearized allocation traces with `0` `sorryAx`,
   `0` `._unsafe_rec`, `0` `_sparseCasesOn`, and axioms `⊆ {propext}`.
-/

namespace Anneal.Backend.RegAlloc

open Anneal.InitLemmas

/-! ## 1. Small-Step Execution and Forward Behavioral Refinement -/

/-- Outcome of one small-step transition. -/
inductive StepResult (State : Type) (Obs : Type) where
  | continue_ (next : State)
  | terminal (obs : Obs)
  | stuck

/-- Small-step transition system over `(State, Obs)`. -/
structure Machine (State : Type) (Obs : Type) where
  step : State → StepResult State Obs

/-- Bounded multi-step execution via `@Nat.rec` (`0` `._unsafe_rec`). -/
@[expose] def evalSteps {State Obs : Type} (m : Machine State Obs)
    (fuel0 : Nat) : State → StepResult State Obs :=
  @Nat.rec (fun _ => State → StepResult State Obs)
    (fun s => .continue_ s)
    (fun _ ih s =>
      match m.step s with
      | .continue_ s' => ih s'
      | .terminal obs => .terminal obs
      | .stuck => .stuck)
    fuel0

theorem evalSteps_zero {State Obs : Type} (m : Machine State Obs) (s : State) :
    evalSteps m 0 s = .continue_ s :=
  rfl

theorem evalSteps_succ {State Obs : Type} (m : Machine State Obs)
    (fuel : Nat) (s : State) :
    evalSteps m (fuel + 1) s =
      match m.step s with
      | .continue_ s' => evalSteps m fuel s'
      | .terminal obs => .terminal obs
      | .stuck => .stuck :=
  rfl

/-- Relational forward refinement permitting an observation relation `obsRel`.
 -/
@[expose] def RefinesWith {SState TState SObs TObs : Type}
    (src : Machine SState SObs) (tgt : Machine TState TObs)
    (rel : SState → TState → Prop) (obsRel : SObs → TObs → Prop) : Prop :=
  ∀ s t, rel s t →
    match src.step s with
    | .continue_ s' => ∃ t', tgt.step t = .continue_ t' ∧ rel s' t'
    | .terminal obsS => ∃ obsT, tgt.step t = .terminal obsT ∧ obsRel obsS obsT
    | .stuck => True

/-- Standard lockstep forward refinement with identical terminal observations.
 -/
@[expose] def Refines {SState TState Obs : Type}
    (src : Machine SState Obs) (tgt : Machine TState Obs)
    (rel : SState → TState → Prop) : Prop :=
  ∀ s t, rel s t →
    match src.step s with
    | .continue_ s' => ∃ t', tgt.step t = .continue_ t' ∧ rel s' t'
    | .terminal obs => tgt.step t = .terminal obs
    | .stuck => True

theorem refinesWith_evalSteps {SState TState SObs TObs : Type}
    {src : Machine SState SObs} {tgt : Machine TState TObs}
    {rel : SState → TState → Prop} {obsRel : SObs → TObs → Prop}
    (hSim : RefinesWith src tgt rel obsRel) :
    ∀ (fuel : Nat) {s : SState} {t : TState}, rel s t →
      match evalSteps src fuel s with
      | .continue_ s' => ∃ t', evalSteps tgt fuel t = .continue_ t' ∧ rel s' t'
      | .terminal obsS => ∃ obsT, evalSteps tgt fuel t = .terminal obsT ∧ obsRel obsS obsT
      | .stuck => True
  | 0, _, t, hRel => ⟨t, rfl, hRel⟩
  | fuel + 1, s, t, hRel => by
    rw [evalSteps_succ, evalSteps_succ]
    have hStep := hSim s t hRel
    cases hSrc : src.step s with
    | continue_ s' =>
      rw [hSrc] at hStep
      have ⟨t', hTgt, hRel'⟩ := hStep
      rw [hTgt]
      exact refinesWith_evalSteps hSim fuel hRel'
    | terminal obsS =>
      rw [hSrc] at hStep
      have ⟨obsT, hTgt, hObs⟩ := hStep
      rw [hTgt]
      exact ⟨obsT, rfl, hObs⟩
    | stuck =>
      exact True.intro

theorem refines_evalSteps {SState TState Obs : Type}
    {src : Machine SState Obs} {tgt : Machine TState Obs}
    {rel : SState → TState → Prop} (hSim : Refines src tgt rel) :
    ∀ (fuel : Nat) {s : SState} {t : TState}, rel s t →
      match evalSteps src fuel s with
      | .continue_ s' => ∃ t', evalSteps tgt fuel t = .continue_ t' ∧ rel s' t'
      | .terminal obs => evalSteps tgt fuel t = .terminal obs
      | .stuck => True
  | 0, _, t, hRel => ⟨t, rfl, hRel⟩
  | fuel + 1, s, t, hRel => by
    rw [evalSteps_succ, evalSteps_succ]
    have hStep := hSim s t hRel
    cases hSrc : src.step s with
    | continue_ s' =>
      rw [hSrc] at hStep
      have ⟨t', hTgt, hRel'⟩ := hStep
      rw [hTgt]
      exact refines_evalSteps hSim fuel hRel'
    | terminal obs =>
      rw [hSrc] at hStep
      rw [hStep]
    | stuck =>
      exact True.intro

theorem refines_trans {S1 S2 S3 Obs : Type}
    {m1 : Machine S1 Obs} {m2 : Machine S2 Obs} {m3 : Machine S3 Obs}
    {r12 : S1 → S2 → Prop} {r23 : S2 → S3 → Prop}
    (h12 : Refines m1 m2 r12) (h23 : Refines m2 m3 r23) :
    Refines m1 m3 (fun s1 s3 => ∃ s2, r12 s1 s2 ∧ r23 s2 s3) := by
  intro s1 s3 hPair
  have ⟨s2, hRel12, hRel23⟩ := hPair
  have hStep12 := h12 s1 s2 hRel12
  have hStep23 := h23 s2 s3 hRel23
  cases hSrc : m1.step s1 with
  | continue_ s1' =>
    rw [hSrc] at hStep12
    have ⟨s2', hM2, hRel12'⟩ := hStep12
    rw [hM2] at hStep23
    have ⟨s3', hM3, hRel23'⟩ := hStep23
    exact ⟨s3', hM3, s2', hRel12', hRel23'⟩
  | terminal obs =>
    rw [hSrc] at hStep12
    rw [hStep12] at hStep23
    exact hStep23
  | stuck =>
    exact True.intro

/-! ## 2. Operands, Constraints, and Virtual-Register IR (`VFunc`) -/

/-- Operand register-allocation constraint checked by the validator. -/
inductive OperandConstraint where
  | any
  | reg
  | stack
  | fixedReg (r : PReg)
  | reuse (earlyUseIdx : Nat)
  | limit (maxPReg : Nat)

@[expose] def OperandConstraint.tag : OperandConstraint → Nat
  | .any => 0
  | .reg => 1
  | .stack => 2
  | .fixedReg _ => 3
  | .reuse _ => 4
  | .limit _ => 5

@[expose] def OperandConstraint.arg : OperandConstraint → Nat
  | .any => 0
  | .reg => 0
  | .stack => 0
  | .fixedReg r => r.idx
  | .reuse idx => idx
  | .limit maxP => maxP

@[expose] def OperandConstraint.beq (a b : OperandConstraint) : Bool :=
  Nat.beq a.tag b.tag && Nat.beq a.arg b.arg

/-- Virtual operand tagged with its GPR `LaneView` and required register
allocation constraint. -/
structure VOperand where
  width : LaneView
  vreg : VReg
  constraint : OperandConstraint := .any

/-- Allocated machine operand with width, physical location, and constraint. -/
structure MOperand where
  width : LaneView
  alloc : Allocation
  constraint : OperandConstraint

/-- Binary wrapping arithmetic operators over `LaneView`. -/
inductive BinOp where
  | add
  | sub
  | mul

@[expose] def BinOp.beq : BinOp → BinOp → Bool
  | .add, .add => true
  | .add, .sub => false
  | .add, .mul => false
  | .sub, .add => false
  | .sub, .sub => true
  | .sub, .mul => false
  | .mul, .add => false
  | .mul, .sub => false
  | .mul, .mul => true

theorem binOp_eq_of_beq {a b : BinOp} (h : BinOp.beq a b = true) : a = b := by
  cases a with
  | add =>
    cases b with
    | add => rfl
    | sub => nomatch h
    | mul => nomatch h
  | sub =>
    cases b with
    | add => nomatch h
    | sub => rfl
    | mul => nomatch h
  | mul =>
    cases b with
    | add => nomatch h
    | sub => nomatch h
    | mul => rfl

/-- Evaluates a wrapping binary operation modulo `w.modulus`. -/
@[expose] def evalBinOp (op : BinOp) (w : LaneView) (lhs rhs : Nat) : Nat :=
  match op with
  | .add => truncateWidth w (lhs + rhs)
  | .sub => truncateWidth w (lhs + (w.modulus - truncateWidth w rhs))
  | .mul => truncateWidth w (lhs * rhs)

/-- Pure deterministic semantics for call and multi-operand instructions
(`call`, `multiOp`), split into `Early` and `Late` output phases. -/
structure MultiOpSemantics where
  evalCall : Nat → Nat → Nat := fun tag arg => tag + arg
  evalEarly : Nat → List Nat → List Nat
  evalLate : Nat → List Nat → List Nat → List Nat

/-- Scalar virtual-register instructions (`3` constructors, `0`
`_sparseCasesOn`), carrying required instruction clobbers. -/
inductive VScalarOp where
  | const (w : LaneView) (dst : VReg) (val : Nat) (clobbers : List PReg := [])
  | mov (w : LaneView) (dst src : VReg) (clobbers : List PReg := [])
  | zext (wDst wSrc : LaneView) (dst src : VReg) (clobbers : List PReg := [])

/-- Arithmetic and local-slot virtual-register instructions (`3` constructors),
carrying required instruction clobbers. -/
inductive VMemOp where
  | binop (op : BinOp) (w : LaneView) (dst lhs rhs : VReg) (clobbers : List PReg := [])
  | loadLocal (w : LaneView) (dst : VReg) (slot : LocalSlot) (clobbers : List PReg := [])
  | storeLocal (w : LaneView) (slot : LocalSlot) (src : VReg) (clobbers : List PReg := [])

/-- Call and split-phase multi-operand virtual-register instructions (`2`
constructors). -/
inductive VExtOp where
  | call (retDst argSrc : VReg) (callTag : Nat)
  | multiOp (tag : Nat) (earlyUses earlyDefs lateUses lateDefs : List VOperand)
      (clobbers : List PReg := [])

/-- Virtual-register instruction (`3` constructors, guaranteeing `0`
`_sparseCasesOn`). -/
inductive VInst where
  | scalar (op : VScalarOp)
  | mem (op : VMemOp)
  | ext (op : VExtOp)

@[expose] def VInst.const (w : LaneView) (dst : VReg) (val : Nat)
    (clobbers : List PReg := []) : VInst :=
  .scalar (.const w dst val clobbers)

@[expose] def VInst.mov (w : LaneView) (dst src : VReg)
    (clobbers : List PReg := []) : VInst :=
  .scalar (.mov w dst src clobbers)

@[expose] def VInst.zext (wDst wSrc : LaneView) (dst src : VReg)
    (clobbers : List PReg := []) : VInst :=
  .scalar (.zext wDst wSrc dst src clobbers)

@[expose] def VInst.binop (op : BinOp) (w : LaneView) (dst lhs rhs : VReg)
    (clobbers : List PReg := []) : VInst :=
  .mem (.binop op w dst lhs rhs clobbers)

@[expose] def VInst.loadLocal (w : LaneView) (dst : VReg) (slot : LocalSlot)
    (clobbers : List PReg := []) : VInst :=
  .mem (.loadLocal w dst slot clobbers)

@[expose] def VInst.storeLocal (w : LaneView) (slot : LocalSlot) (src : VReg)
    (clobbers : List PReg := []) : VInst :=
  .mem (.storeLocal w slot src clobbers)

@[expose] def VInst.call (retDst argSrc : VReg) (callTag : Nat) : VInst :=
  .ext (.call retDst argSrc callTag)

@[expose] def VInst.multiOp (tag : Nat)
    (earlyUses earlyDefs lateUses lateDefs : List VOperand)
    (clobbers : List PReg := []) : VInst :=
  .ext (.multiOp tag earlyUses earlyDefs lateUses lateDefs clobbers)

/-- Basic-block terminator in the virtual-register IR (`3` constructors). -/
inductive VTerm where
  | ret (src : VReg)
  | br (target : BlockId)
  | condBr (cond : VReg) (tTarget fTarget : BlockId)

/-- Basic block in the virtual-register IR. -/
structure VBlock where
  insts : List VInst
  term : VTerm

/-- Multi-block CFG function in the virtual-register IR. -/
structure VFunc where
  numLocals : Nat
  entry : BlockId
  blocks : List VBlock

/-- Execution state of a `VFunc`. -/
structure VState where
  block : BlockId
  vregs : VReg → Nat
  locals : LocalSlot → Nat

/-- Full terminal observation of `VFunc`, carrying final virtual register map
for relational ABI postcondition proofs. -/
structure VRetObs where
  retVal : Nat
  vregs : VReg → Nat

/-- Functional update of a virtual register map using `Nat.beq`. -/
@[expose] def updateVReg (vregs : VReg → Nat) (v : VReg) (val : Nat) : VReg → Nat :=
  fun u => if Nat.beq u v then val else vregs u

/-- Functional update of a local-slot map using `Nat.beq`. -/
@[expose] def updateLocal (locals : LocalSlot → Nat) (slot : LocalSlot) (val : Nat) :
    LocalSlot → Nat :=
  fun s => if Nat.beq s slot then val else locals s

theorem updateVReg_eq (vregs : VReg → Nat) (v : VReg) (val : Nat) :
    updateVReg vregs v val v = val := by
  change (if Nat.beq v v = true then val else vregs v) = val
  rw [nat_beq_refl]
  rfl

theorem updateVReg_ne (vregs : VReg → Nat) {v u : VReg} (hNe : u ≠ v) (val : Nat) :
    updateVReg vregs v val u = vregs u := by
  change (if Nat.beq u v = true then val else vregs u) = vregs u
  cases hB : Nat.beq u v with
  | false => rfl
  | true => exact False.elim (hNe (nat_eq_of_beq hB))

/-- Reads a list of virtual operands from `vregs`. -/
@[expose] noncomputable def readVOperands (vregs : VReg → Nat) (ops : List VOperand) : List Nat :=
  listMap (fun o => truncateWidth o.width (vregs o.vreg)) ops

/-- Writes a list of output values into `vregs` along `ops` (`0`
`._unsafe_rec`). -/
@[expose] noncomputable def writeVOperands (vregs : VReg → Nat) (ops : List VOperand)
    (vals : List Nat) : VReg → Nat :=
  List.foldr
    (fun o ih vr vs =>
      match vs with
      | [] => ih (updateVReg vr o.vreg (truncateWidth o.width 0)) []
      | v :: vs' => ih (updateVReg vr o.vreg (truncateWidth o.width v)) vs')
    (fun vr _ => vr)
    ops vregs vals

theorem writeVOperands_nil (vregs : VReg → Nat) (vals : List Nat) :
    writeVOperands vregs [] vals = vregs :=
  rfl

theorem writeVOperands_cons (vregs : VReg → Nat) (o : VOperand)
    (os : List VOperand) (vals : List Nat) :
    writeVOperands vregs (o :: os) vals =
      match vals with
      | [] => writeVOperands (updateVReg vregs o.vreg (truncateWidth o.width 0)) os []
      | v :: vs' => writeVOperands (updateVReg vregs o.vreg (truncateWidth o.width v)) os vs' :=
  rfl

/-- Executes one `VInst` on `(vregs, locals)`. -/
@[expose] noncomputable def execVInst (sem : MultiOpSemantics) (vregs : VReg → Nat)
    (locals : LocalSlot → Nat) (inst : VInst) :
    (VReg → Nat) × (LocalSlot → Nat) :=
  match inst with
  | .scalar sop =>
    match sop with
    | .const w dst val _ => (updateVReg vregs dst (truncateWidth w val), locals)
    | .mov w dst src _ => (updateVReg vregs dst (truncateWidth w (vregs src)), locals)
    | .zext wDst wSrc dst src _ =>
      (updateVReg vregs dst (truncateWidth wDst (truncateWidth wSrc (vregs src))), locals)
  | .mem mop =>
    match mop with
    | .binop op w dst lhs rhs _ =>
      (updateVReg vregs dst
        (evalBinOp op w (truncateWidth w (vregs lhs)) (truncateWidth w (vregs rhs))),
       locals)
    | .loadLocal w dst slot _ =>
      (updateVReg vregs dst (truncateWidth w (locals slot)), locals)
    | .storeLocal w slot src _ =>
      (vregs, updateLocal locals slot (truncateWidth w (vregs src)))
  | .ext eop =>
    match eop with
    | .call retDst argSrc callTag =>
      let argVal := truncateWidth .w64 (vregs argSrc)
      (updateVReg vregs retDst (truncateWidth .w64 (sem.evalCall callTag argVal)), locals)
    | .multiOp tag earlyUses earlyDefs lateUses lateDefs _ =>
      let earlyIn := readVOperands vregs earlyUses
      let earlyOut := sem.evalEarly tag earlyIn
      let vregs1 := writeVOperands vregs earlyDefs earlyOut
      let lateIn := readVOperands vregs1 lateUses
      let lateOut := sem.evalLate tag earlyIn lateIn
      let vregs2 := writeVOperands vregs1 lateDefs lateOut
      (vregs2, locals)

/-- Executes a sequence of `VInst`s via `List.foldl` (`0` `._unsafe_rec`). -/
@[expose] noncomputable def execVInsts (sem : MultiOpSemantics) (vregs : VReg → Nat)
    (locals : LocalSlot → Nat) (insts : List VInst) :
    (VReg → Nat) × (LocalSlot → Nat) :=
  List.foldl (fun p vi => execVInst sem p.1 p.2 vi) (vregs, locals) insts

/-- Executes one basic-block step of `VFunc`, returning `VRetObs` on return. -/
@[expose] noncomputable def stepVFuncFull (sem : MultiOpSemantics) (vf : VFunc)
    (s : VState) : StepResult VState VRetObs :=
  match listNth vf.blocks s.block with
  | none => .stuck
  | some blk =>
    let p := execVInsts sem s.vregs s.locals blk.insts
    match blk.term with
    | .ret src =>
      .terminal { retVal := truncateWidth .w64 (p.1 src), vregs := p.1 }
    | .br target =>
      .continue_ { block := target, vregs := p.1, locals := p.2 }
    | .condBr cond tTarget fTarget =>
      let nextBlk := if Nat.beq (truncateWidth .w64 (p.1 cond)) 0 then fTarget else tTarget
      .continue_ { block := nextBlk, vregs := p.1, locals := p.2 }

/-- Executes one basic-block step of `VFunc` with scalar `Nat` return
observation. -/
@[expose] noncomputable def stepVFunc (sem : MultiOpSemantics) (vf : VFunc)
    (s : VState) : StepResult VState Nat :=
  match stepVFuncFull sem vf s with
  | .continue_ s' => .continue_ s'
  | .terminal obs => .terminal obs.retVal
  | .stuck => .stuck

@[expose] noncomputable def anVRegMachineFull (sem : MultiOpSemantics) (vf : VFunc) :
    Machine VState VRetObs where
  step := stepVFuncFull sem vf

@[expose] noncomputable def anVRegMachine (sem : MultiOpSemantics) (vf : VFunc) :
    Machine VState Nat where
  step := stepVFunc sem vf

/-! ## 3. Allocated Machine IR (`AllocFunc`) with `EditMove`s and Split Phases -/

/-- A single width-tagged move edit (`into := from_`) emitted by register
allocation for spills, reloads, parallel-move resolution, edge reconciliation,
or shrink-wrapped callee-save preservation. -/
structure EditMove where
  into : Allocation
  from_ : Allocation
  width : LaneView

/-- Allocated scalar instruction (`3` constructors). -/
inductive MScalarOp where
  | const (w : LaneView) (dst : Allocation) (val : Nat) (clobbers : List PReg := [])
  | mov (w : LaneView) (dst src : Allocation) (clobbers : List PReg := [])
  | zext (wDst wSrc : LaneView) (dst src : Allocation) (clobbers : List PReg := [])

/-- Allocated arithmetic and local-slot instruction (`3` constructors). -/
inductive MMemOp where
  | binop (op : BinOp) (w : LaneView) (dst lhs rhs : Allocation) (clobbers : List PReg := [])
  | loadLocal (w : LaneView) (dst : Allocation) (slot : LocalSlot) (clobbers : List PReg := [])
  | storeLocal (w : LaneView) (slot : LocalSlot) (src : Allocation) (clobbers : List PReg := [])

/-- Allocated call and split-phase multi-operand instruction (`2` constructors).
 -/
inductive MExtOp where
  | call (retDst argSrc : Allocation) (callTag : Nat) (callerSaved : List PReg)
  | multiOp (tag : Nat) (earlyUses earlyDefs lateUses lateDefs : List MOperand)
      (clobbers : List PReg := [])

/-- Allocated instruction operation (`3` constructors, `0` `_sparseCasesOn`). -/
inductive MInstOp where
  | scalar (op : MScalarOp)
  | mem (op : MMemOp)
  | ext (op : MExtOp)

@[expose] def MInstOp.const (w : LaneView) (dst : Allocation) (val : Nat)
    (clobbers : List PReg := []) : MInstOp :=
  .scalar (.const w dst val clobbers)

@[expose] def MInstOp.mov (w : LaneView) (dst src : Allocation)
    (clobbers : List PReg := []) : MInstOp :=
  .scalar (.mov w dst src clobbers)

@[expose] def MInstOp.zext (wDst wSrc : LaneView) (dst src : Allocation)
    (clobbers : List PReg := []) : MInstOp :=
  .scalar (.zext wDst wSrc dst src clobbers)

@[expose] def MInstOp.binop (op : BinOp) (w : LaneView)
    (dst lhs rhs : Allocation) (clobbers : List PReg := []) : MInstOp :=
  .mem (.binop op w dst lhs rhs clobbers)

@[expose] def MInstOp.loadLocal (w : LaneView) (dst : Allocation)
    (slot : LocalSlot) (clobbers : List PReg := []) : MInstOp :=
  .mem (.loadLocal w dst slot clobbers)

@[expose] def MInstOp.storeLocal (w : LaneView) (slot : LocalSlot)
    (src : Allocation) (clobbers : List PReg := []) : MInstOp :=
  .mem (.storeLocal w slot src clobbers)

@[expose] def MInstOp.call (retDst argSrc : Allocation) (callTag : Nat)
    (callerSaved : List PReg) : MInstOp :=
  .ext (.call retDst argSrc callTag callerSaved)

@[expose] def MInstOp.multiOp (tag : Nat)
    (earlyUses earlyDefs lateUses lateDefs : List MOperand)
    (clobbers : List PReg := []) : MInstOp :=
  .ext (.multiOp tag earlyUses earlyDefs lateUses lateDefs clobbers)

/-- Allocated instruction pairing pre-instruction move edits with its op. -/
structure AllocatedInst where
  edits : List EditMove
  op : MInstOp

/-- Allocated block terminator with pre-terminator and per-edge move edits. -/
inductive MTermOp where
  | ret (edits : List EditMove) (src : Allocation)
  | br (edits : List EditMove) (target : BlockId)
  | condBr (edits : List EditMove) (cond : Allocation)
      (tEdits : List EditMove) (tTarget : BlockId)
      (fEdits : List EditMove) (fTarget : BlockId)

/-- Basic block in the allocated IR. -/
structure AllocatedBlock where
  insts : List AllocatedInst
  term : MTermOp

/-- Register-allocated function in the allocated IR. -/
structure AllocFunc where
  numPRegs : Nat
  numSpills : Nat
  numLocals : Nat
  entry : BlockId
  blocks : List AllocatedBlock

/-- Concrete execution state of an `AllocFunc`. -/
structure AllocState where
  block : BlockId
  pregs : PReg → Nat
  spills : SpillSlot → Nat
  locals : LocalSlot → Nat

/-- Full terminal observation of `AllocFunc`, exposing the return value and
final physical register/spill maps at `ret`. -/
structure AllocRetObs where
  retVal : Nat
  pregs : PReg → Nat
  spills : SpillSlot → Nat

/-- Executes one width-tagged `EditMove`. -/
@[expose] def execEditMove (pregs : PReg → Nat) (spills : SpillSlot → Nat)
    (m : EditMove) : (PReg → Nat) × (SpillSlot → Nat) :=
  let v := readAllocWidth pregs spills m.from_ m.width
  writeAllocWidth pregs spills m.into m.width v

/-- Executes a list of `EditMove`s sequentially via `List.foldl`. -/
@[expose] def execEditMoves (pregs : PReg → Nat) (spills : SpillSlot → Nat)
    (ms : List EditMove) : (PReg → Nat) × (SpillSlot → Nat) :=
  List.foldl (fun p m => execEditMove p.1 p.2 m) (pregs, spills) ms

/-- Reads a list of allocated operands from `(pregs, spills)`. -/
@[expose] noncomputable def readMOperands (pregs : PReg → Nat) (spills : SpillSlot → Nat)
    (ops : List MOperand) : List Nat :=
  listMap (fun o => readAllocWidth pregs spills o.alloc o.width) ops

/-- Writes output values sequentially along `ops : List MOperand`. -/
@[expose] noncomputable def writeMOperands (pregs : PReg → Nat) (spills : SpillSlot → Nat)
    (ops : List MOperand) (vals : List Nat) :
    (PReg → Nat) × (SpillSlot → Nat) :=
  List.foldr
    (fun o ih ps vs =>
      match vs with
      | [] => ih (writeAllocWidth ps.1 ps.2 o.alloc o.width 0) []
      | v :: vs' => ih (writeAllocWidth ps.1 ps.2 o.alloc o.width v) vs')
    (fun ps _ => ps)
    ops (pregs, spills) vals

theorem writeMOperands_nil (pregs : PReg → Nat) (spills : SpillSlot → Nat)
    (vals : List Nat) :
    writeMOperands pregs spills [] vals = (pregs, spills) :=
  rfl

theorem writeMOperands_cons (pregs : PReg → Nat) (spills : SpillSlot → Nat)
    (o : MOperand) (os : List MOperand) (vals : List Nat) :
    writeMOperands pregs spills (o :: os) vals =
      match vals with
      | [] =>
        let ps1 := writeAllocWidth pregs spills o.alloc o.width 0
        writeMOperands ps1.1 ps1.2 os []
      | v :: vs' =>
        let ps1 := writeAllocWidth pregs spills o.alloc o.width v
        writeMOperands ps1.1 ps1.2 os vs' :=
  rfl

/-- Exact ABI entry/return, call-clobber, and physical register-file bound
specification (`entryBindings` replaces unsound `Top`; `retRequired` enforces
return invariants such as callee-saved register tokens; `callerSaved` specifies
registers clobbered by every `.call` instruction regardless of untrusted
`AllocFunc` declarations; `numPRegs` bounds the trusted physical register file
so untrusted allocators cannot inflate `AllocFunc.numPRegs`). -/
structure AbiConfig where
  entryBindings : SymState
  retRequired : SymState
  callerSaved : List PReg := []
  numPRegs : Nat := 16

/-- Empty ABI configuration (no seeded entry parameters, no callee-saved or
caller-saved registers, 16-register physical file bound). -/
@[expose] def emptyAbi : AbiConfig where
  entryBindings := []
  retRequired := []
  callerSaved := []
  numPRegs := 16

/-- Executes one `MInstOp` on `(pregs, spills, locals)` under `abi`. On `.call`,
both `abi.callerSaved` and the instruction's declared `callerSaved` are
clobbered and `sem.evalCall` evaluates on the allocated argument value. For
`multiOp`, `lateUses` are read strictly **after** `earlyDefs` and `clobbers`. -/
@[expose] noncomputable def execMInstOp (sem : MultiOpSemantics) (clobberVal : PReg → Nat)
    (abi : AbiConfig) (pregs : PReg → Nat) (spills : SpillSlot → Nat)
    (locals : LocalSlot → Nat) (op : MInstOp) :
    (PReg → Nat) × (SpillSlot → Nat) × (LocalSlot → Nat) :=
  match op with
  | .scalar sop =>
    match sop with
    | .const w dst val clobbers =>
      let pregs1 := applyPRegClobbers pregs clobberVal clobbers
      let ps2 := writeAllocWidth pregs1 spills dst w val
      (ps2.1, ps2.2, locals)
    | .mov w dst src clobbers =>
      let v := readAllocWidth pregs spills src w
      let pregs1 := applyPRegClobbers pregs clobberVal clobbers
      let ps2 := writeAllocWidth pregs1 spills dst w v
      (ps2.1, ps2.2, locals)
    | .zext wDst wSrc dst src clobbers =>
      let v := readAllocWidth pregs spills src wSrc
      let pregs1 := applyPRegClobbers pregs clobberVal clobbers
      let ps2 := writeAllocWidth pregs1 spills dst wDst v
      (ps2.1, ps2.2, locals)
  | .mem mop =>
    match mop with
    | .binop bop w dst lhs rhs clobbers =>
      let vL := readAllocWidth pregs spills lhs w
      let vR := readAllocWidth pregs spills rhs w
      let pregs1 := applyPRegClobbers pregs clobberVal clobbers
      let ps2 := writeAllocWidth pregs1 spills dst w (evalBinOp bop w vL vR)
      (ps2.1, ps2.2, locals)
    | .loadLocal w dst slot clobbers =>
      let v := truncateWidth w (locals slot)
      let pregs1 := applyPRegClobbers pregs clobberVal clobbers
      let ps2 := writeAllocWidth pregs1 spills dst w v
      (ps2.1, ps2.2, locals)
    | .storeLocal w slot src clobbers =>
      let v := readAllocWidth pregs spills src w
      let pregs1 := applyPRegClobbers pregs clobberVal clobbers
      (pregs1, spills, updateLocal locals slot v)
  | .ext eop =>
    match eop with
    | .call retDst argSrc callTag callerSaved =>
      let argVal := readAllocWidth pregs spills argSrc .w64
      let pregs1 := applyPRegClobbers pregs clobberVal (abi.callerSaved ++ callerSaved)
      let ps2 := writeAllocWidth pregs1 spills retDst .w64 (sem.evalCall callTag argVal)
      (ps2.1, ps2.2, locals)
    | .multiOp tag earlyUses earlyDefs lateUses lateDefs clobbers =>
      let earlyIn := readMOperands pregs spills earlyUses
      let earlyOut := sem.evalEarly tag earlyIn
      let ps1 := writeMOperands pregs spills earlyDefs earlyOut
      let pregs2 := applyPRegClobbers ps1.1 clobberVal clobbers
      let lateIn := readMOperands pregs2 ps1.2 lateUses
      let lateOut := sem.evalLate tag earlyIn lateIn
      let ps3 := writeMOperands pregs2 ps1.2 lateDefs lateOut
      (ps3.1, ps3.2, locals)

/-- Executes one `AllocatedInst` (`edits` followed by `op`). -/
@[expose] noncomputable def execAllocatedInst (sem : MultiOpSemantics) (clobberVal : PReg → Nat)
    (abi : AbiConfig) (pregs : PReg → Nat) (spills : SpillSlot → Nat)
    (locals : LocalSlot → Nat) (ai : AllocatedInst) :
    (PReg → Nat) × (SpillSlot → Nat) × (LocalSlot → Nat) :=
  let ps1 := execEditMoves pregs spills ai.edits
  execMInstOp sem clobberVal abi ps1.1 ps1.2 locals ai.op

/-- Executes a sequence of `AllocatedInst`s via `List.foldl`. -/
@[expose] noncomputable def execAllocatedInsts (sem : MultiOpSemantics) (clobberVal : PReg → Nat)
    (abi : AbiConfig) (pregs : PReg → Nat) (spills : SpillSlot → Nat)
    (locals : LocalSlot → Nat) (ais : List AllocatedInst) :
    (PReg → Nat) × (SpillSlot → Nat) × (LocalSlot → Nat) :=
  List.foldl (fun t ai => execAllocatedInst sem clobberVal abi t.1 t.2.1 t.2.2 ai)
    (pregs, spills, locals) ais

/-- Executes one basic-block step of `AllocFunc`, returning `AllocRetObs` at
`ret`. -/
@[expose] noncomputable def stepAllocFuncFull (sem : MultiOpSemantics) (clobberVal : PReg → Nat)
    (abi : AbiConfig) (af : AllocFunc) (s : AllocState) :
    StepResult AllocState AllocRetObs :=
  match listNth af.blocks s.block with
  | none => .stuck
  | some ablk =>
    let t1 := execAllocatedInsts sem clobberVal abi s.pregs s.spills s.locals ablk.insts
    match ablk.term with
    | .ret edits src =>
      let ps2 := execEditMoves t1.1 t1.2.1 edits
      .terminal
        { retVal := readAllocWidth ps2.1 ps2.2 src .w64
        , pregs := ps2.1
        , spills := ps2.2 }
    | .br edits target =>
      let ps2 := execEditMoves t1.1 t1.2.1 edits
      .continue_ { block := target, pregs := ps2.1, spills := ps2.2, locals := t1.2.2 }
    | .condBr edits cond tEdits tTarget fEdits fTarget =>
      let ps2 := execEditMoves t1.1 t1.2.1 edits
      if Nat.beq (readAllocWidth ps2.1 ps2.2 cond .w64) 0 then
        let psF := execEditMoves ps2.1 ps2.2 fEdits
        .continue_ { block := fTarget, pregs := psF.1, spills := psF.2, locals := t1.2.2 }
      else
        let psT := execEditMoves ps2.1 ps2.2 tEdits
        .continue_ { block := tTarget, pregs := psT.1, spills := psT.2, locals := t1.2.2 }

/-- Executes one basic-block step of `AllocFunc` with scalar `Nat` observation.
 -/
@[expose] noncomputable def stepAllocFunc (sem : MultiOpSemantics) (clobberVal : PReg → Nat)
    (abi : AbiConfig) (af : AllocFunc) (s : AllocState) :
    StepResult AllocState Nat :=
  match stepAllocFuncFull sem clobberVal abi af s with
  | .continue_ s' => .continue_ s'
  | .terminal obs => .terminal obs.retVal
  | .stuck => .stuck

@[expose] noncomputable def anAllocMachineFull (sem : MultiOpSemantics) (clobberVal : PReg → Nat)
    (abi : AbiConfig) (af : AllocFunc) : Machine AllocState AllocRetObs where
  step := stepAllocFuncFull sem clobberVal abi af

@[expose] noncomputable def anAllocMachine (sem : MultiOpSemantics) (clobberVal : PReg → Nat)
    (abi : AbiConfig) (af : AllocFunc) : Machine AllocState Nat where
  step := stepAllocFunc sem clobberVal abi af

/-! ## 4. Repaired Linear Forward Symbolic Checker (`checkRegAlloc`) -/

/-- Checks whether an `Allocation` lies within `(numPRegs, numSpills)`. -/
@[expose] def wfAlloc (numPRegs numSpills : Nat) (a : Allocation) : Bool :=
  match a with
  | .preg r => Nat.blt r.idx numPRegs
  | .spill s => Nat.blt s numSpills

/-- Whether `a` is a spill slot. -/
@[expose] def isSpillAlloc : Allocation → Bool
  | .preg _ => false
  | .spill _ => true

/-- Checks whether every clobbered `PReg` lies within `numPRegs`. -/
@[expose] noncomputable def wfClobbers (numPRegs : Nat) (clobbers : List PReg) : Bool :=
  listAll (fun r => Nat.blt r.idx numPRegs) clobbers

/-- Checks that every required physical register in `req` appears in `actual`.
 -/
@[expose] noncomputable def pregListSubset (req actual : List PReg) : Bool :=
  listAll (fun r => listAny (fun a => PReg.beq a r) actual) req

/-- Checks operand allocation bounds and `OperandConstraint` (explicit 6-arm
match, `0` `_sparseCasesOn`). When `allowReuse = false`, `.reuse _` is
rejected. -/
@[expose] def checkOperandConstraint (numPRegs numSpills : Nat)
    (earlyUseAllocs : List Allocation) (allowReuse : Bool) (op : MOperand) : Bool :=
  wfAlloc numPRegs numSpills op.alloc &&
  match op.constraint with
  | .any => true
  | .reg =>
    match op.alloc with
    | .preg _ => true
    | .spill _ => false
  | .stack =>
    match op.alloc with
    | .preg _ => false
    | .spill _ => true
  | .fixedReg r =>
    match op.alloc with
    | .preg r' => PReg.beq r' r
    | .spill _ => false
  | .reuse idx =>
    if allowReuse then
      match op.alloc with
      | .spill _ => false
      | .preg _ =>
        match listNth earlyUseAllocs idx with
        | none => false
        | some expected => Allocation.beq op.alloc expected
    else false
  | .limit maxP =>
    match op.alloc with
    | .preg r => Nat.blt r.idx maxP
    | .spill _ => false

/-- Gap 1 fix: unconditionally kills all width bindings in `m.into`'s family
before copying width-matching bindings from `m.from_`. -/
@[expose] noncomputable def updateEditMove (st : SymState) (m : EditMove) : SymState :=
  let kept := killAllocFamily st m.into
  let copied :=
    listMap (fun b => { alloc := m.into, width := m.width, vreg := b.vreg })
      (listFilter
        (fun b => Allocation.beq b.alloc m.from_ && LaneView.beq b.width m.width) st)
  kept ++ copied

/-- Validates and steps a sequence of `EditMove`s via `List.foldl`, rejecting
out-of-bounds allocations and stack-to-stack moves. -/
@[expose] noncomputable def checkEditMoves (numPRegs numSpills : Nat) (st : SymState)
    (edits : List EditMove) : Option SymState :=
  List.foldl
    (fun acc m =>
      match acc with
      | none => none
      | some cur =>
        if wfAlloc numPRegs numSpills m.into &&
           wfAlloc numPRegs numSpills m.from_ &&
           !(isSpillAlloc m.into && isSpillAlloc m.from_) then
          some (updateEditMove cur m)
        else none)
    (some st) edits

/-- Symbolic transfer for defining `v` in `dst` at width `w`: kills every width
binding in `dst`'s family and every stale location holding `v`, then records
`{ alloc := dst, width := w, vreg := v }`. -/
@[expose] noncomputable def updateDef (st : SymState) (dst : Allocation) (w : LaneView)
    (v : VReg) : SymState :=
  { alloc := dst, width := w, vreg := v } ::
    listFilter (fun b => !(Allocation.beq b.alloc dst) && !(Nat.beq b.vreg v)) st

/-- Checks that no two allocations in `xs` belong to the same physical
allocation family (`0` `._unsafe_rec` via `List.foldr`). -/
@[expose] noncomputable def noDupAllocs (xs : List Allocation) : Bool :=
  List.foldr
    (fun a ih seen =>
      if listAny (fun s => Allocation.beq s a) seen then false
      else ih (a :: seen))
    (fun _ => true)
    xs []

/-- Checks that no allocation in `defs_` aliases any allocation in `uses_`. -/
@[expose] noncomputable def allocsDisjoint (defs_ uses_ : List Allocation) : Bool :=
  listAll (fun d => listAll (fun u => !(Allocation.beq d u)) uses_) defs_

/-- Checks a list of `Use` operands against `vOps` and `st`, enforcing
structural equality of `VOperand.constraint` and `MOperand.constraint`
(`0` `._unsafe_rec`). -/
@[expose] noncomputable def checkUseOperands (numPRegs numSpills : Nat)
    (earlyUseAllocs : List Allocation) (st : SymState)
    (vOps : List VOperand) (mOps : List MOperand) : Bool :=
  List.foldr
    (fun vo ih ms =>
      match ms with
      | [] => false
      | mo :: ms' =>
        LaneView.beq vo.width mo.width &&
        OperandConstraint.beq vo.constraint mo.constraint &&
        checkOperandConstraint numPRegs numSpills earlyUseAllocs false mo &&
        hasVRegWidth st mo.alloc vo.width vo.vreg &&
        ih ms')
    (fun ms => match ms with | [] => true | _ :: _ => false)
    vOps mOps

/-- Checks a list of `Def` operands against `vOps`, enforcing structural
equality of `VOperand.constraint` and `MOperand.constraint` and updating `st`
sequentially (`0` `._unsafe_rec`). -/
@[expose] noncomputable def checkDefOperands (numPRegs numSpills : Nat)
    (earlyUseAllocs : List Allocation) (allowReuse : Bool) (st : SymState)
    (vOps : List VOperand) (mOps : List MOperand) : Option SymState :=
  List.foldr
    (fun vo ih cur ms =>
      match ms with
      | [] => none
      | mo :: ms' =>
        if LaneView.beq vo.width mo.width &&
           OperandConstraint.beq vo.constraint mo.constraint &&
           checkOperandConstraint numPRegs numSpills earlyUseAllocs allowReuse mo then
          ih (updateDef cur mo.alloc vo.width vo.vreg) ms'
        else none)
    (fun cur ms => match ms with | [] => some cur | _ :: _ => none)
    vOps st mOps

/-- Validates scalar instruction ops, enforcing `vClobbers ⊆ mClobbers`. -/
@[expose] noncomputable def checkMScalarOp (numPRegs numSpills : Nat) (st : SymState)
    (vi : VScalarOp) (op : MScalarOp) : Option SymState :=
  match vi, op with
  | .const vw vDst vVal vClobbers, .const mw mDst mVal clobbers =>
    if LaneView.beq vw mw && Nat.beq vVal mVal &&
       wfAlloc numPRegs numSpills mDst && wfClobbers numPRegs clobbers &&
       pregListSubset vClobbers clobbers then
      some (updateDef (killPRegFamilies st clobbers) mDst vw vDst)
    else none
  | .mov vw vDst vSrc vClobbers, .mov mw mDst mSrc clobbers =>
    if LaneView.beq vw mw && hasVRegWidth st mSrc vw vSrc &&
       wfAlloc numPRegs numSpills mDst && wfAlloc numPRegs numSpills mSrc &&
       wfClobbers numPRegs clobbers && pregListSubset vClobbers clobbers then
      some (updateDef (killPRegFamilies st clobbers) mDst vw vDst)
    else none
  | .zext vwDst vwSrc vDst vSrc vClobbers, .zext mwDst mwSrc mDst mSrc clobbers =>
    if LaneView.beq vwDst mwDst && LaneView.beq vwSrc mwSrc &&
       hasVRegWidth st mSrc vwSrc vSrc &&
       wfAlloc numPRegs numSpills mDst && wfAlloc numPRegs numSpills mSrc &&
       wfClobbers numPRegs clobbers && pregListSubset vClobbers clobbers then
      some (updateDef (killPRegFamilies st clobbers) mDst vwDst vDst)
    else none
  | .const _ _ _ _, .mov _ _ _ _ => none
  | .const _ _ _ _, .zext _ _ _ _ _ => none
  | .mov _ _ _ _, .const _ _ _ _ => none
  | .mov _ _ _ _, .zext _ _ _ _ _ => none
  | .zext _ _ _ _ _, .const _ _ _ _ => none
  | .zext _ _ _ _ _, .mov _ _ _ _ => none

/-- Validates arithmetic and local-slot instruction ops, enforcing
`vClobbers ⊆ mClobbers`. -/
@[expose] noncomputable def checkMMemOp (numPRegs numSpills numLocals : Nat) (st : SymState)
    (vi : VMemOp) (op : MMemOp) : Option SymState :=
  match vi, op with
  | .binop vOp vw vDst vLhs vRhs vClobbers, .binop mOp mw mDst mLhs mRhs clobbers =>
    if BinOp.beq vOp mOp && LaneView.beq vw mw &&
       hasVRegWidth st mLhs vw vLhs && hasVRegWidth st mRhs vw vRhs &&
       wfAlloc numPRegs numSpills mDst &&
       wfAlloc numPRegs numSpills mLhs &&
       wfAlloc numPRegs numSpills mRhs &&
       wfClobbers numPRegs clobbers && pregListSubset vClobbers clobbers then
      some (updateDef (killPRegFamilies st clobbers) mDst vw vDst)
    else none
  | .loadLocal vw vDst vSlot vClobbers, .loadLocal mw mDst mSlot clobbers =>
    if LaneView.beq vw mw && Nat.beq vSlot mSlot && Nat.blt vSlot numLocals &&
       wfAlloc numPRegs numSpills mDst && wfClobbers numPRegs clobbers &&
       pregListSubset vClobbers clobbers then
      some (updateDef (killPRegFamilies st clobbers) mDst vw vDst)
    else none
  | .storeLocal vw vSlot vSrc vClobbers, .storeLocal mw mSlot mSrc clobbers =>
    if LaneView.beq vw mw && Nat.beq vSlot mSlot && Nat.blt vSlot numLocals &&
       hasVRegWidth st mSrc vw vSrc && wfAlloc numPRegs numSpills mSrc &&
       wfClobbers numPRegs clobbers && pregListSubset vClobbers clobbers then
      some (killPRegFamilies st clobbers)
    else none
  | .binop _ _ _ _ _ _, .loadLocal _ _ _ _ => none
  | .binop _ _ _ _ _ _, .storeLocal _ _ _ _ => none
  | .loadLocal _ _ _ _, .binop _ _ _ _ _ _ => none
  | .loadLocal _ _ _ _, .storeLocal _ _ _ _ => none
  | .storeLocal _ _ _ _, .binop _ _ _ _ _ _ => none
  | .storeLocal _ _ _ _, .loadLocal _ _ _ _ => none

/-- Validates call and split-phase `multiOp` instructions, fixing Gaps 2 & 3
and enforcing `abi.callerSaved ⊆ callerSaved` and `vClobbers ⊆ mClobbers`:
- Never early-returns when `Reuse(_)` is present;
- Enforces `Early` `Def` disjointness from `Early` `Use`s;
- Enforces `noDupAllocs` across all `Def`s (`earlyDefs ++ lateDefs`);
- Checks all `Late` `Use`s strictly after `Early` `Def`s and `clobbers`. -/
@[expose] noncomputable def checkMExtOp (abi : AbiConfig) (numPRegs numSpills : Nat)
    (st : SymState) (vi : VExtOp) (op : MExtOp) : Option SymState :=
  match vi, op with
  | .call vRetDst vArgSrc vCallTag, .call mRetDst mArgSrc mCallTag callerSaved =>
    if Nat.beq vCallTag mCallTag &&
       hasVRegWidth st mArgSrc .w64 vArgSrc &&
       wfAlloc numPRegs numSpills mRetDst &&
       wfAlloc numPRegs numSpills mArgSrc &&
       wfClobbers numPRegs abi.callerSaved &&
       wfClobbers numPRegs callerSaved &&
       pregListSubset abi.callerSaved callerSaved then
      some (updateDef (killPRegFamilies st (abi.callerSaved ++ callerSaved))
        mRetDst .w64 vRetDst)
    else none
  | .multiOp vTag vEU vED vLU vLD vClobbers,
    .multiOp mTag mEU mED mLU mLD clobbers =>
    let euAllocs := listMap (fun m => m.alloc) mEU
    let edAllocs := listMap (fun m => m.alloc) mED
    let ldAllocs := listMap (fun m => m.alloc) mLD
    if Nat.beq vTag mTag &&
       wfClobbers numPRegs clobbers &&
       pregListSubset vClobbers clobbers &&
       checkUseOperands numPRegs numSpills euAllocs st vEU mEU &&
       allocsDisjoint edAllocs euAllocs &&
       noDupAllocs (edAllocs ++ ldAllocs) then
      match checkDefOperands numPRegs numSpills euAllocs false st vED mED with
      | none => none
      | some st1 =>
        let st2 := killPRegFamilies st1 clobbers
        if checkUseOperands numPRegs numSpills euAllocs st2 vLU mLU then
          checkDefOperands numPRegs numSpills euAllocs true st2 vLD mLD
        else none
    else none
  | .call _ _ _, .multiOp _ _ _ _ _ _ => none
  | .multiOp _ _ _ _ _ _, .call _ _ _ _ => none

/-- Validates one `MInstOp` against `VInst`. -/
@[expose] noncomputable def checkMInstOp (abi : AbiConfig) (numPRegs numSpills numLocals : Nat)
    (st : SymState) (vi : VInst) (op : MInstOp) : Option SymState :=
  match vi, op with
  | .scalar sv, .scalar sm => checkMScalarOp numPRegs numSpills st sv sm
  | .mem mv, .mem mm => checkMMemOp numPRegs numSpills numLocals st mv mm
  | .ext ev, .ext em => checkMExtOp abi numPRegs numSpills st ev em
  | .scalar _, .mem _ => none
  | .scalar _, .ext _ => none
  | .mem _, .scalar _ => none
  | .mem _, .ext _ => none
  | .ext _, .scalar _ => none
  | .ext _, .mem _ => none

/-- Validates one `AllocatedInst` (`edits` followed by `op`). -/
@[expose] noncomputable def checkAllocatedInst (abi : AbiConfig)
    (numPRegs numSpills numLocals : Nat) (st : SymState)
    (vi : VInst) (ai : AllocatedInst) : Option SymState :=
  match checkEditMoves numPRegs numSpills st ai.edits with
  | none => none
  | some st1 => checkMInstOp abi numPRegs numSpills numLocals st1 vi ai.op

/-- Validates a lockstep sequence of instructions (`0` `._unsafe_rec`). -/
@[expose] noncomputable def checkAllocatedInsts (abi : AbiConfig)
    (numPRegs numSpills numLocals : Nat) (st : SymState)
    (vis : List VInst) (ais : List AllocatedInst) : Option SymState :=
  List.foldr
    (fun vi ih cur rem =>
      match rem with
      | [] => none
      | ai :: rem' =>
        match checkAllocatedInst abi numPRegs numSpills numLocals cur vi ai with
        | none => none
        | some st' => ih st' rem')
    (fun cur rem => match rem with | [] => some cur | _ :: _ => none)
    vis st ais

/-- Validates a block terminator against `abi.retRequired` and `blockIn`. -/
@[expose] noncomputable def checkTerm (abi : AbiConfig) (numPRegs numSpills : Nat)
    (blockIn : List SymState) (st : SymState)
    (vt : VTerm) (mt : MTermOp) : Bool :=
  match vt, mt with
  | .ret vSrc, .ret edits mSrc =>
    match checkEditMoves numPRegs numSpills st edits with
    | none => false
    | some st1 =>
      hasVRegWidth st1 mSrc .w64 vSrc &&
      wfAlloc numPRegs numSpills mSrc &&
      subState abi.retRequired st1
  | .br vTarget, .br edits mTarget =>
    if Nat.beq vTarget mTarget then
      match checkEditMoves numPRegs numSpills st edits, listNth blockIn mTarget with
      | some st1, some stTarget => subState stTarget st1
      | some _, none => false
      | none, some _ => false
      | none, none => false
    else false
  | .condBr vCond vT vF, .condBr edits mCond tEdits mT fEdits mF =>
    if Nat.beq vT mT && Nat.beq vF mF then
      match checkEditMoves numPRegs numSpills st edits with
      | none => false
      | some st1 =>
        if hasVRegWidth st1 mCond .w64 vCond && wfAlloc numPRegs numSpills mCond then
          match checkEditMoves numPRegs numSpills st1 tEdits with
          | none => false
          | some stT =>
            match checkEditMoves numPRegs numSpills st1 fEdits with
            | none => false
            | some stF =>
              match listNth blockIn mT with
              | none => false
              | some reqT =>
                match listNth blockIn mF with
                | none => false
                | some reqF => subState reqT stT && subState reqF stF
        else false
    else false
  | .ret _, .br _ _ => false
  | .ret _, .condBr _ _ _ _ _ _ => false
  | .br _, .ret _ _ => false
  | .br _, .condBr _ _ _ _ _ _ => false
  | .condBr _ _ _, .ret _ _ => false
  | .condBr _ _ _, .br _ _ => false

/-- Validates a single basic block against its entry state certificate. -/
@[expose] noncomputable def checkBlock (abi : AbiConfig) (numPRegs numSpills numLocals : Nat)
    (blockIn : List SymState) (stEntry : SymState)
    (vblk : VBlock) (ablk : AllocatedBlock) : Bool :=
  match checkAllocatedInsts abi numPRegs numSpills numLocals stEntry vblk.insts ablk.insts with
  | none => false
  | some stEnd => checkTerm abi numPRegs numSpills blockIn stEnd vblk.term ablk.term

/-- Validates all blocks in lockstep (`0` `._unsafe_rec`). -/
@[expose] noncomputable def checkBlocks (abi : AbiConfig) (numPRegs numSpills numLocals : Nat)
    (blockIn : List SymState) (sts : List SymState)
    (vbs : List VBlock) (abs_ : List AllocatedBlock) : Bool :=
  List.foldr
    (fun st ih vRem aRem =>
      match vRem, aRem with
      | vb :: vbs', ab :: abs' =>
        checkBlock abi numPRegs numSpills numLocals blockIn st vb ab && ih vbs' abs'
      | [], _ => false
      | _ :: _, [] => false)
    (fun vRem aRem =>
      match vRem, aRem with
      | [], [] => true
      | [], _ :: _ => false
      | _ :: _, [] => false
      | _ :: _, _ :: _ => false)
    sts vbs abs_

/-- Gap 4 fix: validates that `blockIn[entry]` exists and every binding it
claims is present in the exact `abi.entryBindings` (no `Top` lattice state). -/
@[expose] noncomputable def checkEntryState (abi : AbiConfig) (entry : BlockId)
    (blockIn : List SymState) : Bool :=
  match listNth blockIn entry with
  | none => false
  | some stEntry => subState stEntry abi.entryBindings

/-- Top-level linear forward symbolic register-allocation validator for a
multi-block CFG function `(vf, af)` given `abi` and per-block entry state
certificate `blockIn`. -/
@[expose] noncomputable def checkRegAlloc (abi : AbiConfig) (vf : VFunc) (af : AllocFunc)
    (blockIn : List SymState) : Bool :=
  Nat.ble af.numPRegs abi.numPRegs &&
  Nat.beq vf.numLocals af.numLocals &&
  Nat.beq vf.entry af.entry &&
  checkEntryState abi vf.entry blockIn &&
  checkBlocks abi af.numPRegs af.numSpills af.numLocals
    blockIn blockIn vf.blocks af.blocks

/-- Any allocation accepted by `checkRegAlloc` stays within the trusted ABI
physical register-file bound `abi.numPRegs`. -/
theorem checkRegAlloc_numPRegs_le {abi : AbiConfig} {vf : VFunc}
    {af : AllocFunc} {blockIn : List SymState}
    (hCheck : checkRegAlloc abi vf af blockIn = true) :
    af.numPRegs ≤ abi.numPRegs := by
  unfold checkRegAlloc at hCheck
  exact (nat_ble_iff af.numPRegs abi.numPRegs).1
    (bool_and_left (bool_and_left (bool_and_left (bool_and_left hCheck))))

/-! ## 5. Soundness Proof (`checkRegAlloc_sound_full` and `checkRegAlloc_sound`) -/

/-- Agreement of local slots `< numLocals` between `VState` and `AllocState`. -/
@[expose] def LocalCompat (numLocals : Nat) (vlocals mlocals : LocalSlot → Nat) : Prop :=
  ∀ slot, slot < numLocals → mlocals slot = vlocals slot

theorem updateEditMove_compat {st : SymState} {vregs : VReg → Nat}
    {pregs : PReg → Nat} {spills : SpillSlot → Nat}
    (hCompat : StateCompat st vregs pregs spills) (m : EditMove) :
    StateCompat (updateEditMove st m) vregs
      (execEditMove pregs spills m).1 (execEditMove pregs spills m).2 := by
  intro b hMem
  unfold updateEditMove at hMem
  cases mem_append_cases hMem with
  | inl hKept =>
    exact killAllocFamily_write_compat hCompat m.into m.width
      (readAllocWidth pregs spills m.from_ m.width) b hKept
  | inr hCopied =>
    have ⟨b0, hInF, hEqB⟩ := mem_listMap hCopied
    have ⟨hInSt, hCond⟩ := mem_listFilter hInF
    have hAlloc : b0.alloc = m.from_ := alloc_eq_of_beq (bool_and_left hCond)
    have hWidth : b0.width = m.width := laneView_eq_of_beq (bool_and_right hCond)
    subst hEqB
    unfold execEditMove
    change readAllocWidth (writeAllocWidth pregs spills m.into m.width
      (readAllocWidth pregs spills m.from_ m.width)).1
      (writeAllocWidth pregs spills m.into m.width
      (readAllocWidth pregs spills m.from_ m.width)).2 m.into m.width =
      truncateWidth m.width (vregs b0.vreg)
    rw [readAllocWidth_writeAllocWidth_same]
    have hB0 := hCompat b0 hInSt
    rw [hAlloc, hWidth] at hB0
    rw [hB0, truncateWidth_idem]

private theorem checkEditMoves_foldl_none (numPRegs numSpills : Nat) :
    ∀ (edits : List EditMove),
      List.foldl
        (fun acc m =>
          match acc with
          | none => none
          | some cur =>
            if wfAlloc numPRegs numSpills m.into &&
               wfAlloc numPRegs numSpills m.from_ &&
               !(isSpillAlloc m.into && isSpillAlloc m.from_) then
              some (updateEditMove cur m)
            else none)
        none edits = none
  | [] => rfl
  | _ :: ms => checkEditMoves_foldl_none numPRegs numSpills ms

theorem checkEditMoves_compat {numPRegs numSpills : Nat} :
    ∀ (edits : List EditMove) {st st' : SymState} {vregs : VReg → Nat}
      {pregs : PReg → Nat} {spills : SpillSlot → Nat},
      checkEditMoves numPRegs numSpills st edits = some st' →
      StateCompat st vregs pregs spills →
      StateCompat st' vregs
        (execEditMoves pregs spills edits).1
        (execEditMoves pregs spills edits).2
  | [], _, _, _, _, _, hCheck, hCompat => by
    injection hCheck with hEq
    subst hEq
    exact hCompat
  | m :: ms, st, st', vregs, pregs, spills, hCheck, hCompat => by
    change List.foldl _
      (if wfAlloc numPRegs numSpills m.into &&
          wfAlloc numPRegs numSpills m.from_ &&
          !(isSpillAlloc m.into && isSpillAlloc m.from_) then
        some (updateEditMove st m) else none) ms = some st' at hCheck
    cases hOk : (wfAlloc numPRegs numSpills m.into &&
                 wfAlloc numPRegs numSpills m.from_ &&
                 !(isSpillAlloc m.into && isSpillAlloc m.from_)) with
    | false =>
      rw [hOk] at hCheck
      change List.foldl _ none ms = some st' at hCheck
      rw [checkEditMoves_foldl_none numPRegs numSpills ms] at hCheck
      nomatch hCheck
    | true =>
      rw [hOk] at hCheck
      exact checkEditMoves_compat ms hCheck (updateEditMove_compat hCompat m)

theorem updateDef_compat {st : SymState} {vregs : VReg → Nat}
    {pregs : PReg → Nat} {spills : SpillSlot → Nat}
    (hCompat : StateCompat st vregs pregs spills)
    (dst : Allocation) (w : LaneView) (v : VReg) (rawVal : Nat) :
    StateCompat (updateDef st dst w v)
      (updateVReg vregs v (truncateWidth w rawVal))
      (writeAllocWidth pregs spills dst w rawVal).1
      (writeAllocWidth pregs spills dst w rawVal).2 := by
  intro b hMem
  cases hMem with
  | head =>
    change readAllocWidth (writeAllocWidth pregs spills dst w rawVal).1
      (writeAllocWidth pregs spills dst w rawVal).2 dst w =
      truncateWidth w (updateVReg vregs v (truncateWidth w rawVal) v)
    rw [readAllocWidth_writeAllocWidth_same, updateVReg_eq, truncateWidth_idem]
  | tail _ hInF =>
    have ⟨hInSt, hCond⟩ := mem_listFilter hInF
    have hNeDst : b.alloc ≠ dst :=
      alloc_ne_of_beq_false (bool_not_true_eq_false (bool_and_left hCond))
    have hNeVB : Nat.beq b.vreg v = false :=
      bool_not_true_eq_false (bool_and_right hCond)
    have hNeV : b.vreg ≠ v := fun hEq => by
      subst hEq; rw [nat_beq_refl] at hNeVB; nomatch hNeVB
    rw [readAllocWidth_writeAllocWidth_ne pregs spills hNeDst]
    rw [updateVReg_ne vregs hNeV]
    exact hCompat b hInSt

theorem checkUseOperands_sound {numPRegs numSpills : Nat}
    {earlyUseAllocs : List Allocation} {st : SymState}
    {vregs : VReg → Nat} {pregs : PReg → Nat} {spills : SpillSlot → Nat}
    (hCompat : StateCompat st vregs pregs spills) :
    ∀ (vOps : List VOperand) (mOps : List MOperand),
      checkUseOperands numPRegs numSpills earlyUseAllocs st vOps mOps = true →
      readMOperands pregs spills mOps = readVOperands vregs vOps
  | [], [], _ => rfl
  | [], _ :: _, h => nomatch h
  | _ :: _, [], h => nomatch h
  | vo :: vos, mo :: mos, h => by
    have hRest := bool_and_right h
    have hPrefix := bool_and_left h
    have hHas := bool_and_right hPrefix
    have hW := laneView_eq_of_beq (bool_and_left (bool_and_left (bool_and_left hPrefix)))
    have hHeadEq := hasVRegWidth_sound hCompat hHas
    change readAllocWidth pregs spills mo.alloc mo.width ::
        readMOperands pregs spills mos =
      truncateWidth vo.width (vregs vo.vreg) :: readVOperands vregs vos
    rw [← hW, hHeadEq, checkUseOperands_sound hCompat vos mos hRest]

theorem checkDefOperands_sound {numPRegs numSpills : Nat}
    {earlyUseAllocs : List Allocation} {allowReuse : Bool} :
    ∀ (vOps : List VOperand) (mOps : List MOperand) (vals : List Nat)
      {st st' : SymState} {vregs : VReg → Nat}
      {pregs : PReg → Nat} {spills : SpillSlot → Nat},
      checkDefOperands numPRegs numSpills earlyUseAllocs allowReuse st vOps mOps = some st' →
      StateCompat st vregs pregs spills →
      StateCompat st'
        (writeVOperands vregs vOps vals)
        (writeMOperands pregs spills mOps vals).1
        (writeMOperands pregs spills mOps vals).2
  | [], [], _, _, _, _, _, _, hChk, hCompat => by
    injection hChk with hEq
    subst hEq
    exact hCompat
  | [], _ :: _, _, _, _, _, _, _, hChk, _ => nomatch hChk
  | _ :: _, [], _, _, _, _, _, _, hChk, _ => nomatch hChk
  | vo :: vos, mo :: mos, vals, st, st', vregs, pregs, spills, hChk, hCompat => by
    change (if (LaneView.beq vo.width mo.width &&
      OperandConstraint.beq vo.constraint mo.constraint &&
      checkOperandConstraint numPRegs numSpills earlyUseAllocs allowReuse mo) = true then
      checkDefOperands numPRegs numSpills earlyUseAllocs allowReuse
        (updateDef st mo.alloc vo.width vo.vreg) vos mos else none) = some st' at hChk
    cases hCond : (LaneView.beq vo.width mo.width &&
        OperandConstraint.beq vo.constraint mo.constraint &&
        checkOperandConstraint numPRegs numSpills earlyUseAllocs allowReuse mo) with
    | false => rw [hCond] at hChk; nomatch hChk
    | true =>
      rw [hCond] at hChk
      have hW : vo.width = mo.width := laneView_eq_of_beq (bool_and_left (bool_and_left hCond))
      cases vals with
      | nil =>
        rw [writeVOperands_cons, writeMOperands_cons]
        rw [← hW]
        exact checkDefOperands_sound vos mos [] hChk
          (updateDef_compat hCompat mo.alloc vo.width vo.vreg 0)
      | cons v vs' =>
        rw [writeVOperands_cons, writeMOperands_cons]
        rw [← hW]
        exact checkDefOperands_sound vos mos vs' hChk
          (updateDef_compat hCompat mo.alloc vo.width vo.vreg v)

theorem checkMInstOp_sound {sem : MultiOpSemantics} {clobberVal : PReg → Nat}
    {abi : AbiConfig} {numPRegs numSpills numLocals : Nat} {st st' : SymState}
    {vregs : VReg → Nat} {vlocals mlocals : LocalSlot → Nat}
    {pregs : PReg → Nat} {spills : SpillSlot → Nat}
    {vi : VInst} {op : MInstOp}
    (hCheck : checkMInstOp abi numPRegs numSpills numLocals st vi op = some st')
    (hCompat : StateCompat st vregs pregs spills)
    (hLoc : LocalCompat numLocals vlocals mlocals) :
    let pv := execVInst sem vregs vlocals vi
    let pm := execMInstOp sem clobberVal abi pregs spills mlocals op
    StateCompat st' pv.1 pm.1 pm.2.1 ∧
    LocalCompat numLocals pv.2 pm.2.2 := by
  cases vi with
  | scalar sv =>
    cases op with
    | scalar sm =>
      cases sv with
      | const vw vDst vVal vClobbers =>
        cases sm with
        | const mw mDst mVal clobbers =>
          change (if (LaneView.beq vw mw && Nat.beq vVal mVal &&
            wfAlloc numPRegs numSpills mDst && wfClobbers numPRegs clobbers &&
            pregListSubset vClobbers clobbers) = true then
            some (updateDef (killPRegFamilies st clobbers) mDst vw vDst) else none) = some st' at hCheck
          cases hC : (LaneView.beq vw mw && Nat.beq vVal mVal &&
              wfAlloc numPRegs numSpills mDst && wfClobbers numPRegs clobbers &&
              pregListSubset vClobbers clobbers) with
          | false => rw [hC] at hCheck; nomatch hCheck
          | true =>
            rw [hC] at hCheck
            injection hCheck with hSt; subst hSt
            have hCore := bool_and_left hC
            have hW := laneView_eq_of_beq (bool_and_left (bool_and_left (bool_and_left hCore)))
            have hVal := nat_eq_of_beq (bool_and_right (bool_and_left (bool_and_left hCore)))
            subst hW; subst hVal
            exact ⟨updateDef_compat (killPRegFamilies_compat clobberVal clobbers hCompat)
              mDst vw vDst vVal, hLoc⟩
        | mov _ _ _ _ => nomatch hCheck
        | zext _ _ _ _ _ => nomatch hCheck
      | mov vw vDst vSrc vClobbers =>
        cases sm with
        | const _ _ _ _ => nomatch hCheck
        | mov mw mDst mSrc clobbers =>
          change (if (LaneView.beq vw mw && hasVRegWidth st mSrc vw vSrc &&
            wfAlloc numPRegs numSpills mDst && wfAlloc numPRegs numSpills mSrc &&
            wfClobbers numPRegs clobbers && pregListSubset vClobbers clobbers) = true then
            some (updateDef (killPRegFamilies st clobbers) mDst vw vDst) else none) = some st' at hCheck
          cases hC : (LaneView.beq vw mw && hasVRegWidth st mSrc vw vSrc &&
              wfAlloc numPRegs numSpills mDst && wfAlloc numPRegs numSpills mSrc &&
              wfClobbers numPRegs clobbers && pregListSubset vClobbers clobbers) with
          | false => rw [hC] at hCheck; nomatch hCheck
          | true =>
            rw [hC] at hCheck
            injection hCheck with hSt; subst hSt
            have hInner := bool_and_left (bool_and_left (bool_and_left (bool_and_left hC)))
            have hW := laneView_eq_of_beq (bool_and_left hInner)
            have hHas := bool_and_right hInner
            subst hW
            have hSrcEq := hasVRegWidth_sound hCompat hHas
            refine ⟨?_, hLoc⟩
            dsimp only [execVInst, execMInstOp]
            rw [hSrcEq]
            have hDef := updateDef_compat (killPRegFamilies_compat clobberVal clobbers hCompat)
              mDst vw vDst (truncateWidth vw (vregs vSrc))
            rw [truncateWidth_idem] at hDef
            exact hDef
        | zext _ _ _ _ _ => nomatch hCheck
      | zext vwDst vwSrc vDst vSrc vClobbers =>
        cases sm with
        | const _ _ _ _ => nomatch hCheck
        | mov _ _ _ _ => nomatch hCheck
        | zext mwDst mwSrc mDst mSrc clobbers =>
          change (if (LaneView.beq vwDst mwDst && LaneView.beq vwSrc mwSrc &&
            hasVRegWidth st mSrc vwSrc vSrc &&
            wfAlloc numPRegs numSpills mDst && wfAlloc numPRegs numSpills mSrc &&
            wfClobbers numPRegs clobbers && pregListSubset vClobbers clobbers) = true then
            some (updateDef (killPRegFamilies st clobbers) mDst vwDst vDst) else none) = some st' at hCheck
          cases hC : (LaneView.beq vwDst mwDst && LaneView.beq vwSrc mwSrc &&
              hasVRegWidth st mSrc vwSrc vSrc &&
              wfAlloc numPRegs numSpills mDst && wfAlloc numPRegs numSpills mSrc &&
              wfClobbers numPRegs clobbers && pregListSubset vClobbers clobbers) with
          | false => rw [hC] at hCheck; nomatch hCheck
          | true =>
            rw [hC] at hCheck
            injection hCheck with hSt; subst hSt
            have hInner := bool_and_left (bool_and_left (bool_and_left (bool_and_left hC)))
            have hHas := bool_and_right hInner
            have hWs := bool_and_left hInner
            have hWDst := laneView_eq_of_beq (bool_and_left hWs)
            have hWSrc := laneView_eq_of_beq (bool_and_right hWs)
            subst hWDst; subst hWSrc
            have hSrcEq := hasVRegWidth_sound hCompat hHas
            refine ⟨?_, hLoc⟩
            dsimp only [execVInst, execMInstOp]
            rw [hSrcEq]
            exact updateDef_compat (killPRegFamilies_compat clobberVal clobbers hCompat)
              mDst vwDst vDst (truncateWidth vwSrc (vregs vSrc))
    | mem _ => nomatch hCheck
    | ext _ => nomatch hCheck
  | mem mv =>
    cases op with
    | scalar _ => nomatch hCheck
    | mem mm =>
      cases mv with
      | binop vOp vw vDst vLhs vRhs vClobbers =>
        cases mm with
        | binop mOp mw mDst mLhs mRhs clobbers =>
          change (if (BinOp.beq vOp mOp && LaneView.beq vw mw &&
            hasVRegWidth st mLhs vw vLhs && hasVRegWidth st mRhs vw vRhs &&
            wfAlloc numPRegs numSpills mDst &&
            wfAlloc numPRegs numSpills mLhs &&
            wfAlloc numPRegs numSpills mRhs &&
            wfClobbers numPRegs clobbers && pregListSubset vClobbers clobbers) = true then
            some (updateDef (killPRegFamilies st clobbers) mDst vw vDst) else none) = some st' at hCheck
          cases hC : (BinOp.beq vOp mOp && LaneView.beq vw mw &&
              hasVRegWidth st mLhs vw vLhs && hasVRegWidth st mRhs vw vRhs &&
              wfAlloc numPRegs numSpills mDst &&
              wfAlloc numPRegs numSpills mLhs &&
              wfAlloc numPRegs numSpills mRhs &&
              wfClobbers numPRegs clobbers && pregListSubset vClobbers clobbers) with
          | false => rw [hC] at hCheck; nomatch hCheck
          | true =>
            rw [hC] at hCheck
            injection hCheck with hSt; subst hSt
            have hP4 := bool_and_left (bool_and_left (bool_and_left (bool_and_left (bool_and_left hC))))
            have hRhs := bool_and_right hP4
            have hP3 := bool_and_left hP4
            have hLhs := bool_and_right hP3
            have hP2 := bool_and_left hP3
            have hOp := binOp_eq_of_beq (bool_and_left hP2)
            have hW := laneView_eq_of_beq (bool_and_right hP2)
            subst hOp; subst hW
            have hLhsEq := hasVRegWidth_sound hCompat hLhs
            have hRhsEq := hasVRegWidth_sound hCompat hRhs
            refine ⟨?_, hLoc⟩
            dsimp only [execVInst, execMInstOp]
            rw [hLhsEq, hRhsEq]
            have hDef := updateDef_compat (killPRegFamilies_compat clobberVal clobbers hCompat)
              mDst vw vDst (evalBinOp vOp vw (truncateWidth vw (vregs vLhs)) (truncateWidth vw (vregs vRhs)))
            cases vOp with
            | add =>
              dsimp only [evalBinOp] at hDef
              dsimp only [evalBinOp]
              rw [truncateWidth_idem] at hDef
              exact hDef
            | sub =>
              dsimp only [evalBinOp] at hDef
              dsimp only [evalBinOp]
              rw [truncateWidth_idem] at hDef
              exact hDef
            | mul =>
              dsimp only [evalBinOp] at hDef
              dsimp only [evalBinOp]
              rw [truncateWidth_idem] at hDef
              exact hDef
        | loadLocal _ _ _ _ => nomatch hCheck
        | storeLocal _ _ _ _ => nomatch hCheck
      | loadLocal vw vDst vSlot vClobbers =>
        cases mm with
        | binop _ _ _ _ _ _ => nomatch hCheck
        | loadLocal mw mDst mSlot clobbers =>
          change (if (LaneView.beq vw mw && Nat.beq vSlot mSlot && Nat.blt vSlot numLocals &&
            wfAlloc numPRegs numSpills mDst && wfClobbers numPRegs clobbers &&
            pregListSubset vClobbers clobbers) = true then
            some (updateDef (killPRegFamilies st clobbers) mDst vw vDst) else none) = some st' at hCheck
          cases hC : (LaneView.beq vw mw && Nat.beq vSlot mSlot && Nat.blt vSlot numLocals &&
              wfAlloc numPRegs numSpills mDst && wfClobbers numPRegs clobbers &&
              pregListSubset vClobbers clobbers) with
          | false => rw [hC] at hCheck; nomatch hCheck
          | true =>
            rw [hC] at hCheck
            injection hCheck with hSt; subst hSt
            have hP3 := bool_and_left (bool_and_left (bool_and_left hC))
            have hLt := (nat_blt_iff vSlot numLocals).1 (bool_and_right hP3)
            have hP2 := bool_and_left hP3
            have hW := laneView_eq_of_beq (bool_and_left hP2)
            have hSlot := nat_eq_of_beq (bool_and_right hP2)
            subst hW; subst hSlot
            have hLocEq := hLoc vSlot hLt
            refine ⟨?_, hLoc⟩
            dsimp only [execVInst, execMInstOp]
            rw [hLocEq]
            have hDef := updateDef_compat (killPRegFamilies_compat clobberVal clobbers hCompat)
              mDst vw vDst (truncateWidth vw (vlocals vSlot))
            rw [truncateWidth_idem] at hDef
            exact hDef
        | storeLocal _ _ _ _ => nomatch hCheck
      | storeLocal vw vSlot vSrc vClobbers =>
        cases mm with
        | binop _ _ _ _ _ _ => nomatch hCheck
        | loadLocal _ _ _ _ => nomatch hCheck
        | storeLocal mw mSlot mSrc clobbers =>
          change (if (LaneView.beq vw mw && Nat.beq vSlot mSlot && Nat.blt vSlot numLocals &&
            hasVRegWidth st mSrc vw vSrc && wfAlloc numPRegs numSpills mSrc &&
            wfClobbers numPRegs clobbers && pregListSubset vClobbers clobbers) = true then
            some (killPRegFamilies st clobbers) else none) = some st' at hCheck
          cases hC : (LaneView.beq vw mw && Nat.beq vSlot mSlot && Nat.blt vSlot numLocals &&
              hasVRegWidth st mSrc vw vSrc && wfAlloc numPRegs numSpills mSrc &&
              wfClobbers numPRegs clobbers && pregListSubset vClobbers clobbers) with
          | false => rw [hC] at hCheck; nomatch hCheck
          | true =>
            rw [hC] at hCheck
            injection hCheck with hSt; subst hSt
            have hP4 := bool_and_left (bool_and_left (bool_and_left hC))
            have hHas := bool_and_right hP4
            have hP2 := bool_and_left (bool_and_left hP4)
            have hW := laneView_eq_of_beq (bool_and_left hP2)
            have hSlot := nat_eq_of_beq (bool_and_right hP2)
            subst hW; subst hSlot
            have hSrcEq := hasVRegWidth_sound hCompat hHas
            refine ⟨killPRegFamilies_compat clobberVal clobbers hCompat, ?_⟩
            intro s hs
            dsimp only [execVInst, execMInstOp, updateLocal]
            rw [hSrcEq]
            cases Nat.beq s vSlot with
            | true => rfl
            | false => exact hLoc s hs
    | ext _ => nomatch hCheck
  | ext ev =>
    cases op with
    | scalar _ => nomatch hCheck
    | mem _ => nomatch hCheck
    | ext em =>
      cases ev with
      | call vRetDst vArgSrc vCallTag =>
        cases em with
        | call mRetDst mArgSrc mCallTag callerSaved =>
          change (if (Nat.beq vCallTag mCallTag && hasVRegWidth st mArgSrc .w64 vArgSrc &&
            wfAlloc numPRegs numSpills mRetDst && wfAlloc numPRegs numSpills mArgSrc &&
            wfClobbers numPRegs abi.callerSaved && wfClobbers numPRegs callerSaved &&
            pregListSubset abi.callerSaved callerSaved) = true then
            some (updateDef (killPRegFamilies st (abi.callerSaved ++ callerSaved))
              mRetDst .w64 vRetDst)
            else none) = some st' at hCheck
          cases hC : (Nat.beq vCallTag mCallTag && hasVRegWidth st mArgSrc .w64 vArgSrc &&
              wfAlloc numPRegs numSpills mRetDst && wfAlloc numPRegs numSpills mArgSrc &&
              wfClobbers numPRegs abi.callerSaved && wfClobbers numPRegs callerSaved &&
              pregListSubset abi.callerSaved callerSaved) with
          | false => rw [hC] at hCheck; nomatch hCheck
          | true =>
            rw [hC] at hCheck
            injection hCheck with hSt; subst hSt
            have hPair :=
              bool_and_left (bool_and_left (bool_and_left (bool_and_left (bool_and_left hC))))
            have hTag := nat_eq_of_beq (bool_and_left hPair)
            have hArgHas := bool_and_right hPair
            subst hTag
            have hArgEq := hasVRegWidth_sound hCompat hArgHas
            refine ⟨?_, hLoc⟩
            dsimp only [execVInst, execMInstOp]
            rw [hArgEq]
            exact updateDef_compat
              (killPRegFamilies_compat clobberVal (abi.callerSaved ++ callerSaved) hCompat)
              mRetDst .w64 vRetDst
              (sem.evalCall vCallTag (truncateWidth .w64 (vregs vArgSrc)))
        | multiOp _ _ _ _ _ _ => nomatch hCheck
      | multiOp vTag vEU vED vLU vLD vClobbers =>
        cases em with
        | call _ _ _ _ => nomatch hCheck
        | multiOp mTag mEU mED mLU mLD clobbers =>
          unfold checkMInstOp checkMExtOp at hCheck
          dsimp only at hCheck
          cases hPre : (Nat.beq vTag mTag && wfClobbers numPRegs clobbers &&
              pregListSubset vClobbers clobbers &&
              checkUseOperands numPRegs numSpills (listMap (fun m => m.alloc) mEU) st vEU mEU &&
              allocsDisjoint (listMap (fun m => m.alloc) mED) (listMap (fun m => m.alloc) mEU) &&
              noDupAllocs (listMap (fun m => m.alloc) mED ++ listMap (fun m => m.alloc) mLD)) with
          | false => rw [hPre] at hCheck; nomatch hCheck
          | true =>
            rw [hPre, ite_true_of rfl] at hCheck
            have hP3 := bool_and_left (bool_and_left hPre)
            have hEU := bool_and_right hP3
            have hTag := nat_eq_of_beq (bool_and_left (bool_and_left (bool_and_left hP3)))
            subst hTag
            have hEarlyInEq := checkUseOperands_sound hCompat vEU mEU hEU
            cases hED : checkDefOperands numPRegs numSpills
                (listMap (fun m => m.alloc) mEU) false st vED mED with
            | none => rw [hED] at hCheck; nomatch hCheck
            | some st1 =>
              rw [hED] at hCheck
              dsimp only at hCheck
              cases hLU : checkUseOperands numPRegs numSpills
                  (listMap (fun m => m.alloc) mEU) (killPRegFamilies st1 clobbers) vLU mLU with
              | false => rw [hLU] at hCheck; nomatch hCheck
              | true =>
                rw [hLU, ite_true_of rfl] at hCheck
                refine ⟨?_, hLoc⟩
                dsimp only [execVInst, execMInstOp]
                rw [hEarlyInEq]
                have hCompat1 := checkDefOperands_sound vED mED
                  (sem.evalEarly vTag (readVOperands vregs vEU)) hED hCompat
                have hCompat2 := killPRegFamilies_compat clobberVal clobbers hCompat1
                have hLateInEq := checkUseOperands_sound hCompat2 vLU mLU hLU
                rw [hLateInEq]
                exact checkDefOperands_sound vLD mLD
                  (sem.evalLate vTag (readVOperands vregs vEU)
                    (readVOperands (writeVOperands vregs vED (sem.evalEarly vTag (readVOperands vregs vEU))) vLU))
                  hCheck hCompat2

theorem checkAllocatedInst_sound {sem : MultiOpSemantics} {clobberVal : PReg → Nat}
    {abi : AbiConfig} {numPRegs numSpills numLocals : Nat} {st st' : SymState}
    {vregs : VReg → Nat} {vlocals mlocals : LocalSlot → Nat}
    {pregs : PReg → Nat} {spills : SpillSlot → Nat}
    {vi : VInst} {ai : AllocatedInst}
    (hCheck : checkAllocatedInst abi numPRegs numSpills numLocals st vi ai = some st')
    (hCompat : StateCompat st vregs pregs spills)
    (hLoc : LocalCompat numLocals vlocals mlocals) :
    let pv := execVInst sem vregs vlocals vi
    let pm := execAllocatedInst sem clobberVal abi pregs spills mlocals ai
    StateCompat st' pv.1 pm.1 pm.2.1 ∧
    LocalCompat numLocals pv.2 pm.2.2 := by
  unfold checkAllocatedInst at hCheck
  cases hEd : checkEditMoves numPRegs numSpills st ai.edits with
  | none => rw [hEd] at hCheck; nomatch hCheck
  | some st1 =>
    rw [hEd] at hCheck
    exact checkMInstOp_sound hCheck (checkEditMoves_compat ai.edits hEd hCompat) hLoc

theorem checkAllocatedInsts_sound {sem : MultiOpSemantics} {clobberVal : PReg → Nat}
    {abi : AbiConfig} {numPRegs numSpills numLocals : Nat} :
    ∀ (vis : List VInst) (ais : List AllocatedInst) {st st' : SymState}
      {vregs : VReg → Nat} {vlocals mlocals : LocalSlot → Nat}
      {pregs : PReg → Nat} {spills : SpillSlot → Nat},
      checkAllocatedInsts abi numPRegs numSpills numLocals st vis ais = some st' →
      StateCompat st vregs pregs spills →
      LocalCompat numLocals vlocals mlocals →
      let pv := execVInsts sem vregs vlocals vis
      let pm := execAllocatedInsts sem clobberVal abi pregs spills mlocals ais
      StateCompat st' pv.1 pm.1 pm.2.1 ∧
      LocalCompat numLocals pv.2 pm.2.2
  | [], [], _, _, _, _, _, _, _, hCheck, hCompat, hLoc => by
    injection hCheck with hEq
    subst hEq
    exact ⟨hCompat, hLoc⟩
  | [], _ :: _, _, _, _, _, _, _, _, hCheck, _, _ => nomatch hCheck
  | _ :: _, [], _, _, _, _, _, _, _, hCheck, _, _ => nomatch hCheck
  | vi :: vis, ai :: ais, st, st', vregs, vlocals, mlocals, pregs, spills,
      hCheck, hCompat, hLoc => by
    change (match checkAllocatedInst abi numPRegs numSpills numLocals st vi ai with
      | none => none
      | some st1 => checkAllocatedInsts abi numPRegs numSpills numLocals st1 vis ais) = some st' at hCheck
    cases hOne : checkAllocatedInst abi numPRegs numSpills numLocals st vi ai with
    | none => rw [hOne] at hCheck; nomatch hCheck
    | some st1 =>
      rw [hOne] at hCheck
      have ⟨hC1, hL1⟩ := checkAllocatedInst_sound (sem := sem) (clobberVal := clobberVal)
        hOne hCompat hLoc
      exact checkAllocatedInsts_sound vis ais hCheck hC1 hL1

theorem checkBlocks_get {abi : AbiConfig} {numPRegs numSpills numLocals : Nat}
    {blockIn : List SymState} :
    ∀ (sts : List SymState) (vbs : List VBlock) (abs_ : List AllocatedBlock)
      (b : BlockId) {vb : VBlock},
      checkBlocks abi numPRegs numSpills numLocals blockIn sts vbs abs_ = true →
      listNth vbs b = some vb →
      ∃ st ab, listNth sts b = some st ∧ listNth abs_ b = some ab ∧
        checkBlock abi numPRegs numSpills numLocals blockIn st vb ab = true
  | [], [], _, b, _, _, hVb => by cases b <;> nomatch hVb
  | [], _ :: _, [], _, _, hChk, _ => nomatch hChk
  | [], _ :: _, _ :: _, _, _, hChk, _ => nomatch hChk
  | _ :: _, [], _, b, _, _, hVb => by cases b <;> nomatch hVb
  | _ :: _, _ :: _, [], _, _, hChk, _ => nomatch hChk
  | st :: _, vb0 :: _, ab0 :: _, 0, vb, hChk, hVb => by
    injection hVb with hEq
    subst hEq
    exact ⟨st, ab0, rfl, rfl, bool_and_left hChk⟩
  | _ :: sts, _ :: vbs, _ :: abs_, b' + 1, _, hChk, hVb =>
    checkBlocks_get sts vbs abs_ b' (bool_and_right hChk) hVb

/-- Relational invariant linking `VState` and `AllocState` across CFG steps. -/
@[expose] def AllocRel (numLocals : Nat) (blockIn : List SymState)
    (vs : VState) (as_ : AllocState) : Prop :=
  vs.block = as_.block ∧
  LocalCompat numLocals vs.locals as_.locals ∧
  ∃ st, listNth blockIn vs.block = some st ∧
    StateCompat st vs.vregs as_.pregs as_.spills

/-- **Entry Compatibility Lemma:** If `checkRegAlloc` accepts, then any concrete
entry state satisfying `abi.entryBindings` satisfies `AllocRel` at `vf.entry`.
 -/
theorem checkRegAlloc_entry_rel {abi : AbiConfig} {vf : VFunc} {af : AllocFunc}
    {blockIn : List SymState}
    (hCheck : checkRegAlloc abi vf af blockIn = true)
    (vs0 : VState) (as0 : AllocState)
    (hVBlk : vs0.block = vf.entry)
    (hABlk : as0.block = af.entry)
    (hLoc : LocalCompat vf.numLocals vs0.locals as0.locals)
    (hEntryCompat : StateCompat abi.entryBindings vs0.vregs as0.pregs as0.spills) :
    AllocRel vf.numLocals blockIn vs0 as0 := by
  unfold checkRegAlloc at hCheck
  have hP3 := bool_and_left hCheck
  have hEntryChk := bool_and_right hP3
  have hEntryEq : vf.entry = af.entry := nat_eq_of_beq (bool_and_right (bool_and_left hP3))
  unfold checkEntryState at hEntryChk
  cases hNth : listNth blockIn vf.entry with
  | none => rw [hNth] at hEntryChk; nomatch hEntryChk
  | some stEntry =>
    rw [hNth] at hEntryChk
    refine ⟨?_, hLoc, stEntry, ?_, subState_compat hEntryChk hEntryCompat⟩
    · rw [hVBlk, hABlk, hEntryEq]
    · rw [hVBlk]; exact hNth

/-- **Main Relational Soundness Theorem (`checkRegAlloc_sound_full`):**
Every multi-block allocation accepted by `checkRegAlloc` refines the source
`VFunc` in lockstep, preserves return values, and establishes
`StateCompat abi.retRequired` at every return terminator. -/
theorem checkRegAlloc_sound_full (sem : MultiOpSemantics) (clobberVal : PReg → Nat)
    (abi : AbiConfig) (vf : VFunc) (af : AllocFunc) (blockIn : List SymState)
    (hCheck : checkRegAlloc abi vf af blockIn = true) :
    RefinesWith (anVRegMachineFull sem vf) (anAllocMachineFull sem clobberVal abi af)
      (AllocRel vf.numLocals blockIn)
      (fun vo ao =>
        ao.retVal = vo.retVal ∧
        StateCompat abi.retRequired vo.vregs ao.pregs ao.spills) := by
  unfold checkRegAlloc at hCheck
  have hBlocks := bool_and_right hCheck
  have hNumLocals : vf.numLocals = af.numLocals :=
    nat_eq_of_beq (bool_and_right (bool_and_left (bool_and_left (bool_and_left hCheck))))
  intro vs as_ hRel
  have ⟨hBlkEq, hLocCompat, stEntry, hStEntry, hStCompat⟩ := hRel
  dsimp only [anVRegMachineFull, anAllocMachineFull, stepVFuncFull, stepAllocFuncFull]
  cases hVb : listNth vf.blocks vs.block with
  | none => exact True.intro
  | some vblk =>
    have ⟨stEntry', ablk, hStEntry', hAb, hCheckBlk⟩ :=
      checkBlocks_get blockIn vf.blocks af.blocks vs.block hBlocks hVb
    rw [hStEntry] at hStEntry'
    injection hStEntry' with hStEq
    subst hStEq
    rw [← hBlkEq, hAb]
    dsimp only
    unfold checkBlock at hCheckBlk
    cases hInsts : checkAllocatedInsts abi af.numPRegs af.numSpills af.numLocals
        stEntry vblk.insts ablk.insts with
    | none => rw [hInsts] at hCheckBlk; nomatch hCheckBlk
    | some stEnd =>
      rw [hInsts] at hCheckBlk
      dsimp only at hCheckBlk
      have hLocCompat' : LocalCompat af.numLocals vs.locals as_.locals := by
        rw [← hNumLocals]; exact hLocCompat
      have ⟨hEndCompat, hEndLoc⟩ :=
        checkAllocatedInsts_sound (sem := sem) (clobberVal := clobberVal)
          vblk.insts ablk.insts hInsts hStCompat hLocCompat'
      have hEndLocV : LocalCompat vf.numLocals
          (execVInsts sem vs.vregs vs.locals vblk.insts).2
          (execAllocatedInsts sem clobberVal abi as_.pregs as_.spills as_.locals ablk.insts).2.2 := by
        rw [hNumLocals]; exact hEndLoc
      cases hVt : vblk.term with
      | ret vSrc =>
        cases hMt : ablk.term with
        | ret edits mSrc =>
          rw [hVt, hMt] at hCheckBlk
          unfold checkTerm at hCheckBlk
          dsimp only at hCheckBlk
          cases hEd : checkEditMoves af.numPRegs af.numSpills stEnd edits with
          | none => rw [hEd] at hCheckBlk; nomatch hCheckBlk
          | some stRet =>
            rw [hEd] at hCheckBlk
            dsimp only at hCheckBlk
            have hRetReq := bool_and_right hCheckBlk
            have hHas := bool_and_left (bool_and_left hCheckBlk)
            have hRetCompat := checkEditMoves_compat edits hEd hEndCompat
            have hValEq := hasVRegWidth_sound hRetCompat hHas
            exact ⟨_, rfl, hValEq, subState_compat hRetReq hRetCompat⟩
        | br _ _ => rw [hVt, hMt] at hCheckBlk; nomatch hCheckBlk
        | condBr _ _ _ _ _ _ => rw [hVt, hMt] at hCheckBlk; nomatch hCheckBlk
      | br vTarget =>
        cases hMt : ablk.term with
        | ret _ _ => rw [hVt, hMt] at hCheckBlk; nomatch hCheckBlk
        | br edits mTarget =>
          rw [hVt, hMt] at hCheckBlk
          unfold checkTerm at hCheckBlk
          dsimp only at hCheckBlk
          cases hTgtB : Nat.beq vTarget mTarget with
          | false => rw [hTgtB] at hCheckBlk; nomatch hCheckBlk
          | true =>
            rw [hTgtB, ite_true_of rfl] at hCheckBlk
            have hTarget : vTarget = mTarget := nat_eq_of_beq hTgtB
            subst hTarget
            cases hEd : checkEditMoves af.numPRegs af.numSpills stEnd edits with
            | none =>
              rw [hEd] at hCheckBlk
              cases hReq : listNth blockIn vTarget <;> rw [hReq] at hCheckBlk <;> nomatch hCheckBlk
            | some stBr =>
              rw [hEd] at hCheckBlk
              cases hReq : listNth blockIn vTarget with
              | none => rw [hReq] at hCheckBlk; nomatch hCheckBlk
              | some stTarget =>
                rw [hReq] at hCheckBlk
                dsimp only at hCheckBlk
                have hBrCompat := checkEditMoves_compat edits hEd hEndCompat
                have hTargetCompat := subState_compat hCheckBlk hBrCompat
                exact ⟨_, rfl, rfl, hEndLocV, stTarget, hReq, hTargetCompat⟩
        | condBr _ _ _ _ _ _ => rw [hVt, hMt] at hCheckBlk; nomatch hCheckBlk
      | condBr vCond vT vF =>
        cases hMt : ablk.term with
        | ret _ _ => rw [hVt, hMt] at hCheckBlk; nomatch hCheckBlk
        | br _ _ => rw [hVt, hMt] at hCheckBlk; nomatch hCheckBlk
        | condBr edits mCond tEdits mT fEdits mF =>
          rw [hVt, hMt] at hCheckBlk
          unfold checkTerm at hCheckBlk
          dsimp only at hCheckBlk
          cases hTargets : (Nat.beq vT mT && Nat.beq vF mF) with
          | false => rw [hTargets] at hCheckBlk; nomatch hCheckBlk
          | true =>
            rw [hTargets, ite_true_of rfl] at hCheckBlk
            have hT : vT = mT := nat_eq_of_beq (bool_and_left hTargets)
            have hF : vF = mF := nat_eq_of_beq (bool_and_right hTargets)
            subst hT; subst hF
            cases hEd : checkEditMoves af.numPRegs af.numSpills stEnd edits with
            | none => rw [hEd] at hCheckBlk; nomatch hCheckBlk
            | some stCond =>
              rw [hEd] at hCheckBlk
              dsimp only at hCheckBlk
              cases hCondOk : (hasVRegWidth stCond mCond .w64 vCond &&
                  wfAlloc af.numPRegs af.numSpills mCond) with
              | false => rw [hCondOk] at hCheckBlk; nomatch hCheckBlk
              | true =>
                rw [hCondOk, ite_true_of rfl] at hCheckBlk
                have hCondCompat := checkEditMoves_compat edits hEd hEndCompat
                have hCondEq := hasVRegWidth_sound hCondCompat (bool_and_left hCondOk)
                cases hEdT : checkEditMoves af.numPRegs af.numSpills stCond tEdits with
                | none => rw [hEdT] at hCheckBlk; nomatch hCheckBlk
                | some stT =>
                  rw [hEdT] at hCheckBlk
                  dsimp only at hCheckBlk
                  cases hEdF : checkEditMoves af.numPRegs af.numSpills stCond fEdits with
                  | none => rw [hEdF] at hCheckBlk; nomatch hCheckBlk
                  | some stF =>
                    rw [hEdF] at hCheckBlk
                    dsimp only at hCheckBlk
                    cases hReqT : listNth blockIn vT with
                    | none => rw [hReqT] at hCheckBlk; nomatch hCheckBlk
                    | some reqT =>
                      rw [hReqT] at hCheckBlk
                      dsimp only at hCheckBlk
                      cases hReqF : listNth blockIn vF with
                      | none => rw [hReqF] at hCheckBlk; nomatch hCheckBlk
                      | some reqF =>
                        rw [hReqF] at hCheckBlk
                        dsimp only at hCheckBlk
                        have hSubT := bool_and_left hCheckBlk
                        have hSubF := bool_and_right hCheckBlk
                        dsimp only
                        rw [hCondEq]
                        cases Nat.beq (truncateWidth .w64
                            ((execVInsts sem vs.vregs vs.locals vblk.insts).1 vCond)) 0 with
                        | true =>
                          have hFCompat :=
                            subState_compat hSubF (checkEditMoves_compat fEdits hEdF hCondCompat)
                          exact ⟨_, rfl, rfl, hEndLocV, reqF, hReqF, hFCompat⟩
                        | false =>
                          have hTCompat :=
                            subState_compat hSubT (checkEditMoves_compat tEdits hEdT hCondCompat)
                          exact ⟨_, rfl, rfl, hEndLocV, reqT, hReqT, hTCompat⟩

/-- **Top-Level Soundness Theorem (`checkRegAlloc_sound`):**
Every multi-block allocation accepted by `checkRegAlloc` is a forward
behavioral refinement (`Refines`) of the source virtual-register machine. -/
theorem checkRegAlloc_sound (sem : MultiOpSemantics) (clobberVal : PReg → Nat)
    (abi : AbiConfig) (vf : VFunc) (af : AllocFunc) (blockIn : List SymState)
    (hCheck : checkRegAlloc abi vf af blockIn = true) :
    Refines (anVRegMachine sem vf) (anAllocMachine sem clobberVal abi af)
      (AllocRel vf.numLocals blockIn) := by
  have hFull := checkRegAlloc_sound_full sem clobberVal abi vf af blockIn hCheck
  intro vs as_ hRel
  have hStep := hFull vs as_ hRel
  dsimp only [anVRegMachineFull, anAllocMachineFull] at hStep
  dsimp only [anVRegMachine, anAllocMachine, stepVFunc, stepAllocFunc]
  cases hSrc : stepVFuncFull sem vf vs with
  | continue_ vs' =>
    rw [hSrc] at hStep
    have ⟨as', hTgt, hRel'⟩ := hStep
    rw [hTgt]
    exact ⟨as', rfl, hRel'⟩
  | terminal vo =>
    rw [hSrc] at hStep
    have ⟨ao, hTgt, hObs⟩ := hStep
    rw [hTgt]
    exact congrArg StepResult.terminal hObs.1
  | stuck =>
    exact True.intro

/-! ## 6. Compact Sparse CFG Certificate and Linear Trace Checker -/

/-- Sparse block-entry certificate listing only blocks with non-empty live-in
bindings; omitted blocks default to `[]`. -/
abbrev SparseBlockCert := List (BlockId × SymState)

/-- Looks up block `b` in a `SparseBlockCert`, defaulting to `[]`. -/
@[expose] noncomputable def lookupSparseBlock (sparse : SparseBlockCert) (b : BlockId) : SymState :=
  match listFindOpt (fun p => Nat.beq p.1 b) sparse with
  | none => []
  | some (_, st) => st

/-- Materializes a `SparseBlockCert` into a dense `List SymState` of length
`numBlocks` via `@Nat.rec` (`0` `._unsafe_rec`). -/
@[expose] noncomputable def materializeSparseCertAux (sparse : SparseBlockCert) (n0 : Nat) :
    Nat → List SymState :=
  @Nat.rec (fun _ => Nat → List SymState)
    (fun _ => [])
    (fun _ ih idx => lookupSparseBlock sparse idx :: ih (idx + 1))
    n0

@[expose] noncomputable def materializeSparseCert (numBlocks : Nat) (sparse : SparseBlockCert) :
    List SymState :=
  materializeSparseCertAux sparse numBlocks 0

/-- Compact multi-block CFG checker taking a `SparseBlockCert`. -/
@[expose] noncomputable def checkRegAllocCompact (abi : AbiConfig) (vf : VFunc) (af : AllocFunc)
    (sparse : SparseBlockCert) : Bool :=
  checkRegAlloc abi vf af (materializeSparseCert vf.blocks.length sparse)

/-- Soundness of the sparse compact CFG checker. -/
theorem checkRegAllocCompact_sound (sem : MultiOpSemantics) (clobberVal : PReg → Nat)
    (abi : AbiConfig) (vf : VFunc) (af : AllocFunc) (sparse : SparseBlockCert)
    (hCheck : checkRegAllocCompact abi vf af sparse = true) :
    Refines (anVRegMachine sem vf) (anAllocMachine sem clobberVal abi af)
      (AllocRel vf.numLocals (materializeSparseCert vf.blocks.length sparse)) :=
  checkRegAlloc_sound sem clobberVal abi vf af
    (materializeSparseCert vf.blocks.length sparse) hCheck

/-- Compact linearized allocation trace event (`3` constructors, `0`
`_sparseCasesOn`). -/
inductive TraceEvent where
  | move (m : EditMove)
  | defClobber (dst : Allocation) (w : LaneView) (v : VReg) (rawVal : Nat) (clobbers : List PReg)
  | assertHold (a : Allocation) (w : LaneView) (v : VReg)

/-- Symbolic step for one `TraceEvent`. -/
@[expose] noncomputable def stepTraceSym (numPRegs numSpills : Nat) (st : SymState)
    (ev : TraceEvent) : Option SymState :=
  match ev with
  | .move m =>
    if wfAlloc numPRegs numSpills m.into &&
       wfAlloc numPRegs numSpills m.from_ &&
       !(isSpillAlloc m.into && isSpillAlloc m.from_) then
      some (updateEditMove st m)
    else none
  | .defClobber dst w v _ clobbers =>
    if wfAlloc numPRegs numSpills dst && wfClobbers numPRegs clobbers then
      some (updateDef (killPRegFamilies st clobbers) dst w v)
    else none
  | .assertHold a w v =>
    if hasVRegWidth st a w v && wfAlloc numPRegs numSpills a then
      some st
    else none

/-- Checks a linear allocation trace in a single `List.foldl` pass (`0`
`._unsafe_rec`). -/
@[expose] noncomputable def checkCompactTrace (numPRegs numSpills : Nat) (st0 : SymState)
    (evs : List TraceEvent) : Option SymState :=
  List.foldl
    (fun acc ev =>
      match acc with
      | none => none
      | some cur => stepTraceSym numPRegs numSpills cur ev)
    (some st0) evs

/-- Concrete execution of one `TraceEvent` on `(vregs, pregs, spills)`. -/
@[expose] def execTraceEvent (clobberVal : PReg → Nat)
    (vregs : VReg → Nat) (pregs : PReg → Nat) (spills : SpillSlot → Nat)
    (ev : TraceEvent) : (VReg → Nat) × (PReg → Nat) × (SpillSlot → Nat) :=
  match ev with
  | .move m =>
    let ps := execEditMove pregs spills m
    (vregs, ps.1, ps.2)
  | .defClobber dst w v rawVal clobbers =>
    let pregs1 := applyPRegClobbers pregs clobberVal clobbers
    let ps2 := writeAllocWidth pregs1 spills dst w rawVal
    (updateVReg vregs v (truncateWidth w rawVal), ps2.1, ps2.2)
  | .assertHold _ _ _ => (vregs, pregs, spills)

/-- Concrete execution of a linear trace via `List.foldl`. -/
@[expose] def execCompactTrace (clobberVal : PReg → Nat)
    (vregs : VReg → Nat) (pregs : PReg → Nat) (spills : SpillSlot → Nat)
    (evs : List TraceEvent) : (VReg → Nat) × (PReg → Nat) × (SpillSlot → Nat) :=
  List.foldl (fun t ev => execTraceEvent clobberVal t.1 t.2.1 t.2.2 ev)
    (vregs, pregs, spills) evs

/-- Single-event concrete assertion predicate. -/
@[expose] def traceAssertProp (vregs : VReg → Nat) (pregs : PReg → Nat)
    (spills : SpillSlot → Nat) : TraceEvent → Prop
  | .assertHold a w v => readAllocWidth pregs spills a w = truncateWidth w (vregs v)
  | .move _ => True
  | .defClobber _ _ _ _ _ => True

/-- Holds when every `.assertHold a w v` along `evs` is satisfied concretely
(`0` `._unsafe_rec` via `List.foldr`). -/
@[expose] def TraceAssertsHold (clobberVal : PReg → Nat)
    (vregs : VReg → Nat) (pregs : PReg → Nat) (spills : SpillSlot → Nat)
    (evs : List TraceEvent) : Prop :=
  List.foldr
    (fun ev ih vr pr sp =>
      traceAssertProp vr pr sp ev ∧
      let t' := execTraceEvent clobberVal vr pr sp ev
      ih t'.1 t'.2.1 t'.2.2)
    (fun _ _ _ => True)
    evs vregs pregs spills

private theorem checkCompactTrace_foldl_none (numPRegs numSpills : Nat) :
    ∀ (evs : List TraceEvent),
      List.foldl
        (fun acc ev =>
          match acc with
          | none => none
          | some cur => stepTraceSym numPRegs numSpills cur ev)
        none evs = none
  | [] => rfl
  | _ :: rest => checkCompactTrace_foldl_none numPRegs numSpills rest

theorem stepTraceSym_sound {clobberVal : PReg → Nat} {numPRegs numSpills : Nat}
    {st st' : SymState} {vregs : VReg → Nat}
    {pregs : PReg → Nat} {spills : SpillSlot → Nat} {ev : TraceEvent}
    (hStep : stepTraceSym numPRegs numSpills st ev = some st')
    (hCompat : StateCompat st vregs pregs spills) :
    traceAssertProp vregs pregs spills ev ∧
    let t' := execTraceEvent clobberVal vregs pregs spills ev
    StateCompat st' t'.1 t'.2.1 t'.2.2 := by
  cases ev with
  | move m =>
    change (if (wfAlloc numPRegs numSpills m.into &&
                wfAlloc numPRegs numSpills m.from_ &&
                !(isSpillAlloc m.into && isSpillAlloc m.from_)) = true then
      some (updateEditMove st m) else none) = some st' at hStep
    cases hOk : (wfAlloc numPRegs numSpills m.into &&
                 wfAlloc numPRegs numSpills m.from_ &&
                 !(isSpillAlloc m.into && isSpillAlloc m.from_)) with
    | false => rw [hOk] at hStep; nomatch hStep
    | true =>
      rw [hOk, ite_true_of rfl] at hStep
      injection hStep with hEq; subst hEq
      exact ⟨True.intro, updateEditMove_compat hCompat m⟩
  | defClobber dst w v rawVal clobbers =>
    change (if (wfAlloc numPRegs numSpills dst && wfClobbers numPRegs clobbers) = true then
      some (updateDef (killPRegFamilies st clobbers) dst w v) else none) = some st' at hStep
    cases hOk : (wfAlloc numPRegs numSpills dst && wfClobbers numPRegs clobbers) with
    | false => rw [hOk] at hStep; nomatch hStep
    | true =>
      rw [hOk, ite_true_of rfl] at hStep
      injection hStep with hEq; subst hEq
      exact ⟨True.intro,
        updateDef_compat (killPRegFamilies_compat clobberVal clobbers hCompat) dst w v rawVal⟩
  | assertHold a w v =>
    change (if (hasVRegWidth st a w v && wfAlloc numPRegs numSpills a) = true then
      some st else none) = some st' at hStep
    cases hOk : (hasVRegWidth st a w v && wfAlloc numPRegs numSpills a) with
    | false => rw [hOk] at hStep; nomatch hStep
    | true =>
      rw [hOk, ite_true_of rfl] at hStep
      injection hStep with hEq; subst hEq
      exact ⟨hasVRegWidth_sound hCompat (bool_and_left hOk), hCompat⟩

/-- **Soundness of the Linear Compact Trace Checker
(`checkCompactTrace_sound`):**
Every accepted trace preserves `StateCompat` and satisfies every intermediate
`.assertHold` check concretely. -/
theorem checkCompactTrace_sound {clobberVal : PReg → Nat}
    {numPRegs numSpills : Nat} :
    ∀ (evs : List TraceEvent) {st st' : SymState} {vregs : VReg → Nat}
      {pregs : PReg → Nat} {spills : SpillSlot → Nat},
      checkCompactTrace numPRegs numSpills st evs = some st' →
      StateCompat st vregs pregs spills →
      TraceAssertsHold clobberVal vregs pregs spills evs ∧
      let t' := execCompactTrace clobberVal vregs pregs spills evs
      StateCompat st' t'.1 t'.2.1 t'.2.2
  | [], _, _, _, _, _, hChk, hCompat => by
    injection hChk with hEq
    subst hEq
    exact ⟨True.intro, hCompat⟩
  | ev :: evs, st, st', vregs, pregs, spills, hChk, hCompat => by
    change List.foldl _ (stepTraceSym numPRegs numSpills st ev) evs = some st' at hChk
    cases hOne : stepTraceSym numPRegs numSpills st ev with
    | none =>
      rw [hOne] at hChk
      rw [checkCompactTrace_foldl_none numPRegs numSpills evs] at hChk
      nomatch hChk
    | some st1 =>
      rw [hOne] at hChk
      have ⟨hHere, hCompat1⟩ :=
        stepTraceSym_sound (clobberVal := clobberVal) hOne hCompat
      have ⟨hRest, hFinal⟩ :=
        checkCompactTrace_sound (clobberVal := clobberVal) evs hChk hCompat1
      exact ⟨⟨hHere, hRest⟩, hFinal⟩

end Anneal.Backend.RegAlloc
