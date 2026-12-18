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
public import Init.Data.List.Basic
public import Experimental.IsaGenericLiveJit.IsaCore.Outcome
public import Experimental.IsaGenericLiveJit.IsaCore.OpDesc
public import Experimental.IsaGenericLiveJit.IsaCore.EffectTree

@[expose] public section
namespace Experimental.IsaGenericLiveJit.IsaCore

/-- Structural `List.take` via `@Nat.rec` (`0` `._unsafe_rec`). -/
def listTake {α : Type} (n : Nat) (xs : List α) : List α :=
  @Nat.rec (fun _ => List α → List α)
    (fun _ => [])
    (fun _ ih ys =>
      match ys with
      | [] => []
      | y :: rest => y :: ih rest)
    n xs

/-- Core parametric ISA specification record over register state `Regs`, memory
state `Mem`, stratified instruction `Insn`, and demonic choice `Choice`. -/
structure IsaSpec (Regs Mem Insn Choice : Type) where
  decodeTotal : List UInt8 → DecodeResult Insn
  opDescOf : Insn → OpDesc
  validChoice : Regs → Insn → Choice → Prop
  choiceNonEmpty : ∀ r i, ∃ c, validChoice r i c
  evalTree : Regs → Insn → Choice → EffectTree (StepOutcome Regs × List LeakObs)
  memHandler : MemHandler Mem

/-- Evaluate one instruction against `(Regs × Mem)` by folding `evalTree`
through `memHandler`. -/
noncomputable def evalStep {Regs Mem Insn Choice : Type}
    (spec : IsaSpec Regs Mem Insn Choice)
    (s : Regs × Mem) (i : Insn) (c : Choice) :
    StepOutcome (Regs × Mem) × List AccessEvent × List LeakObs :=
  let res := runEffectTree spec.memHandler s.2 (spec.evalTree s.1 i c)
  let out :=
    match res.1.1 with
    | .step r' => .step (r', res.2.1)
    | .trap code => .trap code
    | .halted ret => .halted ret
    | .fault k => .fault k
  (out, res.2.2, res.1.2)

/-- Demonic 1-safety step predicate over any `IsaSpec`. -/
def SoftwareStepSafe {Regs Mem Insn Choice : Type}
    (spec : IsaSpec Regs Mem Insn Choice) (post : Regs × Mem → Prop)
    (s : Regs × Mem) (i : Insn) : Prop :=
  ∀ c, spec.validChoice s.1 i c →
    match (evalStep spec s i c).1 with
    | .step s' => post s'
    | .trap _ => True
    | .halted _ => True
    | .fault _ => False

/-- One-way hardware-to-spec refinement (`I_hw ⊆ I_spec`). -/
def HardwareRefinesSpec {Regs Mem Insn Choice : Type}
    (spec : IsaSpec Regs Mem Insn Choice)
    (hwObs : Regs × Mem → Insn → StepOutcome (Regs × Mem) × List AccessEvent × List LeakObs) : Prop :=
  ∀ s i, ∃ c, spec.validChoice s.1 i c ∧ evalStep spec s i c = hwObs s i

/-- Universal safety transfer theorem, parametric over any ISA. -/
theorem silicon_safe_of_hardwareRefines_and_softwareSafe
    {Regs Mem Insn Choice : Type}
    (spec : IsaSpec Regs Mem Insn Choice)
    (hwObs : Regs × Mem → Insn → StepOutcome (Regs × Mem) × List AccessEvent × List LeakObs)
    (post : Regs × Mem → Prop) (s : Regs × Mem) (i : Insn)
    (hRef : HardwareRefinesSpec spec hwObs)
    (hSafe : SoftwareStepSafe spec post s i) :
    match (hwObs s i).1 with
    | .step s' => post s'
    | .trap _ => True
    | .halted _ => True
    | .fault _ => False := by
  have ⟨c, hcValid, hcEq⟩ := hRef s i
  have hC := hSafe c hcValid
  rw [← hcEq]
  exact hC

/-- Dual-choice constant-time noninterference (`DualChoiceLeakNI`) over any
`IsaSpec`. -/
def DualChoiceLeakNI {Regs Mem Insn Choice Pub : Type}
    (spec : IsaSpec Regs Mem Insn Choice)
    (pubProj : Regs × Mem → Pub) (s1 s2 : Regs × Mem) (i : Insn) : Prop :=
  pubProj s1 = pubProj s2 →
  ∀ c1 c2, spec.validChoice s1.1 i c1 → spec.validChoice s2.1 i c2 →
    (evalStep spec s1 i c1).2.2 = (evalStep spec s2 i c2).2.2

/-- Hardware leakage noninterference transfers across arbitrary refining
silicon. -/
theorem hw_leak_ni_of_dualChoiceLeakNI
    {Regs Mem Insn Choice Pub : Type}
    (spec : IsaSpec Regs Mem Insn Choice)
    (hwObs : Regs × Mem → Insn → StepOutcome (Regs × Mem) × List AccessEvent × List LeakObs)
    (pubProj : Regs × Mem → Pub) (s1 s2 : Regs × Mem) (i : Insn)
    (hRef : HardwareRefinesSpec spec hwObs)
    (hNI : DualChoiceLeakNI spec pubProj s1 s2 i)
    (hPub : pubProj s1 = pubProj s2) :
    (hwObs s1 i).2.2 = (hwObs s2 i).2.2 := by
  have ⟨c1, hv1, heq1⟩ := hRef s1 i
  have ⟨c2, hv2, heq2⟩ := hRef s2 i
  have hLeak := hNI hPub c1 c2 hv1 hv2
  rw [← heq1, ← heq2]
  exact hLeak

/-- Prefix uniqueness gate for `decodeTotal`: decoding depends only on the
consumed `len`-byte prefix. -/
def PrefixUniqueDecode {Insn : Type} (decode : List UInt8 → DecodeResult Insn) : Prop :=
  ∀ bs1 bs2 insn len,
    decode bs1 = .ok insn len →
    len ≤ bs1.length →
    listTake len bs1 = listTake len bs2 →
    decode bs2 = .ok insn len

end Experimental.IsaGenericLiveJit.IsaCore
