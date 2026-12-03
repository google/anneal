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
public import Anneal.Hybrid
public import Anneal.InitLemmas
public import Anneal.Interop

public section

/-!
# Interop Canaries: `DstLayout` Protocol Model and Assurance Algebra Controls

Exercises `Anneal.Interop` on:

1. A concrete `DstLayout`-shaped builder protocol (`dstLayoutMachine`) with a
   kernel-checked universal `InductiveInvariant`, concrete trace witnesses
   discharging `ActionHabited` for both `extend` and `padToAlign`, an
   `inductiveCertGate` (`Anneal.Hybrid.CertifiedGate`) upgrade canary whose
   decoder distinguishes a valid inductive invariant from a non-inductive
   candidate (with both accept and reject controls), a concrete `Refines`
   state-abstraction canary transferring protocol safety to a richer
   implementation state, and a planted omitted-padding mutant
   (`dstLayoutBugMachine`) whose concrete trace violates `inv`.
2. Positive and negative controls on `Anneal.Interop.AssuranceAlgebra`:
   - `modelOnly` protocol check + `refines(impl => proto)` implementation proof
     discharges the refinement link and promotes target to `implementation`
     while staying `isKernelChecked = false` for external TLC checks and
     becoming `isKernelChecked = true` when paired with a kernel-checked
     protocol proof (the upgrade lane);
   - Bare undischarged `.refines` records fail `isKernelChecked`,
     `projectExternalTier`, and same-target self-composition;
   - Unhabited records fail `projectExternalTier` and same-target `combinePair`;
   - Sampled `modelOnly` records fail both directions of the `refines` bridge;
   - Bounded `modelOnly` records (`.exhaustiveWithin _`) paired with sampled
     `.refines` implementation records fail both directions of `refinesBridges`
     and `combinePair`, while bounded + bounded and universal `modelOnly` +
     sampled `.refines` compose cleanly without erasing bounds;
   - Missing discrimination (`discrimination = false`) fails both
     `projectExternalTier _ true` and `combinePair _ _ true`;
   - Unbridged `modelOnly` records and `fuzzOnly` sampled records map to `none`
     under `projectExternalTier`, whereas `runtimeCheck` and
     `runtimeCheckAndFuzz` map to `runtimeChecked` and `checkedFuzz`;
   - Malformed `.exported _ _ leanKernelId` and mismatched `.sameSpec` digests
     fail `isKernelChecked`, `projectExternalTier`, and `combinePair`;
   - Bridging `modelOnly` + `implementation` with `sameSpec`, reversed
     `refines`, disjoint digests, self-looping `refines`, or wrong `implD` is
     rejected (`none`).
-/

namespace Anneal.Interop.Canaries

/-! ## Part I: `DstLayout` Builder Protocol Model -/

/-- Abstract state of a dynamically-sized type layout builder. -/
structure DstState where
  align : Nat
  size : Nat
  fields : Nat
  finalized : Bool

/-- Builder actions: extend with a primitive field whose alignment and byte
size are both `fa` under optional `repr(packed)` cap `rp` (`0` = unpacked), or
finalize padding to alignment. -/
inductive DstAction where
  | extend (fa : Nat) (rp : Nat)
  | padToAlign

/-- Padding needed to round `sz` up to a multiple of `al`. -/
@[expose] def padNeeded (sz al : Nat) : Nat :=
  Nat.mod (al - Nat.mod sz al) al

/-- Effective alignment under an optional packed cap (`0` = unpacked). -/
@[expose] def effAlign (fa rp : Nat) : Nat :=
  if rp == 0 then fa else Nat.min fa rp

/-- Valid power-of-two alignments in the bounded canary alphabet `{1, 2, 4}`. -/
@[expose] def ValidAlign (a : Nat) : Prop :=
  a = 1 ∨ a = 2 ∨ a = 4

/-- `DstLayout` builder protocol machine parameterized by `maxFields`. -/
@[expose] def dstLayoutMachine (maxFields : Nat) :
    ProtocolMachine DstState DstAction where
  init s := s = { align := 1, size := 0, fields := 0, finalized := false }
  step s a s' :=
    match a with
    | .extend fa rp =>
      s.finalized = false ∧
      s.fields < maxFields ∧
      ValidAlign fa ∧
      (rp = 0 ∨ rp = 1 ∨ rp = 2) ∧
      let ea := effAlign fa rp
      s' = {
        align := Nat.max s.align ea
        size := s.size + padNeeded s.size ea + fa
        fields := s.fields + 1
        finalized := false
      }
    | .padToAlign =>
      s.finalized = false ∧
      s' = {
        align := s.align
        size := s.size + padNeeded s.size s.align
        fields := s.fields
        finalized := true
      }
  inv s := ValidAlign s.align ∧
    (s.finalized = true → Nat.mod s.size s.align = 0)

theorem max_validAlign {a b : Nat} (ha : ValidAlign a) (hb : ValidAlign b) :
    ValidAlign (Nat.max a b) := by
  cases ha with
  | inl h1 =>
    rw [h1]
    cases hb with
    | inl h2 => rw [h2]; left; rfl
    | inr h2 =>
      cases h2 with
      | inl h2 => rw [h2]; right; left; rfl
      | inr h2 => rw [h2]; right; right; rfl
  | inr h1 =>
    cases h1 with
    | inl h1 =>
      rw [h1]
      cases hb with
      | inl h2 => rw [h2]; right; left; rfl
      | inr h2 =>
        cases h2 with
        | inl h2 => rw [h2]; right; left; rfl
        | inr h2 => rw [h2]; right; right; rfl
    | inr h1 =>
      rw [h1]
      cases hb with
      | inl h2 => rw [h2]; right; right; rfl
      | inr h2 =>
        cases h2 with
        | inl h2 => rw [h2]; right; right; rfl
        | inr h2 => rw [h2]; right; right; rfl

theorem effAlign_valid {fa rp : Nat} (hfa : ValidAlign fa)
    (hrp : rp = 0 ∨ rp = 1 ∨ rp = 2) : ValidAlign (effAlign fa rp) := by
  cases hrp with
  | inl h0 =>
    rw [h0]
    exact hfa
  | inr h12 =>
    cases h12 with
    | inl h1 =>
      rw [h1]
      cases hfa with
      | inl h => rw [h]; left; rfl
      | inr h =>
        cases h with
        | inl h => rw [h]; left; rfl
        | inr h => rw [h]; left; rfl
    | inr h2 =>
      rw [h2]
      cases hfa with
      | inl h => rw [h]; left; rfl
      | inr h =>
        cases h with
        | inl h => rw [h]; right; left; rfl
        | inr h => rw [h]; right; left; rfl

theorem add_padNeeded_mod_eq_zero (sz al : Nat) (hPos : 0 < al) :
    Nat.mod (sz + padNeeded sz al) al = 0 := by
  dsimp only [padNeeded]
  have hModLt : Nat.mod sz al < al := Nat.mod_lt sz hPos
  have hReduce :
      Nat.mod (sz + Nat.mod (al - Nat.mod sz al) al) al =
        Nat.mod (Nat.mod sz al + (al - Nat.mod sz al)) al := by
    rw [Anneal.InitLemmas.nat_add_mod_mod, ← Anneal.InitLemmas.nat_mod_add_mod]
  rw [hReduce]
  have hSum : Nat.mod sz al + (al - Nat.mod sz al) = al :=
    Nat.add_sub_of_le (Nat.le_of_lt hModLt)
  rw [hSum]
  exact Nat.mod_self al

theorem validAlign_pos {a : Nat} (ha : ValidAlign a) : 0 < a := by
  cases ha with
  | inl h => rw [h]; decide
  | inr h =>
    cases h with
    | inl h => rw [h]; decide
    | inr h => rw [h]; decide

/-- Universal kernel-checked inductive invariant for `dstLayoutMachine` across
every `maxFields : Nat`. -/
theorem dstLayoutMachine_inductive (maxFields : Nat) :
    InductiveInvariant (dstLayoutMachine maxFields)
      (dstLayoutMachine maxFields).inv where
  init_holds := by
    intro s hInit
    rw [hInit]
    exact ⟨Or.inl rfl, fun h => by cases h⟩
  step_preserves := by
    intro s a s' hInv hStep
    cases a with
    | extend fa rp =>
      dsimp only [dstLayoutMachine] at hStep
      dsimp only [dstLayoutMachine]
      have hAlign : ValidAlign (Nat.max s.align (effAlign fa rp)) :=
        max_validAlign hInv.1 (effAlign_valid hStep.2.2.1 hStep.2.2.2.1)
      rw [hStep.2.2.2.2]
      exact ⟨hAlign, fun h => by cases h⟩
    | padToAlign =>
      dsimp only [dstLayoutMachine] at hStep
      dsimp only [dstLayoutMachine]
      rw [hStep.2]
      refine ⟨hInv.1, fun _ => ?_⟩
      exact add_padNeeded_mod_eq_zero s.size s.align (validAlign_pos hInv.1)
  implies_inv := fun _ h => h

/-- Universal safety for every reachable state of
`dstLayoutMachine maxFields`. -/
theorem dstLayoutMachine_safe (maxFields : Nat) :
    ∀ s, Reachable (dstLayoutMachine maxFields) s →
      (dstLayoutMachine maxFields).inv s :=
  inductiveInvariant_implies_safety (dstLayoutMachine_inductive maxFields)

/-- Candidate invariant language for `dstCertGate`: `validInv` decodes to the
inductive safety invariant, whereas `sizeAlwaysZero` decodes to the
non-inductive predicate `s.size = 0` that the checker must reject. -/
inductive DstCandInv where
  | validInv
  | sizeAlwaysZero

@[expose] def decodeDstCand (maxFields : Nat) :
    DstCandInv → DstState → Prop
  | .validInv => (dstLayoutMachine maxFields).inv
  | .sizeAlwaysZero => fun s => s.size = 0

@[expose] def checkDstCand : DstCandInv → Unit → Bool
  | .validInv, () => true
  | .sizeAlwaysZero, () => false

/-- `CertifiedGate` upgrade canary packaging `checkDstCand` via
`inductiveCertGate`. -/
@[expose] def dstCertGate (maxFields : Nat) :=
  inductiveCertGate (dstLayoutMachine maxFields)
    (decodeDstCand maxFields)
    (fun _ => 1) (fun (_ : Unit) => 0)
    checkDstCand
    (fun cand _ _ hOk => by
      cases cand with
      | sizeAlwaysZero => cases hOk
      | validInv => exact dstLayoutMachine_inductive maxFields)

/-- Positive upgrade canary: `dstCertGate` accepts `.validInv` and discharges
universal safety via `Anneal.Hybrid.evalGate_sound`. -/
theorem dstCertGate_upgrade_canary (maxFields : Nat) :
    ∀ s, Reachable (dstLayoutMachine maxFields) s →
      (dstLayoutMachine maxFields).inv s :=
  Anneal.Hybrid.evalGate_sound (E := Unit) (dstCertGate maxFields) ()
    (.candidate .validInv ()) .validInv trivial rfl

/-- Negative reject-path canary: `dstCertGate` rejects `.sizeAlwaysZero`. -/
theorem dstCertGate_rejects_bad_candidate (maxFields : Nat) :
    Anneal.Hybrid.evalGate (E := Unit) (dstCertGate maxFields) ()
      (.candidate .sizeAlwaysZero ()) = .error .rejectedByChecker :=
  rfl

/-- Witness that `.sizeAlwaysZero` genuinely violates `InductiveInvariant` on
`dstLayoutMachine 2` (it fails preservation on the first `extend 2 0` step). -/
theorem dstCand_sizeAlwaysZero_not_inductive :
    ¬ InductiveInvariant (dstLayoutMachine 2) (decodeDstCand 2 .sizeAlwaysZero) := by
  intro hInv
  let s0 : DstState := { align := 1, size := 0, fields := 0, finalized := false }
  let s1 : DstState := { align := 2, size := 2, fields := 1, finalized := false }
  have hInit : (dstLayoutMachine 2).init s0 := rfl
  have hStep : (dstLayoutMachine 2).step s0 (.extend 2 0) s1 :=
    ⟨rfl, by decide, Or.inr (Or.inl rfl), Or.inl rfl,
      by dsimp only [s0, s1, effAlign, padNeeded]; rfl⟩
  have hS1 : decodeDstCand 2 .sizeAlwaysZero s1 :=
    hInv.step_preserves s0 (.extend 2 0) s1 (hInv.init_holds s0 hInit) hStep
  dsimp only [decodeDstCand] at hS1
  cases hS1

/-- Richer concrete implementation state carrying an extra opaque metadata
counter `historyLen` projected away by `DstImplState.project`. -/
structure DstImplState where
  view : DstState
  historyLen : Nat

@[expose] def DstImplState.project (s : DstImplState) : DstState :=
  s.view

@[expose] def dstImplMachine (maxFields : Nat) :
    ProtocolMachine DstImplState DstAction where
  init s := (dstLayoutMachine maxFields).init s.view ∧ s.historyLen = 0
  step s a s' :=
    (dstLayoutMachine maxFields).step s.view a s'.view ∧
    s'.historyLen = s.historyLen + 1
  inv s := (dstLayoutMachine maxFields).inv s.view

/-- Concrete `Refines` instance transferring protocol safety down to
`dstImplMachine`. -/
theorem dstImpl_refines_proto (maxFields : Nat) :
    Refines (dstImplMachine maxFields) (dstLayoutMachine maxFields)
      DstImplState.project where
  init_refines := fun _ h => h.1
  step_refines := fun _ _ _ h => h.1
  inv_lifted := fun _ h => h

theorem dstImpl_safe_via_refines (maxFields : Nat) :
    ∀ s, Reachable (dstImplMachine maxFields) s →
      (dstImplMachine maxFields).inv s :=
  refines_transfers_inductiveInvariant (dstImpl_refines_proto maxFields)
    (dstLayoutMachine_inductive maxFields)

/-- Concrete trace witness discharging `ActionHabited` for `extend 2 0`. -/
theorem dstLayout_extend_habited :
    ActionHabited (dstLayoutMachine 2) (.extend 2 0) :=
  actionHabited_of_traceWitness (dstLayoutMachine 2)
    { align := 1, size := 0, fields := 0, finalized := false }
    { align := 1, size := 0, fields := 0, finalized := false }
    { align := 2, size := 2, fields := 1, finalized := false }
    [] (.extend 2 0)
    ⟨rfl, TraceSteps.nil⟩
    ⟨rfl, by decide, Or.inr (Or.inl rfl), Or.inl rfl, rfl⟩

/-- Concrete trace witness discharging `ActionHabited` for `padToAlign`. -/
theorem dstLayout_padToAlign_habited :
    ActionHabited (dstLayoutMachine 2) .padToAlign :=
  actionHabited_of_traceWitness (dstLayoutMachine 2)
    { align := 1, size := 0, fields := 0, finalized := false }
    { align := 1, size := 0, fields := 0, finalized := false }
    { align := 1, size := 0, fields := 0, finalized := true }
    [] .padToAlign
    ⟨rfl, TraceSteps.nil⟩
    ⟨rfl, rfl⟩

/-- Negative control: planted mutant `padToAlign` omits padding, violating
`inv` after a misaligned `extend` step. -/
@[expose] def dstLayoutBugMachine (maxFields : Nat) :
    ProtocolMachine DstState DstAction where
  init := (dstLayoutMachine maxFields).init
  step s a s' :=
    match a with
    | .extend fa rp => (dstLayoutMachine maxFields).step s (.extend fa rp) s'
    | .padToAlign =>
      s.finalized = false ∧
      s' = { align := s.align, size := s.size, fields := s.fields, finalized := true }
  inv := (dstLayoutMachine maxFields).inv

/-- Counterexample witness: `extend 4 0` -> `extend 1 0` -> `padToAlign` reaches
`size = 5, align = 4, finalized = true`, violating `dstLayoutBugMachine.inv`. -/
theorem dstLayoutBug_counterexample :
    ∃ s, Reachable (dstLayoutBugMachine 2) s ∧
      ¬ (dstLayoutBugMachine 2).inv s := by
  let s0 : DstState := { align := 1, size := 0, fields := 0, finalized := false }
  let s1 : DstState := { align := 4, size := 4, fields := 1, finalized := false }
  let s2 : DstState := { align := 4, size := 5, fields := 2, finalized := false }
  let s3 : DstState := { align := 4, size := 5, fields := 2, finalized := true }
  refine ⟨s3, ?_, ?_⟩
  · refine traceReachable_implies_reachable (dstLayoutBugMachine 2) s0
      [(.extend 4 0, s1), (.extend 1 0, s2), (.padToAlign, s3)] s3 ?_
    exact ⟨rfl,
      TraceSteps.cons
        ⟨rfl, by decide, Or.inr (Or.inr rfl), Or.inl rfl,
          by dsimp only [s0, s1, effAlign, padNeeded]; rfl⟩
        (TraceSteps.cons
          ⟨rfl, by decide, Or.inl rfl, Or.inl rfl,
            by dsimp only [s1, s2, effAlign, padNeeded]; rfl⟩
          (TraceSteps.cons ⟨rfl, rfl⟩ TraceSteps.nil))⟩
  · intro hInv
    have hMod : Nat.mod 5 4 = 0 := hInv.2 rfl
    cases hMod

/-! ## Part II: Four-Axis Assurance Algebra Controls (`combineAll` + `BoundMap`) -/

@[expose] def propSafety : PropId := "FinalAligned"
@[expose] def propOther : PropId := "OtherProp"

@[expose] def tlcProtoRecord : EvidenceSummary Nat where
  specDigest := 100
  property := propSafety
  coverage := .exhaustiveWithin [("MaxFields", 3), ("MaxSize", 4)]
  trustedComponents := [10]
  target := .modelOnly
  link := .exported 100 101 11
  nonVacuity := { habitation := true, discrimination := true }
  clausesUnchecked := []

@[expose] def sampledModelRecord : EvidenceSummary Nat where
  specDigest := 100
  property := propSafety
  coverage := .sampled .runtimeCheckAndFuzz []
  trustedComponents := [10]
  target := .modelOnly
  link := .exported 100 101 11
  nonVacuity := { habitation := true, discrimination := true }
  clausesUnchecked := []

@[expose] def leanProtoProofRecord : EvidenceSummary Nat where
  specDigest := 100
  property := propSafety
  coverage := .universal
  trustedComponents := [leanKernelId]
  target := .modelOnly
  link := .sameSpec 100
  nonVacuity := { habitation := true, discrimination := true }
  clausesUnchecked := []

@[expose] def leanRefinesRecord : EvidenceSummary Nat where
  specDigest := 200
  property := "HandlerRefinement"
  coverage := .universal
  trustedComponents := [leanKernelId]
  target := .implementation
  link := .refines 200 100 (.allSafetyInvariants 900)
  nonVacuity := { habitation := true, discrimination := true }
  clausesUnchecked := []

@[expose] def leanRefinesScopedRecord : EvidenceSummary Nat where
  specDigest := 200
  property := "HandlerRefinement"
  coverage := .universal
  trustedComponents := [leanKernelId]
  target := .implementation
  link := .refines 200 100 (.properties [propSafety])
  nonVacuity := { habitation := true, discrimination := true }
  clausesUnchecked := []

@[expose] def leanRefinesWrongScopeRecord : EvidenceSummary Nat where
  specDigest := 200
  property := "HandlerRefinement"
  coverage := .universal
  trustedComponents := [leanKernelId]
  target := .implementation
  link := .refines 200 100 (.properties [propOther])
  nonVacuity := { habitation := true, discrimination := true }
  clausesUnchecked := []

@[expose] def extAllSafetyRefinesRecord : EvidenceSummary Nat where
  specDigest := 200
  property := "HandlerRefinement"
  coverage := .universal
  trustedComponents := [20]
  target := .implementation
  link := .refines 200 100 (.allSafetyInvariants 900)
  nonVacuity := { habitation := true, discrimination := true }
  clausesUnchecked := []

@[expose] def kaniUniversalRecord : EvidenceSummary Nat where
  specDigest := 200
  property := propSafety
  coverage := .universal
  trustedComponents := [20, 21]
  target := .implementation
  link := .sameSpec 200
  nonVacuity := { habitation := true, discrimination := true }
  clausesUnchecked := []

@[expose] def kaniUncheckedRecord : EvidenceSummary Nat where
  specDigest := 200
  property := propSafety
  coverage := .universal
  trustedComponents := [20]
  target := .implementation
  link := .sameSpec 200
  nonVacuity := { habitation := true, discrimination := true }
  clausesUnchecked := [("ens_ghost", "non_executable_clause")]

@[expose] def leanUncheckedRecord : EvidenceSummary Nat where
  specDigest := 200
  property := propSafety
  coverage := .universal
  trustedComponents := [leanKernelId]
  target := .implementation
  link := .sameSpec 200
  nonVacuity := { habitation := true, discrimination := true }
  clausesUnchecked := [("postUnwind", "not_lowered")]

@[expose] def runtimeOnlyRecord : EvidenceSummary Nat where
  specDigest := 200
  property := propSafety
  coverage := .sampled .runtimeCheck []
  trustedComponents := [30]
  target := .implementation
  link := .sameSpec 200
  nonVacuity := { habitation := true, discrimination := true }
  clausesUnchecked := []

@[expose] def checkedFuzzRecord : EvidenceSummary Nat where
  specDigest := 200
  property := propSafety
  coverage := .sampled .runtimeCheckAndFuzz []
  trustedComponents := [30, 31]
  target := .implementation
  link := .sameSpec 200
  nonVacuity := { habitation := true, discrimination := true }
  clausesUnchecked := []

@[expose] def fuzzOnlyRecord : EvidenceSummary Nat where
  specDigest := 200
  property := propSafety
  coverage := .sampled .fuzzOnly []
  trustedComponents := [31]
  target := .implementation
  link := .sameSpec 200
  nonVacuity := { habitation := true, discrimination := true }
  clausesUnchecked := []

@[expose] def unhabitedRecord : EvidenceSummary Nat where
  specDigest := 200
  property := propSafety
  coverage := .universal
  trustedComponents := [20]
  target := .implementation
  link := .sameSpec 200
  nonVacuity := { habitation := false, discrimination := true }
  clausesUnchecked := []

@[expose] def undiscriminatedRecord : EvidenceSummary Nat where
  specDigest := 200
  property := propSafety
  coverage := .universal
  trustedComponents := [20]
  target := .implementation
  link := .sameSpec 200
  nonVacuity := { habitation := true, discrimination := false }
  clausesUnchecked := []

@[expose] def forgedKernelExporterRecord : EvidenceSummary Nat where
  specDigest := 200
  property := propSafety
  coverage := .universal
  trustedComponents := [leanKernelId]
  target := .implementation
  link := .exported 200 201 leanKernelId
  nonVacuity := { habitation := true, discrimination := true }
  clausesUnchecked := []

@[expose] def mismatchedKernelSameSpecRecord : EvidenceSummary Nat where
  specDigest := 200
  property := propSafety
  coverage := .universal
  trustedComponents := [leanKernelId]
  target := .implementation
  link := .sameSpec 999
  nonVacuity := { habitation := true, discrimination := true }
  clausesUnchecked := []

@[expose] def mismatchedSameSpecRecord : EvidenceSummary Nat where
  specDigest := 200
  property := propSafety
  coverage := .universal
  trustedComponents := [20]
  target := .implementation
  link := .sameSpec 999
  nonVacuity := { habitation := true, discrimination := true }
  clausesUnchecked := []

@[expose] def emptyBoundsRecord : EvidenceSummary Nat where
  specDigest := 200
  property := propSafety
  coverage := .exhaustiveWithin []
  trustedComponents := [20]
  target := .implementation
  link := .sameSpec 200
  nonVacuity := { habitation := true, discrimination := true }
  clausesUnchecked := []

@[expose] def unsortedBoundsRecord : EvidenceSummary Nat where
  specDigest := 200
  property := propSafety
  coverage := .exhaustiveWithin [("z", 1), ("a", 2)]
  trustedComponents := [20]
  target := .implementation
  link := .sameSpec 200
  nonVacuity := { habitation := true, discrimination := true }
  clausesUnchecked := []

@[expose] def dupKeyBoundsRecord : EvidenceSummary Nat where
  specDigest := 200
  property := propSafety
  coverage := .exhaustiveWithin [("N", 100), ("N", 3)]
  trustedComponents := [20]
  target := .implementation
  link := .sameSpec 200
  nonVacuity := { habitation := true, discrimination := true }
  clausesUnchecked := []

@[expose] def overflowBoundRecord : EvidenceSummary Nat where
  specDigest := 200
  property := propSafety
  coverage := .exhaustiveWithin [("N", u64Max + 1)]
  trustedComponents := [20]
  target := .implementation
  link := .sameSpec 200
  nonVacuity := { habitation := true, discrimination := true }
  clausesUnchecked := []

@[expose] def badSameSpecBridge : EvidenceSummary Nat where
  specDigest := 100
  property := propSafety
  coverage := .universal
  trustedComponents := [leanKernelId]
  target := .implementation
  link := .sameSpec 100
  nonVacuity := { habitation := true, discrimination := true }
  clausesUnchecked := []

@[expose] def badReversedRefines : EvidenceSummary Nat where
  specDigest := 200
  property := propSafety
  coverage := .universal
  trustedComponents := [leanKernelId]
  target := .implementation
  link := .refines 100 200 (.properties [propSafety])
  nonVacuity := { habitation := true, discrimination := true }
  clausesUnchecked := []

@[expose] def badDisjointRefines : EvidenceSummary Nat where
  specDigest := 200
  property := propSafety
  coverage := .universal
  trustedComponents := [leanKernelId]
  target := .implementation
  link := .refines 200 999 (.properties [propSafety])
  nonVacuity := { habitation := true, discrimination := true }
  clausesUnchecked := []

@[expose] def badSelfLoopRefines : EvidenceSummary Nat where
  specDigest := 100
  property := propSafety
  coverage := .universal
  trustedComponents := [leanKernelId]
  target := .implementation
  link := .refines 100 100 (.properties [propSafety])
  nonVacuity := { habitation := true, discrimination := true }
  clausesUnchecked := []

@[expose] def badWrongImplDigestRefines : EvidenceSummary Nat where
  specDigest := 200
  property := propSafety
  coverage := .universal
  trustedComponents := [leanKernelId]
  target := .implementation
  link := .refines 201 100 (.properties [propSafety])
  nonVacuity := { habitation := true, discrimination := true }
  clausesUnchecked := []

@[expose] def sampledCheckedFuzzRefinesRecord : EvidenceSummary Nat where
  specDigest := 200
  property := propSafety
  coverage := .sampled .runtimeCheckAndFuzz []
  trustedComponents := [30]
  target := .implementation
  link := .refines 200 100 (.properties [propSafety])
  nonVacuity := { habitation := true, discrimination := true }
  clausesUnchecked := []

@[expose] def sampledRuntimeRefinesRecord : EvidenceSummary Nat where
  specDigest := 200
  property := propSafety
  coverage := .sampled .runtimeCheck []
  trustedComponents := [30]
  target := .implementation
  link := .refines 200 100 (.properties [propSafety])
  nonVacuity := { habitation := true, discrimination := true }
  clausesUnchecked := []

@[expose] def sampledFuzzOnlyRefinesRecord : EvidenceSummary Nat where
  specDigest := 200
  property := propSafety
  coverage := .sampled .fuzzOnly []
  trustedComponents := [31]
  target := .implementation
  link := .refines 200 100 (.properties [propSafety])
  nonVacuity := { habitation := true, discrimination := true }
  clausesUnchecked := []

@[expose] def boundedImplRefinesRecord : EvidenceSummary Nat where
  specDigest := 200
  property := propSafety
  coverage := .exhaustiveWithin [("MaxFields", 5), ("MaxQueue", 2)]
  trustedComponents := [20]
  target := .implementation
  link := .refines 200 100 (.properties [propSafety])
  nonVacuity := { habitation := true, discrimination := true }
  clausesUnchecked := []

@[expose] def boundedImplSameSpecRecord : EvidenceSummary Nat where
  specDigest := 200
  property := propSafety
  coverage := .exhaustiveWithin [("MaxFields", 2), ("MaxSteps", 8)]
  trustedComponents := [25]
  target := .implementation
  link := .sameSpec 200
  nonVacuity := { habitation := true, discrimination := true }
  clausesUnchecked := []

@[expose] def sampledAllSafetyRefinesRecord : EvidenceSummary Nat where
  specDigest := 200
  property := "HandlerRefinement"
  coverage := .sampled .runtimeCheckAndFuzz []
  trustedComponents := [leanKernelId]
  target := .implementation
  link := .refines 200 100 (.allSafetyInvariants 900)
  nonVacuity := { habitation := true, discrimination := true }
  clausesUnchecked := []

@[expose] def boundedAllSafetyRefinesRecord : EvidenceSummary Nat where
  specDigest := 200
  property := "HandlerRefinement"
  coverage := .exhaustiveWithin [("MaxFields", 3)]
  trustedComponents := [leanKernelId]
  target := .implementation
  link := .refines 200 100 (.allSafetyInvariants 900)
  nonVacuity := { habitation := true, discrimination := true }
  clausesUnchecked := []

@[expose] def uncheckedAllSafetyRefinesRecord : EvidenceSummary Nat where
  specDigest := 200
  property := "HandlerRefinement"
  coverage := .universal
  trustedComponents := [leanKernelId]
  target := .implementation
  link := .refines 200 100 (.allSafetyInvariants 900)
  nonVacuity := { habitation := true, discrimination := true }
  clausesUnchecked := [("ens_ghost", "not_lowered")]

@[expose] def modelOnlyAllSafetyRefinesRecord : EvidenceSummary Nat where
  specDigest := 200
  property := "HandlerRefinement"
  coverage := .universal
  trustedComponents := [leanKernelId]
  target := .modelOnly
  link := .refines 200 100 (.allSafetyInvariants 900)
  nonVacuity := { habitation := true, discrimination := true }
  clausesUnchecked := []

@[expose] def unhabitedRefinesRecord : EvidenceSummary Nat where
  specDigest := 200
  property := "HandlerRefinement"
  coverage := .universal
  trustedComponents := [leanKernelId]
  target := .implementation
  link := .refines 200 100 (.allSafetyInvariants 900)
  nonVacuity := { habitation := false, discrimination := true }
  clausesUnchecked := []

@[expose] def nonEmptySampledBoundsRecord : EvidenceSummary Nat where
  specDigest := 200
  property := propSafety
  coverage := .sampled .runtimeCheck [("MaxFields", 3)]
  trustedComponents := [30]
  target := .implementation
  link := .sameSpec 200
  nonVacuity := { habitation := true, discrimination := true }
  clausesUnchecked := []

@[expose] def allPerms3 {α : Type} (a b c : α) : List (List α) :=
  [[a, b, c], [a, c, b], [b, a, c], [b, c, a], [c, a, b], [c, b, a]]

/-- Combined canary verifying canonical `combineAll` permutation invariance,
3-part bound-erasure closure, key-wise `Nat.min` `BoundMap` merging,
`Sampled.bounds` preservation, `RefinesScope`, `clausesUnchecked`, and all
negative controls by kernel reduction (`rfl`). -/
theorem assuranceAlgebra_canaries :
    (combinePair propSafety tlcProtoRecord leanRefinesRecord true = some {
      specDigest := 200
      property := propSafety
      coverage := .exhaustiveWithin [("MaxFields", 3), ("MaxSize", 4)]
      trustedComponents := [leanKernelId, 10, 11]
      target := .implementation
      link := .sameSpec 200
      nonVacuity := { habitation := true, discrimination := true }
      clausesUnchecked := []
    }) ∧
    (combinePair propSafety leanRefinesRecord tlcProtoRecord true =
      combinePair propSafety tlcProtoRecord leanRefinesRecord true) ∧
    (match combinePair propSafety tlcProtoRecord leanRefinesRecord true with
     | some c => isKernelChecked c = false
     | none => False) ∧
    (match combinePair propSafety leanProtoProofRecord leanRefinesRecord true with
     | some c => isKernelChecked c = true
     | none => False) ∧
    (match combinePair propSafety tlcProtoRecord leanRefinesScopedRecord true with
     | some c => c.target = .implementation ∧ isKernelChecked c = false
     | none => False) ∧
    (combinePair propSafety tlcProtoRecord leanRefinesWrongScopeRecord true = none) ∧
    (recordWellFormed extAllSafetyRefinesRecord = false) ∧
    (combinePair propSafety tlcProtoRecord extAllSafetyRefinesRecord true = none) ∧
    (isKernelChecked leanRefinesRecord = false) ∧
    (isKernelChecked leanUncheckedRecord = false) ∧
    (projectExternalTier leanRefinesRecord false = none) ∧
    (projectExternalTier kaniUncheckedRecord false = none) ∧
    (combinePair propSafety leanRefinesRecord leanRefinesRecord true = none) ∧
    (isKernelChecked kaniUniversalRecord = false) ∧
    (isKernelChecked forgedKernelExporterRecord = false) ∧
    (isKernelChecked mismatchedKernelSameSpecRecord = false) ∧
    (isKernelChecked badSelfLoopRefines = false) ∧
    (recordWellFormed emptyBoundsRecord = false) ∧
    (recordWellFormed unsortedBoundsRecord = false) ∧
    (recordWellFormed dupKeyBoundsRecord = false) ∧
    (recordWellFormed overflowBoundRecord = false) ∧
    (combineAll propSafety [emptyBoundsRecord] false = none) ∧
    (combineAll propSafety [unsortedBoundsRecord] false = none) ∧
    (combineAll propSafety [dupKeyBoundsRecord] false = none) ∧
    (combineAll propSafety [overflowBoundRecord] false = none) ∧
    (combinePair propSafety sampledModelRecord leanRefinesRecord true = none) ∧
    (combinePair propSafety leanRefinesRecord sampledModelRecord true = none) ∧
    (refinesBridges propSafety tlcProtoRecord sampledCheckedFuzzRefinesRecord = false) ∧
    (refinesBridges propSafety tlcProtoRecord sampledRuntimeRefinesRecord = false) ∧
    (combinePair propSafety tlcProtoRecord sampledCheckedFuzzRefinesRecord true = none) ∧
    (combinePair propSafety sampledCheckedFuzzRefinesRecord tlcProtoRecord true = none) ∧
    (combinePair propSafety tlcProtoRecord sampledRuntimeRefinesRecord true = none) ∧
    (combinePair propSafety sampledRuntimeRefinesRecord tlcProtoRecord true = none) ∧
    (combinePair propSafety tlcProtoRecord sampledFuzzOnlyRefinesRecord true = none) ∧
    -- 3-part bypass `[model EW, Refines U, SameSpec Sampled]` fails in all 6:
    ((allPerms3 tlcProtoRecord leanRefinesRecord runtimeOnlyRecord).all
      (fun l => (combineAll propSafety l true).isNone) = true) ∧
    -- 3-part `[model EW, Refines U, SameSpec EW]` matches in all 6 (min):
    ((allPerms3 tlcProtoRecord leanRefinesRecord boundedImplSameSpecRecord).all
      (fun l =>
        match combineAll propSafety l true with
        | some c =>
          match c.coverage with
          | .exhaustiveWithin [("MaxFields", 2), ("MaxSize", 4), ("MaxSteps", 8)] => true
          | _ => false
        | none => false) = true) ∧
    -- 3-part `[model U, Refines U, SameSpec Sampled]` accepts in all 6:
    ((allPerms3 leanProtoProofRecord leanRefinesRecord runtimeOnlyRecord).all
      (fun l =>
        match combineAll propSafety l true with
        | some c =>
          match c.coverage with
          | .sampled .runtimeCheck [] => true
          | _ => false
        | none => false) = true) ∧
    -- Pure modelOnly `[model EW, model Sampled]` preserves `Sampled.bounds`:
    (match combinePair propSafety tlcProtoRecord sampledModelRecord true with
     | some c =>
       c.target = .modelOnly ∧
       c.coverage = .sampled .runtimeCheckAndFuzz [("MaxFields", 3), ("MaxSize", 4)]
     | none => False) ∧
    (match combinePair propSafety leanProtoProofRecord sampledCheckedFuzzRefinesRecord true with
     | some c =>
       c.coverage = .sampled .runtimeCheckAndFuzz [] ∧
       c.target = .implementation ∧
       c.link = .sameSpec 200 ∧
       isKernelChecked c = false ∧
       projectExternalTier c true = some .checkedFuzz
     | none => False) ∧
    (match combinePair propSafety leanProtoProofRecord sampledRuntimeRefinesRecord true with
     | some c =>
       isKernelChecked c = false ∧
       projectExternalTier c true = some .runtimeChecked
     | none => False) ∧
    (match combinePair propSafety leanProtoProofRecord sampledFuzzOnlyRefinesRecord true with
     | some c =>
       isKernelChecked c = false ∧
       projectExternalTier c true = none
     | none => False) ∧
    (match combinePair propSafety tlcProtoRecord boundedImplRefinesRecord true with
     | some c =>
       c.coverage = .exhaustiveWithin [("MaxFields", 3), ("MaxQueue", 2), ("MaxSize", 4)] ∧
       isKernelChecked c = false ∧
       projectExternalTier c true = some .externallyChecked
     | none => False) ∧
    (projectExternalTier kaniUniversalRecord true = some .externallyChecked) ∧
    (projectExternalTier runtimeOnlyRecord true = some .runtimeChecked) ∧
    (projectExternalTier checkedFuzzRecord true = some .checkedFuzz) ∧
    (projectExternalTier fuzzOnlyRecord false = none) ∧
    (projectExternalTier tlcProtoRecord true = none) ∧
    (projectExternalTier unhabitedRecord false = none) ∧
    (projectExternalTier undiscriminatedRecord false = some .externallyChecked) ∧
    (projectExternalTier undiscriminatedRecord true = none) ∧
    (projectExternalTier forgedKernelExporterRecord false = none) ∧
    (projectExternalTier mismatchedSameSpecRecord false = none) ∧
    (combinePair propSafety forgedKernelExporterRecord forgedKernelExporterRecord true = none) ∧
    (combinePair propSafety kaniUniversalRecord mismatchedSameSpecRecord false = none) ∧
    (combinePair propSafety kaniUniversalRecord unhabitedRecord false = none) ∧
    (combinePair propSafety kaniUniversalRecord undiscriminatedRecord true = none) ∧
    (combinePair propSafety tlcProtoRecord badSameSpecBridge true = none) ∧
    (combinePair propSafety tlcProtoRecord badReversedRefines true = none) ∧
    (combinePair propSafety tlcProtoRecord badDisjointRefines true = none) ∧
    (combinePair propSafety tlcProtoRecord badSelfLoopRefines true = none) ∧
    (combinePair propSafety tlcProtoRecord badWrongImplDigestRefines true = none) ∧
    (combinePair propSafety badSameSpecBridge tlcProtoRecord true = none) ∧
    (combinePair propSafety kaniUniversalRecord runtimeOnlyRecord true = some {
      specDigest := 200
      property := propSafety
      coverage := .sampled .runtimeCheck []
      trustedComponents := [20, 21, 30]
      target := .implementation
      link := .sameSpec 200
      nonVacuity := { habitation := true, discrimination := true }
      clausesUnchecked := []
    }) ∧
    (match combinePair propSafety checkedFuzzRecord fuzzOnlyRecord true with
     | some c => projectExternalTier c true = none
     | none => False) ∧
    -- Two-step sequential composition (2-part and 4-part mixed) and 3-part
    -- mixed bounded+sampled impl mixes are all rejected:
    (match combinePair propSafety tlcProtoRecord leanRefinesRecord true with
     | some c =>
       combinePair propSafety c runtimeOnlyRecord true = none ∧
       combinePair propSafety runtimeOnlyRecord c true = none ∧
       combineAll propSafety
         [c, runtimeOnlyRecord, leanProtoProofRecord, leanRefinesRecord] true = none
     | none => False) ∧
    ((allPerms3 leanProtoProofRecord boundedImplRefinesRecord runtimeOnlyRecord).all
      (fun l => (combineAll propSafety l true).isNone) = true) ∧
    (projectExternalTier nonEmptySampledBoundsRecord true = none) ∧
    -- Wildcard `.allSafetyInvariants` rejected on non-universal, unchecked,
    -- or `modelOnly` records even with kernel-only trust:
    (recordWellFormed sampledAllSafetyRefinesRecord = false) ∧
    (recordWellFormed boundedAllSafetyRefinesRecord = false) ∧
    (recordWellFormed uncheckedAllSafetyRefinesRecord = false) ∧
    (recordWellFormed modelOnlyAllSafetyRefinesRecord = false) ∧
    (combinePair propSafety tlcProtoRecord sampledAllSafetyRefinesRecord true = none) ∧
    (combinePair propSafety tlcProtoRecord boundedAllSafetyRefinesRecord true = none) ∧
    (combinePair propSafety tlcProtoRecord uncheckedAllSafetyRefinesRecord true = none) ∧
    -- `refinesBridges` enforces well-formedness, target polarity, & habitation:
    (refinesBridges propSafety tlcProtoRecord leanRefinesRecord = true) ∧
    (refinesBridges propSafety tlcProtoRecord extAllSafetyRefinesRecord = false) ∧
    (refinesBridges propSafety leanRefinesRecord tlcProtoRecord = false) ∧
    (refinesBridges propSafety tlcProtoRecord unhabitedRefinesRecord = false) :=
  ⟨rfl, rfl, rfl, rfl, ⟨rfl, rfl⟩, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
    rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
    rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, ⟨rfl, rfl⟩,
    ⟨rfl, rfl, rfl, rfl, rfl⟩, ⟨rfl, rfl⟩, ⟨rfl, rfl⟩, ⟨rfl, rfl, rfl⟩,
    rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
    rfl, rfl, rfl, rfl, rfl, rfl, rfl, ⟨rfl, rfl, rfl⟩, rfl, rfl, rfl, rfl, rfl,
    rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

end Anneal.Interop.Canaries
