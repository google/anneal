-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

import Anneal.Hybrid
import Anneal.Backend.CtxFact
import Experimental.IsaGenericLiveJit.IsaCore

namespace Experimental.IsaGenericLiveJit.Generic
open Anneal.Backend Anneal.Hybrid Experimental.IsaGenericLiveJit.IsaCore

/-- Parametric ISA interface for offline-certified live stencil specialization.
`Insn` stays opaque per concrete ISA cartridge so no monolithic multi-ISA
inductive exists. Image semantics are derived directly from `spec.decodeTotal`
and `IsaCore.evalStep` via `imageSemFuel`, coupling `CertifiedStencil` to
`IsaCore.HardwareRefinesSpec`.

Note: `.returned s.1 s.2` captures the pre-step state at the halting
instruction (forced by `IsaCore.evalStep`, which maps `.halted _` without a
post-state); source specifications must account for pre-halting register state
unless `StepOutcome.halted` is extended with a post-state. -/
structure PatchableIsa where
  Regs       : Type
  Mem        : Type
  Insn       : Type
  Choice     : Type
  SlotKind   : Type
  HoleVal    : Type
  CfiCfg     : Type
  spec       : IsaSpec Regs Mem Insn Choice
  prefixUniq : PrefixUniqueDecode spec.decodeTotal
  pcOf       : Regs → Nat
  fuelOf     : List UInt8 → Nat
  slotWidth  : SlotKind → Nat
  slotAlign  : SlotKind → Nat
  encodeSlot : SlotKind → List UInt8 → HoleVal → Option (List UInt8)
  encodeLen  : ∀ k orig v out, encodeSlot k orig v = some out → out.length = orig.length
  trapSafe   : CfiCfg → List UInt8 → List (Nat × SlotKind) → Bool
  cfiHeader  : CfiCfg → List UInt8 → Bool

/-- Fuel-bounded relational image semantics derived from `A.spec.decodeTotal`
and `IsaCore.evalStep A.spec` via `@Nat.rec` (`0` `._unsafe_rec`), demonic over
per-step `A.spec.validChoice`. `.halted _` yields the pre-step state
`(s.1, s.2)`. -/
def PatchableIsa.imageSemFuel (A : PatchableIsa) (bytes : List UInt8) :
    Nat → A.Regs × A.Mem → ExecOutcome A.Regs A.Mem → Prop :=
  @Nat.rec (fun _ => A.Regs × A.Mem → ExecOutcome A.Regs A.Mem → Prop)
    (fun _ o => o = .diverged)
    (fun _ ih s o =>
      match A.spec.decodeTotal (bytes.drop (A.pcOf s.1)) with
      | .fault _ => o = .faultUB
      | .ok i _ =>
        ∃ c, A.spec.validChoice s.1 i c ∧
          match (evalStep A.spec s i c).1 with
          | .step s' => ih s' o
          | .halted _ => o = .returned s.1 s.2
          | .trap _ => o = .aborted s.2
          | .fault _ => o = .faultUB)

/-- Unfolding lemma for one fuel step of `imageSemFuel`. -/
theorem imageSemFuel_succ (A : PatchableIsa) (bytes : List UInt8) (n : Nat)
    (s : A.Regs × A.Mem) (o : ExecOutcome A.Regs A.Mem) :
    A.imageSemFuel bytes (n + 1) s o =
      (match A.spec.decodeTotal (bytes.drop (A.pcOf s.1)) with
       | .fault _ => o = .faultUB
       | .ok i _ =>
         ∃ c, A.spec.validChoice s.1 i c ∧
           match (evalStep A.spec s i c).1 with
           | .step s' => A.imageSemFuel bytes n s' o
           | .halted _ => o = .returned s.1 s.2
           | .trap _ => o = .aborted s.2
           | .fault _ => o = .faultUB) := rfl

/-- Halting instructions yield the pre-step state `(s.1, s.2)`. -/
theorem imageSemFuel_halted (A : PatchableIsa) (bytes : List UInt8) (n : Nat)
    (s : A.Regs × A.Mem) (i : A.Insn) (l : Nat) (c : A.Choice) (v : UInt64)
    (hd : A.spec.decodeTotal (bytes.drop (A.pcOf s.1)) = .ok i l)
    (hv : A.spec.validChoice s.1 i c)
    (hh : (evalStep A.spec s i c).1 = .halted v) :
    A.imageSemFuel bytes (n + 1) s (.returned s.1 s.2) := by
  rw [imageSemFuel_succ, hd]
  refine ⟨c, hv, ?_⟩
  rw [hh]

def PatchableIsa.imageSem (A : PatchableIsa) (bytes : List UInt8) :
    A.Regs × A.Mem → ExecOutcome A.Regs A.Mem → Prop :=
  A.imageSemFuel bytes (A.fuelOf bytes)

/-- Declared patch-slot descriptor pairing a byte offset with an ISA slot
kind. -/
structure PatchSlotDesc (K : Type) where
  byteOffset : Nat
  kind : K

/-- Right-fold step validating alignment, in-bounds end offset, and strict
sorted pairwise disjointness (`s.byteOffset + slotWidth s.kind ≤ nextOff`). -/
def ssdaStep (A : PatchableIsa) (len : Nat) (s : PatchSlotDesc A.SlotKind)
    (acc : Bool × Option Nat) : Bool × Option Nat :=
  (Nat.beq (s.byteOffset % A.slotAlign s.kind) 0 &&
   Nat.ble (s.byteOffset + A.slotWidth s.kind) len &&
   (match acc.2 with
    | none => true
    | some nextOff => Nat.ble (s.byteOffset + A.slotWidth s.kind) nextOff) &&
   acc.1,
   some s.byteOffset)

/-- Total validator checking that `slots` are sorted, pairwise disjoint,
aligned, and within `[0 .. len)`. -/
def slotsSortedDisjointAligned (A : PatchableIsa) (len : Nat)
    (slots : List (PatchSlotDesc A.SlotKind)) : Bool :=
  (slots.foldr (ssdaStep A len) (true, none)).1

/-- Splice one encoded patch slot into `bytes`, leaving all bytes outside
`[s.byteOffset .. s.byteOffset + A.slotWidth s.kind)` untouched. -/
def patchAt (A : PatchableIsa) (bytes : List UInt8) (s : PatchSlotDesc A.SlotKind)
    (v : A.HoleVal) : Option (List UInt8) :=
  match A.encodeSlot s.kind ((bytes.drop s.byteOffset).take (A.slotWidth s.kind)) v with
  | some out => some (bytes.take s.byteOffset ++ out ++ bytes.drop (s.byteOffset + A.slotWidth s.kind))
  | none => none

/-- Instantiate `bytes` across `slots` and hole values `p`, failing closed on
length mismatch or any codec rejection. -/
def instantiateBytes (A : PatchableIsa) (bytes : List UInt8)
    (slots : List (PatchSlotDesc A.SlotKind)) (p : List A.HoleVal) : Option (List UInt8) :=
  cond (Nat.beq slots.length p.length)
    ((slots.zip p).foldl (fun acc sv => acc.bind fun b => patchAt A b sv.1 sv.2) (some bytes))
    none

/-- Project `PatchSlotDesc` entries to `(byteOffset, kind)` pairs for
`trapSafe`. -/
def slotPairs {K : Type} (slots : List (PatchSlotDesc K)) : List (Nat × K) :=
  slots.map fun s => (s.byteOffset, s.kind)

/-- Offline-certified stencil bundle for an arbitrary `PatchableIsa`.
`sourceSem` and `entryPre` are trusted, `p`-indexed specification inputs.
`antiVacuity` witnesses a non-`faultUB` entry state `(p, q)` together with a
concrete instantiated image `bytes` preserving `cfiHeader`, so neither
`sideCond`, `entryPre`, nor `liveJitCheck` can be vacuously false. `noDiv`
rules out `.diverged` on entry states so hardware refinement transfers to
unbounded terminating silicon execution. -/
structure CertifiedStencil (A : PatchableIsa) where
  cfiCfg        : A.CfiCfg
  templateBytes : List UInt8
  slots         : List (PatchSlotDesc A.SlotKind)
  sideCond      : List A.HoleVal → Bool
  sourceSem     : List A.HoleVal → A.Regs × A.Mem → ExecOutcome A.Regs A.Mem → Prop
  entryPre      : List A.HoleVal → A.Regs × A.Mem → Prop
  slotsValid    : slotsSortedDisjointAligned A templateBytes.length slots = true
  headerValid   : A.cfiHeader cfiCfg templateBytes = true
  antiVacuity   : ∃ p bytes q, sideCond p = true ∧
                    instantiateBytes A templateBytes slots p = some bytes ∧
                    A.cfiHeader cfiCfg bytes = true ∧
                    entryPre p q ∧ ¬ sourceSem p q .faultUB
  noDiv         : ∀ p q, entryPre p q → ¬ sourceSem p q .diverged
  refines       : ∀ p bytes,
    sideCond p = true →
    instantiateBytes A templateBytes slots p = some bytes →
    A.cfiHeader cfiCfg bytes = true ∧
    A.trapSafe cfiCfg bytes (slotPairs slots) = true ∧
    SemRefinesUnder (entryPre p) (sourceSem p) (A.imageSem bytes)

variable {A : PatchableIsa}

/-- Target specification enforced by `liveJitGate` for instantiated bytes,
retaining CFI header validity, trap-window safety, and semantic refinement. -/
def StencilSpec (S : CertifiedStencil A) (p : List A.HoleVal) (bytes : List UInt8) : Prop :=
  A.cfiHeader S.cfiCfg bytes = true ∧
  A.trapSafe S.cfiCfg bytes (slotPairs S.slots) = true ∧
  SemRefinesUnder (S.entryPre p) (S.sourceSem p) (A.imageSem bytes)

/-- Executable boolean admission check verifying `sideCond`, exact
`instantiateBytes`, CFI header, and trap-window safety. -/
def liveJitCheck (S : CertifiedStencil A) (p : List A.HoleVal) (bytes : List UInt8) : Bool :=
  S.sideCond p &&
  decide (instantiateBytes A S.templateBytes S.slots p = some bytes) &&
  A.cfiHeader S.cfiCfg bytes &&
  A.trapSafe S.cfiCfg bytes (slotPairs S.slots)

theorem and_true_split {a b : Bool} (h : (a && b) = true) : a = true ∧ b = true := by
  cases a <;> cases b <;> first | exact ⟨rfl, rfl⟩ | cases h

theorem liveJitCheck_sound (S : CertifiedStencil A) (p : List A.HoleVal) (bytes : List UInt8)
    (h : liveJitCheck S p bytes = true) : StencilSpec S p bytes := by
  have ⟨h123, hTrap⟩ := and_true_split h
  have ⟨h12, hCfi⟩ := and_true_split h123
  have ⟨hSide, hInst⟩ := and_true_split h12
  exact ⟨hCfi, hTrap, (S.refines p bytes hSide (of_decide_eq_true hInst)).2.2⟩

/-- Gate non-vacuity: every `CertifiedStencil` admits at least one `(p, bytes)`
pair accepted by `liveJitCheck`. -/
theorem CertifiedStencil.has_accepted_image (S : CertifiedStencil A) :
    ∃ p bytes, liveJitCheck S p bytes = true := by
  have ⟨p, bytes, _, hSide, hInst, hCfi, _, _⟩ := S.antiVacuity
  have ⟨_, hTrap, _⟩ := S.refines p bytes hSide hInst
  refine ⟨p, bytes, ?_⟩
  unfold liveJitCheck
  rw [hSide, decide_eq_true hInst, hCfi, hTrap]
  rfl

/-- `Anneal.Hybrid.CertifiedGate` instance for byte-level stencil admission. -/
def liveJitGate (S : CertifiedStencil A) :
    CertifiedGate (List A.HoleVal) (List UInt8) Unit (fun _ => True) (StencilSpec S) where
  maxWitness _ := 0
  wSize _ := 0
  check p bytes _ := liveJitCheck S p bytes
  sound p bytes _ _ _ h := liveJitCheck_sound S p bytes h

/-- Universal gate soundness: any candidate accepted by `liveJitGate` satisfies
`StencilSpec` across every `PatchableIsa`. -/
theorem liveJitGate_sound {E : Type} (S : CertifiedStencil A) (p : List A.HoleVal)
    (raw : RawOutcome E (List UInt8) Unit) (bytes : List UInt8)
    (h : evalGate (liveJitGate S) p raw = .ok bytes) : StencilSpec S p bytes :=
  evalGate_sound (liveJitGate S) p raw bytes trivial h

/-- Byte-level total fallback soundness given an explicit AOT refinement proof
`hAot`. -/
theorem liveJitWithFallback_total_sound {E : Type} (S : CertifiedStencil A)
    (p : List A.HoleVal) (raw : RawOutcome E (List UInt8) Unit)
    (aotBytes : List A.HoleVal → List UInt8)
    (hAot : ∀ p', StencilSpec S p' (aotBytes p')) :
    StencilSpec S p (withFallback p (evalGate (liveJitGate S) p raw) aotBytes) :=
  withFallback_total_sound (liveJitGate S) p raw aotBytes trivial (fun p' _ => hAot p')

/-- Dispatch-tagged executable image distinguishing specialized JIT bytes from
the unmodified AOT fallback. -/
inductive LiveImage where
  | jit (bytes : List UInt8)
  | aot

def LiveImage.sem (S : CertifiedStencil A) (p : List A.HoleVal) :
    LiveImage → A.Regs × A.Mem → ExecOutcome A.Regs A.Mem → Prop
  | .jit b => A.imageSem b
  | .aot => S.sourceSem p

/-- Specification for dispatch-tagged images: `.jit b` retains full
`StencilSpec` (`cfiHeader`, `trapSafe`, and semantic refinement), while `.aot`
refines `S.sourceSem p`. -/
def TaggedSpec (S : CertifiedStencil A) (p : List A.HoleVal) : LiveImage → Prop
  | .jit b => StencilSpec S p b
  | .aot => SemRefinesUnder (S.entryPre p) (S.sourceSem p) (S.sourceSem p)

theorem TaggedSpec.refines (S : CertifiedStencil A) (p : List A.HoleVal)
    (y : LiveImage) (h : TaggedSpec S p y) :
    SemRefinesUnder (S.entryPre p) (S.sourceSem p) (LiveImage.sem S p y) := by
  cases y with
  | jit b => exact h.2.2
  | aot => exact h

def liveJitGateTagged (S : CertifiedStencil A) :
    CertifiedGate (List A.HoleVal) LiveImage Unit (fun _ => True) (TaggedSpec S) where
  maxWitness _ := 0
  wSize _ := 0
  check p y _ := match y with
    | .jit b => liveJitCheck S p b
    | .aot => false
  sound p y _ _ _ h := by
    cases y with
    | jit b => exact liveJitCheck_sound S p b h
    | aot => cases h

/-- Tagged total fallback soundness discharging the `.aot` arm via
`semRefinesUnder_refl` (explicitly modeling AOT as `sourceSem p`) while
retaining `cfiHeader` and `trapSafe` on `.jit`. -/
theorem liveJitWithFallback_total_sound_tagged {E : Type} (S : CertifiedStencil A)
    (p : List A.HoleVal) (raw : RawOutcome E LiveImage Unit) :
    TaggedSpec S p (withFallback p (evalGate (liveJitGateTagged S) p raw) (fun _ => .aot)) :=
  withFallback_total_sound (liveJitGateTagged S) p raw (fun _ => .aot) trivial
    (fun p' _ => semRefinesUnder_refl (S.entryPre p') (S.sourceSem p'))

/-- Hardware single-step observation function matching
`IsaCore.HardwareRefinesSpec`. -/
abbrev HwObs (A : PatchableIsa) : Type :=
  A.Regs × A.Mem → A.Insn →
    StepOutcome (A.Regs × A.Mem) × List AccessEvent × List LeakObs

/-- Deterministic fuel-bounded hardware execution over `bytes` via `@Nat.rec`.
-/
def hwRunFuel (A : PatchableIsa) (hw : HwObs A) (bytes : List UInt8) :
    Nat → A.Regs × A.Mem → ExecOutcome A.Regs A.Mem :=
  @Nat.rec (fun _ => A.Regs × A.Mem → ExecOutcome A.Regs A.Mem)
    (fun _ => .diverged)
    (fun _ ih s =>
      match A.spec.decodeTotal (bytes.drop (A.pcOf s.1)) with
      | .fault _ => .faultUB
      | .ok i _ =>
        match (hw s i).1 with
        | .step s' => ih s'
        | .halted _ => .returned s.1 s.2
        | .trap _ => .aborted s.2
        | .fault _ => .faultUB)

/-- Hardware relational image semantics evaluated at `A.fuelOf bytes`. -/
def PatchableIsa.hwImageSem (A : PatchableIsa) (hw : HwObs A) (bytes : List UInt8) :
    A.Regs × A.Mem → ExecOutcome A.Regs A.Mem → Prop :=
  fun s o => hwRunFuel A hw bytes (A.fuelOf bytes) s = o

/-- Every fuel-bounded hardware execution outcome is admitted by `imageSemFuel`
whenever `hw` refines `A.spec`. -/
theorem hwRunFuel_in_imageSemFuel (hw : HwObs A) (hRef : HardwareRefinesSpec A.spec hw)
    (bytes : List UInt8) :
    ∀ n s, A.imageSemFuel bytes n s (hwRunFuel A hw bytes n s) := by
  intro n
  induction n with
  | zero => intro s; exact rfl
  | succ n ih =>
    intro s
    show (match A.spec.decodeTotal (bytes.drop (A.pcOf s.1)) with
      | .fault _ => hwRunFuel A hw bytes (n + 1) s = .faultUB
      | .ok i _ =>
        ∃ c, A.spec.validChoice s.1 i c ∧
          match (evalStep A.spec s i c).1 with
          | .step s' => A.imageSemFuel bytes n s' (hwRunFuel A hw bytes (n + 1) s)
          | .halted _ => hwRunFuel A hw bytes (n + 1) s = .returned s.1 s.2
          | .trap _ => hwRunFuel A hw bytes (n + 1) s = .aborted s.2
          | .fault _ => hwRunFuel A hw bytes (n + 1) s = .faultUB)
    have hrun : hwRunFuel A hw bytes (n + 1) s =
        (match A.spec.decodeTotal (bytes.drop (A.pcOf s.1)) with
        | .fault _ => .faultUB
        | .ok i _ =>
          match (hw s i).1 with
          | .step s' => hwRunFuel A hw bytes n s'
          | .halted _ => .returned s.1 s.2
          | .trap _ => .aborted s.2
          | .fault _ => .faultUB) := rfl
    rw [hrun]
    cases A.spec.decodeTotal (bytes.drop (A.pcOf s.1)) with
    | fault k => exact rfl
    | ok i l =>
      have ⟨c, hv, heq⟩ := hRef s i
      refine ⟨c, hv, ?_⟩
      dsimp only
      rw [heq]
      cases (hw s i).1 with
      | step s' => exact ih s'
      | halted v => exact rfl
      | trap t => exact rfl
      | fault k => exact rfl

theorem hwImageSem_sub_imageSem (hw : HwObs A) (hRef : HardwareRefinesSpec A.spec hw)
    (bytes : List UInt8) (s : A.Regs × A.Mem) (o : ExecOutcome A.Regs A.Mem)
    (h : A.hwImageSem hw bytes s o) : A.imageSem bytes s o := by
  cases h
  exact hwRunFuel_in_imageSemFuel hw hRef bytes (A.fuelOf bytes) s

/-- Hardware refinement transfer: any `StencilSpec`-certified image refines
`S.sourceSem p` under every conforming silicon model `hw`. -/
theorem liveJitHardware_transfer (S : CertifiedStencil A) (p : List A.HoleVal)
    (bytes : List UInt8) (hw : HwObs A) (hRef : HardwareRefinesSpec A.spec hw)
    (h : StencilSpec S p bytes) :
    SemRefinesUnder (S.entryPre p) (S.sourceSem p) (A.hwImageSem hw bytes) := by
  intro q hPre hNoUb
  have ⟨hImgNoUb, hSub⟩ := h.2.2 q hPre hNoUb
  exact ⟨fun hUb => hImgNoUb (hwImageSem_sub_imageSem hw hRef bytes q _ hUb),
         fun o ho => hSub o (hwImageSem_sub_imageSem hw hRef bytes q o ho)⟩

def isDiverged {V M : Type} : ExecOutcome V M → Bool
  | .returned _ _ => false
  | .aborted _ => false
  | .faultUB => false
  | .diverged => true

theorem hwRunFuel_mono (hw : HwObs A) (bytes : List UInt8) :
    ∀ n s, isDiverged (hwRunFuel A hw bytes n s) = false →
      hwRunFuel A hw bytes (n + 1) s = hwRunFuel A hw bytes n s := by
  intro n
  induction n with
  | zero => intro s h; cases h
  | succ n ih =>
    intro s h
    have hs : ∀ m, hwRunFuel A hw bytes (m + 1) s =
        (match A.spec.decodeTotal (bytes.drop (A.pcOf s.1)) with
        | .fault _ => .faultUB
        | .ok i _ =>
          match (hw s i).1 with
          | .step s' => hwRunFuel A hw bytes m s'
          | .halted _ => .returned s.1 s.2
          | .trap _ => .aborted s.2
          | .fault _ => .faultUB) := fun _ => rfl
    rw [hs (n + 1), hs n]
    rw [hs n] at h
    revert h
    cases A.spec.decodeTotal (bytes.drop (A.pcOf s.1)) with
    | fault k => intro _; rfl
    | ok i l =>
      dsimp only
      cases (hw s i).1 with
      | step s' => exact ih s'
      | halted v => intro _; rfl
      | trap t => intro _; rfl
      | fault k => intro _; rfl

theorem hwRunFuel_mono_add (hw : HwObs A) (bytes : List UInt8) (n s)
    (h : isDiverged (hwRunFuel A hw bytes n s) = false) :
    ∀ k, hwRunFuel A hw bytes (n + k) s = hwRunFuel A hw bytes n s := by
  intro k
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [← Nat.add_assoc, hwRunFuel_mono hw bytes (n + k) s (by rw [ih]; exact h), ih]

/-- Unbounded terminating hardware transfer: using `S.noDiv`, eliminates the
`A.fuelOf bytes` ceiling for every terminating silicon execution of arbitrary
step count `n`. -/
theorem liveJitHardware_transfer_unbounded (S : CertifiedStencil A) (p : List A.HoleVal)
    (bytes : List UInt8) (hw : HwObs A) (hRef : HardwareRefinesSpec A.spec hw)
    (h : StencilSpec S p bytes) (q : A.Regs × A.Mem) (hPre : S.entryPre p q)
    (hNoUb : ¬ S.sourceSem p q .faultUB)
    (n : Nat) (o : ExecOutcome A.Regs A.Mem) (hRun : hwRunFuel A hw bytes n q = o)
    (hTerm : isDiverged o = false) : S.sourceSem p q o := by
  have hT := liveJitHardware_transfer S p bytes hw hRef h q hPre hNoUb
  let F := A.fuelOf bytes
  cases hF : isDiverged (hwRunFuel A hw bytes F q) with
  | false =>
    have e1 := hwRunFuel_mono_add hw bytes F q hF n
    have e2 := hwRunFuel_mono_add hw bytes n q (by rw [hRun]; exact hTerm) F
    rw [Nat.add_comm] at e2
    rw [← hRun, ← e2, e1]
    exact hT.2 _ rfl
  | true =>
    have hd : hwRunFuel A hw bytes F q = .diverged := by
      revert hF; cases hwRunFuel A hw bytes F q <;> intro hF <;> first | rfl | cases hF
    exact absurd (hT.2 _ hd) (S.noDiv p q hPre)

end Experimental.IsaGenericLiveJit.Generic
