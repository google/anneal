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
public import Init.SimpLemmas
public import Init.Data.Nat.Basic
public import Init.Data.List.Basic
public import Anneal.Core.SepPCM

public section

namespace Anneal.Core

/-!
# Non-Cancellative Resource PCMs, Persistent Modality, and `Type 0` View Logic
(`Anneal.Core.ResPCM`)

Zero-TCB Pass-1-portable (`0` `Trusted.MirAst` imports, `0` `noncomputable`,
`0` `._unsafe_rec`, `0` `Classical.choice`, `0` `Quot.sound`, `0` `omega`, `0`
`by_cases`, `0` `sorry`) resource algebra and view-indexed separation logic:

1. **Non-cancellative `ResPCM`:** Generalizes `Anneal.Core.SepPCM.ExplPCM` by
   replacing `cancellative` with a partial resource-algebra core
   `core : M → Option M` (`core_unit`, `core_self`, `core_idemp`, `core_mono`),
   conservatively embedding every `ExplPCM` via `explToResPCM` and supporting
   duplicable persistent elements (`core p = some p` with `op p p = some p`,
   impossible in cancellative `ExplPCM` unless `p = unit`).
2. **Duplicable persistent modality (`resBox` / `□ P`):** Defines `resBox pcm P`
   (`∃ ch, pcm.core h = some ch ∧ P ch`), proving idempotence (`resBox_idemp`),
   duplication (`resBox_dup : □ P ⊢ □ P ∗ □ P`), conjunction absorption
   (`resBox_and_sep : □ P ∧ Q ⊢ □ P ∗ Q`), monotonicity, and frame-preserving
   persistent freezing (`resOwns_freeze_fp`).
3. **`Type 0` View Assertions over `VClock` (`AtView` / `JoinView`):**
   Provides monotonic vector clocks `VClock := List Nat`, upward-closed
   `Type 0` assertions `ViewResProp pcm` (step-index-free, `levelParams = []`
   compatible), view-anchored assertions `AtView v0 P`, acquire-joined
   assertions `JoinView v0 P`, acquired-view witnesses `SeenView v0`, and FSL
   acquire-pending `AcqPending v0 P`.
-/

/-! ## 1. Non-Cancellative Resource PCM (`ResPCM`) -/

/-- Non-cancellative Partial Commutative Monoid equipped with a resource-algebra
core `core : M → Option M` (matching Iris discrete RAs without step-indexing).
Unlike `ExplPCM`, `ResPCM` drops `cancellative` so non-unit idempotent read
witnesses (`op p p = some p`) are faithfully representable. -/
structure ResPCM (M : Type) where
  unit : M
  op : M → M → Option M
  core : M → Option M
  op_comm : ∀ a b : M, op a b = op b a
  op_assoc : ∀ a b c : M,
    optBind (op a b) (fun ab => op ab c) =
      optBind (op b c) (fun bc => op a bc)
  unit_left : ∀ a : M, op unit a = some a
  core_unit : core unit = some unit
  core_self : ∀ a ca : M, core a = some ca → op ca a = some a
  core_idemp : ∀ a ca : M, core a = some ca → core ca = some ca
  core_mono : ∀ a b ab ca : M,
    op a b = some ab → core a = some ca →
    ∃ cab : M, core ab = some cab ∧ ∃ f : M, op ca f = some cab

/-- Conservative embedding of any cancellative `ExplPCM` (`Core.SepPCM`) into
`ResPCM` with `core _ := some pcm.unit`. -/
@[expose] def explToResPCM {M : Type} (pcm : ExplPCM M) : ResPCM M where
  unit := pcm.unit
  op := pcm.op
  core := fun _ => some pcm.unit
  op_comm := pcm.op_comm
  op_assoc := pcm.op_assoc
  unit_left := pcm.unit_left
  core_unit := rfl
  core_self a _ h := by
    injection h with hEq
    rw [← hEq]
    exact pcm.unit_left a
  core_idemp _ _ h := h
  core_mono _ _ _ _ _ h := by
    injection h with hEq
    rw [← hEq]
    exact ⟨pcm.unit, rfl, pcm.unit, pcm.unit_left pcm.unit⟩

/-- Right identity law derived from `op_comm` and `unit_left`. -/
theorem ResPCM.unit_right {M : Type} (pcm : ResPCM M) (a : M) :
    pcm.op a pcm.unit = some a := by
  rw [pcm.op_comm, pcm.unit_left]

/-- Forward reassociation `(a • b) • c = abc → ∃ bc, b • c = bc ∧ a • bc = abc`.
-/
theorem ResPCM.assoc_forward {M : Type} (pcm : ResPCM M)
    {a b c ab abc : M}
    (hab : pcm.op a b = some ab) (habc : pcm.op ab c = some abc) :
    ∃ bc : M, pcm.op b c = some bc ∧ pcm.op a bc = some abc := by
  have h := pcm.op_assoc a b c
  rw [hab] at h
  dsimp only [optBind] at h
  rw [habc] at h
  cases hbc : pcm.op b c with
  | none =>
    rw [hbc] at h
    cases h
  | some bc =>
    rw [hbc] at h
    exact ⟨bc, rfl, h.symm⟩

/-- Backward reassociation: `b • c = bc` and `a • bc = abc` yield `ab` with
`a • b = ab` and `ab • c = abc`. -/
theorem ResPCM.assoc_backward {M : Type} (pcm : ResPCM M)
    {a b c bc abc : M}
    (hbc : pcm.op b c = some bc) (habc : pcm.op a bc = some abc) :
    ∃ ab : M, pcm.op a b = some ab ∧ pcm.op ab c = some abc := by
  have h := pcm.op_assoc a b c
  rw [hbc] at h
  dsimp only [optBind] at h
  rw [habc] at h
  cases hab : pcm.op a b with
  | none =>
    rw [hab] at h
    cases h
  | some ab =>
    rw [hab] at h
    exact ⟨ab, rfl, h⟩

/-- Every element in the image of `pcm.core` is idempotent under `pcm.op`
(`ca • ca = some ca`). -/
theorem ResPCM.core_dup {M : Type} (pcm : ResPCM M) {a ca : M}
    (hCore : pcm.core a = some ca) : pcm.op ca ca = some ca :=
  pcm.core_self ca ca (pcm.core_idemp a ca hCore)

/-- Resource extension preorder `a ≼ b` (`∃ f, pcm.op a f = some b`). -/
@[expose] def ResSub {M : Type} (pcm : ResPCM M) (a b : M) : Prop :=
  ∃ f : M, pcm.op a f = some b

/-- Reflexivity of `ResSub`. -/
theorem ResSub.refl {M : Type} (pcm : ResPCM M) (a : M) : ResSub pcm a a :=
  ⟨pcm.unit, pcm.unit_right a⟩

/-- Transitivity of `ResSub`. -/
theorem ResSub.trans {M : Type} {pcm : ResPCM M} {a b c : M}
    (hab : ResSub pcm a b) (hbc : ResSub pcm b c) : ResSub pcm a c := by
  let ⟨f1, hf1⟩ := hab
  let ⟨f2, hf2⟩ := hbc
  let ⟨f, _, hComb⟩ := pcm.assoc_forward hf1 hf2
  exact ⟨f, hComb⟩

/-- A core fragment always extends to the original resource (`ca ≼ a`). -/
theorem ResPCM.resSub_of_core {M : Type} (pcm : ResPCM M) {a ca : M}
    (hCore : pcm.core a = some ca) : ResSub pcm ca a :=
  ⟨a, pcm.core_self a ca hCore⟩

/-- Monotonicity of `pcm.core` under `ResSub`. -/
theorem ResPCM.core_mono_sub {M : Type} (pcm : ResPCM M) {a b ca : M}
    (hSub : ResSub pcm a b) (hCore : pcm.core a = some ca) :
    ∃ cb : M, pcm.core b = some cb ∧ ResSub pcm ca cb := by
  let ⟨f, hf⟩ := hSub
  exact pcm.core_mono a f b ca hf hCore

/-! ## 2. Resource Assertions and Persistent Modality (`□ P`) -/

/-- Predicates over a non-cancellative `ResPCM` carrier `M`. -/
abbrev ResProp (M : Type) : Type := M → Prop

/-- Semantic entailment `∀ h, P h → Q h`. -/
@[expose] def ResEntails {M : Type} (P Q : ResProp M) : Prop :=
  ∀ h : M, P h → Q h

/-- Pointwise logical equivalence `∀ h, P h ↔ Q h` (`0` `funext`). -/
@[expose] def ResEquiv {M : Type} (P Q : ResProp M) : Prop :=
  ∀ h : M, P h ↔ Q h

/-- Reflexivity of `ResEntails`. -/
theorem ResEntails.refl {M : Type} (P : ResProp M) : ResEntails P P :=
  fun _ hp => hp

/-- Transitivity of `ResEntails`. -/
theorem ResEntails.trans {M : Type} {P Q R : ResProp M}
    (h₁ : ResEntails P Q) (h₂ : ResEntails Q R) : ResEntails P R :=
  fun h hp => h₂ h (h₁ h hp)

/-- Upward-closure / affinity under `ResSub`. -/
@[expose] def ResUpClosed {M : Type} (pcm : ResPCM M) (P : ResProp M) : Prop :=
  ∀ a b : M, ResSub pcm a b → P a → P b

/-- Empty-resource assertion `h = pcm.unit`. -/
@[expose] def resEmp {M : Type} (pcm : ResPCM M) : ResProp M :=
  fun h => h = pcm.unit

/-- Pure proposition embedded at `pcm.unit`. -/
@[expose] def resPure {M : Type} (pcm : ResPCM M) (P : Prop) : ResProp M :=
  fun h => P ∧ h = pcm.unit

/-- Ownership assertion `resOwns pcm a` holding whenever `ResSub pcm a h`. -/
@[expose] def resOwns {M : Type} (pcm : ResPCM M) (a : M) : ResProp M :=
  fun h => ResSub pcm a h

/-- `resOwns pcm a` is always upward-closed under `ResSub`. -/
theorem resOwns_upClosed {M : Type} (pcm : ResPCM M) (a : M) :
    ResUpClosed pcm (resOwns pcm a) :=
  fun _ _ hSub hOwns => ResSub.trans hOwns hSub

/-- Separating conjunction `P ∗ Q` over `ResPCM`. -/
@[expose] def resSepConj {M : Type} (pcm : ResPCM M) (P Q : ResProp M) :
    ResProp M :=
  fun h => ∃ h₁ h₂ : M, pcm.op h₁ h₂ = some h ∧ P h₁ ∧ Q h₂

/-- Separating implication `P −∗ Q` over `ResPCM`. -/
@[expose] def resSepWand {M : Type} (pcm : ResPCM M) (P Q : ResProp M) :
    ResProp M :=
  fun h => ∀ h' hCombined : M,
    pcm.op h h' = some hCombined → P h' → Q hCombined

/-- Pointwise conjunction `P ∧ Q`. -/
@[expose] def resAnd {M : Type} (P Q : ResProp M) : ResProp M :=
  fun h => P h ∧ Q h

/-- Duplicable persistent modality `□ P` (`resBox pcm P`): holds on `h` iff `h`
has a core `ch` (`pcm.core h = some ch`) satisfying `P ch`. -/
@[expose] def resBox {M : Type} (pcm : ResPCM M) (P : ResProp M) : ResProp M :=
  fun h => ∃ ch : M, pcm.core h = some ch ∧ P ch

/-- `P` is persistent under `pcm` (`P ⊢ □ P`). -/
@[expose] def ResPersistent {M : Type} (pcm : ResPCM M) (P : ResProp M) : Prop :=
  ResEntails P (resBox pcm P)

/-- Under `explToResPCM`, `resSepConj` agrees definitionally with
`SepPCM.sepConj`. -/
theorem explToResPCM_sepConj_eq {M : Type} (pcm : ExplPCM M) (P Q : ResProp M) :
    resSepConj (explToResPCM pcm) P Q = sepConj pcm P Q := rfl

/-- Commutativity `P ∗ Q ↔ Q ∗ P`. -/
theorem resSepConj_comm {M : Type} (pcm : ResPCM M) (P Q : ResProp M) :
    ResEquiv (resSepConj pcm P Q) (resSepConj pcm Q P) := by
  intro h
  constructor
  · intro hPQ
    let ⟨h₁, h₂, hop, hp, hq⟩ := hPQ
    rw [pcm.op_comm] at hop
    exact ⟨h₂, h₁, hop, hq, hp⟩
  · intro hQP
    let ⟨h₂, h₁, hop, hq, hp⟩ := hQP
    rw [pcm.op_comm] at hop
    exact ⟨h₁, h₂, hop, hp, hq⟩

/-- Associativity `(P ∗ Q) ∗ R ↔ P ∗ (Q ∗ R)`. -/
theorem resSepConj_assoc {M : Type} (pcm : ResPCM M) (P Q R : ResProp M) :
    ResEquiv (resSepConj pcm (resSepConj pcm P Q) R)
      (resSepConj pcm P (resSepConj pcm Q R)) := by
  intro h
  constructor
  · intro hL
    let ⟨hpq, hr, hopPQR, hPQ, hR⟩ := hL
    let ⟨hp, hq, hopPQ, hP, hQ⟩ := hPQ
    let ⟨hqr, hopQR, hopP_QR⟩ := pcm.assoc_forward hopPQ hopPQR
    exact ⟨hp, hqr, hopP_QR, hP, ⟨hq, hr, hopQR, hQ, hR⟩⟩
  · intro hR0
    let ⟨hp, hqr, hopP_QR, hP, hQR⟩ := hR0
    let ⟨hq, hr, hopQR, hQ, hR⟩ := hQR
    let ⟨hpq, hopPQ, hopPQ_R⟩ := pcm.assoc_backward hopQR hopP_QR
    exact ⟨hpq, hr, hopPQ_R, ⟨hp, hq, hopPQ, hP, hQ⟩, hR⟩

/-- Left unit law `emp ∗ P ↔ P`. -/
theorem resSepConj_emp_left {M : Type} (pcm : ResPCM M) (P : ResProp M) :
    ResEquiv (resSepConj pcm (resEmp pcm) P) P := by
  intro h
  constructor
  · intro hEP
    let ⟨_, _, hop, hEmp, hP⟩ := hEP
    unfold resEmp at hEmp
    subst hEmp
    rw [pcm.unit_left] at hop
    injection hop with hEq
    subst hEq
    exact hP
  · intro hP
    exact ⟨pcm.unit, h, pcm.unit_left h, rfl, hP⟩

/-- Right unit law `P ∗ emp ↔ P`. -/
theorem resSepConj_emp_right {M : Type} (pcm : ResPCM M) (P : ResProp M) :
    ResEquiv (resSepConj pcm P (resEmp pcm)) P := by
  intro h
  exact (resSepConj_comm pcm P (resEmp pcm) h).trans
    (resSepConj_emp_left pcm P h)

/-- Monotonicity of `resSepConj`. -/
theorem resSepConj_mono {M : Type} (pcm : ResPCM M)
    {P₁ P₂ Q₁ Q₂ : ResProp M}
    (hP : ResEntails P₁ P₂) (hQ : ResEntails Q₁ Q₂) :
    ResEntails (resSepConj pcm P₁ Q₁) (resSepConj pcm P₂ Q₂) := by
  intro _ h1
  let ⟨ha, hb, hop, hp, hq⟩ := h1
  exact ⟨ha, hb, hop, hP ha hp, hQ hb hq⟩

/-- Magic-wand adjunction `(P ∗ Q ⊢ R) ↔ (P ⊢ Q −∗ R)`. -/
theorem resSepWand_adj {M : Type} (pcm : ResPCM M) (P Q R : ResProp M) :
    ResEntails (resSepConj pcm P Q) R ↔ ResEntails P (resSepWand pcm Q R) := by
  constructor
  · intro hL hp hP hq hComb hop hQ
    exact hL hComb ⟨hp, hq, hop, hP, hQ⟩
  · intro hR hComb hPQ
    let ⟨hp, hq, hop, hP, hQ⟩ := hPQ
    exact hR hp hP hq hComb hop hQ

/-- Magic-wand modus ponens `(P −∗ Q) ∗ P ⊢ Q`. -/
theorem resSepWand_elim {M : Type} (pcm : ResPCM M) (P Q : ResProp M) :
    ResEntails (resSepConj pcm (resSepWand pcm P Q) P) Q :=
  (resSepWand_adj pcm (resSepWand pcm P Q) P Q).mpr (ResEntails.refl _)

/-- Monotonicity of `□`: `(P ⊢ Q) → (□ P ⊢ □ Q)`. -/
theorem resBox_mono {M : Type} (pcm : ResPCM M) {P Q : ResProp M}
    (h : ResEntails P Q) : ResEntails (resBox pcm P) (resBox pcm Q) := by
  intro _ hBox
  let ⟨ch, hCore, hP⟩ := hBox
  exact ⟨ch, hCore, h ch hP⟩

/-- Persistent conjunction absorption: `□ P ∧ Q ⊢ □ P ∗ Q`. -/
theorem resBox_and_sep {M : Type} (pcm : ResPCM M) (P Q : ResProp M) :
    ResEntails (resAnd (resBox pcm P) Q)
      (resSepConj pcm (resBox pcm P) Q) := by
  intro h hPQ
  let ⟨ch, hCore, hP⟩ := hPQ.1
  exact ⟨ch, h, pcm.core_self h ch hCore,
    ⟨ch, pcm.core_idemp h ch hCore, hP⟩, hPQ.2⟩

/-- Duplication law `□ P ⊢ □ P ∗ □ P`. -/
theorem resBox_dup {M : Type} (pcm : ResPCM M) (P : ResProp M) :
    ResEntails (resBox pcm P)
      (resSepConj pcm (resBox pcm P) (resBox pcm P)) := by
  intro h hBox
  exact resBox_and_sep pcm P (resBox pcm P) h ⟨hBox, hBox⟩

/-- Idempotence `□ (□ P) ↔ □ P`. -/
theorem resBox_idemp {M : Type} (pcm : ResPCM M) (P : ResProp M) :
    ResEquiv (resBox pcm (resBox pcm P)) (resBox pcm P) := by
  intro h
  constructor
  · intro hBB
    let ⟨ch, hCore, ⟨cch, hCoreCh, hP⟩⟩ := hBB
    have hId := pcm.core_idemp h ch hCore
    rw [hCoreCh] at hId
    injection hId with hEq
    rw [hEq] at hP
    exact ⟨ch, hCore, hP⟩
  · intro hB
    let ⟨ch, hCore, hP⟩ := hB
    exact ⟨ch, hCore, ⟨ch, pcm.core_idemp h ch hCore, hP⟩⟩

/-- Elimination `□ P ⊢ P` whenever `P` is upward-closed under `ResSub`. -/
theorem resBox_elim_of_upClosed {M : Type} (pcm : ResPCM M) {P : ResProp M}
    (hUp : ResUpClosed pcm P) : ResEntails (resBox pcm P) P := by
  intro h hBox
  let ⟨ch, hCore, hP⟩ := hBox
  exact hUp ch h (pcm.resSub_of_core hCore) hP

/-- `emp ⊢ □ emp`. -/
theorem resEmp_persistent {M : Type} (pcm : ResPCM M) :
    ResPersistent pcm (resEmp pcm) := by
  intro h hEmp
  unfold resEmp at hEmp
  subst hEmp
  exact ⟨pcm.unit, pcm.core_unit, rfl⟩

/-- Any element `a` satisfying `pcm.core a = some a` yields a persistent
ownership assertion `resOwns pcm a ⊢ □ (resOwns pcm a)`. -/
theorem resOwns_persistent_of_core {M : Type} (pcm : ResPCM M) {a : M}
    (hCore : pcm.core a = some a) :
    ResPersistent pcm (resOwns pcm a) := by
  intro h hOwns
  let ⟨cb, hCoreB, hSub⟩ := pcm.core_mono_sub hOwns hCore
  exact ⟨cb, hCoreB, hSub⟩

/-- Any element `a` with `pcm.core a = some a` is freely duplicable:
`resOwns pcm a ⊢ resOwns pcm a ∗ resOwns pcm a`. -/
theorem resOwns_dup_of_core {M : Type} (pcm : ResPCM M) {a : M}
    (hCore : pcm.core a = some a) :
    ResEntails (resOwns pcm a)
      (resSepConj pcm (resOwns pcm a) (resOwns pcm a)) := by
  intro h hOwns
  have hDup : resSepConj pcm (resBox pcm (resOwns pcm a))
      (resBox pcm (resOwns pcm a)) h :=
    resBox_dup pcm (resOwns pcm a) h (resOwns_persistent_of_core pcm hCore h hOwns)
  exact resSepConj_mono pcm
    (resBox_elim_of_upClosed pcm (resOwns_upClosed pcm a))
    (resBox_elim_of_upClosed pcm (resOwns_upClosed pcm a))
    h hDup

/-- Frame-preserving update in `ResPCM`. -/
@[expose] def ResFramePreserving {M : Type} (pcm : ResPCM M)
    (P Q : ResProp M) : Prop :=
  ∀ h₁ hf hCombined : M,
    P h₁ → pcm.op h₁ hf = some hCombined →
    ∃ h₁' hCombined' : M, pcm.op h₁' hf = some hCombined' ∧ Q h₁'

/-- Reflexivity / entailment lifting for `ResFramePreserving`. -/
theorem ResFramePreserving.of_entails {M : Type} {pcm : ResPCM M}
    {P Q : ResProp M} (hEnt : ResEntails P Q) :
    ResFramePreserving pcm P Q :=
  fun h₁ _hf hComb hP hop => ⟨h₁, hComb, hop, hEnt h₁ hP⟩

/-- Transitivity of `ResFramePreserving`. -/
theorem ResFramePreserving.trans {M : Type} {pcm : ResPCM M}
    {P Q R : ResProp M}
    (h12 : ResFramePreserving pcm P Q)
    (h23 : ResFramePreserving pcm Q R) :
    ResFramePreserving pcm P R := by
  intro h₁ hf hComb hP hop
  let ⟨h₂, hComb2, hop2, hQ⟩ := h12 h₁ hf hComb hP hop
  exact h23 h₂ hf hComb2 hQ hop2

/-- Frame rule for `ResFramePreserving`. -/
theorem ResFramePreserving.frame {M : Type} {pcm : ResPCM M}
    {P Q : ResProp M} (F : ResProp M) (hFP : ResFramePreserving pcm P Q) :
    ResFramePreserving pcm (resSepConj pcm P F) (resSepConj pcm Q F) := by
  intro _ hf hTotal hConj hopTotal
  let ⟨h₁, hF, hopPF, hP, hFProp⟩ := hConj
  let ⟨hFF, hopFF, hop1FF⟩ := pcm.assoc_forward hopPF hopTotal
  let ⟨h₁', hTotal', hop1'FF, hQ⟩ := hFP h₁ hFF hTotal hP hop1FF
  let ⟨hQF, hopQF, hopQF_f⟩ := pcm.assoc_backward hopFF hop1'FF
  exact ⟨hQF, hTotal', hopQF_f, ⟨h₁', hF, hopQF, hQ, hFProp⟩⟩

/-- Persistent freeze update: if `b` replaces `a` compatibly across every
frame and `pcm.core b = some b`, then `resOwns pcm a` frame-preservingly
freezes into `□ (resOwns pcm b)`. -/
theorem resOwns_freeze_fp {M : Type} (pcm : ResPCM M) (a b : M)
    (hCoreB : pcm.core b = some b)
    (hCompat : ∀ hf hComb : M,
      pcm.op a hf = some hComb → ∃ hComb' : M, pcm.op b hf = some hComb') :
    ResFramePreserving pcm (resOwns pcm a) (resBox pcm (resOwns pcm b)) := by
  intro h₁ hf hComb hOwns hop1
  let ⟨fa, hfa⟩ := hOwns
  let ⟨hfAll, hopFa, hopAAll⟩ := pcm.assoc_forward hfa hop1
  let ⟨hComb', hopBAll⟩ := hCompat hfAll hComb hopAAll
  let ⟨hB, hopBfa, hopB_f⟩ := pcm.assoc_backward hopFa hopBAll
  exact ⟨hB, hComb', hopB_f,
    resOwns_persistent_of_core pcm hCoreB hB ⟨fa, hopBfa⟩⟩

/-! ## 3. Monotonic Vector Clocks (`VClock`) and `Type 0` View Assertions -/

/-- Monotonic vector clock mapping thread/location indices to `Nat` timestamps
(`0` beyond list length). -/
abbrev VClock : Type := List Nat

/-- Pointwise maximum on `Nat` using `Nat.ble` (`0` `._unsafe_rec`). -/
@[expose] def vclockMaxNat (a b : Nat) : Nat :=
  if Nat.ble a b then b else a

/-- Total vector-clock lookup (`0` beyond `v.length`). -/
@[expose] def vclockGet (v : VClock) (idx : Nat) : Nat :=
  v.foldr
    (fun x ih k => match k with | 0 => x | k' + 1 => ih k')
    (fun _ => 0) idx

/-- Empty (zero) vector clock. -/
@[expose] def vclockEmpty : VClock := []

/-- Pointwise join of two vector clocks via `List.foldr`
(`0` `._unsafe_rec`). -/
@[expose] def vclockJoin (xs ys : VClock) : VClock :=
  (xs.foldr
    (fun x ih cur =>
      match cur with
      | [] => x :: ih []
      | y :: yt => vclockMaxNat x y :: ih yt)
    (fun cur => cur)) ys

/-- Pointwise `VClock` update at index `idx` via `@Nat.rec`
(`0` `._unsafe_rec`). -/
@[expose] def vclockSet (v : VClock) (idx val : Nat) : VClock :=
  @Nat.rec (fun _ => VClock → VClock)
    (fun cur => match cur with | [] => [val] | _ :: xs => val :: xs)
    (fun _ ih cur => match cur with | [] => 0 :: ih [] | x :: xs => x :: ih xs)
    idx v

/-- Pointwise monotonic ordering on `VClock`. -/
@[expose] def VClockLe (v₁ v₂ : VClock) : Prop :=
  ∀ idx : Nat, vclockGet v₁ idx ≤ vclockGet v₂ idx

private theorem vclockMaxNat_le_left (a b : Nat) : a ≤ vclockMaxNat a b := by
  dsimp only [vclockMaxNat]
  cases h : Nat.ble a b with
  | true => exact Nat.le_of_ble_eq_true h
  | false => exact Nat.le_refl a

private theorem vclockMaxNat_le_right (a b : Nat) : b ≤ vclockMaxNat a b := by
  dsimp only [vclockMaxNat]
  cases h : Nat.ble a b with
  | true => exact Nat.le_refl b
  | false =>
    cases Nat.lt_or_ge b a with
    | inl hLt => exact Nat.le_of_lt hLt
    | inr hGe =>
      have hBt := Nat.ble_eq_true_of_le hGe
      rw [hBt] at h
      exact Bool.noConfusion h

private theorem vclockMaxNat_lub {a b c : Nat} (ha : a ≤ c) (hb : b ≤ c) :
    vclockMaxNat a b ≤ c := by
  dsimp only [vclockMaxNat]
  cases Nat.ble a b with
  | true => exact hb
  | false => exact ha

private theorem vclockMaxNat_zero_left (a : Nat) : vclockMaxNat 0 a = a := by
  dsimp only [vclockMaxNat]
  cases a <;> rfl

private theorem vclockMaxNat_zero_right (a : Nat) : vclockMaxNat a 0 = a := by
  dsimp only [vclockMaxNat]
  cases a <;> rfl

/-- Reflexivity of `VClockLe`. -/
theorem vclockLe_refl (v : VClock) : VClockLe v v :=
  fun _ => Nat.le_refl _

/-- Transitivity of `VClockLe`. -/
theorem vclockLe_trans {v₁ v₂ v₃ : VClock}
    (h12 : VClockLe v₁ v₂) (h23 : VClockLe v₂ v₃) : VClockLe v₁ v₃ :=
  fun idx => Nat.le_trans (h12 idx) (h23 idx)

/-- Exact pointwise characterization of `vclockJoin`. -/
theorem vclockGet_vclockJoin (xs ys : VClock) (idx : Nat) :
    vclockGet (vclockJoin xs ys) idx =
      vclockMaxNat (vclockGet xs idx) (vclockGet ys idx) := by
  revert ys idx
  induction xs with
  | nil =>
    intro ys idx
    dsimp only [vclockJoin, List.foldr, vclockGet]
    exact (vclockMaxNat_zero_left _).symm
  | cons x xt ih =>
    intro ys idx
    cases ys with
    | nil =>
      change vclockGet (x :: vclockJoin xt []) idx =
        vclockMaxNat (vclockGet (x :: xt) idx) 0
      cases idx with
      | zero => exact (vclockMaxNat_zero_right x).symm
      | succ k => exact ih [] k
    | cons y yt =>
      change vclockGet (vclockMaxNat x y :: vclockJoin xt yt) idx =
        vclockMaxNat (vclockGet (x :: xt) idx) (vclockGet (y :: yt) idx)
      cases idx with
      | zero => rfl
      | succ k => exact ih yt k

/-- Left inflation law `v₁ ≤ vclockJoin v₁ v₂`. -/
theorem vclockLe_join_left (v₁ v₂ : VClock) :
    VClockLe v₁ (vclockJoin v₁ v₂) := by
  intro idx
  rw [vclockGet_vclockJoin]
  exact vclockMaxNat_le_left _ _

/-- Right inflation law `v₂ ≤ vclockJoin v₁ v₂`. -/
theorem vclockLe_join_right (v₁ v₂ : VClock) :
    VClockLe v₂ (vclockJoin v₁ v₂) := by
  intro idx
  rw [vclockGet_vclockJoin]
  exact vclockMaxNat_le_right _ _

/-- Least-upper-bound law for `vclockJoin`. -/
theorem vclockLe_join_lub {v₁ v₂ w : VClock}
    (h1 : VClockLe v₁ w) (h2 : VClockLe v₂ w) :
    VClockLe (vclockJoin v₁ v₂) w := by
  intro idx
  rw [vclockGet_vclockJoin]
  exact vclockMaxNat_lub (h1 idx) (h2 idx)

/-- Left monotonicity of `vclockJoin`. -/
theorem vclockJoin_mono_left {a₁ a₂ : VClock} (h : VClockLe a₁ a₂) (b : VClock) :
    VClockLe (vclockJoin a₁ b) (vclockJoin a₂ b) :=
  vclockLe_join_lub
    (vclockLe_trans h (vclockLe_join_left a₂ b))
    (vclockLe_join_right a₂ b)

/-- Right monotonicity of `vclockJoin`. -/
theorem vclockJoin_mono_right (a : VClock) {b₁ b₂ : VClock} (h : VClockLe b₁ b₂) :
    VClockLe (vclockJoin a b₁) (vclockJoin a b₂) :=
  vclockLe_join_lub
    (vclockLe_join_left a b₂)
    (vclockLe_trans h (vclockLe_join_right a b₂))

/-- Reading back index `idx` after `vclockSet v idx val` returns `val`. -/
theorem vclockGet_vclockSet_same (v : VClock) (idx val : Nat) :
    vclockGet (vclockSet v idx val) idx = val := by
  revert v
  induction idx with
  | zero =>
    intro v
    cases v <;> rfl
  | succ k ih =>
    intro v
    cases v with
    | nil => exact ih []
    | cons _ xs => exact ih xs

/-- Reading index `j ≠ idx` after `vclockSet v idx val` preserves
`vclockGet v j`. -/
theorem vclockGet_vclockSet_ne (v : VClock) (idx j val : Nat) (hNe : idx ≠ j) :
    vclockGet (vclockSet v idx val) j = vclockGet v j := by
  revert v j
  induction idx with
  | zero =>
    intro v j hNe
    cases j with
    | zero => exact False.elim (hNe rfl)
    | succ k =>
      cases v with
      | nil => cases k <;> rfl
      | cons _ _ => rfl
  | succ i ih =>
    intro v j hNe
    cases j with
    | zero =>
      cases v <;> rfl
    | succ k =>
      have hNe' : i ≠ k := fun he => hNe (congrArg Nat.succ he)
      cases v with
      | nil => exact ih [] k hNe'
      | cons _ xs => exact ih xs k hNe'

/-- `vclockSet v idx val` advances `v` monotonically whenever
`vclockGet v idx ≤ val`. -/
theorem vclockLe_vclockSet_of_le (v : VClock) (idx val : Nat)
    (hLe : vclockGet v idx ≤ val) :
    VClockLe v (vclockSet v idx val) := by
  intro j
  cases Nat.lt_or_ge j idx with
  | inl hLt =>
    rw [vclockGet_vclockSet_ne v idx j val (Nat.ne_of_gt hLt)]
    exact Nat.le_refl _
  | inr hGe =>
    cases Nat.lt_or_eq_of_le hGe with
    | inl hGt =>
      rw [vclockGet_vclockSet_ne v idx j val (Nat.ne_of_lt hGt)]
      exact Nat.le_refl _
    | inr hEq =>
      rw [← hEq, vclockGet_vclockSet_same]
      exact hLe

/-- Step-index-free `Type 0` view-and-resource separation assertion over
`(VClock, M)`, upward-closed under `VClockLe` and `ResSub pcm`. -/
structure ViewResProp {M : Type} (pcm : ResPCM M) : Type where
  holds : VClock → M → Prop
  upClosed : ∀ (v₁ v₂ : VClock) (m₁ m₂ : M),
    VClockLe v₁ v₂ → ResSub pcm m₁ m₂ → holds v₁ m₁ → holds v₂ m₂

/-- Pointwise entailment `P ⊢ Q` over `(VClock, M)`. -/
@[expose] def VResEntails {M : Type} {pcm : ResPCM M}
    (P Q : ViewResProp pcm) : Prop :=
  ∀ (v : VClock) (m : M), P.holds v m → Q.holds v m

/-- Pointwise logical equivalence `P ↔ Q` over `(VClock, M)`. -/
@[expose] def VResEquiv {M : Type} {pcm : ResPCM M}
    (P Q : ViewResProp pcm) : Prop :=
  ∀ (v : VClock) (m : M), P.holds v m ↔ Q.holds v m

/-- Reflexivity of `VResEntails`. -/
theorem VResEntails.refl {M : Type} {pcm : ResPCM M} (P : ViewResProp pcm) :
    VResEntails P P :=
  fun _ _ h => h

/-- Transitivity of `VResEntails`. -/
theorem VResEntails.trans {M : Type} {pcm : ResPCM M}
    {P Q R : ViewResProp pcm}
    (h₁ : VResEntails P Q) (h₂ : VResEntails Q R) : VResEntails P R :=
  fun v m h => h₂ v m (h₁ v m h)

/-- Trivial view-and-resource unit holding on every `(v, m)`. -/
@[expose] def vResEmp {M : Type} (pcm : ResPCM M) : ViewResProp pcm where
  holds _ _ := True
  upClosed _ _ _ _ _ _ h := h

/-- Pure proposition lifted into `ViewResProp pcm`. -/
@[expose] def vResPure {M : Type} (pcm : ResPCM M) (P : Prop) :
    ViewResProp pcm where
  holds _ _ := P
  upClosed _ _ _ _ _ _ h := h

/-- Resource ownership assertion `resOwns pcm a` lifted into `ViewResProp pcm`.
-/
@[expose] def vResOwns {M : Type} (pcm : ResPCM M) (a : M) :
    ViewResProp pcm where
  holds _ m := ResSub pcm a m
  upClosed _ _ _ _ _ hm h := ResSub.trans h hm

/-- View-ownership assertion `SeenView reqV` witnessing that the current view
dominates `reqV` (`VClockLe reqV v`). -/
@[expose] def SeenView {M : Type} (pcm : ResPCM M) (reqV : VClock) :
    ViewResProp pcm where
  holds v _ := VClockLe reqV v
  upClosed _ _ _ _ hv _ h := vclockLe_trans h hv

/-- Pointwise conjunction `P ∧ Q` on `ViewResProp pcm`. -/
@[expose] def vResAnd {M : Type} {pcm : ResPCM M}
    (P Q : ViewResProp pcm) : ViewResProp pcm where
  holds v m := P.holds v m ∧ Q.holds v m
  upClosed v₁ v₂ m₁ m₂ hv hm h :=
    ⟨P.upClosed v₁ v₂ m₁ m₂ hv hm h.1, Q.upClosed v₁ v₂ m₁ m₂ hv hm h.2⟩

/-- Separating conjunction `P ∗ Q` on `ViewResProp pcm`. -/
@[expose] def vResSep {M : Type} {pcm : ResPCM M}
    (P Q : ViewResProp pcm) : ViewResProp pcm where
  holds v m := ∃ m₁ m₂ : M, pcm.op m₁ m₂ = some m ∧ P.holds v m₁ ∧ Q.holds v m₂
  upClosed v₁ v₂ m₁ m₂ hv hm hSep := by
    let ⟨a, b, hop, ha, hb⟩ := hSep
    let ⟨f, hf⟩ := hm
    let ⟨bf, hbf, hTotal⟩ := pcm.assoc_forward hop hf
    exact ⟨a, bf, hTotal,
      P.upClosed v₁ v₂ a a hv (ResSub.refl pcm a) ha,
      Q.upClosed v₁ v₂ b bf hv ⟨f, hbf⟩ hb⟩

/-- Persistent modality `□ P` on `ViewResProp pcm`. -/
@[expose] def vResBox {M : Type} {pcm : ResPCM M}
    (P : ViewResProp pcm) : ViewResProp pcm where
  holds v m := ∃ cm : M, pcm.core m = some cm ∧ P.holds v cm
  upClosed v₁ v₂ m₁ m₂ hv hm hBox := by
    let ⟨cm₁, hCore₁, hP₁⟩ := hBox
    let ⟨cm₂, hCore₂, hSub⟩ := pcm.core_mono_sub hm hCore₁
    exact ⟨cm₂, hCore₂, P.upClosed v₁ v₂ cm₁ cm₂ hv hSub hP₁⟩

/-- View-anchored assertion `AtView v0 P`: asserts `P` holds at the witnessed
view `v0` (e.g., carried by a `Release` message before `Acquire`). -/
@[expose] def AtView {M : Type} {pcm : ResPCM M}
    (v₀ : VClock) (P : ViewResProp pcm) : ViewResProp pcm where
  holds _ m := P.holds v₀ m
  upClosed _ _ m₁ m₂ _ hm h :=
    P.upClosed v₀ v₀ m₁ m₂ (vclockLe_refl v₀) hm h

/-- View-joined assertion `JoinView v0 P`: asserts `P` holds once the current
thread view `v` is joined with `v0` (`P.holds (vclockJoin v v0) m`). -/
@[expose] def JoinView {M : Type} {pcm : ResPCM M}
    (v₀ : VClock) (P : ViewResProp pcm) : ViewResProp pcm where
  holds v m := P.holds (vclockJoin v v₀) m
  upClosed v₁ v₂ m₁ m₂ hv hm h :=
    P.upClosed (vclockJoin v₁ v₀) (vclockJoin v₂ v₀) m₁ m₂
      (vclockJoin_mono_left hv v₀) hm h

/-- FSL acquire-pending assertion `AcqPending reqV P` (`△_{reqV} P`): holds
at `(v, m)` iff `P` holds at every future thread view `v' ≥ v` dominating
`reqV` (`VClockLe reqV v'`). -/
@[expose] def AcqPending {M : Type} {pcm : ResPCM M}
    (reqV : VClock) (P : ViewResProp pcm) : ViewResProp pcm where
  holds v m := ∀ v' : VClock, VClockLe v v' → VClockLe reqV v' → P.holds v' m
  upClosed _v₁ _v₂ m₁ m₂ hv hm h v' hv2 hReq :=
    P.upClosed v' v' m₁ m₂ (vclockLe_refl v') hm (h v' (vclockLe_trans hv hv2) hReq)

/-- Commutativity of `vResSep`. -/
theorem vResSep_comm {M : Type} {pcm : ResPCM M} (P Q : ViewResProp pcm) :
    VResEquiv (vResSep P Q) (vResSep Q P) := by
  intro v m
  constructor
  · intro h
    let ⟨a, b, hop, ha, hb⟩ := h
    rw [pcm.op_comm] at hop
    exact ⟨b, a, hop, hb, ha⟩
  · intro h
    let ⟨b, a, hop, hb, ha⟩ := h
    rw [pcm.op_comm] at hop
    exact ⟨a, b, hop, ha, hb⟩

/-- Associativity of `vResSep`. -/
theorem vResSep_assoc {M : Type} {pcm : ResPCM M}
    (P Q R : ViewResProp pcm) :
    VResEquiv (vResSep (vResSep P Q) R) (vResSep P (vResSep Q R)) := by
  intro v m
  constructor
  · intro hL
    let ⟨ab, c, hopABC, ⟨a, b, hopAB, ha, hb⟩, hc⟩ := hL
    let ⟨bc, hopBC, hopA_BC⟩ := pcm.assoc_forward hopAB hopABC
    exact ⟨a, bc, hopA_BC, ha, ⟨b, c, hopBC, hb, hc⟩⟩
  · intro hR
    let ⟨a, bc, hopA_BC, ha, ⟨b, c, hopBC, hb, hc⟩⟩ := hR
    let ⟨ab, hopAB, hopAB_C⟩ := pcm.assoc_backward hopBC hopA_BC
    exact ⟨ab, c, hopAB_C, ⟨a, b, hopAB, ha, hb⟩, hc⟩

/-- Monotonicity of `vResSep`. -/
theorem vResSep_mono {M : Type} {pcm : ResPCM M}
    {P₁ P₂ Q₁ Q₂ : ViewResProp pcm}
    (hP : VResEntails P₁ P₂) (hQ : VResEntails Q₁ Q₂) :
    VResEntails (vResSep P₁ Q₁) (vResSep P₂ Q₂) := by
  intro v _ h
  let ⟨a, b, hop, ha, hb⟩ := h
  exact ⟨a, b, hop, hP v a ha, hQ v b hb⟩

/-- Persistence duplication `□ P ⊢ □ P ∗ □ P` in `ViewResProp`. -/
theorem vResBox_dup {M : Type} {pcm : ResPCM M} (P : ViewResProp pcm) :
    VResEntails (vResBox P) (vResSep (vResBox P) (vResBox P)) := by
  intro v m hBox
  let ⟨cm, hCore, hP⟩ := hBox
  exact ⟨cm, m, pcm.core_self m cm hCore,
    ⟨cm, pcm.core_idemp m cm hCore, hP⟩, ⟨cm, hCore, hP⟩⟩

/-- Elimination `□ P ⊢ P` in `ViewResProp` (automatic from upward closure). -/
theorem vResBox_elim {M : Type} {pcm : ResPCM M} (P : ViewResProp pcm) :
    VResEntails (vResBox P) P := by
  intro v m hBox
  let ⟨cm, hCore, hP⟩ := hBox
  exact P.upClosed v v cm m (vclockLe_refl v) (pcm.resSub_of_core hCore) hP

/-- Persistent conjunction absorption in `ViewResProp`: `□ P ∧ Q ⊢ □ P ∗ Q`. -/
theorem vResBox_and_sep {M : Type} {pcm : ResPCM M}
    (P Q : ViewResProp pcm) :
    VResEntails (vResAnd (vResBox P) Q) (vResSep (vResBox P) Q) := by
  intro v m hPQ
  let ⟨cm, hCore, hP⟩ := hPQ.1
  exact ⟨cm, m, pcm.core_self m cm hCore,
    ⟨cm, pcm.core_idemp m cm hCore, hP⟩, hPQ.2⟩

/-- `AtView v₀ P ⊢ JoinView v₀ P` (release-view resources become available upon
joining `v₀`). -/
theorem atView_entails_joinView {M : Type} {pcm : ResPCM M}
    (v₀ : VClock) (P : ViewResProp pcm) :
    VResEntails (AtView v₀ P) (JoinView v₀ P) := by
  intro v m hAt
  exact P.upClosed v₀ (vclockJoin v v₀) m m
    (vclockLe_join_right v v₀) (ResSub.refl pcm m) hAt

/-- `AtView v₀ P ⊢ AcqPending v₀ P`. -/
theorem atView_entails_acqPending {M : Type} {pcm : ResPCM M}
    (v₀ : VClock) (P : ViewResProp pcm) :
    VResEntails (AtView v₀ P) (AcqPending v₀ P) := by
  intro _ m hAt v' _ hSeen
  exact P.upClosed v₀ v' m m hSeen (ResSub.refl pcm m) hAt

/-- `JoinView v₀ (AcqPending v₀ P) ⊢ JoinView v₀ P`. -/
theorem joinView_acqPending_entails_joinView {M : Type} {pcm : ResPCM M}
    (v₀ : VClock) (P : ViewResProp pcm) :
    VResEntails (JoinView v₀ (AcqPending v₀ P)) (JoinView v₀ P) := by
  intro v m hJoin
  exact hJoin (vclockJoin v v₀) (vclockLe_refl _) (vclockLe_join_right v v₀)

/-- `SeenView v₀ ∧ AcqPending v₀ P ⊢ P`: once current thread view dominates
`v₀`, `AcqPending v₀ P` eliminates to `P`. -/
theorem acqPending_elim_of_seen {M : Type} {pcm : ResPCM M}
    (v₀ : VClock) (P : ViewResProp pcm) :
    VResEntails (vResAnd (SeenView pcm v₀) (AcqPending v₀ P)) P := by
  intro v m hAnd
  exact hAnd.2 v (vclockLe_refl v) hAnd.1

/-- `SeenView v₀ ∧ JoinView v₀ P ⊢ P`: once thread view dominates `v₀`,
`JoinView v₀ P` collapses back to `P`. -/
theorem joinView_elim_of_seen {M : Type} {pcm : ResPCM M}
    (v₀ : VClock) (P : ViewResProp pcm) :
    VResEntails (vResAnd (SeenView pcm v₀) (JoinView v₀ P)) P := by
  intro v m hAnd
  have hLe : VClockLe (vclockJoin v v₀) v :=
    vclockLe_join_lub (vclockLe_refl v) hAnd.1
  exact P.upClosed (vclockJoin v v₀) v m m hLe (ResSub.refl pcm m) hAnd.2

/-- `JoinView v₀` distributes across separating conjunction. -/
theorem joinView_sep {M : Type} {pcm : ResPCM M}
    (v₀ : VClock) (P Q : ViewResProp pcm) :
    VResEquiv (JoinView v₀ (vResSep P Q))
      (vResSep (JoinView v₀ P) (JoinView v₀ Q)) :=
  fun _ _ => Iff.rfl

/-- `JoinView v₀` commutes with persistent modality `□`. -/
theorem joinView_box {M : Type} {pcm : ResPCM M}
    (v₀ : VClock) (P : ViewResProp pcm) :
    VResEquiv (JoinView v₀ (vResBox P)) (vResBox (JoinView v₀ P)) :=
  fun _ _ => Iff.rfl

/-- `JoinView` commutativity:
`JoinView v₁ (JoinView v₂ P) ↔ JoinView v₂ (JoinView v₁ P)`. -/
theorem joinView_comm {M : Type} {pcm : ResPCM M}
    (v₁ v₂ : VClock) (P : ViewResProp pcm) :
    VResEquiv (JoinView v₁ (JoinView v₂ P))
      (JoinView v₂ (JoinView v₁ P)) := by
  intro v m
  have h12 : VClockLe (vclockJoin (vclockJoin v v₁) v₂)
      (vclockJoin (vclockJoin v v₂) v₁) :=
    vclockLe_join_lub
      (vclockLe_join_lub
        (vclockLe_trans (vclockLe_join_left v v₂) (vclockLe_join_left _ v₁))
        (vclockLe_join_right _ v₁))
      (vclockLe_trans (vclockLe_join_right v v₂) (vclockLe_join_left _ v₁))
  have h21 : VClockLe (vclockJoin (vclockJoin v v₂) v₁)
      (vclockJoin (vclockJoin v v₁) v₂) :=
    vclockLe_join_lub
      (vclockLe_join_lub
        (vclockLe_trans (vclockLe_join_left v v₁) (vclockLe_join_left _ v₂))
        (vclockLe_join_right _ v₂))
      (vclockLe_trans (vclockLe_join_right v v₁) (vclockLe_join_left _ v₂))
  constructor
  · intro h
    exact P.upClosed _ _ m m h12 (ResSub.refl pcm m) h
  · intro h
    exact P.upClosed _ _ m m h21 (ResSub.refl pcm m) h

/-- `JoinView` idempotence `JoinView v₀ (JoinView v₀ P) ↔ JoinView v₀ P`. -/
theorem joinView_idem {M : Type} {pcm : ResPCM M}
    (v₀ : VClock) (P : ViewResProp pcm) :
    VResEquiv (JoinView v₀ (JoinView v₀ P)) (JoinView v₀ P) := by
  intro v m
  have hFwd : VClockLe (vclockJoin (vclockJoin v v₀) v₀) (vclockJoin v v₀) :=
    vclockLe_join_lub (vclockLe_refl _) (vclockLe_join_right v v₀)
  have hBwd : VClockLe (vclockJoin v v₀) (vclockJoin (vclockJoin v v₀) v₀) :=
    vclockLe_join_left _ v₀
  constructor
  · intro h
    exact P.upClosed _ _ m m hFwd (ResSub.refl pcm m) h
  · intro h
    exact P.upClosed _ _ m m hBwd (ResSub.refl pcm m) h

/-- Frame-preserving update in `ViewResProp pcm`. -/
@[expose] def VResFramePreserving {M : Type} {pcm : ResPCM M}
    (P Q : ViewResProp pcm) : Prop :=
  ∀ (v : VClock) (m₁ mf mComb : M),
    P.holds v m₁ → pcm.op m₁ mf = some mComb →
    ∃ m₁' mComb' : M, pcm.op m₁' mf = some mComb' ∧ Q.holds v m₁'

/-- Framing rule for `VResFramePreserving`. -/
theorem VResFramePreserving.frame {M : Type} {pcm : ResPCM M}
    {P Q : ViewResProp pcm} (F : ViewResProp pcm)
    (hFP : VResFramePreserving P Q) :
    VResFramePreserving (vResSep P F) (vResSep Q F) := by
  intro v _ mf mTotal hConj hopTotal
  let ⟨m₁, mF, hopPF, hP, hFProp⟩ := hConj
  let ⟨mFF, hopFF, hop1FF⟩ := pcm.assoc_forward hopPF hopTotal
  let ⟨m₁', mTotal', hop1'FF, hQ⟩ := hFP v m₁ mFF mTotal hP hop1FF
  let ⟨mQF, hopQF, hopQF_f⟩ := pcm.assoc_backward hopFF hop1'FF
  exact ⟨mQF, mTotal', hopQF_f, ⟨m₁', mF, hopQF, hQ, hFProp⟩⟩

/-! ## 4. Non-Cancellative & View-Logic Canaries -/

/-- Minimal non-cancellative 3-state carrier demonstrating an idempotent
persistent witness `.ro` (`core .ro = some .ro`, `.ro ≠ .unit`) alongside
exclusive `.rw` (`core .rw = none`). -/
inductive FreezeToken where
  | unit
  | rw
  | ro

/-- Partial commutative merge on `FreezeToken`: `.ro • .ro = some .ro`. -/
@[expose] def freezeTokenOp : FreezeToken → FreezeToken → Option FreezeToken
  | .unit, x => some x
  | x, .unit => some x
  | .ro, .ro => some .ro
  | _, _ => none

/-- Core on `FreezeToken`: `.unit ↦ .unit`, `.ro ↦ .ro`, `.rw ↦ .unit`. -/
@[expose] def freezeTokenCore : FreezeToken → Option FreezeToken
  | .unit => some .unit
  | .ro => some .ro
  | .rw => some .unit

/-- Non-cancellative `ResPCM FreezeToken` instance. -/
@[expose] def freezeTokenResPCM : ResPCM FreezeToken where
  unit := .unit
  op := freezeTokenOp
  core := freezeTokenCore
  op_comm a b := by cases a <;> cases b <;> rfl
  op_assoc a b c := by cases a <;> cases b <;> cases c <;> rfl
  unit_left a := by cases a <;> rfl
  core_unit := rfl
  core_self a ca h := by
    cases a with
    | unit => injection h with he; rw [← he]; rfl
    | rw => injection h with he; rw [← he]; rfl
    | ro => injection h with he; rw [← he]; rfl
  core_idemp a ca h := by
    cases a with
    | unit => injection h with he; rw [← he]; rfl
    | rw => injection h with he; rw [← he]; rfl
    | ro => injection h with he; rw [← he]; rfl
  core_mono a b ab ca hab hca := by
    cases a with
    | unit =>
      injection hca with he; rw [← he]
      cases b with
      | unit => injection hab with hb; rw [← hb]; exact ⟨.unit, rfl, .unit, rfl⟩
      | rw => injection hab with hb; rw [← hb]; exact ⟨.unit, rfl, .unit, rfl⟩
      | ro => injection hab with hb; rw [← hb]; exact ⟨.ro, rfl, .ro, rfl⟩
    | rw =>
      injection hca with he; rw [← he]
      cases b with
      | unit => injection hab with hb; rw [← hb]; exact ⟨.unit, rfl, .unit, rfl⟩
      | rw => nomatch hab
      | ro => nomatch hab
    | ro =>
      injection hca with he; rw [← he]
      cases b with
      | unit => injection hab with hb; rw [← hb]; exact ⟨.ro, rfl, .ro, rfl⟩
      | rw => nomatch hab
      | ro => injection hab with hb; rw [← hb]; exact ⟨.ro, rfl, .ro, rfl⟩

/-- Canary: `FreezeToken.ro` is non-unit, idempotent (refuting cancellativity),
persistent, and freely duplicable, and `.rw` frame-preservingly freezes into
`□ (resOwns .ro)`. -/
theorem canary_resPCM_noncancellative_freeze :
    FreezeToken.ro ≠ FreezeToken.unit ∧
    freezeTokenResPCM.op .ro .ro = some .ro ∧
    ResEntails (resOwns freezeTokenResPCM .ro)
      (resSepConj freezeTokenResPCM
        (resOwns freezeTokenResPCM .ro)
        (resOwns freezeTokenResPCM .ro)) ∧
    ResFramePreserving freezeTokenResPCM
      (resOwns freezeTokenResPCM .rw)
      (resBox freezeTokenResPCM (resOwns freezeTokenResPCM .ro)) ∧
    VResEntails
      (vResAnd (SeenView freezeTokenResPCM [2, 1])
        (AtView [2, 1] (vResOwns freezeTokenResPCM .ro)))
      (vResSep (vResOwns freezeTokenResPCM .ro)
        (vResOwns freezeTokenResPCM .ro)) := by
  refine And.intro (fun h => nomatch h)
    (And.intro rfl
      (And.intro (resOwns_dup_of_core freezeTokenResPCM (a := .ro) rfl)
        (And.intro ?_ ?_)))
  · refine resOwns_freeze_fp freezeTokenResPCM .rw .ro rfl ?_
    intro hf hComb hop
    cases hf with
    | unit => exact ⟨.ro, rfl⟩
    | rw | ro => nomatch hop
  · intro v m hAnd
    have hJoin : (JoinView [2, 1] (vResOwns freezeTokenResPCM .ro)).holds v m :=
      atView_entails_joinView [2, 1] (vResOwns freezeTokenResPCM .ro) v m hAnd.2
    have hOwns : (vResOwns freezeTokenResPCM .ro).holds v m :=
      joinView_elim_of_seen [2, 1] (vResOwns freezeTokenResPCM .ro) v m
        ⟨hAnd.1, hJoin⟩
    have hBox : (vResBox (vResOwns freezeTokenResPCM .ro)).holds v m := by
      let ⟨cm, hCm, hSub⟩ :=
        resOwns_persistent_of_core freezeTokenResPCM rfl m hOwns
      exact ⟨cm, hCm, hSub⟩
    have hDup := vResBox_dup (vResOwns freezeTokenResPCM .ro) v m hBox
    exact vResSep_mono
      (vResBox_elim (vResOwns freezeTokenResPCM .ro))
      (vResBox_elim (vResOwns freezeTokenResPCM .ro))
      v m hDup

end Anneal.Core

end
