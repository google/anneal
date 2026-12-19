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
public import Anneal.PTree
public import Anneal.Core.ResPCM
public import Anneal.WeakMem.ViewModel
public import Anneal.WeakMem.VProp
public import Anneal.WeakMem.FenceModalities
public import Anneal.WeakMem.MustRelease
public import Anneal.WeakMem.Protocols

public section

namespace Anneal.WeakMem

open Anneal.Core

/-!
# Rely-Guarantee Contracts & RAII Guards (`Anneal.WeakMem.ConcurrentContract`)

Zero-TCB Pass-1-portable (`0` `Trusted.*` imports, `0` `sorry`, `0` banned
tactics, `0` `._unsafe_rec`) rely-guarantee and logically-atomic function
contracts over an arbitrary `ClockViewModel V` and `ResPCM M`, composing
`ViewModel`, `VProp`, `FenceModalities`, `MustRelease`, and `Protocols`:

1. **Stability predicates (`ViewStable`, `RelyStable`, `GuaranteeStep`):**
   interference relations `VRel V M` over view-and-resource states, with
   closure under conjunction, separating conjunction (`vSep`), view shifts
   (`vJoin`), and framing.
2. **`ConcurrentFnContract`:** a pre/post `VProp` pair, a rely and a guarantee
   relation, and a `MustRelease` obligation count. `ConcurrentFnContract.Valid`
   states that the pre- and postcondition are stable under the rely and that
   the commit is a single frame-preserving step inside the guarantee, for
   every frame (open world). Validity is closed under sequential composition
   (`Valid.seq`), the frame rule (`Valid.frame`), view weakening
   (`Valid.weakenView`), consequence (`Valid.conseq`), and rely-guarantee
   weakening (`Valid.withRelyGuar`).
3. **RAII guard templates:** `MutexGuard`, `RwLockReadGuard` /
   `RwLockWriteGuard`, `OnceLock`, and `Arc` contracts with their composition
   lemmas, plus the negative theorem `mutexGuard_forget_not_clean`: after
   `mem::forget(guard)` the `MustRelease` obligation is still owned, so
   `GuardCleanAt` is refuted.
-/

/-! ## 1. Interference Relations & Stability Predicates -/

/-- Interference relation over view-and-resource states: `R v m v' m'` relates
the state `(v, m)` before a step to the state `(v', m')` after it. -/
abbrev VRel (V M : Type) : Type := V → M → V → M → Prop

/-- Inclusion of interference relations. -/
@[expose] def RelSub {V M : Type} (R₁ R₂ : VRel V M) : Prop :=
  ∀ (v : V) (m : M) (v' : V) (m' : M), R₁ v m v' m' → R₂ v m v' m'

/-- Intersection of interference relations. -/
@[expose] def relInter {V M : Type} (R₁ R₂ : VRel V M) : VRel V M :=
  fun v m v' m' => R₁ v m v' m' ∧ R₂ v m v' m'

/-- Relational composition (`R₁` followed by `R₂`). -/
@[expose] def relComp {V M : Type} (R₁ R₂ : VRel V M) : VRel V M :=
  fun v m v'' m'' => ∃ (v' : V) (m' : M), R₁ v m v' m' ∧ R₂ v' m' v'' m''

/-- Lift `G` to act on one component of a composite resource, leaving the
other component `f` untouched. -/
@[expose] def frameRel {V M : Type} (pcm : ResPCM M) (G : VRel V M) :
    VRel V M :=
  fun v m v' m' => ∃ a a' f : M,
    pcm.op a f = some m ∧ pcm.op a' f = some m' ∧ G v a v' a'

/-- Re-index `R` to views joined with `v₀`. -/
@[expose] def viewShiftRel {V : Type} (vm : ClockViewModel V) {M : Type}
    (v₀ : V) (R : VRel V M) : VRel V M :=
  fun v m v' m' => R (vm.join v v₀) m (vm.join v' v₀) m'

/-- Environment steps that only advance the view. -/
@[expose] def viewRely {V : Type} (vm : ClockViewModel V) (M : Type) :
    VRel V M :=
  fun v m v' m' => vm.le v v' ∧ m' = m

/-- Environment steps that advance the view and may extend the resource. By
`relyStable_extRely` and `relSub_extRely_of_all_stable` this is the largest
rely under which every `VProp` is stable. -/
@[expose] def extRely {V : Type} (vm : ClockViewModel V)
    {M : Type} (pcm : ResPCM M) : VRel V M :=
  fun v m v' m' => vm.le v v' ∧ ResSub pcm m m'

/-- The single step from a `P`-state to a `Q`-state at an unchanged view. -/
@[expose] def stepRel {V : Type} {vm : ClockViewModel V}
    {M : Type} {pcm : ResPCM M} (P Q : VProp vm pcm) : VRel V M :=
  fun v m v' m' => v' = v ∧ P.holds v m ∧ Q.holds v' m'

theorem RelSub.refl {V M : Type} (R : VRel V M) : RelSub R R :=
  fun _ _ _ _ h => h

theorem RelSub.trans {V M : Type} {R₁ R₂ R₃ : VRel V M}
    (h₁₂ : RelSub R₁ R₂) (h₂₃ : RelSub R₂ R₃) : RelSub R₁ R₃ :=
  fun v m v' m' h => h₂₃ v m v' m' (h₁₂ v m v' m' h)

theorem relInter_sub_left {V M : Type} (R₁ R₂ : VRel V M) :
    RelSub (relInter R₁ R₂) R₁ :=
  fun _ _ _ _ h => h.1

theorem relInter_sub_right {V M : Type} (R₁ R₂ : VRel V M) :
    RelSub (relInter R₁ R₂) R₂ :=
  fun _ _ _ _ h => h.2

theorem relInter_self {V M : Type} (R : VRel V M) :
    RelSub R (relInter R R) :=
  fun _ _ _ _ h => ⟨h, h⟩

theorem viewRely_sub_extRely {V : Type} (vm : ClockViewModel V)
    {M : Type} (pcm : ResPCM M) : RelSub (viewRely vm M) (extRely vm pcm) := by
  intro v m v' m' h
  refine ⟨h.1, ?_⟩
  rw [h.2]
  exact ResSub.refl pcm m

/-- A raw view-and-resource predicate is view-stable when it survives every
advance of the thread view. -/
@[expose] def ViewStable {V : Type} (vm : ClockViewModel V) {M : Type}
    (p : V → M → Prop) : Prop :=
  ∀ (v v' : V) (m : M), vm.le v v' → p v m → p v' m

/-- Every `VProp` is view-stable. -/
theorem VProp.viewStable {V : Type} {vm : ClockViewModel V}
    {M : Type} {pcm : ResPCM M} (P : VProp vm pcm) : ViewStable vm P.holds :=
  fun v v' m hv h => P.upClosed v v' m m hv (ResSub.refl pcm m) h

/-- View stability is closed under conjunction. -/
theorem ViewStable.and {V : Type} {vm : ClockViewModel V} {M : Type}
    {p q : V → M → Prop} (hp : ViewStable vm p) (hq : ViewStable vm q) :
    ViewStable vm (fun v m => p v m ∧ q v m) :=
  fun v v' m hv h => ⟨hp v v' m hv h.1, hq v v' m hv h.2⟩

/-- View stability is closed under separating conjunction. -/
theorem ViewStable.sep {V : Type} {vm : ClockViewModel V}
    {M : Type} (pcm : ResPCM M) {p q : V → M → Prop}
    (hp : ViewStable vm p) (hq : ViewStable vm q) :
    ViewStable vm
      (fun v m => ∃ m₁ m₂ : M, pcm.op m₁ m₂ = some m ∧ p v m₁ ∧ q v m₂) := by
  intro v v' _ hv h
  let ⟨m₁, m₂, hop, h₁, h₂⟩ := h
  exact ⟨m₁, m₂, hop, hp v v' m₁ hv h₁, hq v v' m₂ hv h₂⟩

/-- `P` is stable under the rely `R`: no environment step falsifies it. -/
@[expose] def RelyStable {V : Type} {vm : ClockViewModel V}
    {M : Type} {pcm : ResPCM M} (R : VRel V M) (P : VProp vm pcm) : Prop :=
  ∀ (v : V) (m : M) (v' : V) (m' : M), R v m v' m' → P.holds v m → P.holds v' m'

/-- `R` distributes over resource composition: an environment step on a
composite resource splits into steps on its two components. -/
@[expose] def RelySplits {V M : Type} (pcm : ResPCM M) (R : VRel V M) : Prop :=
  ∀ (v : V) (m₁ m₂ m : M) (v' : V) (m' : M),
    pcm.op m₁ m₂ = some m → R v m v' m' →
    ∃ m₁' m₂' : M, pcm.op m₁' m₂' = some m' ∧ R v m₁ v' m₁' ∧ R v m₂ v' m₂'

/-- Stability is antitone in the rely. -/
theorem RelyStable.mono_rely {V : Type} {vm : ClockViewModel V}
    {M : Type} {pcm : ResPCM M} {R R' : VRel V M} {P : VProp vm pcm}
    (hSub : RelSub R' R) (h : RelyStable R P) : RelyStable R' P :=
  fun v m v' m' hR hP => h v m v' m' (hSub v m v' m' hR) hP

/-- Stability is closed under conjunction. -/
theorem RelyStable.and {V : Type} {vm : ClockViewModel V}
    {M : Type} {pcm : ResPCM M} {R : VRel V M} {P Q : VProp vm pcm}
    (hP : RelyStable R P) (hQ : RelyStable R Q) : RelyStable R (vAnd P Q) :=
  fun v m v' m' hR h => ⟨hP v m v' m' hR h.1, hQ v m v' m' hR h.2⟩

/-- Stability is closed under disjunction. -/
theorem RelyStable.or {V : Type} {vm : ClockViewModel V}
    {M : Type} {pcm : ResPCM M} {R : VRel V M} {P Q : VProp vm pcm}
    (hP : RelyStable R P) (hQ : RelyStable R Q) : RelyStable R (vOr P Q) :=
  fun v m v' m' hR h =>
    Or.elim h
      (fun hp => Or.inl (hP v m v' m' hR hp))
      (fun hq => Or.inr (hQ v m v' m' hR hq))

/-- Stability is closed under separating conjunction for a rely that splits
over resource composition. -/
theorem RelyStable.sep {V : Type} {vm : ClockViewModel V}
    {M : Type} {pcm : ResPCM M} {R : VRel V M} {P Q : VProp vm pcm}
    (hSplit : RelySplits pcm R)
    (hP : RelyStable R P) (hQ : RelyStable R Q) : RelyStable R (vSep P Q) := by
  intro v m v' m' hR hSep
  let ⟨m₁, m₂, hop, h₁, h₂⟩ := hSep
  let ⟨m₁', m₂', hop', hR₁, hR₂⟩ := hSplit v m₁ m₂ m v' m' hop hR
  exact ⟨m₁', m₂', hop', hP v m₁ v' m₁' hR₁ h₁, hQ v m₂ v' m₂' hR₂ h₂⟩

/-- Stability survives re-indexing both the rely and the assertion to views
joined with `v₀`. -/
theorem RelyStable.weakenView {V : Type} {vm : ClockViewModel V}
    {M : Type} {pcm : ResPCM M} {R : VRel V M} {P : VProp vm pcm}
    (v₀ : V) (h : RelyStable R P) :
    RelyStable (viewShiftRel vm v₀ R) (vJoin v₀ P) :=
  fun v m v' m' hR hP => h (vm.join v v₀) m (vm.join v' v₀) m' hR hP

/-- Every `VProp` is stable under `extRely`. -/
theorem relyStable_extRely {V : Type} {vm : ClockViewModel V}
    {M : Type} {pcm : ResPCM M} (P : VProp vm pcm) :
    RelyStable (extRely vm pcm) P :=
  fun v m v' m' hR hP => P.upClosed v v' m m' hR.1 hR.2 hP

/-- `extRely` is the largest rely with that property: a rely under which
every `VProp` is stable is included in `extRely`. -/
theorem relSub_extRely_of_all_stable {V : Type} {vm : ClockViewModel V}
    {M : Type} {pcm : ResPCM M} {R : VRel V M}
    (h : ∀ P : VProp vm pcm, RelyStable R P) : RelSub R (extRely vm pcm) :=
  fun v m v' m' hR =>
    h (vAnd (vSeen vm pcm v) (vOwns vm pcm m)) v m v' m' hR
      ⟨vm.le_refl v, ResSub.refl pcm m⟩

/-- Every `VProp` is stable under `viewRely`. -/
theorem relyStable_viewRely {V : Type} {vm : ClockViewModel V}
    {M : Type} {pcm : ResPCM M} (P : VProp vm pcm) :
    RelyStable (viewRely vm M) P :=
  (relyStable_extRely P).mono_rely (viewRely_sub_extRely vm pcm)

/-- `extRely` splits over resource composition. -/
theorem extRely_splits {V : Type} (vm : ClockViewModel V)
    {M : Type} (pcm : ResPCM M) : RelySplits pcm (extRely vm pcm) := by
  intro v m₁ m₂ m v' m' hop hR
  let ⟨f, hf⟩ := hR.2
  let ⟨m₂f, hop₂f, hTot⟩ := pcm.assoc_forward hop hf
  exact ⟨m₁, m₂f, hTot, ⟨hR.1, ResSub.refl pcm m₁⟩, ⟨hR.1, ⟨f, hop₂f⟩⟩⟩

/-- `viewRely` splits over resource composition. -/
theorem viewRely_splits {V : Type} (vm : ClockViewModel V)
    {M : Type} (pcm : ResPCM M) : RelySplits pcm (viewRely vm M) := by
  intro v m₁ m₂ m v' m' hop hR
  refine ⟨m₁, m₂, ?_, ⟨hR.1, rfl⟩, ⟨hR.1, rfl⟩⟩
  rw [hR.2]
  exact hop

/-- Frame-preserving updates survive re-indexing to views joined with `v₀`. -/
theorem VFramePreserving.weakenView {V : Type} {vm : ClockViewModel V}
    {M : Type} {pcm : ResPCM M} {P Q : VProp vm pcm} (v₀ : V)
    (h : VFramePreserving pcm P Q) :
    VFramePreserving pcm (vJoin v₀ P) (vJoin v₀ Q) :=
  fun v m₁ mf mComb hP hop => h (vm.join v v₀) m₁ mf mComb hP hop

/-- Guarantee-bounded atomic step: from any `P`-state and any compatible
frame `mf`, there is a `Q`-state compatible with the same frame, and the local
transition lies in the guarantee `G`. -/
@[expose] def GuaranteeStep {V : Type} {vm : ClockViewModel V}
    {M : Type} (pcm : ResPCM M) (G : VRel V M) (P Q : VProp vm pcm) : Prop :=
  ∀ (v : V) (m₁ mf mComb : M),
    P.holds v m₁ → pcm.op m₁ mf = some mComb →
    ∃ m₁' mComb' : M,
      pcm.op m₁' mf = some mComb' ∧ Q.holds v m₁' ∧ G v m₁ v m₁'

/-- A guarantee step is in particular a frame-preserving update. -/
theorem GuaranteeStep.toFramePreserving {V : Type} {vm : ClockViewModel V}
    {M : Type} {pcm : ResPCM M} {G : VRel V M} {P Q : VProp vm pcm}
    (h : GuaranteeStep pcm G P Q) : VFramePreserving pcm P Q := by
  intro v m₁ mf mComb hP hop
  let ⟨m₁', mComb', hop', hQ, _⟩ := h v m₁ mf mComb hP hop
  exact ⟨m₁', mComb', hop', hQ⟩

/-- Every frame-preserving update is a guarantee step for `stepRel P Q`. -/
theorem GuaranteeStep.of_framePreserving {V : Type} {vm : ClockViewModel V}
    {M : Type} {pcm : ResPCM M} {P Q : VProp vm pcm}
    (h : VFramePreserving pcm P Q) : GuaranteeStep pcm (stepRel P Q) P Q := by
  intro v m₁ mf mComb hP hop
  let ⟨m₁', mComb', hop', hQ⟩ := h v m₁ mf mComb hP hop
  exact ⟨m₁', mComb', hop', hQ, ⟨rfl, hP, hQ⟩⟩

/-- A guarantee step may be weakened to any larger guarantee. -/
theorem GuaranteeStep.mono_guar {V : Type} {vm : ClockViewModel V}
    {M : Type} {pcm : ResPCM M} {G G' : VRel V M} {P Q : VProp vm pcm}
    (hSub : RelSub G G') (h : GuaranteeStep pcm G P Q) :
    GuaranteeStep pcm G' P Q := by
  intro v m₁ mf mComb hP hop
  let ⟨m₁', mComb', hop', hQ, hG⟩ := h v m₁ mf mComb hP hop
  exact ⟨m₁', mComb', hop', hQ, hSub v m₁ v m₁' hG⟩

/-- Consequence: strengthen the precondition and weaken the postcondition. -/
theorem GuaranteeStep.conseq {V : Type} {vm : ClockViewModel V}
    {M : Type} {pcm : ResPCM M} {G : VRel V M} {P P' Q Q' : VProp vm pcm}
    (hPre : VEntails P' P) (hPost : VEntails Q Q')
    (h : GuaranteeStep pcm G P Q) : GuaranteeStep pcm G P' Q' := by
  intro v m₁ mf mComb hP hop
  let ⟨m₁', mComb', hop', hQ, hG⟩ := h v m₁ mf mComb (hPre v m₁ hP) hop
  exact ⟨m₁', mComb', hop', hPost v m₁' hQ, hG⟩

/-- Sequential composition of guarantee steps. -/
theorem GuaranteeStep.trans {V : Type} {vm : ClockViewModel V}
    {M : Type} {pcm : ResPCM M} {G₁ G₂ : VRel V M} {P Q R : VProp vm pcm}
    (h₁ : GuaranteeStep pcm G₁ P Q) (h₂ : GuaranteeStep pcm G₂ Q R) :
    GuaranteeStep pcm (relComp G₁ G₂) P R := by
  intro v m₁ mf mComb hP hop
  let ⟨m₂, mComb₂, hop₂, hQ, hG₁⟩ := h₁ v m₁ mf mComb hP hop
  let ⟨m₃, mComb₃, hop₃, hR, hG₂⟩ := h₂ v m₂ mf mComb₂ hQ hop₂
  exact ⟨m₃, mComb₃, hop₃, hR, ⟨v, m₂, hG₁, hG₂⟩⟩

/-- Frame rule for guarantee steps: the frame `F` is carried unchanged and
the guarantee acts on the non-frame component only. -/
theorem GuaranteeStep.frame {V : Type} {vm : ClockViewModel V}
    {M : Type} {pcm : ResPCM M} {G : VRel V M} {P Q : VProp vm pcm}
    (F : VProp vm pcm) (h : GuaranteeStep pcm G P Q) :
    GuaranteeStep pcm (frameRel pcm G) (vSep P F) (vSep Q F) := by
  intro v _ mf mTotal hConj hopTotal
  let ⟨m₁, mF, hopPF, hP, hFProp⟩ := hConj
  let ⟨mFF, hopFF, hop1FF⟩ := pcm.assoc_forward hopPF hopTotal
  let ⟨m₁', mTotal', hop1'FF, hQ, hG⟩ := h v m₁ mFF mTotal hP hop1FF
  let ⟨mQF, hopQF, hopQF_f⟩ := pcm.assoc_backward hopFF hop1'FF
  exact ⟨mQF, mTotal', hopQF_f, ⟨m₁', mF, hopQF, hQ, hFProp⟩,
    ⟨m₁, m₁', mF, hopPF, hopQF, hG⟩⟩

/-- View weakening for guarantee steps. -/
theorem GuaranteeStep.weakenView {V : Type} {vm : ClockViewModel V}
    {M : Type} {pcm : ResPCM M} {G : VRel V M} {P Q : VProp vm pcm}
    (v₀ : V) (h : GuaranteeStep pcm G P Q) :
    GuaranteeStep pcm (viewShiftRel vm v₀ G) (vJoin v₀ P) (vJoin v₀ Q) :=
  fun v m₁ mf mComb hP hop => h (vm.join v v₀) m₁ mf mComb hP hop

/-! ## 2. Logically-Atomic Open-World `ConcurrentFnContract` -/

/-- Net `MustRelease` obligations a function creates (`acquired`) and
discharges (`released`). -/
structure ObligationDelta where
  acquired : Nat
  released : Nat

namespace ObligationDelta

/-- Neither creates nor discharges an obligation. -/
@[expose] def zero : ObligationDelta := ⟨0, 0⟩

/-- Creates one obligation (a guard is returned to the caller). -/
@[expose] def acquire : ObligationDelta := ⟨1, 0⟩

/-- Discharges one obligation (a guard is dropped). -/
@[expose] def release : ObligationDelta := ⟨0, 1⟩

/-- Componentwise sum (sequential composition). -/
@[expose] def add (a b : ObligationDelta) : ObligationDelta :=
  ⟨a.acquired + b.acquired, a.released + b.released⟩

/-- Every created obligation is discharged. -/
@[expose] def Balanced (d : ObligationDelta) : Prop :=
  d.acquired = d.released

theorem zero_balanced : zero.Balanced := rfl

theorem acquire_release_balanced : (acquire.add release).Balanced := rfl

theorem acquire_not_balanced : ¬ acquire.Balanced :=
  fun h => Nat.succ_ne_zero 0 h

theorem acquire_zero_not_balanced : ¬ (acquire.add zero).Balanced :=
  fun h => Nat.succ_ne_zero 0 h

end ObligationDelta

/-- Logically-atomic open-world contract for a concurrent function: pre- and
postcondition, the rely the function tolerates from its environment, the
guarantee it promises to its environment, and its `MustRelease` obligation
count (`ObligationDelta.zero` when the function handles no guard). -/
structure ConcurrentFnContract {V : Type} (vm : ClockViewModel V)
    {M : Type} (pcm : ResPCM M) : Type where
  pre : VProp vm pcm
  post : VProp vm pcm
  rely : VRel V M
  guar : VRel V M
  obl : ObligationDelta := ObligationDelta.zero

namespace ConcurrentFnContract

/-- Semantic validity: both assertions are stable under the rely, and the
commit is one guarantee-bounded frame-preserving step that works for every
frame the rest of the program may own. -/
structure Valid {V : Type} {vm : ClockViewModel V}
    {M : Type} {pcm : ResPCM M} (c : ConcurrentFnContract vm pcm) : Prop where
  pre_stable : RelyStable c.rely c.pre
  post_stable : RelyStable c.rely c.post
  step : GuaranteeStep pcm c.guar c.pre c.post

/-- A valid contract yields a frame-preserving update from `pre` to `post`. -/
theorem Valid.framePreserving {V : Type} {vm : ClockViewModel V}
    {M : Type} {pcm : ResPCM M} {c : ConcurrentFnContract vm pcm}
    (h : c.Valid) : VFramePreserving pcm c.pre c.post :=
  h.step.toFramePreserving

/-- Contract of a single frame-preserving update under the open-world rely
`extRely`. -/
@[expose] def ofFramePreserving {V : Type} {vm : ClockViewModel V}
    {M : Type} {pcm : ResPCM M} (P Q : VProp vm pcm)
    (obl : ObligationDelta) : ConcurrentFnContract vm pcm where
  pre := P
  post := Q
  rely := extRely vm pcm
  guar := stepRel P Q
  obl := obl

theorem ofFramePreserving_valid {V : Type} {vm : ClockViewModel V}
    {M : Type} {pcm : ResPCM M} {P Q : VProp vm pcm}
    (obl : ObligationDelta) (hFP : VFramePreserving pcm P Q) :
    (ofFramePreserving P Q obl).Valid where
  pre_stable := relyStable_extRely P
  post_stable := relyStable_extRely Q
  step := GuaranteeStep.of_framePreserving hFP

/-- Sequential composition `c₁ ; c₂`: tolerates only interference both
components tolerate, and guarantees the composition of their steps. -/
@[expose] def seq {V : Type} {vm : ClockViewModel V}
    {M : Type} {pcm : ResPCM M} (c₁ c₂ : ConcurrentFnContract vm pcm) :
    ConcurrentFnContract vm pcm where
  pre := c₁.pre
  post := c₂.post
  rely := relInter c₁.rely c₂.rely
  guar := relComp c₁.guar c₂.guar
  obl := c₁.obl.add c₂.obl

/-- Sequential composition rule. -/
theorem Valid.seq {V : Type} {vm : ClockViewModel V}
    {M : Type} {pcm : ResPCM M} {c₁ c₂ : ConcurrentFnContract vm pcm}
    (h₁ : c₁.Valid) (h₂ : c₂.Valid) (hMid : VEntails c₁.post c₂.pre) :
    (c₁.seq c₂).Valid where
  pre_stable :=
    RelyStable.mono_rely (relInter_sub_left c₁.rely c₂.rely) h₁.pre_stable
  post_stable :=
    RelyStable.mono_rely (relInter_sub_right c₁.rely c₂.rely) h₂.post_stable
  step :=
    GuaranteeStep.trans h₁.step
      (GuaranteeStep.conseq hMid (VEntails.refl c₂.post) h₂.step)

/-- Frame `F` onto both the pre- and the postcondition. -/
@[expose] def frame {V : Type} {vm : ClockViewModel V}
    {M : Type} {pcm : ResPCM M} (c : ConcurrentFnContract vm pcm)
    (F : VProp vm pcm) : ConcurrentFnContract vm pcm where
  pre := vSep c.pre F
  post := vSep c.post F
  rely := c.rely
  guar := frameRel pcm c.guar
  obl := c.obl

/-- Frame rule: `F` must itself be stable under the rely, and the rely must
split over resource composition. -/
theorem Valid.frame {V : Type} {vm : ClockViewModel V}
    {M : Type} {pcm : ResPCM M} {c : ConcurrentFnContract vm pcm}
    {F : VProp vm pcm} (h : c.Valid)
    (hSplit : RelySplits pcm c.rely) (hF : RelyStable c.rely F) :
    (c.frame F).Valid where
  pre_stable := RelyStable.sep hSplit h.pre_stable hF
  post_stable := RelyStable.sep hSplit h.post_stable hF
  step := GuaranteeStep.frame F h.step

/-- Re-index the whole contract to views joined with `v₀`. -/
@[expose] def weakenView {V : Type} {vm : ClockViewModel V}
    {M : Type} {pcm : ResPCM M} (c : ConcurrentFnContract vm pcm)
    (v₀ : V) : ConcurrentFnContract vm pcm where
  pre := vJoin v₀ c.pre
  post := vJoin v₀ c.post
  rely := viewShiftRel vm v₀ c.rely
  guar := viewShiftRel vm v₀ c.guar
  obl := c.obl

/-- View-weakening rule: a valid contract stays valid when the caller has
additionally observed `v₀`. -/
theorem Valid.weakenView {V : Type} {vm : ClockViewModel V}
    {M : Type} {pcm : ResPCM M} {c : ConcurrentFnContract vm pcm}
    (h : c.Valid) (v₀ : V) : (c.weakenView v₀).Valid where
  pre_stable := RelyStable.weakenView v₀ h.pre_stable
  post_stable := RelyStable.weakenView v₀ h.post_stable
  step := GuaranteeStep.weakenView v₀ h.step

/-- The original precondition implies the view-weakened one. -/
theorem weakenView_pre_intro {V : Type} {vm : ClockViewModel V}
    {M : Type} {pcm : ResPCM M} (c : ConcurrentFnContract vm pcm) (v₀ : V) :
    VEntails c.pre (c.weakenView v₀).pre :=
  fun v m h => c.pre.upClosed v (vm.join v v₀) m m
    (vm.le_join_left v v₀) (ResSub.refl pcm m) h

/-- A caller that has observed `v₀` recovers the original postcondition from
the view-weakened one. -/
theorem weakenView_post_elim {V : Type} {vm : ClockViewModel V}
    {M : Type} {pcm : ResPCM M} (c : ConcurrentFnContract vm pcm) (v₀ : V) :
    VEntails (vAnd (vSeen vm pcm v₀) (c.weakenView v₀).post) c.post :=
  vJoin_elim_of_vSeen v₀ c.post

/-- Replace the pre- and postcondition, keeping rely, guarantee, and
obligation count. -/
@[expose] def conseq {V : Type} {vm : ClockViewModel V}
    {M : Type} {pcm : ResPCM M} (c : ConcurrentFnContract vm pcm)
    (P' Q' : VProp vm pcm) : ConcurrentFnContract vm pcm where
  pre := P'
  post := Q'
  rely := c.rely
  guar := c.guar
  obl := c.obl

/-- Consequence rule. -/
theorem Valid.conseq {V : Type} {vm : ClockViewModel V}
    {M : Type} {pcm : ResPCM M} {c : ConcurrentFnContract vm pcm}
    {P' Q' : VProp vm pcm} (h : c.Valid)
    (hPre : VEntails P' c.pre) (hPost : VEntails c.post Q')
    (hP' : RelyStable c.rely P') (hQ' : RelyStable c.rely Q') :
    (c.conseq P' Q').Valid where
  pre_stable := hP'
  post_stable := hQ'
  step := GuaranteeStep.conseq hPre hPost h.step

/-- Replace the rely and the guarantee, keeping the assertions and the
obligation count. -/
@[expose] def withRelyGuar {V : Type} {vm : ClockViewModel V}
    {M : Type} {pcm : ResPCM M} (c : ConcurrentFnContract vm pcm)
    (R G : VRel V M) : ConcurrentFnContract vm pcm where
  pre := c.pre
  post := c.post
  rely := R
  guar := G
  obl := c.obl

/-- Rely-guarantee weakening: a valid contract stays valid when it assumes
less interference (a smaller rely) and promises less (a larger guarantee). -/
theorem Valid.withRelyGuar {V : Type} {vm : ClockViewModel V}
    {M : Type} {pcm : ResPCM M} {c : ConcurrentFnContract vm pcm}
    {R G : VRel V M} (h : c.Valid)
    (hR : RelSub R c.rely) (hG : RelSub c.guar G) :
    (c.withRelyGuar R G).Valid where
  pre_stable := RelyStable.mono_rely hR h.pre_stable
  post_stable := RelyStable.mono_rely hR h.post_stable
  step := GuaranteeStep.mono_guar hG h.step

theorem seq_obl {V : Type} {vm : ClockViewModel V}
    {M : Type} {pcm : ResPCM M} (c₁ c₂ : ConcurrentFnContract vm pcm) :
    (c₁.seq c₂).obl = c₁.obl.add c₂.obl := rfl

theorem frame_obl {V : Type} {vm : ClockViewModel V}
    {M : Type} {pcm : ResPCM M} (c : ConcurrentFnContract vm pcm)
    (F : VProp vm pcm) : (c.frame F).obl = c.obl := rfl

theorem weakenView_obl {V : Type} {vm : ClockViewModel V}
    {M : Type} {pcm : ResPCM M} (c : ConcurrentFnContract vm pcm) (v₀ : V) :
    (c.weakenView v₀).obl = c.obl := rfl

end ConcurrentFnContract

/-! ## 3. RAII Guard Contract Templates -/

/-- Ownership of two fragments whose composition is undefined is
contradictory. -/
theorem vOwns_sep_incompatible {V : Type} {vm : ClockViewModel V}
    {M : Type} {pcm : ResPCM M} {a b : M} (hNone : pcm.op a b = none)
    (v : V) (m : M) :
    ¬ (vSep (vOwns vm pcm a) (vOwns vm pcm b)).holds v m := by
  intro h
  let ⟨m₁, m₂, hop, ⟨f₁, hf₁⟩, ⟨f₂, hf₂⟩⟩ := h
  let ⟨f₁₂, hop₁₂, hopS1⟩ := pcm.assoc_forward hf₁ hop
  rw [pcm.op_comm] at hop₁₂
  let ⟨f₂', _, hopS2⟩ := pcm.assoc_forward hf₂ hop₁₂
  let ⟨x, hx, _⟩ := pcm.assoc_backward hopS2 hopS1
  rw [hNone] at hx
  nomatch hx

/-- Ownership of `a` and of `b` combines into ownership of `a • b`. -/
theorem vOwns_sep_combine {V : Type} {vm : ClockViewModel V}
    {M : Type} {pcm : ResPCM M} {a b ab : M} (hab : pcm.op a b = some ab) :
    VEntails (vSep (vOwns vm pcm a) (vOwns vm pcm b)) (vOwns vm pcm ab) := by
  intro v m h
  let ⟨m₁, m₂, hop, ⟨f₁, hf₁⟩, ⟨f₂, hf₂⟩⟩ := h
  let ⟨f₁₂, hop₁₂, hopS1⟩ := pcm.assoc_forward hf₁ hop
  rw [pcm.op_comm] at hop₁₂
  let ⟨f₂', _, hopS2⟩ := pcm.assoc_forward hf₂ hop₁₂
  let ⟨x, hx, hxm⟩ := pcm.assoc_backward hopS2 hopS1
  rw [hab] at hx
  injection hx with hEq
  rw [← hEq] at hxm
  exact ⟨f₂', hxm⟩

/-- Ownership of `a • b` splits into ownership of `a` and of `b`. -/
theorem vOwns_sep_split {V : Type} {vm : ClockViewModel V}
    {M : Type} {pcm : ResPCM M} {a b ab : M} (hab : pcm.op a b = some ab) :
    VEntails (vOwns vm pcm ab) (vSep (vOwns vm pcm a) (vOwns vm pcm b)) := by
  intro v m h
  let ⟨f, hf⟩ := h
  let ⟨bf, hbf, hTot⟩ := pcm.assoc_forward hab hf
  exact ⟨a, bf, hTot, ResSub.refl pcm a, ⟨f, hbf⟩⟩

/-! ### 3.1 `MutexGuard`: exclusive acquire / release + `MustRelease` -/

/-- `Mutex::lock`: `LockFree id` becomes the guard's `MustRelease id level`
obligation. -/
@[expose] noncomputable def mutexLockContract {V : Type}
    (vm : ClockViewModel V) (id level : Nat) :
    ConcurrentFnContract vm guardPCM :=
  ConcurrentFnContract.ofFramePreserving
    (lockFree vm id) (mustRelease vm id level) ObligationDelta.acquire

/-- `Drop for MutexGuard`: discharges `MustRelease id level` back to
`LockFree id`. -/
@[expose] noncomputable def mutexGuardDropContract {V : Type}
    (vm : ClockViewModel V) (id level : Nat) :
    ConcurrentFnContract vm guardPCM :=
  ConcurrentFnContract.ofFramePreserving
    (mustRelease vm id level) (lockFree vm id) ObligationDelta.release

/-- `mem::forget(guard)`: the guard value is consumed without running `Drop`,
so the obligation is neither discharged nor transferred. -/
@[expose] noncomputable def mutexGuardForgetContract {V : Type}
    (vm : ClockViewModel V) (id level : Nat) :
    ConcurrentFnContract vm guardPCM :=
  ConcurrentFnContract.ofFramePreserving
    (mustRelease vm id level) (mustRelease vm id level) ObligationDelta.zero

theorem mutexLockContract_valid {V : Type} (vm : ClockViewModel V)
    (id level : Nat) : (mutexLockContract vm id level).Valid :=
  ConcurrentFnContract.ofFramePreserving_valid ObligationDelta.acquire
    (guard_acquire_fp vm id level)

theorem mutexGuardDropContract_valid {V : Type} (vm : ClockViewModel V)
    (id level : Nat) : (mutexGuardDropContract vm id level).Valid :=
  ConcurrentFnContract.ofFramePreserving_valid ObligationDelta.release
    (guard_release_fp vm id level)

theorem mutexGuardForgetContract_valid {V : Type} (vm : ClockViewModel V)
    (id level : Nat) : (mutexGuardForgetContract vm id level).Valid :=
  ConcurrentFnContract.ofFramePreserving_valid ObligationDelta.zero
    (VFramePreserving.of_entails (VEntails.refl (mustRelease vm id level)))

/-- RAII scope `{ let g = m.lock(); }`: lock then drop is a valid contract
from `LockFree id` back to `LockFree id`. -/
theorem mutexGuard_scope_valid {V : Type} (vm : ClockViewModel V)
    (id level : Nat) :
    ((mutexLockContract vm id level).seq
      (mutexGuardDropContract vm id level)).Valid :=
  (mutexLockContract_valid vm id level).seq
    (mutexGuardDropContract_valid vm id level) (fun _ _ h => h)

/-- The RAII scope discharges every obligation it creates. -/
theorem mutexGuard_scope_balanced {V : Type} (vm : ClockViewModel V)
    (id level : Nat) :
    ((mutexLockContract vm id level).seq
      (mutexGuardDropContract vm id level)).obl.Balanced := rfl

/-- The RAII scope hands the lock back: its postcondition re-enables
`Mutex::lock`. -/
theorem mutexGuard_scope_relock {V : Type} (vm : ClockViewModel V)
    (id level level' : Nat) :
    VEntails
      ((mutexLockContract vm id level).seq
        (mutexGuardDropContract vm id level)).post
      (mutexLockContract vm id level').pre :=
  fun _ _ h => h

/-- The RAII scope frames any assertion `F`: restating the scope under the
open-world rely `extRely` makes the frame rule applicable, so whatever else
the caller owns is carried unchanged across lock and drop. -/
theorem mutexGuard_scope_frame_valid {V : Type} (vm : ClockViewModel V)
    (id level : Nat) (F : VProp vm guardPCM) :
    ((((mutexLockContract vm id level).seq
        (mutexGuardDropContract vm id level)).withRelyGuar
          (extRely vm guardPCM)
          ((mutexLockContract vm id level).seq
            (mutexGuardDropContract vm id level)).guar).frame F).Valid :=
  ((mutexGuard_scope_valid vm id level).withRelyGuar
      (relInter_self (extRely vm guardPCM)) (RelSub.refl _)).frame
    (extRely_splits vm guardPCM) (relyStable_extRely F)

/-- Non-vacuity of the clean exit: the released lock's own slot satisfies
both the RAII scope's postcondition and `GuardCleanAt`. -/
theorem mutexGuard_scope_clean_witness {V : Type} (vm : ClockViewModel V)
    (id level : Nat) (v : V) :
    ∃ m : Anneal.PTree.PTree GuardSlot,
      ((mutexLockContract vm id level).seq
        (mutexGuardDropContract vm id level)).post.holds v m ∧
      GuardCleanAt m id := by
  refine ⟨Anneal.PTree.PTree.singleton (guardKey id) GuardSlot.unlocked,
    ResSub.refl guardPCM _, ?_⟩
  intro lvl hGet
  have hSame :
      (Anneal.PTree.PTree.singleton (guardKey id) GuardSlot.unlocked).get
          (guardKey id) =
        some GuardSlot.unlocked :=
    Anneal.PTree.ptree_get_set_same Anneal.PTree.PTree.empty (guardKey id)
      GuardSlot.unlocked
  rw [hSame] at hGet
  injection hGet with hEq
  nomatch hEq

/-- Critical section entry: framing the lock message's invariant
`vAt msgRel Inv` across `Mutex::lock` and weakening the view by `msgRel` (the
acquire read) hands the caller the guard obligation together with `Inv` at the
joined view. -/
theorem mutexGuard_lock_transfers_inv {V : Type} {vm : ClockViewModel V}
    (id level : Nat) (msgRel : V) (Inv : VProp vm guardPCM)
    (v : V) (m : Anneal.PTree.PTree GuardSlot)
    (hPost : (((mutexLockContract vm id level).frame
      (vAt msgRel Inv)).weakenView msgRel).post.holds v m) :
    (vSep (mustRelease vm id level) Inv).holds (vm.join v msgRel) m := by
  let ⟨m₁, m₂, hop, hGuard, hInv⟩ := hPost
  exact ⟨m₁, m₂, hop, hGuard, mutex_acquire_transfer v msgRel Inv m₂ hInv⟩

/-- The framed, view-weakened lock contract of
`mutexGuard_lock_transfers_inv` is valid for every invariant `Inv`. -/
theorem mutexGuard_lock_inv_valid {V : Type} (vm : ClockViewModel V)
    (id level : Nat) (msgRel : V) (Inv : VProp vm guardPCM) :
    (((mutexLockContract vm id level).frame
      (vAt msgRel Inv)).weakenView msgRel).Valid :=
  ((mutexLockContract_valid vm id level).frame
    (extRely_splits vm guardPCM)
    (relyStable_extRely (vAt msgRel Inv))).weakenView msgRel

/-- **`mem::forget(guard)` does not discharge `MustRelease`.** After
`let g = m.lock(); mem::forget(g);` the obligation is still owned, so no
reachable resource satisfies `GuardCleanAt`. -/
theorem mutexGuard_forget_not_clean {V : Type} {vm : ClockViewModel V}
    (id level : Nat) (v : V) (m : Anneal.PTree.PTree GuardSlot)
    (hPost : ((mutexLockContract vm id level).seq
      (mutexGuardForgetContract vm id level)).post.holds v m) :
    ¬ GuardCleanAt m id :=
  mustRelease_refutes_clean_exit (vm := vm) (level := level) (v := v) hPost

/-- After `mem::forget(guard)`, `AllGuardsReleased` is refuted as well. -/
theorem mutexGuard_forget_not_allReleased {V : Type} {vm : ClockViewModel V}
    (id level : Nat) (v : V) (m : Anneal.PTree.PTree GuardSlot)
    (hPost : ((mutexLockContract vm id level).seq
      (mutexGuardForgetContract vm id level)).post.holds v m) :
    ¬ AllGuardsReleased m :=
  fun hAll => mutexGuard_forget_not_clean id level v m hPost (hAll id)

/-- The lock-then-forget contract is valid, so the leak is a property of the
contract itself and not of an unsatisfiable precondition. -/
theorem mutexGuard_forget_valid {V : Type} (vm : ClockViewModel V)
    (id level : Nat) :
    ((mutexLockContract vm id level).seq
      (mutexGuardForgetContract vm id level)).Valid :=
  (mutexLockContract_valid vm id level).seq
    (mutexGuardForgetContract_valid vm id level) (fun _ _ h => h)

/-- Lock-then-forget leaves one obligation undischarged. -/
theorem mutexGuard_forget_unbalanced {V : Type} (vm : ClockViewModel V)
    (id level : Nat) :
    ¬ ((mutexLockContract vm id level).seq
      (mutexGuardForgetContract vm id level)).obl.Balanced :=
  ObligationDelta.acquire_zero_not_balanced

/-- After `mem::forget(guard)` the mutex can never be locked again: the
leaked obligation is incompatible with `LockFree id`. -/
theorem mutexGuard_forget_blocks_relock {V : Type} (vm : ClockViewModel V)
    (id level : Nat) (v : V) (m : Anneal.PTree.PTree GuardSlot) :
    ¬ (vSep ((mutexLockContract vm id level).seq
        (mutexGuardForgetContract vm id level)).post
      (lockFree vm id)).holds v m :=
  mustRelease_blocks_reacquire vm id level v m

/-- Any contract whose postcondition still owns a `MustRelease` obligation
cannot exit clean, whatever its body does. -/
theorem contract_leaking_mustRelease_not_clean {V : Type}
    {vm : ClockViewModel V} (c : ConcurrentFnContract vm guardPCM)
    (id level : Nat) (hLeak : VEntails c.post (mustRelease vm id level))
    (v : V) (m : Anneal.PTree.PTree GuardSlot) (hPost : c.post.holds v m) :
    ¬ GuardCleanAt m id :=
  mustRelease_refutes_clean_exit (hLeak v m hPost)

/-! ### 3.2 `RwLockReadGuard` / `RwLockWriteGuard`: shared readers vs
exclusive writer -/

private theorem arc_auth_retrack {e t t' : Nat} {hf hComb : ArcFrag}
    (hop : arcPCM.op (.auth e t) hf = some hComb) :
    ∃ hComb' : ArcFrag, arcPCM.op (.auth e t') hf = some hComb' := by
  cases hf with
  | frag k =>
    dsimp only [arcPCM, arcFragOp] at hop
    dsimp only [arcPCM, arcFragOp]
    cases hB : Nat.ble k e with
    | true => exact ⟨.auth (e - k) (t' + k), rfl⟩
    | false =>
      rw [hB] at hop
      nomatch hop
  | auth _ _ => nomatch hop

/-- The authoritative count may re-track its locally held shares: the frame
only constrains the `extra` capacity it can still claim. -/
theorem arc_auth_retrack_fp {V : Type} (vm : ClockViewModel V)
    (e t t' : Nat) :
    VFramePreserving arcPCM (arcAuth vm e t) (arcAuth vm e t') := by
  intro _ _ mf mComb hOwns hop1
  let ⟨fa, hfa⟩ := hOwns
  let ⟨hfAll, hopFa, hopAAll⟩ := arcPCM.assoc_forward hfa hop1
  let ⟨mComb', hopBAll⟩ := arc_auth_retrack (t' := t') hopAAll
  let ⟨m₁', hopBfa, hopB_f⟩ := arcPCM.assoc_backward hopFa hopBAll
  exact ⟨m₁', mComb', hopB_f, ⟨fa, hopBfa⟩⟩

/-- A read guard is one share of the lock's reader count. -/
@[expose] def rwReadGuard {V : Type} (vm : ClockViewModel V) :
    VProp vm arcPCM :=
  arcShare vm 1

/-- A write guard is the authoritative reader count at zero with no share
outstanding. -/
@[expose] def rwWriteGuard {V : Type} (vm : ClockViewModel V) :
    VProp vm arcPCM :=
  arcAuth vm 0 0

/-- `RwLock::read`: registers one more reader on the count. -/
@[expose] def rwLockReadContract {V : Type} (vm : ClockViewModel V)
    (e t : Nat) : ConcurrentFnContract vm arcPCM :=
  ConcurrentFnContract.ofFramePreserving
    (arcAuth vm e t) (arcAuth vm e (t + 1)) ObligationDelta.acquire

/-- `Drop for RwLockReadGuard`: deregisters one reader. -/
@[expose] def rwLockReadGuardDropContract {V : Type} (vm : ClockViewModel V)
    (e t : Nat) : ConcurrentFnContract vm arcPCM :=
  ConcurrentFnContract.ofFramePreserving
    (arcAuth vm e (t + 1)) (arcAuth vm e t) ObligationDelta.release

theorem rwLockReadContract_valid {V : Type} (vm : ClockViewModel V)
    (e t : Nat) : (rwLockReadContract vm e t).Valid :=
  ConcurrentFnContract.ofFramePreserving_valid ObligationDelta.acquire
    (arc_auth_retrack_fp vm e t (t + 1))

theorem rwLockReadGuardDropContract_valid {V : Type} (vm : ClockViewModel V)
    (e t : Nat) : (rwLockReadGuardDropContract vm e t).Valid :=
  ConcurrentFnContract.ofFramePreserving_valid ObligationDelta.release
    (arc_auth_retrack_fp vm e (t + 1) t)

/-- Read-guard RAII scope: read then drop restores the reader count and is
balanced. -/
theorem rwLockReadGuard_scope_valid {V : Type} (vm : ClockViewModel V)
    (e t : Nat) :
    ((rwLockReadContract vm e t).seq
      (rwLockReadGuardDropContract vm e t)).Valid :=
  (rwLockReadContract_valid vm e t).seq
    (rwLockReadGuardDropContract_valid vm e t) (fun _ _ h => h)

theorem rwLockReadGuard_scope_balanced {V : Type} (vm : ClockViewModel V)
    (e t : Nat) :
    ((rwLockReadContract vm e t).seq
      (rwLockReadGuardDropContract vm e t)).obl.Balanced := rfl

/-- A registered reader can be split off the count as a `rwReadGuard`. -/
theorem rwLock_readGuard_split {V : Type} (vm : ClockViewModel V)
    (e t : Nat) :
    VEntails (arcAuth vm e (t + 1))
      (vSep (arcAuth vm (e + 1) t) (rwReadGuard vm)) :=
  vOwns_sep_split (pcm := arcPCM) (a := .auth (e + 1) t) (b := .frag 1) rfl

/-- A `rwReadGuard` can be rejoined with the count. -/
theorem rwLock_readGuard_join {V : Type} (vm : ClockViewModel V)
    (e t : Nat) :
    VEntails (vSep (arcAuth vm (e + 1) t) (rwReadGuard vm))
      (arcAuth vm e (t + 1)) :=
  vOwns_sep_combine (pcm := arcPCM) (a := .auth (e + 1) t) (b := .frag 1) rfl

/-- Read guards are shared: two of them coexist. -/
theorem rwLock_readers_coexist {V : Type} (vm : ClockViewModel V) (v : V) :
    (vSep (rwReadGuard vm) (rwReadGuard vm)).holds v (.frag 2) :=
  ⟨.frag 1, .frag 1, rfl, ResSub.refl arcPCM _, ResSub.refl arcPCM _⟩

/-- A write guard excludes every read guard. -/
theorem rwLock_writer_excludes_reader {V : Type} (vm : ClockViewModel V)
    (v : V) (m : ArcFrag) :
    ¬ (vSep (rwWriteGuard vm) (rwReadGuard vm)).holds v m :=
  vOwns_sep_incompatible (pcm := arcPCM) (a := .auth 0 0) (b := .frag 1)
    rfl v m

/-- A write guard excludes every other write guard. -/
theorem rwLock_writer_excludes_writer {V : Type} (vm : ClockViewModel V)
    (v : V) (m : ArcFrag) :
    ¬ (vSep (rwWriteGuard vm) (rwWriteGuard vm)).holds v m :=
  vOwns_sep_incompatible (pcm := arcPCM) (a := .auth 0 0) (b := .auth 0 0)
    rfl v m

/-- `RwLock::write`: an exclusive acquisition carrying a `MustRelease`
obligation, exactly as for `Mutex::lock`. -/
@[expose] noncomputable def rwLockWriteContract {V : Type}
    (vm : ClockViewModel V) (id level : Nat) :
    ConcurrentFnContract vm guardPCM :=
  mutexLockContract vm id level

/-- `Drop for RwLockWriteGuard`. -/
@[expose] noncomputable def rwLockWriteGuardDropContract {V : Type}
    (vm : ClockViewModel V) (id level : Nat) :
    ConcurrentFnContract vm guardPCM :=
  mutexGuardDropContract vm id level

/-- Write-guard RAII scope: write then drop is valid. -/
theorem rwLockWriteGuard_scope_valid {V : Type} (vm : ClockViewModel V)
    (id level : Nat) :
    ((rwLockWriteContract vm id level).seq
      (rwLockWriteGuardDropContract vm id level)).Valid :=
  mutexGuard_scope_valid vm id level

/-- Two live write guards on the same lock are contradictory. -/
theorem rwLockWriteGuard_exclusive {V : Type} (vm : ClockViewModel V)
    (id l₁ l₂ : Nat) (v : V) (m : Anneal.PTree.PTree GuardSlot) :
    ¬ (vSep (rwLockWriteContract vm id l₁).post
      (rwLockWriteContract vm id l₂).post).holds v m :=
  mustRelease_non_duplicable vm id l₁ l₂ v m

/-! ### 3.3 `OnceLock`: monotone `uninit → init` sticky protocol -/

/-- Winning the initialization race: `uninit ⇝ running`. -/
@[expose] def onceLockClaimContract {V : Type} (vm : ClockViewModel V) :
    ConcurrentFnContract vm oncePCM :=
  ConcurrentFnContract.ofFramePreserving
    (onceUninit vm) (onceRunning vm) ObligationDelta.zero

/-- Publishing the value: `running ⇝ □ complete val`. -/
@[expose] def onceLockInitContract {V : Type} (vm : ClockViewModel V)
    (val : Nat) : ConcurrentFnContract vm oncePCM :=
  ConcurrentFnContract.ofFramePreserving
    (onceRunning vm) (vBox (onceComplete vm val)) ObligationDelta.zero

/-- `OnceLock::get` on an initialized cell: the reader keeps a copy of the
`complete val` witness. -/
@[expose] def onceLockGetContract {V : Type} (vm : ClockViewModel V)
    (val : Nat) : ConcurrentFnContract vm oncePCM :=
  ConcurrentFnContract.ofFramePreserving
    (onceComplete vm val)
    (vSep (onceComplete vm val) (onceComplete vm val)) ObligationDelta.zero

theorem onceLockClaimContract_valid {V : Type} (vm : ClockViewModel V) :
    (onceLockClaimContract vm).Valid :=
  ConcurrentFnContract.ofFramePreserving_valid ObligationDelta.zero
    (once_claim_running_fp vm)

theorem onceLockInitContract_valid {V : Type} (vm : ClockViewModel V)
    (val : Nat) : (onceLockInitContract vm val).Valid :=
  ConcurrentFnContract.ofFramePreserving_valid ObligationDelta.zero
    (once_freeze_complete_fp vm val)

theorem onceLockGetContract_valid {V : Type} (vm : ClockViewModel V)
    (val : Nat) : (onceLockGetContract vm val).Valid :=
  ConcurrentFnContract.ofFramePreserving_valid ObligationDelta.zero
    (VFramePreserving.of_entails (onceComplete_dup vm val))

/-- `OnceLock::get_or_init` on the winning thread: claim then publish. -/
theorem onceLock_getOrInit_valid {V : Type} (vm : ClockViewModel V)
    (val : Nat) :
    ((onceLockClaimContract vm).seq (onceLockInitContract vm val)).Valid :=
  (onceLockClaimContract_valid vm).seq
    (onceLockInitContract_valid vm val) (fun _ _ h => h)

/-- The initialized state is sticky: it can be duplicated freely. -/
theorem onceLock_init_sticky {V : Type} (vm : ClockViewModel V) (val : Nat) :
    VEntails (onceLockInitContract vm val).post
      (vSep (onceLockInitContract vm val).post
        (onceLockInitContract vm val).post) :=
  vBox_dup (onceComplete vm val)

/-- The initialized state enables `OnceLock::get`. -/
theorem onceLock_init_enables_get {V : Type} (vm : ClockViewModel V)
    (val : Nat) :
    VEntails (onceLockInitContract vm val).post
      (onceLockGetContract vm val).pre :=
  vBox_elim (onceComplete vm val)

/-- Monotonicity: an initialized cell is never observed uninitialized. -/
theorem onceLock_complete_excludes_uninit {V : Type} (vm : ClockViewModel V)
    (val : Nat) (v : V) (m : OnceFrag) :
    ¬ (vSep (onceComplete vm val) (onceUninit vm)).holds v m :=
  vOwns_sep_incompatible (pcm := oncePCM) (a := .complete val) (b := .uninit)
    rfl v m

/-- Monotonicity: an initialized cell has no initializer still running. -/
theorem onceLock_complete_excludes_running {V : Type} (vm : ClockViewModel V)
    (val : Nat) (v : V) (m : OnceFrag) :
    ¬ (vSep (onceComplete vm val) (onceRunning vm)).holds v m :=
  vOwns_sep_incompatible (pcm := oncePCM) (a := .complete val) (b := .running)
    rfl v m

/-- At most one thread wins the initialization race. -/
theorem onceLock_single_initializer {V : Type} (vm : ClockViewModel V)
    (v : V) (m : OnceFrag) :
    ¬ (vSep (onceRunning vm) (onceRunning vm)).holds v m :=
  vOwns_sep_incompatible (pcm := oncePCM) (a := .running) (b := .running)
    rfl v m

/-! ### 3.4 `Arc`: shared refcount + release-to-acquire drop fence -/

/-- `Arc::clone`: the count gains one strong reference. -/
@[expose] def arcCloneContract {V : Type} (vm : ClockViewModel V)
    (e t : Nat) : ConcurrentFnContract vm arcPCM :=
  ConcurrentFnContract.ofFramePreserving
    (arcAuth vm e t) (arcAuth vm e (t + 1)) ObligationDelta.zero

/-- `Drop for Arc` (`fetch_sub(1, Release)`): the count loses one strong
reference. -/
@[expose] def arcDropContract {V : Type} (vm : ClockViewModel V)
    (e t : Nat) : ConcurrentFnContract vm arcPCM :=
  ConcurrentFnContract.ofFramePreserving
    (arcAuth vm e (t + 1)) (arcAuth vm e t) ObligationDelta.zero

theorem arcCloneContract_valid {V : Type} (vm : ClockViewModel V)
    (e t : Nat) : (arcCloneContract vm e t).Valid :=
  ConcurrentFnContract.ofFramePreserving_valid ObligationDelta.zero
    (arc_auth_retrack_fp vm e t (t + 1))

theorem arcDropContract_valid {V : Type} (vm : ClockViewModel V)
    (e t : Nat) : (arcDropContract vm e t).Valid :=
  ConcurrentFnContract.ofFramePreserving_valid ObligationDelta.zero
    (arc_auth_retrack_fp vm e (t + 1) t)

/-- Clone then drop restores the count. -/
theorem arc_clone_drop_valid {V : Type} (vm : ClockViewModel V)
    (e t : Nat) :
    ((arcCloneContract vm e t).seq (arcDropContract vm e t)).Valid :=
  (arcCloneContract_valid vm e t).seq
    (arcDropContract_valid vm e t) (fun _ _ h => h)

/-- A strong reference handed to another thread is one share split off the
count. -/
theorem arc_share_split {V : Type} (vm : ClockViewModel V) (e t : Nat) :
    VEntails (arcCloneContract vm e t).post
      (vSep (arcAuth vm (e + 1) t) (arcShare vm 1)) :=
  vOwns_sep_split (pcm := arcPCM) (a := .auth (e + 1) t) (b := .frag 1) rfl

/-- The acquire fence of the last drop is view weakening by the thread's
pending acquire view: the view-weakened postcondition at `st.cur` is the
zero-count authority at the post-fence view. -/
theorem arc_last_drop_weakenView_fence {V : Type} {vm : ClockViewModel V}
    (st : ThreadFenceState V) (m : ArcFrag)
    (hPost : ((arcDropContract vm 0 0).weakenView st.acq).post.holds
      st.cur m) :
    (arcAuth vm 0 0).holds (st.applyAcqFence vm).cur m :=
  hPost

/-- Last `Arc::drop`: with the zero-count postcondition and the payload
pending behind the release chain, `fence(Acquire)` recovers the payload at
the post-fence view, and no other strong reference can exist in any frame. -/
theorem arc_last_drop_fence {V : Type} {vm : ClockViewModel V}
    (st : ThreadFenceState V) (DataOwned : VProp vm arcPCM) (m : ArcFrag)
    (hPost : (arcDropContract vm 0 0).post.holds st.cur m)
    (hPending : (fslAcqMod st.acq DataOwned).holds st.cur m) :
    DataOwned.holds (st.applyAcqFence vm).cur m ∧
    ¬ ∃ m' : ArcFrag, arcPCM.op m (.frag 1) = some m' :=
  ⟨(arc_last_drop_fence_acquire st DataOwned m hPost hPending).2,
    arc_zero_count_no_outstanding_shares hPost⟩

end Anneal.WeakMem

end
