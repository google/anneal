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
public import Anneal.Core.ResPCM
public import Anneal.WeakMem.ViewModel

public section

namespace Anneal.WeakMem

open Anneal.Core

/-!
# Model-Parametric View-Indexed Separation Assertions (`Anneal.WeakMem.VProp`)

Zero-TCB Pass-1-portable (`0` `Trusted.*` imports, `0` `sorry`, `0` banned
tactics, `0` `._unsafe_rec`) separation assertions parameterized over an
arbitrary `ClockViewModel V` and non-cancellative `ResPCM M`:

- `VProp vm pcm : Type 0` (step-index-free, upward-closed under `vm.le` and
  `ResSub pcm`).
- Core connectives: `vEmp`, `vPure`, `vOwns`, `vSeen`, `vAnd`, `vOr`, `vSep`,
  `vWand`, `vBox` (`□ P`), `vAt` (`AtView`), `vJoin` (`JoinView`), and
  `vAcqPending` (`△`).
- Frame-preserving resource transitions `VFramePreserving` and full algebra
  theorems (`vSep` AC+unit, `vWand` adjunction, `vBox` duplication/absorption,
  `vAt`/`vJoin`/`vAcqPending` view-shift laws).
-/

/-- Step-index-free `Type 0` view-and-resource assertion over `(V, M)`,
upward-closed under `vm.le` and `ResSub pcm`. -/
structure VProp {V : Type} (vm : ClockViewModel V)
    {M : Type} (pcm : ResPCM M) : Type where
  holds : V → M → Prop
  upClosed : ∀ (v₁ v₂ : V) (m₁ m₂ : M),
    vm.le v₁ v₂ → ResSub pcm m₁ m₂ → holds v₁ m₁ → holds v₂ m₂

/-- Pointwise entailment `P ⊢ Q` over `(V, M)`. -/
@[expose] def VEntails {V : Type} {vm : ClockViewModel V}
    {M : Type} {pcm : ResPCM M} (P Q : VProp vm pcm) : Prop :=
  ∀ (v : V) (m : M), P.holds v m → Q.holds v m

/-- Pointwise logical equivalence `P ↔ Q` over `(V, M)` (`0` `funext`). -/
@[expose] def VEquiv {V : Type} {vm : ClockViewModel V}
    {M : Type} {pcm : ResPCM M} (P Q : VProp vm pcm) : Prop :=
  ∀ (v : V) (m : M), P.holds v m ↔ Q.holds v m

theorem VEntails.refl {V : Type} {vm : ClockViewModel V}
    {M : Type} {pcm : ResPCM M} (P : VProp vm pcm) : VEntails P P :=
  fun _ _ h => h

theorem VEntails.trans {V : Type} {vm : ClockViewModel V}
    {M : Type} {pcm : ResPCM M} {P Q R : VProp vm pcm}
    (h₁ : VEntails P Q) (h₂ : VEntails Q R) : VEntails P R :=
  fun v m h => h₂ v m (h₁ v m h)

theorem VEntails.of_equiv_left {V : Type} {vm : ClockViewModel V}
    {M : Type} {pcm : ResPCM M} {P Q : VProp vm pcm}
    (h : VEquiv P Q) : VEntails P Q :=
  fun v m hp => (h v m).mp hp

theorem VEntails.of_equiv_right {V : Type} {vm : ClockViewModel V}
    {M : Type} {pcm : ResPCM M} {P Q : VProp vm pcm}
    (h : VEquiv P Q) : VEntails Q P :=
  fun v m hq => (h v m).mpr hq

/-- Trivial view-and-resource unit holding on every `(v, m)`. -/
@[expose] def vEmp {V : Type} (vm : ClockViewModel V)
    {M : Type} (pcm : ResPCM M) : VProp vm pcm where
  holds _ _ := True
  upClosed _ _ _ _ _ _ h := h

/-- Pure proposition lifted into `VProp vm pcm`. -/
@[expose] def vPure {V : Type} (vm : ClockViewModel V)
    {M : Type} (pcm : ResPCM M) (P : Prop) : VProp vm pcm where
  holds _ _ := P
  upClosed _ _ _ _ _ _ h := h

/-- Resource ownership assertion `ResSub pcm a m`. -/
@[expose] def vOwns {V : Type} (vm : ClockViewModel V)
    {M : Type} (pcm : ResPCM M) (a : M) : VProp vm pcm where
  holds _ m := ResSub pcm a m
  upClosed _ _ _ _ _ hm h := ResSub.trans h hm

/-- View-ownership assertion witnessing `vm.le reqV v`. -/
@[expose] def vSeen {V : Type} (vm : ClockViewModel V)
    {M : Type} (pcm : ResPCM M) (reqV : V) : VProp vm pcm where
  holds v _ := vm.le reqV v
  upClosed _ _ _ _ hv _ h := vm.le_trans h hv

/-- Pointwise conjunction `P ∧ Q`. -/
@[expose] def vAnd {V : Type} {vm : ClockViewModel V}
    {M : Type} {pcm : ResPCM M} (P Q : VProp vm pcm) : VProp vm pcm where
  holds v m := P.holds v m ∧ Q.holds v m
  upClosed v₁ v₂ m₁ m₂ hv hm h :=
    ⟨P.upClosed v₁ v₂ m₁ m₂ hv hm h.1, Q.upClosed v₁ v₂ m₁ m₂ hv hm h.2⟩

/-- Pointwise disjunction `P ∨ Q`. -/
@[expose] def vOr {V : Type} {vm : ClockViewModel V}
    {M : Type} {pcm : ResPCM M} (P Q : VProp vm pcm) : VProp vm pcm where
  holds v m := P.holds v m ∨ Q.holds v m
  upClosed v₁ v₂ m₁ m₂ hv hm h :=
    match h with
    | Or.inl hp => Or.inl (P.upClosed v₁ v₂ m₁ m₂ hv hm hp)
    | Or.inr hq => Or.inr (Q.upClosed v₁ v₂ m₁ m₂ hv hm hq)

/-- Existential quantifier over `α : Type` in `VProp`. -/
@[expose] def vExists {V : Type} {vm : ClockViewModel V}
    {M : Type} {pcm : ResPCM M} {α : Type}
    (P : α → VProp vm pcm) : VProp vm pcm where
  holds v m := ∃ x : α, (P x).holds v m
  upClosed v₁ v₂ m₁ m₂ hv hm h :=
    let ⟨x, hx⟩ := h
    ⟨x, (P x).upClosed v₁ v₂ m₁ m₂ hv hm hx⟩

/-- Separating conjunction `P ∗ Q` over `(VProp vm pcm)`. -/
@[expose] def vSep {V : Type} {vm : ClockViewModel V}
    {M : Type} {pcm : ResPCM M} (P Q : VProp vm pcm) : VProp vm pcm where
  holds v m := ∃ m₁ m₂ : M, pcm.op m₁ m₂ = some m ∧ P.holds v m₁ ∧ Q.holds v m₂
  upClosed v₁ v₂ m₁ m₂ hv hm hSep := by
    let ⟨a, b, hop, ha, hb⟩ := hSep
    let ⟨f, hf⟩ := hm
    let ⟨bf, hbf, hTotal⟩ := pcm.assoc_forward hop hf
    exact ⟨a, bf, hTotal,
      P.upClosed v₁ v₂ a a hv (ResSub.refl pcm a) ha,
      Q.upClosed v₁ v₂ b bf hv ⟨f, hbf⟩ hb⟩

/-- Separating implication (magic wand) `P −∗ Q` over `(VProp vm pcm)`. -/
@[expose] def vWand {V : Type} {vm : ClockViewModel V}
    {M : Type} {pcm : ResPCM M} (P Q : VProp vm pcm) : VProp vm pcm where
  holds v m := ∀ (v' : V) (m' mComb : M),
    vm.le v v' → pcm.op m m' = some mComb → P.holds v' m' → Q.holds v' mComb
  upClosed _v₁ _v₂ _m₁ _m₂ hv hm hW v' m' mComb hv' hop hP := by
    let ⟨f, hf⟩ := hm
    let ⟨fm', hfm', hTotal⟩ := pcm.assoc_forward hf hop
    exact hW v' fm' mComb (vm.le_trans hv hv') hTotal
      (P.upClosed v' v' m' fm' (vm.le_refl v')
        (by rw [pcm.op_comm] at hfm'; exact ⟨f, hfm'⟩) hP)

/-- Persistent modality `□ P` (`vBox P`): holds at `(v, m)` iff `m`'s core `cm`
satisfies `P.holds v cm`. -/
@[expose] def vBox {V : Type} {vm : ClockViewModel V}
    {M : Type} {pcm : ResPCM M} (P : VProp vm pcm) : VProp vm pcm where
  holds v m := ∃ cm : M, pcm.core m = some cm ∧ P.holds v cm
  upClosed v₁ v₂ m₁ m₂ hv hm hBox := by
    let ⟨cm₁, hCore₁, hP₁⟩ := hBox
    let ⟨cm₂, hCore₂, hSub⟩ := pcm.core_mono_sub hm hCore₁
    exact ⟨cm₂, hCore₂, P.upClosed v₁ v₂ cm₁ cm₂ hv hSub hP₁⟩

/-- Persistent predicate `P ⊢ □ P`. -/
@[expose] def VPersistent {V : Type} {vm : ClockViewModel V}
    {M : Type} {pcm : ResPCM M} (P : VProp vm pcm) : Prop :=
  VEntails P (vBox P)

/-- View-anchored assertion `vAt v₀ P`: `P` holds at the witnessed view `v₀`. -/
@[expose] def vAt {V : Type} {vm : ClockViewModel V}
    {M : Type} {pcm : ResPCM M} (v₀ : V) (P : VProp vm pcm) : VProp vm pcm where
  holds _ m := P.holds v₀ m
  upClosed _ _ m₁ m₂ _ hm h :=
    P.upClosed v₀ v₀ m₁ m₂ (vm.le_refl v₀) hm h

/-- View-joined assertion `vJoin v₀ P`: `P` holds at `vm.join v v₀`. -/
@[expose] def vJoin {V : Type} {vm : ClockViewModel V}
    {M : Type} {pcm : ResPCM M} (v₀ : V) (P : VProp vm pcm) : VProp vm pcm where
  holds v m := P.holds (vm.join v v₀) m
  upClosed v₁ v₂ m₁ m₂ hv hm h :=
    P.upClosed (vm.join v₁ v₀) (vm.join v₂ v₀) m₁ m₂
      (vm.join_mono_left hv v₀) hm h

/-- Acquire-pending assertion `vAcqPending reqV P` (`△_{reqV} P`): `P` holds
at every future thread view `v' ≥ v` dominating `reqV`. -/
@[expose] def vAcqPending {V : Type} {vm : ClockViewModel V}
    {M : Type} {pcm : ResPCM M} (reqV : V) (P : VProp vm pcm) : VProp vm pcm where
  holds v m := ∀ v' : V, vm.le v v' → vm.le reqV v' → P.holds v' m
  upClosed _v₁ _v₂ m₁ m₂ hv hm h v' hv2 hReq :=
    P.upClosed v' v' m₁ m₂ (vm.le_refl v') hm (h v' (vm.le_trans hv hv2) hReq)

/-! ## Core Separation & Persistence Laws -/

theorem vSep_comm {V : Type} {vm : ClockViewModel V}
    {M : Type} {pcm : ResPCM M} (P Q : VProp vm pcm) :
    VEquiv (vSep P Q) (vSep Q P) := by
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

theorem vSep_assoc {V : Type} {vm : ClockViewModel V}
    {M : Type} {pcm : ResPCM M} (P Q R : VProp vm pcm) :
    VEquiv (vSep (vSep P Q) R) (vSep P (vSep Q R)) := by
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

theorem vSep_emp_left {V : Type} {vm : ClockViewModel V}
    {M : Type} {pcm : ResPCM M} (P : VProp vm pcm) :
    VEquiv (vSep (vEmp vm pcm) P) P := by
  intro v m
  constructor
  · intro h
    let ⟨a, b, hop, _, hb⟩ := h
    exact P.upClosed v v b m (vm.le_refl v) (by rw [pcm.op_comm] at hop; exact ⟨a, hop⟩) hb
  · intro hp
    exact ⟨pcm.unit, m, pcm.unit_left m, True.intro, hp⟩

theorem vSep_emp_right {V : Type} {vm : ClockViewModel V}
    {M : Type} {pcm : ResPCM M} (P : VProp vm pcm) :
    VEquiv (vSep P (vEmp vm pcm)) P := by
  intro v m
  exact (vSep_comm P (vEmp vm pcm) v m).trans (vSep_emp_left P v m)

theorem vSep_mono {V : Type} {vm : ClockViewModel V}
    {M : Type} {pcm : ResPCM M} {P₁ P₂ Q₁ Q₂ : VProp vm pcm}
    (hP : VEntails P₁ P₂) (hQ : VEntails Q₁ Q₂) :
    VEntails (vSep P₁ Q₁) (vSep P₂ Q₂) := by
  intro v _ h
  let ⟨a, b, hop, ha, hb⟩ := h
  exact ⟨a, b, hop, hP v a ha, hQ v b hb⟩

theorem vWand_adj {V : Type} {vm : ClockViewModel V}
    {M : Type} {pcm : ResPCM M} (P Q R : VProp vm pcm) :
    VEntails (vSep P Q) R ↔ VEntails P (vWand Q R) := by
  constructor
  · intro hL v m hP v' m' mComb hv hop hQ
    exact hL v' mComb ⟨m, m', hop, P.upClosed v v' m m hv (ResSub.refl pcm m) hP, hQ⟩
  · intro hR v mComb hPQ
    let ⟨m₁, m₂, hop, hP, hQ⟩ := hPQ
    exact hR v m₁ hP v m₂ mComb (vm.le_refl v) hop hQ

theorem vWand_elim {V : Type} {vm : ClockViewModel V}
    {M : Type} {pcm : ResPCM M} (P Q : VProp vm pcm) :
    VEntails (vSep (vWand P Q) P) Q :=
  (vWand_adj (vWand P Q) P Q).mpr (VEntails.refl _)

theorem vBox_mono {V : Type} {vm : ClockViewModel V}
    {M : Type} {pcm : ResPCM M} {P Q : VProp vm pcm}
    (h : VEntails P Q) : VEntails (vBox P) (vBox Q) := by
  intro v _ hBox
  let ⟨cm, hCore, hP⟩ := hBox
  exact ⟨cm, hCore, h v cm hP⟩

theorem vBox_and_sep {V : Type} {vm : ClockViewModel V}
    {M : Type} {pcm : ResPCM M} (P Q : VProp vm pcm) :
    VEntails (vAnd (vBox P) Q) (vSep (vBox P) Q) := by
  intro v m hPQ
  let ⟨cm, hCore, hP⟩ := hPQ.1
  exact ⟨cm, m, pcm.core_self m cm hCore,
    ⟨cm, pcm.core_idemp m cm hCore, hP⟩, hPQ.2⟩

theorem vBox_dup {V : Type} {vm : ClockViewModel V}
    {M : Type} {pcm : ResPCM M} (P : VProp vm pcm) :
    VEntails (vBox P) (vSep (vBox P) (vBox P)) := by
  intro v m hBox
  exact vBox_and_sep P (vBox P) v m ⟨hBox, hBox⟩

theorem vBox_idemp {V : Type} {vm : ClockViewModel V}
    {M : Type} {pcm : ResPCM M} (P : VProp vm pcm) :
    VEquiv (vBox (vBox P)) (vBox P) := by
  intro v m
  constructor
  · intro hBB
    let ⟨cm, hCore, ⟨cch, hCoreCh, hP⟩⟩ := hBB
    have hId := pcm.core_idemp m cm hCore
    rw [hCoreCh] at hId
    injection hId with hEq
    rw [hEq] at hP
    exact ⟨cm, hCore, hP⟩
  · intro hB
    let ⟨cm, hCore, hP⟩ := hB
    exact ⟨cm, hCore, ⟨cm, pcm.core_idemp m cm hCore, hP⟩⟩

theorem vBox_elim {V : Type} {vm : ClockViewModel V}
    {M : Type} {pcm : ResPCM M} (P : VProp vm pcm) :
    VEntails (vBox P) P := by
  intro v m hBox
  let ⟨cm, hCore, hP⟩ := hBox
  exact P.upClosed v v cm m (vm.le_refl v) (pcm.resSub_of_core hCore) hP

theorem vOwns_persistent_of_core {V : Type} {vm : ClockViewModel V}
    {M : Type} {pcm : ResPCM M} {a : M} (hCore : pcm.core a = some a) :
    VPersistent (vOwns vm pcm a) := by
  intro _ _ hOwns
  let ⟨cb, hCoreB, hSub⟩ := pcm.core_mono_sub hOwns hCore
  exact ⟨cb, hCoreB, hSub⟩

theorem vOwns_dup_of_core {V : Type} {vm : ClockViewModel V}
    {M : Type} {pcm : ResPCM M} {a : M} (hCore : pcm.core a = some a) :
    VEntails (vOwns vm pcm a) (vSep (vOwns vm pcm a) (vOwns vm pcm a)) := by
  intro v m hOwns
  have hDup := vBox_dup (vOwns vm pcm a) v m
    (vOwns_persistent_of_core hCore v m hOwns)
  exact vSep_mono (vBox_elim (vOwns vm pcm a)) (vBox_elim (vOwns vm pcm a)) v m hDup

/-! ## View-Modality & SeenView Laws -/

theorem vSeen_bot {V : Type} (vm : ClockViewModel V)
    {M : Type} (pcm : ResPCM M) :
    VEntails (vEmp vm pcm) (vSeen vm pcm vm.bot) :=
  fun v _ _ => vm.bot_le v

theorem vSeen_mono {V : Type} {vm : ClockViewModel V}
    {M : Type} {pcm : ResPCM M} {v₁ v₂ : V} (h : vm.le v₁ v₂) :
    VEntails (vSeen vm pcm v₂) (vSeen vm pcm v₁) :=
  fun _ _ hv => vm.le_trans h hv

theorem vSeen_join {V : Type} {vm : ClockViewModel V}
    {M : Type} {pcm : ResPCM M} (v₁ v₂ : V) :
    VEquiv (vAnd (vSeen vm pcm v₁) (vSeen vm pcm v₂))
      (vSeen vm pcm (vm.join v₁ v₂)) := by
  intro _ _
  constructor
  · intro h
    exact vm.join_lub h.1 h.2
  · intro h
    exact ⟨vm.le_trans (vm.le_join_left v₁ v₂) h,
           vm.le_trans (vm.le_join_right v₁ v₂) h⟩

theorem vSeen_persistent {V : Type} (vm : ClockViewModel V)
    {M : Type} (pcm : ResPCM M) (reqV : V) :
    VPersistent (vSeen vm pcm reqV) := by
  intro _ m hSeen
  let ⟨cm, hCore, _⟩ := pcm.core_mono_sub ⟨m, pcm.unit_left m⟩ pcm.core_unit
  exact ⟨cm, hCore, hSeen⟩

theorem vAt_entails_vJoin {V : Type} {vm : ClockViewModel V}
    {M : Type} {pcm : ResPCM M} (v₀ : V) (P : VProp vm pcm) :
    VEntails (vAt v₀ P) (vJoin v₀ P) := by
  intro v m hAt
  exact P.upClosed v₀ (vm.join v v₀) m m
    (vm.le_join_right v v₀) (ResSub.refl pcm m) hAt

theorem vAt_entails_vAcqPending {V : Type} {vm : ClockViewModel V}
    {M : Type} {pcm : ResPCM M} (v₀ : V) (P : VProp vm pcm) :
    VEntails (vAt v₀ P) (vAcqPending v₀ P) := by
  intro _ m hAt v' _ hSeen
  exact P.upClosed v₀ v' m m hSeen (ResSub.refl pcm m) hAt

theorem vJoin_vAcqPending_entails_vJoin {V : Type} {vm : ClockViewModel V}
    {M : Type} {pcm : ResPCM M} (v₀ : V) (P : VProp vm pcm) :
    VEntails (vJoin v₀ (vAcqPending v₀ P)) (vJoin v₀ P) := by
  intro v m hJoin
  exact hJoin (vm.join v v₀) (vm.le_refl _) (vm.le_join_right v v₀)

theorem vAcqPending_elim_of_vSeen {V : Type} {vm : ClockViewModel V}
    {M : Type} {pcm : ResPCM M} (v₀ : V) (P : VProp vm pcm) :
    VEntails (vAnd (vSeen vm pcm v₀) (vAcqPending v₀ P)) P := by
  intro v m hAnd
  exact hAnd.2 v (vm.le_refl v) hAnd.1

theorem vJoin_elim_of_vSeen {V : Type} {vm : ClockViewModel V}
    {M : Type} {pcm : ResPCM M} (v₀ : V) (P : VProp vm pcm) :
    VEntails (vAnd (vSeen vm pcm v₀) (vJoin v₀ P)) P := by
  intro v m hAnd
  have hLe : vm.le (vm.join v v₀) v := vm.join_lub (vm.le_refl v) hAnd.1
  exact P.upClosed (vm.join v v₀) v m m hLe (ResSub.refl pcm m) hAnd.2

theorem vJoin_sep {V : Type} {vm : ClockViewModel V}
    {M : Type} {pcm : ResPCM M} (v₀ : V) (P Q : VProp vm pcm) :
    VEquiv (vJoin v₀ (vSep P Q)) (vSep (vJoin v₀ P) (vJoin v₀ Q)) :=
  fun _ _ => Iff.rfl

theorem vJoin_box {V : Type} {vm : ClockViewModel V}
    {M : Type} {pcm : ResPCM M} (v₀ : V) (P : VProp vm pcm) :
    VEquiv (vJoin v₀ (vBox P)) (vBox (vJoin v₀ P)) :=
  fun _ _ => Iff.rfl

theorem vJoin_comm {V : Type} {vm : ClockViewModel V}
    {M : Type} {pcm : ResPCM M} (v₁ v₂ : V) (P : VProp vm pcm) :
    VEquiv (vJoin v₁ (vJoin v₂ P)) (vJoin v₂ (vJoin v₁ P)) := by
  intro v m
  have h12 : vm.le (vm.join (vm.join v v₁) v₂) (vm.join (vm.join v v₂) v₁) :=
    vm.join_lub
      (vm.join_lub
        (vm.le_trans (vm.le_join_left v v₂) (vm.le_join_left _ v₁))
        (vm.le_join_right _ v₁))
      (vm.le_trans (vm.le_join_right v v₂) (vm.le_join_left _ v₁))
  have h21 : vm.le (vm.join (vm.join v v₂) v₁) (vm.join (vm.join v v₁) v₂) :=
    vm.join_lub
      (vm.join_lub
        (vm.le_trans (vm.le_join_left v v₁) (vm.le_join_left _ v₂))
        (vm.le_join_right _ v₂))
      (vm.le_trans (vm.le_join_right v v₁) (vm.le_join_left _ v₂))
  constructor
  · intro h
    exact P.upClosed _ _ m m h12 (ResSub.refl pcm m) h
  · intro h
    exact P.upClosed _ _ m m h21 (ResSub.refl pcm m) h

theorem vJoin_idem {V : Type} {vm : ClockViewModel V}
    {M : Type} {pcm : ResPCM M} (v₀ : V) (P : VProp vm pcm) :
    VEquiv (vJoin v₀ (vJoin v₀ P)) (vJoin v₀ P) := by
  intro v m
  have hFwd : vm.le (vm.join (vm.join v v₀) v₀) (vm.join v v₀) :=
    vm.join_lub (vm.le_refl _) (vm.le_join_right v v₀)
  have hBwd : vm.le (vm.join v v₀) (vm.join (vm.join v v₀) v₀) :=
    vm.le_join_left _ v₀
  constructor
  · intro h
    exact P.upClosed _ _ m m hFwd (ResSub.refl pcm m) h
  · intro h
    exact P.upClosed _ _ m m hBwd (ResSub.refl pcm m) h

/-- Frame-preserving update in `VProp vm pcm` at view `v`. -/
@[expose] def VFramePreserving {V : Type} {vm : ClockViewModel V}
    {M : Type} (pcm : ResPCM M) (P Q : VProp vm pcm) : Prop :=
  ∀ (v : V) (m₁ mf mComb : M),
    P.holds v m₁ → pcm.op m₁ mf = some mComb →
    ∃ m₁' mComb' : M, pcm.op m₁' mf = some mComb' ∧ Q.holds v m₁'

theorem VFramePreserving.of_entails {V : Type} {vm : ClockViewModel V}
    {M : Type} {pcm : ResPCM M} {P Q : VProp vm pcm} (h : VEntails P Q) :
    VFramePreserving pcm P Q :=
  fun v m₁ _ mComb hP hop => ⟨m₁, mComb, hop, h v m₁ hP⟩

theorem VFramePreserving.trans {V : Type} {vm : ClockViewModel V}
    {M : Type} {pcm : ResPCM M} {P Q R : VProp vm pcm}
    (h12 : VFramePreserving pcm P Q) (h23 : VFramePreserving pcm Q R) :
    VFramePreserving pcm P R := by
  intro v m₁ mf mComb hP hop
  let ⟨m₂, mComb2, hop2, hQ⟩ := h12 v m₁ mf mComb hP hop
  exact h23 v m₂ mf mComb2 hQ hop2

theorem VFramePreserving.frame {V : Type} {vm : ClockViewModel V}
    {M : Type} {pcm : ResPCM M} {P Q : VProp vm pcm} (F : VProp vm pcm)
    (hFP : VFramePreserving pcm P Q) :
    VFramePreserving pcm (vSep P F) (vSep Q F) := by
  intro v _ mf mTotal hConj hopTotal
  let ⟨m₁, mF, hopPF, hP, hFProp⟩ := hConj
  let ⟨mFF, hopFF, hop1FF⟩ := pcm.assoc_forward hopPF hopTotal
  let ⟨m₁', mTotal', hop1'FF, hQ⟩ := hFP v m₁ mFF mTotal hP hop1FF
  let ⟨mQF, hopQF, hopQF_f⟩ := pcm.assoc_backward hopFF hop1'FF
  exact ⟨mQF, mTotal', hopQF_f, ⟨m₁', mF, hopQF, hQ, hFProp⟩⟩

end Anneal.WeakMem

end
