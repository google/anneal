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
public import Anneal.Core.ResPCM
public import Anneal.WeakMem.ViewModel
public import Anneal.WeakMem.VProp
public import Anneal.WeakMem.FenceModalities

public section

namespace Anneal.WeakMem

open Anneal.Core

/-!
# Model-Parametric Synchronization Protocols (`Anneal.WeakMem.Protocols`)

Zero-TCB Pass-1-portable (`0` `Trusted.*` imports, `0` `sorry`, `0` banned
tactics, `0` `._unsafe_rec`) verification protocols parameterized over an
arbitrary `ClockViewModel V` and `ResPCM M`:

1. **`NaCellView V` & `naOwnedAtView`:** Non-atomic cell ownership predicate
   upward-closed under `vm.le`, proving race-free `naRead` and `naWrite`
   updates across arbitrary `ClockViewModel V`.
2. **`MutexProtocol`:** Parametric lock invariant transfer across `Release`
   unlock (`mutex_release_publish`), `Acquire` lock (`mutex_acquire_transfer`),
   and spurious `futex_wait` preservation (`mutex_spurious_wake_preserves`).
3. **`OncePCM` (`OnceFrag`):** Non-cancellative 3-state `Once` algebra
   (`.uninit → .running → □ .complete val`) with `VFramePreserving` freezing
   and persistent reader duplication (`once_complete_dup`).
4. **`ArcPCM` (`ArcFrag`):** Non-cancellative refcount algebra (`auth n` +
   `shares k`) coupled with `fslAcqMod` (`△`) for `fetch_sub(Release)` +
   `fence(Acquire)` multi-decrementor ownership recovery.
-/

/-! ## 1. Model-Parametric Non-Atomic Cell Ownership (`NaCellView`) -/

/-- Abstract per-location non-atomic access clock record parameterized over
`ClockViewModel V`. -/
structure NaCellView (V : Type) where
  val : Nat
  wrView : V
  rdView : V

/-- Non-atomic cell ownership at `(v, m)`: asserts thread/view `v` dominates
both the last non-atomic write (`wrView ≤ v`) and all prior non-atomic reads
(`rdView ≤ v`), and the current value satisfies `P`. -/
@[expose] def naOwnedAtView {V : Type} (vm : ClockViewModel V)
    {M : Type} (pcm : ResPCM M) (cell : NaCellView V)
    (P : Nat → Prop) : VProp vm pcm where
  holds v _ := vm.le cell.wrView v ∧ vm.le cell.rdView v ∧ P cell.val
  upClosed _ _ _ _ hv _ h :=
    ⟨vm.le_trans h.1 hv, vm.le_trans h.2.1 hv, h.2.2⟩

theorem naOwned_read_safe {V : Type} {vm : ClockViewModel V}
    {M : Type} {pcm : ResPCM M} {cell : NaCellView V} {P : Nat → Prop}
    {v : V} {m : M}
    (hOwn : (naOwnedAtView vm pcm cell P).holds v m) :
    vm.le cell.wrView v ∧ P cell.val ∧
    (naOwnedAtView vm pcm { cell with rdView := vm.join cell.rdView v } P).holds v m :=
  ⟨hOwn.1, hOwn.2.2,
    ⟨hOwn.1, vm.join_lub hOwn.2.1 (vm.le_refl v), hOwn.2.2⟩⟩

theorem naOwned_write_update {V : Type} {vm : ClockViewModel V}
    {M : Type} {pcm : ResPCM M} {cell : NaCellView V}
    {P Q : Nat → Prop} {v : V} {m : M} (newVal : Nat)
    (hOwn : (naOwnedAtView vm pcm cell P).holds v m)
    (hQ : Q newVal) :
    vm.le cell.wrView v ∧ vm.le cell.rdView v ∧
    (naOwnedAtView vm pcm
      { val := newVal, wrView := v, rdView := vm.bot } Q).holds v m :=
  ⟨hOwn.1, hOwn.2.1, ⟨vm.le_refl v, vm.bot_le v, hQ⟩⟩

/-! ## 2. Model-Parametric `Mutex` Release / Acquire / Spurious Protocol -/

/-- Mutex invariant transfer upon `Release` unlock: writing critical-section
state to establish `Inv` at `st.cur` publishes `vAt (st.storePubView true) Inv`
on the outgoing lock message. -/
theorem mutex_release_publish {V : Type} {vm : ClockViewModel V}
    {M : Type} {pcm : ResPCM M} (st : ThreadFenceState V)
    (Inv : VProp vm pcm) (m : M) (hInv : Inv.holds st.cur m) :
    (vAt (st.storePubView true) Inv).holds st.cur m :=
  hInv

/-- Mutex invariant acquisition upon `Acquire` (`swap(2, Acquire)` or matched
`futex_wait` wake): joining `msgRel` into `cur` transfers `vAt msgRel Inv` to
`Inv` at the acquirer's updated view `cur' = vm.join cur msgRel`. -/
theorem mutex_acquire_transfer {V : Type} {vm : ClockViewModel V}
    {M : Type} {pcm : ResPCM M} (cur msgRel : V)
    (Inv : VProp vm pcm) (m : M)
    (hMsg : (vAt msgRel Inv).holds cur m) :
    Inv.holds (vm.join cur msgRel) m :=
  Inv.upClosed msgRel (vm.join cur msgRel) m m
    (vm.le_join_right cur msgRel) (ResSub.refl pcm m) hMsg

/-- Spurious `futex_wait` wakeups leave `cur` unchanged (`v' = cur`) and keep
any pending release-message invariant `vAt msgRel Inv` safely wrapped in
`vAcqPending msgRel Inv` rather than spuriously claiming `Inv` at `cur`. -/
theorem mutex_spurious_wake_preserves {V : Type} {vm : ClockViewModel V}
    {M : Type} {pcm : ResPCM M} (cur msgRel : V)
    (Inv : VProp vm pcm) (m : M)
    (hMsg : (vAt msgRel Inv).holds cur m) :
    (fslAcqMod msgRel Inv).holds cur m :=
  vAt_entails_vAcqPending msgRel Inv cur m hMsg

/-! ## 3. Non-Cancellative 3-State `Once` Protocol (`OncePCM`) -/

/-- Three-state `Once` resource element (`uninit` -> `running` -> persistent
`complete val`). -/
inductive OnceFrag where
  | unit
  | uninit
  | running
  | complete (val : Nat)

/-- Partial commutative merge on `OnceFrag`:
`complete v • complete v = some (complete v)`. -/
@[expose] def onceFragOp : OnceFrag → OnceFrag → Option OnceFrag
  | .unit, x => some x
  | x, .unit => some x
  | .complete v₁, .complete v₂ =>
    match Nat.beq v₁ v₂ with
    | true => some (.complete v₁)
    | false => none
  | _, _ => none

/-- Persistent core on `OnceFrag`: `.complete v ↦ .complete v`, others
`↦ .unit`. -/
@[expose] def onceFragCore : OnceFrag → Option OnceFrag
  | .unit => some .unit
  | .complete v => some (.complete v)
  | .uninit => some .unit
  | .running => some .unit

theorem onceFragOp_comm (a b : OnceFrag) :
    onceFragOp a b = onceFragOp b a := by
  cases a with
  | unit => cases b <;> rfl
  | uninit => cases b <;> rfl
  | running => cases b <;> rfl
  | complete v₁ =>
    cases b with
    | unit | uninit | running => rfl
    | complete v₂ =>
      dsimp only [onceFragOp]
      cases h12 : Nat.beq v₁ v₂ with
      | true =>
        have heq := Nat.eq_of_beq_eq_true h12
        subst heq
        rw [Nat.beq_refl]
      | false =>
        cases h21 : Nat.beq v₂ v₁ with
        | false => rfl
        | true =>
          have heq := Nat.eq_of_beq_eq_true h21
          subst heq
          rw [Nat.beq_refl] at h12
          nomatch h12

theorem onceFragOp_assoc (a b c : OnceFrag) :
    optBind (onceFragOp a b) (fun ab => onceFragOp ab c) =
      optBind (onceFragOp b c) (fun bc => onceFragOp a bc) := by
  cases a with
  | unit =>
    cases b with
    | complete v₁ =>
      cases c with
      | complete v₂ => dsimp only [onceFragOp, optBind]; cases Nat.beq v₁ v₂ <;> rfl
      | unit | uninit | running => rfl
    | unit | uninit | running => cases c <;> rfl
  | uninit =>
    cases b with
    | complete v₁ =>
      cases c with
      | complete v₂ => dsimp only [onceFragOp, optBind]; cases Nat.beq v₁ v₂ <;> rfl
      | unit | uninit | running => rfl
    | unit | uninit | running => cases c <;> rfl
  | running =>
    cases b with
    | complete v₁ =>
      cases c with
      | complete v₂ => dsimp only [onceFragOp, optBind]; cases Nat.beq v₁ v₂ <;> rfl
      | unit | uninit | running => rfl
    | unit | uninit | running => cases c <;> rfl
  | complete v₁ =>
    cases b with
    | unit => cases c <;> rfl
    | uninit => cases c <;> rfl
    | running => cases c <;> rfl
    | complete v₂ =>
      cases c with
      | unit =>
        dsimp only [onceFragOp, optBind]
        cases Nat.beq v₁ v₂ <;> rfl
      | uninit | running =>
        dsimp only [onceFragOp, optBind]
        cases Nat.beq v₁ v₂ <;> rfl
      | complete v₃ =>
        dsimp only [onceFragOp, optBind]
        cases h12 : Nat.beq v₁ v₂ with
        | true =>
          have e12 := Nat.eq_of_beq_eq_true h12
          subst e12
          dsimp only [onceFragOp, optBind]
          cases h23 : Nat.beq v₁ v₃ with
          | false => rfl
          | true =>
            dsimp only [optBind, onceFragOp]
            rw [Nat.beq_refl]
        | false =>
          cases h23 : Nat.beq v₂ v₃ with
          | false => rfl
          | true =>
            have e23 := Nat.eq_of_beq_eq_true h23
            subst e23
            dsimp only [onceFragOp, optBind]
            rw [h12]

/-- Non-cancellative `ResPCM OnceFrag` instance. -/
@[expose] def oncePCM : ResPCM OnceFrag where
  unit := .unit
  op := onceFragOp
  core := onceFragCore
  op_comm := onceFragOp_comm
  op_assoc := onceFragOp_assoc
  unit_left a := by cases a <;> rfl
  core_unit := rfl
  core_self a ca h := by
    cases a with
    | unit | uninit | running =>
      injection h with he; rw [← he]; rfl
    | complete v =>
      injection h with he; rw [← he]
      dsimp only [onceFragOp]
      rw [Nat.beq_refl]
  core_idemp a ca h := by
    cases a with
    | unit | uninit | running =>
      injection h with he; rw [← he]; rfl
    | complete v =>
      injection h with he; rw [← he]; rfl
  core_mono a b ab ca hab hca := by
    cases a with
    | unit =>
      injection hca with he; rw [← he]
      cases b with
      | unit | uninit | running =>
        injection hab with hb; rw [← hb]; exact ⟨.unit, rfl, .unit, rfl⟩
      | complete v =>
        injection hab with hb; rw [← hb]
        exact ⟨.complete v, rfl, .complete v, rfl⟩
    | uninit | running =>
      injection hca with he; rw [← he]
      cases b with
      | unit => injection hab with hb; rw [← hb]; exact ⟨.unit, rfl, .unit, rfl⟩
      | uninit | running | complete _ => nomatch hab
    | complete v₁ =>
      injection hca with he; rw [← he]
      cases b with
      | unit =>
        injection hab with hb; rw [← hb]
        refine ⟨.complete v₁, rfl, .complete v₁, ?_⟩
        dsimp only [onceFragOp]; rw [Nat.beq_refl]
      | uninit | running => nomatch hab
      | complete v₂ =>
        dsimp only [onceFragOp] at hab
        cases h12 : Nat.beq v₁ v₂ with
        | false => rw [h12] at hab; nomatch hab
        | true =>
          rw [h12] at hab
          injection hab with hb; rw [← hb]
          refine ⟨.complete v₁, rfl, .complete v₁, ?_⟩
          dsimp only [onceFragOp]; rw [Nat.beq_refl]

@[expose] def onceUninit {V : Type} (vm : ClockViewModel V) : VProp vm oncePCM :=
  vOwns vm oncePCM .uninit

@[expose] def onceRunning {V : Type} (vm : ClockViewModel V) : VProp vm oncePCM :=
  vOwns vm oncePCM .running

@[expose] def onceComplete {V : Type} (vm : ClockViewModel V) (val : Nat) :
    VProp vm oncePCM :=
  vOwns vm oncePCM (.complete val)

/-- `onceComplete val` is persistent (`□`). -/
theorem onceComplete_persistent {V : Type} (vm : ClockViewModel V) (val : Nat) :
    VPersistent (onceComplete vm val) :=
  vOwns_persistent_of_core rfl

/-- `onceComplete val` is freely duplicable across arbitrary readers. -/
theorem onceComplete_dup {V : Type} (vm : ClockViewModel V) (val : Nat) :
    VEntails (onceComplete vm val)
      (vSep (onceComplete vm val) (onceComplete vm val)) :=
  vOwns_dup_of_core rfl

private theorem once_exclusive_replace {a : OnceFrag} (b : OnceFrag)
    (hEx : a = .uninit ∨ a = .running)
    {hf hComb : OnceFrag} (hop : oncePCM.op a hf = some hComb) :
    ∃ hComb' : OnceFrag, oncePCM.op b hf = some hComb' := by
  cases hEx with
  | inl hu =>
    subst hu
    cases hf with
    | unit => exact ⟨b, oncePCM.unit_right b⟩
    | uninit | running | complete _ => nomatch hop
  | inr hr =>
    subst hr
    cases hf with
    | unit => exact ⟨b, oncePCM.unit_right b⟩
    | uninit | running | complete _ => nomatch hop

/-- Claiming `Once` initialization: `.uninit ⇝ .running`. -/
theorem once_claim_running_fp {V : Type} (vm : ClockViewModel V) :
    VFramePreserving oncePCM (onceUninit vm) (onceRunning vm) := by
  intro _ _ mf mComb hOwns hop1
  let ⟨fa, hfa⟩ := hOwns
  let ⟨hfAll, hopFa, hopAAll⟩ := oncePCM.assoc_forward hfa hop1
  let ⟨mComb', hopBAll⟩ := once_exclusive_replace .running (Or.inl rfl) hopAAll
  let ⟨m₁', hopBfa, hopB_f⟩ := oncePCM.assoc_backward hopFa hopBAll
  exact ⟨m₁', mComb', hopB_f, ⟨fa, hopBfa⟩⟩

/-- Freezing `Once` on initialization completion:
`.running ⇝ □ (.complete val)`. -/
theorem once_freeze_complete_fp {V : Type} (vm : ClockViewModel V) (val : Nat) :
    VFramePreserving oncePCM (onceRunning vm)
      (vBox (onceComplete vm val)) := by
  intro v _ mf mComb hOwns hop1
  let ⟨fa, hfa⟩ := hOwns
  let ⟨hfAll, hopFa, hopAAll⟩ := oncePCM.assoc_forward hfa hop1
  let ⟨mComb', hopBAll⟩ := once_exclusive_replace (.complete val) (Or.inr rfl) hopAAll
  let ⟨m₁', hopBfa, hopB_f⟩ := oncePCM.assoc_backward hopFa hopBAll
  exact ⟨m₁', mComb', hopB_f,
    onceComplete_persistent vm val v m₁' ⟨fa, hopBfa⟩⟩

/-! ## 4. `Arc` Refcount Algebra + `△` Acquire-Fence Discharge (`ArcPCM`) -/

/-- Authoritative refcount + fractional share tokens:
- `.frag k` represents `k` active strong reference tokens (`unit = .frag 0`).
- `.auth extra tracked` represents authoritative total `tracked + extra`
  already paired with `tracked` local shares, leaving `extra` remaining
  capacity for compatible `.frag k` frames (`k ≤ extra`). -/
inductive ArcFrag where
  | frag (k : Nat)
  | auth (extra : Nat) (tracked : Nat)

@[expose] def arcFragOp : ArcFrag → ArcFrag → Option ArcFrag
  | .frag k₁, .frag k₂ => some (.frag (k₁ + k₂))
  | .auth extra tracked, .frag k =>
    match Nat.ble k extra with
    | true => some (.auth (extra - k) (tracked + k))
    | false => none
  | .frag k, .auth extra tracked =>
    match Nat.ble k extra with
    | true => some (.auth (extra - k) (tracked + k))
    | false => none
  | .auth _ _, .auth _ _ => none

theorem arcFragOp_comm (a b : ArcFrag) :
    arcFragOp a b = arcFragOp b a := by
  cases a with
  | frag k₁ =>
    cases b with
    | frag k₂ => dsimp only [arcFragOp]; rw [Nat.add_comm k₁ k₂]
    | auth _ _ => rfl
  | auth _ _ =>
    cases b with
    | frag _ => rfl
    | auth _ _ => rfl

private theorem nat_sub_sub_eq_add (e a b : Nat) :
    e - a - b = e - (a + b) := by
  revert b e
  induction a with
  | zero =>
    intro e b
    rw [Nat.sub_zero, Nat.zero_add]
  | succ a ih =>
    intro e b
    cases e with
    | zero =>
      rw [Nat.zero_sub, Nat.zero_sub, Nat.zero_sub]
    | succ e' =>
      rw [Nat.succ_sub_succ, Nat.succ_add, Nat.succ_sub_succ]
      exact ih e' b

private theorem nat_le_sub_of_add_le {a b e : Nat} (h : a + b ≤ e) :
    b ≤ e - a := by
  revert b e
  induction a with
  | zero =>
    intro b e h
    rw [Nat.zero_add] at h
    rw [Nat.sub_zero]
    exact h
  | succ a ih =>
    intro b e h
    cases e with
    | zero =>
      rw [Nat.succ_add] at h
      exact False.elim (Nat.not_succ_le_zero _ h)
    | succ e' =>
      rw [Nat.succ_sub_succ]
      rw [Nat.succ_add] at h
      exact ih (Nat.le_of_succ_le_succ h)

private theorem nat_add_le_of_le_sub {a b e : Nat} (ha : a ≤ e) (hb : b ≤ e - a) :
    a + b ≤ e := by
  revert b e
  induction a with
  | zero =>
    intro b e _ hb
    rw [Nat.zero_add]
    rw [Nat.sub_zero] at hb
    exact hb
  | succ a ih =>
    intro b e ha hb
    cases e with
    | zero => exact False.elim (Nat.not_succ_le_zero a ha)
    | succ e' =>
      rw [Nat.succ_sub_succ] at hb
      rw [Nat.succ_add]
      exact Nat.succ_le_succ (ih (Nat.le_of_succ_le_succ ha) hb)

private theorem arcFragOp_assoc_auth_frag_frag (e t a b : Nat) :
    optBind (arcFragOp (.auth e t) (.frag a))
        (fun ab => arcFragOp ab (.frag b)) =
      optBind (arcFragOp (.frag a) (.frag b))
        (fun bc => arcFragOp (.auth e t) bc) := by
  dsimp only [arcFragOp, optBind]
  cases ha : Nat.ble a e with
  | false =>
    dsimp only [optBind]
    have hGt : ¬ (a + b ≤ e) := fun hAdd => by
      have haLe : a ≤ e := Nat.le_trans (Nat.le_add_right a b) hAdd
      have ht := Nat.ble_eq_true_of_le haLe
      rw [ht] at ha
      nomatch ha
    cases hab : Nat.ble (a + b) e with
    | false => rfl
    | true => exact False.elim (hGt (Nat.le_of_ble_eq_true hab))
  | true =>
    dsimp only [optBind, arcFragOp]
    have haLe := Nat.le_of_ble_eq_true ha
    cases hb : Nat.ble b (e - a) with
    | false =>
      dsimp only [optBind]
      cases hab : Nat.ble (a + b) e with
      | false => rfl
      | true =>
        have hSub := nat_le_sub_of_add_le (Nat.le_of_ble_eq_true hab)
        have ht := Nat.ble_eq_true_of_le hSub
        rw [ht] at hb
        nomatch hb
    | true =>
      have hbLe := Nat.le_of_ble_eq_true hb
      have habLe := nat_add_le_of_le_sub haLe hbLe
      rw [Nat.ble_eq_true_of_le habLe]
      dsimp only
      rw [nat_sub_sub_eq_add e a b, Nat.add_assoc t a b]

theorem arcFragOp_assoc (a b c : ArcFrag) :
    optBind (arcFragOp a b) (fun ab => arcFragOp ab c) =
      optBind (arcFragOp b c) (fun bc => arcFragOp a bc) := by
  cases a with
  | frag ka =>
    cases b with
    | frag kb =>
      cases c with
      | frag kc =>
        dsimp only [arcFragOp, optBind]
        rw [Nat.add_assoc ka kb kc]
      | auth ec tc =>
        have h := (arcFragOp_assoc_auth_frag_frag ec tc kb ka).symm
        rw [arcFragOp_comm (.auth ec tc) (.frag kb)] at h
        dsimp only [optBind] at h
        dsimp only [optBind]
        cases hbc : arcFragOp (.frag kb) (.auth ec tc) with
        | none =>
          rw [hbc] at h
          rw [arcFragOp_comm (.frag ka) (.frag kb)]
          have hK : arcFragOp (.frag kb) (.frag ka) = some (.frag (kb + ka)) := rfl
          rw [hK] at h
          rw [hK]
          dsimp only [optBind] at h
          dsimp only [optBind]
          rw [arcFragOp_comm (.frag (kb + ka)) (.auth ec tc)]
          exact h
        | some bc =>
          rw [hbc] at h
          rw [arcFragOp_comm (.frag ka) (.frag kb)]
          have hK : arcFragOp (.frag kb) (.frag ka) = some (.frag (kb + ka)) := rfl
          rw [hK] at h
          rw [hK]
          dsimp only [optBind] at h
          dsimp only [optBind]
          rw [arcFragOp_comm (.frag (kb + ka)) (.auth ec tc),
            arcFragOp_comm (.frag ka) bc]
          exact h
    | auth eb tb =>
      cases c with
      | frag kc =>
        rw [arcFragOp_comm (.frag ka) (.auth eb tb)]
        dsimp only [optBind, arcFragOp]
        cases ha : Nat.ble ka eb with
        | false =>
          dsimp only [optBind]
          cases hc : Nat.ble kc eb with
          | false => rfl
          | true =>
            dsimp only [optBind, arcFragOp]
            have hNotLe : ¬ (ka ≤ eb - kc) := fun hLe => by
              have hKa : ka ≤ eb := Nat.le_trans hLe (Nat.sub_le eb kc)
              have ht := Nat.ble_eq_true_of_le hKa
              rw [ht] at ha
              nomatch ha
            cases hSubB : Nat.ble ka (eb - kc) with
            | false => rfl
            | true => exact False.elim (hNotLe (Nat.le_of_ble_eq_true hSubB))
        | true =>
          dsimp only [optBind, arcFragOp]
          cases hc : Nat.ble kc eb with
          | false =>
            dsimp only [optBind]
            have hSub : ¬ (kc ≤ eb - ka) := fun hLe => by
              have hkc : kc ≤ eb := Nat.le_trans hLe (Nat.sub_le eb ka)
              have ht := Nat.ble_eq_true_of_le hkc
              rw [ht] at hc
              nomatch hc
            cases hSubB : Nat.ble kc (eb - ka) with
            | false => rfl
            | true => exact False.elim (hSub (Nat.le_of_ble_eq_true hSubB))
          | true =>
            dsimp only [optBind, arcFragOp]
            cases h1 : Nat.ble kc (eb - ka) with
            | false =>
              cases h2 : Nat.ble ka (eb - kc) with
              | false => rfl
              | true =>
                have hAdd := nat_add_le_of_le_sub (Nat.le_of_ble_eq_true hc) (Nat.le_of_ble_eq_true h2)
                rw [Nat.add_comm] at hAdd
                have hSub := nat_le_sub_of_add_le hAdd
                have ht := Nat.ble_eq_true_of_le hSub
                rw [ht] at h1
                nomatch h1
            | true =>
              have hAdd := nat_add_le_of_le_sub (Nat.le_of_ble_eq_true ha) (Nat.le_of_ble_eq_true h1)
              rw [Nat.add_comm ka kc] at hAdd
              have hSub := nat_le_sub_of_add_le hAdd
              rw [Nat.ble_eq_true_of_le hSub]
              dsimp only [optBind]
              rw [nat_sub_sub_eq_add eb ka kc, nat_sub_sub_eq_add eb kc ka, Nat.add_comm ka kc,
                Nat.add_assoc tb ka kc, Nat.add_assoc tb kc ka, Nat.add_comm ka kc]
      | auth _ _ =>
        dsimp only [arcFragOp, optBind]
        cases Nat.ble ka eb <;> rfl
  | auth ea ta =>
    cases b with
    | frag kb =>
      cases c with
      | frag kc => exact arcFragOp_assoc_auth_frag_frag ea ta kb kc
      | auth _ _ =>
        dsimp only [arcFragOp, optBind]
        cases Nat.ble kb ea <;> cases Nat.ble kb _ <;> rfl
    | auth eb tb =>
      cases c with
      | frag kc =>
        dsimp only [optBind, arcFragOp]
        cases Nat.ble kc eb <;> rfl
      | auth _ _ => rfl

/-- Non-cancellative `ResPCM ArcFrag` (`unit = .frag 0`). -/
@[expose] def arcPCM : ResPCM ArcFrag where
  unit := .frag 0
  op := arcFragOp
  core _ := some (.frag 0)
  op_comm := arcFragOp_comm
  op_assoc := arcFragOp_assoc
  unit_left a := by
    cases a with
    | frag k => dsimp only [arcFragOp]; rw [Nat.zero_add]
    | auth e t => dsimp only [arcFragOp]; rw [Nat.sub_zero, Nat.add_zero]; rfl
  core_unit := rfl
  core_self a ca h := by
    injection h with he; rw [← he]
    cases a with
    | frag k => dsimp only [arcFragOp]; rw [Nat.zero_add]
    | auth e t => dsimp only [arcFragOp]; rw [Nat.sub_zero, Nat.add_zero]; rfl
  core_idemp _ _ h := h
  core_mono _ _ _ _ _ h := by
    injection h with he; rw [← he]
    exact ⟨.frag 0, rfl, .frag 0, rfl⟩

@[expose] def arcAuth {V : Type} (vm : ClockViewModel V)
    (extra tracked : Nat) : VProp vm arcPCM :=
  vOwns vm arcPCM (.auth extra tracked)

@[expose] def arcShare {V : Type} (vm : ClockViewModel V) (k : Nat) :
    VProp vm arcPCM :=
  vOwns vm arcPCM (.frag k)

/-- Exclusive terminal zero-count ownership: when the last decrementor combines
its final `arcShare 1` with `arcAuth 1 0` (to `arcAuth 0 1`) and discharges it
to `arcAuth 0 0`, NO outstanding `arcShare 1` can exist in any frame. -/
theorem arc_zero_count_no_outstanding_shares {V : Type} {vm : ClockViewModel V}
    {v : V} {m : ArcFrag} (hZero : (arcAuth vm 0 0).holds v m) :
    ¬ ∃ m' : ArcFrag, arcPCM.op m (.frag 1) = some m' := by
  intro ⟨m', hm'⟩
  let ⟨f, hf⟩ := hZero
  have hmAssoc := arcPCM.op_assoc (.auth 0 0) f (.frag 1)
  rw [hf] at hmAssoc
  dsimp only [optBind] at hmAssoc
  rw [hm'] at hmAssoc
  cases hbc : arcPCM.op f (.frag 1) with
  | none => rw [hbc] at hmAssoc; nomatch hmAssoc
  | some bc =>
    rw [hbc] at hmAssoc
    dsimp only [optBind] at hmAssoc
    cases bc with
    | frag k =>
      dsimp only [arcPCM, arcFragOp] at hmAssoc
      cases f with
      | frag kf =>
        dsimp only [arcPCM, arcFragOp] at hbc
        injection hbc with hkf
        injection hkf with hkEq
        rw [← hkEq] at hmAssoc
        cases hk : Nat.ble (kf + 1) 0 with
        | false => rw [hk] at hmAssoc; nomatch hmAssoc
        | true => exact False.elim (Nat.not_succ_le_zero kf (Nat.le_of_ble_eq_true hk))
      | auth extra _ =>
        dsimp only [arcPCM, arcFragOp] at hbc
        cases hB : Nat.ble 1 extra with
        | true => rw [hB] at hbc; nomatch hbc
        | false => rw [hB] at hbc; nomatch hbc
    | auth _ _ => nomatch hmAssoc

/-- Last-decrementor `Arc::drop` + `fence(Acquire)` theorem:
combining `arcAuth vm 0 0` (no outstanding shares) with a `P0982R1`
release-chain pending payload `fslAcqMod st.acq DataOwned` and executing
`fence(Acquire)` recovers `DataOwned` at the post-fence thread view. -/
theorem arc_last_drop_fence_acquire {V : Type} {vm : ClockViewModel V}
    (st : ThreadFenceState V) (DataOwned : VProp vm arcPCM) (m : ArcFrag)
    (hZero : (arcAuth vm 0 0).holds st.cur m)
    (hPending : (fslAcqMod st.acq DataOwned).holds st.cur m) :
    (arcAuth vm 0 0).holds (st.applyAcqFence vm).cur m ∧
    DataOwned.holds (st.applyAcqFence vm).cur m :=
  ⟨(arcAuth vm 0 0).upClosed st.cur (st.applyAcqFence vm).cur m m
     (vm.le_join_left st.cur st.acq) (ResSub.refl arcPCM m) hZero,
   fslAcq_fence_acquire st DataOwned m hPending⟩

end Anneal.WeakMem

end
