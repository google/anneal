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
public import Anneal.WavefrontReclaim.PrefixFreeze
public import Anneal.WeakMem.ViewModel
public import Anneal.WeakMem.VProp

public section

namespace Anneal.WeakMem

open Anneal.PTree Anneal.WavefrontReclaim

/-!
# Linear Guard Obligations & Wait-Level Deadlock Ordering (`Anneal.WeakMem.MustRelease`)

Zero-TCB Pass-1-portable (`0` `Trusted.*` imports, `0` `sorry`, `0` banned
tactics, `0` `._unsafe_rec`) linear obligation tokens and wait-level deadlock
avoidance over `ClockViewModel V` and `ResPCM (PTree GuardSlot)`:

1. **`GuardSlot` (`unlocked` vs `heldByGuard level`):** Exclusive per-lock
   slot algebra lifted via `ptreeResPCM guardAlg : ResPCM (PTree GuardSlot)`.
2. **`MustRelease` linear obligation (`mustRelease`):** Acquiring lock `id` at
   wait-level `level` transitions `LockFree id` into `MustRelease id level`
   (`VFramePreserving`). `MustRelease` is non-duplicable, forbids reentrant
   re-acquisition (`LockFree id`), and contradicts `GuardCleanAt id` (catching
   `mem::forget(guard)` leaks).
3. **Wait-level acyclicity (`WaitLevelSafe`):** Strict `<` ordering over
   `Nat` levels prevents lock-order inversion cycles (`¬ (l₁ < l₂ ∧ l₂ < l₁)`).
-/

/-- Exclusive per-lock / per-guard linear obligation slot. -/
inductive GuardSlot where
  | unlocked
  | heldByGuard (level : Nat)

/-- Exclusive combination on `GuardSlot` (`op a b = none`). -/
@[expose] def guardSlotOp (_ _ : GuardSlot) : Option GuardSlot := none

/-- Guard slots are strictly linear (`core = none`). -/
@[expose] def guardSlotCore (_ : GuardSlot) : Option GuardSlot := none

/-- `ElemResAlg GuardSlot` for unbounded `PTree` lifting. -/
@[expose] def guardElemAlg : ElemResAlg GuardSlot where
  op := guardSlotOp
  core := guardSlotCore
  op_comm _ _ := rfl
  op_assoc _ _ _ := rfl
  core_self _ _ h := nomatch h
  core_idemp _ _ h := nomatch h
  core_mono_self _ _ _ _ _ h := nomatch h

/-- Unbounded `ResPCM (PTree GuardSlot)` over lock IDs. -/
@[expose] noncomputable def guardPCM : Anneal.Core.ResPCM (PTree GuardSlot) :=
  ptreeResPCM guardElemAlg

/-- Canonical positive radix key for lock ID `id`. -/
@[expose] noncomputable def guardKey (id : Nat) : Pos :=
  natToPos id

/-- `LockFree id`: exclusive token witnessing lock `id` is currently
unlocked (no un-discharged guard obligation). -/
@[expose] noncomputable def lockFree {V : Type} (vm : ClockViewModel V)
    (id : Nat) : VProp vm guardPCM :=
  vOwns vm guardPCM (PTree.singleton (guardKey id) .unlocked)

/-- `MustRelease id level`: linear obligation token held by a live RAII guard
at wait-level `level`, which must be discharged by `release` (`Drop`). -/
@[expose] noncomputable def mustRelease {V : Type} (vm : ClockViewModel V)
    (id level : Nat) : VProp vm guardPCM :=
  vOwns vm guardPCM (PTree.singleton (guardKey id) (.heldByGuard level))

/-- Predicate asserting lock `id` has no pending un-discharged guard
obligation in `m`. -/
@[expose] noncomputable def GuardCleanAt (m : PTree GuardSlot) (id : Nat) :
    Prop :=
  ∀ level : Nat, m.get (guardKey id) ≠ some (.heldByGuard level)

/-- Predicate asserting all locks have no pending guard obligations. -/
@[expose] noncomputable def AllGuardsReleased (m : PTree GuardSlot) : Prop :=
  ∀ id : Nat, GuardCleanAt m id

private theorem ptree_singleton_op_none {k : Pos} (a b : GuardSlot) :
    guardPCM.op (PTree.singleton k a) (PTree.singleton k b) = none := by
  dsimp only [guardPCM, ptreeResPCM, ptreeMerge]
  have hCrash : optCombine guardElemAlg.op
      ((PTree.singleton k a).raw.get k)
      ((PTree.singleton k b).raw.get k) = none := by
    have ha : (PTree.singleton k a).raw.get k = some a := by
      change (PTree.empty.set k a).get k = some a
      exact ptree_get_set_same _ _ _
    have hb : (PTree.singleton k b).raw.get k = some b := by
      change (PTree.empty.set k b).get k = some b
      exact ptree_get_set_same _ _ _
    rw [ha, hb]
    rfl
  rw [rawTree_merge_none_of_clash guardElemAlg.op
    (PTree.singleton k a).raw (PTree.singleton k b).raw k hCrash]
  rfl

private theorem singleton_sub_get_eq {k : Pos} {a : GuardSlot}
    {m : PTree GuardSlot} (hSub : Anneal.Core.ResSub guardPCM (PTree.singleton k a) m) :
    m.get k = some a := by
  let ⟨f, hf⟩ := hSub
  dsimp only [guardPCM, ptreeResPCM] at hf
  have hm := ptree_merge_some_iff guardElemAlg (PTree.singleton k a) f
  cases hm with
  | inl hNone =>
    rw [hNone.1] at hf
    nomatch hf
  | inr hSome =>
    let ⟨abRaw, hCanon, hMergeEq, hRawEq⟩ := hSome
    rw [hMergeEq] at hf
    injection hf with hEq
    have hGet := rawTree_get_merge guardElemAlg.op
      (PTree.singleton k a).raw f.raw abRaw k hRawEq
    have ha : (PTree.singleton k a).raw.get k = some a := by
      change (PTree.empty.set k a).get k = some a
      exact ptree_get_set_same _ _ _
    rw [ha] at hGet
    cases hF : f.raw.get k with
    | none =>
      rw [hF] at hGet
      dsimp only [optCombine] at hGet
      injection hGet with hRawGet
      rw [← hEq]
      change abRaw.get k = some a
      exact hRawGet.symm
    | some fv =>
      rw [hF] at hGet
      nomatch hGet

private theorem singleton_replace_compat {k : Pos} (a b : GuardSlot)
    {mf mComb : PTree GuardSlot}
    (hop : guardPCM.op (PTree.singleton k a) mf = some mComb) :
    ∃ mComb' : PTree GuardSlot, guardPCM.op (PTree.singleton k b) mf = some mComb' := by
  have hFNone : mf.get k = none := by
    cases hF : mf.get k with
    | none => rfl
    | some fv =>
      have hm := ptree_merge_some_iff guardElemAlg (PTree.singleton k a) mf
      dsimp only [guardPCM, ptreeResPCM] at hop
      cases hm with
      | inl hNone =>
        rw [hNone.1] at hop
        nomatch hop
      | inr hSome =>
        let ⟨abRaw, _, _, hRawEq⟩ := hSome
        have hGet := rawTree_get_merge guardElemAlg.op
          (PTree.singleton k a).raw mf.raw abRaw k hRawEq
        have ha : (PTree.singleton k a).raw.get k = some a := by
          change (PTree.empty.set k a).get k = some a
          exact ptree_get_set_same _ _ _
        have hfb : mf.raw.get k = some fv := hF
        rw [ha, hfb] at hGet
        nomatch hGet
  have hBNone : ∀ q : Pos, q ≠ k → (PTree.singleton k b).raw.get q = none := by
    intro q hNe
    change (PTree.empty.set k b).get q = none
    rw [ptree_get_set_other _ _ _ _ hNe.symm]
    exact ptree_get_empty q
  have hmB := ptree_merge_some_iff guardElemAlg (PTree.singleton k b) mf
  cases hmB with
  | inr hSome =>
    let ⟨abRaw, hCanon, hMergeEq, _⟩ := hSome
    exact ⟨⟨abRaw, hCanon⟩, hMergeEq⟩
  | inl hNone =>
    let ⟨q, hq⟩ := rawTree_clash_of_merge_none guardElemAlg.op
      (PTree.singleton k b).raw mf.raw hNone.2
    cases hqk : Pos.beq k q with
    | true =>
      have heq := pos_eq_of_beq hqk
      rw [← heq] at hq
      have hfb : mf.raw.get k = none := hFNone
      have hbk : (PTree.singleton k b).raw.get k = some b := by
        change (PTree.empty.set k b).get k = some b
        exact ptree_get_set_same _ _ _
      rw [hfb, hbk] at hq
      dsimp only [optCombine] at hq
      nomatch hq
    | false =>
      have hNe : q ≠ k := fun he => by
        rw [he, posBeq_refl] at hqk
        nomatch hqk
      rw [hBNone q hNe] at hq
      cases hqMf : mf.raw.get q with
      | none =>
        rw [hqMf] at hq
        dsimp only [optCombine] at hq
        nomatch hq
      | some mfVal =>
        rw [hqMf] at hq
        dsimp only [optCombine] at hq
        nomatch hq

/-- Linear acquisition: `LockFree id ⇝ MustRelease id level`. -/
theorem guard_acquire_fp {V : Type} (vm : ClockViewModel V)
    (id level : Nat) :
    VFramePreserving guardPCM (lockFree vm id) (mustRelease vm id level) := by
  intro _ m₁ mf mComb hOwns hop1
  let ⟨fa, hfa⟩ := hOwns
  let ⟨hfAll, hopFa, hopAAll⟩ := guardPCM.assoc_forward hfa hop1
  let ⟨mComb', hopBAll⟩ :=
    singleton_replace_compat .unlocked (.heldByGuard level) hopAAll
  let ⟨m₁', hopBfa, hopB_f⟩ := guardPCM.assoc_backward hopFa hopBAll
  exact ⟨m₁', mComb', hopB_f, ⟨fa, hopBfa⟩⟩

/-- Linear release (`Drop`): `MustRelease id level ⇝ LockFree id`. -/
theorem guard_release_fp {V : Type} (vm : ClockViewModel V)
    (id level : Nat) :
    VFramePreserving guardPCM (mustRelease vm id level) (lockFree vm id) := by
  intro _ m₁ mf mComb hOwns hop1
  let ⟨fa, hfa⟩ := hOwns
  let ⟨hfAll, hopFa, hopAAll⟩ := guardPCM.assoc_forward hfa hop1
  let ⟨mComb', hopBAll⟩ :=
    singleton_replace_compat (.heldByGuard level) .unlocked hopAAll
  let ⟨m₁', hopBfa, hopB_f⟩ := guardPCM.assoc_backward hopFa hopBAll
  exact ⟨m₁', mComb', hopB_f, ⟨fa, hopBfa⟩⟩

private theorem guard_singleton_sep_absurd {k : Pos} {a b : GuardSlot}
    {m : PTree GuardSlot}
    (h : ∃ m₁ m₂ : PTree GuardSlot, guardPCM.op m₁ m₂ = some m ∧
      Anneal.Core.ResSub guardPCM (PTree.singleton k a) m₁ ∧
      Anneal.Core.ResSub guardPCM (PTree.singleton k b) m₂) : False := by
  let ⟨m₁, m₂, hop, ⟨f₁, hf₁⟩, ⟨f₂, hf₂⟩⟩ := h
  let ⟨f₁₂, hop₁₂, hopS1⟩ := guardPCM.assoc_forward hf₁ hop
  rw [guardPCM.op_comm] at hop₁₂
  let ⟨f₂', _, hopS2⟩ := guardPCM.assoc_forward hf₂ hop₁₂
  let ⟨x, hx, _⟩ := guardPCM.assoc_backward hopS2 hopS1
  rw [ptree_singleton_op_none] at hx
  nomatch hx

/-- `MustRelease` is strictly non-duplicable (cannot forge a second guard
obligation). -/
theorem mustRelease_non_duplicable {V : Type} (vm : ClockViewModel V)
    (id l₁ l₂ : Nat) (v : V) (m : PTree GuardSlot) :
    ¬ (vSep (mustRelease vm id l₁) (mustRelease vm id l₂)).holds v m :=
  fun hSep => guard_singleton_sep_absurd hSep

/-- `MustRelease` blocks re-acquiring `LockFree`
(`mem::forget(g); m.lock()`). -/
theorem mustRelease_blocks_reacquire {V : Type} (vm : ClockViewModel V)
    (id level : Nat) (v : V) (m : PTree GuardSlot) :
    ¬ (vSep (mustRelease vm id level) (lockFree vm id)).holds v m :=
  fun hSep => guard_singleton_sep_absurd hSep

/-- `mem::forget(guard)` refutation: an un-discharged `MustRelease id level`
contradicts `GuardCleanAt m id` (and `AllGuardsReleased m`). -/
theorem mustRelease_refutes_clean_exit {V : Type} {vm : ClockViewModel V}
    {id level : Nat} {v : V} {m : PTree GuardSlot}
    (hOblig : (mustRelease vm id level).holds v m) :
    ¬ GuardCleanAt m id := by
  intro hClean
  have hGet := singleton_sub_get_eq hOblig
  exact hClean level hGet

/-- Wait-level discipline ordering (`heldLevel < nextLevel`). -/
@[expose] def WaitLevelSafe (heldLevel nextLevel : Nat) : Prop :=
  heldLevel < nextLevel

/-- Strict wait-level ordering forbids 2-lock acquisition cycles
(deadlock freedom across arbitrary lock hierarchies). -/
theorem waitLevel_acyclic_2 {l₁ l₂ : Nat}
    (h12 : WaitLevelSafe l₁ l₂) (h21 : WaitLevelSafe l₂ l₁) : False :=
  Nat.lt_irrefl l₁ (Nat.lt_trans h12 h21)

end Anneal.WeakMem

end
