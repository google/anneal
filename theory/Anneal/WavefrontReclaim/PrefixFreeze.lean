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
public import Init.Data.Int.Basic
public import Init.Data.List.Basic
public import Anneal.PTree
public import Anneal.Core.SepPCM
public import Anneal.Core.ResPCM
public import Anneal.SpatialPinV2.Tile
public import Anneal.WavefrontReclaim.ScoreboardDag

public section

namespace Anneal.WavefrontReclaim

open Anneal.PTree Anneal.Core Anneal.SpatialPinV2

/-!
# Unbounded `PTree` Prefix Freeze Protocol (`Anneal.WavefrontReclaim.PrefixFreeze`)

Closes RFC gaps `G2` (Monotone Row-Prefix Freeze) and `G5` (Unbounded Slot
Carrier replacing `Pos4`'s 16-slot limit) atop zero-TCB `Anneal.Core.ResPCM`,
`Anneal.PTree`, `Anneal.SpatialPinV2.SpatialPinMode`, and
`Anneal.WavefrontReclaim.ScoreboardDag` (`0` direct `Trusted.MirAst` imports,
`0` edits to `Wavefront.lean` or `bundle-manifest.json`):

1. **Unbounded `PTree` Non-Cancellative `ResPCM` Lifting (`ptreeResPCM`,
   `G5`):** Lifts any `ElemResAlg α` constructively to
   `ResPCM (Anneal.PTree.PTree α)` using `ptree_eq_of_get` (`0` `funext`,
   `0` `Classical.choice`, `0` `._unsafe_rec`),
   with collision-free positive radix key encodings `tagPubKey frameId` and
   `tagRowPinKey frameId row` (`0` `/`, `0` `%`).
2. **Authoritative Monotone Scoreboard + `SpatialPinMode` Freeze (`G2`):**
   Combines an exclusive producer authority `pubSlotAuth frameId s` + duplicable
   persistent prefix witnesses `□ (pubSlotSnap frameId false needed)` with
   row permissions `rowPinOwns frameId row mode ver` (`SpatialPinMode`:
   `.uninit → .readWrite → □ .readOnly`), proving frame-preserving freezes and
   arbitrary read-only consumer sharing without fractional rational permissions.
3. **Edge-Clamped Consumer View Handshake
   (`prefixFreeze_edgeClamped_acquire`):** Couples `AtView` / `SeenView` /
   `JoinView` vector-clock acquisition with
   `ScoreboardDag.neededRowEdge` and `RowPrefixReady`, ensuring every acquired
   in-bounds consumer can read row `0` and `[0 .. needed)` under `□ .readOnly`.
-/

/-! ## 1. Unbounded `PTree` Lifting for `ResPCM` (`G5`) -/

/-- Element-level partial commutative algebra with persistent cores closed
under upward compatibility
(`core a = some ca → core ab = some cab → op ca cab = some cab`). -/
structure ElemResAlg (α : Type) where
  op : α → α → Option α
  core : α → Option α
  op_comm : ∀ a b : α, op a b = op b a
  op_assoc : ∀ a b c : α,
    optBind (op a b) (fun ab => op ab c) =
      optBind (op b c) (fun bc => op a bc)
  core_self : ∀ a ca : α, core a = some ca → op ca a = some a
  core_idemp : ∀ a ca : α, core a = some ca → core ca = some ca
  core_mono_self : ∀ a b ab ca : α,
    op a b = some ab → core a = some ca →
    ∃ cab : α, core ab = some cab ∧ op ca cab = some cab

/-- Pointwise `Option` slot combination under element algebra `op`. -/
@[expose] def optCombine {α : Type} (op : α → α → Option α) :
    Option α → Option α → Option (Option α)
  | none, none => some none
  | some a, none => some (some a)
  | none, some b => some (some b)
  | some a, some b =>
    match op a b with
    | some ab => some (some ab)
    | none => none

private theorem optCombine_comm {α : Type} (op : α → α → Option α)
    (hComm : ∀ a b : α, op a b = op b a) :
    ∀ x y : Option α, optCombine op x y = optCombine op y x
  | none, none => rfl
  | some _, none => rfl
  | none, some _ => rfl
  | some a, some b => by
    dsimp only [optCombine]
    rw [hComm a b]

private theorem optCombine_assoc {α : Type} (op : α → α → Option α)
    (hAssoc : ∀ a b c : α,
      optBind (op a b) (fun ab => op ab c) =
        optBind (op b c) (fun bc => op a bc))
    (x y z : Option α) :
    optBind (optCombine op x y) (fun xy => optCombine op xy z) =
      optBind (optCombine op y z) (fun yz => optCombine op x yz) := by
  cases x with
  | none =>
    cases y with
    | none => cases z <;> rfl
    | some b =>
      cases z with
      | none => rfl
      | some c =>
        dsimp only [optCombine, optBind]
        cases op b c <;> rfl
  | some a =>
    cases y with
    | none =>
      cases z with
      | none => rfl
      | some _ => rfl
    | some b =>
      cases z with
      | none =>
        dsimp only [optCombine, optBind]
        cases op a b <;> rfl
      | some c =>
        have ha := hAssoc a b c
        dsimp only [optCombine]
        cases hab : op a b with
        | none =>
          rw [hab] at ha
          dsimp only [optBind] at ha
          cases hbc : op b c with
          | none => first | rfl | (dsimp only [optBind]; rfl)
          | some bc =>
            rw [hbc] at ha
            dsimp only [optBind] at ha
            dsimp only [optBind, optCombine]
            rw [← ha]
        | some ab =>
          rw [hab] at ha
          dsimp only [optBind] at ha
          cases hbc : op b c with
          | none =>
            rw [hbc] at ha
            dsimp only [optBind] at ha
            dsimp only [optBind, optCombine]
            rw [ha]
          | some bc =>
            rw [hbc] at ha
            dsimp only [optBind] at ha
            dsimp only [optBind, optCombine]
            rw [ha]

/-- Canonical pointwise merge on `RawTree` (single structural recursion on `a`,
avoiding multi-arg `._unsafe_rec` auxiliaries). -/
@[expose] noncomputable def RawTree.merge {α : Type}
    (op : α → α → Option α) (a : RawTree α) :
    RawTree α → Option (RawTree α) :=
  match a with
  | .leaf => fun b => some b
  | .node l1 v1 r1 => fun b =>
    match b with
    | .leaf => some (.node l1 v1 r1)
    | .node l2 v2 r2 =>
      match optCombine op v1 v2 with
      | none => none
      | some v' =>
        match RawTree.merge op l1 l2 with
        | none => none
        | some l' =>
          match RawTree.merge op r1 r2 with
          | none => none
          | some r' => some (RawTree.make l' v' r')

theorem rawTree_merge_isCanon {α : Type} (op : α → α → Option α) :
    ∀ {a b ab : RawTree α},
      a.isCanon = true → b.isCanon = true →
      RawTree.merge op a b = some ab → ab.isCanon = true
  | .leaf, _, _, _, hb, h => by
    injection h with he
    rw [← he]
    exact hb
  | .node _ _ _, .leaf, _, ha, _, h => by
    injection h with he
    rw [← he]
    exact ha
  | .node l1 v1 r1, .node l2 v2 r2, ab, ha, hb, h => by
    dsimp only [RawTree.merge] at h
    cases hv : optCombine op v1 v2 with
    | none => rw [hv] at h; nomatch h
    | some v' =>
      rw [hv] at h
      cases hl : RawTree.merge op l1 l2 with
      | none => rw [hl] at h; nomatch h
      | some l' =>
        rw [hl] at h
        cases hr : RawTree.merge op r1 r2 with
        | none => rw [hr] at h; nomatch h
        | some r' =>
          rw [hr] at h
          injection h with he
          rw [← he]
          exact rawTree_make_isCanon v'
            (rawTree_merge_isCanon op
              (rawTree_isCanon_left ha) (rawTree_isCanon_left hb) hl)
            (rawTree_merge_isCanon op
              (rawTree_isCanon_right ha) (rawTree_isCanon_right hb) hr)

theorem rawTree_get_merge {α : Type} (op : α → α → Option α) :
    ∀ (a b ab : RawTree α) (k : Pos),
      RawTree.merge op a b = some ab →
      optCombine op (RawTree.get a k) (RawTree.get b k) =
        some (RawTree.get ab k)
  | .leaf, b, ab, k, h => by
    injection h with he
    rw [← he]
    cases RawTree.get b k <;> rfl
  | .node l1 v1 r1, .leaf, ab, k, h => by
    injection h with he
    rw [← he]
    cases RawTree.get (.node l1 v1 r1) k <;> rfl
  | .node l1 v1 r1, .node l2 v2 r2, ab, k, h => by
    dsimp only [RawTree.merge] at h
    cases hv : optCombine op v1 v2 with
    | none => rw [hv] at h; nomatch h
    | some v' =>
      rw [hv] at h
      cases hl : RawTree.merge op l1 l2 with
      | none => rw [hl] at h; nomatch h
      | some l' =>
        rw [hl] at h
        cases hr : RawTree.merge op r1 r2 with
        | none => rw [hr] at h; nomatch h
        | some r' =>
          rw [hr] at h
          injection h with he
          rw [← he, rawTree_get_make]
          cases k with
          | xH => exact hv
          | xO k' => exact rawTree_get_merge op l1 l2 l' k' hl
          | xI k' => exact rawTree_get_merge op r1 r2 r' k' hr

theorem rawTree_clash_of_merge_none {α : Type}
    (op : α → α → Option α) :
    ∀ (a b : RawTree α),
      RawTree.merge op a b = none →
      ∃ k : Pos, optCombine op (RawTree.get a k) (RawTree.get b k) = none
  | .leaf, _, h => by nomatch h
  | .node _ _ _, .leaf, h => by nomatch h
  | .node l1 v1 r1, .node l2 v2 r2, h => by
    dsimp only [RawTree.merge] at h
    cases hv : optCombine op v1 v2 with
    | none => exact ⟨.xH, hv⟩
    | some _ =>
      rw [hv] at h
      cases hl : RawTree.merge op l1 l2 with
      | none =>
        let ⟨k', hk⟩ := rawTree_clash_of_merge_none op l1 l2 hl
        exact ⟨.xO k', hk⟩
      | some _ =>
        rw [hl] at h
        cases hr : RawTree.merge op r1 r2 with
        | none =>
          let ⟨k', hk⟩ := rawTree_clash_of_merge_none op r1 r2 hr
          exact ⟨.xI k', hk⟩
        | some _ =>
          rw [hr] at h
          nomatch h

theorem rawTree_merge_none_of_clash {α : Type}
    (op : α → α → Option α) :
    ∀ (a b : RawTree α) (k : Pos),
      optCombine op (RawTree.get a k) (RawTree.get b k) = none →
      RawTree.merge op a b = none
  | .leaf, b, k, h => by
    have hL : RawTree.get (.leaf : RawTree α) k = none := by cases k <;> rfl
    rw [hL] at h
    cases hb : RawTree.get b k with
    | none => rw [hb] at h; nomatch h
    | some bv => rw [hb] at h; nomatch h
  | .node l1 v1 r1, .leaf, k, h => by
    have hL : RawTree.get (.leaf : RawTree α) k = none := by cases k <;> rfl
    rw [hL] at h
    cases ha : RawTree.get (.node l1 v1 r1) k with
    | none => rw [ha] at h; nomatch h
    | some av => rw [ha] at h; nomatch h
  | .node l1 v1 r1, .node l2 v2 r2, k, h => by
    dsimp only [RawTree.merge]
    cases k with
    | xH =>
      dsimp only [RawTree.get] at h
      rw [h]
    | xO k' =>
      dsimp only [RawTree.get] at h
      have hl := rawTree_merge_none_of_clash op l1 l2 k' h
      cases optCombine op v1 v2 with
      | none => rfl
      | some _ => rw [hl]
    | xI k' =>
      dsimp only [RawTree.get] at h
      have hr := rawTree_merge_none_of_clash op r1 r2 k' h
      cases optCombine op v1 v2 with
      | none => rfl
      | some _ =>
        cases RawTree.merge op l1 l2 with
        | none => rfl
        | some _ => rw [hr]

/-- Pointwise core projection over `RawTree`. -/
@[expose] noncomputable def RawTree.coreMap {α : Type}
    (coreFn : α → Option α) : RawTree α → RawTree α
  | .leaf => .leaf
  | .node l v r =>
    RawTree.make (RawTree.coreMap coreFn l) (optBind v coreFn)
      (RawTree.coreMap coreFn r)

theorem rawTree_coreMap_isCanon {α : Type} (coreFn : α → Option α) :
    ∀ t : RawTree α, (RawTree.coreMap coreFn t).isCanon = true
  | .leaf => rfl
  | .node l v r =>
    rawTree_make_isCanon (optBind v coreFn)
      (rawTree_coreMap_isCanon coreFn l)
      (rawTree_coreMap_isCanon coreFn r)

theorem rawTree_get_coreMap {α : Type} (coreFn : α → Option α) :
    ∀ (t : RawTree α) (k : Pos),
      RawTree.get (RawTree.coreMap coreFn t) k =
        optBind (RawTree.get t k) coreFn
  | .leaf, k => by cases k <;> rfl
  | .node l v r, k => by
    dsimp only [RawTree.coreMap]
    rw [rawTree_get_make]
    cases k with
    | xH => rfl
    | xO k' => exact rawTree_get_coreMap coreFn l k'
    | xI k' => exact rawTree_get_coreMap coreFn r k'

/-- Wrap a canonical `RawTree` into `Anneal.PTree.PTree` using decidable
`isCanon`. -/
@[expose] noncomputable def ptreeWrapCanon {α : Type} (ab : RawTree α) :
    Option (Anneal.PTree.PTree α) :=
  if h : ab.isCanon = true then some ⟨ab, h⟩ else none

private theorem ptreeWrapCanon_eq_some {α : Type} (ab : RawTree α)
    (h : ab.isCanon = true) :
    ptreeWrapCanon ab = some ⟨ab, h⟩ := by
  dsimp only [ptreeWrapCanon]
  exact dite_eq_left h

/-- Partial commutative merge on canonical `Anneal.PTree.PTree α`. -/
@[expose] noncomputable def ptreeMerge {α : Type} (alg : ElemResAlg α)
    (a b : Anneal.PTree.PTree α) : Option (Anneal.PTree.PTree α) :=
  optBind (RawTree.merge alg.op a.raw b.raw) ptreeWrapCanon

private theorem ptreeMerge_eq_none_of_raw {α : Type} (alg : ElemResAlg α)
    (a b : Anneal.PTree.PTree α)
    (h : RawTree.merge alg.op a.raw b.raw = none) :
    ptreeMerge alg a b = none := by
  dsimp only [ptreeMerge]
  rw [h]
  rfl

private theorem ptreeMerge_eq_some_of_raw {α : Type} (alg : ElemResAlg α)
    (a b : Anneal.PTree.PTree α) {ab : RawTree α}
    (h : RawTree.merge alg.op a.raw b.raw = some ab) :
    ptreeMerge alg a b = some ⟨ab, rawTree_merge_isCanon alg.op a.canon b.canon h⟩ := by
  dsimp only [ptreeMerge]
  rw [h]
  exact ptreeWrapCanon_eq_some ab (rawTree_merge_isCanon alg.op a.canon b.canon h)

private theorem ptreeMerge_raw_of_some {α : Type} (alg : ElemResAlg α)
    (a b r : Anneal.PTree.PTree α)
    (h : ptreeMerge alg a b = some r) :
    RawTree.merge alg.op a.raw b.raw = some r.raw := by
  dsimp only [ptreeMerge] at h
  cases hm : RawTree.merge alg.op a.raw b.raw with
  | none => rw [hm] at h; nomatch h
  | some ab =>
    rw [hm] at h
    dsimp only [optBind] at h
    rw [ptreeWrapCanon_eq_some ab (rawTree_merge_isCanon alg.op a.canon b.canon hm)] at h
    injection h with hEq
    rw [← hEq]

theorem ptree_merge_some_iff {α : Type} (alg : ElemResAlg α)
    (a b : Anneal.PTree.PTree α) :
    (ptreeMerge alg a b = none ∧ RawTree.merge alg.op a.raw b.raw = none) ∨
    (∃ ab : RawTree α, ∃ hCanon : ab.isCanon = true,
      ptreeMerge alg a b = some ⟨ab, hCanon⟩ ∧
      RawTree.merge alg.op a.raw b.raw = some ab) := by
  cases h : RawTree.merge alg.op a.raw b.raw with
  | none => exact Or.inl ⟨ptreeMerge_eq_none_of_raw alg a b h, rfl⟩
  | some ab =>
    exact Or.inr ⟨ab, rawTree_merge_isCanon alg.op a.canon b.canon h,
      ptreeMerge_eq_some_of_raw alg a b h, rfl⟩

/-- Pointwise core on `Anneal.PTree.PTree α`. -/
@[expose] noncomputable def ptreeCoreMap {α : Type} (alg : ElemResAlg α)
    (t : Anneal.PTree.PTree α) : Anneal.PTree.PTree α :=
  ⟨RawTree.coreMap alg.core t.raw, rawTree_coreMap_isCanon alg.core t.raw⟩

theorem ptree_merge_comm {α : Type} (alg : ElemResAlg α)
    (a b : Anneal.PTree.PTree α) : ptreeMerge alg a b = ptreeMerge alg b a := by
  cases ha : RawTree.merge alg.op a.raw b.raw with
  | none =>
    let ⟨k, hk⟩ := rawTree_clash_of_merge_none alg.op a.raw b.raw ha
    rw [optCombine_comm alg.op alg.op_comm] at hk
    have hb := rawTree_merge_none_of_clash alg.op b.raw a.raw k hk
    rw [ptreeMerge_eq_none_of_raw alg a b ha, ptreeMerge_eq_none_of_raw alg b a hb]
  | some abRaw =>
    cases hb : RawTree.merge alg.op b.raw a.raw with
    | none =>
      let ⟨k, hk⟩ := rawTree_clash_of_merge_none alg.op b.raw a.raw hb
      rw [optCombine_comm alg.op alg.op_comm] at hk
      have hc := rawTree_merge_none_of_clash alg.op a.raw b.raw k hk
      rw [hc] at ha
      nomatch ha
    | some baRaw =>
      have habC := rawTree_merge_isCanon alg.op a.canon b.canon ha
      have hbaC := rawTree_merge_isCanon alg.op b.canon a.canon hb
      have hEqRaw : abRaw = baRaw := by
        apply rawTree_eq_of_get abRaw baRaw habC hbaC
        intro k
        have h1 := rawTree_get_merge alg.op a.raw b.raw abRaw k ha
        have h2 := rawTree_get_merge alg.op b.raw a.raw baRaw k hb
        rw [optCombine_comm alg.op alg.op_comm] at h1
        rw [h1] at h2
        injection h2 with hEq
      rw [ptreeMerge_eq_some_of_raw alg a b ha, ptreeMerge_eq_some_of_raw alg b a hb]
      exact congrArg some (ptree_mk_eq hEqRaw)

theorem ptree_merge_assoc {α : Type} (alg : ElemResAlg α)
    (a b c : Anneal.PTree.PTree α) :
    optBind (ptreeMerge alg a b) (fun ab => ptreeMerge alg ab c) =
      optBind (ptreeMerge alg b c) (fun bc => ptreeMerge alg a bc) := by
  cases hab : RawTree.merge alg.op a.raw b.raw with
  | none =>
    let ⟨k, hk⟩ := rawTree_clash_of_merge_none alg.op a.raw b.raw hab
    rw [ptreeMerge_eq_none_of_raw alg a b hab]
    dsimp only [optBind]
    cases hbc : RawTree.merge alg.op b.raw c.raw with
    | none => rw [ptreeMerge_eq_none_of_raw alg b c hbc]
    | some bcRaw =>
      rw [ptreeMerge_eq_some_of_raw alg b c hbc]
      dsimp only [optBind]
      have hbcK := rawTree_get_merge alg.op b.raw c.raw bcRaw k hbc
      have hAssoc := optCombine_assoc alg.op alg.op_assoc
        (a.raw.get k) (b.raw.get k) (c.raw.get k)
      rw [hk] at hAssoc
      dsimp only [optBind] at hAssoc
      rw [hbcK] at hAssoc
      dsimp only [optBind] at hAssoc
      have haBc : RawTree.merge alg.op a.raw bcRaw = none :=
        rawTree_merge_none_of_clash alg.op a.raw bcRaw k hAssoc.symm
      rw [ptreeMerge_eq_none_of_raw alg a
        ⟨bcRaw, rawTree_merge_isCanon alg.op b.canon c.canon hbc⟩ haBc]
  | some abRaw =>
    cases hbc : RawTree.merge alg.op b.raw c.raw with
    | none =>
      let ⟨k, hk⟩ := rawTree_clash_of_merge_none alg.op b.raw c.raw hbc
      rw [ptreeMerge_eq_some_of_raw alg a b hab, ptreeMerge_eq_none_of_raw alg b c hbc]
      dsimp only [optBind]
      have habK := rawTree_get_merge alg.op a.raw b.raw abRaw k hab
      have hAssoc := optCombine_assoc alg.op alg.op_assoc
        (a.raw.get k) (b.raw.get k) (c.raw.get k)
      rw [hk] at hAssoc
      dsimp only [optBind] at hAssoc
      rw [habK] at hAssoc
      dsimp only [optBind] at hAssoc
      have habC : RawTree.merge alg.op abRaw c.raw = none :=
        rawTree_merge_none_of_clash alg.op abRaw c.raw k hAssoc
      rw [ptreeMerge_eq_none_of_raw alg
        ⟨abRaw, rawTree_merge_isCanon alg.op a.canon b.canon hab⟩ c habC]
    | some bcRaw =>
      rw [ptreeMerge_eq_some_of_raw alg a b hab, ptreeMerge_eq_some_of_raw alg b c hbc]
      dsimp only [optBind]
      cases habc1 : RawTree.merge alg.op abRaw c.raw with
      | none =>
        let ⟨k, hk⟩ := rawTree_clash_of_merge_none alg.op abRaw c.raw habc1
        have habK := rawTree_get_merge alg.op a.raw b.raw abRaw k hab
        have hbcK := rawTree_get_merge alg.op b.raw c.raw bcRaw k hbc
        have hAssoc := optCombine_assoc alg.op alg.op_assoc
          (a.raw.get k) (b.raw.get k) (c.raw.get k)
        rw [habK, hbcK] at hAssoc
        dsimp only [optBind] at hAssoc
        rw [hk] at hAssoc
        have haBc : RawTree.merge alg.op a.raw bcRaw = none :=
          rawTree_merge_none_of_clash alg.op a.raw bcRaw k hAssoc.symm
        rw [ptreeMerge_eq_none_of_raw alg
            ⟨abRaw, rawTree_merge_isCanon alg.op a.canon b.canon hab⟩ c habc1,
          ptreeMerge_eq_none_of_raw alg a
            ⟨bcRaw, rawTree_merge_isCanon alg.op b.canon c.canon hbc⟩ haBc]
      | some abc1 =>
        cases habc2 : RawTree.merge alg.op a.raw bcRaw with
        | none =>
          let ⟨k, hk⟩ := rawTree_clash_of_merge_none alg.op a.raw bcRaw habc2
          have habK := rawTree_get_merge alg.op a.raw b.raw abRaw k hab
          have hbcK := rawTree_get_merge alg.op b.raw c.raw bcRaw k hbc
          have hAssoc := optCombine_assoc alg.op alg.op_assoc
            (a.raw.get k) (b.raw.get k) (c.raw.get k)
          rw [habK, hbcK] at hAssoc
          dsimp only [optBind] at hAssoc
          rw [hk] at hAssoc
          have habC : RawTree.merge alg.op abRaw c.raw = none :=
            rawTree_merge_none_of_clash alg.op abRaw c.raw k hAssoc
          rw [habC] at habc1
          nomatch habc1
        | some abc2 =>
          rw [ptreeMerge_eq_some_of_raw alg
              ⟨abRaw, rawTree_merge_isCanon alg.op a.canon b.canon hab⟩ c habc1,
            ptreeMerge_eq_some_of_raw alg a
              ⟨bcRaw, rawTree_merge_isCanon alg.op b.canon c.canon hbc⟩ habc2]
          have hcAb := rawTree_merge_isCanon alg.op a.canon b.canon hab
          have hcBc := rawTree_merge_isCanon alg.op b.canon c.canon hbc
          have hc1 := rawTree_merge_isCanon alg.op hcAb c.canon habc1
          have hc2 := rawTree_merge_isCanon alg.op a.canon hcBc habc2
          have hEqRaw : abc1 = abc2 := by
            apply rawTree_eq_of_get abc1 abc2 hc1 hc2
            intro k
            have habK := rawTree_get_merge alg.op a.raw b.raw abRaw k hab
            have hbcK := rawTree_get_merge alg.op b.raw c.raw bcRaw k hbc
            have h1K := rawTree_get_merge alg.op abRaw c.raw abc1 k habc1
            have h2K := rawTree_get_merge alg.op a.raw bcRaw abc2 k habc2
            have hAssoc := optCombine_assoc alg.op alg.op_assoc
              (a.raw.get k) (b.raw.get k) (c.raw.get k)
            rw [habK, hbcK] at hAssoc
            dsimp only [optBind] at hAssoc
            rw [h1K, h2K] at hAssoc
            injection hAssoc with hEq
          exact congrArg some (ptree_mk_eq hEqRaw)

/-- Constructive unbounded `ResPCM (Anneal.PTree.PTree α)` instance over
`ElemResAlg α` (`0` `Classical.choice`, `0` `funext`, `0` `._unsafe_rec`). -/
@[expose] noncomputable def ptreeResPCM {α : Type} (alg : ElemResAlg α) :
    ResPCM (Anneal.PTree.PTree α) where
  unit := Anneal.PTree.PTree.empty
  op := ptreeMerge alg
  core := fun t => some (ptreeCoreMap alg t)
  op_comm := ptree_merge_comm alg
  op_assoc := ptree_merge_assoc alg
  unit_left a := by
    have hm : RawTree.merge alg.op Anneal.PTree.PTree.empty.raw a.raw = some a.raw := rfl
    rw [ptreeMerge_eq_some_of_raw alg Anneal.PTree.PTree.empty a hm]
  core_unit := rfl
  core_self a ca hCore := by
    injection hCore with hCa
    rw [← hCa]
    cases hm : RawTree.merge alg.op (ptreeCoreMap alg a).raw a.raw with
    | none =>
      let ⟨k, hk⟩ := rawTree_clash_of_merge_none alg.op
        (RawTree.coreMap alg.core a.raw) a.raw hm
      rw [rawTree_get_coreMap] at hk
      cases hGet : RawTree.get a.raw k with
      | none =>
        rw [hGet] at hk
        nomatch hk
      | some av =>
        rw [hGet] at hk
        dsimp only [optBind] at hk
        cases hCv : alg.core av with
        | none => rw [hCv] at hk; nomatch hk
        | some cav =>
          rw [hCv] at hk
          dsimp only [optCombine] at hk
          rw [alg.core_self av cav hCv] at hk
          nomatch hk
    | some outRaw =>
      have hcOut := rawTree_merge_isCanon alg.op
        (ptreeCoreMap alg a).canon a.canon hm
      have hEqRaw : outRaw = a.raw := by
        apply rawTree_eq_of_get outRaw a.raw hcOut a.canon
        intro k
        have hM := rawTree_get_merge alg.op (ptreeCoreMap alg a).raw
          a.raw outRaw k hm
        dsimp only [ptreeCoreMap] at hM
        rw [rawTree_get_coreMap] at hM
        cases hGet : RawTree.get a.raw k with
        | none =>
          rw [hGet] at hM
          injection hM with hEq
          exact hEq.symm
        | some av =>
          rw [hGet] at hM
          dsimp only [optBind] at hM
          cases hCv : alg.core av with
          | none =>
            rw [hCv] at hM
            injection hM with hEq
            exact hEq.symm
          | some cav =>
            rw [hCv] at hM
            dsimp only [optCombine] at hM
            rw [alg.core_self av cav hCv] at hM
            injection hM with hEq
            exact hEq.symm
      rw [ptreeMerge_eq_some_of_raw alg (ptreeCoreMap alg a) a hm]
      exact congrArg some (ptree_mk_eq hEqRaw)
  core_idemp a ca hCore := by
    injection hCore with hCa
    rw [← hCa]
    apply congrArg some
    apply ptree_eq_of_get
    intro k
    dsimp only [ptreeCoreMap, Anneal.PTree.PTree.get]
    rw [rawTree_get_coreMap, rawTree_get_coreMap]
    cases hGet : RawTree.get a.raw k with
    | none => rfl
    | some av =>
      dsimp only [optBind]
      cases hCv : alg.core av with
      | none => rfl
      | some cav =>
        dsimp only [optBind]
        exact alg.core_idemp av cav hCv
  core_mono a b ab ca hab hca := by
    injection hca with hCaEq
    rw [← hCaEq]
    refine ⟨ptreeCoreMap alg ab, rfl, ptreeCoreMap alg ab, ?_⟩
    have hmAb := ptreeMerge_raw_of_some alg a b ab hab
    cases hAbMk : ab with
    | mk abRaw hAbCanon =>
      rw [hAbMk] at hmAb
      dsimp only [ptreeCoreMap]
      cases hm : RawTree.merge alg.op (RawTree.coreMap alg.core a.raw)
          (RawTree.coreMap alg.core abRaw) with
      | none =>
        let ⟨k, hk⟩ := rawTree_clash_of_merge_none alg.op
          (RawTree.coreMap alg.core a.raw) (RawTree.coreMap alg.core abRaw) hm
        rw [rawTree_get_coreMap, rawTree_get_coreMap] at hk
        have hAbK := rawTree_get_merge alg.op a.raw b.raw abRaw k hmAb
        cases hA : RawTree.get a.raw k with
        | none =>
          rw [hA] at hk
          dsimp only [optBind] at hk
          cases hG : RawTree.get abRaw k with
          | none => rw [hG] at hk; nomatch hk
          | some abv =>
            rw [hG] at hk
            dsimp only [optBind] at hk
            cases hC : alg.core abv with
            | none => rw [hC] at hk; nomatch hk
            | some cab => rw [hC] at hk; nomatch hk
        | some av =>
          rw [hA] at hk hAbK
          dsimp only [optBind] at hk
          cases hCa : alg.core av with
          | none =>
            rw [hCa] at hk
            dsimp only [optCombine] at hk
            cases hG : RawTree.get abRaw k with
            | none => rw [hG] at hk; nomatch hk
            | some abv =>
              rw [hG] at hk
              dsimp only [optBind] at hk
              cases hC : alg.core abv with
              | none => rw [hC] at hk; nomatch hk
              | some cab => rw [hC] at hk; nomatch hk
          | some cav =>
            rw [hCa] at hk
            cases hB : RawTree.get b.raw k with
            | none =>
              rw [hB] at hAbK
              injection hAbK with hAbEqK
              rw [← hAbEqK] at hk
              dsimp only [optBind] at hk
              rw [hCa] at hk
              dsimp only [optCombine] at hk
              rw [alg.core_self cav cav (alg.core_idemp av cav hCa)] at hk
              nomatch hk
            | some bv =>
              rw [hB] at hAbK
              dsimp only [optCombine] at hAbK
              cases hOp : alg.op av bv with
              | none => rw [hOp] at hAbK; nomatch hAbK
              | some abv =>
                rw [hOp] at hAbK
                injection hAbK with hAbEqK
                rw [← hAbEqK] at hk
                dsimp only [optBind] at hk
                let ⟨cabv, hCabv, hJoin⟩ := alg.core_mono_self av bv abv cav hOp hCa
                rw [hCabv] at hk
                dsimp only [optCombine] at hk
                rw [hJoin] at hk
                nomatch hk
      | some outRaw =>
        have hcOut := rawTree_merge_isCanon alg.op
          (rawTree_coreMap_isCanon alg.core a.raw)
          (rawTree_coreMap_isCanon alg.core abRaw) hm
        have hcCab := rawTree_coreMap_isCanon alg.core abRaw
        have hEqRaw : outRaw = RawTree.coreMap alg.core abRaw := by
          apply rawTree_eq_of_get outRaw (RawTree.coreMap alg.core abRaw) hcOut hcCab
          intro k
          have hM := rawTree_get_merge alg.op
            (RawTree.coreMap alg.core a.raw)
            (RawTree.coreMap alg.core abRaw) outRaw k hm
          rw [rawTree_get_coreMap, rawTree_get_coreMap] at hM
          change RawTree.get outRaw k = RawTree.get (RawTree.coreMap alg.core abRaw) k
          rw [rawTree_get_coreMap]
          have hAbK := rawTree_get_merge alg.op a.raw b.raw abRaw k hmAb
          cases hA : RawTree.get a.raw k with
          | none =>
            rw [hA] at hM
            dsimp only [optBind] at hM
            cases hAb : RawTree.get abRaw k with
            | none =>
              rw [hAb] at hM
              dsimp only [optBind, optCombine] at hM
              dsimp only [optBind]
              injection hM with hEq
              exact hEq.symm
            | some abv =>
              rw [hAb] at hM
              dsimp only [optBind] at hM
              dsimp only [optBind]
              cases hCabv : alg.core abv with
              | none =>
                rw [hCabv] at hM
                dsimp only [optCombine] at hM
                injection hM with hEq
                exact hEq.symm
              | some cabv =>
                rw [hCabv] at hM
                dsimp only [optCombine] at hM
                injection hM with hEq
                exact hEq.symm
          | some av =>
            rw [hA] at hM hAbK
            dsimp only [optBind] at hM
            cases hCa : alg.core av with
            | none =>
              rw [hCa] at hM
              cases hAb : RawTree.get abRaw k with
              | none =>
                rw [hAb] at hM
                dsimp only [optBind, optCombine] at hM
                dsimp only [optBind]
                injection hM with hEq
                exact hEq.symm
              | some abv =>
                rw [hAb] at hM
                dsimp only [optBind] at hM
                dsimp only [optBind]
                cases hCabv : alg.core abv with
                | none =>
                  rw [hCabv] at hM
                  dsimp only [optCombine] at hM
                  injection hM with hEq
                  exact hEq.symm
                | some cabv =>
                  rw [hCabv] at hM
                  dsimp only [optCombine] at hM
                  injection hM with hEq
                  exact hEq.symm
            | some cav =>
              rw [hCa] at hM
              cases hB : RawTree.get b.raw k with
              | none =>
                rw [hB] at hAbK
                injection hAbK with hAbEqK
                rw [← hAbEqK] at hM
                rw [← hAbEqK]
                dsimp only [optBind] at hM
                dsimp only [optBind]
                rw [hCa] at hM
                rw [hCa]
                dsimp only [optCombine] at hM
                rw [alg.core_self cav cav (alg.core_idemp av cav hCa)] at hM
                injection hM with hEq
                exact hEq.symm
              | some bv =>
                rw [hB] at hAbK
                dsimp only [optCombine] at hAbK
                cases hOp : alg.op av bv with
                | none => rw [hOp] at hAbK; nomatch hAbK
                | some abv =>
                  rw [hOp] at hAbK
                  injection hAbK with hAbEqK
                  rw [← hAbEqK] at hM
                  rw [← hAbEqK]
                  dsimp only [optBind] at hM
                  dsimp only [optBind]
                  let ⟨cabv, hCabv, hJoin⟩ := alg.core_mono_self av bv abv cav hOp hCa
                  rw [hCabv] at hM
                  rw [hCabv]
                  dsimp only [optCombine] at hM
                  rw [hJoin] at hM
                  injection hM with hEq
                  exact hEq.symm
        rw [ptreeMerge_eq_some_of_raw alg
          ⟨RawTree.coreMap alg.core a.raw, rawTree_coreMap_isCanon alg.core a.raw⟩
          ⟨RawTree.coreMap alg.core abRaw, rawTree_coreMap_isCanon alg.core abRaw⟩ hm]
        exact congrArg some (ptree_mk_eq hEqRaw)

/-- Singleton merge helper: if `k1 ≠ k2` or `alg.op a b = some ab`, singletons
compose cleanly in `ptreeResPCM alg`. -/
theorem ptree_singleton_merge_ne {α : Type} (alg : ElemResAlg α)
    {k1 k2 : Pos} (hNe : k1 ≠ k2) (a b : α) :
    (ptreeResPCM alg).op (Anneal.PTree.PTree.singleton k1 a) (Anneal.PTree.PTree.singleton k2 b) =
      some ((Anneal.PTree.PTree.singleton k1 a).set k2 b) := by
  dsimp only [ptreeResPCM]
  cases hm : RawTree.merge alg.op (Anneal.PTree.PTree.singleton k1 a).raw
      (Anneal.PTree.PTree.singleton k2 b).raw with
  | none =>
    let ⟨q, hq⟩ := rawTree_clash_of_merge_none alg.op
      (Anneal.PTree.PTree.singleton k1 a).raw (Anneal.PTree.PTree.singleton k2 b).raw hm
    cases hq1 : Pos.beq k1 q with
    | true =>
      have hk1 := pos_eq_of_beq hq1
      rw [← hk1] at hq
      have hG2 : RawTree.get (Anneal.PTree.PTree.singleton k2 b).raw k1 = none := by
        change (Anneal.PTree.PTree.empty.set k2 b).get k1 = none
        rw [ptree_get_set_other _ _ _ _ hNe.symm]
        exact ptree_get_empty k1
      rw [hG2] at hq
      cases hG1 : RawTree.get (Anneal.PTree.PTree.singleton k1 a).raw k1 with
      | none => rw [hG1] at hq; nomatch hq
      | some _ => rw [hG1] at hq; nomatch hq
    | false =>
      have hNe1 : k1 ≠ q := fun he => by
        rw [he, posBeq_refl] at hq1
        nomatch hq1
      have hG1 : RawTree.get (Anneal.PTree.PTree.singleton k1 a).raw q = none := by
        change (Anneal.PTree.PTree.empty.set k1 a).get q = none
        rw [ptree_get_set_other _ _ _ _ hNe1]
        exact ptree_get_empty q
      rw [hG1] at hq
      cases hG2 : RawTree.get (Anneal.PTree.PTree.singleton k2 b).raw q with
      | none => rw [hG2] at hq; nomatch hq
      | some _ => rw [hG2] at hq; nomatch hq
  | some outRaw =>
    have hcOut := rawTree_merge_isCanon alg.op
      (Anneal.PTree.PTree.singleton k1 a).canon
      (Anneal.PTree.PTree.singleton k2 b).canon hm
    have hEqRaw : outRaw = ((Anneal.PTree.PTree.singleton k1 a).set k2 b).raw := by
      apply rawTree_eq_of_get outRaw ((Anneal.PTree.PTree.singleton k1 a).set k2 b).raw
        hcOut ((Anneal.PTree.PTree.singleton k1 a).set k2 b).canon
      intro q
      have hM := rawTree_get_merge alg.op
        (Anneal.PTree.PTree.singleton k1 a).raw (Anneal.PTree.PTree.singleton k2 b).raw outRaw q hm
      cases hq1 : Pos.beq k1 q with
      | true =>
        have hk1 := pos_eq_of_beq hq1
        rw [← hk1] at hM
        rw [← hk1]
        have hS1 : RawTree.get (Anneal.PTree.PTree.singleton k1 a).raw k1 = some a := by
          change (Anneal.PTree.PTree.empty.set k1 a).get k1 = some a
          exact ptree_get_set_same _ _ _
        have hS2 : RawTree.get (Anneal.PTree.PTree.singleton k2 b).raw k1 = none := by
          change (Anneal.PTree.PTree.empty.set k2 b).get k1 = none
          rw [ptree_get_set_other _ _ _ _ hNe.symm]
          exact ptree_get_empty k1
        have hSOut : RawTree.get ((Anneal.PTree.PTree.singleton k1 a).set k2 b).raw k1 = some a := by
          change ((Anneal.PTree.PTree.singleton k1 a).set k2 b).get k1 = some a
          rw [ptree_get_set_other _ _ _ _ hNe.symm]
          exact ptree_get_set_same _ _ _
        rw [hS1, hS2] at hM
        injection hM with hEq
        rw [hSOut, hEq]
      | false =>
        have hNe1 : k1 ≠ q := fun he => by
          rw [he, posBeq_refl] at hq1
          nomatch hq1
        have hS1 : RawTree.get (Anneal.PTree.PTree.singleton k1 a).raw q = none := by
          change (Anneal.PTree.PTree.empty.set k1 a).get q = none
          rw [ptree_get_set_other _ _ _ _ hNe1]
          exact ptree_get_empty q
        cases hq2 : Pos.beq k2 q with
        | true =>
          have hk2 := pos_eq_of_beq hq2
          rw [← hk2] at hM hS1
          rw [← hk2]
          have hS2 : RawTree.get (Anneal.PTree.PTree.singleton k2 b).raw k2 = some b := by
            change (Anneal.PTree.PTree.empty.set k2 b).get k2 = some b
            exact ptree_get_set_same _ _ _
          have hSOut : RawTree.get ((Anneal.PTree.PTree.singleton k1 a).set k2 b).raw k2 = some b := by
            change ((Anneal.PTree.PTree.singleton k1 a).set k2 b).get k2 = some b
            exact ptree_get_set_same _ _ _
          rw [hS1, hS2] at hM
          injection hM with hEq
          rw [hSOut, hEq]
        | false =>
          have hNe2 : k2 ≠ q := fun he => by
            rw [he, posBeq_refl] at hq2
            nomatch hq2
          have hS2 : RawTree.get (Anneal.PTree.PTree.singleton k2 b).raw q = none := by
            change (Anneal.PTree.PTree.empty.set k2 b).get q = none
            rw [ptree_get_set_other _ _ _ _ hNe2]
            exact ptree_get_empty q
          have hSOut : RawTree.get ((Anneal.PTree.PTree.singleton k1 a).set k2 b).raw q = none := by
            change ((Anneal.PTree.PTree.singleton k1 a).set k2 b).get q = none
            rw [ptree_get_set_other _ _ _ _ hNe2]
            change (Anneal.PTree.PTree.empty.set k1 a).get q = none
            rw [ptree_get_set_other _ _ _ _ hNe1]
            exact ptree_get_empty q
          rw [hS1, hS2] at hM
          injection hM with hEq
          rw [hSOut, hEq]
    rw [ptreeMerge_eq_some_of_raw alg
      (Anneal.PTree.PTree.singleton k1 a) (Anneal.PTree.PTree.singleton k2 b) hm]
    exact congrArg some (ptree_mk_eq hEqRaw)

/-! ## 2. Collision-Free Unbounded Key Encoding (`(frameId, row)` → `Pos`) -/

/-- Prefix-free injective pairing over `Pos`
(`0` `/`, `0` `%`, `0` `._unsafe_rec`). -/
@[expose] noncomputable def encodePairPos (p : Pos) : Pos → Pos :=
  match p with
  | .xH => fun q => .xI q
  | .xO p' => fun q => .xO (.xO (encodePairPos p' q))
  | .xI p' => fun q => .xO (.xI (encodePairPos p' q))

theorem encodePairPos_inj :
    ∀ {p₁ p₂ q₁ q₂ : Pos},
      encodePairPos p₁ q₁ = encodePairPos p₂ q₂ → p₁ = p₂ ∧ q₁ = q₂
  | .xH, .xH, _, _, h => by
    dsimp only [encodePairPos] at h
    injection h with hq
    exact ⟨rfl, hq⟩
  | .xH, .xO _, _, _, h => by dsimp only [encodePairPos] at h; nomatch h
  | .xH, .xI _, _, _, h => by dsimp only [encodePairPos] at h; nomatch h
  | .xO _, .xH, _, _, h => by dsimp only [encodePairPos] at h; nomatch h
  | .xI _, .xH, _, _, h => by dsimp only [encodePairPos] at h; nomatch h
  | .xO _, .xI _, _, _, h => by
    dsimp only [encodePairPos] at h
    injection h with h1
    nomatch h1
  | .xI _, .xO _, _, _, h => by
    dsimp only [encodePairPos] at h
    injection h with h1
    nomatch h1
  | .xO p₁', .xO p₂', q₁, q₂, h => by
    dsimp only [encodePairPos] at h
    injection h with h1
    injection h1 with h2
    let ⟨hp, hq⟩ := encodePairPos_inj h2
    exact ⟨congrArg Pos.xO hp, hq⟩
  | .xI p₁', .xI p₂', q₁, q₂, h => by
    dsimp only [encodePairPos] at h
    injection h with h1
    injection h1 with h2
    let ⟨hp, hq⟩ := encodePairPos_inj h2
    exact ⟨congrArg Pos.xI hp, hq⟩

/-- Unbounded scoreboard slot key for `frameId` (`.xO` namespace). -/
@[expose] noncomputable def tagPubKey (frameId : Nat) : Pos :=
  .xO (natToPos frameId)

/-- Unbounded row-pin key for `(frameId, row)` (`.xI` namespace). -/
@[expose] noncomputable def tagRowPinKey (frameId row : Nat) : Pos :=
  .xI (encodePairPos (natToPos frameId) (natToPos row))

theorem tagPubKey_inj {f1 f2 : Nat} (h : tagPubKey f1 = tagPubKey f2) :
    f1 = f2 := by
  dsimp only [tagPubKey] at h
  injection h with hPos
  exact natToPos_inj hPos

theorem tagRowPinKey_inj {f1 r1 f2 r2 : Nat}
    (h : tagRowPinKey f1 r1 = tagRowPinKey f2 r2) :
    f1 = f2 ∧ r1 = r2 := by
  dsimp only [tagRowPinKey] at h
  injection h with hPair
  let ⟨hfPos, hrPos⟩ := encodePairPos_inj hPair
  exact ⟨natToPos_inj hfPos, natToPos_inj hrPos⟩

theorem tagPubKey_ne_tagRowPinKey (f1 f2 row : Nat) :
    tagPubKey f1 ≠ tagRowPinKey f2 row := by
  intro h
  dsimp only [tagPubKey, tagRowPinKey] at h
  nomatch h

/-! ## 3. `SlotElem` Algebra: Authoritative Monotone Prefix + `SpatialPinMode` -/

/-- Slot-level carrier elements combining authoritative/snapshot monotone
scoreboard state (`.pub`) and 3-mode row spatial pins (`.pin`). -/
inductive SlotElem where
  | pub (hasAuth : Bool) (poisoned : Bool) (row : Nat)
  | pin (mode : SpatialPinMode) (ver : Nat)

/-- Boolean implication helper `a → b` (`0` `boolLe` prelude issue). -/
@[expose] def boolLe (a b : Bool) : Bool := !a || b

/-- Element merge on `SlotElem`:
- Authoritative writer tokens (`hasAuth = true`) are exclusive.
- Any snapshot token composes monotonically via `(p1 || p2, natMax r1 r2)`.
- Snapshot tokens compose with authority iff `frag ≤ auth` (`SlotStateLe`).
- `.pin .readOnly v` is idempotent and freely duplicable at matching version;
  `.uninit` and `.readWrite` are exclusive. -/
@[expose] def slotElemOp : SlotElem → SlotElem → Option SlotElem
  | .pub true _ _, .pub true _ _ => none
  | .pub true pA rA, .pub false pF rF =>
    if Bool.and (boolLe pF pA) (Nat.ble rF rA) then
      some (.pub true pA rA)
    else
      none
  | .pub false pF rF, .pub true pA rA =>
    if Bool.and (boolLe pF pA) (Nat.ble rF rA) then
      some (.pub true pA rA)
    else
      none
  | .pub false p1 r1, .pub false p2 r2 =>
    some (.pub false (p1 || p2) (natMax r1 r2))
  | .pin .readOnly v1, .pin .readOnly v2 =>
    if Nat.beq v1 v2 then some (.pin .readOnly v1) else none
  | _, _ => none

/-- Core projection on `SlotElem`:
- `.pub _ p r ↦ some (.pub false p r)` (drops exclusive auth, preserves witness)
- `.pin .readOnly v ↦ some (.pin .readOnly v)` (duplicable read-only pin)
- `.pin (.uninit | .readWrite) _ ↦ none` (exclusive write modes drop out). -/
@[expose] def slotElemCore : SlotElem → Option SlotElem
  | .pub _ p r => some (.pub false p r)
  | .pin .readOnly v => some (.pin .readOnly v)
  | .pin .uninit _ => none
  | .pin .readWrite _ => none

private theorem boolImplies_refl (b : Bool) : boolLe b b = true := by
  cases b <;> rfl

private theorem boolImplies_trans {a b c : Bool}
    (h1 : boolLe a b = true) (h2 : boolLe b c = true) :
    boolLe a c = true := by
  cases a <;> cases b <;> cases c <;>
    first | rfl | exact Bool.noConfusion h1 | exact Bool.noConfusion h2

private theorem natBle_refl (n : Nat) : Nat.ble n n = true :=
  Nat.ble_eq_true_of_le (Nat.le_refl n)

private theorem natBeq_refl_pf : ∀ n : Nat, Nat.beq n n = true
  | 0 => rfl
  | n + 1 => natBeq_refl_pf n

private theorem natBeq_eq_pf : ∀ {a b : Nat}, Nat.beq a b = true → a = b
  | 0, 0, _ => rfl
  | 0, _ + 1, h => Bool.noConfusion h
  | _ + 1, 0, h => Bool.noConfusion h
  | _ + 1, _ + 1, h => congrArg Nat.succ (natBeq_eq_pf h)

private theorem natMax_lub {a b c : Nat} (ha : a ≤ c) (hb : b ≤ c) :
    natMax a b ≤ c := by
  dsimp only [natMax]
  cases Nat.ble a b with
  | true => exact hb
  | false => exact ha

private theorem le_natMax_right (a b : Nat) : b ≤ natMax a b := by
  dsimp only [natMax]
  cases h : Nat.ble a b with
  | true => exact Nat.le_refl b
  | false =>
    cases Nat.lt_or_ge b a with
    | inl hLt => exact Nat.le_of_lt hLt
    | inr hGe =>
      have hT := Nat.ble_eq_true_of_le hGe
      rw [hT] at h
      nomatch h

private theorem natMax_comm (a b : Nat) : natMax a b = natMax b a :=
  Nat.le_antisymm
    (natMax_lub (le_natMax_right b a) (le_natMax_left b a))
    (natMax_lub (le_natMax_right a b) (le_natMax_left a b))

private theorem natMax_assoc (a b c : Nat) :
    natMax (natMax a b) c = natMax a (natMax b c) := by
  apply Nat.le_antisymm
  · exact natMax_lub
      (natMax_lub (le_natMax_left a (natMax b c))
        (Nat.le_trans (le_natMax_left b c) (le_natMax_right a (natMax b c))))
      (Nat.le_trans (le_natMax_right b c) (le_natMax_right a (natMax b c)))
  · exact natMax_lub
      (Nat.le_trans (le_natMax_left a b) (le_natMax_left (natMax a b) c))
      (natMax_lub
        (Nat.le_trans (le_natMax_right a b) (le_natMax_left (natMax a b) c))
        (le_natMax_right (natMax a b) c))

private theorem natMax_idem (a : Nat) : natMax a a = a :=
  natMax_eq_right (Nat.le_refl a)

private theorem boolOr_comm (a b : Bool) : (a || b) = (b || a) := by
  cases a <;> cases b <;> rfl

private theorem boolOr_assoc (a b c : Bool) : ((a || b) || c) = (a || (b || c)) := by
  cases a <;> cases b <;> cases c <;> rfl

private theorem boolOr_idem (a : Bool) : (a || a) = a := by
  cases a <;> rfl

theorem slotElemOp_comm (a b : SlotElem) :
    slotElemOp a b = slotElemOp b a := by
  cases a with
  | pub authA pA rA =>
    cases b with
    | pub authB pB rB =>
      cases authA <;> cases authB
      · dsimp only [slotElemOp]
        rw [boolOr_comm pA pB, natMax_comm rA rB]
      · rfl
      · rfl
      · rfl
    | pin mB _ => cases authA <;> cases mB <;> rfl
  | pin mA vA =>
    cases b with
    | pub authB _ _ => cases mA <;> cases authB <;> rfl
    | pin mB vB =>
      cases mA <;> cases mB
      · rfl
      · rfl
      · rfl
      · rfl
      · dsimp only [slotElemOp]
        cases h1 : Nat.beq vA vB with
        | true =>
          have hv := natBeq_eq_pf h1
          rw [hv, natBeq_refl_pf]
        | false =>
          cases h2 : Nat.beq vB vA with
          | true =>
            have hv := natBeq_eq_pf h2
            rw [hv, natBeq_refl_pf] at h1
            nomatch h1
          | false => rfl
      · rfl
      · rfl
      · rfl
      · rfl

private theorem boolOr_le_iff (pA p1 p2 : Bool) :
    boolLe (p1 || p2) pA = (boolLe p1 pA && boolLe p2 pA) := by
  cases pA <;> cases p1 <;> cases p2 <;> rfl

private theorem ble_natMax_iff (rA r1 r2 : Nat) :
    Nat.ble (natMax r1 r2) rA = (Nat.ble r1 rA && Nat.ble r2 rA) := by
  cases h1 : Nat.ble r1 rA with
  | false =>
    cases hJ : Nat.ble (natMax r1 r2) rA with
    | false => rfl
    | true =>
      have hLe : r1 ≤ rA :=
        Nat.le_trans (le_natMax_left r1 r2) (Nat.le_of_ble_eq_true hJ)
      rw [Nat.ble_eq_true_of_le hLe] at h1
      nomatch h1
  | true =>
    cases h2 : Nat.ble r2 rA with
    | false =>
      cases hJ : Nat.ble (natMax r1 r2) rA with
      | false => rfl
      | true =>
        have hLe : r2 ≤ rA :=
          Nat.le_trans (le_natMax_right r1 r2) (Nat.le_of_ble_eq_true hJ)
        rw [Nat.ble_eq_true_of_le hLe] at h2
        nomatch h2
    | true =>
      exact Nat.ble_eq_true_of_le
        (natMax_lub (Nat.le_of_ble_eq_true h1) (Nat.le_of_ble_eq_true h2))

private theorem pub_compat_join {pA p1 p2 : Bool} {rA r1 r2 : Nat} :
    (Bool.and (boolLe p1 pA) (Nat.ble r1 rA) &&
      Bool.and (boolLe p2 pA) (Nat.ble r2 rA)) =
    Bool.and (boolLe (p1 || p2) pA) (Nat.ble (natMax r1 r2) rA) := by
  rw [boolOr_le_iff, ble_natMax_iff]
  cases boolLe p1 pA <;> cases boolLe p2 pA <;>
    cases Nat.ble r1 rA <;> cases Nat.ble r2 rA <;> rfl

private theorem slotElemOp_pub_pin (auth p : Bool) (r : Nat)
    (m : SpatialPinMode) (v : Nat) :
    slotElemOp (.pub auth p r) (.pin m v) = none := by
  cases auth <;> cases m <;> rfl

private theorem slotElemOp_pin_pub (m : SpatialPinMode) (v : Nat)
    (auth p : Bool) (r : Nat) :
    slotElemOp (.pin m v) (.pub auth p r) = none := by
  cases m <;> cases auth <;> rfl

private theorem slotElemOp_pub_pub_not_pin (authA pA : Bool) (rA : Nat)
    (authB pB : Bool) (rB : Nat) (m : SpatialPinMode) (v : Nat) :
    slotElemOp (.pub authA pA rA) (.pub authB pB rB) = some (.pin m v) → False := by
  intro h
  cases authA <;> cases authB <;> dsimp only [slotElemOp] at h
  · nomatch h
  · cases hF : Bool.and (boolLe pA pB) (Nat.ble rA rB) <;> rw [hF] at h <;> nomatch h
  · cases hF : Bool.and (boolLe pB pA) (Nat.ble rB rA) <;> rw [hF] at h <;> nomatch h
  · nomatch h

private theorem slotElemOp_pin_pin_not_pub (mA : SpatialPinMode) (vA : Nat)
    (mB : SpatialPinMode) (vB : Nat) (auth p : Bool) (r : Nat) :
    slotElemOp (.pin mA vA) (.pin mB vB) = some (.pub auth p r) → False := by
  intro h
  cases mA <;> cases mB <;> dsimp only [slotElemOp] at h
  · nomatch h
  · nomatch h
  · nomatch h
  · nomatch h
  · cases hE : Nat.beq vA vB <;> rw [hE] at h <;> nomatch h
  · nomatch h
  · nomatch h
  · nomatch h
  · nomatch h

private theorem ite_true_eq_true {α : Type} (t e : α) :
    (if true = true then t else e) = t := rfl

private theorem ite_false_eq_true {α : Type} (t e : α) :
    (if false = true then t else e) = e := rfl

private theorem pin_pin_assoc (mA mB mC : SpatialPinMode) (vA vB vC : Nat) :
    optBind (slotElemOp (.pin mA vA) (.pin mB vB))
      (fun ab => slotElemOp ab (.pin mC vC)) =
    optBind (slotElemOp (.pin mB vB) (.pin mC vC))
      (fun bc => slotElemOp (.pin mA vA) bc) := by
  cases mB with
  | uninit => cases mA <;> cases mC <;> rfl
  | readWrite => cases mA <;> cases mC <;> rfl
  | readOnly =>
    cases mA with
    | uninit =>
      cases mC with
      | uninit => rfl
      | readWrite => rfl
      | readOnly =>
        dsimp only [slotElemOp]
        cases Nat.beq vB vC <;> rfl
    | readWrite =>
      cases mC with
      | uninit => rfl
      | readWrite => rfl
      | readOnly =>
        dsimp only [slotElemOp]
        cases Nat.beq vB vC <;> rfl
    | readOnly =>
      cases mC with
      | uninit =>
        dsimp only [slotElemOp]
        cases Nat.beq vA vB <;> rfl
      | readWrite =>
        dsimp only [slotElemOp]
        cases Nat.beq vA vB <;> rfl
      | readOnly =>
        dsimp only [slotElemOp]
        cases h1 : Nat.beq vA vB with
        | false =>
          dsimp only [optBind]
          cases h2 : Nat.beq vB vC with
          | false => rfl
          | true =>
            rw [natBeq_eq_pf h2] at h1
            rw [natBeq_eq_pf h2, ite_true_eq_true, ite_false_eq_true]
            dsimp only [optBind, slotElemOp]
            rw [h1]
            rw [ite_false_eq_true]
        | true =>
          rw [ite_true_eq_true, natBeq_eq_pf h1]
          dsimp only [optBind, slotElemOp]
          cases h2 : Nat.beq vB vC with
          | false => rw [ite_false_eq_true]
          | true =>
            rw [ite_true_eq_true]
            dsimp only [optBind, slotElemOp]
            rw [natBeq_refl_pf, ite_true_eq_true]

theorem slotElemOp_assoc (a b c : SlotElem) :
    optBind (slotElemOp a b) (fun ab => slotElemOp ab c) =
      optBind (slotElemOp b c) (fun bc => slotElemOp a bc) := by
  cases a with
  | pub authA pA rA =>
    cases b with
    | pub authB pB rB =>
      cases c with
      | pub authC pC rC =>
        cases authA <;> cases authB <;> cases authC
        · dsimp only [slotElemOp, optBind]
          rw [boolOr_assoc pA pB pC, natMax_assoc rA rB rC]
        · dsimp only [slotElemOp, optBind]
          cases h2 : Bool.and (boolLe pB pC) (Nat.ble rB rC) with
          | false =>
            have hc : Bool.and (boolLe (pA || pB) pC) (Nat.ble (natMax rA rB) rC) = false := by
              have hJ := @pub_compat_join pC pA pB rC rA rB
              rw [h2] at hJ
              cases hA : Bool.and (boolLe pA pC) (Nat.ble rA rC) with
              | false => rw [hA] at hJ; exact hJ.symm
              | true => rw [hA, Bool.and_false] at hJ; exact hJ.symm
            rw [hc]
            rfl
          | true =>
            have hc : Bool.and (boolLe (pA || pB) pC) (Nat.ble (natMax rA rB) rC) =
                Bool.and (boolLe pA pC) (Nat.ble rA rC) := by
              have hJ := @pub_compat_join pC pA pB rC rA rB
              rw [h2] at hJ
              cases hA : Bool.and (boolLe pA pC) (Nat.ble rA rC) with
              | false => rw [hA] at hJ; exact hJ.symm
              | true => rw [hA, Bool.and_true] at hJ; exact hJ.symm
            rw [hc, ite_true_eq_true]
        · dsimp only [slotElemOp, optBind]
          cases h1 : Bool.and (boolLe pA pB) (Nat.ble rA rB) with
          | false =>
            cases h2 : Bool.and (boolLe pC pB) (Nat.ble rC rB) with
            | false => rfl
            | true =>
              rw [ite_true_eq_true]
              dsimp only [optBind, slotElemOp]
              rw [h1]
              rfl
          | true =>
            rw [ite_true_eq_true]
            dsimp only [optBind, slotElemOp]
            cases h2 : Bool.and (boolLe pC pB) (Nat.ble rC rB) with
            | false => rfl
            | true =>
              rw [ite_true_eq_true]
              dsimp only [optBind, slotElemOp]
              rw [h1]
              rfl
        · dsimp only [slotElemOp, optBind]
          cases Bool.and (boolLe pA pB) (Nat.ble rA rB) <;> rfl
        · dsimp only [slotElemOp, optBind]
          cases h1 : Bool.and (boolLe pB pA) (Nat.ble rB rA) with
          | false =>
            have hc : Bool.and (boolLe (pB || pC) pA) (Nat.ble (natMax rB rC) rA) = false := by
              have hJ := @pub_compat_join pA pB pC rA rB rC
              rw [h1] at hJ
              exact hJ.symm
            rw [hc]
            rfl
          | true =>
            have hc : Bool.and (boolLe (pB || pC) pA) (Nat.ble (natMax rB rC) rA) =
                Bool.and (boolLe pC pA) (Nat.ble rC rA) := by
              have hJ := @pub_compat_join pA pB pC rA rB rC
              rw [h1] at hJ
              cases hA : Bool.and (boolLe pC pA) (Nat.ble rC rA) with
              | false => rw [hA] at hJ; exact hJ.symm
              | true => rw [hA, Bool.and_true] at hJ; exact hJ.symm
            rw [hc, ite_true_eq_true]
        · dsimp only [slotElemOp, optBind]
          cases Bool.and (boolLe pB pA) (Nat.ble rB rA) with
          | false =>
            cases Bool.and (boolLe pB pC) (Nat.ble rB rC) with
            | false => rfl
            | true => rw [ite_true_eq_true, ite_false_eq_true]
          | true =>
            rw [ite_true_eq_true]
            dsimp only [optBind, slotElemOp]
            cases Bool.and (boolLe pB pC) (Nat.ble rB rC) with
            | false => rfl
            | true => rw [ite_true_eq_true]
        · dsimp only [slotElemOp, optBind]
          cases Bool.and (boolLe pC pB) (Nat.ble rC rB) with
          | false => rfl
          | true => rw [ite_true_eq_true]
        · rfl
      | pin mC vC =>
        rw [slotElemOp_pub_pin authB pB rB mC vC]
        dsimp only [optBind]
        cases hab : slotElemOp (.pub authA pA rA) (.pub authB pB rB) with
        | none => rfl
        | some ab =>
          cases ab with
          | pub authAB pAB rAB => exact slotElemOp_pub_pin authAB pAB rAB mC vC
          | pin mAB vAB => exact False.elim (slotElemOp_pub_pub_not_pin authA pA rA authB pB rB mAB vAB hab)
    | pin mB vB =>
      rw [slotElemOp_pub_pin authA pA rA mB vB]
      cases c with
      | pub authC pC rC =>
        rw [slotElemOp_pin_pub mB vB authC pC rC]
        rfl
      | pin mC vC =>
        dsimp only [optBind]
        cases hbc : slotElemOp (.pin mB vB) (.pin mC vC) with
        | none => rfl
        | some bc =>
          cases bc with
          | pub authBC pBC rBC => exact False.elim (slotElemOp_pin_pin_not_pub mB vB mC vC authBC pBC rBC hbc)
          | pin mBC vBC => exact (slotElemOp_pub_pin authA pA rA mBC vBC).symm
  | pin mA vA =>
    cases b with
    | pub authB pB rB =>
      rw [slotElemOp_pin_pub mA vA authB pB rB]
      cases c with
      | pub authC pC rC =>
        dsimp only [optBind]
        cases hbc : slotElemOp (.pub authB pB rB) (.pub authC pC rC) with
        | none => rfl
        | some bc =>
          cases bc with
          | pub authBC pBC rBC => exact (slotElemOp_pin_pub mA vA authBC pBC rBC).symm
          | pin mBC vBC => exact False.elim (slotElemOp_pub_pub_not_pin authB pB rB authC pC rC mBC vBC hbc)
      | pin mC vC =>
        rw [slotElemOp_pub_pin authB pB rB mC vC]
        rfl
    | pin mB vB =>
      cases c with
      | pub authC pC rC =>
        rw [slotElemOp_pin_pub mB vB authC pC rC]
        dsimp only [optBind]
        cases hab : slotElemOp (.pin mA vA) (.pin mB vB) with
        | none => rfl
        | some ab =>
          cases ab with
          | pub authAB pAB rAB => exact False.elim (slotElemOp_pin_pin_not_pub mA vA mB vB authAB pAB rAB hab)
          | pin mAB vAB => exact slotElemOp_pin_pub mAB vAB authC pC rC
      | pin mC vC => exact pin_pin_assoc mA mB mC vA vB vC

/-- Unbounded `SlotElem` element algebra instance. -/
@[expose] def slotElemAlg : ElemResAlg SlotElem where
  op := slotElemOp
  core := slotElemCore
  op_comm := slotElemOp_comm
  op_assoc := slotElemOp_assoc
  core_self a ca h := by
    cases a with
    | pub auth p r =>
      injection h with he
      rw [← he]
      cases auth
      · dsimp only [slotElemOp]
        rw [boolOr_idem, natMax_idem]
      · dsimp only [slotElemOp]
        rw [boolImplies_refl, natBle_refl]
        rfl
    | pin m v =>
      cases m with
      | uninit => nomatch h
      | readWrite => nomatch h
      | readOnly =>
        injection h with he
        rw [← he]
        dsimp only [slotElemOp]
        rw [natBeq_refl_pf]
        rfl
  core_idemp a ca h := by
    cases a with
    | pub _ p r =>
      injection h with he
      rw [← he]
      rfl
    | pin m v =>
      cases m with
      | uninit => nomatch h
      | readWrite => nomatch h
      | readOnly =>
        injection h with he
        rw [← he]
        rfl
  core_mono_self a b ab ca hab hca := by
    cases a with
    | pub authA pA rA =>
      cases b with
      | pub authB pB rB =>
        injection hca with heCa
        rw [← heCa]
        cases authA <;> cases authB
        · injection hab with heAb
          rw [← heAb]
          refine ⟨.pub false (pA || pB) (natMax rA rB), rfl, ?_⟩
          dsimp only [slotElemOp]
          rw [← boolOr_assoc, boolOr_idem, ← natMax_assoc, natMax_idem]
        · dsimp only [slotElemOp] at hab
          cases hFit : Bool.and (boolLe pA pB) (Nat.ble rA rB) with
          | false => rw [hFit] at hab; nomatch hab
          | true =>
            rw [hFit] at hab
            injection hab with heAb
            rw [← heAb]
            refine ⟨.pub false pB rB, rfl, ?_⟩
            dsimp only [slotElemOp]
            have hp : (pA || pB) = pB := by
              cases pA <;> cases pB <;>
                first | rfl | (dsimp only [Bool.and, boolLe] at hFit; exact Bool.noConfusion hFit)
            have hr : natMax rA rB = rB := by
              cases hR : Nat.ble rA rB with
              | true => exact natMax_eq_right (Nat.le_of_ble_eq_true hR)
              | false =>
                cases hL : boolLe pA pB <;> rw [hL, hR] at hFit <;> nomatch hFit
            rw [hp, hr]
        · dsimp only [slotElemOp] at hab
          cases hFit : Bool.and (boolLe pB pA) (Nat.ble rB rA) with
          | false => rw [hFit] at hab; nomatch hab
          | true =>
            rw [hFit] at hab
            injection hab with heAb
            rw [← heAb]
            refine ⟨.pub false pA rA, rfl, ?_⟩
            dsimp only [slotElemOp]
            rw [boolOr_idem, natMax_idem]
        · nomatch hab
      | pin mB _ => cases authA <;> cases mB <;> nomatch hab
    | pin mA vA =>
      cases b with
      | pub authB _ _ => cases mA <;> cases authB <;> nomatch hab
      | pin mB vB =>
        cases mA with
        | uninit => nomatch hca
        | readWrite => nomatch hca
        | readOnly =>
          injection hca with heCa
          rw [← heCa]
          cases mB with
          | uninit => nomatch hab
          | readWrite => nomatch hab
          | readOnly =>
            dsimp only [slotElemOp] at hab
            cases hEq : Nat.beq vA vB with
            | false => rw [hEq] at hab; nomatch hab
            | true =>
              rw [hEq] at hab
              injection hab with heAb
              rw [← heAb]
              refine ⟨.pin .readOnly vA, rfl, ?_⟩
              dsimp only [slotElemOp]
              rw [natBeq_refl_pf]
              rfl

/-- Unbounded canonical `Anneal.PTree.PTree SlotElem` non-cancellative
`ResPCM`. -/
@[expose] noncomputable def prefixPCM : ResPCM (Anneal.PTree.PTree SlotElem) :=
  ptreeResPCM slotElemAlg

/-! ## 4. Scoreboard Prefix Freeze Bridge & `ViewResProp` Assertions (`G2`) -/

/-- Exclusive producer scoreboard authority assertion for `frameId`. -/
@[expose] noncomputable def pubSlotAuth (frameId : Nat) (s : SlotState) :
    ResProp (Anneal.PTree.PTree SlotElem) :=
  resOwns prefixPCM
    (Anneal.PTree.PTree.singleton (tagPubKey frameId)
      (.pub true s.poisoned s.publishedRow))

/-- Monotone prefix/poison snapshot assertion for `frameId`. -/
@[expose] noncomputable def pubSlotSnap (frameId : Nat) (poisoned : Bool)
    (row : Nat) : ResProp (Anneal.PTree.PTree SlotElem) :=
  resOwns prefixPCM
    (Anneal.PTree.PTree.singleton (tagPubKey frameId) (.pub false poisoned row))

/-- Spatial pin ownership assertion for `(frameId, row)` in `SpatialPinMode`. -/
@[expose] noncomputable def rowPinOwns (frameId row : Nat)
    (mode : SpatialPinMode) (ver : Nat) : ResProp (Anneal.PTree.PTree SlotElem) :=
  resOwns prefixPCM
    (Anneal.PTree.PTree.singleton (tagRowPinKey frameId row) (.pin mode ver))

/-- `pubSlotSnap` is persistent (`P ⊢ □ P`). -/
theorem pubSlotSnap_persistent (frameId : Nat) (poisoned : Bool) (row : Nat) :
    ResPersistent prefixPCM (pubSlotSnap frameId poisoned row) :=
  resOwns_persistent_of_core prefixPCM
    (by
      dsimp only [prefixPCM, ptreeResPCM, ptreeCoreMap]
      apply congrArg some
      apply ptree_eq_of_get
      intro q
      dsimp only [Anneal.PTree.PTree.get]
      rw [rawTree_get_coreMap]
      cases hq : Pos.beq (tagPubKey frameId) q with
      | true =>
        rw [← pos_eq_of_beq hq]
        have hGet : RawTree.get
            (Anneal.PTree.PTree.singleton (tagPubKey frameId) (SlotElem.pub false poisoned row)).raw
            (tagPubKey frameId) = some (SlotElem.pub false poisoned row) := by
          change (Anneal.PTree.PTree.empty.set (tagPubKey frameId) _).get _ = _
          exact ptree_get_set_same _ _ _
        rw [hGet]
        rfl
      | false =>
        have hNe : tagPubKey frameId ≠ q := fun he => by
          rw [he, posBeq_refl] at hq
          nomatch hq
        have hGet : RawTree.get
            (Anneal.PTree.PTree.singleton (tagPubKey frameId) (SlotElem.pub false poisoned row)).raw q =
            none := by
          change (Anneal.PTree.PTree.empty.set (tagPubKey frameId) _).get q = none
          rw [ptree_get_set_other _ _ _ _ hNe]
          exact ptree_get_empty q
        rw [hGet]
        rfl)

/-- `pubSlotSnap` is freely duplicable across arbitrarily many readers. -/
theorem pubSlotSnap_dup (frameId : Nat) (poisoned : Bool) (row : Nat) :
    ResEntails (pubSlotSnap frameId poisoned row)
      (resSepConj prefixPCM
        (pubSlotSnap frameId poisoned row)
        (pubSlotSnap frameId poisoned row)) := by
  intro h hOwns
  have hBox : resBox prefixPCM (pubSlotSnap frameId poisoned row) h :=
    pubSlotSnap_persistent frameId poisoned row h hOwns
  have hDup := resBox_dup prefixPCM (pubSlotSnap frameId poisoned row) h hBox
  exact resSepConj_mono prefixPCM
    (resBox_elim_of_upClosed prefixPCM (resOwns_upClosed prefixPCM _))
    (resBox_elim_of_upClosed prefixPCM (resOwns_upClosed prefixPCM _))
    h hDup

/-- `.readOnly` row pin ownership is persistent (`□`). -/
theorem rowPin_readOnly_persistent (frameId row ver : Nat) :
    ResPersistent prefixPCM (rowPinOwns frameId row .readOnly ver) :=
  resOwns_persistent_of_core prefixPCM
    (by
      dsimp only [prefixPCM, ptreeResPCM, ptreeCoreMap]
      apply congrArg some
      apply ptree_eq_of_get
      intro q
      dsimp only [Anneal.PTree.PTree.get]
      rw [rawTree_get_coreMap]
      cases hq : Pos.beq (tagRowPinKey frameId row) q with
      | true =>
        rw [← pos_eq_of_beq hq]
        have hGet : RawTree.get
            (Anneal.PTree.PTree.singleton (tagRowPinKey frameId row) (SlotElem.pin .readOnly ver)).raw
            (tagRowPinKey frameId row) = some (SlotElem.pin .readOnly ver) := by
          change (Anneal.PTree.PTree.empty.set (tagRowPinKey frameId row) _).get _ = _
          exact ptree_get_set_same _ _ _
        rw [hGet]
        rfl
      | false =>
        have hNe : tagRowPinKey frameId row ≠ q := fun he => by
          rw [he, posBeq_refl] at hq
          nomatch hq
        have hGet : RawTree.get
            (Anneal.PTree.PTree.singleton (tagRowPinKey frameId row) (SlotElem.pin .readOnly ver)).raw q =
            none := by
          change (Anneal.PTree.PTree.empty.set (tagRowPinKey frameId row) _).get q = none
          rw [ptree_get_set_other _ _ _ _ hNe]
          exact ptree_get_empty q
        rw [hGet]
        rfl)

/-- `.readOnly` row pin is freely duplicable
(`modeDuplicable .readOnly = true`). -/
theorem rowPin_readOnly_dup (frameId row ver : Nat) :
    ResEntails (rowPinOwns frameId row .readOnly ver)
      (resSepConj prefixPCM
        (rowPinOwns frameId row .readOnly ver)
        (rowPinOwns frameId row .readOnly ver)) := by
  intro h hOwns
  have hBox : resBox prefixPCM (rowPinOwns frameId row .readOnly ver) h :=
    rowPin_readOnly_persistent frameId row ver h hOwns
  have hDup := resBox_dup prefixPCM (rowPinOwns frameId row .readOnly ver) h hBox
  exact resSepConj_mono prefixPCM
    (resBox_elim_of_upClosed prefixPCM (resOwns_upClosed prefixPCM _))
    (resBox_elim_of_upClosed prefixPCM (resOwns_upClosed prefixPCM _))
    h hDup

private theorem ptree_singleton_get_same {α : Type} (k : Pos) (v : α) :
    (Anneal.PTree.PTree.singleton k v).get k = some v := by
  change (Anneal.PTree.PTree.empty.set k v).get k = some v
  exact ptree_get_set_same Anneal.PTree.PTree.empty k v

private theorem ptree_singleton_get_other {α : Type} {k1 k2 : Pos} (v : α)
    (hNe : k1 ≠ k2) : (Anneal.PTree.PTree.singleton k1 v).get k2 = none := by
  change (Anneal.PTree.PTree.empty.set k1 v).get k2 = none
  rw [ptree_get_set_other Anneal.PTree.PTree.empty k1 k2 v hNe]
  exact ptree_get_empty k2

private theorem rawTree_get_singleton_same {α : Type} (k : Pos) (v : α) :
    RawTree.get (Anneal.PTree.PTree.singleton k v).raw k = some v :=
  ptree_singleton_get_same k v

private theorem rawTree_get_singleton_other {α : Type} {k1 k2 : Pos} (v : α)
    (hNe : k1 ≠ k2) : RawTree.get (Anneal.PTree.PTree.singleton k1 v).raw k2 = none :=
  ptree_singleton_get_other v hNe

/-- Pointwise key agreement helper for `pubSlotAuth` merged with
`pubSlotSnap`. -/
theorem pubSlot_auth_snap_agree (frameId : Nat) (s : SlotState)
    (p : Bool) (needed : Nat) :
    ResEntails
      (resSepConj prefixPCM
        (pubSlotAuth frameId s)
        (pubSlotSnap frameId p needed))
      (fun _ => (p = true → s.poisoned = true) ∧ needed ≤ s.publishedRow) := by
  intro _h hSep
  let ⟨_h1, _h2, hop, ⟨f1, hf1⟩, ⟨f2, hf2⟩⟩ := hSep
  let ⟨f1h2, hop12, hopA⟩ := prefixPCM.assoc_forward hf1 hop
  rw [prefixPCM.op_comm] at hop12
  let ⟨f2f1, _hop21, hopS⟩ := prefixPCM.assoc_forward hf2 hop12
  let ⟨_m, hopDirect, _hAll⟩ := prefixPCM.assoc_backward hopS hopA
  have hmRaw := ptreeMerge_raw_of_some slotElemAlg _ _ _ hopDirect
  cases hFit : Bool.and (boolLe p s.poisoned) (Nat.ble needed s.publishedRow) with
  | false =>
    have hK := rawTree_get_merge slotElemOp _ _ _ (tagPubKey frameId) hmRaw
    rw [rawTree_get_singleton_same, rawTree_get_singleton_same] at hK
    dsimp only [optCombine, slotElemOp] at hK
    rw [hFit] at hK
    nomatch hK
  | true =>
    have hPois : boolLe p s.poisoned = true := by
      cases hImp : boolLe p s.poisoned with
      | true => rfl
      | false => rw [hImp] at hFit; nomatch hFit
    have hBle : Nat.ble needed s.publishedRow = true := by
      cases hB : Nat.ble needed s.publishedRow with
      | true => rfl
      | false =>
        cases hImp : boolLe p s.poisoned <;> rw [hImp, hB] at hFit <;> nomatch hFit
    refine ⟨?_, Nat.le_of_ble_eq_true hBle⟩
    intro hp
    rw [hp] at hPois
    cases hSp : s.poisoned with
    | true => rfl
    | false => rw [hSp] at hPois; nomatch hPois

/-- Agreement lemma (`G2`): combining `pubSlotAuth frameId s` and
`pubSlotSnap frameId false needed` forces `needed ≤ s.publishedRow` and hence
`ScoreboardDag.RowPrefixReady needed s`. -/
theorem pubSlot_auth_snap_sound (frameId needed : Nat) (s : SlotState) :
    ResEntails
      (resSepConj prefixPCM
        (pubSlotAuth frameId s)
        (pubSlotSnap frameId false needed))
      (fun _ => RowPrefixReady needed s) := by
  intro h hSep
  exact Or.inr (pubSlot_auth_snap_agree frameId s false needed h hSep).2

/-- Poison agreement lemma: combining `pubSlotAuth frameId s` and
`pubSlotSnap frameId true 0` forces `s.poisoned = true` and hence
`RowPrefixReady needed s` for all `needed`. -/
theorem pubSlot_auth_poison_sound (frameId needed : Nat) (s : SlotState) :
    ResEntails
      (resSepConj prefixPCM
        (pubSlotAuth frameId s)
        (pubSlotSnap frameId true 0))
      (fun _ => RowPrefixReady needed s) := by
  intro h hSep
  exact Or.inl ((pubSlot_auth_snap_agree frameId s true 0 h hSep).1 rfl)

private theorem ptree_singleton_replace_fp (k : Pos) (a b : SlotElem)
    (hElem : ∀ old ab : SlotElem,
      slotElemOp a old = some ab →
      ∃ ab' : SlotElem, slotElemOp b old = some ab') :
    ResFramePreserving prefixPCM
      (resOwns prefixPCM (Anneal.PTree.PTree.singleton k a))
      (resOwns prefixPCM (Anneal.PTree.PTree.singleton k b)) := by
  intro h₁ hf hComb ⟨fa, hfa⟩ hop1
  let ⟨hfAll, hopFa, hopAAll⟩ := prefixPCM.assoc_forward hfa hop1
  have hm := ptreeMerge_raw_of_some slotElemAlg _ _ _ hopAAll
  have hCan :
      (RawTree.merge slotElemOp (Anneal.PTree.PTree.singleton k b).raw hfAll.raw) ≠ none := by
    intro hNone
    let ⟨q, hq⟩ := rawTree_clash_of_merge_none slotElemOp
      (Anneal.PTree.PTree.singleton k b).raw hfAll.raw hNone
    cases hEqK : Pos.beq k q with
    | true =>
      have hKq := pos_eq_of_beq hEqK
      rw [← hKq] at hq
      have hOldK := rawTree_get_merge slotElemOp (Anneal.PTree.PTree.singleton k a).raw hfAll.raw hComb.raw k hm
      rw [rawTree_get_singleton_same] at hOldK
      rw [rawTree_get_singleton_same] at hq
      cases hF : RawTree.get hfAll.raw k with
      | none => rw [hF] at hq; nomatch hq
      | some oldV =>
        rw [hF] at hOldK hq
        dsimp only [optCombine] at hOldK hq
        cases hOpA : slotElemOp a oldV with
        | none => rw [hOpA] at hOldK; nomatch hOldK
        | some ab =>
          let ⟨ab', hOpB⟩ := hElem oldV ab hOpA
          rw [hOpB] at hq
          nomatch hq
    | false =>
      have hNe : k ≠ q := fun he => by rw [he, posBeq_refl] at hEqK; nomatch hEqK
      rw [rawTree_get_singleton_other b hNe] at hq
      cases hQ : RawTree.get hfAll.raw q with
      | none => rw [hQ] at hq; nomatch hq
      | some qv => rw [hQ] at hq; nomatch hq
  cases hm' : RawTree.merge slotElemOp (Anneal.PTree.PTree.singleton k b).raw hfAll.raw with
  | none => exact False.elim (hCan hm')
  | some newCombRaw =>
    have hMergeB : prefixPCM.op (Anneal.PTree.PTree.singleton k b) hfAll =
        some ⟨newCombRaw, rawTree_merge_isCanon slotElemOp
          (Anneal.PTree.PTree.singleton k b).canon hfAll.canon hm'⟩ :=
      ptreeMerge_eq_some_of_raw slotElemAlg (Anneal.PTree.PTree.singleton k b) hfAll hm'
    let ⟨hB, hopBfa, hopB_f⟩ := prefixPCM.assoc_backward hopFa hMergeB
    exact ⟨hB, _, hopB_f, ⟨fa, hopBfa⟩⟩

/-- Monotonic scoreboard advance (`ScoreboardDag.SlotStateLe s₁ s₂`) is
frame-preserving in `prefixPCM`, preserving all existing `pubSlotSnap`
witnesses (`rowPrefixReady_mono`). -/
theorem pubSlot_advance_fp (frameId : Nat) {s₁ s₂ : SlotState}
    (hLe : SlotStateLe s₁ s₂) :
    ResFramePreserving prefixPCM
      (pubSlotAuth frameId s₁)
      (pubSlotAuth frameId s₂) := by
  refine ptree_singleton_replace_fp (tagPubKey frameId)
    (.pub true s₁.poisoned s₁.publishedRow)
    (.pub true s₂.poisoned s₂.publishedRow) ?_
  intro old ab hOp
  cases old with
  | pub authO pO rO =>
    cases authO with
    | true => nomatch hOp
    | false =>
      dsimp only [slotElemOp] at hOp
      cases hFit : Bool.and (boolLe pO s₁.poisoned) (Nat.ble rO s₁.publishedRow) with
      | false => rw [hFit] at hOp; nomatch hOp
      | true =>
        have hPois1 : boolLe pO s₁.poisoned = true := by
          cases hP : boolLe pO s₁.poisoned with
          | true => rfl
          | false => rw [hP] at hFit; nomatch hFit
        have hBle1 : Nat.ble rO s₁.publishedRow = true := by
          cases hB : Nat.ble rO s₁.publishedRow with
          | true => rfl
          | false =>
            cases hP : boolLe pO s₁.poisoned <;> rw [hP, hB] at hFit <;> nomatch hFit
        have hPois2 : boolLe pO s₂.poisoned = true := by
          cases pO with
          | false => rfl
          | true =>
            have hs1 : s₁.poisoned = true := by
              cases hS : s₁.poisoned with
              | true => rfl
              | false => rw [hS] at hPois1; nomatch hPois1
            rw [hLe.2 hs1]
            rfl
        have hBle2 : Nat.ble rO s₂.publishedRow = true :=
          Nat.ble_eq_true_of_le (Nat.le_trans (Nat.le_of_ble_eq_true hBle1) hLe.1)
        refine ⟨.pub true s₂.poisoned s₂.publishedRow, ?_⟩
        dsimp only [slotElemOp]
        rw [hPois2, hBle2]
        rfl
  | pin _ _ => nomatch hOp

/-- Snapshot extraction from exclusive authority: holding
`pubSlotAuth frameId s` immediately yields `pubSlotAuth frameId s` separated
from `□ (pubSlotSnap frameId s.poisoned s.publishedRow)`. -/
theorem pubSlot_extract_snap (frameId : Nat) (s : SlotState) :
    ResEntails (pubSlotAuth frameId s)
      (resSepConj prefixPCM
        (pubSlotAuth frameId s)
        (resBox prefixPCM (pubSlotSnap frameId s.poisoned s.publishedRow))) := by
  intro h hOwns
  let ⟨f, hf⟩ := hOwns
  have hOpSelf : prefixPCM.op
      (Anneal.PTree.PTree.singleton (tagPubKey frameId) (.pub true s.poisoned s.publishedRow))
      (Anneal.PTree.PTree.singleton (tagPubKey frameId) (.pub false s.poisoned s.publishedRow)) =
      some (Anneal.PTree.PTree.singleton (tagPubKey frameId) (.pub true s.poisoned s.publishedRow)) := by
    dsimp only [prefixPCM, ptreeResPCM]
    cases hm : RawTree.merge slotElemOp
        (Anneal.PTree.PTree.singleton (tagPubKey frameId) (.pub true s.poisoned s.publishedRow)).raw
        (Anneal.PTree.PTree.singleton (tagPubKey frameId) (.pub false s.poisoned s.publishedRow)).raw with
    | none =>
      let ⟨q, hq⟩ := rawTree_clash_of_merge_none slotElemOp _ _ hm
      cases hqEq : Pos.beq (tagPubKey frameId) q with
      | true =>
        rw [← pos_eq_of_beq hqEq, rawTree_get_singleton_same, rawTree_get_singleton_same] at hq
        dsimp only [optCombine, slotElemOp] at hq
        rw [boolImplies_refl, natBle_refl] at hq
        nomatch hq
      | false =>
        have hNe : tagPubKey frameId ≠ q := fun he => by
          rw [he, posBeq_refl] at hqEq; nomatch hqEq
        rw [rawTree_get_singleton_other _ hNe] at hq
        cases hQ : RawTree.get (Anneal.PTree.PTree.singleton (tagPubKey frameId)
            (SlotElem.pub false s.poisoned s.publishedRow)).raw q with
        | none => rw [hQ] at hq; nomatch hq
        | some qv => rw [hQ] at hq; nomatch hq
    | some outRaw =>
      have hCan := rawTree_merge_isCanon slotElemOp
        (Anneal.PTree.PTree.singleton (tagPubKey frameId) (.pub true s.poisoned s.publishedRow)).canon
        (Anneal.PTree.PTree.singleton (tagPubKey frameId) (.pub false s.poisoned s.publishedRow)).canon hm
      have hEqRaw : outRaw =
          (Anneal.PTree.PTree.singleton (tagPubKey frameId) (.pub true s.poisoned s.publishedRow)).raw := by
        apply rawTree_eq_of_get outRaw _ hCan
          (Anneal.PTree.PTree.singleton (tagPubKey frameId) (.pub true s.poisoned s.publishedRow)).canon
        intro q
        have hM := rawTree_get_merge slotElemOp _ _ outRaw q hm
        cases hqEq : Pos.beq (tagPubKey frameId) q with
        | true =>
          rw [← pos_eq_of_beq hqEq, rawTree_get_singleton_same, rawTree_get_singleton_same] at hM
          rw [← pos_eq_of_beq hqEq, rawTree_get_singleton_same]
          dsimp only [optCombine, slotElemOp] at hM
          rw [boolImplies_refl, natBle_refl] at hM
          injection hM with hEq
          exact hEq.symm
        | false =>
          have hNe : tagPubKey frameId ≠ q := fun he => by
            rw [he, posBeq_refl] at hqEq; nomatch hqEq
          rw [rawTree_get_singleton_other _ hNe, rawTree_get_singleton_other _ hNe] at hM
          rw [rawTree_get_singleton_other _ hNe]
          injection hM with hEq
          exact hEq.symm
      rw [ptreeMerge_eq_some_of_raw slotElemAlg
        (Anneal.PTree.PTree.singleton (tagPubKey frameId) (.pub true s.poisoned s.publishedRow))
        (Anneal.PTree.PTree.singleton (tagPubKey frameId) (.pub false s.poisoned s.publishedRow)) hm]
      exact congrArg some (ptree_mk_eq hEqRaw)
  let ⟨snapF, hopSnapF, hopAuthTotal⟩ := prefixPCM.assoc_forward hOpSelf hf
  have hSnapHolds : pubSlotSnap frameId s.poisoned s.publishedRow snapF :=
    ⟨f, hopSnapF⟩
  have hSnapBox : resBox prefixPCM (pubSlotSnap frameId s.poisoned s.publishedRow) snapF :=
    pubSlotSnap_persistent frameId s.poisoned s.publishedRow snapF hSnapHolds
  exact ⟨Anneal.PTree.PTree.singleton (tagPubKey frameId) (.pub true s.poisoned s.publishedRow),
    snapF, hopAuthTotal, ResSub.refl prefixPCM _, hSnapBox⟩

/-- Row initialization step (`.uninit → .readWrite`, permitted by
`SpatialPinModeStep`) is frame-preserving on `prefixPCM`. -/
theorem rowPin_init_fp (frameId row ver0 ver1 : Nat) :
    SpatialPinModeStep .uninit .readWrite ∧
    ResFramePreserving prefixPCM
      (rowPinOwns frameId row .uninit ver0)
      (rowPinOwns frameId row .readWrite ver1) := by
  refine ⟨Or.inr (Or.inl ⟨rfl, rfl⟩), ?_⟩
  refine ptree_singleton_replace_fp (tagRowPinKey frameId row)
    (.pin .uninit ver0) (.pin .readWrite ver1) ?_
  intro old _ hOp
  cases old with
  | pub _ _ _ => nomatch hOp
  | pin m _ => cases m <;> nomatch hOp

/-- Row freeze step (`G2`, `.readWrite → □ .readOnly`) composes
`SpatialPinV2.SpatialPinModeStep` (`modeStep_preserves_canRead`,
`modeDuplicable_iff_readOnly`) with `ResPCM.resOwns_freeze_fp`. -/
theorem rowPin_freeze_fp (frameId row ver : Nat) :
    SpatialPinModeStep .readWrite .readOnly ∧
    modeCanRead .readOnly = true ∧
    modeDuplicable .readOnly = true ∧
    ResFramePreserving prefixPCM
      (rowPinOwns frameId row .readWrite ver)
      (resBox prefixPCM (rowPinOwns frameId row .readOnly ver)) := by
  have hStep : SpatialPinModeStep .readWrite .readOnly :=
    Or.inr (Or.inr ⟨rfl, rfl⟩)
  refine ⟨hStep, modeStep_preserves_canRead hStep rfl,
    (modeDuplicable_iff_readOnly .readOnly).mpr rfl, ?_⟩
  refine resOwns_freeze_fp prefixPCM
    (Anneal.PTree.PTree.singleton (tagRowPinKey frameId row) (.pin .readWrite ver))
    (Anneal.PTree.PTree.singleton (tagRowPinKey frameId row) (.pin .readOnly ver))
    ?_ ?_
  · dsimp only [prefixPCM, ptreeResPCM, ptreeCoreMap]
    apply congrArg some
    apply ptree_eq_of_get
    intro q
    change RawTree.get (RawTree.coreMap slotElemAlg.core
        (Anneal.PTree.PTree.singleton (tagRowPinKey frameId row) (.pin .readOnly ver)).raw) q =
      RawTree.get
        (Anneal.PTree.PTree.singleton (tagRowPinKey frameId row) (.pin .readOnly ver)).raw q
    rw [rawTree_get_coreMap]
    cases hq : Pos.beq (tagRowPinKey frameId row) q with
    | true =>
      rw [← pos_eq_of_beq hq]
      rw [rawTree_get_singleton_same]
      rfl
    | false =>
      have hNe : tagRowPinKey frameId row ≠ q := fun he => by
        rw [he, posBeq_refl] at hq; nomatch hq
      rw [rawTree_get_singleton_other _ hNe]
      rfl
  · intro hf hComb hOp
    have hm := ptreeMerge_raw_of_some slotElemAlg _ _ _ hOp
    have hNoClash :
        RawTree.merge slotElemOp
          (Anneal.PTree.PTree.singleton (tagRowPinKey frameId row) (.pin .readOnly ver)).raw hf.raw ≠ none := by
      intro hNone
      let ⟨q, hq⟩ := rawTree_clash_of_merge_none slotElemOp _ _ hNone
      cases hqEq : Pos.beq (tagRowPinKey frameId row) q with
      | true =>
        rw [← pos_eq_of_beq hqEq] at hq
        have hM := rawTree_get_merge slotElemOp _ _ _ (tagRowPinKey frameId row) hm
        rw [rawTree_get_singleton_same] at hM
        rw [rawTree_get_singleton_same] at hq
        cases hF : RawTree.get hf.raw (tagRowPinKey frameId row) with
        | none => rw [hF] at hq; nomatch hq
        | some fv =>
          rw [hF] at hM hq
          dsimp only [optCombine] at hM
          cases hOpRw : slotElemOp (.pin .readWrite ver) fv with
          | none => rw [hOpRw] at hM; nomatch hM
          | some _ => cases fv with
            | pub _ _ _ => nomatch hOpRw
            | pin m _ => cases m <;> nomatch hOpRw
      | false =>
        have hNe : tagRowPinKey frameId row ≠ q := fun he => by
          rw [he, posBeq_refl] at hqEq; nomatch hqEq
        rw [rawTree_get_singleton_other _ hNe] at hq
        cases hQ : RawTree.get hf.raw q with
        | none => rw [hQ] at hq; nomatch hq
        | some qv => rw [hQ] at hq; nomatch hq
    cases hm' : RawTree.merge slotElemOp
        (Anneal.PTree.PTree.singleton (tagRowPinKey frameId row) (.pin .readOnly ver)).raw hf.raw with
    | none => exact False.elim (hNoClash hm')
    | some outRaw =>
      exact ⟨⟨outRaw, rawTree_merge_isCanon slotElemOp
        (Anneal.PTree.PTree.singleton (tagRowPinKey frameId row) (.pin .readOnly ver)).canon hf.canon hm'⟩,
        ptreeMerge_eq_some_of_raw slotElemAlg
          (Anneal.PTree.PTree.singleton (tagRowPinKey frameId row) (.pin .readOnly ver)) hf hm'⟩

/-! ## 5. Edge-Clamped `VClock` View Handshake & Unbounded Canaries -/

/-- Release payload published after producer row `row` finishes writing and
freezes into `□ .readOnly`: carries both the monotonic `pubSlotSnap`
(`row + 1`) and the persistent row-`0` / row-`row` read-only pins. -/
@[expose] noncomputable def RowPublishedFrozen (frameId needed ver : Nat) :
    ViewResProp prefixPCM :=
  vResSep
    (vResOwns prefixPCM
      (Anneal.PTree.PTree.singleton (tagPubKey frameId) (.pub false false needed)))
    (vResBox (vResOwns prefixPCM
      (Anneal.PTree.PTree.singleton (tagRowPinKey frameId 0) (.pin .readOnly ver))))

/-- Edge-clamped consumer Acquire handshake (`G2` + `G3`): given a release
message `AtView reqV (RowPublishedFrozen frameId needed ver)` where
`needed = neededRowEdge yMax haloDown lag hRef` (`1 ≤ hRef`), acquiring
`SeenView reqV` splits into:
1. Bounded demand `1 ≤ needed ≤ hRef` (`ScoreboardDag.neededRowEdge_bounds`)
2. Unpoisoned scoreboard readiness `RowPrefixReady needed s` against authority
3. Two independent `□ .readOnly` row-`0` pins (`modeCanRead = true`,
   `modeDuplicable = true`) for parallel lockless consumers. -/
theorem prefixFreeze_edgeClamped_acquire
    (frameId ver : Nat) (s : SlotState)
    (yMax : Int) (haloDown lag hRef : Nat) (hh : 1 ≤ hRef)
    (reqV consumerV : VClock)
    (mMsg mAuth mTotal : Anneal.PTree.PTree SlotElem)
    (hComp : prefixPCM.op mAuth mMsg = some mTotal)
    (hAuth : pubSlotAuth frameId s mAuth)
    (hSeen : (SeenView prefixPCM reqV).holds consumerV mTotal)
    (hRel : (AtView reqV
      (RowPublishedFrozen frameId
        (neededRowEdge yMax haloDown lag hRef) ver)).holds consumerV mMsg) :
    (1 ≤ neededRowEdge yMax haloDown lag hRef ∧
      neededRowEdge yMax haloDown lag hRef ≤ hRef) ∧
    RowPrefixReady (neededRowEdge yMax haloDown lag hRef) s ∧
    (modeCanRead .readOnly = true ∧ modeDuplicable .readOnly = true) ∧
    (vResSep
      (vResOwns prefixPCM
        (Anneal.PTree.PTree.singleton (tagRowPinKey frameId 0) (.pin .readOnly ver)))
      (vResOwns prefixPCM
        (Anneal.PTree.PTree.singleton (tagRowPinKey frameId 0) (.pin .readOnly ver)))).holds
      consumerV mTotal := by
  have hBounds := neededRowEdge_bounds hh yMax haloDown lag
  have hJoin := atView_entails_joinView reqV
    (RowPublishedFrozen frameId (neededRowEdge yMax haloDown lag hRef) ver)
    consumerV mMsg hRel
  have hSubMsg : ResSub prefixPCM mMsg mTotal := by
    rw [prefixPCM.op_comm] at hComp
    exact ⟨mAuth, hComp⟩
  have hMsgUp :
      (JoinView reqV
        (RowPublishedFrozen frameId (neededRowEdge yMax haloDown lag hRef) ver)).holds
        consumerV mTotal :=
    (JoinView reqV _).upClosed consumerV consumerV mMsg mTotal
      (vclockLe_refl consumerV) hSubMsg hJoin
  have hCur := joinView_elim_of_seen reqV
    (RowPublishedFrozen frameId (neededRowEdge yMax haloDown lag hRef) ver)
    consumerV mTotal ⟨hSeen, hMsgUp⟩
  -- Unpack `vResSep` components in `mMsg` (to pair with `mAuth` cleanly):
  have hCurMsg := joinView_elim_of_seen reqV
    (RowPublishedFrozen frameId (neededRowEdge yMax haloDown lag hRef) ver)
    consumerV mMsg ⟨hSeen, hJoin⟩
  let ⟨mSnap, mPinBox, hopMsg, hSnap, hPinBox⟩ := hCurMsg
  have hSnapSub : ResSub prefixPCM mSnap mMsg := ⟨mPinBox, hopMsg⟩
  have hAuthSnapSep : resSepConj prefixPCM
      (pubSlotAuth frameId s)
      (pubSlotSnap frameId false (neededRowEdge yMax haloDown lag hRef)) mTotal :=
    ⟨mAuth, mMsg, hComp, hAuth,
      resOwns_upClosed prefixPCM _ mSnap mMsg hSnapSub hSnap⟩
  have hReady := pubSlot_auth_snap_sound frameId
    (neededRowEdge yMax haloDown lag hRef) s mTotal hAuthSnapSep
  let ⟨mSnapTotal, mPin1, hopPinTotal, _, hPinBox1⟩ := hCur
  have hSubPin : ResSub prefixPCM mPin1 mTotal := by
    rw [prefixPCM.op_comm] at hopPinTotal
    exact ⟨mSnapTotal, hopPinTotal⟩
  have hPinBoxTotal := (vResBox (vResOwns prefixPCM
      (Anneal.PTree.PTree.singleton (tagRowPinKey frameId 0) (.pin .readOnly ver)))).upClosed
    consumerV consumerV mPin1 mTotal (vclockLe_refl consumerV) hSubPin hPinBox1
  have hDupBox := vResBox_dup
    (vResOwns prefixPCM
      (Anneal.PTree.PTree.singleton (tagRowPinKey frameId 0) (.pin .readOnly ver)))
    consumerV mTotal hPinBoxTotal
  have hDup := vResSep_mono
    (vResBox_elim _) (vResBox_elim _) consumerV mTotal hDupBox
  exact ⟨hBounds, hReady, ⟨rfl, rfl⟩, hDup⟩

private theorem rowPin_disjoint_combine (f1 r1 v1 f2 r2 v2 : Nat) (hNe : f1 ≠ f2) :
    ∃ comb : Anneal.PTree.PTree SlotElem,
      prefixPCM.op
        (Anneal.PTree.PTree.singleton (tagRowPinKey f1 r1) (.pin .readOnly v1))
        (Anneal.PTree.PTree.singleton (tagRowPinKey f2 r2) (.pin .readWrite v2)) = some comb ∧
      (rowPinOwns f1 r1 .readOnly v1) comb ∧
      (rowPinOwns f2 r2 .readWrite v2) comb := by
  have hNeKey : tagRowPinKey f1 r1 ≠ tagRowPinKey f2 r2 := fun h =>
    hNe (tagRowPinKey_inj h).1
  have hM : prefixPCM.op
      (Anneal.PTree.PTree.singleton (tagRowPinKey f1 r1) (.pin .readOnly v1))
      (Anneal.PTree.PTree.singleton (tagRowPinKey f2 r2) (.pin .readWrite v2)) =
      some ((Anneal.PTree.PTree.singleton (tagRowPinKey f1 r1) (.pin .readOnly v1)).set
        (tagRowPinKey f2 r2) (.pin .readWrite v2)) :=
    ptree_singleton_merge_ne slotElemAlg hNeKey (.pin .readOnly v1) (.pin .readWrite v2)
  refine ⟨(Anneal.PTree.PTree.singleton (tagRowPinKey f1 r1) (.pin .readOnly v1)).set
      (tagRowPinKey f2 r2) (.pin .readWrite v2), hM, ?_, ?_⟩
  · exact ⟨Anneal.PTree.PTree.singleton (tagRowPinKey f2 r2) (.pin .readWrite v2), hM⟩
  · have hMComm := hM
    rw [prefixPCM.op_comm] at hMComm
    exact ⟨Anneal.PTree.PTree.singleton (tagRowPinKey f1 r1) (.pin .readOnly v1), hMComm⟩

/-- Canary (`G5`): unbounded `PTree` holds disjoint slots beyond `Pos4`'s
16-slot bound (`row = 0, 17, 255, 1024, 4096`) and freezes `row 1024` into
`□ .readOnly` while preserving exclusive `.readWrite` ownership on
`row 4096`. -/
theorem canary_prefixFreeze_unbounded_ptree_slots :
    tagRowPinKey 0 17 ≠ tagRowPinKey 0 1024 ∧
    tagRowPinKey 1 255 ≠ tagRowPinKey 99 4096 ∧
    (∃ comb : Anneal.PTree.PTree SlotElem,
      prefixPCM.op
        (Anneal.PTree.PTree.singleton (tagRowPinKey 0 1024) (.pin .readOnly 7))
        (Anneal.PTree.PTree.singleton (tagRowPinKey 99 4096) (.pin .readWrite 9)) = some comb ∧
      (rowPinOwns 0 1024 .readOnly 7) comb ∧
      (rowPinOwns 99 4096 .readWrite 9) comb) := by
  have hNe1 : tagRowPinKey 0 17 ≠ tagRowPinKey 0 1024 := fun h => by
    have hBle : Nat.ble 18 1024 = true := rfl
    rw [← (tagRowPinKey_inj h).2] at hBle
    nomatch hBle
  have hNe2 : tagRowPinKey 1 255 ≠ tagRowPinKey 99 4096 := fun h => by
    have hBle : Nat.ble 2 99 = true := rfl
    rw [← (tagRowPinKey_inj h).1] at hBle
    nomatch hBle
  exact ⟨hNe1, hNe2, rowPin_disjoint_combine 0 1024 7 99 4096 9 (fun h => nomatch h)⟩

/-- Canary (`G2`): multi-reader view handshake after row-`0` freeze and
monotonic `SlotState` publication (`publishedRow := 4`, `yMax = -5`,
`hRef = 4`). -/
theorem canary_prefixFreeze_multi_reader_acquire :
    neededRowEdge (Int.negSucc 4) 1 0 4 = 1 ∧
    ∀ s : SlotState, s.poisoned = false → s.publishedRow = 4 →
      VResEntails
        (vResAnd (SeenView prefixPCM [2, 1])
          (vResSep
            (vResOwns prefixPCM
              (Anneal.PTree.PTree.singleton (tagPubKey 0) (.pub true s.poisoned s.publishedRow)))
            (AtView [2, 1] (RowPublishedFrozen 0 1 42))))
        (vResSep
          (vResOwns prefixPCM (Anneal.PTree.PTree.singleton (tagRowPinKey 0 0) (.pin .readOnly 42)))
          (vResOwns prefixPCM (Anneal.PTree.PTree.singleton (tagRowPinKey 0 0) (.pin .readOnly 42)))) := by
  refine ⟨rfl, ?_⟩
  intro s _ _ v m ⟨hSeen, ⟨mAuth, mMsg, hop, hAuth, hRel⟩⟩
  have hRes := prefixFreeze_edgeClamped_acquire 0 42 s (Int.negSucc 4) 1 0 4
    (Nat.le_of_ble_eq_true (rfl : Nat.ble 1 4 = true)) [2, 1] v mMsg mAuth m
    hop hAuth hSeen hRel
  exact hRes.2.2.2

end Anneal.WavefrontReclaim

end
