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
public import Init.Data.Nat.Div.Basic
public import Init.Data.Int.Basic
public import Init.Data.List.Basic
public import Anneal.InitLemmas
public import Anneal.LinearArith

public section

/-!
# Symbolic Memory-Span Disjointness & Certs (`Anneal.LinearArith.SpanHelpers`)

Zero-TCB, Pass-1-pure (`prelude` + locked `Init.*` only, `0` `._unsafe_rec`,
`0` `partial`, `0` `omega`, `0` `bv_decide`, `0` `_sparseCasesOn`, axioms
`⊆ {propext}`) memory-span disjointness layer built atop `Anneal.LinearArith`:

1. **Symbolic Byte Spans (`MemSpan`, `NatMemSpan`):**
   - `MemSpan` pairs a linear base expression `(base : IntLinExpr)` with a
     byte length `(len : Nat)`, modeling half-open byte intervals
     `[base, base + len)`.
   - `MemSpan.disjoint` is proved equivalent to byte-level non-overlap
     (`memSpan_disjoint_iff_no_common_addr`) without classical choice.
   - `spansPairwiseDisjoint` and `spansPairwiseDisjointNat` quantify pairwise
     disjointness across a list of spans under `List IntCutIneq` or
     `List NatCutIneq` ambient linear hypotheses.
2. **Reflective Certificate Checking (`PairDisjointCert`,
   `checkSpansPairwiseDisjoint`, `checkSpansPairwiseDisjointNat`):**
   - Bridges directly to `Anneal.LinearArith.checkIntCutGoal_sound`
     (`[propext]` only), verifying explicit `CutStep` certificates (including
     Chvatal-Gomory `divCut` steps) or empty-span witnesses for every unordered
     span pair `(i, j)` with `i < j`.
3. **Constructive Certificate Synthesis (`buildRefuteSteps`,
   `buildSpansDisjointCert`, `buildSpansDisjointCertNat`,
   `spansPairwiseDisjoint_of_auto`, `spansPairwiseDisjointNat_of_auto`):**
   - Synthesizes `CutStep` refutation certificates via minimum-candidate
     variable cancellation (with optional `divCut` tightening), then replays
     them through `checkIntCutGoal`, discharging loop, strided-lane, and
     slice-copy disjointness obligations by `rfl` or `decide` with `0` `omega`.
-/

namespace Anneal.LinearArith.SpanHelpers

open Anneal.LinearArith
open Anneal.InitLemmas

/-! ## Part I: Symbolic Memory Spans & Byte-Level Disjointness -/

/-- Symbolic half-open byte span `[base, base + len)` over integer linear
expressions. -/
structure MemSpan where
  base : IntLinExpr
  len  : Nat

/-- End expression `s.base + s.len` of a `MemSpan`. -/
@[expose] def MemSpan.endExpr (s : MemSpan) : IntLinExpr :=
  .add s.base (.cst ⟨false, s.len⟩)

/-- Surface `IntCutIneq` asserting span `s1` ends at or before `s2` starts
(`s1.base + s1.len ≤ s2.base`). -/
@[expose] def spanBeforeIneq (s1 s2 : MemSpan) : IntCutIneq :=
  ⟨s1.endExpr, s2.base⟩

/-- Byte address membership `addr ∈ [s.base, s.base + s.len)` under `env`. -/
@[expose] def MemSpan.contains (env : List Int) (s : MemSpan) (addr : Int) : Prop :=
  s.base.eval env ≤ addr ∧ Int.add addr (Int.ofNat 1) ≤ s.endExpr.eval env

/-- Pairwise disjointness of two `MemSpan`s under `env`: either span is empty,
or one ends at or before the other begins. -/
@[expose] def MemSpan.disjoint (env : List Int) (s1 s2 : MemSpan) : Prop :=
  s1.len = 0 ∨ s2.len = 0 ∨
    (spanBeforeIneq s1 s2).holds env ∨
    (spanBeforeIneq s2 s1).holds env

/-- Symmetry of `MemSpan.disjoint`. -/
theorem memSpan_disjoint_symm {env : List Int} {s1 s2 : MemSpan}
    (h : MemSpan.disjoint env s1 s2) : MemSpan.disjoint env s2 s1 := by
  cases h with
  | inl h1 => exact Or.inr (Or.inl h1)
  | inr h2 =>
    cases h2 with
    | inl h20 => exact Or.inl h20
    | inr hOrd =>
      cases hOrd with
      | inl h12 => exact Or.inr (Or.inr (Or.inr h12))
      | inr h21 => exact Or.inr (Or.inr (Or.inl h21))

private theorem int_le_total_sh (a b : Int) : a ≤ b ∨ b ≤ a := by
  have ha := Anneal.LinearArith.intBalance_self a
  have hb := Anneal.LinearArith.intBalance_self b
  cases Nat.le_total
      (Anneal.LinearArith.intPos a + Anneal.LinearArith.intNeg b)
      (Anneal.LinearArith.intPos b + Anneal.LinearArith.intNeg a) with
  | inl h1 => exact Or.inl ((Anneal.LinearArith.intBalance_le ha hb).mpr h1)
  | inr h2 => exact Or.inr ((Anneal.LinearArith.intBalance_le hb ha).mpr h2)

/-- `MemSpan.disjoint` forbids any shared byte address `addr`. -/
theorem memSpan_disjoint_no_common_addr {env : List Int} {s1 s2 : MemSpan}
    (hDisj : MemSpan.disjoint env s1 s2) (addr : Int) :
    ¬ (s1.contains env addr ∧ s2.contains env addr) := by
  intro hBoth
  have hc1 := hBoth.1
  have hc2 := hBoth.2
  cases hDisj with
  | inl hLen1 =>
    have hEnd1 : s1.endExpr.eval env = s1.base.eval env := by
      dsimp only [MemSpan.endExpr, IntLinExpr.eval, SInt.toInt]
      rw [hLen1]
      exact int_add_zero _
    have hLe : Int.add addr (Int.ofNat 1) ≤ addr :=
      int_le_trans (by rw [← hEnd1]; exact hc1.2) hc1.1
    exact int_not_add_one_le addr hLe
  | inr hRest =>
    cases hRest with
    | inl hLen2 =>
      have hEnd2 : s2.endExpr.eval env = s2.base.eval env := by
        dsimp only [MemSpan.endExpr, IntLinExpr.eval, SInt.toInt]
        rw [hLen2]
        exact int_add_zero _
      have hLe : Int.add addr (Int.ofNat 1) ≤ addr :=
        int_le_trans (by rw [← hEnd2]; exact hc2.2) hc2.1
      exact int_not_add_one_le addr hLe
    | inr hOrd =>
      cases hOrd with
      | inl h12 =>
        have hLe : Int.add addr (Int.ofNat 1) ≤ addr :=
          int_le_trans hc1.2 (int_le_trans h12 hc2.1)
        exact int_not_add_one_le addr hLe
      | inr h21 =>
        have hLe : Int.add addr (Int.ofNat 1) ≤ addr :=
          int_le_trans hc2.2 (int_le_trans h21 hc1.1)
        exact int_not_add_one_le addr hLe

private theorem memSpan_base_contained_of_pos (env : List Int) (s : MemSpan)
    {k : Nat} (hLen : s.len = k + 1) :
    s.contains env (s.base.eval env) := by
  refine ⟨int_le_refl _, ?_⟩
  dsimp only [MemSpan.endExpr, IntLinExpr.eval, SInt.toInt]
  rw [hLen]
  exact int_add_le_add (int_le_refl _)
    ((int_ofNat_le_iff 1 (k + 1)).mpr (Nat.succ_le_succ (Nat.zero_le k)))

/-- Constructive converse: absence of any shared byte address implies
`MemSpan.disjoint` (zero `Classical.choice`). -/
theorem memSpan_disjoint_of_no_common_addr {env : List Int} {s1 s2 : MemSpan}
    (hNo : ∀ addr : Int, ¬ (s1.contains env addr ∧ s2.contains env addr)) :
    MemSpan.disjoint env s1 s2 := by
  cases hL1 : s1.len with
  | zero => exact Or.inl hL1
  | succ k1 =>
    cases hL2 : s2.len with
    | zero => exact Or.inr (Or.inl hL2)
    | succ k2 =>
      cases int_le_total_sh (s1.base.eval env) (s2.base.eval env) with
      | inl hB12 =>
        apply Or.inr; apply Or.inr; apply Or.inl
        dsimp only [spanBeforeIneq, IntCutIneq.holds]
        apply int_le_of_not_succ_le
        intro hOverlap
        have hc1 : s1.contains env (s2.base.eval env) := ⟨hB12, hOverlap⟩
        have hc2 : s2.contains env (s2.base.eval env) :=
          memSpan_base_contained_of_pos env s2 hL2
        exact hNo (s2.base.eval env) ⟨hc1, hc2⟩
      | inr hB21 =>
        apply Or.inr; apply Or.inr; apply Or.inr
        dsimp only [spanBeforeIneq, IntCutIneq.holds]
        apply int_le_of_not_succ_le
        intro hOverlap
        have hc1 : s1.contains env (s1.base.eval env) :=
          memSpan_base_contained_of_pos env s1 hL1
        have hc2 : s2.contains env (s1.base.eval env) := ⟨hB21, hOverlap⟩
        exact hNo (s1.base.eval env) ⟨hc1, hc2⟩

/-- Exact equivalence between `MemSpan.disjoint` and byte-level non-overlap. -/
theorem memSpan_disjoint_iff_no_common_addr (env : List Int) (s1 s2 : MemSpan) :
    MemSpan.disjoint env s1 s2 ↔
      ∀ addr : Int, ¬ (s1.contains env addr ∧ s2.contains env addr) :=
  ⟨fun h addr => memSpan_disjoint_no_common_addr h addr,
   fun h => memSpan_disjoint_of_no_common_addr h⟩

/-- Every span in `ts` is disjoint from `s` under `env`. -/
@[expose] def spanDisjointAll (env : List Int) (s : MemSpan)
    (ts : List MemSpan) : Prop :=
  List.foldr (fun t acc => MemSpan.disjoint env s t ∧ acc) True ts

/-- Every unordered pair `(s_i, s_j)` with `i < j` in `spans` is disjoint
under `env` (`@List.rec`, `0` `._unsafe_rec`). -/
@[expose] def spansPairwiseDisjointAt (env : List Int)
    (spans : List MemSpan) : Prop :=
  @List.rec MemSpan (fun _ => Prop)
    True
    (fun s rest ih => spanDisjointAll env s rest ∧ ih)
    spans

/-- Quantified pairwise disjointness of `spans` under integer linear hypotheses
`hyps : List IntCutIneq`. -/
@[expose] def spansPairwiseDisjoint (hyps : List IntCutIneq)
    (spans : List MemSpan) : Prop :=
  ∀ env : List Int,
    HypsImp (IntCutIneq.holds env) hyps (spansPairwiseDisjointAt env spans)

/-! ### Natural-Number Memory Spans (`NatMemSpan`) -/

/-- Natural-number byte span `[base, base + len)` over `NatLinExpr`. -/
structure NatMemSpan where
  base : NatLinExpr
  len  : Nat

/-- Embeds a `NatMemSpan` into `MemSpan` via `NatLinExpr.toIntExpr`. -/
@[expose] noncomputable def NatMemSpan.toMemSpan (s : NatMemSpan) : MemSpan :=
  ⟨s.base.toIntExpr, s.len⟩

/-- Pure `Nat` disjointness of two `NatMemSpan`s under `env : List Nat`. -/
@[expose] def NatMemSpan.disjoint (env : List Nat)
    (s1 s2 : NatMemSpan) : Prop :=
  s1.len = 0 ∨ s2.len = 0 ∨
    s1.base.eval env + s1.len ≤ s2.base.eval env ∨
    s2.base.eval env + s2.len ≤ s1.base.eval env

/-- Every span in `ts` is `Nat`-disjoint from `s` under `env`. -/
@[expose] def natSpanDisjointAll (env : List Nat) (s : NatMemSpan)
    (ts : List NatMemSpan) : Prop :=
  List.foldr (fun t acc => NatMemSpan.disjoint env s t ∧ acc) True ts

/-- Pairwise `Nat` disjointness across all pairs in `spans` under `env`
(`@List.rec`, `0` `._unsafe_rec`). -/
@[expose] def natSpansPairwiseDisjointAt (env : List Nat)
    (spans : List NatMemSpan) : Prop :=
  @List.rec NatMemSpan (fun _ => Prop)
    True
    (fun s rest ih => natSpanDisjointAll env s rest ∧ ih)
    spans

/-- Quantified pairwise disjointness of `NatMemSpan`s under natural-number
linear hypotheses `hyps : List NatCutIneq`. -/
@[expose] def spansPairwiseDisjointNat (hyps : List NatCutIneq)
    (spans : List NatMemSpan) : Prop :=
  ∀ env : List Nat,
    HypsImp (NatCutIneq.holds env) hyps (natSpansPairwiseDisjointAt env spans)

theorem memSpan_disjoint_ofNat_iff (env : List Nat) (s1 s2 : NatMemSpan) :
    MemSpan.disjoint (env.map Int.ofNat) s1.toMemSpan s2.toMemSpan ↔
      NatMemSpan.disjoint env s1 s2 := by
  have hBefore12 :
      (spanBeforeIneq s1.toMemSpan s2.toMemSpan).holds (env.map Int.ofNat) ↔
        s1.base.eval env + s1.len ≤ s2.base.eval env := by
    dsimp only [spanBeforeIneq, IntCutIneq.holds, MemSpan.endExpr,
      NatMemSpan.toMemSpan, IntLinExpr.eval, SInt.toInt]
    rw [natLinExpr_toInt_eval env s1.base, natLinExpr_toInt_eval env s2.base]
    exact int_ofNat_le_iff (s1.base.eval env + s1.len) (s2.base.eval env)
  have hBefore21 :
      (spanBeforeIneq s2.toMemSpan s1.toMemSpan).holds (env.map Int.ofNat) ↔
        s2.base.eval env + s2.len ≤ s1.base.eval env := by
    dsimp only [spanBeforeIneq, IntCutIneq.holds, MemSpan.endExpr,
      NatMemSpan.toMemSpan, IntLinExpr.eval, SInt.toInt]
    rw [natLinExpr_toInt_eval env s2.base, natLinExpr_toInt_eval env s1.base]
    exact int_ofNat_le_iff (s2.base.eval env + s2.len) (s1.base.eval env)
  dsimp only [MemSpan.disjoint, NatMemSpan.disjoint, NatMemSpan.toMemSpan]
  constructor
  · intro h
    cases h with
    | inl h1 => exact Or.inl h1
    | inr h2 =>
      cases h2 with
      | inl h20 => exact Or.inr (Or.inl h20)
      | inr hOrd =>
        cases hOrd with
        | inl h12 => exact Or.inr (Or.inr (Or.inl (hBefore12.mp h12)))
        | inr h21 => exact Or.inr (Or.inr (Or.inr (hBefore21.mp h21)))
  · intro h
    cases h with
    | inl h1 => exact Or.inl h1
    | inr h2 =>
      cases h2 with
      | inl h20 => exact Or.inr (Or.inl h20)
      | inr hOrd =>
        cases hOrd with
        | inl h12 => exact Or.inr (Or.inr (Or.inl (hBefore12.mpr h12)))
        | inr h21 => exact Or.inr (Or.inr (Or.inr (hBefore21.mpr h21)))

private theorem natSpanDisjointAll_of_int (env : List Nat) (s : NatMemSpan) :
    ∀ ts : List NatMemSpan,
      spanDisjointAll (env.map Int.ofNat) s.toMemSpan
        (ts.map NatMemSpan.toMemSpan) →
      natSpanDisjointAll env s ts
  | [], _ => True.intro
  | t :: rest, h =>
    ⟨(memSpan_disjoint_ofNat_iff env s t).mp h.1,
     natSpanDisjointAll_of_int env s rest h.2⟩

private theorem natSpansPairwiseDisjointAt_of_int (env : List Nat) :
    ∀ spans : List NatMemSpan,
      spansPairwiseDisjointAt (env.map Int.ofNat)
        (spans.map NatMemSpan.toMemSpan) →
      natSpansPairwiseDisjointAt env spans
  | [], _ => True.intro
  | s :: rest, h =>
    ⟨natSpanDisjointAll_of_int env s rest h.1,
     natSpansPairwiseDisjointAt_of_int env rest h.2⟩

/-! ## Part II: Pairwise Certificate Checker (`checkIntCutGoal_sound`) -/

/-- Certificate witnessing disjointness of a span pair `(s1, s2)` under ambient
`IntCutIneq` hypotheses. -/
inductive PairDisjointCert where
  | emptyLeft
  | emptyRight
  | leftBeforeRight (steps : List CutStep)
  | rightBeforeLeft (steps : List CutStep)

/-- Verify a single `PairDisjointCert` for `(s1, s2)` under `hyps`, delegating
linear ordering obligations to `Anneal.LinearArith.checkIntCutGoal`. -/
@[expose] noncomputable def checkPairDisjoint (hyps : List IntCutIneq)
    (s1 s2 : MemSpan) (cert : PairDisjointCert) : Bool :=
  match cert with
  | .emptyLeft => Nat.beq s1.len 0
  | .emptyRight => Nat.beq s2.len 0
  | .leftBeforeRight steps =>
    checkIntCutGoal ⟨hyps, spanBeforeIneq s1 s2⟩ steps
  | .rightBeforeLeft steps =>
    checkIntCutGoal ⟨hyps, spanBeforeIneq s2 s1⟩ steps

private theorem hypsImp_const {α : Type} {f : α → Prop} {p : Prop}
    (hp : p) : ∀ xs : List α, HypsImp f xs p
  | [] => hp
  | _ :: rest => fun _ => hypsImp_const hp rest

private theorem hypsImp_and {α : Type} {f : α → Prop} {p q : Prop} :
    ∀ {xs : List α}, HypsImp f xs p → HypsImp f xs q → HypsImp f xs (p ∧ q)
  | [], hp, hq => ⟨hp, hq⟩
  | _ :: _, hp, hq => fun hx => hypsImp_and (hp hx) (hq hx)

/-- Soundness of `checkPairDisjoint`, bridging directly to
`Anneal.LinearArith.checkIntCutGoal_sound` (`[propext]` only). -/
theorem checkPairDisjoint_sound (hyps : List IntCutIneq)
    (s1 s2 : MemSpan) (cert : PairDisjointCert)
    (hChk : checkPairDisjoint hyps s1 s2 cert = true) :
    ∀ env : List Int,
      HypsImp (IntCutIneq.holds env) hyps (MemSpan.disjoint env s1 s2) := by
  intro env
  cases cert with
  | emptyLeft =>
    dsimp only [checkPairDisjoint] at hChk
    exact hypsImp_const (Or.inl (Nat.eq_of_beq_eq_true hChk)) hyps
  | emptyRight =>
    dsimp only [checkPairDisjoint] at hChk
    exact hypsImp_const (Or.inr (Or.inl (Nat.eq_of_beq_eq_true hChk))) hyps
  | leftBeforeRight steps =>
    dsimp only [checkPairDisjoint] at hChk
    have hGoal := checkIntCutGoal_sound ⟨hyps, spanBeforeIneq s1 s2⟩ steps hChk env
    exact hypsImp_concl_mono (fun h => Or.inr (Or.inr (Or.inl h))) hGoal
  | rightBeforeLeft steps =>
    dsimp only [checkPairDisjoint] at hChk
    have hGoal := checkIntCutGoal_sound ⟨hyps, spanBeforeIneq s2 s1⟩ steps hChk env
    exact hypsImp_concl_mono (fun h => Or.inr (Or.inr (Or.inr h))) hGoal

/-- Verify certificates for `s` against every span in `ts`. -/
@[expose] noncomputable def checkSpanDisjointAll (hyps : List IntCutIneq)
    (s : MemSpan) : List MemSpan → List PairDisjointCert → Bool
  | [], [] => true
  | t :: ts, c :: cs =>
    checkPairDisjoint hyps s t c && checkSpanDisjointAll hyps s ts cs
  | [], _ :: _ => false
  | _ :: _, [] => false

theorem checkSpanDisjointAll_sound (hyps : List IntCutIneq) (s : MemSpan) :
    ∀ (ts : List MemSpan) (cs : List PairDisjointCert),
      checkSpanDisjointAll hyps s ts cs = true →
      ∀ env : List Int,
        HypsImp (IntCutIneq.holds env) hyps (spanDisjointAll env s ts)
  | [], [], _, env => hypsImp_const True.intro hyps
  | [], _ :: _, hChk, _ => nomatch hChk
  | _ :: _, [], hChk, _ => nomatch hChk
  | t :: ts, c :: cs, hChk, env => by
    dsimp only [checkSpanDisjointAll] at hChk
    have hHead := checkPairDisjoint_sound hyps s t c (bool_and_left hChk) env
    have hTail := checkSpanDisjointAll_sound hyps s ts cs (bool_and_right hChk) env
    exact hypsImp_and hHead hTail

/-- Verify an upper-triangular certificate matrix `certs` witnessing pairwise
disjointness of `spans` under `hyps`. -/
@[expose] noncomputable def checkSpansPairwiseDisjoint
    (hyps : List IntCutIneq) :
    List MemSpan → List (List PairDisjointCert) → Bool
  | [], [] => true
  | s :: rest, row :: rows =>
    checkSpanDisjointAll hyps s rest row &&
      checkSpansPairwiseDisjoint hyps rest rows
  | [], _ :: _ => false
  | _ :: _, [] => false

/-- Master integer span-disjointness reflection theorem (`[propext]` only). -/
theorem checkSpansPairwiseDisjoint_sound (hyps : List IntCutIneq) :
    ∀ (spans : List MemSpan) (certs : List (List PairDisjointCert)),
      checkSpansPairwiseDisjoint hyps spans certs = true →
      spansPairwiseDisjoint hyps spans
  | [], [], _, _ => hypsImp_const True.intro hyps
  | [], _ :: _, hChk, _ => nomatch hChk
  | _ :: _, [], hChk, _ => nomatch hChk
  | s :: rest, row :: rows, hChk, env => by
    dsimp only [checkSpansPairwiseDisjoint] at hChk
    have hHead :=
      checkSpanDisjointAll_sound hyps s rest row (bool_and_left hChk) env
    have hTail :=
      checkSpansPairwiseDisjoint_sound hyps rest rows (bool_and_right hChk) env
    exact hypsImp_and hHead hTail

/-- Collects deduplicated variable indices across `NatMemSpan` bases. -/
@[expose] noncomputable def natSpansListVars :
    List NatMemSpan → List Nat → List Nat
  | [], acc => acc
  | s :: rest, acc => natSpansListVars rest (natLinExprVars s.base acc)

/-- Collects all variable indices referenced in `hyps` and `spans`. -/
@[expose] noncomputable def natSpansAllVars (hyps : List NatCutIneq)
    (spans : List NatMemSpan) : List Nat :=
  natSpansListVars spans (natIneqListVars hyps [])

/-- Embeds `NatCutIneq` hypotheses into `IntCutIneq` hypotheses by appending
nonnegativity `0 ≤ var v` for every variable in `hyps` and `spans`. -/
@[expose] noncomputable def natSpansToIntHyps (hyps : List NatCutIneq)
    (spans : List NatMemSpan) : List IntCutIneq :=
  hyps.map NatCutIneq.toIntIneq ++
    (natSpansAllVars hyps spans).map natNonnegIntIneq

/-- Verify pairwise disjointness of `NatMemSpan`s under `NatCutIneq` hypotheses
using explicit `PairDisjointCert` certificates. -/
@[expose] noncomputable def checkSpansPairwiseDisjointNat
    (hyps : List NatCutIneq) (spans : List NatMemSpan)
    (certs : List (List PairDisjointCert)) : Bool :=
  checkSpansPairwiseDisjoint (natSpansToIntHyps hyps spans)
    (spans.map NatMemSpan.toMemSpan) certs

/-- Master `Nat` span-disjointness reflection theorem (`[propext]` only),
preserving user hypothesis indices `0 .. hyps.length - 1` followed by
`0 ≤ var v` for each deduplicated variable in `hyps` and `spans`. -/
theorem checkSpansPairwiseDisjointNat_sound (hyps : List NatCutIneq)
    (spans : List NatMemSpan) (certs : List (List PairDisjointCert))
    (hChk : checkSpansPairwiseDisjointNat hyps spans certs = true) :
    spansPairwiseDisjointNat hyps spans := by
  intro env
  have hInt :=
    checkSpansPairwiseDisjoint_sound (natSpansToIntHyps hyps spans)
      (spans.map NatMemSpan.toMemSpan) certs hChk (env.map Int.ofNat)
  have hSplit :=
    hypsImp_append (hyps.map NatCutIneq.toIntIneq)
      ((natSpansAllVars hyps spans).map natNonnegIntIneq) hInt
  apply hypsImp_nat_to_int env hyps
  refine hypsImp_concl_mono ?_ hSplit
  intro hNonneg
  have hAt := hypsImp_of_nonneg env (natSpansAllVars hyps spans) hNonneg
  exact natSpansPairwiseDisjointAt_of_int env spans hAt

/-! ## Part III: Constructive `CutStep` Certificate Synthesis -/

/-- Structural membership test on `List Nat` via `List.foldr`. -/
@[expose] noncomputable def natListContains (x : Nat) (xs : List Nat) : Bool :=
  List.foldr (fun y acc => Nat.beq x y || acc) false xs

/-- Look up the coefficient of variable `v` in a sparse term list. -/
@[expose] noncomputable def lookupTerm (v : Nat) :
    List (Nat × SInt) → Option SInt
  | [] => none
  | (w, c) :: rest =>
    match Nat.beq v w with
    | true => some c
    | false => lookupTerm v rest

/-- Count variables in `hypTerms` not already present in `curTerms`. -/
@[expose] noncomputable def countNewVars (curTerms : List (Nat × SInt))
    (hypTerms : List (Nat × SInt)) : Nat :=
  List.foldr
    (fun (p : Nat × SInt) acc =>
      match lookupTerm p.1 curTerms with
      | some _ => acc
      | none => acc + 1)
    0 hypTerms

/-- Compute small positive multipliers `(ka, kb)` with `ka * a = kb * b`. -/
@[expose] def cancelMultipliers (a b : Nat) : Nat × Nat :=
  match Nat.beq a b with
  | true => (1, 1)
  | false =>
    match Nat.beq (Nat.mod a b) 0 with
    | true => (1, Nat.div a b)
    | false =>
      match Nat.beq (Nat.mod b a) 0 with
      | true => (Nat.div b a, 1)
      | false => (b, a)

/-- Termination status of the greedy refutation certificate builder. -/
inductive RefuteStatus where
  | running
  | solved
  | stuck

structure CancelCand where
  hypIdx  : Nat
  row     : SparseIneq
  coeff   : SInt
  newVars : Nat
  rowLen  : Nat

structure VarCancelChoice where
  varCoeff : SInt
  cand     : CancelCand
  count    : Nat

/-- Tail-recursive scan of `hypRows` for unused hypotheses containing variable
`v` with sign opposite to `c`, returning `(candidateCount, bestCandidate)`. -/
@[expose] noncomputable def scanCancelVarAux (v : Nat) (c : SInt)
    (curTerms : List (Nat × SInt)) (used : List Nat) :
    Nat → List SparseIneq → Nat → Option CancelCand → Nat × Option CancelCand
  | _, [], cnt, best => (cnt, best)
  | idx, row :: rest, cnt, best =>
    match natListContains idx used with
    | true => scanCancelVarAux v c curTerms used (idx + 1) rest cnt best
    | false =>
      match lookupTerm v row.terms with
      | none => scanCancelVarAux v c curTerms used (idx + 1) rest cnt best
      | some ch =>
        match !ch.isZero && boolXor c.neg ch.neg with
        | false => scanCancelVarAux v c curTerms used (idx + 1) rest cnt best
        | true =>
          let nv := countNewVars curTerms row.terms
          let rl := row.terms.length
          let cand : CancelCand := ⟨idx, row, ch, nv, rl⟩
          let best' :=
            match best with
            | none => some cand
            | some prev =>
              match Nat.blt nv prev.newVars with
              | true => some cand
              | false =>
                match Nat.beq nv prev.newVars && Nat.blt rl prev.rowLen with
                | true => some cand
                | false => some prev
          scanCancelVarAux v c curTerms used (idx + 1) rest (cnt + 1) best'

/-- Tail-recursive selection of the variable in `curTerms` with the fewest
opposite-sign hypothesis candidates (minimum-candidate / unit-eliminator
heuristic). -/
@[expose] noncomputable def pickCancelChoiceAux (curTerms : List (Nat × SInt))
    (used : List Nat) (hypRows : List SparseIneq) :
    List (Nat × SInt) → Option VarCancelChoice → Option VarCancelChoice
  | [], best => best
  | (v, c) :: rest, best =>
    match scanCancelVarAux v c curTerms used 0 hypRows 0 none with
    | (_, none) => pickCancelChoiceAux curTerms used hypRows rest best
    | (cnt, some cand) =>
      let here : VarCancelChoice := ⟨c, cand, cnt⟩
      let best' :=
        match best with
        | none => some here
        | some prev =>
          match Nat.blt here.count prev.count with
          | true => some here
          | false =>
            match Nat.beq here.count prev.count &&
                Nat.blt here.cand.newVars prev.cand.newVars with
            | true => some here
            | false =>
              match Nat.beq here.count prev.count &&
                  Nat.beq here.cand.newVars prev.cand.newVars &&
                  Nat.blt here.cand.hypIdx prev.cand.hypIdx with
              | true => some here
              | false => some prev
      pickCancelChoiceAux curTerms used hypRows rest best'

structure RefuteState where
  cur      : SparseIneq
  curStep  : Nat
  used     : List Nat
  revSteps : List CutStep
  status   : RefuteStatus

/-- Single greedy cancellation step (optionally tightening by `divCut` when all
residual coefficients share the leading coefficient factor `g > 1`). -/
@[expose] noncomputable def refuteIterStep (useDivCut : Bool)
    (hypRows : List SparseIneq) (st : RefuteState) : RefuteState :=
  match st with
  | ⟨cur, curStep, used, revSteps, status⟩ =>
    match status with
    | .solved => ⟨cur, curStep, used, revSteps, .solved⟩
    | .stuck => ⟨cur, curStep, used, revSteps, .stuck⟩
    | .running =>
      match cur with
      | ⟨[], rhs⟩ =>
        match rhs.isStrictlyNeg with
        | true => ⟨⟨[], rhs⟩, curStep, used, revSteps, .solved⟩
        | false => ⟨⟨[], rhs⟩, curStep, used, revSteps, .stuck⟩
      | ⟨(v0, c0) :: rest0, rhs⟩ =>
        let curTerms0 := (v0, c0) :: rest0
        let (workTerms, workRhs, workStep, workRev) :=
          match useDivCut && Nat.blt 1 c0.mag && allDivisible c0.mag curTerms0 with
          | true =>
            let g := c0.mag
            (divTerms g curTerms0, SInt.fdiv rhs g, curStep + 1,
             CutStep.divCut g curStep :: revSteps)
          | false => (curTerms0, rhs, curStep, revSteps)
        match workTerms with
        | [] =>
          match workRhs.isStrictlyNeg with
          | true => ⟨⟨[], workRhs⟩, workStep, used, workRev, .solved⟩
          | false => ⟨⟨[], workRhs⟩, workStep, used, workRev, .stuck⟩
        | _ :: _ =>
          match pickCancelChoiceAux workTerms used hypRows workTerms none with
          | none => ⟨⟨workTerms, workRhs⟩, workStep, used, workRev, .stuck⟩
          | some ch =>
            match cancelMultipliers ch.varCoeff.mag ch.cand.coeff.mag with
            | (kCur, kHyp) =>
              let hypStep := workStep + 1
              let combStep := workStep + 2
              let nextTerms :=
                addTerms (scaleTermsNat kCur workTerms)
                  (scaleTermsNat kHyp ch.cand.row.terms)
              let nextRhs :=
                SInt.add (SInt.scaleNat kCur workRhs)
                  (SInt.scaleNat kHyp ch.cand.row.rhs)
              let nextStatus : RefuteStatus :=
                match nextTerms with
                | [] =>
                  match nextRhs.isStrictlyNeg with
                  | true => .solved
                  | false => .stuck
                | _ :: _ => .running
              ⟨⟨nextTerms, nextRhs⟩, combStep, ch.cand.hypIdx :: used,
               .comb workStep kCur hypStep kHyp ::
                 .hyp ch.cand.hypIdx :: workRev,
               nextStatus⟩

/-- Strict `@Nat.rec` loop driving `refuteIterStep` with immediate short-circuit
on `.solved` / `.stuck` (`0` `._unsafe_rec`, linear WHNF reduction). -/
@[expose] noncomputable def runRefuteLoop (useDivCut : Bool)
    (hypRows : List SparseIneq) (fuel : Nat) (init : RefuteState) :
    RefuteState :=
  @Nat.rec (fun _ => RefuteState → RefuteState)
    (fun st => st)
    (fun _ ih st =>
      match refuteIterStep useDivCut hypRows st with
      | ⟨cur', step', used', rev', status'⟩ =>
        match status' with
        | .running => ih ⟨cur', step', used', rev', .running⟩
        | .solved => ⟨cur', step', used', rev', .solved⟩
        | .stuck => ⟨cur', step', used', rev', .stuck⟩)
    fuel init

/-- Constructive `CutStep` refutation builder from pre-normalized `hypRows`:
returns `(solvedFlag, steps)`. -/
@[expose] noncomputable def buildRefuteStepsFromRows
    (hypRows : List SparseIneq) (negIdx : Nat) (concl : IntCutIneq) :
    Bool × List CutStep :=
  let negConcl : IntCutIneq := ⟨.add concl.rhs (.cst SInt.one), concl.lhs⟩
  let negRow := ineqToSparse negConcl
  let initStatus : RefuteStatus :=
    match negRow.terms with
    | [] =>
      match negRow.rhs.isStrictlyNeg with
      | true => .solved
      | false => .stuck
    | _ :: _ => .running
  let init : RefuteState := ⟨negRow, 0, [], [.hyp negIdx], initStatus⟩
  let fuel := negIdx + 2
  match runRefuteLoop false hypRows fuel init with
  | ⟨_, _, _, rev1, status1⟩ =>
    match status1 with
    | .solved => (true, rev1.reverse)
    | .running =>
      match runRefuteLoop true hypRows fuel init with
      | ⟨_, _, _, rev2, status2⟩ =>
        match status2 with
        | .solved => (true, rev2.reverse)
        | .running => (false, rev2.reverse)
        | .stuck => (false, rev2.reverse)
    | .stuck =>
      match runRefuteLoop true hypRows fuel init with
      | ⟨_, _, _, rev2, status2⟩ =>
        match status2 with
        | .solved => (true, rev2.reverse)
        | .running => (false, rev2.reverse)
        | .stuck => (false, rev2.reverse)

/-- Constructive `CutStep` refutation builder for `hyps ⊢ concl`. -/
@[expose] noncomputable def buildRefuteSteps (hyps : List IntCutIneq)
    (concl : IntCutIneq) : List CutStep :=
  (buildRefuteStepsFromRows (hyps.map ineqToSparse) hyps.length concl).2

/-- Synthesize a `PairDisjointCert` from pre-normalized `hypRows`. -/
@[expose] noncomputable def buildPairDisjointCertFromRows
    (hypRows : List SparseIneq) (negIdx : Nat)
    (s1 s2 : MemSpan) : PairDisjointCert :=
  match Nat.beq s1.len 0 with
  | true => .emptyLeft
  | false =>
    match Nat.beq s2.len 0 with
    | true => .emptyRight
    | false =>
      match buildRefuteStepsFromRows hypRows negIdx (spanBeforeIneq s1 s2) with
      | (true, steps12) => .leftBeforeRight steps12
      | (false, _) =>
        match buildRefuteStepsFromRows hypRows negIdx (spanBeforeIneq s2 s1) with
        | (_, steps21) => .rightBeforeLeft steps21

/-- Constructively synthesize a `PairDisjointCert` for spans `(s1, s2)` under
`hyps`: checks empty spans first, then tries proving `s1` before `s2`, and
falls back to `s2` before `s1`. -/
@[expose] noncomputable def buildPairDisjointCert (hyps : List IntCutIneq)
    (s1 s2 : MemSpan) : PairDisjointCert :=
  buildPairDisjointCertFromRows (hyps.map ineqToSparse) hyps.length s1 s2

/-- Constructively synthesize a row of certificates for `s` against `ts` using
pre-normalized `hypRows`. -/
@[expose] noncomputable def buildSpanDisjointRowFromRows
    (hypRows : List SparseIneq) (negIdx : Nat) (s : MemSpan) :
    List MemSpan → List PairDisjointCert
  | [] => []
  | t :: rest =>
    buildPairDisjointCertFromRows hypRows negIdx s t ::
      buildSpanDisjointRowFromRows hypRows negIdx s rest

/-- Constructively synthesize an upper-triangular certificate matrix from
pre-normalized `hypRows`. -/
@[expose] noncomputable def buildSpansDisjointCertFromRows
    (hypRows : List SparseIneq) (negIdx : Nat) :
    List MemSpan → List (List PairDisjointCert)
  | [] => []
  | s :: rest =>
    buildSpanDisjointRowFromRows hypRows negIdx s rest ::
      buildSpansDisjointCertFromRows hypRows negIdx rest

/-- Constructively synthesize an upper-triangular certificate matrix for all
pairs in `spans` under `hyps : List IntCutIneq`. -/
@[expose] noncomputable def buildSpansDisjointCert (hyps : List IntCutIneq)
    (spans : List MemSpan) : List (List PairDisjointCert) :=
  buildSpansDisjointCertFromRows (hyps.map ineqToSparse) hyps.length spans

/-- Constructively synthesize an upper-triangular certificate matrix for all
pairs of `NatMemSpan`s under `hyps : List NatCutIneq`. -/
@[expose] noncomputable def buildSpansDisjointCertNat (hyps : List NatCutIneq)
    (spans : List NatMemSpan) : List (List PairDisjointCert) :=
  buildSpansDisjointCert (natSpansToIntHyps hyps spans)
    (spans.map NatMemSpan.toMemSpan)

/-- One-shot reflective checker for `spansPairwiseDisjoint` using constructive
certificate synthesis. -/
@[expose] noncomputable def checkSpansPairwiseDisjointAuto
    (hyps : List IntCutIneq) (spans : List MemSpan) : Bool :=
  checkSpansPairwiseDisjoint hyps spans (buildSpansDisjointCert hyps spans)

/-- One-shot reflective checker for `spansPairwiseDisjointNat` using
constructive certificate synthesis. -/
@[expose] noncomputable def checkSpansPairwiseDisjointNatAuto
    (hyps : List NatCutIneq) (spans : List NatMemSpan) : Bool :=
  checkSpansPairwiseDisjointNat hyps spans
    (buildSpansDisjointCertNat hyps spans)

/-- Discharge `spansPairwiseDisjoint hyps spans` via `rfl` / `decide` using
constructive certificate synthesis (`[propext]` only, `0` `omega`). -/
theorem spansPairwiseDisjoint_of_auto (hyps : List IntCutIneq)
    (spans : List MemSpan)
    (hChk : checkSpansPairwiseDisjointAuto hyps spans = true) :
    spansPairwiseDisjoint hyps spans :=
  checkSpansPairwiseDisjoint_sound hyps spans
    (buildSpansDisjointCert hyps spans) hChk

/-- Discharge `spansPairwiseDisjointNat hyps spans` via `rfl` / `decide` using
constructive certificate synthesis (`[propext]` only, `0` `omega`). -/
theorem spansPairwiseDisjointNat_of_auto (hyps : List NatCutIneq)
    (spans : List NatMemSpan)
    (hChk : checkSpansPairwiseDisjointNatAuto hyps spans = true) :
    spansPairwiseDisjointNat hyps spans :=
  checkSpansPairwiseDisjointNat_sound hyps spans
    (buildSpansDisjointCertNat hyps spans) hChk

/-! ## Part IV: Convenience Span Builders for Strided Lanes & Slices -/

/-- Build `count` contiguous/strided lanes `[base + k * stride, +laneLen)` for
`k = 0 .. count - 1` over `IntLinExpr` (`@Nat.rec`, `0` `._unsafe_rec`). -/
@[expose] def stridedConstLaneSpans (base : IntLinExpr)
    (stride laneLen count : Nat) : List MemSpan :=
  @Nat.rec (fun _ => Nat → List MemSpan)
    (fun _ => [])
    (fun _ ih k =>
      ⟨.add base (.cst ⟨false, k * stride⟩), laneLen⟩ :: ih (k + 1))
    count 0

/-- Build `count` symbolically strided lanes `[base + k * strideExpr, +laneLen)`
for `k = 0, 1, ..., count - 1` over `IntLinExpr`. -/
@[expose] def stridedSymLaneSpans (base strideExpr : IntLinExpr)
    (laneLen count : Nat) : List MemSpan :=
  @Nat.rec (fun _ => Nat → List MemSpan)
    (fun _ => [])
    (fun _ ih k =>
      ⟨.add base (.mulC ⟨false, k⟩ strideExpr), laneLen⟩ :: ih (k + 1))
    count 0

/-- Build `count` strided `NatMemSpan` lanes `[base + k * stride, +laneLen)`
for `k = 0, 1, ..., count - 1`. -/
@[expose] def natStridedConstLaneSpans (base : NatLinExpr)
    (stride laneLen count : Nat) : List NatMemSpan :=
  @Nat.rec (fun _ => Nat → List NatMemSpan)
    (fun _ => [])
    (fun _ ih k =>
      ⟨.add base (.cst (k * stride)), laneLen⟩ :: ih (k + 1))
    count 0

end Anneal.LinearArith.SpanHelpers

end
