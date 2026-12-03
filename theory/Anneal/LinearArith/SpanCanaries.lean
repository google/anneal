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
public import Anneal.LinearArith.SpanHelpers

public section

/-!
# Span Disjointness Canaries (`Anneal.LinearArith.SpanCanaries`)

Zero-TCB, Pass-1-pure (`prelude` + locked `Init.*` only, `0` `._unsafe_rec`,
`0` `partial`, `0` `omega`, `0` `bv_decide`, `0` `_sparseCasesOn`, axioms
`⊆ {propext}`) canary suite for `Anneal.LinearArith.SpanHelpers`:

- 4-lane contiguous vector stride `[base + 16*i + 4*k, +4)` (`k = 0..3`)
  discharged via `rfl` with zero user hypotheses.
- 4-lane symbolically strided vector lanes (`4 ≤ stride`) discharged via
  `rfl` and `decide`.
- 2-lane forward and reverse slice-copy spans (`src + len ≤ dst` and
  `dst + len ≤ src`), empty-span edge cases, and Chvatal-Gomory `divCut`
  parity-separated spans (with cut-free Farkas negative control).
- Negative overlapping-span controls proving both fail-closed checker
  rejection (`= false` by `rfl`) and semantic refutation
  (`¬ spansPairwiseDisjoint` via concrete overlapping byte addresses).
-/

namespace Anneal.LinearArith.SpanCanaries

open Anneal.LinearArith
open Anneal.LinearArith.SpanHelpers
open Anneal.InitLemmas

/-! ## Strided-Lane & Slice-Copy Span Disjointness Canaries -/

/-- Four contiguous 4-byte lanes inside a 16-byte loop iteration:
`[base + 16*i + 0, +4)`, `[base + 16*i + 4, +4)`,
`[base + 16*i + 8, +4)`, `[base + 16*i + 12, +4)`. -/
@[expose] def vec4LaneNatSpans : List NatMemSpan :=
  let laneBase : NatLinExpr := .add (.var 0) (.mulC 16 (.var 1))
  natStridedConstLaneSpans laneBase 4 4 4

/-- Discharges 4-lane contiguous vector stride pairwise disjointness via
constructive certificate synthesis and `rfl` (`0` `omega`). -/
theorem canary_4lane_const_stride_disjoint :
    spansPairwiseDisjointNat [] vec4LaneNatSpans :=
  spansPairwiseDisjointNat_of_auto [] vec4LaneNatSpans rfl

/-- Concrete `Nat` corollary extracted directly from
`canary_4lane_const_stride_disjoint` for arbitrary `base i : Nat`. -/
theorem canary_4lane_const_stride_concrete (base i : Nat) :
    natSpansPairwiseDisjointAt [base, i] vec4LaneNatSpans :=
  canary_4lane_const_stride_disjoint [base, i]

/-- Four symbolically strided 4-byte lanes `[base + k * stride, +4)`
(`k = 0..3`) under hypothesis `4 ≤ stride`. -/
@[expose] def symStrideHyps : List IntCutIneq :=
  [⟨.cst ⟨false, 4⟩, .var 1⟩]

@[expose] def symStrideSpans : List MemSpan :=
  stridedSymLaneSpans (.var 0) (.var 1) 4 4

/-- Discharges 4-lane symbolic-stride pairwise disjointness (`4 ≤ stride`) via
`rfl` (`0` `omega`). -/
theorem canary_4lane_sym_stride_disjoint :
    spansPairwiseDisjoint symStrideHyps symStrideSpans :=
  spansPairwiseDisjoint_of_auto symStrideHyps symStrideSpans rfl

/-- Also verifies `checkSpansPairwiseDisjointAuto` via `decide` on the 4-lane
symbolic-stride obligation. -/
theorem canary_4lane_sym_stride_decide :
    checkSpansPairwiseDisjointAuto symStrideHyps symStrideSpans = true := by
  decide

/-- Forward slice-copy hypotheses over `[src, dst, len, i, j]`:
`src + len ≤ dst` and `4 * i + 8 ≤ len` (2-lane 4-byte source window inside
`[src, src + len)`). -/
@[expose] def sliceCopyForwardHyps : List NatCutIneq :=
  let src := NatLinExpr.var 0
  let dst := NatLinExpr.var 1
  let len := NatLinExpr.var 2
  let i := NatLinExpr.var 3
  [ ⟨.add src len, dst⟩
  , ⟨.add (.mulC 4 i) (.cst 8), len⟩
  ]

/-- Two 4-byte source lanes `[src + 4*i, +4)`, `[src + 4*i + 4, +4)` paired
with two 4-byte destination lanes `[dst + 4*j, +4)`, `[dst + 4*j + 4, +4)`. -/
@[expose] def sliceCopySpans : List NatMemSpan :=
  let src := NatLinExpr.var 0
  let dst := NatLinExpr.var 1
  let i := NatLinExpr.var 3
  let j := NatLinExpr.var 4
  [ ⟨.add src (.mulC 4 i), 4⟩
  , ⟨.add (.add src (.mulC 4 i)) (.cst 4), 4⟩
  , ⟨.add dst (.mulC 4 j), 4⟩
  , ⟨.add (.add dst (.mulC 4 j)) (.cst 4), 4⟩
  ]

/-- Discharges all 6 span pairs of the 2-lane forward slice copy via `rfl`
(`0` `omega`). -/
theorem canary_slice_copy_forward_disjoint :
    spansPairwiseDisjointNat sliceCopyForwardHyps sliceCopySpans :=
  spansPairwiseDisjointNat_of_auto sliceCopyForwardHyps sliceCopySpans rfl

/-- Reverse slice-copy hypotheses (`dst + len ≤ src`, `4 * j + 8 ≤ len`),
exercising `.rightBeforeLeft` certificate synthesis. -/
@[expose] def sliceCopyReverseHyps : List NatCutIneq :=
  let src := NatLinExpr.var 0
  let dst := NatLinExpr.var 1
  let len := NatLinExpr.var 2
  let j := NatLinExpr.var 4
  [ ⟨.add dst len, src⟩
  , ⟨.add (.mulC 4 j) (.cst 8), len⟩
  ]

/-- Discharges all 6 span pairs of the 2-lane reverse slice copy via `rfl`
(`0` `omega`). -/
theorem canary_slice_copy_reverse_disjoint :
    spansPairwiseDisjointNat sliceCopyReverseHyps sliceCopySpans :=
  spansPairwiseDisjointNat_of_auto sliceCopyReverseHyps sliceCopySpans rfl

/-- Empty-span edge case: `[base, +0)` and `[base, +8)` sharing the exact same
symbolic base are pairwise disjoint via `.emptyLeft`. -/
theorem canary_empty_span_same_base_disjoint :
    spansPairwiseDisjoint [] [⟨.var 0, 0⟩, ⟨.var 0, 8⟩] :=
  spansPairwiseDisjoint_of_auto [] [⟨.var 0, 0⟩, ⟨.var 0, 8⟩] rfl

/-- Parity-separated spans requiring an integer Chvatal-Gomory `divCut`:
`2 * i + 1 ≤ 2 * j` allows `j - i = 1/2` over rationals, so cut-free Farkas
cannot prove `(base + 4*i) + 4 ≤ base + 4*j`, whereas `divCut` refutes
`4 * j - 4 * i ≤ 3` by dividing by `4` to `j - i ≤ 0`. -/
@[expose] def paritySpanHyps : List IntCutIneq :=
  [⟨.add (.mulC ⟨false, 2⟩ (.var 1)) (.cst SInt.one),
    .mulC ⟨false, 2⟩ (.var 2)⟩]

@[expose] def paritySpans : List MemSpan :=
  [ ⟨.add (.var 0) (.mulC ⟨false, 4⟩ (.var 1)), 4⟩
  , ⟨.add (.var 0) (.mulC ⟨false, 4⟩ (.var 2)), 4⟩
  ]

/-- Proves that `spansPairwiseDisjoint_of_auto` (via `divCut` fallback)
discharges `paritySpans`, while a cut-free Farkas certificate is rejected by
`checkSpansPairwiseDisjoint` (`rfl`). -/
theorem canary_parity_divCut_span_disjoint :
    spansPairwiseDisjoint paritySpanHyps paritySpans ∧
    checkSpansPairwiseDisjoint paritySpanHyps paritySpans
      [[.leftBeforeRight [.hyp 0, .hyp 1, .comb 0 2 1 1]], []] = false :=
  ⟨spansPairwiseDisjoint_of_auto paritySpanHyps paritySpans rfl, rfl⟩

/-! ### Negative Overlapping-Span Refutations -/

/-- Overlapping constant-stride spans `[base, +8)` and `[base + 4, +8)` overlap
on `[base + 4, base + 8)`. -/
@[expose] def overlappingConstSpans : List MemSpan :=
  [⟨.var 0, 8⟩, ⟨.add (.var 0) (.cst ⟨false, 4⟩), 8⟩]

/-- Overlapping symbolic-stride spans `[base, +4)` and `[base + stride, +4)`
under insufficient stride bound `3 ≤ stride`. -/
@[expose] def insufficientStrideHyps : List IntCutIneq :=
  [⟨.cst ⟨false, 3⟩, .var 1⟩]

@[expose] def insufficientStrideSpans : List MemSpan :=
  [⟨.var 0, 4⟩, ⟨.add (.var 0) (.var 1), 4⟩]

/-- Overlapping slice-copy spans where `src + 4 ≤ dst` does not separate
8-byte spans `[src, +8)` and `[dst, +8)`. -/
@[expose] def overlappingSliceHyps : List NatCutIneq :=
  [⟨.add (.var 0) (.cst 4), .var 1⟩]

@[expose] def overlappingSliceSpans : List NatMemSpan :=
  [⟨.var 0, 8⟩, ⟨.var 1, 8⟩]

/-- Negative control 1: overlapping constant-stride spans are rejected by the
auto checker (`= false` by `rfl`) AND semantically refuted at `env = [0]` via
shared byte address `4`. -/
theorem canary_overlapping_const_spans_refuted :
    checkSpansPairwiseDisjointAuto [] overlappingConstSpans = false ∧
    ¬ spansPairwiseDisjoint [] overlappingConstSpans := by
  refine ⟨rfl, ?_⟩
  intro hAll
  have hAt := hAll [Int.ofNat 0]
  have hDisj : MemSpan.disjoint [Int.ofNat 0]
      ⟨.var 0, 8⟩ ⟨.add (.var 0) (.cst ⟨false, 4⟩), 8⟩ := hAt.1.1
  have hNo := memSpan_disjoint_no_common_addr hDisj (Int.ofNat 4)
  apply hNo
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · exact (int_ofNat_le_iff 0 4).mpr (by decide)
  · exact (int_ofNat_le_iff 5 8).mpr (by decide)
  · exact (int_ofNat_le_iff 4 4).mpr (by decide)
  · exact (int_ofNat_le_iff 5 12).mpr (by decide)

/-- Negative control 2: insufficient symbolic stride (`3 ≤ stride`, `len = 4`)
is rejected by the auto checker (`= false` by `rfl`) AND semantically refuted
at `env = [0, 3]` via shared byte address `3`. -/
theorem canary_insufficient_stride_refuted :
    checkSpansPairwiseDisjointAuto insufficientStrideHyps
      insufficientStrideSpans = false ∧
    ¬ spansPairwiseDisjoint insufficientStrideHyps insufficientStrideSpans := by
  refine ⟨rfl, ?_⟩
  intro hAll
  have hHyp : IntCutIneq.holds [Int.ofNat 0, Int.ofNat 3]
      ⟨.cst ⟨false, 3⟩, .var 1⟩ :=
    (int_ofNat_le_iff 3 3).mpr (by decide)
  have hAt := hAll [Int.ofNat 0, Int.ofNat 3] hHyp
  have hDisj := hAt.1.1
  have hNo := memSpan_disjoint_no_common_addr hDisj (Int.ofNat 3)
  apply hNo
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · exact (int_ofNat_le_iff 0 3).mpr (by decide)
  · exact (int_ofNat_le_iff 4 4).mpr (by decide)
  · exact (int_ofNat_le_iff 3 3).mpr (by decide)
  · exact (int_ofNat_le_iff 4 7).mpr (by decide)

/-- Negative control 3: overlapping slice-copy spans (`src + 4 ≤ dst`,
`len = 8`) are rejected by `checkSpansPairwiseDisjointNatAuto` (`= false` by
`rfl`) AND semantically refuted at `env = [0, 4]`. -/
theorem canary_overlapping_slice_copy_refuted :
    checkSpansPairwiseDisjointNatAuto overlappingSliceHyps
      overlappingSliceSpans = false ∧
    ¬ spansPairwiseDisjointNat overlappingSliceHyps overlappingSliceSpans := by
  refine ⟨rfl, ?_⟩
  intro hAll
  have hHyp : NatCutIneq.holds [0, 4] ⟨.add (.var 0) (.cst 4), .var 1⟩ := by
    change 0 + 4 ≤ 4
    exact Nat.le_refl 4
  have hAt := hAll [0, 4] hHyp
  have hDisj := hAt.1.1
  cases hDisj with
  | inl h0 => exact Nat.noConfusion h0
  | inr h1 =>
    cases h1 with
    | inl h0 => exact Nat.noConfusion h0
    | inr hOrd =>
      cases hOrd with
      | inl h12 =>
        have hBad : 8 ≤ 4 := h12
        exact Nat.not_le_of_gt (by decide : 4 < 8) hBad
      | inr h21 =>
        have hBad : 12 ≤ 0 := h21
        exact Nat.not_le_of_gt (by decide : 0 < 12) hBad

end Anneal.LinearArith.SpanCanaries

end
