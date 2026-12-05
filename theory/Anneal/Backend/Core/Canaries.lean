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
public import Init.Data.Nat.Bitwise.Basic
public import Init.Data.List.Basic
public import Init.Data.Option.Basic
public import Trusted.Framework
public import Anneal.InitLemmas
public import Anneal.NatBitwise
public import Anneal.PTree
public import Anneal.Framework.StepWp
public import Anneal.Hybrid
public import Anneal.Hybrid.ExtGateKit
public import Anneal.Backend.Rules
public import Anneal.Backend.CtxFact
public import Anneal.Backend.CongruenceDagCtx
public import Anneal.Backend.PassRefines
public import Anneal.Backend.TreeCert.Data
public import Anneal.Backend.TreeCert
public import Anneal.Backend.Core
public import Anneal.Backend.MiniSSA

public section

/-!
# Generalized Core & MiniSSA Canaries and Negative Controls
(`Anneal.Backend.Core.Canaries`)

Standalone `StepWp.BoolCertCut`, `NonVacuousGate`, `MiniSSA`, and `TreeCert`
verification receipts and non-vacuous negative soundness controls over
`Anneal.Backend.Core` and `Anneal.Backend.MiniSSA` (`0` TCB, `0` `._unsafe_rec`,
`SPARSE=0`, axioms `⊆ {propext}`):

1. **Multi-Width `padding_needed_for` (`w = 64` & `w = 32`):** Dominator-scoped
   `nonzero` -> `subNoUnderflow` discharge (`DomTreeCert`), `notSubOneToNeg` +
   `andComm` open-pack proof (`domSubsumeCutCheck` + `BoolCertCut.seal`),
   satisfiability witness (`∃ q, DomEntryPre ... q`), and `SimpleContract`
   lifting.
2. **Multi-Width `from_elem_count`-Style Byte-Size Layout (`w = 32`/`64`):**
   4-block diamond CFG (`0 -> {1, 2} -> 3`) verifying strict dominator `0`'s
   `.ltPow2 0 28` bound discharges target `.ltPow2 0 29` plus `mulPow2ToShl`
   (`* 8 -> <<< 3`), `negShlMaskZero`, and `addZero` via `domSubsumeCutCheck`
   (`BoolCertCut.seal`), plus a `DomEntryPre` satisfiability witness
   (`layoutElem64_domEntryPre_satisfiable`).
3. **`TreeCert` + Dominator Bridge (`treeDomSubsumeCutCheck`):** Bridges 64-bit
   `Anneal.Backend.TreeCert` arenas through `treeDomSubsume_boolCertCut_sound`
   and `verifyTreeDagGoal_to_valOutcome_sound`.
4. **Open Rule Pack Extension (`coreDefaultRulePack.append`):** Proves soundness
   and seals a `BoolCertCut` goal mixing default rule `0` (`specAddZero`) and
   a newly appended domain rule `100` (`x ^_w x ⊑ 0`).
5. **`MiniSSA` Multi-Block CFG & Width Preservation:** 2-block CFG optimization
   via `ssaCfg_domSubsumeCut_sound`, concrete evaluations, and 32-bit
   `SsaLocalsWellTyped` preservation (`execSsaInsts_wellTyped`).
6. **Nine Negative Soundness Controls (`negCore1`..`negCore9`):** `.symm` on
   `.refines` + `.poison` witness, `.refines` under `.ctrl .freeze` +
   `freeze_not_mono`, unsafe `udiv` trap commutation/`landZero` rejection +
   `.trap` semantic counterexamples, trap-bearing guard elision rejection,
   non-dominating sibling branch rejection in a diamond CFG, cyclic
   `DomTreeCert` rejection, `.fuzz`/`.sorryStub` filtering, `w = 32` vs
   `w = 64` overflow separation, and $O(1)$ witness-budget rejection.
-/

namespace Anneal.Backend.Core.Canaries

open Trusted.Framework Anneal.InitLemmas Anneal.NatBitwise Anneal.PTree
open Anneal.Framework.StepWp Anneal.Hybrid Anneal.Hybrid.ExtGateKit
open Anneal.Backend Anneal.Backend.Core Anneal.Backend.MiniSSA

/-! ## Small Pure Helpers (`0` `._unsafe_rec`, `0` Wildcards) -/

@[expose] def buildCoreArena (nodes : List CoreNode) : IdxTrie CoreNode :=
  (List.foldl
    (fun (st : Nat × IdxTrie CoreNode) nd =>
      (st.1 + 1, idxTrieSet st.2 st.1 nd))
    (0, .leaf) nodes).2

@[expose] def buildDagArena64 (nodes : List DagNode) : IdxTrie DagNode :=
  (List.foldl
    (fun (st : Nat × IdxTrie DagNode) nd =>
      (st.1 + 1, idxTrieSet st.2 st.1 nd))
    (0, .leaf) nodes).2

@[expose] def mkTrieFromPairs {α : Type} (entries : List (Nat × α)) :
    IdxTrie α :=
  List.foldl (fun t kv => idxTrieSet t kv.1 kv.2) .leaf entries

@[expose] def seq2 {α : Type} (a b : α) : BinSeq α :=
  .branch (.single a) (.single b)

@[expose] def seq4 {α : Type} (a b c d : α) : BinSeq α :=
  .branch (seq2 a b) (seq2 c d)

@[expose] def seq8 {α : Type} (a0 a1 a2 a3 a4 a5 a6 a7 : α) : BinSeq α :=
  .branch (seq4 a0 a1 a2 a3) (seq4 a4 a5 a6 a7)

/-! ## 1. Width-Parameterized `padding_needed_for` (`w = 64` & `w = 32`) -/

@[expose] def paddingArenaW (w : Nat) : IdxTrie CoreNode :=
  buildCoreArena
    [ { op := CoreOp.var w 0, args := [] },          -- 0: len
      { op := CoreOp.var w 1, args := [] },          -- 1: align
      { op := CoreOp.lit w 1, args := [] },          -- 2: 1
      { op := CoreOp.lit w 0, args := [] },          -- 3: 0
      { op := CoreOp.subWrap w, args := [0, 2] },    -- 4: len -_w 1
      { op := CoreOp.bitNot w, args := [4] },        -- 5: !(len -_w 1)
      { op := CoreOp.subWrap w, args := [1, 2] },    -- 6: align -_w 1
      { op := CoreOp.land w, args := [5, 6] },       -- 7: src
      { op := CoreOp.subWrap w, args := [3, 0] },    -- 8: 0 -_w len
      { op := CoreOp.land w, args := [8, 6] },       -- 9: (0 -_w len) & (align -_w 1)
      { op := CoreOp.land w, args := [6, 8] } ]      -- 10: opt

@[expose] def paddingDomTree : DomTreeCert :=
  { entry := 0
    numBlocks := 2
    idom := mkTrieFromPairs [(0, 0), (1, 0)]
    rank := mkTrieFromPairs [(0, 0), (1, 1)]
    succs := mkTrieFromPairs [(0, [1]), (1, [])] }

@[expose] def paddingDomCfg (w : Nat) : DomCfg :=
  { dt := paddingDomTree
    arena := paddingArenaW w
    nodeBound := 11
    blockGuards := mkTrieFromPairs [(0, [.nonzero 1]), (1, [.subNoUnderflow 1 2])]
    blockFacts := .leaf }

@[expose] def paddingDomSrc (w : Nat) : DomBlockIn :=
  { cfg := paddingDomCfg w
    targetBid := 1
    srcRetId := 7 }

@[expose] def paddingDomOpt (w : Nat) : DomBlockOut :=
  { guardsOut := []
    arenaOut := paddingArenaW w
    retId := 10 }

@[expose] def paddingDomWitness (w : Nat) : DomBlockWitness CoreRuleWitness :=
  { domAncestors := [0]
    safeNodes := [0, 1, 2, 3, 6, 8]
    dagSteps :=
      .branch
        (seq8
          (0, .markSafe 0)
          (1, .markSafe 1)
          (2, .markSafe 2)
          (3, .markSafe 3)
          (4, .markSafe 6)
          (5, .markSafe 8)
          (6, .applyRule 10 5 8 { w := w, n0 := 0, n1 := 4, n2 := 2, n3 := 3 })
          (7, .refl 6))
        (.branch
          (.single (8, .congBin 7 9 6 7))
          (.branch
            (.single (9, .applyRule 6 9 10 { w := w, n0 := 8, n1 := 6 }))
            (.single (10, .trans 8 9)))) }

theorem padding64_boolCert :
    BoolCertCut (domSubsumeCutCheck coreRuleSpecs 2)
      (paddingDomSrc 64, paddingDomOpt 64, paddingDomWitness 64) :=
  BoolCertCut.seal _ _ rfl

theorem padding32_boolCert :
    BoolCertCut (domSubsumeCutCheck coreRuleSpecs 2)
      (paddingDomSrc 32, paddingDomOpt 32, paddingDomWitness 32) :=
  BoolCertCut.seal _ _ rfl

/-- Verified dominator-scoped guard elision and rewrite refinement for 64-bit
`padding_needed_for`, sealed via `BoolCertCut.seal _ _ rfl`. -/
theorem padding64_dom_refines :
    SemRefinesUnder (DomEntryPre (paddingDomSrc 64))
      (evalDomSourceBlock (paddingDomSrc 64))
      (evalDomCompiledBlock (paddingDomOpt 64)) :=
  domSubsume_boolCertCut_sound coreRuleSpecs coreDefaultRulePack.sound 2
    padding64_boolCert

/-- Identical pipeline instantiated at width `32` (`u32`). -/
theorem padding32_dom_refines :
    SemRefinesUnder (DomEntryPre (paddingDomSrc 32))
      (evalDomSourceBlock (paddingDomSrc 32))
      (evalDomCompiledBlock (paddingDomOpt 32)) :=
  domSubsume_boolCertCut_sound coreRuleSpecs coreDefaultRulePack.sound 2
    padding32_boolCert

/-- Non-vacuity satisfiability witness for `DomEntryPre (paddingDomSrc 64)`
at `len = 13`, `align = 8`, reaching block `1` via `[1, 0]`. -/
theorem padding64_domEntryPre_satisfiable :
    ∃ q, DomEntryPre (paddingDomSrc 64) q := by
  refine ⟨([1, 0], fun i => match i with | 0 => 13 | _ + 1 => 8), ?_, ?_, ?_⟩
  · exact .step .base (by rfl)
  · intro u hu
    dsimp only [revPathTail, natMem, List.foldr] at hu
    cases hU0 : Nat.beq u 0 with
    | false =>
      rw [hU0] at hu
      nomatch hu
    | true =>
      rw [nat_eq_of_beq hU0]
      have hG0 : evalCoreGuards (fun i => match i with | 0 => 13 | _ + 1 => 8)
          (paddingDomSrc 64).cfg.arena
          (getBlockGuards (paddingDomSrc 64).cfg 0) = .ok () := rfl
      have hF0 : extractCoreProvenFacts
          (getBlockFacts (paddingDomSrc 64).cfg 0) = [] := rfl
      exact ⟨hG0, by rw [hF0]; exact True.intro⟩
  · have hF1 : extractCoreProvenFacts
        (getBlockFacts (paddingDomSrc 64).cfg (paddingDomSrc 64).targetBid) =
        [] := rfl
    rw [hF1]; exact True.intro

/-- Non-vacuous `CertifiedGate` wrapper proving `domSubsumeGate` accepts
`paddingDomSrc 64`. -/
@[expose] noncomputable def paddingNonVacuousGate :
    NonVacuousGate DomBlockIn DomBlockOut (DomBlockWitness CoreRuleWitness)
      (fun _ => True)
      (fun src out =>
        SemRefinesUnder (DomEntryPre src)
          (evalDomSourceBlock src) (evalDomCompiledBlock out)) :=
  mkNonVacuousSubgoalGate
    (fun _ => True)
    (fun src out =>
      SemRefinesUnder (DomEntryPre src)
        (evalDomSourceBlock src) (evalDomCompiledBlock out))
    (fun src => 2 * (src.cfg.nodeBound + 1))
    domBlockWitnessSize
    (domSubsumeCheck coreRuleSpecs)
    (domSubsumeGate coreRuleSpecs coreDefaultRulePack.sound 2).sound
    (paddingDomSrc 64) (paddingDomOpt 64) (paddingDomWitness 64)
    True.intro
    (by
      have hCut := BoolCertCut.unseal padding64_boolCert
      dsimp only [domSubsumeCutCheck] at hCut
      exact hCut)

/-- Contract lifting for 64-bit `padding_needed_for`: any path through
dominator block `0` where `align = word64 (env 1)` satisfies `1 ≤ align`
transfers `noAbort` and exact `!(len -_w 1) & (align -_w 1)` value onto the
unguarded optimized block `paddingDomOpt 64`. -/
@[expose] def paddingDomContract64 :
    SimpleContract (List Nat × (Nat → Nat)) Nat Unit :=
  { pre := fun q => DomEntryPre (paddingDomSrc 64) q ∧ 1 ≤ word64 (q.2 1)
    effects := { terminates := true, noUnwind := true, noAbort := true }
    postReturn := fun q ret _ =>
      evalCoreNode q.2 (paddingArenaW 64) 7 = .ok ret }

theorem padding64_contract_lifted :
    SatisfiesContract (evalDomCompiledBlock (paddingDomOpt 64))
      paddingDomContract64 := by
  refine liftContractAlongRefinement (fun q h => h.1) ?_ padding64_dom_refines
  intro q hPre
  have hGet0 : idxTrieGet (paddingArenaW 64) 0 = some ⟨CoreOp.var 64 0, []⟩ := rfl
  have hGet1 : idxTrieGet (paddingArenaW 64) 1 = some ⟨CoreOp.var 64 1, []⟩ := rfl
  have hGet2 : idxTrieGet (paddingArenaW 64) 2 = some ⟨CoreOp.lit 64 1, []⟩ := rfl
  have hGet4 : idxTrieGet (paddingArenaW 64) 4 =
      some ⟨CoreOp.subWrap 64, [0, 2]⟩ := rfl
  have hGet5 : idxTrieGet (paddingArenaW 64) 5 =
      some ⟨CoreOp.bitNot 64, [4]⟩ := rfl
  have hGet6 : idxTrieGet (paddingArenaW 64) 6 =
      some ⟨CoreOp.subWrap 64, [1, 2]⟩ := rfl
  have hGet7 : idxTrieGet (paddingArenaW 64) 7 =
      some ⟨CoreOp.land 64, [5, 6]⟩ := rfl
  have hGds1 : getBlockGuards (paddingDomCfg 64) 1 =
      [.subNoUnderflow 1 2] := rfl
  have hN0 : evalCoreNode q.2 (paddingArenaW 64) 0 = .ok (word64 (q.2 0)) := by
    dsimp only [evalCoreNode]; rw [evalCoreNodeFuel_step, hGet0]; rfl
  have hN1 : evalCoreNode q.2 (paddingArenaW 64) 1 = .ok (word64 (q.2 1)) := by
    dsimp only [evalCoreNode]; rw [evalCoreNodeFuel_step, hGet1]; rfl
  have hN2 : evalCoreNode q.2 (paddingArenaW 64) 2 = .ok 1 := by
    dsimp only [evalCoreNode]; rw [evalCoreNodeFuel_step, hGet2]; rfl
  have hG :
      evalCoreGuards q.2 (paddingDomCfg 64).arena
        (getBlockGuards (paddingDomCfg 64) 1) = .ok () := by
    rw [hGds1]
    dsimp only [evalCoreGuards, List.foldr, evalCoreGuard]
    change ValOutcome.bindStrict
      ((evalCoreNode q.2 (paddingArenaW 64) 1).bindStrict (fun a =>
        (evalCoreNode q.2 (paddingArenaW 64) 2).bindStrict fun b =>
          .ok (Nat.ble b a)))
      (fun ok => if ok then .ok () else .trap .assertFail) = .ok ()
    rw [hN1, hN2]
    dsimp only [ValOutcome.bindStrict]
    rw [(nat_ble_iff 1 (word64 (q.2 1))).2 hPre.2]
    rfl
  let v4 : Nat := wordW 64 (pow2W 64 + wordW 64 (word64 (q.2 0)) - 1)
  have hV4 : evalCoreNode q.2 (paddingArenaW 64) 4 = .ok v4 := by
    dsimp only [evalCoreNode]; rw [evalCoreNodeFuel_step, hGet4]; dsimp only
    rw [evalCoreNodeFuel_irrel q.2 (paddingArenaW 64) 4 1 0 (by decide) (by decide),
        evalCoreNodeFuel_irrel q.2 (paddingArenaW 64) 4 3 2 (by decide) (by decide)]
    change evalCoreOp q.2 (CoreOp.subWrap 64)
      [evalCoreNode q.2 (paddingArenaW 64) 0,
       evalCoreNode q.2 (paddingArenaW 64) 2] = _
    rw [hN0, hN2]; rfl
  let v5 : Nat := maskW 64 - wordW 64 v4
  have hV5 : evalCoreNode q.2 (paddingArenaW 64) 5 = .ok v5 := by
    dsimp only [evalCoreNode]; rw [evalCoreNodeFuel_step, hGet5]; dsimp only
    rw [evalCoreNodeFuel_irrel q.2 (paddingArenaW 64) 5 5 4 (by decide) (by decide)]
    change evalCoreOp q.2 (CoreOp.bitNot 64)
      [evalCoreNode q.2 (paddingArenaW 64) 4] = _
    rw [hV4]; rfl
  let v6 : Nat := wordW 64 (pow2W 64 + wordW 64 (word64 (q.2 1)) - 1)
  have hV6 : evalCoreNode q.2 (paddingArenaW 64) 6 = .ok v6 := by
    dsimp only [evalCoreNode]; rw [evalCoreNodeFuel_step, hGet6]; dsimp only
    rw [evalCoreNodeFuel_irrel q.2 (paddingArenaW 64) 6 2 1 (by decide) (by decide),
        evalCoreNodeFuel_irrel q.2 (paddingArenaW 64) 6 3 2 (by decide) (by decide)]
    change evalCoreOp q.2 (CoreOp.subWrap 64)
      [evalCoreNode q.2 (paddingArenaW 64) 1,
       evalCoreNode q.2 (paddingArenaW 64) 2] = _
    rw [hN1, hN2]; rfl
  let v7 : Nat := Nat.land (wordW 64 v5) (wordW 64 v6)
  have hV7 : evalCoreNode q.2 (paddingArenaW 64) 7 = .ok v7 := by
    dsimp only [evalCoreNode]; rw [evalCoreNodeFuel_step, hGet7]; dsimp only
    rw [evalCoreNodeFuel_irrel q.2 (paddingArenaW 64) 7 6 5 (by decide) (by decide),
        evalCoreNodeFuel_irrel q.2 (paddingArenaW 64) 7 7 6 (by decide) (by decide)]
    change evalCoreOp q.2 (CoreOp.land 64)
      [evalCoreNode q.2 (paddingArenaW 64) 5,
       evalCoreNode q.2 (paddingArenaW 64) 6] = _
    rw [hV5, hV6]; rfl
  have hSrcPoint : ∀ out : ExecOutcome Nat Unit,
      evalDomSourceBlock (paddingDomSrc 64) q out =
        (out = .returned v7 ()) := fun out => by
    dsimp only [evalDomSourceBlock, evalCoreBlockWithGuards, paddingDomSrc]
    change ValOutcome.toExecOutcome
      ((evalCoreGuards q.2 (paddingDomCfg 64).arena
          (getBlockGuards (paddingDomCfg 64) 1)).bind
        (fun _ => evalCoreNode q.2 (paddingArenaW 64) 7)) out = _
    rw [hG]; dsimp only [ValOutcome.bind]; rw [hV7]; rfl
  refine ⟨(fun h => by rw [hSrcPoint _] at h; cases h),
          (fun _ h => by rw [hSrcPoint _] at h; cases h),
          (fun _ h => by rw [hSrcPoint _] at h; cases h),
          (fun v _ hRet => ?_)⟩
  rw [hSrcPoint _] at hRet
  injection hRet with hvEq
  dsimp only [paddingDomContract64]
  rw [hV7, hvEq]

/-! ## 2. `from_elem_count` Layout Size (`w = 32` & `w = 64`, Diamond CFG) -/

/-- Diamond CFG (`0 -> {1, 2} -> 3`, `idom 3 = 0`): block `0` strictly dominates
target block `3`, while sibling blocks `1` and `2` do not dominate `3`. -/
@[expose] def layoutDiamondDomTree : DomTreeCert :=
  { entry := 0
    numBlocks := 4
    idom := mkTrieFromPairs [(0, 0), (1, 0), (2, 0), (3, 0)]
    rank := mkTrieFromPairs [(0, 0), (1, 1), (2, 1), (3, 2)]
    succs := mkTrieFromPairs [(0, [1, 2]), (1, [3]), (2, [3]), (3, [])] }

/-- `from_elem_count`-style arena parameterized by width `w` (stride `8` for
`u64` elements):
- `0`: `elems` (`var w 0`)
- `1`: `8` (`lit w 8`)
- `2`: `3` (`lit w 3`)
- `3`: `0` (`lit w 0`)
- `4`: `7` (`lit w 7`)
- `5`: `elems * 8` (`mulWrap w`)
- `6`: `elems <<< 3` (`shl w`)
- `7`: `0 -_w (elems <<< 3)` (`subWrap w`)
- `8`: `(0 -_w (elems <<< 3)) &_w 7` (`land w`, padding bytes)
- `9`: `src = (elems * 8) +_w padding` (`addWrap w`)
- `10`: `opt = (elems <<< 3) +_w 0` (`addWrap w`)
Target rewrites `node 9 ⊑ node 6` (`elems <<< 3`) and discharges `ltPow2 0 29`
at block `3` from dominator `0`'s `CoreGuard.ltPow2 0 28`.
-/
@[expose] def layoutElemArenaW (w : Nat) : IdxTrie CoreNode :=
  buildCoreArena
    [ { op := CoreOp.var w 0, args := [] },          -- 0: elems
      { op := CoreOp.lit w 8, args := [] },          -- 1: 8
      { op := CoreOp.lit w 3, args := [] },          -- 2: 3
      { op := CoreOp.lit w 0, args := [] },          -- 3: 0
      { op := CoreOp.lit w 7, args := [] },          -- 4: 7
      { op := CoreOp.mulWrap w, args := [0, 1] },    -- 5: elems * 8
      { op := CoreOp.shl w, args := [0, 2] },        -- 6: elems <<< 3
      { op := CoreOp.subWrap w, args := [3, 6] },    -- 7: 0 - (elems <<< 3)
      { op := CoreOp.land w, args := [7, 4] },       -- 8: negShlMask
      { op := CoreOp.addWrap w, args := [5, 8] },    -- 9: src
      { op := CoreOp.addWrap w, args := [6, 3] } ]   -- 10: mid

@[expose] def layoutElemDomCfg (w : Nat) : DomCfg :=
  { dt := layoutDiamondDomTree
    arena := layoutElemArenaW w
    nodeBound := 11
    blockGuards := mkTrieFromPairs [(0, [.ltPow2 0 28]), (3, [.ltPow2 0 29])]
    blockFacts := .leaf }

@[expose] def layoutElemDomSrc (w : Nat) : DomBlockIn :=
  { cfg := layoutElemDomCfg w
    targetBid := 3
    srcRetId := 9 }

@[expose] def layoutElemDomOpt (w : Nat) : DomBlockOut :=
  { guardsOut := []
    arenaOut := layoutElemArenaW w
    retId := 6 }

@[expose] def layoutElemWitness (w : Nat) : DomBlockWitness CoreRuleWitness :=
  { domAncestors := [0]
    safeNodes := [0, 1, 2, 3, 4, 5, 6, 7, 8]
    dagSteps :=
      .branch
        (seq8
          (0, .markSafe 0)
          (1, .markSafe 2)
          (2, .markSafe 3)
          (3, .markSafe 6)
          (4, .applyRule 8 5 6 { w := w, n0 := 0, n1 := 1, n2 := 2, imm0 := 3 })
          (5, .applyRule 20 8 3
            { w := w, n0 := 0, n1 := 2, n2 := 3, n3 := 4, n4 := 6, fIdx := 7,
              imm0 := 3 })
          (6, .congBin 9 10 4 5)
          (7, .applyRule 0 10 6 { w := w, n0 := 6, n1 := 3 }))
        (.single (8, .trans 6 7)) }

private theorem layoutElem32_boolCert :
    BoolCertCut (domSubsumeCutCheck coreRuleSpecs 2)
      (layoutElemDomSrc 32, layoutElemDomOpt 32, layoutElemWitness 32) :=
  BoolCertCut.seal _ _ rfl

private theorem layoutElem64_boolCert :
    BoolCertCut (domSubsumeCutCheck coreRuleSpecs 2)
      (layoutElemDomSrc 64, layoutElemDomOpt 64, layoutElemWitness 64) :=
  BoolCertCut.seal _ _ rfl

/-- `from_elem_count`-style layout refinement at `32`-bit width across the
4-block diamond CFG (`0 -> {1, 2} -> 3`), sealed by `BoolCertCut.seal`. -/
theorem layoutElem32_dom_refines :
    SemRefinesUnder (DomEntryPre (layoutElemDomSrc 32))
      (evalDomSourceBlock (layoutElemDomSrc 32))
      (evalDomCompiledBlock (layoutElemDomOpt 32)) :=
  domSubsume_boolCertCut_sound coreRuleSpecs coreDefaultRulePack.sound 2
    layoutElem32_boolCert

/-- `from_elem_count`-style layout refinement at `64`-bit width. -/
theorem layoutElem64_dom_refines :
    SemRefinesUnder (DomEntryPre (layoutElemDomSrc 64))
      (evalDomSourceBlock (layoutElemDomSrc 64))
      (evalDomCompiledBlock (layoutElemDomOpt 64)) :=
  domSubsume_boolCertCut_sound coreRuleSpecs coreDefaultRulePack.sound 2
    layoutElem64_boolCert

/-- Non-vacuity witness along left diamond path `0 -> 1 -> 3` with
`elems = 5 < 2^28`. -/
theorem layoutElem64_domEntryPre_satisfiable :
    ∃ q, DomEntryPre (layoutElemDomSrc 64) q := by
  refine ⟨([3, 1, 0], fun _ => 5), ?_, ?_, ?_⟩
  · exact .step (.step .base (by rfl)) (by rfl)
  · intro u hu
    dsimp only [revPathTail, natMem, List.foldr] at hu
    cases hU1 : Nat.beq u 1 with
    | true =>
      rw [nat_eq_of_beq hU1]
      have hG1 : evalCoreGuards (fun _ => 5) (layoutElemDomSrc 64).cfg.arena
          (getBlockGuards (layoutElemDomSrc 64).cfg 1) = .ok () := rfl
      have hF1 : extractCoreProvenFacts
          (getBlockFacts (layoutElemDomSrc 64).cfg 1) = [] := rfl
      exact ⟨hG1, by rw [hF1]; exact True.intro⟩
    | false =>
      rw [hU1] at hu
      cases hU0 : Nat.beq u 0 with
      | false =>
        rw [hU0] at hu
        nomatch hu
      | true =>
        rw [nat_eq_of_beq hU0]
        have hG0 : evalCoreGuards (fun _ => 5) (layoutElemDomSrc 64).cfg.arena
            (getBlockGuards (layoutElemDomSrc 64).cfg 0) = .ok () := rfl
        have hF0 : extractCoreProvenFacts
            (getBlockFacts (layoutElemDomSrc 64).cfg 0) = [] := rfl
        exact ⟨hG0, by rw [hF0]; exact True.intro⟩
  · have hF3 : extractCoreProvenFacts
        (getBlockFacts (layoutElemDomSrc 64).cfg
          (layoutElemDomSrc 64).targetBid) = [] := rfl
    rw [hF3]; exact True.intro

/-! ## 3. `TreeCert` Dominator Bridge Receipt (`treeDomSubsumeCutCheck`) -/

@[expose] def treePaddingArena64 : IdxTrie DagNode :=
  buildDagArena64
    [ { op := .var 0, args := [] },        -- 0: len
      { op := .var 1, args := [] },        -- 1: align
      { op := .lit 1, args := [] },        -- 2: 1
      { op := .lit 0, args := [] },        -- 3: 0
      { op := .subWrap, args := [0, 2] },  -- 4: len -_w 1
      { op := .bitNot, args := [4] },      -- 5: !(len -_w 1)
      { op := .subWrap, args := [1, 2] },  -- 6: align -_w 1
      { op := .land, args := [5, 6] },     -- 7: src
      { op := .subWrap, args := [3, 0] },  -- 8: 0 -_w len
      { op := .land, args := [8, 6] },     -- 9: (0 -_w len) & (align -_w 1)
      { op := .land, args := [6, 8] } ]    -- 10: opt

@[expose] def treePaddingDomCfg : TreeDomCfg :=
  { dt := paddingDomTree
    arena := treePaddingArena64
    srcBound := 11
    blockGuards := mkTrieFromPairs
      [(0, [.subNoUnderflow 1 2]), (1, [.subNoUnderflow 1 2])]
    blockFacts := .leaf }

@[expose] def treePaddingDomIn : TreeDomBlockIn :=
  { cfg := treePaddingDomCfg
    targetBid := 1
    srcRetId := 7 }

@[expose] def treePaddingDomOut : TreeCompiledBlockUnit :=
  { guardsOut := []
    arenaOut := treePaddingArena64
    retId := 10 }

@[expose] def treePaddingDomWitness : TreeDomWitness :=
  { domAncestors := [0]
    treeSteps :=
      .branch
        (seq4
          (0, .biRule (.notSubOneToNeg 0 4 2 3) 5 8)
          (1, .refl 6)
          (2, .congBin 7 9 0 1)
          (3, .biRule (.andComm 8 6) 9 10))
        (.single (4, .trans 2 3)) }

private theorem treePadding64_boolCert :
    BoolCertCut (treeDomSubsumeCutCheck 2)
      (treePaddingDomIn, treePaddingDomOut, treePaddingDomWitness) :=
  BoolCertCut.seal _ _ rfl

/-- Negative control: omitting dominating ancestor `0` prevents discharging
block `1`'s `.subNoUnderflow 1 2` guard under `treeDomSubsumeCutCheck`. -/
theorem treePadding64_requires_dom_guard :
    treeDomSubsumeCutCheck 2
      (treePaddingDomIn, treePaddingDomOut,
        { treePaddingDomWitness with domAncestors := [] }) = false :=
  rfl

/-- Satisfiability witness showing `TreeDomEntryPre treePaddingDomIn` is
non-vacuous at concrete path `[1, 0]` and environment `fun _ => 8`. -/
theorem treePadding64_entryPre_sat :
    TreeDomEntryPre treePaddingDomIn ([1, 0], fun _ => 8) := by
  refine ⟨?_, ?_, ?_⟩
  · exact .step .base (by rfl)
  · intro u hIn
    dsimp only [revPathTail, natMem, List.foldr] at hIn
    cases hU0 : Nat.beq u 0 with
    | false => rw [hU0] at hIn; nomatch hIn
    | true =>
      rw [nat_eq_of_beq hU0]
      have hG0 :
          evalGuards
            (valsOfPrefix (fun _ => 8) treePaddingDomIn.cfg.arena
              treePaddingDomIn.cfg.srcBound)
            (getTreeDomGuards treePaddingDomIn.cfg 0) = some true := rfl
      have hF0 :
          extractProvenFacts (getTreeDomFacts treePaddingDomIn.cfg 0) = [] :=
        rfl
      exact ⟨hG0, by rw [hF0]; intro idx _ h; cases idx <;> nomatch h⟩
  · have hF1 :
        extractProvenFacts
          (getTreeDomFacts treePaddingDomIn.cfg treePaddingDomIn.targetBid) =
          [] := rfl
    rw [hF1]; intro idx _ h; cases idx <;> nomatch h

/-- End-to-end 64-bit `TreeCert` dominator bridge receipt sealed via
`BoolCertCut.seal _ _ rfl`, discharging block `1`'s `.subNoUnderflow 1 2` guard
from dominating block `0`'s guard via `guardCondToCtxFact64`. -/
theorem treePadding64_refines :
    SemRefinesUnder (TreeDomEntryPre treePaddingDomIn)
      (evalTreeDomSourceBlock treePaddingDomIn)
      (evalTreeDomCompiledBlock treePaddingDomIn.cfg.srcBound treePaddingDomOut) :=
  treeDomSubsume_boolCertCut_sound 2 treePadding64_boolCert

/-- Explicit `ValOutcome` equivalence bridged directly out of `TreeCert`
(`verifyTreeDagGoal_to_valOutcome_sound`). -/
theorem treePadding64_valOutcome_bridge (env : Nat → Nat) :
    ValOutcome.Refines
      (evalCoreNode env (coreArenaOfDagArena treePaddingArena64) 7)
      (evalCoreNode env (coreArenaOfDagArena treePaddingArena64) 10) := by
  apply verifyTreeDagGoal_to_valOutcome_sound env treePaddingArena64 .leaf
    treePaddingDomWitness.treeSteps 7 10 .refines
  · intro p _ hc; rw [rawTreeGetFuel_leaf] at hc; nomatch hc
  · rfl

/-! ## 4. Custom `OpenRulePack` Extension (`specXorSelfZero`) -/

/-- Domain rule (`ruleId := 100`): `(x ^_w x) ⊑ 0` for safe `x`. -/
@[expose] def specXorSelfZero : OpenRuleSpec CoreRuleWitness where
  ruleId := 100
  polarity := .refines
  check := fun arena _ safe lhs rhs cw =>
    checkCoreBin1 arena lhs (CoreOp.lxor cw.w) cw.n0 cw.n0 &&
    checkCoreLit arena cw.n1 cw.w 0 &&
    isKnownSafe arena safe cw.n0 &&
    Nat.beq rhs cw.n1

theorem specXorSelfZero_sound :
    OpenRuleSound CoreRuleWitness specXorSelfZero := by
  intro env arena _ safe lhs rhs cw _ hSafe hChk
  have hRhs := nat_eq_of_beq (bool_and_right hChk)
  have c2 := bool_and_left hChk
  have hSx := isKnownSafe_sound env arena hSafe (bool_and_right c2)
  have c1 := bool_and_left c2
  have hLit := checkCoreLit_eval env arena (bool_and_right c1)
  have hBin := checkCoreBin1_eval env arena (bool_and_left c1)
  dsimp only [specXorSelfZero, ValOutcome.evalRel, CoreOp.lxor]
  rw [hRhs, hBin, hLit]
  cases hX : evalCoreNode env arena cw.n0 with
  | trap _ => rw [hX] at hSx; exact False.elim hSx
  | immediateUB => rw [hX] at hSx; exact False.elim hSx
  | poison => exact True.intro
  | ok v =>
    dsimp only [evalCoreOp, CoreOp.lxor, evalBitOpW, withArg2, evalBinaryW,
      ValOutcome.seq2, ValOutcome.bind, ValOutcome.Refines]
    rw [Anneal.NatBitwise.xor_self]
    dsimp only [wordW]
    exact Eq.symm (nat_mod_eq_of_lt (pow2W_pos cw.w))

@[expose] def customXorPack : OpenRulePack CoreRuleWitness where
  specs := [specXorSelfZero]
  sound := ⟨specXorSelfZero_sound, True.intro⟩

@[expose] def extendedRulePack : OpenRulePack CoreRuleWitness :=
  OpenRulePack.append coreDefaultRulePack customXorPack

@[expose] def xorCancelArena16Full : IdxTrie CoreNode :=
  buildCoreArena
    [ { op := CoreOp.var 16 0, args := [] },        -- 0: x : u16
      { op := CoreOp.lit 16 0, args := [] },        -- 1: 0 : u16
      { op := CoreOp.lxor 16, args := [0, 0] },     -- 2: x ^ x
      { op := CoreOp.addWrap 16, args := [0, 2] },  -- 3: x + (x ^ x)
      { op := CoreOp.addWrap 16, args := [0, 1] } ] -- 4: x + 0

@[expose] def xorCancelDomInFull : DomBlockIn :=
  { cfg :=
      { dt :=
          { entry := 0, numBlocks := 1,
            idom := mkTrieFromPairs [(0, 0)],
            rank := mkTrieFromPairs [(0, 0)],
            succs := mkTrieFromPairs [(0, [])] }
        arena := xorCancelArena16Full
        nodeBound := 5
        blockGuards := .leaf
        blockFacts := .leaf }
    targetBid := 0
    srcRetId := 3 }

@[expose] def xorCancelDomOutFull : DomBlockOut :=
  { guardsOut := [], arenaOut := xorCancelArena16Full, retId := 0 }

@[expose] def xorCancelWitnessFull : DomBlockWitness CoreRuleWitness :=
  { domAncestors := []
    safeNodes := [0, 1]
    dagSteps :=
      .branch
        (seq4
          (0, .markSafe 0)
          (1, .markSafe 1)
          (2, .refl 0)
          (3, .applyRule 100 2 1 { w := 16, n0 := 0, n1 := 1 }))
        (.branch
          (.single (4, .congBin 3 4 2 3))
          (.branch
            (.single (5, .applyRule 0 4 0 { w := 16, n0 := 0, n1 := 1 }))
            (.single (6, .trans 4 5)))) }

private theorem xorCancel_boolCert :
    BoolCertCut (domSubsumeCutCheck extendedRulePack.specs 2)
      (xorCancelDomInFull, xorCancelDomOutFull, xorCancelWitnessFull) :=
  BoolCertCut.seal _ _ rfl

/-- Verified optimization combining default rule `0` (`specAddZero`) and custom
appended rule `100` (`specXorSelfZero`) at width `16`. -/
theorem extendedRulePack_xorCancel_refines :
    SemRefinesUnder (DomEntryPre xorCancelDomInFull)
      (evalDomSourceBlock xorCancelDomInFull)
      (evalDomCompiledBlock xorCancelDomOutFull) :=
  domSubsume_boolCertCut_sound extendedRulePack.specs extendedRulePack.sound 2
    xorCancel_boolCert

/-! ## 5. `MiniSSA` Multi-Block CFG Optimization & Width Preservation -/

@[expose] def ty64 : SsaTy := { width := 64, signed := false }
@[expose] def ty32 : SsaTy := { width := 32, signed := false }

@[expose] def paddingSsaSrcInsts : List SsaInst :=
  [ .op 0 ty64 (CoreOp.var 64 0) [],
    .op 1 ty64 (CoreOp.var 64 1) [],
    .op 2 ty64 (CoreOp.lit 64 1) [],
    .op 3 ty64 (CoreOp.lit 64 0) [],
    .op 4 ty64 (CoreOp.subWrap 64) [0, 2],
    .op 5 ty64 (CoreOp.bitNot 64) [4],
    .op 6 ty64 (CoreOp.subWrap 64) [1, 2],
    .op 7 ty64 (CoreOp.land 64) [5, 6],
    .op 8 ty64 (CoreOp.subWrap 64) [3, 0],
    .op 9 ty64 (CoreOp.land 64) [8, 6],
    .op 10 ty64 (CoreOp.land 64) [6, 8],
    .guard (.subNoUnderflow 1 2) ]

@[expose] def paddingSsaOptInsts : List SsaInst :=
  [ .op 0 ty64 (CoreOp.var 64 0) [],
    .op 1 ty64 (CoreOp.var 64 1) [],
    .op 2 ty64 (CoreOp.lit 64 1) [],
    .op 3 ty64 (CoreOp.lit 64 0) [],
    .op 4 ty64 (CoreOp.subWrap 64) [0, 2],
    .op 5 ty64 (CoreOp.bitNot 64) [4],
    .op 6 ty64 (CoreOp.subWrap 64) [1, 2],
    .op 7 ty64 (CoreOp.land 64) [5, 6],
    .op 8 ty64 (CoreOp.subWrap 64) [3, 0],
    .op 9 ty64 (CoreOp.land 64) [8, 6],
    .op 10 ty64 (CoreOp.land 64) [6, 8] ]

/-- 2-block `MiniSSA` CFG: Block `0` executes dominator guard `.nonzero 1` and
jumps to Block `1`; Block `1` executes `paddingSsaSrcInsts` /
`paddingSsaOptInsts`. -/
@[expose] def paddingSsaEntryInsts : List SsaInst :=
  [ .op 0 ty64 (CoreOp.var 64 0) [],
    .op 1 ty64 (CoreOp.var 64 1) [],
    .guard (.nonzero 1) ]

@[expose] def paddingSsaSrcFn : SsaFunc :=
  { entry := 0
    numBlocks := 2
    blocks := mkTrieFromPairs
      [ (0, { params := [], insts := paddingSsaEntryInsts,
              term := .jump 1 [] }),
        (1, { params := [], insts := paddingSsaSrcInsts,
              term := .ret 7 }) ] }

@[expose] def paddingSsaOptFn : SsaFunc :=
  { entry := 0
    numBlocks := 2
    blocks := mkTrieFromPairs
      [ (0, { params := [], insts := paddingSsaEntryInsts,
              term := .jump 1 [] }),
        (1, { params := [], insts := paddingSsaOptInsts,
              term := .ret 10 }) ] }

/-- Concrete `MiniSSA` multi-block CFG test runs:
- `len = 13`, `align = 8` -> `.returned 3 ()` (`13 + 3 = 16`, a multiple of `8`)
- `len = 13`, `align = 0` -> `.aborted ()` (trapped at `.nonzero 1` guard). -/
private theorem ssaCfg_returned_of_beq (fn : SsaFunc) (env : Nat → Nat)
    (fuel : Nat) (args : List (ValOutcome Nat)) (expected : Nat)
    (hB : ValOutcome.beq Nat.beq
      (match evalSsaCfgFuel fn env fuel (fn.entry, args) with
       | none => .immediateUB
       | some v => v)
      (.ok expected) = true) :
    evalSsaCfg fn fuel (args, env) (.returned expected ()) := by
  have hV := valOutcome_eq_of_beq Nat.beq nat_eq_of_beq hB
  dsimp only [evalSsaCfg]
  cases hEv : evalSsaCfgFuel fn env fuel (fn.entry, args) with
  | none => rw [hEv] at hV; nomatch hV
  | some v => rw [hEv] at hV; dsimp only at hV; rw [hV]; rfl

theorem miniSsa_padding_concrete_runs :
    evalSsaCfg paddingSsaSrcFn 4
      ([], fun i => match i with | 0 => 13 | _ + 1 => 8) (.returned 3 ()) ∧
    evalSsaCfg paddingSsaOptFn 4
      ([], fun i => match i with | 0 => 13 | _ + 1 => 8) (.returned 3 ()) ∧
    evalSsaCfg paddingSsaSrcFn 4
      ([], fun i => match i with | 0 => 13 | _ + 1 => 0) (.aborted ()) := by
  refine ⟨?_, ?_, rfl⟩
  · exact ssaCfg_returned_of_beq paddingSsaSrcFn
      (fun i => match i with | 0 => 13 | _ + 1 => 8) 4 [] 3 (by decide)
  · exact ssaCfg_returned_of_beq paddingSsaOptFn
      (fun i => match i with | 0 => 13 | _ + 1 => 8) 4 [] 3 (by decide)

/-- End-to-end 2-block `MiniSSA` CFG refinement via `ssaCfg_domSubsumeCut_sound`
and `padding64_boolCert`. -/
theorem miniSsa_padding64_cfg_refines (fuel : Nat) :
    SsaRefinesUnder (fun q => q.1 = []) paddingSsaSrcFn paddingSsaOptFn fuel := by
  let Inv : Nat → List (ValOutcome Nat) → (Nat → Nat) → Prop :=
    fun bid args env =>
      args = [] ∧
      (bid = 0 ∨ (bid = 1 ∧ 0 < word64 (env 1)))
  refine ssaCfg_domSubsumeCut_sound coreRuleSpecs coreDefaultRulePack.sound 2
    padding64_boolCert paddingSsaSrcFn paddingSsaOptFn fuel rfl
    (fun q => q.1 = []) Inv
    (fun q hQ => ⟨hQ, Or.inl rfl⟩)
    ?_ ?_
    { params := [], insts := paddingSsaSrcInsts, term := .ret 7 }
    { params := [], insts := paddingSsaOptInsts, term := .ret 10 }
    (paddingDomSrc 64).cfg.nodeBound
    rfl rfl rfl rfl
  · intro bid args env hInv hNe1
    cases hInv.2 with
    | inr hB1 => exact False.elim (hNe1 hB1.1)
    | inl hB0 =>
      rw [hB0, hInv.1]
      have hGet0S : idxTrieGet paddingSsaSrcFn.blocks 0 =
          some { params := [], insts := paddingSsaEntryInsts,
                 term := .jump 1 [] } := rfl
      have hGet0T : idxTrieGet paddingSsaOptFn.blocks 0 =
          some { params := [], insts := paddingSsaEntryInsts,
                 term := .jump 1 [] } := rfl
      have hStepEntry : ∀ (fn : SsaFunc),
          idxTrieGet fn.blocks 0 =
            some { params := [], insts := paddingSsaEntryInsts,
                   term := .jump 1 [] } →
          ssaStep fn env (0, []) =
            match Nat.blt 0 (word64 (env 1)) with
            | true => .step (1, [])
            | false => .done (.trap .assertFail) := by
        intro fn hBlk
        dsimp only [ssaStep]
        rw [hBlk]
        dsimp only [paddingSsaEntryInsts, bindBlockParams, execSsaInsts,
          execSsaInst, evalCoreOp, CoreOp.var, withArg0, lookupSsaRegs,
          List.foldr, ValOutcome.bind, execSsaGuard, evalSsaGuard, getSsaReg,
          ValOutcome.bindStrict, evalSsaTerm]
        rw [idxTrieGet_set_same]
        dsimp only [ValOutcome.bindStrict]
        rw [wordW_64_eq_word64 (env 1)]
        cases Nat.blt 0 (word64 (env 1)) with
        | true => rfl
        | false => rfl
      have hS := hStepEntry paddingSsaSrcFn hGet0S
      have hT := hStepEntry paddingSsaOptFn hGet0T
      cases hBlt : Nat.blt 0 (word64 (env 1)) with
      | false =>
        rw [hBlt] at hS hT
        rw [hS]
        exact ⟨.assertFail, hT⟩
      | true =>
        rw [hBlt] at hS hT
        rw [hS]
        exact ⟨hT, rfl, Or.inr ⟨rfl, (nat_blt_iff 0 (word64 (env 1))).1 hBlt⟩⟩
  · intro args env hInv
    cases hInv.2 with
    | inl hB0 => nomatch hB0
    | inr hB1 =>
      have hGet1 : idxTrieGet (paddingArenaW 64) 1 =
          some ⟨CoreOp.var 64 1, []⟩ := rfl
      have hN1 : evalCoreNode env (paddingArenaW 64) 1 =
          .ok (word64 (env 1)) := by
        dsimp only [evalCoreNode]; rw [evalCoreNodeFuel_step, hGet1]; rfl
      have hGds0 : getBlockGuards (paddingDomCfg 64) 0 = [.nonzero 1] := rfl
      have hF0 : extractCoreProvenFacts
          (getBlockFacts (paddingDomCfg 64) 0) = [] := rfl
      have hF1 : extractCoreProvenFacts
          (getBlockFacts (paddingDomCfg 64) 1) = [] := rfl
      refine ⟨hInv.1, [1, 0], .step .base (by rfl), ?_, ?_⟩
      · intro u hu
        dsimp only [revPathTail, natMem, List.foldr] at hu
        cases hU0 : Nat.beq u 0 with
        | false => rw [hU0] at hu; nomatch hu
        | true =>
          rw [nat_eq_of_beq hU0]
          refine ⟨?_, ?_⟩
          · dsimp only [paddingDomSrc]
            rw [hGds0]
            dsimp only [evalCoreGuards, List.foldr, evalCoreGuard]
            change ValOutcome.bindStrict
              ((evalCoreNode env (paddingArenaW 64) 1).bindStrict
                (fun v => .ok (Nat.blt 0 v)))
              (fun ok => if ok then .ok () else .trap .assertFail) = .ok ()
            rw [hN1]
            dsimp only [ValOutcome.bindStrict]
            rw [(nat_blt_iff 0 (word64 (env 1))).2 hB1.2]
            rfl
          · dsimp only [paddingDomSrc]; rw [hF0]; exact True.intro
      · dsimp only [paddingDomSrc]; rw [hF1]; exact True.intro

/-- Width well-typedness preservation canary: executing `32`-bit `MiniSSA`
instructions preserves `< 2 ^ 32` across every live register. -/
theorem miniSsa_32bit_wellTyped_canary (env : Nat → Nat)
    {locOut : IdxTrie (ValOutcome Nat)}
    (hEx :
      execSsaInsts env
        [ .op 0 ty32 (CoreOp.var 32 0) [],
          .op 1 ty32 (CoreOp.lit 32 7) [],
          .op 2 ty32 (CoreOp.addWrap 32) [0, 1] ] .leaf = .ok locOut) :
    SsaLocalsWellTyped (fun _ => 32) locOut := by
  refine execSsaInsts_wellTyped env (fun _ => 32) _ ?_ ?_ hEx
  · dsimp only [SsaInstsWidthMatch, List.foldr]
    exact ⟨⟨by decide, rfl, rfl⟩, ⟨by decide, rfl, rfl⟩,
      ⟨by decide, rfl, rfl⟩, True.intro⟩
  · intro r _ v hG
    rw [idxTrieGet_leaf] at hG
    nomatch hG

/-! ## 6. Nine Non-Vacuous Negative Soundness Controls -/

@[expose] def negCoreArena : IdxTrie CoreNode :=
  buildCoreArena
    [ { op := CoreOp.var 64 0, args := [] },        -- 0: x
      { op := CoreOp.lit 64 0, args := [] },        -- 1: 0
      { op := CoreOp.lit 64 1, args := [] },        -- 2: 1
      { op := CoreOp.land 64, args := [0, 1] },     -- 3: x & 0
      { op := CoreOp.freeze 64 7, args := [3] },    -- 4: freeze (x & 0)
      { op := CoreOp.freeze 64 7, args := [1] },    -- 5: freeze 0
      { op := CoreOp.udiv 64, args := [2, 0] },     -- 6: 1 / x (can trap!)
      { op := CoreOp.land 64, args := [6, 1] },     -- 7: (1 / x) & 0
      { op := CoreOp.addChecked 64, args := [0, 2] }, -- 8: checked x + 1
      { op := CoreOp.addWrap 64, args := [6, 8] },  -- 9: (1/x) + (x+1)
      { op := CoreOp.addWrap 64, args := [8, 6] } ] -- 10: (x+1) + (1/x)

/-- Negative Control 1: `.symm` on `.refines` (`x & 0 ⊑ 0`) is rejected by
`verifyOpenDagGoal`, and the inverted claim fails semantically at `.poison`. -/
theorem negCore1_symmOnRefines_rejected :
    verifyOpenDagGoal coreRuleSpecs negCoreArena .leaf
      (seq2
        (0, .markSafe 0)
        (1, .applyRule 15 3 1 { w := 64, n0 := 0, n1 := 1 }))
      1 3 .refines = false ∧
    verifyOpenDagGoal coreRuleSpecs negCoreArena .leaf
      (.branch
        (seq2
          (0, .markSafe 0)
          (1, .applyRule 15 3 1 { w := 64, n0 := 0, n1 := 1 }))
        (.single (2, .symm 1)))
      1 3 .refines = false ∧
    ¬ ValOutcome.Refines (.ok 0)
        (evalCoreOp (fun _ => 0) (CoreOp.land 64) [.poison, .ok 0]) :=
  ⟨rfl, rfl, fun h => h⟩

/-- Negative Control 2: Lifting `.refines` (`x & 0 ⊑ 0`) under `.ctrl .freeze`
is rejected by `verifyOpenDagGoal`, backed by `ValOutcome.freeze_not_mono`. -/
theorem negCore2_dirRefineUnderFreeze_rejected :
    verifyOpenDagGoal coreRuleSpecs negCoreArena .leaf
      (.branch
        (seq2
          (0, .markSafe 0)
          (1, .applyRule 15 3 1 { w := 64, n0 := 0, n1 := 1 }))
        (.single (2, .congUn 4 5 1)))
      4 5 .refines = false ∧
    ValOutcome.Refines (.poison : ValOutcome Nat) (.ok 5) ∧
    ¬ ValOutcome.Refines (ValOutcome.freeze 0 .poison)
        (ValOutcome.freeze 0 (.ok 5)) :=
  ⟨rfl, ValOutcome.freeze_not_mono⟩

/-- Negative Control 3: `landZero` (`ruleId := 15`) and `addComm`
(`ruleId := 5`) are BOTH rejected when applied to unsafe `udiv` (`node 6`, not
safe!), backed by concrete `.trap` separation witnesses. -/
theorem negCore3_trapOpUnsafe_rejected :
    verifyOpenDagGoal coreRuleSpecs negCoreArena .leaf
      (.single (0, .applyRule 15 7 1 { w := 64, n0 := 6, n1 := 1 }))
      7 1 .refines = false ∧
    verifyOpenDagGoal coreRuleSpecs negCoreArena .leaf
      (.single (0, .applyRule 5 9 10 { w := 64, n0 := 6, n1 := 8 }))
      9 10 .eqExact = false ∧
    ¬ ValOutcome.Refines
        (evalCoreNode (fun _ => 0) negCoreArena 7)
        (evalCoreNode (fun _ => 0) negCoreArena 1) ∧
    evalCoreNode (fun _ => 0) negCoreArena 6 = .trap .intDivByZero ∧
    evalCoreNode (fun _ => u64Max) negCoreArena 8 = .trap .intOverflow :=
  ⟨rfl, rfl, (fun h => h), rfl, rfl⟩

/-- Left-to-right `seq2` trap-order sensitivity distinguishes `(a + b)` from
`(b + a)` on distinct traps, refuting naive trap-ignoring `addComm`, and
preserves RHS `.trap`/`.immediateUB` under LHS `.poison`, fail-closed
`CoreOp.ext` (`0..3` operands -> `.trap (.userTrap dialectId)`), and eager
`CoreOp.select` arm trap propagation. -/
theorem negCore3b_trapOrderDistinguishes :
    evalCoreOp (fun _ => 0) (CoreOp.addWrap 64)
      [.trap .intDivByZero, .trap .intOverflow] = .trap .intDivByZero ∧
    evalCoreOp (fun _ => 0) (CoreOp.addWrap 64)
      [.trap .intOverflow, .trap .intDivByZero] = .trap .intOverflow ∧
    evalCoreOp (fun _ => 0) (CoreOp.addWrap 64)
      [.poison, .trap .intDivByZero] = .trap .intDivByZero ∧
    evalCoreOp (fun _ => 0) (CoreOp.addWrap 64)
      [.poison, .immediateUB] = .immediateUB ∧
    evalCoreOp (fun _ => 0) (CoreOp.ext 64 2 7 0) [] = .trap (.userTrap 2) ∧
    evalCoreOp (fun _ => 0) (CoreOp.ext 64 2 7 0) [.ok 1, .ok 2] =
      .trap (.userTrap 2) ∧
    evalCoreOp (fun _ => 0) (CoreOp.ext 64 2 7 0) [.trap .intDivByZero] =
      .trap .intDivByZero ∧
    evalCoreOp (fun _ => 0) (CoreOp.ext 64 2 7 0) [.poison, .immediateUB] =
      .immediateUB ∧
    evalCoreOp (fun _ => 0) (CoreOp.select 64)
      [.poison, .trap .intDivByZero, .ok 0] = .trap .intDivByZero ∧
    evalCoreOp (fun _ => 0) (CoreOp.select 64)
      [.ok 1, .ok 42, .trap .intOverflow] = .trap .intOverflow ∧
    evalCoreOp (fun _ => 0) (CoreOp.select 64)
      [.ok 1, .ok 42, .poison] = .ok 42 ∧
    evalCoreOp (fun _ => 0) (CoreOp.addWrap 64)
      [.trap .intDivByZero, .trap .intOverflow] ≠
    evalCoreOp (fun _ => 0) (CoreOp.addWrap 64)
      [.trap .intOverflow, .trap .intDivByZero] := by
  refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, ?_⟩
  intro h; cases h

/-- Negative Control 4: Eliding a `CoreGuard` whose operand is trapping
(`node 6 = 1 / x`, not safe) is rejected by `domSubsumeCheck`. -/
theorem negCore4_trapGuardElision_rejected :
    let srcTrap : DomBlockIn :=
      { cfg :=
          { dt := paddingDomTree
            arena := negCoreArena
            nodeBound := 7
            blockGuards := mkTrieFromPairs [(1, [.ltPow2 6 8])]
            blockFacts := mkTrieFromPairs
              [(0, [{ tier := .proven, fact := .ltPow2 6 8 }])] }
        targetBid := 1
        srcRetId := 1 }
    let outTrap : DomBlockOut :=
      { guardsOut := [], arenaOut := negCoreArena, retId := 1 }
    let wTrap : DomBlockWitness CoreRuleWitness :=
      { domAncestors := [0], safeNodes := [0, 1, 2], dagSteps := .single (0, .refl 1) }
    domSubsumeCheck coreRuleSpecs srcTrap outTrap wTrap = false ∧
    evalDomSourceBlock srcTrap ([1, 0], fun _ => 0) (.aborted ()) ∧
    evalDomCompiledBlock outTrap ([1, 0], fun _ => 0) (.returned 0 ()) :=
  ⟨rfl, rfl, rfl⟩

/-- Negative Control 5: Non-dominating sibling claim in diamond CFG
(`0 -> {1, 2} -> 3`): claiming sibling `1` dominates `3` fails
`checkStrictDoms` and `domSubsumeCheck`. -/
theorem negCore5_nonDominatingSibling_rejected :
    let badW : DomBlockWitness CoreRuleWitness :=
      { domAncestors := [1]
        safeNodes := [0, 1, 2, 3, 4, 5, 6, 7, 8]
        dagSteps := (layoutElemWitness 64).dagSteps }
    checkStrictDoms layoutDiamondDomTree 3 [1] = false ∧
    domSubsumeCheck coreRuleSpecs (layoutElemDomSrc 64) (layoutElemDomOpt 64) badW =
      false :=
  ⟨rfl, rfl⟩

/-- Negative Control 6: Cyclic / bad-rank `DomTreeCert` fails `checkDomTree`.
-/
theorem negCore6_cyclicDomTree_rejected :
    let badDt : DomTreeCert :=
      { entry := 0
        numBlocks := 3
        idom := mkTrieFromPairs [(0, 0), (1, 2), (2, 1)]
        rank := mkTrieFromPairs [(0, 0), (1, 1), (2, 1)]
        succs := mkTrieFromPairs [(0, [1]), (1, [2]), (2, [])] }
    checkDomTree badDt = false :=
  rfl

/-- Negative Control 7: `.fuzz` and `.sorryStub` candidate facts cannot
discharge guards under `domSubsumeCheck`. -/
theorem negCore7_fuzzAndSorryFacts_rejected :
    let srcFuzz : DomBlockIn :=
      { cfg :=
          { dt := paddingDomTree
            arena := paddingArenaW 64
            nodeBound := 11
            blockGuards := mkTrieFromPairs [(1, [.subNoUnderflow 1 2])]
            blockFacts := mkTrieFromPairs
              [(0, [{ tier := .fuzz, fact := .geConst 1 1 },
                    { tier := .sorryStub, fact := .nonzero 1 }])] }
        targetBid := 1
        srcRetId := 7 }
    domSubsumeCheck coreRuleSpecs srcFuzz (paddingDomOpt 64)
      (paddingDomWitness 64) = false :=
  rfl

/-- Negative Control 8: Width separation (`w = 32` vs `w = 64`):
`addChecked 32` at `(2^32 - 1) + 1` traps `.intOverflow`, while `addChecked 64`
returns `.ok (2^32)`. -/
theorem negCore8_width32Vs64_separation :
    evalCoreOp (fun _ => 0) (CoreOp.addChecked 32)
      [.ok 4294967295, .ok 1] = .trap .intOverflow ∧
    evalCoreOp (fun _ => 0) (CoreOp.addChecked 64)
      [.ok 4294967295, .ok 1] = .ok 4294967296 :=
  ⟨rfl, rfl⟩

/-- Negative Control 9: $O(1)$ witness budget bound rejects oversized trace
(`domSubsumeCutCheck coreRuleSpecs 0` rejects `paddingDomWitness 64`). -/
theorem negCore9_witnessOversized_rejected :
    domSubsumeCutCheck coreRuleSpecs 0
      (paddingDomSrc 64, paddingDomOpt 64, paddingDomWitness 64) = false :=
  rfl

end Anneal.Backend.Core.Canaries

end
