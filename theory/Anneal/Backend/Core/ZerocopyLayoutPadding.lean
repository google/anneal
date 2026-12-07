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
public import Init.Data.BitVec.BasicAux
public import Init.Data.Nat.Basic
public import Init.Data.List.Basic
public import Init.Data.Option.Basic
public import Trusted
public import Trusted.MirAst
public import Trusted.MirSemantics
public import Anneal.InitLemmas
public import Anneal.NatBitwise
public import Anneal.PTree
public import Anneal.MirWp
public import Anneal.Backend.Rules
public import Anneal.Backend.CtxFact
public import Anneal.Backend.TreeCert.Data
public import Anneal.Backend.Core
public import Anneal.PureLift.Lens
public import Anneal.PureLift.Plan

public section

/-!
# Extensible Open-Rule Proof: `TrailingSliceLayout::padding_for_elems`
# (`Anneal.Backend.Core.ZerocopyLayoutPadding`)

Decoupled Pass-1 (`0`-TCB) demonstration of `OpenRulePack` extensibility wired
end-to-end from `Trusted.MirAst.Body` through `MirCaptureBridge`,
`FreezeOracle`, and `Anneal.MirWp.Returns`:

1. **Positive Shift-Mask Annihilation (`specShlMaskZero`, `ruleId := 25`):**
   Extends the 25-rule `coreFreezeRuleSpecs` pack in userland without editing
   `OpenRulePack.lean` or `FreezeOracle.lean`: proves `specShlMaskZero_sound`
   (`((x <<<_w sh) &_w (2 ^ sh - 1)) ⊑ 0` for safe `x` and `sh < w`) and
   `specShlMaskZero_oraclePreserving`, assembling `paddingRuleSpecs` and the
   extensible `.refines` MIR capture gate `ext_mir_capture_refines_gate`.
2. **`TrailingSliceLayout::padding_for_elems` (`zerocopy/src/layout.rs:360`)
   for `size_align = 4`, `elem_size = elem_unit.wrapping_mul(4)`:**
   Lowers the full 11-statement wrapping MIR body (`elem_remainder`,
   `trailing_remainder`, `rounding_input`, `rounding_padding`, and modular
   `size_base + size_phase - offset + rounding_padding`) via
   `lowerMirBodyToCore .isize` (`padElemsMirBody`), certifies elimination of
   `elems` and `elem_unit` via `verifyOpenDagGoal paddingRuleSpecs ... = true`
   (`rfl`), and concludes unconditional `Anneal.MirWp.Returns` equality to the
   phase-only expression
   `((size_base +_w size_phase) -_w offset) +_w (!(size_phase -_w 1) &_w 3)`
   (`zc_mir_padding_for_elems_independent`).
3. **Fail-Closed Negative Controls:**
   - Unaligned element size (`elem_size = elem_unit.wrapping_mul(1)` with
     `size_align = 4`) falsifies element-count independence (`elems = 0`
     returns `0` vs. `elems = 1` returns `3` on `Trusted.MirSemantics`).
   - `specShlMaskZero` rejects potentially trapping (`trapAlways`) LHS inputs
     when not marked safe and rejects shifts `sh ≥ w`.
-/

namespace Anneal.Backend.Core.ZerocopyLayoutPadding

open Trusted.MirAst Trusted.MirSemantics Anneal.InitLemmas Anneal.NatBitwise
open Anneal.PTree Anneal.MirWp Anneal.Backend Anneal.Backend.Core
open Anneal.PureLift

@[expose] def zlpUsizeConst (n : Nat) : Operand :=
  .constant { ty := .int .isize false, lit := .scalar (BitVec.ofNat 128 n) }

/-! ## 1. Local Arithmetic & Freeze-Oracle Helpers -/

private theorem zlp_two_pow_gt_self : ∀ n : Nat, n < Nat.pow 2 n
  | 0 => by decide
  | n + 1 => by
    have ih := zlp_two_pow_gt_self n
    have hPos := nat_two_pow_pos n
    rw [nat_pow_succ, Nat.mul_two]
    exact Nat.lt_of_lt_of_le (Nat.add_lt_add_right ih _)
      (Nat.add_le_add_left hPos _)

private theorem zlp_pow_add_split (sh w : Nat) (h : sh ≤ w) :
    pow2W w = pow2W sh * pow2W (w - sh) := by
  have hSum : sh + (w - sh) = w := Nat.add_sub_of_le h
  have hPow := nat_pow_add 2 sh (w - sh)
  rw [hSum] at hPow
  exact hPow

private theorem zlp_wordW_shl_eq {w a sh : Nat} (hSh : sh < w) :
    wordW w (Nat.shiftLeft (wordW w a)
      (if Nat.beq w 0 then 0 else Nat.mod (wordW w sh) w)) =
      wordW w (wordW w a * pow2W sh) := by
  have hWPos : 0 < w := Nat.lt_of_le_of_lt (Nat.zero_le sh) hSh
  have hNe0 : Nat.beq w 0 = false := by
    cases hB : Nat.beq w 0 with
    | false => rfl
    | true =>
      have h0 := nat_eq_of_beq hB
      rw [h0] at hWPos
      nomatch hWPos
  have hShLtW : sh < pow2W w :=
    Nat.lt_trans hSh (zlp_two_pow_gt_self w)
  have hMod : Nat.mod (wordW w sh) w = sh := by
    rw [wordW_of_lt hShLtW]
    exact nat_mod_eq_of_lt hSh
  have hSl :
      Nat.shiftLeft (wordW w a) sh = wordW w a * Nat.pow 2 sh :=
    Nat.shiftLeft_eq _ _
  have hIfFalse :
      (if false = true then 0 else Nat.mod (wordW w sh) w) =
        Nat.mod (wordW w sh) w :=
    rfl
  rw [hNe0, hIfFalse, hMod, hSl]
  rfl

private theorem zlp_shl_mask_zero {w sh v : Nat} (hSh : sh < w) :
    Nat.land
      (wordW w (Nat.shiftLeft (wordW w v)
        (if Nat.beq w 0 then 0 else Nat.mod (wordW w sh) w)))
      (wordW w (pow2W sh - 1)) = 0 := by
  have hShLe : sh ≤ w := Nat.le_of_lt hSh
  have hPowLt : pow2W sh - 1 < pow2W w :=
    Nat.lt_of_lt_of_le (Nat.sub_lt (pow2W_pos sh) (by decide))
      (nat_two_pow_le_of_le hShLe)
  have hPowEq : pow2W sh = Nat.pow 2 sh := rfl
  rw [wordW_of_lt hPowLt, zlp_wordW_shl_eq hSh, hPowEq,
      Anneal.NatBitwise.land_two_pow_sub_one_eq_mod _ sh, ← hPowEq]
  dsimp only [wordW]
  rw [zlp_pow_add_split sh w hShLe, nat_mod_mod_mul_left]
  exact Nat.mul_mod_left _ (pow2W sh)

private theorem zlp_bool_and_intro {a b : Bool}
    (ha : a = true) (hb : b = true) : (a && b) = true := by
  rw [ha, hb]
  rfl

private theorem zlp_resolveFreezeOp_eq_of_nonFreeze (envFrz : Nat → Nat)
    (op : CoreOp) (hNf : OpTag.beq op.tag (.ctrl .freeze) = false) :
    resolveFreezeOp envFrz op = op := by
  cases op with
  | mk tag width srcW imm0 imm1 =>
    cases tag with
    | arith _ => rfl
    | bit _ => rfl
    | cmp _ => rfl
    | cast _ => rfl
    | ctrl c =>
      cases c with
      | var => rfl
      | lit => rfl
      | select => rfl
      | guardTrap => rfl
      | trapAlways => rfl
      | ext => rfl
      | freeze => nomatch hNf

private theorem zlp_checkNodeSafeOneStep_resolve (envFrz : Nat → Nat)
    (arena : IdxTrie CoreNode) (safe : IdxTrie Nat) (nid : Nat) :
    checkNodeSafeOneStep (resolveFreezeArena envFrz arena) safe nid =
      checkNodeSafeOneStep arena safe nid := by
  dsimp only [checkNodeSafeOneStep, resolveFreezeArena]
  rw [idxTrieGet_map17]
  cases idxTrieGet arena nid with
  | none => rfl
  | some d =>
    dsimp only [resolveFreezeNode]
    rw [resolveFreezeOp_tag]

private theorem zlp_isKnownSafe_resolve (envFrz : Nat → Nat)
    (arena : IdxTrie CoreNode) (safe : IdxTrie Nat) (nid : Nat) :
    isKnownSafe (resolveFreezeArena envFrz arena) safe nid =
      isKnownSafe arena safe nid := by
  dsimp only [isKnownSafe]
  cases idxTrieGet safe nid with
  | none => exact zlp_checkNodeSafeOneStep_resolve envFrz arena safe nid
  | some st =>
    dsimp only
    cases Nat.beq st nid with
    | true => rfl
    | false => exact zlp_checkNodeSafeOneStep_resolve envFrz arena safe nid

private theorem zlp_checkCoreLit_resolve (envFrz : Nat → Nat)
    (arena : IdxTrie CoreNode) (nid w v : Nat)
    (h : checkCoreLit arena nid w v = true) :
    checkCoreLit (resolveFreezeArena envFrz arena) nid w v = true := by
  dsimp only [checkCoreLit, getCoreLitVal, resolveFreezeArena] at h
  dsimp only [checkCoreLit, getCoreLitVal, resolveFreezeArena]
  rw [idxTrieGet_map17]
  cases hG : idxTrieGet arena nid with
  | none => rw [hG] at h; nomatch h
  | some d =>
    rw [hG] at h
    dsimp only [resolveFreezeNode] at h
    dsimp only [resolveFreezeNode]
    cases hA : d.args with
    | cons _ _ => rw [hA] at h; nomatch h
    | nil =>
      rw [hA] at h
      dsimp only at h
      dsimp only
      cases hTw : (OpTag.beq d.op.tag (.ctrl .lit) && Nat.beq d.op.width w) with
      | false => rw [hTw] at h; nomatch h
      | true =>
        rw [hTw] at h
        have hTagEq : d.op.tag = .ctrl .lit :=
          opTag_eq_of_beq (bool_and_left hTw)
        have hNf : OpTag.beq d.op.tag (.ctrl .freeze) = false := by
          rw [hTagEq]; rfl
        rw [zlp_resolveFreezeOp_eq_of_nonFreeze envFrz d.op hNf, hTw]
        exact h

private theorem zlp_getCoreBinOp_resolve (envFrz : Nat → Nat)
    (arena : IdxTrie CoreNode) (nid : Nat) :
    getCoreBinOp (resolveFreezeArena envFrz arena) nid =
      match getCoreBinOp arena nid with
      | none => none
      | some (op, a0, a1) => some (resolveFreezeOp envFrz op, a0, a1) := by
  dsimp only [getCoreBinOp, resolveFreezeArena]
  rw [idxTrieGet_map17]
  cases idxTrieGet arena nid with
  | none => rfl
  | some d =>
    dsimp only [resolveFreezeNode]
    cases d.args with
    | nil => rfl
    | cons x0 r1 =>
      cases r1 with
      | nil => rfl
      | cons x1 r2 =>
        cases r2 with
        | cons _ _ => rfl
        | nil =>
          dsimp only
          cases Nat.blt x0 nid && Nat.blt x1 nid with
          | false => rfl
          | true => rfl

private theorem zlp_checkCoreBin1_resolve_nonFreeze (envFrz : Nat → Nat)
    (arena : IdxTrie CoreNode) (nid : Nat) (op : CoreOp) (a0 a1 : Nat)
    (hNf : OpTag.beq op.tag (.ctrl .freeze) = false)
    (h : checkCoreBin1 arena nid op a0 a1 = true) :
    checkCoreBin1 (resolveFreezeArena envFrz arena) nid op a0 a1 = true := by
  dsimp only [checkCoreBin1] at h
  dsimp only [checkCoreBin1]
  rw [zlp_getCoreBinOp_resolve]
  cases hB : getCoreBinOp arena nid with
  | none => rw [hB] at h; nomatch h
  | some u =>
    cases u with
    | mk op2 aa =>
      cases aa with
      | mk x0 x1 =>
        rw [hB] at h
        dsimp only at h
        dsimp only
        have hX1 := nat_eq_of_beq (bool_and_right h)
        have c1 := bool_and_left h
        have hX0 := nat_eq_of_beq (bool_and_right c1)
        have hOp := coreOp_eq_of_beq (bool_and_left c1)
        rw [hOp, hX0, hX1, zlp_resolveFreezeOp_eq_of_nonFreeze envFrz op hNf,
            coreOp_beq_refl, nat_beq_refl, nat_beq_refl]
        rfl

/-! ## 2. Userland Extension Rule: `specShlMaskZero` & Extensible Gate -/

/-- Width-parametric shift-mask annihilation (`ruleId := 25`):
`((x <<<_w sh) &_w (2 ^ sh - 1)) ⊑ 0` for `sh < w` and safe `x`.
Witness fields: `n0 = x`, `n1 = shId`, `n2 = zeroId`, `n3 = maskId`,
`n4 = shlId`, `imm0 = sh`. -/
@[expose] def specShlMaskZero : OpenRuleSpec CoreRuleWitness where
  ruleId := 25
  polarity := .refines
  check := fun arena _ safe lhs rhs cw =>
    Nat.blt cw.imm0 cw.w &&
    isKnownSafe arena safe cw.n0 &&
    checkCoreLit arena cw.n1 cw.w cw.imm0 &&
    checkCoreLit arena cw.n2 cw.w 0 &&
    checkCoreLit arena cw.n3 cw.w (pow2W cw.imm0 - 1) &&
    checkCoreBin1 arena cw.n4 (CoreOp.shl cw.w) cw.n0 cw.n1 &&
    checkCoreBin1 arena lhs (CoreOp.land cw.w) cw.n4 cw.n3 &&
    Nat.beq rhs cw.n2

theorem specShlMaskZero_sound :
    OpenRuleSound CoreRuleWitness specShlMaskZero := by
  intro env arena _ safe lhs rhs cw _ hSafe hChk
  have hRhs := nat_eq_of_beq (bool_and_right hChk)
  have c6 := bool_and_left hChk
  have hLhs := checkCoreBin1_eval env arena (bool_and_right c6)
  have c5 := bool_and_left c6
  have hShl := checkCoreBin1_eval env arena (bool_and_right c5)
  have c4 := bool_and_left c5
  have hLitMask := checkCoreLit_eval env arena (bool_and_right c4)
  have c3 := bool_and_left c4
  have hLit0 := checkCoreLit_eval env arena (bool_and_right c3)
  have c2 := bool_and_left c3
  have hLitSh := checkCoreLit_eval env arena (bool_and_right c2)
  have c1 := bool_and_left c2
  have hSx := isKnownSafe_sound env arena hSafe (bool_and_right c1)
  have hShLt := (nat_blt_iff cw.imm0 cw.w).1 (bool_and_left c1)
  dsimp only [specShlMaskZero, ValOutcome.evalRel, CoreOp.land, CoreOp.shl]
  rw [hRhs, hLhs, hShl, hLit0, hLitMask, hLitSh]
  cases hX : evalCoreNode env arena cw.n0 with
  | trap _ => rw [hX] at hSx; exact False.elim hSx
  | immediateUB => rw [hX] at hSx; exact False.elim hSx
  | poison => exact True.intro
  | ok v =>
    dsimp only [evalCoreOp, CoreOp.land, CoreOp.shl, evalBitOpW, withArg2,
      evalBinaryW, ValOutcome.seq2, ValOutcome.bind, ValOutcome.Refines]
    repeat rw [wordW_idem]
    rw [wordW_of_lt (pow2W_pos cw.w)]
    exact zlp_shl_mask_zero hShLt

theorem specShlMaskZero_oraclePreserving :
    OraclePreservingSpec specShlMaskZero := by
  intro envFrz arena _ safe lhs rhs cw h
  dsimp only [specShlMaskZero] at h
  dsimp only [specShlMaskZero]
  have c6 := bool_and_left h; have c5 := bool_and_left c6
  have c4 := bool_and_left c5; have c3 := bool_and_left c4
  have c2 := bool_and_left c3; have c1 := bool_and_left c2
  refine zlp_bool_and_intro
    (zlp_bool_and_intro
      (zlp_bool_and_intro
        (zlp_bool_and_intro
          (zlp_bool_and_intro
            (zlp_bool_and_intro
              (zlp_bool_and_intro (bool_and_left c1)
                (by rw [zlp_isKnownSafe_resolve]; exact bool_and_right c1))
              (zlp_checkCoreLit_resolve envFrz arena _ _ _ (bool_and_right c2)))
            (zlp_checkCoreLit_resolve envFrz arena _ _ _ (bool_and_right c3)))
          (zlp_checkCoreLit_resolve envFrz arena _ _ _ (bool_and_right c4)))
        (zlp_checkCoreBin1_resolve_nonFreeze envFrz arena _ _ _ _ rfl
          (bool_and_right c5)))
      (zlp_checkCoreBin1_resolve_nonFreeze envFrz arena lhs _ _ _ rfl
        (bool_and_right c6)))
    (bool_and_right h)

/-- Extended 26-rule pack prepending `specShlMaskZero` to `coreFreezeRuleSpecs`
with zero modifications to `OpenRulePack` or `FreezeOracle`. -/
@[expose] def paddingRuleSpecs : List (OpenRuleSpec CoreRuleWitness) :=
  specShlMaskZero :: coreFreezeRuleSpecs

theorem paddingRuleSpecs_sound : OpenSpecsSound paddingRuleSpecs :=
  ⟨specShlMaskZero_sound, coreFreezeRulePack.sound⟩

theorem paddingRuleSpecs_oraclePreserving :
    AllOraclePreserving paddingRuleSpecs :=
  ⟨specShlMaskZero_oraclePreserving, coreFreezeRuleSpecs_oraclePreserving⟩

/-- Extensible `.refines` MIR-capture gate parameterized over any sound,
oracle-preserving `OpenRuleSpec W` list. -/
theorem ext_mir_capture_refines_gate {W : Type}
    (specs : List (OpenRuleSpec W))
    (hSpecs : OpenSpecsSound specs)
    (hPres : AllOraclePreserving specs)
    (w : IntWidth) (body : Body)
    (lowered : LoweredMirCore) (optNodes : List CoreNode)
    (Pre : (Nat → Nat) → (Nat → Nat) → Prop)
    (cfs : List (CertifiedPureLiftFact
      (extendArenaWithOpt lowered optNodes) Pre))
    (steps : BinSeq (Nat × OpenStep W)) (optRetNode : Nat)
    (hLower : lowerMirBodyToCore w body = some lowered)
    (hBound : lowered.nextId + optNodes.length ≤ 65535)
    (hGoal : verifyOpenDagGoal specs
               (extendArenaWithOpt lowered optNodes)
               (buildCoreCtxTrie (certifiedFactList cfs))
               steps lowered.retNode optRetNode .refines = true)
    (env envFrz : Nat → Nat) (hPre : Pre env envFrz)
    (hAllOk : AllNodesOkBelow env envFrz (extendArenaWithOpt lowered optNodes)
                lowered.nextId) :
    ∃ v,
      evalCoreNodeWithOracle env envFrz
        (extendArenaWithOpt lowered optNodes) optRetNode = .ok v ∧
      Anneal.MirWp.Returns body (mirScalarArgs w body.argumentCount env)
        (mirScalarOfNat w v) := by
  have hExt := extendArenaWithOpt_extends lowered optNodes hBound
  let ⟨v, hSrc, hRet⟩ := lowerMirBodyToCore_returns w body lowered
    (extendArenaWithOpt lowered optNodes) hLower hExt env envFrz hAllOk
  have hRef := (verifyOpenDagGoal_oracle_sound_refines specs hSpecs hPres
    env envFrz (extendArenaWithOpt lowered optNodes)
    (buildCoreCtxTrie (certifiedFactList cfs)) steps lowered.retNode
    optRetNode (buildCoreCtxTrie_certified_holds cfs env envFrz hPre)
    hGoal).elim
  rw [hSrc] at hRef
  cases hTgt : evalCoreNodeWithOracle env envFrz
      (extendArenaWithOpt lowered optNodes) optRetNode with
  | ok v' =>
    rw [hTgt] at hRef
    dsimp only [ValOutcome.Refines] at hRef
    rw [← hRef]
    exact ⟨v, rfl, hRet⟩
  | trap _ => rw [hTgt] at hRef; exact False.elim hRef
  | poison => rw [hTgt] at hRef; exact False.elim hRef
  | immediateUB => rw [hTgt] at hRef; exact False.elim hRef

/-! ## 3. `TrailingSliceLayout::padding_for_elems` End-to-End Theorem -/

/-- Synthetic `Trusted.MirAst.Body` modeling
`zerocopy::layout::TrailingSliceLayout::padding_for_elems`
(`zerocopy/src/layout.rs:360`) instantiated with `size_align = 4`
(`size_mask = 3`) and `elem_size = elem_unit.wrapping_mul(4)`:
- `_1 = size_base`, `_2 = size_phase`, `_3 = offset`, `_4 = elems`,
  `_5 = elem_unit`. -/
@[expose] def padElemsMirBody : Body :=
  let u := MirTy.int .isize false
  { argumentCount := 5
  , locals := [u, u, u, u, u, u, u, u, u, u, u, u, u, u, u, u]
  , identity := "zerocopy::layout::TrailingSliceLayout::padding_for_elems_a4"
  , basicBlocks :=
      [ { statements :=
            [ .assign ⟨6, []⟩
                (.binaryOp .mul (.copy ⟨5, []⟩) (zlpUsizeConst 4))
            , .assign ⟨7, []⟩
                (.binaryOp .bitAnd (.move ⟨6, []⟩) (zlpUsizeConst 3))
            , .assign ⟨8, []⟩
                (.binaryOp .mul (.copy ⟨4, []⟩) (.move ⟨7, []⟩))
            , .assign ⟨9, []⟩
                (.binaryOp .bitAnd (.move ⟨8, []⟩) (zlpUsizeConst 3))
            , .assign ⟨10, []⟩
                (.binaryOp .add (.copy ⟨2, []⟩) (.move ⟨9, []⟩))
            , .assign ⟨11, []⟩
                (.binaryOp .sub (.move ⟨10, []⟩) (zlpUsizeConst 1))
            , .assign ⟨12, []⟩
                (.unaryOp .not (.move ⟨11, []⟩))
            , .assign ⟨13, []⟩
                (.binaryOp .bitAnd (.move ⟨12, []⟩) (zlpUsizeConst 3))
            , .assign ⟨14, []⟩
                (.binaryOp .add (.copy ⟨1, []⟩) (.copy ⟨2, []⟩))
            , .assign ⟨15, []⟩
                (.binaryOp .sub (.move ⟨14, []⟩) (.copy ⟨3, []⟩))
            , .assign ⟨0, []⟩
                (.binaryOp .add (.move ⟨15, []⟩) (.move ⟨13, []⟩)) ]
        , terminator := .return_
        , cleanup := false } ] }

@[expose] def padElemsLowered : LoweredMirCore :=
  match lowerMirBodyToCore .isize padElemsMirBody with
  | some l => l
  | none => { width := 64, arena := .leaf, nextId := 0, retNode := 0 }

theorem padElemsLowered_eq :
    lowerMirBodyToCore .isize padElemsMirBody = some padElemsLowered :=
  rfl

/-- Optimized Core IR nodes (`21..33`), terminating in node `33`
(`((size_base +_w size_phase) -_w offset) +_w (!(size_phase -_w 1) &_w 3)`),
whose reachable subgraph is free of `elems` and `elem_unit` (note node `26`
is an unused intermediate congruence placeholder). -/
@[expose] def padElemsOptNodes : List CoreNode :=
  [ { op := CoreOp.lit 64 2, args := [] },          -- 21: 2
    { op := CoreOp.shl 64, args := [4, 21] },       -- 22: elem_unit <<< 2
    { op := CoreOp.land 64, args := [22, 7] },      -- 23: (elem_unit <<< 2) & 3
    { op := CoreOp.lit 64 0, args := [] },          -- 24: 0
    { op := CoreOp.mulWrap 64, args := [3, 24] },   -- 25: elems *_w 0
    { op := CoreOp.land 64, args := [25, 10] },     -- 26: (elems *_w 0) & 3
    { op := CoreOp.land 64, args := [24, 10] },     -- 27: 0 & 3
    { op := CoreOp.land 64, args := [10, 24] },     -- 28: 3 & 0
    { op := CoreOp.addWrap 64, args := [1, 24] },   -- 29: size_phase +_w 0
    { op := CoreOp.subWrap 64, args := [1, 13] },   -- 30: size_phase -_w 1
    { op := CoreOp.bitNot 64, args := [30] },       -- 31: !(size_phase -_w 1)
    { op := CoreOp.land 64, args := [31, 16] },    -- 32: !(size_phase - 1) & 3
    { op := CoreOp.addWrap 64, args := [19, 32] } ] -- 33: target

@[expose] def padElemsFullArena : IdxTrie CoreNode :=
  extendArenaWithOpt padElemsLowered padElemsOptNodes

@[expose] def padElemsMirSteps : BinSeq (Nat × OpenStep CoreRuleWitness) :=
  .branch
    (.branch
      (.branch
        (.single (0, .markSafe 0))
        (.single (1, .markSafe 1)))
      (.branch
        (.single (2, .markSafe 18))
        (.single (3, .markSafe 2))))
    (.branch
      (.branch
        (.branch
          (.single (4, .markSafe 19))
          (.single (5, .markSafe 13)))
        (.branch
          (.single (6, .markSafe 30))
          (.branch
            (.single (7, .markSafe 31))
            (.branch
              (.single (8, .markSafe 16))
              (.single (9, .markSafe 32))))))
      (.branch
        (.branch
          (.branch
            (.single (10, .refl 7))
            (.single (11, .applyRule 8 6 22
              { w := 64, n0 := 4, n1 := 5, n2 := 21, imm0 := 2 })))
          (.branch
            (.single (12, .congBin 8 23 11 10))
            (.branch
              (.single (13, .applyRule 25 23 24
                { w := 64, n0 := 4, n1 := 21, n2 := 24, n3 := 7, n4 := 22,
                  imm0 := 2 }))
              (.single (14, .trans 12 13)))))
        (.branch
          (.branch
            (.branch
              (.single (15, .refl 3))
              (.single (16, .congBin 9 25 15 14)))
            (.branch
              (.single (17, .applyRule 16 25 24
                { w := 64, n0 := 3, n1 := 24 }))
              (.single (18, .trans 16 17))))
          (.branch
            (.branch
              (.single (19, .refl 10))
              (.single (20, .congBin 11 27 18 19)))
            (.branch
              (.branch
                (.single (21, .applyRule 6 27 28
                  { w := 64, n0 := 24, n1 := 10 }))
                (.single (22, .trans 20 21)))
              (.branch
                (.branch
                  (.single (23, .applyRule 15 28 24
                    { w := 64, n0 := 10, n1 := 24 }))
                  (.single (24, .trans 22 23)))
                (.branch
                  (.branch
                    (.single (25, .refl 1))
                    (.single (26, .congBin 12 29 25 24)))
                  (.branch
                    (.branch
                      (.single (27, .applyRule 0 29 1
                        { w := 64, n0 := 1, n1 := 24 }))
                      (.single (28, .trans 26 27)))
                    (.branch
                      (.branch
                        (.single (29, .refl 13))
                        (.single (30, .congBin 14 30 28 29)))
                      (.branch
                        (.branch
                          (.single (31, .congUn 15 31 30))
                          (.single (32, .refl 16)))
                        (.branch
                          (.single (33, .congBin 17 32 31 32))
                          (.branch
                            (.single (34, .refl 19))
                            (.single (35, .congBin 20 33 34 33))))))))))))))

theorem padElemsMir_refines_check :
    verifyOpenDagGoal paddingRuleSpecs padElemsFullArena
      (buildCoreCtxTrie (certifiedFactList
        ([] : List (CertifiedPureLiftFact padElemsFullArena
          (fun _ _ => True)))))
      padElemsMirSteps padElemsLowered.retNode 33 .refines = true :=
  rfl

private theorem zlp_lt_cases_8 {n : Nat} (h : n < 8) :
    n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 5 ∨ n = 6 ∨ n = 7 := by
  cases n with
  | zero => exact Or.inl rfl
  | succ n1 =>
    cases n1 with
    | zero => exact Or.inr (Or.inl rfl)
    | succ n2 =>
      cases n2 with
      | zero => exact Or.inr (Or.inr (Or.inl rfl))
      | succ n3 =>
        cases n3 with
        | zero => exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
        | succ n4 =>
          cases n4 with
          | zero => exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
          | succ n5 =>
            cases n5 with
            | zero =>
              exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))
            | succ n6 =>
              cases n6 with
              | zero =>
                exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
                  (Or.inl rfl))))))
              | succ n7 =>
                cases n7 with
                | zero =>
                  exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
                    (Or.inr rfl))))))
                | succ k =>
                  have hGe : 8 ≤ k + 8 :=
                    Nat.succ_le_succ (Nat.succ_le_succ (Nat.succ_le_succ
                      (Nat.succ_le_succ (Nat.succ_le_succ (Nat.succ_le_succ
                        (Nat.succ_le_succ (Nat.succ_le_succ
                          (Nat.zero_le k))))))))
                  exact False.elim (Nat.not_lt_of_ge hGe h)

private theorem padElems_node_ok (env envFrz : Nat → Nat) :
    ∀ nid, nid < padElemsLowered.nextId →
      ∃ v, evalCoreNodeWithOracle env envFrz padElemsFullArena nid = .ok v := by
  intro nid hLt
  have h6 :
      ∃ v, evalCoreNodeWithOracle env envFrz padElemsFullArena 6 = .ok v :=
    ⟨_, rfl⟩
  have h8 :
      ∃ v, evalCoreNodeWithOracle env envFrz padElemsFullArena 8 = .ok v :=
    let ⟨v6, hv6⟩ := h6
    by
      rw [evalCoreNodeWithOracle_arity2 env envFrz padElemsFullArena 8 6 7
        (CoreOp.land 64) rfl (by decide) (by decide), hv6]
      exact ⟨_, rfl⟩
  have h9 :
      ∃ v, evalCoreNodeWithOracle env envFrz padElemsFullArena 9 = .ok v :=
    let ⟨v8, hv8⟩ := h8
    by
      rw [evalCoreNodeWithOracle_arity2 env envFrz padElemsFullArena 9 3 8
        (CoreOp.mulWrap 64) rfl (by decide) (by decide), hv8]
      exact ⟨_, rfl⟩
  have h11 :
      ∃ v, evalCoreNodeWithOracle env envFrz padElemsFullArena 11 = .ok v :=
    let ⟨v9, hv9⟩ := h9
    by
      rw [evalCoreNodeWithOracle_arity2 env envFrz padElemsFullArena 11 9 10
        (CoreOp.land 64) rfl (by decide) (by decide), hv9]
      exact ⟨_, rfl⟩
  have h12 :
      ∃ v, evalCoreNodeWithOracle env envFrz padElemsFullArena 12 = .ok v :=
    let ⟨v11, hv11⟩ := h11
    by
      rw [evalCoreNodeWithOracle_arity2 env envFrz padElemsFullArena 12 1 11
        (CoreOp.addWrap 64) rfl (by decide) (by decide), hv11]
      exact ⟨_, rfl⟩
  have h14 :
      ∃ v, evalCoreNodeWithOracle env envFrz padElemsFullArena 14 = .ok v :=
    let ⟨v12, hv12⟩ := h12
    by
      rw [evalCoreNodeWithOracle_arity2 env envFrz padElemsFullArena 14 12 13
        (CoreOp.subWrap 64) rfl (by decide) (by decide), hv12]
      exact ⟨_, rfl⟩
  have h15 :
      ∃ v, evalCoreNodeWithOracle env envFrz padElemsFullArena 15 = .ok v :=
    let ⟨v14, hv14⟩ := h14
    by
      rw [evalCoreNodeWithOracle_arity1 env envFrz padElemsFullArena 15 14
        (CoreOp.bitNot 64) rfl (by decide), hv14]
      exact ⟨_, rfl⟩
  have h17 :
      ∃ v, evalCoreNodeWithOracle env envFrz padElemsFullArena 17 = .ok v :=
    let ⟨v15, hv15⟩ := h15
    by
      rw [evalCoreNodeWithOracle_arity2 env envFrz padElemsFullArena 17 15 16
        (CoreOp.land 64) rfl (by decide) (by decide), hv15]
      exact ⟨_, rfl⟩
  have h18 :
      ∃ v, evalCoreNodeWithOracle env envFrz padElemsFullArena 18 = .ok v :=
    ⟨_, rfl⟩
  have h19 :
      ∃ v, evalCoreNodeWithOracle env envFrz padElemsFullArena 19 = .ok v :=
    let ⟨v18, hv18⟩ := h18
    by
      rw [evalCoreNodeWithOracle_arity2 env envFrz padElemsFullArena 19 18 2
        (CoreOp.subWrap 64) rfl (by decide) (by decide), hv18]
      exact ⟨_, rfl⟩
  have h20 :
      ∃ v, evalCoreNodeWithOracle env envFrz padElemsFullArena 20 = .ok v :=
    let ⟨v19, hv19⟩ := h19
    let ⟨v17, hv17⟩ := h17
    by
      rw [evalCoreNodeWithOracle_arity2 env envFrz padElemsFullArena 20 19 17
        (CoreOp.addWrap 64) rfl (by decide) (by decide), hv19, hv17]
      exact ⟨_, rfl⟩
  cases hB1 : Nat.blt nid 8 with
  | true =>
    cases zlp_lt_cases_8 ((nat_blt_iff _ _).1 hB1) with
    | inl h => rw [h]; exact ⟨_, rfl⟩
    | inr r1 =>
      cases r1 with
      | inl h => rw [h]; exact ⟨_, rfl⟩
      | inr r2 =>
        cases r2 with
        | inl h => rw [h]; exact ⟨_, rfl⟩
        | inr r3 =>
          cases r3 with
          | inl h => rw [h]; exact ⟨_, rfl⟩
          | inr r4 =>
            cases r4 with
            | inl h => rw [h]; exact ⟨_, rfl⟩
            | inr r5 =>
              cases r5 with
              | inl h => rw [h]; exact ⟨_, rfl⟩
              | inr r6 =>
                cases r6 with
                | inl h => rw [h]; exact h6
                | inr h => rw [h]; exact ⟨_, rfl⟩
  | false =>
    have hGe8 : 8 ≤ nid := Nat.le_of_not_lt (fun h => by
      have ht := (nat_blt_iff nid 8).2 h
      rw [hB1] at ht; nomatch ht)
    cases hB2 : Nat.blt (nid - 8) 8 with
    | true =>
      have hSub := Nat.add_sub_of_le hGe8
      cases zlp_lt_cases_8 ((nat_blt_iff _ _).1 hB2) with
      | inl h => rw [← hSub, h]; exact h8
      | inr r1 =>
        cases r1 with
        | inl h => rw [← hSub, h]; exact h9
        | inr r2 =>
          cases r2 with
          | inl h => rw [← hSub, h]; exact ⟨_, rfl⟩
          | inr r3 =>
            cases r3 with
            | inl h => rw [← hSub, h]; exact h11
            | inr r4 =>
              cases r4 with
              | inl h => rw [← hSub, h]; exact h12
              | inr r5 =>
                cases r5 with
                | inl h => rw [← hSub, h]; exact ⟨_, rfl⟩
                | inr r6 =>
                  cases r6 with
                  | inl h => rw [← hSub, h]; exact h14
                  | inr h => rw [← hSub, h]; exact h15
    | false =>
      have hGe16 : 16 ≤ nid := by
        have hGe8Sub : 8 ≤ nid - 8 := Nat.le_of_not_lt (fun h => by
          have ht := (nat_blt_iff (nid - 8) 8).2 h
          rw [hB2] at ht; nomatch ht)
        have h16 : 8 + 8 ≤ 8 + (nid - 8) := Nat.add_le_add_left hGe8Sub 8
        rw [Nat.add_sub_of_le hGe8] at h16
        exact h16
      have hSub16Lt : nid - 16 < 8 := by
        have h21 : nid < 21 := hLt
        have hDiff : nid - 16 < 21 - 16 := Nat.sub_lt_sub_right hGe16 h21
        exact Nat.lt_trans hDiff (by decide)
      have hSub16 := Nat.add_sub_of_le hGe16
      cases zlp_lt_cases_8 hSub16Lt with
      | inl h => rw [← hSub16, h]; exact ⟨_, rfl⟩
      | inr r1 =>
        cases r1 with
        | inl h => rw [← hSub16, h]; exact h17
        | inr r2 =>
          cases r2 with
          | inl h => rw [← hSub16, h]; exact h18
          | inr r3 =>
            cases r3 with
            | inl h => rw [← hSub16, h]; exact h19
            | inr r4 =>
              cases r4 with
              | inl h => rw [← hSub16, h]; exact h20
              | inr r5 =>
                have hGe5 : 5 ≤ nid - 16 := by
                  cases r5 with
                  | inl h => rw [h]; decide
                  | inr r6 =>
                    cases r6 with
                    | inl h => rw [h]; decide
                    | inr h => rw [h]; decide
                have hGe21 : 21 ≤ nid := by
                  have h2 : 16 + 5 ≤ 16 + (nid - 16) :=
                    Nat.add_le_add_left hGe5 16
                  rw [hSub16] at h2
                  exact h2
                exact False.elim (Nat.not_lt_of_ge hGe21 hLt)

/-- Closed-form phase-only padding expression over `size_base` (`sb`),
`size_phase` (`sp`), and `offset` (`off`), independent of `elems` and
`elem_unit`. -/
@[expose] def padElemsPhaseOnly (sb sp off : Nat) : Nat :=
  let wBase := wordW 64 sb
  let wPhase := wordW 64 sp
  let wOff := wordW 64 off
  let wSub1 := wordW 64 (pow2W 64 + wPhase - wordW 64 1)
  let wPad := Nat.land (maskW 64 - wSub1) 3
  let wSum1 := wordW 64 (wBase + wPhase)
  let wDiff := wordW 64 (pow2W 64 + wSum1 - wOff)
  wordW 64 (wDiff + wPad)

private theorem padElems_target_eval (env envFrz : Nat → Nat) :
    evalCoreNodeWithOracle env envFrz padElemsFullArena 33 =
      .ok (padElemsPhaseOnly (env 0) (env 1) (env 2)) := by
  have h18 :
      evalCoreNodeWithOracle env envFrz padElemsFullArena 18 =
        .ok (wordW 64 (wordW 64 (env 0) + wordW 64 (env 1))) := by
    have h0 : evalCoreNodeWithOracle env envFrz padElemsFullArena 0 =
        .ok (wordW 64 (env 0)) := rfl
    have h1 : evalCoreNodeWithOracle env envFrz padElemsFullArena 1 =
        .ok (wordW 64 (env 1)) := rfl
    rw [evalCoreNodeWithOracle_arity2 env envFrz padElemsFullArena 18 0 1
      (CoreOp.addWrap 64) rfl (by decide) (by decide), h0, h1]
    dsimp only [evalCoreOpWithOracle, resolveFreezeOp, CoreOp.addWrap,
      evalCoreOp, withArg2, evalBinaryW, ValOutcome.seq2, ValOutcome.bind,
      evalArithAtomW]
    repeat rw [wordW_idem]
  have h19 :
      evalCoreNodeWithOracle env envFrz padElemsFullArena 19 =
        .ok (wordW 64 (pow2W 64 +
          wordW 64 (wordW 64 (env 0) + wordW 64 (env 1)) -
          wordW 64 (env 2))) := by
    have h2 : evalCoreNodeWithOracle env envFrz padElemsFullArena 2 =
        .ok (wordW 64 (env 2)) := rfl
    rw [evalCoreNodeWithOracle_arity2 env envFrz padElemsFullArena 19 18 2
      (CoreOp.subWrap 64) rfl (by decide) (by decide), h18, h2]
    dsimp only [evalCoreOpWithOracle, resolveFreezeOp, CoreOp.subWrap,
      evalCoreOp, withArg2, evalBinaryW, ValOutcome.seq2, ValOutcome.bind,
      evalArithAtomW]
    repeat rw [wordW_idem]
  have h30 :
      evalCoreNodeWithOracle env envFrz padElemsFullArena 30 =
        .ok (wordW 64 (pow2W 64 + wordW 64 (env 1) - wordW 64 1)) := by
    have h1 : evalCoreNodeWithOracle env envFrz padElemsFullArena 1 =
        .ok (wordW 64 (env 1)) := rfl
    have h13 : evalCoreNodeWithOracle env envFrz padElemsFullArena 13 =
        .ok 1 := rfl
    rw [evalCoreNodeWithOracle_arity2 env envFrz padElemsFullArena 30 1 13
      (CoreOp.subWrap 64) rfl (by decide) (by decide), h1, h13]
    dsimp only [evalCoreOpWithOracle, resolveFreezeOp, CoreOp.subWrap,
      evalCoreOp, withArg2, evalBinaryW, ValOutcome.seq2, ValOutcome.bind,
      evalArithAtomW]
    repeat rw [wordW_idem]
  have h31 :
      evalCoreNodeWithOracle env envFrz padElemsFullArena 31 =
        .ok (maskW 64 -
          wordW 64 (pow2W 64 + wordW 64 (env 1) - wordW 64 1)) := by
    rw [evalCoreNodeWithOracle_arity1 env envFrz padElemsFullArena 31 30
      (CoreOp.bitNot 64) rfl (by decide), h30]
    dsimp only [evalCoreOpWithOracle, resolveFreezeOp, CoreOp.bitNot,
      evalCoreOp, evalBitOpW, withArg1, evalUnaryW]
    rw [wordW_idem]
  have h32 :
      evalCoreNodeWithOracle env envFrz padElemsFullArena 32 =
        .ok (Nat.land
          (maskW 64 - wordW 64 (pow2W 64 + wordW 64 (env 1) - wordW 64 1))
          3) := by
    have h16 : evalCoreNodeWithOracle env envFrz padElemsFullArena 16 =
        .ok 3 := rfl
    rw [evalCoreNodeWithOracle_arity2 env envFrz padElemsFullArena 32 31 16
      (CoreOp.land 64) rfl (by decide) (by decide), h31, h16]
    dsimp only [evalCoreOpWithOracle, resolveFreezeOp, CoreOp.land, evalCoreOp,
      evalBitOpW, withArg2, evalBinaryW, ValOutcome.seq2, ValOutcome.bind]
    have hMaskLt :
        maskW 64 - wordW 64 (pow2W 64 + wordW 64 (env 1) - wordW 64 1) <
          pow2W 64 :=
      Nat.lt_of_le_of_lt (Nat.sub_le _ _) (by decide : maskW 64 < pow2W 64)
    rw [wordW_of_lt hMaskLt, wordW_of_lt (by decide : 3 < pow2W 64)]
  rw [evalCoreNodeWithOracle_arity2 env envFrz padElemsFullArena 33 19 32
    (CoreOp.addWrap 64) rfl (by decide) (by decide), h19, h32]
  dsimp only [padElemsPhaseOnly, evalCoreOpWithOracle, resolveFreezeOp,
    CoreOp.addWrap, evalCoreOp, withArg2, evalBinaryW, ValOutcome.seq2,
    ValOutcome.bind, evalArithAtomW]
  have hPadLt :
      Nat.land
          (maskW 64 - wordW 64 (pow2W 64 + wordW 64 (env 1) - wordW 64 1))
          3 <
        pow2W 64 :=
    Nat.lt_of_le_of_lt (Anneal.NatBitwise.land_le_right _ 3)
      (by decide : 3 < pow2W 64)
  rw [wordW_of_lt hPadLt]
  repeat rw [wordW_idem]

/-- **Unconditional End-to-End `padding_for_elems` Reduction:** For all
64-bit `size_base`, `size_phase`, `offset`, `elems`, and `elem_unit` (zero input
preconditions), real `Trusted.MirSemantics` execution of `padElemsMirBody`
returns the closed-form phase-only expression `padElemsPhaseOnly`. -/
theorem zc_mir_padding_for_elems_phase_only (env envFrz : Nat → Nat) :
    Anneal.MirWp.Returns padElemsMirBody (mirScalarArgs .isize 5 env)
      (mirScalarOfNat .isize (padElemsPhaseOnly (env 0) (env 1) (env 2))) := by
  let ⟨v, hOpt, hRet⟩ := ext_mir_capture_refines_gate paddingRuleSpecs
    paddingRuleSpecs_sound paddingRuleSpecs_oraclePreserving .isize
    padElemsMirBody padElemsLowered padElemsOptNodes (fun _ _ => True) []
    padElemsMirSteps 33 padElemsLowered_eq (by decide) padElemsMir_refines_check
    env envFrz True.intro (padElems_node_ok env envFrz)
  have hOpt' :
      evalCoreNodeWithOracle env envFrz padElemsFullArena 33 = .ok v :=
    hOpt
  rw [padElems_target_eval] at hOpt'
  injection hOpt' with hv
  rw [← hv] at hRet
  exact hRet

/-- Concrete environment helper mapping argument slots `0..4` (`size_base`,
`size_phase`, `offset`, `elems`, `elem_unit`). -/
@[expose] def padElemsEnv (sb sp off e u : Nat) : Nat → Nat
  | 0 => sb
  | 1 => sp
  | 2 => off
  | 3 => e
  | 4 => u
  | _ => 0

/-- **Element-Count & Unit-Count Independence Corollary:** Varying `elems` and
`elem_unit` arbitrarily produces the exact same `Trusted.MirSemantics` return
scalar on `padElemsMirBody` when `elem_size = elem_unit.wrapping_mul(4)`. -/
theorem zc_mir_padding_for_elems_independent
    (sb sp off e1 u1 e2 u2 : Nat) :
    ∃ out,
      Anneal.MirWp.Returns padElemsMirBody
        (mirScalarArgs .isize 5 (padElemsEnv sb sp off e1 u1)) out ∧
      Anneal.MirWp.Returns padElemsMirBody
        (mirScalarArgs .isize 5 (padElemsEnv sb sp off e2 u2)) out :=
  ⟨mirScalarOfNat .isize (padElemsPhaseOnly sb sp off),
   zc_mir_padding_for_elems_phase_only _ (fun _ => 0),
   zc_mir_padding_for_elems_phase_only _ (fun _ => 0)⟩

/-! ## 4. Fail-Closed Negative Controls -/

/-- Full `padding_for_elems` body variant with `elem_size = elem_unit * 1`
(`size_align = 4`) for direct contrast against the `4`-byte stride model. -/
@[expose] def padElemsUnalignedBody : Body :=
  let u := MirTy.int .isize false
  { argumentCount := 5
  , locals := [u, u, u, u, u, u, u, u, u, u, u, u, u, u, u, u]
  , identity := "zerocopy::layout::TrailingSliceLayout::padding_unaligned_neg"
  , basicBlocks :=
      [ { statements :=
            [ .assign ⟨6, []⟩
                (.binaryOp .mul (.copy ⟨5, []⟩) (zlpUsizeConst 1))
            , .assign ⟨7, []⟩
                (.binaryOp .bitAnd (.move ⟨6, []⟩) (zlpUsizeConst 3))
            , .assign ⟨8, []⟩
                (.binaryOp .mul (.copy ⟨4, []⟩) (.move ⟨7, []⟩))
            , .assign ⟨9, []⟩
                (.binaryOp .bitAnd (.move ⟨8, []⟩) (zlpUsizeConst 3))
            , .assign ⟨10, []⟩
                (.binaryOp .add (.copy ⟨2, []⟩) (.move ⟨9, []⟩))
            , .assign ⟨11, []⟩
                (.binaryOp .sub (.move ⟨10, []⟩) (zlpUsizeConst 1))
            , .assign ⟨12, []⟩ (.unaryOp .not (.move ⟨11, []⟩))
            , .assign ⟨13, []⟩
                (.binaryOp .bitAnd (.move ⟨12, []⟩) (zlpUsizeConst 3))
            , .assign ⟨14, []⟩
                (.binaryOp .add (.copy ⟨1, []⟩) (.copy ⟨2, []⟩))
            , .assign ⟨15, []⟩
                (.binaryOp .sub (.move ⟨14, []⟩) (.copy ⟨3, []⟩))
            , .assign ⟨0, []⟩
                (.binaryOp .add (.move ⟨15, []⟩) (.move ⟨13, []⟩)) ]
        , terminator := .return_
        , cleanup := false } ] }

/-- **Negative Control 1 (`elem_size = 1` violates `elems`-invariance):**
With `size_base = size_phase = offset = 0`, `elem_unit = 1` (`elem_size = 1`),
`elems = 0` returns `0` whereas `elems = 1` returns `3`. -/
theorem zc_unaligned_elem_size_not_elems_invariant :
    ¬ (∃ out,
        Anneal.MirWp.Returns padElemsUnalignedBody
          (mirScalarArgs .isize 5 (padElemsEnv 0 0 0 0 1)) out ∧
        Anneal.MirWp.Returns padElemsUnalignedBody
          (mirScalarArgs .isize 5 (padElemsEnv 0 0 0 1 1)) out) := by
  intro ⟨out, h0, h1⟩
  have hRun0 :
      Anneal.MirWp.Runs padElemsUnalignedBody 16
        (mirScalarArgs .isize 5 (padElemsEnv 0 0 0 0 1))
        (mirScalarOfNat .isize 0) :=
    rfl
  have hRun1 :
      Anneal.MirWp.Runs padElemsUnalignedBody 16
        (mirScalarArgs .isize 5 (padElemsEnv 0 0 0 1 1))
        (mirScalarOfNat .isize 3) :=
    rfl
  have heq0 := Anneal.MirWp.run_result_unique hRun0 h0
  have heq1 := Anneal.MirWp.run_result_unique hRun1 h1
  have h03 : mirScalarOfNat .isize 0 = mirScalarOfNat .isize 3 :=
    heq0.trans heq1.symm
  nomatch h03

/-- **Negative Control 2 (`specShlMaskZero` fails closed on unsafe LHS & bad
shift):** Rejects a trapping `trapAlways` operand not proven safe, and on a
shift-consistent arena rejects `cw.imm0 ≥ cw.w` solely via `Nat.blt` (every
other syntactic/literal conjunct evaluates to `true`). -/
theorem specShlMaskZero_fail_closed_neg :
    let arenaUnsafe : IdxTrie CoreNode :=
      idxTrieSet
        (idxTrieSet
          (idxTrieSet
            (idxTrieSet
              (idxTrieSet
                (idxTrieSet .leaf 0
                  { op := CoreOp.trapAlways 64 0, args := [] })
                1 { op := CoreOp.lit 64 2, args := [] })
              2 { op := CoreOp.lit 64 0, args := [] })
            3 { op := CoreOp.lit 64 3, args := [] })
          4 { op := CoreOp.shl 64, args := [0, 1] })
        5 { op := CoreOp.land 64, args := [4, 3] }
    let arenaShift : IdxTrie CoreNode :=
      idxTrieSet
        (idxTrieSet
          (idxTrieSet
            (idxTrieSet
              (idxTrieSet
                (idxTrieSet .leaf 0 { op := CoreOp.lit 64 7, args := [] })
                1 { op := CoreOp.lit 64 64, args := [] })
              2 { op := CoreOp.lit 64 0, args := [] })
            3 { op := CoreOp.lit 64 (pow2W 64 - 1), args := [] })
          4 { op := CoreOp.shl 64, args := [0, 1] })
        5 { op := CoreOp.land 64, args := [4, 3] }
    let cwShift : CoreRuleWitness :=
      { w := 64, n0 := 0, n1 := 1, n2 := 2, n3 := 3, n4 := 4, imm0 := 64 }
    specShlMaskZero.check arenaUnsafe .leaf .leaf 5 2
      { w := 64, n0 := 0, n1 := 1, n2 := 2, n3 := 3, n4 := 4, imm0 := 2 } =
        false ∧
    (isKnownSafe arenaShift .leaf cwShift.n0 &&
     checkCoreLit arenaShift cwShift.n1 cwShift.w cwShift.imm0 &&
     checkCoreLit arenaShift cwShift.n2 cwShift.w 0 &&
     checkCoreLit arenaShift cwShift.n3 cwShift.w (pow2W cwShift.imm0 - 1) &&
     checkCoreBin1 arenaShift cwShift.n4 (CoreOp.shl cwShift.w)
       cwShift.n0 cwShift.n1 &&
     checkCoreBin1 arenaShift 5 (CoreOp.land cwShift.w)
       cwShift.n4 cwShift.n3 &&
     Nat.beq 2 cwShift.n2) = true ∧
    specShlMaskZero.check arenaShift .leaf .leaf 5 2 cwShift = false :=
  ⟨rfl, rfl, rfl⟩

end Anneal.Backend.Core.ZerocopyLayoutPadding

end
