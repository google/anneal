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
public import Init.Data.Nat.Bitwise.Basic
public import Trusted
public import Trusted.MirAst
public import Trusted.MirSemantics
public import Anneal.InitLemmas
public import Anneal.NatBitwise
public import Anneal.PTree
public import Anneal.MirWp
public import Anneal.Backend.CtxFact
public import Anneal.Backend.TreeCert.Data
public import Anneal.Backend.Core
public import Anneal.PureLift.Lens
public import Anneal.PureLift.Plan

public section

/-!
# Extensible Open-Rule Proof: Prefix/Suffix Split & Alignment Preservation
# (`Anneal.Backend.Core.ZerocopyPrefixSuffixSplit`)

Decoupled Pass-1 (`0`-TCB) module pairing mathematical proofs of zerocopy's
prefix/suffix cast partitioning and alignment invariants with an illustrative
`OpenRulePack` mask-identity rule:

1. **Prefix & Suffix Split Partition (`prefix_suffix_split_partition`):**
   Models the slice-split partition in
   `DstLayout::validate_cast_and_convert_metadata`
   (`zerocopy/src/layout.rs`, lines 1601-1853): given `selfBytes ≤ bytesLen`,
   defines `prefixSplit := selfBytes` and
   `suffixSplit := bytesLen - selfBytes`, proving `prefixSplit ≤ bytesLen`,
   `prefixSplit + (bytesLen - prefixSplit) = bytesLen`,
   `suffixSplit ≤ bytesLen`, and `suffixSplit + selfBytes = bytesLen`.
2. **Suffix Alignment Divisibility (`suffix_split_align_divisible`):**
   Matches the completed-layout safety invariant in
   `validate_cast_and_convert_metadata`: given `0 < align`,
   `(addr + bytesLen) % align = 0`, `selfBytes % align = 0`, and
   `selfBytes ≤ bytesLen`, proves `(addr + (bytesLen - selfBytes)) % align =
   0`.
3. **Illustrative Pre-Aligned Mask-Identity Rule (`specSuffixSplitAlign`,
   `ruleId := 35`):**
   Extends `coreFreezeRuleSpecs` in userland with the bit-mask identity
   `(((a &_w !(2^sh - 1)) +_w ((b &_w !(2^sh - 1)) -_w
   (u &_w !(2^sh - 1)))) &_w (2^sh - 1)) ⊑ 0` for `sh < w` and safe
   `a`, `b`, `u`, proving `OpenRuleSound`, `OraclePreservingSpec`, and
   `ext_mir_capture_refines_gate`. Note that this rule assumes pre-masked
   operands (`&_w !(2^sh - 1)`) and does not model zerocopy's runtime
   `(addr + bytes_len) % align == 0` guard directly.
4. **Illustrative Synthetic Straight-Line MIR Model
   (`zc_mir_suffix_split_align_8`):**
   Lowers the synthetic pre-masked `suffixSplitAlign8Body`
   (`((addr & !7) + ((bytes_len & !7) - (self_bytes & !7))) & 7`) via
   `lowerMirBodyToCore .isize` and proves `Anneal.MirWp.Returns ... 0`.
   This exercises the userland `OpenRulePack` bridge on the mask identity
   rather than zerocopy's unmasked runtime alignment check; verbatim capture
   of `DstLayout::validate_cast_and_convert_metadata` requires `&DstLayout`
   ref and enum/slice-layout lowering outside Pass-1 `Core`.
5. **Negative & Guard Controls:**
   - Unmasked `self_bytes` (`self_bytes = 3` at `addr = 8`, `bytes_len = 16`)
     returns `5 ≠ 0`.
   - `specSuffixSplitAlign.check` rejects unsafe `trapAlways` operands (while
     accepting the DAG under a hypothetical safe-trie entry) and enforces the
     conservative `sh < w` guard (`sh = 64` at `w = 64`).
-/

namespace Anneal.Backend.Core.ZerocopyPrefixSuffixSplit

open Trusted.MirAst Trusted.MirSemantics Anneal.InitLemmas Anneal.NatBitwise
open Anneal.PTree Anneal.MirWp Anneal.Backend Anneal.Backend.Core
open Anneal.PureLift

@[expose] def zpsUsizeConst (n : Nat) : Operand :=
  .constant { ty := .int .isize false, lit := .scalar (BitVec.ofNat 128 n) }

/-! ## 1. Prefix/Suffix Split Partition & Completed-Layout Divisibility -/

/-- Exact byte-length partition for both prefix (`split = selfBytes`) and
suffix (`split = bytesLen - selfBytes`) slice casts. -/
theorem prefix_suffix_split_partition {bytesLen selfBytes : Nat}
    (hFit : selfBytes ≤ bytesLen) :
    let prefixSplit := selfBytes
    let suffixSplit := bytesLen - selfBytes
    prefixSplit ≤ bytesLen ∧
      prefixSplit + (bytesLen - prefixSplit) = bytesLen ∧
      suffixSplit ≤ bytesLen ∧
      suffixSplit + selfBytes = bytesLen := by
  dsimp only
  exact ⟨hFit, Nat.add_sub_of_le hFit, Nat.sub_le bytesLen selfBytes,
    Nat.sub_add_cancel hFit⟩

/-- Completed-layout suffix alignment divisibility: if `addr + bytesLen` and
`selfBytes` are multiples of `align > 0` and `selfBytes ≤ bytesLen`, then the
suffix start offset `addr + (bytesLen - selfBytes)` is also a multiple of
`align`. -/
theorem suffix_split_align_divisible {align addr bytesLen selfBytes : Nat}
    (_hAlignPos : 0 < align)
    (hEndMod : Nat.mod (addr + bytesLen) align = 0)
    (hSelfMod : Nat.mod selfBytes align = 0)
    (hFit : selfBytes ≤ bytesLen) :
    Nat.mod (addr + (bytesLen - selfBytes)) align = 0 := by
  have hAssoc : addr + (bytesLen - selfBytes) = (addr + bytesLen) - selfBytes :=
    Eq.symm (Nat.add_sub_assoc hFit addr)
  rw [hAssoc]
  have hEndDiv :
      align * Nat.div (addr + bytesLen) align = addr + bytesLen := by
    have h := nat_div_add_mod (addr + bytesLen) align
    rw [hEndMod, Nat.add_zero] at h
    exact h
  have hSelfDiv : align * Nat.div selfBytes align = selfBytes := by
    have h := nat_div_add_mod selfBytes align
    rw [hSelfMod, Nat.add_zero] at h
    exact h
  have hDiff :
      (addr + bytesLen) - selfBytes =
        align *
          (Nat.div (addr + bytesLen) align - Nat.div selfBytes align) := by
    have hMulSub := Nat.mul_sub align (Nat.div (addr + bytesLen) align)
      (Nat.div selfBytes align)
    rw [hEndDiv, hSelfDiv] at hMulSub
    exact Eq.symm hMulSub
  rw [hDiff, Nat.mul_comm]
  exact nat_mul_mod_left _ align

/-! ## 2. Aligned Suffix-Split `OpenRuleSpec` (`specSuffixSplitAlign`) -/

private theorem zps_hiMask_land_mod_zero {w sh v : Nat} (hSh : sh < w) :
    Nat.mod
      (Nat.land (wordW w v) (wordW w (maskW w - wordW w (pow2W sh - 1))))
      (pow2W sh) = 0 := by
  have hShLe : sh ≤ w := Nat.le_of_lt hSh
  have hMaskLt : pow2W sh - 1 < pow2W w :=
    Nat.lt_of_lt_of_le (Nat.sub_lt (pow2W_pos sh) (by decide))
      (nat_two_pow_le_of_le hShLe)
  rw [wordW_of_lt hMaskLt]
  have hHiMaskLt : maskW w - (pow2W sh - 1) < pow2W w := by
    have hMaskW : maskW w < pow2W w := Nat.sub_lt (pow2W_pos w) (by decide)
    exact Nat.lt_of_le_of_lt (Nat.sub_le (maskW w) (pow2W sh - 1)) hMaskW
  rw [wordW_of_lt hHiMaskLt]
  have hSplit : pow2W w = pow2W sh * pow2W (w - sh) := by
    have hSum : sh + (w - sh) = w := Nat.add_sub_of_le hShLe
    have hPow := nat_pow_add 2 sh (w - sh)
    rw [hSum] at hPow
    exact hPow
  have hPosWSub : 0 < pow2W (w - sh) := pow2W_pos (w - sh)
  have hHiMul : maskW w - (pow2W sh - 1) = (pow2W (w - sh) - 1) * pow2W sh := by
    have hDecomp : pow2W (w - sh) = (pow2W (w - sh) - 1) + 1 :=
      Eq.symm (Nat.sub_add_cancel hPosWSub)
    have hDist : pow2W w = (pow2W (w - sh) - 1) * pow2W sh + pow2W sh := by
      rw [hSplit, Nat.mul_comm (pow2W sh) (pow2W (w - sh))]
      have hMul : ((pow2W (w - sh) - 1) + 1) * pow2W sh =
          (pow2W (w - sh) - 1) * pow2W sh + pow2W sh := by
        rw [Nat.add_mul, Nat.one_mul]
      rw [← hDecomp] at hMul
      exact hMul
    dsimp only [maskW]
    rw [hDist]
    have hAssoc :
        ((pow2W (w - sh) - 1) * pow2W sh + pow2W sh) - 1 =
          (pow2W (w - sh) - 1) * pow2W sh + (pow2W sh - 1) :=
      Nat.add_sub_assoc (pow2W_pos sh) ((pow2W (w - sh) - 1) * pow2W sh)
    rw [hAssoc, Nat.add_sub_cancel]
  have hPowEq : pow2W sh = Nat.pow 2 sh := rfl
  have hDisj :
      Nat.land (Nat.land (wordW w v) (maskW w - (pow2W sh - 1)))
        (pow2W sh - 1) = 0 := by
    apply eq_of_testBit_eq
    intro i
    rw [zero_testBit]
    cases Nat.lt_or_ge i sh with
    | inl hiSh =>
      rw [testBit_land, testBit_land, hHiMul]
      have hLowHi :
          Nat.testBit ((pow2W (w - sh) - 1) * pow2W sh) i = false := by
        change Nat.testBit ((pow2W (w - sh) - 1) * HPow.hPow (2 : Nat) sh) i =
          false
        rw [← Nat.shiftLeft_eq]
        change Nat.testBit (Nat.shiftLeft (pow2W (w - sh) - 1) sh) i = false
        rw [testBit_shiftLeft, decide_eq_false (Nat.not_le_of_gt hiSh),
            Bool.false_and]
      rw [hLowHi, Bool.and_false, Bool.false_and]
    | inr hiGeSh =>
      rw [testBit_land]
      have hLowM : Nat.testBit (pow2W sh - 1) i = false :=
        testBit_eq_false_of_lt (Nat.lt_of_lt_of_le
          (Nat.sub_lt (pow2W_pos sh) (by decide))
          (nat_two_pow_le_of_le hiGeSh))
      rw [hLowM, Bool.and_false]
  rw [hPowEq, ← Anneal.NatBitwise.land_two_pow_sub_one_eq_mod _ sh]
  exact hDisj

private theorem zps_sub_aligned_mod_zero {w sh b u : Nat} (hSh : sh < w) :
    let hb := Nat.land (wordW w b) (wordW w (maskW w - wordW w (pow2W sh - 1)))
    let hu := Nat.land (wordW w u) (wordW w (maskW w - wordW w (pow2W sh - 1)))
    Nat.mod (wordW w (pow2W w + hb - hu)) (pow2W sh) = 0 := by
  intro hb hu
  have hShLe : sh ≤ w := Nat.le_of_lt hSh
  have hSplit : pow2W w = pow2W sh * pow2W (w - sh) := by
    have hSum : sh + (w - sh) = w := Nat.add_sub_of_le hShLe
    have hPow := nat_pow_add 2 sh (w - sh)
    rw [hSum] at hPow
    exact hPow
  have hWordMod (z : Nat) :
      Nat.mod (wordW w z) (pow2W sh) = Nat.mod z (pow2W sh) := by
    dsimp only [wordW]
    rw [hSplit]
    exact nat_mod_mod_mul_left z (pow2W sh) (pow2W (w - sh))
  rw [hWordMod]
  have hbMod : Nat.mod hb (pow2W sh) = 0 :=
    zps_hiMask_land_mod_zero (v := b) hSh
  have huMod : Nat.mod hu (pow2W sh) = 0 :=
    zps_hiMask_land_mod_zero (v := u) hSh
  have hPowMod : Nat.mod (pow2W w) (pow2W sh) = 0 := by
    rw [hSplit, Nat.mul_comm]
    exact nat_mul_mod_left (pow2W (w - sh)) (pow2W sh)
  have hSumMod : Nat.mod (pow2W w + hb) (pow2W sh) = 0 := by
    rw [← nat_mod_add_mod (pow2W w) hb (pow2W sh), hPowMod, Nat.zero_add]
    exact hbMod
  have hDivS :
      pow2W sh * Nat.div (pow2W w + hb) (pow2W sh) = pow2W w + hb := by
    have h := nat_div_add_mod (pow2W w + hb) (pow2W sh)
    rw [hSumMod, Nat.add_zero] at h
    exact h
  have hDivU : pow2W sh * Nat.div hu (pow2W sh) = hu := by
    have h := nat_div_add_mod hu (pow2W sh)
    rw [huMod, Nat.add_zero] at h
    exact h
  have hDiff :
      (pow2W w + hb) - hu =
        pow2W sh *
          (Nat.div (pow2W w + hb) (pow2W sh) - Nat.div hu (pow2W sh)) := by
    have hMulSub := Nat.mul_sub (pow2W sh)
      (Nat.div (pow2W w + hb) (pow2W sh)) (Nat.div hu (pow2W sh))
    rw [hDivS, hDivU] at hMulSub
    exact Eq.symm hMulSub
  rw [hDiff, Nat.mul_comm]
  exact nat_mul_mod_left _ (pow2W sh)

private theorem zps_suffix_split_mask_zero {w sh a b u : Nat}
    (hSh : sh < w) :
    let hiMask := wordW w (maskW w - wordW w (pow2W sh - 1))
    let addrA := wordW w (Nat.land (wordW w a) hiMask)
    let bytesA := wordW w (Nat.land (wordW w b) hiMask)
    let selfA := wordW w (Nat.land (wordW w u) hiMask)
    let diff := wordW w (pow2W w + bytesA - selfA)
    let start := wordW w (addrA + diff)
    Nat.land start (wordW w (pow2W sh - 1)) = 0 := by
  intro hiMask addrA bytesA selfA diff start
  have hShLe : sh ≤ w := Nat.le_of_lt hSh
  have hMaskLt : pow2W sh - 1 < pow2W w :=
    Nat.lt_of_lt_of_le (Nat.sub_lt (pow2W_pos sh) (by decide))
      (nat_two_pow_le_of_le hShLe)
  rw [wordW_of_lt hMaskLt]
  have hPowEq : pow2W sh = Nat.pow 2 sh := rfl
  rw [hPowEq, Anneal.NatBitwise.land_two_pow_sub_one_eq_mod _ sh, ← hPowEq]
  have hSplit : pow2W w = pow2W sh * pow2W (w - sh) := by
    have hSum : sh + (w - sh) = w := Nat.add_sub_of_le hShLe
    have hPow := nat_pow_add 2 sh (w - sh)
    rw [hSum] at hPow
    exact hPow
  have hWordMod (z : Nat) :
      Nat.mod (wordW w z) (pow2W sh) = Nat.mod z (pow2W sh) := by
    dsimp only [wordW]
    rw [hSplit]
    exact nat_mod_mod_mul_left z (pow2W sh) (pow2W (w - sh))
  have hAddrMod : Nat.mod addrA (pow2W sh) = 0 := by
    dsimp only [addrA]
    rw [hWordMod]
    exact zps_hiMask_land_mod_zero (v := a) hSh
  have hBytesEq : bytesA = Nat.land (wordW w b) hiMask :=
    wordW_of_lt (Nat.lt_of_le_of_lt (Nat.le_trans
      (Anneal.NatBitwise.land_le_left _ _) (Nat.le_refl _))
      (Nat.mod_lt b (pow2W_pos w)))
  have hSelfEq : selfA = Nat.land (wordW w u) hiMask :=
    wordW_of_lt (Nat.lt_of_le_of_lt (Nat.le_trans
      (Anneal.NatBitwise.land_le_left _ _) (Nat.le_refl _))
      (Nat.mod_lt u (pow2W_pos w)))
  have hDiffMod : Nat.mod diff (pow2W sh) = 0 := by
    dsimp only [diff]
    rw [hBytesEq, hSelfEq]
    exact zps_sub_aligned_mod_zero (b := b) (u := u) hSh
  dsimp only [start]
  rw [hWordMod, ← nat_mod_add_mod addrA diff (pow2W sh), hAddrMod,
      Nat.zero_add]
  exact hDiffMod

@[expose] def checkMaskedOperand (arena : IdxTrie CoreNode)
    (w sh nodeId argId : Nat) : Bool :=
  match getCoreBinOp arena nodeId with
  | none => false
  | some (op, a0, a1) =>
    CoreOp.beq op (CoreOp.land w) &&
    Nat.beq a0 argId &&
    (match getCoreUnOp arena a1 with
     | none => false
     | some (opN, litId) =>
       CoreOp.beq opN (CoreOp.bitNot w) &&
       checkCoreLit arena litId w (pow2W sh - 1))

private theorem zps_getCoreUnOp_resolve (envFrz : Nat → Nat)
    (arena : IdxTrie CoreNode) (nid : Nat) :
    getCoreUnOp (resolveFreezeArena envFrz arena) nid =
      match getCoreUnOp arena nid with
      | none => none
      | some (op, a0) => some (resolveFreezeOp envFrz op, a0) := by
  dsimp only [getCoreUnOp, resolveFreezeArena]
  rw [idxTrieGet_map17]
  cases idxTrieGet arena nid with
  | none => rfl
  | some d =>
    dsimp only [resolveFreezeNode]
    cases d.args with
    | nil => rfl
    | cons x0 xs =>
      cases xs with
      | nil =>
        dsimp only
        cases Nat.blt x0 nid <;> rfl
      | cons _ _ => rfl

private theorem zps_getCoreBinOp_resolve (envFrz : Nat → Nat)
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
    | cons x0 xs =>
      cases xs with
      | nil => rfl
      | cons x1 xs' =>
        cases xs' with
        | nil =>
          dsimp only
          cases (Nat.blt x0 nid && Nat.blt x1 nid) <;> rfl
        | cons _ _ => rfl

private theorem zps_resolveFreezeOp_eq_of_nonFreeze (envFrz : Nat → Nat)
    (op : CoreOp) (hNF : OpTag.beq op.tag (.ctrl .freeze) = false) :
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
      | freeze => nomatch hNF

private theorem zps_checkNodeSafeOneStep_resolve (envFrz : Nat → Nat)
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

private theorem zps_isKnownSafe_resolve (envFrz : Nat → Nat)
    (arena : IdxTrie CoreNode) (safe : IdxTrie Nat) (nid : Nat) :
    isKnownSafe (resolveFreezeArena envFrz arena) safe nid =
      isKnownSafe arena safe nid := by
  dsimp only [isKnownSafe]
  cases idxTrieGet safe nid with
  | none => exact zps_checkNodeSafeOneStep_resolve envFrz arena safe nid
  | some st =>
    dsimp only
    cases Nat.beq st nid with
    | true => rfl
    | false => exact zps_checkNodeSafeOneStep_resolve envFrz arena safe nid

private theorem zps_checkCoreLit_resolve (envFrz : Nat → Nat)
    (arena : IdxTrie CoreNode) (nid w v : Nat)
    (h : checkCoreLit arena nid w v = true) :
    checkCoreLit (resolveFreezeArena envFrz arena) nid w v = true := by
  dsimp only [checkCoreLit, getCoreLitVal, resolveFreezeArena] at h
  dsimp only [checkCoreLit, getCoreLitVal, resolveFreezeArena]
  rw [idxTrieGet_map17]
  cases hN : idxTrieGet arena nid with
  | none => rw [hN] at h; nomatch h
  | some d =>
    rw [hN] at h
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
        rw [zps_resolveFreezeOp_eq_of_nonFreeze envFrz d.op hNf, hTw]
        exact h

private theorem zps_checkMaskedOperand_eval (env : Nat → Nat)
    (arena : IdxTrie CoreNode) {w sh nodeId argId : Nat}
    (h : checkMaskedOperand arena w sh nodeId argId = true) :
    evalCoreNode env arena nodeId =
      evalCoreOp env (CoreOp.land w)
        [evalCoreNode env arena argId,
         evalCoreOp env (CoreOp.bitNot w)
           [.ok (wordW w (pow2W sh - 1))]] := by
  dsimp only [checkMaskedOperand] at h
  cases hBin : getCoreBinOp arena nodeId with
  | none => rw [hBin] at h; nomatch h
  | some p =>
    cases p with
    | mk op aa =>
      cases aa with
      | mk a0 a1 =>
        rw [hBin] at h
        dsimp only at h
        have hOp := coreOp_eq_of_beq (bool_and_left (bool_and_left h))
        have hA0 := nat_eq_of_beq (bool_and_right (bool_and_left h))
        have hUn := bool_and_right h
        cases hU : getCoreUnOp arena a1 with
        | none => rw [hU] at hUn; nomatch hUn
        | some pu =>
          cases pu with
          | mk opN litId =>
            rw [hU] at hUn
            dsimp only at hUn
            have hOpN := coreOp_eq_of_beq (bool_and_left hUn)
            have hLit := checkCoreLit_eval env arena (bool_and_right hUn)
            rw [getCoreBinOp_eval env arena hBin, hOp, hA0,
                getCoreUnOp_eval env arena hU, hOpN, hLit]

private theorem zps_checkMaskedOperand_resolve (envFrz : Nat → Nat)
    (arena : IdxTrie CoreNode) (w sh nodeId argId : Nat)
    (h : checkMaskedOperand arena w sh nodeId argId = true) :
    checkMaskedOperand (resolveFreezeArena envFrz arena) w sh nodeId argId =
      true := by
  dsimp only [checkMaskedOperand] at h
  dsimp only [checkMaskedOperand]
  rw [zps_getCoreBinOp_resolve]
  cases hBin : getCoreBinOp arena nodeId with
  | none => rw [hBin] at h; nomatch h
  | some p =>
    cases p with
    | mk op aa =>
      cases aa with
      | mk a0 a1 =>
        rw [hBin] at h
        dsimp only at h
        have hOp := coreOp_eq_of_beq (bool_and_left (bool_and_left h))
        have hA0 := nat_eq_of_beq (bool_and_right (bool_and_left h))
        have hUn := bool_and_right h
        have hResOp : resolveFreezeOp envFrz op = CoreOp.land w := by
          rw [hOp]
          exact zps_resolveFreezeOp_eq_of_nonFreeze envFrz (CoreOp.land w) rfl
        dsimp only
        rw [hResOp, hA0, coreOp_beq_refl, nat_beq_refl,
            zps_getCoreUnOp_resolve]
        cases hU : getCoreUnOp arena a1 with
        | none => rw [hU] at hUn; nomatch hUn
        | some pu =>
          cases pu with
          | mk opN litId =>
            rw [hU] at hUn
            dsimp only at hUn
            have hOpN := coreOp_eq_of_beq (bool_and_left hUn)
            have hLitR := zps_checkCoreLit_resolve envFrz arena litId w
              (pow2W sh - 1) (bool_and_right hUn)
            have hResOpN : resolveFreezeOp envFrz opN = CoreOp.bitNot w := by
              rw [hOpN]
              exact zps_resolveFreezeOp_eq_of_nonFreeze envFrz
                (CoreOp.bitNot w) rfl
            dsimp only
            rw [hResOpN, coreOp_beq_refl, hLitR]
            rfl

@[expose] def matchSuffixSplitLhs (arena : IdxTrie CoreNode)
    (w sh lhs aId bId uId maskId : Nat) : Bool :=
  match getCoreBinOp arena lhs with
  | none => false
  | some (opOut, addId, lowId) =>
    CoreOp.beq opOut (CoreOp.land w) &&
    Nat.beq lowId maskId &&
    (match getCoreBinOp arena addId with
     | none => false
     | some (opAdd, addrAndId, subId) =>
       CoreOp.beq opAdd (CoreOp.addWrap w) &&
       checkMaskedOperand arena w sh addrAndId aId &&
       (match getCoreBinOp arena subId with
        | none => false
        | some (opSub, bytesAndId, selfAndId) =>
          CoreOp.beq opSub (CoreOp.subWrap w) &&
          checkMaskedOperand arena w sh bytesAndId bId &&
          checkMaskedOperand arena w sh selfAndId uId))

private theorem zps_lhs_eval (env : Nat → Nat) (arena : IdxTrie CoreNode)
    {w sh lhs aId bId uId maskId : Nat}
    (h : matchSuffixSplitLhs arena w sh lhs aId bId uId maskId = true) :
    evalCoreNode env arena lhs =
      evalCoreOp env (CoreOp.land w)
        [evalCoreOp env (CoreOp.addWrap w)
           [evalCoreOp env (CoreOp.land w)
              [evalCoreNode env arena aId,
               evalCoreOp env (CoreOp.bitNot w)
                 [.ok (wordW w (pow2W sh - 1))]],
            evalCoreOp env (CoreOp.subWrap w)
              [evalCoreOp env (CoreOp.land w)
                 [evalCoreNode env arena bId,
                  evalCoreOp env (CoreOp.bitNot w)
                    [.ok (wordW w (pow2W sh - 1))]],
               evalCoreOp env (CoreOp.land w)
                 [evalCoreNode env arena uId,
                  evalCoreOp env (CoreOp.bitNot w)
                    [.ok (wordW w (pow2W sh - 1))]]]],
         evalCoreNode env arena maskId] := by
  dsimp only [matchSuffixSplitLhs] at h
  cases hOut : getCoreBinOp arena lhs with
  | none => rw [hOut] at h; nomatch h
  | some pOut =>
    cases pOut with
    | mk opOut aaOut =>
      cases aaOut with
      | mk addId lowId =>
        rw [hOut] at h
        dsimp only at h
        have hOpOut := coreOp_eq_of_beq (bool_and_left (bool_and_left h))
        have hLowId := nat_eq_of_beq (bool_and_right (bool_and_left h))
        have hAddM := bool_and_right h
        cases hAdd : getCoreBinOp arena addId with
        | none => rw [hAdd] at hAddM; nomatch hAddM
        | some pAdd =>
          cases pAdd with
          | mk opAdd aaAdd =>
            cases aaAdd with
            | mk addrAndId subId =>
              rw [hAdd] at hAddM
              dsimp only at hAddM
              have hOpAdd := coreOp_eq_of_beq
                (bool_and_left (bool_and_left hAddM))
              have hMaskA := zps_checkMaskedOperand_eval env arena
                (bool_and_right (bool_and_left hAddM))
              have hSubM := bool_and_right hAddM
              cases hSub : getCoreBinOp arena subId with
              | none => rw [hSub] at hSubM; nomatch hSubM
              | some pSub =>
                cases pSub with
                | mk opSub aaSub =>
                  cases aaSub with
                  | mk bytesAndId selfAndId =>
                    rw [hSub] at hSubM
                    dsimp only at hSubM
                    have hOpSub := coreOp_eq_of_beq
                      (bool_and_left (bool_and_left hSubM))
                    have hMaskB := zps_checkMaskedOperand_eval env arena
                      (bool_and_right (bool_and_left hSubM))
                    have hMaskU := zps_checkMaskedOperand_eval env arena
                      (bool_and_right hSubM)
                    rw [getCoreBinOp_eval env arena hOut, hOpOut, hLowId,
                        getCoreBinOp_eval env arena hAdd, hOpAdd, hMaskA,
                        getCoreBinOp_eval env arena hSub, hOpSub, hMaskB,
                        hMaskU]

private theorem zps_lhs_resolve (envFrz : Nat → Nat)
    (arena : IdxTrie CoreNode) {w sh lhs aId bId uId maskId : Nat}
    (h : matchSuffixSplitLhs arena w sh lhs aId bId uId maskId = true) :
    matchSuffixSplitLhs (resolveFreezeArena envFrz arena)
      w sh lhs aId bId uId maskId = true := by
  dsimp only [matchSuffixSplitLhs] at h
  dsimp only [matchSuffixSplitLhs]
  rw [zps_getCoreBinOp_resolve]
  cases hOut : getCoreBinOp arena lhs with
  | none => rw [hOut] at h; nomatch h
  | some pOut =>
    cases pOut with
    | mk opOut aaOut =>
      cases aaOut with
      | mk addId lowId =>
        rw [hOut] at h
        dsimp only at h
        have hOpOut := coreOp_eq_of_beq (bool_and_left (bool_and_left h))
        have hLowId := nat_eq_of_beq (bool_and_right (bool_and_left h))
        have hAddM := bool_and_right h
        have hResOut : resolveFreezeOp envFrz opOut = CoreOp.land w := by
          rw [hOpOut]
          exact zps_resolveFreezeOp_eq_of_nonFreeze envFrz (CoreOp.land w) rfl
        dsimp only
        rw [hResOut, hLowId, coreOp_beq_refl, nat_beq_refl,
            zps_getCoreBinOp_resolve]
        cases hAdd : getCoreBinOp arena addId with
        | none => rw [hAdd] at hAddM; nomatch hAddM
        | some pAdd =>
          cases pAdd with
          | mk opAdd aaAdd =>
            cases aaAdd with
            | mk addrAndId subId =>
              rw [hAdd] at hAddM
              dsimp only at hAddM
              have hOpAdd := coreOp_eq_of_beq
                (bool_and_left (bool_and_left hAddM))
              have hMaskA := zps_checkMaskedOperand_resolve envFrz arena w sh
                addrAndId aId (bool_and_right (bool_and_left hAddM))
              have hSubM := bool_and_right hAddM
              have hResAdd : resolveFreezeOp envFrz opAdd =
                  CoreOp.addWrap w := by
                rw [hOpAdd]
                exact zps_resolveFreezeOp_eq_of_nonFreeze envFrz
                  (CoreOp.addWrap w) rfl
              dsimp only
              rw [hResAdd, coreOp_beq_refl, hMaskA, zps_getCoreBinOp_resolve]
              cases hSub : getCoreBinOp arena subId with
              | none => rw [hSub] at hSubM; nomatch hSubM
              | some pSub =>
                cases pSub with
                | mk opSub aaSub =>
                  cases aaSub with
                  | mk bytesAndId selfAndId =>
                    rw [hSub] at hSubM
                    dsimp only at hSubM
                    have hOpSub := coreOp_eq_of_beq
                      (bool_and_left (bool_and_left hSubM))
                    have hMaskB := zps_checkMaskedOperand_resolve envFrz arena
                      w sh bytesAndId bId (bool_and_right (bool_and_left hSubM))
                    have hMaskU := zps_checkMaskedOperand_resolve envFrz arena
                      w sh selfAndId uId (bool_and_right hSubM)
                    have hResSub : resolveFreezeOp envFrz opSub =
                        CoreOp.subWrap w := by
                      rw [hOpSub]
                      exact zps_resolveFreezeOp_eq_of_nonFreeze envFrz
                        (CoreOp.subWrap w) rfl
                    dsimp only
                    rw [hResSub, coreOp_beq_refl, hMaskB, hMaskU]
                    rfl

/-- Illustrative userland mask-identity rule (`ruleId := 35`):
`(((a &_w !(2^sh - 1)) +_w ((b &_w !(2^sh - 1)) -_w
(u &_w !(2^sh - 1)))) &_w (2^sh - 1)) ⊑ 0`
for `sh < w` and safe `a`, `b`, `u`. Proves low-bit closure when all three
operands are explicitly pre-masked; does not model zerocopy's unmasked
`(addr + bytes_len) % align == 0` runtime check directly. -/
@[expose] def specSuffixSplitAlign : OpenRuleSpec CoreRuleWitness :=
  { ruleId := 35
  , polarity := .refines
  , check := fun arena _ safe lhs rhs cw =>
      Nat.blt cw.imm0 cw.w &&
      isKnownSafe arena safe cw.n0 &&
      isKnownSafe arena safe cw.n1 &&
      isKnownSafe arena safe cw.n2 &&
      checkCoreLit arena cw.n4 cw.w (pow2W cw.imm0 - 1) &&
      matchSuffixSplitLhs arena cw.w cw.imm0 lhs cw.n0 cw.n1 cw.n2 cw.n4 &&
      Nat.beq rhs cw.n3 &&
      checkCoreLit arena cw.n3 cw.w 0 }

theorem specSuffixSplitAlign_sound :
    OpenRuleSound CoreRuleWitness specSuffixSplitAlign := by
  intro env arena _ safe lhs rhs cw _ hSafe hChk
  have hLit0 := checkCoreLit_eval env arena (bool_and_right hChk)
  have c7 := bool_and_left hChk
  have hRhs := nat_eq_of_beq (bool_and_right c7)
  have c6 := bool_and_left c7
  have hLhs := zps_lhs_eval env arena (bool_and_right c6)
  have c5 := bool_and_left c6
  have hMaskLit := checkCoreLit_eval env arena (bool_and_right c5)
  have c4 := bool_and_left c5
  have hSafeU := isKnownSafe_sound env arena hSafe (bool_and_right c4)
  have c3 := bool_and_left c4
  have hSafeB := isKnownSafe_sound env arena hSafe (bool_and_right c3)
  have c2 := bool_and_left c3
  have hSafeA := isKnownSafe_sound env arena hSafe (bool_and_right c2)
  have hSh : cw.imm0 < cw.w := (nat_blt_iff cw.imm0 cw.w).1 (bool_and_left c2)
  dsimp only [specSuffixSplitAlign, ValOutcome.evalRel]
  rw [hRhs, hLit0, hLhs, hMaskLit]
  cases hA : evalCoreNode env arena cw.n0 with
  | trap _ => rw [hA] at hSafeA; exact False.elim hSafeA
  | immediateUB => rw [hA] at hSafeA; exact False.elim hSafeA
  | poison =>
    cases hB : evalCoreNode env arena cw.n1 with
    | trap _ => rw [hB] at hSafeB; exact False.elim hSafeB
    | immediateUB => rw [hB] at hSafeB; exact False.elim hSafeB
    | poison =>
      cases hU : evalCoreNode env arena cw.n2 with
      | trap _ => rw [hU] at hSafeU; exact False.elim hSafeU
      | immediateUB => rw [hU] at hSafeU; exact False.elim hSafeU
      | poison => exact True.intro
      | ok _ => exact True.intro
    | ok _ =>
      cases hU : evalCoreNode env arena cw.n2 with
      | trap _ => rw [hU] at hSafeU; exact False.elim hSafeU
      | immediateUB => rw [hU] at hSafeU; exact False.elim hSafeU
      | poison => exact True.intro
      | ok _ => exact True.intro
  | ok va =>
    cases hB : evalCoreNode env arena cw.n1 with
    | trap _ => rw [hB] at hSafeB; exact False.elim hSafeB
    | immediateUB => rw [hB] at hSafeB; exact False.elim hSafeB
    | poison =>
      cases hU : evalCoreNode env arena cw.n2 with
      | trap _ => rw [hU] at hSafeU; exact False.elim hSafeU
      | immediateUB => rw [hU] at hSafeU; exact False.elim hSafeU
      | poison => exact True.intro
      | ok _ => exact True.intro
    | ok vb =>
      cases hU : evalCoreNode env arena cw.n2 with
      | trap _ => rw [hU] at hSafeU; exact False.elim hSafeU
      | immediateUB => rw [hU] at hSafeU; exact False.elim hSafeU
      | poison => exact True.intro
      | ok vu =>
        dsimp only [evalCoreOp, CoreOp.bitNot, CoreOp.land, CoreOp.addWrap,
          CoreOp.subWrap, evalUnaryW, evalBitOpW, evalArithAtomW, withArg1,
          withArg2, evalBinaryW, ValOutcome.seq2, ValOutcome.bind,
          ValOutcome.Refines]
        repeat rw [wordW_idem]
        have hZero := zps_suffix_split_mask_zero (w := cw.w) (sh := cw.imm0)
          (a := va) (b := vb) (u := vu) hSh
        dsimp only at hZero
        have hW0 : wordW cw.w 0 = 0 := wordW_of_lt (pow2W_pos cw.w)
        rw [hZero, hW0]

theorem specSuffixSplitAlign_oraclePreserving :
    OraclePreservingSpec specSuffixSplitAlign := by
  intro envFrz arena _ safe lhs rhs cw h
  dsimp only [specSuffixSplitAlign] at h
  dsimp only [specSuffixSplitAlign]
  have c7 := bool_and_left h
  have c6 := bool_and_left c7
  have c5 := bool_and_left c6
  have c4 := bool_and_left c5
  have c3 := bool_and_left c4
  have c2 := bool_and_left c3
  have hSh := bool_and_left c2
  have hSafeA :
      isKnownSafe (resolveFreezeArena envFrz arena) safe cw.n0 = true := by
    rw [zps_isKnownSafe_resolve]; exact bool_and_right c2
  have hSafeB :
      isKnownSafe (resolveFreezeArena envFrz arena) safe cw.n1 = true := by
    rw [zps_isKnownSafe_resolve]; exact bool_and_right c3
  have hSafeU :
      isKnownSafe (resolveFreezeArena envFrz arena) safe cw.n2 = true := by
    rw [zps_isKnownSafe_resolve]; exact bool_and_right c4
  have hMask := zps_checkCoreLit_resolve envFrz arena cw.n4 cw.w
    (pow2W cw.imm0 - 1) (bool_and_right c5)
  have hLhs := zps_lhs_resolve envFrz arena (bool_and_right c6)
  have hRhs := bool_and_right c7
  have hLit0 := zps_checkCoreLit_resolve envFrz arena cw.n3 cw.w 0
    (bool_and_right h)
  rw [hSh, hSafeA, hSafeB, hSafeU, hMask, hLhs, hRhs, hLit0]
  rfl

@[expose] def suffixSplitRuleSpecs : List (OpenRuleSpec CoreRuleWitness) :=
  specSuffixSplitAlign :: coreFreezeRuleSpecs

theorem suffixSplitRuleSpecs_sound : OpenSpecsSound suffixSplitRuleSpecs :=
  ⟨specSuffixSplitAlign_sound, coreFreezeRulePack.sound⟩

theorem suffixSplitRuleSpecs_oraclePreserving :
    AllOraclePreserving suffixSplitRuleSpecs :=
  ⟨specSuffixSplitAlign_oraclePreserving, coreFreezeRuleSpecs_oraclePreserving⟩

/-- Userland lift from any `OpenSpecsSound` + `AllOraclePreserving` rule list
to end-to-end `Anneal.MirWp.Returns` via `verifyOpenDagGoal`. -/
theorem ext_mir_capture_refines_gate {W : Type}
    (specs : List (OpenRuleSpec W))
    (hSpecs : OpenSpecsSound specs)
    (hPres : AllOraclePreserving specs)
    (w : IntWidth) (body : Body) (lowered : LoweredMirCore)
    (optNodes : List CoreNode)
    (pre : (Nat → Nat) → (Nat → Nat) → Prop)
    (facts : List (CertifiedPureLiftFact
      (extendArenaWithOpt lowered optNodes) pre))
    (steps : BinSeq (Nat × OpenStep W)) (optId : Nat)
    (hLow : lowerMirBodyToCore w body = some lowered)
    (hBound : lowered.nextId + optNodes.length ≤ 65535)
    (hVerify : verifyOpenDagGoal specs (extendArenaWithOpt lowered optNodes)
      (buildCoreCtxTrie (certifiedFactList facts)) steps
      lowered.retNode optId .refines = true)
    (env envFrz : Nat → Nat)
    (hPre : pre env envFrz)
    (hAllOk : AllNodesOkBelow env envFrz (extendArenaWithOpt lowered optNodes)
      lowered.nextId) :
    ∃ v, evalCoreNodeWithOracle env envFrz
        (extendArenaWithOpt lowered optNodes) optId = .ok v ∧
      Anneal.MirWp.Returns body (mirScalarArgs w body.argumentCount env)
        (mirScalarOfNat w v) := by
  have hExt := extendArenaWithOpt_extends lowered optNodes hBound
  let ⟨v, hSrc, hRet⟩ := lowerMirBodyToCore_returns w body lowered
    (extendArenaWithOpt lowered optNodes) hLow hExt env envFrz hAllOk
  have hRef := (verifyOpenDagGoal_oracle_sound_refines specs hSpecs hPres
    env envFrz (extendArenaWithOpt lowered optNodes)
    (buildCoreCtxTrie (certifiedFactList facts)) steps lowered.retNode optId
    (buildCoreCtxTrie_certified_holds facts env envFrz hPre) hVerify).elim
  rw [hSrc] at hRef
  cases hTgt : evalCoreNodeWithOracle env envFrz
      (extendArenaWithOpt lowered optNodes) optId with
  | ok v' =>
    rw [hTgt] at hRef
    dsimp only [ValOutcome.Refines] at hRef
    rw [← hRef]
    exact ⟨v, rfl, hRet⟩
  | trap _ => rw [hTgt] at hRef; exact False.elim hRef
  | poison => rw [hTgt] at hRef; exact False.elim hRef
  | immediateUB => rw [hTgt] at hRef; exact False.elim hRef

/-! ## 3. Illustrative Synthetic MIR Mask-Identity Model -/

/-- Illustrative synthetic straight-line `Trusted.MirAst.Body` computing
`((addr & !7) + ((bytes_len & !7) - (self_bytes & !7))) & 7` to exercise
`specSuffixSplitAlign` end-to-end through `lowerMirBodyToCore`. Pre-masks all
three operands at alignment `8` rather than modeling zerocopy's unmasked
`(addr + bytes_len) % align == 0` check; not a captured `rustc` MIR body. -/
@[expose] def suffixSplitAlign8Body : Body :=
  let u := MirTy.int .isize false
  { argumentCount := 3
  , locals := [u, u, u, u, u, u, u, u, u, u]
  , identity := "anneal::synthetic::suffix_split_align_8"
  , basicBlocks :=
      [ { statements :=
            [ .assign ⟨4, []⟩ (.unaryOp .not (zpsUsizeConst 7))
            , .assign ⟨5, []⟩
                (.binaryOp .bitAnd (.copy ⟨1, []⟩) (.copy ⟨4, []⟩))
            , .assign ⟨6, []⟩
                (.binaryOp .bitAnd (.copy ⟨2, []⟩) (.copy ⟨4, []⟩))
            , .assign ⟨7, []⟩
                (.binaryOp .bitAnd (.copy ⟨3, []⟩) (.move ⟨4, []⟩))
            , .assign ⟨8, []⟩
                (.binaryOp .sub (.move ⟨6, []⟩) (.move ⟨7, []⟩))
            , .assign ⟨9, []⟩
                (.binaryOp .add (.move ⟨5, []⟩) (.move ⟨8, []⟩))
            , .assign ⟨0, []⟩
                (.binaryOp .bitAnd (.move ⟨9, []⟩) (zpsUsizeConst 7)) ]
        , terminator := .return_
        , cleanup := false } ] }

@[expose] def suffixSplitBody : Body := suffixSplitAlign8Body

@[expose] def suffixSplitLowered : LoweredMirCore :=
  match lowerMirBodyToCore .isize suffixSplitBody with
  | some l => l
  | none => { width := 64, arena := .leaf, nextId := 0, retNode := 0 }

theorem suffixSplitLowered_eq :
    lowerMirBodyToCore .isize suffixSplitBody = some suffixSplitLowered :=
  rfl

@[expose] def suffixSplitOptNodes : List CoreNode :=
  [ { op := CoreOp.lit 64 0, args := [] } ]

@[expose] def suffixSplitFullArena : IdxTrie CoreNode :=
  extendArenaWithOpt suffixSplitLowered suffixSplitOptNodes

@[expose] def suffixSplitSteps :
    BinSeq (Nat × OpenStep CoreRuleWitness) :=
  .branch
    (.single (0, .markSafe 0))
    (.branch
      (.single (1, .markSafe 1))
      (.branch
        (.single (2, .markSafe 2))
        (.single (3, .applyRule 35 11 12
          { w := 64, n0 := 0, n1 := 1, n2 := 2, n3 := 12, n4 := 10
          , imm0 := 3 }))))

theorem suffixSplit_refines_check :
    verifyOpenDagGoal suffixSplitRuleSpecs suffixSplitFullArena
      (buildCoreCtxTrie (certifiedFactList
        ([] : List (CertifiedPureLiftFact suffixSplitFullArena
          (fun _ _ => True)))))
      suffixSplitSteps suffixSplitLowered.retNode 12 .refines = true :=
  rfl

private theorem zps_lt_cases_12 {n : Nat} (h : n < 12) :
    n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 5 ∨ n = 6 ∨
    n = 7 ∨ n = 8 ∨ n = 9 ∨ n = 10 ∨ n = 11 := by
  cases n with
  | zero => exact Or.inl rfl
  | succ n1 => cases n1 with
    | zero => exact Or.inr (Or.inl rfl)
    | succ n2 => cases n2 with
      | zero => exact Or.inr (Or.inr (Or.inl rfl))
      | succ n3 => cases n3 with
        | zero => exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
        | succ n4 => cases n4 with
          | zero => exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
          | succ n5 => cases n5 with
            | zero =>
              exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))
            | succ n6 => cases n6 with
              | zero =>
                exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
                  (Or.inl rfl))))))
              | succ n7 => cases n7 with
                | zero =>
                  exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
                    (Or.inr (Or.inl rfl)))))))
                | succ n8 => cases n8 with
                  | zero =>
                    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
                      (Or.inr (Or.inr (Or.inl rfl))))))))
                  | succ n9 => cases n9 with
                    | zero =>
                      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
                        (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))
                    | succ n10 => cases n10 with
                      | zero =>
                        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
                          (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))))
                      | succ n11 => cases n11 with
                        | zero =>
                          exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
                            (Or.inr (Or.inr (Or.inr (Or.inr
                              (Or.inr rfl))))))))))
                        | succ k =>
                          exact False.elim
                            (Nat.not_lt_of_ge (Nat.le_add_left 12 k) h)

private theorem suffixSplit_allNodesOk (env envFrz : Nat → Nat) :
    AllNodesOkBelow env envFrz suffixSplitFullArena
      suffixSplitLowered.nextId := by
  intro nid hLt
  have h4Ok :
      ∃ v, evalCoreNodeWithOracle env envFrz suffixSplitFullArena 4 = .ok v :=
    ⟨_, rfl⟩
  have h5Ok :
      ∃ v, evalCoreNodeWithOracle env envFrz suffixSplitFullArena 5 = .ok v :=
    let ⟨v4, hv4⟩ := h4Ok
    by
      rw [evalCoreNodeWithOracle_arity2 env envFrz suffixSplitFullArena
            5 0 4 (CoreOp.land 64) rfl (by decide) (by decide), hv4]
      exact ⟨_, rfl⟩
  have h6Ok :
      ∃ v, evalCoreNodeWithOracle env envFrz suffixSplitFullArena 6 = .ok v :=
    let ⟨v4, hv4⟩ := h4Ok
    by
      rw [evalCoreNodeWithOracle_arity2 env envFrz suffixSplitFullArena
            6 1 4 (CoreOp.land 64) rfl (by decide) (by decide), hv4]
      exact ⟨_, rfl⟩
  have h7Ok :
      ∃ v, evalCoreNodeWithOracle env envFrz suffixSplitFullArena 7 = .ok v :=
    let ⟨v4, hv4⟩ := h4Ok
    by
      rw [evalCoreNodeWithOracle_arity2 env envFrz suffixSplitFullArena
            7 2 4 (CoreOp.land 64) rfl (by decide) (by decide), hv4]
      exact ⟨_, rfl⟩
  have h8Ok :
      ∃ v, evalCoreNodeWithOracle env envFrz suffixSplitFullArena 8 = .ok v :=
    let ⟨v6, hv6⟩ := h6Ok
    let ⟨v7, hv7⟩ := h7Ok
    by
      rw [evalCoreNodeWithOracle_arity2 env envFrz suffixSplitFullArena
            8 6 7 (CoreOp.subWrap 64) rfl (by decide) (by decide), hv6, hv7]
      exact ⟨_, rfl⟩
  have h9Ok :
      ∃ v, evalCoreNodeWithOracle env envFrz suffixSplitFullArena 9 = .ok v :=
    let ⟨v5, hv5⟩ := h5Ok
    let ⟨v8, hv8⟩ := h8Ok
    by
      rw [evalCoreNodeWithOracle_arity2 env envFrz suffixSplitFullArena
            9 5 8 (CoreOp.addWrap 64) rfl (by decide) (by decide), hv5, hv8]
      exact ⟨_, rfl⟩
  have h11Ok :
      ∃ v, evalCoreNodeWithOracle env envFrz suffixSplitFullArena 11 = .ok v :=
    let ⟨v9, hv9⟩ := h9Ok
    by
      rw [evalCoreNodeWithOracle_arity2 env envFrz suffixSplitFullArena
            11 9 10 (CoreOp.land 64) rfl (by decide) (by decide), hv9]
      exact ⟨_, rfl⟩
  cases zps_lt_cases_12 hLt with
  | inl h => rw [h]; exact ⟨_, rfl⟩
  | inr r1 => cases r1 with
    | inl h => rw [h]; exact ⟨_, rfl⟩
    | inr r2 => cases r2 with
      | inl h => rw [h]; exact ⟨_, rfl⟩
      | inr r3 => cases r3 with
        | inl h => rw [h]; exact ⟨_, rfl⟩
        | inr r4 => cases r4 with
          | inl h => rw [h]; exact h4Ok
          | inr r5 => cases r5 with
            | inl h => rw [h]; exact h5Ok
            | inr r6 => cases r6 with
              | inl h => rw [h]; exact h6Ok
              | inr r7 => cases r7 with
                | inl h => rw [h]; exact h7Ok
                | inr r8 => cases r8 with
                  | inl h => rw [h]; exact h8Ok
                  | inr r9 => cases r9 with
                    | inl h => rw [h]; exact h9Ok
                    | inr r10 => cases r10 with
                      | inl h => rw [h]; exact ⟨_, rfl⟩
                      | inr h => rw [h]; exact h11Ok

/-- **Illustrative Synthetic MIR Mask-Identity Theorem:**
For all 64-bit `addr`, `bytes_len`, and `self_bytes`, the pre-masked
`suffixSplitBody` returns exact scalar `0` (`((addr & !7) +
((bytes_len & !7) - (self_bytes & !7))) & 7 == 0`) under
`Anneal.MirWp.Returns`. Exercises `ext_mir_capture_refines_gate`; zerocopy's
unmasked divisibility invariant is proved separately in
`suffix_split_align_divisible`. -/
theorem zc_mir_suffix_split_align_8 (env : Nat → Nat) :
    Anneal.MirWp.Returns suffixSplitBody (mirScalarArgs .isize 3 env)
      (mirScalarOfNat .isize 0) := by
  let ⟨v, hOpt, hRet⟩ := ext_mir_capture_refines_gate suffixSplitRuleSpecs
    suffixSplitRuleSpecs_sound suffixSplitRuleSpecs_oraclePreserving .isize
    suffixSplitBody suffixSplitLowered suffixSplitOptNodes (fun _ _ => True)
    [] suffixSplitSteps 12 suffixSplitLowered_eq (by decide)
    suffixSplit_refines_check env env True.intro
    (suffixSplit_allNodesOk env env)
  have hTgt : evalCoreNodeWithOracle env env
      (extendArenaWithOpt suffixSplitLowered suffixSplitOptNodes) 12 =
      .ok 0 := rfl
  rw [hTgt] at hOpt
  injection hOpt with hV
  rw [← hV] at hRet
  exact hRet

/-! ## 4. Fail-Closed Negative Controls -/

/-- Counterexample MIR body omitting `& !7` on `self_bytes`, returning `5 ≠ 0`
on `(addr = 8, bytes_len = 16, self_bytes = 3)`. -/
@[expose] def suffixSplitUnalignedSelfBugBody : Body :=
  let u := MirTy.int .isize false
  { argumentCount := 3
  , locals := [u, u, u, u, u, u, u, u, u]
  , identity := "anneal::canary::suffix_split_unaligned_self_neg"
  , basicBlocks :=
      [ { statements :=
            [ .assign ⟨4, []⟩ (.unaryOp .not (zpsUsizeConst 7))
            , .assign ⟨5, []⟩
                (.binaryOp .bitAnd (.copy ⟨1, []⟩) (.copy ⟨4, []⟩))
            , .assign ⟨6, []⟩
                (.binaryOp .bitAnd (.copy ⟨2, []⟩) (.move ⟨4, []⟩))
            , .assign ⟨7, []⟩
                (.binaryOp .sub (.move ⟨6, []⟩) (.copy ⟨3, []⟩))
            , .assign ⟨8, []⟩
                (.binaryOp .add (.move ⟨5, []⟩) (.move ⟨7, []⟩))
            , .assign ⟨0, []⟩
                (.binaryOp .bitAnd (.move ⟨8, []⟩) (zpsUsizeConst 7)) ]
        , terminator := .return_
        , cleanup := false } ] }

theorem zc_mir_suffix_split_unaligned_counterexample :
    ¬ Anneal.MirWp.Returns suffixSplitUnalignedSelfBugBody
        [mirScalarOfNat .isize 8, mirScalarOfNat .isize 16,
         mirScalarOfNat .isize 3]
        (mirScalarOfNat .isize 0) := by
  intro h0
  have hRun :
      Anneal.MirWp.Runs suffixSplitUnalignedSelfBugBody 10
        [mirScalarOfNat .isize 8, mirScalarOfNat .isize 16,
         mirScalarOfNat .isize 3]
        (mirScalarOfNat .isize 5) :=
    rfl
  have h50 := Anneal.MirWp.run_result_unique hRun h0
  nomatch h50

/-- Guard and lookup checks on `specSuffixSplitAlign`: rejects an unsafe
`trapAlways` operand when absent from `safe` (while accepting the same DAG if a
hypothetical `safe` trie marks node `0` safe, verifying safe-trie lookup),
enforces the conservative `sh < w` guard (`sh = 64` at `w = 64`, where the
masked output is trivially `0`), and confirms `ruleId := 35` does not collide
with `coreFreezeRuleSpecs`. -/
theorem specSuffixSplitAlign_fail_closed_neg :
    let mkArena := fun op0 op1 op2 maskLit =>
      idxTrieSet (idxTrieSet (idxTrieSet (idxTrieSet (idxTrieSet (idxTrieSet
        (idxTrieSet (idxTrieSet (idxTrieSet (idxTrieSet (idxTrieSet (idxTrieSet
          (idxTrieSet .leaf
            0 op0)
            1 op1)
            2 op2)
            3 { op := CoreOp.lit 64 maskLit, args := [] })
            4 { op := CoreOp.bitNot 64, args := [3] })
            5 { op := CoreOp.land 64, args := [0, 4] })
            6 { op := CoreOp.land 64, args := [1, 4] })
            7 { op := CoreOp.land 64, args := [2, 4] })
            8 { op := CoreOp.subWrap 64, args := [6, 7] })
            9 { op := CoreOp.addWrap 64, args := [5, 8] })
            10 { op := CoreOp.lit 64 maskLit, args := [] })
            11 { op := CoreOp.land 64, args := [9, 10] })
            12 { op := CoreOp.lit 64 0, args := [] }
    let trapArena := mkArena
      { op := CoreOp.trapAlways 64 0, args := [] }
      { op := CoreOp.var 64 1, args := [] }
      { op := CoreOp.var 64 2, args := [] } 7
    let outOfRangeArena := mkArena
      { op := CoreOp.var 64 0, args := [] }
      { op := CoreOp.var 64 1, args := [] }
      { op := CoreOp.var 64 2, args := [] } (pow2W 64 - 1)
    let safeAll := idxTrieSet (idxTrieSet (idxTrieSet .leaf 0 0) 1 0) 2 0
    coreFreezeRuleSpecs.any (fun s => Nat.beq s.ruleId 35) = false ∧
    matchSuffixSplitLhs trapArena 64 3 11 0 1 2 10 = true ∧
    specSuffixSplitAlign.check trapArena .leaf
      (idxTrieSet (idxTrieSet .leaf 1 0) 2 0) 11 12
      { w := 64, n0 := 0, n1 := 1, n2 := 2, n3 := 12, n4 := 10, imm0 := 3 } =
      false ∧
    specSuffixSplitAlign.check trapArena .leaf safeAll 11 12
      { w := 64, n0 := 0, n1 := 1, n2 := 2, n3 := 12, n4 := 10, imm0 := 3 } =
      true ∧
    matchSuffixSplitLhs outOfRangeArena 64 64 11 0 1 2 10 = true ∧
    specSuffixSplitAlign.check outOfRangeArena .leaf safeAll 11 12
      { w := 64, n0 := 0, n1 := 1, n2 := 2, n3 := 12, n4 := 10, imm0 := 64 } =
      false :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

end Anneal.Backend.Core.ZerocopyPrefixSuffixSplit

end
