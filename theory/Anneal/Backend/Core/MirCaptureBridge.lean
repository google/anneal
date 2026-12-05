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
public import Init.Data.Int.Basic
public import Init.Data.Nat.Basic
public import Init.Data.Nat.Div.Basic
public import Init.Data.Nat.Bitwise.Basic
public import Init.Data.List.Basic
public import Init.Data.Option.Basic
public import Init.Control.Except
public import Trusted
public import Trusted.MirAst
public import Trusted.MirModel
public import Trusted.MirSemantics
public import Anneal.InitLemmas
public import Anneal.NatBitwise
public import Anneal.PTree
public import Anneal.MirWp
public import Anneal.Backend.Rules
public import Anneal.Backend.CtxFact
public import Anneal.Backend.TreeCert.Data
public import Anneal.Backend.Core.ValOutcome
public import Anneal.Backend.Core.OpTag
public import Anneal.Backend.Core.OpenRulePack
public import Anneal.Backend.Core.FreezeOracle
public import Anneal.Backend.Core.PureLiftBridge

public section

/-!
# Direct MIR-to-Core Lowering & Lockstep Simulation (`MirCaptureBridge`)

Zero-TCB Pass-1 bridge (`0` `trusted/` edits, `0` `Anneal.PureLift` edits,
`0` `._unsafe_rec`, `0` `_sparseCasesOn`, axioms `<= {propext}`) connecting
captured `Trusted.MirAst.Body` functions directly to `Anneal.Backend.Core`
arenas and `PureLiftBridge` / `coreFreezeRuleSpecs` gates without routing
through `PureLift.MirBridge` `hSim`:

1. **`IdxTrie` Non-Interference & Arena Extension (`idxTrieGet_set_other`,
   `evalCoreNodeWithOracle_of_extends`):** Proves `idxToPos16` injectivity on
   `< 65535` and shows appending optimized target nodes at indices `>= nextId`
   preserves every lowered source node's denotation.
2. **Width-Parametric Unsigned Scalar Correspondence (`mirScalarOfNat`,
   `evalBinOp_*_eq_core`, `evalUnOp_not_eq_core`):** Matches all six unsigned
   `IntWidth`s (`.i8`..`.i128`, `.isize`) across `.add`, `.sub`, `.mul`,
   `.bitAnd`, `.bitOr`, `.bitXor`, `.shl`, `.shr`, `.not`, plus `.addUnchecked`
   / `.subUnchecked` / `.mulUnchecked` against `CoreOp.addNuw` / `subNuw` /
   `mulNuw` (exact match when non-poison, `.poison` on overflow).
3. **Direct Computable Lowerer (`lowerMirBodyToCore`):** Lowers straight-line
   single-block `Trusted.MirAst.Body` functions (`.nop`, `.storageLive`,
   `.storageDead`, `.assign` of unprojected locals, `.copy`/`.move`/`.constant`,
   and `.return_`) into `LoweredMirCore` while failing closed on unsupported
   constructs.
4. **General Lockstep Simulation & Gate Composition
   (`lowerMirBodyToCore_returns`, `mir_capture_eq_gate`,
   `mir_capture_refines_gate`):** Proves real `Trusted.MirSemantics.evalStep`
   execution (`Anneal.MirWp.Returns`) yields the exact value certified by
   `PureLiftBridge` + `coreFreezeRuleSpecs` (both `.eqExact` and `.refines`).
-/

namespace Anneal.Backend.Core

open Trusted.MirAst Trusted.MirSemantics Anneal.InitLemmas Anneal.NatBitwise
open Anneal.PTree Anneal.MirWp Anneal.Backend

/-! ## 1. `IdxTrie` Non-Interference & Arena Extension Frame Lemma -/

private theorem rawTreeGetFuel_set_other {α : Type} :
    ∀ (fuel : Nat) (t : IdxTrie α) (pIns pQ : Pos) (val : α),
      pIns ≠ pQ →
      rawTreeGetFuel fuel (rawTreeSetFuel fuel t pIns val) pQ =
        rawTreeGetFuel fuel t pQ
  | 0, _, _, _, _, _ => rfl
  | f + 1, .leaf, .xH, .xH, _, hNe => absurd rfl hNe
  | f + 1, .leaf, .xH, .xO q', _, _ => rawTreeGetFuel_leaf f q'
  | f + 1, .leaf, .xH, .xI q', _, _ => rawTreeGetFuel_leaf f q'
  | f + 1, .leaf, .xO _, .xH, _, _ => rfl
  | f + 1, .leaf, .xO p', .xO q', val, hNe => by
    have hNe' : p' ≠ q' := fun h => hNe (congrArg Pos.xO h)
    exact (rawTreeGetFuel_set_other f .leaf p' q' val hNe').trans
      (rawTreeGetFuel_leaf f q')
  | f + 1, .leaf, .xO _, .xI q', _, _ => rawTreeGetFuel_leaf f q'
  | f + 1, .leaf, .xI _, .xH, _, _ => rfl
  | f + 1, .leaf, .xI _, .xO q', _, _ => rawTreeGetFuel_leaf f q'
  | f + 1, .leaf, .xI p', .xI q', val, hNe => by
    have hNe' : p' ≠ q' := fun h => hNe (congrArg Pos.xI h)
    exact (rawTreeGetFuel_set_other f .leaf p' q' val hNe').trans
      (rawTreeGetFuel_leaf f q')
  | f + 1, .node _ _ _, .xH, .xH, _, hNe => absurd rfl hNe
  | f + 1, .node _ _ _, .xH, .xO _, _, _ => rfl
  | f + 1, .node _ _ _, .xH, .xI _, _, _ => rfl
  | f + 1, .node _ _ _, .xO _, .xH, _, _ => rfl
  | f + 1, .node l _ _, .xO p', .xO q', val, hNe =>
    rawTreeGetFuel_set_other f l p' q' val (fun h => hNe (congrArg Pos.xO h))
  | f + 1, .node _ _ _, .xO _, .xI _, _, _ => rfl
  | f + 1, .node _ _ _, .xI _, .xH, _, _ => rfl
  | f + 1, .node _ _ _, .xI _, .xO _, _, _ => rfl
  | f + 1, .node _ _ r, .xI p', .xI q', val, hNe =>
    rawTreeGetFuel_set_other f r p' q' val (fun h => hNe (congrArg Pos.xI h))

/-- `idxToPos16` is injective on all keys `< 65535`. -/
theorem idxToPos16_inj {a b : Nat} (ha : a < 65535) (hb : b < 65535)
    (hEq : idxToPos16 a = idxToPos16 b) : a = b := by
  have hPow : ptreePow2 16 = 65536 := by decide
  have haLt : a + 1 < ptreePow2 16 := by rw [hPow]; exact Nat.succ_lt_succ ha
  have hbLt : b + 1 < ptreePow2 16 := by rw [hPow]; exact Nat.succ_lt_succ hb
  dsimp only [idxToPos16] at hEq
  rw [natToPosAt_eq_natToPos haLt, natToPosAt_eq_natToPos hbLt] at hEq
  have hPos := congrArg posToNat hEq
  rw [posToNat_natToPos a, posToNat_natToPos b] at hPos
  exact Nat.succ.inj hPos

/-- Non-interference of `idxTrieSet` on distinct keys `< 65535`. -/
theorem idxTrieGet_set_other {α : Type} (t : IdxTrie α) {a b : Nat}
    (ha : a < 65535) (hb : b < 65535) (hNe : a ≠ b) (v : α) :
    idxTrieGet (idxTrieSet t a v) b = idxTrieGet t b :=
  rawTreeGetFuel_set_other 17 t (idxToPos16 a) (idxToPos16 b) v
    (fun h => hNe (idxToPos16_inj ha hb h))

/-- `fullArena` agrees with `baseArena` on every node ID `< n`. -/
@[expose] def ArenaExtends (n : Nat) (baseArena fullArena : IdxTrie CoreNode) :
    Prop :=
  ∀ k, k < n → idxTrieGet fullArena k = idxTrieGet baseArena k

theorem arenaExtends_refl (n : Nat) (a : IdxTrie CoreNode) :
    ArenaExtends n a a :=
  fun _ _ => rfl

theorem arenaExtends_trans {n1 n2 : Nat} {a1 a2 a3 : IdxTrie CoreNode}
    (hLe : n1 ≤ n2) (h12 : ArenaExtends n1 a1 a2) (h23 : ArenaExtends n2 a2 a3) :
    ArenaExtends n1 a1 a3 :=
  fun k hk => (h23 k (Nat.lt_of_lt_of_le hk hLe)).trans (h12 k hk)

theorem arenaExtends_set_at {n : Nat} (a : IdxTrie CoreNode) (nd : CoreNode)
    (hn : n < 65535) :
    ArenaExtends n a (idxTrieSet a n nd) := by
  intro k hk
  exact idxTrieGet_set_other a hn (Nat.lt_trans hk hn)
    (fun hEq => Nat.ne_of_lt hk hEq.symm) nd

/-- Append extra candidate/target nodes starting at `startId` via `List.foldl`
(`0` `._unsafe_rec`). -/
@[expose] def appendCoreNodes (startId : Nat) (base : IdxTrie CoreNode)
    (extra : List CoreNode) : IdxTrie CoreNode :=
  (List.foldl
    (fun (st : Nat × IdxTrie CoreNode) nd =>
      (st.1 + 1, idxTrieSet st.2 st.1 nd))
    (startId, base) extra).2

private theorem appendCoreNodes_extends_aux :
    ∀ (extra : List CoreNode) (startId : Nat) (base : IdxTrie CoreNode),
      startId + extra.length ≤ 65535 →
      ArenaExtends startId base (appendCoreNodes startId base extra)
  | [], _, _, _ => arenaExtends_refl _ _
  | nd :: rest, startId, base, hBound => by
    have hLt : startId < 65535 := by
      have h1 : startId + 1 ≤ startId + (rest.length + 1) :=
        Nat.add_le_add_left (Nat.succ_le_succ (Nat.zero_le rest.length)) startId
      exact Nat.lt_of_le_of_lt (Nat.le_refl startId)
        (Nat.lt_of_lt_of_le (Nat.lt_succ_self startId) (Nat.le_trans h1 hBound))
    have hRestBound : (startId + 1) + rest.length ≤ 65535 := by
      have hEq : (startId + 1) + rest.length = startId + (rest.length + 1) := by
        rw [Nat.add_assoc, Nat.add_comm 1 rest.length]
      rw [hEq]
      exact hBound
    have h1 := arenaExtends_set_at base nd hLt
    have h2 := appendCoreNodes_extends_aux rest (startId + 1)
      (idxTrieSet base startId nd) hRestBound
    exact arenaExtends_trans (Nat.le_succ startId) h1 h2

/-- **Arena Extension Frame Lemma:** Appending nodes at indices `>= n` never
changes `evalCoreNodeWithOracle` for any node ID `< n`. -/
theorem evalCoreNodeWithOracle_of_extends (env envFrz : Nat → Nat)
    {n : Nat} {a1 a2 : IdxTrie CoreNode}
    (hExt : ArenaExtends n a1 a2) {nid : Nat} (hNid : nid < n) :
    evalCoreNodeWithOracle env envFrz a2 nid =
      evalCoreNodeWithOracle env envFrz a1 nid :=
  evalCoreNodeWithOracle_prefix_eq env envFrz a2 a1 hExt hNid

/-- Evaluate a single node `nid` in `arena` when `idxTrieGet arena nid = some d`
and `d.args = []`. -/
theorem evalCoreNodeWithOracle_arity0 (env envFrz : Nat → Nat)
    (arena : IdxTrie CoreNode) (nid : Nat) (op : CoreOp)
    (hGet : idxTrieGet arena nid = some { op := op, args := [] }) :
    evalCoreNodeWithOracle env envFrz arena nid =
      evalCoreOpWithOracle env envFrz op [] := by
  dsimp only [evalCoreNodeWithOracle, evalCoreNode]
  rw [evalCoreNodeFuel_step]
  dsimp only [resolveFreezeArena]
  rw [idxTrieGet_map17, hGet]
  rfl

/-- Evaluate a unary node `nid` in `arena` with child `a0 < nid`. -/
theorem evalCoreNodeWithOracle_arity1 (env envFrz : Nat → Nat)
    (arena : IdxTrie CoreNode) (nid a0 : Nat) (op : CoreOp)
    (hGet : idxTrieGet arena nid = some { op := op, args := [a0] })
    (ha0 : a0 < nid) :
    evalCoreNodeWithOracle env envFrz arena nid =
      evalCoreOpWithOracle env envFrz op
        [evalCoreNodeWithOracle env envFrz arena a0] := by
  dsimp only [evalCoreNodeWithOracle, evalCoreNode]
  rw [evalCoreNodeFuel_step]
  have hG :
      idxTrieGet (resolveFreezeArena envFrz arena) nid =
        some (resolveFreezeNode envFrz { op := op, args := [a0] }) := by
    dsimp only [resolveFreezeArena]
    rw [idxTrieGet_map17, hGet]
  rw [hG]
  dsimp only [resolveFreezeNode]
  have hBlt : Nat.blt a0 nid = true := (nat_blt_iff a0 nid).2 ha0
  rw [hBlt]
  dsimp only
  rw [evalCoreNodeFuel_irrel env (resolveFreezeArena envFrz arena) nid (a0 + 1)
        a0 ha0 (Nat.lt_succ_self a0)]
  rfl

/-- Evaluate a binary node `nid` in `arena` with children `a0, a1 < nid`. -/
theorem evalCoreNodeWithOracle_arity2 (env envFrz : Nat → Nat)
    (arena : IdxTrie CoreNode) (nid a0 a1 : Nat) (op : CoreOp)
    (hGet : idxTrieGet arena nid = some { op := op, args := [a0, a1] })
    (ha0 : a0 < nid) (ha1 : a1 < nid) :
    evalCoreNodeWithOracle env envFrz arena nid =
      evalCoreOpWithOracle env envFrz op
        [evalCoreNodeWithOracle env envFrz arena a0,
         evalCoreNodeWithOracle env envFrz arena a1] := by
  dsimp only [evalCoreNodeWithOracle, evalCoreNode]
  rw [evalCoreNodeFuel_step]
  have hG :
      idxTrieGet (resolveFreezeArena envFrz arena) nid =
        some (resolveFreezeNode envFrz { op := op, args := [a0, a1] }) := by
    dsimp only [resolveFreezeArena]
    rw [idxTrieGet_map17, hGet]
  rw [hG]
  dsimp only [resolveFreezeNode]
  have hB0 : Nat.blt a0 nid = true := (nat_blt_iff a0 nid).2 ha0
  have hB1 : Nat.blt a1 nid = true := (nat_blt_iff a1 nid).2 ha1
  rw [hB0, hB1]
  rw [evalCoreNodeFuel_irrel env (resolveFreezeArena envFrz arena) nid (a0 + 1)
        a0 ha0 (Nat.lt_succ_self a0),
      evalCoreNodeFuel_irrel env (resolveFreezeArena envFrz arena) nid (a1 + 1)
        a1 ha1 (Nat.lt_succ_self a1)]
  rfl

/-! ## 2. Width-Parametric Unsigned MIR Scalar <-> `CoreOp` Correspondence -/

/-- Computable bitwidth of `IntWidth` (zero wildcards, `0` `_sparseCasesOn`).
-/
@[expose] def widthBits : IntWidth → Nat
  | .i8 => 8
  | .i16 => 16
  | .i32 => 32
  | .i64 => 64
  | .i128 => 128
  | .isize => 64

theorem widthBits_eq (w : IntWidth) : widthBits w = w.bitWidth := by
  cases w <;> rfl

theorem intWidthModulus_eq_pow2W (w : IntWidth) :
    intWidthModulus w = pow2W (widthBits w) := by
  cases w <;> rfl

theorem widthBits_ne_zero (w : IntWidth) :
    Nat.beq (widthBits w) 0 = false := by
  cases w <;> rfl

private theorem intWidth_pow2W_le_128 (w : IntWidth) :
    pow2W (widthBits w) ≤ Nat.pow 2 128 := by
  rw [← intWidthModulus_eq_pow2W]
  cases w <;> decide

/-- Embed a `Nat` (reduced modulo `2^(widthBits w)`) as an unsigned
`Trusted.MirSemantics.Val` scalar at width `w`. -/
@[expose] def mirScalarOfNat (w : IntWidth) (n : Nat) : Val :=
  .scalar ⟨w, false, BitVec.ofNat 128 (wordW (widthBits w) n)⟩

theorem mirScalarOfNat_wordW (w : IntWidth) (n : Nat) :
    mirScalarOfNat w (wordW (widthBits w) n) = mirScalarOfNat w n := by
  dsimp only [mirScalarOfNat]
  rw [wordW_idem]

theorem mirScalarOfNat_bits_toNat (w : IntWidth) (n : Nat) :
    (BitVec.ofNat 128 (wordW (widthBits w) n)).toNat = wordW (widthBits w) n := by
  have hLt : wordW (widthBits w) n < Nat.pow 2 128 :=
    Nat.lt_of_lt_of_le (wordW_lt (widthBits w) n) (intWidth_pow2W_le_128 w)
  change Nat.mod (wordW (widthBits w) n) (Nat.pow 2 128) = wordW (widthBits w) n
  exact nat_mod_eq_of_lt hLt

theorem mirScalarOfNat_bits_lt (w : IntWidth) (n : Nat) :
    (BitVec.ofNat 128 (wordW (widthBits w) n)).toNat < intWidthModulus w := by
  rw [mirScalarOfNat_bits_toNat, intWidthModulus_eq_pow2W]
  exact wordW_lt (widthBits w) n

theorem mirScalarOfNat_checkVal (w : IntWidth) (n : Nat) :
    checkVal (mirScalarOfNat w n) (.int w false) = true := by
  have hWf : ScalarVal.wf ⟨w, false, BitVec.ofNat 128 (wordW (widthBits w) n)⟩ = true := by
    dsimp only [ScalarVal.wf]
    rw [truncateBits_of_toNat_lt (mirScalarOfNat_bits_lt w n), beq_self_eq_true]
  dsimp only [checkVal, mirScalarOfNat, Val.ty?]
  rw [ite_bool_true hWf]
  dsimp only [MirTy.beq]
  cases w <;> rfl

private theorem mir_subWrap_arith (M a b : Nat) (hb : b < M) :
    a + (M - b) = M + a - b := by
  have hLe : b ≤ M := Nat.le_of_lt hb
  rw [Nat.add_comm M a, Nat.add_sub_assoc hLe]

/-- Wrapping `.add` in `Trusted.MirSemantics.evalBinOp` matches
`CoreOp.addWrap (widthBits w)`. -/
theorem evalBinOp_add_eq_core (w : IntWidth) (a b : Nat) :
    evalBinOp .add (mirScalarOfNat w a) (mirScalarOfNat w b) =
      .ok (mirScalarOfNat w (wordW (widthBits w) (wordW (widthBits w) a + wordW (widthBits w) b))) := by
  dsimp only [mirScalarOfNat]
  rw [evalBinOp_add_unsigned_eq w (mirScalarOfNat_bits_lt w a)
        (mirScalarOfNat_bits_lt w b),
      mirScalarOfNat_bits_toNat, mirScalarOfNat_bits_toNat,
      intWidthModulus_eq_pow2W]
  change Except.ok (Val.scalar ⟨w, false,
    BitVec.ofNat 128 (wordW (widthBits w) (wordW (widthBits w) a + wordW (widthBits w) b))⟩) = _
  rw [wordW_idem]

/-- Wrapping `.sub` in `Trusted.MirSemantics.evalBinOp` matches
`CoreOp.subWrap (widthBits w)`. -/
theorem evalBinOp_sub_eq_core (w : IntWidth) (a b : Nat) :
    evalBinOp .sub (mirScalarOfNat w a) (mirScalarOfNat w b) =
      .ok (mirScalarOfNat w
        (wordW (widthBits w) (pow2W (widthBits w) + wordW (widthBits w) a - wordW (widthBits w) b))) := by
  dsimp only [mirScalarOfNat]
  rw [evalBinOp_sub_unsigned_eq w (mirScalarOfNat_bits_lt w a)
        (mirScalarOfNat_bits_lt w b),
      mirScalarOfNat_bits_toNat, mirScalarOfNat_bits_toNat,
      intWidthModulus_eq_pow2W,
      mir_subWrap_arith (pow2W (widthBits w)) (wordW (widthBits w) a)
        (wordW (widthBits w) b) (wordW_lt (widthBits w) b)]
  change Except.ok (Val.scalar ⟨w, false,
    BitVec.ofNat 128 (wordW (widthBits w)
      (pow2W (widthBits w) + wordW (widthBits w) a - wordW (widthBits w) b))⟩) = _
  rw [wordW_idem]

/-- Wrapping `.mul` in `Trusted.MirSemantics.evalBinOp` matches
`CoreOp.mulWrap (widthBits w)`. -/
theorem evalBinOp_mul_eq_core (w : IntWidth) (a b : Nat) :
    evalBinOp .mul (mirScalarOfNat w a) (mirScalarOfNat w b) =
      .ok (mirScalarOfNat w (wordW (widthBits w) (wordW (widthBits w) a * wordW (widthBits w) b))) := by
  dsimp only [mirScalarOfNat]
  rw [evalBinOp_mul_unsigned_eq w (mirScalarOfNat_bits_lt w a)
        (mirScalarOfNat_bits_lt w b),
      mirScalarOfNat_bits_toNat, mirScalarOfNat_bits_toNat,
      intWidthModulus_eq_pow2W]
  change Except.ok (Val.scalar ⟨w, false,
    BitVec.ofNat 128 (wordW (widthBits w) (wordW (widthBits w) a * wordW (widthBits w) b))⟩) = _
  rw [wordW_idem]

/-- Bitwise `.bitAnd` in `Trusted.MirSemantics.evalBinOp` matches
`CoreOp.land (widthBits w)`. -/
theorem evalBinOp_bitAnd_eq_core (w : IntWidth) (a b : Nat) :
    evalBinOp .bitAnd (mirScalarOfNat w a) (mirScalarOfNat w b) =
      .ok (mirScalarOfNat w (Nat.land (wordW (widthBits w) a) (wordW (widthBits w) b))) := by
  dsimp only [mirScalarOfNat]
  rw [evalBinOp_bitAnd_eq w false _ _ (mirScalarOfNat_bits_lt w a)
        (mirScalarOfNat_bits_lt w b),
      mirScalarOfNat_bits_toNat, mirScalarOfNat_bits_toNat]
  have hLt : Nat.land (wordW (widthBits w) a) (wordW (widthBits w) b) < pow2W (widthBits w) :=
    Nat.lt_of_le_of_lt (Anneal.NatBitwise.land_le_left _ _) (wordW_lt (widthBits w) a)
  have hLt128 : Nat.land (wordW (widthBits w) a) (wordW (widthBits w) b) < Nat.pow 2 128 :=
    Nat.lt_of_lt_of_le hLt (intWidth_pow2W_le_128 w)
  have hBvLt :
      (BitVec.ofNat 128 (Nat.land (wordW (widthBits w) a) (wordW (widthBits w) b))).toNat <
        intWidthModulus w := by
    change Nat.mod _ (Nat.pow 2 128) < intWidthModulus w
    rw [nat_mod_eq_of_lt hLt128, intWidthModulus_eq_pow2W]
    exact hLt
  rw [truncateBits_of_toNat_lt hBvLt, wordW_of_lt hLt]

/-- Bitwise `.bitOr` in `Trusted.MirSemantics.evalBinOp` matches
`CoreOp.lor (widthBits w)`. -/
theorem evalBinOp_bitOr_eq_core (w : IntWidth) (a b : Nat) :
    evalBinOp .bitOr (mirScalarOfNat w a) (mirScalarOfNat w b) =
      .ok (mirScalarOfNat w (Nat.lor (wordW (widthBits w) a) (wordW (widthBits w) b))) := by
  dsimp only [mirScalarOfNat]
  rw [evalBinOp_bitOr_eq w false _ _ (mirScalarOfNat_bits_lt w a)
        (mirScalarOfNat_bits_lt w b),
      mirScalarOfNat_bits_toNat, mirScalarOfNat_bits_toNat]
  have hLt : Nat.lor (wordW (widthBits w) a) (wordW (widthBits w) b) < pow2W (widthBits w) :=
    Anneal.NatBitwise.lor_lt_two_pow (wordW_lt (widthBits w) a) (wordW_lt (widthBits w) b)
  have hLt128 : Nat.lor (wordW (widthBits w) a) (wordW (widthBits w) b) < Nat.pow 2 128 :=
    Nat.lt_of_lt_of_le hLt (intWidth_pow2W_le_128 w)
  have hBvLt :
      (BitVec.ofNat 128 (Nat.lor (wordW (widthBits w) a) (wordW (widthBits w) b))).toNat <
        intWidthModulus w := by
    change Nat.mod _ (Nat.pow 2 128) < intWidthModulus w
    rw [nat_mod_eq_of_lt hLt128, intWidthModulus_eq_pow2W]
    exact hLt
  rw [truncateBits_of_toNat_lt hBvLt, wordW_of_lt hLt]

/-- Bitwise `.bitXor` in `Trusted.MirSemantics.evalBinOp` matches
`CoreOp.lxor (widthBits w)`. -/
theorem evalBinOp_bitXor_eq_core (w : IntWidth) (a b : Nat) :
    evalBinOp .bitXor (mirScalarOfNat w a) (mirScalarOfNat w b) =
      .ok (mirScalarOfNat w (Nat.xor (wordW (widthBits w) a) (wordW (widthBits w) b))) := by
  dsimp only [mirScalarOfNat]
  rw [evalBinOp_bitXor_eq w false _ _ (mirScalarOfNat_bits_lt w a)
        (mirScalarOfNat_bits_lt w b),
      mirScalarOfNat_bits_toNat, mirScalarOfNat_bits_toNat]
  have hLt : Nat.xor (wordW (widthBits w) a) (wordW (widthBits w) b) < pow2W (widthBits w) :=
    Anneal.NatBitwise.xor_lt_two_pow (wordW_lt (widthBits w) a) (wordW_lt (widthBits w) b)
  have hLt128 : Nat.xor (wordW (widthBits w) a) (wordW (widthBits w) b) < Nat.pow 2 128 :=
    Nat.lt_of_lt_of_le hLt (intWidth_pow2W_le_128 w)
  have hBvLt :
      (BitVec.ofNat 128 (Nat.xor (wordW (widthBits w) a) (wordW (widthBits w) b))).toNat <
        intWidthModulus w := by
    change Nat.mod _ (Nat.pow 2 128) < intWidthModulus w
    rw [nat_mod_eq_of_lt hLt128, intWidthModulus_eq_pow2W]
    exact hLt
  rw [truncateBits_of_toNat_lt hBvLt, wordW_of_lt hLt]

/-- Wrapping `.shl` in `Trusted.MirSemantics.evalBinOp` matches
`CoreOp.shl (widthBits w)`. -/
theorem evalBinOp_shl_eq_core (w : IntWidth) (a b : Nat) :
    evalBinOp .shl (mirScalarOfNat w a) (mirScalarOfNat w b) =
      .ok (mirScalarOfNat w
        (wordW (widthBits w)
          (Nat.shiftLeft (wordW (widthBits w) a)
            (Nat.mod (wordW (widthBits w) b) (widthBits w))))) := by
  dsimp only [mirScalarOfNat]
  rw [evalBinOp_shl_unsigned_eq w w (mirScalarOfNat_bits_lt w a)
        (mirScalarOfNat_bits_lt w b),
      mirScalarOfNat_bits_toNat, mirScalarOfNat_bits_toNat,
      intWidthModulus_eq_pow2W, ← widthBits_eq w]
  change Except.ok (Val.scalar ⟨w, false, BitVec.ofNat 128 (wordW (widthBits w) _)⟩) = _
  rw [wordW_idem]

/-- Unsigned `.shr` in `Trusted.MirSemantics.evalBinOp` matches
`CoreOp.lshr (widthBits w)`. -/
theorem evalBinOp_shr_eq_core (w : IntWidth) (a b : Nat) :
    evalBinOp .shr (mirScalarOfNat w a) (mirScalarOfNat w b) =
      .ok (mirScalarOfNat w
        (Nat.shiftRight (wordW (widthBits w) a)
          (Nat.mod (wordW (widthBits w) b) (widthBits w)))) := by
  dsimp only [mirScalarOfNat]
  rw [evalBinOp_shr_unsigned_eq w w (mirScalarOfNat_bits_lt w a)
        (mirScalarOfNat_bits_lt w b),
      mirScalarOfNat_bits_toNat, mirScalarOfNat_bits_toNat, ← widthBits_eq w]
  have hLt :
      Nat.shiftRight (wordW (widthBits w) a)
        (Nat.mod (wordW (widthBits w) b) (widthBits w)) < pow2W (widthBits w) :=
    nat_shiftRight_lt (wordW_lt (widthBits w) a)
  rw [wordW_of_lt hLt]

/-- Width-parametric unary `.not` in `Trusted.MirSemantics.evalUnOp` matches
`CoreOp.bitNot (widthBits w)` (`maskW (widthBits w) - wordW (widthBits w) a`).
-/
theorem evalUnOp_not_eq_core (w : IntWidth) (a : Nat) :
    evalUnOp .not (mirScalarOfNat w a) =
      .ok (mirScalarOfNat w (maskW (widthBits w) - wordW (widthBits w) a)) := by
  dsimp only [evalUnOp, mirScalarOfNat]
  rw [decodeScalar_unsigned_of_lt (mirScalarOfNat_bits_lt w a),
      mirScalarOfNat_bits_toNat]
  dsimp only [intNot, truncateScalar]
  apply congrArg Except.ok
  apply congrArg (fun bv => Val.scalar ⟨w, false, bv⟩)
  apply bitVec_eq_of_toNat_eq
  rw [truncateBits_bvOfInt_negSucc_toNat, intWidthModulus_eq_pow2W,
      nat_mod_eq_of_lt (wordW_lt (widthBits w) a)]
  have hSub :
      pow2W (widthBits w) - (wordW (widthBits w) a + 1) =
        maskW (widthBits w) - wordW (widthBits w) a := by
    dsimp only [maskW]
    rw [Nat.sub_sub, Nat.add_comm 1 (wordW (widthBits w) a)]
  rw [hSub]
  have hLt : maskW (widthBits w) - wordW (widthBits w) a < pow2W (widthBits w) :=
    Nat.lt_of_le_of_lt (Nat.sub_le _ _) (maskW_lt (widthBits w))
  rw [wordW_of_lt hLt]
  have h128 : maskW (widthBits w) - wordW (widthBits w) a < Nat.pow 2 128 :=
    Nat.lt_of_lt_of_le hLt (intWidth_pow2W_le_128 w)
  change _ = Nat.mod _ (Nat.pow 2 128)
  rw [nat_mod_eq_of_lt h128]

/-- Unchecked `.addUnchecked`: when `CoreOp.addNuw` returns `.ok v`,
`evalBinOp .addUnchecked` succeeds with the exact same `mirScalarOfNat w v`. -/
theorem evalBinOp_addUnchecked_of_core_ok (w : IntWidth) (env envFrz : Nat → Nat)
    (a b v : Nat)
    (hCore : evalCoreOpWithOracle env envFrz (CoreOp.addNuw (widthBits w))
               [.ok a, .ok b] = .ok v) :
    evalBinOp .addUnchecked (mirScalarOfNat w a) (mirScalarOfNat w b) =
      .ok (mirScalarOfNat w v) := by
  dsimp only [evalCoreOpWithOracle, resolveFreezeOp, CoreOp.addNuw, evalCoreOp,
    withArg2, evalBinaryW, ValOutcome.seq2, ValOutcome.bind, evalArithAtomW] at hCore
  cases hLt : Nat.blt (wordW (widthBits w) a + wordW (widthBits w) b) (pow2W (widthBits w)) with
  | false => rw [hLt] at hCore; nomatch hCore
  | true =>
    rw [hLt] at hCore
    injection hCore with hV
    have hSumLt : wordW (widthBits w) a + wordW (widthBits w) b < intWidthModulus w := by
      rw [intWidthModulus_eq_pow2W]
      exact (nat_blt_iff _ _).1 hLt
    dsimp only [mirScalarOfNat]
    have hB := evalBinOp_addUnchecked_unsigned_of_lt w
      (mirScalarOfNat_bits_lt w a) (mirScalarOfNat_bits_lt w b)
      (by rw [mirScalarOfNat_bits_toNat, mirScalarOfNat_bits_toNat]; exact hSumLt)
    rw [mirScalarOfNat_bits_toNat, mirScalarOfNat_bits_toNat] at hB
    rw [hB, ← hV, wordW_of_lt ((nat_blt_iff _ _).1 hLt)]

/-- Unchecked `.subUnchecked`: when `CoreOp.subNuw` returns `.ok v`,
`evalBinOp .subUnchecked` succeeds with the exact same `mirScalarOfNat w v`. -/
theorem evalBinOp_subUnchecked_of_core_ok (w : IntWidth) (env envFrz : Nat → Nat)
    (a b v : Nat)
    (hCore : evalCoreOpWithOracle env envFrz (CoreOp.subNuw (widthBits w))
               [.ok a, .ok b] = .ok v) :
    evalBinOp .subUnchecked (mirScalarOfNat w a) (mirScalarOfNat w b) =
      .ok (mirScalarOfNat w v) := by
  dsimp only [evalCoreOpWithOracle, resolveFreezeOp, CoreOp.subNuw, evalCoreOp,
    withArg2, evalBinaryW, ValOutcome.seq2, ValOutcome.bind, evalArithAtomW] at hCore
  cases hLe : Nat.ble (wordW (widthBits w) b) (wordW (widthBits w) a) with
  | false => rw [hLe] at hCore; nomatch hCore
  | true =>
    rw [hLe] at hCore
    injection hCore with hV
    have hSubLe : wordW (widthBits w) b ≤ wordW (widthBits w) a :=
      (nat_ble_iff _ _).1 hLe
    dsimp only [mirScalarOfNat]
    have hB := evalBinOp_subUnchecked_unsigned_of_le w
      (mirScalarOfNat_bits_lt w a) (mirScalarOfNat_bits_lt w b)
      (by rw [mirScalarOfNat_bits_toNat, mirScalarOfNat_bits_toNat]; exact hSubLe)
    rw [mirScalarOfNat_bits_toNat, mirScalarOfNat_bits_toNat] at hB
    have hDiffLt : wordW (widthBits w) a - wordW (widthBits w) b < pow2W (widthBits w) :=
      Nat.lt_of_le_of_lt (Nat.sub_le _ _) (wordW_lt (widthBits w) a)
    rw [hB, ← hV, wordW_of_lt hDiffLt]

/-- Unchecked `.mulUnchecked`: when `CoreOp.mulNuw` returns `.ok v`,
`evalBinOp .mulUnchecked` succeeds with the exact same `mirScalarOfNat w v`. -/
theorem evalBinOp_mulUnchecked_of_core_ok (w : IntWidth) (env envFrz : Nat → Nat)
    (a b v : Nat)
    (hCore : evalCoreOpWithOracle env envFrz (CoreOp.mulNuw (widthBits w))
               [.ok a, .ok b] = .ok v) :
    evalBinOp .mulUnchecked (mirScalarOfNat w a) (mirScalarOfNat w b) =
      .ok (mirScalarOfNat w v) := by
  dsimp only [evalCoreOpWithOracle, resolveFreezeOp, CoreOp.mulNuw, evalCoreOp,
    withArg2, evalBinaryW, ValOutcome.seq2, ValOutcome.bind, evalArithAtomW] at hCore
  cases hLt : Nat.blt (wordW (widthBits w) a * wordW (widthBits w) b) (pow2W (widthBits w)) with
  | false => rw [hLt] at hCore; nomatch hCore
  | true =>
    rw [hLt] at hCore
    injection hCore with hV
    have hProdLt : wordW (widthBits w) a * wordW (widthBits w) b < intWidthModulus w := by
      rw [intWidthModulus_eq_pow2W]
      exact (nat_blt_iff _ _).1 hLt
    dsimp only [mirScalarOfNat]
    have hB := evalBinOp_mulUnchecked_unsigned_of_lt w
      (mirScalarOfNat_bits_lt w a) (mirScalarOfNat_bits_lt w b)
      (by rw [mirScalarOfNat_bits_toNat, mirScalarOfNat_bits_toNat]; exact hProdLt)
    rw [mirScalarOfNat_bits_toNat, mirScalarOfNat_bits_toNat] at hB
    rw [hB, ← hV, wordW_of_lt ((nat_blt_iff _ _).1 hLt)]

/-- Unified lowering map from supported MIR `BinOp`s to width-parameterized
`CoreOp`s (zero wildcards, `0` `_sparseCasesOn`). -/
@[expose] def lowerMirBinOp (w : Nat) : BinOp → Option CoreOp
  | .add => some (CoreOp.addWrap w)
  | .addUnchecked => some (CoreOp.addNuw w)
  | .addWithOverflow => none
  | .sub => some (CoreOp.subWrap w)
  | .subUnchecked => some (CoreOp.subNuw w)
  | .subWithOverflow => none
  | .mul => some (CoreOp.mulWrap w)
  | .mulUnchecked => some (CoreOp.mulNuw w)
  | .mulWithOverflow => none
  | .div => none
  | .rem => none
  | .bitXor => some (CoreOp.lxor w)
  | .bitAnd => some (CoreOp.land w)
  | .bitOr => some (CoreOp.lor w)
  | .shl => some (CoreOp.shl w)
  | .shlUnchecked => none
  | .shr => some (CoreOp.lshr w)
  | .shrUnchecked => none
  | .eq => none
  | .lt => none
  | .le => none
  | .ne => none
  | .ge => none
  | .gt => none
  | .cmp => none
  | .offset => none

/-- Unified lowering map from supported MIR `UnOp`s to `CoreOp` (zero
wildcards). -/
@[expose] def lowerMirUnOp (w : Nat) : UnOp → Option CoreOp
  | .not => some (CoreOp.bitNot w)
  | .neg => none
  | .ptrMetadata => none

/-- Unified operator correspondence for every `BinOp` admitted by
`lowerMirBinOp`. -/
theorem evalBinOp_of_lowerMirBinOp (w : IntWidth) (env envFrz : Nat → Nat)
    (bop : BinOp) (cop : CoreOp) (a b v : Nat)
    (hLower : lowerMirBinOp (widthBits w) bop = some cop)
    (hCore : evalCoreOpWithOracle env envFrz cop [.ok a, .ok b] = .ok v) :
    evalBinOp bop (mirScalarOfNat w a) (mirScalarOfNat w b) =
      .ok (mirScalarOfNat w v) := by
  cases bop with
  | add =>
    injection hLower with hC; rw [← hC] at hCore
    dsimp only [evalCoreOpWithOracle, resolveFreezeOp, CoreOp.addWrap, evalCoreOp,
      withArg2, evalBinaryW, ValOutcome.seq2, ValOutcome.bind, evalArithAtomW] at hCore
    injection hCore with hV; rw [← hV]
    exact evalBinOp_add_eq_core w a b
  | addUnchecked =>
    injection hLower with hC; rw [← hC] at hCore
    exact evalBinOp_addUnchecked_of_core_ok w env envFrz a b v hCore
  | addWithOverflow => nomatch hLower
  | sub =>
    injection hLower with hC; rw [← hC] at hCore
    dsimp only [evalCoreOpWithOracle, resolveFreezeOp, CoreOp.subWrap, evalCoreOp,
      withArg2, evalBinaryW, ValOutcome.seq2, ValOutcome.bind, evalArithAtomW] at hCore
    injection hCore with hV; rw [← hV]
    exact evalBinOp_sub_eq_core w a b
  | subUnchecked =>
    injection hLower with hC; rw [← hC] at hCore
    exact evalBinOp_subUnchecked_of_core_ok w env envFrz a b v hCore
  | subWithOverflow => nomatch hLower
  | mul =>
    injection hLower with hC; rw [← hC] at hCore
    dsimp only [evalCoreOpWithOracle, resolveFreezeOp, CoreOp.mulWrap, evalCoreOp,
      withArg2, evalBinaryW, ValOutcome.seq2, ValOutcome.bind, evalArithAtomW] at hCore
    injection hCore with hV; rw [← hV]
    exact evalBinOp_mul_eq_core w a b
  | mulUnchecked =>
    injection hLower with hC; rw [← hC] at hCore
    exact evalBinOp_mulUnchecked_of_core_ok w env envFrz a b v hCore
  | mulWithOverflow => nomatch hLower
  | div => nomatch hLower
  | rem => nomatch hLower
  | bitXor =>
    injection hLower with hC; rw [← hC] at hCore
    dsimp only [evalCoreOpWithOracle, resolveFreezeOp, CoreOp.lxor, evalCoreOp,
      evalBitOpW, withArg2, evalBinaryW, ValOutcome.seq2, ValOutcome.bind] at hCore
    injection hCore with hV; rw [← hV]
    exact evalBinOp_bitXor_eq_core w a b
  | bitAnd =>
    injection hLower with hC; rw [← hC] at hCore
    dsimp only [evalCoreOpWithOracle, resolveFreezeOp, CoreOp.land, evalCoreOp,
      evalBitOpW, withArg2, evalBinaryW, ValOutcome.seq2, ValOutcome.bind] at hCore
    injection hCore with hV; rw [← hV]
    exact evalBinOp_bitAnd_eq_core w a b
  | bitOr =>
    injection hLower with hC; rw [← hC] at hCore
    dsimp only [evalCoreOpWithOracle, resolveFreezeOp, CoreOp.lor, evalCoreOp,
      evalBitOpW, withArg2, evalBinaryW, ValOutcome.seq2, ValOutcome.bind] at hCore
    injection hCore with hV; rw [← hV]
    exact evalBinOp_bitOr_eq_core w a b
  | shl =>
    injection hLower with hC; rw [← hC] at hCore
    dsimp only [evalCoreOpWithOracle, resolveFreezeOp, CoreOp.shl, evalCoreOp,
      evalBitOpW, withArg2, evalBinaryW, ValOutcome.seq2, ValOutcome.bind] at hCore
    rw [widthBits_ne_zero w] at hCore
    injection hCore with hV; rw [← hV]
    exact evalBinOp_shl_eq_core w a b
  | shlUnchecked => nomatch hLower
  | shr =>
    injection hLower with hC; rw [← hC] at hCore
    dsimp only [evalCoreOpWithOracle, resolveFreezeOp, CoreOp.lshr, evalCoreOp,
      evalBitOpW, withArg2, evalBinaryW, ValOutcome.seq2, ValOutcome.bind] at hCore
    rw [widthBits_ne_zero w] at hCore
    injection hCore with hV; rw [← hV]
    exact evalBinOp_shr_eq_core w a b
  | shrUnchecked => nomatch hLower
  | eq => nomatch hLower
  | lt => nomatch hLower
  | le => nomatch hLower
  | ne => nomatch hLower
  | ge => nomatch hLower
  | gt => nomatch hLower
  | cmp => nomatch hLower
  | offset => nomatch hLower

/-- Unified operator correspondence for every `UnOp` admitted by
`lowerMirUnOp`. -/
theorem evalUnOp_of_lowerMirUnOp (w : IntWidth) (env envFrz : Nat → Nat)
    (uop : UnOp) (cop : CoreOp) (a v : Nat)
    (hLower : lowerMirUnOp (widthBits w) uop = some cop)
    (hCore : evalCoreOpWithOracle env envFrz cop [.ok a] = .ok v) :
    evalUnOp uop (mirScalarOfNat w a) = .ok (mirScalarOfNat w v) := by
  cases uop with
  | not =>
    injection hLower with hC; rw [← hC] at hCore
    dsimp only [evalCoreOpWithOracle, resolveFreezeOp, CoreOp.bitNot, evalCoreOp,
      evalBitOpW, withArg1, evalUnaryW] at hCore
    injection hCore with hV; rw [← hV]
    exact evalUnOp_not_eq_core w a
  | neg => nomatch hLower
  | ptrMetadata => nomatch hLower

/-! ## 3. Direct Computable MIR-to-Core Lowerer -/

/-- Exact 3-state shadow of `Trusted.MirSemantics.LocalSlot` for scalar locals.
-/
inductive MirSlotState where
  | dead
  | uninit
  | init (nid : Nat)

/-- Running state of the direct MIR-to-Core lowerer. -/
structure MirLowerState where
  arena    : IdxTrie CoreNode
  nextId   : Nat
  slotMap  : IdxTrie MirSlotState

/-- Output of lowering a straight-line single-block `Trusted.MirAst.Body`. -/
structure LoweredMirCore where
  width   : Nat
  arena   : IdxTrie CoreNode
  nextId  : Nat
  retNode : Nat

/-- Computable equality check on `IntWidth` (zero wildcards). -/
@[expose] def intWidthEq (a b : IntWidth) : Bool :=
  match a with
  | .i8 => match b with | .i8 => true | .i16 => false | .i32 => false | .i64 => false | .i128 => false | .isize => false
  | .i16 => match b with | .i8 => false | .i16 => true | .i32 => false | .i64 => false | .i128 => false | .isize => false
  | .i32 => match b with | .i8 => false | .i16 => false | .i32 => true | .i64 => false | .i128 => false | .isize => false
  | .i64 => match b with | .i8 => false | .i16 => false | .i32 => false | .i64 => true | .i128 => false | .isize => false
  | .i128 => match b with | .i8 => false | .i16 => false | .i32 => false | .i64 => false | .i128 => true | .isize => false
  | .isize => match b with | .i8 => false | .i16 => false | .i32 => false | .i64 => false | .i128 => false | .isize => true

theorem intWidthEq_eq {a b : IntWidth} (h : intWidthEq a b = true) : a = b := by
  cases a <;> cases b <;> first | rfl | nomatch h

/-- Computable unsigned-integer-type check (`ty = .int w false`, zero
wildcards). -/
@[expose] def isUnsignedIntTy (w : IntWidth) : MirTy → Bool
  | .bool => false
  | .int w' s => intWidthEq w w' && (!s)
  | .unit => false
  | .never => false
  | .char => false
  | .ordering => false
  | .enum _ => false
  | .tuple _ => false
  | .ref _ _ => false
  | .rawPtr _ _ => false
  | .slice _ => false
  | .str => false
  | .array _ _ => false
  | .vec _ => false
  | .box _ => false
  | .rangeTo _ => false
  | .rangeFrom _ => false
  | .range _ => false
  | .option _ => false
  | .struct_ _ _ => false
  | .recAdt _ _ => false
  | .recSelf _ => false
  | .adtEnum _ _ => false
  | .dynTrait _ => false
  | .dynMetadata _ => false
  | .unsupported => false

theorem eq_int_unsigned_of_isUnsignedIntTy {w : IntWidth} {ty : MirTy}
    (h : isUnsignedIntTy w ty = true) : ty = .int w false := by
  cases ty with
  | int w' s =>
    dsimp only [isUnsignedIntTy] at h
    have hw := intWidthEq_eq (bool_and_left h)
    have hs := bool_and_right h
    cases s with
    | false => rw [hw]
    | true => nomatch hs
  | bool => nomatch h
  | unit => nomatch h
  | never => nomatch h
  | char => nomatch h
  | ordering => nomatch h
  | enum _ => nomatch h
  | tuple _ => nomatch h
  | ref _ _ => nomatch h
  | rawPtr _ _ => nomatch h
  | slice _ => nomatch h
  | str => nomatch h
  | array _ _ => nomatch h
  | vec _ => nomatch h
  | box _ => nomatch h
  | rangeTo _ => nomatch h
  | rangeFrom _ => nomatch h
  | range _ => nomatch h
  | option _ => nomatch h
  | struct_ _ _ => nomatch h
  | recAdt _ _ => nomatch h
  | recSelf _ => nomatch h
  | adtEnum _ _ => nomatch h
  | dynTrait _ => nomatch h
  | dynMetadata _ => nomatch h
  | unsupported => nomatch h

/-- Computable `stmtHasStorageMarker` mirror (zero wildcards). -/
@[expose] def mirStmtHasStorageMarker (localId : Nat) : StatementKind → Bool
  | .assign _ _ => false
  | .storageLive id => Nat.beq id localId
  | .storageDead id => Nat.beq id localId
  | .nop => false
  | .placeMention _ => false
  | .unsupported => false

theorem mirStmtHasStorageMarker_eq (localId : Nat) (s : StatementKind) :
    mirStmtHasStorageMarker localId s = stmtHasStorageMarker localId s := by
  cases s with
  | assign _ _ => rfl
  | storageLive _ => rfl
  | storageDead _ => rfl
  | nop => rfl
  | placeMention _ => rfl
  | unsupported => rfl

/-- Computable check for whether `stmts` contains a storage marker for `id`. -/
@[expose] def stmtsHaveStorageMarker (localId : Nat)
    (stmts : List StatementKind) : Bool :=
  List.foldr (fun s acc => mirStmtHasStorageMarker localId s || acc) false stmts

private theorem stmtsHaveStorageMarker_eq (localId : Nat) :
    ∀ (stmts : List StatementKind),
      stmtsHaveStorageMarker localId stmts =
        stmts.any (stmtHasStorageMarker localId)
  | [] => rfl
  | s :: rest => by
    dsimp only [stmtsHaveStorageMarker, List.foldr, List.any]
    rw [mirStmtHasStorageMarker_eq]
    cases stmtHasStorageMarker localId s with
    | true => rfl
    | false => exact stmtsHaveStorageMarker_eq localId rest

/-- Allocate a new `CoreNode` at `st.nextId` (failing closed at `65535`). -/
@[expose] def allocLowerNode (st : MirLowerState) (nd : CoreNode) :
    Option (Nat × MirLowerState) :=
  match Nat.blt st.nextId 65535 with
  | false => none
  | true =>
    some (st.nextId,
      { arena := idxTrieSet st.arena st.nextId nd
      , nextId := st.nextId + 1
      , slotMap := st.slotMap })

/-- Lower one `Operand` in `st`, handling `.copy`, `.move` (deinitializing
the source slot), and `.constant` (allocating `CoreOp.lit`). -/
@[expose] def lowerMirOperand (w : IntWidth) (numLocals : Nat)
    (st : MirLowerState) (opnd : Operand) : Option (Nat × MirLowerState) :=
  match opnd with
  | .copy p =>
    match p.projection with
    | .cons _ _ => none
    | .nil =>
      match Nat.blt p.localId numLocals with
      | false => none
      | true =>
        match idxTrieGet st.slotMap p.localId with
        | none => none
        | some slot =>
          match slot with
          | .dead => none
          | .uninit => none
          | .init nid => some (nid, st)
  | .move p =>
    match p.projection with
    | .cons _ _ => none
    | .nil =>
      match Nat.blt p.localId numLocals with
      | false => none
      | true =>
        match idxTrieGet st.slotMap p.localId with
        | none => none
        | some slot =>
          match slot with
          | .dead => none
          | .uninit => none
          | .init nid =>
            some (nid, { st with slotMap := idxTrieSet st.slotMap p.localId .uninit })
  | .constant c =>
    match isUnsignedIntTy w c.ty with
    | false => none
    | true =>
      match c.lit with
      | .scalar bits =>
        match Nat.blt bits.toNat (pow2W (widthBits w)) with
        | false => none
        | true => allocLowerNode st { op := CoreOp.lit (widthBits w) bits.toNat, args := [] }
      | .zeroSized => none
      | .rodataBytes _ => none
      | .rodataRef _ _ _ _ => none

/-- Lower one `Rvalue` in `st` (`.use`, `.binaryOp`, `.unaryOp`; zero
wildcards). -/
@[expose] def lowerMirRvalue (w : IntWidth) (numLocals : Nat)
    (st : MirLowerState) (rv : Rvalue) : Option (Nat × MirLowerState) :=
  match rv with
  | .use opnd => lowerMirOperand w numLocals st opnd
  | .binaryOp bop lhs rhs =>
    match lowerMirBinOp (widthBits w) bop with
    | none => none
    | some cop =>
      match lowerMirOperand w numLocals st lhs with
      | none => none
      | some (lNid, st1) =>
        match lowerMirOperand w numLocals st1 rhs with
        | none => none
        | some (rNid, st2) =>
          allocLowerNode st2 { op := cop, args := [lNid, rNid] }
  | .unaryOp uop opnd =>
    match lowerMirUnOp (widthBits w) uop with
    | none => none
    | some cop =>
      match lowerMirOperand w numLocals st opnd with
      | none => none
      | some (xNid, st1) =>
        allocLowerNode st1 { op := cop, args := [xNid] }
  | .cast _ _ _ => none
  | .discriminant _ => none
  | .useRetag _ => none
  | .ref _ _ => none
  | .addressOf _ _ => none
  | .fakeAddressOf _ => none
  | .aggregateTuple _ => none
  | .aggregateArray _ _ => none
  | .repeat_ _ _ _ => none
  | .aggregateRangeTo _ _ => none
  | .aggregateRangeFrom _ _ => none
  | .aggregateRange _ _ _ => none
  | .aggregateOption _ _ _ => none
  | .aggregateStruct _ _ => none
  | .aggregateAdtEnum _ _ _ => none
  | .aggregateOrdering _ => none
  | .unsupported => none

/-- Lower one `StatementKind` in `st` (zero wildcards). -/
@[expose] def lowerMirStmt (w : IntWidth) (numLocals : Nat)
    (st : MirLowerState) (stmt : StatementKind) : Option MirLowerState :=
  match stmt with
  | .nop => some st
  | .storageLive id =>
    match Nat.blt id numLocals with
    | false => none
    | true => some { st with slotMap := idxTrieSet st.slotMap id .uninit }
  | .storageDead id =>
    match Nat.beq id 0 with
    | true => none
    | false =>
      match Nat.blt id numLocals with
      | false => none
      | true => some { st with slotMap := idxTrieSet st.slotMap id .dead }
  | .assign dst rv =>
    match dst.projection with
    | .cons _ _ => none
    | .nil =>
      match Nat.blt dst.localId numLocals with
      | false => none
      | true =>
        match lowerMirRvalue w numLocals st rv with
        | none => none
        | some (resNid, st1) =>
          match idxTrieGet st1.slotMap dst.localId with
          | none => none
          | some slot =>
            match slot with
            | .dead => none
            | .uninit =>
              some { st1 with slotMap := idxTrieSet st1.slotMap dst.localId (.init resNid) }
            | .init _ =>
              some { st1 with slotMap := idxTrieSet st1.slotMap dst.localId (.init resNid) }
  | .placeMention _ => none
  | .unsupported => none

/-- Lower a statement list left-to-right via `List.foldl` (`0` `._unsafe_rec`).
-/
@[expose] def lowerMirStmts (w : IntWidth) (numLocals : Nat)
    (st0 : MirLowerState) (stmts : List StatementKind) : Option MirLowerState :=
  List.foldl
    (fun acc stmt =>
      match acc with
      | none => none
      | some st => lowerMirStmt w numLocals st stmt)
    (some st0) stmts

theorem lowerMirStmts_cons (w : IntWidth) (numLocals : Nat)
    (st0 : MirLowerState) (stmt : StatementKind) (rest : List StatementKind) :
    lowerMirStmts w numLocals st0 (stmt :: rest) =
      match lowerMirStmt w numLocals st0 stmt with
      | none => none
      | some st1 => lowerMirStmts w numLocals st1 rest := by
  dsimp only [lowerMirStmts, List.foldl]
  cases lowerMirStmt w numLocals st0 stmt with
  | some _ => rfl
  | none =>
    have hNone :
        ∀ (xs : List StatementKind),
          List.foldl
            (fun acc s =>
              match acc with
              | none => none
              | some st => lowerMirStmt w numLocals st s)
            none xs = none := by
      intro xs
      induction xs with
      | nil => rfl
      | cons _ _ ih => exact ih
    exact hNone rest

/-- Check every local type in `locals` is `.int w false` (`List.foldr`). -/
@[expose] def allLocalsUnsignedInt (w : IntWidth) (locals : List MirTy) : Bool :=
  List.foldr (fun ty acc => isUnsignedIntTy w ty && acc) true locals

/-- Initialize `MirLowerState` matching `Trusted.MirSemantics.initLocalsLoop`
for a single-block body `bb0` (`List.foldl`, `0` `._unsafe_rec`). -/
@[expose] def initMirLowerState (w : IntWidth) (argCount : Nat)
    (stmts : List StatementKind) (locals : List MirTy) :
    Option MirLowerState :=
  (List.foldl
    (fun (acc : Nat × Option MirLowerState) _ty =>
      let idx := acc.1
      match acc.2 with
      | none => (idx + 1, none)
      | some st =>
        if Nat.beq idx 0 then
          (idx + 1, some { st with slotMap := idxTrieSet st.slotMap idx .uninit })
        else if Nat.ble idx argCount then
          match allocLowerNode st { op := CoreOp.var (widthBits w) (idx - 1), args := [] } with
          | none => (idx + 1, none)
          | some (nid, st1) =>
            (idx + 1, some { st1 with slotMap := idxTrieSet st1.slotMap idx (.init nid) })
        else if stmtsHaveStorageMarker idx stmts then
          (idx + 1, some { st with slotMap := idxTrieSet st.slotMap idx .dead })
        else
          (idx + 1, some { st with slotMap := idxTrieSet st.slotMap idx .uninit }))
    (0, some { arena := .leaf, nextId := 0, slotMap := .leaf }) locals).2

/-- Direct computable lowerer from a single-block `Trusted.MirAst.Body`
to `LoweredMirCore`. Fails closed on external stubs, multi-block/cleanup CFGs,
non-`.return_` terminators, mixed/non-unsigned types, projected places,
uninitialized reads, and `>= 65535` nodes/locals. -/
@[expose] def lowerMirBodyToCore (w : IntWidth) (body : Body) :
    Option LoweredMirCore :=
  match body.isExternal with
  | true => none
  | false =>
    match body.basicBlocks with
    | .nil => none
    | .cons bb0 rest =>
      match rest with
      | .cons _ _ => none
      | .nil =>
        match bb0.cleanup with
        | true => none
        | false =>
          match bb0.terminator with
          | .return_ =>
            let numLocals := body.locals.length
            match Nat.blt body.argumentCount numLocals &&
                  Nat.blt numLocals 65535 &&
                  allLocalsUnsignedInt w body.locals with
            | false => none
            | true =>
              match initMirLowerState w body.argumentCount bb0.statements body.locals with
              | none => none
              | some st0 =>
                match lowerMirStmts w numLocals st0 bb0.statements with
                | none => none
                | some stEnd =>
                  match idxTrieGet stEnd.slotMap 0 with
                  | none => none
                  | some slot =>
                    match slot with
                    | .dead => none
                    | .uninit => none
                    | .init retNid =>
                      some { width := (widthBits w)
                           , arena := stEnd.arena
                           , nextId := stEnd.nextId
                           , retNode := retNid }
          | .goto _ => none
          | .unreachable => none
          | .switchInt _ _ => none
          | .assert _ _ _ _ _ => none
          | .unwindResume => none
          | .call _ _ _ _ _ => none
          | .coreCall _ _ _ _ _ => none
          | .sysrootCall _ _ _ _ _ => none
          | .callNe _ _ _ _ _ => none
          | .callVia _ _ _ _ _ _ => none
          | .vtableCall _ _ _ _ _ _ => none
          | .drop _ _ _ => none
          | .unsupported => none

/-- Extend a lowered MIR arena with optimizer-emitted target nodes starting at
`l.nextId`. -/
@[expose] def extendArenaWithOpt (l : LoweredMirCore)
    (extraNodes : List CoreNode) : IdxTrie CoreNode :=
  appendCoreNodes l.nextId l.arena extraNodes

theorem extendArenaWithOpt_extends (l : LoweredMirCore)
    (extraNodes : List CoreNode) (hBound : l.nextId + extraNodes.length ≤ 65535) :
    ArenaExtends l.nextId l.arena (extendArenaWithOpt l extraNodes) :=
  appendCoreNodes_extends_aux extraNodes l.nextId l.arena hBound

/-! ## 4. Compositional Lockstep Simulation (`MirSemantics` <-> `Core`) -/

/-- Entry argument list built from value environment `env : Nat → Nat` for
`argCount` unsigned `w`-bit parameters (`0 .. argCount - 1`), written via
`Nat.rec` for `0` `._unsafe_rec`. -/
@[expose] def mirScalarArgsAux (w : IntWidth) (env : Nat → Nat)
    (k : Nat) : Nat → List Val :=
  Nat.rec (motive := fun _ => Nat → List Val)
    (fun _ => [])
    (fun _ ih i => mirScalarOfNat w (env i) :: ih (i + 1))
    k

@[expose] def mirScalarArgs (w : IntWidth) (argCount : Nat) (env : Nat → Nat) :
    List Val :=
  mirScalarArgsAux w env argCount 0

private theorem getElem?_mirScalarArgsAux (w : IntWidth) (env : Nat → Nat) :
    ∀ (k start idx : Nat), idx < k →
      Trusted.MirSemantics.getElem? (mirScalarArgsAux w env k start) idx =
        some (mirScalarOfNat w (env (start + idx)))
  | 0, _, _, h => absurd h (Nat.not_lt_zero _)
  | _ + 1, start, 0, _ => by
    dsimp only [mirScalarArgsAux, Trusted.MirSemantics.getElem?]
    rw [Nat.add_zero]
  | k + 1, start, j + 1, h => by
    dsimp only [mirScalarArgsAux, Trusted.MirSemantics.getElem?]
    have hRec := getElem?_mirScalarArgsAux w env k (start + 1) j (Nat.lt_of_succ_lt_succ h)
    have hIdx : start + 1 + j = start + (j + 1) := by
      rw [Nat.add_assoc, Nat.add_comm 1 j]
    rw [hIdx] at hRec
    exact hRec

/-- Every lowered arena node `< bound` evaluates to `.ok _` (non-poison,
non-trapping) under `(env, envFrz)`. -/
@[expose] def AllNodesOkBelow (env envFrz : Nat → Nat)
    (arena : IdxTrie CoreNode) (bound : Nat) : Prop :=
  ∀ nid, nid < bound → ∃ v, evalCoreNodeWithOracle env envFrz arena nid = .ok v

/-- Structural invariant on `MirLowerState`: `nextId ≤ 65535`, every slot in
`0 .. numLocals - 1` exists in `slotMap`, and every `.init nid` has
`nid < nextId`. -/
@[expose] def LowerStateWf (numLocals : Nat) (st : MirLowerState) : Prop :=
  st.nextId ≤ 65535 ∧
  (∀ i, i < numLocals →
    ∃ s, idxTrieGet st.slotMap i = some s ∧
      match s with
      | .dead => True
      | .uninit => True
      | .init nid => nid < st.nextId)

/-- Lockstep slot correspondence between runtime MIR `locals : List LocalSlot`
and `st.slotMap` under `fullArena` and `(env, envFrz)`. -/
@[expose] def MirSlotsMatch (w : IntWidth) (env envFrz : Nat → Nat)
    (fullArena : IdxTrie CoreNode) (numLocals : Nat)
    (st : MirLowerState) (locals : List LocalSlot) : Prop :=
  locals.length = numLocals ∧
  (∀ i, i < numLocals →
    match idxTrieGet st.slotMap i with
    | none => False
    | some .dead => Trusted.MirSemantics.getElem? locals i = some .dead
    | some .uninit => Trusted.MirSemantics.getElem? locals i = some (.immediate none)
    | some (.init nid) =>
      ∃ v, evalCoreNodeWithOracle env envFrz fullArena nid = .ok v ∧
           Trusted.MirSemantics.getElem? locals i = some (.immediate (some (mirScalarOfNat w v))))

private theorem getElem?_allLocalsUnsignedInt (w : IntWidth) :
    ∀ (tys : List MirTy) (i : Nat),
      allLocalsUnsignedInt w tys = true → i < tys.length →
      Trusted.MirSemantics.getElem? tys i = some (.int w false)
  | [], _, _, h => absurd h (Nat.not_lt_zero _)
  | ty :: rest, 0, hAll, _ => by
    dsimp only [allLocalsUnsignedInt, List.foldr] at hAll
    dsimp only [Trusted.MirSemantics.getElem?]
    rw [eq_int_unsigned_of_isUnsignedIntTy (bool_and_left hAll)]
  | _ :: rest, i + 1, hAll, hLt => by
    dsimp only [allLocalsUnsignedInt, List.foldr] at hAll
    exact getElem?_allLocalsUnsignedInt w rest i (bool_and_right hAll)
      (Nat.lt_of_succ_lt_succ hLt)

private theorem setElem?_length {α : Type} :
    ∀ (xs : List α) (i : Nat) (v : α) (ys : List α),
      setElem? xs i v = some ys → ys.length = xs.length
  | [], _, _, _, h => nomatch h
  | _ :: _, 0, _, _, h => by injection h with hEq; rw [← hEq]; rfl
  | _ :: rest, i + 1, v, ys, h => by
    dsimp only [setElem?] at h
    cases hSub : setElem? rest i v with
    | none => rw [hSub] at h; nomatch h
    | some rest' =>
      rw [hSub] at h; injection h with hEq; rw [← hEq]
      exact congrArg Nat.succ (setElem?_length rest i v rest' hSub)

private theorem setElem?_exists_of_lt {α : Type} :
    ∀ (xs : List α) (i : Nat) (v : α), i < xs.length →
      ∃ ys, setElem? xs i v = some ys
  | [], _, _, h => absurd h (Nat.not_lt_zero _)
  | _ :: rest, 0, v, _ => ⟨v :: rest, rfl⟩
  | x :: rest, i + 1, v, h => by
    cases setElem?_exists_of_lt rest i v (Nat.lt_of_succ_lt_succ h) with
    | intro rest' hSub =>
      exact ⟨x :: rest', by dsimp only [setElem?]; rw [hSub]⟩

private theorem getElem?_setElem?_same {α : Type} :
    ∀ (xs : List α) (i : Nat) (v : α) (ys : List α),
      setElem? xs i v = some ys → Trusted.MirSemantics.getElem? ys i = some v
  | [], _, _, _, h => nomatch h
  | _ :: _, 0, _, _, h => by injection h with hEq; rw [← hEq]; rfl
  | _ :: rest, i + 1, v, ys, h => by
    dsimp only [setElem?] at h
    cases hSub : setElem? rest i v with
    | none => rw [hSub] at h; nomatch h
    | some rest' =>
      rw [hSub] at h; injection h with hEq; rw [← hEq]
      exact getElem?_setElem?_same rest i v rest' hSub

private theorem getElem?_setElem?_other {α : Type} :
    ∀ (xs : List α) (i j : Nat) (v : α) (ys : List α),
      i ≠ j → setElem? xs i v = some ys → Trusted.MirSemantics.getElem? ys j = Trusted.MirSemantics.getElem? xs j
  | [], _, _, _, _, _, h => nomatch h
  | _ :: _, 0, 0, _, _, hNe, _ => absurd rfl hNe
  | _ :: _, 0, _ + 1, _, _, _, h => by injection h with hEq; rw [← hEq]; rfl
  | _ :: rest, _ + 1, 0, v, ys, _, h => by
    dsimp only [setElem?] at h
    cases hSub : setElem? rest _ v with
    | none => rw [hSub] at h; nomatch h
    | some rest' => rw [hSub] at h; injection h with hEq; rw [← hEq]; rfl
  | _ :: rest, i + 1, j + 1, v, ys, hNe, h => by
    dsimp only [setElem?] at h
    cases hSub : setElem? rest i v with
    | none => rw [hSub] at h; nomatch h
    | some rest' =>
      rw [hSub] at h; injection h with hEq; rw [← hEq]
      exact getElem?_setElem?_other rest i j v rest'
        (fun hEq => hNe (congrArg Nat.succ hEq)) hSub

private theorem getElem?_append_right {α : Type} :
    ∀ (xs ys : List α) (i : Nat),
      Trusted.MirSemantics.getElem? (xs ++ ys) (xs.length + i) = Trusted.MirSemantics.getElem? ys i
  | [], ys, i => by dsimp only [List.nil_append, List.length]; rw [Nat.zero_add]
  | _ :: rest, ys, i => by
    dsimp only [List.cons_append, List.length]
    rw [Nat.succ_add]
    exact getElem?_append_right rest ys i

private theorem lowerMirOperand_simulates (w : IntWidth) (body : Body)
    (env envFrz : Nat → Nat) (fullArena : IdxTrie CoreNode)
    (st st' : MirLowerState) (opnd : Operand) (nid : Nat)
    (locals : List LocalSlot) (mem : MemoryState)
    (hNumLt : body.locals.length < 65535)
    (hTys : allLocalsUnsignedInt w body.locals = true)
    (hWf : LowerStateWf body.locals.length st)
    (hLower : lowerMirOperand w body.locals.length st opnd = some (nid, st'))
    (hExt' : ArenaExtends st'.nextId st'.arena fullArena)
    (hMatch : MirSlotsMatch w env envFrz fullArena body.locals.length st locals) :
    st.nextId ≤ st'.nextId ∧
    ArenaExtends st.nextId st.arena st'.arena ∧
    LowerStateWf body.locals.length st' ∧
    nid < st'.nextId ∧
    (∃ v locals',
      evalCoreNodeWithOracle env envFrz fullArena nid = .ok v ∧
      evalPrimitiveOperand body.locals locals mem opnd =
        .ok (mirScalarOfNat w v, locals', mem) ∧
      MirSlotsMatch w env envFrz fullArena body.locals.length st' locals') := by
  cases opnd with
  | copy p =>
    dsimp only [lowerMirOperand] at hLower
    cases hProj : p.projection with
    | cons _ _ => rw [hProj] at hLower; nomatch hLower
    | nil =>
      rw [hProj] at hLower
      cases hLt : Nat.blt p.localId body.locals.length with
      | false => rw [hLt] at hLower; nomatch hLower
      | true =>
        rw [hLt] at hLower
        have hpLt : p.localId < body.locals.length := (nat_blt_iff _ _).1 hLt
        cases hGet : idxTrieGet st.slotMap p.localId with
        | none => rw [hGet] at hLower; nomatch hLower
        | some slot =>
          rw [hGet] at hLower
          cases slot with
          | dead => nomatch hLower
          | uninit => nomatch hLower
          | init nid0 =>
            injection hLower with hPair
            have hN : nid0 = nid := congrArg Prod.fst hPair
            have hS : st = st' := congrArg Prod.snd hPair
            subst hN; subst hS
            have hM := hMatch.2 p.localId hpLt
            rw [hGet] at hM
            cases hM with
            | intro v hv =>
              have hW := hWf.2 p.localId hpLt
              cases hW with
              | intro s0 hs0 =>
                rw [hGet] at hs0
                injection hs0.1 with hsEq
                have hNidLt : nid0 < st.nextId := by
                  have h2 := hs0.2; rw [← hsEq] at h2; exact h2
                refine ⟨Nat.le_refl _, arenaExtends_refl _ _, hWf, hNidLt,
                  v, locals, hv.1, ?_, hMatch⟩
                dsimp only [evalPrimitiveOperand, evalOperandToSlot]
                rw [getElem?_allLocalsUnsignedInt w body.locals p.localId hTys hpLt,
                    hv.2, hProj]
                rfl
  | move p =>
    dsimp only [lowerMirOperand] at hLower
    cases hProj : p.projection with
    | cons _ _ => rw [hProj] at hLower; nomatch hLower
    | nil =>
      rw [hProj] at hLower
      cases hLt : Nat.blt p.localId body.locals.length with
      | false => rw [hLt] at hLower; nomatch hLower
      | true =>
        rw [hLt] at hLower
        have hpLt : p.localId < body.locals.length := (nat_blt_iff _ _).1 hLt
        cases hGet : idxTrieGet st.slotMap p.localId with
        | none => rw [hGet] at hLower; nomatch hLower
        | some slot =>
          rw [hGet] at hLower
          cases slot with
          | dead => nomatch hLower
          | uninit => nomatch hLower
          | init nid0 =>
            injection hLower with hPair
            have hN : nid0 = nid := congrArg Prod.fst hPair
            have hS : { st with slotMap := idxTrieSet st.slotMap p.localId .uninit } = st' :=
              congrArg Prod.snd hPair
            subst hN; subst hS
            have hM := hMatch.2 p.localId hpLt
            rw [hGet] at hM
            cases hM with
            | intro v hv =>
              have hW := hWf.2 p.localId hpLt
              cases hW with
              | intro s0 hs0 =>
                rw [hGet] at hs0
                injection hs0.1 with hsEq
                have hNidLt : nid0 < st.nextId := by
                  have h2 := hs0.2; rw [← hsEq] at h2; exact h2
                have hSetEx := setElem?_exists_of_lt locals p.localId
                  (liveUninitSlot (.int w false))
                  (by rw [hMatch.1]; exact hpLt)
                cases hSetEx with
                | intro locals' hSet =>
                  have hWf' : LowerStateWf body.locals.length
                      { st with slotMap := idxTrieSet st.slotMap p.localId .uninit } := by
                    refine ⟨hWf.1, fun i hi => ?_⟩
                    cases hEq : Nat.beq p.localId i with
                    | true =>
                      rw [← nat_eq_of_beq hEq, idxTrieGet_set_same]
                      exact ⟨.uninit, rfl, True.intro⟩
                    | false =>
                      have hNe : p.localId ≠ i := fun h => by
                        rw [h, nat_beq_refl] at hEq; nomatch hEq
                      rw [idxTrieGet_set_other st.slotMap (Nat.lt_trans hpLt hNumLt)
                            (Nat.lt_trans hi hNumLt) hNe]
                      exact hWf.2 i hi
                  have hMatch' : MirSlotsMatch w env envFrz fullArena body.locals.length
                      { st with slotMap := idxTrieSet st.slotMap p.localId .uninit } locals' := by
                    refine ⟨(setElem?_length locals p.localId _ locals' hSet).trans hMatch.1,
                      fun i hi => ?_⟩
                    cases hEq : Nat.beq p.localId i with
                    | true =>
                      rw [← nat_eq_of_beq hEq, idxTrieGet_set_same]
                      exact getElem?_setElem?_same locals p.localId _ locals' hSet
                    | false =>
                      have hNe : p.localId ≠ i := fun h => by
                        rw [h, nat_beq_refl] at hEq; nomatch hEq
                      rw [idxTrieGet_set_other st.slotMap (Nat.lt_trans hpLt hNumLt)
                            (Nat.lt_trans hi hNumLt) hNe]
                      have hOld := hMatch.2 i hi
                      cases hGi : idxTrieGet st.slotMap i with
                      | none => rw [hGi] at hOld; exact hOld
                      | some sl =>
                        rw [hGi] at hOld
                        cases sl with
                        | dead =>
                          exact (getElem?_setElem?_other locals p.localId i _ locals' hNe hSet).trans hOld
                        | uninit =>
                          exact (getElem?_setElem?_other locals p.localId i _ locals' hNe hSet).trans hOld
                        | init k =>
                          cases hOld with
                          | intro vk hvk =>
                            exact ⟨vk, hvk.1,
                              (getElem?_setElem?_other locals p.localId i _ locals' hNe hSet).trans hvk.2⟩
                  refine ⟨Nat.le_refl _, arenaExtends_refl _ _, hWf', hNidLt,
                    v, locals', hv.1, ?_, hMatch'⟩
                  dsimp only [evalPrimitiveOperand, evalOperandToSlot]
                  rw [getElem?_allLocalsUnsignedInt w body.locals p.localId hTys hpLt,
                      hv.2, hProj]
                  dsimp only
                  rw [hSet]
                  rfl
  | constant c =>
    dsimp only [lowerMirOperand] at hLower
    cases hTy : isUnsignedIntTy w c.ty with
    | false => rw [hTy] at hLower; nomatch hLower
    | true =>
      rw [hTy] at hLower
      have hcTy : c.ty = .int w false := eq_int_unsigned_of_isUnsignedIntTy hTy
      cases hLit : c.lit with
      | zeroSized => rw [hLit] at hLower; nomatch hLower
      | rodataBytes _ => rw [hLit] at hLower; nomatch hLower
      | rodataRef _ _ _ _ => rw [hLit] at hLower; nomatch hLower
      | scalar bits =>
        rw [hLit] at hLower
        dsimp only at hLower
        cases hBLt : Nat.blt bits.toNat (pow2W (widthBits w)) with
        | false => rw [hBLt] at hLower; nomatch hLower
        | true =>
          rw [hBLt] at hLower
          have hBitsLt : bits.toNat < pow2W (widthBits w) := (nat_blt_iff _ _).1 hBLt
          dsimp only [allocLowerNode] at hLower
          cases hNext : Nat.blt st.nextId 65535 with
          | false => rw [hNext] at hLower; nomatch hLower
          | true =>
            rw [hNext] at hLower
            have hNextLt : st.nextId < 65535 := (nat_blt_iff _ _).1 hNext
            injection hLower with hPair
            have hN : st.nextId = nid := congrArg Prod.fst hPair
            have hS : { arena := idxTrieSet st.arena st.nextId
                          { op := CoreOp.lit (widthBits w) bits.toNat, args := [] }
                      , nextId := st.nextId + 1
                      , slotMap := st.slotMap } = st' := congrArg Prod.snd hPair
            subst hN; subst hS
            have hGetFull :
                idxTrieGet fullArena st.nextId =
                  some { op := CoreOp.lit (widthBits w) bits.toNat, args := [] } := by
              rw [hExt' st.nextId (Nat.lt_succ_self st.nextId), idxTrieGet_set_same]
            have hEval :
                evalCoreNodeWithOracle env envFrz fullArena st.nextId =
                  .ok (wordW (widthBits w) bits.toNat) := by
              rw [evalCoreNodeWithOracle_arity0 env envFrz fullArena st.nextId _ hGetFull]
              rfl
            have hWf' : LowerStateWf body.locals.length
                { arena := idxTrieSet st.arena st.nextId
                    { op := CoreOp.lit (widthBits w) bits.toNat, args := [] }
                , nextId := st.nextId + 1
                , slotMap := st.slotMap } := by
              refine ⟨hNextLt, fun i hi => ?_⟩
              cases hWf.2 i hi with
              | intro s hs =>
                refine ⟨s, hs.1, ?_⟩
                cases s with
                | dead => exact True.intro
                | uninit => exact True.intro
                | init k => exact Nat.lt_trans hs.2 (Nat.lt_succ_self st.nextId)
            refine ⟨Nat.le_succ _, arenaExtends_set_at st.arena _ hNextLt, hWf',
              Nat.lt_succ_self _, wordW (widthBits w) bits.toNat, locals, hEval, ?_, hMatch⟩
            dsimp only [evalPrimitiveOperand, evalOperandToSlot]
            rw [hcTy, hLit]
            dsimp only [evalConstLit]
            have hBitsMod : bits.toNat < intWidthModulus w := by
              rw [intWidthModulus_eq_pow2W]; exact hBitsLt
            have hTr : truncateBits w bits = bits := truncateBits_of_toNat_lt hBitsMod
            rw [hTr, bne_self_eq_false]
            dsimp only [isPrimitiveReadableTy, mirScalarOfNat]
            rw [wordW_idem, wordW_of_lt hBitsLt]
            have hBvEq : bits = BitVec.ofNat 128 bits.toNat := by
              apply bitVec_eq_of_toNat_eq
              change bits.toNat = Nat.mod bits.toNat (Nat.pow 2 128)
              exact (nat_mod_eq_of_lt bits.isLt).symm
            rw [← hBvEq]
            rfl

private theorem lowerMirOperand_arena_monotone (w : IntWidth) (numLocals : Nat)
    (s0 s1 : MirLowerState) (opnd : Operand) (n : Nat)
    (hO : lowerMirOperand w numLocals s0 opnd = some (n, s1)) :
    s0.nextId ≤ s1.nextId ∧ ArenaExtends s0.nextId s0.arena s1.arena := by
  cases opnd with
  | copy p =>
    dsimp only [lowerMirOperand] at hO
    cases hProj : p.projection with
    | cons _ _ => rw [hProj] at hO; nomatch hO
    | nil =>
      rw [hProj] at hO
      cases hLt : Nat.blt p.localId numLocals with
      | false => rw [hLt] at hO; nomatch hO
      | true =>
        rw [hLt] at hO
        cases hG : idxTrieGet s0.slotMap p.localId with
        | none => rw [hG] at hO; nomatch hO
        | some sl =>
          rw [hG] at hO
          cases sl with
          | dead => nomatch hO
          | uninit => nomatch hO
          | init _ =>
            injection hO with hP; have hEq := congrArg Prod.snd hP; subst hEq
            exact ⟨Nat.le_refl _, arenaExtends_refl _ _⟩
  | move p =>
    dsimp only [lowerMirOperand] at hO
    cases hProj : p.projection with
    | cons _ _ => rw [hProj] at hO; nomatch hO
    | nil =>
      rw [hProj] at hO
      cases hLt : Nat.blt p.localId numLocals with
      | false => rw [hLt] at hO; nomatch hO
      | true =>
        rw [hLt] at hO
        cases hG : idxTrieGet s0.slotMap p.localId with
        | none => rw [hG] at hO; nomatch hO
        | some sl =>
          rw [hG] at hO
          cases sl with
          | dead => nomatch hO
          | uninit => nomatch hO
          | init _ =>
            injection hO with hP; have hEq := congrArg Prod.snd hP; subst hEq
            exact ⟨Nat.le_refl _, arenaExtends_refl _ _⟩
  | constant c =>
    dsimp only [lowerMirOperand] at hO
    cases hTy : isUnsignedIntTy w c.ty with
    | false => rw [hTy] at hO; nomatch hO
    | true =>
      rw [hTy] at hO
      cases hLit : c.lit with
      | zeroSized => rw [hLit] at hO; nomatch hO
      | rodataBytes _ => rw [hLit] at hO; nomatch hO
      | rodataRef _ _ _ _ => rw [hLit] at hO; nomatch hO
      | scalar bits =>
        rw [hLit] at hO
        dsimp only at hO
        cases hBLt : Nat.blt bits.toNat (pow2W (widthBits w)) with
        | false => rw [hBLt] at hO; nomatch hO
        | true =>
          rw [hBLt] at hO
          dsimp only [allocLowerNode] at hO
          cases hN : Nat.blt s0.nextId 65535 with
          | false => rw [hN] at hO; nomatch hO
          | true =>
            rw [hN] at hO; injection hO with hP; have hEq := congrArg Prod.snd hP; subst hEq
            exact ⟨Nat.le_succ _, arenaExtends_set_at s0.arena _ ((nat_blt_iff _ _).1 hN)⟩

private theorem lowerMirRvalue_simulates (w : IntWidth) (body : Body)
    (env envFrz : Nat → Nat) (fullArena : IdxTrie CoreNode)
    (st st' : MirLowerState) (rv : Rvalue) (nid : Nat)
    (locals : List LocalSlot) (mem : MemoryState)
    (hNumLt : body.locals.length < 65535)
    (hTys : allLocalsUnsignedInt w body.locals = true)
    (hWf : LowerStateWf body.locals.length st)
    (hLower : lowerMirRvalue w body.locals.length st rv = some (nid, st'))
    (hExt' : ArenaExtends st'.nextId st'.arena fullArena)
    (hAllOk : AllNodesOkBelow env envFrz fullArena st'.nextId)
    (hMatch : MirSlotsMatch w env envFrz fullArena body.locals.length st locals) :
    st.nextId ≤ st'.nextId ∧
    ArenaExtends st.nextId st.arena st'.arena ∧
    LowerStateWf body.locals.length st' ∧
    nid < st'.nextId ∧
    (∃ v locals',
      evalCoreNodeWithOracle env envFrz fullArena nid = .ok v ∧
      evalRvalue body.locals locals mem (.int w false) rv =
        .ok (mirScalarOfNat w v, locals', mem) ∧
      MirSlotsMatch w env envFrz fullArena body.locals.length st' locals') := by
  cases rv with
  | use opnd =>
    dsimp only [lowerMirRvalue] at hLower
    have hOp := lowerMirOperand_simulates w body env envFrz fullArena
      st st' opnd nid locals mem hNumLt hTys hWf hLower hExt' hMatch
    let ⟨hLe, hE, hWf', hNid, v, locals', hEv, hPrim, hM'⟩ := hOp
    refine ⟨hLe, hE, hWf', hNid, v, locals', hEv, ?_, hM'⟩
    dsimp only [evalRvalue]
    cases opnd with
    | copy p =>
      dsimp only [lowerMirOperand] at hLower
      cases hProj : p.projection with
      | cons _ _ => rw [hProj] at hLower; nomatch hLower
      | nil =>
        rw [hProj] at hLower
        cases hLt : Nat.blt p.localId body.locals.length with
        | false => rw [hLt] at hLower; nomatch hLower
        | true =>
          rw [hLt] at hLower
          have hpLt : p.localId < body.locals.length := (nat_blt_iff _ _).1 hLt
          cases hG : idxTrieGet st.slotMap p.localId with
          | none => rw [hG] at hLower; nomatch hLower
          | some sl =>
            rw [hG] at hLower
            cases sl with
            | dead => nomatch hLower
            | uninit => nomatch hLower
            | init k =>
              injection hLower with hP
              have hN := congrArg Prod.fst hP
              have hS := congrArg Prod.snd hP
              subst hN; subst hS
              dsimp only [evalPrimitiveOperand, evalOperandToSlot] at hPrim
              dsimp only [evalPrimitiveOperand, evalOperandToSlot]
              rw [getElem?_allLocalsUnsignedInt w body.locals p.localId hTys hpLt,
                  hProj] at hPrim
              rw [getElem?_allLocalsUnsignedInt w body.locals p.localId hTys hpLt,
                  hProj]
              have hMp := hMatch.2 p.localId hpLt
              rw [hG] at hMp
              let ⟨v0, hv0, hLoc⟩ := hMp
              rw [hLoc] at hPrim
              rw [hLoc]
              dsimp only [isPrimitiveReadableTy] at hPrim
              injection hPrim with hTup
              have hVeq : mirScalarOfNat w v0 = mirScalarOfNat w v := congrArg Prod.fst hTup
              have hLeq : locals = locals' := congrArg (fun t => t.2.1) hTup
              rw [← hVeq, ← hLeq]
              cases w <;> rfl
    | move p =>
      dsimp only [lowerMirOperand] at hLower
      cases hProj : p.projection with
      | cons _ _ => rw [hProj] at hLower; nomatch hLower
      | nil =>
        rw [hProj] at hLower
        cases hLt : Nat.blt p.localId body.locals.length with
        | false => rw [hLt] at hLower; nomatch hLower
        | true =>
          rw [hLt] at hLower
          have hpLt : p.localId < body.locals.length := (nat_blt_iff _ _).1 hLt
          cases hG : idxTrieGet st.slotMap p.localId with
          | none => rw [hG] at hLower; nomatch hLower
          | some sl =>
            rw [hG] at hLower
            cases sl with
            | dead => nomatch hLower
            | uninit => nomatch hLower
            | init k =>
              dsimp only [evalPrimitiveOperand, evalOperandToSlot] at hPrim
              dsimp only [evalPrimitiveOperand, evalOperandToSlot]
              rw [getElem?_allLocalsUnsignedInt w body.locals p.localId hTys hpLt,
                  hProj] at hPrim
              rw [getElem?_allLocalsUnsignedInt w body.locals p.localId hTys hpLt,
                  hProj]
              have hMp := hMatch.2 p.localId hpLt
              rw [hG] at hMp
              let ⟨v0, hv0, hLoc⟩ := hMp
              rw [hLoc] at hPrim
              rw [hLoc]
              dsimp only at hPrim
              dsimp only
              cases hSet : setElem? locals p.localId (liveUninitSlot (.int w false)) with
              | none => rw [hSet] at hPrim; nomatch hPrim
              | some l1 =>
                rw [hSet] at hPrim
                dsimp only [isPrimitiveReadableTy] at hPrim
                injection hPrim with hTup
                have hVeq : mirScalarOfNat w v0 = mirScalarOfNat w v := congrArg Prod.fst hTup
                have hLeq : l1 = locals' := congrArg (fun t => t.2.1) hTup
                rw [← hVeq, ← hLeq]
                cases w <;> rfl
    | constant c =>
      dsimp only [lowerMirOperand] at hLower
      cases hTy : isUnsignedIntTy w c.ty with
      | false => rw [hTy] at hLower; nomatch hLower
      | true =>
        have hcTy := eq_int_unsigned_of_isUnsignedIntTy hTy
        dsimp only [evalPrimitiveOperand, evalOperandToSlot] at hPrim
        dsimp only [evalPrimitiveOperand, evalOperandToSlot]
        rw [hcTy] at hPrim
        rw [hcTy]
        cases hC : evalConstLit (.int w false) c.lit with
        | error k => rw [hC] at hPrim; nomatch hPrim
        | ok cv =>
          rw [hC] at hPrim
          dsimp only [isPrimitiveReadableTy] at hPrim
          injection hPrim with hTup
          have hBeq : MirTy.beq (.int w false) (.int w false) = true := by
            cases w <;> rfl
          dsimp only; rw [hBeq]
          exact congrArg Except.ok hTup
  | binaryOp bop lhs rhs =>
    dsimp only [lowerMirRvalue] at hLower
    cases hBop : lowerMirBinOp (widthBits w) bop with
    | none => rw [hBop] at hLower; nomatch hLower
    | some cop =>
      rw [hBop] at hLower
      cases hL : lowerMirOperand w body.locals.length st lhs with
      | none => rw [hL] at hLower; nomatch hLower
      | some pL =>
        cases pL with | mk lNid st1 =>
        rw [hL] at hLower
        dsimp only at hLower
        cases hR : lowerMirOperand w body.locals.length st1 rhs with
        | none => rw [hR] at hLower; nomatch hLower
        | some pR =>
          cases pR with | mk rNid st2 =>
          rw [hR] at hLower
          dsimp only at hLower
          dsimp only [allocLowerNode] at hLower
          cases hNext : Nat.blt st2.nextId 65535 with
          | false => rw [hNext] at hLower; nomatch hLower
          | true =>
            rw [hNext] at hLower
            have hNextLt : st2.nextId < 65535 := (nat_blt_iff _ _).1 hNext
            injection hLower with hPair
            have hN : st2.nextId = nid := congrArg Prod.fst hPair
            have hS : { arena := idxTrieSet st2.arena st2.nextId
                          { op := cop, args := [lNid, rNid] }
                      , nextId := st2.nextId + 1
                      , slotMap := st2.slotMap } = st' := congrArg Prod.snd hPair
            subst hN; subst hS
            have hExt2 : ArenaExtends st2.nextId st2.arena fullArena :=
              arenaExtends_trans (Nat.le_succ _) (arenaExtends_set_at st2.arena _ hNextLt) hExt'
            -- First prove st1.nextId ≤ st2.nextId and ArenaExtends st1 st2
            have hOpL_pre := lowerMirOperand_simulates w body env envFrz fullArena
              st st1 lhs lNid locals mem hNumLt hTys hWf hL
            -- Establish st1 -> st2 arena monotonicity first so hOpL_pre can
            -- transport through fullArena.
            have hStep12 : st1.nextId ≤ st2.nextId ∧ ArenaExtends st1.nextId st1.arena st2.arena :=
              lowerMirOperand_arena_monotone w body.locals.length st1 st2 rhs rNid hR
            have hExt1 : ArenaExtends st1.nextId st1.arena fullArena :=
              arenaExtends_trans hStep12.1 hStep12.2 hExt2
            let ⟨hLe01, hE01, hWf1, hLNid, vL, locals1, hEvL, hPrimL, hM1⟩ := hOpL_pre hExt1 hMatch
            let ⟨hLe12, hE12, hWf2, hRNid, vR, locals2, hEvR, hPrimR, hM2⟩ := lowerMirOperand_simulates w body env envFrz fullArena
              st1 st2 rhs rNid locals1 mem hNumLt hTys hWf1 hR hExt2 hM1
            have hLNid2 : lNid < st2.nextId := Nat.lt_of_lt_of_le hLNid hLe12
            have hGetFull :
                idxTrieGet fullArena st2.nextId = some { op := cop, args := [lNid, rNid] } := by
              rw [hExt' st2.nextId (Nat.lt_succ_self st2.nextId), idxTrieGet_set_same]
            have hNodeEv := evalCoreNodeWithOracle_arity2 env envFrz fullArena
              st2.nextId lNid rNid cop hGetFull hLNid2 hRNid
            rw [hEvL, hEvR] at hNodeEv
            let ⟨vRes, hRes⟩ := hAllOk st2.nextId (Nat.lt_succ_self st2.nextId)
            have hCoreOp : evalCoreOpWithOracle env envFrz cop [.ok vL, .ok vR] = .ok vRes :=
              hNodeEv.symm.trans hRes
            have hMirBin := evalBinOp_of_lowerMirBinOp w env envFrz bop cop vL vR vRes hBop hCoreOp
            have hWf' : LowerStateWf body.locals.length
                { arena := idxTrieSet st2.arena st2.nextId { op := cop, args := [lNid, rNid] }
                , nextId := st2.nextId + 1
                , slotMap := st2.slotMap } := by
              refine ⟨hNextLt, fun i hi => ?_⟩
              cases hWf2.2 i hi with
              | intro s hs =>
                refine ⟨s, hs.1, ?_⟩
                cases s with
                | dead => exact True.intro
                | uninit => exact True.intro
                | init k => exact Nat.lt_trans hs.2 (Nat.lt_succ_self st2.nextId)
            refine ⟨Nat.le_trans (Nat.le_trans hLe01 hLe12) (Nat.le_succ _),
              arenaExtends_trans (Nat.le_trans hLe01 hLe12)
                (arenaExtends_trans hLe01 hE01 hE12)
                (arenaExtends_set_at st2.arena _ hNextLt),
              hWf', Nat.lt_succ_self _, vRes, locals2, hRes, ?_, hM2⟩
            dsimp only [evalRvalue]
            rw [hPrimL]
            dsimp only
            rw [hPrimR]
            dsimp only
            rw [hMirBin]
  | unaryOp uop opnd =>
    dsimp only [lowerMirRvalue] at hLower
    cases hUop : lowerMirUnOp (widthBits w) uop with
    | none => rw [hUop] at hLower; nomatch hLower
    | some cop =>
      rw [hUop] at hLower
      cases hX : lowerMirOperand w body.locals.length st opnd with
      | none => rw [hX] at hLower; nomatch hLower
      | some pX =>
        cases pX with | mk xNid st1 =>
        rw [hX] at hLower
        dsimp only at hLower
        dsimp only [allocLowerNode] at hLower
        cases hNext : Nat.blt st1.nextId 65535 with
        | false => rw [hNext] at hLower; nomatch hLower
        | true =>
          rw [hNext] at hLower
          have hNextLt : st1.nextId < 65535 := (nat_blt_iff _ _).1 hNext
          injection hLower with hPair
          have hN : st1.nextId = nid := congrArg Prod.fst hPair
          have hS : { arena := idxTrieSet st1.arena st1.nextId { op := cop, args := [xNid] }
                    , nextId := st1.nextId + 1
                    , slotMap := st1.slotMap } = st' := congrArg Prod.snd hPair
          subst hN; subst hS
          have hExt1 : ArenaExtends st1.nextId st1.arena fullArena :=
            arenaExtends_trans (Nat.le_succ _) (arenaExtends_set_at st1.arena _ hNextLt) hExt'
          let ⟨hLe01, hE01, hWf1, hXNid, vX, locals1, hEvX, hPrimX, hM1⟩ := lowerMirOperand_simulates w body env envFrz fullArena
            st st1 opnd xNid locals mem hNumLt hTys hWf hX hExt1 hMatch
          have hGetFull :
              idxTrieGet fullArena st1.nextId = some { op := cop, args := [xNid] } := by
            rw [hExt' st1.nextId (Nat.lt_succ_self st1.nextId), idxTrieGet_set_same]
          have hNodeEv := evalCoreNodeWithOracle_arity1 env envFrz fullArena
            st1.nextId xNid cop hGetFull hXNid
          rw [hEvX] at hNodeEv
          let ⟨vRes, hRes⟩ := hAllOk st1.nextId (Nat.lt_succ_self st1.nextId)
          have hCoreOp : evalCoreOpWithOracle env envFrz cop [.ok vX] = .ok vRes :=
            hNodeEv.symm.trans hRes
          have hMirUn := evalUnOp_of_lowerMirUnOp w env envFrz uop cop vX vRes hUop hCoreOp
          have hWf' : LowerStateWf body.locals.length
              { arena := idxTrieSet st1.arena st1.nextId { op := cop, args := [xNid] }
              , nextId := st1.nextId + 1
              , slotMap := st1.slotMap } := by
            refine ⟨hNextLt, fun i hi => ?_⟩
            cases hWf1.2 i hi with
            | intro s hs =>
              refine ⟨s, hs.1, ?_⟩
              cases s with
              | dead => exact True.intro
              | uninit => exact True.intro
              | init k => exact Nat.lt_trans hs.2 (Nat.lt_succ_self st1.nextId)
          refine ⟨Nat.le_trans hLe01 (Nat.le_succ _),
            arenaExtends_trans hLe01 hE01 (arenaExtends_set_at st1.arena _ hNextLt),
            hWf', Nat.lt_succ_self _, vRes, locals1, hRes, ?_, hM1⟩
          dsimp only [evalRvalue]
          rw [hPrimX]
          dsimp only
          rw [hMirUn]
  | cast _ _ _ => nomatch hLower
  | discriminant _ => nomatch hLower
  | useRetag _ => nomatch hLower
  | ref _ _ => nomatch hLower
  | addressOf _ _ => nomatch hLower
  | fakeAddressOf _ => nomatch hLower
  | aggregateTuple _ => nomatch hLower
  | aggregateArray _ _ => nomatch hLower
  | repeat_ _ _ _ => nomatch hLower
  | aggregateRangeTo _ _ => nomatch hLower
  | aggregateRangeFrom _ _ => nomatch hLower
  | aggregateRange _ _ _ => nomatch hLower
  | aggregateOption _ _ _ => nomatch hLower
  | aggregateStruct _ _ => nomatch hLower
  | aggregateAdtEnum _ _ _ => nomatch hLower
  | aggregateOrdering _ => nomatch hLower
  | unsupported => nomatch hLower

private theorem lowerMirStmt_arena_monotone (w : IntWidth) (numLocals : Nat)
    (st st' : MirLowerState) (stmt : StatementKind)
    (hLower : lowerMirStmt w numLocals st stmt = some st') :
    st.nextId ≤ st'.nextId ∧ ArenaExtends st.nextId st.arena st'.arena := by
  cases stmt with
  | nop => injection hLower with hEq; subst hEq; exact ⟨Nat.le_refl _, arenaExtends_refl _ _⟩
  | storageLive id =>
    dsimp only [lowerMirStmt] at hLower
    cases hLt : Nat.blt id numLocals with
    | false => rw [hLt] at hLower; nomatch hLower
    | true => rw [hLt] at hLower; injection hLower with hEq; subst hEq; exact ⟨Nat.le_refl _, arenaExtends_refl _ _⟩
  | storageDead id =>
    dsimp only [lowerMirStmt] at hLower
    cases hZ : Nat.beq id 0 with
    | true => rw [hZ] at hLower; nomatch hLower
    | false =>
      rw [hZ] at hLower
      cases hLt : Nat.blt id numLocals with
      | false => rw [hLt] at hLower; nomatch hLower
      | true => rw [hLt] at hLower; injection hLower with hEq; subst hEq; exact ⟨Nat.le_refl _, arenaExtends_refl _ _⟩
  | assign dst rv =>
    dsimp only [lowerMirStmt] at hLower
    cases hProj : dst.projection with
    | cons _ _ => rw [hProj] at hLower; nomatch hLower
    | nil =>
      rw [hProj] at hLower
      cases hLt : Nat.blt dst.localId numLocals with
      | false => rw [hLt] at hLower; nomatch hLower
      | true =>
        rw [hLt] at hLower
        cases hRv : lowerMirRvalue w numLocals st rv with
        | none => rw [hRv] at hLower; nomatch hLower
        | some pRv =>
          cases pRv with | mk rNid st1 =>
          rw [hRv] at hLower
          dsimp only at hLower
          have hRvMono : st.nextId ≤ st1.nextId ∧ ArenaExtends st.nextId st.arena st1.arena := by
            cases rv with
            | use o => exact lowerMirOperand_arena_monotone w numLocals st st1 o rNid hRv
            | binaryOp bop l r =>
              dsimp only [lowerMirRvalue] at hRv
              cases hBop : lowerMirBinOp (widthBits w) bop with
              | none => rw [hBop] at hRv; nomatch hRv
              | some _ =>
                rw [hBop] at hRv
                cases hL : lowerMirOperand w numLocals st l with
                | none => rw [hL] at hRv; nomatch hRv
                | some pL =>
                  cases pL with | mk lN sL =>
                  rw [hL] at hRv; dsimp only at hRv
                  cases hR : lowerMirOperand w numLocals sL r with
                  | none => rw [hR] at hRv; nomatch hRv
                  | some pR =>
                    cases pR with | mk rN sR =>
                    rw [hR] at hRv; dsimp only at hRv
                    dsimp only [allocLowerNode] at hRv
                    cases hN : Nat.blt sR.nextId 65535 with
                    | false => rw [hN] at hRv; nomatch hRv
                    | true =>
                      rw [hN] at hRv; injection hRv with hP; have hEq := congrArg Prod.snd hP; subst hEq
                      have m1 := lowerMirOperand_arena_monotone w numLocals st sL l lN hL
                      have m2 := lowerMirOperand_arena_monotone w numLocals sL sR r rN hR
                      exact ⟨Nat.le_trans (Nat.le_trans m1.1 m2.1) (Nat.le_succ _),
                        arenaExtends_trans (Nat.le_trans m1.1 m2.1)
                          (arenaExtends_trans m1.1 m1.2 m2.2)
                          (arenaExtends_set_at sR.arena _ ((nat_blt_iff _ _).1 hN))⟩
            | unaryOp uop o =>
              dsimp only [lowerMirRvalue] at hRv
              cases hUop : lowerMirUnOp (widthBits w) uop with
              | none => rw [hUop] at hRv; nomatch hRv
              | some _ =>
                rw [hUop] at hRv
                cases hO : lowerMirOperand w numLocals st o with
                | none => rw [hO] at hRv; nomatch hRv
                | some pO =>
                  cases pO with | mk xN sO =>
                  rw [hO] at hRv; dsimp only at hRv
                  dsimp only [allocLowerNode] at hRv
                  cases hN : Nat.blt sO.nextId 65535 with
                  | false => rw [hN] at hRv; nomatch hRv
                  | true =>
                    rw [hN] at hRv; injection hRv with hP; have hEq := congrArg Prod.snd hP; subst hEq
                    have m1 := lowerMirOperand_arena_monotone w numLocals st sO o xN hO
                    exact ⟨Nat.le_trans m1.1 (Nat.le_succ _),
                      arenaExtends_trans m1.1 m1.2
                        (arenaExtends_set_at sO.arena _ ((nat_blt_iff _ _).1 hN))⟩
            | cast _ _ _ => nomatch hRv
            | discriminant _ => nomatch hRv
            | useRetag _ => nomatch hRv
            | ref _ _ => nomatch hRv
            | addressOf _ _ => nomatch hRv
            | fakeAddressOf _ => nomatch hRv
            | aggregateTuple _ => nomatch hRv
            | aggregateArray _ _ => nomatch hRv
            | repeat_ _ _ _ => nomatch hRv
            | aggregateRangeTo _ _ => nomatch hRv
            | aggregateRangeFrom _ _ => nomatch hRv
            | aggregateRange _ _ _ => nomatch hRv
            | aggregateOption _ _ _ => nomatch hRv
            | aggregateStruct _ _ => nomatch hRv
            | aggregateAdtEnum _ _ _ => nomatch hRv
            | aggregateOrdering _ => nomatch hRv
            | unsupported => nomatch hRv
          cases hG : idxTrieGet st1.slotMap dst.localId with
          | none => rw [hG] at hLower; nomatch hLower
          | some sl =>
            rw [hG] at hLower
            cases sl with
            | dead => nomatch hLower
            | uninit => injection hLower with hEq; subst hEq; exact hRvMono
            | init _ => injection hLower with hEq; subst hEq; exact hRvMono
  | placeMention _ => nomatch hLower
  | unsupported => nomatch hLower

private theorem lowerMirStmts_arena_monotone (w : IntWidth) (numLocals : Nat) :
    ∀ (stmts : List StatementKind) (st st' : MirLowerState),
      lowerMirStmts w numLocals st stmts = some st' →
      st.nextId ≤ st'.nextId ∧ ArenaExtends st.nextId st.arena st'.arena
  | [], st, st', h => by
    injection h with hEq; subst hEq; exact ⟨Nat.le_refl _, arenaExtends_refl _ _⟩
  | s :: rest, st, st', h => by
    rw [lowerMirStmts_cons] at h
    cases h1 : lowerMirStmt w numLocals st s with
    | none => rw [h1] at h; nomatch h
    | some st1 =>
      rw [h1] at h
      have m1 := lowerMirStmt_arena_monotone w numLocals st st1 s h1
      have m2 := lowerMirStmts_arena_monotone w numLocals rest st1 st' h
      exact ⟨Nat.le_trans m1.1 m2.1, arenaExtends_trans m1.1 m1.2 m2.2⟩

private theorem lowerMirStmt_simulates (w : IntWidth) (body : Body)
    (env envFrz : Nat → Nat) (fullArena : IdxTrie CoreNode)
    (st st' : MirLowerState) (stmt : StatementKind)
    (frame : FrameState) (mem : MemoryState) (callerMem : CallerMemory)
    (hNumLt : body.locals.length < 65535)
    (hTys : allLocalsUnsignedInt w body.locals = true)
    (hWf : LowerStateWf body.locals.length st)
    (hLower : lowerMirStmt w body.locals.length st stmt = some st')
    (hExt' : ArenaExtends st'.nextId st'.arena fullArena)
    (hAllOk : AllNodesOkBelow env envFrz fullArena st'.nextId)
    (hMatch : MirSlotsMatch w env envFrz fullArena body.locals.length st frame.locals) :
    LowerStateWf body.locals.length st' ∧
    ∃ locals',
      evalStatement body frame mem callerMem stmt =
        .step { frames := [{ frame with stmtIdx := frame.stmtIdx + 1, locals := locals' }]
              , callerMem := callerMem, mem := mem } ∧
      MirSlotsMatch w env envFrz fullArena body.locals.length st' locals' := by
  cases stmt with
  | nop =>
    injection hLower with hEq; subst hEq
    exact ⟨hWf, frame.locals, rfl, hMatch⟩
  | storageLive id =>
    dsimp only [lowerMirStmt] at hLower
    cases hLt : Nat.blt id body.locals.length with
    | false => rw [hLt] at hLower; nomatch hLower
    | true =>
      rw [hLt] at hLower
      have hidLt : id < body.locals.length := (nat_blt_iff _ _).1 hLt
      injection hLower with hEq; subst hEq
      have hOld : ∃ old, Trusted.MirSemantics.getElem? frame.locals id = some old ∧
          (old = .dead ∨ old = .immediate none ∨ ∃ v, old = .immediate (some v)) := by
        have hm := hMatch.2 id hidLt
        cases hG : idxTrieGet st.slotMap id with
        | none => rw [hG] at hm; exact False.elim hm
        | some sl =>
          rw [hG] at hm
          cases sl with
          | dead => exact ⟨.dead, hm, Or.inl rfl⟩
          | uninit => exact ⟨.immediate none, hm, Or.inr (Or.inl rfl)⟩
          | init _ =>
            let ⟨v, _, hLoc⟩ := hm
            exact ⟨.immediate (some (mirScalarOfNat w v)), hLoc, Or.inr (Or.inr ⟨_, rfl⟩)⟩
      let ⟨old, hOldGet, hOldKind⟩ := hOld
      have hDealloc : deallocateLocal mem old = .ok mem := by
        cases hOldKind with
        | inl h => rw [h]; rfl
        | inr h => cases h with | inl h1 => rw [h1]; rfl | inr h2 => let ⟨v, hv⟩ := h2; rw [hv]; rfl
      let ⟨locals', hSet⟩ := setElem?_exists_of_lt frame.locals id (liveUninitSlot (.int w false))
        (by rw [hMatch.1]; exact hidLt)
      have hWf' : LowerStateWf body.locals.length
          { st with slotMap := idxTrieSet st.slotMap id .uninit } := by
        refine ⟨hWf.1, fun i hi => ?_⟩
        cases hEq : Nat.beq id i with
        | true => rw [← nat_eq_of_beq hEq, idxTrieGet_set_same]; exact ⟨.uninit, rfl, True.intro⟩
        | false =>
          have hNe : id ≠ i := fun h => by rw [h, nat_beq_refl] at hEq; nomatch hEq
          rw [idxTrieGet_set_other st.slotMap (Nat.lt_trans hidLt hNumLt)
                (Nat.lt_trans hi hNumLt) hNe]
          exact hWf.2 i hi
      have hMatch' : MirSlotsMatch w env envFrz fullArena body.locals.length
          { st with slotMap := idxTrieSet st.slotMap id .uninit } locals' := by
        refine ⟨(setElem?_length frame.locals id _ locals' hSet).trans hMatch.1, fun i hi => ?_⟩
        cases hEq : Nat.beq id i with
        | true =>
          rw [← nat_eq_of_beq hEq, idxTrieGet_set_same]
          exact getElem?_setElem?_same frame.locals id _ locals' hSet
        | false =>
          have hNe : id ≠ i := fun h => by rw [h, nat_beq_refl] at hEq; nomatch hEq
          rw [idxTrieGet_set_other st.slotMap (Nat.lt_trans hidLt hNumLt)
                (Nat.lt_trans hi hNumLt) hNe]
          have hOldI := hMatch.2 i hi
          cases hGi : idxTrieGet st.slotMap i with
          | none => rw [hGi] at hOldI; exact hOldI
          | some sl =>
            rw [hGi] at hOldI
            cases sl with
            | dead => exact (getElem?_setElem?_other frame.locals id i _ locals' hNe hSet).trans hOldI
            | uninit => exact (getElem?_setElem?_other frame.locals id i _ locals' hNe hSet).trans hOldI
            | init k =>
              let ⟨vk, hvk1, hvk2⟩ := hOldI
              exact ⟨vk, hvk1, (getElem?_setElem?_other frame.locals id i _ locals' hNe hSet).trans hvk2⟩
      refine ⟨hWf', locals', ?_, hMatch'⟩
      dsimp only [evalStatement]
      rw [getElem?_allLocalsUnsignedInt w body.locals id hTys hidLt, hOldGet]
      dsimp only
      rw [hSet]
      dsimp only
      rw [hDealloc]
  | storageDead id =>
    dsimp only [lowerMirStmt] at hLower
    cases hZ : Nat.beq id 0 with
    | true => rw [hZ] at hLower; nomatch hLower
    | false =>
      rw [hZ] at hLower
      cases hLt : Nat.blt id body.locals.length with
      | false => rw [hLt] at hLower; nomatch hLower
      | true =>
        rw [hLt] at hLower
        have hidLt : id < body.locals.length := (nat_blt_iff _ _).1 hLt
        injection hLower with hEq; subst hEq
        have hOld : ∃ old, Trusted.MirSemantics.getElem? frame.locals id = some old ∧
            (old = .dead ∨ old = .immediate none ∨ ∃ v, old = .immediate (some v)) := by
          have hm := hMatch.2 id hidLt
          cases hG : idxTrieGet st.slotMap id with
          | none => rw [hG] at hm; exact False.elim hm
          | some sl =>
            rw [hG] at hm
            cases sl with
            | dead => exact ⟨.dead, hm, Or.inl rfl⟩
            | uninit => exact ⟨.immediate none, hm, Or.inr (Or.inl rfl)⟩
            | init _ =>
              let ⟨v, _, hLoc⟩ := hm
              exact ⟨.immediate (some (mirScalarOfNat w v)), hLoc, Or.inr (Or.inr ⟨_, rfl⟩)⟩
        let ⟨old, hOldGet, hOldKind⟩ := hOld
        have hDealloc : deallocateLocal mem old = .ok mem := by
          cases hOldKind with
          | inl h => rw [h]; rfl
          | inr h => cases h with | inl h1 => rw [h1]; rfl | inr h2 => let ⟨v, hv⟩ := h2; rw [hv]; rfl
        let ⟨locals', hSet⟩ := setElem?_exists_of_lt frame.locals id .dead
          (by rw [hMatch.1]; exact hidLt)
        have hWf' : LowerStateWf body.locals.length
            { st with slotMap := idxTrieSet st.slotMap id .dead } := by
          refine ⟨hWf.1, fun i hi => ?_⟩
          cases hEq : Nat.beq id i with
          | true => rw [← nat_eq_of_beq hEq, idxTrieGet_set_same]; exact ⟨.dead, rfl, True.intro⟩
          | false =>
            have hNe : id ≠ i := fun h => by rw [h, nat_beq_refl] at hEq; nomatch hEq
            rw [idxTrieGet_set_other st.slotMap (Nat.lt_trans hidLt hNumLt)
                  (Nat.lt_trans hi hNumLt) hNe]
            exact hWf.2 i hi
        have hMatch' : MirSlotsMatch w env envFrz fullArena body.locals.length
            { st with slotMap := idxTrieSet st.slotMap id .dead } locals' := by
          refine ⟨(setElem?_length frame.locals id _ locals' hSet).trans hMatch.1, fun i hi => ?_⟩
          cases hEq : Nat.beq id i with
          | true =>
            rw [← nat_eq_of_beq hEq, idxTrieGet_set_same]
            exact getElem?_setElem?_same frame.locals id _ locals' hSet
          | false =>
            have hNe : id ≠ i := fun h => by rw [h, nat_beq_refl] at hEq; nomatch hEq
            rw [idxTrieGet_set_other st.slotMap (Nat.lt_trans hidLt hNumLt)
                  (Nat.lt_trans hi hNumLt) hNe]
            have hOldI := hMatch.2 i hi
            cases hGi : idxTrieGet st.slotMap i with
            | none => rw [hGi] at hOldI; exact hOldI
            | some sl =>
              rw [hGi] at hOldI
              cases sl with
              | dead => exact (getElem?_setElem?_other frame.locals id i _ locals' hNe hSet).trans hOldI
              | uninit => exact (getElem?_setElem?_other frame.locals id i _ locals' hNe hSet).trans hOldI
              | init k =>
                let ⟨vk, hvk1, hvk2⟩ := hOldI
                exact ⟨vk, hvk1, (getElem?_setElem?_other frame.locals id i _ locals' hNe hSet).trans hvk2⟩
        refine ⟨hWf', locals', ?_, hMatch'⟩
        dsimp only [evalStatement]
        rw [ite_bool_false hZ]
        rw [hOldGet]
        dsimp only
        rw [hSet]
        dsimp only
        rw [hDealloc]
  | assign dst rv =>
    dsimp only [lowerMirStmt] at hLower
    cases hProj : dst.projection with
    | cons _ _ => rw [hProj] at hLower; nomatch hLower
    | nil =>
      rw [hProj] at hLower
      cases hLt : Nat.blt dst.localId body.locals.length with
      | false => rw [hLt] at hLower; nomatch hLower
      | true =>
        rw [hLt] at hLower
        have hdstLt : dst.localId < body.locals.length := (nat_blt_iff _ _).1 hLt
        cases hRv : lowerMirRvalue w body.locals.length st rv with
        | none => rw [hRv] at hLower; nomatch hLower
        | some pRv =>
          cases pRv with | mk resNid st1 =>
          rw [hRv] at hLower
          dsimp only at hLower
          cases hGdst : idxTrieGet st1.slotMap dst.localId with
          | none => rw [hGdst] at hLower; nomatch hLower
          | some sl =>
            rw [hGdst] at hLower
            have hStEq : { st1 with slotMap := idxTrieSet st1.slotMap dst.localId (.init resNid) } = st' ∧
                (sl = .uninit ∨ ∃ k, sl = .init k) := by
              cases sl with
              | dead => nomatch hLower
              | uninit => injection hLower with hE; exact ⟨hE, Or.inl rfl⟩
              | init k => injection hLower with hE; exact ⟨hE, Or.inr ⟨k, rfl⟩⟩
            let ⟨hSt', hSlLive⟩ := hStEq
            subst hSt'
            let ⟨_, _, hWf1, hResNid, vRes, locals1, hEvRes, hEvalRv, hM1⟩ := lowerMirRvalue_simulates w body env envFrz fullArena
              st st1 rv resNid frame.locals mem hNumLt hTys hWf hRv hExt' hAllOk hMatch
            have hDstImm : ∃ optV, Trusted.MirSemantics.getElem? locals1 dst.localId = some (.immediate optV) := by
              have hMd := hM1.2 dst.localId hdstLt
              rw [hGdst] at hMd
              cases hSlLive with
              | inl hU => rw [hU] at hMd; exact ⟨none, hMd⟩
              | inr hI =>
                let ⟨k, hk⟩ := hI; rw [hk] at hMd
                let ⟨vk, _, hLoc⟩ := hMd; exact ⟨some (mirScalarOfNat w vk), hLoc⟩
            let ⟨optV, hDstGet⟩ := hDstImm
            let ⟨locals2, hSet2⟩ := setElem?_exists_of_lt locals1 dst.localId (.immediate (some (mirScalarOfNat w vRes)))
              (by rw [hM1.1]; exact hdstLt)
            have hWf' : LowerStateWf body.locals.length
                { st1 with slotMap := idxTrieSet st1.slotMap dst.localId (.init resNid) } := by
              refine ⟨hWf1.1, fun i hi => ?_⟩
              cases hEq : Nat.beq dst.localId i with
              | true =>
                rw [← nat_eq_of_beq hEq, idxTrieGet_set_same]
                exact ⟨.init resNid, rfl, hResNid⟩
              | false =>
                have hNe : dst.localId ≠ i := fun h => by rw [h, nat_beq_refl] at hEq; nomatch hEq
                rw [idxTrieGet_set_other st1.slotMap (Nat.lt_trans hdstLt hNumLt)
                      (Nat.lt_trans hi hNumLt) hNe]
                exact hWf1.2 i hi
            have hMatch' : MirSlotsMatch w env envFrz fullArena body.locals.length
                { st1 with slotMap := idxTrieSet st1.slotMap dst.localId (.init resNid) } locals2 := by
              refine ⟨(setElem?_length locals1 dst.localId _ locals2 hSet2).trans hM1.1,
                fun i hi => ?_⟩
              cases hEq : Nat.beq dst.localId i with
              | true =>
                rw [← nat_eq_of_beq hEq, idxTrieGet_set_same]
                exact ⟨vRes, hEvRes, getElem?_setElem?_same locals1 dst.localId _ locals2 hSet2⟩
              | false =>
                have hNe : dst.localId ≠ i := fun h => by rw [h, nat_beq_refl] at hEq; nomatch hEq
                rw [idxTrieGet_set_other st1.slotMap (Nat.lt_trans hdstLt hNumLt)
                      (Nat.lt_trans hi hNumLt) hNe]
                have hOldI := hM1.2 i hi
                cases hGi : idxTrieGet st1.slotMap i with
                | none => rw [hGi] at hOldI; exact hOldI
                | some sl' =>
                  rw [hGi] at hOldI
                  cases sl' with
                  | dead => exact (getElem?_setElem?_other locals1 dst.localId i _ locals2 hNe hSet2).trans hOldI
                  | uninit => exact (getElem?_setElem?_other locals1 dst.localId i _ locals2 hNe hSet2).trans hOldI
                  | init k =>
                    let ⟨vk, hvk1, hvk2⟩ := hOldI
                    exact ⟨vk, hvk1, (getElem?_setElem?_other locals1 dst.localId i _ locals2 hNe hSet2).trans hvk2⟩
            refine ⟨hWf', locals2, ?_, hMatch'⟩
            dsimp only [evalStatement]
            rw [hProj]
            dsimp only [List.isEmpty]
            rw [getElem?_allLocalsUnsignedInt w body.locals dst.localId hTys hdstLt]
            dsimp only
            rw [hEvalRv]
            dsimp only
            dsimp only [writePlace]
            have hCheck : (!checkVal (mirScalarOfNat w vRes) (.int w false)) = false := by
              rw [mirScalarOfNat_checkVal]
              rfl
            rw [ite_bool_false hCheck]
            rw [hDstGet]
            dsimp only
            rw [hSet2]
            rfl
  | placeMention _ => nomatch hLower
  | unsupported => nomatch hLower

private theorem lowerMirStmts_reach (w : IntWidth) (body : Body) (bb0 : BasicBlock)
    (env envFrz : Nat → Nat) (fullArena : IdxTrie CoreNode)
    (hBb0 : body.basicBlocks = [bb0])
    (hNumLt : body.locals.length < 65535)
    (hTys : allLocalsUnsignedInt w body.locals = true) :
    ∀ (pre suf : List StatementKind) (st stEnd : MirLowerState) (locals : List LocalSlot),
      bb0.statements = pre ++ suf →
      LowerStateWf body.locals.length st →
      lowerMirStmts w body.locals.length st suf = some stEnd →
      ArenaExtends stEnd.nextId stEnd.arena fullArena →
      AllNodesOkBelow env envFrz fullArena stEnd.nextId →
      MirSlotsMatch w env envFrz fullArena body.locals.length st locals →
      ∃ localsEnd,
        Reach body (mkState 0 pre.length locals)
          (mkState 0 (pre.length + suf.length) localsEnd) ∧
        MirSlotsMatch w env envFrz fullArena body.locals.length stEnd localsEnd
  | pre, [], st, stEnd, locals, _, _, hLow, _, _, hM => by
    injection hLow with hEq; subst hEq
    dsimp only [List.length]
    rw [Nat.add_zero]
    exact ⟨locals, .refl, hM⟩
  | pre, stmt :: rest, st, stEnd, locals, hStmts, hWf, hLow, hExtEnd, hAllOk, hM => by
    rw [lowerMirStmts_cons] at hLow
    cases hS1 : lowerMirStmt w body.locals.length st stmt with
    | none => rw [hS1] at hLow; nomatch hLow
    | some st1 =>
      rw [hS1] at hLow
      have hRestMono := lowerMirStmts_arena_monotone w body.locals.length rest st1 stEnd hLow
      have hExt1 : ArenaExtends st1.nextId st1.arena fullArena :=
        arenaExtends_trans hRestMono.1 hRestMono.2 hExtEnd
      have hOk1 : AllNodesOkBelow env envFrz fullArena st1.nextId :=
        fun nid hNid => hAllOk nid (Nat.lt_of_lt_of_le hNid hRestMono.1)
      let ⟨hWf1, locals1, hEvalS, hM1⟩ := lowerMirStmt_simulates w body env envFrz fullArena st st1 stmt
        ⟨0, 0, pre.length, locals, none, none, none⟩ entryMemory ⟨[]⟩
        hNumLt hTys hWf hS1 hExt1 hOk1 hM
      have hStep :
          evalStep (bodyProg body) 0 (mkState 0 pre.length locals) =
            .step (mkState 0 (pre.length + 1) locals1) := by
        dsimp only [evalStep, activeFrameBody, bodyProg, mkState, Trusted.MirSemantics.getElem?]
        rw [hBb0]
        dsimp only [Trusted.MirSemantics.getElem?]
        rw [hStmts]
        have hGetS : Trusted.MirSemantics.getElem? (pre ++ stmt :: rest) pre.length = some stmt := by
          have h := getElem?_append_right pre (stmt :: rest) 0
          rw [Nat.add_zero] at h
          exact h
        rw [hGetS]
        dsimp only
        rw [hEvalS]
        rfl
      have hStmts' : bb0.statements = (pre ++ [stmt]) ++ rest := by
        rw [hStmts, List.append_assoc]; rfl
      have hPreLen : (pre ++ [stmt]).length = pre.length + 1 := by
        rw [List.length_append]; rfl
      let ⟨localsEnd, hReachRest, hMEnd⟩ := lowerMirStmts_reach w body bb0 env envFrz fullArena hBb0 hNumLt hTys
        (pre ++ [stmt]) rest st1 stEnd locals1 hStmts' hWf1 hLow hExtEnd hAllOk hM1
      rw [hPreLen] at hReachRest
      have hLenEq : pre.length + 1 + rest.length = pre.length + (stmt :: rest).length := by
        dsimp only [List.length]
        rw [Nat.add_assoc, Nat.add_comm 1 rest.length]
      rw [hLenEq] at hReachRest
      exact ⟨localsEnd, reach_prepend hStep hReachRest, hMEnd⟩

private theorem initMirLowerState_matches (w : IntWidth) (body : Body)
    (bb0 : BasicBlock) (env envFrz : Nat → Nat) (fullArena : IdxTrie CoreNode)
    (hBb0 : body.basicBlocks = [bb0])
    (hNumLt : body.locals.length < 65535)
    (hTys : allLocalsUnsignedInt w body.locals = true)
    (st0 : MirLowerState)
    (hInit : initMirLowerState w body.argumentCount bb0.statements body.locals = some st0)
    (hExt0 : ArenaExtends st0.nextId st0.arena fullArena) :
    LowerStateWf body.locals.length st0 ∧
    MirSlotsMatch w env envFrz fullArena body.locals.length st0
      (initLocalsLoop body (mirScalarArgs w body.argumentCount env) 0 body.locals) := by
  -- Prove generalized loop invariant over prefix length `k`
  have hGen :
      ∀ (rem : List MirTy) (k : Nat) (stCur stOut : MirLowerState) (accLocs : List LocalSlot),
        k + rem.length = body.locals.length →
        allLocalsUnsignedInt w rem = true →
        stCur.nextId ≤ 65535 →
        (∀ i, i < k →
          ∃ s, idxTrieGet stCur.slotMap i = some s ∧
            match s with | .dead => True | .uninit => True | .init nid => nid < stCur.nextId) →
        accLocs.length = k →
        (∀ i, i < k →
          match idxTrieGet stCur.slotMap i with
          | none => False
          | some .dead => Trusted.MirSemantics.getElem? accLocs i = some .dead
          | some .uninit => Trusted.MirSemantics.getElem? accLocs i = some (.immediate none)
          | some (.init nid) =>
            ∃ v, evalCoreNodeWithOracle env envFrz fullArena nid = .ok v ∧
                 Trusted.MirSemantics.getElem? accLocs i = some (.immediate (some (mirScalarOfNat w v)))) →
        (List.foldl
          (fun (acc : Nat × Option MirLowerState) _ty =>
            let idx := acc.1
            match acc.2 with
            | none => (idx + 1, none)
            | some st =>
              if Nat.beq idx 0 then
                (idx + 1, some { st with slotMap := idxTrieSet st.slotMap idx .uninit })
              else if Nat.ble idx body.argumentCount then
                match allocLowerNode st { op := CoreOp.var (widthBits w) (idx - 1), args := [] } with
                | none => (idx + 1, none)
                | some (nid, st1) =>
                  (idx + 1, some { st1 with slotMap := idxTrieSet st1.slotMap idx (.init nid) })
              else if stmtsHaveStorageMarker idx bb0.statements then
                (idx + 1, some { st with slotMap := idxTrieSet st.slotMap idx .dead })
              else
                (idx + 1, some { st with slotMap := idxTrieSet st.slotMap idx .uninit }))
          (k, some stCur) rem).2 = some stOut →
        ArenaExtends stOut.nextId stOut.arena fullArena →
        LowerStateWf body.locals.length stOut ∧
        MirSlotsMatch w env envFrz fullArena body.locals.length stOut
          (accLocs ++ initLocalsLoop body (mirScalarArgs w body.argumentCount env) k rem) := by
    intro rem
    induction rem with
    | nil =>
      intro k stCur stOut accLocs hLen _ hNextLe hWfK hAccLen hMatchK hFold _
      dsimp only [List.foldl, initLocalsLoop] at hFold
      dsimp only [List.foldl, initLocalsLoop]
      injection hFold with hEq; subst hEq
      dsimp only [List.length] at hLen
      rw [Nat.add_zero] at hLen; subst hLen
      rw [List.append_nil]
      exact ⟨⟨hNextLe, hWfK⟩, ⟨hAccLen, hMatchK⟩⟩
    | cons ty rest ih =>
      intro k stCur stOut accLocs hLen hAllRem hNextLe hWfK hAccLen hMatchK hFold hExtOut
      dsimp only [allLocalsUnsignedInt, List.foldr] at hAllRem
      have hTyEq : ty = .int w false := eq_int_unsigned_of_isUnsignedIntTy (bool_and_left hAllRem)
      have hAllRest : allLocalsUnsignedInt w rest = true := bool_and_right hAllRem
      have hkLt : k < body.locals.length := by
        rw [← hLen]
        dsimp only [List.length]
        exact Nat.lt_of_lt_of_le (Nat.lt_succ_self k)
          (Nat.add_le_add_left (Nat.succ_le_succ (Nat.zero_le rest.length)) k)
      have hk65 : k < 65535 := Nat.lt_trans hkLt hNumLt
      have hLenNext : (k + 1) + rest.length = body.locals.length := by
        rw [Nat.add_assoc, Nat.add_comm 1 rest.length]; exact hLen
      -- Helper for foldl monotonicity of nextId and arena
      have hFoldMono : ∀ (xs : List MirTy) (j : Nat) (sA sB : MirLowerState),
          (List.foldl
            (fun (acc : Nat × Option MirLowerState) _ty =>
              let idx := acc.1
              match acc.2 with
              | none => (idx + 1, none)
              | some st =>
                if Nat.beq idx 0 then
                  (idx + 1, some { st with slotMap := idxTrieSet st.slotMap idx .uninit })
                else if Nat.ble idx body.argumentCount then
                  match allocLowerNode st { op := CoreOp.var (widthBits w) (idx - 1), args := [] } with
                  | none => (idx + 1, none)
                  | some (nid, st1) =>
                    (idx + 1, some { st1 with slotMap := idxTrieSet st1.slotMap idx (.init nid) })
                else if stmtsHaveStorageMarker idx bb0.statements then
                  (idx + 1, some { st with slotMap := idxTrieSet st.slotMap idx .dead })
                else
                  (idx + 1, some { st with slotMap := idxTrieSet st.slotMap idx .uninit }))
            (j, some sA) xs).2 = some sB →
          sA.nextId ≤ sB.nextId ∧ ArenaExtends sA.nextId sA.arena sB.arena := by
        intro xs
        induction xs with
        | nil =>
          intro j sA sB hF; injection hF with hE; subst hE
          exact ⟨Nat.le_refl _, arenaExtends_refl _ _⟩
        | cons _ ys ihy =>
          intro j sA sB hF
          dsimp only [List.foldl] at hF
          cases hZ : Nat.beq j 0 with
          | true => rw [ite_bool_true hZ] at hF; exact ihy (j + 1) { sA with slotMap := idxTrieSet sA.slotMap j .uninit } sB hF
          | false =>
            rw [ite_bool_false hZ] at hF
            cases hA : Nat.ble j body.argumentCount with
            | true =>
              rw [ite_bool_true hA] at hF
              dsimp only [allocLowerNode] at hF
              cases hN : Nat.blt sA.nextId 65535 with
              | false =>
                rw [hN] at hF; dsimp only at hF
                apply False.elim
                have hNone : ∀ (f : Nat × Option MirLowerState → MirTy → Nat × Option MirLowerState),
                    (∀ m a, f (m, none) a = (m + 1, none)) →
                    ∀ (zs : List MirTy) (m : Nat), (List.foldl f (m, none) zs).2 = none := by
                  intro f hf zs
                  induction zs with
                  | nil => intro _; rfl
                  | cons a _ ihz => intro m; dsimp only [List.foldl]; rw [hf m a]; exact ihz (m + 1)
                rw [hNone _ (fun _ _ => rfl) ys (j + 1)] at hF; nomatch hF
              | true =>
                rw [hN] at hF; dsimp only at hF
                have mRest := ihy (j + 1) { arena := idxTrieSet sA.arena sA.nextId { op := CoreOp.var (widthBits w) (j - 1), args := [] }, nextId := sA.nextId + 1, slotMap := idxTrieSet sA.slotMap j (.init sA.nextId) } sB hF
                exact ⟨Nat.le_trans (Nat.le_succ _) mRest.1,
                  arenaExtends_trans (Nat.le_succ _)
                    (arenaExtends_set_at sA.arena _ ((nat_blt_iff _ _).1 hN)) mRest.2⟩
            | false =>
              rw [ite_bool_false hA] at hF
              cases hM : stmtsHaveStorageMarker j bb0.statements with
              | true => rw [ite_bool_true hM] at hF; exact ihy (j + 1) { sA with slotMap := idxTrieSet sA.slotMap j .dead } sB hF
              | false => rw [ite_bool_false hM] at hF; exact ihy (j + 1) { sA with slotMap := idxTrieSet sA.slotMap j .uninit } sB hF
      -- Step helper: preserve `accLocs ++ [slot]` lookup for `i < k` vs `i = k`
      have hAppendGet : ∀ (slot : LocalSlot) (i : Nat),
          (i < k → Trusted.MirSemantics.getElem? (accLocs ++ [slot]) i = Trusted.MirSemantics.getElem? accLocs i) ∧
          Trusted.MirSemantics.getElem? (accLocs ++ [slot]) k = some slot := by
        intro slot i
        refine ⟨?_, ?_⟩
        · intro hi
          have hPref : ∀ (xs ys : List LocalSlot) (m : Nat), m < xs.length →
              Trusted.MirSemantics.getElem? (xs ++ ys) m = Trusted.MirSemantics.getElem? xs m := by
            intro xs; induction xs with
            | nil => intro _ _ hm; exact absurd hm (Nat.not_lt_zero _)
            | cons _ _ ihx =>
              intro ys m hm
              cases m with
              | zero => rfl
              | succ m' => exact ihx ys m' (Nat.lt_of_succ_lt_succ hm)
          exact hPref accLocs [slot] i (by rw [hAccLen]; exact hi)
        · have h := getElem?_append_right accLocs [slot] 0
          rw [hAccLen, Nat.add_zero] at h
          exact h
      dsimp only [List.foldl, initLocalsLoop] at hFold
      dsimp only [List.foldl, initLocalsLoop]
      have hAssoc : ∀ (sl : LocalSlot) (tail : List LocalSlot),
          accLocs ++ sl :: tail = (accLocs ++ [sl]) ++ tail := by
        intro sl tail; rw [List.append_assoc]; rfl
      cases hZ : Nat.beq k 0 with
      | true =>
        rw [ite_bool_true hZ] at hFold; rw [ite_bool_true rfl]
        rw [hTyEq, hAssoc]
        dsimp only [liveUninitSlot]
        let hStNext : MirLowerState := { stCur with slotMap := idxTrieSet stCur.slotMap k .uninit }
        apply ih (k + 1) hStNext stOut (accLocs ++ [LocalSlot.immediate none]) hLenNext hAllRest hNextLe
        · intro i hi
          cases Nat.lt_or_ge i k with
          | inl hiK =>
            have hNe : k ≠ i := fun h => Nat.ne_of_lt hiK h.symm
            rw [idxTrieGet_set_other stCur.slotMap hk65 (Nat.lt_trans hiK hk65) hNe]
            exact hWfK i hiK
          | inr hiGe =>
            have hEq : i = k := Nat.le_antisymm (Nat.le_of_lt_succ hi) hiGe
            rw [hEq, idxTrieGet_set_same]; exact ⟨.uninit, rfl, True.intro⟩
        · rw [List.length_append, hAccLen]; rfl
        · intro i hi
          cases Nat.lt_or_ge i k with
          | inl hiK =>
            have hNe : k ≠ i := fun h => Nat.ne_of_lt hiK h.symm
            rw [idxTrieGet_set_other stCur.slotMap hk65 (Nat.lt_trans hiK hk65) hNe]
            have hm := hMatchK i hiK
            cases hGi : idxTrieGet stCur.slotMap i with
            | none => rw [hGi] at hm; exact hm
            | some sl =>
              rw [hGi] at hm
              cases sl with
              | dead => exact ((hAppendGet _ i).1 hiK).trans hm
              | uninit => exact ((hAppendGet _ i).1 hiK).trans hm
              | init nid =>
                let ⟨v, hv1, hv2⟩ := hm
                exact ⟨v, hv1, ((hAppendGet _ i).1 hiK).trans hv2⟩
          | inr hiGe =>
            have hEq : i = k := Nat.le_antisymm (Nat.le_of_lt_succ hi) hiGe
            rw [hEq, idxTrieGet_set_same]; exact (hAppendGet _ k).2
        · exact hFold
        · exact hExtOut
      | false =>
        rw [ite_bool_false hZ] at hFold; rw [ite_bool_false rfl]
        cases hArg : Nat.ble k body.argumentCount with
        | true =>
          rw [ite_bool_true hArg] at hFold; rw [ite_bool_true rfl]
          have hkPos : 0 < k := by
            cases k with | zero => nomatch hZ | succ _ => exact Nat.zero_lt_succ _
          have hkArgLt : k - 1 < body.argumentCount := by
            have hkLe := (nat_ble_iff k body.argumentCount).1 hArg
            cases k with
            | zero => nomatch hkPos
            | succ k' => exact hkLe
          have hGetArg :
              Trusted.MirSemantics.getElem? (mirScalarArgs w body.argumentCount env) (k - 1) =
                some (mirScalarOfNat w (env (k - 1))) := by
            dsimp only [mirScalarArgs]
            have h := getElem?_mirScalarArgsAux w env body.argumentCount 0 (k - 1) hkArgLt
            rw [Nat.zero_add] at h
            exact h
          rw [hGetArg, hAssoc]
          dsimp only [allocLowerNode] at hFold
          cases hN : Nat.blt stCur.nextId 65535 with
          | false =>
            rw [hN] at hFold; dsimp only at hFold
            apply False.elim
            have hNone : ∀ (f : Nat × Option MirLowerState → MirTy → Nat × Option MirLowerState),
                (∀ m a, f (m, none) a = (m + 1, none)) →
                ∀ (zs : List MirTy) (m : Nat), (List.foldl f (m, none) zs).2 = none := by
              intro f hf zs
              induction zs with
              | nil => intro _; rfl
              | cons a _ ihz => intro m; dsimp only [List.foldl]; rw [hf m a]; exact ihz (m + 1)
            rw [hNone _ (fun _ _ => rfl) rest (k + 1)] at hFold; nomatch hFold
          | true =>
            rw [hN] at hFold; dsimp only at hFold
            have hNextLt : stCur.nextId < 65535 := (nat_blt_iff _ _).1 hN
            let stNext : MirLowerState :=
              { arena := idxTrieSet stCur.arena stCur.nextId
                  { op := CoreOp.var (widthBits w) (k - 1), args := [] }
              , nextId := stCur.nextId + 1
              , slotMap := idxTrieSet stCur.slotMap k (.init stCur.nextId) }
            have hMonoRest := hFoldMono rest (k + 1) stNext stOut hFold
            have hExtNext : ArenaExtends stNext.nextId stNext.arena fullArena :=
              arenaExtends_trans hMonoRest.1 hMonoRest.2 hExtOut
            have hGetVar :
                idxTrieGet fullArena stCur.nextId =
                  some { op := CoreOp.var (widthBits w) (k - 1), args := [] } := by
              rw [hExtNext stCur.nextId (Nat.lt_succ_self stCur.nextId), idxTrieGet_set_same]
            have hEvVar :
                evalCoreNodeWithOracle env envFrz fullArena stCur.nextId =
                  .ok (wordW (widthBits w) (env (k - 1))) := by
              rw [evalCoreNodeWithOracle_arity0 env envFrz fullArena stCur.nextId _ hGetVar]
              rfl
            apply ih (k + 1) stNext stOut
              (accLocs ++ [LocalSlot.immediate (some (mirScalarOfNat w (env (k - 1))))])
              hLenNext hAllRest hNextLt
            · intro i hi
              cases Nat.lt_or_ge i k with
              | inl hiK =>
                have hNe : k ≠ i := fun h => Nat.ne_of_lt hiK h.symm
                rw [idxTrieGet_set_other stCur.slotMap hk65 (Nat.lt_trans hiK hk65) hNe]
                let ⟨s, hs1, hs2⟩ := hWfK i hiK
                refine ⟨s, hs1, ?_⟩
                cases s with
                | dead => exact True.intro
                | uninit => exact True.intro
                | init nid => exact Nat.lt_trans hs2 (Nat.lt_succ_self stCur.nextId)
              | inr hiGe =>
                have hEq : i = k := Nat.le_antisymm (Nat.le_of_lt_succ hi) hiGe
                rw [hEq, idxTrieGet_set_same]
                exact ⟨.init stCur.nextId, rfl, Nat.lt_succ_self stCur.nextId⟩
            · rw [List.length_append, hAccLen]; rfl
            · intro i hi
              cases Nat.lt_or_ge i k with
              | inl hiK =>
                have hNe : k ≠ i := fun h => Nat.ne_of_lt hiK h.symm
                rw [idxTrieGet_set_other stCur.slotMap hk65 (Nat.lt_trans hiK hk65) hNe]
                have hm := hMatchK i hiK
                cases hGi : idxTrieGet stCur.slotMap i with
                | none => rw [hGi] at hm; exact hm
                | some sl =>
                  rw [hGi] at hm
                  cases sl with
                  | dead => exact ((hAppendGet _ i).1 hiK).trans hm
                  | uninit => exact ((hAppendGet _ i).1 hiK).trans hm
                  | init nid =>
                    let ⟨v, hv1, hv2⟩ := hm
                    exact ⟨v, hv1, ((hAppendGet _ i).1 hiK).trans hv2⟩
              | inr hiGe =>
                have hEq : i = k := Nat.le_antisymm (Nat.le_of_lt_succ hi) hiGe
                rw [hEq, idxTrieGet_set_same]
                refine ⟨wordW (widthBits w) (env (k - 1)), hEvVar, ?_⟩
                rw [mirScalarOfNat_wordW]
                exact (hAppendGet _ k).2
            · exact hFold
            · exact hExtOut
        | false =>
          rw [ite_bool_false hArg] at hFold; rw [ite_bool_false rfl]
          have hStorEq : hasStorageAnnotation body k = stmtsHaveStorageMarker k bb0.statements := by
            dsimp only [hasStorageAnnotation]
            rw [hBb0]
            dsimp only [List.any]
            rw [Bool.or_false, stmtsHaveStorageMarker_eq]
          rw [hStorEq]
          cases hM : stmtsHaveStorageMarker k bb0.statements with
          | true =>
            rw [ite_bool_true hM] at hFold; rw [ite_bool_true rfl]
            rw [hAssoc]
            apply ih (k + 1) { stCur with slotMap := idxTrieSet stCur.slotMap k .dead }
              stOut (accLocs ++ [LocalSlot.dead]) hLenNext hAllRest hNextLe
            · intro i hi
              cases Nat.lt_or_ge i k with
              | inl hiK =>
                have hNe : k ≠ i := fun h => Nat.ne_of_lt hiK h.symm
                rw [idxTrieGet_set_other stCur.slotMap hk65 (Nat.lt_trans hiK hk65) hNe]
                exact hWfK i hiK
              | inr hiGe =>
                have hEq : i = k := Nat.le_antisymm (Nat.le_of_lt_succ hi) hiGe
                rw [hEq, idxTrieGet_set_same]; exact ⟨.dead, rfl, True.intro⟩
            · rw [List.length_append, hAccLen]; rfl
            · intro i hi
              cases Nat.lt_or_ge i k with
              | inl hiK =>
                have hNe : k ≠ i := fun h => Nat.ne_of_lt hiK h.symm
                rw [idxTrieGet_set_other stCur.slotMap hk65 (Nat.lt_trans hiK hk65) hNe]
                have hm := hMatchK i hiK
                cases hGi : idxTrieGet stCur.slotMap i with
                | none => rw [hGi] at hm; exact hm
                | some sl =>
                  rw [hGi] at hm
                  cases sl with
                  | dead => exact ((hAppendGet _ i).1 hiK).trans hm
                  | uninit => exact ((hAppendGet _ i).1 hiK).trans hm
                  | init nid =>
                    let ⟨v, hv1, hv2⟩ := hm
                    exact ⟨v, hv1, ((hAppendGet _ i).1 hiK).trans hv2⟩
              | inr hiGe =>
                have hEq : i = k := Nat.le_antisymm (Nat.le_of_lt_succ hi) hiGe
                rw [hEq, idxTrieGet_set_same]; exact (hAppendGet _ k).2
            · exact hFold
            · exact hExtOut
          | false =>
            rw [ite_bool_false hM] at hFold; rw [ite_bool_false rfl]
            rw [hTyEq, hAssoc]
            dsimp only [liveUninitSlot]
            apply ih (k + 1) { stCur with slotMap := idxTrieSet stCur.slotMap k .uninit }
              stOut (accLocs ++ [LocalSlot.immediate none]) hLenNext hAllRest hNextLe
            · intro i hi
              cases Nat.lt_or_ge i k with
              | inl hiK =>
                have hNe : k ≠ i := fun h => Nat.ne_of_lt hiK h.symm
                rw [idxTrieGet_set_other stCur.slotMap hk65 (Nat.lt_trans hiK hk65) hNe]
                exact hWfK i hiK
              | inr hiGe =>
                have hEq : i = k := Nat.le_antisymm (Nat.le_of_lt_succ hi) hiGe
                rw [hEq, idxTrieGet_set_same]; exact ⟨.uninit, rfl, True.intro⟩
            · rw [List.length_append, hAccLen]; rfl
            · intro i hi
              cases Nat.lt_or_ge i k with
              | inl hiK =>
                have hNe : k ≠ i := fun h => Nat.ne_of_lt hiK h.symm
                rw [idxTrieGet_set_other stCur.slotMap hk65 (Nat.lt_trans hiK hk65) hNe]
                have hm := hMatchK i hiK
                cases hGi : idxTrieGet stCur.slotMap i with
                | none => rw [hGi] at hm; exact hm
                | some sl =>
                  rw [hGi] at hm
                  cases sl with
                  | dead => exact ((hAppendGet _ i).1 hiK).trans hm
                  | uninit => exact ((hAppendGet _ i).1 hiK).trans hm
                  | init nid =>
                    let ⟨v, hv1, hv2⟩ := hm
                    exact ⟨v, hv1, ((hAppendGet _ i).1 hiK).trans hv2⟩
              | inr hiGe =>
                have hEq : i = k := Nat.le_antisymm (Nat.le_of_lt_succ hi) hiGe
                rw [hEq, idxTrieGet_set_same]; exact (hAppendGet _ k).2
            · exact hFold
            · exact hExtOut
  exact hGen body.locals 0 { arena := .leaf, nextId := 0, slotMap := .leaf } st0 []
    (Nat.zero_add _) hTys (Nat.zero_le _) (fun _ h => absurd h (Nat.not_lt_zero _))
    rfl (fun _ h => absurd h (Nat.not_lt_zero _)) hInit hExt0

/-- **Direct Lowering Lockstep Simulation (`lowerMirBodyToCore_returns`):**
Whenever `lowerMirBodyToCore w body = some lowered` and every lowered node
`< lowered.nextId` evaluates to `.ok _` in an arena `fullArena` extending
`lowered.arena`, real `Trusted.MirSemantics.evalStep` execution
(`Anneal.MirWp.Returns`) returns `mirScalarOfNat w v` where
`evalCoreNodeWithOracle env envFrz fullArena lowered.retNode = .ok v`. -/
theorem lowerMirBodyToCore_returns (w : IntWidth) (body : Body)
    (lowered : LoweredMirCore) (fullArena : IdxTrie CoreNode)
    (hLower : lowerMirBodyToCore w body = some lowered)
    (hExt : ArenaExtends lowered.nextId lowered.arena fullArena)
    (env envFrz : Nat → Nat)
    (hAllOk : AllNodesOkBelow env envFrz fullArena lowered.nextId) :
    ∃ v,
      evalCoreNodeWithOracle env envFrz fullArena lowered.retNode = .ok v ∧
      Anneal.MirWp.Returns body (mirScalarArgs w body.argumentCount env)
        (mirScalarOfNat w v) := by
  dsimp only [lowerMirBodyToCore] at hLower
  cases hExtB : body.isExternal with
  | true => rw [hExtB] at hLower; nomatch hLower
  | false =>
    rw [hExtB] at hLower
    cases hBbs : body.basicBlocks with
    | nil => rw [hBbs] at hLower; nomatch hLower
    | cons bb0 rest =>
      rw [hBbs] at hLower
      cases rest with
      | cons _ _ => nomatch hLower
      | nil =>
        dsimp only at hLower
        cases hCln : bb0.cleanup with
        | true => rw [hCln] at hLower; nomatch hLower
        | false =>
          rw [hCln] at hLower
          cases hTerm : bb0.terminator with
          | goto _ => rw [hTerm] at hLower; nomatch hLower
          | unreachable => rw [hTerm] at hLower; nomatch hLower
          | switchInt _ _ => rw [hTerm] at hLower; nomatch hLower
          | assert _ _ _ _ _ => rw [hTerm] at hLower; nomatch hLower
          | unwindResume => rw [hTerm] at hLower; nomatch hLower
          | call _ _ _ _ _ => rw [hTerm] at hLower; nomatch hLower
          | coreCall _ _ _ _ _ => rw [hTerm] at hLower; nomatch hLower
          | sysrootCall _ _ _ _ _ => rw [hTerm] at hLower; nomatch hLower
          | callNe _ _ _ _ _ => rw [hTerm] at hLower; nomatch hLower
          | callVia _ _ _ _ _ _ | vtableCall _ _ _ _ _ _ => rw [hTerm] at hLower; nomatch hLower
          | drop _ _ _ => rw [hTerm] at hLower; nomatch hLower
          | unsupported => rw [hTerm] at hLower; nomatch hLower
          | return_ =>
            rw [hTerm] at hLower
            cases hChk : (Nat.blt body.argumentCount body.locals.length &&
                          Nat.blt body.locals.length 65535 &&
                          allLocalsUnsignedInt w body.locals) with
            | false => rw [hChk] at hLower; nomatch hLower
            | true =>
              rw [hChk] at hLower
              have hTys : allLocalsUnsignedInt w body.locals = true := bool_and_right hChk
              have hChk1 := bool_and_left hChk
              have hArgLt : body.argumentCount < body.locals.length :=
                (nat_blt_iff _ _).1 (bool_and_left hChk1)
              have hNumLt : body.locals.length < 65535 :=
                (nat_blt_iff _ _).1 (bool_and_right hChk1)
              have hZeroLt : 0 < body.locals.length :=
                Nat.lt_of_le_of_lt (Nat.zero_le body.argumentCount) hArgLt
              cases hInit : initMirLowerState w body.argumentCount bb0.statements body.locals with
              | none => rw [hInit] at hLower; nomatch hLower
              | some st0 =>
                rw [hInit] at hLower
                dsimp only at hLower
                cases hStmts : lowerMirStmts w body.locals.length st0 bb0.statements with
                | none => rw [hStmts] at hLower; nomatch hLower
                | some stEnd =>
                  rw [hStmts] at hLower
                  dsimp only at hLower
                  cases hG0 : idxTrieGet stEnd.slotMap 0 with
                  | none => rw [hG0] at hLower; nomatch hLower
                  | some sl0 =>
                    rw [hG0] at hLower
                    dsimp only at hLower
                    cases sl0 with
                    | dead => nomatch hLower
                    | uninit => nomatch hLower
                    | init retNid =>
                      injection hLower with hLowEq
                      subst hLowEq
                      have hMono := lowerMirStmts_arena_monotone w body.locals.length
                        bb0.statements st0 stEnd hStmts
                      have hExt0 : ArenaExtends st0.nextId st0.arena fullArena :=
                        arenaExtends_trans hMono.1 hMono.2 hExt
                      let ⟨hWf0, hMatch0⟩ := initMirLowerState_matches w body bb0 env envFrz fullArena
                        hBbs hNumLt hTys st0 hInit hExt0
                      let ⟨localsEnd, hReach, hMatchEnd⟩ := lowerMirStmts_reach w body bb0 env envFrz fullArena
                        hBbs hNumLt hTys [] bb0.statements st0 stEnd
                        (initLocalsLoop body (mirScalarArgs w body.argumentCount env) 0 body.locals)
                        rfl hWf0 hStmts hExt hAllOk hMatch0
                      have hRetM := hMatchEnd.2 0 hZeroLt
                      rw [hG0] at hRetM
                      let ⟨v, hEvRet, hLoc0⟩ := hRetM
                      refine ⟨v, hEvRet, mkState 0 bb0.statements.length localsEnd, ?_, ?_⟩
                      · dsimp only [List.length] at hReach
                        rw [Nat.zero_add] at hReach
                        exact hReach
                      · dsimp only [evalStep, activeFrameBody, bodyProg, mkState, Trusted.MirSemantics.getElem?]
                        rw [hBbs]
                        dsimp only [Trusted.MirSemantics.getElem?]
                        have hGetNone : Trusted.MirSemantics.getElem? bb0.statements bb0.statements.length = none := by
                          have hAux : ∀ (xs : List StatementKind), Trusted.MirSemantics.getElem? xs xs.length = none := by
                            intro xs; induction xs with
                            | nil => rfl
                            | cons _ _ ih => exact ih
                          exact hAux bb0.statements
                        rw [hGetNone]
                        dsimp only
                        rw [ite_bool_true (nat_beq_refl _)]
                        rw [hTerm]
                        dsimp only [evalTerminator]
                        rw [hTerm, ite_bool_false hCln]
                        rw [hLoc0]

/-! ## 5. Direct Lowering + `PureLiftBridge` + Two-Polarity Gate Composition -/

/-- **Direct Lowering `.eqExact` End-to-End Gate:** Connects a real
`Trusted.MirAst.Body` through `lowerMirBodyToCore`, `extendArenaWithOpt`,
certified `PureLift` facts `cfs`, and a kernel-checked `coreFreezeRuleSpecs`
`.eqExact` certificate to prove that real `Trusted.MirSemantics` execution
(`Anneal.MirWp.Returns`) yields the exact value of the optimized Core node
`optRetNode`. -/
theorem mir_capture_eq_gate (w : IntWidth) (body : Body)
    (lowered : LoweredMirCore) (optNodes : List CoreNode)
    (Pre : (Nat → Nat) → (Nat → Nat) → Prop)
    (cfs : List (CertifiedPureLiftFact (extendArenaWithOpt lowered optNodes) Pre))
    (steps : BinSeq (Nat × OpenStep CoreRuleWitness)) (optRetNode : Nat)
    (hLower : lowerMirBodyToCore w body = some lowered)
    (hBound : lowered.nextId + optNodes.length ≤ 65535)
    (hGoal : verifyOpenDagGoal coreFreezeRuleSpecs
               (extendArenaWithOpt lowered optNodes)
               (buildCoreCtxTrie (certifiedFactList cfs))
               steps lowered.retNode optRetNode .eqExact = true)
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
  have hEq := pureLift_contextual_eq_promotion cfs steps lowered.retNode
    optRetNode hGoal env envFrz hPre
  exact ⟨v, hEq.symm.trans hSrc, hRet⟩

/-- **Direct Lowering Two-Polarity `.refines` End-to-End Gate:** Same end-to-end
composition for directional `.refines` certificates (`CoreRefinesProp`),
including `insertFreeze` and poison-erasing rewrites: whenever the lowered
source evaluates to `.ok v`, `ValOutcome.Refines (.ok v) tgt` forces
`tgt = .ok v`, so real `Trusted.MirSemantics` execution still matches the
optimized Core target verbatim. -/
theorem mir_capture_refines_gate (w : IntWidth) (body : Body)
    (lowered : LoweredMirCore) (optNodes : List CoreNode)
    (Pre : (Nat → Nat) → (Nat → Nat) → Prop)
    (cfs : List (CertifiedPureLiftFact (extendArenaWithOpt lowered optNodes) Pre))
    (steps : BinSeq (Nat × OpenStep CoreRuleWitness)) (optRetNode : Nat)
    (hLower : lowerMirBodyToCore w body = some lowered)
    (hBound : lowered.nextId + optNodes.length ≤ 65535)
    (hGoal : verifyOpenDagGoal coreFreezeRuleSpecs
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
  have hRef := (pureLift_contextual_refines_promotion cfs steps lowered.retNode
    optRetNode hGoal env envFrz hPre).elim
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

end Anneal.Backend.Core

end
