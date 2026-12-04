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
public import Init.Data.List.Basic
public import Init.Data.Option.Basic
public import Anneal.InitLemmas
public import Anneal.PTree
public import Anneal.Backend.Rules
public import Anneal.Backend.CtxFact
public import Anneal.Backend.TreeCert.Data
public import Anneal.Backend.Core.ValOutcome
public import Anneal.Backend.Core.OpTag
public import Anneal.Backend.Core.OpenRulePack

public section

/-!
# `FreezeId`-Tagged Demonic Oracle, Trap-Hoisted Arenas & `CoreRefinesProp`
# (`Anneal.Backend.Core.FreezeOracle`)

Zero-TCB Pass-1 extension (`0` `._unsafe_rec`, `0` `_sparseCasesOn`,
axioms `<= {propext}`) upgrading `Anneal.Backend.Core` with:

1. **`CoreRefinesProp` WHNF Shield:** Nominal wrapper blocking Lean's kernel
   from unfolding `ValOutcome.Refines` across symbolic `evalCoreNode` calls.
2. **Universal Demonic `FreezeId` Oracle (`evalCoreOpWithOracle`,
   `evalCoreNodeWithOracle`):** Interprets `CoreOp.freezeTagged w tag`
   (`= CoreOp.freeze w tag`) via `envFrz : Nat → Nat` by mapping arena freeze
   tags through `resolveFreezeArena envFrz arena`, lifting all of
   `OpenRulePack` (`coreDefaultRulePack` + `freezeExtensionPack`) to universal
   oracle quantification (`verifyOpenDagGoal_oracle_sound`) while strictly
   rejecting mismatched `FreezeId` congruence and `.refines` under `.freeze`.
3. **Whole-Arena Tag Shifting (`freshenCoreArenaFreeze`) & Concrete-Arena
   Commitment (`commitFreezeArena_refines_of_univ`):** Transports universal
   oracle refinements across shifted `FreezeId` tags on an arena and lowers
   universally sound tagged arenas to concrete `evalCoreNode` freeze defaults.
4. **Trap-Hoisted 2-Point `PoisonOr` Arena Invariant
   (`AllNodesTrapFree` -> `evalCoreNodeWithOracle_noTrapOrUB`):** Guarantees
   pure expression arenas never produce `.trap` or `.immediateUB`.
5. **Mechanized `FreezeId` Correlation Counterexamples:** Proves
   `distinct_freeze_tags_not_eq`, `source_shared_freeze_never_both_true`, and
   `correlated_freeze_local_coalesce_unsound`.
-/

namespace Anneal.Backend.Core

open Anneal.InitLemmas Anneal.PTree Anneal.Backend

/-! ## 1. `CoreRefinesProp` WHNF Shield & Bounded `IdxTrie` Map -/

/-- Nominal proposition wrapper shielding `ValOutcome.Refines` from premature
WHNF unfolding across symbolic `evalCoreNode` / `evalCoreNodeWithOracle` terms.
-/
structure CoreRefinesProp (src tgt : ValOutcome Nat) : Prop where
  mk :: (elim : ValOutcome.Refines src tgt)

theorem coreRefinesProp_refl (x : ValOutcome Nat) : CoreRefinesProp x x :=
  ⟨ValOutcome.refines_refl x⟩

theorem coreRefinesProp_trans {x y z : ValOutcome Nat}
    (h1 : CoreRefinesProp x y) (h2 : CoreRefinesProp y z) :
    CoreRefinesProp x z :=
  ⟨ValOutcome.refines_trans h1.elim h2.elim⟩

/-- `rawTreeGetFuel` commutes with `mapIdxTrieFuel` at matching fuel. -/
private theorem rawTreeGetFuel_mapIdx {α β : Type} (f : α → β) :
    ∀ (fuel : Nat) (t : IdxTrie α) (p : Pos),
      rawTreeGetFuel fuel (mapIdxTrieFuel f fuel t) p =
        match rawTreeGetFuel fuel t p with
        | none => none
        | some a => some (f a)
  | 0, _, _ => rfl
  | d + 1, .leaf, _ => rfl
  | d + 1, .node l v r, .xH => by
    cases v with
    | none => rfl
    | some a => rfl
  | d + 1, .node l v r, .xO p' => rawTreeGetFuel_mapIdx f d l p'
  | d + 1, .node l v r, .xI p' => rawTreeGetFuel_mapIdx f d r p'

/-- Depth-17 `IdxTrie` map reusing `mapIdxTrieFuel` (`OpenRulePack`). -/
@[expose] def idxTrieMap17 {α β : Type} (f : α → β) (t : IdxTrie α) :
    IdxTrie β :=
  mapIdxTrieFuel f 17 t

theorem idxTrieGet_map17 {α β : Type} (f : α → β) (t : IdxTrie α) (n : Nat) :
    idxTrieGet (idxTrieMap17 f t) n =
      match idxTrieGet t n with
      | none => none
      | some a => some (f a) :=
  rawTreeGetFuel_mapIdx f 17 t (idxToPos16 n)

theorem mapIdxTrieFuel_comp {α β γ : Type} (g : β → γ) (f : α → β) :
    ∀ (fuel : Nat) (t : IdxTrie α),
      mapIdxTrieFuel g fuel (mapIdxTrieFuel f fuel t) =
        mapIdxTrieFuel (fun a => g (f a)) fuel t
  | 0, _ => rfl
  | d + 1, .leaf => rfl
  | d + 1, .node l v r => by
    change RawTree.node (mapIdxTrieFuel g d (mapIdxTrieFuel f d l))
        (Option.map g (Option.map f v))
        (mapIdxTrieFuel g d (mapIdxTrieFuel f d r)) =
      RawTree.node (mapIdxTrieFuel (fun a => g (f a)) d l)
        (Option.map (fun a => g (f a)) v)
        (mapIdxTrieFuel (fun a => g (f a)) d r)
    rw [mapIdxTrieFuel_comp g f d l, mapIdxTrieFuel_comp g f d r]
    cases v with
    | none => rfl
    | some a => rfl

theorem mapIdxTrieFuel_congr {α β : Type} {f g : α → β}
    (h : ∀ a, f a = g a) :
    ∀ (fuel : Nat) (t : IdxTrie α),
      mapIdxTrieFuel f fuel t = mapIdxTrieFuel g fuel t
  | 0, _ => rfl
  | d + 1, .leaf => rfl
  | d + 1, .node l v r => by
    change RawTree.node (mapIdxTrieFuel f d l) (Option.map f v)
        (mapIdxTrieFuel f d r) =
      RawTree.node (mapIdxTrieFuel g d l) (Option.map g v)
        (mapIdxTrieFuel g d r)
    rw [mapIdxTrieFuel_congr h d l, mapIdxTrieFuel_congr h d r]
    cases v with
    | none => rfl
    | some a => dsimp only [Option.map]; rw [h a]

/-! ## 2. `FreezeId`-Tagged `CoreOp.freezeTagged` & Universal Demonic Oracle -/

/-- `FreezeId`-tagged `freeze` operator (`imm0 := tag`), reusing `.ctrl .freeze`
with zero new constructors (`+0` `_sparseCasesOn`).

**Adequacy preconditions for per-instruction nondeterministic freeze:**
1. Distinct freeze instructions in an arena (at minimum on the target side)
   must carry pairwise-distinct `tag` values (`checkFreezeTagsDistinct` below)
   so `envFrz` assigns independent demonic choices rather than silently
   correlating distinct freeze sites (note: `CoreOp.ofSsaOp` emits concrete
   defaults in `imm0` rather than unique `FreezeId` tags).
2. `freshenCoreArenaFreeze offset arena` yields tags disjoint from an existing
   arena only when `offset` exceeds every existing freeze tag in that arena.
3. `CoreOp.var` denotes a defined (non-poison) input value (used by rule 24,
   `specFreezeDefinedVar`). -/
@[expose] def CoreOp.freezeTagged (w tag : Nat) : CoreOp :=
  CoreOp.freeze w tag

/-- Check whether `op` is `.ctrl .freeze`, returning `some op.imm0` (zero
wildcards). -/
@[expose] def CoreOp.freezeTag? (op : CoreOp) : Option Nat :=
  match op.tag with
  | .arith _ => none
  | .bit _ => none
  | .cmp _ => none
  | .cast _ => none
  | .ctrl c =>
    match c with
    | .var => none
    | .lit => none
    | .select => none
    | .freeze => some op.imm0
    | .guardTrap => none
    | .trapAlways => none
    | .ext => none

/-- `idxToPos16` is injective on valid 16-bit trie indices (`< 65535`). -/
private theorem freezeIdxToPos16_inj {a b : Nat} (ha : a < 65535)
    (hb : b < 65535) (hEq : idxToPos16 a = idxToPos16 b) : a = b := by
  have hPow : ptreePow2 16 = 65536 := by decide
  have haLt : a + 1 < ptreePow2 16 := by rw [hPow]; exact Nat.succ_lt_succ ha
  have hbLt : b + 1 < ptreePow2 16 := by rw [hPow]; exact Nat.succ_lt_succ hb
  dsimp only [idxToPos16] at hEq
  rw [natToPosAt_eq_natToPos haLt, natToPosAt_eq_natToPos hbLt] at hEq
  have hPos := congrArg posToNat hEq
  rw [posToNat_natToPos a, posToNat_natToPos b] at hPos
  exact Nat.succ.inj hPos

/-- Setting any entry of a `Bool` trie to `true` preserves all existing `true`
entries. -/
private theorem rawTreeGetFuel_set_true_mono :
    ∀ (fuel : Nat) (t : IdxTrie Bool) (pIns pQ : Pos),
      rawTreeGetFuel fuel t pQ = some true →
      rawTreeGetFuel fuel (rawTreeSetFuel fuel t pIns true) pQ = some true
  | 0, _, _, _, h => h
  | f + 1, .leaf, _, q, h => by
    rw [rawTreeGetFuel_leaf (f + 1) q] at h
    nomatch h
  | _ + 1, .node _ _ _, .xH, .xH, _ => rfl
  | _ + 1, .node _ _ _, .xH, .xO _, h => h
  | _ + 1, .node _ _ _, .xH, .xI _, h => h
  | _ + 1, .node _ _ _, .xO _, .xH, h => h
  | f + 1, .node l _ _, .xO p', .xO q', h =>
    rawTreeGetFuel_set_true_mono f l p' q' h
  | _ + 1, .node _ _ _, .xO _, .xI _, h => h
  | _ + 1, .node _ _ _, .xI _, .xH, h => h
  | _ + 1, .node _ _ _, .xI _, .xO _, h => h
  | f + 1, .node _ _ r, .xI p', .xI q', h =>
    rawTreeGetFuel_set_true_mono f r p' q' h

private theorem idxTrieGet_set_true_mono (t : IdxTrie Bool) (k q : Nat)
    (h : idxTrieGet t q = some true) :
    idxTrieGet (idxTrieSet t k true) q = some true :=
  rawTreeGetFuel_set_true_mono 17 t (idxToPos16 k) (idxToPos16 q) h

/-- One-node step updating the seen-tag trie (`tag < 65535` required so
`idxToPos16` is injective over all accepted freeze tags). -/
@[expose] def checkFreezeTagStep (v : Option CoreNode) (seen : IdxTrie Bool) :
    Option (IdxTrie Bool) :=
  match v with
  | none => some seen
  | some nd =>
    match nd.op.freezeTag? with
    | none => some seen
    | some tag =>
      match Nat.blt tag 65535 with
      | false => none
      | true =>
        match idxTrieGet seen tag with
        | some true => none
        | some false => some (idxTrieSet seen tag true)
        | none => some (idxTrieSet seen tag true)

/-- Depth-bounded structural trie fold checking pairwise-distinct `FreezeId`
tags (`< 65535`) across every populated node in `arena` (`O(depth)` = `17`
stack frames for up to `65,535` nodes, `0` `._unsafe_rec`, zero wildcards). -/
@[expose] def checkFreezeTagsDistinctFuel (depth : Nat) :
    IdxTrie CoreNode → Option (IdxTrie Bool) → Option (IdxTrie Bool) :=
  Nat.rec
    (motive := fun _ =>
      IdxTrie CoreNode → Option (IdxTrie Bool) → Option (IdxTrie Bool))
    (fun _ acc => acc)
    (fun _ ih t acc =>
      match acc with
      | none => none
      | some seen =>
        match t with
        | .leaf => some seen
        | .node l v r => ih r (ih l (checkFreezeTagStep v seen)))
    depth

/-- Computable `O(17)`-depth check that all `.ctrl .freeze` nodes stored in
`arena` carry pairwise-distinct `FreezeId` tags in the conservative `idxToPos16`
domain `tag < 65535`. -/
@[expose] def checkFreezeTagsDistinct (arena : IdxTrie CoreNode) : Bool :=
  match checkFreezeTagsDistinctFuel 17 arena (some .leaf) with
  | some _ => true
  | none => false

private theorem checkFreezeTagsDistinctFuel_none (d : Nat)
    (t : IdxTrie CoreNode) :
    checkFreezeTagsDistinctFuel d t none = none := by
  cases d with
  | zero => rfl
  | succ _ => rfl

private theorem checkFreezeTagStep_mono (v : Option CoreNode)
    (s0 s1 : IdxTrie Bool) (hStep : checkFreezeTagStep v s0 = some s1)
    (q : Nat) (hq : idxTrieGet s0 q = some true) :
    idxTrieGet s1 q = some true := by
  dsimp only [checkFreezeTagStep] at hStep
  cases v with
  | none =>
    injection hStep with hEq
    rw [← hEq]
    exact hq
  | some nd =>
    dsimp only at hStep
    cases hTag : nd.op.freezeTag? with
    | none =>
      rw [hTag] at hStep
      dsimp only at hStep
      injection hStep with hEq
      rw [← hEq]
      exact hq
    | some tag =>
      rw [hTag] at hStep
      dsimp only at hStep
      cases hLt : Nat.blt tag 65535 with
      | false => rw [hLt] at hStep; nomatch hStep
      | true =>
        rw [hLt] at hStep
        dsimp only at hStep
        cases hSeen : idxTrieGet s0 tag with
        | some b =>
          cases b with
          | true => rw [hSeen] at hStep; nomatch hStep
          | false =>
            rw [hSeen] at hStep
            dsimp only at hStep
            injection hStep with hEq
            rw [← hEq]
            exact idxTrieGet_set_true_mono s0 tag q hq
        | none =>
          rw [hSeen] at hStep
          dsimp only at hStep
          injection hStep with hEq
          rw [← hEq]
          exact idxTrieGet_set_true_mono s0 tag q hq

private theorem checkFreezeTagsDistinctFuel_mono :
    ∀ (d : Nat) (t : IdxTrie CoreNode) (s0 s1 : IdxTrie Bool),
      checkFreezeTagsDistinctFuel d t (some s0) = some s1 →
      ∀ q, idxTrieGet s0 q = some true → idxTrieGet s1 q = some true
  | 0, _, _, _, h, q, hq => by
    injection h with hEq
    rw [← hEq]
    exact hq
  | _ + 1, .leaf, _, _, h, q, hq => by
    injection h with hEq
    rw [← hEq]
    exact hq
  | d + 1, .node l v r, s0, s1, h, q, hq => by
    change checkFreezeTagsDistinctFuel d r
      (checkFreezeTagsDistinctFuel d l (checkFreezeTagStep v s0)) = some s1 at h
    cases hSt : checkFreezeTagStep v s0 with
    | none =>
      rw [hSt, checkFreezeTagsDistinctFuel_none,
        checkFreezeTagsDistinctFuel_none] at h
      nomatch h
    | some sMid =>
      rw [hSt] at h
      cases hL : checkFreezeTagsDistinctFuel d l (some sMid) with
      | none =>
        rw [hL, checkFreezeTagsDistinctFuel_none] at h
        nomatch h
      | some sL =>
        rw [hL] at h
        have hMid := checkFreezeTagStep_mono v s0 sMid hSt q hq
        have hLq := checkFreezeTagsDistinctFuel_mono d l sMid sL hL q hMid
        exact checkFreezeTagsDistinctFuel_mono d r sL s1 h q hLq

private theorem checkFreezeTagsDistinctFuel_mem :
    ∀ (d : Nat) (t : IdxTrie CoreNode) (s0 s1 : IdxTrie Bool) (p : Pos)
      (nd : CoreNode) (tag : Nat),
      checkFreezeTagsDistinctFuel d t (some s0) = some s1 →
      rawTreeGetFuel d t p = some nd →
      nd.op.freezeTag? = some tag →
      idxTrieGet s0 tag ≠ some true ∧
        idxTrieGet s1 tag = some true ∧ tag < 65535
  | 0, _, _, _, _, _, _, _, hGet, _ => nomatch hGet
  | d + 1, .leaf, _, _, p, _, _, _, hGet, _ => by
    rw [rawTreeGetFuel_leaf (d + 1) p] at hGet
    nomatch hGet
  | d + 1, .node l v r, s0, s1, p, nd, tag, h, hGet, hTag => by
    change checkFreezeTagsDistinctFuel d r
      (checkFreezeTagsDistinctFuel d l (checkFreezeTagStep v s0)) = some s1 at h
    cases hSt : checkFreezeTagStep v s0 with
    | none =>
      rw [hSt, checkFreezeTagsDistinctFuel_none,
        checkFreezeTagsDistinctFuel_none] at h
      nomatch h
    | some sMid =>
      rw [hSt] at h
      cases hL : checkFreezeTagsDistinctFuel d l (some sMid) with
      | none =>
        rw [hL, checkFreezeTagsDistinctFuel_none] at h
        nomatch h
      | some sL =>
        rw [hL] at h
        cases p with
        | xH =>
          dsimp only [rawTreeGetFuel] at hGet
          rw [hGet] at hSt
          dsimp only [checkFreezeTagStep] at hSt
          rw [hTag] at hSt
          dsimp only at hSt
          cases hLt : Nat.blt tag 65535 with
          | false => rw [hLt] at hSt; nomatch hSt
          | true =>
            rw [hLt] at hSt
            dsimp only at hSt
            have hTagLt : tag < 65535 := (nat_blt_iff tag 65535).1 hLt
            cases hSeen : idxTrieGet s0 tag with
            | some b =>
              cases b with
              | true => rw [hSeen] at hSt; nomatch hSt
              | false =>
                rw [hSeen] at hSt
                dsimp only at hSt
                injection hSt with hEq
                have hMidTag : idxTrieGet sMid tag = some true := by
                  rw [← hEq]
                  exact idxTrieGet_set_same s0 tag true
                have hLTag :=
                  checkFreezeTagsDistinctFuel_mono d l sMid sL hL tag hMidTag
                have hRTag :=
                  checkFreezeTagsDistinctFuel_mono d r sL s1 h tag hLTag
                refine ⟨?_, hRTag, hTagLt⟩
                intro hTrue
                nomatch hTrue
            | none =>
              rw [hSeen] at hSt
              dsimp only at hSt
              injection hSt with hEq
              have hMidTag : idxTrieGet sMid tag = some true := by
                rw [← hEq]
                exact idxTrieGet_set_same s0 tag true
              have hLTag :=
                checkFreezeTagsDistinctFuel_mono d l sMid sL hL tag hMidTag
              have hRTag :=
                checkFreezeTagsDistinctFuel_mono d r sL s1 h tag hLTag
              refine ⟨?_, hRTag, hTagLt⟩
              intro hTrue
              nomatch hTrue
        | xO p' =>
          have ihL := checkFreezeTagsDistinctFuel_mem d l sMid sL p' nd tag hL
            hGet hTag
          refine ⟨?_, checkFreezeTagsDistinctFuel_mono d r sL s1 h tag ihL.2.1,
            ihL.2.2⟩
          intro h0
          exact ihL.1 (checkFreezeTagStep_mono v s0 sMid hSt tag h0)
        | xI p' =>
          have ihR := checkFreezeTagsDistinctFuel_mem d r sL s1 p' nd tag h
            hGet hTag
          refine ⟨?_, ihR.2.1, ihR.2.2⟩
          intro h0
          have hMid := checkFreezeTagStep_mono v s0 sMid hSt tag h0
          exact ihR.1 (checkFreezeTagsDistinctFuel_mono d l sMid sL hL tag hMid)

private theorem checkFreezeTagsDistinctFuel_distinct :
    ∀ (d : Nat) (t : IdxTrie CoreNode) (s0 s1 : IdxTrie Bool)
      (p1 p2 : Pos) (nd1 nd2 : CoreNode) (tag : Nat),
      checkFreezeTagsDistinctFuel d t (some s0) = some s1 →
      rawTreeGetFuel d t p1 = some nd1 →
      rawTreeGetFuel d t p2 = some nd2 →
      nd1.op.freezeTag? = some tag →
      nd2.op.freezeTag? = some tag →
      p1 = p2
  | 0, _, _, _, _, _, _, _, _, _, hGet1, _, _, _ => nomatch hGet1
  | d + 1, .leaf, _, _, p1, _, _, _, _, _, hGet1, _, _, _ => by
    rw [rawTreeGetFuel_leaf (d + 1) p1] at hGet1
    nomatch hGet1
  | d + 1, .node l v r, s0, s1, p1, p2, nd1, nd2, tag,
      h, hGet1, hGet2, hTag1, hTag2 => by
    change checkFreezeTagsDistinctFuel d r
      (checkFreezeTagsDistinctFuel d l (checkFreezeTagStep v s0)) = some s1 at h
    cases hSt : checkFreezeTagStep v s0 with
    | none =>
      rw [hSt, checkFreezeTagsDistinctFuel_none,
        checkFreezeTagsDistinctFuel_none] at h
      nomatch h
    | some sMid =>
      rw [hSt] at h
      cases hL : checkFreezeTagsDistinctFuel d l (some sMid) with
      | none =>
        rw [hL, checkFreezeTagsDistinctFuel_none] at h
        nomatch h
      | some sL =>
        rw [hL] at h
        have hRootMem : ∀ (nd : CoreNode), v = some nd →
            nd.op.freezeTag? = some tag → idxTrieGet sMid tag = some true := by
          intro nd hv hT
          rw [hv] at hSt
          dsimp only [checkFreezeTagStep] at hSt
          rw [hT] at hSt
          dsimp only at hSt
          cases hLt : Nat.blt tag 65535 with
          | false => rw [hLt] at hSt; nomatch hSt
          | true =>
            rw [hLt] at hSt
            dsimp only at hSt
            cases hSeen : idxTrieGet s0 tag with
            | some b =>
              cases b with
              | true => rw [hSeen] at hSt; nomatch hSt
              | false =>
                rw [hSeen] at hSt
                dsimp only at hSt
                injection hSt with hEq
                rw [← hEq]
                exact idxTrieGet_set_same s0 tag true
            | none =>
              rw [hSeen] at hSt
              dsimp only at hSt
              injection hSt with hEq
              rw [← hEq]
              exact idxTrieGet_set_same s0 tag true
        cases p1 with
        | xH =>
          cases p2 with
          | xH => rfl
          | xO p2' =>
            have hM := hRootMem nd1 hGet1 hTag1
            have hLMem := checkFreezeTagsDistinctFuel_mem d l sMid sL p2' nd2
              tag hL hGet2 hTag2
            exact False.elim (hLMem.1 hM)
          | xI p2' =>
            have hM := hRootMem nd1 hGet1 hTag1
            have hLTag := checkFreezeTagsDistinctFuel_mono d l sMid sL hL tag hM
            have hRMem := checkFreezeTagsDistinctFuel_mem d r sL s1 p2' nd2 tag
              h hGet2 hTag2
            exact False.elim (hRMem.1 hLTag)
        | xO p1' =>
          cases p2 with
          | xH =>
            have hM := hRootMem nd2 hGet2 hTag2
            have hLMem := checkFreezeTagsDistinctFuel_mem d l sMid sL p1' nd1
              tag hL hGet1 hTag1
            exact False.elim (hLMem.1 hM)
          | xO p2' =>
            exact congrArg Pos.xO
              (checkFreezeTagsDistinctFuel_distinct d l sMid sL p1' p2' nd1 nd2
                tag hL hGet1 hGet2 hTag1 hTag2)
          | xI p2' =>
            have hLMem := checkFreezeTagsDistinctFuel_mem d l sMid sL p1' nd1
              tag hL hGet1 hTag1
            have hRMem := checkFreezeTagsDistinctFuel_mem d r sL s1 p2' nd2 tag
              h hGet2 hTag2
            exact False.elim (hRMem.1 hLMem.2.1)
        | xI p1' =>
          cases p2 with
          | xH =>
            have hM := hRootMem nd2 hGet2 hTag2
            have hLTag := checkFreezeTagsDistinctFuel_mono d l sMid sL hL tag hM
            have hRMem := checkFreezeTagsDistinctFuel_mem d r sL s1 p1' nd1 tag
              h hGet1 hTag1
            exact False.elim (hRMem.1 hLTag)
          | xO p2' =>
            have hLMem := checkFreezeTagsDistinctFuel_mem d l sMid sL p2' nd2
              tag hL hGet2 hTag2
            have hRMem := checkFreezeTagsDistinctFuel_mem d r sL s1 p1' nd1 tag
              h hGet1 hTag1
            exact False.elim (hRMem.1 hLMem.2.1)
          | xI p2' =>
            exact congrArg Pos.xI
              (checkFreezeTagsDistinctFuel_distinct d r sL s1 p1' p2' nd1 nd2
                tag h hGet1 hGet2 hTag1 hTag2)

/-- Soundness of `checkFreezeTagsDistinct`: when
`checkFreezeTagsDistinct arena = true`, every two freeze nodes at valid 16-bit
indices `i, j < 65535` that share the same `FreezeId` tag must be the exact
same node (`i = j`). -/
theorem checkFreezeTagsDistinct_sound (arena : IdxTrie CoreNode)
    (hOk : checkFreezeTagsDistinct arena = true)
    (i j : Nat) (hi : i < 65535) (hj : j < 65535)
    (nd1 nd2 : CoreNode) (tag : Nat)
    (h1 : idxTrieGet arena i = some nd1)
    (h2 : idxTrieGet arena j = some nd2)
    (ht1 : nd1.op.freezeTag? = some tag)
    (ht2 : nd2.op.freezeTag? = some tag) :
    i = j := by
  dsimp only [checkFreezeTagsDistinct] at hOk
  cases hRun : checkFreezeTagsDistinctFuel 17 arena (some .leaf) with
  | none => rw [hRun] at hOk; nomatch hOk
  | some s1 =>
    have hPos := checkFreezeTagsDistinctFuel_distinct 17 arena .leaf s1
      (idxToPos16 i) (idxToPos16 j) nd1 nd2 tag hRun h1 h2 ht1 ht2
    exact freezeIdxToPos16_inj hi hj hPos

/-- Every freeze node accepted by `checkFreezeTagsDistinct` carries a tag
strictly below `65535` (the conservative `idxToPos16` injective domain). -/
theorem checkFreezeTagsDistinct_tag_lt (arena : IdxTrie CoreNode)
    (hOk : checkFreezeTagsDistinct arena = true)
    (i : Nat) (nd : CoreNode) (tag : Nat)
    (h1 : idxTrieGet arena i = some nd)
    (ht : nd.op.freezeTag? = some tag) :
    tag < 65535 := by
  dsimp only [checkFreezeTagsDistinct] at hOk
  cases hRun : checkFreezeTagsDistinctFuel 17 arena (some .leaf) with
  | none => rw [hRun] at hOk; nomatch hOk
  | some s1 =>
    exact (checkFreezeTagsDistinctFuel_mem 17 arena .leaf s1 (idxToPos16 i) nd
      tag hRun h1 ht).2.2

/-- Resolve a `FreezeId`-tagged `.ctrl .freeze` operator under oracle `envFrz`,
leaving every non-freeze `CoreOp` strictly identical (zero wildcards). -/
@[expose] def resolveFreezeOp (envFrz : Nat → Nat) (op : CoreOp) : CoreOp :=
  match op.tag with
  | .arith _ => op
  | .bit _ => op
  | .cmp _ => op
  | .cast _ => op
  | .ctrl c =>
    match c with
    | .var => op
    | .lit => op
    | .select => op
    | .freeze => CoreOp.freeze op.width (envFrz op.imm0)
    | .guardTrap => op
    | .trapAlways => op
    | .ext => op

@[expose] def resolveFreezeNode (envFrz : Nat → Nat) (d : CoreNode) :
    CoreNode :=
  { op := resolveFreezeOp envFrz d.op, args := d.args }

@[expose] def resolveFreezeArena (envFrz : Nat → Nat)
    (arena : IdxTrie CoreNode) : IdxTrie CoreNode :=
  idxTrieMap17 (resolveFreezeNode envFrz) arena

theorem resolveFreezeOp_tag (envFrz : Nat → Nat) (op : CoreOp) :
    (resolveFreezeOp envFrz op).tag = op.tag := by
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
      | freeze => rfl
      | guardTrap => rfl
      | trapAlways => rfl
      | ext => rfl

theorem resolveFreezeOp_width (envFrz : Nat → Nat) (op : CoreOp) :
    (resolveFreezeOp envFrz op).width = op.width := by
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
      | freeze => rfl
      | guardTrap => rfl
      | trapAlways => rfl
      | ext => rfl

theorem resolveFreezeOp_isPoisonMonotone (envFrz : Nat → Nat) (op : CoreOp) :
    (resolveFreezeOp envFrz op).isPoisonMonotone = op.isPoisonMonotone := by
  dsimp only [CoreOp.isPoisonMonotone]
  rw [resolveFreezeOp_tag]

theorem resolveFreezeOp_isTrapFree (envFrz : Nat → Nat) (op : CoreOp) :
    (resolveFreezeOp envFrz op).isTrapFree = op.isTrapFree := by
  dsimp only [CoreOp.isTrapFree]
  rw [resolveFreezeOp_tag]

theorem resolveFreezeOp_freezeTagged (envFrz : Nat → Nat) (w tag : Nat) :
    resolveFreezeOp envFrz (CoreOp.freezeTagged w tag) =
      CoreOp.freeze w (envFrz tag) :=
  rfl

/-- Evaluate a `CoreOp` under value environment `env` and demonic `FreezeId`
oracle `envFrz : Nat → Nat`. -/
@[expose] def evalCoreOpWithOracle (env envFrz : Nat → Nat) (op : CoreOp)
    (args : List (ValOutcome Nat)) : ValOutcome Nat :=
  evalCoreOp env (resolveFreezeOp envFrz op) args

/-- Evaluate a `CoreNode` DAG under value environment `env` and demonic
`FreezeId` oracle `envFrz : Nat → Nat`. -/
@[expose] def evalCoreNodeWithOracle (env envFrz : Nat → Nat)
    (arena : IdxTrie CoreNode) (nid : Nat) : ValOutcome Nat :=
  evalCoreNode env (resolveFreezeArena envFrz arena) nid

theorem evalCoreOpWithOracle_wellTyped (env envFrz : Nat → Nat) (op : CoreOp)
    (args : List (ValOutcome Nat)) :
    WellTypedAt op.width (evalCoreOpWithOracle env envFrz op args) := by
  dsimp only [evalCoreOpWithOracle]
  rw [← resolveFreezeOp_width envFrz op]
  exact evalCoreOp_wellTyped env (resolveFreezeOp envFrz op) args

theorem evalCoreNodeWithOracle_wellTyped (env envFrz : Nat → Nat)
    (arena : IdxTrie CoreNode) (nid : Nat) :
    WellTypedAt (coreNodeWidth arena nid)
      (evalCoreNodeWithOracle env envFrz arena nid) := by
  dsimp only [evalCoreNodeWithOracle]
  have hW : coreNodeWidth (resolveFreezeArena envFrz arena) nid =
      coreNodeWidth arena nid := by
    dsimp only [coreNodeWidth, resolveFreezeArena]
    rw [idxTrieGet_map17]
    cases idxTrieGet arena nid with
    | none => rfl
    | some d => exact resolveFreezeOp_width envFrz d.op
  rw [← hW]
  exact evalCoreNode_wellTyped env (resolveFreezeArena envFrz arena) nid

theorem evalCoreOpWithOracle_cong_eqExact (env envFrz : Nat → Nat) (op : CoreOp)
    {xs ys : List (ValOutcome Nat)} (hEq : xs = ys) :
    ValOutcome.evalRel .eqExact
      (evalCoreOpWithOracle env envFrz op xs)
      (evalCoreOpWithOracle env envFrz op ys) :=
  evalCoreOp_cong_eqExact env (resolveFreezeOp envFrz op) hEq

theorem evalCoreOpWithOracle_cong_refines (env envFrz : Nat → Nat) (op : CoreOp)
    (hMono : op.isPoisonMonotone = true) (hTf : op.isTrapFree = true)
    {xs ys : List (ValOutcome Nat)}
    (hRef : CoreArgsRefines xs ys) (hSafe : AllArgsNoTrapOrUB ys) :
    ValOutcome.Refines
      (evalCoreOpWithOracle env envFrz op xs)
      (evalCoreOpWithOracle env envFrz op ys) :=
  evalCoreOp_cong_refines env (resolveFreezeOp envFrz op)
    (by rw [resolveFreezeOp_isPoisonMonotone]; exact hMono)
    (by rw [resolveFreezeOp_isTrapFree]; exact hTf)
    hRef hSafe

theorem evalCoreNodeWithOracle_prefix_eq (env envFrz : Nat → Nat)
    (a1 a2 : IdxTrie CoreNode) {bound : Nat}
    (hAgree : ∀ k, k < bound → idxTrieGet a1 k = idxTrieGet a2 k)
    {nid : Nat} (hNid : nid < bound) :
    evalCoreNodeWithOracle env envFrz a1 nid =
      evalCoreNodeWithOracle env envFrz a2 nid := by
  apply evalCoreNode_prefix_eq env (resolveFreezeArena envFrz a1)
    (resolveFreezeArena envFrz a2) _ hNid
  intro k hk
  dsimp only [resolveFreezeArena]
  rw [idxTrieGet_map17, idxTrieGet_map17, hAgree k hk]

/-! ## 3. `FreezeId` Tag Freshening & Single-Def Lowering Commitment -/

/-- Shift a `FreezeId` tag by `+ offset` for code-duplicating passes (inlining,
loop unrolling, tail duplication) so cloned `freeze` instructions receive
disjoint `FreezeId`s. -/
@[expose] def freshenCoreOpFreeze (offset : Nat) (op : CoreOp) : CoreOp :=
  match op.tag with
  | .arith _ => op
  | .bit _ => op
  | .cmp _ => op
  | .cast _ => op
  | .ctrl c =>
    match c with
    | .var => op
    | .lit => op
    | .select => op
    | .freeze => CoreOp.freeze op.width (op.imm0 + offset)
    | .guardTrap => op
    | .trapAlways => op
    | .ext => op

@[expose] def freshenCoreNodeFreeze (offset : Nat) (d : CoreNode) : CoreNode :=
  { op := freshenCoreOpFreeze offset d.op, args := d.args }

@[expose] def freshenCoreArenaFreeze (offset : Nat)
    (arena : IdxTrie CoreNode) : IdxTrie CoreNode :=
  idxTrieMap17 (freshenCoreNodeFreeze offset) arena

private theorem resolveFreezeOp_freshen (envFrz : Nat → Nat) (offset : Nat)
    (op : CoreOp) :
    resolveFreezeOp envFrz (freshenCoreOpFreeze offset op) =
      resolveFreezeOp (fun t => envFrz (t + offset)) op := by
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
      | freeze => rfl

/-- Exact semantic preservation of whole-arena `FreezeId` tag shifting under an
arbitrary target oracle `envFrz`: evaluating the shifted arena under `envFrz`
equals evaluating the original arena under `fun t => envFrz (t + offset)`. -/
theorem evalCoreNodeWithOracle_freshen (env envFrz : Nat → Nat) (offset : Nat)
    (arena : IdxTrie CoreNode) (nid : Nat) :
    evalCoreNodeWithOracle env envFrz
      (freshenCoreArenaFreeze offset arena) nid =
      evalCoreNodeWithOracle env (fun t => envFrz (t + offset)) arena nid := by
  dsimp only [evalCoreNodeWithOracle, resolveFreezeArena,
    freshenCoreArenaFreeze, idxTrieMap17]
  rw [mapIdxTrieFuel_comp]
  have hEq :
      mapIdxTrieFuel
        (fun a => resolveFreezeNode envFrz (freshenCoreNodeFreeze offset a))
        17 arena =
      mapIdxTrieFuel (resolveFreezeNode (fun t => envFrz (t + offset)))
        17 arena :=
    mapIdxTrieFuel_congr
      (fun d => by
        dsimp only [resolveFreezeNode, freshenCoreNodeFreeze]
        rw [resolveFreezeOp_freshen])
      17 arena
  rw [hEq]

/-- Transports any universally quantified oracle refinement on `arena` directly
to `freshenCoreArenaFreeze offset arena` under every arbitrary oracle `envFrz`.
-/
theorem evalCoreNodeWithOracle_freshen_refines_of_univ {env : Nat → Nat}
    {arena : IdxTrie CoreNode} {lhs rhs : Nat} (offset : Nat)
    (hUniv : ∀ envFrz : Nat → Nat,
      ValOutcome.Refines
        (evalCoreNodeWithOracle env envFrz arena lhs)
        (evalCoreNodeWithOracle env envFrz arena rhs))
    (envFrz : Nat → Nat) :
    ValOutcome.Refines
      (evalCoreNodeWithOracle env envFrz
        (freshenCoreArenaFreeze offset arena) lhs)
      (evalCoreNodeWithOracle env envFrz
        (freshenCoreArenaFreeze offset arena) rhs) := by
  rw [evalCoreNodeWithOracle_freshen, evalCoreNodeWithOracle_freshen]
  exact hUniv (fun t => envFrz (t + offset))

/-- Single-tag override updating an oracle/commitment map at `tag` to concrete
value `d`. -/
@[expose] def commitFreezeOracle (tag d : Nat) (envFrz : Nat → Nat) :
    Nat → Nat :=
  fun t =>
    match Nat.beq t tag with
    | true => d
    | false => envFrz t

/-- Materialize concrete freeze defaults (`commit : Nat → Nat`) into an arena
so every `CoreOp.freezeTagged w tag` becomes concrete
`CoreOp.freeze w (commit tag)` evaluated by plain `evalCoreNode`. -/
@[expose] def commitFreezeArena (commit : Nat → Nat)
    (arena : IdxTrie CoreNode) : IdxTrie CoreNode :=
  resolveFreezeArena commit arena

theorem evalCoreNode_commitFreezeArena (env commit : Nat → Nat)
    (arena : IdxTrie CoreNode) (nid : Nat) :
    evalCoreNode env (commitFreezeArena commit arena) nid =
      evalCoreNodeWithOracle env commit arena nid :=
  rfl

/-- Lowering a universally sound `FreezeId`-tagged arena into a concrete
`evalCoreNode` arena via `commitFreezeArena` preserves refinement for every
concrete commitment map `commit` (in particular,
`commitFreezeOracle tag d baseCommit`). -/
theorem commitFreezeArena_refines_of_univ {env : Nat → Nat}
    {arena : IdxTrie CoreNode} {lhs rhs : Nat}
    (hUniv : ∀ envFrz : Nat → Nat,
      ValOutcome.Refines
        (evalCoreNodeWithOracle env envFrz arena lhs)
        (evalCoreNodeWithOracle env envFrz arena rhs))
    (commit : Nat → Nat) :
    ValOutcome.Refines
      (evalCoreNode env (commitFreezeArena commit arena) lhs)
      (evalCoreNode env (commitFreezeArena commit arena) rhs) :=
  hUniv commit

/-- Instantiation corollary specializing a universally quantified oracle
refinement to `commitFreezeOracle tag d envFrz`. -/
theorem freezeSingleDefCommit_refines {env : Nat → Nat}
    {arena : IdxTrie CoreNode} {lhs rhs tag d : Nat}
    (hUniv : ∀ envFrz : Nat → Nat,
      ValOutcome.Refines
        (evalCoreNodeWithOracle env envFrz arena lhs)
        (evalCoreNodeWithOracle env envFrz arena rhs))
    (envFrz : Nat → Nat) :
    ValOutcome.Refines
      (evalCoreNodeWithOracle env (commitFreezeOracle tag d envFrz) arena lhs)
      (evalCoreNodeWithOracle env (commitFreezeOracle tag d envFrz) arena rhs) :=
  hUniv (commitFreezeOracle tag d envFrz)

/-! ## 4. Trap-Hoisted 2-Point `PoisonOr` Arena Invariant -/

/-- Every present node in `arena` has `op.isTrapFree = true` (all trapping
operations have been hoisted out of the expression arena). -/
@[expose] def AllNodesTrapFree (arena : IdxTrie CoreNode) : Prop :=
  ∀ nid d, idxTrieGet arena nid = some d → d.op.isTrapFree = true

private theorem evalCoreNodeFuel_noTrapOrUB_of_allTrapFree (env : Nat → Nat)
    (arena : IdxTrie CoreNode) (hTf : AllNodesTrapFree arena) :
    ∀ (f nid : Nat), (evalCoreNodeFuel env arena f nid).NoTrapOrUB :=
  @Nat.rec (fun f => ∀ nid, (evalCoreNodeFuel env arena f nid).NoTrapOrUB)
    (fun _ => True.intro)
    (fun f' ih nid => by
      rw [evalCoreNodeFuel_step]
      cases hG : idxTrieGet arena nid with
      | none => exact True.intro
      | some d =>
        have hOpTf := hTf nid d hG
        dsimp only
        cases d.args with
        | nil =>
          exact evalCoreOp_noTrapOrUB env d.op hOpTf [] True.intro
        | cons a0 r1 =>
          dsimp only
          cases r1 with
          | nil =>
            dsimp only
            cases Nat.blt a0 nid with
            | false => exact True.intro
            | true =>
              exact evalCoreOp_noTrapOrUB env d.op hOpTf _ ⟨ih a0, True.intro⟩
          | cons a1 r2 =>
            dsimp only
            cases r2 with
            | nil =>
              dsimp only
              cases Nat.blt a0 nid && Nat.blt a1 nid with
              | false => exact True.intro
              | true =>
                exact evalCoreOp_noTrapOrUB env d.op hOpTf _
                  ⟨ih a0, ih a1, True.intro⟩
            | cons a2 r3 =>
              dsimp only
              cases r3 with
              | cons _ _ => exact True.intro
              | nil =>
                dsimp only
                cases Nat.blt a0 nid && Nat.blt a1 nid && Nat.blt a2 nid with
                | false => exact True.intro
                | true =>
                  exact evalCoreOp_noTrapOrUB env d.op hOpTf _
                    ⟨ih a0, ih a1, ih a2, True.intro⟩)

/-- **Trap-Hoisting Invariant:** In any trap-hoisted pure arena
(`AllNodesTrapFree arena`), every node evaluates inside the 2-point `PoisonOr`
sub-lattice (`NoTrapOrUB`, never `.trap` or `.immediateUB`) for all `env` and
all demonic freeze oracles `envFrz`. -/
theorem evalCoreNodeWithOracle_noTrapOrUB (env envFrz : Nat → Nat)
    (arena : IdxTrie CoreNode) (hTf : AllNodesTrapFree arena) (nid : Nat) :
    (evalCoreNodeWithOracle env envFrz arena nid).NoTrapOrUB := by
  dsimp only [evalCoreNodeWithOracle, evalCoreNode]
  apply evalCoreNodeFuel_noTrapOrUB_of_allTrapFree env
    (resolveFreezeArena envFrz arena)
  intro k d hG
  dsimp only [resolveFreezeArena] at hG
  rw [idxTrieGet_map17] at hG
  cases hOrig : idxTrieGet arena k with
  | none => rw [hOrig] at hG; nomatch hG
  | some d0 =>
    rw [hOrig] at hG
    injection hG with hEq
    rw [← hEq]
    dsimp only [resolveFreezeNode]
    rw [resolveFreezeOp_isTrapFree]
    exact hTf k d0 hOrig

/-! ## 5. Local `FreezeId` Rule Pack & Universal Oracle Soundness -/

/-- Match a unary `.ctrl .freeze` node of width `w` with child `a0`, independent
of its `FreezeId` tag (`imm0`). -/
@[expose] def checkCoreUnFreeze (arena : IdxTrie CoreNode) (nid w a0 : Nat) :
    Bool :=
  match getCoreUnOp arena nid with
  | none => false
  | some (op, x0) =>
    OpTag.beq op.tag (.ctrl .freeze) && Nat.beq op.width w && Nat.beq x0 a0

/-- Match a `CoreOp.var w vid` leaf node. -/
@[expose] def checkCoreVar (arena : IdxTrie CoreNode) (nid w vid : Nat) : Bool :=
  match idxTrieGet arena nid with
  | none => false
  | some d =>
    match d.args with
    | .nil => CoreOp.beq d.op (CoreOp.var w vid)
    | .cons _ _ => false

theorem checkCoreUnFreeze_eval (env : Nat → Nat) (arena : IdxTrie CoreNode)
    {nid w a0 : Nat} (h : checkCoreUnFreeze arena nid w a0 = true) :
    Exists fun tag =>
      evalCoreNode env arena nid =
        evalFreezeW w tag (evalCoreNode env arena a0) := by
  dsimp only [checkCoreUnFreeze] at h
  cases hU : getCoreUnOp arena nid with
  | none => rw [hU] at h; nomatch h
  | some u =>
    cases u with
    | mk op x0 =>
      rw [hU] at h
      dsimp only at h
      have hX0 := nat_eq_of_beq (bool_and_right h)
      have c1 := bool_and_left h
      have hW := nat_eq_of_beq (bool_and_right c1)
      have hTag := opTag_eq_of_beq (bool_and_left c1)
      refine ⟨op.imm0, ?_⟩
      rw [getCoreUnOp_eval env arena hU, hX0]
      cases op with
      | mk tag width srcW imm0 imm1 =>
        dsimp only at hTag hW
        rw [hTag, hW]
        rfl

theorem checkCoreVar_eval (env : Nat → Nat) (arena : IdxTrie CoreNode)
    {nid w vid : Nat} (h : checkCoreVar arena nid w vid = true) :
    evalCoreNode env arena nid = .ok (wordW w (env vid)) := by
  dsimp only [checkCoreVar] at h
  cases hG : idxTrieGet arena nid with
  | none => rw [hG] at h; nomatch h
  | some d =>
    rw [hG] at h
    dsimp only at h
    cases hA : d.args with
    | cons _ _ => rw [hA] at h; nomatch h
    | nil =>
      rw [hA] at h
      dsimp only at h
      have hOp := coreOp_eq_of_beq h
      dsimp only [evalCoreNode]
      rw [evalCoreNodeFuel_step, hG]
      dsimp only
      rw [hA, hOp]
      rfl

/-- Rule 21 (`.refines`): `x ⊑ freezeTagged(w, tag, x)` when `x` has width `w`.
-/
@[expose] def specInsertFreeze : OpenRuleSpec CoreRuleWitness where
  ruleId := 21
  polarity := .refines
  check := fun arena _ _ lhs rhs cw =>
    checkCoreUnFreeze arena rhs cw.w lhs &&
    checkNodeWidth arena lhs cw.w

theorem specInsertFreeze_sound :
    OpenRuleSound CoreRuleWitness specInsertFreeze := by
  intro env arena _ _ lhs rhs cw _ _ hChk
  have hW := checkNodeWidth_sound (bool_and_right hChk)
  have hFrz := checkCoreUnFreeze_eval env arena (bool_and_left hChk)
  dsimp only [specInsertFreeze, ValOutcome.evalRel]
  cases hFrz with
  | intro tag hRhs =>
    rw [hRhs]
    have hWt := evalCoreNode_wellTyped_of_width env arena hW
    cases hX : evalCoreNode env arena lhs with
    | poison => exact True.intro
    | trap _ => exact ValOutcome.refines_refl _
    | immediateUB => exact True.intro
    | ok v =>
      rw [hX] at hWt
      dsimp only [evalFreezeW, ValOutcome.Refines]
      exact Eq.symm (wordW_of_lt hWt)

/-- Rule 22 (`.eqExact`): `freeze(w, t1, freeze(w, t2, x)) = freeze(w, t2, x)`.
-/
@[expose] def specFreezeIdemp : OpenRuleSpec CoreRuleWitness where
  ruleId := 22
  polarity := .eqExact
  check := fun arena _ _ lhs rhs cw =>
    checkCoreUnFreeze arena lhs cw.w rhs &&
    checkCoreUnFreeze arena rhs cw.w cw.n0

theorem specFreezeIdemp_sound :
    OpenRuleSound CoreRuleWitness specFreezeIdemp := by
  intro env arena _ _ lhs rhs cw _ _ hChk
  have hL := checkCoreUnFreeze_eval env arena (bool_and_left hChk)
  have hR := checkCoreUnFreeze_eval env arena (bool_and_right hChk)
  dsimp only [specFreezeIdemp, ValOutcome.evalRel]
  cases hL with
  | intro t1 hLhs =>
    cases hR with
    | intro t2 hRhs =>
      rw [hLhs, hRhs]
      cases evalCoreNode env arena cw.n0 with
      | ok v => dsimp only [evalFreezeW]; rw [wordW_idem]
      | poison => dsimp only [evalFreezeW]; rw [wordW_idem]
      | trap _ => rfl
      | immediateUB => rfl

/-- Rule 23 (`.eqExact`): `freeze(w, tag, lit(w, v)) = lit(w, v)`. -/
@[expose] def specFreezeDefinedLit : OpenRuleSpec CoreRuleWitness where
  ruleId := 23
  polarity := .eqExact
  check := fun arena _ _ lhs rhs cw =>
    checkCoreUnFreeze arena lhs cw.w rhs &&
    checkCoreLit arena rhs cw.w cw.imm0

theorem specFreezeDefinedLit_sound :
    OpenRuleSound CoreRuleWitness specFreezeDefinedLit := by
  intro env arena _ _ lhs rhs cw _ _ hChk
  have hL := checkCoreUnFreeze_eval env arena (bool_and_left hChk)
  have hLit := checkCoreLit_eval env arena (bool_and_right hChk)
  dsimp only [specFreezeDefinedLit, ValOutcome.evalRel]
  cases hL with
  | intro tag hLhs =>
    rw [hLhs, hLit]
    dsimp only [evalFreezeW]
    rw [wordW_idem]

/-- Rule 24 (`.eqExact`): `freeze(w, tag, var(w, vid)) = var(w, vid)`. -/
@[expose] def specFreezeDefinedVar : OpenRuleSpec CoreRuleWitness where
  ruleId := 24
  polarity := .eqExact
  check := fun arena _ _ lhs rhs cw =>
    checkCoreUnFreeze arena lhs cw.w rhs &&
    checkCoreVar arena rhs cw.w cw.imm0

theorem specFreezeDefinedVar_sound :
    OpenRuleSound CoreRuleWitness specFreezeDefinedVar := by
  intro env arena _ _ lhs rhs cw _ _ hChk
  have hL := checkCoreUnFreeze_eval env arena (bool_and_left hChk)
  have hVar := checkCoreVar_eval env arena (bool_and_right hChk)
  dsimp only [specFreezeDefinedVar, ValOutcome.evalRel]
  cases hL with
  | intro tag hLhs =>
    rw [hLhs, hVar]
    dsimp only [evalFreezeW]
    rw [wordW_idem]

/-- Computable `FreezeId` extension rules (`ruleId` `21..24`). -/
@[expose] def freezeRuleSpecs : List (OpenRuleSpec CoreRuleWitness) :=
  [ specInsertFreeze,
    specFreezeIdemp,
    specFreezeDefinedLit,
    specFreezeDefinedVar ]

@[expose] def freezeExtensionPack : OpenRulePack CoreRuleWitness where
  specs := freezeRuleSpecs
  sound :=
    ⟨specInsertFreeze_sound,
     specFreezeIdemp_sound,
     specFreezeDefinedLit_sound,
     specFreezeDefinedVar_sound,
     True.intro⟩

/-- Unified 25-rule pack (`coreDefaultRulePack` + `freezeExtensionPack`). -/
@[expose] def coreFreezeRulePack : OpenRulePack CoreRuleWitness :=
  OpenRulePack.append coreDefaultRulePack freezeExtensionPack

@[expose] def coreFreezeRuleSpecs : List (OpenRuleSpec CoreRuleWitness) :=
  coreFreezeRulePack.specs

/-! ### Oracle-Invariance Lifting for `verifyOpenDagGoal` -/

/-- A rule spec is oracle-preserving if any accepted match on `arena` remains
accepted on `resolveFreezeArena envFrz arena`. -/
@[expose] def OraclePreservingSpec {W : Type} (r : OpenRuleSpec W) : Prop :=
  ∀ (envFrz : Nat → Nat) (arena : IdxTrie CoreNode) (ctx : IdxTrie CoreFact)
    (safe : IdxTrie Nat) (lhs rhs : Nat) (w : W),
    r.check arena ctx safe lhs rhs w = true →
    r.check (resolveFreezeArena envFrz arena) ctx safe lhs rhs w = true

@[expose] def AllOraclePreserving {W : Type} (specs : List (OpenRuleSpec W)) :
    Prop :=
  List.foldr (fun r acc => OraclePreservingSpec r ∧ acc) True specs

private theorem checkNodeSafeOneStep_resolve (envFrz : Nat → Nat)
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

private theorem isKnownSafe_resolve (envFrz : Nat → Nat)
    (arena : IdxTrie CoreNode) (safe : IdxTrie Nat) (nid : Nat) :
    isKnownSafe (resolveFreezeArena envFrz arena) safe nid =
      isKnownSafe arena safe nid := by
  dsimp only [isKnownSafe]
  cases idxTrieGet safe nid with
  | none => exact checkNodeSafeOneStep_resolve envFrz arena safe nid
  | some st =>
    dsimp only
    cases Nat.beq st nid with
    | true => rfl
    | false => exact checkNodeSafeOneStep_resolve envFrz arena safe nid

private theorem autoUpdateSafe_resolve (envFrz : Nat → Nat)
    (arena : IdxTrie CoreNode) (safe : IdxTrie Nat) (nid : Nat) :
    autoUpdateSafe (resolveFreezeArena envFrz arena) safe nid =
      autoUpdateSafe arena safe nid := by
  dsimp only [autoUpdateSafe]
  rw [isKnownSafe_resolve]

private theorem checkNodeWidth_resolve (envFrz : Nat → Nat)
    (arena : IdxTrie CoreNode) (nid w : Nat) :
    checkNodeWidth (resolveFreezeArena envFrz arena) nid w =
      checkNodeWidth arena nid w := by
  dsimp only [checkNodeWidth, resolveFreezeArena]
  rw [idxTrieGet_map17]
  cases idxTrieGet arena nid with
  | none => rfl
  | some d =>
    dsimp only [resolveFreezeNode]
    rw [resolveFreezeOp_width]

private theorem resolveFreezeOp_eq_of_nonFreeze (envFrz : Nat → Nat)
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

private theorem checkCoreLit_resolve (envFrz : Nat → Nat)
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
        have hTagEq : d.op.tag = .ctrl .lit := opTag_eq_of_beq (bool_and_left hTw)
        have hNf : OpTag.beq d.op.tag (.ctrl .freeze) = false := by
          rw [hTagEq]; rfl
        rw [resolveFreezeOp_eq_of_nonFreeze envFrz d.op hNf, hTw]
        exact h

private theorem checkCoreVar_resolve (envFrz : Nat → Nat)
    (arena : IdxTrie CoreNode) (nid w vid : Nat)
    (h : checkCoreVar arena nid w vid = true) :
    checkCoreVar (resolveFreezeArena envFrz arena) nid w vid = true := by
  dsimp only [checkCoreVar, resolveFreezeArena] at h
  dsimp only [checkCoreVar, resolveFreezeArena]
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
      have hOp := coreOp_eq_of_beq h
      rw [hOp]
      exact coreOp_beq_refl _

private theorem getCoreUnOp_resolve (envFrz : Nat → Nat)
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
    | cons x0 r1 =>
      cases r1 with
      | cons _ _ => rfl
      | nil =>
        dsimp only
        cases Nat.blt x0 nid with
        | false => rfl
        | true => rfl

private theorem getCoreBinOp_resolve (envFrz : Nat → Nat)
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

private theorem getCoreTerOp_resolve (envFrz : Nat → Nat)
    (arena : IdxTrie CoreNode) (nid : Nat) :
    getCoreTerOp (resolveFreezeArena envFrz arena) nid =
      match getCoreTerOp arena nid with
      | none => none
      | some (op, a0, a1, a2) => some (resolveFreezeOp envFrz op, a0, a1, a2) := by
  dsimp only [getCoreTerOp, resolveFreezeArena]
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
        | nil => rfl
        | cons x2 r3 =>
          cases r3 with
          | cons _ _ => rfl
          | nil =>
            dsimp only
            cases Nat.blt x0 nid && Nat.blt x1 nid && Nat.blt x2 nid with
            | false => rfl
            | true => rfl

private theorem checkCoreUn1_resolve (envFrz : Nat → Nat)
    (arena : IdxTrie CoreNode) (nid : Nat) (op : CoreOp) (a0 : Nat)
    (h : checkCoreUn1 arena nid op a0 = true) :
    checkCoreUn1 (resolveFreezeArena envFrz arena) nid
      (resolveFreezeOp envFrz op) a0 = true := by
  dsimp only [checkCoreUn1] at h
  dsimp only [checkCoreUn1]
  rw [getCoreUnOp_resolve]
  cases hU : getCoreUnOp arena nid with
  | none => rw [hU] at h; nomatch h
  | some u =>
    cases u with
    | mk op2 x0 =>
      rw [hU] at h
      dsimp only at h
      dsimp only
      have hOp := coreOp_eq_of_beq (bool_and_left h)
      have hX0 := nat_eq_of_beq (bool_and_right h)
      rw [hOp, hX0, coreOp_beq_refl, nat_beq_refl]
      rfl

private theorem checkCoreUn1_resolve_nonFreeze (envFrz : Nat → Nat)
    (arena : IdxTrie CoreNode) (nid : Nat) (op : CoreOp) (a0 : Nat)
    (hNf : OpTag.beq op.tag (.ctrl .freeze) = false)
    (h : checkCoreUn1 arena nid op a0 = true) :
    checkCoreUn1 (resolveFreezeArena envFrz arena) nid op a0 = true := by
  have hR := checkCoreUn1_resolve envFrz arena nid op a0 h
  rw [resolveFreezeOp_eq_of_nonFreeze envFrz op hNf] at hR
  exact hR

private theorem checkCoreBin1_resolve (envFrz : Nat → Nat)
    (arena : IdxTrie CoreNode) (nid : Nat) (op : CoreOp) (a0 a1 : Nat)
    (h : checkCoreBin1 arena nid op a0 a1 = true) :
    checkCoreBin1 (resolveFreezeArena envFrz arena) nid
      (resolveFreezeOp envFrz op) a0 a1 = true := by
  dsimp only [checkCoreBin1] at h
  dsimp only [checkCoreBin1]
  rw [getCoreBinOp_resolve]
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
        rw [hOp, hX0, hX1, coreOp_beq_refl, nat_beq_refl, nat_beq_refl]
        rfl

private theorem checkCoreBin1_resolve_nonFreeze (envFrz : Nat → Nat)
    (arena : IdxTrie CoreNode) (nid : Nat) (op : CoreOp) (a0 a1 : Nat)
    (hNf : OpTag.beq op.tag (.ctrl .freeze) = false)
    (h : checkCoreBin1 arena nid op a0 a1 = true) :
    checkCoreBin1 (resolveFreezeArena envFrz arena) nid op a0 a1 = true := by
  have hR := checkCoreBin1_resolve envFrz arena nid op a0 a1 h
  rw [resolveFreezeOp_eq_of_nonFreeze envFrz op hNf] at hR
  exact hR

private theorem checkCoreTer1_resolve (envFrz : Nat → Nat)
    (arena : IdxTrie CoreNode) (nid : Nat) (op : CoreOp) (a0 a1 a2 : Nat)
    (h : checkCoreTer1 arena nid op a0 a1 a2 = true) :
    checkCoreTer1 (resolveFreezeArena envFrz arena) nid
      (resolveFreezeOp envFrz op) a0 a1 a2 = true := by
  dsimp only [checkCoreTer1] at h
  dsimp only [checkCoreTer1]
  rw [getCoreTerOp_resolve]
  cases hT : getCoreTerOp arena nid with
  | none => rw [hT] at h; nomatch h
  | some u =>
    cases u with
    | mk op2 aaa =>
      cases aaa with
      | mk x0 aa =>
        cases aa with
        | mk x1 x2 =>
          rw [hT] at h
          dsimp only at h
          dsimp only
          have hX2 := nat_eq_of_beq (bool_and_right h)
          have c2 := bool_and_left h
          have hX1 := nat_eq_of_beq (bool_and_right c2)
          have c1 := bool_and_left c2
          have hX0 := nat_eq_of_beq (bool_and_right c1)
          have hOp := coreOp_eq_of_beq (bool_and_left c1)
          rw [hOp, hX0, hX1, hX2, coreOp_beq_refl,
              nat_beq_refl, nat_beq_refl, nat_beq_refl]
          rfl

private theorem checkCoreUnFreeze_resolve (envFrz : Nat → Nat)
    (arena : IdxTrie CoreNode) (nid w a0 : Nat)
    (h : checkCoreUnFreeze arena nid w a0 = true) :
    checkCoreUnFreeze (resolveFreezeArena envFrz arena) nid w a0 = true := by
  dsimp only [checkCoreUnFreeze] at h
  dsimp only [checkCoreUnFreeze]
  rw [getCoreUnOp_resolve]
  cases hU : getCoreUnOp arena nid with
  | none => rw [hU] at h; nomatch h
  | some u =>
    cases u with
    | mk op x0 =>
      rw [hU] at h
      dsimp only at h
      dsimp only
      rw [resolveFreezeOp_tag, resolveFreezeOp_width]
      exact h

private theorem bool_and_intro {a b : Bool} (ha : a = true) (hb : b = true) :
    (a && b) = true := by
  rw [ha, hb]; rfl

private theorem checkOpenRuleById_resolve {W : Type}
    (specs : List (OpenRuleSpec W)) (hPres : AllOraclePreserving specs)
    (envFrz : Nat → Nat) (arena : IdxTrie CoreNode) (ctx : IdxTrie CoreFact)
    (safe : IdxTrie Nat) (ruleId lhs rhs : Nat) (w : W) (pol : RelKind)
    (hOk : checkOpenRuleById specs arena ctx safe ruleId lhs rhs w = some pol) :
    checkOpenRuleById specs (resolveFreezeArena envFrz arena) ctx safe
      ruleId lhs rhs w = some pol := by
  induction specs with
  | nil => nomatch hOk
  | cons r rs ih =>
    dsimp only [checkOpenRuleById, List.foldr] at hOk
    dsimp only [checkOpenRuleById, List.foldr]
    cases hId : Nat.beq r.ruleId ruleId with
    | false =>
      rw [hId] at hOk
      dsimp only at hOk
      dsimp only
      exact ih hPres.2 hOk
    | true =>
      rw [hId] at hOk
      dsimp only at hOk
      dsimp only
      cases hChk : r.check arena ctx safe lhs rhs w with
      | false => rw [hChk] at hOk; nomatch hOk
      | true =>
        rw [hChk] at hOk
        rw [hPres.1 envFrz arena ctx safe lhs rhs w hChk]
        exact hOk

private theorem checkOpenStep_resolve {W : Type}
    (specs : List (OpenRuleSpec W)) (hPres : AllOraclePreserving specs)
    (envFrz : Nat → Nat) (arena : IdxTrie CoreNode) (ctx : IdxTrie CoreFact)
    (st : OpenCheckState) (slot : Nat) (step : OpenStep W)
    (st' : OpenCheckState)
    (hStep : checkOpenStep specs arena ctx st slot step = some st') :
    checkOpenStep specs (resolveFreezeArena envFrz arena) ctx st slot step =
      some st' := by
  cases step with
  | refl nid =>
    dsimp only [checkOpenStep] at hStep
    dsimp only [checkOpenStep]
    rw [autoUpdateSafe_resolve]
    exact hStep
  | symm pIdx =>
    dsimp only [checkOpenStep] at hStep
    dsimp only [checkOpenStep]
    cases hP : idxTrieGet st.prv pIdx with
    | none => rw [hP] at hStep; nomatch hStep
    | some cp =>
      rw [hP] at hStep
      dsimp only at hStep
      dsimp only
      cases hR : cp.rel with
      | refines => rw [hR] at hStep; nomatch hStep
      | eqExact =>
        rw [hR] at hStep
        dsimp only at hStep
        dsimp only
        rw [autoUpdateSafe_resolve]
        exact hStep
  | trans p1 p2 =>
    dsimp only [checkOpenStep] at hStep
    dsimp only [checkOpenStep]
    cases hP1 : idxTrieGet st.prv p1 with
    | none => rw [hP1] at hStep; nomatch hStep
    | some c1 =>
      rw [hP1] at hStep
      dsimp only at hStep
      dsimp only
      cases hP2 : idxTrieGet st.prv p2 with
      | none => rw [hP2] at hStep; nomatch hStep
      | some c2 =>
        rw [hP2] at hStep
        dsimp only at hStep
        dsimp only
        cases hM : Nat.beq c1.rhs c2.lhs with
        | false => rw [hM] at hStep; nomatch hStep
        | true =>
          rw [hM] at hStep
          dsimp only at hStep
          dsimp only
          rw [autoUpdateSafe_resolve]
          exact hStep
  | congUn lhs rhs p0 =>
    dsimp only [checkOpenStep] at hStep
    dsimp only [checkOpenStep]
    rw [getCoreUnOp_resolve]
    cases hU1 : getCoreUnOp arena lhs with
    | none => rw [hU1] at hStep; nomatch hStep
    | some u1 =>
      cases u1 with
      | mk op1 a0 =>
        rw [hU1] at hStep
        dsimp only at hStep
        dsimp only
        cases hP0 : idxTrieGet st.prv p0 with
        | none => rw [hP0] at hStep; nomatch hStep
        | some c0 =>
          rw [hP0] at hStep
          dsimp only at hStep
          dsimp only
          cases hChk : (checkCoreUn1 arena rhs op1 c0.rhs &&
                        Nat.beq c0.lhs a0) with
          | false => rw [hChk] at hStep; nomatch hStep
          | true =>
            rw [hChk] at hStep
            have hChk' :
                (checkCoreUn1 (resolveFreezeArena envFrz arena) rhs
                  (resolveFreezeOp envFrz op1) c0.rhs &&
                 Nat.beq c0.lhs a0) = true :=
              bool_and_intro
                (checkCoreUn1_resolve envFrz arena rhs op1 c0.rhs
                  (bool_and_left hChk))
                (bool_and_right hChk)
            rw [hChk']
            dsimp only at hStep
            dsimp only
            cases hR0 : c0.rel with
            | eqExact =>
              rw [hR0] at hStep
              dsimp only at hStep
              dsimp only
              rw [autoUpdateSafe_resolve]
              exact hStep
            | refines =>
              rw [hR0] at hStep
              dsimp only at hStep
              dsimp only
              rw [resolveFreezeOp_tag, isKnownSafe_resolve,
                  autoUpdateSafe_resolve]
              exact hStep
  | congBin lhs rhs p0 p1 =>
    dsimp only [checkOpenStep] at hStep
    dsimp only [checkOpenStep]
    rw [getCoreBinOp_resolve]
    cases hB1 : getCoreBinOp arena lhs with
    | none => rw [hB1] at hStep; nomatch hStep
    | some u1 =>
      cases u1 with
      | mk op1 aa =>
        cases aa with
        | mk a0 a1 =>
          rw [hB1] at hStep
          dsimp only at hStep
          dsimp only
          cases hP0 : idxTrieGet st.prv p0 with
          | none => rw [hP0] at hStep; nomatch hStep
          | some c0 =>
            rw [hP0] at hStep
            dsimp only at hStep
            dsimp only
            cases hP1 : idxTrieGet st.prv p1 with
            | none => rw [hP1] at hStep; nomatch hStep
            | some c1 =>
              rw [hP1] at hStep
              dsimp only at hStep
              dsimp only
              cases hChk :
                (checkCoreBin1 arena rhs op1 c0.rhs c1.rhs &&
                 Nat.beq c0.lhs a0 && Nat.beq c1.lhs a1) with
              | false => rw [hChk] at hStep; nomatch hStep
              | true =>
                rw [hChk] at hStep
                have hC1 := bool_and_left hChk
                have hChk' :
                    (checkCoreBin1 (resolveFreezeArena envFrz arena) rhs
                      (resolveFreezeOp envFrz op1) c0.rhs c1.rhs &&
                     Nat.beq c0.lhs a0 && Nat.beq c1.lhs a1) = true :=
                  bool_and_intro
                    (bool_and_intro
                      (checkCoreBin1_resolve envFrz arena rhs op1 c0.rhs c1.rhs
                        (bool_and_left hC1))
                      (bool_and_right hC1))
                    (bool_and_right hChk)
                rw [hChk']
                dsimp only at hStep
                dsimp only
                cases hJ : RelKind.join c0.rel c1.rel with
                | eqExact =>
                  rw [hJ] at hStep
                  dsimp only at hStep
                  dsimp only
                  rw [autoUpdateSafe_resolve]
                  exact hStep
                | refines =>
                  rw [hJ] at hStep
                  dsimp only at hStep
                  dsimp only
                  rw [resolveFreezeOp_tag, isKnownSafe_resolve,
                      isKnownSafe_resolve, autoUpdateSafe_resolve]
                  exact hStep
  | congTer lhs rhs p0 p1 p2 =>
    dsimp only [checkOpenStep] at hStep
    dsimp only [checkOpenStep]
    rw [getCoreTerOp_resolve]
    cases hT1 : getCoreTerOp arena lhs with
    | none => rw [hT1] at hStep; nomatch hStep
    | some u1 =>
      cases u1 with
      | mk op1 aaa =>
        cases aaa with
        | mk a0 aa =>
          cases aa with
          | mk a1 a2 =>
            rw [hT1] at hStep
            dsimp only at hStep
            dsimp only
            cases hP0 : idxTrieGet st.prv p0 with
            | none => rw [hP0] at hStep; nomatch hStep
            | some c0 =>
              rw [hP0] at hStep
              dsimp only at hStep
              dsimp only
              cases hP1 : idxTrieGet st.prv p1 with
              | none => rw [hP1] at hStep; nomatch hStep
              | some c1 =>
                rw [hP1] at hStep
                dsimp only at hStep
                dsimp only
                cases hP2 : idxTrieGet st.prv p2 with
                | none => rw [hP2] at hStep; nomatch hStep
                | some c2 =>
                  rw [hP2] at hStep
                  dsimp only at hStep
                  dsimp only
                  cases hChk :
                    (checkCoreTer1 arena rhs op1 c0.rhs c1.rhs c2.rhs &&
                     Nat.beq c0.lhs a0 && Nat.beq c1.lhs a1 &&
                     Nat.beq c2.lhs a2) with
                  | false => rw [hChk] at hStep; nomatch hStep
                  | true =>
                    rw [hChk] at hStep
                    have hC2 := bool_and_left hChk
                    have hC1 := bool_and_left hC2
                    have hChk' :
                        (checkCoreTer1 (resolveFreezeArena envFrz arena) rhs
                          (resolveFreezeOp envFrz op1) c0.rhs c1.rhs c2.rhs &&
                         Nat.beq c0.lhs a0 && Nat.beq c1.lhs a1 &&
                         Nat.beq c2.lhs a2) = true :=
                      bool_and_intro
                        (bool_and_intro
                          (bool_and_intro
                            (checkCoreTer1_resolve envFrz arena rhs op1
                              c0.rhs c1.rhs c2.rhs (bool_and_left hC1))
                            (bool_and_right hC1))
                          (bool_and_right hC2))
                        (bool_and_right hChk)
                    rw [hChk']
                    dsimp only at hStep
                    dsimp only
                    cases hJ :
                      RelKind.join c0.rel (RelKind.join c1.rel c2.rel) with
                    | eqExact =>
                      rw [hJ] at hStep
                      dsimp only at hStep
                      dsimp only
                      rw [autoUpdateSafe_resolve]
                      exact hStep
                    | refines =>
                      rw [hJ] at hStep
                      dsimp only at hStep
                      dsimp only
                      rw [resolveFreezeOp_tag, isKnownSafe_resolve,
                          isKnownSafe_resolve, isKnownSafe_resolve,
                          autoUpdateSafe_resolve]
                      exact hStep
  | markSafe nid =>
    dsimp only [checkOpenStep] at hStep
    dsimp only [checkOpenStep]
    rw [checkNodeSafeOneStep_resolve]
    exact hStep
  | applyRule ruleId lhs rhs witness =>
    dsimp only [checkOpenStep] at hStep
    dsimp only [checkOpenStep]
    cases hR :
      checkOpenRuleById specs arena ctx st.safe ruleId lhs rhs witness with
    | none => rw [hR] at hStep; nomatch hStep
    | some pol =>
      rw [hR] at hStep
      rw [checkOpenRuleById_resolve specs hPres envFrz arena ctx st.safe
            ruleId lhs rhs witness pol hR]
      dsimp only at hStep
      dsimp only
      rw [autoUpdateSafe_resolve]
      exact hStep

private theorem binSeqFoldOptFuel_branch_step {α σ : Type}
    (f : σ → α → Option σ) (d : Nat) (l r : BinSeq α) (s : σ) :
    binSeqFoldOptFuel f (d + 1) (.branch l r) s =
      match binSeqFoldOptFuel f d l s with
      | none => none
      | some sm => binSeqFoldOptFuel f d r sm :=
  rfl

private theorem binSeqFoldOptFuel_mono {α σ : Type}
    (f g : σ → α → Option σ)
    (hMono : ∀ s a s', f s a = some s' → g s a = some s') :
    ∀ (fuel : Nat) (seq : BinSeq α) (s s' : σ),
      binSeqFoldOptFuel f fuel seq s = some s' →
      binSeqFoldOptFuel g fuel seq s = some s'
  | 0, _, _, _, h => by nomatch h
  | _ + 1, .empty, _, _, h => h
  | _ + 1, .single a, s, s', h => hMono s a s' h
  | d + 1, .branch l r, s, s', h => by
    rw [binSeqFoldOptFuel_branch_step] at h
    rw [binSeqFoldOptFuel_branch_step]
    cases hL : binSeqFoldOptFuel f d l s with
    | none => rw [hL] at h; nomatch h
    | some sm =>
      rw [hL] at h
      rw [binSeqFoldOptFuel_mono f g hMono d l s sm hL]
      exact binSeqFoldOptFuel_mono f g hMono d r sm s' h

/-- Universal demonic-oracle soundness theorem for any oracle-preserving
`OpenRulePack`. -/
theorem verifyOpenDagGoal_oracle_sound {W : Type}
    (specs : List (OpenRuleSpec W))
    (hSpecs : OpenSpecsSound specs)
    (hPres : AllOraclePreserving specs)
    (env envFrz : Nat → Nat)
    (arena : IdxTrie CoreNode) (ctx : IdxTrie CoreFact)
    (steps : BinSeq (Nat × OpenStep W))
    (lhsId rhsId : Nat) (reqRel : RelKind)
    (hCtx : CoreCtxTrieHolds env (resolveFreezeArena envFrz arena) ctx)
    (hGoal : verifyOpenDagGoal specs arena ctx steps lhsId rhsId reqRel = true) :
    ValOutcome.evalRel reqRel
      (evalCoreNodeWithOracle env envFrz arena lhsId)
      (evalCoreNodeWithOracle env envFrz arena rhsId) := by
  have hGoal' :
      verifyOpenDagGoal specs (resolveFreezeArena envFrz arena) ctx steps
        lhsId rhsId reqRel = true := by
    dsimp only [verifyOpenDagGoal, binSeqFoldOpt] at hGoal
    dsimp only [verifyOpenDagGoal, binSeqFoldOpt]
    cases hFold :
      binSeqFoldOptFuel
        (fun st item => checkOpenStep specs arena ctx st item.1 item.2)
        17 steps ⟨.leaf, .leaf, none⟩ with
    | none => rw [hFold] at hGoal; nomatch hGoal
    | some stOut =>
      rw [hFold] at hGoal
      have hFold' :=
        binSeqFoldOptFuel_mono
          (fun st item => checkOpenStep specs arena ctx st item.1 item.2)
          (fun st item =>
            checkOpenStep specs (resolveFreezeArena envFrz arena) ctx st
              item.1 item.2)
          (fun st item st' hS =>
            checkOpenStep_resolve specs hPres envFrz arena ctx st
              item.1 item.2 st' hS)
          17 steps ⟨.leaf, .leaf, none⟩ stOut hFold
      rw [hFold']
      exact hGoal
  exact verifyOpenDagGoal_sound specs hSpecs env
    (resolveFreezeArena envFrz arena) ctx steps lhsId rhsId reqRel hCtx hGoal'

/-- Shielded `.refines` corollary returning `CoreRefinesProp`. -/
theorem verifyOpenDagGoal_oracle_sound_refines {W : Type}
    (specs : List (OpenRuleSpec W))
    (hSpecs : OpenSpecsSound specs)
    (hPres : AllOraclePreserving specs)
    (env envFrz : Nat → Nat)
    (arena : IdxTrie CoreNode) (ctx : IdxTrie CoreFact)
    (steps : BinSeq (Nat × OpenStep W))
    (lhsId rhsId : Nat)
    (hCtx : CoreCtxTrieHolds env (resolveFreezeArena envFrz arena) ctx)
    (hGoal : verifyOpenDagGoal specs arena ctx steps lhsId rhsId .refines = true) :
    CoreRefinesProp
      (evalCoreNodeWithOracle env envFrz arena lhsId)
      (evalCoreNodeWithOracle env envFrz arena rhsId) :=
  ⟨verifyOpenDagGoal_oracle_sound specs hSpecs hPres env envFrz arena ctx
    steps lhsId rhsId .refines hCtx hGoal⟩

/-! ### Oracle-Preservation Proofs for All 25 Rules (`coreFreezeRuleSpecs`) -/

private theorem allOraclePreserving_append {W : Type} :
    ∀ {xs ys : List (OpenRuleSpec W)},
      AllOraclePreserving xs → AllOraclePreserving ys →
      AllOraclePreserving (xs ++ ys)
  | .nil, _, _, hY => hY
  | .cons _ _, _, hX, hY => ⟨hX.1, allOraclePreserving_append hX.2 hY⟩

theorem coreDefaultRuleSpecs_oraclePreserving :
    AllOraclePreserving coreRuleSpecs := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
          ?_, ?_, ?_, ?_, ?_, True.intro⟩
  · -- 0: specAddZero
    intro envFrz arena _ _ lhs rhs cw h
    dsimp only [specAddZero] at h
    dsimp only [specAddZero]
    have c2 := bool_and_left h; have c1 := bool_and_left c2
    refine bool_and_intro (bool_and_intro (bool_and_intro ?_ ?_) ?_) (bool_and_right h)
    · exact checkCoreBin1_resolve_nonFreeze envFrz arena lhs _ _ _ rfl (bool_and_left c1)
    · exact checkCoreLit_resolve envFrz arena _ _ _ (bool_and_right c1)
    · rw [checkNodeWidth_resolve]; exact bool_and_right c2
  · -- 1: specAddZeroLeft
    intro envFrz arena _ _ lhs rhs cw h
    dsimp only [specAddZeroLeft] at h
    dsimp only [specAddZeroLeft]
    have c2 := bool_and_left h; have c1 := bool_and_left c2
    refine bool_and_intro (bool_and_intro (bool_and_intro ?_ ?_) ?_) (bool_and_right h)
    · exact checkCoreBin1_resolve_nonFreeze envFrz arena lhs _ _ _ rfl (bool_and_left c1)
    · exact checkCoreLit_resolve envFrz arena _ _ _ (bool_and_right c1)
    · rw [checkNodeWidth_resolve]; exact bool_and_right c2
  · -- 2: specSubZero
    intro envFrz arena _ _ lhs rhs cw h
    dsimp only [specSubZero] at h
    dsimp only [specSubZero]
    have c2 := bool_and_left h; have c1 := bool_and_left c2
    refine bool_and_intro (bool_and_intro (bool_and_intro ?_ ?_) ?_) (bool_and_right h)
    · exact checkCoreBin1_resolve_nonFreeze envFrz arena lhs _ _ _ rfl (bool_and_left c1)
    · exact checkCoreLit_resolve envFrz arena _ _ _ (bool_and_right c1)
    · rw [checkNodeWidth_resolve]; exact bool_and_right c2
  · -- 3: specMulOne
    intro envFrz arena _ _ lhs rhs cw h
    dsimp only [specMulOne] at h
    dsimp only [specMulOne]
    have c2 := bool_and_left h; have c1 := bool_and_left c2
    refine bool_and_intro (bool_and_intro (bool_and_intro ?_ ?_) ?_) (bool_and_right h)
    · exact checkCoreBin1_resolve_nonFreeze envFrz arena lhs _ _ _ rfl (bool_and_left c1)
    · exact checkCoreLit_resolve envFrz arena _ _ _ (bool_and_right c1)
    · rw [checkNodeWidth_resolve]; exact bool_and_right c2
  · -- 4: specAndAllOnes
    intro envFrz arena _ _ lhs rhs cw h
    dsimp only [specAndAllOnes] at h
    dsimp only [specAndAllOnes]
    have c2 := bool_and_left h; have c1 := bool_and_left c2
    refine bool_and_intro (bool_and_intro (bool_and_intro ?_ ?_) ?_) (bool_and_right h)
    · exact checkCoreBin1_resolve_nonFreeze envFrz arena lhs _ _ _ rfl (bool_and_left c1)
    · exact checkCoreLit_resolve envFrz arena _ _ _ (bool_and_right c1)
    · rw [checkNodeWidth_resolve]; exact bool_and_right c2
  · -- 5: specAddComm
    intro envFrz arena _ safe lhs rhs cw h
    dsimp only [specAddComm] at h
    dsimp only [specAddComm]
    have c2 := bool_and_left h; have c1 := bool_and_left c2
    refine bool_and_intro (bool_and_intro (bool_and_intro ?_ ?_) ?_) ?_
    · exact checkCoreBin1_resolve_nonFreeze envFrz arena lhs _ _ _ rfl (bool_and_left c1)
    · exact checkCoreBin1_resolve_nonFreeze envFrz arena rhs _ _ _ rfl (bool_and_right c1)
    · rw [isKnownSafe_resolve]; exact bool_and_right c2
    · rw [isKnownSafe_resolve]; exact bool_and_right h
  · -- 6: specAndComm
    intro envFrz arena _ safe lhs rhs cw h
    dsimp only [specAndComm] at h
    dsimp only [specAndComm]
    have c2 := bool_and_left h; have c1 := bool_and_left c2
    refine bool_and_intro (bool_and_intro (bool_and_intro ?_ ?_) ?_) ?_
    · exact checkCoreBin1_resolve_nonFreeze envFrz arena lhs _ _ _ rfl (bool_and_left c1)
    · exact checkCoreBin1_resolve_nonFreeze envFrz arena rhs _ _ _ rfl (bool_and_right c1)
    · rw [isKnownSafe_resolve]; exact bool_and_right c2
    · rw [isKnownSafe_resolve]; exact bool_and_right h
  · -- 7: specMulComm
    intro envFrz arena _ safe lhs rhs cw h
    dsimp only [specMulComm] at h
    dsimp only [specMulComm]
    have c2 := bool_and_left h; have c1 := bool_and_left c2
    refine bool_and_intro (bool_and_intro (bool_and_intro ?_ ?_) ?_) ?_
    · exact checkCoreBin1_resolve_nonFreeze envFrz arena lhs _ _ _ rfl (bool_and_left c1)
    · exact checkCoreBin1_resolve_nonFreeze envFrz arena rhs _ _ _ rfl (bool_and_right c1)
    · rw [isKnownSafe_resolve]; exact bool_and_right c2
    · rw [isKnownSafe_resolve]; exact bool_and_right h
  · -- 8: specMulPow2ToShl
    intro envFrz arena _ _ lhs rhs cw h
    dsimp only [specMulPow2ToShl] at h
    dsimp only [specMulPow2ToShl]
    have c3 := bool_and_left h; have c2 := bool_and_left c3
    have c1 := bool_and_left c2
    refine bool_and_intro
      (bool_and_intro
        (bool_and_intro
          (bool_and_intro
            (checkCoreBin1_resolve_nonFreeze envFrz arena lhs _ _ _ rfl (bool_and_left c1))
            (checkCoreBin1_resolve_nonFreeze envFrz arena rhs _ _ _ rfl (bool_and_right c1)))
          (bool_and_right c2))
        (checkCoreLit_resolve envFrz arena _ _ _ (bool_and_right c3)))
      (checkCoreLit_resolve envFrz arena _ _ _ (bool_and_right h))
  · -- 9: specShrShrAdd
    intro envFrz arena _ _ lhs rhs cw h
    dsimp only [specShrShrAdd] at h
    dsimp only [specShrShrAdd]
    have c5 := bool_and_left h; have c4 := bool_and_left c5
    have c3 := bool_and_left c4; have c2 := bool_and_left c3
    have c1 := bool_and_left c2
    refine bool_and_intro
      (bool_and_intro
        (bool_and_intro
          (bool_and_intro
            (bool_and_intro
              (bool_and_intro
                (checkCoreBin1_resolve_nonFreeze envFrz arena _ _ _ _ rfl (bool_and_left c1))
                (checkCoreBin1_resolve_nonFreeze envFrz arena lhs _ _ _ rfl (bool_and_right c1)))
              (checkCoreBin1_resolve_nonFreeze envFrz arena rhs _ _ _ rfl (bool_and_right c2)))
            (bool_and_right c3))
          (checkCoreLit_resolve envFrz arena _ _ _ (bool_and_right c4)))
        (checkCoreLit_resolve envFrz arena _ _ _ (bool_and_right c5)))
      (checkCoreLit_resolve envFrz arena _ _ _ (bool_and_right h))
  · -- 10: specNotSubOneToNeg
    intro envFrz arena _ _ lhs rhs cw h
    dsimp only [specNotSubOneToNeg] at h
    dsimp only [specNotSubOneToNeg]
    have c3 := bool_and_left h; have c2 := bool_and_left c3
    have c1 := bool_and_left c2
    refine bool_and_intro
      (bool_and_intro
        (bool_and_intro
          (bool_and_intro
            (checkCoreBin1_resolve_nonFreeze envFrz arena _ _ _ _ rfl (bool_and_left c1))
            (checkCoreUn1_resolve_nonFreeze envFrz arena lhs _ _ rfl (bool_and_right c1)))
          (checkCoreBin1_resolve_nonFreeze envFrz arena rhs _ _ _ rfl (bool_and_right c2)))
        (checkCoreLit_resolve envFrz arena _ _ _ (bool_and_right c3)))
      (checkCoreLit_resolve envFrz arena _ _ _ (bool_and_right h))
  · -- 11: specMaskPow2Elide
    intro envFrz arena ctx _ lhs rhs cw h
    dsimp only [specMaskPow2Elide] at h
    dsimp only [specMaskPow2Elide]
    cases hG : idxTrieGet ctx cw.fIdx with
    | none => rw [hG] at h; nomatch h
    | some fc =>
      rw [hG] at h
      cases fc with
      | ltPow2 gid fExp =>
        have c5 := bool_and_left h; have c4 := bool_and_left c5
        have c3 := bool_and_left c4; have c2 := bool_and_left c3
        have c1 := bool_and_left c2
        refine bool_and_intro
          (bool_and_intro
            (bool_and_intro
              (bool_and_intro
                (bool_and_intro
                  (bool_and_intro (bool_and_left c1) (bool_and_right c1))
                  (bool_and_right c2))
                (checkCoreBin1_resolve_nonFreeze envFrz arena lhs _ _ _ rfl (bool_and_right c3)))
              (checkCoreLit_resolve envFrz arena _ _ _ (bool_and_right c4)))
            (by rw [checkNodeWidth_resolve]; exact bool_and_right c5))
          (bool_and_right h)
      | ltConst _ _ => nomatch h
      | geConst _ _ => nomatch h
      | nonzero _ => nomatch h
      | addNoOverflow _ _ _ => nomatch h
      | subNoUnderflow _ _ => nomatch h
      | mulNoOverflow _ _ _ => nomatch h
  · -- 12: specPromoteAddNuw
    intro envFrz arena ctx _ lhs rhs cw h
    dsimp only [specPromoteAddNuw] at h
    dsimp only [specPromoteAddNuw]
    cases hG : idxTrieGet ctx cw.fIdx with
    | none => rw [hG] at h; nomatch h
    | some fc =>
      rw [hG] at h
      cases fc with
      | addNoOverflow gw ga gb =>
        have c5 := bool_and_left h; have c4 := bool_and_left c5
        have c3 := bool_and_left c4; have c2 := bool_and_left c3
        have c1 := bool_and_left c2
        refine bool_and_intro
          (bool_and_intro
            (bool_and_intro
              (bool_and_intro
                (bool_and_intro
                  (bool_and_intro (bool_and_left c1) (bool_and_right c1))
                  (bool_and_right c2))
                (by rw [checkNodeWidth_resolve]; exact bool_and_right c3))
              (by rw [checkNodeWidth_resolve]; exact bool_and_right c4))
            (checkCoreBin1_resolve_nonFreeze envFrz arena lhs _ _ _ rfl (bool_and_right c5)))
          (checkCoreBin1_resolve_nonFreeze envFrz arena rhs _ _ _ rfl (bool_and_right h))
      | ltPow2 _ _ => nomatch h
      | ltConst _ _ => nomatch h
      | geConst _ _ => nomatch h
      | nonzero _ => nomatch h
      | subNoUnderflow _ _ => nomatch h
      | mulNoOverflow _ _ _ => nomatch h
  · -- 13: specPromoteSubNuw
    intro envFrz arena ctx _ lhs rhs cw h
    dsimp only [specPromoteSubNuw] at h
    dsimp only [specPromoteSubNuw]
    cases hG : idxTrieGet ctx cw.fIdx with
    | none => rw [hG] at h; nomatch h
    | some fc =>
      rw [hG] at h
      cases fc with
      | subNoUnderflow ga gb =>
        have c4 := bool_and_left h; have c3 := bool_and_left c4
        have c2 := bool_and_left c3; have c1 := bool_and_left c2
        refine bool_and_intro
          (bool_and_intro
            (bool_and_intro
              (bool_and_intro
                (bool_and_intro (bool_and_left c1) (bool_and_right c1))
                (by rw [checkNodeWidth_resolve]; exact bool_and_right c2))
              (by rw [checkNodeWidth_resolve]; exact bool_and_right c3))
            (checkCoreBin1_resolve_nonFreeze envFrz arena lhs _ _ _ rfl (bool_and_right c4)))
          (checkCoreBin1_resolve_nonFreeze envFrz arena rhs _ _ _ rfl (bool_and_right h))
      | ltPow2 _ _ => nomatch h
      | ltConst _ _ => nomatch h
      | geConst _ _ => nomatch h
      | nonzero _ => nomatch h
      | addNoOverflow _ _ _ => nomatch h
      | mulNoOverflow _ _ _ => nomatch h
  · -- 14: specPromoteMulNuw
    intro envFrz arena ctx _ lhs rhs cw h
    dsimp only [specPromoteMulNuw] at h
    dsimp only [specPromoteMulNuw]
    cases hG : idxTrieGet ctx cw.fIdx with
    | none => rw [hG] at h; nomatch h
    | some fc =>
      rw [hG] at h
      cases fc with
      | mulNoOverflow gw ga gb =>
        have c5 := bool_and_left h; have c4 := bool_and_left c5
        have c3 := bool_and_left c4; have c2 := bool_and_left c3
        have c1 := bool_and_left c2
        refine bool_and_intro
          (bool_and_intro
            (bool_and_intro
              (bool_and_intro
                (bool_and_intro
                  (bool_and_intro (bool_and_left c1) (bool_and_right c1))
                  (bool_and_right c2))
                (by rw [checkNodeWidth_resolve]; exact bool_and_right c3))
              (by rw [checkNodeWidth_resolve]; exact bool_and_right c4))
            (checkCoreBin1_resolve_nonFreeze envFrz arena lhs _ _ _ rfl (bool_and_right c5)))
          (checkCoreBin1_resolve_nonFreeze envFrz arena rhs _ _ _ rfl (bool_and_right h))
      | ltPow2 _ _ => nomatch h
      | ltConst _ _ => nomatch h
      | geConst _ _ => nomatch h
      | nonzero _ => nomatch h
      | addNoOverflow _ _ _ => nomatch h
      | subNoUnderflow _ _ => nomatch h
  · -- 15: specLandZero
    intro envFrz arena _ safe lhs rhs cw h
    dsimp only [specLandZero] at h
    dsimp only [specLandZero]
    have c2 := bool_and_left h; have c1 := bool_and_left c2
    refine bool_and_intro
      (bool_and_intro
        (bool_and_intro
          (checkCoreBin1_resolve_nonFreeze envFrz arena lhs _ _ _ rfl (bool_and_left c1))
          (checkCoreLit_resolve envFrz arena _ _ _ (bool_and_right c1)))
        (by rw [isKnownSafe_resolve]; exact bool_and_right c2))
      (bool_and_right h)
  · -- 16: specMulZero
    intro envFrz arena _ safe lhs rhs cw h
    dsimp only [specMulZero] at h
    dsimp only [specMulZero]
    have c2 := bool_and_left h; have c1 := bool_and_left c2
    refine bool_and_intro
      (bool_and_intro
        (bool_and_intro
          (checkCoreBin1_resolve_nonFreeze envFrz arena lhs _ _ _ rfl (bool_and_left c1))
          (checkCoreLit_resolve envFrz arena _ _ _ (bool_and_right c1)))
        (by rw [isKnownSafe_resolve]; exact bool_and_right c2))
      (bool_and_right h)
  · -- 17: specDropAddNuw
    intro envFrz arena _ _ lhs rhs cw h
    dsimp only [specDropAddNuw] at h
    dsimp only [specDropAddNuw]
    exact bool_and_intro
      (checkCoreBin1_resolve_nonFreeze envFrz arena lhs _ _ _ rfl (bool_and_left h))
      (checkCoreBin1_resolve_nonFreeze envFrz arena rhs _ _ _ rfl (bool_and_right h))
  · -- 18: specDropSubNuw
    intro envFrz arena _ _ lhs rhs cw h
    dsimp only [specDropSubNuw] at h
    dsimp only [specDropSubNuw]
    exact bool_and_intro
      (checkCoreBin1_resolve_nonFreeze envFrz arena lhs _ _ _ rfl (bool_and_left h))
      (checkCoreBin1_resolve_nonFreeze envFrz arena rhs _ _ _ rfl (bool_and_right h))
  · -- 19: specDropMulNuw
    intro envFrz arena _ _ lhs rhs cw h
    dsimp only [specDropMulNuw] at h
    dsimp only [specDropMulNuw]
    exact bool_and_intro
      (checkCoreBin1_resolve_nonFreeze envFrz arena lhs _ _ _ rfl (bool_and_left h))
      (checkCoreBin1_resolve_nonFreeze envFrz arena rhs _ _ _ rfl (bool_and_right h))
  · -- 20: specNegShlMaskZero
    intro envFrz arena _ safe lhs rhs cw h
    dsimp only [specNegShlMaskZero] at h
    dsimp only [specNegShlMaskZero]
    have c7 := bool_and_left h; have c6 := bool_and_left c7
    have c5 := bool_and_left c6; have c4 := bool_and_left c5
    have c3 := bool_and_left c4; have c2 := bool_and_left c3
    have c1 := bool_and_left c2
    refine bool_and_intro
      (bool_and_intro
        (bool_and_intro
          (bool_and_intro
            (bool_and_intro
              (bool_and_intro
                (bool_and_intro
                  (bool_and_intro (bool_and_left c1)
                    (by rw [isKnownSafe_resolve]; exact bool_and_right c1))
                  (checkCoreLit_resolve envFrz arena _ _ _ (bool_and_right c2)))
                (checkCoreLit_resolve envFrz arena _ _ _ (bool_and_right c3)))
              (checkCoreLit_resolve envFrz arena _ _ _ (bool_and_right c4)))
            (checkCoreBin1_resolve_nonFreeze envFrz arena _ _ _ _ rfl (bool_and_right c5)))
          (checkCoreBin1_resolve_nonFreeze envFrz arena _ _ _ _ rfl (bool_and_right c6)))
        (checkCoreBin1_resolve_nonFreeze envFrz arena lhs _ _ _ rfl (bool_and_right c7)))
      (bool_and_right h)

theorem freezeRuleSpecs_oraclePreserving :
    AllOraclePreserving freezeRuleSpecs := by
  refine ⟨?_, ?_, ?_, ?_, True.intro⟩
  · -- 21: specInsertFreeze
    intro envFrz arena _ _ lhs rhs cw h
    dsimp only [specInsertFreeze] at h
    dsimp only [specInsertFreeze]
    exact bool_and_intro
      (checkCoreUnFreeze_resolve envFrz arena rhs cw.w lhs (bool_and_left h))
      (by rw [checkNodeWidth_resolve]; exact bool_and_right h)
  · -- 22: specFreezeIdemp
    intro envFrz arena _ _ lhs rhs cw h
    dsimp only [specFreezeIdemp] at h
    dsimp only [specFreezeIdemp]
    exact bool_and_intro
      (checkCoreUnFreeze_resolve envFrz arena lhs cw.w rhs (bool_and_left h))
      (checkCoreUnFreeze_resolve envFrz arena rhs cw.w cw.n0 (bool_and_right h))
  · -- 23: specFreezeDefinedLit
    intro envFrz arena _ _ lhs rhs cw h
    dsimp only [specFreezeDefinedLit] at h
    dsimp only [specFreezeDefinedLit]
    exact bool_and_intro
      (checkCoreUnFreeze_resolve envFrz arena lhs cw.w rhs (bool_and_left h))
      (checkCoreLit_resolve envFrz arena rhs cw.w cw.imm0 (bool_and_right h))
  · -- 24: specFreezeDefinedVar
    intro envFrz arena _ _ lhs rhs cw h
    dsimp only [specFreezeDefinedVar] at h
    dsimp only [specFreezeDefinedVar]
    exact bool_and_intro
      (checkCoreUnFreeze_resolve envFrz arena lhs cw.w rhs (bool_and_left h))
      (checkCoreVar_resolve envFrz arena rhs cw.w cw.imm0 (bool_and_right h))

theorem coreFreezeRuleSpecs_oraclePreserving :
    AllOraclePreserving coreFreezeRuleSpecs :=
  allOraclePreserving_append coreDefaultRuleSpecs_oraclePreserving
    freezeRuleSpecs_oraclePreserving

/-- Specialized universal oracle soundness theorem for the full 25-rule
`coreFreezeRuleSpecs` pack. -/
theorem verifyCoreFreezeGoal_sound (env envFrz : Nat → Nat)
    (arena : IdxTrie CoreNode) (ctx : IdxTrie CoreFact)
    (steps : BinSeq (Nat × OpenStep CoreRuleWitness))
    (lhsId rhsId : Nat) (reqRel : RelKind)
    (hCtx : CoreCtxTrieHolds env (resolveFreezeArena envFrz arena) ctx)
    (hGoal : verifyOpenDagGoal coreFreezeRuleSpecs arena ctx steps lhsId rhsId
               reqRel = true) :
    ValOutcome.evalRel reqRel
      (evalCoreNodeWithOracle env envFrz arena lhsId)
      (evalCoreNodeWithOracle env envFrz arena rhsId) :=
  verifyOpenDagGoal_oracle_sound coreFreezeRuleSpecs coreFreezeRulePack.sound
    coreFreezeRuleSpecs_oraclePreserving env envFrz arena ctx steps lhsId rhsId
    reqRel hCtx hGoal

/-- Shielded `.refines` corollary for `coreFreezeRuleSpecs`. -/
theorem verifyCoreFreezeGoal_sound_refines (env envFrz : Nat → Nat)
    (arena : IdxTrie CoreNode) (ctx : IdxTrie CoreFact)
    (steps : BinSeq (Nat × OpenStep CoreRuleWitness))
    (lhsId rhsId : Nat)
    (hCtx : CoreCtxTrieHolds env (resolveFreezeArena envFrz arena) ctx)
    (hGoal : verifyOpenDagGoal coreFreezeRuleSpecs arena ctx steps lhsId rhsId
               .refines = true) :
    CoreRefinesProp
      (evalCoreNodeWithOracle env envFrz arena lhsId)
      (evalCoreNodeWithOracle env envFrz arena rhsId) :=
  ⟨verifyCoreFreezeGoal_sound env envFrz arena ctx steps lhsId rhsId .refines
    hCtx hGoal⟩

/-! ## 6. Mechanized `FreezeId` Correlation & Nondeterminism Counterexamples -/

/-- Witness oracle choosing `0` for `FreezeId 0` and `1` for every other tag. -/
@[expose] def splitFreezeOracle (tag : Nat) : Nat :=
  match Nat.beq tag 0 with
  | true => 0
  | false => 1

/-- Distinct `FreezeId` tags evaluate independently on `.poison`, so
`freezeTagged 64 0 .poison ≠ freezeTagged 64 1 .poison`. -/
theorem distinct_freeze_tags_not_eq (env : Nat → Nat) :
    evalCoreOpWithOracle env splitFreezeOracle (CoreOp.freezeTagged 64 0)
        [.poison] ≠
      evalCoreOpWithOracle env splitFreezeOracle (CoreOp.freezeTagged 64 1)
        [.poison] := by
  intro h
  cases h

/-- Observable pair `(a == b, c != d)` over four `ValOutcome Nat` values. -/
@[expose] def coreFreezeObsPair (a b c d : ValOutcome Nat) :
    Option (Bool × Bool) :=
  match a with
  | .ok va =>
    match b with
    | .ok vb =>
      match c with
      | .ok vc =>
        match d with
        | .ok vd => some (Nat.beq va vb, !(Nat.beq vc vd))
        | .poison => none
        | .trap _ => none
        | .immediateUB => none
      | .poison => none
      | .trap _ => none
      | .immediateUB => none
    | .poison => none
    | .trap _ => none
    | .immediateUB => none
  | .poison => none
  | .trap _ => none
  | .immediateUB => none

/-- Under shared `a := freezeTagged 64 0 .poison` and
`b := freezeTagged 64 1 .poison`, observing `(a == b, a != b)` NEVER yields
`some (true, true)` for any oracle `envFrz`. -/
theorem source_shared_freeze_never_both_true (env envFrz : Nat → Nat) :
    coreFreezeObsPair
      (evalCoreOpWithOracle env envFrz (CoreOp.freezeTagged 64 0) [.poison])
      (evalCoreOpWithOracle env envFrz (CoreOp.freezeTagged 64 1) [.poison])
      (evalCoreOpWithOracle env envFrz (CoreOp.freezeTagged 64 0) [.poison])
      (evalCoreOpWithOracle env envFrz (CoreOp.freezeTagged 64 1) [.poison]) ≠
      some (true, true) := by
  dsimp only [coreFreezeObsPair, evalCoreOpWithOracle, resolveFreezeOp,
    CoreOp.freezeTagged, CoreOp.freeze, evalCoreOp, withArg1, evalFreezeW]
  cases Nat.beq (wordW 64 (envFrz 0)) (wordW 64 (envFrz 1)) with
  | true => intro h; cases h
  | false => intro h; cases h

/-- Locally coalescing `freezeTagged 64 1 .poison ~> freezeTagged 64 0 .poison`
at only the first observation produces `(a == a, a != b) = some (true, true)`
under `splitFreezeOracle`, proving local `FreezeId` coalescing is unsound under
DAG sharing. -/
theorem correlated_freeze_local_coalesce_unsound (env : Nat → Nat) :
    coreFreezeObsPair
      (evalCoreOpWithOracle env splitFreezeOracle (CoreOp.freezeTagged 64 0)
        [.poison])
      (evalCoreOpWithOracle env splitFreezeOracle (CoreOp.freezeTagged 64 0)
        [.poison])
      (evalCoreOpWithOracle env splitFreezeOracle (CoreOp.freezeTagged 64 0)
        [.poison])
      (evalCoreOpWithOracle env splitFreezeOracle (CoreOp.freezeTagged 64 1)
        [.poison]) =
      some (true, true) :=
  rfl

end Anneal.Backend.Core

end
