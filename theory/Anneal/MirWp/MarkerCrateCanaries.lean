-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

module
prelude
public import Init.NotationExtra
public import Init.Data.List.Basic
public import Init.Data.ByteArray.Bootstrap
public import Init.Data.String.Bootstrap
public import Trusted
public import Trusted.MirAst
public import Trusted.MirSemantics
public import Anneal.MirWp
public import Anneal.MirWp.MarkerCrate

public section

namespace Anneal.MirWp.MarkerCrateCanaries

open Trusted.MirAst Trusted.MirSemantics Anneal.MirWp Anneal.MirWp.MarkerCrate

/-!
# Pass-1 Canaries for `Anneal.MirWp.MarkerCrate` Shape-Split Shard Trees

Non-bundled (`theory/bundle-manifest.json`-excluded, Pass-1-audited) positive
and negative canaries exercising the `Anneal.MirWp.MarkerCrate` Part 4
shard-tree combinators at default `maxRecDepth 512` under axioms `⊆ [propext]`:

1. **Positive safe shard-tree canary:** two-shard binary `List.append` tree
   with chunked `stringAppend`/`String.ofList` identities discharged via
   `stringAppend_ofList_congr`, `cons_congr`, `not_stringIsEmpty_of_ofList_eq`,
   `allCanonicalUnitMarkerShapes_append`, `list_map_append_congr`,
   `allNonEmptyIds_append`, `allCanonicalUnitMarkers_of_shapes_tree`,
   `bodiesVerified_of_allCanonicalUnitMarkers`,
   `unitMarkerMemAt_of_allCanonicalUnitMarkers`,
   `nat_blt_zero_of_allCanonicalUnitMarkers`, and `nat_blt_zero_append_left`.
2. **Positive mixed-unsafe shard-tree canary:** two-shard binary `List.append`
   tree mixing safe (`isUnsafe := false`) and unsafe (`isUnsafe := true`)
   zero-arg unit bodies discharged via `allCanonicalZeroArgShapes_append`,
   `allCanonicalZeroArgBodies_of_shapes_tree`,
   `bodiesVerified_of_allCanonicalZeroArgBodies`,
   `zeroArgUnitBodyAt_of_allCanonicalZeroArgBodies`, and
   `nat_blt_zero_of_allCanonicalZeroArgBodies`.
3. **Single-cause negative shape canaries:** `isCanonicalUnitMarkerShape`
   rejects each non-canonical perturbation (non-zero `argumentCount`, mismatched
   `isUnsafe`, `isExternal := true`, non-Rust `abi`, non-unit `locals`, empty
   `basicBlocks`, `cleanup := true`, non-return terminator, and non-unit
   statement).
-/

/-! ## 1. Positive Safe Marker Shard-Tree Canary -/

@[expose] noncomputable def pfxCrate : List Char :=
  ['r', 'u', 's', 't', '-', 'p', 'a', 't', 'h', ':', ':']

@[expose] noncomputable def sfxA : List Char := ['u', '1', '6', '_', 'l', 'e']
@[expose] noncomputable def sfxB : List Char := ['u', '1', '6', '_', 'b', 'e']
@[expose] noncomputable def sfxC : List Char := ['u', '3', '2', '_', 'l', 'e']
@[expose] noncomputable def sfxD : List Char := ['u', '3', '2', '_', 'b', 'e']

@[expose] noncomputable def bodyA : Body :=
  canonicalUnitMarkerBody
    (stringAppend (String.ofList pfxCrate) (String.ofList sfxA)) false

@[expose] noncomputable def bodyB : Body :=
  canonicalUnitMarkerBody
    (stringAppend (String.ofList pfxCrate) (String.ofList sfxB)) false

@[expose] noncomputable def bodyC : Body :=
  canonicalUnitMarkerBody
    (stringAppend (String.ofList pfxCrate) (String.ofList sfxC)) false

@[expose] noncomputable def bodyD : Body :=
  canonicalUnitMarkerBody
    (stringAppend (String.ofList pfxCrate) (String.ofList sfxD)) false

@[expose] noncomputable def shard0 : List Body := [bodyA, bodyB]
@[expose] noncomputable def shard1 : List Body := [bodyC, bodyD]

private noncomputable def specChunk0 : List String :=
  ["rust-path::u16_le", "rust-path::u16_be"]

private noncomputable def specChunk1 : List String :=
  ["rust-path::u32_le", "rust-path::u32_be"]

@[expose] noncomputable def specIds : List String :=
  ["rust-path::u16_le", "rust-path::u16_be",
   "rust-path::u32_le", "rust-path::u32_be"]

@[expose] noncomputable def safeProg : Program := {
  bodies := shard0 ++ shard1
  entryDefId := 0
  pointerWidthBits := 64
  mirProfileVersion := 1
  scope := .unit
  overflowChecks := false
  panicStrategy := .unwind
  hasLocalPanicHandler := true
}

private theorem idA : bodyA.identity = String.ofList (pfxCrate ++ sfxA) :=
  stringAppend_ofList_congr rfl rfl

private theorem idB : bodyB.identity = String.ofList (pfxCrate ++ sfxB) :=
  stringAppend_ofList_congr rfl rfl

private theorem idC : bodyC.identity = String.ofList (pfxCrate ++ sfxC) :=
  stringAppend_ofList_congr rfl rfl

private theorem idD : bodyD.identity = String.ofList (pfxCrate ++ sfxD) :=
  stringAppend_ofList_congr rfl rfl

private theorem specA : String.ofList (pfxCrate ++ sfxA) = "rust-path::u16_le" := by
  dsimp only [pfxCrate, sfxA, List.cons_append, List.nil_append]

private theorem specB : String.ofList (pfxCrate ++ sfxB) = "rust-path::u16_be" := by
  dsimp only [pfxCrate, sfxB, List.cons_append, List.nil_append]

private theorem specC : String.ofList (pfxCrate ++ sfxC) = "rust-path::u32_le" := by
  dsimp only [pfxCrate, sfxC, List.cons_append, List.nil_append]

private theorem specD : String.ofList (pfxCrate ++ sfxD) = "rust-path::u32_be" := by
  dsimp only [pfxCrate, sfxD, List.cons_append, List.nil_append]

private theorem sh_ids_0 : shard0.map Body.identity = specChunk0 :=
  cons_congr (idA.trans specA) (cons_congr (idB.trans specB) rfl)

private theorem sh_ids_1 : shard1.map Body.identity = specChunk1 :=
  cons_congr (idC.trans specC) (cons_congr (idD.trans specD) rfl)

private theorem sh_ne_0 : allNonEmptyIds specChunk0 :=
  allNonEmptyIds_cons (not_stringIsEmpty_of_ofList_eq specA)
    (allNonEmptyIds_cons (not_stringIsEmpty_of_ofList_eq specB) allNonEmptyIds_nil)

private theorem sh_ne_1 : allNonEmptyIds specChunk1 :=
  allNonEmptyIds_cons (not_stringIsEmpty_of_ofList_eq specC)
    (allNonEmptyIds_cons (not_stringIsEmpty_of_ofList_eq specD) allNonEmptyIds_nil)

private theorem safe_all_markers :
    allCanonicalUnitMarkers safeProg.bodies specIds = true :=
  allCanonicalUnitMarkers_of_shapes_tree
    (allCanonicalUnitMarkerShapes_append (rfl : allCanonicalUnitMarkerShapes shard0 = true)
      (rfl : allCanonicalUnitMarkerShapes shard1 = true))
    (list_map_append_congr sh_ids_0 sh_ids_1)
    (allNonEmptyIds_append sh_ne_0 sh_ne_1)
    (by dsimp only [specChunk0, specChunk1, specIds, List.cons_append, List.nil_append])

theorem canary_safe_shard_tree_verified (specs : Specs) :
    (∀ (defId : DefId) (body : Body),
      Trusted.MirSemantics.getElem? safeProg.bodies defId = some body →
      BodyVerified safeProg defId body (specs.safety body.identity)) ∧
    (∀ (defId : DefId) (identity : String),
      Trusted.MirSemantics.getElem? specIds defId = some identity →
      UnitMarkerMemAt safeProg defId identity) ∧
    Nat.blt safeProg.entryDefId safeProg.bodies.length = true ∧
    Nat.blt 0 (shard0 ++ shard1).length = true :=
  ⟨bodiesVerified_of_allCanonicalUnitMarkers rfl rfl rfl safe_all_markers,
   unitMarkerMemAt_of_allCanonicalUnitMarkers rfl rfl rfl safe_all_markers,
   nat_blt_zero_of_allCanonicalUnitMarkers safe_all_markers,
   nat_blt_zero_append_left (nat_blt_zero_cons bodyA [bodyB])⟩

/-! ## 2. Positive Mixed-Unsafe Zero-Arg Shard-Tree Canary -/

@[expose] noncomputable def bodyU : Body :=
  canonicalUnitMarkerBody
    (stringAppend (String.ofList pfxCrate) (String.ofList sfxB)) true

@[expose] noncomputable def mixedShard0 : List Body := [bodyA]
@[expose] noncomputable def mixedShard1 : List Body := [bodyU]

private noncomputable def mixedFlags0 : List Bool := [false]
private noncomputable def mixedFlags1 : List Bool := [true]

private noncomputable def mixedChunk0 : List String := ["rust-path::u16_le"]
private noncomputable def mixedChunk1 : List String := ["rust-path::u16_be"]

@[expose] noncomputable def mixedSpecs : List (String × Bool) :=
  [("rust-path::u16_le", false), ("rust-path::u16_be", true)]

@[expose] noncomputable def mixedProg : Program := {
  bodies := mixedShard0 ++ mixedShard1
  entryDefId := 0
  pointerWidthBits := 64
  mirProfileVersion := 1
  scope := .unit
  overflowChecks := false
  panicStrategy := .unwind
  hasLocalPanicHandler := true
}

private theorem idU : bodyU.identity = String.ofList (pfxCrate ++ sfxB) :=
  stringAppend_ofList_congr rfl rfl

private theorem mixed_ids_0 : mixedShard0.map Body.identity = mixedChunk0 :=
  cons_congr (idA.trans specA) rfl

private theorem mixed_ids_1 : mixedShard1.map Body.identity = mixedChunk1 :=
  cons_congr (idU.trans specB) rfl

private theorem mixed_ne_0 : allNonEmptyIds mixedChunk0 :=
  allNonEmptyIds_cons (not_stringIsEmpty_of_ofList_eq specA) allNonEmptyIds_nil

private theorem mixed_ne_1 : allNonEmptyIds mixedChunk1 :=
  allNonEmptyIds_cons (not_stringIsEmpty_of_ofList_eq specB) allNonEmptyIds_nil

private theorem mixed_all_bodies :
    allCanonicalZeroArgBodies mixedProg.bodies mixedSpecs = true :=
  allCanonicalZeroArgBodies_of_shapes_tree
    (allCanonicalZeroArgShapes_append
      (rfl : allCanonicalZeroArgShapes mixedShard0 mixedFlags0 = true)
      (rfl : allCanonicalZeroArgShapes mixedShard1 mixedFlags1 = true))
    (by dsimp only [mixedFlags0, mixedFlags1, mixedSpecs, List.map, List.cons_append, List.nil_append])
    (list_map_append_congr mixed_ids_0 mixed_ids_1)
    (allNonEmptyIds_append mixed_ne_0 mixed_ne_1)
    (by dsimp only [mixedChunk0, mixedChunk1, mixedSpecs, List.map, List.cons_append, List.nil_append])

theorem canary_mixed_shard_tree_verified (specs : Specs) :
    (∀ (defId : DefId) (body : Body),
      Trusted.MirSemantics.getElem? mixedProg.bodies defId = some body →
      BodyVerified mixedProg defId body (specs.safety body.identity)) ∧
    (∀ (defId : DefId) (e : String × Bool),
      Trusted.MirSemantics.getElem? mixedSpecs defId = some e →
      ZeroArgUnitBodyAt mixedProg defId e.1 e.2) ∧
    Nat.blt mixedProg.entryDefId mixedProg.bodies.length = true :=
  ⟨bodiesVerified_of_allCanonicalZeroArgBodies rfl rfl rfl mixed_all_bodies,
   zeroArgUnitBodyAt_of_allCanonicalZeroArgBodies rfl rfl rfl mixed_all_bodies,
   nat_blt_zero_of_allCanonicalZeroArgBodies mixed_all_bodies⟩

/-! ## 3. Single-Cause Negative Shape Canaries -/

theorem canary_negative_shapes_rejected :
    isCanonicalUnitMarkerShape { bodyA with argumentCount := 1 } false = false ∧
    isCanonicalUnitMarkerShape bodyA true = false ∧
    isCanonicalUnitMarkerShape { bodyA with isExternal := true } false = false ∧
    isCanonicalUnitMarkerShape { bodyA with abi := .c false } false = false ∧
    isCanonicalUnitMarkerShape { bodyA with abi := .system false } false = false ∧
    isCanonicalUnitMarkerShape { bodyA with locals := [.bool] } false = false ∧
    isCanonicalUnitMarkerShape { bodyA with basicBlocks := [] } false = false ∧
    isCanonicalUnitMarkerShape
      { bodyA with basicBlocks := [{ canonicalUnitMarkerBlock with cleanup := true }] }
      false = false ∧
    isCanonicalUnitMarkerShape
      { bodyA with basicBlocks := [{ canonicalUnitMarkerBlock with terminator := .unreachable }] }
      false = false ∧
    isCanonicalUnitMarkerShape
      { bodyA with basicBlocks := [{ canonicalUnitMarkerBlock with statements := [.nop] }] }
      false = false :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

end Anneal.MirWp.MarkerCrateCanaries

end
