-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

module
prelude
public import Anneal.Generics.ClaimShape
public import Anneal.Generics.SymTy
public import Anneal.Generics.Contracts
public import Anneal.Generics.Containment
public import Anneal.Generics.ConstSkel

@[expose] public section

/-!
# Zero-TCB Generics, Trait Contracts, and Const-Skeleton Theory
(`Anneal.Generics`)

Umbrella module re-exporting the `0`-TCB `Anneal.Generics.*` modules:

- `Anneal.Generics.ClaimShape`: `GenArgs`, body families, universal vs.
  instance-scoped claim shapes, `∀`-elimination transfer, seven-class
  hypothesis vocabulary, `predicates_of` disposition mapping, and anti-vacuity
  witnesses.
- `Anneal.Generics.SymTy`: `copyOkV2`, `sizedV2`, `reprCLayout`,
  `ReprTransparentOk`, `dstLayoutOf`, and symbolic `MirTy` inversion lemmas.
- `Anneal.Generics.Contracts`: `unsafe trait` safety contracts (`FromZeros`,
  `FromBytes`, `Unaligned`, `Immutable`, `KnownLayout`, `ZeroValidAtomic`),
  selection-consistency reflection, derive-shape lemmas, and negative canaries.
- `Anneal.Generics.Containment`: `UnknownSafeCall` provenance-reachability
  frame (`Reach*`) and `Contained` judgment with negative frame canary.
- `Anneal.Generics.ConstSkel`: kernel-reducible `0`-TCB const-skeleton evaluator
  (`evalSkel`) supporting panic-collapsed `StaticAssert`, `NonZero`,
  `Option<int>`, structs, enums, and crate-local `const fn` skeletons.
-/
