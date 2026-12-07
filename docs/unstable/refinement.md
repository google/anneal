<!--
Copyright 2026 The Fuchsia Authors

Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
<LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
This file may not be copied, modified, or distributed except according to
those terms.
-->

# `refinement`: verification framework, linking, and C/C++ semantics

> **Experimental opt-in on `main`.** Candidate-tier Lean definitions. They are
> not opt-in yet: they run by default, and `-Z refinement` does not yet gate
> them (see [Limitations](#limitations)). Tracking issue:
> https://github.com/google/anneal/issues/31

## What it covers

Three cartridges in `trusted/locks/cartridges.lock.json` carry
`candidate:refinement`:

- `Trusted.Framework` (`trusted/lean/Trusted/Framework.lean` and
  `trusted/lean/Trusted/Framework/Link.lean`): the outer verification claim
  boundary and the language-agnostic linking judgment used for cross-language
  stub discharge;
- `Trusted.CppAst` (`trusted/lean/Trusted/CppAst.lean`) and
  `Trusted.CppSemantics` (5 modules under
  `trusted/lean/Trusted/CppSemantics.lean` and
  `trusted/lean/Trusted/CppSemantics/`): a basic-block representation of C11
  and `-fno-exceptions` C++20 functions and a small-step semantics over it.

A receipt whose proof reaches any of these modules lists `refinement` in
`candidate_features` and in `observed_anneal_unstable_features[]`
(`source: "cartridge"`). Receipts for envelope canonical roots always reach
it.
`cargo anneal inspect --check` rejects such a receipt unless the auditor passes
`--allow-anneal-unstable=refinement`.

## Limitations

These are logged assumptions, not audited facts:

- The framework and C++ semantics have not completed full human review, and
  changes may merge without a human code owner's review.
- The C/C++ semantics cover only the subset described in
  [the trust model](../trust-model.md) (for example, no integer-to-pointer
  casts and no exceptions).
- The capture-side Rust that produces the MIR side of a refinement is also
  candidate-tier and is not reported in any receipt field (see the
  candidate-tier review
  [disclosure](README.md#candidate-tier-review-disclosure)).
- The feature runs by default; `-Z refinement` does not yet gate it.
- In `trusted/locks/cartridges.lock.json`, `Trusted.Framework` lists
  `Trusted.MirAst`, `Trusted.MirModel`, and `Trusted.MirSemantics` as parents
  although its own two modules import none of them. The nested
  `Trusted.Framework.Bridge` and `Trusted.Framework.Instances` cartridges
  import them, and the lock validator accepts a nested cartridge's parent
  outside the enclosing namespace only when the enclosing cartridge already
  depends on it, so `ci/check_cartridges_lock.py` lifts those edges onto
  `Trusted.Framework`. This over-approximation is deliberate and fails safe:
  `Trusted.Framework` cannot be marked `vetted` before those three cartridges
  are, and deriving features from declaration names reports `mir_ast` and
  `mir_semantics` for anything that reaches `Trusted.Framework`, including
  C++-only proofs.

## Graduation checklist

- [ ] **Correspondence coverage:** the claim boundary and linking judgment
  are exercised by the correspondence and refinement proofs that consume them,
  including at least one end-to-end cross-language stub discharge.
- [ ] **Guard-mutation coverage:** any guard-bearing definitions in the
  graduating modules have a `ci/guard_mutation/` catalog listed in
  `ci/check_guard_mutation.py`.
- [ ] **First-customer `zerocopy` verification:** a `zerocopy` target in
  `ci/verify_zerocopy.py` verifies through the graduated framework.
- [ ] **Dependencies graduated first:** every parent of the graduating
  cartridges in `trusted/locks/cartridges.lock.json` is already `vetted`
  (for `Trusted.Framework`, this includes the three MIR cartridges above).
- [ ] Human review of the full module closure, then: change the headers to
  `-- anneal-trust-tier: vetted`, mark the cartridges `vetted` in
  `trusted/locks/cartridges.lock.json` (refreshing
  `trusted/locks/verdict-locks.sha256`), add the paths to `.github/CODEOWNERS`,
  delete `refinement.toml`, and replace this page with a redirect stub.
