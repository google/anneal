<!--
Copyright 2026 The Fuchsia Authors

Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
<LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
This file may not be copied, modified, or distributed except according to
those terms.
-->

# `mir_ast`: captured MIR syntax

> **Experimental opt-in on `main`.** Candidate-tier Lean definitions. They are
> not opt-in yet: they run by default, and `-Z mir_ast` does not yet gate them
> (see [Limitations](#limitations)). Tracking issue:
> https://github.com/google/anneal/issues/31

## What it covers

The `Trusted.MirAst` cartridge in `trusted/locks/cartridges.lock.json`: the
eight modules under `trusted/lean/Trusted/MirAst.lean` and
`trusted/lean/Trusted/MirAst/`, which define the Lean syntax of the MIR bodies,
places, rvalues, statements, terminators, types, and target profile that
`trusted/rustc-capture/` emits. Every module carries
`-- anneal-trust-tier: candidate:mir_ast`.

A receipt whose proof reaches any of these modules lists `mir_ast` in
`candidate_features` and in `observed_anneal_unstable_features[]`
(`source: "cartridge"`). `cargo anneal inspect --check` rejects it unless the
auditor passes `--allow-anneal-unstable=mir_ast`.

## Limitations

These are logged assumptions, not audited facts:

- The definitions have not completed line-by-line review against the Rust
  Reference and `rustc`'s MIR data structures, and may merge without a human
  code owner's review.
- Whether a captured body means what the `rustc` MIR meant depends on
  `trusted/rustc-capture/`, which is also candidate-tier and is not reported in
  any receipt field (see the candidate-tier review
  [disclosure](README.md#candidate-tier-review-disclosure)).
- The feature runs by default; `-Z mir_ast` does not yet gate it.

## Graduation checklist

- [ ] **Correspondence coverage:** every `Trusted.MirAst` constructor used by
  the `mir_semantics` cartridge is exercised by the Pass 2 correspondence
  statements in `trusted/correspondence/` and `correspondence/`.
- [ ] **Guard-mutation coverage:** capture-side validity checks that produce
  `Trusted.MirAst` values are covered by `ci/guard_mutation/extract_*.toml`.
- [ ] **First-customer `zerocopy` verification:** the `zerocopy` targets in
  `ci/verify_zerocopy.py` verify with every reached `MirAst` module vetted.
- [ ] Human review of the full module closure, then: change the headers to
  `-- anneal-trust-tier: vetted`, mark the cartridge `vetted` in
  `trusted/locks/cartridges.lock.json` (refreshing
  `trusted/locks/verdict-locks.sha256`), add the paths to `.github/CODEOWNERS`,
  delete `mir_ast.toml`, and replace this page with a redirect stub.
