<!--
Copyright 2026 The Fuchsia Authors

Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
<LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
This file may not be copied, modified, or distributed except according to
those terms.
-->

# `mir_semantics`: MIR operational semantics

> **Experimental opt-in on `main`.** Candidate-tier Lean definitions. They are
> not opt-in yet: they run by default, and `-Z mir_semantics` does not yet gate
> them (see [Limitations](#limitations)). Tracking issue:
> https://github.com/google/anneal/issues/31

## What it covers

Five cartridges in `trusted/locks/cartridges.lock.json` carry
`candidate:mir_semantics`:

- `Trusted.MirModel` (`trusted/lean/Trusted/MirModel.lean`);
- `Trusted.MirSemantics` (20 modules under
  `trusted/lean/Trusted/MirSemantics.lean` and
  `trusted/lean/Trusted/MirSemantics/`): memory, bytes, layout, enums,
  operators, state, contracts, and the Profile v1 and v2 step functions;
- `Trusted.Correspondence` (6 modules:
  `trusted/correspondence/Trusted/Correspondence.lean` and the 5 under
  `trusted/correspondence/Trusted/Correspondence/`): the reference-adapter
  codec, configuration, evaluation, state, and simulation definitions used by
  Pass 2 correspondence;
- `Trusted.Framework.Bridge` and `Trusted.Framework.Instances`, which connect
  the MIR semantics to the `refinement` framework.

Every proof that `cargo anneal verify` checks today reaches this cartridge, so
every receipt lists `mir_semantics` in `candidate_features` and in
`observed_anneal_unstable_features[]` (`source: "cartridge"`) and is on the
`unstable` channel. `cargo anneal inspect --check` rejects such a receipt
unless the auditor passes `--allow-anneal-unstable=mir_semantics`.

## Limitations

These are logged assumptions, not audited facts:

- The semantics have not completed line-by-line review against the Rust
  Reference, and changes may merge without a human code owner's review.
- Pass 2 correspondence relates these definitions to a reference
  interpreter, but the correspondence adapters are in this same candidate
  cartridge, so the correspondence does not independently vouch for them.
- The captured MIR they execute comes from `trusted/rustc-capture/`, which is
  also candidate-tier and is not reported in any receipt field (see the
  candidate-tier review
  [disclosure](README.md#candidate-tier-review-disclosure)).
- The feature runs by default; `-Z mir_semantics` does not yet gate it.

## Graduation checklist

- [ ] **Correspondence coverage:** each graduating module's step rules are
  covered by locked Pass 2 correspondence statements in
  `trusted/correspondence/` and `correspondence/`, with the adapters reviewed
  alongside them.
- [ ] **Guard-mutation coverage:** every guard in the graduating modules is
  covered by its `ci/guard_mutation/mir_*.toml` catalog and listed in
  `ci/check_guard_mutation.py`.
- [ ] **First-customer `zerocopy` verification:** the `zerocopy` targets in
  `ci/verify_zerocopy.py` verify with every reached semantics module vetted.
- [ ] Human review of the full module closure, then: change the headers to
  `-- anneal-trust-tier: vetted`, mark the cartridges `vetted` in
  `trusted/locks/cartridges.lock.json` (refreshing
  `trusted/locks/verdict-locks.sha256`), add the paths to `.github/CODEOWNERS`,
  delete `mir_semantics.toml`, and replace this page with a redirect stub.
