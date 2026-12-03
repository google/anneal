<!-- Copyright 2026 The Fuchsia Authors

Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
<LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
This file may not be copied, modified, or distributed except according to
those terms. -->

# `anneal-auto` Residual Discharger & Deferred Certificate Helper

`tools/anneal-auto/` provides the untrusted Lean 4 metaprogramming frontend for
Anneal's bundled `Anneal.Auto` proof library (`theory/Anneal/Auto.lean` and
`theory/Anneal/Auto/LinCert.lean`).

## Trust Split

- **Bundled Pass-1 theory (`theory/Anneal/Auto.lean`,
  `theory/Anneal/Auto/LinCert.lean`, `theory/Anneal/BitVec.lean`):**
  Strictly `foundation-lock.json`-only, `{propext}`-only (zero `Quot.sound`,
  zero `Classical.choice`, zero `Lean.ofReduceBool`), Pass-1-audited by
  `anneal-audit`, and registered in `theory/bundle-manifest.json`. Provides the
  reflective Farkas linear-arithmetic checker `Anneal.Auto.LinCert` (sealed
  behind `BoolCertCut`) and constructive `BitVec.getMsbD` lemmas.
- **Untrusted elaborator frontend (`tools/anneal-auto/AnnealAuto.lean`,
  `tools/anneal-auto/AnnealAuto/SimpAttr.lean`):**
  Lives outside `theory/` so `TrustedBoundary.lean`'s Pass-1 syntax and import
  allowlists remain unchanged. This frontend is standalone and currently
  exercised by `ci/test_anneal_auto.py` (it is not yet bundled into
  `cargo-anneal` target builds or wired into `con-ron`; integrating it into
  crate verification is future work). Proof terms produced by `anneal_auto` and
  `lin_cert` are checked by Lean's kernel during elaboration; `addDeferredThm`
  and `addDeferredEqThm` terms emitted under `debug.skipKernelTC = true` defer
  kernel type-checking and axiom-ceiling verification until `replayDiffCheck`
  (`Environment.replay` + `Lean.collectAxioms`).

## Capabilities

1. **`@[anneal_simp]`:** Curated simplification set containing `{propext}`-only
   `Anneal.BitVec`, `Anneal.Auto.LinCert`, `Anneal.Auto`, and core `Nat`/`Bool`
   lemmas, plus `*_std` syntax bridges for `Init.Data.BitVec.Basic`'s
   `&&&`/`|||`/`^^^`/`~~~` operators (which carry those core operators'
   `Quot.sound` in their statements and only fire on goals already using those
   operators, gated by `AxiomCeiling`).
2. **`lin_cert`:** Pure-Lean Fourier-Motzkin Farkas oracle emitting
   `Anneal.Auto.LinCert.farkas_contradiction` + `BoolCertCut.seal` terms using
   strictly `{propext}`.
3. **`anneal_auto`:** Focused, ceiling-gated residual discharger supporting
   `(ceiling := propext)`, `(ceiling := quotsound)` (default), and
   `(ceiling := full)`, with optional `using [h1, h2]` hints. Every candidate
   proof term and `using` hint is checked against `Lean.collectAxioms` before
   acceptance, unconditionally rejecting `Lean.ofReduceBool`,
   `Lean.ofReduceNat`, `Lean.trustCompiler`, and `sorryAx`.
4. **Core `Lean.addDecl` deferred certificates (`addDeferredThm`,
   `addDeferredEqThm`, `replayDiffCheck`):** Registers closed-computation
   theorems directly via Core `Lean.addDecl` without elaborator `Meta.isDefEq`
   unfolding, enforcing kernel type-checking and axiom-ceiling checks via
   `replayDiffCheck` (`Environment.replay` + `Lean.collectAxioms`).

## Running the Test Suite

Pass-1-audited theory (bundled `Anneal.Auto`, `Anneal.Auto.LinCert`,
`Anneal.BitVec`, plus non-bundled `Anneal.Auto.Canaries`) is verified in CI by
`anneal-audit-tests` (`boundary_audit` and `kernel_physics`).

The untrusted frontend (`tools/anneal-auto/AnnealAuto.lean` and
`tools/anneal-auto/AnnealAuto/SimpAttr.lean`) is verified in CI by
`ci/test_anneal_auto.py` as part of `anneal-ci-tests`
(`./ci/run_anneal_check.sh ci-tests`). Run it directly with:

```bash
python3 -I -B -m unittest discover -s ci -p 'test_anneal_auto.py' -v
```

`ci/test_anneal_auto.py` discovers the pinned Lean 4 binary from
`trusted/lean/lean-toolchain` (checking `ANNEAL_LEAN`, the Anneal toolchain
cache, `~/.elan`, `PATH`, and `/opt/anneal-nix/lean-toolchain/bin/lean`),
compiles the transitive `Trusted.*`, `Anneal.*`, and `AnnealAuto.*` `.olean`
closure into a temporary directory, and executes the full positive, negative,
axiom-ceiling, sibling-goal, metavariable-gating, and Core `Lean.addDecl`
deferred-replay suite.
