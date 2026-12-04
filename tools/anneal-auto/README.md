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
  `tools/anneal-auto/AnnealAuto/Core.lean`,
  `tools/anneal-auto/AnnealAuto/Plugin.lean`,
  `tools/anneal-auto/AnnealAuto/SelfTest.lean`,
  `tools/anneal-auto/AnnealAuto/SimpAttr.lean`):**
  Lives outside `theory/` so `TrustedBoundary.lean`'s Pass-1 syntax and import
  allowlists remain unchanged. This frontend is standalone and currently
  exercised in CI by `ci/test_anneal_auto.py` (it is not yet bundled into
  `cargo-anneal` target builds or wired into `con-ron`; integrating it—including
  any `cargo-anneal` `--plugin` invocation—into crate verification is future
  work). `AnnealAuto.Core` imports strictly `Lean` and references
  `Anneal.Auto.*` reflection lemmas by `Name`, allowing `AnnealAuto.Plugin` to
  be compiled manually into a builtin-registered native plugin
  (`libAnnealAuto_Plugin.so`) loaded via `lean --plugin=libAnnealAuto_Plugin.so`
  so standalone proof files import only object-level `Anneal.Auto` (zero
  `import Lean`). No `tree_to_dag`-bypassing or `grind`-enabling tactic is
  registered in `AnnealAuto.Plugin`, and standalone `lin_cert`, `div_lemma`, and
  `bv_bridge` are dual-filtered in both `AnnealAuto.lean` and
  `AnnealAuto.Plugin`. Proof terms produced by `anneal_auto`, `lin_cert`,
  `div_lemma`, and `bv_bridge` are checked by Lean's kernel during elaboration;
  `addDeferredThm` and `addDeferredEqThm` terms emitted under
  `debug.skipKernelTC = true` defer kernel type-checking and axiom-ceiling
  verification until `replayDiffCheck` (`Environment.replay` +
  `Lean.collectAxioms`).

## Capabilities

1. **`@[anneal_simp]`:** Curated simplification set containing `{propext}`-only
   `Anneal.BitVec`, `Anneal.Auto.LinCert`, `Anneal.Auto`, and core `Nat`/`Bool`
   lemmas, plus `*_std` syntax bridges for `Init.Data.BitVec.Basic`'s
   `&&&`/`|||`/`^^^`/`~~~` operators (which carry those core operators'
   `Quot.sound` in their statements and only fire on goals already using those
   operators, gated by `AxiomCeiling`).
2. **`div_lemma` & `bv_bridge`:** Dedicated `{propext}` modular alignment
   (`Nat.mod`/`%` congruence via `Anneal.Auto.LinCert`) and funext-free
   `BitVec` ↔ `Nat.testBit` bridge stages (reducing bit-mask queries via
   `Anneal.Auto.bv_getMsbD_eq_testBit` + `nat_testBit_{land,lor,xor}` with zero
   `Classical.choice` and zero `Init.Data.BitVec.Lemmas`).
3. **`lin_cert`:** Pure-Lean bounded Fourier-Motzkin Farkas oracle
   (`maxRows := 4000`) emitting `Anneal.Auto.LinCert.farkas_contradiction` +
   `BoolCertCut.seal` terms using strictly `{propext}`.
4. **`anneal_auto` (Dual-Filtered Anti-Bloat Ordering):**
   - **Full `import AnnealAuto` frontend (`AnnealAuto.lean`):** Orders
     `rfl`/`assumption` -> closed ground `decide` -> `div_lemma` -> `bv_bridge`
     -> `simp only [anneal_simp, *]` -> `lin_cert` ahead of dual-filtered
     `omega`/`bv_omega` (with `Iff` splitting to avoid `Classical.choice` leaks
     on `<->`), supports `using [...]` hints, and retains `grind` solely under
     explicit opt-in `(ceiling := full)`.
   - **Builtin native plugin (`AnnealAuto.Plugin`,
     `--plugin=libAnnealAuto_Plugin.so`):** Orders `rfl`/`assumption` -> closed
     ground `decide` -> `div_lemma` -> `bv_bridge` -> `lin_cert` ahead of
     dual-filtered `omega`/`bv_omega` (with `Iff` splitting). To keep customer
     proof files free of `import Lean`, `AnnealAuto.Plugin` omits
     `simp only [anneal_simp, *]`, `using [...]` hints, and `(ceiling := full)`
     / `grind`, and exposes `anneal_auto` (optional `(ceiling := propext)` or
     `(ceiling := quotsound)`), `anneal_auto_propext`,
     `anneal_auto_lincert_only`, `lin_cert`, `div_lemma`, and `bv_bridge`.
   - **Aux-inclusive dual filter (shared via `AnnealAuto.Core`):** Every stage
     passes BOTH `Lean.collectAxioms` (unconditionally rejecting compiler
     reflection and rejecting `Lean.Grind.*` on default ceilings) AND
     aux-inclusive `tree_to_dag` caps: proof + newly added / current-module
     auxiliary proofs `<= 25` for generated stages (`<= 50` for
     `omega`/`bv_omega`), plus a uniform statement-inclusive cap `<= 50` across
     all stages.
5. **Core `Lean.addDecl` deferred certificates (`addDeferredThm`,
   `addDeferredEqThm`, `replayDiffCheck`):** Registers closed-computation
   theorems directly via Core `Lean.addDecl` without elaborator `Meta.isDefEq`
   unfolding, enforcing kernel type-checking and axiom-ceiling checks via
   `replayDiffCheck` (`Environment.replay` + `Lean.collectAxioms`).

## Running the Test Suites

Pass-1-audited theory (bundled `Anneal.Auto`, `Anneal.Auto.LinCert`,
`Anneal.BitVec`, plus non-bundled `Anneal.Auto.Canaries`) is verified in CI by
`anneal-audit-tests` (`boundary_audit` and `kernel_physics`).

The untrusted frontend's Lean module closure (`AnnealAuto.lean`,
`AnnealAuto/Core.lean`, `AnnealAuto/Plugin.lean`, `AnnealAuto/SelfTest.lean`,
and `AnnealAuto/SimpAttr.lean`) is compiled and verified in CI by
`ci/test_anneal_auto.py` inside `bwrap` (`LeanSandbox`) as part of
`anneal-ci-tests` (`./ci/run_anneal_check.sh ci-tests`):

```bash
python3 -I -B -m unittest discover -s ci -p 'test_anneal_auto.py' -v
```

`AnnealAuto/SelfTest.lean` (and `AnnealAuto.lean`'s `Iff`-split self-test) run
inside `ci/test_anneal_auto.py`'s `bwrap` compilation step, compiling
`AnnealAuto/Plugin.lean` under `-DwarningAsError=true` and exercising the
dual-filter `tree_to_dag` caps, `auxLemmasExt` cache expansion, `Lean.Grind.*`
ban, `div_lemma`, `bv_bridge`, fail-closed `evalPluginAuto .full`, and combined
`Iff.intro` re-check guards in-tree.

Building and loading the native shared library (`libAnnealAuto_Plugin.so`) via
`leanc -shared` and `lean --plugin=...` is **not yet wired into `ci/` or
`cargo-anneal`** (sandboxed CI `.so` harness wiring belongs in a separate
Pass-2 `ci/` follow-up PR). To build and invoke `libAnnealAuto_Plugin.so`
manually inside an isolated build directory with the pinned Lean 4 toolchain
from `trusted/lean/lean-toolchain`, emit C from `AnnealAuto/Core.lean` and
`AnnealAuto/Plugin.lean` via `lean -c`, compile and link with
`leanc -O3 -DNDEBUG -DLEAN_EXPORTING -fPIC -shared` against `lInit_shared`,
`lleanshared_1`, `lleanshared_2`, and `lleanshared`, and invoke Lean on a
standalone proof file importing only `Anneal.Auto` via
`lean --plugin=libAnnealAuto_Plugin.so`.

`ci/test_anneal_auto.py` discovers the pinned Lean 4 binary from
`trusted/lean/lean-toolchain` (checking `ANNEAL_LEAN`, the Anneal toolchain
cache, `~/.elan`, `PATH`, and `/opt/anneal-nix/lean-toolchain/bin/lean`),
compiles the transitive `Trusted.*`, `Anneal.*`, and `AnnealAuto.*` `.olean`
closure into a temporary directory, and executes the full positive, negative,
axiom-ceiling, sibling-goal, metavariable-gating, and Core `Lean.addDecl`
deferred-replay suite.
