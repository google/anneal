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
public import Anneal.Backend.SeedO0.Core
public import Anneal.Backend.SeedO0.Lower

public section

/-!
# Verified `withFallback` Translation-Validation Combinator
# (`Anneal.Backend.SeedO0.Fallback`)

Pass-1-pure (`prelude` + locked `Init.*` + `Anneal.InitLemmas`, zero `sorryAx`,
zero `._unsafe_rec`, zero `_sparseCasesOn`, axioms `⊆ {propext}`) formalization
of the fail-safe `withFallback` compilation architecture:

1. **Generic `compileWithFallback` Combinator (`compileWithFallback`,
   `compileWithFallback_always_sound`):** Couples an untrusted optimizing code
   generator `optCompile : Src → Tgt × Cert` and a verified boolean certificate
   checker `checkCert : Src → Tgt → Cert → Bool` with a verified total `-O0`
   seed lowerer `seedO0 : Src → Tgt`. Proves that for ANY untrusted (or even
   adversarially buggy) `optCompile`, the output program ALWAYS satisfies
   `TargetRefinesSrc`.
2. **Concrete `-O0` Machine Instantiation (`O0MachEquivSsa`,
   `O0MachConvergesEquivSsa`, `lowerO0Prog_equiv_ssa`,
   `lowerO0Prog_converges_equiv_ssa`, `compileO0WithFallback`,
   `compileO0WithFallback_always_equiv_ssa`,
   `compileO0ConvergentWithFallback_always_sound`):** Specializes
   `compileWithFallback` to `O0SsaProg → O0MachProg`, guaranteeing 100%
   semantic equivalence to source SSA whether the optimizer certificate is
   accepted or rejected (for both lockstep and CFG-simplifying passes).
-/

namespace Anneal.Backend.SeedO0

open Anneal.InitLemmas

/-! ## 1. Generic `withFallback` Combinator and Unconditional Soundness -/

/-- Result of `compileWithFallback`, tagging whether the optimized candidate
was accepted (`usedOptimized = true`) or rejected in favor of the verified
`-O0` seed (`usedOptimized = false`). -/
structure FallbackResult (Tgt : Type) where
  compiled : Tgt
  usedOptimized : Bool

/-- Generic `withFallback` translation-validation driver: runs the untrusted
optimizer `optCompile`, checks its certificate via `checkCert`, and falls back
to the verified total `-O0` lowerer `seedO0` whenever `checkCert` returns
`false`. -/
@[expose] def compileWithFallback {Src Tgt Cert : Type}
    (optCompile : Src → Tgt × Cert)
    (checkCert : Src → Tgt → Cert → Bool)
    (seedO0 : Src → Tgt)
    (src : Src) : FallbackResult Tgt :=
  let cand := optCompile src
  match checkCert src cand.1 cand.2 with
  | true => { compiled := cand.1, usedOptimized := true }
  | false => { compiled := seedO0 src, usedOptimized := false }

/-- **Universal `withFallback` Soundness (`compileWithFallback_always_sound`):**
If `checkCert` is sound whenever it returns `true` and `seedO0` is
unconditionally sound, then
`(compileWithFallback optCompile checkCert seedO0 src).compiled` satisfies
`TargetRefinesSrc src` for EVERY untrusted `optCompile`. -/
theorem compileWithFallback_always_sound {Src Tgt Cert : Type}
    (TargetRefinesSrc : Src → Tgt → Prop)
    (optCompile : Src → Tgt × Cert)
    (checkCert : Src → Tgt → Cert → Bool)
    (seedO0 : Src → Tgt)
    (hCheckerSound : ∀ src tgt cert,
      checkCert src tgt cert = true → TargetRefinesSrc src tgt)
    (hSeedSound : ∀ src, TargetRefinesSrc src (seedO0 src))
    (src : Src) :
    TargetRefinesSrc src
      (compileWithFallback optCompile checkCert seedO0 src).compiled := by
  dsimp only [compileWithFallback]
  cases hChk : checkCert src (optCompile src).1 (optCompile src).2 with
  | true =>
    exact hCheckerSound src (optCompile src).1 (optCompile src).2 hChk
  | false =>
    exact hSeedSound src

/-- When `checkCert` accepts the untrusted optimizer's certificate,
`compileWithFallback` emits the optimized artifact with `usedOptimized = true`.
-/
theorem compileWithFallback_uses_opt_when_valid {Src Tgt Cert : Type}
    (optCompile : Src → Tgt × Cert)
    (checkCert : Src → Tgt → Cert → Bool)
    (seedO0 : Src → Tgt)
    (src : Src)
    (hOk : checkCert src (optCompile src).1 (optCompile src).2 = true) :
    compileWithFallback optCompile checkCert seedO0 src =
      { compiled := (optCompile src).1, usedOptimized := true } := by
  dsimp only [compileWithFallback]
  rw [hOk]

/-- When `checkCert` rejects the untrusted optimizer's certificate,
`compileWithFallback` deterministically falls back to `seedO0 src` with
`usedOptimized = false`. -/
theorem compileWithFallback_recovers_on_rejected_cert {Src Tgt Cert : Type}
    (optCompile : Src → Tgt × Cert)
    (checkCert : Src → Tgt → Cert → Bool)
    (seedO0 : Src → Tgt)
    (src : Src)
    (hBad : checkCert src (optCompile src).1 (optCompile src).2 = false) :
    compileWithFallback optCompile checkCert seedO0 src =
      { compiled := seedO0 src, usedOptimized := false } := by
  dsimp only [compileWithFallback]
  rw [hBad]

/-! ## 2. Concrete `O0SsaProg → O0MachProg` Fallback Instantiation -/

/-- Exact lockstep per-block fuel observational equivalence between a target
`O0MachProg` and a source `O0SsaProg` across all fuel bounds and initial
environments (suited for basic-block-count-preserving passes and `lowerO0Prog`).
CFG-simplifying passes that change basic-block step counts use
`O0MachConvergesEquivSsa` below. -/
@[expose] def O0MachEquivSsa (src : O0SsaProg) (tgt : O0MachProg) : Prop :=
  ∀ (fuel : Nat) (env : Nat → Nat),
    evalO0MachFuel tgt fuel tgt.entry (initO0MachState env) =
      evalO0SsaFuel src fuel src.entry env

/-- `lowerO0Prog` unconditionally satisfies `O0MachEquivSsa`. -/
theorem lowerO0Prog_equiv_ssa (src : O0SsaProg) :
    O0MachEquivSsa src (lowerO0Prog src) :=
  fun fuel env => lowerO0Prog_preserves_eval src fuel env

/-- Concrete `withFallback` compiler pipeline from `O0SsaProg` to `O0MachProg`
backed by `lowerO0Prog`, pairing with both
`compileO0WithFallback_always_equiv_ssa` (lockstep per-block fuel equivalence)
and `compileO0ConvergentWithFallback_always_sound` (bidirectional convergent
fuel equivalence for CFG-simplifying passes). -/
@[expose] noncomputable def compileO0WithFallback {Cert : Type}
    (optCompile : O0SsaProg → O0MachProg × Cert)
    (checkCert : O0SsaProg → O0MachProg → Cert → Bool)
    (src : O0SsaProg) : FallbackResult O0MachProg :=
  compileWithFallback optCompile checkCert lowerO0Prog src

/-- **Unconditional End-to-End `O0SsaProg → O0MachProg` Fallback Soundness
(`compileO0WithFallback_always_equiv_ssa`):** For any untrusted optimizer
`optCompile` and sound certificate checker `checkCert`,
`(compileO0WithFallback optCompile checkCert src).compiled` is observationally
equivalent to `src` for all `fuel` and `env`. -/
theorem compileO0WithFallback_always_equiv_ssa {Cert : Type}
    (optCompile : O0SsaProg → O0MachProg × Cert)
    (checkCert : O0SsaProg → O0MachProg → Cert → Bool)
    (hCheckerSound : ∀ src tgt cert,
      checkCert src tgt cert = true → O0MachEquivSsa src tgt)
    (src : O0SsaProg) :
    O0MachEquivSsa src
      (compileO0WithFallback optCompile checkCert src).compiled :=
  compileWithFallback_always_sound O0MachEquivSsa optCompile checkCert
    lowerO0Prog hCheckerSound lowerO0Prog_equiv_ssa src

/-- Bidirectional fuel-flexible observational equivalence between a target
`O0MachProg` and a source `O0SsaProg`:
1. Every source outcome at fuel `fSrc` is matched by some target fuel `fTgt`,
   and
2. Every target outcome at fuel `fTgt` is matched by some source fuel `fSrc`.
This allows CFG-simplifying optimizations (such as jump threading or block
merging) to reach the same terminal outcome under a different block-fuel count
while preventing a terminating/trapping target from vacuously matching a
diverging source (`∀ fSrc, evalO0SsaFuel src fSrc = .exhausted`). -/
@[expose] def O0MachConvergesEquivSsa (src : O0SsaProg) (tgt : O0MachProg) :
    Prop :=
  (∀ (fSrc : Nat) (env : Nat → Nat),
    ∃ (fTgt : Nat),
      evalO0MachFuel tgt fTgt tgt.entry (initO0MachState env) =
        evalO0SsaFuel src fSrc src.entry env) ∧
  (∀ (fTgt : Nat) (env : Nat → Nat),
    ∃ (fSrc : Nat),
      evalO0SsaFuel src fSrc src.entry env =
        evalO0MachFuel tgt fTgt tgt.entry (initO0MachState env))

/-- Every lockstep `O0MachEquivSsa` equivalence (including `lowerO0Prog`)
implies bidirectional fuel-flexible `O0MachConvergesEquivSsa`. -/
theorem o0MachConvergesEquivSsa_of_equiv {src : O0SsaProg} {tgt : O0MachProg}
    (hEq : O0MachEquivSsa src tgt) :
    O0MachConvergesEquivSsa src tgt :=
  ⟨fun fSrc env => ⟨fSrc, hEq fSrc env⟩,
   fun fTgt env => ⟨fTgt, Eq.symm (hEq fTgt env)⟩⟩

/-- `lowerO0Prog` unconditionally satisfies fuel-flexible
`O0MachConvergesEquivSsa`. -/
theorem lowerO0Prog_converges_equiv_ssa (src : O0SsaProg) :
    O0MachConvergesEquivSsa src (lowerO0Prog src) :=
  o0MachConvergesEquivSsa_of_equiv (lowerO0Prog_equiv_ssa src)

/-- **Unconditional Fuel-Flexible Fallback Soundness
(`compileO0ConvergentWithFallback_always_sound`):** Allows CFG-simplifying
optimizations whose certificate checker establishes `O0MachConvergesEquivSsa`
while still falling back safely to `lowerO0Prog`. -/
theorem compileO0ConvergentWithFallback_always_sound {Cert : Type}
    (optCompile : O0SsaProg → O0MachProg × Cert)
    (checkCert : O0SsaProg → O0MachProg → Cert → Bool)
    (hCheckerSound : ∀ src tgt cert,
      checkCert src tgt cert = true → O0MachConvergesEquivSsa src tgt)
    (src : O0SsaProg) :
    O0MachConvergesEquivSsa src
      (compileO0WithFallback optCompile checkCert src).compiled :=
  compileWithFallback_always_sound O0MachConvergesEquivSsa optCompile checkCert
    lowerO0Prog hCheckerSound lowerO0Prog_converges_equiv_ssa src

end Anneal.Backend.SeedO0

end
