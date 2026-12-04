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
public import Trusted.MirSemantics

public section

/-!
# Zero-TCB Projection-Folding Combinators (`Anneal.ProjFold`)

Pass-1-portable (`prelude` + `Init.Core` + `Trusted.MirSemantics` only, zero
`._unsafe_rec`, zero `sorry`, admitted theory tactics only) helpers mitigating
Lean 4 kernel `lazy_delta_proj_reduction` memory explosions when equating
nested projections over recursive `Nat`-fuel or multi-field state records.

## Pathology and Mitigation

When the Lean 4 kernel checks `proj (f x) = proj (g y)` directly where `f x`
and `g y` share outer projection structure (for example `Prod.fst` over a
recursive interpreter or monadic bind chain), `is_def_eq_core` can drop the
outer projection via `lazy_delta_proj_reduction` and compare the full underlying
tuples instead of projecting first. Unrelated sibling fields (such as a large
validation trace or auxiliary accumulator parameterized by symbolic fuel
`d + k`) are then reduced and compared even though the target projection ignores
them.

Because `TrustedBoundary.allowedTheorySyntaxKinds` excludes `macro`, `syntax`,
`elab`, and `by_elab` (and `TrustedBoundary.isForbiddenPureImport` /
`TrustedBoundary.isForbiddenTransitiveLibrary` reject `Lean.*` imports) from
`0`-TCB `theory/` modules, `Anneal.ProjFold` provides pure term/lemma
combinators that keep every proof inside the Pass-1 trusted boundary:

1. **Witness-mediated projection folding (`proj_fold_eq`, `proj_fst_fold_eq`,
   `proj2_fold_eq`, ...):**
   Split `proj x = proj y` through an explicit witness `w` (`hx : proj x = w`,
   `hy : proj y = w`), or factor `x = y` before projecting. The kernel checks
   `Eq.trans hx (Eq.symm hy)` without ever equating two raw `Proj` terms.
2. **Meta-first delta projection reduction (`dsimp only [...]`):**
   In tactic proofs on closed or partially reduced projection chains, running
   `dsimp only [fn₁, fn₂, ...]` reduces projections inside Meta
   (`proj := .yesWithDelta`) before kernel checking; omit a trailing `rfl`
   whenever `dsimp only` closes the goal directly.
-/

namespace Anneal.ProjFold

universe u v w z u₁ u₂ u₃

/-! ## 1. Generic Witness-Mediated Projection Folding -/

/-- Fold an equality `proj x = proj y` through an explicit common witness `w`
so the kernel never equates `proj x` and `proj y` directly via
`lazy_delta_proj_reduction`. -/
theorem proj_fold_eq {α : Sort u} {β : Sort v} (proj : α → β)
    {x y : α} {w : β} (hx : proj x = w) (hy : proj y = w) :
    proj x = proj y :=
  Eq.trans hx (Eq.symm hy)

/-- Fold `proj x = proj y` by congruence from `x = y`. -/
theorem proj_fold_congr {α : Sort u} {β : Sort v} (proj : α → β)
    {x y : α} (h : x = y) : proj x = proj y :=
  congrArg proj h

/-- Variant of `proj_fold_eq` for a unary function application
`proj (f a) = proj (f b)` so each side reduces to `w` independently. -/
theorem proj_fold_app_eq {α : Sort u} {β : Sort v} {γ : Sort w}
    (proj : α → β) (f : γ → α) {a b : γ} {w : β}
    (ha : proj (f a) = w) (hb : proj (f b) = w) :
    proj (f a) = proj (f b) :=
  Eq.trans ha (Eq.symm hb)

/-- Variant of `proj_fold_eq` for a binary function application. -/
theorem proj_fold_app2_eq {α : Sort u} {β : Sort v} {γ₁ : Sort w}
    {γ₂ : Sort z} (proj : α → β) (f : γ₁ → γ₂ → α)
    {a₁ b₁ : γ₁} {a₂ b₂ : γ₂} {w : β}
    (ha : proj (f a₁ a₂) = w) (hb : proj (f b₁ b₂) = w) :
    proj (f a₁ a₂) = proj (f b₁ b₂) :=
  Eq.trans ha (Eq.symm hb)

/-- Variant of `proj_fold_eq` for a ternary function application. -/
theorem proj_fold_app3_eq {α : Sort u} {β : Sort v} {γ₁ : Sort u₁}
    {γ₂ : Sort u₂} {γ₃ : Sort u₃} (proj : α → β) (f : γ₁ → γ₂ → γ₃ → α)
    {a₁ b₁ : γ₁} {a₂ b₂ : γ₂} {a₃ b₃ : γ₃} {w : β}
    (ha : proj (f a₁ a₂ a₃) = w) (hb : proj (f b₁ b₂ b₃) = w) :
    proj (f a₁ a₂ a₃) = proj (f b₁ b₂ b₃) :=
  Eq.trans ha (Eq.symm hb)

/-- Fold a two-level nested projection `p₂ (p₁ x) = p₂ (p₁ y)` through a
common witness `w`. -/
theorem proj2_fold_eq {α : Sort u} {β : Sort v} {γ : Sort w}
    (p₂ : β → γ) (p₁ : α → β) {x y : α} {w : γ}
    (hx : p₂ (p₁ x) = w) (hy : p₂ (p₁ y) = w) :
    p₂ (p₁ x) = p₂ (p₁ y) :=
  Eq.trans hx (Eq.symm hy)

/-- Fold a three-level nested projection `p₃ (p₂ (p₁ x)) = p₃ (p₂ (p₁ y))`
through a common witness `w`. -/
theorem proj3_fold_eq {α : Sort u₁} {β : Sort u₂} {γ : Sort u₃} {δ : Sort u}
    (p₃ : γ → δ) (p₂ : β → γ) (p₁ : α → β) {x y : α} {w : δ}
    (hx : p₃ (p₂ (p₁ x)) = w) (hy : p₃ (p₂ (p₁ y)) = w) :
    p₃ (p₂ (p₁ x)) = p₃ (p₂ (p₁ y)) :=
  Eq.trans hx (Eq.symm hy)

/-- Fold a two-level nested projection when the inner projection `p₁ x = p₁ y`
is already equal. -/
theorem proj2_congr {α : Sort u} {β : Sort v} {γ : Sort w}
    (p₂ : β → γ) {p₁ : α → β} {x y : α} (h : p₁ x = p₁ y) :
    p₂ (p₁ x) = p₂ (p₁ y) :=
  congrArg p₂ h

/-- Fold a two-level nested projection via an intermediate inner witness
`m : β` (`p₁ x = m` and `p₁ y = m`). -/
theorem proj2_mid_fold_eq {α : Sort u} {β : Sort v} {γ : Sort w}
    (p₂ : β → γ) (p₁ : α → β) {x y : α} {m : β}
    (hx : p₁ x = m) (hy : p₁ y = m) :
    p₂ (p₁ x) = p₂ (p₁ y) :=
  congrArg p₂ (Eq.trans hx (Eq.symm hy))

/-! ## 2. `Prod` Projection Isolation (`Prod.fst` / `Prod.snd`) -/

@[simp] theorem prod_fst_mk {α : Type u} {β : Type v} (a : α) (b : β) :
    (a, b).1 = a :=
  rfl

@[simp] theorem prod_snd_mk {α : Type u} {β : Type v} (a : α) (b : β) :
    (a, b).2 = b :=
  rfl

/-- Equate `proj p.1 = proj q.1` by reducing each pair's first component to a
shared value `a : α`, isolating the proof from any large or fuel-dependent
`p.2` and `q.2` components. -/
theorem proj_fst_pair_eq {α : Type u} {β : Type v} {γ : Sort w}
    (proj : α → γ) {p q : α × β} {a : α}
    (hp : p.1 = a) (hq : q.1 = a) :
    proj p.1 = proj q.1 :=
  congrArg proj (Eq.trans hp (Eq.symm hq))

/-- Equate `proj p.1 = proj q.1` through a shared outer witness `w : γ` when
`p.1` and `q.1` may differ on fields outside `proj`. -/
theorem proj_fst_fold_eq {α : Type u} {β : Type v} {γ : Sort w}
    (proj : α → γ) {p q : α × β} {w : γ}
    (hp : proj p.1 = w) (hq : proj q.1 = w) :
    proj p.1 = proj q.1 :=
  Eq.trans hp (Eq.symm hq)

/-- Equate `proj p.2 = proj q.2` by reducing each pair's second component to a
shared value `b : β`, isolating the proof from `p.1` and `q.1`. -/
theorem proj_snd_pair_eq {α : Type u} {β : Type v} {γ : Sort w}
    (proj : β → γ) {p q : α × β} {b : β}
    (hp : p.2 = b) (hq : q.2 = b) :
    proj p.2 = proj q.2 :=
  congrArg proj (Eq.trans hp (Eq.symm hq))

/-- Equate `proj p.2 = proj q.2` through a shared outer witness `w : γ`. -/
theorem proj_snd_fold_eq {α : Type u} {β : Type v} {γ : Sort w}
    (proj : β → γ) {p q : α × β} {w : γ}
    (hp : proj p.2 = w) (hq : proj q.2 = w) :
    proj p.2 = proj q.2 :=
  Eq.trans hp (Eq.symm hq)

/-! ## 3. Profile v2 Contract & MIR AST Projection Folding -/

/-- Fold `SpecsV2.safety` equality via a shared witness without exposing
`SpecsV2.property`. -/
theorem specsV2_safety_fold_eq {s₁ s₂ : Trusted.MirSemantics.SpecsV2}
    {w : String → Trusted.MirSemantics.Query → Prop}
    (h₁ : s₁.safety = w) (h₂ : s₂.safety = w) :
    s₁.safety = s₂.safety :=
  Eq.trans h₁ (Eq.symm h₂)

/-- Fold `SpecsV2.property` equality via a shared witness without exposing
`SpecsV2.safety`. -/
theorem specsV2_property_fold_eq {s₁ s₂ : Trusted.MirSemantics.SpecsV2}
    {w : Trusted.MirAst.Program → Prop}
    (h₁ : s₁.property = w) (h₂ : s₂.property = w) :
    s₁.property = s₂.property :=
  Eq.trans h₁ (Eq.symm h₂)

/-- Fold `SafeContractV2.behaviorPre` equality via a shared witness. -/
theorem safeContractV2_behaviorPre_fold_eq
    {c₁ c₂ : Trusted.MirSemantics.SafeContractV2}
    {w : Trusted.MirSemantics.Query → Prop}
    (h₁ : c₁.behaviorPre = w) (h₂ : c₂.behaviorPre = w) :
    c₁.behaviorPre = c₂.behaviorPre :=
  Eq.trans h₁ (Eq.symm h₂)

/-- Fold `SafeContractV2.effects` equality via a shared witness. -/
theorem safeContractV2_effects_fold_eq
    {c₁ c₂ : Trusted.MirSemantics.SafeContractV2}
    {w : Trusted.MirSemantics.EffectMaskV2}
    (h₁ : c₁.effects = w) (h₂ : c₂.effects = w) :
    c₁.effects = c₂.effects :=
  Eq.trans h₁ (Eq.symm h₂)

/-- Fold `(c.effects.allowAbort)` equality via a shared `Bool` witness. -/
theorem safeContractV2_allowAbort_fold_eq
    {c₁ c₂ : Trusted.MirSemantics.SafeContractV2} {w : Bool}
    (h₁ : c₁.effects.allowAbort = w) (h₂ : c₂.effects.allowAbort = w) :
    c₁.effects.allowAbort = c₂.effects.allowAbort :=
  Eq.trans h₁ (Eq.symm h₂)

/-- Fold `SafeContractV2.postReturn` equality via a shared witness without
touching `postAbort` or `behaviorPre`. -/
theorem safeContractV2_postReturn_fold_eq
    {c₁ c₂ : Trusted.MirSemantics.SafeContractV2}
    {w : Trusted.MirSemantics.Query → Trusted.MirSemantics.Out → Prop}
    (h₁ : c₁.postReturn = w) (h₂ : c₂.postReturn = w) :
    c₁.postReturn = c₂.postReturn :=
  Eq.trans h₁ (Eq.symm h₂)

/-- Fold `SafeContractV2.postAbort` equality via a shared witness without
touching `postReturn` or `behaviorPre`. -/
theorem safeContractV2_postAbort_fold_eq
    {c₁ c₂ : Trusted.MirSemantics.SafeContractV2}
    {w : Trusted.MirSemantics.Query → Trusted.MirSemantics.CallerMemory → Prop}
    (h₁ : c₁.postAbort = w) (h₂ : c₂.postAbort = w) :
    c₁.postAbort = c₂.postAbort :=
  Eq.trans h₁ (Eq.symm h₂)

/-- Reduce `SafeContractV2.post c q (.returned out)` to `c.postReturn q out`
without comparing `.postAbort` or `.effects`. -/
theorem safeContractV2_post_returned
    (c : Trusted.MirSemantics.SafeContractV2)
    (q : Trusted.MirSemantics.Query) (out : Trusted.MirSemantics.Out) :
    c.post q (.returned out) = c.postReturn q out :=
  rfl

/-- Reduce `SafeContractV2.post c q (.aborted callerMem)` to
`c.effects.allowAbort = true ∧ c.postAbort q callerMem` without comparing
`.postReturn`. -/
theorem safeContractV2_post_aborted
    (c : Trusted.MirSemantics.SafeContractV2)
    (q : Trusted.MirSemantics.Query)
    (callerMem : Trusted.MirSemantics.CallerMemory) :
    c.post q (.aborted callerMem) =
      (c.effects.allowAbort = true ∧ c.postAbort q callerMem) :=
  rfl

/-- Fold `Program.bodies` equality via a shared witness. -/
theorem program_bodies_fold_eq {p₁ p₂ : Trusted.MirAst.Program}
    {w : List Trusted.MirAst.Body}
    (h₁ : p₁.bodies = w) (h₂ : p₂.bodies = w) :
    p₁.bodies = p₂.bodies :=
  Eq.trans h₁ (Eq.symm h₂)

/-- Fold `Body.identity` equality via a shared witness without expanding
`Body.basicBlocks` or `Body.locals`. -/
theorem body_identity_fold_eq {b₁ b₂ : Trusted.MirAst.Body} {w : String}
    (h₁ : b₁.identity = w) (h₂ : b₂.identity = w) :
    b₁.identity = b₂.identity :=
  Eq.trans h₁ (Eq.symm h₂)

/-- Fold `Body.isUnsafe` equality via a shared witness without expanding
`Body.basicBlocks` or `Body.locals`. -/
theorem body_isUnsafe_fold_eq {b₁ b₂ : Trusted.MirAst.Body} {w : Bool}
    (h₁ : b₁.isUnsafe = w) (h₂ : b₂.isUnsafe = w) :
    b₁.isUnsafe = b₂.isUnsafe :=
  Eq.trans h₁ (Eq.symm h₂)

end Anneal.ProjFold

end
