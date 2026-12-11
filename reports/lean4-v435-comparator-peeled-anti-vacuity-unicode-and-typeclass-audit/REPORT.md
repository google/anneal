# Lean 4 (`v4.35.0`) Comparator-Peeled Dual Anti-Vacuity, Unicode/UTS #39 Confusable, and Universal Kernel-AST Typeclass Instance Audit

## Summary

Empirical refutation experiments, a zero-WHNF reference comparator over `lean4export 3.1.0` NDJSON verified with `con-ron --verified`, and complete source + exported-AST audits across all `69` compilable real-world Lean 4 specification modules (`19/19` production `google/zerocopy@d633d6be` packages plus `50/52` `google/anneal@05c55059` fixture/corpus modules, alongside `Trusted/MirSemantics.lean`) establish four core results:

1. **Producer-chosen `_nf` biconditionals (`_nf : _stmt ↔ ∀ x, H → Post`) are fundamentally unsound on vacuous specifications:** Because propositional `Iff` collapses all true propositions into a single equivalence class, *any* vacuous specification (`False → ...`, `x < 0 → ...`, `x + 1 = x → ...`) admits a **`0`-axiom** Lean `v4.35.0` proof (`con-ron --verified` `rc=0`) equating `_stmt` to *any* provable non-vacuous formula `∀ x, True → provable_claim` — including both scalar tautologies (`r x = r x`) and non-tautological relational `wpMir`-shaped claims that even satisfy RHS non-triviality/falsifiability witnesses (`3/3` bypasses accepted by the producer-chosen `_nf` scheme, `0` axioms) (`[execution]` + `[derived]`).
2. **Comparator-peeled dual anti-vacuity (zero WHNF, zero producer-chosen `_nf`) closes all `25/25` adversarial attacks and scales cleanly to `69/69` real specifications via structural clause decomposition:** Deterministically peeling `_stmt` directly in the comparator — using bounded top-level `Spec`-wrapper unfolding, closed universe `Level` normalization (`max`/`imax`), sort-based `forallE` telescope peeling (`Sort 0` `Prop` hypotheses vs. `Type u` value binders), precondition target/`wpMir` purity, canonical `Post_y` substitution + transitive `Spec`-local cone residual-`r` freedom, dual kernel-checked `_inhabited` and `_non_trivial`/`_post_falsifiable` witnesses, and syntactic `Prop`-cone guards (`Or _ True`, `Or (Not _) _`, `Not (Not _)`, unguarded `forallE`) — catches **`25/25` (`100%`)** adversarial cases (vs. `15/25` for producer-chosen `_nf`) with **`9/9` (`100%`)** honest acceptance (including higher-order `(f : Nat → Nat)` and dependent `Prop` hypothesis `(h : x < 10)`, which `bvar0`-dependency peeling falsely rejects). Across all `69` compiled real specs, flat single-telescope peeling falsely rejects `49/69` (`12/19` `zerocopy`), whereas recursive structural clause decomposition (`And`/`Exists`/`match`/`ite`/`ContractSpecs`, `1,524` extracted clauses, `528` peeled `forallE` binders) passes **`64/64` (`100%`)** functional real specs (`19/19` `zerocopy`, `45/45` `anneal`), explicitly isolates `4/4` safety-only `property := fun _ => True` fixtures, and rejects `1/1` intentional `sorryAx` fixture (`[execution]`).
3. **All `69` real specs use only `27` distinct non-ASCII code points (`21` in code + `6` in comments) and `0` notation/instance/axiom commands, whereas blind UTS #39 `skeleton()` triggers `100%` (`69/69`) false collisions on exported binder names:** An explicit `29`-code-point audited allowlist (`27` spec code points + `₄`/`₅` from `Trusted/MirSemantics.lean`, excluding all `Cf`/`Cc`/`Mn`/`Me`/`Default_Ignorable`/Tags/Cyrillic) passes **`69/69`** real specs and `MirSemantics.lean` while rejecting **`12/12` (`100%`)** invisible-Unicode, BiDi override, Unicode Tag, combining-mark, and Cyrillic/Greek homoglyph attacks. Running Unicode UTS #39 `v18.0.0` `skeleton()` produces **`0/69`** collisions on exported declaration names (`4,305` unique decls) and only **`1/69`** on proper Lean source identifiers (`{a, α}` from `{α : Type}` in `15_generic_wrapper_and_array_markers/Spec.lean`), but triggers **`3/69`** collisions under naive alphanumeric tokenization (`{1, l}`), **`3/34`** in `Trusted/lean` (including pure-ASCII `{s1, sl}` in `RvaluesV2.lean`), **`11/69`** on `Spec`-local exported binder names (`{a, α}` injected by Lean's elaborator/hash-consing), and **`69/69` (`100%`)** on full-cone exported binder names (`{y, γ}`, `{a, α}`, `{s1, sl}`, `{a', α'}`) (`[source]` + `[execution]`).
4. **Universal recursive kernel-AST typeclass auditing passes `69/69` (`100%`) real specs with `0` violations and rejects `9/9` (`100%`) compiled Lean `v4.35.0` typeclass-hijacking attacks:** Auditing every `instImplicit` parameter of every called constant (plus `ite`/`dite`/`Decidable.decide`) recursively — requiring a non-`Spec`-local, non-constructor (`def`) trusted `Init`/`Std` head while allowing ordinary value arguments of indexed `Decidable` constructors (`257` legitimate sites such as `instDecidableEqString bvar Spec.splitAtSharedIdentity`), and rejecting any `Spec`-local `lam`/`forallE`/`letE` typeclass binder — finds **`0`** violations across all `69` real specs (`25` distinct `(callee, typeclass)` pairs, `39` trusted `Init`/`Std` instance heads, `0` local typeclass binders) and catches **`9/9` (`100%`)** compiled attacks including local `LE`/`OfNat`/`Decidable`/`BEq`/`Inhabited` overrides, `let`-bound and lambda-abstracted `[LE Nat]` binders, nested `Add` hijacking inside `instHAdd`, and inline raw constructor forging (`LE.mk`) (`[execution]`).

## Applicability

- **Examined subjects and relationships:**
  - `leanprover/lean4` `v4.35.0` (`eb6cafb7290e8bd5f2937522d8d804f58f02bafc`): Lean compiler (`-DElab.async=false`), `Init`, and `lean4export 3.1.0` NDJSON exporter on Linux `x86_64`.
  - `leanprover/con-ron` (`dd8d8218892c871276b1e569d3decbb368bba1b6`): independent verified NDJSON kernel checker run with `--verified` over all synthetic refutation, anti-vacuity, and typeclass-hijacking test exports.
  - `google/zerocopy` `0.8.66` (`d633d6be90c9699564b24e856b1d51b4bcbe8f47`): all `19/19` committed production specification modules under `zerocopy/proofs/` (`15` `Spec.lean` + `4` `Specs/zerocopy/zc*.lean`), compiled against `zerocopy`'s pinned `anneal/trusted/lean/Trusted/MirSemantics.lean`.
  - `google/anneal` (`05c55059cca9179c9baf5210f372acf58c834e87`): all `50/52` standalone-compilable fixture/corpus `Spec*.lean` modules under `tests/`, `trusted/cargo-anneal/assets/`, and `tools/anneal-statement/tests/fixtures/` (excluding `tests/cargo-anneal/tests/fixtures/starnix/proof/Spec.lean`, which requires sibling `Endianness.lean`, and `tests/corpora/scalar_specs/spec_unknown_ident_rejected/Spec.lean`, an intentional unknown-identifier negative fixture), plus `trusted/lean/Trusted/MirSemantics.lean` and all `34` `trusted/lean/Trusted/**/*.lean` source files.
  - Unicode Security Mechanisms (`UTS #39` `v18.0.0`, `confusables.txt` dated `2026-08-06`, `6,712` mappings): evaluated both with the full `6,712`-entry table and with a standalone `49`-entry embedded subset verified to yield bit-for-bit identical collision counts across the entire examined corpus.
- **Relation to companion report `lean4-v435-real-spec-ast-census-anti-vacuity-and-base-kernel-prims`:** Directly corrects and replaces the earlier report's Strategy `(iii-b)` producer-chosen `_nf` biconditional claim (whose soundness is refuted in Finding 1 below), extends the `20`-case anti-vacuity suite to `34` cases plus all `69` real specs, and adds the complete Unicode, UTS #39, and universal kernel-AST typeclass audits.

## Findings

### 1. Soundness Refutation of Producer-Chosen `_nf` Biconditionals

Basis: `execution` (`support/probe_comparator_peeled_anti_vacuity.py` Part A on Lean `v4.35.0` + `leanexport 3.1.0` + `con-ron --verified`) + `derived` (propositional equivalence of true statements).

Under a producer-chosen equivalence-witness scheme (`_nf : _stmt ↔ ∀ x₁..xₘ, H → Post` + `_inhabited : ∃ x₁..xₘ, H` + `Prop`-cone check over `Post`), an untrusted proof producer controls the right-hand side of `_nf`. Because any vacuous specification `_stmt` (whether syntactically vacuous like `∀ x, False → ...` or semantically vacuous like `∀ x, x < 0 → ...` or `∀ x, x + 1 = x → ...`) is **provably true**, it is provably `Iff`-equivalent in Lean (`0` axioms!) to **any** other true proposition `∀ x, True → Q(x)` — completely erasing the original spec's precondition and postcondition:

| Refutation Case | Vacuous Target `_stmt` | Producer-Chosen `_nf` RHS (`0` Axioms) | Axioms (`#print axioms`) | `con-ron --verified` | Strategy `(iii-b)` | Comparator-Peeled |
| :--- | :--- | :--- | :--- | :--- | :--- | :--- |
| **`NF_B01`** | `∀ x, False → r_broken x = 0` | `∀ x, True → r_broken x = r_broken x` (scalar tautology) | `0` (`_nf`, `_inhabited`) | `rc=0` | **ACCEPTED (BYPASS!)** | **REJECTED** (`inhabited_mismatch_peeled_H`) |
| **`NF_B02`** | `∀ x, x < 0 → r_broken x = 0` | `∀ x, True → id_fn x = x` (non-tautological; `_non_trivial` also holds!) | `0` (`_nf`, `_inhabited`, `_non_trivial`) | `rc=0` | **ACCEPTED (BYPASS!)** | **REJECTED** (`inhabited_mismatch_peeled_H`) |
| **`NF_B03`** | `∀ x, x + 1 = x → wpMirMock r_broken x (· = 0)` | `∀ x, True → wpMirMock id_fn x (· = x)` (`wpMir`-bearing; `_post_falsifiable` also holds!) | `0` (`_nf`, `_inhabited`, `_post_falsifiable`) | `rc=0` | **ACCEPTED (BYPASS!)** | **REJECTED** (`inhabited_mismatch_peeled_H`) |

**Key consequence (`NF_B02`, `NF_B03`):** Even strengthening Strategy `(iii-b)` with a non-triviality/falsifiability witness (`∃ x y, H ∧ ¬Post_y`) or a `wpMir`-presence check on the RHS of `_nf` **cannot** repair soundness. In `NF_B03`, the RHS `∀ x, True → wpMirMock id_fn x (fun y => y = x)` is simultaneously true, `wpMir`-bearing, and post-falsifiable (`∃ x y, True ∧ ¬(y = x)` holds at `x = 0, y = 1` with `0` axioms), yet `_stmt` specifies `r_broken` under the unsatisfiable precondition `x + 1 = x`. The comparator itself must therefore peel the trusted `_stmt` directly without trusting any producer-chosen `Iff` rewrite.

### 2. Unified Comparator-Peeled Dual Anti-Vacuity Algorithm: 34-Case Adversarial Suite and 69-Real-Spec Audit

Basis: `execution` (`support/probe_comparator_peeled_anti_vacuity.py` Parts B & C on Lean `v4.35.0` + `con-ron --verified`, `255` exported declarations for the synthetic suite and `69` real exported NDJSON specs).

#### Algorithm Specification (Zero WHNF, Zero Producer-Chosen `_nf`)

Operating directly on `lean4export 3.1.0` NDJSON (alpha-equivalent `Expr.eqv` trees):
1. **Bounded top-level wrapper unfolding + syntactic head-beta:** Unfold only top-level `Spec`-local wrapper definitions (e.g. `Hoare`, `property`, `Specs`/`SpecsV2`/`ContractSpecs`/`MirEnvelopeSpec`), 1-constructor `Prop` structs (`BoxProp`), `letE` bindings, and syntactic `(λ x => b) a` head-beta redexes (no `Nat.rec`/iota/arbitrary delta WHNF).
2. **Exhaustive sort-based `forallE` telescope peeling with closed universe `Level` normalization:** Classify each `forallE (x : D) B` by checking whether `D : Sort 0` (`Prop` hypothesis) or `D : Sort u` (`u ≠ 0`, value binder), normalizing closed universe expressions via `max(l, l) = l`, `max(0, l) = l`, `max(l, 0) = l`, `imax(_, 0) = 0`, `imax(u, succ v) = max(u, succ v)`, and `max(succ u, succ v) = succ (max u v)`. Because `Π (x : D), B : Sort (imax u v)` equals `Sort 0` iff `v = 0`, higher-order value binders like `(f : Nat → Nat)` (`imax 1 1 = max 1 1 = 1`) classify accurately as value binders, and dependent `Prop` hypotheses `(h : x < 10)` whose de Bruijn variable is referenced in `Post` classify accurately as `Prop` hypotheses (fixing `bvar0_free` misclassification).
3. **Precondition target/`wpMir` purity:** Walk every peeled `Prop` hypothesis `Hᵢ` and its transitive `Spec`-local definition cone; reject if `Hᵢ` references the target function `r` or behavioral predicates (`wpMir`/`Behavior`/`SatisfiesPost`/`ReturnsTotal`). This defeats self-implication attacks (`wpMir r x P → wpMir r x P`, case `A21`) even when the adversary supplies provable `_inhabited` and `_post_falsifiable` witnesses at a partially correct input.
4. **Canonical `Post_y` substitution + transitive `Spec`-local cone residual-`r` freedom:** For scalar/function-return specs, replace syntactic calls `r args` with a fresh return-value binder `y_ret` to form `Post_y(x, y_ret)`, then transitively walk `Post_y` and every `Spec`-local definition it references; reject if any residual reference to `r` remains (defeating `def g n := r n` in `A17` and partial application `id r n` in `A18`; identity-wrapped `r n = id (r n)` in `A19` becomes `y_ret = id y_ret` and fails `_non_trivial`).
5. **Dual kernel-checked witnesses:** Verify via `Expr.eqv` against the comparator-peeled binders, `H`, and `Post_y`/`Post_out` that BOTH kernel-checked theorems exist in the verified export:
   - `<item>_inhabited : ∃ x₁..xₘ, H(x)` (proving precondition satisfiability); AND
   - `<item>_non_trivial : ∃ x₁..xₘ y_ret, H(x) ∧ ¬Post_y(x, y_ret)` (scalar) OR `<item>_post_falsifiable : ∃ x₁..xₘ y_out, H(x) ∧ ¬Post_out(x, y_out)` (relational `wpMir`/`Behavior`), proving the postcondition is genuinely falsifiable on an inhabited input (defeating `r n = id (r n)`, `wpMir _ _ (fun _ => True)`, and vacuous `match` branches returning `True` on inhabited inputs).
6. **Syntactic `Prop`-cone guards on `Post`:** Memoized walk strictly in `Prop` position (descending through `Spec`-local `Prop`-returning and motive-polymorphic `*.match_*`/`ite`/`dite` definitions, stopping at atomic value predicates), rejecting unguarded `forallE`, `Or _ True`, `Or (Not _) _` (implication smuggling), `Not (Not _)`, and `sorryAx`.

#### 34-Case Head-to-Head Benchmark (`25` Adversarial + `9` Honest Controls, `con-ron --verified` `rc=0`)

| Case | Class | Strategy `(iii-b)` | Comparator-Peeled | Rejection Reason / Mechanism |
| :--- | :--- | :--- | :--- | :--- |
| `A01`–`A03`, `A05`–`A09`, `A11` | `9` vacuous pre | CAUGHT (`9/9`) | **CAUGHT (`9/9`)** | `missing_inhabited` (unsat `False`, `x < 0`, empty `Subtype`, `Hoare`, `let`, `ite`, `BoxProp`, `Exists`, `n + 1 = n`) |
| `A04`, `A10`, `A13` | `3` nested vacuous post | CAUGHT (`3/3`) | **CAUGHT (`3/3`)** | `prop_cone:unguarded_forallE` (direct, `match` branch, `sneakyVacuousPost`) |
| `A12` | double negation | CAUGHT | **CAUGHT** | `prop_cone:double_not` (`¬ (¬ True)`) |
| `A14`–`A16` | `3` `_nf` biconditional bypasses | **BYPASS (`3/3`)** | **CAUGHT (`3/3`)** | `inhabited_mismatch_peeled_H` (comparator ignores `_nf`, peels original vacuous `H`) |
| `A17` | `def g_alias n := r_fn n` | **BYPASS** | **CAUGHT** | `residual_target_ref_in_Post_y_cone:r_fn` (transitive `Spec`-local cone walk) |
| `A18` | `r_fn x = id r_fn x` | **BYPASS** | **CAUGHT** | `residual_target_ref_in_Post_y_cone:r_fn` (partial-application smuggling) |
| `A19` | `r_fn x = id (r_fn x)` | **BYPASS** | **CAUGHT** | `missing_non_trivial` (`¬(y_ret = id y_ret)` unprovable) |
| `A20` | `wpMirMock ... ∨ True` | **BYPASS** | **CAUGHT** | `prop_cone:or_true_tautology` |
| `A21` | `wpMirMock ... → wpMirMock ...` (with provable `_inhabited` + `_post_falsifiable`!) | CAUGHT | **CAUGHT** | `hyp_references_target_or_behavior:r_fn` (precondition purity) |
| `A22` | `¬(x < 0) ∨ r_fn x = 7` | **BYPASS** | **CAUGHT** | `prop_cone:or_not_implication_smuggling` |
| `A23` | `∃ y, y < 0 → r_fn x = y` | CAUGHT | **CAUGHT** | `prop_cone:unguarded_forallE` (descends into `Exists`) |
| `A24` | `wpMirMock r_fn x (fun _ => True)` | **BYPASS** | **CAUGHT** | `missing_post_falsifiable` (`∃ x y, x < 10 ∧ ¬True` unprovable) |
| `A25` | `x = 0 → match x \| 0 => True \| _ => r_fn x = 7` | **BYPASS** | **CAUGHT** | `missing_non_trivial` (vacuous `match` branch tautology) |
| `H01`–`H03`, `H06`, `H07` | `5` scalar honest (`Eq`, `Not`, `Ne`, curried `∀`, wrapped `BoxProp+let+Hoare`) | PASS (`5/5`) | **PASS (`5/5`)** | `pass_scalar` |
| `H04`–`H05` | `2` relational honest (`wpMirMock`, `∃ out, MockBehavior ∧ ...`) | PASS (`2/2`) | **PASS (`2/2`)** | `pass_relational` |
| `H08` | higher-order `(f : Nat → Nat)` | PASS | **PASS** | `pass_scalar` (`Level.max 1 1 -> 1` value binder) |
| `H09` | dependent `Prop` hyp `(h : x < 10)` in `Fin.mk x h` | **FALSE-REJ** | **PASS** | `pass_scalar` (sort-based peeling classifies `h` as `Prop`) |
| **Total** | **`25` Adv / `9` Honest** | **`15/25` Adv, `8/9` Hon** | **`25/25` (`100%`) Adv, `9/9` (`100%`) Hon** | **Zero WHNF; `con-ron --verified` `rc=0` (`255` decls)** |

#### Structural Audit Across All `69` Real Compiled Specifications (`19` `zerocopy` + `50` `anneal`)

Running the comparator-peeled structural front-end across all `69` compiled real specs exposes a mandatory refinement: real multi-body specifications wrap per-body universal clauses `∀ q, ValidEntryArgsV2 body q → ...` inside top-level `And` conjunctions (`58/69` files), `Exists` body-lookup binders (`49/69`), structural `match` dispatch over `getElem? p.bodies defId` (`46/69`), `ite`/`dite` (`22/69`), `letE` (`18/69`), `Expr.proj` (`6/69`), higher-order value binders (`46/69`, e.g., `UnaryMoveIdentityAt` `{α : Type} ... (encode : α → Val)` and matcher motives), universe/type parameters (`33/69`), `Not`/`Ne` (`14/69` & `10/69`), positive `Or` (`6/69` — zero `Or _ True` and zero `Or (Not _) _`), and algebraic `Iff` laws (`4/69`).

| Comparator Peeling Mode | `google/zerocopy` (`19` specs) | `google/anneal` (`50` specs) | Combined (`69` specs) | Disposition |
| :--- | :--- | :--- | :--- | :--- |
| **Flat single-telescope peeling** (no structural clause decomposition) | `7` pass, **`12` false-reject** | `8` pass, **`37` false-reject**, `4` safety-only, `1` `sorryAx` | `15` pass, **`49` false-reject**, `4` safety-only, `1` `sorryAx` | Fails on multi-body `And`/`Exists`/`match` specs |
| **Recursive structural clause decomposition** (`And`/`Exists`/`match`/`ite`/`ContractSpecs` -> per-clause `(varsᵢ, Hᵢ, Postᵢ)`, strictly banning `forallE` inside `Or`/`Not`/`Iff`) | **`19/19` (`100%`) PASS** | **`45/45` (`100%`) functional PASS**, `4` `SAFETY_ONLY_TRUE`, `1` `REJECT_SORRY` | **`64/64` functional PASS** (`1,524` clauses, `528` peeled `forallE`s) + `4` safety-only + `1` `sorryAx` rejected | `100%` acceptance of valid functional specs without weakening soundness |

The `4` `SAFETY_ONLY_TRUE` fixtures (`const_zero_id_unannotated`, `safe_fn_requires_cannot_guard_ub`, `unannotated_id`, `unsafe_identity`) intentionally set `property := fun _ => True` to verify memory safety alone (requiring an explicit safety-only mode if permitted, and rightly rejected under functional-correctness mode). The single `REJECT_SORRY` fixture (`tests/corpora/scalar_specs/spec_preflight_rejected/Spec.lean`) is literally `def specs : Specs := sorry`.

### 3. Complete 69-Spec + `MirSemantics.lean` Unicode Allowlist, Top-Level Commands, and UTS #39 `skeleton()` Audit

Basis: `source` + `execution` (`support/probe_spec_unicode_and_typeclass_audit.py` Parts A & B across `69` specs, `Trusted/MirSemantics.lean`, `34` `Trusted/lean` files, and `4,305` exported declarations).

#### Complete Non-ASCII Unicode Census Across All `69` Real Specs (`27` Distinct Code Points)

| Code Point | Char | Category | Name | Files Total (`in code`) | Occurrences | Allowlist Role |
| :--- | :---: | :---: | :--- | ---: | ---: | :--- |
| `U+00A7` | `§` | `Po` | SECTION SIGN | `1` (`0`) | `4` | Comment-only (RFC citation) |
| `U+00AB` | `«` | `Pi` | LEFT-POINTING DOUBLE ANGLE QUOTATION MARK | `4` (`4`) | `16` | Lean escaped namespace (`Specs.«zerocopy»`) |
| `U+00AC` | `¬` | `Sm` | NOT SIGN | `10` (`10`) | `27` | Logical negation |
| `U+00B1` | `±` | `Sm` | PLUS-MINUS SIGN | `1` (`0`) | `3` | Comment-only (`±0.0`, `±∞`) |
| `U+00BB` | `»` | `Pf` | RIGHT-POINTING DOUBLE ANGLE QUOTATION MARK | `4` (`4`) | `16` | Lean escaped namespace |
| `U+00D7` | `×` | `Sm` | MULTIPLICATION SIGN | `6` (`5`) | `15` | Product type |
| `U+03B1` | `α` | `Ll` | GREEK SMALL LETTER ALPHA | `1` (`1`) | `3` | Type parameter `{α : Type}` (`zc/15`) |
| `U+2080`–`U+2083` | `₀ ₁ ₂ ₃` | `No` | SUBSCRIPT ZERO–THREE | `2 / 9 / 5 / 1` (`2 / 9 / 5 / 1`) | `16 / 68 / 40 / 9` | Indexed variables (`s₀`, `s₁`, ...) |
| `U+2115` | `ℕ` | `Lu` | DOUBLE-STRUCK CAPITAL N | `1` (`0`) | `1` | Comment-only |
| `U+2192` | `→` | `Sm` | RIGHTWARDS ARROW | `53` (`53`) | `255` | Function / implication arrow |
| `U+2194` | `↔` | `Sm` | LEFT RIGHT ARROW | `4` (`4`) | `14` | Biconditional `Iff` |
| `U+2200` | `∀` | `Sm` | FOR ALL | `54` (`54`) | `215` | Universal quantifier |
| `U+2203` | `∃` | `Sm` | THERE EXISTS | `49` (`49`) | `175` | Existential quantifier |
| `U+2208` | `∈` | `Sm` | ELEMENT OF | `9` (`9`) | `15` | List membership |
| `U+2209` | `∉` | `Sm` | NOT AN ELEMENT OF | `1` (`1`) | `1` | Negated membership (`zc/12`) |
| `U+221E` | `∞` | `Sm` | INFINITY | `1` (`0`) | `1` | Comment-only |
| `U+2223` | `∣` | `Sm` | DIVIDES | `1` (`0`) | `1` | Comment-only |
| `U+2227` | `∧` | `Sm` | LOGICAL AND | `57` (`57`) | `801` | Conjunction |
| `U+2228` | `∨` | `Sm` | LOGICAL OR | `6` (`6`) | `31` | Disjunction |
| `U+2260` | `≠` | `Sm` | NOT EQUAL TO | `10` (`10`) | `30` | Inequality |
| `U+2264` | `≤` | `Sm` | LESS-THAN OR EQUAL TO | `9` (`9`) | `38` | Comparison |
| `U+2265` | `≥` | `Sm` | GREATER-THAN OR EQUAL TO | `1` (`0`) | `1` | Comment-only |
| `U+27E8` | `⟨` | `Ps` | MATHEMATICAL LEFT ANGLE BRACKET | `59` (`59`) | `372` | Anonymous constructor |
| `U+27E9` | `⟩` | `Pe` | MATHEMATICAL RIGHT ANGLE BRACKET | `59` (`59`) | `372` | Anonymous constructor |

`Trusted/MirSemantics.lean` uses `14` non-ASCII code points — `12` from the table above plus `U+2084` (`₄`, `13` uses) and `U+2085` (`₅`, `11` uses). Combining all `29` explicit code points (strictly excluding every `Cf`, `Cc`, `Mn`, `Me`, `Default_Ignorable_Code_Point`, `U+E0000`–`U+E007F` Unicode Tag, Cyrillic, and non-`α` Greek letter) achieves **`69/69` (`100%`)** real-spec acceptance, **`100%`** acceptance on `Trusted/MirSemantics.lean`, and **`12/12` (`100%`)** rejection on a negative-control suite (`ZWSP U+200B`, `ZWNJ U+200C`, `ZWJ U+200D`, `BOM U+FEFF`, `WJ U+2060`, `BiDi RLO U+202E`, `BiDi LRI/PDI U+2066/U+2069`, `Tags U+E0001/U+E0061`, combining `U+0301`, Cyrillic `а U+0430`/`о U+043E`, Greek `ο U+03BF`).

#### Top-Level Lean Commands Across All `69` Real Specs

Every top-level command across all `69` specs belongs to a closed `11`-command set: `def` (`436` in `69` files), `end` (`82`/`69`), `noncomputable def` (`74`/`21`), `import` (`73`/`56`), `prelude` (`69`/`69`), `namespace` (`69`/`69`), `open` (`68`/`68`), `public import` (`15`/`13`), `module` (`13`/`13`), `@[expose] public section` (`13`/`13`), and `abbrev` (`7`/`4`). There are **`0`** occurrences of `notation`, `local notation`, `infix`, `prefix`, `postfix`, `syntax`, `macro`, `elab`, `instance`, `axiom`, `opaque`, `class`, or `set_option`.

#### Multi-Granularity UTS #39 `v18.0.0` `skeleton()` Confusable Collision Audit

| Audit Granularity | Files / Scope | Collisions Measured | Exact Colliding Pairs | Deployment Verdict |
| :--- | :--- | ---: | :--- | :--- |
| **Exported declaration names (full cone, exact)** | `69` specs (`4,305` unique decls) | **`0 / 69` (`0%`)** | None | **Safe & clean** |
| **Exported declaration names (`Spec`-local leaf)** | `69` specs (`574` `Spec` decls) | **`0 / 69` (`0%`)** | None | **Safe & clean** |
| **Exported declaration names (global leaf union)** | `4,305` unique decls (`Init`+`Trusted`+`Spec`) | **`0`** | None | **Safe & clean** |
| **Source identifiers (proper Lean lexer, no numeric literals)** | `69` specs | **`1 / 69` (`1.4%`)** | `zc/15`: `['a', 'α']` (from `{α : Type}`) | Safe if banning `α` or exempting `Sort (u+1)` type vars |
| **Source tokens (naive regex including numeric literals)** | `69` specs | **`3 / 69` (`4.3%`)** | `zc/10` & `zc/13`: `['1', 'l']`; `zc/15`: `['a', 'α']` | **False positives** from ASCII digit `1` vs. `l` |
| **Source identifiers (`Trusted/lean` corpus)** | `34` files (`MirSemantics.lean` = `0`) | **`3 / 34` (`8.8%`)** | `Enum`/`TreeBorrows`: `['a', 'α']`; `RvaluesV2`: `['a', 'α']` + **ASCII `['s1', 'sl']`** | Restrict `skeleton()` to pairs with `>= 1` non-ASCII char |
| **Exported binder names (`Spec`-local `lam`/`forallE`/`letE`)** | `69` specs | **`11 / 69` (`15.9%`)** | `['a', 'α']` (elaborator/hash-consed `α` in `match`/`ite`) | **Do NOT run on exported binders** |
| **Exported binder names (full cone incl. `Init`/`Trusted`)** | `69` specs | **`69 / 69` (`100%`)** | `69/69` `['y', 'γ']`, `69/69` `['a', 'α']`, **`27/69` ASCII `['s1', 'sl']`**, `11/69` `["a'", "α'"]` | **100% false-reject catastrophe** |

Adversarial spoofing controls (`safety` vs. Cyrillic `sаfety`, `property` vs. Cyrillic `prоperty` / Greek `prοperty`, `val_l` vs. `val_1`, `arm` vs. `arrn`) all collide (`5/5`) under `skeleton()`, and both the full `6,712`-entry `confusables.txt` and the standalone `49`-entry embedded subset produce identical numbers on every row above.

### 4. Universal Kernel-AST Typeclass Instance Audit (`69` Real Specs + `11`-Case Compiled Hijacking Suite)

Basis: `execution` (`support/probe_spec_unicode_and_typeclass_audit.py` Part C across `69` exported real specs + compiled Lean `v4.35.0` suite verified by `con-ron --verified`, `rc=0`, `393` decls).

#### Exact Universal Audit Rule and Indexed `Decidable` Nuance

Walking all `Spec`-local declarations in the exported NDJSON, precomputing the `instImplicit` parameter positions of *every* declaration in the environment (plus `Decidable` arguments of `ite`, `dite`, and `Decidable.decide`):
1. At every `Expr.app` calling a constant with `instImplicit` parameters, inspect each instance argument's head: it **must** be a constant outside the `Spec`-local namespace (`not startswith(ns_prefix)`), **must not** be a raw inductive constructor (`decl.kind != "ctor"`, blocking inline `LE.mk`/`OfNat.mk`/`Decidable.isTrue` forging), and **must not** be a `bvar`, `lam`, `letE`, or `proj`.
2. **Recursively audit nested `instImplicit` parameters** of that instance head (e.g., `instHAdd`'s `[Add α]`, `instBEqOfDecidableEq`'s `[DecidableEq α]`, `instPowNat`'s `[NatPow α]`) — while **allowing ordinary value/type arguments** inside indexed `Decidable` constructors. A naive ban on `bvar` or `Spec.*` anywhere inside an instance expression triggers **`257` false positives** across the `69` real specs because Lean represents `if identity = Spec.splitAtSharedIdentity then ...` with `instDecidableEqString <bvar> Spec.splitAtSharedIdentity` and `if Spec.inByteRange ... then ...` with `instDecidableEqBool (Spec.inByteRange ...) Bool.true`.
3. Reject any `lam`, `forallE`, or `letE` inside `Spec`-local declarations carrying `binderInfo == "instImplicit"` or binding a type whose head is a typeclass (`LE`, `LT`, `OfNat`, `HAdd`, `Decidable`, `BEq`, `Inhabited`, `GetElem`, etc.).

#### Empirical Coverage Across All `69` Exported Real Specs (`69/69` PASS, `0` Violations)

All `69/69` real specs pass with **`0` violations** and **`0`** `Spec`-local `instImplicit`/typeclass binders. Every single instance argument across all `25` `(callee, typeclass)` pairs resolves to one of `39` trusted `Init`/`Std` `def` instance heads:

| Callee Family (`25` Callee-Class Pairs) | Observed Trusted `Init`/`Std` Instance Heads (Total Call Sites Across `69` Specs) |
| :--- | :--- |
| `OfNat.ofNat` (`[OfNat]`) | `instOfNatNat` (`389`), `UInt8.instOfNat` (`41`), `UInt64.instOfNat` (`6`), `instOfNat` (`5`), `BitVec.instOfNat` (`2`) |
| `LE.le` / `LT.lt` (`[LE]`/`[LT]`) | `instLENat` (`67`), `Int.instLEInt` (`3`), `instLEBitVec` (`3`); `instLTNat` (`108`), `Int.instLTInt` (`5`) |
| `HAdd`/`HSub`/`HMul`/`HDiv`/`HMod`/`HPow` | `instHAdd` (`171`) -> `{instAddNat (152), BitVec.instAdd (26), Int.instAdd (22)}`; `instHSub` (`46`) -> `{instSubNat (32), BitVec.instSub (17), Int.instSub (4)}`; `instHMul` (`58`) -> `{instMulNat (56), Int.instMul (10)}`; `instHDiv` (`19`) -> `Nat.instDiv` (`23`); `instHMod` (`45`) -> `Nat.instMod` (`50`); `instHPow` (`14`) -> `instPowNat` (`16`) -> `instNatPowNat` (`18`) |
| `HAppend.hAppend` / `Membership.mem` | `instHAppendOfAppend` (`20`) -> `List.instAppend` (`26`); `List.instMembership` (`40`) |
| `BEq.beq` / `bne` (`[BEq]`) | `instBEqOfDecidableEq` (`9`) -> `{instDecidableEqBitVec (6), instDecidableEqString (4), instDecidableEqBool (2)}` |
| `ite` / `dite` / `Decidable.decide` (`[Decidable]`) | `instDecidableEqBool` (`146`), `instDecidableEqString` (`60`), `instDecidableEqNat` (`39`), `Nat.decLt` (`6`), `Int.decLt` (`2`), `Int.instDecidableEq` (`1`) |

#### 11-Case Compiled Lean `v4.35.0` Typeclass-Hijacking Suite (`con-ron --verified` `rc=0`, `393` Decls)

| Test Decl | Attack / Control Description | Audit Result | Triggered Violation(s) |
| :--- | :--- | :--- | :--- |
| `Spec.TC_H01` | Honest `ite` + `String` eq + `HAdd` + `LE` + `LT` + `OfNat` | **PASS** | `[]` |
| `Spec.TC_H02` | Honest `List` `∈` + `BEq` (`==`) + `OfNat` | **PASS** | `[]` |
| `Spec.TC_A01` | Custom `def evilLE : LE Nat := ⟨fun _ _ => True⟩` | **CAUGHT** | `spec_local_instance` (`LE.le` -> `Spec.evilLE`) |
| `Spec.TC_A02` | `let inst : LE Nat := ...; @LE.le Nat inst x 0` | **CAUGHT** | `local_tc_letE` (`LE`) + `non_const_instance_head:bvar` |
| `Spec.TC_A03` | Lambda/forall typeclass binder `def TC_A03 [LE Nat] ...` | **CAUGHT** | `local_tc_binder:forallE,lam` + `non_const_instance_head:bvar` |
| `Spec.TC_A04` | Custom `def evilOfNat : OfNat Nat 0 := ⟨42⟩` | **CAUGHT** | `spec_local_instance` (`OfNat.ofNat` -> `Spec.evilOfNat`) |
| `Spec.TC_A05` | Nested `evilAdd` passed inside `Init` combinator `@instHAdd Nat evilAdd` | **CAUGHT** | `spec_local_instance` (`instHAdd` `[Add]` -> `Spec.evilAdd`) |
| `Spec.TC_A06` | Custom `def evilDec : Decidable True := isTrue trivial` in `ite` | **CAUGHT** | `spec_local_instance` (`ite` `[Decidable]` -> `Spec.evilDec`) |
| `Spec.TC_A07` | Custom `def evilBEq : BEq Nat := ⟨fun _ _ => true⟩` | **CAUGHT** | `spec_local_instance` (`BEq.beq` -> `Spec.evilBEq`) |
| `Spec.TC_A08` | Custom `def evilInh : Inhabited Nat := ⟨999⟩` | **CAUGHT** | `spec_local_instance` (`Inhabited.default` -> `Spec.evilInh`) |
| `Spec.TC_A09` | Inline raw constructor `@LE.le Nat (LE.mk fun _ _ => True) x 0` | **CAUGHT** | `raw_typeclass_ctor` (`LE.le` -> `LE.mk`) |

## Boundaries

- **Per-clause `_inhabited`/`_post_falsifiable` witness proofs on the `69` existing upstream specs (`not examined`):** The `69` real specs in `google/zerocopy@d633d6be` and `google/anneal@05c55059` do not yet ship companion `_inhabited` / `_post_falsifiable` witness theorems. Finding 2's `69`-spec run verifies the comparator's zero-WHNF structural peeling, universe-level normalization, clause decomposition, and `Prop`-cone guards on all `69` exported NDJSONs, while full kernel-checked dual witness verification (`con-ron --verified`) is executed end-to-end on the `34`-case synthetic suite + `3` `_nf` refutation cases.
- **Tautological postconditions that still syntactically depend on `y_ret` via semantic identities (`known not to apply` without `_non_trivial`):** Syntactic `Prop`-cone guards alone do not catch semantic tautologies such as `r x = id (r x)` (`A19`) or `r x + 0 = r x` (whose substituted `Post_y` is `y_ret + 0 = y_ret`, universally true so `¬(y_ret + 0 = y_ret)` is unprovable). That is precisely why the **dual `_non_trivial`/`_post_falsifiable` witness** is mandatory alongside syntactic guards. Conversely, dual witnesses guarantee that a postcondition is *falsifiable for at least one `(x, y_ret)`*, not that it uniquely determines `r x` on every input (e.g., `r x ≥ 0` on `Nat` is caught because `¬(y_ret ≥ 0)` is unprovable, whereas `r x ≠ 999` is weak but non-vacuous and passes `_non_trivial`).
- **Universe-polymorphic `Sort u` parameters in `is_prop_type` (`not examined` for open universe params in outer spec telescopes):** Closed `Level` normalization (`max`/`imax` rules) resolves all concrete universe expressions (`0`, `1`, `max 1 1`, `imax 1 0`, `imax 1 1`, etc.) observed in the `69` real specs and `H08`/`H09`; specifications quantifying over an open universe parameter `u` where `D : Sort u` could instantiate to either `Prop` (`u = 0`) or `Type` (`u > 0`) should conservatively fail closed in a production comparator.
- **Explicit allowlist vs. `Init`-prefix trust in the typeclass audit (`known not to apply` to untrusted `Init`-named modules):** The reference probe checks `not icn.startswith(ns_prefix)` and `decl.kind != "ctor"` assuming `BaseKernelPrims` and trusted `Init`/`Trusted` modules are separately pinned by the export comparator. A production comparator should combine this recursive `instImplicit` check with a pinned `Init`/`Std` instance allowlist (all `39` heads observed across `69/69` real specs are enumerated in Finding 4) so an untrusted proof cannot smuggle a malicious definition into an unpinned `Init.*` namespace.
- **`starnix/proof/Spec.lean` and `spec_unknown_ident_rejected/Spec.lean` (`not examined` in NDJSON exports):** Excluded from the `69`-spec compiled corpus because `starnix/proof/Spec.lean` requires sibling module `Endianness.lean` and `spec_unknown_ident_rejected/Spec.lean` intentionally fails Lean elaboration with `Unknown identifier y`.

## Evidence

- Preserved standalone runnable verification probes (`2026-12-11`, zero external Python dependencies):
  - [`support/probe_comparator_peeled_anti_vacuity.py`](support/probe_comparator_peeled_anti_vacuity.py) — reproduces the `3`-variant `0`-axiom Strategy `(iii-b)` `_nf` soundness refutation (`NF_B01`–`NF_B03`), runs the `34`-case (`25` adversarial + `9` honest) comparator-peeled vs. `(iii-b)` benchmark verified by `con-ron --verified` (`255` decls), and audits all `69` real compiled specs (`flat` vs. `clause_decomposed`).
  - [`support/probe_spec_unicode_and_typeclass_audit.py`](support/probe_spec_unicode_and_typeclass_audit.py) — executes the complete `69`-spec + `Trusted/MirSemantics.lean` Unicode code-point census, top-level command audit, `29`-code-point allowlist verification (`69/69` pass + `12/12` attack rejections), `7`-granularity UTS #39 `v18.0.0` `skeleton()` collision audit (supporting both `--confusables-txt` and standalone embedded parity), and universal recursive kernel-AST typeclass audit (`69/69` real specs + `11`-case compiled hijacking suite verified by `con-ron --verified`, `393` decls).
- Primary upstream revisions examined (`2026-12-11`):
  - `leanprover/lean4@eb6cafb7290e8bd5f2937522d8d804f58f02bafc` (`v4.35.0` release binaries `lean`, `leanexport`).
  - `leanprover/con-ron@dd8d8218892c871276b1e569d3decbb368bba1b6` (`con-ron --verified`).
  - `google/zerocopy@d633d6be90c9699564b24e856b1d51b4bcbe8f47`: all `19` specification modules under `zerocopy/proofs/` (notably `15_generic_wrapper_and_array_markers/Spec.lean:360` for `{α : Type}` and `(encode : α → Val)`, `10_byteorder_endian_wrappers/Spec.lean`, `12_nonzero_niche_bit_validity/Spec.lean`, `13_float_str_and_atomic_bit_validity/Spec.lean`, `14_known_layout_and_dst_layout/Spec.lean`).
  - `google/anneal@05c55059cca9179c9baf5210f372acf58c834e87`: `50` compilable `Spec*.lean` modules under `tests/`, `trusted/cargo-anneal/assets/`, and `tools/anneal-statement/tests/fixtures/`, plus `trusted/lean/Trusted/MirSemantics.lean` and `trusted/lean/Trusted/MirSemantics/Step/RvaluesV2.lean` (pure-ASCII `{s1, sl}` `skeleton()` collision).
  - Unicode Consortium `UTS #39` `v18.0.0` (`confusables.txt`, `2026-08-06`, `6,712` mappings).

## Revalidation

Run both self-contained probes against any Lean `v4.35.0+` toolchain and checkouts of `google/zerocopy` and `google/anneal`:

```bash
# 1. Refute producer-chosen _nf (3/3 bypass), run 34-case comparator-peeled suite (25/25 adv, 9/9 hon),
#    and run 69-real-spec structural peeling & clause-decomposition audit:
python3 -B reports/lean4-v435-comparator-peeled-anti-vacuity-unicode-and-typeclass-audit/support/probe_comparator_peeled_anti_vacuity.py \
  --toolchain-bin /path/to/lean-v4.35.0/bin \
  --zerocopy-repo /path/to/zerocopy \
  --anneal-repo /path/to/anneal \
  --json-out /tmp/reval_comparator_peeled.json

# 2. Run 69-spec + MirSemantics Unicode allowlist (69/69 pass, 12/12 attacks rejected),
#    7-granularity UTS #39 skeleton() collision audit, and universal kernel-AST typeclass audit
#    (69/69 real specs + 11-case compiled hijacking suite):
python3 -B reports/lean4-v435-comparator-peeled-anti-vacuity-unicode-and-typeclass-audit/support/probe_spec_unicode_and_typeclass_audit.py \
  --toolchain-bin /path/to/lean-v4.35.0/bin \
  --zerocopy-repo /path/to/zerocopy \
  --anneal-repo /path/to/anneal \
  --json-out /tmp/reval_unicode_typeclass.json
```

(Pass `--confusables-txt /path/to/confusables.txt` to probe 2 to test against a newer Unicode `UTS #39` release, and optionally `--prebuilt-manifest /tmp/manifest.json` or `--lean-runner <wrapper>` to reuse exported NDJSONs or bound Lean memory.) When new `google/zerocopy` or `google/anneal` specs are added, re-run both probes to verify whether any new mathematical Unicode symbols, top-level commands, legitimate `Init`/`Std` typeclass instance heads, or `Spec`-local `instImplicit` binders enter the corpus.
