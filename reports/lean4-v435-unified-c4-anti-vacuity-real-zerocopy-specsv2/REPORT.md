# Lean 4 (`v4.35.0`) Real `zerocopy` `SpecsV2` NDJSON Grammar Census and Unified Sound Anti-Vacuity Checker

## Summary

Direct NDJSON inspection of all `74` real-world Lean 4 specifications (`19/19` production `google/zerocopy@d633d6be` packages and `55/55` compilable `google/anneal@05c55059` fixture/corpus packages, plus `18/18` compiled `zerocopy` `Proof.verify` theorem statements) paired with a standalone, zero-WHNF unified anti-vacuity checker ([`support/unified_c4_checker.py`](support/unified_c4_checker.py)) validated against a `51`-case compiled Lean `v4.35.0` suite (`42` adversarial vacuity vectors + `8` `con-ron --verified` honest controls + `1` Tier-3 boundary demonstration) establishes four results:

1. **Complete grammar census of all `74` real specs resolves why `11/19` `zerocopy` specs omit explicit `Diverges`, why `16/19` fall outside naive literal peeling, and why `0/74` declare spec-local `Prop` inductives:**
   - **Top-level theorem/spec schemas:** All `18/18` compiled `zerocopy` `Proof.verify` theorems target `Expected.claim`, whose body is `Trusted.MirSemantics.UnitTheorem` (`11/18`) or `Trusted.MirSemantics.UnitTheoremV2` (`7/18`). Across all `74` specs, `100%` export structured records: `Specs` (`12` `zerocopy`, `25` `anneal`), `SpecsV2` (`7` `zerocopy`, `29` `anneal`), or `Trusted.Framework.MirEnvelopeSpec` (`1` `anneal`). None of the `19` `zerocopy` specs directly reference `wpMir` (which is a proof-side combinator) or `BodySatisfiesSafeContractV2` (`2/55` `anneal` specs use `SafeContractV2` / `BodySatisfiesSafeContractV2`).
   - **Why `11/19` `zerocopy` specs omit explicit `Diverges`:** Only the `8/19` hand-authored Profile v1 `Spec.lean` files (`04`, `05_sharded`, `10`–`15`) directly reference `Diverges` (via `ReturnsTotal` = `SatisfiesPost ∧ ¬ Diverges ∧ ∃ out, Behavior`). The `4/19` generated `Specs/zerocopy/zc*.lean` files (`01`, `02`, `03`, `05_layout_add_scaled_metadata`) encode termination via `FnContract` (`effects := { terminates := true, noUnwind := true }`, which pulls `Diverges` transitively through `ContractSpecs` in `12/19` total) or explicit bounded small-step `Step` reachability (`reachesDoneWithin` in `01`). The `7/19` Profile v2 `SpecsV2` specs (`06`, `08`, `16`–`19`, `29`) assert positive finite return reachability `BehaviorV2 (entryProgForBody p defId) q out` (paired with `SatisfiesPostV2 ... (· = out)` in `6/7`, omitted in `08`), ruling out universal divergence and faults (via `BodyVerifiedV2`'s `WellFormedV2`) and `.unwound`/`.aborted` outcomes (by pinning `out = TerminalOut.returned ...`), without explicitly conjoining `¬ DivergesV2`.
   - **Why `16/19` fall outside naive single-telescope peeling:** Real `zerocopy` specs wrap per-body `∀ q, ValidEntryArgsV2 body q → ...` clauses inside eta-contracted `SpecsV2.mk safetyPre property` records, multi-body right-associated `And` spines (up to `60+` conjuncts in `13_float_str_and_atomic_bit_validity`), `Option.casesOn` / `match` lookups on `getElem? p.bodies defId` (`none => False | some body => ...`), and nested `Val`/`List` pattern matchers (`*.match_*`, `*._sparseCasesOn_*`).
   - **Spec-local `Prop` structures/inductives:** **`0 / 74`** real specs (`0/19` `zerocopy`, `0/55` `anneal`) declare any spec-local `structure` or `inductive` (either `Prop`- or `Type`-returning). Hard-banning spec-local `Prop` inductives (`--prop-inductive-policy=ban`) breaks **`0 / 74`** real specifications (`[source]` + `[execution]`).
2. **One unified, zero-WHNF anti-vacuity checker over `lean4export 3.1.0` NDJSON rejects `42/42` (`100%`) adversarial vacuity vectors with `0` false accepts and passes `8/8` (`100%`) `con-ron --verified` honest controls under BOTH `ban` and `peel` policies:** Combining bounded DAG beta-zeta-delta unfolding of both `Pre` and `Post`, `ban` vs. `peel` handling of spec-local `Prop` inductives, dual `Pre`/`Post` operational-semantics smuggling scans, `SafeContractV2` `postUnwind`/`postAbort` non-triviality + witness obligations, polarity-aware `Prop`-position guards (De Morgan `¬ ∃`, disjunctive `¬A ∨ B`, `Or _ True`, double negation, dependent/empty domains `Fin 0` / `{i // i < 0}` / uninhabited implicit & typeclass binders, iterative `And`-spine decomposition blocking `P → Q1 ∧ Q2` masking, and `sorryAx` ban), and Tier-2 constructive witness verification catches **`40/42`** vectors purely in Tier 1 (in-TCB decidable NDJSON checks) and **`2/42`** (`V17` undecidable `x * x = 2` in `Pre`, `V35` missing `_unwind_witness`) in Tier 2, with **`0` false accepts** and **`0` false rejects** (`[execution]`).
3. **Across all `74` real specs (`1,142` clauses audited, `604` `forallE` binders peeled, `22.18 s` total, median `258.8 ms`/spec), the unified checker passes `19/19` (`100%`) `google/zerocopy` specs and cleanly isolates all `7/55` non-standard `google/anneal` fixtures:** Under both `ban` and `peel` (identical verdicts across `74/74`), **`19/19` `zerocopy`** (`157–349 ms`, median `192.8 ms`) and **`48/55` `anneal`** functional specs pass cleanly; the remaining `7/55` `anneal` fixtures are **`4`** intentional `property := fun _ => True` safety-only specs (`SAFETY_ONLY`, passing under `--safety-only-mode`), **`1`** intentional `sorryAx` negative fixture (`REJECT`), **`1`** intentional infinite-loop divergence fixture (`spin`, `∀ args out, ¬ Behavior ...`, flagged as `negated_operational_pred_in_post`), and **`1`** inline `SatisfiesPostV2` fixture (`profile_v2_alloc`, `pushOnePost` writing `∃ out, BehaviorV2 ... ∧ ∀ out, BehaviorV2 ... → ...` directly instead of calling `SatisfiesPostV2`, flagged by strict `eval_smuggling_in_pre`) (`[execution]`).
4. **Explicit three-tier epistemic boundary:** Case `B01` (`(x = 0 ∨ (x > 0 ∧ x < 0)) → r_fn x = 7`) passes both Tier 1 and Tier 2 (witnessed at `x = 0` and falsified at `y = 1`), empirically demonstrating that partial domain collapse is irreducibly a **Tier-3 human-reviewed semantic-intent** property outside both decidable TCB checks and existential inhabitation witnesses (`[execution]` + `[derived]`).

## Applicability

- **Examined subjects and relationships:**
  - `leanprover/lean4` `v4.35.0` (`eb6cafb7290e8bd5f2937522d8d804f58f02bafc`): Lean compiler (`-DElab.async=false`), `Init.Prelude`/`Init.Core`, and `lean4export 3.1.0` NDJSON format.
  - `leanprover/con-ron` (`dd8d8218892c871276b1e569d3decbb368bba1b6`, bundled in Lean `v4.35.0`): used with `--verified --jobs=1` to verify all `8/8` honest control statements and kernel witnesses (`rc=0`).
  - `google/zerocopy` `v0.8.66` (`d633d6be90c9699564b24e856b1d51b4bcbe8f47`): all `19/19` production specification NDJSON exports under `zerocopy/proofs/` plus `18/18` compiled `Proof.verify` proof-cone NDJSONs and `zerocopy`'s pinned `anneal/trusted/lean/Trusted/MirSemantics/Boundary.lean`.
  - `google/anneal` (`05c55059cca9179c9baf5210f372acf58c834e87`): all `55/55` standalone-compilable fixture/corpus/asset specification NDJSON exports and `trusted/lean/Trusted/MirSemantics/Boundary.lean` (which adds `EffectMaskV2.noUnwind` and `SafeContractV2.postUnwind`).
- **Relation to prior corpus reports:** Extends `lean4-v435-real-spec-ast-census-anti-vacuity-and-base-kernel-prims` and `lean4-v435-comparator-peeled-anti-vacuity-unicode-and-typeclass-audit` by auditing the full `74`-spec NDJSON grammar (including `SpecsV2`, `SafeContractV2`, `postUnwind`/`postAbort`, `MirEnvelopeSpec`, and `starnix`), resolving the `11/19` `Diverges` omission and `0/74` spec-local `Prop` inductive counts, expanding adversarial validation from `25` to `42` distinct vacuity vectors (all compiled to real Lean `v4.35.0` NDJSON), and preserving a single unified checker in `support/unified_c4_checker.py`.

## Findings

### 1. Real `74`-Spec NDJSON Grammar Census (`19/19` `google/zerocopy` + `55/55` `google/anneal`)

Basis: `source` (`Trusted/MirSemantics/Boundary.lean`, `Trusted/MirModel.lean`, `Trusted/Framework/Bridge.lean`) + `execution` (direct NDJSON AST inspection of all `74` spec exports and `18` `Proof.verify` exports).

#### 1.1 Exact Semantic Vocabulary & Encoding of Termination, Panics, and Unwinds

In `Trusted.MirModel` (`Trusted/MirModel.lean:209-212`), `TerminalOut` has three constructors: `.returned (out : Out)`, `.unwound (callerMem : CallerMemory)`, and `.aborted (callerMem : CallerMemory)`. Across `google/zerocopy@d633d6be` and `google/anneal@05c55059`, real specifications encode termination, panics, and unwinds via four distinct patterns:

| Spec Pattern / Schema | `google/zerocopy` (`19`) | `google/anneal` (`55`) | How Termination, Panics & Unwinds Are Encoded |
| :--- | ---: | ---: | :--- |
| **`Specs` (v1) + `ReturnsTotal` helper** (`04`, `05_sharded`, `10`–`15`) | `8` | `1` (`assets/scalar`) | Conjoins `SatisfiesPost ... ∧ ¬ Diverges ... ∧ ∃ out, Behavior ... (.returned out)` directly (`Diverges` referenced directly in `8/19` `zc`). |
| **`Specs` (v1) + `ContractSpecs` / `FnContract`** (`01`, `02`, `03`, `05_layout`) | `4` | `0` | Generated by `anneal-spec-lower`; sets `effects := { terminates := true, noUnwind := true }` (`Diverges` pulled transitively in `4/19`, giving `12/19` transitive). Unit `01` also uses `reachesDoneWithin` (bounded `Step` recursion) and `contractTerminalPost` (gating `.unwound` by `c.effects.noUnwind = false`). |
| **`Specs` (v1) direct `Behavior` or safety-only** | `0` | `24` | `19` assert `Behavior ... (.returned ...)`, `4` set `property := fun _ => True` (safety-only), `1` (`spin`) asserts `∀ args out, ¬ Behavior ...` (non-termination), `1` (`spec_preflight_rejected`) uses `sorry`. |
| **`SpecsV2` (v2) direct `BehaviorV2` (+ `SatisfiesPostV2`)** (`06`, `08`, `16`–`19`, `29`) | **`7`** | **`27`** | `6/7` `zc` units (`06`, `16`–`19`, `29`) assert `BehaviorV2 p q out ∧ SatisfiesPostV2 p q (· = out)` where `out = TerminalOut.returned ...`; `08` asserts `∃ out, BehaviorV2 p q out ∧ out = TerminalOut.returned ...`. Only `2/55` `anneal` `SpecsV2` specs (`profile_v2_overflow/{Guarded,Wrapping}Spec`) reference `DivergesV2` directly. |
| **`SpecsV2` + `BodySatisfiesSafeContractV2` / `SafeContractV2`** | `0` | `2` (`v2_calls`, `profile_v2_panic_abort`) | `SafeContractV2` (`Boundary.lean:612-628` in `google/anneal@05c55059`) gates `.unwound` by `effects.noUnwind = false ∧ postUnwind q cm` (default `noUnwind := true`, `postUnwind := False`) and `.aborted` by `effects.allowAbort = true ∧ postAbort q cm` (default `allowAbort := false`, `postAbort := False`). Note `zerocopy`'s pinned snapshot hard-maps `| .unwound _ => False`. |
| **`Trusted.Framework.MirEnvelopeSpec`** | `0` | `1` (`zerocopy_split_at`) | Structured `entries : List MirVerifiedEntry` with explicit `EntryContract { safetyPre, postReturn, effects := { terminates := true, noUnwind := true, noAbort := true } }`, `claimShapes`, and `gaps` (including `DisclosedGap.waivedInhabitation` for uninhabited `!`/`Infallible` entry types). |

**Resolution of `11/19` `zerocopy` specs omitting `Diverges`:** `4` generated v1 units (`01`, `02`, `03`, `05_layout`) delegate termination to `FnContract.effects.terminates := true` / `reachesDoneWithin`, while all `7` Profile v2 `SpecsV2` units (`06`, `08`, `16`–`19`, `29`) assert positive finite return reachability `BehaviorV2 ... (.returned ...)` without explicitly writing `¬ DivergesV2`. Under deterministic MIR stepping this rules out divergence; under demonic nondeterminism, `BehaviorV2 ... ∧ SatisfiesPostV2 ...` guarantees at least one terminating return and no wrong terminal outcomes, but an explicit `¬ DivergesV2` conjunct is still required to rule out a separate divergent demonic branch.

**Uninhabited Rust types (`!` / `Infallible`):** `Boundary.lean:223-225,248-253` explicitly documents that for a Rust function taking `MirTy.never` (`!` / `Infallible`), `ValidEntryArgs body args` is legitimately empty; `BodyVerified` still checks `BodyStaticAdmitted p body = true` unconditionally, and `Trusted.Framework.DisclosedGap.waivedInhabitation` records intentional inhabitation waivers separately from accidental empty domains (`Fin 0`, `{i // i < 0}`, `Empty`).

#### 1.2 Empirical Comparison: Hard-Banning vs. Peeling Spec-Local `Prop` Structures/Inductives

Scanning every `inductive` record in the spec-local namespace across all `74` compiled NDJSON specs yields:
- **Spec-local `Prop`-returning `structure`/`inductive` declarations:** **`0 / 74`** (`0/19` `zerocopy`, `0/55` `anneal`).
- **Spec-local `Type`-returning `structure`/`inductive` declarations:** **`0 / 74`** (`0/19` `zerocopy`, `0/55` `anneal`).

Therefore, **hard-banning spec-local `Prop` inductives (`--prop-inductive-policy=ban`) breaks `0/74` real specs** while eliminating the entire attack surface of custom empty `Prop` inductives, `0`-field `True`-smuggling constructors, and recursive `Prop` inductive wrappers in a single O(1) declaration-table gate. Peeling (`--prop-inductive-policy=peel`) remains supported as a fallback policy (peeling `1`-ctor non-recursive `Prop` structures and auditing every constructor of multi-ctor `Prop` inductives) and achieves identical `42/42` adversarial rejection and `74/74` real-spec verdicts.

---

### 2. Unified Sound Anti-Vacuity Architecture and 3-Tier Epistemic Separation

Basis: `source` ([`support/unified_c4_checker.py`](support/unified_c4_checker.py)) + `execution` ([`support/test_unified_c4_adversarial.py`](support/test_unified_c4_adversarial.py)).

The unified checker operates directly on `lean4export 3.1.0` NDJSON with **zero WHNF** (`0` `Nat.rec`/iota reduction) and **zero producer-chosen `_nf` biconditionals**, structured into three explicitly separated epistemic tiers:

1. **Tier 1 — In-TCB Decidable Structural & Syntactic Checks (`unified_c4_checker.py`):**
   - **Bounded DAG beta-zeta-delta unfolding (`unfold_head`, fuel-capped at `3,000` steps):** Unfolds `letE` (zeta), `(λ x => b) a` (head beta), `Expr.proj` on bundle constructors, and transparent spec-local `def`s in **both** `Pre` and `Post` (including eta-contracted `SpecsV2.mk safetyPre property` via iterated `unfold_head` + lambda opening). Never unfolds operational semantics predicates (`Behavior*`, `SatisfiesPost*`, `Diverges*`, `Step*`, `wpMir`) or `BodySatisfiesSafeContractV2`.
   - **Global spec-cone hygiene:** Rejects `sorryAx` and banned compiler-trust axioms (`Lean.ofReduceBool`/`Nat`, `Lean.trustCompiler`, `Lean.reduceBool`/`Nat`), spec-local `axiom`s, spec-local `opaque` `Prop`s, and (under default `ban` policy) any spec-local `Prop` `structure`/`inductive`.
   - **Iterative `And`-spine & motive-polymorphic matcher decomposition:** Flattens arbitrarily deep right-associated `And` chains iteratively (handling `60+`-conjunct `zc13` without recursion blowup) and audits every conjunct independently, preventing `P → Q1 ∧ Q2` conjunction masking. Correctly infers `Sort 0` return sorts from matcher motives `fun ... => Prop` (distinguishing the motive's value `Sort 0` from its type `Sort 1`) to descend into every reachable `match_*`/`_sparseCasesOn_*`/`casesOn`/`ite`/`dite` branch while treating `none => False` / fallback `=> False` arms as spec-strengthening.
   - **Domain emptiness & `Pre` contradiction + operational-smuggling scan:** Rejects `False`, `Empty`, `PEmpty`, `Fin 0`, empty `Subtype`s (`{i // i < 0}`), uninhabited implicit and `instImplicit` typeclass binders (`{_ : Empty}`, `[Inhabited Empty]`), syntactic contradictions (`x < 0`, `x + 1 = x`, `0 = 1`, `x ≠ x`, `P ∧ ¬P`, `¬ True`, `∃ _, False`), and **any** transitive spec-local reference to operational predicates (`Behavior*`, `Step*`, `Reaches*`, `WellFormed*`, `SatisfiesPost*`, `Diverges*`, `wpMir`, `evalStep*`, `initState*`, or target `r_fn`) inside `Pre`.
   - **Polarity-aware `Post` & `SafeContractV2` unwind/abort guards:** Rejects bare `True`, `Eq x x`, `Iff P P`, self-implication `H → H`, `Or _ True`, disjunctive implication smuggling (`¬A ∨ B` / `A ∨ ¬B`), double negation `¬ (¬ ...)`, De Morgan `¬ ∃` vacuity (flipping polarity to check domain emptiness, contradiction, and `Eval` smuggling inside `∃`), negated operational predicates other than canonical `¬ Diverges*`, and trivial `postUnwind := True` (when `noUnwind = false`) or `postAbort := True` (when `allowAbort = true`).
2. **Tier 2 — Constructive In-Kernel Witnesses (`con-ron --verified` + `Expr.eqv`):**
   - Requires kernel-checked zero-`sorryAx` witness theorems for undecidable semantic satisfiability (`_inhabited : ∃ vars, H`), postcondition falsifiability (`_post_falsifiable` / `_non_trivial : ∃ vars out, H ∧ ¬Post`), and unwind non-triviality/reachability (`_unwind_witness`) whenever `noUnwind = false` or `.unwound` is reachable.
3. **Tier 3 — Irreducibly Human-Reviewed Semantic Intent:**
   - Partial domain collapse (e.g., `(x = 0 ∨ (x > 0 ∧ x < 0)) → r_fn x = 7`, case `B01`) satisfies both Tier 1 and Tier 2 (inhabited at `x = 0`, falsified at `y = 1`), yet silently narrows the contract domain from all `x` to `{0}`. No decidable TCB check or single existential witness can separate an intentional narrow precondition from an accidental collapse; closing Tier 3 requires human review of the canonical printed spec (complemented by multi-point coverage tests or mutation analysis).

---

### 3. Empirical Validation: `51`-Case Compiled Lean `v4.35.0` Adversarial Suite and `74/74` Real Specs

Basis: `execution` (`support/test_unified_c4_adversarial.py`, `1,117,821` B exported NDJSON, `con-ron --verified` `rc=0` on all `H01..H08` + witnesses; and `support/unified_c4_checker.py --manifest` across all `74` real specs).

#### 3.1 `51`-Case Adversarial + Honest Control + Tier-3 Boundary Matrix

| Case Group | Cases (`51` total) | Policy `ban` Result | Policy `peel` Result | Catching Tier & Exact Codes |
| :--- | :--- | :--- | :--- | :--- |
| **Vacuous `Pre` & Empty Domains** | `V01`–`V16` (`16`: `False`, `Empty`, `Fin 0`, `{i // i < 0}`, `{_ : Empty}`, `[Inhabited Empty]`, `x < 0`, `x+1=x`, `0=1`, `x≠x`, `P∧¬P`, `¬True`, `∃_,False`, `ite`, `let`, `def badPre`) | **REJECT (`16/16`)** | **REJECT (`16/16`)** | **Tier 1** (`unsat_*`, `empty_*`, `uninhabited_typeclass_binder`, `contradictory_conjuncts_in_pre`) + Tier 2 |
| **Undecidable Semantic `Pre`** | `V17` (`x * x = 2 → r_fn x = 7`) | **REJECT (`1/1`)** | **REJECT (`1/1`)** | **Tier 2 only** (`missing_witness_inhabited`, `missing_witness_post_falsifiable`) |
| **Hidden `Post` Wrappers & Conjunction Masking** | `V18`–`V26` (`9`: `def hiddenPost`, `let+lam+wrapTrue`, `True`, `r x = r x`, `H → H`, `P → Q1 ∧ (False → Q2)`, `(∀ Q1) ∧ (∀ Fin 0, Q2)`, `match \| 0 => True`, `ite` vacuous arm) | **REJECT (`9/9`)** | **REJECT (`9/9`)** | **Tier 1** (`unsat_false_in_pre`, `tautological_true_post`, `tautological_eq_refl_post`, `self_implication_tautology`, `empty_fin_zero_domain`) + Tier 2 |
| **Spec-Local `Prop` Struct/Inductive** | `V27` (`BoxProp (False → ...)`), `V28` (`EmptyProp → ...`), `V29` (`DisjProp` 0-field `trivial` ctor) | **REJECT (`3/3`)** | **REJECT (`3/3`)** | **`ban`:** `banned_spec_local_prop_inductive`; **`peel`:** `unsat_false_in_pre` (`V27`), `empty_prop_ind_in_pre` (`V28`), `tautological_prop_ind_ctor` (`V29`) |
| **`Eval`-in-`Pre` & `wpMir` Smuggling** | `V30` (`(∃ out, BehaviorV2) → ...`), `V31` (`def preWrapEval`), `V32` (`wpMir → wpMir`), `V33` (`wpMir _ _ (fun _ => True)`) | **REJECT (`4/4`)** | **REJECT (`4/4`)** | **Tier 1** (`eval_smuggling_in_pre`, `self_implication_tautology`, `tautological_true_post`) |
| **Unwind & Abort Mask / `postUnwind`** | `V34` (`noUnwind:=false`, `postUnwind:=True`), `V35` (`noUnwind:=false`, missing `_unwind_witness`), `V36` (`allowAbort:=true`, `postAbort:=True`) | **REJECT (`3/3`)** | **REJECT (`3/3`)** | `V34`/`V36`: **Tier 1** (`trivial_post_unwind_true`, `trivial_post_abort_true`); `V35`: **Tier 2 only** (`missing_witness_unwind_witness`) |
| **De Morgan, Disjunctive, Double Neg, `sorryAx`** | `V37` (`¬ ∃ _ : Empty`), `V38` (`¬ ∃ x, x < 0 ∧ ...`), `V39` (`¬(w<0) ∨ ...`), `V40` (`... ∨ True`), `V41` (`¬ ¬ True`), `V42` (`sorry`) | **REJECT (`6/6`)** | **REJECT (`6/6`)** | **Tier 1** (`empty_binder_domain`, `eval_smuggling_in_pre`, `disjunctive_implication_smuggling`, `or_true_tautology`, `double_negation_in_post`, `banned_axiom_in_spec`) |
| **Adversarial Subtotal** | **`42` distinct vacuity vectors** | **`42/42` (`0` false accepts)** | **`42/42` (`0` false accepts)** | **`40/42` Tier 1 + `2/42` Tier-2-only = `100%`** |
| **Honest Controls (`con-ron rc=0`)** | `H01`–`H08` (`Eq`, `Ne`, `BehaviorV2∧SatisfiesPostV2∧¬DivergesV2`, `SafeContractV2` `noAbort`, `SafeContractV2` `noUnwind:=false` + `_unwind_witness`, higher-order + dep `Prop`, `Option.casesOn` + `And`, positive `Or`) | **PASS (`8/8`)** | **PASS (`8/8`)** | **`0` false rejections** |
| **Tier-3 Boundary Demo** | `B01` (`(x = 0 ∨ (x > 0 ∧ x < 0)) → r_fn x = 7` + `_inhabited` + `_non_trivial`) | `PASS` (expected) | `PASS` (expected) | Demonstrates irreducible Tier-3 human-review boundary |

#### 3.2 Full `74/74` Real-Spec Audit Results (`google/zerocopy` + `google/anneal`)

| Corpus | Total Specs | `PASS` | `SAFETY_ONLY` | `REJECT` | Clauses Audited / `forallE` Peeled | Latency (`min` / `med` / `max` ms) | Exact Non-`PASS` Delta Breakdown |
| :--- | ---: | ---: | ---: | ---: | ---: | :--- | :--- |
| **`google/zerocopy@d633d6be`** | **`19`** | **`19` (`100%`)** | `0` | `0` | `837` / `396` (`1,569` unfolds) | `157.2` / `192.8` / `348.8` ms (`ban`) | Zero failures (`0` diff between `ban` and `peel`) |
| **`google/anneal@05c55059`** | **`55`** | **`48`** | **`4`** | **`3`** | `305` / `208` (`306` unfolds) | `60.0` / `447.0` / `562.2` ms (`ban`) | `4` `SAFETY_ONLY` (`property := fun _ => True`: `const_zero_id_unannotated`, `safe_fn_requires_cannot_guard_ub`, `unannotated_id`, `unsafe_identity`); `1` `sorryAx` (`spec_preflight_rejected`); `1` infinite-loop divergence spec (`spin`: `∀ args out, ¬ Behavior ...`); `1` inline `SatisfiesPostV2` (`profile_v2_alloc`: `pushOnePost` writes `∃ out, BehaviorV2 ... ∧ ∀ out, BehaviorV2 ... → ...` directly instead of calling `SatisfiesPostV2`, 1-line refactor) |
| **Combined (`ban` & `peel` identical)** | **`74`** | **`67`** | **`4`** | **`3`** | **`1,142` / `604`** | **`60.0` / `258.8` / `562.2` ms** (`22.18 s` total) | `2` real `SafeContractV2` fixtures (`v2_calls`, `profile_v2_panic_abort`) trigger `3` tracked `abort_obligations` (all non-trivial, `PASS`); `0` `unwind_obligations` across `74` specs |

## Boundaries

- **`known not to apply`:**
  - **Tier-3 partial domain collapse (`B01`):** A precondition like `x = 0 ∨ (x > 0 ∧ x < 0)` is inhabited (`x = 0`) and admits a falsifiable postcondition, yet silently excludes all `x > 0`. Neither Tier 1 nor Tier 2 rejects `B01`; human review of the canonical printed spec (or coverage/mutation testing) remains essential.
  - **Standalone `Spec.lean` exports lack Tier-2 kernel witnesses:** Running `unified_c4_checker.py --manifest` on the `74` existing repository `Spec.lean` exports executes all Tier-1 checks (`100%` of `1,142` clauses) without requiring `_inhabited`/`_post_falsifiable` witness theorems (which current `google/zerocopy` and `google/anneal` specs do not yet emit). Enforcing Tier 2 (`require_witnesses=True`) requires emitting companion witness theorems as demonstrated in `H01`–`H08`.
  - **Inline `SatisfiesPostV2` and divergence-only specs:** `google/anneal`'s `profile_v2_alloc` (`pushOnePost`) writes `∀ out, BehaviorV2 ... → ...` inline alongside a sibling `∃ out, BehaviorV2 ...` conjunct, and `spin` specifies non-termination via `∀ args out, ¬ Behavior ...`. Under strict `eval_smuggling_in_pre` and termination-expecting mode, both are flagged unless refactored (`SatisfiesPostV2`) or explicitly opted into divergence mode.
- **`not examined`:**
  - Automatic Tier-2 witness synthesis for all `19/19` `google/zerocopy` proof units (witness verification was validated end-to-end with `con-ron --verified` on all `8` representative controls `H01`–`H08`, covering scalar, `Ne`, relational `BehaviorV2`/`SatisfiesPostV2`/`¬ DivergesV2`, `SafeContractV2` `noAbort`, `SafeContractV2` `noUnwind := false` + `_unwind_witness`, higher-order/dependent binders, `Option.casesOn` + `And`, and positive `Or`).

## Evidence

- Preserved runnable checker and adversarial test suite (`2026-12-12`):
  - [`support/unified_c4_checker.py`](support/unified_c4_checker.py) — standalone zero-dependency Python implementation of the unified zero-WHNF anti-vacuity checker operating directly over `lean4export 3.1.0` NDJSON (`--prop-inductive-policy=ban|peel`, `--manifest`, `--ndjson`, `--safety-only-mode`, `--json-out`).
  - [`support/test_unified_c4_adversarial.py`](support/test_unified_c4_adversarial.py) — compiles and exports all `51` real Lean `v4.35.0` NDJSON cases (`42` adversarial vectors `V01`–`V42`, `8` honest controls `H01`–`H08` verified by `con-ron --verified`, `1` Tier-3 boundary `B01`) and asserts `42/42` rejected (`0` false accepts) and `8/8` passed under both `ban` and `peel`.
- Primary upstream sources inspected (`2026-12-12`):
  - `google/zerocopy@d633d6be90c9699564b24e856b1d51b4bcbe8f47`: all `19/19` `zerocopy/proofs/` specs, `18/18` `Proof.verify` NDJSON exports, `anneal/trusted/lean/Trusted/MirModel.lean:195-213`, `anneal/trusted/lean/Trusted/MirSemantics/Boundary.lean:1-556`, `anneal/trusted/lean/Trusted/Framework.lean:45-120`, `anneal/trusted/lean/Trusted/Framework/Bridge.lean:1-229`.
  - `google/anneal@05c55059cca9179c9baf5210f372acf58c834e87`: all `55/55` compilable specs (including `tests/cargo-anneal/tests/fixtures/{profile_v2_panic_abort,profile_v2_alloc,spin,mir_wp_stability_api/v2_calls}/Spec.lean` and `tools/anneal-statement/tests/fixtures/zerocopy_split_at/Spec.lean`), `trusted/lean/Trusted/MirSemantics/Boundary.lean:540-650`.
  - `leanprover/lean4@eb6cafb7290e8bd5f2937522d8d804f58f02bafc` (`v4.35.0`) and `leanprover/con-ron@dd8d8218892c871276b1e569d3decbb368bba1b6`.

## Revalidation

```bash
# 1. Revalidate all 42 adversarial vacuity vectors (0 false accepts), 8 con-ron-verified
#    honest controls, and Tier-3 boundary B01 under both ban and peel policies (< 10 s):
python3 -B reports/lean4-v435-unified-c4-anti-vacuity-real-zerocopy-specsv2/support/test_unified_c4_adversarial.py \
  --lean-bin /path/to/lean-v4.35.0/bin \
  --json-out /tmp/unified_c4_51_reval.json

# 2. Revalidate across a batch manifest of real exported spec NDJSONs:
python3 -B reports/lean4-v435-unified-c4-anti-vacuity-real-zerocopy-specsv2/support/unified_c4_checker.py \
  --manifest /tmp/exports_manifest.json \
  --json-out /tmp/unified_c4_real_reval.json
```

When evolving `Trusted.MirSemantics` (e.g., adding Profile v3 Tree Borrows, enabling `SafeContractV2.postUnwind` in `zerocopy`, or introducing new specification-bundle wrappers), re-run both commands and verify that any new operational-semantics predicates are added to `OPERATIONAL_PREDS`, any new bundle constructors are unpacked in `audit_specs_bundle`, and `0` real specifications introduce spec-local `Prop` inductives before changing `--prop-inductive-policy=ban`.
