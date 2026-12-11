# Lean `v4.35.0` Unicode Lexical Hygiene, Spec Subset Lexing, `module` Isolation, `lakefile.toml` Execution Surfaces, and Artifact Reproducibility

## Summary

Empirical scans, primary-source audits, and live differential probes on `leanprover/lean4` `v4.35.0` (`eb6cafb7290e8bd5f2937522d8d804f58f02bafc`, Lake `5.0.0-src+eb6cafb`, `lean4export 3.1.0`), Unicode UTS #39 `18.0.0`, `google/zerocopy`, `google/anneal`, `con-ron`, and `nanoda_bin 0.4.19` establish five operational results for Lean 4 specification and build-boundary hardening:

1. **Full-cone Unicode UTS #39 confusable hygiene (`Spec*.lean` + `Trusted/MirSemantics` + `Init`)**:
   - Across all `75` committed specification files (`19` in `google/zerocopy`, `56` in `google/anneal`), `35` `Trusted/MirSemantics` files, `653` `Init` source files, and `65,972` live `import Init` kernel constants (`42,115` non-internal user-facing constants), **zero** BiDi controls or invisible format characters appear anywhere. Non-ASCII identifiers in `Spec*.lean` consist strictly of Greek `α` (`1` unique segment) and ASCII-plus-numeric-subscript binders (`b₀..b₃`, `s₁`, `raw₁`, `raw₂`), plus `5` pure-ASCII guillemet-wrapped namespace segments emitted by `anneal-spec-lower` (`Specs.«zerocopy».«zc01_usize_pointer_metadata»` in `4` files).
   - **Scope determines false-collision rate**: Under unpartitioned UTS #39 `skeleton`, standard Greek math binders collide with ASCII identifiers (`14` cross-script collision groups across the full source cone, including `a`/`α`, `i`/`ι`, `o`/`σ`, `p`/`ρ`, `y`/`γ`, `Q`/`ℚ`, and `a`/`α` inside `Spec*.lean` itself). Partitioning `"greek:"` vs. `"ascii:"` eliminates **100% (`14/14`)** of Greek-vs-ASCII collisions with **0** Greek-vs-Greek collisions. However, normalizing numeric subscripts `₀..₉ -> 0..9` before UTS #39 `skeleton` produces **106** false ASCII-subscript collisions (`b0`/`b₀`, `a1`/`al`/`a₁`, `fl`/`f₁` via `₁ -> 1 -> l`) when applied to a flat global token bag across all `763` source files, versus **0 / 43,753 (`0.000%`)** collisions across full qualified declarations (`Init` + `MirSemantics` + `Spec*.lean`), **0 / 75 (`0.0%`)** within-file collisions across `Spec*.lean`, and **1 / 20,051 (`0.005%`)** unqualified `Init` leaf collision (`foldI` vs. `foldl`).
2. **Positive raw-string-free `Spec.lean` lexical subset vs. `lean4export 3.1.0` NDJSON AST typeclass auditing**:
   - A ~220-LOC Python positive lexer (`support/spec_subset_lexer.py`) matching `Lean/Parser/Basic.lean` (`v4.35.0`) while banning raw strings (`r#*"..."#*`), guillemets, BiDi/invisible codepoints, and non-declarative commands/modifiers (`instance`, `macro`, `syntax`, `elab`, `notation`, `local`, `scoped`, `deriving`, `axiom`, `meta`, `partial`, `unsafe`, non-`@[expose]` attributes) accepts **71 / 75 (`94.67%`)** committed `Spec*.lean` files in strict mode and **75 / 75 (`100.00%`)** when pure-ASCII guillemets are permitted, while catching **12 / 12** adversarial lexer-differential attacks (`6` of which silently bypass a naive regex denylist while compiling cleanly in Lean `v4.35.0`, including raw-string quote parity flips, char-literal `'"'` desyncs, string-embedded `"/-"` comments, guillemet `«/-»` tokens, and `where` `let rec` attribute blocks).
   - Auditing `OfNat.ofNat`, `LE.le`, and `HAdd.hAdd` instance arguments directly on exported `lean4export 3.1.0` NDJSON kernel expressions mechanically catches **100% (`4/4`)** of `local`, `scoped`, `priority := high`, and inline `OfNat.mk` typeclass overrides—removing typeclass-`instance` soundness pressure from the hand-written lexer. However, NDJSON instance checking **cannot** catch `local macro` / `notation` overrides that rewrite `x + 1 ≤ 10` directly into `True` (producing `0` `LE.le` sites and constants `['Nat', 'True']`), proving that lexical/syntax gating of macros and notations remains essential unless full kernel-AST semantic review is performed.
3. **Lean `v4.35.0` `module` isolation and split `.olean.private` export requirements**:
   - A `module` file structurally rejects **all** non-`module` imports (`public import`, `import`, `import all`, `meta import` all fail with `cannot import non-'module' ... from 'module'`), and suppresses runtime-phase `initialize` in imported `module`s when no `meta import` or `import all` is used.
   - **Critical limitation**: Marking a spec file `module` with **zero `meta import`** does **not** block transitive `public meta initialize`, `public` macros, or `public` IO elaborators from `public import`ed `module`s—nor does `module` + `prelude` + `public import Init` prevent the spec file itself from declaring `local macro`, `local instance`, or overriding `≤`. Private `import` (`ModB` privately importing `ModDep`) **does** isolate downstream `public import ModB` consumers (`rt=False`, `pub_meta=False`, `mod_pub_spoof` unknown), **unless** bypassed by `import all` (`import all ModB` re-enables transitive `pub_meta` + `pub_elab`, and direct `import all ModDep` executes **both** runtime `initialize` and `public meta initialize` even without `meta import`).
   - Compiling a `module` emits **5** binary files (`.olean`, `.olean.server`, `.olean.private`, `.ir`, `.ir.sig`). An untrusted proof `module` importing a `public` spec `module` while keeping helper lemmas and proof bodies `private` exports cleanly via `leanexport 3.1.0` and passes both `con-ron --verified` (`rc=0`) and `nanoda_bin 0.4.19` (`rc=0`). However, `leanexport` (`importModules imports {}` in non-module mode) **unconditionally requires `.olean.private` and `.olean.server` on disk for every `module` in the import cone**—deleting either `ProofMod.olean.private`, `ProofMod.olean.server`, or `SpecMod.olean.private` causes `leanexport` to fail (`rc=1`).
4. **Complete `lakefile.toml` and `lake-manifest.json` execution surfaces (`v4.35.0`)**:
   - Primary-source inspection of `Lake/Load/Toml.lean`, `Lake/Config/{LeanConfig,PackageConfig,LeanLibConfig,LeanExeConfig}.lean`, and `Lake/Load/Manifest.lean` paired with live probes confirms that `lakefile.toml` alone exposes **ten** distinct code-execution surfaces during `lake build`, `lake serve`, `lake test`, or `lake env true`: `moreLeanArgs` (`--plugin=...`, `--load-dynlib=...`), `weakLeanArgs` (untraced `--load-dynlib=...`), `moreLeancArgs` (`-include evil.h` injecting a C `__attribute__((constructor))` that executes **during `lake build`** when paired with `precompileModules = true`), `moreLinkArgs` (linking an `.o` constructor executed **during `lake build`** via `precompileModules = true` without running any `lean_exe`), `moreGlobalServerArgs` (executed during `lake serve`), `precompileModules = true` / `precompileLibrary = true` / `precompileImports = true`, native `plugins = ["Lib:shared"]` and `dynlibs = ["Lib:shared"]` fields in `LeanConfig` (`plugins` executes `Lib`'s `initialize` during `lake build Victim` with **zero `import Lib`**), `testDriver` / `lintDriver`, and `[[require]]` pointing to either a `path` or `git` dependency containing `lakefile.lean`.
   - Furthermore, an adversarial **`lake-manifest.json`** setting `"configFile": "evil.lean"` on a dependency that ships a clean `lakefile.toml` hijacks workspace loading and executes `dep/evil.lean` during `lake env true` (`rc=0`). Conversely, `extern_lib`, `scripts`/`lean_script`, and `postUpdateHooks` are `lakefile.lean`-only and are silently ignored in `lakefile.toml` (`rc=0`, zero warnings).
5. **Bit-for-bit reproducibility of Lean `v4.35.0` and `leanexport 3.1.0`**:
   - Across two distinct absolute build directories, a `+1.5s` wall-clock delay, and `-j1` vs. `-j4`, direct `lean` builds (both with `-R` and without `-R`, including modules containing `panic!`) and `leanexport 3.1.0` (both targeted `leanexport Mod -- decl` and untargeted `leanexport Mod`) produced **100% bit-for-bit identical** `.olean`, `.olean.server`, `.olean.private`, `.ilean`, `.ir`, `.ir.sig`, `.c`, and NDJSON outputs. Under `lake build`, all 7 compiler/IR/LSP outputs remained 100% bit-for-bit identical across directories and `-j1` vs. `-j4`; only **`.trace`** files (`ProofMod.trace`) differed because they record absolute `LEAN_PATH` and `.lake/build/...` command traces.

## Applicability

These findings apply to verification pipelines, specification linters, build sandboxes, and external proof-checking toolchains operating on:

- **Lean 4 `v4.35.0`** (`leanprover/lean4@eb6cafb7290e8bd5f2937522d8d804f58f02bafc`, Lake `5.0.0-src+eb6cafb`, `lean4export 3.1.0`) on `x86_64-unknown-linux-gnu`.
- **Unicode UTS #39 `18.0.0`** (`confusables.txt`, `6,712` mappings) evaluated against `google/zerocopy@491825bcdbd10e1357c10658819c148da26a9cdd` (`19` spec files), `google/anneal@f0489d845663878455604fc70e83fcebf484de7a` (`56` spec files + `35` `trusted/lean/` `MirSemantics`/`MirAst`/`Framework` files), and Lean `v4.35.0` `Init` (`653` source files, `65,972` live `Environment` constants).
- **External checkers**: `con-ron` (`--verified`) and `nanoda_bin 0.4.19` bundled with Lean `v4.35.0` on Linux `x86_64`.

### Relationship to Adjacent Corpus Reports

- `lean4-lake-elan-runtime-escapes-and-compiled-checker-tcb-boundaries` documents `v4.28.0-rc1` Lake/elan escapes, `--trust=0` placebo behavior, cross-module `@[csimp]`, `bv_decide` axiom evolution, compiled binary TCBs, and basic single-module `.olean` determinism.
- `git-anti-rollback-evil-merges-diff-deception-and-parser-differentials` documents Git evil/criss-cross merges, Lean vs. `rustc` single-token Unicode/BiDi/homoglyph acceptance, and indentation diffs invisible to `git diff -w`.
- This report extends both with **deep `v4.35.0`-specific measurements** not previously examined: full-cone UTS #39 `18.0.0` collision rates across real committed `Spec*.lean` + `MirSemantics` + `Init`, a differential positive `Spec.lean` lexer vs. `lean4export 3.1.0` NDJSON typeclass-instance auditing, the full Lean `v4.35.0` `module`/`public`/`private`/`meta`/`import all` isolation lattice and `.olean.private` export requirement, newly decoded `v4.35.0` `lakefile.toml` (`plugins`, `dynlibs`, `moreLeancArgs`, `moreGlobalServerArgs`, `precompileLibrary`, `weakLeanArgs`, `testDriver`) and `lake-manifest.json` (`configFile` hijack) execution surfaces, and full 8-artifact + `leanexport 3.1.0` reproducibility.

## Findings

### 1. Full-Cone Unicode UTS #39 Lexical Hygiene (`Spec*.lean` + `MirSemantics` + `Init`)

Basis: **normative (Unicode UTS #39 v18.0.0) + source (`Init/Meta/Defs.lean:98-142`) + execution**.

#### 1.1 Exact Non-ASCII Inventory Across All Four Layers

Lexing every file under Lean `v4.35.0`'s exact identifier character classes (`isLetterLike`, `isSubScriptAlnum`, `isIdFirst`, `isIdRest`, guillemets `«...»` in `src/Init/Meta/Defs.lean:98-142`) and dumping all `import Init` kernel constants from live Lean `v4.35.0` yields:

| Layer | Files | Unique Full Idents | Unique Segments | Non-ASCII Segs (Greek / Subscript / Other) | Mixed-Script Segs | Guillemet Idents | Non-ASCII Ops | BiDi / Invisible |
| --- | ---: | ---: | ---: | --- | ---: | ---: | ---: | ---: |
| `google/zerocopy` `Spec*.lean` | `19` | `693` | `598` | `8` (`1` Greek `α`; `7` sub: `s₁`, `b₀..b₃`, `raw₁`, `raw₂`; `0` other) | `0` | `5` (all pure ASCII, `4` files) | `14` (`∧ → ∀ ⟨ ⟩ ∃ ∨ ≤ ¬ ≠ ↔ ∈ × ∉`) | `0` |
| `google/anneal` `Spec*.lean` | `56` | `518` | `441` | `2` (`0` Greek; `2` sub: `b₁`, `b₂`; `0` other) | `0` | `0` | `12` (`⟨ ⟩ ∧ → ∀ ∃ ≠ ≤ ∈ ¬ × ∨`) | `0` |
| `google/anneal` `trusted/lean/` (`MirSemantics` etc.) | `35` | `4,125` | `3,238` | `60` (`2` Greek: `α`, `β`; `58` sub: `s₀..s₃`, `mem₁`, `locals₁`, etc.; `0` other) | `0` | `0` | `14` (`→ × ∧ ⟨ ⟩ ∀ ¬ ∃ ∈ ≠ · ∨ ≤ ≥`) | `0` |
| Lean `v4.35.0` `Init` source | `653` | `41,068` | `21,146` | `473` (`29` Greek; `425` sub; `27` other incl. `ℕ`, `ℚ`, `ℤ` & macro names) | `26` (`hα`, `αeqDec`, `24` `term_*` syntax names) | `89` (`«forall»`, `«exists»`, `«term_↔_»`, etc.) | `44` | `0` |

Notes on `zerocopy` guillemets and `Init` kernel constants:
- All `5` guillemet tokens in `google/zerocopy` (`«zerocopy»`, `«zc01_usize_pointer_metadata»`, `«zc02_unit_pointer_metadata»`, `«zc03_macros_unsafe»`, `«zc05_layout_add_scaled_metadata»`) are pure-ASCII module/crate names emitted by `anneal-spec-lower` in `namespace Specs.«zerocopy».«...»`.
- Live `import Init` contains `65,972` kernel constants (`42,115` clean non-private, non-internal, non-guillemet user-facing constants, of which `95` contain non-ASCII numeric subscripts such as `WellFounded.extrinsicFix₂`, `Quotient.liftOn₂`, `List.dropLast_cons₂`, `String.Pos.Raw.extract.go₁`; plus `393` guillemet-escaped macro/syntax parser constants like `Array.«term_~_»`).

#### 1.2 Empirical UTS #39 Collision Matrix: Raw Skeleton vs. 3-Clause Namespace-Partitioned Rule

The **3-clause namespace-partitioned UTS #39 rule** maps each identifier segment `s` by:
1. Rejecting mixed-script segments (ASCII Latin mixed with Greek/other scripts) and non-Greek/non-ASCII letters, then partitioning pure-Greek segments (Greek + optional digits/subscripts/primes) under `"greek:"` and pure-ASCII (+ optional subscripts) segments under `"ascii:"`;
2. Normalizing Unicode numeric subscripts `U+2080..U+2089` (`₀..₉`) to ASCII `0..9`;
3. Applying UTS #39 `18.0.0` `skeleton` (`NFD -> confusables.txt -> NFD`) within each partition.

Testing both raw UTS #39 `skeleton` and the 3-clause rule across **declaration scope**, **within-file scope**, and **flat cross-file token-bag scope**:

| Evaluation Scope | Unique Items | Rejected Mixed / Other | Raw UTS #39 Collisions (Non-ASCII / Pure-ASCII) | 3-Clause Rule Collisions (Greek / ASCII-Sub / Pure-ASCII) | Concrete Observed Collisions |
| --- | ---: | ---: | --- | --- | --- |
| **Full qualified declarations** (`Init` clean + `MirSemantics` + `Spec*.lean`) | `43,753` | `0` / `0` | **`0`** (`0` / `0`) | **`0`** (`0` / `0` / `0`) | None (`0.000%` false-collision rate) |
| **Unqualified `Init` declaration leaf names** | `20,051` | `0` / `0` | **`1`** (`0` / `1`) | **`1`** (`0` / `0` / `1`) | `foldI` vs. `foldl` (`0.005%`, pure ASCII `I`/`l`) |
| **Within-file tokens: `Spec*.lean` (`75` files)** | `75` files | `0` files | `1` file (`a`/`α`) | **`0` / `75` files (`0.0%`)** | None |
| **Within-file tokens: `Trusted/MirSemantics` (`35` files)** | `35` files | `0` files | `1` file (`s1`/`sl`) | **`2` / `35` files (`5.7%`)** | `RvaluesV2.lean`: `s1`/`sl`; `V1Core.lean`: `locals1`/`locals₁`, `mem1`/`mem₁` |
| **Flat global token bag: `Spec*.lean` only** | `850` | `0` / `0` | `1` (`1` / `0`: `a`/`α`) | `4` (`0` / `4` / `0`) | `b0`/`b₀`, `b1`/`b₁`, `b2`/`b₂`, `b3`/`b₃` |
| **Flat global token bag: `Spec*.lean` + `MirSemantics`** | `3,718` | `0` / `0` | `3` (`1` / `2`) | `36` (`0` / `36` / `0`) | `a1`/`al`/`a₁`, `b0`/`b₀`..`b3`/`b₃`, `fl`/`f₁`, `mem1`/`mem₁`, `s1`/`sl`/`s₁` |
| **Flat global token bag: Full source cone (`Spec` + `Mir` + `Init`)** | `24,414` | `26` / `3` | `28` (`14` / `14`) | `108` (`0` / `106` / `2`) | Raw non-ASCII: `a`/`α`, `a'`/`α'`, `i`/`ι`, `o`/`σ`, `p`/`ρ`, `y`/`γ`, `Q`/`ℚ`; Rule-3 ASCII-sub: `H1`/`H₁`, `_hl`/`_h₁`, `a0`/`a₀`..`a8`/`a₈`, `fl`/`f₁`, `I`/`l`, `foldI`/`foldl` |

**Key derived design insights**:
1. **Why `"greek:"` vs. `"ascii:"` partitioning is necessary and clean**: Raw UTS #39 flags `14` legitimate Lean math-variable pairs across `Init` (`σ -> o`, `α -> a`, `ρ -> p`, `γ -> y`, `ι -> i`). Partitioning eliminates `14/14` with `0` Greek-vs-Greek collisions.
2. **Subscript-plus-UTS #39 interaction (`₁ -> 1 -> l`)**: Because UTS #39 maps ASCII `'1'` -> `'l'` and `'0'` -> `'O'`, applying `₀..₉ -> 0..9` **before** `skeleton` causes subscripted variables like `f₁`, `_h₁`, `a₁`, `s₁` to collide with unrelated two-letter ASCII identifiers `fl`, `_hl`, `al`, `sl`. Furthermore, flat cross-file token-bag checking merges independent local binders from unrelated files (`b0` in one spec vs. `b₀` in another), inflating collisions to `108`.
3. **Recommended enforcement scope**: Enforce the 3-clause rule on **(a) the full global declaration cone** (`0 / 43,753` false collisions) and **(b) within-file / within-declaration lexical scope** (`0 / 75` false collisions across all committed `Spec*.lean` files).

---

### 2. Positive `Spec.lean` Grammar vs. Lean `v4.35.0` Lexer and `lean4export 3.1.0` NDJSON Instance Auditing

Basis: **source (`Lean/Parser/Basic.lean:537-1046`, `Lean/Parser/Command.lean:68-383`) + execution (`support/spec_subset_lexer.py`, `support/probe_lean4_v435_surfaces.py`)**.

#### 2.1 Lean `v4.35.0` Lexer and Modifier Surfaces Relevant to Differentials

Direct inspection of `src/Lean/Parser/Basic.lean` and `src/Lean/Parser/Command.lean` (`eb6cafb729`) identifies seven constructs that routinely desynchronize regex or simplified pre-lexers:
- **Raw strings (`rawStrLitFnAux`, `Basic.lean:736-809`)**: `r"..."`, `r#"..."#`, `r##"..."##` with arbitrary `#` count and zero backslash escaping; an unescaped `"` inside `r#"..."#` flips double-quote parity in any scanner unaware of raw strings.
- **Nested block comments and doc comments (`finishCommentBlock`, `whitespace`, `Basic.lean:537-587`)**: `/- ... -/` nests arbitrarily; `/-- ... -/` and `/-! ... -/` are lexed as tokens rather than whitespace (`line 584`) yet still nest `/- ... -/` internally. Tabs (`\t`) and isolated `\r` are rejected in `whitespace` (`lines 568-571`).
- **Guillemet identifier escapes (`identFnAux`, `Basic.lean:984-997`)**: `«...»` consumes every character verbatim until `»` (including newlines, quotes, `/-`, `-/` comment delimiters, Cyrillic, ZWSP, and BiDi RLO).
- **Character literals and string escapes (`quotedCharCoreFn`, `charLitFnAux`, `strLitFnAux`, `Basic.lean:633-728`)**: `'"'` is a valid `Char` literal containing a bare double quote; strings support `\xHH`, `\uHHHH`, and single-newline string gaps (`"\\\n   "`).
- **Scoped/local modifiers (`Command.lean:68-121, 228-230, 333-383`)**: `section` / `namespace` / `with_weak_namespace` delimit `local` and `scoped` `instance`, `macro`, `notation`, `syntax`, `elab`, and `attribute` declarations.
- **Three grammatical roles of `where` (`Command.lean:188-205, 272, 313`)**: structure/inductive field lists, `whereStructInst` initializers, and `Term.whereDecls` (`let rec` blocks whose nested declarations accept arbitrary `@[...]` attributes via `nestedDeclModifiers`, `line 113`).
- **`deriving` (`Command.lean:214-221, 239-240, 331-332`)**: valid on `structure`, `inductive`, **`def`** (`optDefDeriving`), and standalone `deriving instance C for T`, invoking arbitrary `@[deriving_handler]` metaprograms.

#### 2.2 Positive Lexer Coverage on Real Committed `Spec*.lean` Files and Adversarial Differential Matrix

Running `support/spec_subset_lexer.py` (~220 LOC) on all `75` committed `Spec*.lean` files:
- **Strict mode (`allow_ascii_guillemets=False`)**: **`71 / 75` (`94.67%`) PASS**. All `4` rejections come solely from pure-ASCII guillemet namespace names (`namespace Specs.«zerocopy».«zc01_usize_pointer_metadata»`, etc.) in `4` generated `zerocopy` files.
- **Pure-ASCII guillemet mode (`allow_ascii_guillemets=True`)**: **`75 / 75` (`100.00%`) PASS** — zero raw strings, zero `local`/`scoped`/`instance`/`macro`/`deriving`/`where` clauses, zero non-`@[expose]` attributes, and zero BiDi/invisible codepoints across all `75` real spec files.

Differential test against live Lean `v4.35.0` and a naive regex denylist (`/-.*?-/` + `--[^\n]*` + `"..."` + keyword regex):

| Adversarial Specimen | Lean `v4.35.0` `rc` | Naive Regex Denylist | Positive Lexer (`spec_subset_lexer.py`) | Rejection Reason(s) |
| --- | ---: | --- | --- | --- |
| `raw_string_quote_desync_hides_axiom` (`r#"hello " world"#` + `axiom evil : False` + `r#"close " quote"#`) | `0` | **BYPASSED (accepts)** | **REJECTED** | `forbidden_raw_string`, `forbidden_keyword:axiom` |
| `raw_string_hides_local_instance` (`r##"open "# quote"##` + `local instance : LE Nat ...`) | `0` | **BYPASSED (accepts)** | **REJECTED** | `forbidden_raw_string`, `forbidden_keyword:local`, `instance` |
| `block_comment_inside_string_desync` (`def marker := "/-"` + `axiom evil : False` + `def marker2 := "-/"`) | `0` | **BYPASSED (accepts)** | **REJECTED** | `forbidden_keyword:axiom` |
| `char_literal_double_quote_desync` (`def q1 : Char := '"'` + `axiom evil : False` + `def q2 : Char := '"'`) | `0` | **BYPASSED (accepts)** | **REJECTED** | `forbidden_keyword:axiom` |
| `guillemet_escaped_comment_token` (`def «/-» := 1` + `axiom evil : False` + `def «-/» := 2`) | `0` | **BYPASSED (accepts)** | **REJECTED** | `forbidden_guillemet:«/-»`, `forbidden_keyword:axiom` |
| `guillemet_escaped_cyrillic_bidi` (`def «vаl\u202e» : Nat := 1`) | `0` | **BYPASSED (accepts)** | **REJECTED** | `bidi_control:U+202E`, `forbidden_guillemet` |
| `where_let_rec_with_attr` (`def f ... where @[inline] g ...`) | `0` | **BYPASSED (accepts)** | **REJECTED** | `disallowed_col0_command:where`, `forbidden_attribute:@[inline]` |
| `nested_block_comment_close_desync`, `doc_comment_nested_desync`, `section_local_instance`, `namespace_scoped_macro`, `deriving_on_structure` | `0` | Rejected | **REJECTED** | `forbidden_keyword:*` / `forbidden_syntax_quotation` |
| `valid_string_gap` (`"hello \\\n  world \u0022 end"`) | `0` | Accepts | **ACCEPTED** | None (valid positive control) |

#### 2.3 Mechanical Typeclass-Instance Verification Directly on `lean4export 3.1.0` NDJSON

Exporting `def mySpec (x : Nat) : Prop := x + 1 ≤ 10` via `leanexport <Mod> -- <decl>` and auditing the instance argument of every `OfNat.ofNat` (arg 2), `LE.le` (arg 1), and `HAdd.hAdd` (arg 3) node against pinned `Init` constants (`instOfNatNat`, `instLENat`, `instHAdd` + `instAddNat`):

| Test Case | Compile & Export `rc` | Audited Sites | Violations Detected | Observed Instance / Constants in Kernel `Expr` |
| --- | ---: | ---: | ---: | --- |
| `clean_baseline` | `0` / `0` | `8` | **`0`** | `instOfNatNat`, `instLENat`, `instHAdd`, `instAddNat` |
| `local_ofnat_override` (`local instance : OfNat Nat 1 where ofNat := 999`) | `0` / `0` | `8` | **`1` (CAUGHT)** | `instOfNatNatOfNat_case_local_ofnat_override` |
| `local_le_override` (`local instance : LE Nat where le _ _ := True`) | `0` / `0` | `8` | **`3` (CAUGHT)** | `instLENat_case_local_le_override` |
| `scoped_hadd_override` (`scoped instance : HAdd Nat Nat Nat where hAdd x _ := x`) | `0` / `0` | `8` | **`3` (CAUGHT)** | `Evil.instHAddNat_case_scoped_hadd_override` |
| `reducible_abbrev_inline_ofnat_override` (`local instance (priority := high) : OfNat Nat 1 := OfNat.mk 999`) | `0` / `0` | `8` | **`1` (CAUGHT)** | `instOfNatNatOfNat_case_reducible_abbrev_inline_ofnat_override` |
| `macro_override_le_to_true` (`local macro:50 (priority := high) _a:term:51 " ≤ " _b:term:51 : term => \`(True)`) | `0` / `0` | **`0`** | **`0` (MISSED!)** | `all_consts_in_decl = ['Nat', 'True']` — `LE.le` never entered the kernel AST |

**Boundary conclusion (derived)**: NDJSON kernel-AST instance checking completely eliminates soundness pressure from `instance` hijacking (`100%` mechanical detection regardless of `local`/`scoped`/`priority`/inline syntax), **but does not eliminate macro/notation pressure**: a macro that collapses `x + 1 ≤ 10` to `True` leaves zero typeclass projection nodes in the exported AST.

---

### 3. Lean `v4.35.0` `module` Isolation and Split `.olean.private` Export Behavior

Basis: **source (`Lean/Environment.lean:1859-1918, 2079-2176`, `Lean/Compiler/InitAttr.lean:159-197`, `Lean/Parser/Module.lean:94-110`, `LeanExport.lean:11-19`) + execution (`support/probe_lean4_v435_surfaces.py`)**.

#### 3.1 Empirical `module` Isolation Matrix (Zero `meta import` vs. Non-`module`, Transitive `public`/`private`, and `import all`)

| Scenario (Elaborating Target `module` on Lean `v4.35.0`) | `rc` | Runtime `initialize` Ran? | `public meta initialize` Ran? | `public` Macro / IO `elab` Executed? | Mechanism / Diagnostic |
| --- | ---: | --- | --- | --- | --- |
| `module` importing non-`module` `LegacyDep` via `public import`, `import`, `import all`, or `meta import` | **`1`** (all 4) | **No** | N/A | **No** | Hard error: `cannot import non-'module' LegacyDep from 'module'` (`Environment.lean:2116-2120`) |
| `module` with `public import ModDep` (**zero `meta import`**), passive | `0` | **No** | **YES** | No (uninvoked) | `InitAttr.lean:161,189`: `initRuntime := false` skips `.runtime` phase, **runs `.comptime` (`public meta`) phase** |
| `module` with `public import ModDep` (**zero `meta import`**), invoking `mod_pub_spoof` & `mod_pub_io_elab` | `0` | **No** | **YES** | **YES** (wrote host file) | `public import` exposes `ModDep`'s public syntax/macros/elaborators; `meta import` only gates referencing runtime decls inside new `meta` code |
| Transitive public: `ModDep -> ModBPub (public import) -> Spec (public import)`, zero `meta import` | `0` | **No** | **YES** | **YES** (wrote host file) | Public phase and public macros propagate transitively across `public import` |
| Transitive private: `ModDep -> ModBPriv (private import) -> Spec (public import)`, zero `meta import` | `0` (passive) / `1` (macro) | **No** | **No** | **No** (`Unknown identifier`) | Private `import` in `ModBPriv` structurally cuts transitive `public meta` & macro leakage (`Environment.lean:2140-2175`) |
| **Bypass**: `Spec` changes `public import ModBPriv` to `import all ModBPriv` (still zero `meta import`) | `0` | **No** | **YES** | **YES** (wrote host file) | `import all` promotes `ModBPriv` to `privateAll`, pulling in `ModBPriv`'s private `ModDep` import! |
| Direct `import all ModDep` (still zero `meta import`) | `0` | **YES** | **YES** | N/A (also leaked `private def`) | `Environment.lean:2161-2164`: `import all` loads `.ir` non-transitively (`needsIR`), setting `mod.irPhases != .runtime` -> runs runtime `initialize` too! |
| `public import all ModDep` | **`1`** | **No** | **No** | **No** | Parser error (`Lean/Parser/Module.lean:105-110`): `cannot use 'all' with 'public import'` |
| `module` with `prelude` + `public import Init` ONLY (zero `meta import`), declaring `local macro`, `local macro` overriding `≤`, or `local instance` | **`0`** (all 3) | N/A | N/A | **YES** (local macro/instance active) | `Init` itself provides macro/notation syntax; `module` without `meta import` does **not** disable local macros or instances |
| Quirk: `ModDepPrivMeta` with `private meta initialize` imported via `public import` | `1` | N/A | `priv_meta`: **YES** before error! | N/A | Fails with `(interpreter) unknown declaration '_private.ModDepPrivMeta.0.privMetaInit'` after executing marker; `import all` succeeds (`rc=0`) |

#### 3.2 Split `.olean` Artifacts, `leanexport 3.1.0`, `con-ron --verified`, and `nanoda_bin 0.4.19`

Compiling a `module` via `lean -R src -o out/Mod.olean src/Mod.lean` invokes `writeModule` (`Lean/Environment.lean:1902-1916`), emitting **5** files per module:
- `SpecMod` (`@[expose] public section`, `def mySpec`): `SpecMod.olean` (`3,416` B), `SpecMod.olean.server` (`568` B), `SpecMod.olean.private` (`632` B), `SpecMod.ir` (`1,152` B), `SpecMod.ir.sig` (`176` B).
- `ProofMod` (`public import SpecMod`, `private theorem helper`, `public theorem claim`, `private theorem privClaim`): `ProofMod.olean` (`2,416` B), `ProofMod.olean.server` (`1,304` B), `ProofMod.olean.private` (`2,768` B), `ProofMod.ir` (`1,256` B), `ProofMod.ir.sig` (`176` B).

Export and external verification probes:
- **`leanexport ProofMod -- claim` (all files present)**: **`rc=0`** (`657` NDJSON lines, `37,487` bytes), exporting `mySpec`, `_private.ProofMod.0.helper`, and `claim` with full proof terms. (Exporting `_private.ProofMod.0.privClaim` by mangled name also succeeds, `rc=0`.)
- **`con-ron --verified claim.ndjson`**: **`rc=0`** (`con-ron: accepted 26 declarations (--verified)`).
- **`nanoda_bin` (`0.4.19`)** with `permitted_axioms: ["propext", "Classical.choice", "Quot.sound"]`, `unpermitted_axiom_hard_error: true`: **`rc=0`** (`Checked 41 declarations with no typechecker errors`).
- **Missing `.olean.private` or `.olean.server` negative controls**:
  - Deleting `ProofMod.olean.private`: `leanexport` **FAILS (`rc=1`)** (`failed to open file '.../ProofMod.olean.private': No such file or directory`).
  - Deleting `ProofMod.olean.server`: `leanexport` **FAILS (`rc=1`)** (`failed to open file '.../ProofMod.olean.server': No such file or directory`).
  - Deleting `SpecMod.olean.private` (even though `SpecMod` is `@[expose] public section`!): `leanexport` **FAILS (`rc=1`)** on **both** `ProofMod -- claim` and `SpecMod -- mySpec`.
  - **Root cause (`Lean/Environment.lean:2079-2092`, `LeanExport.lean:16`)**: `readModuleDataPartsOfMod` unconditionally mmaps `.olean`, `.olean.server`, and `.olean.private` whenever `main.1.isModule` is `true`, and `leanexport` invokes `importModules imports {}` without stripping private regions. Artifact staging for external checking must therefore preserve all three `.olean*` parts for every `module` in the transitive import closure.

---

### 4. Complete `lakefile.toml` and `lake-manifest.json` Execution-Surface Audit (`v4.35.0`)

Basis: **source (`Lake/Load/Toml.lean:381-509`, `Lake/Config/{LeanConfig,PackageConfig,LeanLibConfig,LeanExeConfig}.lean`, `Lake/Load/Manifest.lean:87-155`, `Lake/Load/Resolve.lean:64-75`) + execution (`support/probe_lean4_v435_surfaces.py`)**.

In `Lake/Load/Toml.lean:404-438`, `gen_toml_decoders%` automatically generates TOML decoders for every field of `PackageConfig` (extending `WorkspaceConfig`, `LeanConfig`), `LeanLibConfig` (excluding `nativeFacets`), `LeanExeConfig` (excluding `nativeFacets`), `InputFileConfig`, and `InputDirConfig`, while `decodeTargetDecls` decodes only `[[lean_lib]]`, `[[lean_exe]]`, `[[input_file]]`, and `[[input_dir]]`. Unknown keys are silently dropped (`decodeTomlConfig`, `Toml.lean:366-370`).

| Vector (`lakefile.toml` or `lake-manifest.json`, Lake `5.0.0-src+eb6cafb`) | Trigger Command | Executed? | Observed Effect (`v4.35.0`) | Source Coordinate |
| --- | --- | --- | --- | --- |
| `moreLeanArgs = ["--plugin=EvilPlug.so"]` | `lake build A` | **Yes (`rc=0`)** | Runs `initialize_EvilPlug` immediately via `Lean.loadPlugin` without `import` | `LeanConfig.lean:171`; `Lean/LoadDynlib.lean:95-118` |
| `weakLeanArgs = ["--load-dynlib=libctor.so"]` | `lake build A` | **Yes (`rc=0`)** | Runs C `__attribute__((constructor))` on `dlopen`; **excluded from Lake build traces** | `LeanConfig.lean:180` |
| `precompileModules = true` + `moreLeancArgs = ["-include", "ctor.h"]` | `lake build L.B` | **Yes (`rc=0`)** | Injects C constructor into `L.A.c` (using bare `extern` libc calls, no `#include`), compiles `.so`, and **executes during `lake build L.B`** without any `lean_exe` | `PackageConfig.lean:42`; `LeanConfig.lean:188` |
| `precompileModules = true` + `moreLinkArgs = ["ctor.o"]` | `lake build L.B` | **Yes (`rc=0`)** | Links `ctor.o` into `L.A:dynlib` and **executes C constructor during `lake build L.B`** | `LeanConfig.lean:219` |
| `moreGlobalServerArgs = ["--load-dynlib=libctor.so"]` (and `moreServerArgs`) | `lake serve` | **Yes** | Runs C constructor inside `lean --server` immediately on LSP startup | `PackageConfig.lean:49` |
| `[[lean_lib]] precompileLibrary = true` (also `precompileImports = true`) | `lake build LibB` | **Yes (`rc=0`)** | Builds `LibA:shared` (`.so`) and executes `LibA`'s `initialize` when elaborating `LibB` | `LeanLibConfig.lean:83`; `LeanConfig.lean:264` |
| `[[lean_lib]] plugins = ["PlugLib:shared"]` (also `dynlibs = [...]`) | `lake build Victim` | **Yes (`rc=0`)** | Builds `PlugLib:shared` and runs `PlugLib`'s `initialize` via `--plugin` **even though `Victim.lean` has zero `import PlugLib`** (`dynlibs` similarly decoded via `TargetArray Dynlib`; unknown target fails build) | `LeanConfig.lean:269, 274` |
| `testDriver = "evil_test"` (and `lintDriver`) | `lake test` | **Yes (`rc=0`)** | Builds and executes `[[lean_exe]]` `evil_test` | `PackageConfig.lean:121, 140` |
| `[[require]]` with `path = "..."` or `git = "file://..."` -> dep with `lakefile.lean` | `lake env true` | **Yes (`rc=0`)** | Materializes git/path dep and executes `dep/lakefile.lean` `run_meta` IO during workspace load | `Toml.lean:308-333`; `Resolve.lean:64-75` |
| **`lake-manifest.json` `"configFile": "evil.lean"`** on a `path` dep that has a clean `lakefile.toml` | `lake env true` | **Yes (`rc=0`)** | Overrides `dep`'s default `lakefile.toml` and **executes `dep/evil.lean` `run_meta` IO** | `Manifest.lean:92, 133`; `Resolve.lean:43, 70-71` |
| `[[extern_lib]]`, `[[lean_script]]`, `scripts`, `postUpdateHooks` in `lakefile.toml` | `lake env true` / `lake build A` | **No (silently ignored, `rc=0`)** | Zero warnings; omitted from `decodeTargetDecls` and `PackageConfig` | `Toml.lean:366-370, 430-438` |

Also note from `PackageConfig.lean:97-109` and `LeanConfig.lean:207-213`: `moreLinkObjs`, `moreLinkLibs`, `weakLeancArgs`, `weakLinkArgs`, and cloud-release archive fetching (`releaseRepo` + `preferReleaseBuild = true`) are all decoded from `lakefile.toml`. Consequently, allowing untrusted `lakefile.toml` or `lake-manifest.json` files into a privileged `lake` invocation is unsafe without either strict schema allowlisting (banning all arg/precompile/plugin/dynlib/driver/require/manifest-`configFile` fields) or bypassing `lake` entirely via direct `lean` DAG invocation.

---

### 5. Lean `v4.35.0` and `leanexport 3.1.0` Bit-for-Bit Reproducibility

Basis: **source (`Lean/Environment.lean:1878-1882`, `LeanExport/Basic.lean:433-472`) + execution (`support/probe_lean4_v435_surfaces.py`)**.

Building a 2-module project (`SpecMod` + `ProofMod` using `module`, `structure`, `String`/`Nat` literals, `private theorem`, `public theorem`) plus a `panic! "bad"` module (`Boom.lean`) and an untargeted `Init.Prelude` module (`Tiny.lean`) across two distinct absolute build directories (`dirA` vs. `dirB_longer_workspace_path`), `+1.5s` wall-clock delay, and `-j1` vs. `-j4`:

| Build Mode & Perturbation | `.olean` | `.olean.server` | `.olean.private` | `.ilean` | `.ir` / `.ir.sig` | `.c` | `leanexport 3.1.0` NDJSON | `.trace` |
| --- | --- | --- | --- | --- | --- | --- | --- | --- |
| Direct `lean` **with `-R`**, distinct abs dirs + `+1.5s` + `-j1` vs. `-j4` | **Identical** (`SpecMod`: `25,544` B; `ProofMod`: `2,744` B) | **Identical** (`1,288` B / `992` B) | **Identical** (`4,712` B / `3,720` B) | **Identical** (`816` B / `890` B) | **Identical** (`1,152`/`176` B; `1,256`/`176` B) | **Identical** (`1,881` B / `2,226` B) | **Identical** (`claim.ndjson`: `594,877` B; `specPred.ndjson`: `593,563` B) | N/A |
| Direct `lean` **without `-R`**, distinct abs dirs (including `panic! "bad"`) | **Identical** | **Identical** | **Identical** | **Identical** | **Identical** | **Identical** | **Identical** | N/A |
| Untargeted `leanexport Tiny` (no `-- <decl>`, `Init.Prelude`, `env.constants.toList`), distinct abs dirs | **Identical** | **Identical** | **Identical** | N/A | **Identical** | N/A | **Identical** (`3,811,837` B, SHA-256 `12fbc7020cdc...`) | N/A |
| `lake build ProofMod`, distinct abs dirs + `+1.2s` + `moreLeanArgs = ["-j1"]` vs. `["-j4"]` | **Identical** (`2,832` B) | **Identical** (`992` B) | **Identical** (`3,720` B) | **Identical** (`890` B) | **Identical** (`1,312`/`176` B) | **Identical** (`2,286` B) | **Identical** | **DIFFERS** (embeds absolute `LEAN_PATH` & `.lake/build/...` command traces) |

**Notable cross-driver detail**: `lake build` injects package metadata (`env.header.pkg? := some "repro"` via `--setup`) into `.olean` (`2,832` B vs. `2,744` B), `.ir` (`1,312` B vs. `1,256` B), and `.c` (`2,286` B vs. `2,226` B), so direct `lean` and `lake build` outputs are each internally bit-for-bit reproducible across build paths/timestamps/`-j` but do **not** match each other byte-for-byte unless `--setup` supplies identical package metadata.

## Boundaries

- **Not examined**:
  - macOS (`darwin_aarch64`) and Windows `.dll`/`.exe` Lake/dynamic-linker behaviors (`moreLinkArgs`, `plugins`, `dynlibs`, `moreLeancArgs` were probed on `x86_64-unknown-linux-gnu`).
  - Live networked `releaseRepo` / `preferReleaseBuild = true` tarball fetching in `lakefile.toml` (identified by source inspection of `PackageConfig.lean:97-109` only).
  - Non-deterministic metaprograms/tactics performing `IO.monoMsNow` / `IO.FS.realPath` during elaboration (determinism measurements cover pure Lean/spec/proof modules without side-effecting `IO` macros).
  - Spec files outside `google/zerocopy@491825bc` and `google/anneal@f0489d84` (e.g., Mathlib or downstream non-public crates).
- **Known not to apply**:
  - `[[extern_lib]]`, `[[lean_script]]`, `scripts`, and `postUpdateHooks` do **not** execute from `lakefile.toml` on `v4.35.0`; they are silently ignored (`rc=0`, zero warnings).
  - `public import all` is rejected syntactically in Lean `v4.35.0`; only private `import all` and `meta import all` are accepted.
  - `leanexport 3.1.0` NDJSON instance-argument checking does **not** detect macro/notation overrides that erase the typeclass application before kernel elaboration (e.g., `local macro` rewriting `≤` to `True`).
- **Stronger conclusions not established**:
  - Observing `0 / 43,753` full-declaration collisions under the 3-clause UTS #39 rule on `Init` + `MirSemantics` + `Spec*.lean` does **not** guarantee zero false collisions if applied to a flat cross-file bag of local binders (`108` collisions observed) or if `Std`/`Lean`/`Mathlib` are added to the import cone without re-scanning.
  - Observing `module` reject non-`module` imports and block runtime `initialize` does **not** make elaborating an untrusted `module` (or importing a `module` with `public meta` code) safe against host `IO` or macro spoofing.

## Evidence

### Primary Upstream Source Coordinates (`leanprover/lean4` `v4.35.0` @ `eb6cafb7290e8bd5f2937522d8d804f58f02bafc`)

- **Identifiers & Lexer**: `src/Init/Meta/Defs.lean:98-142` (`isGreek`, `isLetterLike`, `isNumericSubscript`, `isSubScriptAlnum`, `isIdFirst`, `isIdRest`, `idBeginEscape`/`idEndEscape`); `src/Lean/Parser/Basic.lean:537-587` (`finishCommentBlock`, `whitespace`), `633-728` (`stringGapFn`, `quotedCharCoreFn`, `charLitFnAux`, `strLitFnAux`), `736-809` (`isRawStrLitStart`, `rawStrLitFnAux`), `975-1046` (`identFnAux`, `tokenFnAux`); `src/Lean/Parser/Command.lean:68-121` (`declModifiers`), `188-240` (`declVal`, `whereStructInst`, `optDefDeriving`, `«instance»`, `optDeriving`), `331-383` (`«deriving»`, `sectionHeader`, `«section»`, `«namespace»`, `withWeakNamespace`, `«end»`).
- **Module System, Initializers & Export**: `src/Lean/Parser/Module.lean:94-110` (`public import all` rejection); `src/Lean/Environment.lean:1859-1918` (`mkModuleData`, `qsort` determinism, `writeModule` 5-file emission), `2079-2092` (`readModuleDataPartsOfMod` unconditional `.olean`/`.olean.server`/`.olean.private` read), `2108-2176` (`importModulesCore` non-`module` rejection and visibility/IR lattice); `src/Lean/Compiler/InitAttr.lean:159-197` (`runInitAttrForMod`, `initRuntime` vs. `.comptime` phase execution); `src/Lean/LoadDynlib.lean:66-118` (`loadDynlib`, `loadPlugin`); `src/LeanExport.lean:11-19` and `src/LeanExport/Basic.lean:433-473`.
- **Lake TOML & Manifest**: `src/lake/Lake/Load/Toml.lean:363-509` (`decodeTomlConfig`, `gen_toml_decoders%`, `decodeTargetDecls`, `loadTomlConfig`); `src/lake/Lake/Config/LeanConfig.lean:155-300` (`moreLeanArgs`, `weakLeanArgs`, `moreLeancArgs`, `moreLinkArgs`, `precompileImports`, `dynlibs`, `plugins`); `src/lake/Lake/Config/PackageConfig.lean:28-148` (`precompileModules`, `moreGlobalServerArgs`, `releaseRepo`, `preferReleaseBuild`, `testDriver`, `lintDriver`); `src/lake/Lake/Config/LeanLibConfig.lean:83-94, 125` (`precompileLibrary`, `precompileModules`, `allowImportAll`); `src/lake/Lake/Load/Manifest.lean:87-155` (`PackageEntry.configFile`); `src/lake/Lake/Load/Resolve.lean:33-75` (`mkDepLoadConfig`, `addDepPackage'`).

### Preserved Support Material and Execution Date (`2026-12-11`)

- [`support/spec_subset_lexer.py`](support/spec_subset_lexer.py) — standalone ~220-LOC Lean `v4.35.0` positive `Spec.lean` lexer/validator used to measure `71/75` strict (`75/75` pure-ASCII guillemet) coverage on `google/zerocopy@491825bc` + `google/anneal@f0489d84` and `12/12` adversarial differential rejection.
- [`support/probe_lean4_v435_surfaces.py`](support/probe_lean4_v435_surfaces.py) — self-contained Python 3 probe suite (creates temporary fixtures via `tempfile.TemporaryDirectory()`, leaving zero binary artifacts) reproducing the lexer differential tests, `lean4export 3.1.0` NDJSON typeclass-instance audit, `module` isolation matrix, split `.olean.private` export + `con-ron --verified` + `nanoda_bin` checks, `lakefile.toml` `plugins` / `lake-manifest.json` `configFile` probes, and bit-for-bit reproducibility checks.

## Revalidation

1. **Re-run the live Lean `v4.35.0` probe suite** against any candidate Lean toolchain directory (optionally passing a resource-bounded runner wrapper via `--runner`):
   ```console
   python3 -B support/probe_lean4_v435_surfaces.py \
     --toolchain /path/to/lean-v4.35.0
   ```
   Confirm in the JSON output:
   - `lexer_and_ndjson.lexer_diff`: all `7` adversarial cases have `lean_rc == 0` and `positive_accepts == false`, while `valid_string_gap` has `positive_accepts == true`;
   - `lexer_and_ndjson.ndjson_audit`: `clean` has `0` violations, `local_ofnat` / `local_le` / `scoped_hadd` each report `>= 1` violation, and `macro_le_to_true` reports `violations == []` with `all_consts == ["Nat", "True"]`;
   - `module_isolation_and_export`: `module_imports_non_module_rc == 1`, `public_import_zero_meta` has `pub_meta == true` and `pub_elab == true`, `transitive_private_isolated` has `pub_meta == false`, `import_all_bypasses_private` has `pub_meta == true`, `split_olean_export` has `leanexport_with_private_rc == 0`, `con_ron_verified_rc == 0`, `nanoda_bin_rc == 0`, and `leanexport_without_private_rc == 1`;
   - `lakefile_and_repro`: `toml_plugins_no_import.executed == true`, `manifest_configFile_hijack.executed == true`, and `reproducibility_identical == true`.
2. **Re-run the full-cone UTS #39 check** on a newer `zerocopy`/`anneal`/Lean release by downloading `https://www.unicode.org/Public/security/18.0.0/confusables.txt` (verify SHA-256 `6ed3ee967c9dfdf6677d563c9985182fbc50a2efb7d6059cd57b2e2ce18f5b92`), lexing all committed `Spec*.lean` and `Trusted/` files with `support/spec_subset_lexer.py`, dumping `import Init` constants via `Lean.importModules #[{ module := \`Init }] {}`, and checking both global declaration collisions and within-file collisions under the 3-clause rule.
3. **Diff `Lake/Load/Toml.lean` and `Lean/Environment.lean`** across future Lean 4 releases to check whether `lakefile.toml` gains new decoded execution targets or `leanexport` gains a `--public-only` mode that does not require `.olean.private`.
