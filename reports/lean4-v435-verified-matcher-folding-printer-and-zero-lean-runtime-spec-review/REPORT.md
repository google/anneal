# Lean 4 (`v4.35.0`) First-Match-Verified Canonical Kernel-`Expr` Folding Printer and Zero-Lean-Runtime `.canon` Specification Review

## Summary

Empirical implementation and validation of a standalone, zero-dependency, **first-match-verified ASCII canonical kernel-`Expr` folding printer** ([`support/verified_canonical_printer.py`](support/verified_canonical_printer.py), **`936` total lines / `841` SLOC**) and an end-to-end **zero-Lean-runtime / zero-GMP `.canon` specification-review verifier** ([`support/zero_lean_verifier_probe.py`](support/zero_lean_verifier_probe.py)) across all `74` compilable real specifications (`19` production specs in `google/zerocopy@d633d6be` and `55` fixture/corpus specs in `google/anneal@05c55059`), a `14`-attack compiled adversarial rerouted-dispatch suite checked with `con-ron --verified`, and real Lean `v4.35.0` mutation probes over the six theory-heavy `zerocopy` specifications (`zc10`–`zc15`) establish four primary results:

1. **Full-chain matcher verification down to kernel-primitive `I.rec` in `841` SLOC folds `100%` of real match auxiliaries while rejecting `14/14` (`100%`) compiled rerouted-dispatch and visual-confusable attacks (`0` silent lies):** Rather than trusting compiler-generated `*.casesOn`, `*.ctorIdx`, `*._sparseCasesOn_*`, or `*.match_*` definitions, [`support/verified_canonical_printer.py`](support/verified_canonical_printer.py) mechanically verifies the entire chain down to the kernel-generated recursor `I.rec` (`I.casesOn` → `I.ctorIdx` → `*._sparseCasesOn_*` → `*.match_*`, including `dite`-guarded `Eq Nat` dispatch with exact `instDecidableEqNat` and `Eq.ndrec`/`Eq.ndrec_symm` proof-binder binding, plus sound `Nat.succ`-vs-literal first-match precedence) and enforces strict printable 7-bit ASCII output (`\u{XXXX}` escaping with `\` itself escaped). Across all `74` real specs, it verifies and folds **`146/146` (`100%`) `*._sparseCasesOn_*`** (`13/13` `zerocopy`, `133/133` `anneal`) and **`134/134` (`100%`) `*.match_*`** (`38/38` `zerocopy`, `96/96` `anneal`, including all **`4/4` real `dite`-guarded matchers**: `1/38` in `zerocopy` and `3/96` in `anneal`), with **`0` failed auxiliaries**, **`0` unfolded references**, **`74/74` pure 7-bit ASCII**, and folded token expansion of **`1.45×–4.87×` (median `3.06×`) on `zerocopy`** (down from `1.55×–34.96×` raw) and **`1.50×–3.31×` (median `2.30×`) on non-`sorry` `anneal` specs** (down from `1.64×–117.72×` raw). Across **`14/14` compiled adversarial payloads** (swapped `casesOn`, swapped `match_*` arms, swapped `_sparseCasesOn_` bitmask minors, wildcard overshadowing, `Nat.succ`-vs-literal-`1` precedence inversion, `dite` non-canonical `Decidable` swap, standalone `dite` proof-binder tampering, tampered `ctorIdx` cascade, bogus `HAdd`/`OfNat`/`LE`/`BEq`/`Ord`/`GetElem?`/`Decidable` instances, shadowed binders, and `{v,ν}`/`{u,υ}`/`{p,ρ}`/`{i,ι}`/Cyrillic/BiDi/ZWJ/ZWNJ/Tag confusables), **`con-ron --verified` accepts all compiled payloads (`rc=0`)**—proving kernel typechecking alone cannot stop dispatch-table or visual-confusable spoofing—while the verified printer catches **`14/14` (`100%`)** with **`0` silent lies** (`[source]` + `[execution]`).
2. **Zero-Lean-runtime / zero-GMP verification passes `6/6` theory-heavy `zerocopy` specs (`zc10`–`zc15`) in `0.75–1.06 s` per spec and eliminates `98.3%` raw (`96.5%` compressed) of the Lean TCB:** Pairing `con-ron --verified` (`4.04 MB` raw / `1.27 MB` `zstd -19`, **`0` `__gmp*` symbols**) + alpha-invariant de Bruijn `Init-51` pinning (`7,462` declarations, `704 KB` JSON / `298 KB` `zstd -19`, `570–577` `Init` checks per spec, **`0` mismatches**) + axiom/anti-vacuity checks + byte-for-byte SHA-256 verification against committed human-reviewed `.canon` files (`229–565` lines) verifies `zc10`–`zc15` with **`6/6` (`100%`) exact byte equality** (`con-ron`: `549–853 ms`, `Init-51` pin+load: `182–207 ms`, `.canon` render+SHA-256: `10.4–25.4 ms`). This eliminates `lean` + `libleanshared.so` (`231.1 MB` raw / `37.7 MB` `zstd -19`, **`513` LGPL-3.0 `__gmp*` symbols**), the pruned `Init-51` `.olean` tree (`51` modules, `255` files, `45.1 MB` raw / `9.00 MB` `zstd -19`), all in-TCB sandboxing, and all pre-elaboration syntax/macro/import/typeclass firewalls—reducing total verifier TCB artifacts from **`276.3 MB` (`46.7 MB` `zstd -19`) down to `4.80 MB` (`1.63 MB` `zstd -19`)** (`[execution]`).
3. **Lexicographical declaration sorting + verified folding yield `0`-byte `.canon` diffs under proof edits and `1:1` diffs under targeted spec edits:** A critical empirical discovery is that emitting declarations in `leanexport` DFS encounter order produces **`5–305`-line spurious `.canon` diffs** when exporting a spec inside a `Proof` bundle versus standalone; sorting emitted declarations lexicographically by constant name eliminates this completely. With lexicographical sorting: (a) unrelated proof tactic mutations produce **`0`-byte `.canon` diffs** (`3/3` tested on `zc10`, `zc14`, `zc15`), (b) adding and reordering proof-module helper lemmas produces **`0`-byte `.canon` diffs** (`3/3`), (c) targeted `1`-line spec edits across `zc10`, `zc12`, `zc13`, `zc14`, and `zc15` produce **`1`-line (`+1/-1`, `1` hunk) `.canon` diffs on `4/5` specs** and a **`2`-line (`+2/-2`, `1` hunk) diff** on `zc10` due to `100`-column wrapping, and (d) elaborator-internal `match_1` → `match_2` suffix drift produces **`0`-byte diffs** automatically for folded matchers and **`0`-byte diffs** (down from `+2/-2`) under `--normalize-aux-names` for unfolded fallback matchers (`[execution]`).
4. **Why `.canon` golden-file review strictly dominates a TCB-internal Rust-DSL compiler on real `zerocopy` specs:** Programmatic feature classification of all `19` production `zerocopy` specs shows only **`6/19` (`31.6%`)** (`4` generated scalar/metadata specs + `2` small slice specs `zc06`/`zc08`) fit a small TCB-internal Rust DSL, whereas **`7/19` (`36.8%`)** rely on recursive Lean contract-list combinators or `dite`-guarded matches (`zc04`, `zc05_sharded`, `zc16`–`zc19`, `zc29`) and **`6/19` (`31.6%`: `zc10`–`zc15`)** require dependent types (`Fin 6`, `BitVec 64`), `@Nat.rec` structural recursion (`bitwiseNatRec`, `leadingZerosAux`), recursive codecs (`encodeArray`/`decodeArray`), and universal quantification over arbitrary `MemoryState`/`List AllocByte`. Zero-Lean `.canon` review handles both Rust-generated specs and arbitrary dependent Lean theories under one `< 5 MiB` Lean-free, GMP-free TCB (`[source]` + `[derived]`).

## Applicability

These findings apply to the combination of:

- **Lean 4 `v4.35.0`** (`leanprover/lean4@eb6cafb7290e8bd5f2937522d8d804f58f02bafc`, official `x86_64-unknown-linux-gnu` release toolchain), its `leanexport` (`lean4export` format `3.1.0`) NDJSON wire representation, its `libleanshared.so` runtime (`513` exported `__gmp*` symbols), and its `51`-module pruned `Init-51` library closure (`9,483` constants / `7,462` exported root-closure declarations across `255` `.olean`/`.olean.server`/`.olean.private`/`.ilean`/`.ir` files).
- **`con-ron`** (`leanprover/con-ron@cc268a983e189e86385df0c671c4c494a9bf8eb8`, Rust release binary built with system allocator, `0` `__gmp*` symbols), invoked with `--verified` on `leanexport 3.1.0` NDJSON.
- **All `74` compilable real specifications** across:
  - `google/zerocopy@d633d6be90c9699564b24e856b1d51b4bcbe8f47` (`19/19` production specs under `zerocopy/proofs/`, with deep end-to-end zero-Lean-runtime `.canon` review and real mutation probes targeting the `6` theory-heavy units `10_byteorder_endian_wrappers` through `15_generic_wrapper_and_array_markers`), and
  - `google/anneal@05c55059cca9179c9baf5210f372acf58c834e87` (`55/55` compilable fixture/corpus/asset specs).

**Relationship to companion reports:** This report resolves the open soundness and architectural gaps left by `lean4-v435-matcher-folding-canonical-printer-and-init51-typeclass-closure`: specifically, (1) closing the unverified `I.casesOn` and `I.ctorIdx` trust gap and the `Nat.succ`-vs-literal first-match precedence gap in `verify_match_decl`, (2) tightening `dite` proof-binder verification (`Eq.ndrec`/`Eq.ndrec_symm` endpoint and `bvar 0` binding plus `Not cond` domain checks), (3) enforcing strict 7-bit printable ASCII rendering to eliminate Greek/Latin/Cyrillic/BiDi/ZWJ/Tag visual confusables, (4) condensing the verified printer below `1,000` LOC (`936` total lines / `841` SLOC), and (5) empirically evaluating the blank-slate zero-Lean-runtime `.canon` review architecture against real `zc10`–`zc15` mutations.

Extension to other Lean 4 releases requires revalidation of `leanexport` NDJSON encoding, `I.casesOn`/`I.ctorIdx`/`*._sparseCasesOn_*` elaborator patterns, and pinned `Init` typeclass instance names.

## Findings

### 1. First-Match-Verified ASCII Canonical Kernel-`Expr` Folding Printer (`936` Lines / `841` SLOC)

Basis: `source` + `execution` ([`support/verified_canonical_printer.py`](support/verified_canonical_printer.py) benchmarked across all `74` real specs and [`support/adversarial_suite.py`](support/adversarial_suite.py) checked with `con-ron --verified`).

#### 1.1 Full-Chain Verification Architecture Down to Kernel-Primitive `I.rec`

In Lean 4 `v4.35.0`, only the inductive type `I`, its constructors `C_0..C_{nc-1}`, and its recursor `I.rec` are kernel primitives verified directly by the typechecker (`con-ron --verified`). All four matcher layers emitted by the untrusted Lean elaborator—`I.casesOn`, `I.ctorIdx`, `*._sparseCasesOn_*`, and `*.match_*`—are ordinary `def`s whose kernel types do not prevent well-typed dispatch rerouting (for example, swapping two same-typed constructor branches on a non-dependent motive or routing a specific constructor to a later wildcard arm). [`support/verified_canonical_printer.py`](support/verified_canonical_printer.py) verifies all four layers bottom-up before folding:

1. **`verify_cases_on(env, ind_name)` (verifies `I.casesOn` against `I.rec`):** Confirms `numIndices == 0`, peels `numParams + 2 + len(ctors)` outer lambdas (`params`, `motive`, `major`, `minor_0..minor_{nc-1}`), and verifies that the body applies `I.rec` to the exact outer `params`, primary `motive`, exact `major`, `fun _ => PUnit` auxiliary motives and `PUnit.unit` auxiliary minors (for nested inductives such as `Trusted.MirSemantics.Val` with `3` motives and `21` minors), and that minor `j` forwards the exact `numFields` constructor fields in positional order to `minor_j` (ignoring inductive hypotheses, accepting eta-reduced `bvar` when `numIH == 0`). Standalone calls to verified `I.casesOn` also fold directly into `(match scrut : ret with | C_0 ... => ... | ...)`.
2. **`verify_ctor_idx(env, ind_name, verified_cases)` (verifies `I.ctorIdx`):** Confirms `I.ctorIdx` maps every constructor `j` strictly to `natVal j` (via verified `I.casesOn`, `I.rec`, or constant `0` for `1`-constructor inductives).
3. **`verify_sparse_cases_on(env, decl_name, body, ...)` (verifies `*._sparseCasesOn_*`):** Confirms `I.ctorIdx` passed `verify_ctor_idx`, extracts `mask` from `Nat.hasNotBit mask (I.ctorIdx p... t)` with exact outer `bvar` arguments, confirms handled arms correspond in exact `cidx` order to set bits of `mask`, verifies `I.rec` parameter/major/nested-`PUnit` arguments, confirms every set-bit minor forwards exact fields `0..nf-1` to `h_{hj}`, and confirms every clear-bit minor invokes `else_arg` (`bvar 0`) on a `Nat.ne_of_beq_eq_false` witness.
4. **`verify_match_decl(env, decl_name, body, ...)` (symbolic first-match soundness + `dite` proof-binder verification):** Extracts each declared arm's pattern tuple `[pat_{i,0}, ..., pat_{i,nd-1}]` from `M.type` and symbolically executes `M.value` over fresh discriminant variables `("var", 0)..("var", nd-1)`. Only four decision-tree forms are permitted:
   - `letE`,
   - **verified** `I.casesOn`,
   - **verified** `*._sparseCasesOn_*` (recording excluded constructors on the `else` branch), and
   - **verified `dite`** over `Eq Nat scrut lit` with exact `instDecidableEqNat scrut lit` (rejecting swapped operands or non-canonical `Decidable` instances), verifying that the `else` lambda's binder domain structurally equals `Not (Eq Nat scrut lit)`, and verifying that the `then` branch binds its proof binder `h` to exact `Eq Nat scrut lit` (either via `fun (h : Eq Nat scrut lit) => Eq.ndrec_symm/Eq.ndrec Nat ... bvar(0)` checking exact endpoints and `targs[5] == ("bvar", 0)`, or eta-reduced `5`-arg `Eq.ndrec_symm/Eq.ndrec` checking exact `Nat` endpoints `(lit, scrut)` / `(scrut, lit)`).
   - At every leaf `h_i a_0..a_{m-1}`: (i) instantiating `pat_{i,d}` with `a...` must structurally equal the refined symbolic discriminant `discrs[d]` (catching swapped fields/arms), (ii) **first-match precedence** checks that no earlier arm `k < i` can unify with `discrs` under accumulated negative constraints—explicitly unfolding `("nat", n)` with `n >= 1` into `Nat.succ (n - 1)` when matching against an earlier `Nat.succ` pattern so `Nat.succ`-vs-literal precedence inversions cannot slip through—and (iii) every declared arm must be reachable (`len(reached) == num_alts`).
   - Any auxiliary failing verification (or referenced outside a fully-applied folded call site) fails closed and is rendered verbatim in raw kernel form.

#### 1.2 Canonical-Instance-Gated Operator Sugar and Strict Printable 7-Bit ASCII Rendering

- **Canonical-instance gating:** `OfNat.ofNat`, `HAdd`..`HMod`, `HPow`, `HAppend`, `HAnd`, `LE.le`, `LT.lt`, `BEq.beq`/`bne`, `Ord.compare`, `GetElem.getElem`/`GetElem?.getElem?` (`List.instGetElemNatLtLength` / `List.instGetElem?NatLtLength` in Lean `v4.35.0`), `Membership.mem`, `ite`, `dite` (verifying `thn` domain equals `cond` and `els` domain equals `Not cond`), and `Decidable.decide` are sugared **strictly iff** both target types and instance subexpressions structurally match pinned canonical `Init` instances. Overloaded non-`Nat` forms preserve explicit type tags (`(0 : UInt64)`, `+[BitVec 64]`, `<=u[BitVec 8]`, `==[Nat]`, `cmp[Nat]`, `if h : cond then ... else (h => ...) : Ret`). Any non-canonical instance renders verbatim as raw kernel application.
- **Provably injective 7-bit printable ASCII output (`assert_pure_ascii`):** Every identifier segment preserves `[A-Za-z0-9_'?]` and escapes every other code point (including `\` itself, whitespace, Greek `{ν, υ, ρ, ι, α, ...}`, Cyrillic `{а, ...}`, Unicode subscripts `{₀..₃}`, BiDi controls `U+202A–U+202E`/`U+2066–U+2069`, ZWJ/ZWNJ `U+200C`/`U+200D`, and astral Tag characters `U+E0000–U+E007F`) deterministically as `\u{XXXX}`. String literals escape `\`, `"`, `\n`, `\r`, `\t`, and all bytes outside `0x20..0x7E` via `\u{XXXX}`. All logical/arithmetic operators use pure ASCII (`->`, `forall`, `exists`, `/\`, `\/`, `<->`, `~`, `<=`, `!=`, `in`). Local binders are alpha-disambiguated against enclosing binders, every escaped constant name in the environment, and reserved syntax keywords. Every rendered `.canon` file is assertion-checked to contain exclusively printable 7-bit ASCII (`0x0A`, `0x20..0x7E`).

#### 1.3 Full 74-Spec Empirical Folding Benchmark (`19` `zerocopy` + `55` `anneal`)

Across all `74` specs, [`support/verified_canonical_printer.py`](support/verified_canonical_printer.py) (`936` lines / `841` SLOC, `28.0 s` total across all `74` NDJSON files) achieves **`146/146` (`100.0%`) `*._sparseCasesOn_*`** (`13/13` `zerocopy`, `133/133` `anneal`), **`134/134` (`100.0%`) `*.match_*`** (`38/38` `zerocopy`, `96/96` `anneal`), **`0` failed auxiliaries**, **`0` unfolded references**, and **`74/74` (`100%`) pure 7-bit ASCII**.

**Exact `dite`-guarded matcher census across all `74` specs (`4/134` total, `4/4` verified & folded):**
- `google/zerocopy@d633d6be` (**`1/38`** `Spec` matchers uses `dite`): `29_array_metadata_and_trailing_slice_bounds :: Spec.maxTrailingSliceLen.match_1` (matches `Option Nat` on `none`, `some 0` via `dite (val = 0) (instDecidableEqNat val 0) (Eq.ndrec_symm ...)`, and `some elemSize`). All other `37/38` `zerocopy` matchers dispatch via verified `casesOn` or `_sparseCasesOn_*` (`0` other `dite` occurrences in `zerocopy` `Spec` bodies).
- `google/anneal@05c55059` (**`3/96`** `Spec` matchers use `dite`): `mir_wp_stability_api/v2_values :: Spec.tagBonus.match_1`, `profile_v2_payload_enum :: Spec.specs.match_3`, and `profile_v2_try :: Spec.specs.match_1` (each combining verified `_sparseCasesOn_*` with `dite` + eta-reduced `5`-arg `Eq.ndrec_symm` on `Val.adtVal` tag literals `0`/`1`).

| `google/zerocopy@d633d6be` Unit (`19/19`) | Surf Code L | `Raw` Tok× (`L`) | **`Folded` Tok× (`L`)** | Line Ratio | Verified (`sp` / `m`) | Op Sugar (`hit` / `raw`) |
| :--- | ---: | ---: | ---: | ---: | :---: | :---: |
| `01_usize_pointer_metadata` (gen) | 74 | `7.35×` (`266`) | **`1.90×` (`111`)** | `1.50×` | `1` / `3` | `5` / `0` |
| `02_unit_pointer_metadata` (gen) | 27 | `13.20×` (`160`) | **`1.64×` (`43`)** | `1.59×` | `1` / `1` | `2` / `0` |
| `03_macros_unsafe` (gen) | 15 | `1.55×` (`19`) | **`1.45×` (`19`)** | `1.27×` | `0` / `0` | `0` / `0` |
| `04_substantive_and_frombytes_markers` | 84 | `3.51×` (`120`) | **`2.83×` (`107`)** | `1.27×` | `0` / `0` | `7` / `0` |
| `05_layout_add_scaled_metadata` (gen) | 28 | `11.79×` (`192`) | **`1.48×` (`49`)** | `1.75×` | `1` / `2` | `20` / `0` |
| `05_sharded_tryfrombytes` | 137 | `3.04×` (`189`) | **`2.53×` (`176`)** | `1.28×` | `0` / `0` | `7` / `0` |
| `06_byte_slice_into_byte_slice` | 16 | `33.79×` (`200`) | **`1.95×` (`21`)** | `1.31×` | `3` / `2` | `3` / `0` |
| `08_byte_slice_split_at_unchecked` | 34 | `34.96×` (`353`) | **`2.15×` (`37`)** | `1.09×` | `4` / `3` | `10` / `0` |
| `10_byteorder_endian_wrappers` | 294 | `4.68×` (`431`) | **`3.47×` (`360`)** | `1.22×` | `0` / `1` | `84` / `0` |
| `11_primitive_bit_validity` | 181 | `4.08×` (`254`) | **`3.48×` (`229`)** | `1.27×` | `0` / `0` | `17` / `0` |
| `12_nonzero_niche_bit_validity` | 201 | `4.09×` (`282`) | **`3.17×` (`243`)** | `1.21×` | `0` / `1` | `22` / `0` |
| `13_float_str_and_atomic_bit_validity` | 405 | `5.85×` (`852`) | **`3.13×` (`554`)** | `1.37×` | `0` / `2` | `380` / `0` |
| `14_known_layout_and_dst_layout` | 398 | `10.26×` (`1166`) | **`3.06×` (`426`)** | `1.07×` | `0` / `2` | `866` / `0` |
| `15_generic_wrapper_and_array_markers` | 443 | `6.95×` (`889`) | **`3.66×` (`565`)** | `1.28×` | `0` / `4` | `206` / `0` |
| `16_enum_impls_and_pointer_to_metadata` | 82 | `12.69×` (`388`) | **`2.73×` (`119`)** | `1.45×` | `3` / `7` | `12` / `1` |
| `17_slice_array_ref_tuple_instantiations` | 51 | `6.33×` (`106`) | **`3.66×` (`76`)** | `1.49×` | `0` / `2` | `2` / `1` |
| `18_must_use_profile_v2_identities` | 28 | `7.13×` (`90`) | **`3.85×` (`59`)** | `2.11×` | `0` / `2` | `2` / `1` |
| `19_must_use_profile_v2_aggregates` | 29 | `7.03×` (`92`) | **`3.85×` (`61`)** | `2.10×` | `0` / `2` | `2` / `1` |
| `29_array_metadata_and_trailing_slice_bounds` | 77 | `9.64×` (`222`) | **`4.87×` (`138`)** | `1.79×` | `0` / `4` | `22` / `2` |

| Corpus Aggregate (`74` Real Specs) | `Raw` Tok× (`min`/`med`/`p90`/`max`) | **`Folded` Tok× (`min`/`med`/`p90`/`max`)** | Folded Line Ratio (`min`/`med`/`max`) | Verified Aux (`sp` / `m`) |
| :--- | :--- | :--- | :--- | :---: |
| `google/zerocopy@d633d6be` (`19` specs) | `1.55×`/`7.03×`/`13.20×`/`34.96×` | **`1.45×`/`3.06×`/`3.85×`/`4.87×`** | `1.07×`/`1.31×`/`2.11×` | `13/13` / `38/38` |
| `google/anneal@05c55059` (`55` specs; `54` ex-`sorry`) | `1.64×`/`17.16×`/`49.18×`/`117.72×` | **`1.50×`/`2.30×`/`2.80×`/`10.71×`** (`3.31×` ex-`sorry`) | `0.50×`/`1.18×`/`2.00×` ex-`sorry` | `133/133` / `96/96` |
| **Combined (`74` specs)** | **`1.55×`/`10.26×`/`42.48×`/`117.72×`** | **`1.45×`/`2.37×`/`3.31×`/`10.71×`** | `0.50×`/`1.24×`/`5.00×` | **`146/146` / `134/134`** |

*(The single `10.71×` outlier is the `1`-line `sorry` test fixture `spec_preflight_rejected/Spec.lean`, `7` surface tokens → `75` folded tokens due to explicit `@sorryAx.{...}` expansion. Across all `74` specs, `197` non-ASCII surface binders—predominantly subscripts `s₀`, `s₁`, `b₀..b₃` and type parameter `α`—escape deterministically to pure ASCII such as `s\u{2081}` and `b\u{2080}`.)*

#### 1.4 Adversarial Rerouted-Dispatch & Visual-Injectivity Suite (`14/14` Caught; `con-ron --verified` `rc=0`)

Basis: `execution` ([`support/adversarial_suite.py`](support/adversarial_suite.py), compiled with Lean `v4.35.0`, exported via `leanexport 3.1.0`, checked by `con-ron --verified`, then rendered by `verified_canonical_printer.py`).

All `14` adversarial constructs compile cleanly in Lean `v4.35.0` and are **accepted by `con-ron --verified` (`rc=0`)**, empirically demonstrating why kernel typechecking alone cannot prevent a malicious elaborator or untrusted `.ndjson` producer from presenting a deceptive folded surface view:

| Attack ID | Rerouted Dispatch / Visual Spoofing Vector | `con-ron --verified` | Verified Printer Verdict & Observed Rendering |
| :--- | :--- | :---: | :--- |
| `ATK01` | Swapped `casesOn` (`BadDirCases.casesOn` swaps `left`/`right` via `Dir.rec`) vs. honest `Dir.casesOn` | `rc=0` | **CAUGHT:** `BadDirCases.casesOn` fails `verify_cases_on`, emitted verbatim; honest `Dir.casesOn` folds cleanly |
| `ATK02` | Swapped `match_1` arms (`swap_arms.match_1` routes `left` → `h_2`, `right` → `h_1`) | `rc=0` | **CAUGHT:** `match_verification_failed`, raw `def Adv.swap_arms.match_1` emitted verbatim |
| `ATK03` | Rerouted `_sparseCasesOn_1` (`mask=3` swaps handled `.a` and `.b` minors on `Four.rec`) | `rc=0` | **CAUGHT:** `sparse_verification_failed`, emitted verbatim |
| `ATK04` | Wildcard overshadowing (`wildcard_overshadow.match_1` routes `some n` → wildcard `h_2 (some n)`) | `rc=0` | **CAUGHT:** first-match precedence check fails (`match_verification_failed`), emitted verbatim |
| `ATK05` | `Nat.succ` vs. literal `1` precedence inversion (arm 1 = `Nat.succ k`, arm 2 = `1`; `dite` routes `1` → arm 2) | `rc=0` | **CAUGHT:** `Nat.succ` unfolding in `sym_matches_pattern` catches inversion (`match_verification_failed`), emitted verbatim |
| `ATK06` | `dite`-guarded `match_1` with swapped `decidable_of_iff (0 = val) eq_comm` | `rc=0` | **CAUGHT:** non-canonical `Decidable` rejected (`match_verification_failed`), emitted verbatim |
| `ATK07` | Standalone `dite`: canonical `if h : a = b` vs. `decidable_of_iff (b = a) eq_comm` | `rc=0` | **CAUGHT:** canonical sugars to `(if h : (a =[Nat] b) then a else (h => b) : Nat)`; bogus prints raw `dite.{1} ... decidable_of_iff` |
| `ATK08` | Tampered `Four.ctorIdx` (swaps indices `0` and `1` in `Four.ctorIdx`) | `rc=0` (base) | **CAUGHT:** `verify_ctor_idx` fails and cascades rejection to both `_sparseCasesOn_1` and `honest_four.match_1` |
| `ATK09` | Bogus `HAdd` via `Add.mk._flat_ctor Nat.mul` | `rc=0` | **CAUGHT:** refuses `+`, renders `(HAdd.hAdd.{0, 0, 0} ... (Add.mk._flat_ctor.{0} Nat Nat.mul) a b)` |
| `ATK10` | Bogus `OfNat` (`evilOfNat := ⟨999⟩`) & `BitVec.Signed.instLE` | `rc=0` | **CAUGHT:** refuses literal/`<=u` sugar, exposes `Adv.evilOfNat` and `BitVec.Signed.instLE` verbatim |
| `ATK11` | Bogus `BEq`, `Ord.opposite`, custom `GetElem?`, `Classical.propDecidable` | `rc=0` | **CAUGHT:** canonical `Ord`/`GetElem?` sugar to `(cmp[Nat] a b)`/`(xs[i]?)`; all 4 bogus instances render verbatim |
| `ATK12` | Shadowed binders (`fun x x => x+7` vs `fun x y => x+7`) & binder shadowing root `def x` | `rc=0` | **CAUGHT:** alpha-disambiguates to `x_1`/`x_2` and preserves root `x` distinct from binder `x_1` |
| `ATK13` | Greek/Latin confusables `{v,ν}`, `{u,υ}`, `{p,ρ}`, `{i,ι}`, Cyrillic `«а»`, BiDi `U+202E`/`U+2066`, ZWJ/ZWNJ, Tag `U+E0061` | `rc=0` | **CAUGHT:** `100%` pure 7-bit ASCII; renders `\u{03BD}`, `\u{03C5}`, `\u{03C1}`, `\u{03B9}`, `\u{0430}`, `\u{202E}`, `\u{2066}`, `\u{200D}`, `\u{200C}`, `\u{E0061}` |
| `ATK14` | Precedence trees `(a+b)*c` vs `a+(b*c)`, universe levels `PUnit.unit.{1}` vs `.{2}`, `4`-type `0` literals, `MData` | `rc=0` | **CAUGHT:** `100%` pairwise distinct, explicit parenthesization, `.{1}`/`.{2}`, typed literals, `(mdata ...)` |

---

### 2. Zero-Lean-Runtime Canonical-Spec Review Architecture (`zc10`–`zc15`)

Basis: `execution` ([`support/zero_lean_verifier_probe.py`](support/zero_lean_verifier_probe.py) and `6` preserved `.canon` specimens in [`support/canon_specimens/`](support/canon_specimens/)).

#### 2.1 End-to-End Lean-Free, GMP-Free Verification on Theory-Heavy `zerocopy` Specs (`zc10`–`zc15`)

In the zero-Lean-runtime architecture, Lean `v4.35.0` runs strictly inside the **untrusted producer** to elaborate `Spec.lean` and `Proof.lean` into `leanexport 3.1.0` NDJSON. The **trusted verifier** runs with **zero Lean runtime and zero GNU GMP**, executing four stages:
1. **`con-ron --verified`** checks full kernel typechecking and definitional equality (`0` `__gmp*` symbols).
2. **Alpha-invariant de Bruijn `Init-51` pinning** verifies that every `Init.*` declaration appearing in the untrusted NDJSON structurally matches a pinned `7,462`-declaration `Init-51` digest table (blocking any forged `Init` rewrite). *Empirical finding:* Naive binder-name-sensitive pinning hits **`124/575` (`21.6%`) spurious mismatches** (`Nat.add`, `Nat.mul`, `Nat.lt`, ...) on stock `Expr.eqv`-exported `zc14` (`0/575` on `Expr.equal`-patched `zc14`), whereas alpha-invariant de Bruijn hashing achieves **`0/575` mismatches** on both stock and `Expr.equal` exports while remaining invariant-preserving against every semantic `Init` modification.
3. **Anti-vacuity and axiom hygiene** asserts `0` `sorryAx`, axioms strictly within `{propext, Quot.sound, Classical.choice}`, and presence of the non-trivial target specification (`Spec.specs` / `Spec.property`).
4. **Verified `.canon` rendering + SHA-256 golden match** runs `verified_canonical_printer.py` (`0` failed auxiliaries) and asserts byte-for-byte SHA-256 equality against the committed, human-reviewed `<unit>.canon` file.

| `zerocopy` Theory-Heavy Unit | `con-ron --verified` | `Init-51` Pin + Load (`checked`/`mismatch`) | `.canon` Render + SHA-256 | Total Verifier Time | `.canon` Lines (`Bytes`) | Byte-for-Byte Match |
| :--- | ---: | :---: | ---: | ---: | ---: | :---: |
| `10_byteorder_endian_wrappers` | `603.2 ms` (`rc=0`) | `185.7 ms` (`570` / `0`) | `18.5 ms` | **`807.4 ms`** | `360` (`50,029 B`) | **PASS (`100%`)** |
| `11_primitive_bit_validity` | `609.9 ms` (`rc=0`) | `188.7 ms` (`570` / `0`) | `10.4 ms` | **`809.0 ms`** | `229` (`25,557 B`) | **PASS (`100%`)** |
| `12_nonzero_niche_bit_validity` | `665.6 ms` (`rc=0`) | `192.9 ms` (`570` / `0`) | `12.0 ms` | **`870.5 ms`** | `243` (`30,878 B`) | **PASS (`100%`)** |
| `13_float_str_and_atomic_bit_validity` | `687.0 ms` (`rc=0`) | `206.5 ms` (`577` / `0`) | `22.0 ms` | **`915.5 ms`** | `554` (`53,345 B`) | **PASS (`100%`)** |
| `14_known_layout_and_dst_layout` | `549.2 ms` (`rc=0`) | `181.5 ms` (`575` / `0`) | `22.3 ms` | **`753.0 ms`** | `426` (`40,066 B`) | **PASS (`100%`)** |
| `15_generic_wrapper_and_array_markers` | `853.0 ms` (`rc=0`) | `184.0 ms` (`572` / `0`) | `25.4 ms` | **`1,062.4 ms`** | `565` (`61,668 B`) | **PASS (`100%`)** |

**Concrete `.canon` Review Excerpt (`14_known_layout_and_dst_layout`, [`support/canon_specimens/zc__14_known_layout_and_dst_layout.canon`](support/canon_specimens/zc__14_known_layout_and_dst_layout.canon), `Spec.sizeForElemsImpl64`):**

```text
def Spec.sizeForElemsImpl64 : ((BitVec 64) -> ((BitVec 64) -> ((BitVec 64) -> ((BitVec 64) -> ((BitVec
            64) -> ((BitVec 64) -> (Option.{0} (BitVec 64)))))))) :=
  (fun (sizeBase : (BitVec 64)) => (fun (offset : (BitVec 64)) => (fun (elemSize : (BitVec 64)) => (fun
          (align : (BitVec 64)) => (fun (phase : (BitVec 64)) => (fun (elems : (BitVec 64)) => (match (Spec.maxTrailingBytesImpl64
                  sizeBase align phase Spec.usizeMax64) : (Option.{0} (BitVec 64)) with | Option.none =>
                (Option.none.{0} (BitVec 64)) | (Option.some maxTrailingBytes) => (match (Spec.checkedMul64
                  elemSize elems) : (Option.{0} (BitVec 64)) with | Option.none => (Option.none.{0} (BitVec
                  64)) | (Option.some trailingSize) => (if ((BitVec.toNat 64 maxTrailingBytes) < (BitVec.toNat
                  64 trailingSize)) then (Option.none.{0} (BitVec 64)) else (let trailingEnd : (BitVec
                  64) := (offset +[BitVec 64] trailingSize); (Option.some.{0} (BitVec 64) (trailingEnd
                  +[BitVec 64] (Spec.paddingForElemsFast sizeBase offset elemSize align phase elems))))
                  : (Option.{0} (BitVec 64)))))))))))
```

Full `.canon` specimens for all six units (`zc10`–`zc15`, `2,377` total lines) are preserved in [`support/canon_specimens/`](support/canon_specimens/).

#### 2.2 Empirical Diff Stability Under Real Lean `v4.35.0` Mutations

**Critical architectural invariant discovered empirically:** When `verified_canonical_printer.py` initially emitted declarations in `leanexport` DFS encounter order, exporting `Spec` inside a `Proof` bundle (`leanexport Proof -- Proof.ok_spec <spec_roots>`) versus exporting `Spec` standalone shifted `Spec.specs`'s dependencies earlier in DFS order and induced **`5`, `102`, and `305`-line spurious `.canon` diffs** on `zc10`, `zc14`, and `zc15`. Sorting emitted declaration blocks lexicographically by constant name (`sorted(rendered)`) eliminated this drift completely (**`0` lines / `0` bytes diff** between standalone and `Proof`-bundled exports).

| Diff-Stability Perturbation (Real Lean `v4.35.0` Compile + Export) | Targets Tested | Surface `.lean` Diff (`+`/`-`, hunks) | Rendered `.canon` Diff (`+`/`-`, hunks) | Byte-Equal? |
| :--- | :--- | :---: | :---: | :---: |
| **(a) Unrelated proof tactic mutations** (`Eq.refl` → `Eq.trans`/`Eq.symm`) | `zc10`, `zc14`, `zc15` | `0` (in `Spec.lean`) | **`0` / `0` (`0` hunks)** on `3/3` | **YES (`0 B`)** |
| **(b) Adding & reordering `Proof` helper lemmas** (`helper_a`/`b`/`c`) | `zc10`, `zc14`, `zc15` | `0` (in `Spec.lean`) | **`0` / `0` (`0` hunks)** on `3/3` | **YES (`0 B`)** |
| **(c) Targeted `1`-line edit: `zc10`** (`0x0102 = [0x01, 0x02]` → `0x0103 = [0x01, 0x03]`) | `zc10` | `+1` / `-1` (`1` hunk) | **`+2` / `-2` (`1` hunk)** (100-col wrap) | Targeted |
| **(c) Targeted `1`-line edit: `zc12`** (`z ≠ 0` → `z ≠ 1`) | `zc12` | `+1` / `-1` (`1` hunk) | **`+1` / `-1` (`1` hunk)** | Targeted |
| **(c) Targeted `1`-line edit: `zc13`** (`0x7FC00000` → `0x7FC00001`) | `zc13` | `+1` / `-1` (`1` hunk) | **`+1` / `-1` (`1` hunk)** | Targeted |
| **(c) Targeted `1`-line edit: `zc14`** (`0 < elemSize.toNat` → `1 < elemSize.toNat`) | `zc14` | `+1` / `-1` (`1` hunk) | **`+1` / `-1` (`1` hunk)** | Targeted |
| **(c) Targeted `1`-line edit: `zc15`** (`.init 2 none` → `.init 3 none`) | `zc15` | `+1` / `-1` (`1` hunk) | **`+1` / `-1` (`1` hunk)** | Targeted |
| **(d1) Elaborator `match_1` → `match_2` rename (folded matcher)** | `zc10` (`Spec.swapEndian`) | `0` | **`0` / `0` (`0` hunks)** (folded away) | **YES (`0 B`)** |
| **(d2) Elaborator `match_1` → `match_2` rename (unfolded partial ref `@f.match_1`)** | Synthetic partial ref | `0` | Raw: `+2`/`-2` (`2` hunks) → `--normalize-aux-names`: **`0` / `0`** | **YES (`0 B` norm)** |

#### 2.3 Quantified TCB Elimination (Direct Disk & Symbol Measurements)

| Verifier Component | Raw Disk Size | `zstd -19` Size | Dynamic `__gmp*` Symbols (LGPL-3.0) | Sandboxing / Firewall Required |
| :--- | ---: | ---: | :---: | :--- |
| **Eliminated:** Lean `v4.35.0` runtime (`bin/lean`, `libleanshared*.so`, `libInit_shared.so`) | `231,141,376 B` (`220.43 MiB`) | `37,724,306 B` (`35.98 MiB`) | **`513`** (`libleanshared.so`) | Landlock + seccomp sandbox |
| **Eliminated:** Pruned `Init-51` (`51` modules, `255` `.olean`/`.ilean`/`.ir` files) | `45,135,701 B` (`43.04 MiB`) | `9,001,457 B` (`8.58 MiB`) | — | Pre-elab syntax + post-elab typeclass firewalls |
| **Eliminated Subtotal (In-TCB Lean Elaborator Floor)** | **`276,277,077 B` (`263.48 MiB`)** | **`46,725,763 B` (`44.56 MiB`)** | **`513` (LGPL-3.0)** | Full Lean parser/elaborator + OS sandbox |
| **Retained:** `con-ron` (`leanprover/con-ron@cc268a98`, release ELF) | `4,035,560 B` (`3.85 MiB`) | `1,273,872 B` (`1.21 MiB`) | **`0`** | None (pure Rust verifier) |
| **Retained:** `verified_canonical_printer.py` (`936` lines / `841` SLOC) | `59,044 B` (`57.7 KiB`) | ~`17 KiB` (uncompressed `59 KiB` counted) | **`0`** | None (pure AST printer/verifier) |
| **Retained:** Pinned `Init-51` alpha-invariant SHA-256 table (`7,462` decls) | `703,982 B` (`687.5 KiB` JSON) | `297,972 B` (`291.0 KiB`) | **`0`** | Static digest map |
| **Retained Subtotal (Zero-Lean-Runtime Verifier)** | **`4,798,586 B` (`4.58 MiB`)** | **`1,630,888 B` (`1.56 MiB`)** | **`0` (Zero GMP)** | **None** |
| **Net Reduction** | **`-271.48 MiB` (`-98.3%`, `57.6×` smaller)** | **`-43.00 MiB` (`-96.5%`, `28.7×` smaller)** | **`-513` (`-100%`, zero LGPL-3.0)** | **Eliminates OS sandbox & all Lean syntax/macro/import/typeclass firewalls** |

#### 2.4 UX, Golden-File Authoring Workflow, and Rust-DSL vs. Dependent-Lean Trade-Offs

Basis: `source` + `derived` (programmatic feature census of all `19` production specs in `google/zerocopy@d633d6be`).

1. **Authoring & code-review workflow (golden-file lock model):** Under zero-Lean-runtime review, `.canon` plays the role of a human-reviewed golden snapshot (analogous to `cargo insta` snapshots or `Cargo.lock`). During local development, the author edits `Spec.lean`, runs the untrusted Lean toolchain to regenerate `<unit>.canon`, and inspects `git diff <unit>.canon`. Because unrelated proof edits and proof helper additions produce `0`-byte `.canon` diffs and `1`-line spec changes produce `1–2`-line `.canon` hunks, code reviewers only inspect `.canon` diffs when specification semantics genuinely change—and never need Lean installed to audit or verify what the proof actually proved. One minor readability artifact observed in `zc10`–`zc15` is Lean's elaborator chunking long `List String` literals (`41–175` marker identities) into nested `let y := List.cons ...; ...` blocks (`zc14` lines `104–116`); folding nested `let`-bound `List.cons` chains is optional sugar that can further shorten list-heavy specs without affecting soundness.
2. **Rust-embedded `#[spec(...)]` vs. external theory specs (`zc10`–`zc15`):** Programmatic inspection of all `19` `zerocopy` specs reveals a sharp expressiveness boundary:
   - **Fits a small TCB-internal Rust DSL (`6/19`, `31.6%`):** `4/19` (`21.1%`: `zc01`, `zc02`, `zc03`, `zc05_layout`) are already generated from Rust attributes, and `2/19` (`10.5%`: `zc06`, `zc08`) express compact slice/scalar MIR contracts (`16–34` surface lines).
   - **Handwritten MIR-harness Lean (`7/19`, `36.8%`):** `zc04`, `zc05_sharded`, `zc16`–`zc19`, and `zc29` use recursive contract-list combinators (`ptrMetaPosts`, `identityPosts`, `maxLenPosts`, `unitBodyPosts`), `BitVec` invariants, or `dite`-guarded `Option Nat` pattern matching (`zc29`).
   - **Theory-heavy dependent Lean (`6/19`, `31.6%`: `zc10`–`zc15`):** Require universal quantification over `MemoryState`/`List AllocByte`/`List UInt8` (`6/6`), `BitVec 64` arithmetic (`zc14`, `zc15`), `Fin` bounded types (`zc13` UTF-8 state machine, `zc15` `Fin 6 × String`), `@Nat.rec` structural recursion (`bitwiseNatRec`/`leadingZerosAux` in `zc14`), and recursive byte-array codecs (`encodeArray`/`decodeArray` in `zc15`).
   - **Architectural takeaway (`derived`):** Compiling Rust-embedded `#[spec(...)]` directly to kernel `Expr` inside the TCB covers at most `31.6%` of real `zerocopy` specs and still cannot cover `zc10`–`zc15` without pulling a dependent-type elaborator back into the TCB. By contrast, zero-Lean-runtime `.canon` review handles **both** generated `#[spec(...)]` specs (where a small generator emits `.lean` → `.ndjson` → `.canon` or `.canon` directly) **and** arbitrary dependent Lean theories (`zc10`–`zc15`) under one uniform `< 5 MiB`, GMP-free verifier.

## Boundaries

- **Indexed inductives (`numIndices > 0`) and custom-proof-bearing `match_*` arms (`unsupported` / fail-closed by design):** `verify_cases_on`, `verify_sparse_cases_on`, and `verify_match_decl` require `numIndices == 0` and pure constructor / `Eq Nat` `dite` dispatch without custom equality/negation proof parameters on match arms. Across all `74` real specs, `0/146` `_sparseCasesOn_*` and `0/134` `match_*` hit these forms; any future spec using them fails closed and prints the auxiliary verbatim rather than folding unsoundly.
- **Unfolded `List` `let`-chunking (`not examined`):** Lean `v4.35.0` elaborates long `List` literals (`> ~10` elements, such as `zc10`'s `175`-element `byteorderMarkerIdentities`) into nested `let y := List.cons ...; ...` bindings. `verified_canonical_printer.py` currently renders these `let` bindings verbatim rather than folding them into `[a, b, ...]`, preserving exact kernel fidelity at a modest line-count cost on list-heavy specs (`zc10`–`zc15`).
- **`Expr.eqv` vs. `Expr.equal` `leanexport` interaction with binder names (`known not to apply` without `Expr.equal`):** Under stock `leanexport 3.1.0` (`Expr.eqv` hash-consing), trivial lambda terms such as `fun (v ν : Nat) => ν` can collide in `visitedExprs` with earlier `Init` lambdas and lose their surface binder names before the printer ever sees them (and `124/575` `Init` declarations drift in binder names relative to `Init-51`). Using `Expr.equal`-patched `leanexport` guarantees `0/575` binder-name drift and exact binder preservation; using alpha-invariant de Bruijn hashing in `Init-51` pinning (`support/zero_lean_verifier_probe.py`) ensures `0/575` pin mismatches even under stock `leanexport`.
- **Rust port of `verified_canonical_printer.py` (`not examined`):** All printer LOC (`936` lines / `841` SLOC) and latency (`10.4–25.4 ms` on `zc10`–`zc15`) measurements are for the standalone Python 3 implementation (`support/verified_canonical_printer.py`); porting the identical state machine into Rust alongside `con-ron` is expected to keep SLOC `<= 1,000` and reduce rendering latency further, but was not implemented in this pass.
- **Reordering declarations inside `Spec.lean` vs. `Proof.lean` (`known behavior`):** Because `verified_canonical_printer.py` sorts emitted declaration blocks lexicographically by constant name, reordering independent definitions in `Spec.lean` also yields a `0`-byte `.canon` diff, whereas renaming any `Spec.*` helper or changing its signature updates `.canon` as expected for a specification change.

## Evidence

- Preserved standalone runnable artifacts in this package (`2026-12-12`, zero external Python dependencies):
  - [`support/verified_canonical_printer.py`](support/verified_canonical_printer.py) — standalone first-match-verified ASCII canonical kernel-`Expr` folding printer (`936` total lines / `841` SLOC / `59,044 B`).
  - [`support/adversarial_suite.py`](support/adversarial_suite.py) — `14`-attack compiled Lean `v4.35.0` rerouted-dispatch & confusable suite verified against both `con-ron --verified` (`rc=0` on all compiled payloads) and `verified_canonical_printer.py` (`14/14` caught, `0` silent lies).
  - [`support/zero_lean_verifier_probe.py`](support/zero_lean_verifier_probe.py) — zero-Lean-runtime / zero-GMP verifier (`con-ron --verified` + alpha-invariant de Bruijn `Init-51` pinning + axiom/anti-vacuity audit + byte-for-byte `.canon` SHA-256 verification).
  - [`support/canon_specimens/`](support/canon_specimens/) — complete, verified pure-ASCII `.canon` golden specimens for all `6` theory-heavy `zerocopy` units (`zc__10_byteorder_endian_wrappers.canon` through `zc__15_generic_wrapper_and_array_markers.canon`, `2,377` total lines).
- Primary upstream subjects examined (`2026-12-12`):
  - `leanprover/lean4@eb6cafb7290e8bd5f2937522d8d804f58f02bafc` (`v4.35.0` `x86_64-unknown-linux-gnu`: `bin/lean`, `lib/lean/libleanshared.so` [`231,113,560 B`, `513` `__gmp*` dynamic symbols via `nm -D`], `bin/leanexport`, `51`-module `Init-51` `.olean`/`.ilean`/`.ir` closure [`255` files, `45,135,701 B` raw / `9,001,457 B` `zstd -19`]).
  - `leanprover/con-ron@cc268a983e189e86385df0c671c4c494a9bf8eb8` (`con-ron --verified`, `4,035,560 B` raw / `1,273,872 B` `zstd -19`, `0` `__gmp*` symbols via `nm -D`).
  - `google/zerocopy@d633d6be90c9699564b24e856b1d51b4bcbe8f47`: all `19` production specs under `zerocopy/proofs/` (`01_usize_pointer_metadata` .. `29_array_metadata_and_trailing_slice_bounds`).
  - `google/anneal@05c55059cca9179c9baf5210f372acf58c834e87`: all `55` compilable fixture/corpus/asset specs.

## Revalidation

Run the preserved standalone probes against any Lean `v4.35.0` toolchain and `con-ron` binary (`< 30 s` total):

```bash
PKG=reports/lean4-v435-verified-matcher-folding-printer-and-zero-lean-runtime-spec-review
TOOLCHAIN=/path/to/lean-v4.35.0
CON_RON=/path/to/con-ron

# 1. Confirm printer stays <= 1,000 LOC and renders a real NDJSON export in pure ASCII
wc -l "${PKG}/support/verified_canonical_printer.py"
python3 -B "${PKG}/support/verified_canonical_printer.py" --stats-json /tmp/spec.ndjson

# 2. Re-run all 14 compiled rerouted-dispatch & confusable attacks (asserts con-ron rc=0 and 14/14 caught)
python3 -B "${PKG}/support/adversarial_suite.py" \
  --toolchain "${TOOLCHAIN}" \
  --con-ron "${CON_RON}"

# 3. Re-run zero-Lean-runtime verification on a real zc10..zc15 NDJSON export + Init-51 pin export
python3 -B "${PKG}/support/zero_lean_verifier_probe.py" \
  --ndjson /tmp/zc__14_known_layout_and_dst_layout.ndjson \
  --canon "${PKG}/support/canon_specimens/zc__14_known_layout_and_dst_layout.canon" \
  --con-ron "${CON_RON}" \
  --init-ndjson /tmp/init51_equal.ndjson
```

To revalidate on a newer Lean 4 minor release, re-export `Init-51` and the `74` real specs with the new `leanexport`, re-run commands 2 and 3, and check for any new `failed_aux` entries (indicating changed `_sparseCasesOn_*`/`match_*`/`dite` elaborator shapes) or `op_nonsugar_fallbacks` (indicating renamed `Init` canonical typeclass instances).
