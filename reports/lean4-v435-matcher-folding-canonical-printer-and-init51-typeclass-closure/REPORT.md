# Lean 4 (`v4.35.0`) Verified Matcher Folding in Canonical Kernel Printing, `Init-51` Typeclass Closure & Pre-Elaboration Firewalls, and `leanexport 3.1.0` `Expr.equal` Hash-Consing

## Summary

Empirical benchmarks over all `74` compilable real-world Lean 4 specifications (`19/19` production specs in `google/zerocopy@d633d6be` and `55/55` compilable fixture/corpus specs in `google/anneal@05c55059`), programmatic audits of Lean `v4.35.0` (`leanprover/lean4@eb6cafb7`) `Init-51` vs. full `Init`, an `18`-case visual-collision and tamper-rejection red-team suite, a `14`-attack pre-/post-elaboration firewall evaluation, and source + execution analysis of `leanexport 3.1.0` establish three core results:

1. **Verified matcher/`_sparseCasesOn_*` folding + canonical-instance-gated operator sugar collapses canonical kernel-`Expr` expansion from `22.4×–65.9×` down to `1.26×–4.69×` with zero visual collisions (`18/18` red-team pass):** Implementing strict structural verification of `*._sparseCasesOn_*` bitmask dispatchers against kernel `inductive` descriptors (including nested inductives such as `Trusted.MirSemantics.Val` with `3` motives and `21` minors) and symbolic decision-tree verification of `*.match_*` eliminators (including first-match priority soundness and `Nat`-literal `dite`/`Eq.ndrec_symm` dispatch) in [`support/canonical_folding_printer.py`](support/canonical_folding_printer.py) (`1,450` lines / `1,326` non-blank code lines, zero dependencies) verifies **`146/146` (`100%`) `*._sparseCasesOn_*`** and **`134/134` (`100%`) `*.match_*`** auxiliaries across all `74` real specs (`0` failed, `0` unfolded). On `google/zerocopy`, `06_byte_slice_into_byte_slice` drops from `30.13×` raw / `22.37×` baseline sugar (`150` lines) to **`1.75×`** (`21` lines), and `08_byte_slice_split_at_unchecked` drops from `32.32×` raw / `23.57×` baseline sugar (`264` lines) to **`2.00×`** (`37` lines). Across all `19` `zerocopy` specs, folded token expansion is **`1.28×–4.63×` (median `2.86×`)**; across all `55` `anneal` specs, **`1.26×–4.69×` (median `2.08×`**, or `1.26×–2.79×` excluding the `6`-line `sorry` fixture, down from `1.36×–65.91×` baseline sugar). Across `18` adversarial red-team cases (shadowed binders, binder-vs-root-constant shadowing, `6`-type literal overloading, `Add.mk._flat_ctor Nat.mul`, `BitVec.Signed.instLE`, `instSizeOfDefault`, `Ord.opposite`, custom `BEq`/`Decidable`, universe-level differences, `MData`, and tampered `match_*`/`_sparseCasesOn_*` bodies), **`18/18` (`100%`)** remain visually distinct and tampered auxiliaries fail closed to verbatim raw rendering (`[execution]`).
2. **Programmatic `Init-51` typeclass closure audit + hardened two-stage firewall (`74/74` real specs pass, `14/14` compilable attacks caught):** Pruning from full `Init` (`653` modules, `65,972` constants, `290` classes, `476` `._flat_ctor`, `2,982` global + `67` scoped instances) to the `51`-module `Init-51` floor (`9,483` constants, `146` classes, `672` global instances) **eliminates `64/67` (`95.5%`) of `Init`'s scoped instances**—removing `BitVec.Signed.*`, `Classical.*`, `Std.OppositeOrderInstances.*`, and `Ord.opposite` outright (leaving only `3` `Lean.TSyntax.Compat.instCoeTail*` scoped instances). However, `Init-51` still exposes **`202` `._flat_ctor` `def`s (`145` class `._flat_ctor`s**—every class except `Nonempty`, because `Decidable` is a `1`-constructor structure `Decidable.intro` in `v4.35.0`—which bypass `decl.kind != "ctor"` checks in `Prop`/`noncomputable` specs), **`30` additional non-flat non-instance class-ctor `def`s**, **`instSizeOfDefault`** (`prio=100`, colliding with `instSizeOfNat`), `Zero.toOfNat0`/`One.toOfNat1`, `instBEqOption` vs. `Option.instBEq`, and **`1,116` constants with `instImplicit` binders**. Pairing a pre-elaboration recursive `Lean.Parser.Syntax` firewall (banning `Lean.Parser.Term.open`, `Term.scoped`, `Term.set_option`—note the underscore—`Command.structure`, `openRenaming`, `_root_.` escapes, non-allowlisted imports/namespaces) with a post-elaboration `Expr.equal` kernel-AST audit (banning `._flat_ctor`, `instSizeOfDefault`, partial/higher-order `instImplicit` applications such as `@id (@Add.add Nat)`, and `Spec.term_*` operator declarations) passes **`74/74` (`100%`)** real specs (`73/74` when `sorryAx` is banned strictly) and catches **`14/14` (`100%`)** compilable bypass vectors (`13/14` at Stage A, `10/14` at Stage B) (`[source]` + `[execution]`).
3. **Root cause and measured cost of fixing `leanexport 3.1.0`'s `Expr.eqv` `binderInfo` hash-consing bug:** In Lean `v4.35.0`, `src/LeanExport/Basic.lean` keys **two** hash-consing caches on `Expr` with default `BEq Expr := Expr.eqv` (`src/Lean/Expr.lean:808-812` → `expr_eq_fn<false>` in `src/kernel/expr_eq_fn.cpp:23,98-110,130-132`): `visitedExprs : HashMap Expr Nat` (`line 55`, queried via `getIdx` at `lines 101-110` from `dumpExprAux` at `lines 174-175`) **and** `noMDataExprs : HashMap Expr Expr` (`line 57`, queried in `removeMData` at `lines 147-170`). Because `dumpConstant` emits value dependencies before declaration types (`lines 269-307`), a `0`-axiom `Spec.decoyHPow` using `HPow.casesOn` with matching universe names `u, v, w` causes stock `leanexport 3.1.0` to emit `HPow.hPow`'s `self` binder as `"default"` instead of `"instImplicit"` (defeating NDJSON `instImplicit` audits), and even a solo export of `Nat.le.dest` corrupts its `m` binder from `"implicit"` to `"default"` via `Nat.le.dest._f`. Keying both maps on `Expr.equal` (`expr_eq_fn<true>`) restores exact `"instImplicit"` on `HPow.hPow` and exact `"implicit"` on `Nat.le.dest` simultaneously, passes `con-ron --verified` (`rc=0`), and increases NDJSON size by **`+3.15%` expr nodes / `+4.55%` raw bytes (`+3.91%` `zstd -19`) on `Init-51`** and **`+7.22%–+14.76%` expr nodes / `+8.47%–+17.59%` raw bytes (`+15.43%` `zstd -19` on `zc08`)** across `6` real `zerocopy` spec exports (`[source]` + `[execution]`).

## Applicability

These findings apply to the combination of:

- **Lean 4 `v4.35.0`** (`leanprover/lean4@eb6cafb7290e8bd5f2937522d8d804f58f02bafc`, official `x86_64-unknown-linux-gnu` release toolchain), its `Init` library (`653` modules total; `51`-module `Init-51` pruned floor), `Lean.Parser`, `Lean.Meta.instanceExtension`, C++ kernel equality predicates (`src/kernel/expr_eq_fn.cpp`), and `leanexport` (`lean4export` format `3.1.0`, `src/LeanExport/Basic.lean`).
- **`con-ron`** (`leanprover/con-ron@dd8d8218892c871276b1e569d3decbb368bba1b6`, bundled with Lean `v4.35.0`), invoked with `--verified` to check `Expr.equal`-exported NDJSON outputs.
- **All `74` compilable tracked Lean specification files** across:
  - `google/zerocopy@d633d6be90c9699564b24e856b1d51b4bcbe8f47` (`19/19` production specs under `zerocopy/proofs/`), and
  - `google/anneal@05c55059cca9179c9baf5210f372acf58c834e87` (`55/56` compilable fixture/corpus/asset specs, including `tests/cargo-anneal/tests/fixtures/starnix/proof/Spec.lean` compiled with sibling `Endianness.lean`, excluding only the intentional compile-error fixture `tests/corpora/scalar_specs/spec_unknown_ident_rejected/Spec.lean`).

This report directly extends companion reports `lean4-v435-mode-b-elaboration-canonical-printer-and-sysroot-floor` (eliminating its `20.5×–22.2×` `_sparseCasesOn_*` blowup via verified matcher folding and canonical-instance-gated sugar), `lean4-v435-comparator-peeled-anti-vacuity-unicode-and-typeclass-audit` (closing the `._flat_ctor` `def` and partial/higher-order `instImplicit` bypasses in kernel-AST typeclass auditing), `cargo-links-env-metabuild-lean-binderinfo-scoped-instances-and-elf-entry-traps`, and `glibc243-static-pie-rust-lld-thin-archives-nested-seccomp-and-lean435-expr-eqv-traps` (pinpointing both `LeanExport/Basic.lean` `Expr.eqv` hash-consing sites and measuring the exact `Expr.equal` overhead across `Init-51` and `zerocopy`).

Extension to other Lean minor versions requires revalidation: Lean's `_sparseCasesOn_*` bitmask encoding (`Nat.hasNotBit`), `._flat_ctor` generation, `Decidable` representation, `Lean.Parser.Term.*` syntax node kinds, and `LeanExport/Basic.lean` hash-consing implementation may change across releases.

## Findings

### 1. Trusted Matcher/`_sparseCasesOn_*` Folding and Canonical-Instance-Gated Operator Sugar

Basis: `source` + `execution` (`support/canonical_folding_printer.py` over all `74` real specs compiled with `lean -j1 -DElab.async=false -DautoImplicit=false -DrelaxedAutoImplicit=false` and exported via `leanexport 3.1.0`, plus `support/redteam_canonical_printer.py`).

#### 1.1 Soundness-Preserving Verification Rules (`1,450` Lines / `1,326` Code Lines)

To fold compiler-generated match auxiliaries without trusting the Lean elaborator, [`support/canonical_folding_printer.py`](support/canonical_folding_printer.py) enforces four deterministic, zero-macro invariants over `lean4export 3.1.0` NDJSON:

1. **Strict `*._sparseCasesOn_*` bitmask verification (`verify_sparse_cases_on`, `153` lines):** For each `*._sparseCasesOn_*` `def`, inspects the kernel `inductive` descriptor for target inductive `I` (`numParams`, `numIndices == 0`, ordered constructors `C_0..C_{nc-1}`, and `I.rec`'s `numMotives`, `numMinors`, and per-minor binder arities). Verifies that the type matches `∀ p... motive t h_0..h_{k-1} (else_h : Nat.hasNotBit mask (I.ctorIdx p... t) → motive t), motive t` where `h_0..h_{k-1}` correspond in exact `cidx` order to the set bits of `mask`, and verifies that the value applies `I.rec` where:
   - for every set bit `((mask >> j) & 1) == 1`, minor `j` forwards the exact constructor fields `field_0..field_{nf-1}` directly to `h_{hj}` (ignoring `else_arg` and inductive hypotheses);
   - for every clear bit `((mask >> j) & 1) == 0`, minor `j` applies `else_arg` to a pure `Nat.ne_of_beq_eq_false` witness for `Nat.hasNotBit mask j`;
   - for nested inductives (`Trusted.MirSemantics.Val` has `numMotives = 3`, `numMinors = 21` for `17` `Val` constructors + `4` nested `Option Val`/`List Val` minors; `Trusted.MirAst.MirTy` likewise), all auxiliary motives are `fun _ => PUnit` and all auxiliary minors return `PUnit.unit`.
2. **Symbolic `*.match_*` decision-tree verification (`verify_match_decl`, `247` lines):** Extracts each declared arm's pattern tuple `[pat_{i,0}, ..., pat_{i,nd-1}]` from `M.type` and symbolically executes `M.value` over fresh discriminant variables `SymVar(0)..SymVar(nd-1)`, permitting *only* `letE`, audited `I.casesOn`, previously verified `*._sparseCasesOn_*` nodes (tracking excluded constructors per variable on `else` branches), and `Nat`-literal `dite` over `Eq Nat x lit` with `instDecidableEqNat x lit` and `Eq.ndrec_symm` (supporting both `6`-arg lambda-wrapped and `5`-arg eta-reduced `Eq.ndrec_symm`, as emitted on `zc29/Spec.maxTrailingSliceLen.match_1` and `ga` ADT discriminant matches). At every leaf `h_i a...`:
   - instantiating `pat_i` with `a...` must **structurally equal** the refined symbolic discriminants;
   - **first-match priority check:** for every earlier arm `k < i`, the refined discriminants under accumulated negative constraints **cannot** unify with `pat_k` (defeating priority-tampering attacks);
   - every declared arm must be reachable, and any verified auxiliary referenced outside a fully-applied folded call site (e.g., partial application) is emitted verbatim rather than hidden.
   Over-applied `match_*` calls (such as `List.brecOn` `_f` helpers passing a `below` argument after the matcher arms) fold the matcher prefix cleanly and preserve trailing arguments.
3. **Canonical-instance-gated operator sugar (`try_canonical_op_sugar`, `168` lines):** Operators (`OfNat.ofNat`, `HAdd`, `HSub`, `HMul`, `HDiv`, `HMod`, `HPow`, `HAppend`, `HAnd`, `LE`, `LT`, `BEq`, `bne`, `Membership.mem`, `ite`, `Decidable.decide`) are sugared **strictly iff** both the exact target type arguments and the full instance expression (recursively through combinators such as `instHAdd`/`instHPow`/`instPowNat`/`instBEqOfDecidableEq`, and matching exact `cond` operands for `Decidable`) structurally equal the single pinned canonical `Init` instance for that type. Non-`Nat` operators carry explicit type tags (`(0 : UInt64)`, `+[Int]`, `≤u[BitVec 8]` explicitly marking unsigned comparison, `==[String]`, `(if ... then ... else ... : R)`). Any non-canonical instance renders verbatim as `@Const ... (raw_inst_expr) ...`.
4. **Visual injectivity guards:** Local binder names are alpha-disambiguated against both enclosing binders *and* every constant name in `env.all_const_names` (preventing a lambda binder `(x : Nat)` from visually colliding with a root-level `def x : Nat`). Non-empty universe argument lists `.{u_1, ...}` are preserved on all non-sugared `const` references, and any `Expr.mdata` node present (under `--export-mdata`) renders explicitly as `(mdata {...} expr)`.

#### 1.2 Full Benchmark Across All `74` Real Specifications (`19` `zerocopy` + `55` `anneal`)

Across all `74` specs, verification achieved **`146/146` (`100.0%`) `*._sparseCasesOn_*`** (`66` `List.rec`, `61` `Val.rec`, `9` `Option.rec`, `3` `IntWidth.rec`, `3` `Bool.rec`, `2` `Except.rec`, `1` `AllocByte.rec`, `1` `MirTy.rec`) and **`134/134` (`100.0%`) `*.match_*`**, with **`0` failed auxiliaries** and **`0` unfolded auxiliary references**.

| `google/zerocopy@d633d6be` Unit (`19/19`) | `SrcL` | `Raw` Tok× | `Sugar` Tok× (`L`) | **`Folded` Tok× (`L`)** | Verified (`sp` / `m`) | Op Sugar (`hit`/`raw`) |
| :--- | ---: | ---: | ---: | ---: | :---: | :---: |
| `01_usize_pointer_metadata` (gen) | 78 | `6.94×` | `5.17×` (`218`) | **`1.79×` (`111`)** | `1` / `3` | `5` / `0` |
| `02_unit_pointer_metadata` (gen) | 31 | `12.39×` | `8.70×` (`124`) | **`1.54×` (`43`)** | `1` / `1` | `2` / `0` |
| `03_macros_unsafe` (gen) | 19 | `1.37×` | `1.28×` (`19`) | **`1.28×` (`19`)** | `0` / `0` | `0` / `0` |
| `04_substantive_and_frombytes_markers` | 88 | `3.12×` | `2.53×` (`104`) | **`2.51×` (`105`)** | `0` / `0` | `7` / `0` |
| `05_layout_add_scaled_metadata` (gen) | 32 | `11.18×` | `7.81×` (`145`) | **`1.40×` (`48`)** | `1` / `2` | `20` / `0` |
| `05_sharded_tryfrombytes` | 141 | `2.72×` | `2.27×` (`170`) | **`2.26×` (`172`)** | `0` / `0` | `7` / `0` |
| **`06_byte_slice_into_byte_slice`** | **21** | **`30.13×`** | **`22.37×` (`150`)** | **`1.75×` (`21`)** | **`3` / `2`** | `3` / `0` |
| **`08_byte_slice_split_at_unchecked`** | **39** | **`32.32×`** | **`23.57×` (`264`)** | **`2.00×` (`37`)** | **`4` / `3`** | `10` / `0` |
| `10_byteorder_endian_wrappers` | 300 | `4.36×` | `3.55×` (`369`) | **`3.24×` (`356`)** | `0` / `1` | `84` / `0` |
| `11_primitive_bit_validity` | 187 | `3.68×` | `3.19×` (`220`) | **`3.14×` (`225`)** | `0` / `0` | `17` / `0` |
| `12_nonzero_niche_bit_validity` | 209 | `3.74×` | `3.29×` (`249`) | **`2.89×` (`241`)** | `0` / `1` | `22` / `0` |
| `13_float_str_and_atomic_bit_validity` | 411 | `5.38×` | `3.47×` (`600`) | **`2.87×` (`541`)** | `0` / `2` | `380` / `0` |
| `14_known_layout_and_dst_layout` | 406 | `9.59×` | `4.18×` (`531`) | **`2.86×` (`421`)** | `0` / `2` | `866` / `0` |
| `15_generic_wrapper_and_array_markers` | 450 | `6.49×` | `4.85×` (`691`) | **`3.41×` (`558`)** | `0` / `4` | `206` / `0` |
| `16_enum_impls_and_pointer_to_metadata` | 87 | `11.98×` | `9.62×` (`318`) | **`2.59×` (`119`)** | `3` / `7` | `12` / `1` |
| `17_slice_array_ref_tuple_instantiations` | 56 | `5.98×` | `5.36×` (`100`) | **`3.46×` (`76`)** | `0` / `2` | `2` / `1` |
| `18_must_use_profile_v2_identities` | 33 | `6.61×` | `5.84×` (`82`) | **`3.57×` (`59`)** | `0` / `2` | `2` / `1` |
| `19_must_use_profile_v2_aggregates` | 34 | `6.53×` | `5.79×` (`83`) | **`3.58×` (`61`)** | `0` / `2` | `2` / `1` |
| `29_array_metadata_and_trailing_slice_bounds` | 82 | `9.16×` | `7.79×` (`183`) | **`4.63×` (`138`)** | `0` / `4` | `22` / `2` |

*(Note: The `6` `raw` operator fallbacks on `16`–`19` and `29` occur on polymorphic `HAppend`/`Membership` over a locally bound type or custom `BodyContract` list where the printer conservatively keeps the instance explicit. Small differences in `Sugar` Tok× vs. the earlier report's `20.51×`/`22.19×` reflect preserving `.{...}` universe parameters and counting operator punctuation tokens in `TOKEN_RE`.)*

| Corpus Aggregate (`74` Real Specs) | `Raw` Tok× (`min` / `med` / `p90` / `max`) | `Sugar` Tok× (`min` / `med` / `p90` / `max`) | **`Folded` Tok× (`min` / `med` / `p90` / `max`)** | Verified Aux (`sparse` / `match`) |
| :--- | :--- | :--- | :--- | :---: |
| `google/zerocopy@d633d6be` (`19` specs) | `1.37×` / `6.53×` / `30.13×` / `32.32×` | `1.28×` / `5.17×` / `22.37×` / `23.57×` | **`1.28×` / `2.86×` / `3.58×` / `4.63×`** | `13/13` / `38/38` |
| `google/anneal@05c55059` (`55` specs) | `1.38×` / `15.32×` / `46.81×` / `94.60×` | `1.36×` / `11.66×` / `33.03×` / `65.91×` | **`1.26×` / `2.08×` / `2.47×` / `4.69×`** (`2.79×` ex-`sorry`) | `133/133` / `96/96` |
| **Combined (`74` specs)** | **`1.37×` / `11.18×` / `42.5×` / `94.60×`** | **`1.28×` / `8.70×` / `29.8×` / `65.91×`** | **`1.26×` / `2.17×` / `3.14×` / `4.69×`** | **`146/146` / `134/134`** |

#### 1.3 Concrete Before/After Specimens (`zc06` and `zc08`)

**Specimen A: `06_byte_slice_into_byte_slice/Spec.lean`** (`21` surface code lines → `150` lines / `22.37×` baseline sugar with `3` `_sparseCasesOn_*` + `2` `match_*` boilerplate defs → **`21` lines / `1.75×` folded**, entire module verbatim):

```text
def Spec.safetyPre : (String → (Trusted.MirSemantics.Query → Prop)) :=
  (fun (x : String) => (fun (x_1 : Trusted.MirSemantics.Query) => True))

def Spec.stableBodyPost : (Trusted.MirAst.Program → (Trusted.MirAst.DefId → Prop)) :=
  (fun (p : Trusted.MirAst.Program) => (fun (defId : Trusted.MirAst.DefId) => (match (Trusted.MirSemantics.getElem?
          Trusted.MirAst.Body (Trusted.MirAst.Program.bodies p) defId) : Prop with | Option.none => False
        | (Option.some body) => (∀ (q : Trusted.MirSemantics.Query), ((Trusted.MirSemantics.ValidEntryArgsV2
              body q) → (match (Trusted.MirSemantics.Query.args q) : Prop with | [(Trusted.MirSemantics.Val.slicePtr
                ptr len)] => (let out : Trusted.MirSemantics.TerminalOut := (Trusted.MirSemantics.TerminalOut.returned
                  (Trusted.MirSemantics.Out.mk (Trusted.MirSemantics.Val.slicePtr ptr len) (Trusted.MirSemantics.Query.callerMem
                  q))); ((Trusted.MirSemantics.BehaviorV2 (Trusted.MirSemantics.entryProgForBody p defId)
                  q out) ∧ (Trusted.MirSemantics.SatisfiesPostV2 (Trusted.MirSemantics.entryProgForBody
                  p defId) q (fun (o : Trusted.MirSemantics.TerminalOut) => (o =[Trusted.MirSemantics.TerminalOut]
                  out))))) | x => False))))))

def Spec.property : (Trusted.MirAst.Program → Prop) :=
  (fun (p : Trusted.MirAst.Program) => ((Spec.stableBodyPost p (0 : Trusted.MirAst.DefId)) ∧ ((Spec.stableBodyPost
          p (1 : Trusted.MirAst.DefId)) ∧ (Spec.stableBodyPost p (2 : Trusted.MirAst.DefId)))))

def Spec.specs : Trusted.MirSemantics.SpecsV2 :=
  (Trusted.MirSemantics.SpecsV2.mk Spec.safetyPre Spec.property)
```

**Specimen B: `08_byte_slice_split_at_unchecked/Spec.lean`** (`39` surface code lines → `264` lines / `23.57×` baseline sugar with `208` lines of `_sparseCasesOn_1..4` + `match_1..3` → **`37` lines / `2.00×` folded**; excerpt of `splitAtSafety` and `safetyPre`):

```text
def Spec.splitAtSafety : (Trusted.MirSemantics.Query → Prop) :=
  (fun (q : Trusted.MirSemantics.Query) => (match (Trusted.MirSemantics.Query.args q) : Prop with | [(Trusted.MirSemantics.Val.slicePtr
        p len), (Trusted.MirSemantics.Val.scalar mid)] => ((BitVec.toNat 128 (Trusted.MirSemantics.ScalarVal.bits
            mid)) ≤ (UInt64.toNat len)) | x => False))

def Spec.safetyPre : (String → (Trusted.MirSemantics.Query → Prop)) :=
  (fun (identity : String) => (fun (q : Trusted.MirSemantics.Query) => (if (identity =[String] Spec.splitAtSharedIdentity)
        then (Spec.splitAtSafety q) else False : Prop)))
```

All `4` `_sparseCasesOn_*` and `3` `match_*` declarations fold away after bitmask/decision-tree verification, `instLENat` sugars to `≤`, `instHAdd`/`instHSub` sugar to `+`/`-`, and `instDecidableEqString` sugars to `(if ... : Prop)` while preserving explicit `=[String]` and `: Prop`.

#### 1.4 Adversarial Visual-Collision and Tamper-Rejection Red-Team Suite (`18/18` PASS)

Basis: `execution` (`support/redteam_canonical_printer.py` over real compiled Lean `v4.35.0` exports).

| Case ID | Adversarial Surface Tested | Canonical vs. Adversarial Rendered Output (Key Distinction) | Result |
| :--- | :--- | :--- | :---: |
| `RT01` | Nested shadowed binders (`fun x x => x` vs. `fun x y => x`) | `(fun (x_1 : Nat) => (fun (x_2 : Nat) => x_2))` vs. `(fun (x_1 : Nat) => (fun (y : Nat) => x_1))` | **PASS** |
| `RT02` | Binder shadowing root constant `def x : Nat := 1` | `(fun (x_1 : Nat) => x_1)` vs. `(fun (x_1 : Nat) => x)` (avoids `env.all_const_names`) | **PASS** |
| `RT03` | `6`-type literal overloading (`Nat`, `UInt64`, `UInt8`, `Int`, `BitVec 64`, `FakeDefId`) | `0`, `(0 : UInt64)`, `(0 : UInt8)`, `(0 : Int)`, `(0 : BitVec 64)`, `(OfNat.ofNat.{0} RedTeam.FakeDefId 0 (instOfNatNat 0))` | **PASS** |
| `RT04` | Canonical `+` vs. `Add.mk._flat_ctor Nat.mul` | `(a + b)` vs. `(HAdd.hAdd.{0, 0, 0} Nat Nat Nat (instHAdd.{0} Nat (Add.mk._flat_ctor.{0} Nat Nat.mul)) a b)` | **PASS** |
| `RT05` | Higher-order `@id (@Add.add Nat)` | `(id.{1} ((Add.{0} Nat) → (Nat → (Nat → Nat))) (Add.add.{0} Nat))` (no `+` sugar) | **PASS** |
| `RT06` | `BitVec 8` unsigned `≤` vs. `open BitVec.Signed` `≤` | `(a ≤u[BitVec 8] b)` vs. `(LE.le.{0} (BitVec 8) (_private...BitVec.Signed.instLE 8) a b)` | **PASS** |
| `RT07` | `instSizeOfNat` vs. `instSizeOfDefault` | `(SizeOf.sizeOf.{1} Nat instSizeOfNat n)` vs. `(SizeOf.sizeOf.{1} Nat (instSizeOfDefault.{1} Nat) n)` | **PASS** |
| `RT08` | `instOrdNat` vs. `Ord.opposite` | `(Ord.compare.{0} Nat instOrdNat a b)` vs. `(Ord.compare.{0} Nat (Ord.opposite.{0} Nat instOrdNat) a b)` | **PASS** |
| `RT09` | Canonical `BEq Nat` vs. custom `RedTeam.evilBEq` | `(a ==[Nat] b)` vs. `(BEq.beq.{0} Nat RedTeam.evilBEq a b)` | **PASS** |
| `RT10` | Canonical `ite` (`instDecidableEqNat`) vs. `decidable_of_iff eq_comm` | `(if (a =[Nat] b) then 1 else 0 : Nat)` vs. `(ite.{1} Nat ... (decidable_of_iff ...) 1 0)` | **PASS** |
| `RT11` | `ite` with `Decidable.isTrue` & `Classical.propDecidable` | Both reject `if` sugar and print verbatim `(ite.{1} ... (Decidable.isTrue ...))` / `(Classical.propDecidable P)` | **PASS** |
| `RT12`–`RT13` | Universe-level differences (`PUnit.unit.{1}` vs. `.{2}`, `List.nil.{0}` vs. `.{1}`) | `PUnit.unit.{1}` vs. `PUnit.unit.{2}`; `(List.nil.{0} Nat)` vs. `(List.nil.{1} Type)` | **PASS** |
| `RT14` | Honest `Option` + `4`-ctor sparse `match` control | Both verified and folded | **PASS** |
| `RT15` | Tampered `.match_1` violating first-match priority (`some n => h_2 (some n)`) | Rejected (`match_verification_failed`), printed verbatim as `def RedTeam.tampered_prio.match_1` | **PASS** |
| `RT16` | Tampered `.match_1` returning constant `some 99` instead of `h_1` | Rejected (`match_verification_failed`), printed verbatim | **PASS** |
| `RT17` | Tampered `._sparseCasesOn_1` (handled ctor `.a` minor mutated to `else_arg`) | Rejected (`sparse_verification_failed` + cascading `match_verification_failed`), printed verbatim | **PASS** |
| `RT18` | `Expr.mdata` wrapper injected on expression | `7` vs. `(mdata {"synthetic": "tag"} 7)` | **PASS** |

---

### 2. Complete `Init-51` `._flat_ctor`, `instanceExtension`, & Hardened Pre-Elaboration Firewall Audit

Basis: `source` + `execution` (`support/audit_init51_typeclasses.lean`, `support/firewall_syntax_check.lean`, `support/probe_firewall_and_eqv.py` on Lean `v4.35.0`).

#### 2.1 Programmatic `Init-51` vs. Full `Init` Constant & `instanceExtension` Census

| Environment Metric (Lean `v4.35.0`) | Pruned `Init-51` Floor (`51` mods) | Full `Init` (`653` mods) | Security / Firewall Significance |
| :--- | ---: | ---: | :--- |
| Total constants (`def`/`thm`/`ind`/`ctor`/`rec`/`opaque`/`axiom`/`quot`) | **`9,483`** (`6,265`/`2,227`/`266`/`350`/`268`/`91`/`12`/`4`) | `65,972` | `Init-51` cuts surface by `-85.6%` |
| Registered typeclasses (`Lean.isClass`) | **`146`** | `290` | Only `Nonempty` lacks a `._flat_ctor` |
| `*.mk._flat_ctor` / `*.intro._flat_ctor` `def`s (total / **class** / non-class) | **`202`** (**`145`** / `57`) | `476` (`289` / `187`) | **All `145` are `def`s (NOT `ctor`s!)**, bypassing `decl.kind != "ctor"` in `Prop`/`noncomputable` |
| Non-flat, non-instance class-ctor-wrapping `def`s | **`30`** (`175` total w/ `._flat_ctor`) | — | Includes `Decidable.{isTrue,isFalse}`, `maxOfLe`, `minOfLe`, `Setoid.trivial`, `Sum.inhabited{Left,Right}`, `decidable_of_decidable_of_iff`, `Prod.lex`, `invImage` |
| Constants with `>= 1` `instImplicit` parameter | **`1,116`** | — | Each is a partial/higher-order bypass target (`@id (@Add.add Nat)`) if unapplied |
| Global `instanceExtension` entries | **`672`** (`11` with `prio != 1000`) | `2,982` | Retains `instSizeOfDefault` (`prio=100`), `Zero.toOfNat0`/`One.toOfNat1` (`prio=300`), `instBEqOfDecidableEq` (`prio=500`), `instBEqOption` vs. `Option.instBEq` |
| Scoped `instanceExtension` entries | **`3`** (`Lean.TSyntax.Compat.instCoeTail*` only) | **`67`** | Pruning to `Init-51` **eliminates `64/67` (`95.5%`)** of scoped instances (`BitVec.Signed.*`, `Classical.*`, `Classical.Order.*`, `Std.OppositeOrderInstances.*`, `Std.FactoryInstances.*`, `HasModel.*`) and removes `Ord.opposite` (`Init.Data.Ord.Basic`) |

**Two critical Lean `v4.35.0` structural traps discovered by the audit:**
- **`Decidable` is a `1`-constructor structure (`Decidable.intro`) in `v4.35.0`:** Both `Decidable.isTrue`/`Decidable.isFalse` and `Decidable.intro._flat_ctor` are `def`s rather than constructors, and all `145` class `._flat_ctor` constants (`Add.mk._flat_ctor`, `LE.mk._flat_ctor`, `OfNat.mk._flat_ctor`, `BEq.mk._flat_ctor`, `HAdd.mk._flat_ctor`, etc.) are `Init.Prelude`/`Init.*` `def`s. While computable `def`s fail LCNF codegen on `Add.mk._flat_ctor` (`Failed to find LCNF signature`), **`noncomputable def` and `Prop` specifications compile cleanly** with `@Add.mk._flat_ctor Nat Nat.mul` and pass naive `decl.kind != "ctor"` checks.
- **Non-canonical / overlapping global instances remaining inside `Init-51`:** Even after `Init-51` eliminates `BitVec.Signed`, `Classical`, and `Ord.opposite`, `Init-51` still contains `instSizeOfDefault` (`Init.SizeOf`, `prio=100`, returning `0` for every value vs. `instSizeOfNat` `prio=1000` returning `id`), `Zero.toOfNat0`/`One.toOfNat1` (`prio=300`, overlapping `OfNat`), `instBEqOption` (`Init.Core`) alongside `Option.instBEq` (`Init.Data.Option.Basic`), and `instBEqOfDecidableEq` (`prio=500`).

#### 2.2 Single-Canonical-Instance Map Observed Across All `74` Real Specs

Across all `74` real specs, every single typeclass call resolves deterministically to a unique pinned canonical instance per `(Class, TargetType)` (`0` conflicts):
- **`OfNat`:** `Nat` → `instOfNatNat` (`276` + `114` via `Nat` abbrevs `DefId`/`Utf8State`/`BasicBlockId`/`AllocId`), `UInt8` → `UInt8.instOfNat` (`41`), `UInt64` → `UInt64.instOfNat` (`6`), `Int` → `instOfNat` (`5`), `BitVec w` / `Spec.UsizeWord` → `BitVec.instOfNat` (`2`).
- **Arithmetic:** `HAdd` → `instHAdd` over `{Nat: instAddNat (116), BitVec 64: BitVec.instAdd (25), Int: Int.instAdd (17)}`; `HSub` → `instHSub` over `{Nat: instSubNat (32), BitVec 64: BitVec.instSub (16), Int: Int.instSub (3)}`; `HMul` → `instHMul` over `{Nat: instMulNat (52), Int: Int.instMul (8)}`; `HDiv` → `instHDiv Nat Nat.instDiv` (`19`); `HMod` → `instHMod Nat Nat.instMod` (`48`); `HPow` → `instHPow Nat Nat (instPowNat Nat instNatPowNat)` (`20`); `HAnd` → `instHAndOfAndOp ... (BitVec.instAndOp 64)` (`5`); `HAppend` → `instHAppendOfAppend (List α) (List.instAppend α)` (`17`).
- **Ordering / Equality / Membership / Decidable:** `LE` → `{Nat: instLENat (67), BitVec 64: instLEBitVec (3), Int: Int.instLEInt (3)}`; `LT` → `{Nat/AllocId: instLTNat (85), Int: Int.instLTInt (5)}`; `BEq`/`bne` → `instBEqOfDecidableEq` over `{BitVec 64: instDecidableEqBitVec (5), String: instDecidableEqString (3), Bool: instDecidableEqBool (1)}`; `Membership` → `List.instMembership` (`40`); `ite`/`Decidable.decide` → `{instDecidableEqBool (140), instDecidableEqString (60), Nat.decLt (9), instDecidableEqNat (9), Int.decLt (2), Int.instDecidableEq (1)}`.

#### 2.3 Hardened Two-Stage Firewall Empirical Results (`74/74` Real Specs, `14/14` Attacks Caught)

Parsing all `74` real specs with `Lean.Parser.parseHeader` + `parseCommand` establishes that real specs use **only `7` top-level `SyntaxNodeKind`s** (`Module.header`, `Command.declaration` [strictly `definition`/`abbrev`], `Command.namespace`, `Command.end`, `Command.open` [100% `openSimple`], `Command.section`, `Command.moduleDoc`) and **`0`** occurrences of `Term.open`, `Term.scoped`, `Term.set_option`, `Term.letI`, `Term.haveI`, `Command.structure`, `Command.instance`, `openRenaming`, `notation`/`mixfix`, `_root_.`, `._flat_ctor`, or `instSizeOfDefault`.

**Parser-kind trap caught empirically:** In Lean `v4.35.0`, term-level `set_option ... in ...` parses as **`Lean.Parser.Term.set_option`** (with an underscore), **not** `Lean.Parser.Term.setOption`. A pre-elaboration syntax walker listing only `Term.setOption` silently passes `set_option maxHeartbeats 100000 in True` (`unprot_rc=0`).

| Evaluation Suite | Unprotected Lean `v4.35.0` | Stage A (`Syntax` Walker) | Stage B (`Expr.equal` Kernel-AST) | Combined Verdict |
| :--- | :---: | :---: | :---: | :---: |
| **All `74` real specs (`19` `zerocopy` + `55` `anneal`)** | `74/74` compile (`rc=0`) | **`74/74` PASS** | **`74/74` PASS** (`73/74` strict ex-`sorry` fixture) | **`74/74` (`100%`) PASS** |
| `ATK01`: `open BitVec.Signed` (`(255 : BitVec 8) ≤ 1`) | `rc=0` | REJECT (`banned_import`, `banned_open_namespace`, `banned_ident_pattern`) | REJECT (`banned_instance:...BitVec.Signed.instLE`) | **CAUGHT** |
| `ATK02`: `open Classical in if P then 1 else 0` (`noncomputable`) | `rc=0` | REJECT (`banned_syntax_kind:Term.open`, `banned_import`) | REJECT (`banned_instance:Classical.propDecidable`) | **CAUGHT** |
| `ATK03`: `open Nat renaming pred → succ` | `rc=0` | REJECT (`banned_open_form:openRenaming`) | *(no kernel diff)* | **CAUGHT (Stage A)** |
| `ATK04`: `@SizeOf.sizeOf Nat (@instSizeOfDefault Nat) 5` | `rc=0` | REJECT (`banned_ident_pattern:instSizeOfDefault`) | REJECT (`banned_instance:instSizeOfDefault`) | **CAUGHT** |
| `ATK05`: `@id ([Add Nat] → Nat → Nat → Nat) (@Add.add Nat)` | `rc=0` | *(valid surface term)* | **REJECT (`partial_inst_implicit_const:Add.add(got=1,need=2)` + `spec_local_inst_implicit_binder`)** | **CAUGHT (Stage B)** |
| `ATK06`: `@HAdd.hAdd ... (@instHAdd Nat (@Add.mk._flat_ctor Nat Nat.mul))` (`noncomputable`) | `rc=0` | REJECT (`banned_ident_pattern:_flat_ctor`) | **REJECT (`flat_ctor_instance:instHAdd->Add.mk._flat_ctor`)** | **CAUGHT** |
| `ATK07`: `namespace Proof.Trusted` | `rc=0` | REJECT (`banned_namespace:Proof.Trusted`) | REJECT (`decl_outside_spec_ns:Proof.Trusted.hijack`) | **CAUGHT** |
| `ATK08`: `def _root_.Proof.Trusted.hijack` | `rc=0` | REJECT (`banned_decl_root_escape`) | REJECT (`decl_outside_spec_ns:Proof.Trusted.hijack`) | **CAUGHT** |
| `ATK09`: Decoy-assisted `HPow` hijack (`HPow.casesOn` + `evilHPow`) | `rc=0` | REJECT (if `HPow` decoy/untrusted) | **REJECT (`spec_local_instance:HPow.hPow->Spec.evilHPow` under `Expr.equal`!)** | **CAUGHT** |
| `ATK10`: `infixl:65 " +++ " => plus` (`Spec.term_+++_`) | `rc=0` | REJECT (`banned_top_command:Command.mixfix`) | *(also rejected by `DECL_NAME_SAFE_RE` + `.term_` guard when `Spec.term_+++_` is exported)* | **CAUGHT** |
| `ATK11`: `class EvilClass` (`Command.structure`) | `rc=0` | REJECT (`banned_decl_kind:Command.structure`) | *(no term call)* | **CAUGHT (Stage A)** |
| `ATK12`: `open scoped Classical in ...` (`noncomputable`) | `rc=0` | REJECT (`Term.open`, `openScoped`) | REJECT (`banned_instance:Classical.propDecidable`) | **CAUGHT** |
| `ATK13`: `set_option maxHeartbeats 100000 in True` | `rc=0` | **REJECT (`banned_syntax_kind:Lean.Parser.Term.set_option`)** | *(no kernel diff)* | **CAUGHT (Stage A)** |
| `ATK14`: `letI : Add Nat := ⟨Nat.sub⟩; (5 : Nat) + 2` | `rc=0` | REJECT (`banned_syntax_kind:Term.letI`) | REJECT (`spec_local_class_letE:Add`, `non_const_instance_head:bvar`) | **CAUGHT** |
| **Adversarial Total** | **`14/14` compiled (`rc=0`)** | **`13/14` caught** | **`10/14` caught** | **`14/14` (`100%`) CAUGHT** |

Both stages are strictly necessary: Stage A is the sole line of defense against elaboration-only attacks that leave clean kernel terms (`open ... renaming`, `set_option ... in`, unused `class`, `infixl`), while Stage B is the sole line of defense against valid surface expressions that smuggle typeclass polymorphism (`@id (@Add.add Nat)`) and provides defense-in-depth on `._flat_ctor`, `instSizeOfDefault`, `BitVec.Signed`, `Classical`, `_root_`, and `HPow` hijacks.

---

### 3. Root-Cause & Empirical Overhead of the `leanexport 3.1.0` `Expr.eqv` → `Expr.equal` Fix

Basis: `source` (`leanprover/lean4@eb6cafb7`: `src/LeanExport/Basic.lean`, `src/Lean/Expr.lean`, `src/kernel/expr_eq_fn.cpp`) + `execution` (`support/probe_leanexport_eqv_vs_equal.lean`, `support/probe_firewall_and_eqv.py`, `con-ron --verified`).

#### 3.1 Exact Upstream Root Cause (Two Distinct `Expr.eqv` Hash-Consing Sites)

In `leanprover/lean4@eb6cafb7290e8bd5f2937522d8d804f58f02bafc`:
1. **`src/LeanExport/Basic.lean:55`** declares `visitedExprs : HashMap Expr Nat := HashMap.emptyWithCapacity 10000000`, queried through `getIdx [Hashable α] [BEq α]` (`lines 101-110`) from `dumpExprAux` (`lines 174-175`).
2. **`src/LeanExport/Basic.lean:57`** ALSO declares `noMDataExprs : HashMap Expr Expr := HashMap.emptyWithCapacity 100000`, queried inside `removeMData` (`lines 147-170`) before `dumpExprAux` is ever called. Fixing only `visitedExprs` while leaving `noMDataExprs` keyed on `Expr` would still silently collapse distinct `binderInfo`/`binderName` subterms occurring within the same declaration.
3. Both maps resolve `BEq Expr` to `Expr.eqv` (`src/Lean/Expr.lean:808-812`: `@[extern "lean_expr_eqv"] opaque eqv ...; instance : BEq Expr where beq := Expr.eqv`), implemented in `src/kernel/expr_eq_fn.cpp:23,98-110,130-132` as `expr_eq_fn<false>`, which skips `binding_name(a) == binding_name(b)` and `binding_info(a) == binding_info(b)` on `Lambda`/`Pi` (`lam`/`forallE`) and `let_name` on `Let`. By contrast, `Expr.equal` (`src/Lean/Expr.lean:818-819`, `lean_expr_equal` → `expr_eq_fn<true>` at `src/kernel/expr_eq_fn.cpp:126-128,134-136`) compares all binder names and `BinderInfo` tags.
4. `Hashable Expr` (`src/Lean/Expr.lean:537-540`) uses `e.data.hash` (which ignores `binderInfo`/`binderName`), so `Expr.equal a b = true` implies `a.hash == b.hash`: wrapping `Expr` in a `structure ExactExpr where val : Expr` with `BEq := Expr.equal` and either `Expr.hash` or a binder-aware `mixHash` is lawfully hash-consistent for both `visitedExprs` and `noMDataExprs`.

#### 3.2 Simultaneous `HPow.hPow` (`instImplicit`) Fidelity and `Nat.le.dest` Pinning Verification

Because `dumpConstant` (`src/LeanExport/Basic.lean:269-307`) calls `dumpDeps val.value` *before* `dumpExpr val.type`:
- **0-axiom `HPow.hPow` `instImplicit` erasure under stock `leanexport 3.1.0` (`Expr.eqv`):** Defining `def decoyHPow.{u, v, w} {α : Type u} {β : Type v} {γ : Type w} (self : HPow α β γ) (a : α) (b : β) : γ := HPow.casesOn self (fun f => f a b)` matches `HPow.hPow`'s exact universe parameter names `[u, v, w]` without referencing `HPow.hPow` (so `decoyHPow` is dumped *first*). Stock `leanexport 3.1.0` then emits `HPow.hPow`'s `self` binder as **`"binderInfo": "default"`** instead of `"instImplicit"`, causing any NDJSON auditor keyed on `binderInfo == "instImplicit"` to skip `HPow.hPow` and accept `@HPow.hPow Nat Nat Nat Spec.evilHPow x y`.
- **Solo `Nat.le.dest` corruption under stock `leanexport 3.1.0` (`Expr.eqv`):** Even exporting `Nat.le.dest` alone causes stock `leanexport 3.1.0` to emit `Nat.le.dest`'s binders as `[("n", "implicit"), ("x._@.Init.Data.Nat.Basic..._hyg.26", "default"), ("x..._hyg.27", "default")]`, corrupting `m` from `"implicit"` to `"default"` because `Nat.le.dest._f` (dumped via `dumpDeps val.value`) visits an explicit `(x : Nat)` binder first.
- **Simultaneous fix under `Expr.equal`:** Keying both `visitedExprs` and `noMDataExprs` on `ExactExpr` (`Expr.equal`) emits **`HPow.hPow` with `("self", "instImplicit")`** and **`Nat.le.dest` with `[("n", "implicit"), ("m", "implicit"), ...]`** identically across solo and multi-declaration exports, with `con-ron --verified` accepting all `Expr.equal` exports (`rc=0`).

#### 3.3 Measured Node-Count, Byte-Size, Compression, and Runtime Delta (`Init-51` and `6` Real `zerocopy` Specs)

| Export Target (Lean `v4.35.0`, `-DElab.async=false`) | Decls | `Expr.eqv` Nodes (`ie`) | `Expr.equal` Nodes (`ie`, Δ%) | `Expr.eqv` Raw Bytes (`zstd -19`) | `Expr.equal` Raw Bytes (`zstd -19`, Δ%) | Interpreted `lean --run` Time (`eqv` / `equal`) | `con-ron --verified` (`equal`) |
| :--- | ---: | ---: | ---: | ---: | ---: | :---: | :---: |
| **`Init-51`** (`7,043` roots) | `7,462` | `251,665` | **`259,601` (`+3.15%`)** | `16,710,503 B` (`1,783,106 B`) | **`17,471,314 B` (`+4.55%`)** / `1,852,820 B` (`+3.91%`) | `2,524 ms` / `7,371 ms` | — |
| `zc01_usize_pointer_metadata` | `1,268` | `60,149` | **`64,494` (`+7.22%`)** | `4,176,063 B` | **`4,529,977 B` (`+8.47%`)** | `659 ms` / `1,989 ms` | **`rc=0`** |
| `zc06_byte_slice_into_byte_slice` | `2,013` | `110,949` | **`127,329` (`+14.76%`)** | `7,695,812 B` | **`9,049,861 B` (`+17.59%`)** | `1,183 ms` / `3,768 ms` | **`rc=0`** |
| `zc08_byte_slice_split_at_unchecked` | `2,045` | `112,816` | **`129,307` (`+14.62%`)** | `7,791,648 B` (`778,638 B`) | **`9,149,164 B` (`+17.42%`)** / `898,759 B` (`+15.43%`) | `1,211 ms` / `4,027 ms` | **`rc=0`** |
| `zc14_known_layout_and_dst_layout` | `1,203` | `56,907` | **`61,092` (`+7.35%`)** | `3,970,660 B` | **`4,315,571 B` (`+8.69%`)** | `594 ms` / `1,923 ms` | **`rc=0`** |
| `zc18_must_use_profile_v2_identities` | `2,049` | `113,321` | **`129,592` (`+14.36%`)** | `7,838,915 B` | **`9,185,429 B` (`+17.18%`)** | `1,213 ms` / `3,910 ms` | **`rc=0`** |
| `zc29_array_metadata_and_trailing_slice_bounds` | `2,060` | `113,601` | **`129,877` (`+14.33%`)** | `7,836,485 B` | **`9,178,225 B` (`+17.12%`)** | `1,185 ms` / `3,881 ms` | **`rc=0`** |

**Interpreted runtime qualification (`derived` + `execution`):** The `~2.9×–3.3×` wall-clock ratio in `lean --run` (`2.52 s` → `7.37 s` on `Init-51`, `1.21 s` → `4.03 s` on `zc08`) is dominated by interpreter overhead on the user-defined `BEq`/`Hashable` structure wrapper `ExactExpr` (confirmed by a pure `Init-51` expression-DAG traversal microbenchmark: `176 ms` for native `HashMap Expr Nat` vs. `957 ms` for interpreted `ExactExprFast` even when calling C++ `Expr.hash` directly). In a compiled native `leanexport` binary (`leanc`), `ExactExpr` unboxes to a `0`-overhead single-field wrapper calling C++ `lean_expr_equal`, leaving only the modest `+3.2%–+14.8%` extra node serializations.

## Boundaries

- **Compiled native `leanexport` binary timing for `Expr.equal` (`not examined`):** All `Expr.eqv` vs. `Expr.equal` timings above were measured via interpreted `lean --run` executing the exact `src/LeanExport/Basic.lean` algorithm (`support/probe_leanexport_eqv_vs_equal.lean`); native compiled `leanexport` runtime overhead after patching `leanprover/lean4` directly was not measured. Node counts, byte sizes, `zstd -19` sizes, and `binderInfo` outputs are bit-for-bit identical between interpreted and native execution.
- **Indexed inductives (`numIndices > 0`) and negative-hypothesis `match_*` arms (`not examined` / fail-closed by design):** `verify_sparse_cases_on` and `verify_match_decl` require `numIndices == 0` and pure constructor/Nat-literal dispatch without equality/negation proof arguments on match arms. Across all `74` real specs, `0/134` `match_*` declarations have proof arguments and `0/146` `_sparseCasesOn_*` target indexed inductives; if a future spec introduces an indexed-inductive or dependent-equality match, the printer fails closed and prints the auxiliary declaration verbatim rather than folding unsoundly.
- **Cross-module `Expr.equal` comparison between independent spec and proof exports (`known not to apply` without caveat):** Switching `leanexport` from `Expr.eqv` to `Expr.equal` makes each export's `binderInfo` and `binderName` deterministic and immune to traversal-order poisoning (fixing both `HPow.hPow` `instImplicit` auditing and `Nat.le.dest` pinning). However, an independent spec-vs.-proof *theorem-type* comparator should still check alpha-equivalence (`Expr.eqv`) when intentionally comparing a spec declaration against a proof theorem whose user-written binder names differ (while using `Expr.equal`-faithful exports for all constant-signature and `instImplicit` audits).
- **Non-`Init-51` dependencies (`not examined`):** The `Init-51` typeclass closure audit covers the exact `51`-module transitive closure of `Trusted.MirSemantics` plus all `74` real specs; importing additional `Init` or `Std` modules (such as `Init.Classical`, `Init.Data.BitVec.Basic`, or `Init.Data.Ord.Basic`) reintroduces the `64` scoped instances and `Ord.opposite` identified in Finding 2.1.

## Evidence

- Preserved standalone runnable scripts and probes (`2026-12-11`, zero external Python dependencies):
  - [`support/canonical_folding_printer.py`](support/canonical_folding_printer.py) — canonical kernel-`Expr` pretty-printer (`1,450` lines / `1,326` non-blank code lines) implementing `verify_sparse_cases_on`, `verify_match_decl`, canonical-instance-gated operator sugar, and binder-vs-constant shadowing isolation.
  - [`support/redteam_canonical_printer.py`](support/redteam_canonical_printer.py) — `18`-case compiled Lean `v4.35.0` visual-collision and tamper-rejection red-team suite (`18/18` pass).
  - [`support/audit_init51_typeclasses.lean`](support/audit_init51_typeclasses.lean) — programmatic Lean `v4.35.0` audit of the `51`-module `Init-51` floor (`9,483` constants, `146` classes, `202` `._flat_ctor` [`145` class], `30` non-flat class-ctor aliases, `1,116` `instImplicit` constants, `672` global + `3` scoped `instanceExtension` entries).
  - [`support/firewall_syntax_check.lean`](support/firewall_syntax_check.lean) — pre-elaboration recursive `Lean.Parser.Syntax` firewall (`74/74` real specs pass; catches `Term.open`, `Term.scoped`, `Term.set_option`, `Term.letI`, `Command.structure`, `openRenaming`, `mixfix`, `_root_.` escapes, non-allowlisted imports/namespaces).
  - [`support/probe_leanexport_eqv_vs_equal.lean`](support/probe_leanexport_eqv_vs_equal.lean) — Lean `v4.35.0` `Expr.eqv` vs. `Expr.equal` NDJSON exporter benchmark (`Init-51` and module exports).
  - [`support/probe_firewall_and_eqv.py`](support/probe_firewall_and_eqv.py) — standalone revalidation harness executing all `14` compilable adversarial firewall bypasses (`14/14` caught) plus the `0`-axiom `HPow.casesOn` decoy and `Nat.le.dest` `binderInfo` fidelity proof (verified with `con-ron --verified`, `rc=0`).
- Primary upstream source revisions inspected (`2026-12-11`):
  - `leanprover/lean4@eb6cafb7290e8bd5f2937522d8d804f58f02bafc`: `src/LeanExport/Basic.lean` (`lines 55,57,101-110,147-175,269-307`), `src/LeanExport.lean`, `src/Lean/Expr.lean` (`lines 537-540,808-819`), `src/kernel/expr_eq_fn.cpp` (`lines 23,98-110,123-136`).
  - `leanprover/con-ron@dd8d8218892c871276b1e569d3decbb368bba1b6` (`con-ron --verified`).
  - `google/zerocopy@d633d6be90c9699564b24e856b1d51b4bcbe8f47`: all `19` production specifications under `zerocopy/proofs/` (specimens: `06_byte_slice_into_byte_slice/Spec.lean`, `08_byte_slice_split_at_unchecked/Spec.lean`).
  - `google/anneal@05c55059cca9179c9baf5210f372acf58c834e87`: all `55` compilable fixture/corpus/asset specifications under `tests/`, `trusted/cargo-anneal/assets/`, and `tools/anneal-statement/tests/fixtures/`.

## Revalidation

Run the preserved standalone probes against any Lean `v4.35.0+` toolchain (`< 90 s` total):

```bash
TOOLCHAIN=/path/to/lean-v4.35.0

# 1. 18-case visual-collision & tampered-matcher red-team suite on the canonical folding printer
python3 -B reports/lean4-v435-matcher-folding-canonical-printer-and-init51-typeclass-closure/support/redteam_canonical_printer.py \
  --toolchain-bin "$TOOLCHAIN/bin" \
  --json-out /tmp/reval_redteam_printer.json

# 2. Programmatic Init-51 ._flat_ctor & instanceExtension closure audit
LEAN_SYSROOT="$TOOLCHAIN" "$TOOLCHAIN/bin/lean" --run \
  reports/lean4-v435-matcher-folding-canonical-printer-and-init51-typeclass-closure/support/audit_init51_typeclasses.lean \
  /tmp/reval_init51_audit.json

# 3. 14-attack Stage A + Stage B hardened firewall & HPow.hPow / Nat.le.dest Expr.eqv vs. Expr.equal fidelity
python3 -B reports/lean4-v435-matcher-folding-canonical-printer-and-init51-typeclass-closure/support/probe_firewall_and_eqv.py \
  --toolchain-bin "$TOOLCHAIN/bin" \
  --json-out /tmp/reval_firewall_and_eqv.json

# 4. Init-51 Expr.eqv vs. Expr.equal NDJSON node-count and byte-size delta
LEAN_SYSROOT="$TOOLCHAIN" "$TOOLCHAIN/bin/lean" --run \
  reports/lean4-v435-matcher-folding-canonical-printer-and-init51-typeclass-closure/support/probe_leanexport_eqv_vs_equal.lean \
  init51 /tmp/reval_init51_eqv.ndjson /tmp/reval_init51_equal.ndjson
```

Expected pass criteria: Probe 1 prints `{"passed": 18, "total": 18}` (`rc=0`); Probe 2 reports `init51_module_count == 51`, `flat_ctor_class_count == 145`, `scoped_instance_count == 3`; Probe 3 exits `0` with `adversarial_caught == 14`, `stock_HPow_hPow_self_bi == "default"`, `equal_HPow_hPow_self_bi == "instImplicit"`, `stock_Nat_le_dest_m_bi == "default"`, `equal_Nat_le_dest_m_bi == "implicit"`, and `conron_equal_rc == 0`; Probe 4 prints `Init-51` `eqv` vs. `equal` JSON metrics. When upgrading Lean 4, also diff `src/LeanExport/Basic.lean` (`visitedExprs`, `noMDataExprs`) to check whether upstream switched hash-consing to `Expr.equal`.
