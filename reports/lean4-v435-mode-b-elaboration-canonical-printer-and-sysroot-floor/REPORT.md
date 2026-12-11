# Lean 4 v4.35.0 Spec Elaboration Dependence, Canonical Kernel-Term Printing, Pure-Rust DSL Coverage, and Minimal Sysroot Floor

## Summary

This report characterizes four empirical trade-offs for removing or isolating the Lean 4 elaborator from a verification trusted computing base (TCB), evaluated across Lean 4 `v4.35.0` (`leanprover/lean4@eb6cafb7290e8bd5f2937522d8d804f58f02bafc`) and `75` tracked Lean specification files (`19/19` production specs in `google/zerocopy@d633d6be90c9699564b24e856b1d51b4bcbe8f47` and `55/56` compilable specs plus `1` intentional unknown-identifier negative fixture in `google/anneal@05c55059cca9179c9baf5210f372acf58c834e87`):

1. **Real specifications use zero user-defined inductives/structures, zero custom notations/macros, zero `Coe` coercions, zero `autoImplicit` bindings, and zero `WellFounded.fix` definitions (`0/74` across both repositories),** and `74/74` use `prelude`. However, `71/74` (`95.9%`) depend on Lean typeclass synthesis (`5,376` explicit kernel instance references, led by `instOfNatNat` at `4,533`), `48/74` (`64.9%`) trigger equation/match-compiler `*.match_*` auxiliary declarations (`134` total), and `37/74` (`50.0%`) emit Lean `v4.35.0` `*._sparseCasesOn_*` auxiliary declarations (`146` total).
2. **Option 1 (Untrusted spec elaboration + trusted canonical kernel-`Expr` pretty-printer over `lean4export 3.1.0` NDJSON):** Using `support/canonical_kernel_printer.py` (`329` lines of zero-dependency Python), minimal auditable sugar (`Nat` numerals, typed `Eq`, `And`, `Or`, `Not`, `Iff`, `→`, `∀`, `∃`) keeps authored declarations across all `19/19` `zerocopy` specs within a tight **`1.14×–3.77×`** token expansion relative to surface `Spec.lean`. Including compiler-generated `*.match_*` and `*._sparseCasesOn_*` auxiliaries causes small pattern-matching specs (`06_byte_slice_into_byte_slice`, `08_byte_slice_split_at_unchecked`) to expand **`20.51×–22.19×`** (`28.13×–30.73×` raw), with **`88.0%–89.2%`** of tokens inside `_sparseCasesOn_*`/`match_*` boilerplate that enumerates every constructor of `Trusted.MirSemantics.Val` with `Nat.hasNotBit` proofs.
3. **Option 2 (Pure-Rust spec DSL lowered directly to `lean4export 3.1.0` NDJSON):** A realistic first-order Rust function-contract DSL (with `Nat`/`Int`/`BitVec`/scalars, `MirSemantics` state/memory queries, fixed `Val`/`TerminalOut`/`Option` matching, and modest fixed built-in combinators for bounded-step execution, finite monomorphization contract tables, and `callerMem.allocations` quantifiers) cleanly expresses **`13/19` (`68.4%`)** of `zerocopy` specs and **`54/55` (`98.2%`)** of compilable `anneal` specs (**`67/74 = 90.5%`** combined). The **`6/19` (`31.6%`)** `zerocopy` specs hitting an expressiveness wall (`10`–`15`) do so exclusively in their model-side mathematical theory sections (RFC 3629 UTF-8 9-state DFA, `@Nat.rec` 64-bit bitwise/CLZ layout algebra, recursive `encodeArray`/`decodeArray` over `List`, `Fin`-indexed tags, and universal `List AllocByte` codec laws), while their captured MIR-body contract halves remain expressible.
4. **Minimal Lean `v4.35.0` sysroot floor, determinism, and LGPL-3.0 `libgmp` obligations:**
   - **Pruned sysroot floor:** `Trusted.MirSemantics` plus all `19` `zerocopy` specs (and all `55` compilable `anneal` specs) transitively require **exactly `51 / 653` `Init` modules (`7.8%`)**. Under `lean -DElab.async=false --setup` with an isolated pruned sysroot:
     - Full module + non-module support (`51` `Init` modules × `{.olean, .olean.server, .olean.private, .ir.sig, .ir}` = `255` `Init` files): **`41.53 MiB` raw / `8.35 MiB` `zstd -19`** (down **`-91.2%`** from full `Init`'s `3,918` files / `386.84 MiB` raw / `94.46 MiB` `zstd -19`). Adding the `5`-file Lean runtime (`bin/lean`, `libleanshared.so`, `libleanshared_{1,2}.so`, `libInit_shared.so`: `220.43 MiB` raw / `35.87 MiB` `zstd -19`) yields **`260` files, `261.96 MiB` raw, `44.10 MiB` `zstd -19`** (`+41 KiB` `zstd -19` to include `bin/leanexport`).
     - Pure `module`-system floor (`51` `Init` modules × `{.olean, .ir.sig, .ir}` = `153` `Init` files, zero `.olean.private`, zero `.olean.server`, zero `.ilean`): **`21.96 MiB` raw / `4.17 MiB` `zstd -19`** (`242.40 MiB` raw / **`39.92 MiB` `zstd -19`** with runtime). Empirically, `82%–91%` of the pruned floor is `libleanshared.so` alone (`220.41 MiB` raw / `35.87 MiB` `zstd -19`). Dropping `.ir.sig`, `.ir`, or any of the `3` non-exported `Init` modules (`Init.Control.State`, `Init.Data.Array.GetLit`, `Init.WFTactics`) breaks compilation.
   - **Determinism:** Under `-DElab.async=false`, all `.olean*`, `.ir*`, and `leanexport 3.1.0` NDJSON outputs are **100% bit-for-bit identical** across distinct checkout directory paths of different lengths and across `-j1` vs. default concurrency. Under `-DElab.async=true`, non-module `.olean` and `leanexport` NDJSON outputs diverge (`Spec.splitAtBodyPost.match_2` vs. `match_3`) and module `.olean.private` diverges.
   - **LGPL-3.0 `libgmp`:** Official Lean `v4.35.0` x86_64-Linux binaries **statically link GNU GMP `6.3.0`** (`lib/libgmp.a`, `504` `T` + `9` `B`/`D`/`R` `__gmp*` symbols defined directly in `libleanshared.so`, `0` `DT_NEEDED` for `libgmp.so`; also statically embedded in `bin/lean4lean` and `bin/leanchecker-paranoid`, absent from `bin/nanoda_bin`). Consequently, **LGPL-3.0 §4(d)(1) (shared-library relinking) does not apply** to upstream `libleanshared.so`; redistributing a pruned OCI image or tarball containing it triggers **LGPL-3.0 §4(a)–(b), §4(d)(0), §4(e), §5, and GPL-3.0 §6** (requiring both LGPL-3.0 and GPL-3.0 license texts—the latter is absent from Lean `v4.35.0`'s bundled `LICENSES`—plus GMP `6.3.0` Minimal Corresponding Source and relinkable Lean Corresponding Application Code).

## Applicability

These findings apply to the combination of:

- **Lean 4 `v4.35.0`** (`leanprover/lean4` commit `eb6cafb7290e8bd5f2937522d8d804f58f02bafc`, official `x86_64-unknown-linux-gnu` Release toolchain) and its bundled `leanexport` (`lean4export` format `3.1.0`) and `GNU GMP 6.3.0` (`LGPL-3.0`).
- **Real production Rust verification specifications in `google/zerocopy`** (`d633d6be90c9699564b24e856b1d51b4bcbe8f47`, `19` specification modules under `zerocopy/proofs/`—`4` generated by `anneal-spec-lower` and `15` hand-authored—compiled against the repository's `anneal/trusted/lean/Trusted` definitions under Lean `v4.35.0`).
- **Fixture, corpus, and asset specifications in `google/anneal`** (`05c55059cca9179c9baf5210f372acf58c834e87`, `56` tracked `*Spec.lean` / `Specs/` files excluding `theory/Anneal/Generic/TypeSpec.lean`, of which `55` compile cleanly against `trusted/lean/Trusted` under Lean `v4.35.0` and `1`—`tests/corpora/scalar_specs/spec_unknown_ident_rejected/Spec.lean`—is an intentional negative compile-error fixture).

In this report, **minimal-sysroot Lean elaboration** refers to running `lean -DElab.async=false --setup <setup.json>` against a pruned subset of Lean's `Init` artifacts and runtime libraries (without `Std`, `Lean`, `Lake`, or `lake`), optionally followed by `leanexport` to emit `lean4export 3.1.0` NDJSON for an external kernel checker.

Extension to other Lean versions requires revalidation: Lean's module-system artifact layout (`.olean.server`, `.olean.private`, `.ir.sig`, `.ir`), `ImportArtifacts` JSON encoding, `_sparseCasesOn_*` code generation, and `Init` import graph change across Lean minor releases. Extension to macOS or Windows Lean toolchains requires re-checking `libgmp` dynamic vs. static linkage (`otool -L` / `dumpbin`).

## Findings

### 1. Real Spec Elaborator-Dependence Census (`74` Compilable Specs Across `zerocopy` and `anneal`)

Basis: source + execution (`lean -j1 -DElab.async=false -DautoImplicit=false -DrelaxedAutoImplicit=false` + `leanexport 3.1.0`).

Every tracked specification in `google/zerocopy@d633d6be` (`19/19`) and `google/anneal@05c55059` (`55/56`; `tests/cargo-anneal/tests/fixtures/starnix/proof/Spec.lean` requires compiling its sibling `Endianness.lean` first; `tests/corpora/scalar_specs/spec_unknown_ident_rejected/Spec.lean` intentionally fails with `Unknown identifier 'y'`) compiled with `-DautoImplicit=false -DrelaxedAutoImplicit=false` and exported cleanly to `lean4export 3.1.0` NDJSON under Lean `v4.35.0`.

| Elaborator / Kernel Feature | `google/zerocopy` (`19` specs) | `google/anneal` (`55` compilable) | Combined (`74` specs) | Notes |
| :--- | :---: | :---: | :---: | :--- |
| `prelude` header (no implicit `import Init`) | `19/19` (`100%`) | `55/55` (`100%`) | `74/74` (`100%`) | Zero specs pull full `Init` |
| `module` header (`@[expose] public section`) | `6/19` (`31.6%`) | `9/55` (`16.4%`) | `15/74` (`20.3%`) | Remaining `59/74` are legacy non-`module` |
| Generated by `anneal-spec-lower` | `4/19` (`21.1%`) | `0/55` (`0%`) | `4/74` (`5.4%`) | `zc01`, `zc02`, `zc03`, `zc05_layout` |
| `open` namespace directive | `19/19` (`100%`) | `54/55` (`98.2%`) | `73/74` (`98.6%`) | `open Trusted.MirAst Trusted.MirSemantics` |
| Explicit `Init.*` imports beyond `Trusted.*` | `8/19` (`42.1%`) | `0/55` (`0%`) | `8/74` (`10.8%`) | Only `4` unique `Init.*` modules (all already inside `Trusted.MirSemantics`'s closure) |
| Custom `notation` / `macro` / `syntax` / `scoped` | **`0/19`** | **`0/55`** | **`0/74`** | Zero surface syntax extensions |
| `autoImplicit` / `relaxedAutoImplicit` needed | **`0/19`** | **`0/55`** | **`0/74`** | All `74` pass with both disabled |
| User-defined `structure` or `inductive` | **`0/19`** | **`0/55`** | **`0/74`** | Zero new inductive types in specs (`zerocopy` `15` uses `Fin 6 × String` explicitly to avoid equation-compiler auxes) |
| `Coe` coercions in exported kernel AST | **`0/19`** | **`0/55`** | **`0/74`** | Zero `Coe*.coe` constants |
| `WellFounded.fix` in exported kernel AST | **`0/19`** | **`0/55`** | **`0/74`** | Zero well-founded recursion |
| Typeclass instance refs (`inst*`) in kernel AST | `18/19` (`2,384` refs) | `53/55` (`2,992` refs) | `71/74` (`5,376` refs) | Only `03_macros_unsafe` and `2` trivial GA specs have `0` |
| `*.match_*` auxiliary defs (kernel) | `15/19` (`38` defs) | `33/55` (`96` defs) | `48/74` (`134` defs) | Generated by equation/match compiler |
| `*._sparseCasesOn_*` auxiliary defs (kernel) | `6/19` (`13` defs) | `31/55` (`133` defs) | `37/74` (`146` defs) | Lean `v4.35.0` sparse-match bitmask dispatchers |
| `*._proof_*` auxiliary defs (kernel) | `2/19` (`14` defs) | `0/55` (`0` defs) | `2/74` (`14` defs) | `Fin` bound proof terms in `zerocopy` `13` & `15` |
| `letE` binders (kernel) | `10/19` | `8/55` | `18/74` | Local `let` bindings preserved in kernel terms |
| `proj` struct projections (kernel) | `6/19` | `0/55` | `6/74` | `Prod`/`Fin` projections |
| User-authored recursion (`Nat.rec` / `brecOn`) | `8/19` | `0/55` | `8/74` | `2` `@Nat.rec` (`01`, `14`), `6` `List.brecOn` (`15`–`19`, `29`) |
| Match-compiler-only `List.rec` (inside `_sparseCasesOn_*`) | `3/19` | `30/55` | `33/74` | Arises solely from matching list literals like `[a, b]` on `q.args` |

**Typeclass families resolved across the `74` specs** (number of specs containing at least one kernel reference to each class head): `OfNat` (`70`), `HAdd` (`29`), `LT` (`13`), `LE` (`10`), `HMul` (`9`), `HSub` (`7`), `HMod` (`6`), `HAppend` (`5`), `HDiv` (`4`), `HPow` (`3`), `BEq` (`2`), `Decidable` (`1` explicit `Decidable.*` head; `DecidableEq` instances also appear under `ite`), `HAnd` (`1`).

**Top kernel typeclass instances by total reference count (`5,376` total across `74` specs):** `instOfNatNat` (`4,533`, `84.3%` of all instance refs), `UInt8.instOfNat` (`134`), `instHAdd` (`91`), `instAddNat` (`66`), `instLTNat` (`60`), `instDecidableEqBool` (`52`), `instHMul` (`44`), `instMulNat` (`40`), `instLENat` (`30`), `instHMod` (`30`), `Nat.instMod` (`30`), `instHSub` (`26`), `instDecidableEqString` (`22`), `instHPow` (`18`), `instPowNat` (`18`), `BitVec.instAdd` (`17`), `UInt64.instOfNat` (`15`), `List.instMembership` (`12`).

**Explicit `Init.*` imports used across all `74` specs:** only `4` modules appear (`Init.Data.BitVec.BasicAux` in `8` `zerocopy` specs, `Init.Data.Nat.Div.Basic` in `3`, `Init.Data.Int.Basic` in `1`, `Init.Data.Nat.Bitwise.Basic` in `1`), and `0` in `google/anneal`. All `4` are already inside `Trusted.MirSemantics`'s own transitive import closure.

### 2. Option 1 Prototype: Untrusted Elaboration + Trusted Canonical Kernel-Term Pretty-Printer

Basis: source + execution (`support/canonical_kernel_printer.py` over all `19/19` `google/zerocopy@d633d6be` `lean4export 3.1.0` exports).

`support/canonical_kernel_printer.py` (`329` LOC, Python standard library only) parses `lean4export 3.1.0` NDJSON and deterministically prints all spec-cone kernel declarations (excluding `Init.*`, `Trusted.*`, `Std.*`, `Lean.*`) with fully-qualified kernel names, explicit binder types/domains, and zero user-defined notation. It supports two modes:

- **`raw` mode:** Zero syntactic sugar; every application spine, universe parameter list `.{u}`, implicit type argument, and typeclass instance argument is printed verbatim.
- **`sugar` mode:** Strictly limited to `7` auditable kernel-AST rules (never hiding non-canonical instances or `abbrev` types):
  1. `OfNat.ofNat Nat <natVal> (instOfNatNat <natVal>)` and `Nat.zero` → `<natVal>` / `0` (exact `Nat` + `instOfNatNat` check; `DefId` or `UInt8` numerals remain explicit);
  2. `Eq T a b` → `(a =[T] b)` (keeps equality type `T` explicit);
  3. `And a b` → `(a ∧ b)`, `Or a b` → `(a ∨ b)`, `Iff a b` → `(a ↔ b)`, `Not a` → `(¬ a)`;
  4. Non-dependent `forallE` (where de Bruijn `bvar 0` is not free in body) → `(A → B)`;
  5. Dependent `forallE` → `(∀ (x : T), body)`;
  6. `Exists T (fun (x : T) => body)` → `(∃ (x : T), body)`;
  7. Universe argument lists `.{...}` omitted on `const` references (preserved on declaration headers).

#### Full Benchmark Over All `19/19` Real `google/zerocopy@d633d6be` Production Specs

`CodeL` counts non-blank, non-comment surface lines in `Spec.lean`; `SugL` and `RawL` are line-wrapped (`width=100`) canonical pretty-print line counts; `TokX(S)` and `TokX(R)` are token expansion ratios vs. surface code tokens; `AuxTok%` is the fraction of `sugar`-mode tokens residing in compiler-generated `*.match_*`, `*._sparseCasesOn_*`, and `*._proof_*` declarations; `AuthTokX(S)` is the `sugar`-mode token expansion ratio over authored declarations alone.

| `zerocopy/proofs/` Unit | `CodeL` | `SugL` | `RawL` | `TokX(S)` | `TokX(R)` | Decls | `match_` | `_sparse` | `_proof` | `Inst` Refs | `AuxTok%` | `AuthTokX(S)` |
| :--- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| `01_usize_pointer_metadata` (gen) | 78 | 218 | 252 | `4.78×` | `6.35×` | 19 | 3 | 1 | 0 | 37 | `63.3%` | `1.75×` |
| `02_unit_pointer_metadata` (gen) | 31 | 124 | 146 | `7.93×` | `10.76×` | 10 | 1 | 1 | 0 | 34 | `81.2%` | `1.49×` |
| `03_macros_unsafe` (gen) | 19 | 19 | 19 | `1.14×` | `1.33×` | 4 | 0 | 0 | 0 | 0 | `0.0%` | `1.14×` |
| `04_substantive_and_frombytes_markers` | 88 | 104 | 120 | `2.27×` | `2.99×` | 16 | 0 | 0 | 0 | 8 | `0.0%` | `2.27×` |
| `05_layout_add_scaled_metadata` (gen) | 32 | 145 | 175 | `7.17×` | `10.12×` | 11 | 2 | 1 | 0 | 58 | `77.6%` | `1.60×` |
| `05_sharded_tryfrombytes` | 141 | 170 | 188 | `2.08×` | `2.63×` | 34 | 0 | 0 | 0 | 8 | `0.0%` | `2.08×` |
| `06_byte_slice_into_byte_slice` | 21 | 150 | 178 | `20.51×` | `28.13×` | 9 | 2 | 3 | 0 | 39 | `89.2%` | `2.21×` |
| `08_byte_slice_split_at_unchecked` | 39 | 264 | 321 | `22.19×` | `30.73×` | 13 | 3 | 4 | 0 | 81 | `88.0%` | `2.67×` |
| `10_byteorder_endian_wrappers` | 300 | 369 | 413 | `2.75×` | `4.10×` | 12 | 1 | 0 | 0 | 88 | `3.3%` | `2.66×` |
| `11_primitive_bit_validity` | 187 | 220 | 248 | `2.52×` | `3.61×` | 13 | 0 | 0 | 0 | 17 | `0.0%` | `2.52×` |
| `12_nonzero_niche_bit_validity` | 209 | 249 | 277 | `2.64×` | `3.66×` | 15 | 1 | 0 | 0 | 22 | `7.4%` | `2.44×` |
| `13_float_str_and_atomic_bit_validity` | 411 | 600 | 763 | `2.86×` | `4.72×` | 60 | 2 | 0 | 8 | 424 | `8.4%` | `2.62×` |
| `14_known_layout_and_dst_layout` | 406 | 531 | 990 | `3.68×` | `8.27×` | 43 | 2 | 0 | 0 | 1,221 | `4.6%` | `3.51×` |
| `15_generic_wrapper_and_array_markers` | 450 | 691 | 850 | `3.73×` | `6.05×` | 46 | 4 | 0 | 6 | 251 | `22.8%` | `2.88×` |
| `16_enum_impls_and_pointer_to_metadata` | 87 | 318 | 367 | `8.55×` | `11.57×` | 28 | 7 | 3 | 0 | 50 | `68.6%` | `2.68×` |
| `17_slice_array_ref_tuple_instantiations` | 56 | 100 | 107 | `4.58×` | `5.97×` | 12 | 2 | 0 | 0 | 4 | `32.4%` | `3.09×` |
| `18_must_use_profile_v2_identities` | 33 | 82 | 90 | `5.03×` | `6.62×` | 11 | 2 | 0 | 0 | 4 | `35.6%` | `3.24×` |
| `19_must_use_profile_v2_aggregates` | 34 | 83 | 92 | `4.96×` | `6.54×` | 11 | 2 | 0 | 0 | 4 | `35.1%` | `3.22×` |
| `29_array_metadata_and_trailing_slice_bounds` | 82 | 183 | 219 | `6.05×` | `9.10×` | 22 | 4 | 0 | 0 | 34 | `37.7%` | `3.77×` |

**Core architectural takeaway (derived from execution):** Authored declarations alone expand by only **`1.14×–3.77×`** tokens under minimal auditable sugar across all `19/19` specs, and minimal `Nat`-numeral sugar cuts arithmetic-heavy specs like `14_known_layout_and_dst_layout` from `990` lines (`8.27×` tokens) to `531` lines (`3.68×`). Every extreme legibility blowup (`7×–22×` sugar; `10×–31×` raw) is driven by Lean `v4.35.0`'s match compiler emitting `*._sparseCasesOn_*` + `*.match_*` auxiliaries (`63.3%–89.2%` of total tokens on `01`, `02`, `05_layout`, `06`, `08`, `16`). Because an untrusted elaborator could smuggle a vacuous branch inside `*.match_*` or `*._sparseCasesOn_*`, a human reviewer cannot blindly skip those auxiliaries—Option 1 either needs (a) trusted projection helpers in `Trusted.MirSemantics` (e.g., `Val.asScalar?`, `Val.asSlicePtr?`) so specs avoid sparse matches on wide inductives, or (b) a small trusted match-verifier/reconstructor inside the canonical printer that checks `casesOn`/`rec` dispatch tables against the kernel inductive descriptor and prints them back as auditable `match` expressions.

#### Side-by-Side Specimens (Real `google/zerocopy@d633d6be` Specs)

**Specimen 1 (Simple, zero match auxiliaries, `1.14×` tokens): `03_macros_unsafe` (`Specs/zerocopy/zc03_macros_unsafe.lean`)**

Surface `Spec.lean` (body excerpt, `19` code lines):
```lean
def fn0_id : String :=
  "rust-path-v1::util::macros::__unsafe"

noncomputable def fn0_post (_q : Query) (out : Out) : Prop :=
  (out.ret = Trusted.MirSemantics.Val.unit)

noncomputable def fn0_contract : FnContract := {
  postReturn := fn0_post
  effects := { terminates := true, noUnwind := true }
}

noncomputable def specs : Specs := ContractSpecs [
  { identity := fn0_id, contract := fn0_contract,
    signature := some { isUnsafe := true, params := [], ret := .unit } }
]
```

Canonical kernel pretty-print (`--mode sugar`, full output, `19` lines — note how defaulted `FnContract.mk` fields `safetyPre := True`, `behaviorPre := True`, `postUnwind := True` and `ContractEntry.mk` field `isTotal := Bool.true` become explicitly visible to a reviewer):
```text
def Specs.zerocopy.zc03_macros_unsafe.fn0_id : String :=
  "rust-path-v1::util::macros::__unsafe"

def Specs.zerocopy.zc03_macros_unsafe.fn0_post : (Trusted.MirSemantics.Query → (Trusted.MirSemantics.Out
    → Prop)) :=
  (fun (x : Trusted.MirSemantics.Query) => (fun (out : Trusted.MirSemantics.Out) => ((Trusted.MirSemantics.Out.ret
          out) =[Trusted.MirSemantics.Val] Trusted.MirSemantics.Val.unit)))

def Specs.zerocopy.zc03_macros_unsafe.fn0_contract : Trusted.MirSemantics.FnContract :=
  (Trusted.MirSemantics.FnContract.mk (fun (x : Trusted.MirSemantics.Query) => True) (fun (x : Trusted.MirSemantics.Query)
      => True) Specs.zerocopy.zc03_macros_unsafe.fn0_post (fun (x : Trusted.MirSemantics.Query) =>
      (fun (x_1 : Trusted.MirSemantics.CallerMemory) => True)) (Trusted.MirSemantics.EffectMask.mk
      Bool.true Bool.true))

def Specs.zerocopy.zc03_macros_unsafe.specs : Trusted.MirSemantics.Specs :=
  (Trusted.MirSemantics.ContractSpecs (List.cons Trusted.MirSemantics.ContractEntry (Trusted.MirSemantics.ContractEntry.mk
        Specs.zerocopy.zc03_macros_unsafe.fn0_id Specs.zerocopy.zc03_macros_unsafe.fn0_contract (Option.some
          Trusted.MirSemantics.ContractSignature (Trusted.MirSemantics.ContractSignature.mk Bool.true
            (List.nil Trusted.MirAst.MirTy) Trusted.MirAst.MirTy.unit)) Bool.true) (List.nil Trusted.MirSemantics.ContractEntry)))
```

**Specimen 2 (Sparse `match` + `let` + record update + arithmetic typeclasses, `22.19×` total tokens / `2.67×` authored-only): `08_byte_slice_split_at_unchecked/Spec.lean`**

Surface `Spec.lean` (`splitAtSafety` + `safetyPre`, `8` code lines):
```lean
def splitAtSafety (q : Query) : Prop :=
  match q.args with
  | [.slicePtr _ len, .scalar mid] => mid.bits.toNat ≤ len.toNat
  | _ => False

def safetyPre (identity : String) (q : Query) : Prop :=
  if identity = splitAtSharedIdentity then splitAtSafety q else False
```

Canonical kernel pretty-print (`--mode sugar`): Lean `v4.35.0` first emits `208` lines of `_sparseCasesOn_1..4` + `splitAtSafety.match_1` (`88.0%` of the entire file's tokens!), excerpted here alongside the compact `11`-line authored definitions (`splitAtSafety` + `safetyPre`):
```text
-- Excerpt of 4 generated sparse-cases auxiliaries (208 lines total before splitAtSafety):
def Spec.splitAtSafety._sparseCasesOn_2.{u} : (∀ (motive_1 : (Trusted.MirSemantics.Val → Sort u)),
    (∀ (t : Trusted.MirSemantics.Val), ((∀ (p : Trusted.MirSemantics.PtrVal), (∀ (len : UInt64),
    (motive_1 (Trusted.MirSemantics.Val.slicePtr p len)))) → (((Nat.hasNotBit 4
    (Trusted.MirSemantics.Val.ctorIdx t)) → (motive_1 t)) → (motive_1 t))))) :=
  (fun (motive_1 : ...) => ... (Trusted.MirSemantics.Val.rec ...
    (fun (v : Trusted.MirSemantics.ScalarVal) => (fun (x : ...) => (x (Nat.ne_of_beq_eq_false
      (Nat.land 1 (Nat.shiftRight 4 0)) 1 (Eq.refl Bool Bool.false))))) ... -- repeated for all 13 Val ctors
  ))

-- Authored definitions (explicit typeclass instances instLENat, instDecidableEqString):
def Spec.splitAtSafety : (Trusted.MirSemantics.Query → Prop) :=
  (fun (q : Trusted.MirSemantics.Query) => (Spec.splitAtSafety.match_1 (fun (x : (List Trusted.MirSemantics.Val))
        => Prop) (Trusted.MirSemantics.Query.args q) (fun (p : Trusted.MirSemantics.PtrVal) => (fun
          (len : UInt64) => (fun (mid : Trusted.MirSemantics.ScalarVal) => (LE.le Nat instLENat (BitVec.toNat
                128 (Trusted.MirSemantics.ScalarVal.bits mid)) (UInt64.toNat len))))) (fun (x : (List
            Trusted.MirSemantics.Val)) => False)))

def Spec.safetyPre : (String → (Trusted.MirSemantics.Query → Prop)) :=
  (fun (identity : String) => (fun (q : Trusted.MirSemantics.Query) => (ite Prop (identity =[String]
          Spec.splitAtSharedIdentity) (instDecidableEqString identity Spec.splitAtSharedIdentity) (Spec.splitAtSafety
          q) False)))
```
In `Spec.splitAtBodyPost` (`25` lines in `--mode sugar`), the record update `{ ptr with offsetBytes := UInt64.ofNat (ptr.offsetBytes.toNat + mid.bits.toNat) }` expands cleanly to `(Trusted.MirSemantics.PtrVal.mk (Trusted.MirSemantics.PtrVal.allocId ptr) (UInt64.ofNat (HAdd.hAdd Nat Nat Nat (instHAdd Nat instAddNat) ...)) (Trusted.MirSemantics.PtrVal.width ptr))`.

**Specimen 3 (Model-side byte-codec predicate with `Option` match and `UInt8`/`Int`/`Bool` instances, `2.64×` total tokens): `12_nonzero_niche_bit_validity/Spec.lean` (lines `211`–`234`)**

Surface `Spec.lean` (`14` code lines):
```lean
def ZeroNicheBytes (n : Nat) (bs : List AllocByte) : Prop :=
  bs.length = n ∧ initBytes? bs = some (List.replicate n 0)

noncomputable def decodeIntBytes (endian : TargetEndian) (signed : Bool)
    (w : IntWidth) (bs : List AllocByte) : Option Int :=
  if Nat.beq bs.length w.byteSize then
    match initBytes? bs with
    | some raw =>
      some (decodeScalar ⟨w, signed, BitVec.ofNat 128 (decodeUInt endian raw)⟩)
    | none => none
  else
    none

def NonZeroValidBytes (endian : TargetEndian) (signed : Bool)
    (w : IntWidth) (bs : List AllocByte) : Prop :=
  AllInitBytes w.byteSize bs ∧
  ∃ z : Int, decodeIntBytes endian signed w bs = some z ∧ z ≠ 0
```

Canonical kernel pretty-print (`--mode sugar`, `32` lines total — non-sparse `Option` match generates only an `8`-line `Option.casesOn` wrapper, and `UInt8.instOfNat 0`, `instDecidableEqBool`, and `Int`'s `instOfNat 0` stay explicit):
```text
def Spec.ZeroNicheBytes : (Nat → ((List Trusted.MirSemantics.AllocByte) → Prop)) :=
  (fun (n : Nat) => (fun (bs : (List Trusted.MirSemantics.AllocByte)) => (((List.length Trusted.MirSemantics.AllocByte
            bs) =[Nat] n) ∧ ((Trusted.MirSemantics.initBytes? bs) =[(Option (List UInt8))] (Option.some
            (List UInt8) (List.replicate UInt8 n (OfNat.ofNat UInt8 0 (UInt8.instOfNat 0))))))))

def Spec.decodeIntBytes.match_1.{u_1} : (∀ (motive : ((Option (List UInt8)) → Sort u_1)), (∀ (x :
      (Option (List UInt8))), ((∀ (bs : (List UInt8)), (motive (Option.some (List UInt8) bs))) →
      ((Unit → (motive (Option.none (List UInt8)))) → (motive x))))) :=
  (fun (motive : ((Option (List UInt8)) → Sort u_1)) => (fun (x : (Option (List UInt8))) => (fun (h_1
          : (∀ (bs : (List UInt8)), (motive (Option.some (List UInt8) bs)))) => (fun (h_2 : (Unit →
              (motive (Option.none (List UInt8))))) => (Option.casesOn (List UInt8) (fun (x_1 : (Option
                  (List UInt8))) => (motive x_1)) x (h_2 Unit.unit) (fun (val : (List UInt8)) => (h_1
                val)))))))

def Spec.decodeIntBytes : (Trusted.MirSemantics.TargetEndian → (Bool → (Trusted.MirAst.IntWidth →
      ((List Trusted.MirSemantics.AllocByte) → (Option Int))))) :=
  (fun (endian : Trusted.MirSemantics.TargetEndian) => (fun (signed : Bool) => (fun (w : Trusted.MirAst.IntWidth)
        => (fun (bs : (List Trusted.MirSemantics.AllocByte)) => (ite (Option Int) ((Nat.beq (List.length
                  Trusted.MirSemantics.AllocByte bs) (Trusted.MirAst.IntWidth.byteSize w)) =[Bool]
              Bool.true) (instDecidableEqBool (Nat.beq (List.length Trusted.MirSemantics.AllocByte
                  bs) (Trusted.MirAst.IntWidth.byteSize w)) Bool.true) (Spec.decodeIntBytes.match_1
              (fun (x : (Option (List UInt8))) => (Option Int)) (Trusted.MirSemantics.initBytes? bs)
              (fun (raw : (List UInt8)) => (Option.some Int (Trusted.MirSemantics.decodeScalar (Trusted.MirSemantics.ScalarVal.mk
                  w signed (BitVec.ofNat 128 (Trusted.MirSemantics.decodeUInt endian raw)))))) (fun
                (x : Unit) => (Option.none Int))) (Option.none Int))))))

def Spec.NonZeroValidBytes : (Trusted.MirSemantics.TargetEndian → (Bool → (Trusted.MirAst.IntWidth
      → ((List Trusted.MirSemantics.AllocByte) → Prop)))) :=
  (fun (endian : Trusted.MirSemantics.TargetEndian) => (fun (signed : Bool) => (fun (w : Trusted.MirAst.IntWidth)
        => (fun (bs : (List Trusted.MirSemantics.AllocByte)) => ((Spec.AllInitBytes (Trusted.MirAst.IntWidth.byteSize
                w) bs) ∧ (∃ (z : Int), (((Spec.decodeIntBytes endian signed w bs) =[(Option Int)] (Option.some
                  Int z)) ∧ (Ne Int z (OfNat.ofNat Int 0 (instOfNat 0))))))))))
```

### 3. Option 2 Evaluation: Pure-Rust Spec DSL Lowered Directly to `lean4export 3.1.0` NDJSON

Basis: source + derived classification over all `19/19` `google/zerocopy@d633d6be` specs and all `55/55` compilable `google/anneal@05c55059` specs.

To evaluate eliminating the Lean elaborator entirely from spec authoring, we define a concrete **pure-Rust Spec DSL** whose Rust compiler lowers directly to `lean4export 3.1.0` kernel declarations against fixed `Trusted.MirSemantics` constants:

- **Tier 1 (Core Pure-Rust Function-Contract DSL):** First-order logic (`∀`, `∃`, `∧`, `∨`, `¬`, `→`, `=`), `Nat`/`Int`/`BitVec`/`UInt*` arithmetic, `MirSemantics` execution/value/memory queries (`Behavior`, `BehaviorV2`, `SatisfiesPost`, `SatisfiesPostV2`, `Diverges`, `ValidEntryArgs*`, `entryProgForBody`, `loadIndirectV2`, `readVecFromRef`, `ContractSpecs`, `SpecsV2`), fixed `if`/`match` over `Val`/`TerminalOut`/`Option`/`Result`, record literals and updates, and non-recursive `let`/predicate helpers. No general inductive/recursive Lean definitions, no user-defined typeclasses, no dependent `Fin` types, and no external Lean theory modules.
- **Tier 2 (Core DSL + Modest Fixed Built-in Combinators):** Adds three finite, non-programmable emitter templates (requiring zero user recursion): (a) a fixed `@Nat.rec` `reachesDoneWithin` template for `max_steps(N)` bounds (already emitted by `tools/anneal-spec/lower`), (b) finite contract-list unrolling across monomorphization tables (replacing recursive `List String` fold helpers like `identityPosts` / `unitBodyPosts` / `ptrMetaPosts`), and (c) bounded quantifiers over `callerMem.allocations` (`∀ a ∈ callerMem.allocations`) plus heap `Allocation` byte-list literals.
- **Tier 3 (Expressiveness Wall):** Requires general recursive functions, custom `@Nat.rec` algorithms, multi-state DFAs / formal grammars, dependent `Fin` types, universal byte-buffer codec theorems over `List AllocByte`, or external Lean theory modules.

#### Aggregate Option 2 Coverage

| Repository Corpus | Tier 1 (Core DSL) | Tier 2 (+ Fixed Combinators) | Expressible Without Lean (`T1 + T2`) | Tier 3 (Expressiveness Wall) |
| :--- | ---: | ---: | ---: | ---: |
| `google/zerocopy@d633d6be` (`19` specs) | `7/19` (`36.8%`) | `6/19` (`31.6%`) | **`13/19` (`68.4%`)** | **`6/19` (`31.6%`)** |
| `google/anneal@05c55059` (`55` compilable) | `51/55` (`92.7%`) | `3/55` (`5.5%`) | **`54/55` (`98.2%`)** | **`1/55` (`1.8%`)** |
| **Combined (`74` compilable specs)** | **`58/74` (`78.4%`)** | **`9/74` (`12.2%`)** | **`67/74` (`90.5%`)** | **`7/74` (`9.5%`)** |

#### Per-Spec Classification (`19/19` `google/zerocopy@d633d6be` Specs + Non-Tier-1 `google/anneal` Specs)

| Spec | Tier | Specific Constructs Governing Classification |
| :--- | :---: | :--- |
| `zc` `02_unit_pointer_metadata`, `03_macros_unsafe`, `05_layout_add_scaled_metadata` | **T1** | Already generated from Rust `anneal::spec` by `anneal-spec-lower`; pure scalar/unit `FnContract`s |
| `zc` `04_substantive_and_frombytes_markers`, `05_sharded_tryfrombytes`, `06_byte_slice_into_byte_slice`, `08_byte_slice_split_at_unchecked` | **T1** | Pure first-order `ReturnsTotal` / `BehaviorV2` contracts, `Val` pattern matching, `PtrVal` record update (`08`) |
| `zc` `01_usize_pointer_metadata` | **T2** | Already generated by `anneal-spec-lower`; uses one fixed `@Nat.rec` `reachesDoneWithin` template for `max_steps(2)` |
| `zc` `16_enum_impls_and_pointer_to_metadata`, `17_slice_array_ref_tuple_instantiations`, `18_must_use_profile_v2_identities`, `19_must_use_profile_v2_aggregates`, `29_array_metadata_and_trailing_slice_bounds` | **T2** | Only recursion (`ptrMetaPosts`, `unitBodyPosts`, `identityPosts`, `maxLenPosts`) unrolls a fixed finite list of `(DefId, identity)` contracts; `16` also uses `loadIndirectV2` |
| `zc` `10_byteorder_endian_wrappers` | **T3** | Universal `TargetEndian` / `IntWidth` / `List AllocByte` byte-reversal (`List.reverse`) and `encodeUInt`/`decodeUInt`/`decodeVal` codec round-trip laws |
| `zc` `11_primitive_bit_validity` | **T3** | Universal `TargetEndian` / `IntWidth` / `List.replicate` bit-validity (`FromZeros`/`FromBytes`/`IntoBytes`/`Unaligned`) model theorems + negative refutations |
| `zc` `12_nonzero_niche_bit_validity` | **T3** | Endian/signedness-parametric `decodeIntBytes` + disjoint-exhaustive niche partition theorem over `AllInitBytes w.byteSize` (`List.replicate`) |
| `zc` `13_float_str_and_atomic_bit_validity` | **T3** | `Spec`-local RFC 3629 §4 9-state UTF-8 byte DFA, 4-width/8-production grammar equivalence, `Fin`-indexed `SurfaceWrapperKind`, and `validUtf8Bytes` equivalence |
| `zc` `14_known_layout_and_dst_layout` | **T3** | Custom structural `@Nat.rec` bitwise operators (`bitwiseNatRec`, `leadingZerosAux`) for 64-bit `RoundingAlignAndPhase` / `DstLayout` algebraic bit-hack equivalence theorems |
| `zc` `15_generic_wrapper_and_array_markers` | **T3** | Recursive `encodeArray` / `decodeArray` over `List` (`List.brecOn`), `Fin 6 × String` closed tag encoding, arbitrary-length array lifting over `Trusted.MirSemantics.{Bytes,Layout,Memory}` |
| `ga` `mir_wp_stability_api/v2_calls`, `profile_v2_alloc`, `profile_v2_box_clone` (`3` specs) | **T2** | First-order function contracts + bounded quantifier `∀ a ∈ q.callerMem.allocations` + heap `Allocation` byte-list literals |
| `ga` `tests/cargo-anneal/tests/fixtures/starnix/proof/Spec.lean` (`1` spec) | **T3** | Imports external Lean theory module `Endianness`; `Fin 4` dependent quantifier + `BitVec` byte-reversal laws |

**Important qualification on `zerocopy` Tier-3 specs (`10`–`15`):** Each of those `6` specs has two parts: Part 1 pins captured MIR sealing markers / `must_use` bodies (`175`, `77`, `88`, `61`, `41`, and `90` bodies respectively) and is pure Tier 1/Tier 2; Part 2 encodes **standalone mathematical models** authored in Lean because MIR capture did not yet lower the corresponding Rust trait validator / `layout.rs` / `byteorder.rs` bodies. Thus, a pure-Rust DSL already covers **100% of captured MIR-body function contracts** in both repositories (`74/74` Part-1/function-contract halves), while failing on standalone mathematical theory specs (`7/74`).

### 4. Minimal Sysroot Floor, Bit-for-Bit Determinism, and LGPL-3.0 `libgmp` Obligations

#### 4.1 Exact Minimal Transitive `Init` Import Closure and Empirical Pruned-Sysroot Proofs

Basis: source (`Lean/Setup.lean`, `Lean/Environment.lean`) + execution (`lean --deps-json`, `lean -j1 -DElab.async=false --setup` inside isolated pruned sysroots with empty `LEAN_PATH` and `LEAN_SYSROOT` pointing exclusively to the pruned directory).

Querying `lean --deps-json` across all `653` `Init` modules plus `Trusted.MirSemantics` yields an exact transitive closure of **`51 / 653` `Init` modules (`7.8%`)** for **both** `google/zerocopy@d633d6be` (`21` `Trusted.*` modules) and `google/anneal@05c55059` (`29` `Trusted.*` modules). Adding all `4` explicit `Init.*` imports across the `19` `zerocopy` specs adds **zero** modules beyond those `51`. Restricting to `isExported = true` (`public import`) edges yields `48` modules (dropping `Init.Control.State`, `Init.Data.Array.GetLit`, and `Init.WFTactics`), which **fails empirically** during elaboration of `Trusted.MirAst.Types` (`missing data file for module Init.WFTactics`), establishing **`51` modules as the exact tight lower bound**.

The `51` required `Init` modules are: `Init.BinderNameHint`, `Init.Coe`, `Init.Control.{Basic,Do,Except,Id,MonadAttach,Option,State}`, `Init.Conv`, `Init.Core`, `Init.Data.Array.{Basic,GetLit,Set}`, `Init.Data.BitVec.BasicAux`, `Init.Data.ByteArray.Bootstrap`, `Init.Data.Cast`, `Init.Data.Char.Basic`, `Init.Data.Fin.Basic`, `Init.Data.Format.Basic`, `Init.Data.Int.Basic`, `Init.Data.List.{Basic,Notation,ToArrayImpl}`, `Init.Data.Nat.{Basic,Bitwise.Basic,Div.Basic}`, `Init.Data.NeZero`, `Init.Data.Option.Basic`, `Init.Data.Repr`, `Init.Data.String.Bootstrap`, `Init.Data.ToString.Basic`, `Init.Data.UInt.BasicAux`, `Init.Data.Zero`, `Init.GetElem`, `Init.Grind.{Attr,Interactive,Tactics}`, `Init.Meta`, `Init.Meta.Defs`, `Init.MetaTypes`, `Init.Notation`, `Init.NotationExtra`, `Init.Prelude`, `Init.SimpLemmas`, `Init.SizeOf`, `Init.Syntax`, `Init.Tactics`, `Init.Util`, `Init.WF`, `Init.WFTactics`.

**Critical `Lean.ImportArtifacts` wire-order invariant (`src/lean/Lean/Setup.lean:69-94`):** `importArts` maps each module name to `#[#[olean, oleanServer?, oleanPrivate?], #[irSig, ir?]]`—slot 1 places **`.ir.sig` before `.ir`**. Passing `[".ir"]` in index `0` causes `lean --setup` to crash (`rc=245`).

| Profile / Artifact Set | `Init` Files | `Init` Raw | `Init` `zstd -19` | `+ Runtime` Files | `+ Runtime` Raw | `+ Runtime` `zstd -19` | `Trusted-21` | `module` Specs (`01`, `04`) | Non-`module` Specs (`08`, `12`, `14`) |
| :--- | ---: | ---: | ---: | ---: | ---: | ---: | :---: | :---: | :---: |
| Full Lean `v4.35.0` toolchain (`17,925` files) | — | — | — | 17,925 | 2,992.57 MiB | — | — | — | — |
| Full `Init` (`653` mods, all `6` exts) | 3,918 | 386.84 MiB | 94.46 MiB | 3,923 | 607.27 MiB | 130.23 MiB | — | — | — |
| Full `Init` (`653` mods, `.olean*` + `.ir`) | 2,612 | 366.91 MiB | 91.81 MiB | — | — | — | — | — | — |
| **Profile A (Full Floor):** `Init`-51 × `{.olean, .olean.server, .olean.private, .ir.sig, .ir}` | **255** | **41.53 MiB** | **8.35 MiB** | **260** | **261.96 MiB** | **44.10 MiB** | **PASS (21/21)** | **PASS (2/2)** | **PASS (3/3)** |
| **Profile B:** `Init`-51 × `{.olean, .olean.server, .ir.sig, .ir}` (no `.olean.private`) | 204 | 23.72 MiB | 4.53 MiB | 209 | 244.15 MiB | 40.29 MiB | **PASS (21/21)** | **PASS (2/2)** | FAIL (`missing data file`) |
| **Profile C (Module-Only Floor):** `Init`-51 × `{.olean, .ir.sig, .ir}` (no `.olean.server`/`.private`) | **153** | **21.96 MiB** | **4.17 MiB** | **158** | **242.40 MiB** | **39.92 MiB** | **PASS (21/21)** | **PASS (2/2)** | FAIL (`missing data file`) |
| **Profile D:** `Init`-51 × `{.olean, .olean.server, .olean.private, .ir.sig}` (no `.ir`) | 204 | 36.25 MiB | 7.64 MiB | 209 | 256.68 MiB | 43.45 MiB | **PASS (21/21)** | **PASS (2/2)** | `08` PASS; `12`, `14` FAIL (`List.replicateTR._redArg`, `Nat.recCompiled._redArg`) |
| **Profile E:** `Init`-51 × `{.olean}` only (no `.ir.sig`/`.ir`) | 51 | 16.67 MiB | 3.45 MiB | 56 | 237.11 MiB | 39.20 MiB | FAIL (`Init.Data.Nat.Div.Basic`) | — | — |
| **Profile F:** `Init`-48 public-only × `{.olean, .ir.sig, .ir}` | 144 | 21.31 MiB | 4.05 MiB | 149 | 241.74 MiB | 39.80 MiB | FAIL (`Init.WFTactics`) | — | — |

The `5`-file Lean runtime required by `bin/lean` (`RUNPATH = $ORIGIN/../lib:$ORIGIN/../lib/lean`) consists of `bin/lean` (`9,024 B`), `lib/lean/libleanshared.so` (`231,113,560 B` = `220.41 MiB`), `lib/lean/libleanshared_1.so` (`6,264 B`), `lib/lean/libleanshared_2.so` (`6,264 B`), and `lib/lean/libInit_shared.so` (`6,264 B`): **`220.43 MiB` raw / `35.87 MiB` `zstd -19`**. Adding `bin/leanexport` (`700,728 B`, linking the same shared libraries) adds **`0.67 MiB` raw / `0.04 MiB` `zstd -19`** (`Runtime + leanexport + Init-51 {.olean*}` = `43.55 MiB` `zstd -19`). Thus, `libleanshared.so` accounts for **`81.3%–89.9%`** of the compressed pruned floor (`35.87 MiB` out of `39.92–44.10 MiB`), while `Init` pruning eliminates `89.3%–94.3%` of raw `Init` bytes and `91.2%–95.6%` of compressed `Init` bytes.

Why each artifact class fails when omitted (`src/lean/Lean/Environment.lean:2140-2325`):
- **`.olean.private`:** Required only by non-`module` specs (`globalLevel = .private`); `module` specs (`globalLevel = .exported`) compile with zero `.olean.private` and zero `.olean.server` (`Profile C`).
- **`.ir.sig` + `.ir`:** `.ir.sig` is required for `meta import` / IR loading during module elaboration (`Profile E` fails immediately on `Init.Data.Nat.Div.Basic`); `.ir` is required whenever a spec defines computable functions calling `@[implemented_by]` / compiled auxiliary constants (`Profile D` fails on `List.replicateTR._redArg` in `zerocopy` `12` and `Nat.recCompiled._redArg` in `zerocopy` `14`).
- **`.ilean`:** Never required by batch `lean --setup` compilation (`0` `.ilean` files in Profiles A–C).

#### 4.2 Bit-for-Bit Determinism of `.olean*`, `.ir*`, and `leanexport 3.1.0` NDJSON

Basis: execution (compiling `01_usize_pointer_metadata` [`module`] and `08_byte_slice_split_at_unchecked` [non-`module`] in two distinct checkout/output trees of different path lengths, `/tmp/det_a` vs. `/tmp/det_longer_checkout_directory_b`, with copied `Trusted` libraries under each path, across `-j1 -DElab.async=false`, default-`-j` `-DElab.async=false`, and default-`-j` `-DElab.async=true`).

| Target & Artifact | Sync (`-DElab.async=false`): `4` runs (`dirA/dirB` × `-j1`/default) | Async (`-DElab.async=true`): `2` runs (`dirA/dirB`) | Sync vs. Async Match? |
| :--- | :--- | :--- | :---: |
| `module` `.olean` (`56,592 B`) | **1 unique SHA-256** (`1ec46d9fe9d812a4...`) | **1 unique SHA-256** (`1ec46d9fe9d812a4...`) | Yes |
| `module` `.olean.server` (`6,248 B`) | **1 unique SHA-256** (`0c311b2873e1e7a6...`) | **1 unique SHA-256** (`0c311b2873e1e7a6...`) | Yes |
| `module` `.olean.private` (`2,680` / `2,744 B`) | **1 unique SHA-256** (`a984653bdc116739...`, `2,680 B`) | **1 unique SHA-256** (`cf579d91cd687591...`, `2,744 B`) | **NO** |
| `module` `.ir` (`2,568 B`) & `.ir.sig` (`176 B`) | **1 unique SHA-256** (`a9054c7f...` / `4a9f30d1...`) | **1 unique SHA-256** (identical) | Yes |
| `module` `leanexport 3.1.0` NDJSON (`4,192,022 B`) | **1 unique SHA-256** (`d98f01734b738de4...`) | **1 unique SHA-256** (`d98f01734b738de4...`) | Yes |
| non-`module` `.olean` (`66,840` / `66,872 B`) | **1 unique SHA-256** (`bd9ed4f03e281b8e...`, `66,840 B`) | **1 unique SHA-256** (`09d06713168106e7...`, `66,872 B`) | **NO** |
| non-`module` `leanexport 3.1.0` NDJSON (`7,815,980 B`) | **1 unique SHA-256** (`0b157f7852d78b6e...`) | **1 unique SHA-256** (`60ed29f03612ce07...`) | **NO** |

Under **`-DElab.async=false`**, zero directory paths or timestamps leak into `.olean*`, `.ir*`, or `leanexport` NDJSON outputs: all `4` combinations of checkout path length and `-j` thread count produce **bit-for-bit identical** hashes. Under **`-DElab.async=true`**, asynchronous declaration elaboration renumbers match-compiler auxiliaries (observed exact NDJSON diff: `Spec.splitAtBodyPost.match_2` under sync vs. `Spec.splitAtBodyPost.match_3` under async), changing both `.olean` and `leanexport 3.1.0` NDJSON hashes. Therefore, `-DElab.async=false` is mandatory for bit-for-bit reproducible elaboration and kernel export.

#### 4.3 `libgmp` Static Linkage Audit and LGPL-3.0 Obligations

Basis: normative (`GNU LGPL v3.0`, bundled at `LICENSES:1176-1343`) + execution (`readelf -d`, `ldd`, `nm -D`, `strings`).

Inspection of the official Lean `v4.35.0` `x86_64-unknown-linux-gnu` toolchain establishes that **GNU GMP `6.3.0` (`lib/libgmp.a`, `1,668,288 B`, SHA-256 `e104f4f4...`) is statically linked**—there is no `libgmp.so` anywhere in the toolchain and zero `DT_NEEDED` entries for `libgmp` on any binary:

| Binary / Library | Size | `DT_NEEDED` `libgmp`? | Embedded `__gmp*` Symbols / Strings | LGPL-3.0 Triggered? |
| :--- | ---: | :---: | :--- | :---: |
| `lib/lean/libleanshared.so` | `231,113,560 B` | **No** | **`504` `T`, `4` `D`, `3` `R`, `2` `B`** dynamic `__gmp*` symbols; GMP `6.3.0` | **Yes (static link)** |
| `bin/lean`, `bin/leanexport`, `bin/leanchecker` | `9 KB` / `701 KB` / `60 KB` | No | Dynamically link `libleanshared.so` (which embeds GMP) | **Yes (via `libleanshared.so`)** |
| `bin/lean4lean` | `36,897,680 B` | No | **`504`** static `__gmp*` symbols (`nm`) | **Yes (static link)** |
| `bin/leanchecker-paranoid` | `8,858,080 B` | No | Stripped; contains `GNU MP assertion failed` / `Cannot reallocate memory` | **Yes (static link)** |
| `bin/nanoda_bin` | `1,339,280 B` | No | **`0`** `__gmp*` symbols (only `libc`/`libm`/`libpthread`/`libdl`/`libgcc_s`) | **No** |

**Consequences for external OCI image / tarball redistribution (normative, LGPL-3.0 §§4–5 & GPL-3.0 §6):**

1. **LGPL-3.0 §4(d)(1) (shared-library mechanism) is NOT satisfied** by redistributing upstream Lean `v4.35.0`'s prebuilt `libleanshared.so`, because GMP is statically linked inside `libleanshared.so` and a recipient cannot substitute a modified `libgmp.so` at runtime without relinking `libleanshared.so`.
2. Any external distribution (public OCI image, release tarball, or container layer) conveying upstream `libleanshared.so` must therefore satisfy **LGPL-3.0 §4(a)–(c), §4(d)(0), §4(e), and GPL-3.0 §6** (and **LGPL-3.0 §5** if `libleanshared.so` is distributed as a Combined Library):
   - **§4(a):** Prominent notice with each copy that GNU GMP is used and covered by LGPL-3.0.
   - **§4(b):** Accompany with verbatim copies of **both** LGPL-3.0 **and** GPL-3.0. *Observed upstream omission:* Lean `v4.35.0`'s bundled `LICENSES` file includes LGPL-3.0 (`lines 1179–1343`) but does **not** contain the full text of GPL-3.0—redistributors must add the verbatim GPL-3.0 text themselves.
   - **§4(d)(0) + GPL-3.0 §6(d):** Convey (or host on an adjacent network server for downloadable OCI images/tarballs) both the **Minimal Corresponding Source** (exact GNU GMP `6.3.0` source archive and build configuration) **and** the **Corresponding Application Code** (Lean `v4.35.0` source or relinkable `.a`/`.o` archives—specifically `libLean.a`, `libleancpp.a`, `libleanrt.a`, `libInit.a`, `libStd.a`—sufficient for a recipient to recombine/relink `libleanshared.so` against a modified GMP). Stripping `.a` archives from a pruned `44 MiB` OCI image is permitted only if the Corresponding Application Code (or Lean `v4.35.0` full source + build scripts) is conveyed via GPL-3.0 §6(d).
   - **§4(e):** Provide Installation Information only if conveying a User Product under GPL-3.0 §6 (not triggered for standard server/developer OCI images or tarballs).
   - **§5 (Combined Libraries):** If `libleanshared.so` is conveyed as a library rather than solely as part of an Application, accompany with an uncombined copy of GMP (`libgmp.a` or source) and prominent notice.
3. **Eliminating the §4(d)(0) relinking obligation:** Two clean engineering exits exist: (a) build Lean `v4.35.0` from source with `-DUSE_GMP=ON` linked dynamically against `libgmp.so.10` (satisfying **LGPL-3.0 §4(d)(1)** while keeping §4(a)–(b) notices and GMP source offer for the shipped `libgmp.so.10`), or (b) exclude Lean entirely from the distributed verifier artifact (e.g., pure-Rust Option 2 + `nanoda_bin`, which carries `0` GMP symbols).

## Boundaries

- **Known not to apply:**
  - LGPL-3.0 §4(d)(1) does not apply to upstream Lean `v4.35.0`'s prebuilt `libleanshared.so`, `bin/lean4lean`, or `bin/leanchecker-paranoid` because `libgmp.a` is statically linked.
  - Profile C (`Init`-51 without `.olean.private`) does not compile legacy non-`module` specs (`59/74` specs in the current repositories); migrating specs to `module` + `public import` is required to unlock the `4.17 MiB` `zstd -19` `Init` floor.
  - Bit-for-bit `.olean` and `leanexport` determinism does not hold under `-DElab.async=true`.
- **Not examined:**
  - `macOS` (`aarch64-apple-darwin`) and `Windows` Lean `v4.35.0` binary distributions (their `libgmp` linkage and `libleanshared` sizes were not inspected).
  - Rebuilding Lean `v4.35.0` from source with dynamic `libgmp.so.10` or LTO/strip size reductions on `libleanshared.so`.
  - Proof-module (`Proof.lean`) `Init` import closures (this study measured specification elaboration + `Trusted.MirSemantics` only; proof modules importing `theory/` or `Init.Omega` / `Std` will have a strictly larger `Init`/`Std` closure).
  - Formal legal advice: Section 4.3 summarizes the textual requirements of LGPL-3.0 §§4–5 and GPL-3.0 §6 as applied to the observed ELF linkage; production redistribution policies should be confirmed with legal counsel.
- **Unknown:**
  - Whether a future Lean `4.x` release will decouple `Init.Data.Nat.Div.Basic` from `Init.WFTactics` or allow `lean --setup` to skip `.ir` for `noncomputable`-only spec modules without failing on `List.replicateTR._redArg`.

## Evidence

- **Upstream subjects & binary digests (`observed_at: 2026-12-11`):**
  - `leanprover/lean4` `v4.35.0` (`eb6cafb7290e8bd5f2937522d8d804f58f02bafc`, `x86_64-unknown-linux-gnu`, Release):
    - `bin/lean`: `9,024 B`, SHA-256 `bf8d54e4714cc4b03d3f6bb34c83b7202b87e49c8bfcbff6895c085bb90ceb38`
    - `bin/leanexport` (`lean4export 3.1.0`): `700,728 B`, SHA-256 `f6a6483d518a11b323c28b9bac176d2220df0e9fc3230833815db9586669c074`
    - `lib/lean/libleanshared.so`: `231,113,560 B`, SHA-256 `efef27df56f2197139afe12f1a2b63913a05f1aba81ce88824c44100431ed8c4`
    - `lib/libgmp.a` (`GNU GMP 6.3.0`): `1,668,288 B`, SHA-256 `e104f4f49980de8dc81f407ea0a28719ddedeb1da62f27fc6404a31c4587cf8b`
    - Inspected sources: `src/lean/LeanExport.lean`, `src/lean/LeanExport/Basic.lean`, `src/lean/Lean/Setup.lean` (`lines 69–219`), `src/lean/Lean/Environment.lean` (`lines 2140–2328`), `LICENSES` (`lines 1175–1343`).
  - `google/zerocopy@d633d6be90c9699564b24e856b1d51b4bcbe8f47`: `19` specification files under `zerocopy/proofs/` (`01` through `29`) and `anneal/trusted/lean/Trusted/` (`32` modules total; `21` in `Trusted.MirSemantics` closure).
  - `google/anneal@05c55059cca9179c9baf5210f372acf58c834e87`: `56` specification files (`32` under `tests/cargo-anneal/tests/fixtures/`, `21` under `tests/corpora/`, `1` under `tools/anneal-statement/tests/fixtures/`, `2` under `trusted/cargo-anneal/assets/`), `trusted/lean/Trusted/` (`35` modules total; `29` in `Trusted.MirSemantics` closure), `trusted/anneal-lean-host/src/stage.rs` (`lines 480–630`), and `tools/anneal-spec/README.md`.
- **Preserved standalone support artifacts in this package:**
  - `support/canonical_kernel_printer.py`: deterministic canonical kernel-`Expr` pretty-printer for `lean4export 3.1.0` NDJSON (`--mode raw|sugar`, `--prefix`, `--exclude-prefix`, `--stats-json`), producing the benchmark numbers and specimens in Finding 2.
  - `support/probe_sysroot_floor_and_determinism.py`: standalone revalidation harness that computes the exact `lean --deps-json` `Init` closure, copies an isolated pruned sysroot into a temporary directory, proves `lean -j1 -DElab.async=false --setup` compilation of `Trusted` + a target spec, verifies bit-for-bit `.olean` and `leanexport` NDJSON determinism across distinct checkout directory lengths and concurrency levels, and audits `libleanshared.so` / `bin/lean` for `libgmp` linkage.

## Revalidation

1. **Re-verify canonical kernel printing and expansion ratios on any new `lean4export 3.1.0` NDJSON export:**
   ```sh
   LEAN_SYSROOT=/path/to/lean-v4.35.0 LEAN_PATH=/tmp/spec_build:/tmp/trusted_lib \
     /path/to/lean-v4.35.0/bin/leanexport Spec -- Spec.specs > /tmp/spec.ndjson
   python3 support/canonical_kernel_printer.py /tmp/spec.ndjson --mode sugar --prefix Spec --stats-json
   python3 support/canonical_kernel_printer.py /tmp/spec.ndjson --mode raw --prefix Spec --stats-json
   ```
2. **Re-verify minimal pruned sysroot closure, isolated `--setup` compilation, bit-for-bit determinism, and `libgmp` linkage on a new Lean toolchain or `Trusted` revision:**
   ```sh
   python3 support/probe_sysroot_floor_and_determinism.py \
     --lean-sysroot /path/to/lean-v4.35.0 \
     --trusted-lean /path/to/trusted/lean \
     --spec /path/to/Spec.lean \
     --spec-module Spec \
     --spec-export-root Spec.specs
   ```
   A pass establishes `pruned_compile_verified: true`, `olean_bit_for_bit_identical: true`, `ndjson_bit_for_bit_identical: true`, exact `init_closure_modules`, and `libgmp_audit.libleanshared.so.{needed_libgmp,defined_gmp_dynsyms}` for the tested toolchain and spec.
3. **Re-verify `libgmp` linkage and `LICENSES` on any future Lean release archive (zero compilation required):**
   ```sh
   readelf -d /path/to/lean/lib/lean/libleanshared.so | grep NEEDED
   nm -D /path/to/lean/lib/lean/libleanshared.so | grep -E ' [A-Za-z] __gmp' | awk '{print $2}' | sort | uniq -c
   grep -in "GNU GENERAL PUBLIC LICENSE" /path/to/lean/LICENSES /path/to/lean/LICENSE
   ```
4. **Re-verify Option 2 DSL coverage** only when substantial new specification families are added to `zerocopy/proofs/` or `google/anneal`: re-run a grep/AST scan for `Nat.rec`, `brecOn`, `Fin`, `List.replicate`/`List.reverse`, `structure`/`inductive`, and non-`Trusted` imports across the updated spec directory.
