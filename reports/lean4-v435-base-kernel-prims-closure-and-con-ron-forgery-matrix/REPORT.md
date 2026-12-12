# Lean 4 (`v4.35.0`) `BaseKernelPrims` Closure Reconciliation, Exhaustive `con-ron --verified` Forgery Matrix, and Exact `Init-51` Algebraic Name-Tree Pinning

## Summary

Direct parsing of all `19/19` real `google/zerocopy@d633d6be` specification exports, `18/18` compiled `google/zerocopy` full proof cones (`Proof.verify`), `55/55` `google/anneal@05c55059` specification exports, and Lean `v4.35.0` (`eb6cafb7`) `Init-51` (`8,076` constants), combined with a `65`-case empirical `con-ron --verified` adversarial forgery matrix across both bundled `dd8d8218` and upstream `master` `cc268a98`, establishes three results:

1. **Exact disjoint reconciliation of `BaseKernelPrims` (`37/558`) vs. spec-used `Init` (`133/782`) vs. full spec-statement imports (`295/2,730` and `351/2,751`) vs. proof-only declarations (`2,797`):** Earlier closure figures differed solely by which layer and counting unit (constants vs. whole-inductive NDJSON records) they measured. Across all `19/19` `google/zerocopy` specification exports and `18/18` compiled `Proof.verify` statement cones, the non-spec/non-captured/non-expected theorem-statement declarations partition cleanly into disjoint sets (`[source]` + `[execution]`):
   - **(a) Kernel-special-cased roots (`BaseKernelPrims`):** `37` roots close to **`558` constants (`458` NDJSON records)** in full Lean `v4.35.0` `Init`, or **`555` constants (`455` records)** inside the `51`-module `Init-51` floor (the exact `3`-constant difference is `Nat.gcd`, `Nat.gcd._unary`, and `_private.Init.Data.Nat.Gcd.0.Nat.gcd._unary._proof_1`). Of those `555`, `543` appear in real `zerocopy` specs and `12` are unused in spec statements (`Nonempty`, `Empty`, `Quot`, `Classical.choice`, `eagerReduce`).
   - **(b) Remaining `Init`/Prelude declarations referenced by real `zerocopy` specs:** Real `zerocopy` specs directly reference **`133` `Init`/Prelude roots** (`89` inside `BaseKernelPrims` + **`44` outside `BaseKernelPrims`** such as `Int`, `Option`, `Prod`, `Except`, `UInt64`, `List.ctorIdx`, `Nat.hasNotBit`, `instDecidableEqBitVec`, `instDecidableEqString`), closing to **`680` constants (`555` records)** from spec-direct `Init` roots alone and **`782` `Init`/Prelude constants** total (`543` in `BaseKernelPrims` + **`239` outside `BaseKernelPrims`**) when including the `102` `Init` constants pulled transitively via `Trusted.*`. All **`782/782` (`100%`)** lie inside `Init-51` (`0` missing), and the `18/18` `Proof.verify` statement cones use the **exact same `782`** `Init` constants (`0` symmetric difference).
   - **(c) First-party `Trusted.*` closure:** `162` direct roots / **`1,948` constants** across the `19` spec exports (`295` direct roots / **`2,730` non-spec constants** total with `Init`), and `218` direct roots / **`1,969` constants** across the `18` `Proof.verify` statement cones (`351` direct roots / **`2,751` non-spec constants** total, adding `21` `Trusted.Framework.Bridge` / `UnitTheorem*` constants).
   - **(d) Proof-only declarations:** Across the `18` full proof cones (`6,089` unique constants total), **`2,797` constants (`45.9%`)** are reachable *only* from `Proof.verify` proof values and never from theorem statements (`1,622` `_private.*`, `509` `Anneal.*`, `223` `Proof.*`, `147` `Nat.*` lemmas, `132` `Trusted.*` proof helpers, `164` other `Init`/`Lean` lemmas).
2. **`con-ron --verified` proves logical consistency (`no_False_declaration`), NOT statement-meaning fidelity — empirically accepting `27` forged prelude/spec types (`rc=0`) while rejecting all structural soundness exploits (`rc=1`/`rc=2`):** Across `65` compiled/crafted `lean4export 3.1.0` NDJSON cases (`[execution]`):
   - **Protected by `con-ron --verified` (both `dd8d8218` and `cc268a98`):** Forged `Nat`, `False`, `Eq`, `Empty`, `And` (`rc=1`), all `15` structural/pin `Nat` ops (`Nat.pred`, `Nat.add`..`Nat.shiftRight`, `rc=2`), forged `Iff` *when `propext` is present* (`rc=2`), forged `Nonempty` *when `Classical.choice` is present* (`rc=2`), forged `String` *with a `strVal` literal* (`rc=2`), plus **100% of structural kernel exploits**: non-strictly-positive inductive, forged `k = true` on `Bool`/`MyBool`/`PropBox`, `Expr.proj` `Prop`-to-`Type`, duplicate declaration names, invalid `imax` `Prop`-collapse, and a `2^30` rightmost-leaf DAG mismatch (`rc=1` on all). A `9,016`-byte Church `2^26` beta-reduction bomb exits non-zero cleanly on both (`dd8d8218`: `rc=3` `fuel exhausted: whnfCore` in `0.21 s`; `cc268a98`: `rc=-6` `SIGABRT` stack overflow under `8 MiB` stack in `2.07 s`), while a `2^60` shared-DAG equality verifies in `45–54 ms`.
   - **ACCEPTED (`rc=0`) by `con-ron --verified` (statement-meaning forgeries & empty streams):** Empty `0`-byte streams and meta-only `0`-decl streams (`rc=0`), **forged `Bool`** (swapped `true`/`false`, 1-ctor `Bool`, and 3-ctor `Bool`, all `rc=0`!), **fieldless `Iff`** (`True ↔ False` without `propext`, `rc=0`), **fieldless `Nonempty`** (`Nonempty False` without `Classical.choice`, `rc=0`), `0`-ctor `True`, `Or`, `Not`, `Exists`, `HEq`, `Decidable`, `BitVec`, `UInt8`/`16`/`32`/`64`/`USize`, `Int`, `Option`, `List`, `Fin` (proving `Fin 0` inhabited), `Subtype` (proving `{n : Nat // False}` inhabited), `Prod`, `Sum`, `Char`, `Nat.log2`, and (on bundled `dd8d8218` only) `0`-field `String` without `strVal` (`cc268a98` declines `0`-field `String` at `rc=2`).
3. **Fail-closed pinning of `Init-51 ∪ BaseKernelPrims` (`8,079` constants) by algebraic `Name`-tree identity closes `50/50` (`100%`) statement-meaning forgeries at `291 KiB` `zstd -19` and `< 8.1 ms` lookup latency with `0` false rejections across all `19/19` `zerocopy` specs and `18/18` proof cones:** Compact SHA-256 pin tables keyed by exact algebraic `Name` trees (defeating `Name.str (.str .anonymous "A.B") "C"` vs. `A.B.C` dot-join collisions) measure **`994,540` B raw (`298,218` B `zstd -19`)** for all `8,076` `Init-51` constants (`17.47 MiB` raw / `1.85 MiB` `zstd -19` as full NDJSON), **`89,407` B (`26,918` B `zstd -19`)** for `Dom_zc_init` (`782` constants), and **`379,639` B (`91,952` B `zstd -19`)** for `Dom_zc_full` (`2,730` `Init` + `Trusted.*` constants). Pinning `BaseKernelPrims` alone (`558` constants) misses `9/50` forged types (including `UInt64`, `Int`, `Option`, `Prod`, all used directly in `zerocopy` specs), whereas fail-closed pinning of `Init-51 ∪ BaseKernelPrims` rejects `50/50` (`49` by direct digest mismatch + `1` `Nat.log2` as an unpinned statement import) with **`0` false rejections** under `Expr.equal` on `Expr.equal`-exported streams (`6/6` `zerocopy` benchmarks) and **`0` false rejections** under `Expr.eqv` across all `19/19` `zerocopy` specs, `18/18` stock-exported `zerocopy` proof cones, and `54/55` `anneal` specs (only `starnix/proof/Spec.lean` pulls `173` `Init` constants outside `Init-51` for `BitVec.and` and `Init.Omega`) (`[execution]`).

## Applicability

- **Examined subjects and relationships:**
  - `leanprover/lean4` `v4.35.0` (`eb6cafb7290e8bd5f2937522d8d804f58f02bafc`, Linux `x86_64`): `lean`, `leanexport 3.1.0` (both stock `Expr.eqv` and `Expr.equal`-patched exports), full `Init`, and the `51`-module `Init-51` floor (`8,076` constants across `7,462` NDJSON records).
  - `leanprover/con-ron@dd8d8218892c871276b1e569d3decbb368bba1b6` (bundled in Lean `v4.35.0`, `mimalloc`) compared head-to-head against upstream `master` `leanprover/con-ron@cc268a983e189e86385df0c671c4c494a9bf8eb8` (built with `--no-default-features`, glibc system allocator), both invoked with `--verified --jobs=1`.
  - `google/zerocopy` `v0.8.66` (`d633d6be90c9699564b24e856b1d51b4bcbe8f47`): all `19/19` production specification NDJSON exports under `zerocopy/proofs/` and all `18/18` Lean `v4.35.0`-compilable full `Proof.verify` proof-cone NDJSON exports (excluding `05_layout_add_scaled_metadata`, which hits a Lean `v4.35.0` kernel deep-recursion regression prior to export; its spec NDJSON is included in the `19/19` spec union).
  - `google/anneal` (`05c55059cca9179c9baf5210f372acf58c834e87`): all `55/55` standalone-compilable specification NDJSON exports.
- **Relation to prior corpus reports:** Extends `lean4-v435-real-spec-ast-census-anti-vacuity-and-base-kernel-prims` (which introduced the `37`-root / `558`-constant `BaseKernelPrims` cone and `4` negative controls), `lean4-v435-con-ron-deriving-ord-pins-and-zerocopy-19-cone-matrix` (which benchmarked `con-ron` on `18/18` `zerocopy` proof cones), and `lean4-v435-matcher-folding-canonical-printer-and-init51-typeclass-closure` (which established `Init-51` and `Expr.equal` hash-consing). This report reconciles all declaration-closure counts, expands the `con-ron --verified` forgery audit to all `65` primitive/prelude/structural vectors, and quantifies exact pinning cost and completeness.

## Findings

### 1. Complete Disjoint Partition and Reconciliation of `BaseKernelPrims` vs. `zerocopy` Cones

Basis: `source` (`lean4@eb6cafb7`, `con-ron@cc268a98`) + `execution` (direct NDJSON graph parsing across `init51_equal.ndjson`, `base37_full_init.ndjson`, `19/19` `zerocopy` spec NDJSONs, `18/18` `zerocopy` full `Proof.verify` NDJSONs, and `55/55` `anneal` spec NDJSONs).

#### 1.1 Exact Four-Way Partition and Reconciliation of Prior Closure Counts

Prior estimates (`37/558` vs. `~132/614` vs. `~305/2,724`) were not contradictory; they measured four distinct layers of the Lean `v4.35.0` dependency graph and mixed **individual constants** (counting `ind`, `ctor`, and `rec` separately) with **NDJSON declaration records** (where each mutual `inductive` block is one record):

| Partition Layer | Direct Roots | Individual Constants | NDJSON Records | Exact Membership / Relationship |
| :--- | ---: | ---: | ---: | :--- |
| **(a) `BaseKernelPrims` (full `Init`)** | **`37`** | **`558`** | `458` | Exact union of Lean `v4.35.0` / `con-ron` / `nanoda_bin` kernel-special-cased roots (`48` `ind`, `52` `ctor`, `48` `rec`, `4` `quot`, `3` `axiom`, `268` `def`, `135` `thm`). |
| **(a') `BaseKernelPrims ∩ Init-51`** | `36` | **`555`** | `455` | Excludes only the `3` `Init.Data.Nat.Gcd` constants (`Nat.gcd`, `Nat.gcd._unary`, `_private...Nat.gcd._unary._proof_1`); **`543`** used in `19/19` `zerocopy` specs, `12` unused (`Nonempty`, `Empty`, `Quot`, `Classical.choice`, `eagerReduce`). |
| **(b1) Spec-direct `Init` roots (`19` `zc` specs)** | **`133`** | **`680`** | `555` | `89` direct roots inside `BaseKernelPrims` + **`44` outside `BaseKernelPrims`**. Transitive closure within `Init-51` excluding `Trusted.*`-only pulls. |
| **(b2) Full `Init`/Prelude in `19` `zc` specs & `18` `Proof.verify` stmts** | **`133`** (spec) | **`782`** | — | `680` spec-direct + **`102`** `Init` constants pulled transitively via `Trusted.*`. Disjoint split: **`543` in `BaseKernelPrims` + `239` outside `BaseKernelPrims`**. **`0` missing from `Init-51`** (`782/782` = `100%`). Identical across `19` spec NDJSONs and `18` `Proof.verify` statement cones (`0` symmetric diff). |
| **(c1) `Trusted.*` in `19` `zc` specs** | **`162`** | **`1,948`** | — | First-party `Trusted.MirAst`, `Trusted.MirModel`, `Trusted.MirSemantics.*` reachable from `Spec.*`. Combined with (b2): **`295` direct roots / `2,730` non-spec constants**. |
| **(c2) `Trusted.*` in `18` `Proof.verify` stmts** | **`218`** | **`1,969`** | — | Adds `21` `Trusted.Framework.Bridge` / `UnitTheorem*` constants from `Expected.claim`. Combined with (b2): **`351` direct roots / `2,751` non-spec statement constants** (plus `292` `Spec`/`Specs` and `248` `Captured`/`Expected` = `3,291` total statement-cone constants). |
| **(d) Proof-only constants (`18` `zc` proof cones)** | — | **`2,797`** | — | Reachable *only* from `Proof.verify` proof values (`45.9%` of the `6,089` unique constants across `18` cones): `1,622` `_private.*`, `509` `Anneal.*`, `223` `Proof.*`, `147` `Nat.*` lemmas, `132` `Trusted.*` proof helpers, `27` `Lean.*`, `137` other `Init` lemmas. |
| **Combined `74` specs (`19` `zc` + `55` `anneal`)** | `414` (`155` `Init` + `259` `Trusted`) | `4,179` (`1,235` `Init` + `2,944` `Trusted`) | — | `73/74` specs (`19/19` `zc`, `54/55` `anneal`) have `0` `Init` constants outside `Init-51`; only `starnix/proof/Spec.lean` pulls `173` additional `Init` constants (`BitVec.and`, `Init.Omega` / `Nat.Internal.Linear.*`, `Lean.RArray`). |

#### 1.2 Complete List of All `44` Non-`BaseKernelPrims` Direct `Init`/Prelude Roots Referenced by Real `google/zerocopy` Specs

Of the `133` direct `Init`/Prelude roots referenced by the `19/19` `zerocopy` specifications, `89` already belong to the `BaseKernelPrims` cone (`And`, `BEq.beq`, `BitVec`, `BitVec.ofNat`, `BitVec.toNat`, `Bool`, `Bool.{and,false,not,or,true}`, `Char`, `Eq`, `Eq.refl`, `Exists`, `False`, `Fin`, `Fin.{mk,val}`, `HAdd.hAdd`, `HDiv.hDiv`, `HMod.hMod`, `HMul.hMul`, `HPow.hPow`, `HSub.hSub`, `Iff`, `LE.le`, `LT.lt`, `List`, `List.{below,brecOn,casesOn,cons,map,nil,rec}`, `Nat`, `Nat.{below,beq,ble,brecOn,casesOn,decLt,instDiv,instMod,land,lor,mod,ne_of_beq_eq_false,pow,rec,shiftLeft,shiftRight,succ,xor,zero_lt_succ}`, `Ne`, `Not`, `OfNat.ofNat`, `Or`, `PProd`, `PUnit`, `PUnit.unit`, `String`, `True`, `UInt8`, `UInt8.ofNat`, `Unit`, `Unit.unit`, `bne`, `dite`, `instAddNat`, `instBEqOfDecidableEq`, `instDecidableEqBool`, `instDecidableEqNat`, `instHAdd`, `instHDiv`, `instHMod`, `instHMul`, `instHPow`, `instHSub`, `instLENat`, `instLTNat`, `instMulNat`, `instNatPowNat`, `instOfNatNat`, `instPowNat`, `instSubNat`, `ite`), and the remaining **`44` external `Init` roots** are:

- **Integers & Fixed-Width Bitvectors (`11`):** `Int`, `Int.instAdd`, `Int.instLEInt`, `Int.instMul`, `BitVec.instAdd`, `BitVec.instOfNat`, `BitVec.instSub`, `UInt64`, `UInt64.ofNat`, `UInt64.toNat`, `UInt8.instOfNat`, `UInt8.toNat` (note `UInt8` itself is pulled transitively into `BaseKernelPrims` via `String`/`ByteArray`, while `UInt8.toNat` and `UInt8.instOfNat` are outside). *(Count: `12` including `UInt8.toNat`.)*
- **Containers, Pairs & Sums (`19`):** `Except`, `Except.casesOn`, `Except.error`, `Except.ok`, `Option`, `Option.casesOn`, `Option.none`, `Option.some`, `Prod`, `Prod.casesOn`, `Prod.fst`, `Prod.mk`, `Prod.snd`, `List.ctorIdx`, `List.drop`, `List.foldl`, `List.instAppend`, `List.instMembership`, `List.length`, `List.replicate`, `List.reverse`, `List.take`, `HAppend.hAppend`, `Membership.mem`, `instHAppendOfAppend`. *(Count: `25`.)*
- **Match Compilation, Decidability & Generic Instances (`7`):** `Eq.ndrec_symm`, `Nat.hasNotBit`, `Nat.succ_lt_succ`, `instDecidableEqBitVec`, `instDecidableEqString`, `instLEBitVec`, `instOfNat`.

*(Total: `12 + 25 + 7 = 44` external `Init` direct roots.)*

#### 1.3 Per-Unit Statement-vs.-Proof Partition Across All `18/18` Compiled `google/zerocopy` Proof Cones

| `zerocopy/proofs/` Unit (`Proof.verify`) | Total Consts (`Recs`) | Stmt Cone (`Spec` + `Cap/Exp` + `Trusted` + `Init`) | Proof-Only Consts |
| :--- | ---: | ---: | ---: |
| `01_usize_pointer_metadata` | `2,030` (`1,544`) | `1,766` (`19` + `4` + `1,024` + `719`) | `263` |
| `02_unit_pointer_metadata` | `2,048` (`1,558`) | `1,757` (`10` + `4` + `1,024` + `719`) | `290` |
| `03_macros_unsafe` | `1,991` (`1,505`) | `1,749` (`4` + `3` + `1,023` + `719`) | `241` |
| `04_substantive_and_frombytes_markers` | `2,089` (`1,607`) | `1,715` (`16` + `11` + `971` + `717`) | `373` |
| `05_sharded_tryfrombytes` | `2,459` (`1,967`) | `1,751` (`34` + `29` + `971` + `717`) | `707` |
| `06_byte_slice_into_byte_slice` (v2) | `3,250` (`2,737`) | `2,588` (`9` + `5` + `1,837` + `737`) | `661` |
| `08_byte_slice_split_at_unchecked` (v2) | `3,132` (`2,619`) | `2,616` (`13` + `3` + `1,836` + `764`) | `515` |
| `10_byteorder_endian_wrappers` | `2,600` (`2,113`) | `1,907` (`12` + `199` + `971` + `725`) | `692` |
| `11_primitive_bit_validity` | `2,434` (`1,947`) | `1,795` (`13` + `86` + `971` + `725`) | `638` |
| `12_nonzero_niche_bit_validity` | `2,540` (`2,053`) | `1,813` (`15` + `102` + `971` + `725`) | `726` |
| `13_float_str_and_atomic_bit_validity` | `2,731` (`2,228`) | `1,843` (`60` + `71` + `980` + `732`) | `887` |
| `14_known_layout_and_dst_layout` | `2,672` (`2,171`) | `1,792` (`43` + `48` + `971` + `730`) | `879` |
| `15_generic_wrapper_and_array_markers` | `2,640` (`2,153`) | `1,846` (`46` + `102` + `971` + `727`) | `793` |
| `16_enum_impls_and_pointer_to_metadata` (v2) | `3,067` (`2,554`) | `2,625` (`28` + `23` + `1,837` + `737`) | `441` |
| `17_slice_array_ref_tuple_instantiations` (v2) | `2,960` (`2,451`) | `2,616` (`12` + `30` + `1,837` + `737`) | `343` |
| `18_must_use_profile_v2_identities` (v2) | `3,045` (`2,532`) | `2,599` (`11` + `14` + `1,837` + `737`) | `445` |
| `19_must_use_profile_v2_aggregates` (v2) | `3,065` (`2,552`) | `2,603` (`11` + `18` + `1,837` + `737`) | `461` |
| `29_array_metadata_and_trailing_slice_bounds` (v2) | `2,976` (`2,467`) | `2,624` (`22` + `28` + `1,837` + `737`) | `351` |
| **Deduplicated Union (`18` cones)** | **`6,089`** | **`3,291`** (`292` + `248` + `1,969` + `782`) | **`2,797`** |

---

### 2. Exhaustive `con-ron --verified` Adversarial Forgery Matrix (65 Cases Across `dd8d8218` and `cc268a98`)

Basis: `source` (`con-ron@cc268a98:crates/con-ron-core/src/arena/{pins.rs,std_axioms.rs,decl_check.rs:486-640}`) + `execution` (`support/probe_base_prims_forgery_and_pins.py`, compiling every forged-type case in `prelude`-only Lean `v4.35.0` so every stream is genuine `lean4export 3.1.0` NDJSON).

#### 2.1 Forged Kernel/Prelude Primitives and Spec Data Types (`51` Compiled Cases)

| Category | Forged Target(s) | Exact Forged Definition / Theorem Claimed | `con-ron@dd8d8218 --verified` | `con-ron@cc268a98 --verified` | Caught by `Init-51 ∪ Base37` Pin? |
| :--- | :--- | :--- | :--- | :--- | :--- |
| **Control** | `control_clean` | Standard `Eq Nat.zero Nat.zero` | `rc=0` (`3` decls) | `rc=0` (`3` decls) | Clean (`0` diff) |
| **Reserved Basis (`5`)** | `Nat` (`1`-ctor), `False` (`1`-ctor), `Eq` (universal `Eq a b`), `Empty` (`1`-ctor), `And` (`0`-field & `3`-field) | Re-declares reserved basis inductive | **`rc=1`** (`reserved basis name` / `` `And` must be standard ``) | **`rc=1`** (identical) | **YES** (`6/6`) |
| **Structural `Nat` Ops (`7`)** | `Nat.pred`, `Nat.add`, `Nat.sub`, `Nat.mul`, `Nat.pow`, `Nat.beq`, `Nat.ble` | Constant `0` / `false` body | **`rc=2`** (`nonstandard structural Nat operation`) | **`rc=2`** (identical) | **YES** (`7/7`) |
| **Pin-Certified `Nat` Ops (`8`)** | `Nat.gcd`, `Nat.div`, `Nat.mod`, `Nat.land`, `Nat.lor`, `Nat.xor`, `Nat.shiftLeft`, `Nat.shiftRight` | Constant `0` body | **`rc=2`** (`unsupported Nat.div/mod environment`) | **`rc=2`** (identical) | **YES** (`8/8`; `Nat.gcd` via `Base37`) |
| **Unpinned `Nat` Op (`1`)** | `Nat.log2` | Constant `0` body | **`rc=0` (ACCEPTED!)** | **`rc=0` (ACCEPTED!)** | **YES** (unpinned import reject) |
| **Forged `Bool` (`3`)** | `Bool` swapped (`true \| false`), `1`-ctor `Bool.only`, `3`-ctor `Bool.third` | Alters `Bool` constructors (no `Nat.beq`/`ble` in stream) | **`rc=0` (ACCEPTED!)** | **`rc=0` (ACCEPTED!)** | **YES** (`3/3`) |
| **Forged `Iff` (`2`)** | Fieldless `Iff.intro` **without `propext`** → `True ↔ False` | Proves `Iff True False` (`0` axioms) | **`rc=0` (ACCEPTED!)** | **`rc=0` (ACCEPTED!)** | **YES** (`Iff` mismatch) |
| | Fieldless `Iff.intro` **with `propext`** → `False` | Triggers `std_axiom_ok_propext` (`decl_check.rs:526`) | **`rc=2`** (`standard axiom shape mismatch`) | **`rc=2`** (identical) | **YES** (`Iff` mismatch) |
| **Forged `Nonempty` (`2`)** | Fieldless `Nonempty.intro` **without `Classical.choice`** → `Nonempty False` | Proves `Nonempty False` (`0` axioms) | **`rc=0` (ACCEPTED!)** | **`rc=0` (ACCEPTED!)** | **YES** (`Nonempty` mismatch) |
| | Fieldless `Nonempty.intro` **with `Classical.choice`** → `False` | Triggers `std_axiom_ok_choice` (`decl_check.rs:590`) | **`rc=2`** (`standard axiom shape mismatch`) | **`rc=2`** (identical) | **YES** (`Nonempty` mismatch) |
| **Forged `True` & Logic (`6`)** | `True` (`0`-ctor), `Or` (`0`-field `inl` → `False ∨ False`), `Not := True` (→ `¬ True`), `Exists` (`0`-field → `∃ _ : False, False`), `HEq` (universal `HEq false true`), `Decidable` (fake `isTrue` → `Decidable False`) | Trivializes logical connectives (`0` axioms) | **`rc=0` (ALL `6/6` ACCEPTED!)** | **`rc=0` (ALL `6/6` ACCEPTED!)** | **YES** (`6/6`) |
| **Forged Spec Data Types (`16`)** | `BitVec`, `UInt8`, `UInt16`, `UInt32`, `UInt64`, `USize` (trivial `0`-field + `toNat := 0`), `Int` (`1`-ctor), `Option` (`1`-ctor), `List` (`1`-ctor, no `strVal`), `Fin` (no `isLt` → `Fin 0` inhabited), `Subtype` (no proof → `{n // False}` inhabited), `Prod` (drops `snd`), `Sum` (`1`-ctor), `Char` (no `valid`, no `strVal`) | Collapses Rust/Lean spec value types (`0` axioms) | **`rc=0` (ALL `14/14` ACCEPTED!)** | **`rc=0` (ALL `14/14` ACCEPTED!)** | **YES** (`14/14`) |
| **Forged `String` (`2`)** | `0`-field `String` **without `strVal`** | `inductive String \| mk` (`0` string literals) | **`rc=0` (ACCEPTED!)** | **`rc=2`** (`unsupported String environment`) | **YES** (`String` mismatch) |
| | `0`-field `String` **with `strVal` `"hi"`** | `def badStrLit : String := "hi"` | **`rc=2`** (`string literals before String`) | **`rc=2`** (`unsupported String environment`) | **YES** (`String` mismatch) |

**Architectural root cause of the `rc=0` acceptances:** `con-ron --verified` proves `ConRon.Capstone.no_False_declaration` (existence of a set-theoretic model for every accepted environment, so no stream can derive `False` from standard axioms or kernel reductions). Because a stream defining `inductive Bool | only` or `inductive Iff (a b : Prop) : Prop | intro` (without `propext`) or `inductive Fin (n : Nat) | mk (val : Nat)` is *logically consistent*, `con-ron` only guards `Iff` when `propext` is installed (`std_axiom_ok_propext`), `Nonempty` when `Classical.choice` is installed (`std_axiom_ok_choice`), `Bool` when `Nat.beq`/`Nat.ble` are checked, and (in `cc268a98` via `pins.rs:221-262`) `String`/`ByteArray` when `String` is installed. `con-ron` alone therefore **cannot** guarantee that a proved theorem statement `T` preserves the intended meaning of `Bool`, `Iff`, `Nonempty`, `Or`, `Not`, `Exists`, `BitVec`, `UInt*`, `Int`, `Option`, `List`, `Fin`, `Subtype`, `Prod`, `Sum`, `Char`, `Decidable`, or `HEq`.

#### 2.2 Empty Streams, Structural Export Forgeries, and `< 50 KB` DAG/Resource Bombs (`14` Cases)

| Structural / Resource Vector | Size (B) | `con-ron@dd8d8218 --verified` | `con-ron@cc268a98 --verified` | Security Disposition |
| :--- | ---: | :--- | :--- | :--- |
| `struct_empty_0bytes` (empty `0`-byte file) | `0` | **`rc=0`** (`accepted 0 declarations`) | **`rc=0`** (`accepted 0 declarations`) | Caller **must** verify target theorem exists in stream! |
| `struct_meta_only_0decls` (metadata header only) | `173` | **`rc=0`** (`accepted 0 declarations`) | **`rc=0`** (`accepted 0 declarations`) | Caller **must** verify target theorem exists in stream! |
| `struct_duplicate_def` (duplicate `def myDup`) | `6,439` | **`rc=1`** (`duplicate declaration`) | **`rc=1`** (`duplicate declaration`) | Blocked by `con-ron` |
| `struct_forged_isK_on_Bool` (`k: true` on `Bool.rec`) | `2,383` | **`rc=1`** (`recursor Bool.rec declares k := true`) | **`rc=1`** (`recursor declares k`) | Blocked by `con-ron` |
| `struct_forged_isK_on_MyBool` (`k: true` on `MyBool.rec`) | `2,375` | **`rc=1`** (`recursor MyBool.rec declares k := true`) | **`rc=1`** (`recursor declares k`) | Blocked by `con-ron` |
| `struct_forged_isK_on_PropBox` (`k: true` ONLY on `PropBox.rec`) | `3,955` | **`rc=1`** (`recursor PropBox.rec declares k := true; ... not K-like`) | **`rc=1`** (`recursor declares k ... [at inductive PropBox]`) | Blocked by `con-ron` |
| `struct_proj_prop_to_type` (`Expr.proj` `PropBox → MyBool`) | `4,438` | **`rc=1`** (`projection from a propositional structure must be a proposition`) | **`rc=1`** (identical) | Blocked by `con-ron` |
| `struct_non_positive_inductive` (`Bad : (Bad → MyFalse) → Bad`) | `4,293` | **`rc=1`** (`nested positivity: non positive occurrence`) | **`rc=1`** (identical) | Blocked by `con-ron` |
| `struct_imax_valid_zero` (`imax u 0 = 0`, valid control) | `4,502` | `rc=0` (`accepted 3 declarations`) | `rc=0` (`accepted 3 declarations`) | Valid `imax` reduction |
| `struct_imax_forged_prop_collapse` (`imax u 1` forged to `Sort 0`) | `1,250` | **`rc=1`** (`type mismatch in def`) | **`rc=1`** (`type mismatch in def`) | Blocked by `con-ron` |
| `bomb_dag_2p60_valid` (`2^60` shared `opqPair` DAG, valid `refl`) | `11,170` | `rc=0` (`0.045 s`) | `rc=0` (`0.054 s`) | DAG sharing preserved (`O(depth)`) |
| `bomb_dag_mismatch_2p30` (`2^30` DAG, single rightmost leaf `tt` vs. `ff`) | `11,212` | **`rc=1`** (`0.045 s`, `type mismatch in thm`) | **`rc=1`** (`0.056 s`, `type mismatch in thm`) | Clean `rc=1` rejection |
| `bomb_church_2p26_rlimit` (`9 KB` Church `2^26` beta-reduction bomb, `RLIMIT_CPU=2s`, `RLIMIT_STACK=8 MiB`) | `9,016` | **`rc=3`** (`0.206 s`, `error: fuel exhausted: whnfCore`) | **`rc=-6`** (`2.066 s`, `SIGABRT`: `fatal runtime error: stack overflow`) | Non-zero exit on both (`dd8d` hits fuel guard cleanly; `cc268` hits stack overflow) |

---

### 3. Exact Pinning Cost, Algebraic `Name`-Tree Identity, and Completeness

Basis: `execution` (`support/probe_base_prims_forgery_and_pins.py` across `init51_equal.ndjson`, `base37_full_init.ndjson`, `6` `Expr.equal` `zerocopy` exports, `19` `zerocopy` specs, `55` `anneal` specs, `18` stock-exported `zerocopy` proof cones, and all `50` forged prelude/kernel type cases).

#### 3.1 Algebraic `Name`-Tree Identity vs. Dot-Joined Strings

Pinning must key declarations by their exact algebraic `Name` tree (`anonymous | str parent s | num parent i`), **never** by dot-joined strings: `Name.str (.str .anonymous "A.B") "C"` (`(("s", "A.B"), ("s", "C"))`) and `Name.str (.str (.str .anonymous "A") "B") "C"` (`(("s", "A"), ("s", "B"), ("s", "C"))`) both render to `"A.B.C"` under naive `".".join(...)` (`dot_joined_collides = True`), whereas algebraic tuple identity keeps them strictly disjoint (`algebraic_collides = False`).

#### 3.2 Measured Pin Sizes, Verification Latency, Forgery Coverage, and Zero-False-Rejection Matrix

| Pinning Scope | Pinned Consts | Full NDJSON Raw / `zstd -19` | Compact Digest Table Raw / `zstd -19` | Strict Target-Const Forgery Catch (`/50`) | Fail-Closed Catch (`/50`) | False Rejects (`19` `zc` specs / `18` `zc` proofs / `55` `anneal`) |
| :--- | ---: | :--- | :--- | :---: | :---: | :--- |
| **`BaseKernelPrims` (`37` roots)** | `558` | `977,546` B / `111,984` B | `63,944` B / `19,026` B | `41/50` (`82%`; misses `UInt16/64/USize`, `Int`, `Option`, `Subtype`, `Prod`, `Sum`, `Nat.log2`) | N/A (would reject `44` real `zc` `Init` roots!) | Insufficient alone for real specs |
| **`Dom_zc_init` (`19` `zc` `Init` closure)** | `782` | — | `89,407` B / `26,918` B | `41/50` (`82%`; covers `100%` of `zc`-used `Init` types; misses `Nonempty`, `Empty`, `Nat.gcd`, `Nat.log2`, `UInt16`, `USize`, `Subtype`, `Sum`) | `50/50` (`100%`) | `0` / `0` (`Expr.eqv`) / `1` (`starnix`) |
| **`Dom_zc_full` (`Init` + `Trusted.*`)** | `2,730` | — | `379,639` B / `91,952` B | Same `Init` coverage + pins `100%` of `1,948` `Trusted.*` semantics decls | `50/50` (`100%`) | `0` / `0` (`Expr.eqv`) |
| **Full `Init-51` (`51` modules)** | `8,076` | `17,471,314` B / `1,852,816` B | **`994,540` B / `298,218` B** | **`48/50` (`96%`**; misses only `Nat.gcd` & `Nat.log2` outside `Init-51`) | **`50/50` (`100%`)** | **`0` / `0` / `0`** (`54/55` `anneal` in `Init-51`; `starnix` has `173` out-of-floor `BitVec.and`/`Omega` decls) |
| **`Init-51 ∪ BaseKernelPrims`** | **`8,079`** | — | **`~995` KB / `~298` KB** | **`49/50` (`98%`**; misses only `Nat.log2`, outside `Init-51` & non-primitive) | **`50/50` (`100%`)** | **`0` / `0` / `0`** (`73/74` specs `100%` inside floor) |

#### 3.3 `Expr.equal` vs. `Expr.eqv` Compatibility and Measured Check Latency

- **`Expr.equal` pinning requires BOTH sides to be exported by `Expr.equal`-patched `leanexport`:** Comparing `6` real `google/zerocopy` specs exported with `Expr.equal`-patched `leanexport` (`01`, `06`, `08`, `14`, `18`, `29`) against `init51_equal.ndjson` yields **`0 / 6` mismatches (`0` false rejections)**. Comparing stock `Expr.eqv`-exported `leanexport 3.1.0` streams against `init51_equal.ndjson` produces `217–231` spurious `Expr.equal` diffs per spec (`4,244` across `19` `zerocopy` specs, `11,623` across `55` `anneal` specs, `4,630` across `18` proof cones spanning `330` unique decls such as `Add`, `And`, `BitVec`) solely from stock `leanexport`'s `visitedExprs` `Expr.eqv` `binderInfo`/`binderName` hash-consing drift. Under **`Expr.eqv` canonical hashing**, the exact same stock-exported streams achieve **`0` mismatches** across all `19/19` `zerocopy` specs, `55/55` `anneal` specs, and `18/18` `zerocopy` proof cones.
- **Measured latency (pure Python 3, single thread):** Building the full `8,076`-constant `Init-51` digest table takes `1,608.5 ms` (`Expr.equal`) / `1,493.9 ms` (`Expr.eqv`) once at build time (`91.3 ms` for `BaseKernelPrims`). Per-file NDJSON parse+hash takes **`321.7–803.5 ms` (median `351.9 ms`)** on `zerocopy` specs and **`876.4–3,607.2 ms` (median `1,572.5 ms`)** on full `zerocopy` proof cones; the pin-table hash comparison itself takes **`2.17–6.81 ms` (median `3.33 ms`)** per spec and **`5.16–8.07 ms` (median `6.51 ms`)** per full proof cone.

## Boundaries

- **`not examined`:**
  - `05_layout_add_scaled_metadata`'s full proof cone (`1/19` `zerocopy` units): its specification NDJSON is included in the `19/19` spec closure, while its full proof cone is blocked prior to export on Lean `v4.35.0` by an upstream kernel deep-recursion regression in `Anneal/MirTotal/{Ops,StepCore}.lean` (documented in companion report `lean4-v435-con-ron-deriving-ord-pins-and-zerocopy-19-cone-matrix`).
  - Native Rust implementation latency of the algebraic `Name`-tree digest comparator (all timings above are unoptimized single-threaded Python `json.loads` + `hashlib.sha256`).
- **`known not to apply`:**
  - `Init-51` alone (`8,076` constants) does not contain `Nat.gcd` (`Init.Data.Nat.Gcd`, `3` constants) or `BitVec.and` / `Init.Omega` (`173` constants used by `google/anneal`'s `starnix/proof/Spec.lean`); fail-closed pinning must either union `BaseKernelPrims` (`+3` constants) and add `BitVec.and` / `Init.Omega` when those modules are explicitly allowlisted, or reject specs importing outside `Init-51`.
  - Passing `Expr.equal` pinning against stock unpatched `leanexport 3.1.0` proof exports will false-reject (`217–231` `Init` decls per cone) due to `visitedExprs` `Expr.eqv` hash-consing; either patch `leanexport` to `Expr.equal` on both sides or pin `Init-51` with `Expr.eqv` alongside a separate `Expr.equal` binder-info check where needed.

## Evidence

- Preserved standalone runnable probe (`2026-12-12`):
  - [`support/probe_base_prims_forgery_and_pins.py`](support/probe_base_prims_forgery_and_pins.py) — reproduces the `65`-case `con-ron --verified` forgery matrix (`51` compiled prelude/kernel/spec-type cases + `14` structural/empty-stream/DAG/Church-bomb cases), algebraic `Name`-tree dot-join collision test, and `Init-51` pin verification against any Lean `v4.35.0+` toolchain and optional alternate `con-ron` binary.
- Primary upstream artifacts examined (`2026-12-12`):
  - `leanprover/lean4@eb6cafb7290e8bd5f2937522d8d804f58f02bafc` (`v4.35.0`: `lean`, `leanexport 3.1.0`, `Init`, `Init-51` `51`-module export).
  - `leanprover/con-ron@dd8d8218892c871276b1e569d3decbb368bba1b6` (bundled in `v4.35.0`, `mimalloc`).
  - `leanprover/con-ron@cc268a983e189e86385df0c671c4c494a9bf8eb8` (`crates/con-ron-core/src/arena/{pins.rs:103-263,std_axioms.rs:1-156,decl_check.rs:486-640}`, `crates/con-ron-core/src/kernel/basis_names.rs:1-250`, `crates/con-ron-core/src/frontend/prelude_text.rs:1-120`; built with `--no-default-features`).
  - `google/zerocopy@d633d6be90c9699564b24e856b1d51b4bcbe8f47` (`19/19` specs and `18/18` compiled proof cones under `zerocopy/proofs/`).
  - `google/anneal@05c55059cca9179c9baf5210f372acf58c834e87` (`55/55` compilable specs under `tests/`, `trusted/cargo-anneal/assets/`, and `tools/anneal-statement/tests/fixtures/`).

## Revalidation

```bash
# Run the full 65-case con-ron --verified forgery matrix, structural exploits,
# <12 KB Church 2^26 rlimit bomb, algebraic Name-tree collision test, and Init-51 pin audit:
python3 -B reports/lean4-v435-base-kernel-prims-closure-and-con-ron-forgery-matrix/support/probe_base_prims_forgery_and_pins.py \
  --lean-bin /path/to/lean-v4.35.0/bin \
  --con-ron-alt /path/to/con-ron-master \
  --init51-ndjson /tmp/init51_equal.ndjson \
  --json-out /tmp/base_prims_forgery_reval.json
```

When upgrading Lean 4 or `con-ron`, re-run the probe to check whether `con-ron` extends `reservedBasisNames` or `pins.rs` to cover `Bool`, `Iff`/`Nonempty` unconditionally, or additional `String`/`ByteArray` types, whether `con-ron`'s `whnfCore` fuel guard prevents the `cc268a98` `SIGABRT` stack overflow on `bomb_church_2p26_rlimit`, and whether upstream `Init` additions shift the `Init-51` constant count (`8,076`) or `zerocopy` spec closure (`782` `Init` constants).
