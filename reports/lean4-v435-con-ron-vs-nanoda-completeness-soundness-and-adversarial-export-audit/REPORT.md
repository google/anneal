# Lean 4 (`v4.35.0`) `con-ron` vs. `nanoda_bin`: Completeness Matrix, Adversarial `lean4export` Audit, and Verified TCB Comparison

## Summary

Comparing Lean `v4.35.0`'s two bundled Rust external kernel checkers—`con-ron` (`leanprover/con-ron@dd8d8218`) and `nanoda_bin 0.4.19` (`ammkrn/nanoda_lib@3a240721`)—across a 20-feature Lean `v4.35.0` proof matrix, real `joshlf/anneal` proof modules, a 23-case adversarial mutated `lean4export 3.1.0` NDJSON suite, and source-level TCB audits establishes four core results:

1. **100% completeness parity on all 19 kernel-checked Lean `v4.35.0` proof features and real `joshlf/anneal` modules (`rc=0`), with clean divergence on `bv_decide` LRAT reflection:** Both `con-ron --verified` and `nanoda_bin 0.4.19` accept (`rc=0`) `BitVec` (`8/16/32/64/128`), `UInt8/32/64`, `Int`, `Fin`, `Array`, `ByteArray`, `String`/`Char`, arbitrary-precision `Nat` arithmetic (`> 2^64`, `> 2^128`, `10^40`), `omega`, `grind`, `simp`, `decide`, `bv_decide` preprocessing, mutual & nested inductives, `WellFounded.fix`, `Quot.lift`/`Quot.sound`, `max`/`imax` universes, `Prop`-erased structures, structure eta (`S.mk s.1 s.2 = s`), and full `joshlf/anneal` exports (`Trusted.MirSemantics`, `Anneal.MirWp`, full `Anneal` = `43.7 MB`, `12,200` `con-ron` decls in `2.72 s` vs `7.02 s` for `nanoda_bin`). When `bv_decide` invokes CaDiCaL LRAT reflection (`(x &&& y) + (x ||| y) = x + y`), Lean emits `axiom t_bv_lrat._native.bv_decide.ax_1_5`; `con-ron --verified` declines it (`rc=2`, `1.27 s`) and `nanoda_bin` rejects it (`rc=1`, `1.04 s`) while `leanchecker` accepts (`rc=0`) (`[execution]`).
2. **Adversarial `lean4export 3.1.0` NDJSON audit exposes a guillemet name-splitting axiom bypass in `nanoda_bin 0.4.19` and proves `con-ron --verified` closes all three standard-axiom forge vectors:** Because `nanoda_lib/src/parser.rs:469-472,527-545` checks `permitted_axioms` by joining `Name` segments with `.` without guillemet escaping and without checking axiom types, `nanoda_bin 0.4.19` returns **`rc=0`** on forged `axiom Quot.sound : ∀ P, P`, forged `axiom propext : ∀ P, P`, **and** a flat guillemet identifier `Name.str .anonymous "Quot.sound"` (`axiom «Quot.sound» : ∀ P, P`). `con-ron --verified` rejects/declines all three (`rc=2`, distinguishing flat vs hierarchical names and checking pinned axiom shapes), rejects all invalid kernel terms cleanly (`rc=1`/`2`/`3`, zero panics), and ignores stream recursor reduction rules in favor of internally generated recursors (accepting an unused forged `MyBool.rec` rule at `rc=0` while rejecting any theorem exploiting it at `rc=1`). By contrast, `nanoda_bin` exits via Rust panic (`rc=101`) on `16 / 23` adversarial inputs and declines non-contiguous ID gaps (`rc=2`) (`[source]` + `[execution]`).
3. **Starkly contrasting TCB footprints: `con-ron-core` has `0` external crates, `0` `unsafe`, `0` proc-macros, and `0` `build.rs`, backed by Aeneas refinement proofs:** `crates/con-ron-core` (`101,833` LOC across `80` files) and `crates/con-ron` (`2,540` LOC) contain **zero `unsafe` code** and **zero external crates** under `--no-default-features` (glibc `malloc`), whereas the bundled `v4.35.0` binary links default `mimalloc` (`crates/con-ron-dump`, `2,010` LOC, `1` `unsafe impl GlobalAlloc`, `cc`/`libmimalloc-sys`). `nanoda_lib 0.4.19` (`9,745` LOC across `21` files, `0` `unsafe` blocks, `0` `build.rs`) is `10.7x` smaller in first-party Rust LOC, but pulls in `8` direct runtime crates (`indexmap`, `rustc-hash`, `num-bigint`, `num-integer`, `num-traits`, `semver`, `serde`, `serde_json`, `28` crates in `Cargo.lock`) including the `serde_derive` proc-macro (`syn`/`quote`/`proc-macro2`) and carries no machine-checked soundness proof (`[source]`).
4. **`ConRon.Capstone.model_exists` and `no_False_declaration` prove partial correctness on `[propext, Classical.choice, Quot.sound]` with an explicitly bounded assumption ledger:** The theorems assume the driver (`check_main`) invokes the `6` verified stages (`h1`–`h8`) in order in `--verified` mode with embedded pins (`--pins`/`--no-pins` and `--trusted` fall outside the theorem), rely on Charon/Aeneas translation fidelity plus `6` standard-library holes (`Arc`, `Arc::{new,clone,deref,ptr_eq}`, `str::as_bytes`), require `overflow-checks = true`, and treat `Native` capacity/overflow errors as declines (`rc=2`) and OOM as `SIGABRT` (`134`) (`[source]` + `[documentation]`).

## Applicability

- **Examined subjects and relationship:** Compares `con-ron` (`leanprover/con-ron@dd8d8218892c871276b1e569d3decbb368bba1b6`, bundled in Lean `v4.35.0` with `mimalloc`), `nanoda_bin 0.4.19` (`ammkrn/nanoda_lib@3a2407216ee84a75f9e1aead6803d0578be06ae7`, bundled in Lean `v4.35.0`), and `leanchecker` (`leanprover/lean4@eb6cafb7290e8bd5f2937522d8d804f58f02bafc`) over `lean4export 3.1.0` NDJSON exports on Linux `x86_64`, plus real proof modules from `joshlf/anneal@c131b320eeeb26ef692e5afd5ec8db49ee518613`.
- **Relation to prior corpus reports:** Complements `lean4-v435-sysroot-export-nanoda-pitfalls-and-fulcio-approvals-schema`, `lean4-ndjson-split-export-init-fanout-and-con-ron-verification`, and `lean4-v435-comparator-primitives-csimp-and-specbase-isolation` by providing the complete 20-feature proof matrix (including huge `Nat > 2^128`, `grind`, `bv_decide` preprocessing vs LRAT, `WellFounded.fix`, mutual/nested inductives, `Prop`-erased structures, structure eta, and real `joshlf/anneal` proof modules), the 23-case adversarial NDJSON differential audit (discovering `nanoda_bin`'s flat guillemet `Quot.sound` collision), and exact source-level TCB and Capstone-assumption audits.

## Findings

### 1. Completeness Matrix: Lean `v4.35.0` Features & Real `joshlf/anneal` Modules

Basis: `execution` (`support/probe_completeness_matrix.py` and real-module compilation of `joshlf/anneal@c131b320eeeb`).

All 20 synthetic features were compiled with Lean `v4.35.0`, exported via `leanexport <Mod> -- <thm>`, and checked with `con-ron --verified --jobs=4`, `nanoda_bin 0.4.19` (`permitted_axioms: ["propext", "Classical.choice", "Quot.sound"]`, `unpermitted_axiom_hard_error: true`, `nat_extension: true`, `string_extension: true`), and `leanchecker` (incremental; `--fresh` on marked rows):

| Feature / Real Module | NDJSON Size | `con-ron --verified` | `nanoda_bin 0.4.19` | `leanchecker` | Notes |
| :--- | ---: | :--- | :--- | :--- | :--- |
| `01_bitvec_8_16_32_64_128` (`decide`) | `2,693 KB` | `rc=0` (`0.23 s`) | `rc=0` (`0.16 s`) | `rc=0` (`0.65 s`) | Full 8..128-bit arithmetic/shift/bitwise |
| `02_uint8_32_64` (`decide`) | `598 KB` | `rc=0` (`0.09 s`) | `rc=0` (`0.02 s`) | `rc=0` (`0.66 s`) | Wrapping `UInt8`/`UInt32`/`UInt64` |
| `03_int_signed` (`omega`) | `3,948 KB` | `rc=0` (`0.27 s`) | `rc=0` (`0.21 s`) | `rc=0` (`0.64 s`) | Signed `Int` |
| `04_fin_bounded` | `399 KB` | `rc=0` (`0.08 s`) | `rc=0` (`0.02 s`) | `rc=0` (`0.74 s`) | `Fin 8` modular bound |
| `05_array_ops` (`decide`) | `359 KB` | `rc=0` (`0.06 s`) | `rc=0` (`0.02 s`) | `rc=0` (`0.61 s`) | `Array.push`, `.size`, indexing |
| `06_bytearray_ops` (`decide`) | `642 KB` | `rc=0` (`0.11 s`) | `rc=0` (`0.03 s`) | `rc=0` (`0.61 s`) | `ByteArray.mk`, `.get!` |
| `07_string_char` (`decide`) | `16,963 KB` | `rc=0` (`1.08 s`) | `rc=0` (`2.24 s`) | `rc=0` (`0.68 s`) | `"hello".length`, `Char.ofNat` |
| `08_huge_nat_gt_2p64_and_2p128` (`rfl`) | `309 KB` | `rc=0` (`0.08 s`) | `rc=0` (`0.01 s`) | `rc=0` (`63.74 s`, `--fresh`) | `> 2^64`, `> 2^128`, and `10^40 * 10^40 / 10^40` reduced in kernel; neither Rust checker overflows `u64` |
| `09_tactic_omega` | `4,263 KB` | `rc=0` (`0.34 s`) | `rc=0` (`0.26 s`) | `rc=0` (`0.76 s`) | Linear arithmetic proof term |
| `10_tactic_grind` | `529 KB` | `rc=0` (`0.09 s`) | `rc=0` (`0.02 s`) | `rc=0` (`0.71 s`) | Built-in `v4.35.0` `grind` congruence/arithmetic |
| `11_tactic_simp` | `154 KB` | `rc=0` (`0.07 s`) | `rc=0` (`0.01 s`) | `rc=0` (`0.69 s`) | List append length |
| `12_tactic_decide` | `67 KB` | `rc=0` (`0.06 s`) | `rc=0` (`0.00 s`) | `rc=0` (`0.72 s`) | Kernel-checked decidable `Bool` |
| `13a_tactic_bv_decide_preproc` (`(x+y)-y=x`) | `6,507 KB` | `rc=0` (`0.57 s`) | `rc=0` (`0.37 s`) | `rc=0` (`101.55 s`, `--fresh`) | Discharged by kernel-checked `bv_decide` preprocessing (no LRAT axiom) |
| `13b_tactic_bv_decide_lrat` (`(x&&&y)+(x\|\|\|y)=x+y`) | `79,622 KB` | **`rc=2`** (`1.27 s`) | **`rc=1`** (`1.04 s`) | `rc=0` (`0.76 s`) | Emits `axiom t_bv_lrat._native.bv_decide.ax_1_5`; declined by `con-ron`, rejected by `nanoda_bin` |
| `14_mutual_and_nested_inductives` (`rfl`) | `93 KB` | `rc=0` (`0.06 s`) | `rc=0` (`0.01 s`) | `rc=0` (`0.65 s`) | `EvenT`/`OddT` mutual + `RoseT`/`List` nested |
| `15_well_founded_fix` (`simp [wfHalf]`) | `3,957 KB` | `rc=0` (`0.29 s`) | `rc=0` (`0.19 s`) | `rc=0` (`0.64 s`) | `termination_by` / `WellFounded.fix` |
| `16_quot_lift_sound` | `349 KB` | `rc=0` (`0.08 s`) | `rc=0` (`0.01 s`) | `rc=0` (`0.60 s`) | `Quot.lift` + `Quot.sound` |
| `17_universe_poly_max_imax` | `24 KB` | `rc=0` (`0.06 s`) | `rc=0` (`0.00 s`) | `rc=0` (`0.64 s`) | `max u v`, `imax u v`, `PUnit`, `ULift` |
| `18_prop_erased_structure` (`rfl`) | `17 KB` | `rc=0` (`0.05 s`) | `rc=0` (`0.00 s`) | `rc=0` (`0.56 s`) | Subsingleton `Prop` structure eliminated to `Nat` |
| `19_structure_eta` (`rfl`) | `11 KB` | `rc=0` (`0.05 s`) | `rc=0` (`0.00 s`) | `rc=0` (`0.60 s`) | `PairS.mk s.a s.b = s` |
| **Real `joshlf/anneal`: `Trusted.MirSemantics`** | `19,056 KB` | `rc=0` (`0.97 s`, `8,569` decls) | `rc=0` (`0.79 s`, `9,353` decls) | `rc=0` (`1.80 s`, `--fresh`) | Full module export (`unpermitted_axiom_hard_error: false` for `nanoda_bin` due to `Init`'s unused `sorryAx`) |
| **Real `joshlf/anneal`: `Anneal.MirWp`** | `24,917 KB` | `rc=0` (`1.24 s`, `8,824` decls) | `rc=0` (`1.53 s`, `9,620` decls) | `rc=0` (`1.24 s`) | Weakest-precondition proof automation library |
| **Real `joshlf/anneal`: full `Anneal`** (`15` modules incl. `PureLift.Canaries`) | `43,703 KB` | `rc=0` (`2.72 s`, `12,200` decls) | `rc=0` (`7.02 s`, `13,198` decls) | `rc=0` (`5.29 s`) | All `15` tracked modules compiled unmodified on Lean `v4.35.0` |

### 2. Adversarial Mutated `lean4export 3.1.0` NDJSON Negative-Control Suite (23 Cases)

Basis: `execution` (`support/probe_adversarial_ndjson.py`) + `source` (`ammkrn/nanoda_lib@3a240721:src/parser.rs:469-472,527-545`).

All semantic cases preserve contiguous `in`/`il`/`ie` IDs and deduplicated `Expr` nodes so mutations reach the typechecker rather than failing early in `nanoda_bin`'s parser:

| Adversarial Case | `con-ron --verified` | `nanoda_bin 0.4.19` | Security / Behavioral Significance |
| :--- | :--- | :--- | :--- |
| `00_baseline_valid` | `rc=0` (`14` decls) | `rc=0` (`26` decls) | Clean `prelude` control |
| `01_non_strictly_positive_inductive` (`(BadPos→MyBool)→BadPos`) | `rc=1` (`rejected: nested positivity: non positive occurrence`) | `rc=101` (`panic src/inductive.rs:765:25`) | Both reject non-positive inductives |
| `02_large_elim_2ctor_prop` (2-ctor `Prop` → `Sort u`) | `rc=1` (`rejected: large eliminator on a block whose sort may be Prop`) | `rc=101` (`panic src/expr.rs:403:9`) | Both reject large elimination from multi-ctor `Prop` |
| `03_universe_type_in_type` (`Type 0 : Type 0`) | `rc=1` (`rejected: type mismatch in definition`) | `rc=101` (`panic src/tc.rs:955:71`) | Both reject `Sort 1 : Sort 1` |
| `04a_forged_quot_sound_axiom` (`∀ P : Prop, P`) | **`rc=2`** (`declined: quotient soundness axiom mismatch`) | **`rc=0` (ACCEPTED)** | `con-ron` verifies pinned `Quot.sound` shape; `nanoda_bin` checks name only |
| `04b_forged_propext_axiom` (`∀ P : Prop, P`) | **`rc=2`** (`declined: standard axiom shape mismatch`) | **`rc=0` (ACCEPTED)** | `con-ron` verifies pinned `propext` shape; `nanoda_bin` checks name only |
| `05_cyclic_self_def` (`def self_loop := self_loop`) | `rc=1` (`rejected: unknown constant`) | `rc=101` (`panic src/tc.rs:230:13`) | Both reject cyclic defs |
| `06_duplicate_const_name` (`idb` re-declared) | `rc=1` (`rejected: duplicate declaration`) | `rc=101` (`panic src/parser.rs:791:17`) | Both reject duplicate constants |
| `07a_duplicate_expr_id` (same `ie` ID twice) | `rc=3` (`expression index 127 is already bound`) | `rc=101` (`panic src/parser.rs:120:13`) | Both reject duplicate `ie` ID |
| `07b_structurally_identical_expr_new_id` | `rc=0` (hash-conses silently) | `rc=101` (`panic src/parser.rs:120:13`) | `con-ron` tolerates duplicate `Expr`s; `nanoda_bin` panics |
| `08a_guillemet_name_split_defs` (`«Spec.claim»` + `Spec.claim`) | `rc=0` (`16` decls) | `rc=0` (`28` decls) | Both accept flat `Name.str .anonymous "Spec.claim"` alongside hierarchical `Spec.claim`; external tools MUST match structured `Name` paths, never dot-joined strings |
| `08b_guillemet_flat_quot_sound_axiom` (`Name.str .anonymous "Quot.sound"`) | **`rc=2`** (`declined: non-standard axiom`) | **`rc=0` (ACCEPTED)** | **`nanoda_bin` guillemet bypass:** `src/parser.rs:527-545` joins `Name` with `.` without escaping, so flat `«Quot.sound»` matches `permitted_axioms: ["Quot.sound"]` |
| `09_univ_param_arity_mismatch` (`myPolyId.{u}` w/ 2 levels) | `rc=1` (`rejected: incorrect number of universe levels`) | `rc=101` (`panic src/expr.rs:403:9`) | Both reject level-param mismatch |
| `10a_opaque_body_type_mismatch` | `rc=1` (`rejected: type mismatch in opaque`) | `rc=101` (`panic src/tc.rs:955:71`) | Both typecheck `opaque` values |
| `10b_def_safety_unsafe` (`safety: "unsafe"`) | `rc=2` (`declined: definition with safety 'unsafe'`) | `rc=101` (`panic src/parser.rs:784:17`) | Both reject `unsafe` `def` |
| `10c_opaque_isUnsafe_true` (`isUnsafe: true`) | `rc=2` (`declined: unsafe opaque declaration`) | `rc=101` (`panic src/parser.rs:803:17`) | Both reject `isUnsafe` `opaque` |
| `11a_mdata_wrapper` (`Expr.mdata`) | `rc=3` (`unknown key`) | `rc=101` (`panic src/parser.rs:654:17: Expr.mdata not supported`) | Neither checker accepts `mdata` in v3.1.0 streams |
| `11b_proj_oob_field_index` (`idx: 5` on 1-field `MyBox`) | `rc=1` (`rejected: projection index out of range`) | `rc=101` (`panic src/tc.rs:498:22`) | Both reject OOB `Expr.proj` |
| `12a_huge_nat_100d_no_nat_decl` (`100`-digit `natVal`) | `rc=0` (`15` decls; built-in `Nat` prelude + `ron::Nat`) | `rc=101` (`panic src/tc.rs:230:13: Nat not found`) | `con-ron` handles arbitrary-precision `Nat` natively with built-in prelude |
| `12b_expr_id_u64_overflow` (`ie > u64::MAX`) | `rc=2` (`declined: number does not fit a 64-bit index`) | `rc=101` (`panic src/parser.rs:681:30`) | `con-ron` declines cleanly via `ScanOverflowErr` |
| `13a_forged_recursor_rule_unused` (swap `MyBool.rec` `ff` RHS) | **`rc=0`** (`14` decls; ignores stream rule bodies) | `rc=101` (`panic src/tc.rs:955:71`) | `con-ron` discards stream `rules` and regenerates genuine recursors internally |
| `13b_forged_recursor_rule_exploit` (thm using forged rule) | **`rc=1`** (`rejected: type mismatch in theorem`) | `rc=101` (`panic src/tc.rs:955:71`) | `con-ron`'s generated recursor defeats the exploit cleanly |
| `14_noncontiguous_name_id_gap` (`in` skips 5 IDs) | `rc=0` (`14` decls) | `rc=2` (`Declined: Name back-reference mismatch`) | `nanoda_bin` enforces dense contiguous IDs; `con-ron` accepts sparse IDs |

### 3. `con-ron` Capstone Theorem Assumptions & TCB Footprint Comparison

Basis: `source` (`leanprover/con-ron@dd8d8218`, `ammkrn/nanoda_lib@3a240721`) + `documentation` (`con-ron/OVERVIEW.md`, `con-ron --help`).

#### TCB & Supply-Chain Footprint Comparison

| Dimension | `con-ron` (`leanprover/con-ron@dd8d8218`) | `nanoda_bin 0.4.19` (`ammkrn/nanoda_lib@3a240721`) |
| :--- | :--- | :--- |
| **First-party Rust LOC** | **`106,383` LOC** (`90` `.rs` files): `con-ron-core` `101,833` (`80` files, verified), `con-ron` driver/pool `2,540` (`6` files), `con-ron-dump` `2,010` (`4` files) | **`9,745` LOC** (`21` `.rs` files) |
| **External crates (runtime)** | **`0`** in `con-ron-core`; **`0`** total with `--no-default-features` (glibc `malloc`); **`2` runtime + `3` build** (`mimalloc`, `libmimalloc-sys`, `cc`, `find-msvc-tools`, `shlex`) in bundled `v4.35.0` default build | **`8` direct** (`indexmap`, `rustc-hash`, `num-bigint`, `num-integer`, `num-traits`, `semver`, `serde`, `serde_json`); **`28` transitive** in `Cargo.lock` (including feature-unified `rand` dev-dep closure) |
| **`unsafe` code (first-party)** | **`0`** in `con-ron-core` & `con-ron`; **`1`** `unsafe impl GlobalAlloc` (`MiMallocTight`) + 2 test calls in `con-ron-dump/src/lib.rs:138-163` (absent under `--no-default-features`) | **`0`** `unsafe` blocks in `src/` (only string literal `#[serde(rename = "unsafe")]` at `src/parser.rs:144`) |
| **Proc-macros / `build.rs`** | **`0` proc-macros**; `0` first-party `build.rs` (only `libmimalloc-sys` C `build.rs` under default `mimalloc` feature) | **`1` proc-macro crate** (`serde_derive` via `syn`/`quote`/`proc-macro2`); `0` first-party `build.rs` |
| **Bundled `v4.35.0` ELF size & release profile** | `2,945,520` B (`mimalloc`, `overflow-checks = true`, dynamically linked to libc/libm/libpthread/libgcc_s) | `1,339,280` B (system `malloc`, `overflow-checks = true`, `lto = true`, dynamically linked to libc/libm/libpthread/libgcc_s) |
| **Kernel soundness proof** | Machine-checked two-step refinement `(C) Aeneas Rust → (B) Arena twin → (A) con-leche pure checker → ConLeche.Model` (`proof/ConRon/Capstone.lean`) | None (unverified Rust implementation) |

#### Exact Assumptions of `ConRon.Capstone.model_exists` & `no_False_declaration`
From `proof/ConRon/Capstone.lean` (lines `679–778`, `884–904`) and `OVERVIEW.md` (§3.1, §8.1–8.2):
1. **Axiom census (`#guard_msgs` checked):** `model_exists` and `no_False_declaration` depend strictly on `[propext, Classical.choice, Quot.sound]`. The convenience wrappers `model_exists_embedded` and `no_False_declaration_embedded` add `1` extra axiom (`kernel.pins_text.PINS_TEXT._native.decide.ax_1`) from Aeneas's modeling of the embedded `PINS_TEXT` constant.
2. **Driver & worker-pool premises (`h1`–`h8`, `hreads`, `hpins`):** The theorems assume `crates/con-ron/src/bin/con-ron.rs` calls the six verified stages (`intern_reserved_pins`, `builtin_prelude_e`, `parse_source`, `prepare_d`, `intern_all_pins`, `annot_fold_hooked` + `freeze_tier` + `parallel_all` over `worker_state`/`check_pending`) in exact order from `AState::empty()` / `PersTier::empty()` in `--verified` mode, that `HandleSource` yields the file's bytes in order (`ReadsAs`), and that `pool::parallel_all` covers every pending index `0..n` when returning `Ok`. Passing `--trusted`, `--pins FILE`, or `--no-pins` bypasses the theorem hypotheses.
3. **Aeneas / Charon boundary (`6` external holes in `TypesExternal.lean` & `FunsExternal.lean`):** One type (`alloc.sync.Arc` modeled as identity `T` under no-interior-mutability lint) and five functions (`Arc::new`, `Arc::clone`, `Arc::deref`, `Arc::ptr_eq` under-approximated as `ok false`, and `str::as_bytes` on `PINS_TEXT`), plus Charon/Aeneas translation correctness, `rustc` + Rust `std` + allocator, and `overflow-checks = true` in release builds.
4. **Partial correctness, `Native` declines, and OOM:** Resource limits (`2^27` handle-table cap per constructor per tier, or `u64` numeral overflow `ScanOverflowErr`) return `CheckError::Native` (`exit 2`), which preserves soundness (never accepts invalid proofs) without proving completeness; OOM aborts via Rust `SIGABRT` (`exit 134`). The JSON parser (`frontend/`) is **inside** the verified `con-ron-core` crate (ported from `con-leche`'s `Scan/Fast.lean`), not an unverified third-party dependency.

## Boundaries

- **Mathlib-scale proofs (`not examined` here):** Upstream `con-ron/OVERVIEW.md` (§9) reports full Mathlib (`691,128` decls) timings/RSS (`7.35 GB` peak RSS at 8 workers), which was not re-executed locally; local measurements cover `20` targeted `v4.35.0` feature exports (`11 KB`–`79.6 MB`) plus real `joshlf/anneal` exports (`19.1 MB`–`43.7 MB`).
- **Exotic nested/reflexive inductives beyond `RoseT` and `joshlf/anneal` (`not examined`):** `con-ron`'s uniform inductive installer explicitly declines (`rc=2`) unrecognized inductive shapes; while all `15` real `joshlf/anneal` modules and all `19` kernel-checked matrix features passed (`rc=0`), arbitrary unseen Mathlib inductives could still trigger a sound `rc=2` decline.
- **Unmodified `nanoda_lib` newer than `0.4.19` (`unknown`):** The guillemet flat `Quot.sound` bypass and panic behaviors were verified on `ammkrn/nanoda_lib@3a240721` (`0.4.19`, bundled in Lean `v4.35.0`); whether later `nanoda_lib` commits (such as `0.4.33`) escape guillemets in `name_to_string` or validate standard axiom types was not examined.
- **Building `con-ron` from source with `--no-default-features` (`not examined` by compilation):** The zero-external-crate property of `--no-default-features` was verified from `Cargo.toml` / `crates/con-ron/Cargo.toml` / `crates/con-ron-core/Cargo.toml` / `crates/con-ron-dump/Cargo.toml` and `Cargo.lock` rather than recompiling the binary.

## Evidence

- Parameterized 20-feature completeness harness: [`support/probe_completeness_matrix.py`](support/probe_completeness_matrix.py).
- Parameterized 23-case adversarial NDJSON suite: [`support/probe_adversarial_ndjson.py`](support/probe_adversarial_ndjson.py).
- Upstream source repositories inspected (`2026-12-11`):
  - `leanprover/con-ron@dd8d8218892c871276b1e569d3decbb368bba1b6` (`OVERVIEW.md`, `Cargo.toml`, `Cargo.lock`, `crates/con-ron-core/Cargo.toml`, `crates/con-ron/Cargo.toml`, `crates/con-ron-dump/{Cargo.toml,src/lib.rs}`, `proof/ConRon/Capstone.lean:679-778,884-904`).
  - `ammkrn/nanoda_lib@3a2407216ee84a75f9e1aead6803d0578be06ae7` (`Cargo.toml`, `Cargo.lock`, `src/parser.rs:469-472,527-545`, `src/name.rs`).
  - `leanprover/lean4@eb6cafb7290e8bd5f2937522d8d804f58f02bafc` (`bin/{lean,leanexport,con-ron,nanoda_bin,leanchecker}`).
  - `joshlf/anneal@c131b320eeeb26ef692e5afd5ec8db49ee518613` (`trusted/lean/Trusted*.lean`, `theory/Anneal*.lean` — all `15` modules compiled and verified cleanly on Lean `v4.35.0`).

## Revalidation

```bash
# 1. Re-run the 20-feature Lean v4.35.0 completeness matrix (add --skip-fresh for <15s check)
python3 -B reports/lean4-v435-con-ron-vs-nanoda-completeness-soundness-and-adversarial-export-audit/support/probe_completeness_matrix.py \
  --toolchain /path/to/lean-v4.35.0 \
  --json-out /tmp/completeness_reval.json

# 2. Re-run the 23-case adversarial mutated lean4export NDJSON suite
python3 -B reports/lean4-v435-con-ron-vs-nanoda-completeness-soundness-and-adversarial-export-audit/support/probe_adversarial_ndjson.py \
  --toolchain /path/to/lean-v4.35.0 \
  --json-out /tmp/adversarial_reval.json
```

When upgrading `con-ron` or `nanoda_bin`, verify whether `04a`/`04b`/`08b` (forged standard axioms and flat guillemet `Quot.sound`) remain accepted by `nanoda_bin` and declined by `con-ron --verified`, confirm `bv_decide` LRAT reflection (`13b`) still emits `_native.bv_decide.ax_*`, and re-check `proof/ConRon/Capstone.lean` `#print axioms` and `OVERVIEW.md` §8.1 holes table.
