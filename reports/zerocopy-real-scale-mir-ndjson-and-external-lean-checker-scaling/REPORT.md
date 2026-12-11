# Real-Scale `google/zerocopy` MIR-to-NDJSON Serialization and `con-ron` vs. `nanoda_bin` External Checker Scaling (`6 MB`–`415 MB`)

## Summary

End-to-end pure-Rust serialization of unmodified `google/zerocopy` (`0.8.66`, `d633d6be`) MIR bodies directly into `Expr`-deduplicated `lean4export 3.1.0` NDJSON and stress-benchmarking both `con-ron --verified` and `nanoda_bin 0.4.19` (`Lean v4.35.0`) across `6 MB`–`415 MB` cones establish four quantitative results:

1. **Direct pure-Rust MIR-to-NDJSON emission serializes 100% of `google/zerocopy` (`8,558` default / `9,535` `--all-features` real MIR bodies) in `62–70 ms`, producing `6.37–6.90 MB` raw (`549–584 KB` `zstd -19`) via `22.7x–23.0x` `Expr` DAG deduplication, and typechecks cleanly in both `con-ron --verified` (`0.23 s`) and `nanoda_bin 0.4.19` (`0.22–0.23 s`).** Against a `prelude`-only `MirBase.ndjson` semantics base (`2,454` lines, `173,887` B, zero `Init` dependency, zero axioms), hash-consing `(fn, arg)` applications compresses `2,010,022` naive AST nodes to `87,338` unique `Expr`s (`23.01x`, default) and `2,106,557` to `92,961` (`22.66x`, `--all-features`), with `0` duplicate `Expr`s so both `con-ron --verified` and `nanoda_bin 0.4.19` accept every declaration (`rc=0`) (`[execution]`).
2. **`con-ron --verified` and `nanoda_bin 0.4.19` separate into two distinct scaling regimes across `6 MB`–`415 MB` cones:**
   - **Data-heavy MIR cones (`6.1 MiB`, `22.4 MiB`, `97.4 MiB`, `395.8 MiB`, up to `1.37M` declarations):** Single-threaded wall times are nearly identical (`con-ron --jobs=1`: `0.28 s` / `1.00 s` / `4.39 s` / `18.06 s` vs. `nanoda_bin`: `0.22 s` / `0.91 s` / `4.35 s` / `17.46 s`). Parallel `con-ron` achieves modest speedup (`18.06 s -> 12.14 s` at `--jobs=8`, `1.49x`) because single-threaded NDJSON parsing dominates light `def`/`MEq.refl` checks, while `nanoda_bin` uses **`2.9x`–`9.0x` less peak RSS** (`11.7 MiB` vs. `105–127 MiB` at `6 MiB`; `451 MiB` vs. `1,314–1,348 MiB` at `396 MiB`).
   - **Proof-heavy `Init.Prelude` cone (`345.7 MB`, `6.45M` lines, `57,921` / `59,350` decls):** Single-threaded times remain close (`con-ron --jobs=1`: `39.90 s`, `536 MiB` RSS vs. `nanoda_bin`: `42.71 s`, `361 MiB` RSS), **but `con-ron --verified` scales `4.51x` to `8.85 s` at `--jobs=8` (`4.82x` faster than `nanoda_bin`)** (`[execution]`).
3. **`con-ron` reserves `~2 GiB` base plus `~1 GiB` per worker thread in virtual address space (`VmPeak` `3.27 GiB` at `--jobs=1` to `11.91 GiB` at `--jobs=8`) and aborts with `rc=3` under `ulimit -v <= 2 GiB`.** Even when checking a `6 MB` file (`105 MiB` RSS), `con-ron --jobs=1` fails with `rc=3` (`cannot spawn the checking thread: Resource temporarily unavailable (os error 11)`) at `ulimit -v 1 GiB` and `2 GiB`, requiring `>= 4 GiB` `RLIMIT_AS` to run. Under `ulimit -v 4 GiB`, `--jobs=4` and `--jobs=8` succeed (`rc=0`) by capping virtual growth at `3.27 GiB` (`--jobs=1` speed). By contrast, `nanoda_bin` peaks at `16 MiB` `VmPeak` on `6 MB` and `615 MiB` `VmPeak` on `415 MB` (`[execution]`).
4. **Per-item sharding without base-cone amortization multiplies storage by `52x` and checker time by `38x–82x` even on a `174 KB` `prelude` base — and becomes prohibitive (`3.3 TB` / `23–113 CPU-hours`) if prepending `Init.Prelude`.** Checking `100` real `zerocopy` items as one monolithic file (`349 KB`) takes `0.062 s` (`con-ron --jobs=1`) / `0.016 s` (`nanoda_bin`), whereas checking `100` standalone per-item shards (`18.17 MB` total = `52.1x`) takes `5.072 s` (`81.8x`) / `0.601 s` (`37.6x`). Batching at crate or module granularity amortizes base-cone parsing completely (`[execution]` + `[derived]`).

## Applicability

- **Target crate and compiler:** Unmodified `google/zerocopy` (`0.8.66`, `d633d6be90c9699564b24e856b1d51b4bcbe8f47`) extracted via a `#![feature(rustc_private)]` driver built on `rustc 1.102.0-nightly` (`739adecd444342128b4ef32cbbd8352856cb1651`) with programmatic `config.opts.unstable_opts.mir_preserve_ub = true`.
- **Lean toolchain and external checkers:** `leanprover/lean4` `v4.35.0` (`eb6cafb7290e8bd5f2937522d8d804f58f02bafc`) binaries `lean`, `leanexport` (`3.1.0`), `con-ron` (`--verified`), and `nanoda_bin` (`0.4.19`) on `x86_64-unknown-linux-gnu` Linux.
- **Relationship among subjects and scaled tiers:** Single-crate measurements (`n=100`, `n=1000`, `all=8,558` default, `all=9,535` `--all-features`) serialize verbatim `google/zerocopy` MIR bodies directly from `rustc_middle::mir::Body`. Because all `9,535` `zerocopy` bodies fit in `6.90 MB` raw NDJSON, larger MIR cones (`~23.5 MB`, `~102 MB`, `~415 MB`) are constructed by replicating all `9,535` real `zerocopy` bodies across `4`, `18`, and `72` distinct crate namespaces (`ZcCrate0..ZcCrate{N-1}`) with per-replica distinct `arg_count` and callee tags (preserving realistic MIR AST depth and intra-crate sharing while preventing whole-body collapse), paired with the real unmodified `v4.35.0` `Init.Prelude` export (`345.7 MB`) as a proof-heavy reference cone.
- **Relation to companion corpus reports:** Complements `lean4-ndjson-split-export-init-fanout-and-con-ron-verification` (adding full-crate `zerocopy` pure-Rust MIR emission, `zstd`/`gzip` compression, `Expr` DAG deduplication ratios, `con-ron --jobs={1,2,4,8}` vs. `nanoda_bin` scaling across `6 MB`–`415 MB`, RSS/`VmPeak`/`ulimit -v` bounds, and monolithic vs. sharded benchmarks).

## Findings

### 1. Real-Scale `google/zerocopy` Pure-Rust MIR-to-NDJSON Emission and Deduplication

Basis: `source` (`support/MirBase.lean`, `support/zc_mir_ndjson_driver.rs`) + `execution` (`support/probe_zerocopy_ndjson_and_checker_scaling.py`).

To avoid `Init.Prelude`'s `345.7 MB` transitive export fanout, `support/MirBase.lean` defines a monomorphic `prelude`-only MIR AST (`MBool`, `BinNat` binary bit-vector naturals, `OptBinNat`, `Mutability`, `ProjElem`, `ProjList`, `Place`, `Operand`, `OpList`, `BinOp`, `UnOp`, `Rvalue`, `Statement`, `StmtList`, `SwitchTarget`, `TargetList`, `Terminator`, `BasicBlock`, `BlockList`, `MirBody`, and `MEq`). Compiling and exporting `MirBase.lean` once with `lean` + `leanexport 3.1.0` produces a **`2,454`-line, `173,887`-byte (`170 KiB`)** base cone (`42` `con-ron` / `148` `nanoda_bin` declarations, `0` axioms, `nat_extension: false`, `string_extension: false`). Note that monomorphic list/option inductives are used because Lean `v4.35.0` `prelude` mode rejects polymorphic `inductive MList (α : Type)` during LCNF codegen (`Unknown constant lcAny`).

`support/zc_mir_ndjson_driver.rs` loads `MirBase.ndjson` once, pre-populates its `in`/`ie` `const` and `app` intern tables so no base `Expr` is ever duplicated (avoiding `nanoda_bin`'s duplicate-`Expr` panic), captures `100%` of `zerocopy`'s `mir_keys` via pre-steal `override_queries` + `DefKind::Ctor` `optimized_mir`, and emits one `def ZerocopyMir.b<k> : MirBody` and one `thm ZerocopyMir.wf<k> : MEq MirBody b<k> b<k> := MEq.refl MirBody b<k>` per body:

| `zerocopy@d633d6be` Slice | Bodies (`Decls`) | NDJSON Lines | Raw Bytes | `zstd -3` (Ratio) | `zstd -19` (Ratio) | `gzip -6` (Ratio) | Deduped New `Expr`s | Naive Tree `Expr`s | DAG Dedup Ratio | Pure-Rust Emit Time | Driver Peak RSS (`VmHWM`) |
| :--- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| Default, `n = 100` | `100` (`200`) | `6,492` | `349,018` B (`341 KiB`) | `48,811` B (`7.15x`) | `32,711` B (`10.67x`) | `54,302` B (`6.43x`) | `3,637` | `70,646` | **`19.42x`** | `0.0028 s` | `420 MiB` |
| Default, `n = 1,000` | `1,000` (`2,000`) | `21,168` | `1,066,898` B (`1.02 MiB`) | `152,441` B (`7.00x`) | `99,631` B (`10.71x`) | `168,381` B (`6.34x`) | `14,713` | `477,490` | **`32.45x`** | `0.0110 s` | `422 MiB` |
| Default, **ALL `8,558`** (`17,960` BBs, `51,343` stmts) | `8,558` (`17,116`) | `124,025` | **`6,373,091` B (`6.08 MiB`)** | **`760,796` B (`8.38x`)** | **`549,066` B (`11.61x`)** | `956,943` B (`6.66x`) | `87,338` | `2,010,022` | **`23.01x`** | **`0.0700 s`** | `427 MiB` |
| `--all-features`, `n = 100` | `100` (`200`) | `6,510` | `349,701` B (`342 KiB`) | `48,864` B (`7.16x`) | `32,738` B (`10.68x`) | `54,300` B (`6.44x`) | `3,655` | `70,946` | **`19.41x`** | `0.0020 s` | `461 MiB` |
| `--all-features`, `n = 1,000` | `1,000` (`2,000`) | `21,166` | `1,066,748` B (`1.02 MiB`) | `152,396` B (`7.00x`) | `99,583` B (`10.71x`) | `168,109` B (`6.35x`) | `14,711` | `480,484` | **`32.66x`** | `0.0102 s` | `462 MiB` |
| `--all-features`, **ALL `9,535`** (`19,286` BBs, `53,259` stmts) | `9,535` (`19,070`) | `133,556` | **`6,899,180` B (`6.58 MiB`)** | **`808,710` B (`8.53x`)** | **`584,217` B (`11.81x`)** | `1,027,703` B (`6.71x`) | `92,961` | `2,106,557` | **`22.66x`** | **`0.0623 s`** | `467 MiB` |
| Scaled `x4` (`--all-features`) | `38,140` (`76,280`) | `425,821` | `23,462,003` B (`22.38 MiB`) | `2,428,256` B (`9.66x`) | `1,702,135` B (`13.78x`) | `3,268,424` B (`7.18x`) | `270,803` | `9,620,332` | **`35.53x`** | `0.2703 s` | `487 MiB` |
| Scaled `x18` (`--all-features`) | `171,630` (`343,260`) | `1,789,019` | `102,154,008` B (`97.42 MiB`) | — | — | — | `1,100,027` | `45,806,536` | **`41.64x`** | `1.2237 s` | `550 MiB` |
| Scaled `x72` (`--all-features`) | `686,520` (`1,373,040`) | `7,047,665` | `415,063,239` B (`395.84 MiB`) | — | — | — | `4,299,059` | `189,127,084` | **`43.99x`** | `4.9552 s` | `739 MiB` |

Three serialization takeaways follow directly:
1. **Throughput:** Pure-Rust hash-consed emission sustains **`~84–110 MB/s`** (`0.062 s` for `6.90 MB`, `4.96 s` for `415 MB`), adding only **`~7 MiB`** of incremental RAM over `rustc`'s baseline `420–461 MiB` RSS for a full `zerocopy` crate (`+278 MiB` for `4.30M` interned `Expr`s at `415 MB`).
2. **Compounding compression (`DAG dedup` × `zstd`):** Across all `9,535` `zerocopy` bodies, `Expr` DAG hash-consing cuts AST nodes by **`22.66x`** (`2.11M -> 93k`) and `zstd -19` compresses the resulting JSON by a further **`11.81x`** (`6.90 MB -> 584 KB`, or **`~61` compressed bytes per MIR body**).
3. **`Init.Prelude` comparison:** Exporting a minimal `import Init.Prelude` module via `leanexport` takes `18.019 s` and emits `6,452,991` lines (`345,690,711` B = `329.68 MiB`, `zstd -3` `60.17 MB` = `5.74x`) — **`50x` larger** than all `9,535` `zerocopy` MIR bodies combined (`6.90 MB`)!

### 2. Real-Scale `con-ron --verified` vs. `nanoda_bin 0.4.19` Stress Benchmark (`6 MB`–`415 MB`)

Basis: `execution` (`/usr/bin/time -v` + `/proc/<pid>/status` `VmPeak` polling via `support/probe_zerocopy_ndjson_and_checker_scaling.py`).

All `26` checker invocations below exited `rc = 0` with zero typechecker errors:

| Cone (Size / Decls) | Checker & Mode | Wall Time | User / Sys CPU | Peak RSS | Peak Virtual (`VmPeak`) | Speedup vs. `--jobs=1` (`nanoda`) |
| :--- | :--- | ---: | ---: | ---: | ---: | :--- |
| **`zerocopy` default ALL (`6.08 MiB`, `17,158`/`17,264` decls)** | `con-ron --verified --jobs=1` | `0.279 s` | `0.22 / 0.04 s` | `104.7 MiB` | `3,273 MiB` | `1.00x` (`0.77x`) |
| | `con-ron --verified --jobs=2` | `0.248 s` | `0.25 / 0.01 s` | `110.7 MiB` | `4,361 MiB` | `1.13x` (`0.87x`) |
| | `con-ron --verified --jobs=4` | `0.232 s` | `0.21 / 0.05 s` | `127.1 MiB` | `6,473 MiB` | `1.20x` (`0.93x`) |
| | `nanoda_bin 0.4.19` | **`0.215 s`** | `0.18 / 0.01 s` | **`11.7 MiB`** | **`16.2 MiB`** | — (`1.00x`) |
| **`zerocopy --all-features` ALL (`6.58 MiB`, `19,112`/`19,218` decls)** | `con-ron --verified --jobs=1` | `0.293 s` | `0.25 / 0.03 s` | `111.5 MiB` | `3,273 MiB` | `1.00x` (`0.79x`) |
| | `con-ron --verified --jobs=2` | `0.263 s` | `0.26 / 0.02 s` | `116.9 MiB` | `4,361 MiB` | `1.11x` (`0.88x`) |
| | `con-ron --verified --jobs=4` | `0.232 s` | `0.26 / 0.02 s` | `133.9 MiB` | `6,537 MiB` | `1.26x` (`1.00x`) |
| | `nanoda_bin 0.4.19` | **`0.231 s`** | `0.20 / 0.01 s` | **`12.2 MiB`** | **`16.2 MiB`** | — (`1.00x`) |
| **`zerocopy x4` (`22.38 MiB`, `76,322`/`76,428` decls)** | `con-ron --verified --jobs=1` | `1.003 s` | `0.94 / 0.04 s` | `146.6 MiB` | `3,273 MiB` | `1.00x` (`0.91x`) |
| | `con-ron --verified --jobs=2` | `0.848 s` | `0.99 / 0.03 s` | `150.3 MiB` | `4,361 MiB` | `1.18x` (`1.07x`) |
| | `con-ron --verified --jobs=4` | **`0.771 s`** | `1.05 / 0.07 s` | `167.2 MiB` | `6,537 MiB` | `1.30x` (`1.18x`) |
| | `nanoda_bin 0.4.19` | `0.909 s` | `0.88 / 0.01 s` | **`33.2 MiB`** | **`45.2 MiB`** | — (`1.00x`) |
| **`zerocopy x18` (`97.42 MiB`, `343,302`/`343,408` decls)** | `con-ron --verified --jobs=1` | `4.390 s` | `4.26 / 0.10 s` | `370.1 MiB` | `3,273 MiB` | `1.00x` (`0.99x`) |
| | `con-ron --verified --jobs=2` | `3.653 s` | `4.42 / 0.12 s` | `389.0 MiB` | `4,361 MiB` | `1.20x` (`1.19x`) |
| | `con-ron --verified --jobs=4` | **`3.173 s`** | `4.44 / 0.11 s` | `418.6 MiB` | `6,537 MiB` | `1.38x` (`1.37x`) |
| | `nanoda_bin 0.4.19` | `4.351 s` | `4.24 / 0.09 s` | **`120.6 MiB`** | **`159.2 MiB`** | — (`1.00x`) |
| **`Init.Prelude` (`329.68 MiB`, `57,921`/`59,350` decls)** | `con-ron --verified --jobs=1` | `39.898 s` | `39.39 / 0.48 s` | `535.9 MiB` | `3,273 MiB` | `1.00x` (`1.07x`) |
| | `con-ron --verified --jobs=2` | `22.162 s` | `39.13 / 0.53 s` | `568.6 MiB` | `4,425 MiB` | `1.80x` (`1.93x`) |
| | `con-ron --verified --jobs=4` | `14.793 s` | `44.03 / 0.62 s` | `657.2 MiB` | `6,473 MiB` | `2.70x` (`2.89x`) |
| | `con-ron --verified --jobs=8` | **`8.853 s`** | `39.49 / 0.47 s` | `793.1 MiB` | `10,889 MiB` | **`4.51x` (`4.82x`)** |
| | `nanoda_bin 0.4.19` | `42.714 s` | `42.45 / 0.23 s` | **`361.0 MiB`** | **`424.3 MiB`** | — (`1.00x`) |
| **`zerocopy x72` (`395.84 MiB`, `1,373,082`/`1,373,188` decls)** | `con-ron --verified --jobs=1` | `18.061 s` | `17.51 / 0.53 s` | `1,314.2 MiB` | `4,297 MiB` | `1.00x` (`0.97x`) |
| | `con-ron --verified --jobs=2` | `15.000 s` | `17.97 / 0.67 s` | `1,319.5 MiB` | `5,385 MiB` | `1.20x` (`1.16x`) |
| | `con-ron --verified --jobs=4` | `12.746 s` | `17.64 / 0.49 s` | `1,314.1 MiB` | `7,561 MiB` | `1.42x` (`1.37x`) |
| | `con-ron --verified --jobs=8` | **`12.135 s`** | `18.12 / 0.46 s` | `1,348.3 MiB` | `11,913 MiB` | `1.49x` (`1.44x`) |
| | `nanoda_bin 0.4.19` | `17.460 s` | `17.23 / 0.21 s` | **`451.4 MiB`** | **`615.2 MiB`** | — (`1.00x`) |

Two architectural contrasts govern checker selection:
- **Throughput vs. workload shape:** On data-heavy MIR cones (`zerocopy x72`: `1.37M` decls, `395.8 MiB`), single-threaded NDJSON parsing and arena population dominate (~`10–11 s` serial floor), capping `con-ron --jobs=8` speedup at `1.49x` (`12.14 s` vs. `17.46 s` for `nanoda_bin`). On proof-heavy cones (`Init.Prelude`: `57.9k` decls, `329.7 MiB`, deep definitional-equality/reduction checking), phase B parallel checking dominates and `con-ron --jobs=8` beats `nanoda_bin` by **`4.82x`** (`8.85 s` vs. `42.71 s`).
- **Physical RSS (`3x`–`9x` advantage for `nanoda_bin` on dense declaration streams):** `con-ron`'s arena + persistent tier + per-worker scratch arenas consume `~3.3x` raw file size on `1.37M`-decl MIR streams (`1.31 GiB` RSS on `395.8 MiB` NDJSON), whereas `nanoda_bin` stays at `1.14x` raw file size (`451 MiB` RSS). On `Init.Prelude` (fewer declarations per MB), the gap narrows to `1.48x–2.20x` (`536–793 MiB` vs. `361 MiB`).

### 3. `con-ron` Virtual Memory Reservation (`VmPeak`) and `ulimit -v` Behavior

Basis: `documentation` (`con-ron --help`) + `execution` (`support/probe_zerocopy_ndjson_and_checker_scaling.py`).

`con-ron` reserves **`~1 GiB` of virtual stack per worker thread** on top of a `~2.2 GiB` baseline virtual reservation (giving `VmPeak ≈ 2.2 GiB + 1.06 GiB × jobs` for small/medium inputs, rising with arena allocations on `415 MB` inputs to `11.91 GiB` at `--jobs=8`). Testing `ulimit -v` (`RLIMIT_AS`) on the `6.08 MiB` `zerocopy_all_8558.ndjson` file reveals a sharp minimum floor and graceful thread fallback above it:

| `ulimit -v` (`RLIMIT_AS`) | `con-ron --jobs=1` (`rc` / `VmPeak` / wall) | `con-ron --jobs=4` (`rc` / `VmPeak` / wall) | `con-ron --jobs=8` (`rc` / `VmPeak` / wall) |
| :--- | :--- | :--- | :--- |
| **`1 GiB`** | **`rc=3`** (`4 MiB`, `0.016 s`) — `cannot spawn the checking thread: Resource temporarily unavailable (os error 11)` | **`rc=3`** (`2 MiB`) | **`rc=3`** (`2 MiB`) |
| **`2 GiB`** | **`rc=3`** (`4 MiB`, `0.016 s`) — `cannot spawn the checking thread: Resource temporarily unavailable (os error 11)` | **`rc=3`** (`4 MiB`) | **`rc=3`** (`4 MiB`) |
| **`4 GiB`** | `rc=0` (`3,273 MiB`, `0.262 s`) | `rc=0` (`3,273 MiB`, `0.262 s` — **capped to 1 worker**) | `rc=0` (`3,273 MiB`, `0.262 s` — **capped to 1 worker**) |
| **`8 GiB`** | `rc=0` (`3,273 MiB`, `0.262 s`) | `rc=0` (`6,537 MiB`, `0.216 s`) | `rc=0` (`7,625 MiB`, `0.231 s` — **capped below 8 workers**) |
| **`12 GiB`** | `rc=0` (`3,273 MiB`, `0.262 s`) | `rc=0` (`6,473 MiB`, `0.216 s`) | `rc=0` (`10,889 MiB`, `0.216 s`) |

Any sandbox or CI container applying `RLIMIT_AS` (`ulimit -v`) must grant `>= 4 GiB` for `con-ron --jobs=1` and `>= (3 + jobs) GiB` (plus file-proportional arena headroom) for parallel checking — or pass `--jobs=<n>` explicitly rather than letting `con-ron` default to `min(hw_threads, 16)` (~`19+ GiB` virtual reservation on 16+-core hosts).

### 4. Monolithic vs. Per-Item Sharded NDJSON Checking Tradeoffs

Basis: `execution` (`100` real `zerocopy` items) + `derived` (scaling arithmetic to `9,535` items).

| Packaging Strategy | Total NDJSON Bytes | `con-ron --verified --jobs=1` Wall | `nanoda_bin 0.4.19` Wall | Amplification vs. Monolithic |
| :--- | ---: | ---: | ---: | :--- |
| **Monolithic `100` items (`MirBase` `174 KB` once)** `[execution]` | `349,018` B (`341 KiB`) | `0.062 s` (`63 MiB` RSS) | `0.016 s` (`3.4 MiB` RSS) | `1.0x` bytes / `1.0x` time |
| **`100` standalone per-item shards (`MirBase` `174 KB` × 100)** `[execution]` | `18,167,315` B (`17.33 MiB`) | `5.072 s` (`100/100` ok) | `0.601 s` (`100/100` ok) | **`52.1x` bytes** / **`81.8x` (`con-ron`)**, **`37.6x` (`nanoda`)** |
| **Monolithic full `zerocopy` (`9,535` items on `MirBase`)** `[execution]` | `6,899,180` B (`6.58 MiB`) | `0.293 s` (`0.232 s` at `--jobs=4`) | `0.231 s` | `1.0x` crate baseline |
| **Naive `9,535` per-item shards on `MirBase` (`174 KB` × 9,535)** `[derived]` | `~1.66 GB` | `~484 s` (`~8.1 min` serial) | `~57 s` (serial) | `~240x` bytes / `~1,650x` (`con-ron`), `~248x` (`nanoda`) |
| **Naive `9,535` per-item shards on `Init.Prelude` (`345.7 MB` × 9,535)** `[derived]` | **`~3.30 TB`** | `~105.6 CPU-h` (`~23.4 CPU-h` at `--jobs=8`) | `~113.1 CPU-h` | **`~478,000x` bytes** / **`~1.3M x`–`1.8M x` time** |

*Derivation note for the final two rows:* Each per-item shard replays the full base cone (`MirBase`: `173,887` B, `~0.0507 s` per shard in `con-ron` / `~0.0060 s` in `nanoda_bin`; `Init.Prelude`: `345,690,711` B, `39.90 s` at `--jobs=1` / `8.85 s` at `--jobs=8` in `con-ron`, `42.71 s` in `nanoda_bin`) multiplied by `9,535` items. Per-crate or per-module bundling (rather than per-item standalone NDJSON streams) eliminates both process-startup overhead and repeated base-cone checking.

## Boundaries

- **`not examined`:**
  - Deep symbolic-execution proof terms (`wpMirSym` / `MirSemantics` reduction proofs) over all `9,535` `zerocopy` MIR bodies: the `zerocopy` MIR cones benchmark realistic MIR AST definitions paired with lightweight `MEq.refl` claims, whereas deep proof-term reduction scaling is represented by the unmodified `345.7 MB` `Init.Prelude` cone (`57,921` declarations). Hybrid cones combining `9,535` `zerocopy` MIR bodies with large user-authored tactic proofs will sit between the `zerocopy x72` (parse-bound) and `Init.Prelude` (check-bound) scaling curves.
  - Persistent/daemonized checker architectures that keep a pre-checked base cone resident in memory across incremental per-item delta streams (both `con-ron` and `nanoda_bin` were benchmarked as stock one-shot CLI binaries).
  - Non-Linux `RLIMIT_AS` / memory-overcommit behavior (`macOS`, Windows, `cgroup v2` memory limits without `RLIMIT_AS`).
- **`known not to apply`:**
  - Polymorphic `inductive MList (α : Type)` inside Lean `v4.35.0` `prelude` mode without `Init`: rejected by Lean's LCNF compiler (`Unknown constant lcAny`); monomorphic list/option inductives compile cleanly.
  - Un-deduplicated NDJSON emission targeting `nanoda_bin 0.4.19`: `nanoda_bin` panics on duplicate `Expr` definitions (`Attempted to insert duplicate Expr`), so hash-consing against the loaded base stream is mandatory.
- **`unknown`:**
  - Exact thread count selected internally by `con-ron` when `ulimit -v 8 GiB` constrains `--jobs=8` (`VmPeak` reached `7,625 MiB`, implying `~5` workers spawned before thread creation fell back).

## Evidence

- Preserved standalone runnable artifacts (`2026-12-11`):
  - [`support/MirBase.lean`](support/MirBase.lean) — monomorphic `prelude`-only MIR AST + `MEq` Lean 4 base module (`123` lines; exports to `2,454` lines / `173,887` B `lean4export 3.1.0` NDJSON).
  - [`support/zc_mir_ndjson_driver.rs`](support/zc_mir_ndjson_driver.rs) — `#![feature(rustc_private)]` pure-Rust MIR-to-NDJSON serializer with base-cone `in`/`ie` pre-loading, hash-consed `Expr` DAG deduplication, naive-vs-deduped node accounting, multi-crate replica scaling, and per-item shard emission.
  - [`support/probe_zerocopy_ndjson_and_checker_scaling.py`](support/probe_zerocopy_ndjson_and_checker_scaling.py) — parameterized end-to-end benchmark harness measuring emission time, `zstd`/`gzip` compression, `/usr/bin/time -v` RSS, `/proc/<pid>/status` `VmPeak`, `ulimit -v` limits, and monolithic vs. sharded checking.
- Recorded toolchain and crate coordinates (`2026-12-11`):
  - `google/zerocopy@d633d6be90c9699564b24e856b1d51b4bcbe8f47` (`v0.8.66`)
  - `rust-lang/rust@739adecd444342128b4ef32cbbd8352856cb1651` (`1.102.0-nightly`)
  - `leanprover/lean4@eb6cafb7290e8bd5f2937522d8d804f58f02bafc` (`v4.35.0`, `leanexport 3.1.0`, `con-ron`, `nanoda_bin 0.4.19`)

## Revalidation

Run the preserved benchmark harness whenever upgrading `rustc`, `google/zerocopy`, `leanexport`, `con-ron`, or `nanoda_bin`:

```bash
python3 -B reports/zerocopy-real-scale-mir-ndjson-and-external-lean-checker-scaling/support/probe_zerocopy_ndjson_and_checker_scaling.py \
  --nightly-toolchain ~/.rustup/toolchains/nightly-2026-11-25-x86_64-unknown-linux-gnu \
  --lean-bin ~/.elan/toolchains/leanprover--lean4---v4.35.0/bin \
  --zerocopy-dir /path/to/zerocopy/zerocopy \
  --json-out /tmp/pkg2_reval.json
```

Pass `--skip-large` for a fast ~10 s check covering `MirBase.lean`, full single-crate `zerocopy` emission (`8,558` bodies), and both checkers. Verify `rc == 0` for `con-ron --verified --jobs={1,2,4}` and `nanoda_bin`, `dedup_ratio >= 20`, and `emit_s < 0.2 s` for single-crate `zerocopy`.
