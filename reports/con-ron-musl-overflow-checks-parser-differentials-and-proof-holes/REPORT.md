# `con-ron` From-Source `overflow-checks` Reproducibility, Static-PIE `musl` Scaling & Stack Cliff, NDJSON Parser Differentials, and Lean Soundness Proof-Hole Audit

## Summary

Empirical source builds, `80`-run multi-core benchmarks across four real `google/zerocopy@d633d6be` proof cones (`zc01`, `zc08`, `zc18`, `zc29`) plus full Lean `v4.35.0` `Init` (`329.68 MiB`), a `52`-case NDJSON parser-differential and adversarial export suite, and a full primary-source scan of all `831` `con-ron` and `2,271` `con-leche` Lean proof files establish four concrete results:

1. **Zero-dependency `--no-default-features` source builds under `[profile.release] overflow-checks = true` are 100% bit-for-bit reproducible and pass all `80` verification runs with zero integer-overflow panics (`rc=0`):** Compiling `leanprover/con-ron@dd8d8218` and upstream `master` (`f8771bc9`, `+2,019` commits) with `rustc 1.100.0` (`--no-default-features`, `0` external crates, `0` `unsafe`, `0` proc-macros, `0` `build.rs`, `lto = "fat"`, `codegen-units = 1`, `overflow-checks = true`) produces byte-identical binaries across distinct differently-sized source paths, distinct `CARGO_TARGET_DIR`s, and distinct `SOURCE_DATE_EPOCH` timestamps for both `glibc` (`2,829,216` B, `sha256: e5d0910c...cf0cd92`) and static-PIE `musl` (`2,946,416` B, `sha256: 35112bc9...127dbc5`, `0` `DT_NEEDED`). Under `-C linker=rust-lld`, `-C link-arg=-Wl,--build-id=none` fails (`rust-lld` rejects `-Wl,`); `-C link-arg=--build-id=none` succeeds (`[execution]`).
2. **Static-PIE `musl` (`+crt-static`) suffers catastrophic `mallocng` lock contention past `--jobs=2` (up to `13.2x` slower than `glibc` at `--jobs=8`) and hits a sharp thread-stack overflow cliff between `16 MiB` and `32 MiB`:** At `--jobs=1`, static-PIE `musl` is only `1.14x–1.31x` slower than `glibc --no-default-features` and uses `8%–19%` less peak RSS (`Init -j1`: `52.33 s` / `482.2 MiB` vs. `45.83 s` / `524.4 MiB` at `dd8d8218`; `35.04 s` / `259.6 MiB` vs. `28.03 s` / `282.1 MiB` at `f8771bc9`). Above `--jobs=2`, `musl`'s `mallocng` allocator stalls in kernel `sys` time (`Init -j8`: **`86.47 s`** with `379.78 s` sys vs. `glibc`'s **`9.54 s`** with `0.44 s` sys at `dd8d8218`; **`80.68 s`** with `384.73 s` sys vs. `glibc`'s **`6.13 s`** at `f8771bc9` — `2.30x` slower than `musl -j1`!). Meanwhile, `con-ron` overrides `musl`'s `128 KiB` default pthread stack with explicit `STACK_BYTES = 1 << 30` (`1 GiB`); counterfactual `musl` builds confirm that `128 KiB`, Rust's `2 MiB` default, **and** `16 MiB` all abort with `SIGABRT` (`rc=134`, stack overflow) on all five real cones (`zc01`–`Init`), while `>= 32 MiB` passes all five cleanly (`[source]` + `[execution]`).
3. **NDJSON parser differentials vs. strict RFC 8259 reveal lone-surrogate aliasing and unvalidated `meta` bytes in Lean `v4.35.0`'s bundled `con-ron@dd8d8218` — all closed in upstream `f8771bc9`:** In `dd8d8218`, `scan_fast.rs:990,1036-1062` silently maps lone UTF-16 surrogates (`\uD800`–`\uDFFF`) to `U+FFFD` (`rc=0`), causing distinct JSON strings (`"\uD800"` and `"\uFFFD"`, or `"\uD800\u0041"` and `"\uFFFDA"`) to alias to identical Lean names; `skip_braced` (`scan_fast.rs:1318-1345`) accepts non-JSON text, mismatched `{`/`]` brackets, and raw non-UTF-8 bytes (`\xff\xfe`) inside `{"meta":...}` (`rc=0`); `key_end` rejects escaped JSON keys (`{"\u0069n":...}`, `rc=3`); and unused forged `RecRule` RHS bodies are accepted (`rc=0`, while any exploit is rejected at `rc=1`). Upstream `f8771bc9` closes all four gaps (rejecting lone surrogates at `rc=1`, malformed/non-UTF-8 `meta` at `rc=3`, and forged unused `RecRule` RHS at `rc=1`, while accepting escaped JSON keys at `rc=0` and rejecting blank lines at `rc=3`). Both revisions reject duplicate JSON keys in non-`meta` objects (`rc=3`), decline `u64::MAX + 1` indices (`rc=2`), and block all kernel soundness exploits (`Expr.mdata`, forged `quotInfo`, `unsafe`/`partial`, duplicate names, cyclic/forward DAGs, non-positive inductives, forged `isK`, and `Expr.proj` from `Prop` into `Type`) with zero panics (`[source]` + `[execution]`).
4. **Full primary-source scan of `ConRon.Capstone.*` (`dd8d8218`), `ConRon.MainTheorem.*` (`f8771bc9`), and `con-leche` confirms zero `sorry`s, zero `admit`s, and zero custom `HashMap`/`Vec` axioms in the proved theorem closures:** Every external hole lives strictly in Aeneas's `TypesExternal.lean` and `FunsExternal.lean`: `6` Rust `std` models at `dd8d8218` (`Arc`, `Arc::{new,clone,deref,ptr_eq}`, `str::as_bytes`, with `model_exists_embedded` carrying one extra `_native.decide.ax_1` from `PINS_TEXT`), plus a `7`th non-trust `opaque` model (`kernel.pins_text.PINS_TEXT`) at `f8771bc9` that eliminates `_native.decide.ax_1` so all `10` `ConRon.MainTheorem.main_*` theorems depend solely on `[propext, Classical.choice, Quot.sound]`. `con-ron-core` avoids `std::collections::HashMap` entirely in favor of its own verified `ron::HashMap`. None of the Lean proof holes expose a direct `False` exploit via `proof.ndjson`, but external comparators using a separate JSON parser must defensively close the `dd8d8218` surrogate/key/meta parser differentials (`[source]`).

## Applicability

- **Examined subjects and relationships:**
  - `leanprover/con-ron@dd8d8218892c871276b1e569d3decbb368bba1b6` (the revision bundled as `bin/con-ron` in Lean `v4.35.0`, built upstream with default `mimalloc` feature; pinned to `leanprover/con-leche@67f04630d88718e81aa4d07ab64501f68f105398`) compared directly against upstream `master` `leanprover/con-ron@f8771bc976cf9c9e0ff91bf7ab21872e4fcfe0a1` (`+2,019` commits, adding `.olean` / `--compare` / modular modes, verified CLI driver extraction `ConRon.MainTheorem`, byte-array/UTF-8 literal checks, and stricter NDJSON scanning; pinned to `leanprover/con-leche@1b8e4fc303b165f592d9db11b93bb9dae0224013`).
  - Compiled from source with `rustc 1.100.0` (`0ef1bc386059596dada8fb65b50425aab2ea637a`, LLVM `23.1.5`) on Linux `x86_64` for both `x86_64-unknown-linux-gnu` (`glibc`) and `x86_64-unknown-linux-musl` (`+crt-static`, `rust-lld`, `-C link-self-contained=yes`, static-PIE), with `--no-default-features` (system allocator, zero external crates) and the workspace `[profile.release]` (`overflow-checks = true`, `lto = "fat"`, `codegen-units = 1`).
  - Exercised on four real `google/zerocopy@d633d6be90c9699564b24e856b1d51b4bcbe8f47` (`v0.8.66`) proof units recompiled and exported with Lean `v4.35.0` (`eb6cafb7290e8bd5f2937522d8d804f58f02bafc`) `lean` + `leanexport 3.1.0` (`Proof.verify`):
    - `zc01` (`01_usize_pointer_metadata`, Profile v1): `9,772,326` B (`9.32 MiB`), `179,334` lines, `1,552` `con-ron` declarations;
    - `zc08` (`08_byte_slice_split_at_unchecked`, Profile v2): `23,973,107` B (`22.86 MiB`), `442,362` lines, `2,625` declarations;
    - `zc18` (`18_must_use_profile_v2_identities`, Profile v2): `22,762,506` B (`21.71 MiB`), `418,534` lines, `2,533` declarations;
    - `zc29` (`29_array_metadata_and_trailing_slice_bounds`, Profile v2): `11,935,886` B (`11.38 MiB`), `210,281` lines, `2,468` declarations;
    - `Init` (full `import Init` module from Lean `v4.35.0`): `345,690,711` B (`329.68 MiB`), `6,452,984` lines, `57,920` declarations.
- **Relation to prior corpus reports:** Builds directly on `lean4-v435-con-ron-vs-nanoda-completeness-soundness-and-adversarial-export-audit` (which compared bundled `mimalloc` `con-ron@dd8d8218` against `nanoda_bin 0.4.19` and left from-source `--no-default-features` compilation unexamined) and `zerocopy-real-scale-mir-ndjson-and-external-lean-checker-scaling` (which measured bundled `con-ron` `RLIMIT_AS` / scaling on synthetic-replica MIR cones). This report supplies the missing from-source `--no-default-features` + `overflow-checks = true` build verification, bit-for-bit reproducibility proofs, static-PIE `musl` multi-core scaling and thread-stack cliff measurements, the `52`-case RFC 8259 parser-differential and adversarial matrix (`dd8d8218` vs. `f8771bc9`), and the exhaustive file-and-line Lean proof-hole/axiom ledger across both `con-ron` and `con-leche`.

## Findings

### 1. From-Source `--no-default-features` Builds Under `overflow-checks = true` and Bit-for-Bit Reproducibility

Basis: `source` (`Cargo.toml:20-30`, `crates/con-ron/Cargo.toml:22-45`) + `execution` (`support/probe_repro_and_musl_scaling.py`).

Both `leanprover/con-ron@dd8d8218` and `f8771bc9` hardcode `overflow-checks = true`, `lto = "fat"`, and `codegen-units = 1` in `[profile.release]` (`Cargo.toml:22-29`). Compiling `cargo build --release -p con-ron --no-default-features` removes the `mimalloc` / `libmimalloc-sys` / `cc` dependency edge completely (`this build's global allocator: system`, `0` external crates, `0` `unsafe` blocks, `0` proc-macros, `0` `build.rs`).

#### Bit-for-Bit Reproducibility Matrix (`con-ron@dd8d8218`, `rustc 1.100.0`, `CARGO_INCREMENTAL=0`)

| Target & Flags | Build A (`dirA`, `SOURCE_DATE_EPOCH=1700000000`) | Build B (`dirB_longer_path_name`, `SOURCE_DATE_EPOCH=1800000000` / `1850000000`) | Size (B) | Byte Diffs |
| :--- | :--- | :--- | ---: | ---: |
| **`x86_64-unknown-linux-gnu` (`glibc`)** with `--remap-path-prefix` (`src`, `target`, `rustup`), `-C codegen-units=1`, `-C link-arg=-Wl,--build-id=none` | `e5d0910c5bdf999ceab1a3a32d42144b2559c87529c36475dfa906ca8cf0cd92` | `e5d0910c5bdf999ceab1a3a32d42144b2559c87529c36475dfa906ca8cf0cd92` (same across `dirB` and `dirB_longer_path_name`) | `2,829,216` | **`0`** |
| **`x86_64-unknown-linux-musl` (static-PIE)** with `--remap-path-prefix`, `-C target-feature=+crt-static`, `-C linker=rust-lld`, `-C link-self-contained=yes`, `-C link-arg=--build-id=none` | `35112bc9f23b7290f1178cba8ba49e1b436eb4ead9493f03308d6faeb127dbc5` | `35112bc9f23b7290f1178cba8ba49e1b436eb4ead9493f03308d6faeb127dbc5` | `2,946,416` | **`0`** |
| **Negative control (`musl` static-PIE, NO `--remap-path-prefix`, NO `--build-id=none`)** | `35112bc9f23b7290f1178cba8ba49e1b436eb4ead9493f03308d6faeb127dbc5` | `35112bc9f23b7290f1178cba8ba49e1b436eb4ead9493f03308d6faeb127dbc5` | `2,946,416` | **`0`** |

Key build observations:
- **Linker flag distinction for `rust-lld`:** Passing `-C link-arg=-Wl,--build-id=none` when `-C linker=rust-lld` is active fails immediately (`rust-lld: error: unknown argument '-Wl,--build-id=none'`) because `rustc` invokes `rust-lld -flavor gnu` directly rather than through a C compiler driver. Use `-C link-arg=--build-id=none` for `rust-lld` and `-C link-arg=-Wl,--build-id=none` for `cc`/GNU `ld`.
- **Why `musl` matched even in the negative control:** `rust-lld` strips debug info (`--strip-debug`) and omits `.note.gnu.build-id` by default (confirmed via `readelf -n`), whereas GNU `ld` on `glibc` emits `.note.gnu.build-id` (`+120` B: `2,829,336` B with build-id vs. `2,829,216` B without). Because `con-ron --no-default-features` has zero external crates and `rustc` records workspace-relative panic file paths (`crates/con-ron-core/src/...`), no absolute build path appeared in `strings` on the `musl` binary; retaining `--remap-path-prefix` for `src`, `target`, and `RUSTUP_HOME` remains necessary to prevent cross-host `std` panic-path drift.
- **Zero overflow panics under `overflow-checks = true`:** All `80` benchmark runs across `zc01`, `zc08`, `zc18`, `zc29`, and `Init` (`dd8d8218` and `f8771bc9`, `glibc` and `musl`) returned `rc=0` with zero arithmetic-overflow panics.

### 2. Static-PIE `musl` Verification, `mallocng` Multi-Core Collapse, and Thread-Stack Cliff

Basis: `source` (`crates/con-ron/src/{driver.rs:112,pool.rs:262-265,bin/con-ron.rs:565-567}`) + `execution`.

#### Static-PIE ELF Verification (`dd8d8218` and `f8771bc9`)
- `file`: `ELF 64-bit LSB pie executable, x86-64, version 1 (SYSV), static-pie linked, not stripped`
- `ldd`: `statically linked`
- `readelf -d`: `FLAGS: BIND_NOW`, `FLAGS_1: NOW PIE`, **zero `DT_NEEDED` entries** (100% self-contained static-PIE).
- Binary size overhead vs. `glibc --no-default-features`: `+117,080` B (`+4.1%`) at `dd8d8218` (`2,946,416` B vs. `2,829,336` B; bundled `v4.35.0` `mimalloc` is `2,945,520` B) and `+125,392` B (`+3.1%`) at `f8771bc9` (`4,159,112` B vs. `4,033,720` B).

#### Multi-Core Scaling Matrix: `glibc` (`--no-default-features`) vs. Static-PIE `musl` (`mallocng`) vs. Bundled `mimalloc`

All `80` runs exited `rc=0` (`--verified`) with identical accepted declaration counts (`zc01`: `1,552`; `zc08`: `2,625`; `zc18`: `2,533`; `zc29`: `2,468`; `Init`: `57,920`):

| Revision & Cone | `--jobs` | `glibc` (`--no-default-features`) Wall / CPU (`usr`/`sys`) / RSS | Static-PIE `musl` (`mallocng`) Wall / CPU (`usr`/`sys`) / RSS | Bundled `v4.35.0` (`glibc` + `mimalloc`) Wall / CPU (`usr`/`sys`) / RSS | `musl` vs. `glibc` Wall Ratio |
| :--- | ---: | :--- | :--- | :--- | ---: |
| **`dd8d8218` `zc01`** (`9.32 MiB`) | `1` | `0.974 s` (`0.92`/`0.04 s`) / `83.5 MiB` | `1.274 s` (`1.11`/`0.15 s`) / `71.2 MiB` | `0.879 s` (`0.84`/`0.02 s`) / `141.1 MiB` | `1.31x` |
| | `2` | `0.801 s` (`0.93`/`0.06 s`) / `90.6 MiB` | `1.038 s` (`1.17`/`0.18 s`) / `75.2 MiB` | `0.729 s` (`0.86`/`0.03 s`) / `167.1 MiB` | `1.30x` |
| | `4` | `0.721 s` (`0.98`/`0.04 s`) / `99.9 MiB` | `1.202 s` (`1.61`/`0.88 s`) / `74.9 MiB` | `0.677 s` (`0.93`/`0.03 s`) / `222.1 MiB` | `1.67x` |
| | `8` | `0.660 s` (`1.01`/`0.07 s`) / `109.5 MiB` | `1.637 s` (`2.44`/`5.05 s`) / `92.1 MiB` | `0.644 s` (`0.95`/`0.06 s`) / `282.4 MiB` | **`2.48x`** |
| **`dd8d8218` `zc08`** (`22.86 MiB`) | `1` | `2.225 s` (`2.15`/`0.06 s`) / `185.8 MiB` | `2.799 s` (`2.47`/`0.32 s`) / `165.2 MiB` | `2.147 s` (`2.08`/`0.06 s`) / `275.8 MiB` | `1.26x` |
| | `2` | `1.629 s` (`2.31`/`0.07 s`) / `215.6 MiB` | `2.239 s` (`2.92`/`0.51 s`) / `165.8 MiB` | `1.482 s` (`2.06`/`0.08 s`) / `301.2 MiB` | `1.37x` |
| | `4` | `1.591 s` (`2.47`/`0.10 s`) / `266.8 MiB` | `2.944 s` (`4.66`/`2.53 s`) / `177.3 MiB` | `1.402 s` (`2.13`/`0.07 s`) / `345.9 MiB` | `1.85x` |
| | `8` | `1.540 s` (`2.42`/`0.11 s`) / `287.5 MiB` | `3.582 s` (`6.15`/`10.38 s`) / `189.2 MiB` | `1.338 s` (`2.24`/`0.09 s`) / `353.7 MiB` | **`2.33x`** |
| **`dd8d8218` `zc18`** (`21.71 MiB`) | `1` | `3.219 s` (`3.09`/`0.12 s`) / `187.8 MiB` | `3.839 s` (`3.49`/`0.34 s`) / `162.7 MiB` | `2.761 s` (`2.67`/`0.08 s`) / `286.1 MiB` | `1.19x` |
| | `2` | `1.897 s` (`2.92`/`0.08 s`) / `219.4 MiB` | `3.291 s` (`4.57`/`0.88 s`) / `186.5 MiB` | `1.712 s` (`2.63`/`0.06 s`) / `290.5 MiB` | `1.73x` |
| | `4` | `1.582 s` (`3.11`/`0.08 s`) / `262.6 MiB` | `3.684 s` (`7.10`/`3.74 s`) / `213.3 MiB` | `1.760 s` (`2.93`/`0.38 s`) / `348.9 MiB` | `2.33x` |
| | `8` | `1.609 s` (`3.41`/`0.15 s`) / `372.6 MiB` | `4.600 s` (`10.99`/`15.13 s`) / `218.2 MiB` | `1.385 s` (`2.81`/`0.17 s`) / `436.5 MiB` | **`2.86x`** |
| **`dd8d8218` `zc29`** (`11.38 MiB`) | `1` | `3.529 s` (`3.45`/`0.07 s`) / `154.7 MiB` | `4.282 s` (`3.98`/`0.29 s`) / `130.2 MiB` | `3.230 s` (`3.17`/`0.05 s`) / `217.8 MiB` | `1.21x` |
| | `2` | `2.294 s` (`3.59`/`0.07 s`) / `161.1 MiB` | `3.998 s` (`6.21`/`0.66 s`) / `132.1 MiB` | `1.999 s` (`3.13`/`0.05 s`) / `244.5 MiB` | `1.74x` |
| | `4` | `1.586 s` (`3.67`/`0.05 s`) / `199.2 MiB` | `6.205 s` (`11.44`/`8.08 s`) / `138.0 MiB` | `1.480 s` (`3.40`/`0.04 s`) / `270.1 MiB` | `3.91x` |
| | `8` | `1.298 s` (`3.98`/`0.14 s`) / `248.5 MiB` | `10.201 s` (`20.97`/`45.34 s`) / `189.1 MiB` | `1.214 s` (`3.68`/`0.09 s`) / `470.8 MiB` | **`7.86x`** |
| **`dd8d8218` `Init`** (`329.68 MiB`) | `1` | `45.827 s` (`44.88`/`0.93 s`) / `524.4 MiB` | `52.332 s` (`48.73`/`3.59 s`) / `482.2 MiB` | `38.190 s` (`37.65`/`0.53 s`) / `566.5 MiB` | `1.14x` |
| | `2` | `22.652 s` (`40.06`/`0.44 s`) / `563.5 MiB` | `48.533 s` (`78.38`/`12.05 s`) / `488.9 MiB` | `22.191 s` (`39.45`/`0.53 s`) / `597.2 MiB` | `2.14x` |
| | `4` | `13.979 s` (`41.02`/`0.43 s`) / `609.5 MiB` | `69.244 s` (`137.88`/`95.56 s`) / `500.0 MiB` | `13.425 s` (`40.00`/`0.54 s`) / `635.9 MiB` | `4.95x` |
| | `8` | **`9.536 s`** (`43.50`/`0.44 s`) / `696.2 MiB` | **`86.474 s`** (`207.83`/`379.78 s`) / `511.9 MiB` | **`8.754 s`** (`38.88`/`0.48 s`) / `818.7 MiB` | **`9.07x`** |
| **`f8771bc9` `zc01`** (`9.32 MiB`) | `1` / `8` | `0.613 s` (`45.5 MiB`) / `0.227 s` (`66.5 MiB`) | `0.745 s` (`38.8 MiB`) / `1.058 s` (`4.10 s` sys, `47.2 MiB`) | — | `1.22x` / **`4.66x`** |
| **`f8771bc9` `zc08`** (`22.86 MiB`) | `1` / `8` | `1.395 s` (`86.5 MiB`) / `0.688 s` (`110.3 MiB`) | `1.716 s` (`71.5 MiB`) / `1.912 s` (`6.39 s` sys, `73.2 MiB`) | — | `1.23x` / **`2.78x`** |
| **`f8771bc9` `zc18`** (`21.71 MiB`) | `1` / `8` | `1.599 s` (`91.2 MiB`) / `0.661 s` (`131.2 MiB`) | `1.876 s` (`72.0 MiB`) / `2.720 s` (`10.83 s` sys, `80.8 MiB`) | — | `1.17x` / **`4.11x`** |
| **`f8771bc9` `zc29`** (`11.38 MiB`) | `1` / `8` | `1.482 s` (`75.6 MiB`) / `0.518 s` (`101.9 MiB`) | `1.864 s` (`63.5 MiB`) / `2.938 s` (`12.00 s` sys, `67.0 MiB`) | — | `1.26x` / **`5.67x`** |
| **`f8771bc9` `Init`** (`329.68 MiB`) | `1` / `8` | `28.033 s` (`282.1 MiB`) / **`6.131 s`** (`376.2 MiB`) | `35.038 s` (`259.6 MiB`) / **`80.682 s`** (`384.73 s` sys, `265.7 MiB`) | — | `1.25x` / **`13.16x`** |

Three decisive architectural takeaways follow:
1. **`musl` `mallocng` collapses under multi-threaded `con-ron` (`--jobs >= 4`)**: Because each `con-ron` phase-B worker repeatedly allocates and drops scratch `Vec` / `ron::HashMap` buffers per checked declaration, `musl`'s global `mallocng` lock turns `8` workers into a `futex` storm (`379.78 s`–`384.73 s` kernel `sys` time on `Init`, making `-j8` `1.65x`–`2.30x` *slower* than `-j1`). Static-PIE `musl --no-default-features` deployments must therefore always pass **`--jobs=1`** (or at most `--jobs=2`, which yields only `7%–20%` speedup over `-j1`), never the default `min(hw_threads, 16)`.
2. **`glibc --no-default-features` dominates for multi-core TCB-minimal deployment:** Removing `mimalloc` (`0` external crates, `0` `unsafe`) costs only `4%–9%` wall time on `Init -j8` (`9.54 s` vs. `8.75 s`) while reducing peak RSS by **`15%–47%`** (`696 MiB` vs. `819 MiB` on `Init`; `249 MiB` vs. `471 MiB` on `zc29`).
3. **Upstream `f8771bc9` delivers a `1.56x–2.91x` wall speedup and `1.85x–2.84x` RSS reduction over `dd8d8218`** across every cone (`Init -j8` `glibc`: `9.54 s` / `696.2 MiB` -> `6.13 s` / `376.2 MiB`; `zc01 -j8`: `0.66 s` / `109.5 MiB` -> `0.23 s` / `66.5 MiB`).

#### Exact `musl` Worker Thread-Stack Cliff (`128 KiB` vs. `16 MiB` vs. `32 MiB`)

`con-ron` spawns both its main checking thread (`crates/con-ron/src/bin/con-ron.rs:565-567`) and every phase-B worker (`crates/con-ron/src/pool.rs:262-265`) with `std::thread::Builder::new().stack_size(STACK_BYTES)`, where `STACK_BYTES = 1 << 30` (`1 GiB`, `crates/con-ron/src/driver.rs:112`). This bypasses `musl`'s `128 KiB` default pthread stack. Counterfactual `musl` static-PIE builds (`dd8d8218`, `--jobs=1`) modifying only `.stack_size` / `STACK_BYTES` establish the exact survival floor:

| Thread Stack Configuration (`musl` static-PIE) | `zc01` | `zc08` | `zc18` | `zc29` | `Init` | Observed Outcome |
| :--- | :--- | :--- | :--- | :--- | :--- | :--- |
| `.stack_size` removed + `RUST_MIN_STACK=131072` (`128 KiB` musl native default) | `rc=134` | `rc=134` | `rc=134` | `rc=134` | `rc=134` | `fatal runtime error: stack overflow, aborting` (`SIGABRT`) |
| `.stack_size` removed, `RUST_MIN_STACK` unset (Rust `2 MiB` default) | `rc=134` | `rc=134` | `rc=134` | `rc=134` | `rc=134` | `fatal runtime error: stack overflow, aborting` (`SIGABRT`) |
| Explicit `STACK_BYTES = 16 << 20` (`16 MiB`) | **`rc=134`** | **`rc=134`** | **`rc=134`** | **`rc=134`** | **`rc=134`** | `fatal runtime error: stack overflow, aborting` (`SIGABRT`) |
| Explicit `STACK_BYTES = 32 << 20` (`32 MiB`) | `rc=0` | `rc=0` | `rc=0` | `rc=0` | `rc=0` | All 5 cones accepted cleanly |
| Explicit `STACK_BYTES` = `64 MiB`, `128 MiB`, `256 MiB`, `1 GiB` (upstream) | `rc=0` | `rc=0` | `rc=0` | `rc=0` | `rc=0` | All 5 cones accepted cleanly |

Any `RLIMIT_AS`-constrained build that lowers `STACK_BYTES` below `1 GiB` must stay **strictly above `16 MiB`** (minimum `32 MiB` for `zc01`–`Init`; `>= 64–128 MiB` recommended for deeper proof DAGs).

### 3. NDJSON Parser Differential Matrix vs. Strict RFC 8259 & 52-Case Adversarial Export Suite

Basis: `source` (`crates/con-ron-core/src/frontend/{scan_fast.rs,scan_types.rs,export_c.rs,nat_decimal.rs}` at `dd8d8218`; `scan_scanner.rs` at `f8771bc9`) + `execution` (`support/probe_con_ron_parser_and_adversarial.py`, `52` cases across `dd8d8218` glibc, `dd8d8218` musl, and `f8771bc9` glibc; `dd8d8218` glibc and `dd8d8218` musl returned identical exit codes on `52/52` cases, with zero panics).

#### Part A: Parser Differentials vs. Strict RFC 8259 (`28` Cases)

| Case | Input / Trigger | Strict RFC 8259 / `serde_json` | `con-ron@dd8d8218` | `con-ron@f8771bc9` | Root Cause & Security Impact |
| :--- | :--- | :--- | :--- | :--- | :--- |
| `P01a` / `P01b` | Lone UTF-16 surrogates `\uD800` / `\uDC00` in `Name` | **Reject** | **`rc=0` (ACCEPT)** | **`rc=1` (REJECT)** | `dd8d8218` `scan_fast.rs:990,1036-1062` silently substitutes `U+FFFD`; `f8771bc9` rejects (`string escapes a surrogate without its pair`) |
| `P01c` / `P01d` | Two decls named `"\uD800"` & `"\uFFFD"` (or `"\uD800\u0041"` & `"\uFFFDA"`) | **Reject** (Python `json` keeps distinct!) | **`rc=1` (dup decl ``)** | **`rc=1` (bad surrogate)** | **Empirical aliasing proof:** in `dd8d8218`, `\uD800` collides with `\uFFFD` to the exact same Lean `Name`; any comparator using Python `json` or raw-string matching sees two distinct names |
| `P01e` | Valid surrogate pair `\uD83D\uDE00` (`U+1F600`) | Accept | `rc=0` | `rc=0` | Agree |
| `P02a` / `P02b` | Duplicate JSON key in record (`"str":"a","str":"b"`) or top-level (`"in":100,"in":101`) | Ambiguous (`serde_json`/Python: last-wins) | **`rc=3` (`duplicate key`)** | **`rc=3` (`duplicate key`)** | `con-ron` uses a `seen` bitmask on every non-`meta` object (`scan_fast.rs:1494`); stricter than `serde_json` |
| `P02c` | Duplicate JSON key inside `{"meta":...}` | Ambiguous (last-wins) | `rc=0` | `rc=0` | Both accept duplicate keys inside `meta` |
| `P03a` | Index `u64::MAX + 1` (`18446744073709551616`) | Valid JSON number (`u64` decode err) | `rc=2` (`IndexOverflow`) | `rc=2` (`IndexOverflow`) | Clean `CheckError::Native` decline (`scan_fast.rs:761-786`) |
| `P03b` | Negative index (`{"in":-1,...}`) | Valid JSON number | `rc=3` (`expected a decimal number`) | `rc=3` | Clean syntax rejection |
| `P03c` / `P03d` | `bvar: u32::MAX` & `u64::MAX`; sparse `il: u32::MAX` | Valid | `rc=0` | `rc=0` | Parsed as `u64` without `u32` truncation; sparse IDs fall back to `IdTable` `HashMap` |
| `P03e` / `P03f` | Leading zero (`0100`); scientific notation (`1e2`) | Reject (`0100`); Accept (`1e2`) | `rc=3` / `rc=3` | `rc=3` / `rc=3` | `num_end` (`scan_fast.rs:740-749`) accepts plain decimal integers only |
| `P03g` | Quoted `natVal` with leading zeros (`"natVal":"00042"`) | Valid JSON string | `rc=0` | `rc=0` | `scan_quoted_nat` (`scan_fast.rs:1123`) accepts any non-empty ASCII digit run |
| `P04` | Escaped JSON object key (`{"\u0069n":100,...}`) | **Accept** (`"\u0069n"` == `"in"`) | **`rc=3` (`expected a key`)** | **`rc=0` (ACCEPT)** | `dd8d8218` `key_end` (`scan_fast.rs:156`) forbids `\`; `f8771bc9` `scan_scanner.rs:385-393` delegates to `str_close` |
| `P05a` | Deep nesting in `meta` (`2,000` nested `[...]`) | Valid (`serde_json` default limit `128` rejects) | `rc=0` | `rc=0` | Iterative `u64` depth counter; no recursion stack risk |
| `P05b` | Non-JSON garbage in `meta`: `{"meta":{not valid json at all !!!}}` | **Reject** | **`rc=0` (ACCEPT)** | **`rc=3` (REJECT)** | `dd8d8218` `skip_braced` (`scan_fast.rs:1318-1345`) skips balanced braces without JSON syntax checks; closed in `f8771bc9` |
| `P05c` | Mismatched brackets in `meta`: `{"meta":{"x":[}]}` | **Reject** | **`rc=0` (ACCEPT)** | **`rc=3` (REJECT)** | `dd8d8218` `skip_braced` counts `{`/`[` and `}`/`]` interchangeably with one counter; closed in `f8771bc9` |
| `P05d` | Raw non-UTF-8 bytes in `meta`: `{"meta":{"k":"\xff\xfe"}}` | **Reject** | **`rc=0` (ACCEPT)** | **`rc=3` (REJECT)** | `dd8d8218` `skip_braced` calls `str_close` without `utf8_decode`; closed in `f8771bc9` |
| `P05e` | `5,000`-deep `Level.succ` DAG chain | Valid | `rc=0` | `rc=0` | Handled cleanly under `1 GiB` stack (`0.046 s`) |
| `P06a` | Trailing tokens on line (`{...} trailing`) | **Reject** | `rc=3` (`trailing bytes`) | `rc=3` | Clean rejection (`scan_fast.rs:4118`) |
| `P06b` / `P06c` | Raw invalid UTF-8 (`\xff\xfe`) or WTF-8 surrogate (`\xed\xa0\x80`) in string | **Reject** | `rc=3` (`BadUtf8`) | `rc=1` | Rejected by custom `utf8_decode` (`scan_fast.rs:924-985`) |
| `P06d` | Blank / whitespace-only LF lines | Non-standard NDJSON | **`rc=0` (`LineRec::Blank`)** | **`rc=3` (`expected a JSON object`)** | `f8771bc9` tightens line framing to reject blank lines |
| `P06e` / `P06f` | CRLF (`\r\n`) without blank lines; missing final LF | Valid | `rc=0` / `rc=0` | `rc=0` / `rc=0` | Both accept CRLF and EOF-terminated final line |
| `P06g` | Leading UTF-8 BOM (`\xef\xbb\xbf`) | **Reject** (RFC 8259 §8.1) | `rc=3` | `rc=3` | Clean rejection |

#### Part B: Semantic & Kernel Adversarial Export Controls (`23` Cases)

| Case | Attack / Edge Case | `con-ron@dd8d8218` | `con-ron@f8771bc9` | Mechanism |
| :--- | :--- | :--- | :--- | :--- |
| `S01` | `Expr.mdata` node | `rc=3` (`UnknownKey`) | `rc=3` | Absent from `lean4export 3.1.0` schema |
| `S02a` / `S02b` | `quot` unknown kind `"bogus"` / forged `Quot : Type 0` | `rc=3` / **`rc=2` (declined)** | `rc=3` / **`rc=1` (rejected)** | `quot_kind_of` (`export_c.rs:1887`); pinned quotient shape check |
| `S03a` / `S03b` / `S03c` | `opaque`: valid / ill-typed body / `isUnsafe: true` | `rc=0` / `rc=1` / `rc=2` | `rc=0` / `rc=1` / `rc=2` | `opaque` values are fully typechecked; unsafe declines (`export_c.rs:1984`) |
| `S04a`–`S04d` | `def.safety` = `"unsafe"` / `"partial"`; `axiom` / `inductive` `isUnsafe: true` | `rc=2` (all 4) | `rc=2` (all 4) | All non-`"safe"` / unsafe decls declined (`export_c.rs:842,1933,1952`) |
| `S05` / `S06a` | Duplicate constant name; self-cyclic `def` | `rc=1` / `rc=1` | `rc=1` / `rc=1` | Rejected (`duplicate declaration` / `unknown constant`) |
| `S06b`–`S06d` | Forward `Expr` ref, self-cyclic `Expr`, forward `Level` ref | `rc=3` (all 3) | `rc=3` (all 3) | Single-pass DAG table rejects forward/self ID references |
| `S07` | Huge `natVal` DoS: `10k` / `50k` / `250k` decimal digits | `0.048` / `0.048` / `0.175 s` (`musl`: `0.429 s`), `rc=0` | `0.058` / `0.060` / `0.095 s`, `rc=0` | `nat_decimal.rs:41-55` chunks `19` digits (`10^19 < 2^64`) via `u128` `mul_add_small`, `O(limbs²/19)` |
| `S08` | Non-strictly-positive inductive `(BadPos → MyBool) → BadPos` | `rc=1` | `rc=1` | Rejected (`nested positivity: non positive occurrence`) |
| `S09a` / `S09b` | Forged `MyBool.rec` rule RHS (unused vs. exploited in `thm`) | **`rc=0`** / `rc=1` | **`rc=1`** / `rc=1` | `dd8d8218` ignores stream rules and uses generated recursor; `f8771bc9` also rejects unused forged rule RHS types |
| `S09c`–`S09e` | Forged `k=true` on 2-ctor `MyBool`; valid `k=true` on 1-ctor `Prop`; forged `k=false` on K-eligible `Prop` | `rc=1` / `rc=0` / `rc=1` | `rc=1` / `rc=0` / `rc=1` | `rec_k_error` (`export_c.rs:1416`) validates `k` against generated recursor |
| `S10a` / `S10b` | `PropBox : Prop` holding `MyBool` (control) / `Expr.proj` extracting `MyBool` into `Type` | `rc=0` / `rc=1` | `rc=0` / `rc=1` | Rejected (`projection from a propositional structure must be a proposition`, `arena/core.rs:313`) |

### 4. Exhaustive Primary-Source Audit of Lean Soundness Proof Holes & Assumptions

Basis: `source` (comment-stripped full scan of `333` `.lean` files in `con-ron@dd8d8218/proof/`, `498` `.lean` files in `con-ron@f8771bc9/proof/`, `874` `.lean` files in `con-leche@67f04630`, and `1,397` `.lean` files in `con-leche@1b8e4fc3`, plus `OVERVIEW.md` §8, `proof/ConRon/Capstone.lean:608-901`, `proof/ConRon/MainTheorem.lean:1-336`, `proof/ConRon/Generated/{Types,Funs}External.lean`, and `ConLeche/SetTheory/Core.lean:100-134`).

#### Zero `sorry` / `admit` / Custom `axiom` Verification
- **In `con-ron@dd8d8218/proof/` and `f8771bc9/proof/`:** Zero `sorry`, zero `admit`, and zero custom `axiom` declarations exist in any imported proof module. The only matches are Aeneas's unused generator templates (`ConRon/Generated/{Types,Funs}External_Template.lean`, replaced by the hand-filled `{Types,Funs}External.lean` definitions below) and a unit test for the sorry-frontier tool (`ConRon/Tools/FrontierTest.lean:16,18,24`).
- **In `con-leche@67f04630` and `1b8e4fc3`:** Zero `sorry`/`admit`/custom `axiom`s in the proof closure (`ConLeche/Challenge.lean` is an explicitly unimported statement-preview file whose proofs live in `ConLeche/MainTheorem.lean`; `tests/**` are test fixtures).
- **Zero `HashMap` or `Vec` custom axioms:** `con-ron-core` never imports `std::collections::HashMap` in production code (only in `#[cfg(test)]`); it implements its own pure-Rust chained hash map (`crates/con-ron-core/src/ron/hashmap{,2}.rs`), verified from scratch in `ConRon/Refine/HashMap*.lean`. `Vec` and `Slice` use Aeneas's standard pure-list model (`Aeneas.Std`).

#### Complete Proof-Hole, Axiom, and Modeling-Boundary Ledger

| # | Item / Theorem / Boundary | Exact Location (`dd8d8218` / `f8771bc9`) | Statement / Model | Classification | Exploitable via Crafted `proof.ndjson`? |
| :--- | :--- | :--- | :--- | :--- | :--- |
| 1 | `alloc.sync.Arc` (type hole) | `proof/ConRon/Generated/TypesExternal.lean:41-42` | `@[reducible] def alloc.sync.Arc (T : Type) : Type := T` | Rust stdlib hole (Aeneas external type) | **No** (no interior mutability, `get_mut`, `make_mut`, or `Weak` in `con-ron-core`, enforced by style lint; `Arc` used only for pinned trees, not arena handles) |
| 2 | `alloc.sync.Arc.{new, clone, deref}` (3 function holes) | `proof/ConRon/Generated/FunsExternal.lean:25-26, 44-48, 54-57` | All three modeled as `ok x` (identity) | Rust stdlib holes (Aeneas external functions) | **No** (atomic refcount bump/deref cannot alter immutable contents; OOM aborts `SIGABRT`) |
| 3 | `alloc.sync.Arc.ptr_eq` (function hole) | `proof/ConRon/Generated/FunsExternal.lean:36-38` | `def alloc.sync.Arc.ptr_eq ... : Result Bool := ok false` | Rust stdlib under-approximation (fast-path skip) | **No** (sound for accept direction because every `ptr_eq` fast path—`expr::beq`, `level::beq`, memo lookup—is reflexive; a fast-path hit implies slow-path equality) |
| 4 | `core.str.Str.as_bytes` (function hole) | `proof/ConRon/Generated/FunsExternal.lean:71-72` | `def core.str.Str.as_bytes (s : Str) : Result (Slice Std.U8) := ok s` | Aeneas representation identity (zero trust) | **No** (`Str` is already `Slice U8` in `Aeneas.Std`; only called on `PINS_TEXT`) |
| 5 | `kernel.pins_text.PINS_TEXT` & `_native.decide.ax_1` | `dd8d8218`: `Capstone.lean:889-899`; `f8771bc9`: `FunsExternal.lean:85-90` | `dd8d8218`: transparent `toStr` constant adds `kernel.pins_text.PINS_TEXT._native.decide.ax_1` to `*_embedded` theorems. `f8771bc9`: `opaque PINS_TEXT_value : Str := Slice.new Std.U8` (`0` extra axioms!) | Embedded constant encoding (zero soundness trust; theorems hold for *any* decoded pin bytes) | **No** (soundness is parametric in `pins`; even empty pins are sound and merely decline `Nat.div`/`Nat.mod`) |
| 6 | Checked arithmetic (`overflow-checks = true`) | `Cargo.toml:22-23`; Aeneas `Scalar` semantics | Aeneas models integer overflow as `fail .integerOverflow`; Rust release wraps unless `overflow-checks = true` | **Soundness-critical build assumption** (discharged by `[profile.release] overflow-checks = true`) | **No when enabled**; **YES if stripped** (recompiling with `overflow-checks = false` breaks refinement wherever a `usize`/`u64`/`u32` counter or index wraps) |
| 7 | `ConRon.Capstone` driver/pool premises (`h1`–`h8`, `hreads`, `hpins`) | `dd8d8218`: `Capstone.lean:615-778`, `bin/con-ron.rs:348-535`, `pool.rs:247-287` | Assumes unverified `check_main` invokes stages `h1`–`h8` in order in `--verified` mode with embedded pins, `HandleSource` reads file bytes in order (`ReadsAs`), and `parallel_all` covers `0..pend.len` (`ParallelAll`) | Unverified driver & thread-pool seam (`dd8d8218` only; narrowed in `f8771bc9`) | **No via `proof.ndjson` alone** in default `--verified` mode; **bypassed** if caller passes `--trusted`, `--pins FILE`, or `--no-pins` |
| 8 | `ConRon.MainTheorem` `StdIo` / `PoolSound` / `CodesSound` (`f8771bc9`) | `f8771bc9`: `MainTheorem.lean:27-64`, `crates/con-ron/src/{std_io.rs,pool.rs,bin/con-ron.rs}` | `driver::cli::run_args` itself is extracted & verified (`CanGive`); trusts only that `StdIo` reads a single unchanged filesystem snapshot (`FS`), `parallel_all` partitions claims in strictly increasing order (`PoolSound`), and `bin/con-ron.rs` `main` forwards UTF-8 args & returns `run_args`'s exit code | Narrowed OS/IO & thread-pool seam (`f8771bc9`) | **No** for single-file static NDJSON input; TOCTOU file mutation in place during a run is outside the snapshot model |
| 9 | `CheckError::Native` partial correctness | `OVERVIEW.md` §8.2; `export_c.rs:178` | `2^27` arena table cap and `u64` index overflow return `CheckError::Native` (`rc=2`), never `Ok` | Partial correctness (completeness gap only) | **No** (can cause denial-of-service / decline, never an unsound accept) |
| 10 | `con-leche` foundation (`SetTheory V` & kernel axioms) | `ConLeche/SetTheory/Core.lean:100-134`; `Capstone.lean:883-887`; `MainTheorem.lean:308-336` | Assumes a model `V` of ZFC + `ω`-chain of Grothendieck universes (`univChain_tg`) plus Lean's standard `[propext, Classical.choice, Quot.sound]`, Lean kernel soundness, Charon/Aeneas translation fidelity, and `rustc`/`std` | Metatheory & compiler TCB | **No** (standard Lean metatheory floor; zero unproved CIC/defeq/recursor/universe holes exist in `ConLeche`) |
| 11 | Statement-scope boundary (`model_exists` vs. `jsonWithTheoremFalse`) | `Capstone.lean:679-778`; `ConLeche/Challenge.lean:78-93` | `model_exists` proves the stream's *parsed* records are consistent; `no_False_declaration` checks one canonical 4-line JSON shape for `False` | Specification boundary (not a proof hole) | **External-comparator risk if misused:** `con-ron` exiting `0` proves the parsed stream is consistent, NOT that it contains a specific target theorem or matches an external JSON parser's view of `Name`s (see `dd8d8218` lone-surrogate aliasing `P01c` and `meta` gap `P05b`–`P05d`) |

## Boundaries

- **`not examined`:**
  - Alternative pure-Rust allocators on static-PIE `musl` (e.g., `mimalloc` or `jemalloc` compiled against `musl`, or `talc`/`dlmalloc`) were not benchmarked because the goal here was specifically the zero-external-crate, zero-`unsafe` `--no-default-features` TCB build.
  - Direct `.olean` checking (`--olean`), `--compare`, and `--modular` modes introduced in `con-ron@f8771bc9` were not benchmarked or adversarially fuzzed; `f8771bc9` was tested in its NDJSON `--verified` mode to measure its exact delta against Lean `v4.35.0`'s bundled `dd8d8218`.
  - Independent re-elaboration of `proof/ConRon/` via `lake build` (requiring the patched Aeneas Lean library and Mathlib cache) was not re-executed; `#guard_msgs` axiom censuses and `sorry`-freedom were verified by primary-source inspection across all `3,102` `.lean` files in `con-ron` and `con-leche`.
  - Cross-machine bit-for-bit reproducibility across different host Linux distributions or `rustc` versions was not tested (reproducibility was verified across distinct differently-sized source paths, target dirs, and `SOURCE_DATE_EPOCH` values on one `x86_64` Linux host with `rustc 1.100.0`).
- **`known not to apply`:**
  - Multi-threaded `musl --no-default-features` scaling (`--jobs >= 4`): empirically proven to degrade performance (`1.65x–2.30x` slower than `-j1` on `Init`, `7.86x–13.16x` slower than `glibc -j8`) due to `mallocng` global lock contention.
  - Worker thread stacks `<= 16 MiB` (`128 KiB`, `2 MiB`, `16 MiB`): empirically proven to abort with `SIGABRT` (`rc=134`) on all five tested real cones (`zc01`, `zc08`, `zc18`, `zc29`, `Init`).
  - Passing `-C link-arg=-Wl,--build-id=none` with `-C linker=rust-lld`: fails linking (`rust-lld` requires bare `--build-id=none`).

## Evidence

- Preserved standalone runnable probes (`2026-12-11`):
  - [`support/probe_con_ron_parser_and_adversarial.py`](support/probe_con_ron_parser_and_adversarial.py) — `52`-case standalone NDJSON parser-differential (`P01`–`P06`) and adversarial semantic export (`S01`–`S10`) harness.
  - [`support/probe_repro_and_musl_scaling.py`](support/probe_repro_and_musl_scaling.py) — parameterized bit-for-bit reproducibility (`dirA` vs. `dirB_longer_path_name`, distinct `SOURCE_DATE_EPOCH`) and `glibc` vs. static-PIE `musl` multi-core scaling harness.
- Primary upstream source artifacts inspected (`2026-12-11`):
  - `leanprover/con-ron@dd8d8218892c871276b1e569d3decbb368bba1b6` (`Cargo.toml:20-30`, `crates/con-ron/Cargo.toml:22-45`, `crates/con-ron/src/{bin/con-ron.rs:542-581,driver.rs:108-113,pool.rs:247-287}`, `crates/con-ron-core/src/frontend/{scan_fast.rs:149-162,740-786,898-1132,1318-1345,1494,4097-4120,export_c.rs:842,1416,1887-2018,nat_decimal.rs:1-55}`, `crates/con-ron-core/src/arena/core.rs:313`, `crates/con-ron-core/src/ron/hashmap.rs:1-45`, `OVERVIEW.md:850-905`, `proof/ConRon/Capstone.lean:1-140,608-901`, `proof/ConRon/Generated/{Types,Funs}External.lean`).
  - `leanprover/con-ron@f8771bc976cf9c9e0ff91bf7ab21872e4fcfe0a1` (`OVERVIEW.md:1464-1525`, `crates/con-ron-core/src/frontend/scan_scanner.rs:385-393`, `proof/ConRon/Generated/FunsExternal.lean:74-91`, `proof/ConRon/MainTheorem.lean:1-336`).
  - `leanprover/con-leche@67f04630d88718e81aa4d07ab64501f68f105398` and `1b8e4fc303b165f592d9db11b93bb9dae0224013` (`ConLeche/Challenge.lean`, `ConLeche/MainTheorem.lean`, `ConLeche/SetTheory/Core.lean:100-134`).
  - `leanprover/lean4@eb6cafb7290e8bd5f2937522d8d804f58f02bafc` (`v4.35.0`), `rust-lang/rust@0ef1bc386059596dada8fb65b50425aab2ea637a` (`1.100.0`), `google/zerocopy@d633d6be90c9699564b24e856b1d51b4bcbe8f47` (`zerocopy/proofs/{01,08,18,29}_*`).

## Revalidation

```bash
# 1. Re-run bit-for-bit reproducibility and glibc vs. static-PIE musl scaling
python3 -B reports/con-ron-musl-overflow-checks-parser-differentials-and-proof-holes/support/probe_repro_and_musl_scaling.py \
  --con-ron-repo /path/to/con-ron \
  --rev dd8d8218892c871276b1e569d3decbb368bba1b6 \
  --cone zc01=/path/to/zc01.ndjson \
  --cone Init=/path/to/Init.ndjson \
  --jobs 1,2,4,8 \
  --json-out /tmp/con_ron_repro_musl.json

# 2. Re-run the 52-case NDJSON parser-differential and adversarial export suite
python3 -B reports/con-ron-musl-overflow-checks-parser-differentials-and-proof-holes/support/probe_con_ron_parser_and_adversarial.py \
  --bin dd8d_glibc=/path/to/con-ron-dd8d8218-glibc \
  --bin dd8d_musl=/path/to/con-ron-dd8d8218-musl \
  --bin head_glibc=/path/to/con-ron-f8771bc9-glibc \
  --json-out /tmp/con_ron_parser_adv.json
```

When upgrading `con-ron` or `rustc`: (1) verify `bit_for_bit_identical == true` for both `glibc` and `musl` static-PIE builds and confirm `overflow-checks = true` remains in `[profile.release]`; (2) check whether `musl` `--jobs=8` still regresses behind `--jobs=1` on `Init`; (3) confirm `P01a`/`P01b` (lone surrogates) and `P05b`–`P05d` (`meta` non-JSON/non-UTF-8) remain rejected on newer revisions; and (4) re-scan `proof/` for `sorry`/`admit`/`axiom` and diff `proof/ConRon/Generated/{Types,Funs}External.lean` and `OVERVIEW.md` §8.1.
