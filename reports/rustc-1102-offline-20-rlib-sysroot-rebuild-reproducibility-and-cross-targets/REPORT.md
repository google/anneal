# Offline 20-rlib `library/sysroot` Rebuild: Bit-for-Bit Reproducibility, MIR-Preserving Size Budget, Verbatim `zerocopy` Callee Census, and Cross-Target Viability

## Summary

On `rustc 1.102.0-nightly` (`3ef0c22cdb86ac42dc6b8f0f1ec36857daa6f2a1`, LLVM 23.1.5) and `nightly-2026-11-25` (`739adecd444342128b4ef32cbbd8352856cb1651`, LLVM 23.1.6), rebuilding the standard-library sysroot strictly offline from the installed `rust-src` component (`library/sysroot/Cargo.toml`, `library/Cargo.lock`, and the 31-crate `library/vendor/` directory kept read-only) yields four operational invariants:

1. **Bit-for-bit reproducibility across distinct-length source and build roots, `SOURCE_DATE_EPOCH`, and `-j1` vs. `-j8`:**
   - Default `library/sysroot/Cargo.toml` (`default = ["panic-unwind"]`) builds **20 `.rlib` archives** (`alloc`, `cfg_if`, `compiler_builtins`, `core`, `getopts`, `hashbrown`, `libc`, `panic_abort`, `panic_unwind`, `proc_macro`, `rustc_demangle`, `rustc_literal_escaper`, `rustc_std_workspace_{alloc,core,std}`, `std`, `std_detect`, `sysroot`, `test`, `unwind`; enabling `--features backtrace` adds 6 backtrace crates for 26 total).
   - Without path remapping, moving the read-only `library/` tree between distinct-length paths (`/tmp/src_a/library` vs. `/tmp/sysroot_source_longer_path_b/library`) causes **20/20 `.rlib`s to differ** in `lib.rmeta` (`.rmeta` section), panic-location `.rodata.str1.1` / `.data.rel.ro..Lanon.*` / `.llvm.<hash>` symbols, and (under `--profile dist`, which enables `debug = 1` and `-C embed-bitcode=yes`) `.debug_line`, `.debug_str`, `.rela.debug_*`, and `.llvmbc`.
   - Adding **`--remap-path-prefix=<library_dir>=/rustc/library`** alone (with `rustc`'s default `--remap-path-scope=all`, `CARGO_INCREMENTAL=0`, `--offline --locked`, and `CARGO_TARGET_DIR` outside read-only `library/`) achieves **20/20 byte-identical SHA-256 digests** (`0` host-path leaks) in both `--release` and `--profile dist` across differing source paths, differing build-root paths (`/tmp/sys_a` vs. `/tmp/sysroot_build_longer_path_b`), differing `SOURCE_DATE_EPOCH` (`1700000000` vs. `1800000000`), and `-j1` vs. `-j8`. Restricting scope to `--remap-path-scope=object` (the scope used by Cargo's `trim-paths = "object"`) breaks **20/20 `.rlib`s** via unremapped `lib.rmeta` source paths; explicit `--remap-path-scope=all` + `-Z remap-cwd-prefix=/build/cwd` makes scope safety manifest.
2. **Compatibility and size budget of `-Z always-encode-mir=yes -Z embed-metadata=yes -Z mir-preserve-ub=yes -Z mir-opt-level=0`:**
   - All 20 sysroot crates (and all 26 with `--features backtrace`) compile cleanly (`rc=0`) in **20.5–22.3 s** at `-j8` (**46.0–47.5 s** at `-j1`) with **1.24–1.31 GiB peak RSS**.
   - The 20 rebuilt `--release` `.rlib`s total **88.22 MB raw** (**27.66 MB `zstd -10`**, **24.25 MB `zstd -19`**), which is **22.9% smaller raw / 17.8% smaller `zstd -19`** than stock rustup's matching 20-crate `.rlib` + `.rmeta` pair (**114.36 MB raw / 29.51 MB `zstd -19`**; stock ships `-Z embed-metadata=no`, keeping `.rmeta` separate from `.rlib`), and adds only **+4.56 MB raw (+5.45%) / +1.15 MB `zstd -19` (+4.98%)** over an embedded-metadata rebuild without `-Z always-encode-mir=yes -Z mir-preserve-ub=yes -Z mir-opt-level=0`.
3. **Verbatim `google/zerocopy` (`v0.8.66`) residual un-MIR'd callee census:**
   - Compiling verbatim `google/zerocopy` across `--no-default-features`, `--features alloc`, `--features std`, `--features derive`, and `--features alloc,std,derive` against the rebuilt Clean 20-rlib `--sysroot` (`0` `ET_DYN` files; all adversarial `extern crate {thiserror_impl,serde_derive,rustc_driver}` fail with `E0463`) succeeds with **`0` `E0460` mismatches**, **`0` `E0463` errors**, and **`0` concrete external callees missing MIR** (versus `13` direct and `18–20` transitive concrete callees missing MIR under the stock rustup sysroot, blocking traversal of `178–245` deeper `core`/`alloc` callees).
   - Every remaining non-MIR external callee reachable from `zerocopy` is strictly irreducible: `16–19` `core::intrinsics::*`, `2–5` `extern` lang/allocator hooks (`core::panicking::*::panic_impl`, `alloc::alloc::{__rust_alloc,__rust_alloc_zeroed,__rust_no_alloc_shim_is_unstable_v2}`), `0` inline-asm bodies, and `42–49` un-monomorphized trait method declarations without default bodies.
4. **Cross-target offline rebuild viability (zero cross-C-toolchains installed):**
   - `thumbv7m-none-eabi`: `library/sysroot/Cargo.toml` fails in `std` (`target_os = "none"`, 14 errors); `library/alloc/Cargo.toml` cleanly builds all **3 `.rlib`s** (`core`, `alloc`, `compiler_builtins`, 12.63 s) and passes downstream `no_std`+`alloc` `--emit=metadata` and `--crate-type=rlib`.
   - `wasm32-unknown-unknown`: `library/sysroot/Cargo.toml` cleanly builds **21 `.rlib`s** (default, including `dlmalloc`, 15.85 s) or **20 `.rlib`s** (`--no-default-features`, 15.97 s) because `wasm32` automatically drops `dylib`; downstream `std` `--emit=metadata` and `--crate-type=rlib` both exit `0`.
   - `aarch64-unknown-linux-gnu` (`nightly-2026-11-25`, zero `aarch64-linux-gnu-gcc`): stock `library/sysroot/Cargo.toml` `cargo build` fails **only** when linking `libstd.so` (`std/Cargo.toml` specifies `crate-type = ["dylib", "rlib"]`, invoking host `cc -mfix-cortex-a53-843419`), whereas `cargo check` (`--emit=metadata`) succeeds cleanly (**20 `.rmeta`s**, 13.44 s), and changing `std/Cargo.toml` to `crate-type = ["rlib"]` builds all **20 `.rlib`s** cleanly in 17.00 s with zero cross-linker and passes downstream `--emit=metadata` and `--crate-type=rlib`.
   - `x86_64-unknown-linux-musl` (zero `musl-gcc`): stock `library/sysroot/Cargo.toml` `cargo build` (default features) succeeds cleanly (**20 `.rlib`s**, `crt-static-default: true` drops `dylib` automatically) and passes downstream `--emit=metadata` and `--crate-type=rlib`; only linking a final `--crate-type=bin` executable requires the musl self-contained CRT/libc objects (`rcrt1.o`/`crt1.o`/`Scrt1.o`, `crti.o`, `crtbeginS.o`/`crtbegin.o`, `crtendS.o`/`crtend.o`, `crtn.o`, plus `libc.a`/`libunwind.a`).

## Applicability

- **Direct subjects:**
  - `rust-lang/rust@3ef0c22cdb86ac42dc6b8f0f1ec36857daa6f2a1` (`rustc 1.102.0-nightly`, 2026-11-11, LLVM `23.1.5`) paired with `rust-lang/cargo@c07ac2c4d12237effc4b94f4543769b421790045` (`cargo 1.102.0-nightly`, 2026-11-06) and components `rust-src` and `rustc-dev` on `x86_64-unknown-linux-gnu`.
  - `rust-lang/rust@739adecd444342128b4ef32cbbd8352856cb1651` (`rustc 1.102.0-nightly`, 2026-11-24, LLVM `23.1.6`) with `rust-src` and `rust-std-aarch64-unknown-linux-gnu` for the `aarch64-unknown-linux-gnu` cross-target probe.
  - `google/zerocopy@d633d6be90c9699564b24e856b1d51b4bcbe8f47` (`v0.8.66`, unmodified) for the verbatim external callee MIR census.
- **Relationship among subjects:** Extends the companion `rustc 1.102` sysroot isolation and offline `-Z build-std` report (`rustc-1102-sysroot-options-envdep-buildstd-and-mir-completeness`) from single-crate `-Z build-std` vendoring to full standalone offline `library/sysroot/Cargo.toml` rebuilding, byte-for-byte reproducibility across host paths, MIR-preserving storage budgets, whole-crate `zerocopy` MIR coverage, and cross-target matrix viability.
- **Host/OS scope:** Observed on Linux `x86_64` (`gcc` host linker present; zero cross-compilers `aarch64-linux-gnu-gcc`, `musl-gcc`, `arm-none-eabi-gcc`, `clang`, or standalone `lld` in `PATH`). Reproducibility and `rustc_private` MIR-presence semantics are target-independent for ELF `.rlib`s; Mach-O/PE archive and linker behaviors are not covered.

## Findings

### 1. Offline 20-rlib `library/sysroot/Cargo.toml` Build & Bit-for-Bit Reproducibility

Basis: source (`rust-src/library/{Cargo.toml,sysroot/Cargo.toml,Cargo.lock,vendor/}`) + execution (`support/probe_sysroot_repro_and_budget.py`).

#### 1.1 Exact Offline Read-Only Build Invocation

Keeping `rust-src/library/` strictly read-only (`chmod -R a-w`), all 20 default sysroot `.rlib`s build offline with an empty `CARGO_HOME` and `CARGO_INCREMENTAL=0`:

```bash
CARGO_HOME=/tmp/build/cargo_home \
CARGO_TARGET_DIR=/tmp/build/target \
CARGO_INCREMENTAL=0 \
CARGO_NET_OFFLINE=true \
RUSTC_BOOTSTRAP=1 \
RUSTFLAGS="-Zforce-unstable-if-unmarked -Zalways-encode-mir=yes -Zembed-metadata=yes -Zmir-preserve-ub=yes -Zmir-opt-level=0 --cfg=bootstrap --remap-path-scope=all --remap-path-prefix=${LIB_DIR}=/rustc/library -Zremap-cwd-prefix=/build/cwd" \
cargo +nightly build \
  --manifest-path "${LIB_DIR}/sysroot/Cargo.toml" \
  --target x86_64-unknown-linux-gnu \
  --release --offline --locked \
  --config 'source.crates-io.replace-with="vendored-sources"' \
  --config "source.vendored-sources.directory=\"${LIB_DIR}/vendor\""
```

Under Cargo `1.102`'s default `build_dir_new_layout`, each `.rlib` is emitted under `target/<triple>/<profile>/build/<pkg>/<unit_id>/out/lib<crate>[-<unit_id>].rlib` (`std` produces `libstd.rlib` without a hash suffix because `std` is a workspace member with `crate-type = ["dylib", "rlib"]` and `c_extra_filename = false` on its library target).

#### 1.2 Reproducibility Matrix Across Distinct-Length Source & Build Roots, Timestamps, and `-j`

Two independent read-only copies of `rust-src/library/` at differing path lengths (`/tmp/src_a/library` vs. `/tmp/sysroot_source_longer_path_b/library`) were compiled into differing build roots (`/tmp/sys_a` vs. `/tmp/sysroot_build_longer_path_b`) with differing `SOURCE_DATE_EPOCH` (`1700000000` vs. `1800000000`) and differing parallelism (`-j1` vs. `-j8`):

| Profile | Remapping configuration | Identical `.rlib`s (SHA-256) | Host-path leaks | Dissected differing members / ELF sections |
|---|---|---:|---:|---|
| `--release` (`debug=0`) | None (`no_remap`) | **0 / 20** | 20 / 20 | `lib.rmeta` (`.rmeta` section in all 20 crates); `.rcgu.o` (`.rodata.str1.1`, `.data.rel.ro..Lanon.*`, `.symtab`/`.strtab`, and `.llvm.<hash>` symbol names in `getopts`, `hashbrown`, `rustc_demangle`, `std`, `test`, etc. via `#[track_caller]` panic `Location` paths) |
| `--release` (`debug=0`) | `--remap-path-prefix=<lib>=/rustc/library --remap-path-scope=object` | **0 / 20** | 20 / 20 | `lib.rmeta` retains unremapped `<lib>` paths in all 20 crates (e.g., `core`: `55,894,346 B` vs. `55,913,666 B`) |
| `--release` (`debug=0`) | `--remap-path-prefix=<lib>=/rustc/library` (default scope = `all`) | **20 / 20** | **0 / 20** | None (0 bytes differ) |
| `--release` (`debug=0`) | `--remap-path-scope=all` + `--remap-path-prefix=<lib>=/rustc/library` + `-Z remap-cwd-prefix=/build/cwd` | **20 / 20** | **0 / 20** | None (0 bytes differ) |
| `--profile dist` (`debug=1`, `cgu=1`, `embed-bitcode=yes`, `force-frame-pointers=non-leaf`) | None (`no_remap`) | **0 / 20** | 20 / 20 | All `--release` diffs **plus** `.debug_line`, `.debug_str`, `.rela.debug_info`, `.rela.debug_line`, and `.llvmbc` in all 20 `.rcgu.o` objects |
| `--profile dist` | `--remap-path-prefix=<lib>=/rustc/library` (default scope = `all`) | **20 / 20** | **0 / 20** | None (0 bytes differ) |
| `--profile dist` | `--remap-path-scope=all` + `--remap-path-prefix=<lib>=/rustc/library` + `-Z remap-cwd-prefix=/build/cwd` | **20 / 20** | **0 / 20** | None (0 bytes differ) |

**Key findings from byte-level dissection:**
- **Archive headers (`ar tv`) are unconditionally deterministic:** `rustc`'s archive writer emits zeroed timestamps (`0`) and `0/0` ownership regardless of `SOURCE_DATE_EPOCH` (`1700000000` vs. `1800000000`).
- **Parallelism (`-j1` vs. `-j8`) introduces zero non-determinism** in either `--release` or `--profile dist`.
- **Why `--remap-path-prefix=<lib>=/rustc/library` alone also closed `DW_AT_comp_dir` in `--profile dist`:** Cargo invokes `rustc` with `cwd = <workspace_root>` (which is `<lib>`), not the caller's shell `cwd` (`/tmp/sys_a`). Remapping `<lib>` therefore simultaneously remaps source paths, `Location::file()` strings, `lib.rmeta` `SourceMap` entries, DWARF `DW_AT_comp_dir`, and `.llvmbc` metadata. Explicitly passing `--remap-path-scope=all` and `-Z remap-cwd-prefix=/build/cwd` (plus remapping `CARGO_TARGET_DIR` if any build script generates source in `OUT_DIR`) is recommended defensively because `--remap-path-scope=object` (the scope emitted by Cargo's stable `trim-paths = "object"`) breaks `lib.rmeta` reproducibility across all 20 crates.

---

### 2. `-Z mir-preserve-ub=yes -Z mir-opt-level=0` Compatibility, Timing, RSS, and Size Budget

Basis: execution (`support/probe_sysroot_repro_and_budget.py`, `zstd` levels `-10` and `-19`, `/usr/bin/time -v`).

All 20 default crates (`alloc`, `cfg_if`, `compiler_builtins`, `core`, `getopts`, `hashbrown`, `libc`, `panic_abort`, `panic_unwind`, `proc_macro`, `rustc_demangle`, `rustc_literal_escaper`, `rustc_std_workspace_{alloc,core,std}`, `std`, `std_detect`, `sysroot`, `test`, `unwind`) and all 26 `--features backtrace` crates (+`addr2line`, `adler2`, `gimli`, `memchr`, `miniz_oxide`, `object`) compile cleanly with `-Z always-encode-mir=yes -Z embed-metadata=yes -Z mir-preserve-ub=yes -Z mir-opt-level=0`.

| Sysroot configuration (`x86_64-unknown-linux-gnu`) | Files | Raw bytes (MB) | `zstd -10` (MB) | `zstd -19` (MB) | Uncontended wall time | Peak RSS |
|---|---:|---:|---:|---:|---|---:|
| Stock rustup `rust-std` (all 27 `.rlib` only; `-Z embed-metadata=no`) | 27 | 37,227,148 (37.23) | 7,994,423 (7.99) | 7,220,923 (7.22) | N/A | N/A |
| Stock rustup `rust-std` (all 27 `.rlib` + `.rmeta`) | 54 | 130,810,842 (130.81) | 39,717,283 (39.72) | 35,145,548 (35.15) | N/A | N/A |
| Stock rustup `rust-std` (matching 20 `.rlib` + `.rmeta`) | 40 | 114,357,181 (114.36) | 33,415,004 (33.42) | 29,512,555 (29.51) | N/A | N/A |
| Rebuilt 20 `.rlib` (`--release`, `-Z embed-metadata=yes`, **no** MIR flags) | 20 | 83,664,474 (83.66) | 26,353,679 (26.35) | 23,098,352 (23.10) | — | 1,307,808 KB (1.25 GiB) |
| **Rebuilt 20 `.rlib` (`--release`, `-Z always-encode-mir=yes -Z embed-metadata=yes -Z mir-preserve-ub=yes -Z mir-opt-level=0`)** | **20** | **88,218,780 (88.22)** | **27,664,035 (27.66)** | **24,254,826 (24.25)** | **20.5–22.3 s (`-j8`) / 46.0–47.5 s (`-j1`)** | **1,249,648–1,297,160 KB (~1.25 GiB)** |
| Rebuilt 20 `.rlib` (`--profile dist`, same 4 MIR flags) | 20 | 112,183,568 (112.18) | 33,110,798 (33.11) | 29,247,309 (29.25) | 29.6–29.8 s (`-j8`) / 42.7–44.4 s (`-j1`) | 1,280,956–1,314,940 KB (~1.25 GiB) |
| Rebuilt 26 `.rlib` (`--release --features backtrace`, same 4 MIR flags) | 26 | 103,816,244 (103.82) | 33,772,943 (33.77) | 29,655,776 (29.66) | — | 1,300,708 KB (1.24 GiB) |

**Per-crate breakdown of the 20 rebuilt `--release` MIR-preserving `.rlib`s (`88,218,780 B` total):** `core` dominates at `55,844,114 B` (63.3%), followed by `std` (`9,140,956 B`), `alloc` (`6,043,974 B`), `compiler_builtins` (`5,539,608 B`), `libc` (`3,705,740 B`), `test` (`2,654,850 B`), `proc_macro` (`2,390,326 B`), `hashbrown` (`1,217,238 B`), `std_detect` (`684,590 B`), `rustc_demangle` (`485,538 B`), `getopts` (`336,482 B`), `rustc_literal_escaper` (`95,400 B`), `unwind` (`20,778 B`), `panic_unwind` (`17,998 B`), `rustc_std_workspace_std` (`9,868 B`), `rustc_std_workspace_core` (`8,414 B`), `cfg_if` (`7,650 B`), `panic_abort` (`7,004 B`), `rustc_std_workspace_alloc` (`4,336 B`), and `sysroot` (`3,916 B`).

**Storage delta summary:** Because stock rustup builds `rust-std` with `-Z embed-metadata=no` (storing metadata in separate `.rmeta` files) plus `debug=1` and bitcode (`profile.dist`), the 20 rebuilt `--release` MIR-preserving `.rlib`s are **26.14 MB smaller raw (-22.9%)** and **5.26 MB smaller under `zstd -19` (-17.8%)** than stock rustup's matching 20-crate `.rlib` + `.rmeta` set. Enabling `-Z always-encode-mir=yes -Z mir-preserve-ub=yes -Z mir-opt-level=0` adds only **+4.56 MB raw (+5.45%)** and **+1.15 MB `zstd -19` (+4.98%)** over the same embedded-metadata `--release` rebuild without those three MIR flags.

---

### 3. Verbatim `google/zerocopy` Residual Un-MIR'd Callee Census & Clean Sysroot Isolation

Basis: execution (`support/mir_census_driver.rs`, `support/probe_zerocopy_census_and_cross.py` on `google/zerocopy@d633d6be90c9699564b24e856b1d51b4bcbe8f47`).

A standalone `rustc_private` driver linked with private `DT_RPATH` to `<toolchain>/lib` (`LD_LIBRARY_PATH` unset) first verified Clean Sysroot isolation on the rebuilt 20-rlib directory (`0` `.so` files, `20` `.rlib` files): all four adversarial inputs (`extern crate thiserror_impl;`, `#![feature(rustc_private)] extern crate thiserror_impl;`, `extern crate serde_derive;`, `#![feature(rustc_private)] extern crate rustc_driver;`) failed with `E0463: can't find crate`.

Then the driver walked every local MIR body in `tcx.mir_keys(())` (using `tcx.mir_for_ctfe` for `Const`/`AssocConst`/`AnonConst`/`Static` and `tcx.optimized_mir` for `Fn`/`AssocFn`/`Closure`, skipping local `#[rustc_intrinsic]` declarations) and computed both the **direct** external callee set (`ty::FnDef(did, _)`) and the **full transitive closure** across all external callees with `tcx.is_mir_available(did) == true`:

| Sysroot | `zerocopy` feature flags | `rc` / `E0460` / `E0463` | Local `mir_keys` | Direct ext MIR avail / missing | Transitive ext MIR avail | Transitive concrete MIR missing | Transitive `core::intrinsics` | Transitive `extern` foreign | Transitive inline asm | Transitive trait decls (no default) |
|---|---|---|---:|---:|---:|---:|---:|---:|---:|---:|
| **Rebuilt 20-rlib Clean** | `--no-default-features` | `0` / `0` / `0` | 8,558 | 143 / **0** | 329 | **0** | 16 | 2 | 0 | 42 |
| **Rebuilt 20-rlib Clean** | `--features alloc` | `0` / `0` / `0` | 8,583 | 157 / **0** | 393 | **0** | 17 | 5 | 0 | 44 |
| **Rebuilt 20-rlib Clean** | `--features std` | `0` / `0` / `0` | 8,585 | 159 / **0** | 433 | **0** | 19 | 5 | 0 | 49 |
| **Rebuilt 20-rlib Clean** | `--features derive` | `0` / `0` / `0` | 9,373 | 143 / **0** | 329 | **0** | 16 | 2 | 0 | 42 |
| **Rebuilt 20-rlib Clean** | `--features alloc,std,derive` | `0` / `0` / `0` | 9,400 | 159 / **0** | 433 | **0** | 19 | 5 | 0 | 49 |
| Stock rustup | `--no-default-features` | `0` / `0` / `0` | 8,558 | 130 / **13** | 151 | **18** | 12 | 0 | 0 | 39 |
| Stock rustup | `--features alloc` | `0` / `0` / `0` | 8,583 | 144 / **13** | 175 | **18** | 14 | 3 | 0 | 41 |
| Stock rustup | `--features std` | `0` / `0` / `0` | 8,585 | 146 / **13** | 188 | **20** | 15 | 3 | 0 | 43 |
| Stock rustup | `--features derive` | `0` / `0` / `0` | 9,373 | 130 / **13** | 151 | **18** | 12 | 0 | 0 | 39 |
| Stock rustup | `--features alloc,std,derive` | `0` / `0` / `0` | 9,400 | 146 / **13** | 188 | **20** | 15 | 3 | 0 | 43 |

**Exact residual non-MIR leaves under the rebuilt 20-rlib Clean `--sysroot`:**
- **Concrete external callees missing MIR:** **0** across all 5 feature combinations. By contrast, stock rustup leaves `18–20` concrete non-inline `core`/`std` callees without MIR (`core::panicking::{panic,panic_fmt,panic_nounwind,panic_nounwind_fmt,unreachable_default_msg}`, `core::fmt::{Formatter::{debug_struct,debug_struct_field2_finish,debug_tuple,pad,write_str},DebugStruct::{field,finish},DebugTuple::{field,finish}}`, `core::str::from_utf8`, `core::result::unwrap_failed::unwrap_failed_inner`, `core::num::imp::{overflow_panic::pow,int_log10::panic_for_nonpositive_argument}`, `core::slice::index::slice_index_fail`, `core::io::error::os_functions::get_os_functions`), truncating transitive call-graph discovery by `178–245` functions.
- **Exact `extern` foreign symbols reachable from `zerocopy`:**
  - `--no-default-features` / `--features derive` (2 symbols): `core::panicking::panic_fmt::panic_impl`, `core::panicking::panic_nounwind_fmt::runtime::panic_impl` (`extern "Rust"` panic lang hooks).
  - `--features alloc` / `--features std` / `--features alloc,std,derive` (+3 symbols = 5 total): `alloc::alloc::__rust_alloc`, `alloc::alloc::__rust_alloc_zeroed`, `alloc::alloc::__rust_no_alloc_shim_is_unstable_v2` (global allocator shim hooks).
- **Zero `E0460` with `zerocopy-derive`:** In native builds where both `zerocopy-derive` (proc-macro) and `zerocopy` receive `--sysroot=<rebuilt_clean_sysroot>`, `zerocopy-derive` compiles cleanly against the rebuilt `libproc_macro` / `libstd` `.rlib`s and expands inside `zerocopy` with `0` `E0460` crate-mismatch errors.
- **Important `rustc_private` 1.102 query detail:** Calling `tcx.optimized_mir(did)` on `DefKind::Const`/`AssocConst`/`AnonConst` panics (`do not use optimized_mir for constants`); MIR walkers over `tcx.mir_keys(())` must dispatch constants and statics to `tcx.mir_for_ctfe(did)`.

---

### 4. Cross-Target Offline Sysroot Rebuild Viability (Zero Cross-C-Toolchains)

Basis: source (`rustc --print target-spec-json`, `library/std/Cargo.toml`) + execution (`support/probe_zerocopy_census_and_cross.py`).

Host environment had **none** of `aarch64-linux-gnu-gcc`, `musl-gcc`, `arm-none-eabi-gcc`, `clang`, `lld`, or `rust-lld` on `PATH`.

| Target triple | Toolchain | Manifest & command | `rc` | Wall time | Emitted std artifacts | Downstream target test (`--sysroot <rebuilt>`) | Root cause / notes |
|---|---|---|---:|---:|---|---|---|
| `thumbv7m-none-eabi` | `nightly` (`3ef0c22cd`) | `sysroot/Cargo.toml` (`build`) | 101 | 36.53 s | 14 `.rlib` (stopped at `std`) | N/A | `target_os = "none"` lacks `std` OS layer (`std/src/sys/random/mod.rs:121` — 14 errors) |
| **`thumbv7m-none-eabi`** | `nightly` (`3ef0c22cd`) | **`alloc/Cargo.toml` (`build`)** | **0** | **12.63 s** | **3 `.rlib`** (`core`, `alloc`, `compiler_builtins`) | `no_std`+`alloc`: `--emit=metadata` `rc=0`, `--crate-type=rlib` `rc=0` | Clean zero-linker `no_std`+`alloc` sysroot |
| `thumbv7m-none-eabi` | `nightly` (`3ef0c22cd`) | `core/Cargo.toml` (`build`) | 0 | 9.07 s | 1 `.rlib` (`core`) | `alloc` unavailable (`E0463`) | Core-only subset |
| **`wasm32-unknown-unknown`** | `nightly` (`3ef0c22cd`) | **`sysroot/Cargo.toml` (`build`, default)** | **0** | **15.85 s** | **21 `.rlib`** (includes `dlmalloc`) | `std` (`Vec`): `--emit=metadata` `rc=0`, `--crate-type=rlib` `rc=0` | Target auto-drops `dylib`, so zero linker invoked |
| **`wasm32-unknown-unknown`** | `nightly` (`3ef0c22cd`) | **`sysroot/Cargo.toml` (`build --no-default-features`)** | **0** | **15.97 s** | **20 `.rlib`** | `std` (`Vec`): `--emit=metadata` `rc=0`, `--crate-type=rlib` `rc=0` | Drops `panic_unwind` cleanly |
| `aarch64-unknown-linux-gnu` | `nightly-2026-11-25` (`739adecd4`) | `sysroot/Cargo.toml` (`build`, unmodified) | 101 | 15.84 s | 14 `.rlib` / 15 `.rmeta` | N/A | Fails **only** linking `libstd.so` (`std/Cargo.toml` has `crate-type = ["dylib", "rlib"]`; host `cc` rejects `-mfix-cortex-a53-843419`). Stripping `--crate-type dylib` in a `RUSTC_WRAPPER` alone fails downstream (`extern location for std does not exist at .../libstd.so`). |
| **`aarch64-unknown-linux-gnu`** | `nightly-2026-11-25` (`739adecd4`) | **`sysroot/Cargo.toml` (`check`, `--emit=metadata`)** | **0** | **13.44 s** | **20 `.rmeta`** | Metadata-only check succeeds | Zero cross-C-linker required |
| **`aarch64-unknown-linux-gnu`** | `nightly-2026-11-25` (`739adecd4`) | **`sysroot/Cargo.toml` (`build`, temp copy with `std/Cargo.toml` `crate-type = ["rlib"]`)** | **0** | **17.00 s** | **20 `.rlib`** | `std` (`Vec`): `--emit=metadata` `rc=0`, `--crate-type=rlib` `rc=0` | Proves all 20 `aarch64` `.rlib`s build offline with zero `aarch64-linux-gnu-gcc` once `dylib` is omitted from `std` |
| **`x86_64-unknown-linux-musl`** | `nightly` (`3ef0c22cd`) | **`sysroot/Cargo.toml` (`build`, default)** | **0** | **60.90 s** | **20 `.rlib`** | `std` (`Vec`): `--emit=metadata` `rc=0`, `--crate-type=rlib` `rc=0` | `crt-static-default: true` emits `dropping unsupported crate type dylib`, avoiding linker invocation completely |
| `x86_64-unknown-linux-musl` | `nightly` (`3ef0c22cd`) | `sysroot/Cargo.toml` (`build --no-default-features`) | 101 | 16.29 s | 13 `.rlib` | N/A | `E0463: can't find crate for panic_unwind` unless `-C panic=abort` is passed |

**Exact `x86_64-unknown-linux-musl` CRT/libc `.o` requirements for binary linking:**
Building all 20 `.rlib`s and compiling downstream `.rmeta`/`.rlib` libraries for `x86_64-unknown-linux-musl` requires **zero** musl CRT objects and **zero** `musl-gcc`. Linking a final `--crate-type=bin` executable against the rlib-only Clean `--sysroot` fails in `ld` (`cannot find crtend.o`, `cannot find crtn.o`, plus glibc static warnings when falling back to host `cc`). From `rustc -Z unstable-options --print target-spec-json --target x86_64-unknown-linux-musl` (`crt-objects-fallback: "musl"`), full self-contained musl binary linking requires:
- **Pre-link CRT objects (`lib/rustlib/x86_64-unknown-linux-musl/lib/self-contained/`):**
  - Static PIE (`static-pic-exe`, default): `rcrt1.o`, `crti.o`, `crtbeginS.o`
  - Static non-PIE (`static-nopic-exe`): `crt1.o`, `crti.o`, `crtbegin.o`
  - Dynamic PIE (`dynamic-pic-exe`): `Scrt1.o`, `crti.o`, `crtbeginS.o`
  - Dynamic non-PIE (`dynamic-nopic-exe`): `crt1.o`, `crti.o`, `crtbegin.o`
  - Dylib (`static-dylib` / `dynamic-dylib`): `crti.o`, `crtbeginS.o`
- **Post-link CRT objects:** `crtendS.o` + `crtn.o` (PIE / dylib) or `crtend.o` + `crtn.o` (non-PIE).
- **Static C/unwind archives:** `libc.a` (musl) and `libunwind.a` (provided by upstream `rust-std-x86_64-unknown-linux-musl` under `self-contained/`).

## Boundaries

- **Known not to apply:**
  - `--remap-path-scope=object` (including Cargo's stable `[profile.*] trim-paths = "object"`) does **not** achieve bit-for-bit `.rlib` reproducibility across source roots because `lib.rmeta` retains unremapped paths on all 20/20 crates.
  - `library/sysroot/Cargo.toml` does **not** build on bare-metal `no_std` targets (`thumbv7m-none-eabi`); use `library/alloc/Cargo.toml` (for `core`+`alloc`+`compiler_builtins`) or `library/core/Cargo.toml`.
  - Stripping `--crate-type dylib` solely inside a `RUSTC_WRAPPER` does **not** work around `library/std/Cargo.toml`'s `crate-type = ["dylib", "rlib"]` on `aarch64-unknown-linux-gnu` because Cargo still passes `--extern std=.../libstd.so` to downstream crates (`proc_macro`, `rustc-std-workspace-std`, `test`, `sysroot`).
  - An rlib-only `x86_64-unknown-linux-musl` Clean `--sysroot` does **not** link final `--crate-type=bin` executables without the self-contained musl CRT `.o` + `libc.a` + `libunwind.a` files (or an external musl cross-linker).
- **Not examined:**
  - Cross-OS reproducibility (e.g., building the same `x86_64-unknown-linux-gnu` sysroot on macOS vs. Linux hosts) and non-ELF targets (`x86_64-apple-darwin`, `x86_64-pc-windows-msvc`).
  - Reproducibility of `--features backtrace` across distinct source roots (size/RSS was measured; 20-crate default reproducibility was measured in both `release` and `dist`).
  - Monomorphized binary-level `collect_and_partition_mono_items` census of `std::fs`/`std::net` consumers calling `extern "C"` libc functions or `compiler_builtins` inline assembly (verbatim `google/zerocopy` library crates do not reach `libc` `extern "C"` symbols or `compiler_builtins` inline asm).

## Evidence

- **Upstream sources inspected (2026-12-11):**
  - `rust-lang/rust@3ef0c22cdb86ac42dc6b8f0f1ec36857daa6f2a1` (`rust-src` component): `library/Cargo.toml`, `library/sysroot/Cargo.toml`, `library/std/Cargo.toml`, `library/Cargo.lock`, `library/vendor/` (31 crates), `manifest-rust-std-x86_64-unknown-linux-gnu`, and `rustc -Z unstable-options --print target-spec-json --target x86_64-unknown-linux-musl`.
  - `rust-lang/rust@739adecd444342128b4ef32cbbd8352856cb1651`: `library/sysroot/Cargo.toml`, `library/std/Cargo.toml`, `target-spec-json` for `aarch64-unknown-linux-gnu`.
  - `google/zerocopy@d633d6be90c9699564b24e856b1d51b4bcbe8f47` (`v0.8.66`, unmodified `Cargo.toml` + `src/` + `zerocopy-derive/`).
- **Preserved standalone runnable support artifacts (zero compiled binaries or host-specific paths):**
  - `support/probe_sysroot_repro_and_budget.py` — reproduces the read-only cross-source-root/build-root/`SOURCE_DATE_EPOCH`/`-j1`-vs-`-j8` 20-rlib SHA-256 matrix, byte/ELF section dissection (`ar`, `readelf`), minimal-flag ablation (`--remap-path-scope=object` failure vs. `all` success), and `zstd -10`/`-19` + RSS size budget vs. stock rustup.
  - `support/mir_census_driver.rs` — standalone `rustc_private` 1.102 MIR-presence census driver (dispatches constants/statics to `mir_for_ctfe` and functions to `optimized_mir`, separates intrinsics, foreign externs, inline asm, trait decls without defaults, and concrete missing MIR).
  - `support/probe_zerocopy_census_and_cross.py` — runs the Clean 20-rlib `--sysroot` isolation checks (`0` `ET_DYN`, `E0463` on `thiserror_impl`/`serde_derive`/`rustc_driver`), the verbatim `zerocopy` 5-feature MIR census vs. stock rustup, and the 4-target offline cross-target matrix (`thumbv7m-none-eabi`, `wasm32-unknown-unknown`, `aarch64-unknown-linux-gnu`, `x86_64-unknown-linux-musl`).

## Revalidation

1. Revalidate 20-rlib bit-for-bit reproducibility, minimal-flag ablation, and `zstd -10`/`-19` size budget on any `rustc` nightly with `rust-src` installed:
   ```bash
   python3 -B reports/rustc-1102-offline-20-rlib-sysroot-rebuild-reproducibility-and-cross-targets/support/probe_sysroot_repro_and_budget.py
   ```
   Expected: `no_remap` and `scope=object` report `0/20` identical; `--remap-path-prefix=<lib>=/rustc/library` (default scope or `--remap-path-scope=all`) reports `20/20` identical with `0` path leaks in both `--release` and `--profile dist`.
2. Revalidate Clean sysroot isolation, verbatim `zerocopy` MIR census (`0` concrete missing MIR, `0` `E0460`), and cross-target matrix (pass `--zerocopy-dir /path/to/zerocopy` and optional `--aarch64-toolchain <tc>`):
   ```bash
   python3 -B reports/rustc-1102-offline-20-rlib-sysroot-rebuild-reproducibility-and-cross-targets/support/probe_zerocopy_census_and_cross.py --zerocopy-dir /path/to/zerocopy
   ```
   Expected: `et_dyn_count=0`, all 4 adversarial sysroot crate probes fail with `E0463`, all 5 `zerocopy` feature combinations report `concrete_mir_missing=0` under the rebuilt Clean sysroot vs. `18–20` missing under stock rustup, and cross-target probes match the table in Finding 4.
