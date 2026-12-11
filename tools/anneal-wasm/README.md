<!--
Copyright 2026 The Fuchsia Authors

Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
<LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
This file may not be copied, modified, or distributed except according to
those terms.
-->

# Anneal WASI `rustc-capture` Build Support

This directory holds the minimal `rust-lang/rust` WASI patch queue and the
reproducible build script used to compile `trusted/rustc-capture` into a
single-threaded, LLVM-free `wasm32-wasip1` binary (`anneal-rustc-capture.wasm`)
together with a minimal mono-capable `#![no_std]` target sysroot.

## Contents

- `patches/rustc-wasi/`: 7-file patch queue against the pinned `rust-lang/rust`
  commit in `trusted/toolchain-epoch-lock.json`:
  1. `0001-rustc_driver-enable-rlib-crate-type.patch` — add `"lib"` crate type
     for static linking into one `.wasm` module.
  2. `0002-rustc_data_structures-gate-jobserver-helper-thread-on-wasi.patch` —
     skip spawning the jobserver helper thread on single-threaded WASI.
  3. `0003-rustc_interface-run-inline-on-wasi.patch` — run
     `run_in_thread_with_globals` inline on the main Wasm stack (linked with a
     16 MiB shadow stack).
  4. `0004-rustc_metadata-stub-dylib-loading-on-non-unix-windows.patch` — gate
     `libloading` helpers and provide a fail-closed `load_symbol_from_dylib`
     stub on WASI.
  5. `0005-rustc_driver_impl-avoid-process-id-on-wasm.patch` — avoid
     `std::process::id()` on Wasm when naming ICE logs.
  6. `0006-rustc_session-default-wasi-sysroot.patch` — default the WASI
     sysroot path to `/sysroot`.
  7. `0007-rustc_span-exit-cleanly-on-wasi-fatal-error.patch` — exit cleanly
     with status code `1` from `FatalError::raise` under `panic = "abort"` on
     WASI instead of trapping with `unreachable`.
- `scripts/build_rustc_capture_wasm.sh`: builds `anneal-rustc-capture.wasm`,
  `anneal-rustc-capture.oz.wasm` (via `wasm-opt -Oz`), and a minimal
  mono-capable target sysroot (`libcore.rmeta` built with
  `-Z always-encode-mir=yes` plus a minimal `libcompiler_builtins.rmeta` stub)
  directly via `cargo` without `x.py`.

## Prerequisites

- The pinned nightly toolchain from `trusted/toolchain-epoch-lock.json` with the
  `wasm32-wasip1` target (and `rust-src` if building the sysroot standalone).
- `wasi-sdk` (`--wasi-sdk` or `WASI_SDK_PATH`, or `wasm32-wasip1-clang` on
  `PATH`).
- Binaryen `wasm-opt` (`--wasm-opt` or `WASM_OPT`, or on `PATH`; optional with
  `--skip-wasm-opt`).

## Usage

```bash
./tools/anneal-wasm/scripts/build_rustc_capture_wasm.sh \
  --out-dir /path/to/output \
  --wasi-sdk /path/to/wasi-sdk \
  --wasm-opt /path/to/wasm-opt
```

Pass `--rust-src /path/to/rust` to reuse an existing local `rust-lang/rust` git
repository (cloned cleanly at the pinned commit into the working directory
without mutating the source checkout).
