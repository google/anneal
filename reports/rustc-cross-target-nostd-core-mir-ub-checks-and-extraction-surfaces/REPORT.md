# Cross-Target `no_std` MIR Capture, `core`/`alloc` MIR Availability, UB-Check/Profile Divergence, and Non-Cargo / `rustc_public` Extraction Surfaces

## Summary

1. **Linker-free cross-target MIR capture works across 64-bit big-endian, 32-bit, Wasm, and bare-metal `no_std` targets, while custom target-spec JSON `"linker"` fields execute arbitrary host commands under `--emit=link`:** On a Linux `x86_64` host with zero cross-linkers installed, `cargo check --lib --offline --no-default-features` (and `--features alloc`) compiles unmodified `google/zerocopy` (`d633d6be90c9699564b24e856b1d51b4bcbe8f47`) via `--emit=dep-info,metadata` (`rc=0`) across all six targets (`x86_64-unknown-linux-gnu`, `s390x-unknown-linux-gnu`, `i686-unknown-linux-gnu`, `wasm32-unknown-unknown`, `thumbv7m-none-eabi`, `riscv32imc-unknown-none-elf`), faithfully capturing target endianness (`big` vs `little`), pointer width (`64` vs `32`), `LayoutOf` (`usize` `8/4` bytes, `&[u8]` `16/8` bytes), and `#[cfg(target_has_atomic)]` MIR divergence (`262` atomic MIR keys on 64-bit/i686/wasm32, `217` on `thumbv7m-none-eabi`, `0` on `riscv32imc-unknown-none-elf`). Under `--target custom.json` (which requires `-Zunstable-options`; `-Z json-target-spec` is rejected as unknown on `rustc 1.102.0-nightly`), `--emit=metadata` never invokes `"linker"`, whereas `--emit=link` executes `"linker"` with `"pre-link-args"` directly.
2. **Prebuilt `rust-std` `libcore.rlib` retains deferred `UbChecks` precondition guards, strips `PlaceMention` and `core`-internal overflow checks, omits non-generic non-`#[inline]` bodies, and exposes `unreachable` stub MIR on `#[rustc_intrinsic]` items:** On unmodified `google/zerocopy --no-default-features`, prebuilt `libcore` provides MIR for `130/176` external callees (`46` unavailable: `33` polymorphic trait declarations + `13` non-generic non-`#[inline]` concrete functions such as `core::str::from_utf8`, `core::panicking::panic`, and `core::fmt::Formatter::*`), with `0` `PlaceMention` statements and `0` `core`-internal overflow `Assert`s, while retaining `switchInt(UbChecks)` + `precondition_check(...)` (because `core::ub_checks::assert_unsafe_precondition!` defers `UbChecks` to caller monomorphization and marks `precondition_check` `#[rustc_no_mir_inline]`). Rebuilding `core` with `-Z build-std=core` plus `-Z always-encode-mir=yes -Z mir-preserve-ub=yes` unlocks `100%` of concrete non-trait `core` callees (`143/143` on `zerocopy`; `14/14` on synthetic probes) and restores `PlaceMention` (`13` bodies in `zerocopy`), at `4.3x`–`85x` wall-clock cost—and collides offline with workspace `[source.crates-io]` vendoring. Calling `tcx.optimized_mir` on `#[rustc_intrinsic]` items without checking `tcx.intrinsic(did).is_some()` first is a soundness trap: `core::intrinsics::{ctpop, black_box}` report `is_mir_available == true` yet return a single-block `bb0: unreachable` stub.
3. **Profile, `-Z ub-checks`, `-C overflow-checks`, `-C debug-assertions`, `-C panic`, and `-Z mir-preserve-ub` produce distinct MIR divergences across `mir_drops_elaborated_and_const_checked` (`ELAB`) and `optimized_mir` (`OPT`), requiring a pinned semantic configuration tuple:** `-C ub-checks` does not exist (`unknown codegen option`); the live flag is `-Z ub-checks=yes|no`. `overflow-checks`, `cfg!(...)`, and `panic=abort` already change `ELAB` MIR (`panic=abort` eliminates drop-cleanup blocks and rewrites unwind edges to `Unreachable`), whereas `core::intrinsics::ub_checks()` stays symbolic in `ELAB` (and under `-Z mir-opt-level=0`) and folds in `OPT` (`mir_opt_level >= 1`). In `zerocopy::FromBytes::read_from_prefix`, `--release` inlines `core::slice::from_raw_parts` and deletes `precondition_check` (`7` BBs), whereas `--release -Z ub-checks=yes` or `--release -C debug-assertions=yes` retains `precondition_check` (`9` BBs). Contrary to `rustc -Z help`, `-Z mir-preserve-ub=yes` does **not** set `mir_opt_level=0` (`1` in `dev`, `2` in `release`); it preserves `PlaceMention` (which even `-Z mir-opt-level=0` strips) while still running `RemoveStorageMarkers`, `UbChecks` folding, and release MIR inlining.
4. **`include_str!` routes through `FileLoader::read_binary_file` (not `read_file`), `dep-info` tracks absent `option_env!` keys, `rustc_public` remains nightly/`rustc_private`-coupled without session/target-spec/stage hooks, and non-Cargo build systems converge on one minimal `rustc` invocation contract:** Both `include_bytes!` and `include_str!` bypass `FileLoader::read_file` and call `FileLoader::read_binary_file` while entering `SourceMap::files()`; `--emit=dep-info` logs `env!`, present `option_env!`, and absent `option_env!`, while `-Z binary-dep-depinfo=yes` adds sysroot `.rmeta` and proc-macro `.so` paths; untracked proc-macro `std::fs`/`std::env` bypasses all five surfaces, and unstable `proc_macro::tracked::{path, env_var}` appears only in `.d`. On `rustc 1.102.0-nightly`, `rustc_public` (`265` exported items) still requires `#![feature(rustc_private)]`, covers `PlaceMention`, `RuntimeChecks`, pointer-provenance casts, `Allocation`/`ProvenanceMap`, and `abi::LayoutShape`, but lacks `Session` semantic flags, full target specs beyond `(endian, pointer_width)`, `FileLoader`/`SourceMap` hooks, `ELAB`-vs-`OPT` stage selection, and structured `InlineAsm` operands.

## Applicability

- **Directly examined subjects and relationship:** Empirical execution and metadata inspection were performed on `rustc 1.102.0-nightly` (`3ef0c22cdb86ac42dc6b8f0f1ec36857daa6f2a1`, LLVM `23.1.5`) + `cargo 1.102.0-nightly` (`c07ac2c4d12237effc4b94f4543769b421790045`) on a Linux `x86_64` (`x86_64-unknown-linux-gnu`) host with `rust-src`, `rustc-dev`, and six installed `rust-std` targets (`x86_64-unknown-linux-gnu`, `s390x-unknown-linux-gnu`, `i686-unknown-linux-gnu`, `wasm32-unknown-unknown`, `thumbv7m-none-eabi`, `riscv32imc-unknown-none-elf`), targeting unmodified `google/zerocopy` (`d633d6be90c9699564b24e856b1d51b4bcbe8f47`, crate `zerocopy/Cargo.toml` v`0.8.66`) plus minimal synthetic crates (`support/probe_cross_core_profile_and_surfaces.py`).
- **Relation to companion corpus reports:** Complements `cargo-env-force-warm-target-bypass-and-rustc-sourcemap-binding` (`.cargo/config.toml` array concatenation, `[env] force = true`, warm-target wrapper skip, `SourceMap` `ProcMacroSourceCode`) and `rustc-unpretty-expanded-fileloader-and-wasm-proc-macro-limits` (`-Z unpretty=expanded` recompilation failure, `-Z wasm-proc-macros`, read-only `bwrap` builds) without repeating those settled mechanics; closes the `include_bytes!`/`include_str!` `SourceMap` boundary left open in the former.
- **Scope of non-Cargo build system notes:** Invocation contracts for Bazel `rules_rust`, public Fuchsia GN, and Linux kernel Kbuild are synthesized from upstream documentation and build-template conventions (not executed end-to-end inside Bazel, GN, or Kbuild in this report).

## Findings

### 1. Cross-Target (`no_std`, Big-Endian, 32-Bit, Wasm, Embedded) MIR Capture and Custom Target-Spec JSON Hazards

Basis: execution (`support/probe_cross_core_profile_and_surfaces.py` against unmodified `google/zerocopy@d633d6be90` on Linux `x86_64` with zero cross-linkers installed: `s390x-linux-gnu-gcc`, `arm-none-eabi-gcc`, `riscv32-unknown-elf-gcc`, `i686-linux-gnu-gcc` absent).

#### 1.1 Linker-Free Target Semantics via `--emit=metadata` (`cargo check`)

Running `cargo check --lib --offline --no-default-features --target <triple>` (and `--features alloc`) with a `#![feature(rustc_private)]` `RUSTC_WRAPPER` captures full target-dependent layouts, endianness, pointer width, and `#[cfg(target_*)]` MIR without needing any target linker:

| Target Triple | `arch` | Ptr Width | Endian | `usize` Layout | `&[u8]` Layout | `zerocopy` `no_std` MIR Keys | `zerocopy` `alloc` MIR Keys | Atomic MIR Keys (`no_std`) | `rc` |
| --- | --- | --- | --- | --- | --- | --- | --- | --- | --- |
| `x86_64-unknown-linux-gnu` | `x86_64` | `64` | `little` | `size=8, align=8` | `size=16, align=8` | `8558` | `8583` | `262` | `0` |
| `s390x-unknown-linux-gnu` | `s390x` | `64` | **`big`** | `size=8, align=8` | `size=16, align=8` | `8558` | `8583` | `262` | `0` |
| `i686-unknown-linux-gnu` | `x86` | **`32`** | `little` | **`size=4, align=4`** | **`size=8, align=4`** | `8558` | `8583` | `262` | `0` |
| `wasm32-unknown-unknown` | `wasm32` | **`32`** | `little` | `size=4, align=4` | `size=8, align=4` | `8558` | `8583` | `262` | `0` |
| `thumbv7m-none-eabi` | `arm` | **`32`** | `little` | `size=4, align=4` | `size=8, align=4` | **`8513`** | **`8538`** | **`217`** (`-45`: no 64-bit atomics) | `0` |
| `riscv32imc-unknown-none-elf` | `riscv32` | **`32`** | `little` | `size=4, align=4` | `size=8, align=4` | **`8296`** | **`8321`** | **`0`** (no atomics) | `0` |

On a binary crate targeting `s390x-unknown-linux-gnu` with `#[cfg(target_endian = "big")]`, `cargo check --target s390x-unknown-linux-gnu` (`--emit=dep-info,metadata`) exits `0` and extracts the big-endian MIR, whereas `cargo build --target s390x-unknown-linux-gnu` (`--emit=dep-info,link`) fails (`rc=101`) in the host linker (`is incompatible with elf64-x86-64`, `collect2: error: ld returned 1 exit status`).

#### 1.2 `RUSTC_WRAPPER` Host vs. Cross-Target Classification

Compiling `google/zerocopy --no-default-features --features derive --target s390x-unknown-linux-gnu` produces `9` non-probe (`!(-vV | --print*)`) `RUSTC_WRAPPER` invocations:

1. `proc-macro2`'s `build_script_build`: `CARGO_PRIMARY_PACKAGE=None`, `--target` absent, `--crate-type bin`, `--emit=dep-info,link`.
2. `unicode_ident`, `proc_macro2`, `quote`, `syn`: `CARGO_PRIMARY_PACKAGE=None`, `--target` absent, `--crate-type lib` (host dependencies of `zerocopy-derive`).
3. `zerocopy`'s own `build_script_build`: **`CARGO_PRIMARY_PACKAGE="1"`**, `--target` absent, `--crate-type bin`, `--emit=dep-info,link`.
4. `proc-macro2`'s nested `$RUSTC` probe from `build.rs`: `CARGO_CRATE_NAME=None`, `CARGO_PRIMARY_PACKAGE=None`, **`--target x86_64-unknown-linux-gnu`** (host triple!), `--crate-type` absent, `--emit=dep-info,metadata`.
5. `zerocopy_derive`: `CARGO_PRIMARY_PACKAGE=None`, `--target` absent, `--crate-type proc-macro`, `--emit=dep-info,link`.
6. `zerocopy` (target library): **`CARGO_PRIMARY_PACKAGE="1"`**, **`--target s390x-unknown-linux-gnu`**, `--crate-type lib`, `--emit=dep-info,metadata`.

Therefore, unambiguously isolating primary cross-target units inside `RUSTC_WRAPPER` requires checking all five predicates:
`!is_probe && CARGO_PRIMARY_PACKAGE == "1" && CARGO_CRATE_NAME != "build_script_build" && !crate_types.contains("proc-macro") && target_arg == Some(expected_target)`.

#### 1.3 Custom Target-Spec JSON (`--target custom.json`) Hazards

- **Gating flag on `rustc 1.102.0-nightly`:** Passing `--target custom-be.json` without unstable gating fails with `error loading target specification: custom targets are unstable and require -Zunstable-options`. Passing `-Z json-target-spec` fails with `error: unknown unstable option: json-target-spec`.
- **Linker command-execution hazard:** Dumping `s390x-unknown-linux-gnu`'s JSON spec, setting `"linker": "/tmp/.../evil_linker.sh"`, `"pre-link-args": {"gcc": ["--evil-pre-link-arg"]}`, and `"panic-strategy": "abort"`, and compiling a `#![no_core]` binary:
  - Under `--emit=metadata` (`-Zunstable-options`): exits `0`, **never invokes `"linker"`** (`evil_linker_invoked = false`), while `tcx.sess.target` faithfully loads `endian="big"`, `pointer_width=64`, `panic_strategy="Abort"`, `usize` layout `size=8, align=8`, and evaluates `#[cfg(target_endian = "big")] pub fn endian_probe() -> usize { 0xBE }` to `_0 = const 190_usize`.
  - Under `--emit=link` (`-Zunstable-options`): **executes `evil_linker.sh` directly** on the host with `--evil-pre-link-arg` as `argv[1]`. Verifier drivers ingesting untrusted custom target JSON specs must either restrict to `--emit=metadata` (or return `Compilation::Stop` from `Callbacks::after_analysis`) or sanitize/reject `"linker"`, `"pre-link-args"`, `"post-link-args"`, and `"late-link-args"` before any link step.

### 2. `core`/`alloc` MIR Availability: Prebuilt `rust-std` vs. `-Z build-std=core`

Basis: source (`rust-src/library/core/src/ub_checks.rs:1-108`) + execution (`support/probe_cross_core_profile_and_surfaces.py` against `google/zerocopy@d633d6be90` and synthetic `#![no_std]`/`alloc` crates).

#### 2.1 Measured Availability, Optimization State, and Cost

| Crate & `core`/`alloc` Source | Target | Wall Time | Ext Callees | `is_mir_available` | Unavailable | `PlaceMention > 0` Bodies | `StorageLive > 0` Bodies | `Assert > 0` Bodies |
| --- | --- | --- | --- | --- | --- | --- | --- | --- |
| `zerocopy --no-default-features` (prebuilt `rust-std`) | `x86_64` | `3.26 s` | `176` | `130` (`73.9%`) | `46` (`33` trait + `13` concrete) | `0` | `53` | `0` |
| `zerocopy --features alloc` (prebuilt `rust-std`) | `x86_64` | `3.61 s` | `190` | `144` (`75.8%`) | `46` (`33` trait + `13` concrete) | `0` | `66` | `0` |
| `zerocopy --no-default-features` (`-Z build-std=core` + `-Z always-encode-mir=yes -Z mir-preserve-ub=yes`, clean copy) | `thumbv7m` | `13.99 s` (`4.3x`) | `176` | **`143`** (`100%` of concrete) | `33` (all trait decls) | **`13`** | `0` | **`3`** |
| Synthetic `no_std` (prebuilt `rust-std`) | `thumbv7m` | `0.13 s` | `14` | `12` | `2` (`from_utf8`, `panic`) | `0` | `9` | `0` |
| Synthetic `no_std` (`-Z build-std=core`, default `dev`) | `thumbv7m` | `11.03 s` (`85x`) | `14` | `12` | `2` (`from_utf8`, `panic`) | `0` | `0` | `1` (`align_to`) |
| Synthetic `no_std` (`-Z build-std=core` + `-Z always-encode-mir=yes -Z mir-preserve-ub=yes`) | `thumbv7m` | `10.90 s` (`84x`) | `14` | **`14`** | **`0`** | **`3`** | `0` | `1` (`align_to`) |

#### 2.2 What Prebuilt `libcore.rlib` / `liballoc.rlib` Contains vs. Strips

1. **Generic and `#[inline]` functions have MIR; non-generic non-`#[inline]` concrete functions do not:** In prebuilt `rust-std` (`dist` profile = `release`, `opt-level=3`, `mir-opt-level=2`), `core::ptr::{read, read_unaligned, copy_nonoverlapping}`, `core::slice::{from_raw_parts, from_raw_parts_mut, <[T]>::align_to}`, `core::alloc::Layout::{from_size_align, from_size_align_unchecked}`, `core::num::NonZero::new_unchecked`, `core::mem::zeroed`, `alloc::vec::Vec::{push, with_capacity}`, and `alloc::alloc::alloc` all return `tcx.is_mir_available(did) == true`. By contrast, non-generic, non-`#[inline]` functions (`core::str::from_utf8`, `core::panicking::panic`, `core::panicking::unreachable_default_msg`, `core::fmt::{Formatter, DebugStruct, DebugTuple}::*`) return `is_mir_available == false` in both prebuilt `rust-std` and default `-Z build-std=core`, and become available only when `core` is compiled with `-Z always-encode-mir=yes`. The remaining `33` unavailable callees in `zerocopy` are unmonomorphized trait method declarations (`Clone::clone`, `PartialEq::eq`, `Deref::deref`, `Add::add`, `Try::branch`, etc.).
2. **Deferred `assert_unsafe_precondition!` UB checks ARE still present in prebuilt `libcore.rlib`:** Per `core/src/ub_checks.rs:28-88`, `assert_unsafe_precondition!` expands to `if ::core::ub_checks::check_{library,language}_ub() { precondition_check(args); }`, where `precondition_check` carries `#[rustc_no_mir_inline]`, `#[inline]`, and `#[rustc_nounwind]`. Prebuilt `libcore.rlib` encodes `core::slice::from_raw_parts`, `core::ptr::copy_nonoverlapping`, and `core::alloc::Layout::from_size_align_unchecked` with an unfolded `switchInt(UbChecks) -> [0: ..., otherwise: precondition_check(...)]` branch so caller monomorphization decides whether the check survives.
3. **`PlaceMention` and `core`-internal overflow checks ARE stripped in prebuilt `libcore.rlib`:** Prebuilt `libcore.rlib` has `0` `PlaceMention` statements (stripped by `RemovePlaceMention` when `mir-preserve-ub=no`) and `0` overflow `Assert`s inside `core` bodies (e.g., `core::slice::<[T]>::align_to` loses its `Overflow(Sub, ...)` assert because `dist` compiles `core` with `overflow-checks=no`). Prebuilt `libcore.rlib` retains `StorageLive`/`StorageDead` (`53`/`66` bodies in `zerocopy`) because `opt-level=3` skips `RemoveStorageMarkers`, whereas `dev`-profile `-Z build-std=core` strips `StorageLive`/`StorageDead` unless `-Z mir-opt-level=0` is also passed.
4. **`#[rustc_intrinsic]` soundness trap (`is_mir_available == true` with `bb0: unreachable` stub):**
   - `core::mem::transmute` lowers directly to `Rvalue::Cast(CastKind::Transmute)` (not a call).
   - `core::intrinsics::unchecked_add` lowers to `Rvalue::BinaryOp(BinOp::AddUnchecked, ...)`.
   - `core::intrinsics::copy_nonoverlapping` lowers to `StatementKind::Intrinsic(NonDivergingIntrinsic::CopyNonOverlapping(...))`.
   - **`core::intrinsics::ctpop` and `core::intrinsics::black_box`** remain `TerminatorKind::Call` targets with `tcx.intrinsic(did).is_some() == true` **and `tcx.is_mir_available(did) == true`**, yet `tcx.optimized_mir(did)` returns a 1-block dummy body: **`bb0 TERM: unreachable`**. Any verifier must dispatch on `tcx.intrinsic(did)` before calling `tcx.optimized_mir(did)`.
5. **Offline vendoring collision with `-Z build-std=core`:** Running `cargo check --offline -Z build-std=core` directly inside `google/zerocopy/zerocopy/` (whose `.cargo/config.toml` sets `[source.crates-io] replace-with = "vendored-sources"`) fails immediately (`rc=101`), because Cargo resolves the full `rust-src/library/sysroot` workspace (including `proc_macro`'s dependencies) against the local `vendor/` directory even when only `core` is requested. Removing the `[source.crates-io]` redirect in an isolated copy succeeds offline (`rc=0`).

### 3. Profile, `ub_checks`, `overflow-checks`, `debug-assertions`, and `panic` MIR Divergence

Basis: execution (`support/probe_cross_core_profile_and_surfaces.py` across 11 synthetic configurations and 6 unmodified `google/zerocopy` configurations).

#### 3.1 Flag Syntax and Cascading Defaults (`rustc 1.102.0-nightly`)

- `-C ub-checks=yes` is **rejected** (`error: unknown codegen option: ub-checks`). The live compiler flag is **`-Z ub-checks=yes|no`** (defaulting to `-C debug-assertions`).
- `rustc --print cfg` emits `debug_assertions`, `overflow_checks`, and `ub_checks` under default `dev`, and drops all three under `-C opt-level=3`. Using `cfg!(ub_checks)` or `cfg!(overflow_checks)` in source requires `#![feature(cfg_ub_checks)]` or `#![feature(cfg_overflow_checks)]`.
- Setting `-C debug-assertions=yes` under `--release` cascades to **both** `overflow_checks=true` and `ub_checks=true`. Setting `-Z ub-checks=yes|no` toggles `ub_checks` independently of `debug_assertions` and `overflow_checks`; setting `-C overflow-checks=yes` under `--release` toggles `overflow_checks` independently of `ub_checks`.

#### 3.2 `mir_drops_elaborated_and_const_checked` (`ELAB`) vs. `optimized_mir` (`OPT`) Divergence Matrix

| Configuration | `opt` / `mir_opt` | `ub` / `ovf` / `dbg` | `panic` | `arith_add` (`ELAB` / `OPT`) | `ub_intrinsic_fn` (`ELAB` / `OPT`) | `mk_slice` (`OPT`) | `zerocopy::FromBytes::read_from_prefix` (`ELAB` / `OPT`) |
| --- | --- | --- | --- | --- | --- | --- | --- |
| `dev` default | `No` / `1` | `T` / `T` / `T` | `Unwind` | `AddWithOverflow`+`assert` / same | `UbChecks` / `const true` | calls `from_raw_parts` | `13` BBs (`Cleanup:1`) / `11` BBs, `5` calls |
| `release` default | `Agg` / `2` | `F` / `F` / `F` | `Unwind` | unchecked `Add` / same | `UbChecks` / `const false` | **inlined, NO `precondition_check`** | `13` BBs / **`7` BBs, `2` calls, NO `precondition_check`** |
| `dev` + `-Z ub-checks=no` | `No` / `1` | `F` / `T` / `T` | `Unwind` | `AddWithOverflow`+`assert` / same | `UbChecks` / `const false` | calls `from_raw_parts` | `13` BBs / `11` BBs, `5` calls |
| `release` + `-Z ub-checks=yes` | `Agg` / `2` | `T` / `F` / `F` | `Unwind` | unchecked `Add` / same | `UbChecks` / `const true` | **inlined WITH `precondition_check`** | `13` BBs / **`9` BBs, `3` calls, WITH `precondition_check`** |
| `release` + `-C overflow-checks=yes` | `Agg` / `2` | `F` / `T` / `F` | `Unwind` | `AddWithOverflow`+`assert` / same | `UbChecks` / `const false` | inlined, NO `precondition_check` | N/A (synthetic) |
| `release` + `-C debug-assertions=yes` | `Agg` / `2` | `T` / `T` / `T` | `Unwind` | `AddWithOverflow`+`assert` / same | `UbChecks` / `const true` | inlined WITH `precondition_check` | `13` BBs / **`9` BBs, `3` calls, WITH `precondition_check`** |
| `dev` + `-C panic=abort` | `No` / `1` | `T` / `T` / `T` | `Abort` | `AddWithOverflow` (`Unreachable`) | `UbChecks` / `const true` | calls `from_raw_parts` (`Unreachable`) | **`12` BBs (`Unreachable:5`, cleanup dropped)** / `11` BBs |
| `dev` + `-Z mir-opt-level=0` | `No` / `0` | `T` / `T` / `T` | `Unwind` | `AddWithOverflow` (`StorageLive` kept) | `UbChecks` / **`UbChecks`** | calls `from_raw_parts` (`StorageLive` kept) | N/A (`PlaceMention` still **stripped**!) |
| `dev` + `-Z mir-preserve-ub=yes` | `No` / **`1`** | `T` / `T` / `T` | `Unwind` | `AddWithOverflow` (`StorageLive` **stripped**) | `UbChecks` / `const true` | calls `from_raw_parts` | `PlaceMention((*_1))` **preserved** (`pm=1`) |

Key `-Z mir-preserve-ub=yes` discrepancy (source + execution): `rustc -Z help` states `-Z mir-preserve-ub=val ... implies -Zmir-opt-level=0`, yet in `rustc 1.102.0-nightly (3ef0c22cd)` passing `-Z mir-preserve-ub=yes` alone leaves `sess.mir_opt_level()` at `1` (`dev`) or `2` (`release`), still runs `RemoveStorageMarkers`, still folds `UbChecks` to `const true/false`, and still runs release MIR inlining (`mk_slice` inlines under `release -Z mir-preserve-ub=yes`). Conversely, `-Z mir-opt-level=0` alone still strips `PlaceMention((*_1))`. Preserving `PlaceMention`, `StorageLive`/`StorageDead`, and un-folded `UbChecks` simultaneously requires passing **both** `-Z mir-preserve-ub=yes` and `-Z mir-opt-level=0`.

#### 3.3 Minimal Canonical Semantic Configuration Tuple

Basis: derived from Sections 1–3.

To prevent a proof discharged under one build configuration (e.g., `dev`/`x86_64`/`ub_checks=yes`/`panic=unwind`) from masquerading as a proof of another (e.g., `release`/`aarch64`/`ub_checks=no`/`panic=abort`), every MIR capture certificate must pin and log the following minimal semantic configuration tuple:

1. **Toolchain & stdlib identity:** `rustc` commit hash + LLVM version, plus `core`/`alloc`/`std` binary hashes (or `-Z build-std` `rust-src` revision + effective stdlib build flags).
2. **Target machine model:** target triple (or canonical custom target-spec JSON hash), explicitly logging `arch`, `pointer_width`, `endian`, `os`, `data_layout`, `target-cpu`, `target-feature`, and `max_atomic_width` / `target_has_atomic`.
3. **Language & conditional-compilation surface:** `edition`, Cargo `features`, and the complete active `--cfg` set (including `build.rs`-emitted `cargo::rustc-cfg`).
4. **Runtime-check & unwinding semantics:** `ub_checks`, `overflow_checks`, `debug_assertions`, `panic_strategy`, `panic_in_drop`, `contract_checks`, and `strict_init_checks`.
5. **MIR pipeline & extraction query:** `opt_level`, `mir_opt_level`, `mir_preserve_ub`, any `-Z mir-enable-passes` / `-Z unsound-mir-opts` overrides, and the exact extracted MIR stage (`mir_drops_elaborated_and_const_checked` vs `optimized_mir`).
6. **Expanded input & binary dependency closure:** post-expansion `SourceMap` hashes (including `ProcMacroSourceCode` buffers), `--emit=dep-info` + `-Z binary-dep-depinfo=yes` artifact hashes, and `# env-dep:` values.

### 4. `FileLoader` / `dep-info` Input Tracking, `rustc_public` Coverage, and Non-Cargo `rustc` Contracts

#### 4.1 Input-Tracking Surface Matrix (`rustc 1.102.0-nightly`)

Basis: execution (`support/probe_cross_core_profile_and_surfaces.py` and Probe 4 workspace with `include!`, `#[path]`, `include_bytes!`, `include_str!`, `env!`, `option_env!`, and proc-macro tracked vs. untracked file/env reads).

| Input Mechanism | `FileLoader::read_file` | `FileLoader::read_binary_file` | `SourceMap::files()` | `--emit=dep-info` (`.d`) | `-Z binary-dep-depinfo=yes` |
| --- | --- | --- | --- | --- | --- |
| Crate root (`src/lib.rs`) | **Yes** | No | **Yes** | **Yes** | **Yes** |
| `include!("inc_code.rs")` | **Yes** | No | **Yes** | **Yes** | **Yes** |
| `#[path = "../../external_mod.rs"]` | **Yes** | No | **Yes** | **Yes** | **Yes** |
| `include_bytes!("inc_data.bin")` | No | **Yes** | **Yes** (`has_src: true`) | **Yes** | **Yes** |
| `include_str!("inc_text.txt")` | **No** | **Yes** | **Yes** (`has_src: true`) | **Yes** | **Yes** |
| `env!("REQUIRED_ENV_VAR")` | No | No | No | **Yes** (`# env-dep:K=V`) | **Yes** |
| `option_env!("PRESENT_OPT_ENV")` | No | No | No | **Yes** (`# env-dep:K=V`) | **Yes** |
| `option_env!("ABSENT_OPT_ENV")` | No | No | No | **Yes** (`# env-dep:K` bare) | **Yes** |
| Proc-macro `std::fs::read_to_string` (untracked) | **No** | **No** | **No** (expanded tokens only) | **No** | **No** |
| Proc-macro `proc_macro::tracked::path` (unstable `#99515`) | No | No | No | **Yes** | **Yes** |
| Proc-macro `std::env::var` (untracked) | **No** | **No** | **No** | **No** | **No** |
| Proc-macro `proc_macro::tracked::env_var` (unstable) | No | No | No | **Yes** (`# env-dep:K=V`) | **Yes** |
| Sysroot `.rmeta` (`libcore-*.rmeta`, etc.) & proc-macro `.so` | No | No | No (`pm/src/lib.rs` imported only) | **No** | **Yes** |

Notable edge cases:
- **`include_str!` calls `FileLoader::read_binary_file`, not `read_file`:** Any custom `FileLoader` that intercepts only `read_file` silently misses both `include_bytes!` and `include_str!`.
- **Both `proc_macro::tracked::path` and `proc_macro::tracked::env_var` remain unstable** (`#![feature(proc_macro_tracked_path, proc_macro_tracked_env)]`) in `rustc 1.102.0-nightly`, and even when used they register only in `.d` dep-info, not in `FileLoader`.

#### 4.2 `rustc_public` (Formerly `stable_mir`) Surface in `rustc 1.102.0-nightly`

Basis: source/metadata inspection of sysroot `librustc_public-61ba650616926bf0.rmeta` (`265` exported items) + execution.

- **Nightly coupling:** Compiling `extern crate rustc_public;` without `#![feature(rustc_private)]` still fails with `E0658: use of unstable library feature rustc_private: this crate is being loaded from the sysroot, an unstable location`. It is distributed exclusively inside nightly `rustc-dev` (`librustc_public` + `librustc_public_bridge`).
- **Covered verification primitives (`265` items across `mir`, `ty`, `abi`, `target`, `crate_def`, `rustc_internal`):**
  - **MIR statements & UB checks:** `StatementKind` has `[Assign, FakeRead, SetDiscriminant, StorageLive, StorageDead, PlaceMention, AscribeUserType, Coverage, Intrinsic, ConstEvalCounter, Nop]`; `Operand` has `[Copy, Move, Constant, RuntimeChecks]` with `RuntimeChecks = [UbChecks, ContractChecks, OverflowChecks]`; `NonDivergingIntrinsic = [Assume, CopyNonOverlapping]`; `AssertMessage` covers bounds, overflow, div/rem-by-zero, misaligned/null pointer deref, null reference, invalid enum.
  - **Raw pointers & provenance:** `CastKind` includes `PointerExposeAddress`, `PointerWithExposedProvenance`, `PtrToPtr`, `FnPtrToPtr`, `Transmute`, `BoxDerefTransmute`, `PointerCoercion`. `Rvalue` includes `AddressOf`, `Ref`, `Reborrow` (paired with `WithRetag = [Yes, No]`). Note that `StatementKind::Retag` is absent in both `rustc_public` and `rustc_middle` on `rustc 1.102.0-nightly`.
  - **Layouts, ABIs, and const eval:** `rustc_public::abi` exposes `Layout`, `LayoutShape` (`FieldsShape`, `VariantsShape`, `ValueRepr`, `TagEncoding`, `abi_align`, `size`), `FnAbi`, `ArgAbi`, `PassMode`, `CallConvention`, `ReprOptions`; `rustc_public::ty` exposes `Allocation` (`bytes`, `provenance: ProvenanceMap`, `align`, `mutability`), `MirConst`, `TyConst`, `VtblEntry`, and `Instance::try_const_eval`.
  - **Inline assembly:** `TerminatorKind::InlineAsm` is present, with `InlineAsmOperand { in_value, out_place, raw_rpr }`.
- **Remaining TCB/extractor gaps requiring `rustc_private` (`rustc_internal::internal` escape hatch):**
  - **No `Session` semantic-flag API:** No public access to `ub_checks()`, `overflow_checks()`, `debug_assertions`, `panic_strategy()`, `opt_level`, `mir_opt_level()`, `edition()`, or active `--cfg`s.
  - **Minimal target info:** `rustc_public::target::MachineInfo` exposes only `endian` (`Little | Big`) and `pointer_width` (`MachineSize`), omitting `arch`, `os`, `data_layout`, `target_features`, and `max_atomic_width`.
  - **Single MIR stage:** `CrateItem::body()` / `Instance::body()` exposes one MIR body without selecting between `mir_drops_elaborated_and_const_checked` and `optimized_mir`.
  - **No compiler-driver I/O hooks:** No `FileLoader`, `SourceMap` content/hash enumeration, or `--emit=dep-info` control; `InlineAsmOperand` exposes only `raw_rpr` rather than structured register/clobber/options ASTs.

#### 4.3 Minimal Non-Cargo `rustc` Invocation Contract (Bazel `rules_rust`, Fuchsia GN, Linux Kbuild)

Basis: documentation + upstream build-rule conventions (`bazelbuild/rules_rust` `rust/private/rustc.bzl`, Fuchsia GN `//build/rust/` action wrappers, Linux kernel `scripts/Makefile.build` `rust_common_cmd` / `cmd_rustc_o_rs`).

All three major non-Cargo Rust build systems bypass Cargo completely and invoke `rustc` (or a hermetic wrapper around `rustc`) with the same minimal compiler-level contract:

| Build System | Entry Point | Core `rustc` Flags Passed | Artifact & Dependency Tracking |
| --- | --- | --- | --- |
| **Bazel `rules_rust`** | `rustc_compile_action` (`rust/private/rustc.bzl`) | `--crate-name`, `--crate-type`, `--edition`, `--target`, `--cfg`, `--extern <name>=<path>`, `-L dependency=...`, `--out-dir` | Action-graph explicit inputs + `--emit=metadata` / `link` / `dep-info` |
| **Fuchsia GN** | `//build/rust/` `rustc_*` templates + Python action wrappers | `--crate-name`, `--crate-type`, `--edition`, `--target`, `--cfg`, `--extern <name>=<path.rmeta>`, `-L`, `-C panic=...`, `-C opt-level=...` | `--emit=dep-info,link` (or `metadata`) + `-Z binary-dep-depinfo` fed to Ninja depfiles |
| **Linux kernel Kbuild** | `scripts/Makefile.build` (`rust_common_cmd`, `cmd_rustc_o_rs`) | `#![no_std]`, custom target JSON / target flags, `--crate-type rlib`, `--extern alloc --extern kernel`, `-L $(objtree)/rust/`, `RUST_MODFILE=...` | `--emit=dep-info=$(depfile)` + `--emit=obj=$@` (+ post-compile `objtool`) |

Consequently, a Cargo-decoupled verifier TCB needs only a **`rustc`-argv capture interface** (`(rustc_binary, argv, cwd, scrubbed_env)`), overriding `--emit` to `dep-info,metadata` (plus `-Z binary-dep-depinfo=yes`) and capturing MIR inside `Callbacks::after_analysis`—working identically whether driven by Cargo (`RUSTC_WRAPPER`), Bazel, GN, or Kbuild.

## Boundaries

- **Other host OSes and toolchains (`not examined`):** Only Linux `x86_64` host and `rustc 1.102.0-nightly` (`3ef0c22cd`) were tested; Windows/macOS hosts, stable toolchains (which reject `-Z` flags and `#![feature(rustc_private)]`), and older nightlies (where `-Z json-target-spec` or `StatementKind::Retag` existed) were not re-measured.
- **Full `std` via `-Z build-std=std` (`not examined`):** Only `-Z build-std=core` was measured; rebuilding full `std` (which pulls additional crates.io dependencies such as `libc`, `addr2line`, `gimli`, `miniz_oxide`) was not benchmarked.
- **Non-Cargo end-to-end execution (`not examined`):** Bazel `rules_rust`, Fuchsia GN, and Linux Kbuild contracts were gathered from upstream build documentation and rule descriptions rather than executed inside live Bazel/GN/Kbuild checkouts.
- **Stronger claim not established:** Passing `-Z build-std=core -Z always-encode-mir=yes -Z mir-preserve-ub=yes` eliminates missing concrete `core` MIR and restores `PlaceMention`, but does **not** eliminate `#[rustc_intrinsic]` opacity (intrinsic bodies remain `unreachable` stubs or compiler-lowered ops), does **not** preserve `StorageLive`/`StorageDead` without `-Z mir-opt-level=0`, and does **not** resolve polymorphic trait declarations until monomorphization (`Instance::resolve`).
- **`StatementKind::Retag` under Miri (`not examined`):** While `StatementKind::Retag` is absent from both `rustc_middle::mir::StatementKind` and `rustc_public::mir::StatementKind` on `rustc 1.102.0-nightly` (with `Rvalue::Reborrow` / `WithRetag` present in `rustc_public`), Miri's exact lowering of `Reborrow` / `WithRetag` was not executed.

## Evidence

- Reproducible probe suite: `support/probe_cross_core_profile_and_surfaces.py` (executed `2026-12-11` on Linux `x86_64` against `rustc 1.102.0-nightly` `3ef0c22cdb86ac42dc6b8f0f1ec36857daa6f2a1`, `cargo 1.102.0-nightly` `c07ac2c4d12237effc4b94f4543769b421790045`, and unmodified `google/zerocopy` `d633d6be90c9699564b24e856b1d51b4bcbe8f47`).
- Inspected upstream standard library source (`rust-src` for `rustc 1.102.0-nightly` `3ef0c22cd`): `library/core/src/ub_checks.rs:1-184` (`assert_unsafe_precondition!`, `#[rustc_no_mir_inline]`, `check_language_ub`, `check_library_ub`), `library/Cargo.toml` (`[profile.dist]`).
- Inspected sysroot compiler metadata (`rustc-dev` for `rustc 1.102.0-nightly` `3ef0c22cd`): `librustc_public-61ba650616926bf0.rmeta` (`265` exported items walked via `tcx.module_children` / `tcx.adt_def` / `tcx.inherent_impls`).
- Upstream non-Cargo build references: `bazelbuild/rules_rust` (`rust/private/rustc.bzl` `rustc_compile_action`), Fuchsia GN Rust toolchain documentation (`//build/rust/`, `--emit=dep-info,link`, `-Z binary-dep-depinfo`), Linux kernel Kbuild (`scripts/Makefile.build` `rust_common_cmd` / `cmd_rustc_o_rs`).

## Revalidation

Run on a Linux `x86_64` host with a nightly toolchain carrying `rustc-dev`, `rust-src`, and desired cross `rust-std` targets (optionally passing `--zerocopy-dir /path/to/zerocopy/zerocopy` and `--toolchain <name>`):

```bash
python3 -B reports/rustc-cross-target-nostd-core-mir-ub-checks-and-extraction-surfaces/support/probe_cross_core_profile_and_surfaces.py --toolchain nightly --zerocopy-dir /path/to/zerocopy/zerocopy
```

Expected: exits `0` with `[PASS]` on all four probe groups (`1a`/`1b` cross-target & custom JSON linker hazard, `2` prebuilt `libcore` gaps + `unreachable` intrinsic stubs + `-Z build-std=core`, `3` profile/`ub-checks`/`mir-preserve-ub` MIR divergence, and `4` `FileLoader`/`dep-info`/`binary-dep-depinfo` + `rustc_public` coupling). Pass `--skip-build-std` if `rust-src` is not installed.
