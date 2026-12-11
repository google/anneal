# Programmatic `mir_preserve_ub`, `optimized_mir` UB Erasure, Non-`mir_keys` Shims, Cross-Crate `.rmeta` MIR, and In-Process `proc-macro` Internals (`rustc 1.102-nightly`)

## Summary

Five empirical and compiler-source findings govern complete, UB-preserving MIR extraction and compiler-host isolation on `rustc 1.102.0-nightly` (`739adecd4`) and unmodified `google/zerocopy` (`0.8.66`, `d633d6be`):

1. **Programmatic `config.opts.unstable_opts.mir_preserve_ub = true` inside `Callbacks::config` preserves `PlaceMention`, equal-target `SwitchInt`, and `StorageLive`/`StorageDead` at `Runtime(PostCleanup)` without passing `-Zmir-preserve-ub` on `argv`, with zero panics across all `zerocopy` feature sets (`8,558`–`9,535` keys, `100%` CTFE intact) and byte-identical native codegen.** On synthetic UB witnesses cross-checked against Miri, `optimized_mir` still erases UB even when `mir_preserve_ub = true`: at `-C opt-level=3` (`mir_opt_level = 2`), `unreachable_unchecked` branches fold (`4 -> 1` BBs, `1 -> 0` `SwitchInt`) and equal-target `SwitchInt` disappears (`1 -> 0`); at default `dev` (`mir_opt_level = 1`), `RemoveStorageMarkers` strips all `StorageLive`/`StorageDead` markers (`5/5 -> 0/0`). Separately, `FakeRead` is stripped unconditionally by `CleanupPostBorrowck` before `Runtime(Initial)`, and in `1.102.0-nightly`, `-Z mir-emit-retag` and `StatementKind::Retag` are replaced by `Rvalue::Use(Operand, WithRetag::{Yes, No})` and `-Z codegen-emit-retag`. Cloning `mir_drops_elaborated_and_const_checked` before steal inside `override_queries` produces byte-identical `.rlib`, `lib.rmeta`, and `.rcgu.o` relative to an unhooked driver, while enabling `mir_preserve_ub = true` mutates `lib.rmeta` (`[TRACKED]` option) without altering `.rcgu.o` or linked ELF binary hashes (`[source]` + `[execution]`).
2. **Trivial-const skipping reconciles the `~4.7k` `-Zdump-mir` vs. `8.5k`–`9.5k` `tcx.mir_keys(())` counts on `google/zerocopy`, and `tcx.mir_keys(())` omits compiler shims, promoted constants, `global_asm!`, and `extern` declarations.** On `google/zerocopy@d633d6be`, `tcx.mir_keys(())` yields `8,558` (`--no-default-features` and default), `9,373` (`--features derive`), and `9,535` (`--all-features`) keys; subtracting `tcx.is_trivial_const` items (`3,828`, `4,491`, `4,504`) yields `4,730`, `4,882`, and `5,031` non-trivial MIR bodies. On a synthetic completeness fixture, `tcx.mir_keys(())` misses `promoted_mir` (`2` bodies), `global_asm!` (`1`), foreign `extern "C"` declarations (`1`), and all `8` monomorphized compiler shims (`Shim::DropGlue`, `Shim::ClosureOnce`, `Shim::Reify`, `Shim::FnPtr`) that appear in `tcx.collect_and_partition_mono_items(())` and expose `Runtime(Optimized)` MIR via `tcx.instance_mir`. On unmodified `zerocopy` (`rlib`), completeness enumeration records `3` promoted bodies (`2` owners), `0` `asm!`/`global_asm!`/`#[unsafe(naked)]`/`link_section`/`no_mangle`/foreign items, `2,594`–`2,682` external calls, and `288` (`default`/`derive`) or `360` (`--all-features`) mono items (`0` local shims before downstream instantiation) (`[source]` + `[execution]`).
3. **Cross-crate `.rmeta` never stores `mir_drops_elaborated_and_const_checked` and omits non-generic, non-`#[inline]` MIR unless `-Z always-encode-mir` is passed.** `mir_drops_elaborated_and_const_checked` takes `LocalDefId` (`rustc_middle/src/queries.rs:664`) and cannot be queried on external `DefId`s. By default, a dependency `rlib` exposes `is_mir_available = true` only for generic and `#[inline]` functions (`2/9` items in `lib_a`), and calling `tcx.optimized_mir` on an unavailable external item panics (`cstore_impl.rs:230`). With `-Z always-encode-mir`, all `7/7` functions become available in `Runtime(Optimized)` (preserving `PlaceMention` only when compiled with `-Z mir-opt-level=0 -Z mir-preserve-ub`). In the prebuilt `core` `.rlib` shipped with `1.102.0-nightly`, `23,947` of `27,470` non-foreign/non-intrinsic items (`87.2%`) have `is_mir_available = true` (`23,946` `Runtime(Optimized)`, `1` `Runtime(PostCleanup)`), while `3,523` items lack encoded `optimized_mir` (`[source]` + `[execution]`).
4. **Stock `rustc 1.102.0-nightly` hardcodes in-process `libloading`/`dlopen` for procedural macros with zero out-of-process IPC hook, sharing PID, virtual memory mappings, and open file descriptors with any `rustc_private` driver.** Both default `same-thread` and `-Z proc-macro-execution-strategy=cross-thread` execute `dlsym`'d proc-macro libraries inside the driver's OS process (`rustc_metadata/src/host_dylib.rs:36,106-147`, `rustc_expand/src/proc_macro.rs:16-88`). A negative-control proc-macro confirms `pm_pid == driver_pid`, sees `librustc_driver` and the driver executable in `/proc/self/maps`, and reads a driver-opened secret file directly via `/proc/self/fd/<fd>` without ever receiving its path (`[source]` + `[execution]`).
5. **`rustc_public` (`0.1.0-preview`) exposes `instance_mir` (`optimized_mir`) on nightly only, while doc-comment HIR attributes work identically on stable `1.100.0` and nightly `1.102.0`.** `rustc_public` ships in `nightly-2026-11-25` (`rustc-dev`) under `#![feature(rustc_private)]`, fails on stable `1.100.0` (`E0463`), and returns `optimized_mir` (`0` `PlaceMention` unless `-Zmir-preserve-ub -Zmir-opt-level=0` is passed on CLI). `#![register_tool(...)]` fails on stable `1.100.0` (`E0554`), whereas `///` and `#[doc = "..."]` compile on both `1.100.0` and `1.102.0` and remain accessible via `tcx.hir_attrs` (`[source]` + `[execution]`).

## Applicability

- **Toolchains and source examined:** `rust-lang/rust` `1.102.0-nightly` (`739adecd444342128b4ef32cbbd8352856cb1651`, `LLVM 23.1.6`, with `rustc-dev`, `rustc-src`, and `miri`) and `1.100.0` (`0ef1bc386059596dada8fb65b50425aab2ea637a`) on `x86_64-unknown-linux-gnu`.
- **Real crate examined:** Unmodified `google/zerocopy` (`0.8.66`, `d633d6be90c9699564b24e856b1d51b4bcbe8f47`) built offline from its vendored workspace across `--no-default-features`, default, `--features derive`, and `--all-features`.
- **Relation to companion corpus reports:** Extends `rustc-mir-preserve-ub-place-mention-and-postcleanup-seam-soundness` (programmatic `Callbacks::config` injection without `-Z` argv, `optimized_mir` UB erasure across `StorageDead`/`unreachable_unchecked`/`FakeRead`/`WithRetag`/overflow/`ub_checks`, single-invocation `.rlib`/binary hash impact, and `1.102-nightly` `WithRetag` replacement of `StatementKind::Retag`), `rustc-private-mir-keys-placemention-and-cargo-wrapper-realities` (exact 4-feature `zerocopy` `mir_keys` + `is_trivial_const` reconciliation and non-`mir_keys` executable surfaces), and `rustc-unpretty-expanded-fileloader-and-wasm-proc-macro-limits` (in-process `host_dylib.rs` `dlopen` audit, `/proc/self/fd` negative-control PoC, `rustc_public` MIR phase, and stable vs. nightly spec-attribute surfaces).

## Findings

### 1. Programmatic `mir_preserve_ub`, `optimized_mir` UB Erasure, and `1.102-nightly` `WithRetag`

Basis: `source` (`rustc-src` at `739adecd4`) + `execution` (`support/probe_mir_ub_shims_rmeta_and_procmacro.py`, `support/pkg1_driver.rs`).

Setting `config.opts.unstable_opts.mir_preserve_ub = true` inside `rustc_driver::Callbacks::config` activates both MIR UB-preservation gates (`compiler/rustc_mir_transform/src/remove_place_mention.rs:13` and `compiler/rustc_mir_transform/src/simplify.rs:133`) without passing `-Zmir-preserve-ub` on `argv`. Across our 15-key synthetic UB torture crate (`11` `Fn`, `2` `Const`, `2` `AnonConst`, `5/5` non-trivial `mir_for_ctfe` items including `CTFE_VAL = 49` and `CTFE_ARR: [u8; 49]`):

| Witness Function | Miri Default (`rc`) | Miri `-Zmir-preserve-ub=no -Zmir-opt-level=0` | `PostCleanup` (`preserve_ub=false`, `dev`) | `PostCleanup` (`preserve_ub=true`, `dev`) | `optimized_mir` (`preserve_ub=true`, `dev` `opt=1`) | `optimized_mir` (`preserve_ub=true`, `release` `-C opt-level=3`) |
| :--- | :--- | :--- | :--- | :--- | :--- | :--- |
| `ub_dangling_place_mention` (`(*null).b`) | `1` (offset 8 on null) | `0` (**erased**, `res=42`) | `pm=0`, `sl/sd=1/1` | `pm=1`, `sl/sd=1/1` | `pm=1`, `sl/sd=0/0` | `bb=1`, `pm=1`, `sl/sd=1/1` |
| `ub_oob_place_mention` (`(*u8_ptr).b`) | `1` (offset 8 > 1B) | `0` (**erased**, `res=42`) | `pm=0`, `sl/sd=4/4` | `pm=1`, `sl/sd=4/4` | `pm=1`, `sl/sd=0/0` | `bb=1`, `pm=1`, `sl/sd=3/3` |
| `ub_equal_target_switchint` (uninit `u8`) | `1` (uninit read) | `0` (**erased**, `res=42`) | `pm=0`, `eqsw=0`, `sw=1` | `pm=1`, `eqsw=1`, `sw=2` | `pm=1`, `eqsw=1`, `sw=2`, `sl/sd=0/0` | `pm=1`, **`eqsw=0`, `sw=1`** (**erased**) |
| `ub_unreachable_unchecked` (`if cond { unreachable_unchecked() }`) | `1` (unreachable) | `1` (unreachable) | `bb=4`, `sw=1`, `sl/sd=4/3` | `bb=4`, `sw=1`, `sl/sd=4/3` | `bb=4`, `sw=1`, `sl/sd=0/0` | **`bb=1`, `sw=0`** (**folded**) |
| `ub_storage_dead_use_after_scope` | `1` (freed alloc) | `1` (freed alloc) | `bb=1`, `sl/sd=5/5` | `bb=1`, `sl/sd=5/5` | `bb=3`, **`sl/sd=0/0`** (**stripped**) | `bb=1`, **`sl/sd=1/1`** (**reduced**) |
| `fake_read_match_guard` (`match x { y if y > 10 => ... }`) | — | — | `fr=0`, `pm=0` | `fr=0`, `pm=1` | `fr=0`, `pm=1`, `sl/sd=0/0` | `fr=0`, `pm=1`, `ovf=0` |
| `retag_ref_use` (`&mut *r`) | — | — | `WithRetag::Yes=2`, `sl/sd=5/5` | `WithRetag::Yes=2`, `sl/sd=5/5` | `WithRetag::Yes=3`, `sl/sd=0/0` | `WithRetag::Yes=3`, `sl/sd=2/2` |
| `signed_overflow_add` (`a + b`) | `101` (overflow panic) | `101` (overflow panic) | `ovf=1` (`overflow_checks=true`) | `ovf=1` | `ovf=1`, `sl/sd=0/0` | **`ovf=0`** (`overflow_checks=false`) |
| `ptr_deref_ub_check` (`*p` unaligned `u64`) | `1` (align 1 vs 8) | `1` (align 1 vs 8) | `bb=1`, `stmt=1` | `bb=1`, `stmt=1` | **`bb=3`, `stmt=12`** (`CheckAlignment`/`CheckNull`) | `bb=1`, `stmt=1` (`ub_checks=false`) |

Key pass-level mechanisms confirmed in `rustc-src` (`739adecd4`):
- **`RemoveStorageMarkers` (`compiler/rustc_mir_transform/src/remove_storage_markers.rs:13`)**: Enabled whenever `ctx.mir_opt_level() >= 1 && !ctx.emit_lifetime_markers()`. In default `dev` builds (`opt-level=0`, `mir_opt_level=1`, `emit_lifetime_markers=false`), `optimized_mir` deletes `100%` of `StorageLive`/`StorageDead` statements (`44/50 -> 0/0` across the torture crate). Under `-Z mir-opt-level=0`, `StorageLive`/`StorageDead` survive in `optimized_mir` (`5/5` in `ub_storage_dead_use_after_scope`), while `CheckAlignment`/`CheckNull` still expand `ptr_deref_ub_check` (`bb=1 -> 3`) unless disabled.
- **`FakeRead` unconditional pre-runtime removal (`compiler/rustc_mir_transform/src/cleanup_post_borrowck.rs:35`)**: `CleanupPostBorrowck` runs inside `run_analysis_cleanup_passes` (`rustc_mir_transform/src/lib.rs:655`) before `MirPhase::Analysis(PostCleanup)` and replaces every `StatementKind::FakeRead(..)` with `Nop`. `mir_drops_elaborated_and_const_checked` therefore always has `0` `FakeRead` statements regardless of `mir_preserve_ub`.
- **Retag representation change in `1.102.0-nightly`**: `-Z mir-emit-retag` and `StatementKind::Retag` no longer exist in `739adecd4`. Instead, `Rvalue::Use(Operand<'tcx>, WithRetag)` (`compiler/rustc_middle/src/mir/syntax.rs:487-505, 1369`) embeds retag intent directly (`WithRetag::Yes` / `WithRetag::No`), paired with codegen flag `-Z codegen-emit-retag` (`compiler/rustc_session/src/options.rs:2534`). On `zerocopy` (`default`), `PostCleanup` contains `14,553` `WithRetag::Yes` and `31` `WithRetag::No` assignments (`15,567` / `31` under `--all-features`).
- **Single-invocation capture+codegen determinism**: Compiling a library (`--crate-type=rlib`) and executable (`--crate-type=bin`) with identical paths and `--remap-path-prefix` across `dev` and `-C opt-level=3` yields:
  - **Observer clone (`override_queries` cloning `mir_drops_elaborated_and_const_checked` before steal, `mir_preserve_ub = false`, `Compilation::Continue`) vs. unhooked driver**: **100% byte-identical** `.rlib` (`58f62c17...`), `lib.rmeta` (`e9d4f45c...`), and `.rcgu.o` (`1ec0d22c...`).
  - **Driver vs. stock `bin/rustc` (both `mir_preserve_ub = false` and `mir_preserve_ub = true`)**: `.rcgu.o` object files (`2cea67cd...` `dev`, `53ac256f...` `opt3`), `lib.rmeta-link` (`58cce8e8...`), and linked ELF binaries (`a7bbfb4f...` `dev`, `4bf4b1ea...` `opt3`) are **100% byte-identical**. `lib.rmeta` hashes differ between stock `bin/rustc` and a custom driver binary (same length `2,728` / `3,192` / `3,408` B) and differ again when `mir_preserve_ub = true` because `mir_preserve_ub` is a `[TRACKED]` session option (`compiler/rustc_session/src/options.rs:2788`) hashed into crate metadata and reflected in encoded `optimized_mir`.

### 2. `google/zerocopy` Feature-Matrix `mir_keys` Reconciliation and Uncaptured Non-`mir_keys` Surfaces

Basis: `source` (`rustc_middle/src/ty/instance.rs:62-205`, `rustc_middle/src/mono.rs:56-60`) + `execution` (`support/probe_mir_ub_shims_rmeta_and_procmacro.py`).

#### Exact `google/zerocopy@d633d6be` (`v0.8.66`) MIR Census Across Feature Sets

Because `zerocopy/Cargo.toml` defines no `default` feature, `--no-default-features` and default features compile identical MIR graphs. Programmatic `mir_preserve_ub = true` succeeded (`rc=0`, `0` panics, `100%` key capture and `100%` `mir_for_ctfe` success) across all four configurations:

| Metric | `--no-default-features` | Default | `--features derive` | `--all-features` |
| :--- | ---: | ---: | ---: | ---: |
| `tcx.mir_keys(())` total (`100%` captured) | `8,558` | `8,558` | `9,373` | `9,535` |
| `tcx.hir_body_owners()` (omits `Ctor`) | `8,536` (`-22`) | `8,536` (`-22`) | `9,351` (`-22`) | `9,512` (`-23`) |
| `tcx.is_trivial_const` count | `3,828` | `3,828` | `4,491` | `4,504` |
| Non-trivial MIR bodies (`mir_keys - trivial_const`) | **`4,730`** | **`4,730`** | **`4,882`** | **`5,031`** |
| `DefKind::AssocFn` | `4,268` | `4,268` | `4,406` | `4,535` |
| `DefKind::AnonConst` | `3,727` | `3,727` | `4,111` | `4,111` |
| `DefKind::Const` | `194` | `194` | `487` | `503` |
| `DefKind::Fn` | `162` | `162` | `162` | `165` |
| `DefKind::AssocConst` | `143` | `143` | `143` | `155` |
| `DefKind::Closure` | `42` | `42` | `42` | `43` |
| `DefKind::Ctor(Struct, Fn)` / `Ctor(Variant, Fn)` | `18` / `4` | `18` / `4` | `18` / `4` | `19` / `4` |
| `mir_for_ctfe` checked / ok | `338 / 338` | `338 / 338` | `352 / 352` | `367 / 367` |
| `tcx.promoted_mir` bodies (`owners`) | `3` (`2`) | `3` (`2`) | `3` (`2`) | `3` (`2`) |
| `PlaceMention` (`preserve_ub=0` -> `1`) | `0 -> 1,019` (`206` bodies) | `0 -> 1,019` (`206` bodies) | `0 -> 1,069` (`219` bodies) | `0 -> 1,074` (`223` bodies) |
| Deref `PlaceMention` (of which field-projected) | `17` (`1`) | `17` (`1`) | `17` (`1`) | `17` (`1`) |
| Equal-target `SwitchInt` (`preserve_ub=1`) | `0` | `0` | `0` | `0` |
| Total BBs (`cleanup` BBs) / Statements | `17,960` (`159`) / `51,343` | `17,960` (`159`) / `51,343` | `18,935` (`159`) / `52,290` | `19,286` (`172`) / `53,259` |
| `StorageLive` / `StorageDead` | `15,690` / `15,884` | `15,690` / `15,884` | `15,729` / `15,909` | `16,031` / `16,233` |
| `WithRetag::Yes` / `WithRetag::No` | `14,553` / `31` | `14,553` / `31` | `15,286` / `31` | `15,567` / `31` |
| `mono_items` (`Local` / `External` / `Shims`) | `288` (`280` / `8` / `0`) | `288` (`280` / `8` / `0`) | `288` (`280` / `8` / `0`) | `360` (`352` / `8` / `0`) |
| `mir_inline_asm` / `hir_global_asm` / `foreign` / `naked` / `link_section` / `no_mangle` | `0` / `0` / `0` / `0` / `0` / `0` | `0` / `0` / `0` / `0` / `0` / `0` | `0` / `0` / `0` / `0` / `0` / `0` | `0` / `0` / `0` / `0` / `0` / `0` |
| External `Call` terminators | `2,594` | `2,594` | `2,633` | `2,682` |

Two subtle version-reconciliation points emerge from this census:
1. **`-Zdump-mir` (`~4.7k`) vs. `tcx.mir_keys(())` (`8.5k`–`9.5k`)**: `-Zdump-mir` only dumps items that execute MIR passes (`mir_drops_elaborated_and_const_checked`), skipping trivial constant expressions (`tcx.is_trivial_const == true`). Subtracting `is_trivial_const` reconciles the counts cleanly (`8,558 - 3,828 = 4,730` default; `9,535 - 4,504 = 5,031` `--all-features`, aligning with `4,715` / `5,012` on `0.8.64`). Adding `--features derive` adds `+815` keys (`+384` `AnonConst`, `+293` `Const`, `+138` `AssocFn`) from derive-gated helper impls and const assertions.
2. **Zero equal-target `SwitchInt`s in `zerocopy@d633d6be` on `rustc 1.102-nightly`**: Unlike `rustc 1.98.0-nightly` on `0.8.64` (`41`/`44` equal-target `SwitchInt`s), inspecting `zerocopy.TryFromBytes-try_read_from_prefix.3-1-002.SimplifyCfg-pre-optimizations.after.mir` under `1.102.0-nightly` confirms distinct branch targets (`switchInt(move _8) -> [0: bb4, 1: bb5, otherwise: bb3];`). Equal-target `SwitchInt` preservation in `1.102.0-nightly` remains active when the construct arises (confirmed by `ub_equal_target_switchint` above).
3. **`LowerIntrinsics` precedes `Runtime(PostCleanup)`**: `mir_intrinsic_calls` is `0` across all `zerocopy` bodies at `PostCleanup` because `LowerIntrinsics` (`rustc_mir_transform/src/lib.rs:696`) runs before `PostCleanup` and lowers standard intrinsics (`transmute`, `size_of`, `copy_nonoverlapping`, etc.) to MIR casts, constants, or `StatementKind::Intrinsic`, while library-level helpers appear as external `core` calls (`2,594`–`2,682`).

#### Non-`mir_keys` Executable Surface Matrix (`comp_torture`)

In `rustc 1.102.0-nightly`, `InstanceKind<'tcx>` (`compiler/rustc_middle/src/ty/instance.rs:62-205`) factors compiler shims into `InstanceKind::Shim(ShimKind<'tcx>)` with `12` `ShimKind` variants (`VTable`, `Reify`, `FnPtr`, `ClosureOnce`, `ConstructCoroutineInClosure`, `ThreadLocal`, `FutureDropPoll`, `DropGlue`, `Clone`, `FnAddrAsPtr`, `FnPtrFromPtr`, `AsyncDropGlueCtor`, `AsyncDropGlue`). Running the completeness enumerator on `comp_torture` (`30` `mir_keys`, `29` `hir_body_owners`, `41` `mono_items`) establishes what each compiler API observes:

| Construct in `comp_torture` | `tcx.mir_keys(())` | `tcx.hir_crate_items(())` | `tcx.collect_and_partition_mono_items(())` | `tcx.instance_mir(...)` |
| :--- | :--- | :--- | :--- | :--- |
| Compiler shims (`DropGlue` ×3, `ClosureOnce` ×2, `Reify` ×2, `FnPtr` ×1) | **Missed (`0`)** | **Missed (`0`)** | **Captured (`8` `Shim::*` mono items)** | **Captured (`Runtime(Optimized)`)** |
| Promoted constants (`&[11, 22, 33]`, etc.) | **Missed (`0`)** | **Missed (`0`)** | Referenced via const allocs | Requires **`tcx.promoted_mir(def_id)` (`2` bodies / `1` owner)** |
| `core::arch::global_asm!` | **Missed (`0`)** | **Captured (`ItemKind::GlobalAsm`: `1`)** | **Captured (`MonoItem::GlobalAsm`: `1`)** | N/A (raw assembly, no MIR) |
| `unsafe extern "C" { fn external_c_decl(..); }` | **Missed (`0`)** | **Captured (`foreign_items()`: `1`)** | Referenced via call (`mir_foreign_calls = 1`) | N/A (FFI symbol, no MIR) |
| `#[unsafe(naked)]` (`naked_asm!`) | Captured (`Fn`, `InlineAsm` terminator) | **Flagged (`CodegenFnAttrFlags::NAKED`)** | Captured (`Item(Local)`) | Captured (body contains `InlineAsm`) |
| `#[unsafe(link_section = ".init_array")]` static | Captured (`Static`) | **Flagged (`codegen_fn_attrs.link_section`)** | Captured (`MonoItem::Static`) | Initializer via `mir_for_ctfe` |
| `#[unsafe(no_mangle)]` / `extern "C"` def | Captured (`Fn`) | **Flagged (`symbol_name` / non-Rust ABI)** | Captured (`Item(Local)`) | Captured (`Runtime(Optimized)`) |
| Inline `const { ... }` & `const`/`static` init | Captured (`AnonConst` / `Const` / `Static`) | Captured (`free_items` / `body_owners`) | `MonoItem::Static` (`5`) | `mir_for_ctfe` |
| Tuple struct/variant constructors (`DefKind::Ctor`) | Captured (`2` `Ctor(Struct, Fn)`) | **Missed by `hir_body_owners()`** | Captured when reified (`Item(Local)`) | `optimized_mir` / `mir_for_ctfe` |

Consequently, a sound verification front-end cannot rely on `tcx.mir_keys(())` alone: it must also sweep `tcx.promoted_mir`, inspect `tcx.hir_crate_items(())` (for `GlobalAsm`, `ForeignMod`/`foreign_items`, `NAKED`, `link_section`, `symbol_name`, and non-Rust ABIs), scan MIR terminators for `InlineAsm` and foreign calls, and enumerate `collect_and_partition_mono_items(())` + `tcx.instance_mir` for synthesized `ShimKind` bodies (especially on downstream crates that instantiate generic `rlib` items like `zerocopy`).

### 3. Cross-Crate `.rmeta` MIR Encoding and Prebuilt `core` Availability

Basis: `source` (`rustc_metadata/src/rmeta/encoder.rs:1176-1210`, `rustc_metadata/src/rmeta/decoder/cstore_impl.rs:248-253,332`, `rustc_middle/src/queries.rs:664`) + `execution` (`support/probe_mir_ub_shims_rmeta_and_procmacro.py`).

In `rustc_metadata`, `should_encode_mir` (`encoder.rs:1176-1210`) emits only two MIR tables into `.rmeta`: `(encode_const, encode_opt)`, corresponding to `mir_for_ctfe` and `optimized_mir` (plus `promoted_mir`). `mir_drops_elaborated_and_const_checked` is **never encoded** in `.rmeta`, and its query signature (`query mir_drops_elaborated_and_const_checked(key: LocalDefId)`) statically forbids external `DefId`s at compile time.

| Upstream Crate & Build Flags | Total Checked Items | `is_mir_available == true` | `optimized_mir` Phases | `opt_mir` on Unavailable Item | `lib_a::lib_a_pm` `PlaceMention` |
| :--- | ---: | ---: | :--- | :--- | ---: |
| `lib_a` (default `--crate-type=rlib`) | `9` (`7` `Fn`, `1` `Const`, `1` `Ctor`) | `2` (`inline_fn`, `generic_fn`) | `Runtime(Optimized): 2` | **Panics** (`cstore_impl.rs:230`) | N/A (unavailable) |
| `lib_a` (`-Z always-encode-mir`) | `9` | `7` (all `7` `Fn`s) | `Runtime(Optimized): 7` | N/A | `0` (stripped) |
| `lib_a` (`-Z always-encode-mir -Z mir-opt-level=0`) | `9` | `7` | `Runtime(Optimized): 7` | N/A | `0` (stripped) |
| `lib_a` (`-Z always-encode-mir -Z mir-opt-level=0 -Z mir-preserve-ub`) | `9` | `7` | `Runtime(Optimized): 7` | N/A | **`1`** (preserved) |
| Prebuilt sysroot `core` (`.rlib`, `1.102-nightly`) | `27,470` | `23,947` (`87.2%`) | `Runtime(Optimized): 23,946`, `Runtime(PostCleanup): 1` | Panics if queried | — |

Even with `-Z always-encode-mir -Z mir-opt-level=0 -Z mir-preserve-ub`, cross-crate MIR arrives through `optimized_mir` tagged `Runtime(Optimized)` (after `run_optimization_passes` at opt-level 0), and prebuilt `core` leaves `3,523` items (including concrete non-inline helpers such as `core::num::imp::dec2flt::common::is_8digits` and `DecimalSeq::try_add_digit`, trait method declarations, and const/ctor items served via `mir_for_ctfe`) with `is_mir_available == false`. Any verifier needing UB-preserving pre-optimization MIR across crates must either capture each dependency crate during its own compilation (at `mir_drops_elaborated_and_const_checked`) or rebuild dependencies with `-Z always-encode-mir -Z mir-opt-level=0 -Z mir-preserve-ub` (and `-Z mir-enable-passes=-CheckAlignment,-CheckNull,-CheckEnums` if matching Miri).

### 4. `rustc` In-Process `proc-macro` `dlopen` Internals and Negative-Control PoC

Basis: `source` (`rustc_metadata/src/host_dylib.rs:16-147`, `rustc_expand/src/proc_macro.rs:16-88`, `rustc_session/src/config.rs:3478-3484`) + `execution` (`support/probe_mir_ub_shims_rmeta_and_procmacro.py`).

Inspecting `rustc_metadata` and `rustc_expand` at `739adecd4` confirms that stock `rustc` has **no out-of-process proc-macro IPC execution backend**:
- `rustc_metadata/src/host_dylib.rs:36,106-147` loads proc-macro shared objects directly into the compiler process via `unsafe { libloading::Library::new(path) }` (`dlopen`), leaks the `Library` handle via `std::mem::forget(lib)`, and resolves `generate_proc_macro_decls_symbol` via `dlsym`.
- `rustc_session/src/config.rs:3478-3484` defines only two execution strategies: `ProcMacroExecutionStrategy::SameThread` (default) and `ProcMacroExecutionStrategy::CrossThread`, both executed in-process by `rustc_expand/src/proc_macro.rs:16-88` (`pm::bridge::server::MaybeCrossThread`).

To verify the concrete blast radius inside a `rustc_private` driver, `pkg1_driver` opens a driver-only secret file (containing `DRIVER_PRIVATE_FD_TOKEN_9f3a7c12`) before calling `rustc_driver::compiler_entrypoint`, keeps the file descriptor open without passing the path to the proc-macro, and compiles a crate invoking `pm_spy::spy!()`:

| Execution Strategy | `same_pid` (`pm_pid == driver_pid`) | `librustc_driver` in `/proc/self/maps` | `libpm_spy.so` & Driver Exe in `/proc/self/maps` | `/proc/self/maps` Lines | `/proc/self/fd` Count | Secret Read via `/proc/self/fd/<fd>` |
| :--- | :--- | :--- | :--- | ---: | ---: | :--- |
| Default (`same-thread`) | `true` | `true` | `true` / `true` | `107` | `7` | `DRIVER_PRIVATE_FD_TOKEN_9f3a7c12` |
| `-Z proc-macro-execution-strategy=cross-thread` | `true` | `true` | `true` / `true` | `113` | `7` | `DRIVER_PRIVATE_FD_TOKEN_9f3a7c12` |

Both strategies execute untrusted proc-macro code inside the driver's own address space and file-descriptor table. Any verifier that trusts the compiler driver's in-memory state, secret handles, or emitted proof certificates must either isolate proc-macro expansion in a separate untrusted process/sandbox or treat the entire driver process hosting proc-macro expansion as untrusted relative to downstream verification.

### 5. `rustc_public` (`0.1.0-preview`) and Spec-Syntax Attachment (`1.100.0` vs. `1.102.0-nightly`)

Basis: `source` (`rustc_public/Cargo.toml`, `rustc_public/src/lib.rs`, `rustc_public_bridge/src/context/impls.rs:143`) + `execution` (`support/probe_mir_ub_shims_rmeta_and_procmacro.py`).

1. **`rustc_public` availability and MIR phase**: `rustc_public` (`0.1.0-preview`) and `rustc_public_bridge` ship in `nightly-2026-11-25`'s `rustc-dev` component, but still require `#![feature(rustc_private)]` and fail to compile on stable `1.100.0` (`E0463: can't find crate for rustc_driver`). Internally, `rustc_public_bridge/src/context/impls.rs:143` fetches bodies via `self.tcx.instance_mir(InstanceKind::Item(item))` (`optimized_mir`): on `dangling_pm`, `rustc_public::all_local_items()` observes `place_mention = 0` under default flags and `place_mention = 1` only when `-Zmir-preserve-ub -Zmir-opt-level=0` is supplied on `argv` (`rustc_public::run!` does not expose `Callbacks::config`).
2. **Spec-attribute attachment across stable and nightly**:
   - `#![feature(register_tool)]` + `#![register_tool(anneal)]` + `#[anneal::spec(requires = "x > 0")]` fails on stable `1.100.0` (`E0554: #![feature] may not be used on the stable release channel`) and succeeds on nightly `1.102.0` (`tcx.hir_attrs` preserves `Tool { path: ["anneal", "spec"], args: (requires = "x > 0") }`).
   - Standard doc attributes (`/// Regular doc comment` and `#[doc = "anneal:requires: x > 0"]`) compile cleanly on **both** stable `1.100.0` (`rc=0`) and nightly `1.102.0` (`rc=0`), and `tcx.hir_attrs` preserves both (`DocComment { kind: Sugared(Line), comment: " Regular doc comment" }` and `DocComment { kind: Raw(..), comment: "anneal:requires: x > 0" }`).

## Boundaries

- **`not examined`:**
  - Alternative codegen backends (`rustc_codegen_cranelift`, `rustc_codegen_gcc`) for single-invocation capture+codegen hash invariance.
  - Non-`x86_64-unknown-linux-gnu` dynamic loaders (`macOS` `dlopen`, Windows `LoadLibraryExW`) and AIX archive member loading in `host_dylib.rs:17-34`.
  - Downstream consumer crates instantiating generic `zerocopy` items (which will materialize `Shim::DropGlue`/`Shim::Reify` instances not triggered when compiling `zerocopy` as an `rlib` alone).
  - Exact identity of the single `Runtime(PostCleanup)` item among `23,947` `is_mir_available` entries in prebuilt `core` (expected to be a lone-`Unreachable` body taking the early return in `compiler/rustc_mir_transform/src/lib.rs:839-843`).
- **`known not to apply`:**
  - `StatementKind::Retag` and `-Z mir-emit-retag`: removed in `rustc 1.102.0-nightly (739adecd4)` in favor of `Rvalue::Use(_, WithRetag)` and `-Z codegen-emit-retag`; probes targeting older nightlies must handle `StatementKind::Retag`.
  - `-Z proc-macro-execution-strategy=cross-thread` as a security boundary: confirmed in-process with shared PID, `/proc/self/maps`, and `/proc/self/fd`.
  - `tcx.mir_drops_elaborated_and_const_checked` on external `DefId`s: statically disallowed by the `LocalDefId` query signature and absent from `.rmeta`.
- **`unknown`:**
  - Whether upstream `rustc` will stabilize `rustc_public` with a pre-optimization `Runtime(PostCleanup)` hook or an out-of-process proc-macro execution strategy in future releases.

## Evidence

- Primary `rustc-src` files inspected at `rust-lang/rust@739adecd444342128b4ef32cbbd8352856cb1651`:
  - `compiler/rustc_mir_transform/src/lib.rs:618-860` (`run_analysis_to_runtime_passes`, `run_runtime_cleanup_passes`, `run_optimization_passes`, `optimized_mir`, `mir_for_ctfe`, `promoted_mir`)
  - `compiler/rustc_mir_transform/src/cleanup_post_borrowck.rs:1-60` (unconditional `FakeRead` removal)
  - `compiler/rustc_mir_transform/src/remove_place_mention.rs:13`, `simplify.rs:133`, `remove_storage_markers.rs:13`, `unreachable_prop.rs:20`, `remove_zsts.rs:13`
  - `compiler/rustc_middle/src/mir/syntax.rs:487-505, 1339, 1369` (`WithRetag`, `Operand::RuntimeChecks`)
  - `compiler/rustc_middle/src/ty/instance.rs:62-205` (`InstanceKind`, `ShimKind`), `compiler/rustc_middle/src/mono.rs:56-60` (`MonoItem`)
  - `compiler/rustc_middle/src/queries.rs:664, 669, 1597` (`mir_drops_elaborated_and_const_checked`, `mir_for_ctfe`, `is_mir_available`)
  - `compiler/rustc_metadata/src/rmeta/encoder.rs:1176-1210` (`should_encode_mir`), `compiler/rustc_metadata/src/rmeta/decoder/cstore_impl.rs:230, 248-253, 332`
  - `compiler/rustc_metadata/src/host_dylib.rs:16-147`, `compiler/rustc_expand/src/proc_macro.rs:16-88`, `compiler/rustc_session/src/config.rs:3478-3484`, `compiler/rustc_session/src/options.rs:2534, 2788, 2902`
  - `compiler/rustc_public/Cargo.toml`, `compiler/rustc_public/src/lib.rs`, `compiler/rustc_public_bridge/src/context/impls.rs:143`
- Preserved runnable probes (`2026-12-11`):
  - [`support/pkg1_driver.rs`](support/pkg1_driver.rs) — standalone `#![feature(rustc_private)]` driver implementing programmatic `mir_preserve_ub`, pre-steal `override_queries`, `optimized_mir` comparison, `completeness` enumerator (`mir_keys` / `hir_crate_items` / `collect_and_partition_mono_items` / `instance_mir`), `crosscrate` `.rmeta` inspector, and `proc_macro_host` FD-sharing harness.
  - [`support/probe_mir_ub_shims_rmeta_and_procmacro.py`](support/probe_mir_ub_shims_rmeta_and_procmacro.py) — parameterized end-to-end reproduction script covering synthetic UB witnesses + Miri cross-check, single-invocation `.rlib`/`bin` member hash checks, `comp_torture` completeness, `lib_a`/`lib_b` + `core` `.rmeta` MIR availability, `pm_spy` `/proc/self/{maps,fd}` PoC, `rustc_public`, `#![register_tool]` vs. doc-comment HIR attachment, and optional unmodified `zerocopy` 4-feature matrix.

## Revalidation

Run the preserved probe suite whenever upgrading the pinned nightly/stable `rustc` toolchains or `google/zerocopy`:

```bash
python3 -B reports/rustc-mir-ub-preservation-shims-crosscrate-rmeta-and-proc-macro-internals/support/probe_mir_ub_shims_rmeta_and_procmacro.py \
  --nightly-toolchain ~/.rustup/toolchains/nightly-2026-11-25-x86_64-unknown-linux-gnu \
  --stable-toolchain ~/.rustup/toolchains/1.100.0-x86_64-unknown-linux-gnu \
  --zerocopy-dir /path/to/zerocopy/zerocopy \
  --json-out /tmp/pkg1_reval.json
```

Omit `--zerocopy-dir` to run only the fast synthetic + Miri + cross-crate + proc-macro + `rustc_public` + spec-syntax checks (~15 s). Verify:
1. Programmatic `mir_preserve_ub = true` preserves `PlaceMention` (`4`) and equal-target `SwitchInt` (`1`) with `0` panics and `ctfe_ok == ctfe_checked`.
2. `driver_clone_pub0` matches `driver_noop` byte-for-byte on `.rlib`/`lib.rmeta`/`.rcgu.o`, and `.rcgu.o` + linked ELF match stock `rustc` even with `mir_preserve_ub = true`.
3. `comp_torture` reports non-zero `Shim::*` mono items absent from `mir_keys`, plus `promoted_total > 0`, `hir_global_asm == 1`, and `hir_foreign_items == 1`.
4. `pm_spy` prints `same_pid: true` and recovers the driver's private FD token under both `same-thread` and `cross-thread`.
5. On `zerocopy`, confirm `captured_bodies == total_mir_keys`, `ctfe_ok == ctfe_checked`, and `total_mir_keys - trivial_const_count` matches non-trivial MIR body counts.
