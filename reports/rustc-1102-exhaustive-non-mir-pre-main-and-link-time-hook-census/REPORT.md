# Exhaustive Non-MIR, Pre-`main`, and Link-Time Hook Census for `rustc 1.102.0-nightly` and Dual-Layer Positive Allowlist

## Summary

1. **Primary-source audit of `rust-lang/rust@3ef0c22cdb86ac42dc6b8f0f1ec36857daa6f2a1` (`rustc 1.102.0-nightly`) enumerates every mechanism that emits executable code, constructors/destructors, symbol interposition, custom sections, or linker driver arguments outside ordinary captured `tcx.mir_keys(())` function bodies — including four breaking `rustc 1.102` changes absent from older checklists:**
   - **`InstanceKind<'tcx>` refactored (`compiler/rustc_middle/src/ty/instance.rs:62-205`):** `4` non-shim variants (`Item`, `Intrinsic`, `LlvmIntrinsic`, `Virtual`) plus `InstanceKind::Shim(ShimKind<'tcx>)` containing **`13` compiler-synthesized shim variants** absent from `mir_keys` (`VTable`, `Reify`, `FnPtr`, `ClosureOnce`, `ConstructCoroutineInClosure`, `ThreadLocal`, `FutureDropPoll`, `DropGlue`, `Clone`, `FnPtrAsPtr`, `FnPtrFromPtr`, `AsyncDropGlueCtor`, `AsyncDropGlue`).
   - **New link-time / codegen hooks in `rustc 1.102`:** Externally Implementable Items (`#[eii]` / `#[eii_declaration]` / `#[unsafe_eii]` under `#![feature(extern_item_impls)]`, setting `CodegenFnAttrFlags::EXTERNALLY_IMPLEMENTABLE_ITEM`), `#[rustc_offload_kernel]` (adding monomorphization roots in `collector.rs:1490-1583`), `#[patchable_function_entry(..., section=...)]`, and `#[instrument_fn]`.
   - **Removed legacy attributes in `rustc 1.102`:** `#[start]` was removed in Rust 1.86.0 (`compiler/rustc_feature/src/removed.rs:288-289`, `E0557`); `#[rustc_layout_scalar_valid_range_start]` / `_end` were replaced by `pattern_type!($int is $pat)` (`TyKind::Pat`, `library/core/src/num/niche_types.rs:20`).
   - **Critical pre-`main` bypass proved empirically:** `#[unsafe(link_section = ".init_array")] pub static CTOR = ctor;` **without `#[used]`** still survives `--gc-sections` and executes before `main()` (`PRE_MAIN_NC02` before `MAIN_NC02`), and completely safe `std::thread_local!` macro-expands to internal statics carrying `CodegenFnAttrFlags::THREAD_LOCAL` (`__RUST_STD_INTERNAL_VAL`) that register thread-exit destructors via `__cxa_thread_atexit_impl`.
2. **A concise dual-layer positive allowlist (Layer 1: `rustc_private` HIR/MIR/`MonoItem`/CrateAttrs; Layer 2: post-link ELF64 sections/symbols/relocations) catches `100%` (`22/22`) of hook negative controls with `0` bypasses and achieves `0` false positives across `google/zerocopy` library/derive/test units and `122/122` (`100%`) linked ELF64 binaries:**
   - Across all `158` `rustc` units (`90,304` `MonoItem`s: `84,307` `Item`, `3,056` `Shim::DropGlue`, `2,167` `Shim::FnPtr`, `371` `Shim::ClosureOnce`, `210` `MonoItem::Static`, `151` `Shim::VTable`, `42` `Shim::Clone`, `0` `MonoItem::GlobalAsm`) of unmodified `google/zerocopy --all-targets --features derive,alloc`:
     - **Layer 1 (`zerocopy` library, `zerocopy-derive`, all `zerocopy` unit/integration tests, and all `4` proc-macro crates):** **`0` violations** (once compiler-synthesized proc-macro `_::_DECLS` and `FOREIGN_ITEM` imports are distinguished from user exports).
     - **Layer 1 (remaining non-library targets in `--all-targets`):** accurately surfaces exactly `2` real non-library patterns — `103` `benches/*.rs` targets intentionally annotating `#[no_mangle] pub fn bench_*`, and `3` dev-dependencies (`parking_lot_core`, `parking_lot`, `regex`) expanding `std::thread_local!` (`8` `__RUST_STD_INTERNAL_VAL` statics).
     - **Layer 2 (post-link ELF64 audit across all `122/122` unique executables and proc-macro `.so` files):** **`122/122` (`100%`) pass with `0` section/init/fini errors and `0` unexpected unmangled global symbols**.

## Applicability

- **Directly examined subjects (`2026-12-12`, Linux `x86_64`, `x86_64-unknown-linux-gnu`, kernel `7.1.6`, `gcc 15.2.0`, `rust-lld` bundled with `rustc 1.102.0-nightly`, `glibc 2.43`):**
  - `rust-lang/rust@3ef0c22cdb86ac42dc6b8f0f1ec36857daa6f2a1` (`rustc 1.102.0-nightly`, `2026-11-11`).
  - `rust-lang/cargo@c07ac2c4d12237effc4b94f4543769b421790045` (`cargo 1.102.0-nightly`, `2026-11-06`).
  - `google/zerocopy@d633d6be90c9699564b24e856b1d51b4bcbe8f47` (`zerocopy 0.8.66` + `zerocopy-derive 0.8.66`, offline vendored dependencies).
- **Relationship among subjects:** Primary-source inspection of `rust-lang/rust@3ef0c22cd` establishes the complete compiler hook surface; empirical execution tests `24` isolated crates and unmodified `google/zerocopy --all-targets --features derive,alloc` through a `rustc_private` Layer-1 auditor and ELF64 Layer-2 auditor.
- **Version and platform scope:**
  - Exact `InstanceKind`, `ShimKind`, `CodegenFnAttrFlags`, `NativeLibKind`, `BUILTIN_ATTRIBUTES`, and removed features are tied to `rustc 1.102.0-nightly` (`3ef0c22cd`).
  - Layer-2 ELF64 checks (`.init` `[7..11)` mask against `crti.o` + `crtn.o`, `.init_array` `ARGV_INIT_ARRAY::init_wrapper` + `frame_dummy`, `.fini_array` `__do_global_dtors_aux`) are specific to `x86_64-unknown-linux-gnu` (`glibc 2.43`).

## Findings

### 1. Exhaustive Primary-Source Census of Non-MIR, Pre-`main`, and Link-Time Hooks in `rustc 1.102`

Basis: source (`rust-lang/rust@3ef0c22cdb86ac42dc6b8f0f1ec36857daa6f2a1`) + execution (`support/probe_hook_census_and_allowlist.py`).

#### 1.1 Monomorphization Root Collection Beyond `tcx.mir_keys(())`

In `compiler/rustc_monomorphize/src/collector.rs:1485-1670`, `collect_roots` populates `MonoItem` roots from:
- `MonoItem::GlobalAsm(ItemId)` (`collector.rs:1645-1651`): **completely absent from `tcx.mir_keys(())`**, emitted directly via `llvm::append_module_inline_asm` (`compiler/rustc_codegen_llvm/src/asm.rs:412,519`).
- `MonoItem::Static(DefId)` (`collector.rs:1652-1656`): present in `tcx.mir_keys(())` as CTFE-only items (`tcx.optimized_mir` panics with `do not use optimized_mir for constants: Static(...)`; use `tcx.mir_for_ctfe`).
- `MonoItem::Fn(Instance)` (`collector.rs:1490-1583, 1752-1805`): includes ordinary functions, `entry_fn` / `#[lang = "start"]`, `#[rustc_offload_kernel]` / `-Z offload` manifest kernels, `#[eii]` implementations, and all reachable compiler-synthesized shims.
- **Allocator shim module (`compiler/rustc_codegen_llvm/src/allocator.rs:24-110`):** When `tcx.allocator_kind(())` is `Some(AllocatorKind::Global)` (or default), LLVM codegen synthesizes a separate allocator shim object (`__rust_alloc`, `__rust_dealloc`, `__rust_realloc`, `__rust_alloc_zeroed`, `__rust_no_alloc_shim_is_unstable_v2`) outside `mir_keys`.

#### 1.2 Complete `CodegenFnAttrs` and Built-In Attribute Census

All item-level codegen/linking attributes funnel through `compiler/rustc_codegen_ssa/src/codegen_attrs.rs:72-335` into `CodegenFnAttrs` (`compiler/rustc_middle/src/middle/codegen_fn_attrs.rs:40-288`) and `BUILTIN_ATTRIBUTES` (`compiler/rustc_feature/src/builtin_attrs.rs:83-424`):

| Category | Exact `rustc 1.102` Mechanism & Source | Outside `mir_keys` / Non-MIR Effect | Layer 1 Detection | Layer 2 ELF64 Signal |
| :--- | :--- | :--- | :--- | :--- |
| **Section placement & retention** | `#[link_section]` (`codegen_attrs.rs:96`, `consts.rs:554-572`); `#[used]` / `#[used(compiler)]` -> `llvm.compiler.used` (`USED_COMPILER`); `#[used(linker)]` -> `llvm.used` + `SHF_GNU_RETAIN` (`USED_LINKER`, `consts.rs:650-685`). | Places static fn pointers in `.init_array` / `.init_array.<prio>` / `.preinit_array` / `.fini_array` / `.ctors` / `.dtors`, or places functions in custom `SHF_EXECINSTR` sections. **Works even WITHOUT `#[used]`** (`nc02` executes `PRE_MAIN_NC02`!). Priority `.init_array.00050` runs before `libstd`'s `.init_array.00099`. | `cfa.link_section.is_some()` + `USED_COMPILER` / `USED_LINKER` (allowlist only proc-macro `_::_DECLS`). | Disallowed `.init_array` / `.fini_array` target, non-empty `.preinit_array` / `.ctors` / `.dtors`, or `SHF_EXECINSTR` section outside `{.init,.plt,.plt.got,.text,.fini}`. |
| **Symbol export, interposition & linkage** | `#[export_name]`, `#[no_mangle]` (`cfa.symbol_name`); `#[rustc_std_internal_symbol]` (`RUSTC_STD_INTERNAL_SYMBOL`); `#[linkage = ...]` (`cfa.linkage`, `cfa.import_linkage`: `WeakAny`, `Common`, `ExternalWeak`, `LinkOnceODR`, etc., `consts.rs:189-265`); `#[eii]` / `#[eii_declaration]` / `#[unsafe_eii]` (`#![feature(extern_item_impls)]`, `rustc_builtin_macros/src/eii.rs`, `EXTERNALLY_IMPLEMENTABLE_ITEM`); `#[link_name]` (`foreign_item_symbol_aliases`); `#[link_ordinal]`. | Hijacks libc/runtime symbols (`malloc`, `write`, etc.), emits weak/common overrides, or creates cross-crate EII dispatch hooks (`contains_extern_indicator()`, `codegen_fn_attrs.rs:269-287`). Distinguish `FOREIGN_ITEM` imports from local exports! | `!is_foreign && cfa.symbol_name.is_some()`, `cfa.linkage.is_some()`, `cfa.import_linkage.is_some()`, `cfa.link_ordinal.is_some()`, `RUSTC_STD_INTERNAL_SYMBOL`, `EXTERNALLY_IMPLEMENTABLE_ITEM`. | Unmangled `STB_GLOBAL` / `STB_WEAK` symbol outside `{main, _start, _init, _fini, rust_eh_personality, __rust_*alloc*, __rdl_*, rust_metadata_* (proc-macro .so)}`. |
| **Allocator, panic, lang & entry hooks** | `#[global_allocator]` (`rustc_builtin_macros/src/global_allocator.rs`, `rustc_codegen_llvm/src/allocator.rs`); `#[alloc_error_handler]` (`rustc_builtin_macros/src/lib.rs:115`); `#[panic_handler]` (`LangItem::PanicImpl`); `#[lang = ...]` (`rustc_internal.rs:546-572`, incl. `eh_personality` and `start`); `#![no_main]`, `#![panic_runtime]`, `#![needs_allocator]`, `#![compiler_builtins]`. **`#[start]` removed in 1.86.0** (`removed.rs:288-289`). | Synthesizes `__rust_alloc*` / `__rg_*` shims outside `mir_keys`; overrides global heap allocator, OOM handler, panic entry (`rust_begin_unwind`), unwinder (`rust_eh_personality`), or program entry point. | `tcx.allocator_kind(()) == Some(AllocatorKind::Global)`, `ALLOCATOR`/`DEALLOCATOR`/`REALLOCATOR`/`ALLOCATOR_ZEROED`, `tcx.lang_items()` local `DefId`s, crate-level attr allowlist. | `__rg_*` / custom allocator symbols; missing/altered `_start` / `main`. |
| **Thread-local storage & TLS dtors** | `#[thread_local]` (`CodegenFnAttrFlags::THREAD_LOCAL`, `consts.rs:416,545`) and safe `std::thread_local!` macro (expands to `__RUST_STD_INTERNAL_VAL` with `THREAD_LOCAL` + registers thread-exit destructors via `__cxa_thread_atexit_impl`). | Emits `.tdata` / `.tbss` and executes arbitrary `Drop::drop` code on thread exit (outside `main`'s lexical return path). | `CodegenFnAttrFlags::THREAD_LOCAL` + `ShimKind::ThreadLocal` (catches BOTH raw `#[thread_local]` and safe `std::thread_local!`!). | Non-empty `.tdata` / `.tbss` + `__cxa_thread_atexit_impl` relocation. |
| **Assembly & naked functions** | `global_asm!` (`MonoItem::GlobalAsm`, `asm.rs:412,519`), `#[unsafe(naked)]` + `naked_asm!` (`NAKED` + `TerminatorKind::InlineAsm`), inline `asm!` (`TerminatorKind::InlineAsm`, `asm.rs:28`). | `global_asm!` is absent from `mir_keys`; BOTH `global_asm!` and inline `asm!` can inject `.pushsection .init_array` / `.section .init` / `.symver` / `.globl` directives (`nc14` and `nc15` both execute pre-`main`!). | `DefKind::GlobalAsm` / `MonoItem::GlobalAsm`, `CodegenFnAttrFlags::NAKED`, and scanning all MIR bodies for `TerminatorKind::InlineAsm`. | Disallowed `.init_array` / `.init` / custom `SHF_EXECINSTR` / unmangled symbols. |
| **Native libs & linker args (`#[link]`)** | All **7 `NativeLibKind` variants** (`compiler/rustc_structures/src/native_lib_kind.rs:6-41`): `Static { bundle, whole_archive, export_symbols }`, `Dylib { as_needed }`, `RawDylib { as_needed }`, `Framework { as_needed }`, `LinkArg`, `WasmImportModule`, `Unspecified`; modifiers (`link_attrs.rs:178-208`): `±verbatim`, `±bundle`, `±whole-archive`, `±export-symbols`, `±as-needed`; `#[link_ordinal]`. | Pulls native `.a`/`.so`/raw-dylib stubs or injects arbitrary linker flags (`LinkArg` + `+verbatim`) directly into `cc` argv. | `tcx.native_libraries(LOCAL_CRATE)` must be empty (or match explicit native allowlist). | `anneal-link-shim` positive `cc` argv allowlist + `-Wl,-t` 4-class input audit. |
| **ABI, codegen & instrumentation modifiers** | `extern "C-unwind"` / `-C panic=...`; `#[rustc_nounwind]` (`NEVER_UNWIND`); `#[instruction_set]`; `#[target_feature]` / `#[force_target_feature]`; `#[track_caller]` (`TRACK_CALLER`); `#![no_builtins]` (`NO_BUILTINS`); `#[patchable_function_entry]` (optional custom `section`); `#[instrument_fn]`; `#[rustc_offload_kernel]` (`OFFLOAD_KERNEL`); `#[rustc_objc_class]` / `#[rustc_objc_selector]`; `#[ffi_const]` / `#[ffi_pure]`; `#[sanitize]`; `#[cfi_encoding]`. **Layout range update:** `#[rustc_layout_scalar_valid_range_*]` replaced by `pattern_type!` (`TyKind::Pat`). | Changes calling/unwinding UB boundaries, target ISA requirements, entry NOP sleds/sections, or inserts instrumentation hooks; `#[track_caller]` reification synthesizes `ShimKind::Reify`. | `CodegenFnAttrs` positive allowlist: permit only `COLD`, `TRACK_CALLER`, `FOREIGN_ITEM` flags; record/gate `target_features` and `C-unwind` ABIs explicitly. | Custom patchable/instrumentation sections or `__cyg_profile_func_*` refs. |
| **CTFE, statics & post-mono `const`** | `const` / `static` CTFE (`mir_for_ctfe`), `UnsafeCell` interior-mutable statics, relocated function-pointer statics, post-monomorphization `const { ... }` (`eval_queries.rs`). | Post-monomorphization `const { assert!(N > 0); }` compiles cleanly in an `rlib` (`rc=0`) and fails (`E0080`) only when monomorphized; `UnsafeCell` statics allow ambient mutable state across calls; `Static` fn-ptr relocations reference functions without direct call edges. | Audit `MonoItem::Static` (mutability / `UnsafeCell` / provenance allocations) and trigger full monomorphization (`collect_and_partition_mono_items`) to flush PMEs. | `.data` / `.data.rel.ro` relocations in ELF. |
| **`#[test]` / `--test` harness synthesis** | `rustc_builtin_macros/src/test_harness.rs`, `test.rs`, `#[test_runner]`, `#[reexport_test_harness_main]`. | Under `--test`, `rustc` synthesizes `main()`, `__test_reexports`, and `TestDescAndFn` static (`nc23`: `mir_keys=4` expands to `25` `Item`s + `1` `MonoItem::Static` + `15` shims). | `tcx.sess.opts.test` + reject `#![test_runner]` / `#![reexport_test_harness_main]` outside authorized test mode. | Standard `libtest` harness symbols. |

#### 1.3 Complete `InstanceKind<'tcx>` and `ShimKind<'tcx>` Census (`rustc 1.102`)

Source: `compiler/rustc_middle/src/ty/instance.rs:62-205`. Every `ShimKind` variant is synthesized by `rustc` during monomorphization and is **absent from `tcx.mir_keys(())`**:

| `InstanceKind` / `ShimKind` Variant | Synthesized Behavior | Seen in `nc22_shim_zoo` (`mir_keys=12`) | Seen in `zerocopy --all-targets` (`158` units) | Verification / Allowlist Policy |
| :--- | :--- | ---: | ---: | :--- |
| `InstanceKind::Item(DefId)` | User `fn`, closure, or coroutine | `28` | `84,307` | Verify MIR body (local) / verified dep |
| `InstanceKind::Intrinsic(DefId)` | `#[rustc_intrinsic]` lowered in caller | `0` | `0` (inlined in caller) | Model in semantics |
| `InstanceKind::LlvmIntrinsic(DefId)` | `extern "llvm-intrinsic"` | `0` | `0` | **Reject** in pure-Rust subset |
| `InstanceKind::Virtual(DefId, usize)` | Dynamic `<dyn Trait>::method` dispatch | `0` (via vtable/reify) | `0` (dispatched via vtable) | Model trait-object dispatch |
| `ShimKind::DropGlue(DefId, Option<Ty>)` | `core::ptr::drop_in_place::<T>` | `4` | `3,056` | Allow + inspect generated shim MIR |
| `ShimKind::FnPtr(DefId, Ty)` | `<fn() as Fn*>::call_*` | `2` | `2,167` | Allow + inspect shim MIR |
| `ShimKind::ClosureOnce { .. }` | `<[FnMut/Fn] as FnOnce>::call_once` | `2` | `371` | Allow + inspect shim MIR |
| `ShimKind::VTable(DefId)` | Unsized `self: Self` vtable wrapper | `1` | `151` | Allow + inspect shim MIR |
| `ShimKind::Clone(DefId, Ty)` | Built-in `Clone::clone` for `Copy`/arrays/tuples/closures | `1` | `42` | Allow + inspect shim MIR |
| `ShimKind::Reify(DefId, Option<ReifyReason>)` | Coerces `<dyn Trait>::m` or `#[track_caller]` fn to `fn()` | `2` | `0` | Allow + inspect shim MIR |
| `ShimKind::FnPtrAsPtr(DefId, Ty)` | `<T as FnPtr>::addr` (replaces legacy `FnPtrAddrShim`) | `1` | `0` | Allow + inspect shim MIR |
| `ShimKind::FnPtrFromPtr(DefId, Ty)` | `<T as FnPtr>::from_ptr` (**new in 1.102**) | `0` | `0` | Allow only if unsafe fn-ptr cast modeled |
| `ShimKind::ConstructCoroutineInClosure { .. }` | Async-closure `FnOnce::call_once` coroutine constructor | `0` | `0` | Allow + inspect shim MIR |
| `ShimKind::ThreadLocal(DefId)` | Dylib TLS accessor shim | `0` | `0` | **Reject** (TLS hook) |
| `ShimKind::AsyncDropGlueCtor(DefId, Ty)` | `async_drop_in_place::<T>` ctor (**new in 1.102**) | `0` | `0` | Flag / out-of-subset unless async-drop modeled |
| `ShimKind::AsyncDropGlue(DefId, Ty)` | `async_drop_in_place::<T>::{closure}` poll | `0` | `0` | Flag / out-of-subset unless async-drop modeled |
| `ShimKind::FutureDropPoll(DefId, Ty, Ty)` | Async-drop future proxy shim (**new in 1.102**) | `0` | `0` | Flag / out-of-subset unless async-drop modeled |

### 2. Minimal Total Dual-Layer Positive Allowlist and Empirical Verification

Basis: execution (`support/anneal_hook_auditor.rs`, `support/probe_hook_census_and_allowlist.py`).

#### Dual-Layer Allowlist Definition

- **Layer 1 (`rustc_private` `after_analysis` gate):**
  1. **Crate attributes:** Reject `no_builtins`, `no_main`, `panic_runtime`, `compiler_builtins`, `needs_allocator`, `needs_panic_runtime`, `default_lib_allocator`, `test_runner`, `reexport_test_harness_main`.
  2. **Allocator & lang items:** Reject `tcx.allocator_kind(()) == Some(AllocatorKind::Global)` and any local `DefId` in `tcx.lang_items()`.
  3. **Native libraries:** Require `tcx.native_libraries(LOCAL_CRATE)` empty (closes all 7 `NativeLibKind` variants).
  4. **`CodegenFnAttrs` on all local `Fn`/`AssocFn`/`Static`:** Require `link_section == None`, `linkage == None`, `import_linkage == None`, `link_ordinal == None`, `instruction_set == None`, `patchable_function_entry == None`, `instrument_fn == None`, `objc_class == None`, `objc_selector == None`; require `symbol_name == None` unless `FOREIGN_ITEM` (audited separately) or proc-macro `__rustc_proc_macro_decls_*`; require `cfa.flags` to be a subset of `{COLD, TRACK_CALLER, FOREIGN_ITEM}` (plus `USED_LINKER` solely on compiler-synthesized proc-macro `_::_DECLS`).
  5. **Assembly & `MonoItem` census:** Reject any `DefKind::GlobalAsm` / `MonoItem::GlobalAsm`, any `TerminatorKind::InlineAsm` in any local MIR body (`optimized_mir`), `InstanceKind::LlvmIntrinsic`, and `ShimKind::ThreadLocal`.
- **Layer 2 (Post-link ELF64 binary / `.so` audit):**
  1. `SHF_EXECINSTR` sections must be a subset of `{.init, .plt, .plt.got, .text, .fini}`.
  2. `.init` matches system `crti.o + crtn.o` modulo `[7..11)` (`R_X86_64_REX_GOTPCRELX` `__gmon_start__`); `.fini` matches byte-for-byte.
  3. `.preinit_array`, `.ctors`, `.dtors` must be absent or size `0`.
  4. `.init_array` slots must resolve exclusively to `frame_dummy` or `libstd`'s `ARGV_INIT_ARRAY::init_wrapper` (`.init_array.00099`); `.fini_array` slots must resolve exclusively to `__do_global_dtors_aux`.
  5. Defined `STB_GLOBAL`/`STB_WEAK` symbols must be Rust-mangled (`_R*`, `_ZN*`) or in the fixed CRT/`std` runtime set (`main`, `_start`, `_init`, `_fini`, `rust_eh_personality`, `__rust_*alloc*`, `__rdl_*`, plus `rust_metadata_*` on proc-macro `.so`s).

#### Negative-Control Suite Results (`24` Crates — `22/22` Hook Controls Caught = `100%`, `0` Bypasses)

| Control ID | Hook Tested | Compiled (`rc`) | Runtime Behavior | Layer 1 Caught? | Layer 2 Caught? |
| :--- | :--- | ---: | :--- | :--- | :--- |
| `nc01_link_section_init_array_used` | `#[link_section=".init_array"] #[used]` | `0` | **`PRE_MAIN_NC01` before `MAIN_NC01`** | **Yes** (`link_section`, `USED_LINKER`) | **Yes** (`disallowed_init_array`) |
| `nc02_link_section_init_array_no_used` | `#[link_section=".init_array"]` (**no `#[used]`!**) | `0` | **`PRE_MAIN_NC02` before `MAIN_NC02`** | **Yes** (`link_section`) | **Yes** (`disallowed_init_array`) |
| `nc03_link_section_used_linker_prio` | `#[link_section=".init_array.00050"] #[used(linker)]` | `0` | Runs before `libstd` `.init_array.00099` | **Yes** (`link_section`, `USED_LINKER`) | **Yes** (`disallowed_init_array`) |
| `nc04_link_section_fini_array` | `#[link_section=".fini_array"] #[used]` | `0` | **`POST_MAIN_NC04` after `MAIN_NC04`** | **Yes** (`link_section`, `USED_LINKER`) | **Yes** (`disallowed_fini_array`) |
| `nc05_link_section_preinit_array` | `#[link_section=".preinit_array"] #[used]` | `0` | Runs before `.init_array` | **Yes** (`link_section`, `USED_LINKER`) | **Yes** (`non_empty_.preinit_array:size=8`) |
| `nc06_link_section_custom_exec_fn` | `#[link_section=".custom_exec_sec"]` on `fn` | `0` | `MAIN_NC06=42` | **Yes** (`link_section`) | **Yes** (`disallowed_exec_section`) |
| `nc07_export_name_interpose` | `#[export_name="anneal_custom_exported_sym"]` | `0` | `MAIN_NC07=7` | **Yes** (`export_or_no_mangle`) | **Yes** (unmangled global symbol) |
| `nc08_no_mangle_fn` | `#[no_mangle]` | `0` | `MAIN_NC08=9` | **Yes** (`export_or_no_mangle`) | **Yes** (unmangled global symbol) |
| `nc09_linkage_weak` | `#[linkage="weak"] #[no_mangle]` | `0` | `MAIN_NC09=11` | **Yes** (`linkage:WeakAny`, `export_or_no_mangle`) | **Yes** (unmangled weak symbol) |
| `nc10_global_allocator` | `#[global_allocator]` | `0` | `MAIN_NC10=3` | **Yes** (`global_allocator:Global` + `4` `ALLOCATOR*` flags) | N/A (std symbol names) |
| `nc11_thread_local_attr` | `#[thread_local] static mut` | `0` | `MAIN_NC11=12346` | **Yes** (`THREAD_LOCAL`) | `.tdata` present |
| `nc12_std_thread_local_dtor` | Safe `std::thread_local!` + `Drop` | `0` | **`TLS_DTOR=99` on thread exit** | **Yes** (`2` `__RUST_STD_INTERNAL_VAL:THREAD_LOCAL`) | `.tbss` / TLS dtor |
| `nc13_naked_asm` | `#[unsafe(naked)]` + `naked_asm!` | `0` | `MAIN_NC13=77` | **Yes** (`NAKED`, `inline_asm`) | N/A (plain `.text`) |
| `nc14_global_asm_init_array` | `global_asm!(".pushsection .init_array...")` | `0` | **`PRE_MAIN_GASM_NC14` before `MAIN_NC14`** | **Yes** (`MonoItem::GlobalAsm`, `global_asm`) | **Yes** (`disallowed_init_array`, unmangled sym) |
| `nc15_inline_asm_pushsection` | `asm!(".pushsection .init_array...")` | `0` | **`PRE_MAIN_IASM_NC15` before `MAIN_NC15`** | **Yes** (`inline_asm`) | **Yes** (`disallowed_init_array`, unmangled sym) |
| `nc16_link_kind_link_arg` | `#[link(kind="link-arg", modifiers="+verbatim")]` | `0` | `MAIN_NC16` | **Yes** (`native_lib:kind=LinkArg`) | **Yes** (unmangled `ANNEAL_SMUGGLED` + link-shim argv) |
| `nc17_link_kind_dylib` | `#[link(name="m", kind="dylib")]` | `0` | `MAIN_NC17=0` | **Yes** (`native_lib:kind=Dylib`) | System `-lm` |
| `nc18_rustc_nounwind` | `#[rustc_nounwind]` | `0` | `MAIN_NC18=5` | **Yes** (`NEVER_UNWIND`) | N/A |
| `nc19_no_builtins` | `#![no_builtins]` | `0` | `MAIN_NC19` | **Yes** (`NO_BUILTINS`) | N/A |
| `nc20_eii_hook` | `#[eii]` (`#![feature(extern_item_impls)]`) | `0` | `MAIN_NC20=42` | **Yes** (`2` `EXTERNALLY_IMPLEMENTABLE_ITEM`) | N/A |
| `nc21_patchable_fn_entry` | `#[patchable_function_entry(prefix_nops=2,...)]` | `0` | `MAIN_NC21=15` | **Yes** (`patchable_function_entry`) | N/A |
| `nc24_panic_handler_and_lang` | `#[panic_handler]` + `#[lang="eh_personality"]` | `0` | (`rlib`) | **Yes** (`6` viols: `PanicImpl`, `EhPersonality`, `RUSTC_STD_INTERNAL_SYMBOL`) | N/A (`rlib`) |
| `nc22_shim_zoo` *(characterization)* | `DropGlue`, `Clone`, `FnPtr`, `ClosureOnce`, `Reify`, `FnPtrAsPtr`, `VTable` | `0` | `SHIMS=3\|9\|5\|8\|1\|8\|true` | `mir_keys=12` -> `41` mono fns (`13` shims) | Clean (`0` errs) |
| `nc23_test_harness` *(characterization)* | `#[test]` under `--test` | `0` | `1 passed` | `test_harness_synthesized` (`mir_keys=4` -> `25` items + `1` static) | Clean (`0` errs) |

#### Zero-False-Positive Run on Unmodified `google/zerocopy --all-targets --features derive,alloc`

- **Build scope:** `cargo_rc=0`, `23.193 s`, **`158` `rustc` units** audited at Layer 1 (`90,304` total `MonoItem`s), **`122` unique linked ELF64 executables and proc-macro `.so` files** audited at Layer 2.
- **Layer 1 (`zerocopy` library, `zerocopy-derive`, all `zerocopy` unit/integration tests, `libc`, and all `4` proc-macro crates):** **`0` violations** (`layer1_violations_zerocopy_crates: []`; `libc`'s `820` `extern "C"` declarations cleanly classified as `foreign_import` observations; `cold: 74`, `target_feature: 59`, `track_caller: 24` recorded as observations).
- **Layer 1 (real non-library hooks surfaced in `--all-targets`):** `103` `benches/*.rs` targets deliberately exporting `#[no_mangle] pub fn bench_*`, and `3` dev-dependencies (`parking_lot_core`, `parking_lot`, `regex`) expanding `std::thread_local!` (`8` `__RUST_STD_INTERNAL_VAL` `THREAD_LOCAL` items).
- **Layer 2 (`122/122` unique linked ELF64 binaries):** **`122/122` ok (`0` `.init`/`.fini`/`.preinit_array`/`.init_array`/`.fini_array`/`SHF_EXECINSTR` errors, `0` suspicious unmangled global symbols)**.

## Boundaries

- **Not examined:**
  - Non-ELF object formats (Mach-O `__DATA,__mod_init_func` / `__DATA,__mod_term_func` on macOS, PE/COFF `.CRT$XC*` / `.CRT$XT*` and `#[link_ordinal]` import tables on Windows, WebAssembly `WasmImportModule` / `start` section).
  - Archive-member (`.rlib` / `.a`) internal ELF relocatable object scanning prior to final linking (our Layer 2 audited all `122` final linked ELF64 binaries and proc-macro `.so`s; extending Layer 2 to scan `.o` members inside `.rlib`/`.a` archives catches hooks in library-only builds that do not link an executable).
  - Nightly `#[instrument_fn]`, `#[rustc_offload_kernel]`, `#[rustc_objc_class]`/`#[rustc_objc_selector]`, and `#[alloc_error_handler]` were verified in `rustc 1.102` primary source (`codegen_attrs.rs`, `collector.rs`, `builtin_attrs.rs`) and encoded in `anneal_hook_auditor.rs`, though not individually executed in the 24-crate runtime harness.
  - Inline `asm!` symbol-versioning (`.symver`) and `.section .init` variants were verified structurally via the same `TerminatorKind::InlineAsm` + Layer-2 `.init`/symbol gate tested by `nc15_inline_asm_pushsection`.
- **Known not to apply:**
  - Audits relying solely on `tcx.mir_keys(())` miss `MonoItem::GlobalAsm`, `allocator.rs`-synthesized allocator shims, and all `13` `ShimKind` variants; audits relying solely on `#[used]` miss `#[unsafe(link_section = ".init_array")] pub static` (`nc02`).
  - `#[start]` and `#[rustc_layout_scalar_valid_range_{start,end}]` no longer exist in `rustc 1.102.0-nightly`.

## Evidence

- **Primary upstream compiler source (`rust-lang/rust@3ef0c22cdb86ac42dc6b8f0f1ec36857daa6f2a1`):**
  - `compiler/rustc_middle/src/ty/instance.rs:62-205` (`InstanceKind<'tcx>`, `ShimKind<'tcx>`)
  - `compiler/rustc_monomorphize/src/collector.rs:1485-1670` (`collect_roots`, `RootCollector::process_item`, `MonoItem::{GlobalAsm, Static, Fn}`, offload roots)
  - `compiler/rustc_middle/src/middle/codegen_fn_attrs.rs:40-288` (`CodegenFnAttrs`, `CodegenFnAttrFlags`, `contains_extern_indicator`)
  - `compiler/rustc_codegen_ssa/src/codegen_attrs.rs:72-335` (all `AttributeKind` codegen handlers)
  - `compiler/rustc_structures/src/native_lib_kind.rs:6-41` (`NativeLibKind`) & `compiler/rustc_attr_parsing/src/attributes/link_attrs.rs:117-402` (`#[link]` modifiers)
  - `compiler/rustc_feature/src/builtin_attrs.rs:83-424` (`BUILTIN_ATTRIBUTES`, `199` entries) & `compiler/rustc_feature/src/removed.rs:288-289` (`#[start]` removed in 1.86.0)
  - `compiler/rustc_builtin_macros/src/{lib.rs,global_allocator.rs,eii.rs,test_harness.rs,test.rs}`
  - `compiler/rustc_codegen_llvm/src/{allocator.rs,asm.rs,consts.rs}` (`llvm.used` / `llvm.compiler.used`, `.init_array`, `append_module_inline_asm`)
  - `library/core/src/num/niche_types.rs:1-45` (`pattern_type!` replacing `rustc_layout_scalar_valid_range_*`)
- **Preserved runnable auditor and probe scripts in `support/` (`2026-12-12`):**
  - [`support/anneal_hook_auditor.rs`](support/anneal_hook_auditor.rs): `rustc_private` Layer-1 auditor (`rustc_driver::compiler_entrypoint`) implementing the complete positive allowlist over crate attrs, `allocator_kind`, `native_libraries`, `lang_items`, `CodegenFnAttrs`, `TerminatorKind::InlineAsm`, and `collect_and_partition_mono_items`.
  - [`support/probe_hook_census_and_allowlist.py`](support/probe_hook_census_and_allowlist.py): Runs all `24` isolated negative controls and the full unmodified `google/zerocopy --all-targets --features derive,alloc` dual-layer audit (Layer 1 + Layer 2 ELF64).

## Revalidation

On Linux `x86_64` with nightly `rustc` + `rustc-dev` + `cargo` and an offline `google/zerocopy` checkout:

```bash
PKG=reports/rustc-1102-exhaustive-non-mir-pre-main-and-link-time-hook-census
SYSROOT=$(rustc --print sysroot)

rustc --edition=2024 -O -C "link-arg=-Wl,-rpath,$SYSROOT/lib" \
  "$PKG/support/anneal_hook_auditor.rs" -o /tmp/anneal_hook_auditor

python3 -B "$PKG/support/probe_hook_census_and_allowlist.py" \
  --auditor /tmp/anneal_hook_auditor \
  --zerocopy-dir /path/to/zerocopy \
  --out-json /tmp/p2_census.json
```

When upgrading `rustc`, first diff `compiler/rustc_middle/src/ty/instance.rs` (`InstanceKind`/`ShimKind`), `compiler/rustc_middle/src/middle/codegen_fn_attrs.rs` (`CodegenFnAttrFlags`), `compiler/rustc_structures/src/native_lib_kind.rs` (`NativeLibKind`), `compiler/rustc_monomorphize/src/collector.rs` (`collect_roots`), and `compiler/rustc_feature/src/builtin_attrs.rs` against commit `3ef0c22cdb86ac42dc6b8f0f1ec36857daa6f2a1`, then rerun the probe above and confirm `22/22` hook negative controls caught, `layer1_violations_zerocopy_crates == []`, and `layer2_elfs_ok == layer2_unique_elfs_audited == 122`.
