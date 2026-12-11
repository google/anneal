# rustc 1.102 Sysroot Isolation, CLI & Cargo 1.102 Semantics, `dep-info` `# env-dep:`, Offline `-Z build-std`, and MIR Completeness

## Summary

On `rustc 1.102.0-nightly` (`3ef0c22cdb86ac42dc6b8f0f1ec36857daa6f2a1`, LLVM 23.1.5) and `cargo 1.102.0-nightly` (`c07ac2c4d12237effc4b94f4543769b421790045`):

1. **Sysroot proc-macro `dlopen` hazard and Clean User `--sysroot`:** When `rustc-dev` is installed, `lib/rustlib/x86_64-unknown-linux-gnu/lib/` ships **17 proc-macro `ET_DYN` (`.so`) libraries** (including `libthiserror_impl-*.so` and `libserde_derive-*.so`). User source containing `extern crate thiserror_impl;` (with **zero** `--extern` and **zero** `-L` flags, **even without `#![feature(rustc_private)]`**, and **even under `-Z allow-features=`**) causes `rustc` to `dlopen()` and execute the proc-macro before feature-gate errors terminate compilation. Separating a `rustc_private` driver's own dynamic linkage (private ELF `RPATH` to `<toolchain>/lib`) from a **Clean User `--sysroot`** containing strictly `rust-std` `.rlib`/`.rmeta` archives (`0` `ET_DYN`, `0` `rustc-dev` files) blocks all `rustc-dev` crate loading with `E0463` prior to any `dlopen` across native and cross targets (`thumbv7m-none-eabi`, `wasm32-unknown-unknown`).
2. **`rustc 1.102` CLI option & Cargo `1.102` manifest/layout semantics:**
   - `-L all=<dir>` (the bare `-L` default) and `-L crate=<dir>` both `dlopen` and execute `lib<name>.so` proc-macros with zero `--extern` flags; `-L dependency=`, `-L native=`, and `-L framework=` do not resolve direct `extern crate`.
   - `-C` and `-Z` keys normalize `-` to `_` (`key.replace('-', "_")`), except the eager pre-expansion `@shell:` argfile check in `rustc_driver_impl/src/args.rs` only matches literal `"shell-argfiles"` and the `-O` vs. `-C opt-level` position comparison in `rustc_session/src/config.rs` only matches literal `"opt-level"` (so `-O -C opt_level=0` leaves `opt-level=3` active!). Top-level CLI options do not normalize `-` to `_`, and `--override-command-line` does not exist in `rustc 1.102`.
   - Duplicate-flag precedence is **not** uniformly last-wins: `--cap-lints` is registered as `Multi` but read via `opt_str("cap-lints")`, making it **silently first-wins**; `OptionKind::Opt` flags (`--sysroot`, `--target`, `--edition`, `--crate-name`, `--out-dir`, `-o`) reject duplicates with a hard error; `-C`/`-Z` scalar flags (`-C overflow-checks`, `-C opt-level`, `-C panic`, `-Z allow-features`) are last-wins; `--cfg`, `-C link-arg`, `-Z crate-attr` accumulate.
   - Cargo `1.102` defaults to the new build-directory layout (`build_dir_new_layout`, stabilized in 1.100): `target/<profile>/deps/` is **not created**; every unit lives under `target/<profile>/build/<pkg>/<unit_id>/{out,fingerprint}/`, and build-script execution writes `out/` plus `run/{stdout,stderr,invoked.timestamp,root-output}`. `<unit_id>` equals `c_extra_filename` (distinct from `-C metadata=<c_metadata>`) and is omitted from `cargo --unit-graph`. Featureless crates always receive `--check-cfg 'cfg(docsrs,test)' --check-cfg 'cfg(feature, values())'`.
   - `Cargo.toml` manifests can inject `rustc` flags bypassing `.cargo/config.toml` stably via `[lints.rust]` and `[profile.*] trim-paths` (stabilized in Cargo 1.101), and on nightly via `cargo-features = ["profile-rustflags", "codegen-backend", "metabuild", "multiple-build-scripts", "panic-immediate-abort"]` without passing CLI `-Z` flags.
3. **`rustc --emit=dep-info` `# env-dep:` completeness:** Emits `# env-dep:K=V` (set, with newline/control escaping preventing line-injection) and `# env-dep:K` (unset) for 100% of compiler-mediated environment reads (`env!`, `option_env!`, `CARGO_*`, active `#[cfg]` branches, `#[path]` submodules, and `proc_macro::tracked::env_var`) and already writes the `.d` file before `Callbacks::after_analysis` returns `Compilation::Stop`. It is **complete and fail-closed** for proc-macro-free builds, but **cannot observe** direct `std::env::var` or `std::fs::read` syscalls made inside native proc-macro `.so`s.
4. **Offline `-Z build-std=core` vendoring coexistence:** Even `-Z build-std=core` parses the entire `rust-src/library/Cargo.toml` workspace (including `sysroot -> proc_macro -> rustc-literal-escaper`). A user workspace `[source.crates-io] replace-with = "vendored-sources"` overrides `rust-src/library/.cargo/config.toml` and fails offline unless the user's `vendor/` and `rust-src/library/vendor/` (31 crates) are merged into one unified directory source.
5. **MIR completeness and non-MIR execution hooks (`rustc_private` `1.102`):**
   - Crate-local body-less `#[rustc_intrinsic]` declarations **do** appear in `tcx.mir_keys(())` with a 1-block, 0-statement `TerminatorKind::Unreachable` stub; extractors must check `tcx.intrinsic(did).is_some()` on local `DefId`s as well as external ones.
   - Without `-Z always-encode-mir`, calling `tcx.collect_and_partition_mono_items(())` against an `--emit=metadata` (`.rmeta`) dependency fails with a fatal error on non-inline non-generic callees, while a default `.rlib` leaves `is_mir_available == false` for non-inline non-generic functions, trait impls, and `Drop::drop`. With `-Z always-encode-mir`, 100% of cross-crate mono items have available MIR.
   - `global_asm!` and `extern` foreign items are absent from `tcx.mir_keys(())`, whereas `#[unsafe(naked)]`, `#[used]`, `#[link_section]`, `#[no_mangle]`, `#[export_name]`, and `#[linkage]` appear in `mir_keys(())` and are caught fail-closed via `tcx.hir_crate_items(())` (`free_items`, `impl_items`, `foreign_items`), `tcx.codegen_fn_attrs(did)` (where `#[no_mangle]` and `#[export_name]` unify into `symbol_name` / `contains_extern_indicator()`), and `tcx.native_libraries(...)`.

## Applicability

- **Direct subjects:**
  - `rust-lang/rust` commit `3ef0c22cdb86ac42dc6b8f0f1ec36857daa6f2a1` (`rustc 1.102.0-nightly`, 2026-11-11, host `x86_64-unknown-linux-gnu`, LLVM `23.1.5`) with components `rustc-dev`, `rust-src`, `llvm-tools`, and `rust-std` for `x86_64-unknown-linux-gnu`, `thumbv7m-none-eabi`, and `wasm32-unknown-unknown`.
  - `rust-lang/cargo` commit `c07ac2c4d12237effc4b94f4543769b421790045` (`cargo 1.102.0-nightly`, 2026-11-06, pinned as the `src/tools/cargo` submodule of the examined `rust-lang/rust` revision).
  - `google/zerocopy` commit `d633d6be90c9699564b24e856b1d51b4bcbe8f47` (`zerocopy v0.8.66`), used as the real-world `#![no_std]` crate fixture for offline `-Z build-std` vendoring tests.
- **Relationship among subjects:** The report characterizes the combined behavior of `rustc 1.102` and `cargo 1.102` when compiling, checking, or extracting MIR from Rust workspaces (including `google/zerocopy`), and documents `rustc_private` compiler-driver APIs specific to `rustc 1.102` (several of which changed relative to earlier nightlies, such as `rustc_driver::compiler_entrypoint`, `rustc_middle::mono::{MonoItem, MonoItemPartitions}`, `CodegenFnAttrs::symbol_name`, `EarlyBinder::bind(tcx, ...)`, `Instance::resolve_drop_glue`, and `Binder`-wrapped `FnDef` args).
- **Host/OS scope:** Dynamic-linker (`ET_DYN`, `RPATH`/`RUNPATH`, `LD_DEBUG=libs`, `strace -e openat`) observations are specific to Linux ELF (`x86_64-unknown-linux-gnu`). Compiler option parsing, Cargo layout/manifest rules, `dep-info` emission, offline `-Z build-std` vendoring, and `TyCtxt` MIR/HIR query semantics are target-independent except where noted.

## Findings

### 1. Sysroot `ET_DYN` Inventory and Clean User `--sysroot` Isolation

Basis: source + execution (`support/probe_sysroot_isolation.py`).

#### 1.1 Exhaustive Host `lib/rustlib/x86_64-unknown-linux-gnu/lib/` Inventory

The installed `nightly-x86_64-unknown-linux-gnu` toolchain directory `lib/rustlib/x86_64-unknown-linux-gnu/lib/` contains **321 entries** owned by exactly three rustup component manifests:

| Component manifest | Total | `.rlib` | `.rmeta` | `ET_DYN` (`.so`) | Other |
|---|---:|---:|---:|---:|---|
| `manifest-rust-std-x86_64-unknown-linux-gnu` | 64 | 27 | 27 | 1 (`libstd-62cf18f9587165ab.so`) | 9 sanitizer `.a` archives (`librustc-nightly_rt.{asan,dfsan,lsan,msan,rtsan,safestack,tsan,ubsan,ubsan_minimal}.a`) |
| `manifest-rustc-dev-x86_64-unknown-linux-gnu` | 255 | 3 (`librustc_public`, `librustc_public_bridge`, `libtikv_jemalloc_sys`) | 234 | 18 (`librustc_driver` + **17 proc-macro `.so`s**) | 0 |
| `manifest-llvm-tools-preview-x86_64-unknown-linux-gnu` | 2 | 0 | 0 | 1 (`libLLVM.so.23.1-rust-1.102.0-nightly`) | 1 GNU ld linker script (`libLLVM-23-rust-1.102.0-nightly.so`: `INPUT(libLLVM.so.23.1-rust-1.102.0-nightly)`) |
| **Total** | **321** | **30** | **261** | **20** | **10** |

The **17 proc-macro `ET_DYN` libraries** shipped by `rustc-dev` inside `lib/rustlib/x86_64-unknown-linux-gnu/lib/` are:

1. `libdarling_macro-740ea2ac3c686cc0.so`
2. `libderive_setters-074bcbadcfda923e.so`
3. `libderive_where-ae08495882a326cb.so`
4. `libdisplaydoc-02d0d9cac99d3bb1.so`
5. `libproc_macro_hack-5bed8758c82d4d50.so`
6. `libref_cast_impl-cc087f8ac1883c8f.so`
7. `librustc_index_macros-9fd7cd510973c312.so`
8. `librustc_macros-6e3ebad996423519.so`
9. `librustc_type_ir_macros-0c54676e6ce3b685.so`
10. `libschemars_derive-2038069686888b8c.so`
11. `libserde_derive-dc7992ba449ebb76.so`
12. `libthiserror_impl-add6a6eb3d7fecba.so`
13. `libtracing_attributes-a54c190549ae2ef0.so`
14. `libunic_langid_macros_impl-6d902270db7d688e.so`
15. `libyoke_derive-41845594e14d13f7.so`
16. `libzerofrom_derive-659e2a4dce948813.so`
17. `libzerovec_derive-d05687a4005e47e1.so`

(`libzerocopy_derive` is **not** shipped in `rustc-dev`.)

The **27 `rust-std` crates** (each shipped as both `.rlib` and `.rmeta`) on `x86_64-unknown-linux-gnu` are: `addr2line`, `adler2`, `alloc`, `cfg_if`, `compiler_builtins`, `core`, `getopts`, `gimli`, `hashbrown`, `libc`, `memchr`, `miniz_oxide`, `object`, `panic_abort`, `panic_unwind`, `proc_macro`, `profiler_builtins`, `rustc_demangle`, `rustc_literal_escaper`, `rustc_std_workspace_alloc`, `rustc_std_workspace_core`, `rustc_std_workspace_std`, `std`, `std_detect`, `sysroot`, `test`, `unwind`.

#### 1.2 Pre-Feature-Gate `dlopen` & Execution of Sysroot Proc-Macros

With **zero** `--extern` flags and **zero** `-L` flags against the default `rustc-dev`-equipped sysroot, all of the following source inputs cause `rustc` to `openat()` + `dlopen()` (observed via `LD_DEBUG=libs` emitting `calling init: .../libthiserror_impl-*.so` and `strace -f -e openat`) **and execute** the proc-macro during expansion before feature-gate errors abort compilation:

| Source input | Extra flags | Exit | `dlopen` (`calling init`)? | Proc-macro executed? | Diagnostics |
|---|---|---:|:---:|:---:|---|
| `#![feature(rustc_private)] extern crate thiserror_impl;` | none | 0 | **Yes** | N/A | none |
| `#![feature(rustc_private)] extern crate thiserror_impl;` | `-Z allow-features=` | 1 | **Yes** | N/A | `E0725` + `E0658` |
| `#![feature(rustc_private)] extern crate thiserror_impl; #[derive(thiserror_impl::Error)] ...` | `-Z allow-features=` | 1 | **Yes** | **Yes** (`originates in the derive macro thiserror_impl::Error`) | `E0725` + `E0433` |
| `extern crate thiserror_impl;` (no `#![feature]`) | none | 1 | **Yes** | N/A | `E0658` |
| `extern crate serde_derive; #[derive(serde_derive::Serialize)] pub struct S;` (no `#![feature]`) | none | 1 | **Yes** | **Yes** (`originates in the derive macro serde_derive::Serialize`) | `E0658` + macro output |

Passing `-Z allow-features=` is therefore **insufficient** to prevent arbitrary ELF initializer / proc-macro execution from sysroot `rustc-dev` `.so`s. Passing `-Z implicit-sysroot-deps=no` prevents implicit sysroot loading, but also breaks `std`/`core` lookup (`error[E0463]: can't find crate for std`), so it cannot substitute for a clean sysroot unless all standard-library crates are supplied explicitly via `--extern`.

#### 1.3 Minimal Clean User `--sysroot` + Private Driver ELF `RPATH`

Top-level `<toolchain>/lib/` contains strictly `librustc_driver-789fff502791d0da.so`, `libLLVM.so.23.1-rust-1.102.0-nightly`, and the 44-byte linker script `libLLVM-23-rust-1.102.0-nightly.so` (zero proc-macro `.so`s). `librustc_driver` itself sets `RUNPATH: [$ORIGIN/../lib]` to locate `libLLVM`.

Linking a `rustc_private` driver binary with `-C link-arg=-Wl,--disable-new-dtags,-rpath,<toolchain>/lib` embeds `DT_RPATH` pointing strictly to `<toolchain>/lib`, allowing the driver to start with `LD_LIBRARY_PATH` completely unset while passing `--sysroot <clean_sysroot>` containing only the `.rlib`/`.rmeta` files listed in `manifest-rust-std-<target>`:

- `x86_64-unknown-linux-gnu`: 54 files (27 crates × `.rlib`/`.rmeta`; omitting `libstd-*.so` and all 9 `.a` sanitizer archives).
- `thumbv7m-none-eabi`: 6 files (`core`, `alloc`, `compiler_builtins` × `.rlib`/`.rmeta`).
- `wasm32-unknown-unknown`: 54 files (27 crates × `.rlib`/`.rmeta`).
- **Total:** 114 files, **0 `ET_DYN`**, **0 `rustc-dev` files**.

Verified execution results with `clean_driver --sysroot <clean_sysroot>` (`LD_LIBRARY_PATH` unset):

- Native `x86_64-unknown-linux-gnu` (`std::collections::HashMap` + `Vec`): `exit=0`.
- Cross `thumbv7m-none-eabi` (`#![no_std]` + `extern crate alloc`): `exit=0`.
- Cross `wasm32-unknown-unknown` (`std::collections::BTreeMap`): `exit=0`.
- `rustc --sysroot <clean_sysroot> --crate-type=bin` (both default and `-C prefer-dynamic`): `exit=0` (gracefully falls back to static `libstd-*.rlib` without `libstd-*.so`).
- Removing transitive `rust-std` crate `librustc_demangle-*` breaks `std` compilation (`E0463: can't find crate for rustc_demangle which std depends on`), confirming all 27 `rust-std` crates are required for `std`.
- All four adversarial inputs (`#![feature(rustc_private)] extern crate thiserror_impl;`, `extern crate thiserror_impl;`, `#![feature(rustc_private)] extern crate rustc_driver;`, `extern crate serde_derive;`) fail with `E0463: can't find crate` and **zero** `openat()`/`dlopen()` calls to any `.so` in `<clean_sysroot>` or `rustc-dev`.

---

### 2. Primary-Source `rustc 1.102` Options & Cargo `1.102` Manifest Injectors / Layout

Basis: source (`rust-lang/rust@3ef0c22cd`, `rust-lang/cargo@c07ac2c4d`) + execution (`support/probe_rustc_options_and_envdep.py`).

#### 2.1 `rustc 1.102` CLI Surface: `dlopen`, Process Spawn, External File Read, and Code/Attr Injection

Auditing all top-level options in `compiler/rustc_session/src/config.rs` (lines 2080–2245), all **56** `CodegenOptions` (`-C`, `options.rs:2247–2406`), all **240** `UnstableOptions` (`-Z`, `options.rs:2407–3067`), and pre-parse argument expansion in `compiler/rustc_driver_impl/src/args.rs`:

| Capability class | Exact flags (`rustc 1.102`) | Notes / Source locus |
|---|---|---|
| **Dynamic code load (`dlopen` / Wasm plugin)** | `-Z codegen-backend=<name\|path>`, `-Z llvm-plugins=<list>`, `-C linker-plugin-lto[=<path>]`, `--extern <name>=<path.so>`, `-L [all=\|crate=]<dir>`, `-L dependency=<dir>` (transitive deps only), `-Z wasm-proc-macros`, `-Z dual-proc-macros`, `-Z cache-proc-macros` | `options.rs:2320,2465,2473,2510,2674,3058`; `config.rs:2098,2164`. Verified empirically: `-L all=<dir>` and `-L crate=<dir>` both `dlopen` and execute `libstealth.so` with **zero** `--extern`; `-L dependency=`, `-L native=`, `-L framework=` fail with `E0463` on direct `extern crate stealth;`. |
| **External process spawn** | `-C linker=<path>`, `-C link-arg=<arg>`, `-C link-args=<args>`, `-Z pre-link-arg=<arg>`, `-Z pre-link-args=<args>`, `-C linker-flavor=<f>`, `-C linker-features=<f>`, `-C link-self-contained=<v>`, `-C dlltool=<path>`, `-Z link-only`, `--explain <err>` (spawns `$PAGER`) | `options.rs:2274,2304,2306,2311,2314,2316,2318,2666,2819,2821`; `rustc_driver_impl/src/lib.rs:473–477` (`Command::new(&pager_name)`). |
| **External file / argfile / directory reads** | `@<path>`, `@shell:<path>` (requires `-Z shell-argfiles`), `--sysroot <dir>`, `--target <spec.json>`, `-L <kind>=<dir>`, `-l <lib>`, `--extern <spec>`, `-C incremental=<dir>`, `-C profile-use=<path>`, `-C profile-sample-use=<path>`, `-Z sanitizer-dataflow-abilist=<paths>`, `-Z link-only` (reads `.rlink` via `fs::read`), `-Z ls=<list>` | `args.rs:17–30` (argfiles are **non-recursive**: lines are pushed via `self.push`, not `self.arg`, though an argfile can inject `-Z shell-argfiles` for later outer `@shell:` args). `--override-command-line` **does not exist** (`error: Unrecognized option: 'override-command-line'`). |
| **Output / filesystem writes & path remapping** | `-o <file>`, `--out-dir <dir>`, `--emit=<kind>[=<file>]`, `--print=<kind>[=<file>]`, `--remap-path-prefix=<from>=<to>`, `--remap-path-scope=<scopes>`, `-Z remap-cwd-prefix=<dir>`, `-Z temps-dir=<dir>`, `-Z dump-mir`, `-Z dump-mir-dir`, `-Z dump-dep-graph` (reads `$RUST_DEP_GRAPH`), `-Z self-profile`, `-Z metrics-dir`, `-Z nll-facts`, `-Z nll-facts-dir`, `-Z remark-dir`, `-Z print-codegen-stats-json`, `-Z write-long-types-to-disk`, `-C profile-generate[=<path>]` | `config.rs:2123,2124,2127,2128,2202,2210`; `options.rs:2353,2512,2515,2525,2707,2743,2745,2831,2862,2864,2899,2964,3060`. |
| **Crate attribute / feature / semantics injection** | `-Z crate-attr=<attr>`, `-Z allow-features=<list>`, `--cfg <spec>`, `--check-cfg <spec>`, `-C llvm-args=<args>`, `-C passes=<passes>`, `-Z unsound-mir-opts`, `-Z force-intrinsic-fallback`, `-Z link-directives`, `-Z link-native-libraries`, `-Z implicit-sysroot-deps` | `options.rs:2323,2349,2414,2483,2577,2608,2662,2664,3021`. |
| **Ambient env vars read by driver/session** | `RUSTC_OVERRIDE_VERSION_STRING`, `RUSTC_ICE`, `RUSTC_BREAK_ON_ICE`, `RUSTC_LOG`, `RUST_BACKTRACE`, `RUSTC_GRAPHVIZ_FONT`, `PAGER`, `UNSTABLE_RUSTDOC_TEST_PATH`, `UNSTABLE_RUSTDOC_TEST_LINE` | `rustc_driver_impl/src/lib.rs:395,473,909,1424,1468,1625,1634`; `config.rs:2932`. |

#### 2.2 Exact `-`/`_` Normalization Rules & Asymmetries

- **`-C` and `-Z` option keys (`options.rs:776`):** `build_options` normalizes every hyphen to underscore via `let option_to_lookup = key.replace('-', "_");` before matching against `CG_OPTIONS`/`Z_OPTIONS`. Empirically verified: `-Zcodegen_backend=...`, `-Z codegen-backend=...`, `-Ccodegen_units=1`, and `-Coverflow_checks=no` all normalize identically.
- **Lint names (`config.rs:2260`):** `-A`/`-W`/`-D`/`-F`/`--force-warn` normalize `-` to `_` via `lint_name.replace('-', "_")`.
- **Top-level CLI flags:** `getopts` does **not** normalize `-` to `_` (`--crate_type=lib` fails with `error: Unrecognized option: 'crate_type'`).
- **Normalization asymmetry #1 (`args.rs:76`):** Pre-expansion `Expander::inspect_unstable_option` matches literal `"shell-argfiles"` only; `-Z shell_argfiles @shell:file` fails with `IO error: shell:file: No such file or directory`.
- **Normalization asymmetry #2 (`config.rs:2620`):** `parse_opt_level` compares `-O` positions against `-C` tokens using `if let Some("opt-level") = s.split('=').next()` **without** normalizing `_` to `-`. Empirically verified:
  - `-O -C opt-level=0` produces `opt-level=0` (MIR retains overflow-check `assert`).
  - `-O -C opt_level=0` produces `opt-level=3` (MIR drops overflow-check `assert`) because `max_c` is `None` while `max_o` is `Some(...)`!

#### 2.3 Exact Duplicate-Flag Precedence Matrix

| Flag(s) | Precedence | Source & Execution Verification |
|---|---|---|
| `--cap-lints <level>` | **FIRST-WINS (silent!)** | Registered as `OptionKind::Multi` (`config.rs:2146`) so duplicates do not error, then read via `matches.opt_str("cap-lints")` (`config.rs:2272`), which returns the **first** match. Verified: `--cap-lints forbid --cap-lints allow` exits 1 (forbid wins); `--cap-lints allow --cap-lints forbid` exits 0 (allow wins). |
| `--sysroot`, `--target`, `--edition`, `--crate-name`, `--out-dir`, `-o`, `--error-format`, `--color`, `--remap-path-scope`, `-j` | **HARD ERROR** | `OptionKind::Opt` (`config.rs:2013`): `error: Option '<name>' given more than once`. |
| `-C overflow-checks`, `-C opt-level`, `-C panic`, `-C debug-assertions`, `-C codegen-units`, `-Z allow-features`, `-Z mir-opt-level`, `-Z mir-preserve-ub`, `-Z ub-checks`, `-Z codegen-backend` | **LAST-WINS** | `build_options` (`options.rs:770–791`) iterates `opt_strs_pos` in CLI order and overwrites the field via `parse_opt_bool` / `parse_string` / `parse_opt_comma_list` etc. Verified: `-Z allow-features= -Z allow-features=rustc_attrs` allows `rustc_attrs`; reversed order rejects with `E0725`. |
| `-O` vs. `-C opt-level=<n>` (and `-g` vs. `-C debuginfo=<n>`) | **LAST-WINS by CLI index** (subject to `opt_level` underscore bug above) | `config.rs:2614–2654` (`max_o > max_c`, `max_g > max_c`). Verified: `-C opt-level=0 -O` yields `opt-level=3`; `-O -C opt-level=0` yields `opt-level=0`. |
| `--cfg`, `--check-cfg`, `--crate-type`, `--emit`, `--extern`, `-L`, `-l`, `--remap-path-prefix`, `-A`/`-W`/`-D`/`-F`, `-C link-arg`, `-C link-args`, `-C metadata`, `-C llvm-args`, `-Z crate-attr`, `-Z pre-link-arg`, `-Z sanitizer` | **ACCUMULATE** | Multi-value `Vec`/set collectors; e.g., `--cfg foo="a" --cfg foo="b"` retains both `foo="a"` and `foo="b"`. |

#### 2.4 Cargo `1.102` Manifest-Level `rustc` Flag Injectors (Bypassing `.cargo/config.toml`)

From `rust-lang/cargo@c07ac2c4d` `src/workspace/features.rs:503–592` and `src/compiler/mod.rs:1425–1646`:

| Manifest construct (`Cargo.toml`) | Stability in Cargo 1.102 | Injected `rustc` / build effect |
|---|---|---|
| `[lints.rust]` / `[lints.rust.unexpected_cfgs]` (`check-cfg = [...]`) | **Stable** (1.74; `cargo-lints` stable 1.100) | Emits `--allow`/`--warn`/`--deny`/`--forbid` and `--check-cfg` flags (`compiler/mod.rs:1476`, skipped only when `--cap-lints allow`). Verified empirically. |
| `[profile.*] trim-paths = "none"\|"object"\|"all"` | **Stable** (**stabilized in 1.101**, `features.rs:570`) | Emits `--remap-path-scope=object` and `--remap-path-prefix=...` (`compiler/mod.rs:1472`). Note: Cargo 1.102 rejects `"diagnostics"` as a standalone value (`expected one of none, object, all`). Verified empirically. |
| `[profile.*]` standard knobs (`opt-level`, `debug`, `debug-assertions`, `overflow-checks`, `lto`, `panic`, `codegen-units`, `rpath`, `strip`, `split-debuginfo`) | **Stable** | Emits corresponding `-C` flags (`compiler/mod.rs:1425–1503`). |
| `cargo-features = ["profile-rustflags"]` + `[profile.*] rustflags = [...]` | Unstable (manifest-activated on nightly; **no CLI `-Z` required**) | Appends arbitrary `rustc` flags verbatim (`compiler/mod.rs:1482`). Verified empirically: injected `--cfg from_profile_rustflags` with plain `cargo check`. |
| `cargo-features = ["codegen-backend"]` + `[profile.*] codegen-backend = "..."` | Unstable (manifest-activated on nightly) | Emits `-Z codegen-backend=<backend>` (`compiler/mod.rs:1442–1444`). |
| `cargo-features = ["panic-immediate-abort"]` + `panic = "immediate-abort"` | Unstable (manifest-activated on nightly) | Emits `-C panic=immediate-abort -Z unstable-options` (`compiler/mod.rs:1433–1438`). |
| `cargo-features = ["metabuild"]` / `["multiple-build-scripts"]` | Unstable (manifest-activated on nightly) | Synthesizes or runs multiple custom build scripts (`features.rs:531,582`), whose stdout emits `cargo::rustc-cfg`, `cargo::rustc-check-cfg`, `cargo::rustc-env`, `cargo::rustc-link-lib`, `cargo::rustc-link-search`, `cargo::rustc-link-arg*`. |
| `package.hints.mostly-unused` (with `-Z profile-hint-mostly-unused`) | Unstable (`features.rs:920`) | Emits `-Z hint-mostly-unused` (`compiler/mod.rs:1548–1557`). |
| `package.rust-version` (with `-Z hint-msrv`) | Unstable (`features.rs:908`) | Emits `-Z hint-msrv=<ver>`. |

#### 2.5 Cargo `1.102` Build-Directory Layout, Hash Binding, `--check-cfg`, and `--unit-graph`

From `src/workspace/features.rs:847,1029,1412,1628–1630`, `src/compiler/layout.rs:240,433–463`, `src/compiler/build_runner/compilation_files.rs:97–124,252–265,399–412`, `src/compiler/custom_build.rs:343–354,1469–1470`, `src/compiler/mod.rs:1600–1646`, and `src/compiler/unit_graph.rs:53–151`:

1. **`build_dir_new_layout` is ON by default (stabilized in Cargo 1.100):** Passing `-Z build-dir-new-layout` emits a stabilization warning (`build.build-dir-new-layout is now always enabled`). The only opt-out is the internal env var `__CARGO_TEMPORARY_BUILD_DIR_NEW_LAYOUT_OPT_OUT=1` (`features.rs:1629`).
2. **`deps/` vs. `build/<pkg>/<hash>/out/`:** Under the default new layout, `layout.rs:433` skips creating `target/<profile>/deps/` entirely (neither `cargo check` nor `cargo build` creates `deps/`). Instead, every unit writes to `target/<profile>/build/<pkg>/<unit_id>/`:
   - Compiled units (`lib`, `bin`, `proc-macro`, `custom-build` compile): artifacts in `build/<pkg>/<unit_id>/out/`, fingerprints in `build/<pkg>/<unit_id>/fingerprint/`.
   - Build-script runs (`mode = "run-custom-build"`): `OUT_DIR` is `build/<pkg>/<run_unit_id>/out/`; execution metadata is in `build/<pkg>/<run_unit_id>/run/{stdout,stderr,invoked.timestamp,root-output}`; fingerprints in `build/<pkg>/<run_unit_id>/fingerprint/`.
   - `cargo build` (unlike `cargo check`) additionally lifts root executable/dylib/proc-macro artifacts to `target/<profile>/` and creates `examples/` and `.cargo-artifact-lock`.
3. **How `<hash>` binds to a `--unit-graph` unit:** `Metadata` (`compilation_files.rs:97–124`) maintains **two distinct hashes**:
   - `unit_id: UnitHash` — used for both the directory `build/<pkg>/<unit_id>/` and `-C extra-filename=-<unit_id>` (when `c_extra_filename` is true; `c_extra_filename` is false for root bins in `cargo build`, even though `--out-dir` still uses `build/<pkg>/<unit_id>/out`).
   - `c_metadata: UnitHash` — passed to `-C metadata=<c_metadata>` for symbol mangling; differs from `unit_id`.
   - `SerializedUnit` (`unit_graph.rs:63–73`) contains `{pkg_id, target, profile, platform, mode, features, is_std, dependencies}` and **omits both hashes**. Consumers therefore cannot compute or read `<unit_id>` from `--unit-graph` alone; binding requires observing `RUSTC_WRAPPER` argv (`--out-dir` / `-C extra-filename`), `cargo --message-format=json`, or `build/<pkg>/<unit_id>/fingerprint/*.json`.
4. **Exact `--check-cfg` for featureless crates (`compiler/mod.rs:1600–1646`):** Cargo always emits two `--check-cfg` arguments: `--check-cfg 'cfg(docsrs,test)'` followed by `--check-cfg 'cfg(feature, values())'` (literally empty `values()`, **not** `values(none())`), plus `--check-cfg 'cfg(feature, values("f1", "f2"))'` when features exist and any `cargo::rustc-check-cfg=` lines from `build.rs`.
5. **`cargo check --unit-graph` vs. `cargo build --unit-graph`:**
   - Normal `lib`/`bin` units switch `mode` between `"check"` and `"build"`.
   - `custom-build` targets stay `mode = "build"` + `mode = "run-custom-build"` in both.
   - Workspace `proc-macro` crates appear **once** (`mode = "build"`) in `cargo build --unit-graph`, but **twice** (`mode = "build"` as a dependency of downstream crates, plus a separate `mode = "check"` root unit with a distinct `<unit_id>`) in `cargo check --unit-graph`.

---

### 3. `rustc --emit=dep-info` `# env-dep:` Completeness Gate

Basis: execution (`support/probe_rustc_options_and_envdep.py` and `clean_driver`).

Running `rustc 1.102` with `--emit=metadata,dep-info` (and separately via a `rustc_private` driver returning `Compilation::Stop` in `Callbacks::after_analysis`) yields the following exact completeness matrix:

| Input mechanism | Recorded in `.d` file? | Exact format / observation |
|---|:---:|---|
| `env!("K")` (set) | **Yes** | `# env-dep:K=<val>` (empty value: `# env-dep:ENV_EMPTY=`; `=` in value preserved verbatim: `# env-dep:ENV_EQ=a=b=c`; trailing spaces preserved: `# env-dep:ENV_SPACES=hello world  `) |
| `option_env!("K")` (set) | **Yes** | `# env-dep:K=<val>` |
| `option_env!("K")` (unset) | **Yes** | `# env-dep:K` (no `=`, unambiguously distinguishing unset from empty `K=`) |
| `CARGO`, `CARGO_BIN_EXE_<bin>`, `CARGO_PKG_*` via `env!`/`option_env!` | **Yes** | `# env-dep:CARGO=...`, `# env-dep:CARGO_BIN_EXE_mybin=...`, `# env-dep:CARGO_PKG_NAME=...`, `# env-dep:CARGO_PKG_VERSION=...` |
| `#[cfg(active)] option_env!(...)` | **Yes** | Emitted when `#[cfg]` predicate holds |
| `#[cfg(pruned)] option_env!(...)` and `#[cfg(false)]` stmt | **No** (expected) | Pruned before macro expansion; never evaluated |
| `include_str!`, `include_bytes!`, `include!`, `#[path = "..."]` | **Yes** | All included files appear in the Makefile file-dependency rules; `option_env!` inside `#[path]` submodules emits `# env-dep:...` |
| Newline-injection value (`"line1\n# env-dep:FAKE=injected\nline2"`) | **Yes (escaped)** | Escaped on a single line as `# env-dep:ENV_NL=line1\n# env-dep:FAKE=injected\nline2` — values cannot spoof additional `# env-dep:` lines |
| Proc-macro `proc_macro::tracked::env_var("K")` (set & unset) | **Yes** | `# env-dep:PM_TRACKED_SET=pm_t_val` and `# env-dep:PM_TRACKED_UNSET` |
| Proc-macro untracked `std::env::var("K")` | **NO** | Completely invisible to `dep-info` |
| Proc-macro untracked `std::fs::read_to_string(path)` | **NO** | Completely invisible to `dep-info` |
| `rustc_private` driver returning `Compilation::Stop` in `after_analysis` | **Yes** | `.d` file is already written on disk with all `# env-dep:` entries before `after_analysis` stops compilation |

**Gate conclusion (derived from execution):** Auditing every `# env-dep:` entry against the forwarded environment map is a **total, injection-safe, fail-closed env-fidelity check** whenever native proc-macros are absent (or sandboxed/restricted to `proc_macro::tracked::*`). When arbitrary native proc-macros execute in-process, `# env-dep:` is strictly incomplete with respect to direct `std::env::var` and filesystem syscalls.

---

### 4. Offline `-Z build-std=core` Vendoring Coexistence

Basis: source (`rust-src/library/{Cargo.toml,.cargo/config.toml,vendor/}`, `cargo/src/compiler/standard_lib.rs`) + execution (`support/probe_build_std_offline_vendor.py` and vendored `google/zerocopy@d633d6be90c9699564b24e856b1d51b4bcbe8f47`).

#### 4.1 Root Cause of the Collision

`rust-src` ships `lib/rustlib/src/rust/library/vendor/` containing **31 versioned crates** (`addr2line-0.27.1`, `adler2-2.0.1`, `cc-1.4.3`, `cfg-if-1.0.4`, `dlmalloc-0.2.14`, `find-msvc-tools-0.1.11`, `foldhash-0.2.0`, `fortanix-sgx-abi-0.6.1`, `getopts-0.2.24`, `gimli-0.34.0`, `hashbrown-0.17.1`, `hermit-abi-0.5.3`, `libc-0.2.191`, `memchr-2.8.3`, `miniz_oxide-0.9.1`, `moto-rt-0.17.4`, `object-0.39.1`, `r-efi-5.3.0`, `r-efi-alloc-2.1.0`, `rand-0.9.5`, `rand_core-0.9.5`, `rand_xorshift-0.4.0`, `rustc-demangle-0.1.28`, `rustc-literal-escaper-0.0.8`, `shlex-2.0.1`, `unwinding-0.2.10`, `vex-sdk-0.27.1`, `wasip1-1.0.0`, `wasip2-2.0.1+wasi-0.2.12`, `wasip3-0.9.0+wasi-0.3.0`, `wit-bindgen-0.62.0`) paired with `rust-src/library/.cargo/config.toml` setting `[source.crates-io] replace-with = "vendored-sources"` -> `directory = "vendor"`.

When a user workspace defines its own `[source.crates-io] replace-with = "vendored-sources"` pointing to the user's `vendor/` directory (for example, `proc-macro2`, `quote`, `syn`, `unicode-ident` from `cargo vendor` on `google/zerocopy`), Cargo applies that single `GlobalContext` source replacement to **both** the user workspace and the `rust-src/library` workspace. Because `rust-src/library/Cargo.toml` includes `sysroot` (which depends on `proc_macro` -> `rustc-literal-escaper`) and `std` (which depends on `cfg-if`, `libc`, etc.), running with an isolated empty `CARGO_HOME` and `--offline --locked` fails even for `-Z build-std=core`:

- `-Z build-std=core` and `-Z build-std=core,alloc` fail with: `error: no matching package named 'rustc-literal-escaper' found — location searched: directory source <user_ws>/vendor (which is replacing registry 'crates-io') — required by package 'proc_macro v0.0.0 (.../library/proc_macro)'`.
- `-Z build-std=std` fails with: `error: no matching package named 'cfg-if' found ... required by package 'std v0.0.0'`.

#### 4.2 Verified Solution & Complete Catalog of Extra `rustc` Flags Emitted by `-Z build-std=core`

Constructing a unified merged directory source (symlinking all 31 versioned entries from `rust-src/library/vendor/` alongside the user's vendored crates, version-qualifying any overlapping crate directory names `<pkg>-<ver>` when versions differ) and pointing `[source.vendored-sources] directory = "<merged>"` resolves the collision cleanly: `cargo check --target thumbv7m-none-eabi -Z build-std=core --offline --locked` (and `-Z build-std=core,alloc`) with `RUSTFLAGS="-Z always-encode-mir -Z mir-preserve-ub=yes -Z mir-opt-level=0"` and an empty `CARGO_HOME` exits `0` against `google/zerocopy@d633d6be90c9699564b24e856b1d51b4bcbe8f47`.

Extra `rustc` flags Cargo emits under `cargo check -Z build-std=core` (compared to prebuilt `rust-std`):

- **On `core` and `compiler_builtins` (and `compiler_builtins`'s `build.rs`):**
  - `--emit=dep-info,metadata,link` (even under `cargo check`, std crates emit `.rlib` + `.rmeta`!)
  - `-Z embed-metadata=no` (keeps `.rmeta` separate from `.rlib`)
  - `-Z force-unstable-if-unmarked`
  - `--cap-lints warn`
  - `--warn=unexpected_cfgs` + `core`'s internal `--check-cfg` set (`cfg(no_fp_fmt_parse)`, `cfg(feature, values(any()))`, `cfg(target_has_reliable_f16{,_math,b})`, `cfg(target_has_reliable_f128{,_math})`, `cfg(no_io_statics)`, `cfg(docsrs,test)`, `cfg(feature, values("debug_refcell", "optimize_for_size", "panic_immediate_abort"))`)
  - On `compiler_builtins`: `--cfg 'feature="arch"' --cfg 'feature="compiler-builtins"' --cfg 'feature="default"' --cfg 'feature="unmangled-names"'` plus build-script-emitted `--cfg thumb --cfg intrinsics_enabled --cfg f16_enabled --cfg f128_enabled --cfg 'feature="mem"'` and its `--check-cfg` set.
- **On downstream target crates (`zerocopy`, user crate):**
  - `-Z unstable-options` (required by Cargo's `noprelude,nounused:` `--extern` modifiers!)
  - **Duplicate `--extern` entries per std crate (both `.rlib` and `.rmeta`)** with combined modifiers:
    - `--extern 'noprelude,nounused:core=<...>/libcore-<unit_id>.rlib'`
    - `--extern 'noprelude,nounused:core=<...>/libcore-<unit_id>.rmeta'`
    - `--extern 'noprelude,nounused:compiler_builtins=<...>/libcompiler_builtins-<unit_id>.rlib'`
    - `--extern 'noprelude,nounused:compiler_builtins=<...>/libcompiler_builtins-<unit_id>.rmeta'`
    - (and identically for `alloc` under `-Z build-std=core,alloc`)
  - Corresponding `-L dependency=<...>/build/<std_crate>/<unit_id>/out` entries.

---

### 5. MIR Extraction Completeness & Non-MIR Execution Surfaces (`rustc_private` `1.102`)

Basis: source (`rustc_middle` in `rust-lang/rust@3ef0c22cd`) + execution (`support/probe_mir_completeness_and_non_mir.rs`, `support/run_mir_completeness_probe.py`).

#### 5.1 `rustc 1.102` `rustc_private` API Facts Observed

- Driver entry point: `rustc_driver::compiler_entrypoint(&args, &mut callbacks)` (wrapped in `rustc_driver::catch_with_exit_code`).
- Monomorphization types live in `rustc_middle::mono::{MonoItem, MonoItemPartitions}`; `tcx.collect_and_partition_mono_items(())` returns `MonoItemPartitions { codegen_units, all_mono_items }`.
- `ty::EarlyBinder::bind(tcx, val)` takes `tcx` as its first argument; `ty::FnDef(did, args)` wraps `args` in `Binder<TyCtxt<'tcx>, GenericArgs<'tcx>>` (unwrap via `tcx.instantiate_bound_regions_with_erased(args)` before `Instance::try_resolve`).
- Drop-glue resolution helper: `Instance::resolve_drop_glue(tcx, ty)` (returning `InstanceKind::Shim(ShimKind::DropGlue(core::ptr::drop_glue, Option<Ty>))`).
- `CodegenFnAttrs` unifies `#[no_mangle]` and `#[export_name]` into `symbol_name: Option<Symbol>` plus `contains_extern_indicator()`.

#### 5.2 Crate-Local Body-Less `#[rustc_intrinsic]` Stubs

Confirmed empirically: crate-local declarations `#![feature(intrinsics)] #[rustc_intrinsic] const fn size_of<T>() -> usize;` and `#[rustc_intrinsic] unsafe fn copy_nonoverlapping<T>(...);` **land in `tcx.mir_keys(())`** with:

- `tcx.intrinsic(did).is_some() == true`
- `tcx.optimized_mir(did)`: **1 basic block, 0 statements, `TerminatorKind::Unreachable`**!

Any extractor that iterates `tcx.mir_keys(())` and treats local `DefId`s as ordinary Rust functions without checking `tcx.intrinsic(did).is_some()` will silently mis-extract local intrinsics as vacuously unreachable.

#### 5.3 Cross-Crate MIR Availability, `collect_and_partition_mono_items`, `VTable`s, Drop Glue, and CTFE

Measured across three compilation modes for upstream `dep_lib` (`dep_non_inline`, `#[inline] dep_inline`, `dep_generic<T>`, `DepDrop` with `Drop` + `DepTrait`, `DEP_CONST`, `DEP_STATIC`):

| Upstream `dep_lib` build mode | `collect_and_partition_mono_items(())` | `dep_non_inline` `is_mir_available` | `dep_inline` & `dep_generic` `is_mir_available` | Cross-crate VTable method (`<DepDrop as DepTrait>::speak`) `is_mir_available` | Cross-crate `<DepDrop as Drop>::drop` `is_mir_available` |
|---|---|---:|---:|---:|---:|
| `--emit=metadata` (default `.rmeta`, no `-Z always-encode-mir`) | **Aborts (`exit=1`)**: `error: missing optimized MIR for dep_lib::dep_non_inline` | `false` (fatal) | N/A (aborted) | N/A | N/A |
| `--crate-type=rlib` (default `.rlib`, no `-Z always-encode-mir`) | Succeeds (`exit=0`) | **`false`** (omitted from mono items) | `true` | **`false`** | **`false`** |
| `--emit=metadata -Z always-encode-mir -Z mir-preserve-ub=yes -Z mir-opt-level=0` | Succeeds (`exit=0`, 24 mono items) | **`true`** | **`true`** | **`true`** | **`true`** |

Additional completeness observations:

- **`mir_keys(())` vs. `collect_and_partition_mono_items(())`:** `mir_keys` enumerates local `Fn`, `AssocFn`, `Ctor`, `Const`, `AnonConst` (inline `const { ... }`, e.g. `exercise_all::{constant#0}`), and `Static` items including uncalled private functions (`uncalled_private_fn`) and local intrinsics; `tcx.mir_for_ctfe(did)` yields CTFE MIR (`bbs=2` for `LOCAL_CONST` and inline `const { ... }`, `bbs=1` for `LOCAL_STATIC`). Conversely, `collect_and_partition_mono_items(())` captures reachable monomorphized cross-crate functions, `Drop` impls, VTable methods, `MonoItem::Static`, and `MonoItem::GlobalAsm`, while omitting uncalled private functions and already-folded `Const`/`AnonConst` items.
- **Exhaustive `dyn Trait` `VTable` & `InstanceKind::Virtual` enumeration:** On `d.speak()`, `Instance::try_resolve` yields `InstanceKind::Virtual(DefId(dep_lib::DepTrait::speak), 3)`. At every `PointerCoercion::Unsize` cast (`&Concrete -> &dyn Trait`), `tcx.vtable_entries(principal_trait_ref)` enumerates all vtable slots verbatim: `slot[0]` = `MetadataDropInPlace` (resolved via `Instance::resolve_drop_glue(tcx, src_inner)` -> 2 BBs for `DepDrop`, 1 no-op BB with `None` for `LocalImpl`), `slot[1]` = `MetadataSize`, `slot[2]` = `MetadataAlign`, `slot[3]` = `VtblEntry::Method(...)` matching slot index `3` of `InstanceKind::Virtual`.

#### 5.4 Non-MIR Execution & Symbol-Interposition Hooks

Measured across crate-root, submodule (`mod inner { ... }`), and function-local items:

| Construct | In `mir_keys(())`? | In `mono_items`? | Fail-closed `TyCtxt` detection query |
|---|:---:|:---:|---|
| `core::arch::global_asm!(...)` (crate root or submodule; rejected by rustc in statement position) | **No** | Yes (`MonoItem::GlobalAsm`) | `tcx.hir_crate_items(()).free_items()` matching `ItemKind::GlobalAsm { .. }` |
| `#[unsafe(naked)]` + `naked_asm!` | Yes (1 BB, `TerminatorKind::InlineAsm`) | Yes (`MonoItem::Fn`) | `tcx.codegen_fn_attrs(did).flags.contains(CodegenFnAttrFlags::NAKED)` |
| `#[used]` + `#[unsafe(link_section = ".init_array")]` (root or fn-local) | Yes (`DefKind::Static`) | Yes (`MonoItem::Static`) | `attrs.link_section.is_some()` and `attrs.flags.intersects(USED_COMPILER \| USED_LINKER)` |
| `#[unsafe(no_mangle)]` (root, submodule, or fn-local) | Yes | Yes | `attrs.symbol_name.is_some()` and `attrs.contains_extern_indicator()` |
| `#[unsafe(export_name = "...")]` | Yes | Yes | `attrs.symbol_name.is_some()` and `attrs.contains_extern_indicator()` |
| `#[linkage = "weak"]` | Yes | Yes | `attrs.linkage.is_some()` (`Some(Linkage::WeakAny)`) |
| `#[link(name = "c")] unsafe extern "C" { fn abs(...); }` | **No** | **No** | `tcx.hir_crate_items(()).foreign_items()` + `tcx.native_libraries(LOCAL_CRATE)` (and `tcx.native_libraries(cnum)` over `tcx.crates(())`) |

Note: `tcx.hir_crate_items(()).free_items()` includes items nested inside submodules (`inner::{global_asm#0}`, `inner::inner_nm`) **and** items nested inside function bodies (`outer::fn_local_nm`, `outer::FN_LOCAL_INIT`). Auditing `free_items()` + `impl_items()` + `foreign_items()` + `native_libraries(...)` catches 100% of tested local hooks.

## Boundaries

- **Known not to apply:**
  - Passing `-Z allow-features=` does **not** prevent `dlopen()` or execution of `rustc-dev` proc-macro `.so`s from the default sysroot; a Clean User `--sysroot` (with `0` `ET_DYN`) is required.
  - `--emit=dep-info` `# env-dep:` auditing does **not** cover untracked `std::env::var` or `std::fs::read` calls executed inside native proc-macro `.so`s.
  - Cargo `1.102`'s `--unit-graph` JSON does **not** expose `unit_id` or `c_metadata` directory hashes; directory binding must use build-event/wrapper observation or fingerprint inspection.
  - `--override-command-line` does **not** exist in `rustc 1.102`.
  - Under Cargo `1.102`'s default `build_dir_new_layout`, `target/<profile>/deps/` is **not** created.
- **Not examined:**
  - macOS (`Mach-O`, `DYLD_LIBRARY_PATH`, `@rpath`, `-C split-debuginfo=unpacked`) and Windows (`PE`/DLL, `-C dlltool`) dynamic-linker behavior for Clean User `--sysroot`.
  - `-Z wasm-proc-macros` sandboxing semantics or `proc_macro` Wasm host-import exposure (observed in `options.rs:3058`, not executed).
  - Non-principal auto-trait vtables, trait upcasting `VtblEntry::TraitVPtr` chains across multi-level supertraits, and async drop glue (`ShimKind::AsyncDropGlue`) beyond verifying API presence.
  - Cross-crate `global_asm!` / `#[link_section]` / `#[no_mangle]` items residing strictly inside precompiled third-party `.rlib`s (for dependencies, `tcx.native_libraries(cnum)` and `tcx.codegen_fn_attrs(did)` are available per `CrateNum`, whereas upstream `global_asm!` is not exposed via `hir_crate_items`).
  - Older or newer `rustc`/`cargo` releases outside `1.102.0-nightly` (`3ef0c22cd` / `c07ac2c4d`); in particular, `build_dir_new_layout` stabilized in `1.100`, `trim-paths` stabilized in `1.101`, and `rustc_private` APIs change frequently across nightlies.

## Evidence

- **Upstream source inspected (2026-12-11):**
  - `rust-lang/rust@3ef0c22cdb86ac42dc6b8f0f1ec36857daa6f2a1`:
    - `compiler/rustc_driver_impl/src/lib.rs` (lines 172, 473–477, 909, 1424, 1468, 1625, 1634)
    - `compiler/rustc_driver_impl/src/args.rs` (lines 13–112)
    - `compiler/rustc_session/src/options.rs` (lines 761–820, 2247–2406, 2407–3067)
    - `compiler/rustc_session/src/config.rs` (lines 2013–2016, 2080–2278, 2612–2654, 2932)
    - `compiler/rustc_middle/src/mono.rs` (lines 56–60, 340–343)
    - `compiler/rustc_middle/src/middle/codegen_fn_attrs.rs` (lines 70–108, 187–205, 263–268)
    - `compiler/rustc_middle/src/ty/instance.rs` (lines 170, 572–583, 799–820)
    - `library/Cargo.toml`, `library/.cargo/config.toml`, `library/vendor/` (via installed `rust-src` component)
  - `rust-lang/cargo@c07ac2c4d12237effc4b94f4543769b421790045`:
    - `src/workspace/features.rs` (lines 503–592, 847, 888–922, 1009–1029, 1403–1479, 1628–1630)
    - `src/compiler/mod.rs` (lines 1425–1646)
    - `src/compiler/layout.rs` (lines 240, 285–334, 433–510)
    - `src/compiler/build_runner/compilation_files.rs` (lines 97–124, 252–265, 399–412)
    - `src/compiler/custom_build.rs` (lines 343–354, 1469–1470)
    - `src/compiler/unit_graph.rs` (lines 53–151)
    - `src/compiler/standard_lib.rs` (lines 1–252)
  - `google/zerocopy@d633d6be90c9699564b24e856b1d51b4bcbe8f47` (`zerocopy/` crate, `v0.8.66`).
- **Preserved standalone runnable probes (all executed on 2026-12-11, all temporary artifacts confined to `tempfile.TemporaryDirectory()`):**
  - `support/probe_sysroot_isolation.py` — ELF `ET_DYN` inventory, `thiserror_impl` pre-feature-gate `dlopen` reproduction, and Clean User `--sysroot` + private-`RPATH` `rustc_private` driver verification across `x86_64-unknown-linux-gnu`, `thumbv7m-none-eabi`, and `wasm32-unknown-unknown`.
  - `support/probe_rustc_options_and_envdep.py` — `-L <kind>=` stealth proc-macro test, `-`/`_` normalization and `-O -C opt_level=0` asymmetry check, `--cap-lints` first-wins check, and `--emit=dep-info` `# env-dep:` completeness / escaping / proc-macro boundary probe.
  - `support/probe_build_std_offline_vendor.py` — isolated-`CARGO_HOME` offline `-Z build-std=core` vendoring collision reproduction and merged-vendor solution.
  - `support/probe_mir_completeness_and_non_mir.rs` and `support/run_mir_completeness_probe.py` — `rustc_private` driver and multi-crate runner exercising crate-local `#[rustc_intrinsic]`, cross-crate `.rmeta` vs. `.rlib` vs. `-Z always-encode-mir`, `collect_and_partition_mono_items`, `mir_for_ctfe`, `InstanceKind::Virtual` + `vtable_entries`, `Instance::resolve_drop_glue`, and all seven non-MIR / symbol-interposition hooks.

## Revalidation

To check whether these findings still hold after upgrading `rustc` or `cargo`:

1. **Sysroot isolation:** Run `python3 support/probe_sysroot_isolation.py`. Diff `lib/rustlib/<host>/lib/` `ET_DYN` counts and confirm `adv_thiserror` still triggers `dlopen` on the default sysroot and fails with `E0463` (zero `dlopen`) on the constructed clean sysroot.
2. **CLI options, normalization, duplicate precedence, and `# env-dep:`:** Run `python3 support/probe_rustc_options_and_envdep.py` and diff `compiler/rustc_session/src/{options,config}.rs` and `compiler/rustc_driver_impl/src/args.rs` against `3ef0c22cd` for new `-C`/`-Z` flags, changes to `opt_str("cap-lints")`, or normalization fixes in `parse_opt_level` / `Expander::inspect_unstable_option`.
3. **Cargo manifest injectors & layout:** Diff `src/workspace/features.rs` (`features!` macro) and `src/compiler/{mod,layout,unit_graph}.rs` against `c07ac2c4d` for newly stabilized manifest features or changes to `build_dir_new_layout` / `SerializedUnit`.
4. **Offline `-Z build-std=core` vendoring:** Run `python3 support/probe_build_std_offline_vendor.py` and inspect `rust-src/library/.cargo/config.toml` and `rust-src/library/vendor/`.
5. **MIR completeness & non-MIR hooks:** Run `python3 support/run_mir_completeness_probe.py`. Compilation of `support/probe_mir_completeness_and_non_mir.rs` also immediately surfaces any `rustc_private` API drift.
