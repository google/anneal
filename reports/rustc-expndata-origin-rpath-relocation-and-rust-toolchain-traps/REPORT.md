# `rustc` `ExpnData` Provenance Attribution, `rustc_private` `$ORIGIN` `DT_RPATH` Relocation, and `rust-toolchain.toml` Proxy Traps

## Summary

1. **Checking `SourceMap` paths alone fails against `Span::call_site()` proc-macro forgery, while checking `ExpnKind::Root` alone fails against `#[doc = include_str!(...)]`, `include!(...)`, and `#[cfg_attr(...)]` (`rustc 1.102.0-nightly`):**
   - Procedural-macro attributes and `#[derive]` macros that explicitly stamp every emitted token (`Ident`, `Literal`, `Punct`, `Group`, and outer `#` / `[...]`) with `Span::call_site()` cause `SourceMap::lookup_char_pos` to resolve to the exact human-reviewed source file and line (`src/lib.rs`). Inspecting `span.ctxt().outer_expn_data().kind` in `rustc_private` reliably exposes them as `ExpnKind::Macro(MacroKind::Attr, ...)` or `ExpnKind::Macro(MacroKind::Derive, ...)` (and `MacroKind::Bang` for `macro_rules!`).
   - Conversely, **`#[doc = include_str!("../unreviewed/fake_spec.txt")]`** strips `include_str!`'s expansion trace when lowering to `rustc_attr_ir::Attribute::Parsed(AttributeKind::DocComment { span, comment, .. })`: both `item.span` and `attr.span` report `ExpnKind::Root` in `src/lib.rs`, while `comment` carries the external file's payload and only `span_to_snippet(attr.span)` reveals `include_str!`. Similarly, `include!(concat!(env!("OUT_DIR"), "/..."))` lowers generated items at `ExpnKind::Root` inside the `$OUT_DIR` `SourceFile`, and `#[cfg_attr(...)]` preserves `ExpnKind::Root` on the resolved attribute while `span_to_snippet` captures the un-prefixed inner attribute text.
2. **`91.2%–91.4%` of real-world `google/zerocopy` (`0.8.66`) MIR bodies originate inside macro expansions:** Across unmodified `google/zerocopy@d633d6be`, `tcx.mir_keys(())` yields `738` `Root` + `7,820` `Macro` (`7,733` `Bang` + `87` `Derive`) = `8,558` bodies (`91.4%` macro-expanded) under `--no-default-features`, and `822` `Root` + `8,551` `Macro` (`7,582` `Bang` + `969` `Derive`) = `9,373` bodies (`91.2%` macro-expanded) under `--features derive`. Enforcing strict `ExpnKind::Root` provenance therefore fits specification-origin attributes and doc-comments, not implementation bodies.
3. **Relocating a `rustc_private` binary requires `$ORIGIN/../lib` `DT_RPATH` (`--disable-new-dtags`) and a directory literally named `lib/`:** Default `cargo build --release` embeds zero `DT_RPATH` or `DT_RUNPATH` in `#![feature(rustc_private)]` binaries (`rc=127` under `env_clear()` once moved out of Cargo's `LD_LIBRARY_PATH` environment), while injecting `LD_LIBRARY_PATH` into the `rustc_private` process leaks `LD_LIBRARY_PATH` into child `build.rs`/`cc` processes unless scrubbed in `Command`. Using `-C link-arg=-Wl,-rpath,$ORIGIN/../lib` enables `env_clear()` relocation, **but** exposes two traps: (a) `librustc_driver-<hash>.so` itself hardcodes `DT_RUNPATH: [$ORIGIN/../lib]` to locate `libLLVM.so`, so naming the staged shared-library directory anything other than `lib/` (e.g., `tc_lib/`) resolves `librustc_driver` and then crashes (`rc=127`) looking for `libLLVM.so`; and (b) default `DT_RUNPATH` yields to an untrusted `LD_LIBRARY_PATH`, whereas `-Wl,--disable-new-dtags` (`DT_RPATH`) takes precedence over `LD_LIBRARY_PATH` and blocks hijacking.
4. **Target `rust-toolchain.toml` hijacks `rustup` proxies even under `RUSTC_WRAPPER`:** Invoking `~/.cargo/bin/cargo` inside a directory pinning `rust-toolchain.toml` overrides the host toolchain silently (passing `1.100.0/bin/rustc` lacking `rustc-dev` to `RUSTC_WRAPPER`, or executing an arbitrary `[toolchain] path = "..."` script with exit code `42`). Bypassing `rustup` proxies via direct `<sysroot>/bin/cargo` and explicit `RUSTC=<sysroot>/bin/rustc` executes cleanly across all three pins while `google/zerocopy/build.rs` emits identical `--check-cfg` output across `1.100.0`, `nightly-2026-09-30`, and `nightly-2026-11-25`.

## Applicability

- **Rust toolchain provenance & macro census:** Applies to `rustc 1.102.0-nightly (739adecd444342128b4ef32cbbd8352856cb1651)` on `x86_64-unknown-linux-gnu` using `#![feature(rustc_private)]` APIs (`rustc_span::ExpnKind`, `rustc_attr_ir::Attribute`, `TyCtxt::hir_attrs`, `TyCtxt::mir_keys`) and unmodified `google/zerocopy` (`d633d6be90c9699564b24e856b1d51b4bcbe8f47`, `v0.8.66`).
- **Dynamic linkage & `DT_RPATH` vs. `DT_RUNPATH`:** Observed on Linux `x86_64` with GNU glibc `ld.so`, `readelf`, and `bubblewrap` (`bwrap`). Exact dynamic-linker precedence rules (`DT_RPATH` vs. `DT_RUNPATH` vs. `LD_LIBRARY_PATH`) are specific to Linux/ELF `glibc` (behavior differs on `musl`, macOS `@rpath`, and Windows DLL search order).
- **`rustup` proxy traps:** Observed with `rustup 1.29.3 (edbc831ce)` across `1.100.0`, `nightly-2026-09-30`, and `nightly-2026-11-25`.

## Findings

### 1. `ExpnData` and Attribute-Span Provenance Matrix (`rustc 1.102.0-nightly`)

Basis: source (`rustc_span/src/hygiene.rs`, `rustc_attr_ir/src/attr.rs`) + execution (`./support/probe_expndata_and_linkage.py --part expn`).

| Construct Tested | `SourceMap` File Reported | Item `outer_expn_data().kind` | Attr `outer_expn_data().kind` | Attr `span_to_snippet` | Caught by File-Check Only? | Caught by `ExpnKind::Root` Only? | Required Combined Check |
| :--- | :--- | :--- | :--- | :--- | :--- | :--- | :--- |
| Verbatim `/// ...` + `#[tool::spec("...")]` on `fn` | `src/lib.rs` | `Root` | `Root` | Full literal attr/comment | Allowed | Allowed | **Allowed** |
| `#[path = "reviewed_sub.rs"] mod` | `src/reviewed_sub.rs` | `Root` | `Root` | Full literal attr/comment | Allowed (if allowlisted) | Allowed | **Allowed** (require `RealFileName` in reviewed allowlist) |
| `#[proc_macro_attribute]` stamping `Span::call_site()` | `src/lib.rs` | `Macro(Attr:...)` | `Macro(Attr:...)` | `#[evil_pm::rewrite_callsite]` | **NO (fooled)** | **Yes** | Reject `ExpnKind != Root` on item & attr |
| `#[proc_macro_derive]` stamping `Span::call_site()` | `src/lib.rs` | `Macro(Derive:...)` | `Macro(Derive:...)` | `evil_pm::EvilDerive` | **NO (fooled)** | **Yes** | Reject `ExpnKind != Root` on item & attr |
| `macro_rules!` emitting `#[doc]` + `#[tool::spec]` + `fn` | `src/lib.rs` | `Macro(Bang:...)` | `Macro(Bang:...)` | Macro template text | **NO (fooled)** | **Yes** | Reject `ExpnKind != Root` on item & attr |
| `include!(concat!(env!("OUT_DIR"), "/gen.rs"))` | `$OUT_DIR/gen.rs` | **`Root`** | **`Root`** | `$OUT_DIR/gen.rs` text | **Yes** | **NO (fooled)** | Reject `RealFileName` outside reviewed root |
| `#[cfg_attr(all(), doc = "...")]` / `#[cfg_attr(all(), tool::spec(...))]` | `src/lib.rs` | **`Root`** | **`Root`** | Inner text without `#[cfg_attr(...)]` | Allowed | **NO** | Audit `cfg` predicate / reject `cfg_attr` via snippet prefix check |
| `#[doc = include_str!("../unreviewed/fake_spec.txt")]` | `src/lib.rs` | **`Root`** | **`Root`** | **`#[doc = include_str!(...)]`** | **NO (fooled)** | **NO (fooled!)** | **Verify snippet does not use `include_str!`** (or parse raw attr source form rather than `DocComment.comment`) |

#### 1.1 `google/zerocopy@d633d6be` Macro-Expansion Census

Basis: execution (`RUSTC_WRAPPER` `Callbacks::after_analysis` on unmodified `google/zerocopy@d633d6be`).

| Feature Configuration | Total `mir_keys` | `Root` MIR Keys | `Macro(Bang)` (`macro_rules!`) | `Macro(Derive)` | `Macro` Share of MIR | HIR `Fn`/`AssocFn` (`Root` / `Macro`) |
| :--- | ---: | ---: | ---: | ---: | ---: | ---: |
| `--no-default-features` | 8,558 | 738 | 7,733 | 87 | **91.4%** | 431 / 4,033 (`90.3%` macro) |
| `--no-default-features --features derive` | 9,373 | 822 | 7,582 | 969 | **91.2%** | 431 / 4,171 (`90.6%` macro) |

### 2. `rustc_private` Dynamic Linkage (`DT_RPATH` vs. `DT_RUNPATH`, `$ORIGIN/../lib`, and `env_clear()`)

Basis: source (`readelf -d` / `readelf -l`) + execution (`./support/probe_expndata_and_linkage.py --part linkage`).

Inspecting `librustc_driver-a0f7070336ff7044.so` (`nightly-2026-11-25`) via `readelf -d` reveals `DT_RUNPATH: [$ORIGIN/../lib]` and `DT_NEEDED: [libLLVM.so.23.1-rust-1.102.0-nightly]`. Running a minimal static-PIE (`pt_interp: null`) outer gate spawning relocated `#![feature(rustc_private)]` binaries inside `bwrap` (with host `~/.rustup` hidden under `--tmpfs`) yields:

| Binary Linkage Variant | `DT_RPATH` / `DT_RUNPATH` | Staged Lib Dir | `env_clear()` (Clean Env) | Child `Command` Env | With Hostile `LD_LIBRARY_PATH` | Observed Diagnostic / Cause |
| :--- | :--- | :--- | :--- | :--- | :--- | :--- |
| Default `cargo build --release` | `[]` / `[]` | N/A | **FAIL (`rc=127`)** | N/A | N/A | `librustc_driver-a0f7070336ff7044.so: cannot open shared object file` |
| Default + parent `LD_LIBRARY_PATH=<sysroot>/lib` | `[]` / `[]` | `<sysroot>/lib` | `rc=0` | **Leaks `LD_LIBRARY_PATH` to child** unless `env_remove` called | Hijacked | Attacker `.so` in `LD_LIBRARY_PATH` overrides `librustc_driver` |
| `-Wl,-rpath,$ORIGIN/../lib` (default new-dtags) | `[]` / `[$ORIGIN/../lib]` | `dist/lib/` | **`rc=0`** | Clean (`<UNSET>`) | **FAIL (`rc=127`, hijacked!)** | `LD_LIBRARY_PATH` beats `DT_RUNPATH`; loads attacker `librustc_driver` (`undefined symbol: rust_eh_personality`) |
| `-Wl,--disable-new-dtags -Wl,-rpath,$ORIGIN/../tc_lib` | `[$ORIGIN/../tc_lib]` / `[]` | `dist/tc_lib/` | **FAIL (`rc=127`)** | N/A | N/A | Finds `librustc_driver`, then **crashes on `libLLVM.so.23.1`**: `librustc_driver.so`'s own `$ORIGIN/../lib` `RUNPATH` fails when dir is not literally `lib/` |
| **`-Wl,--disable-new-dtags -Wl,-rpath,$ORIGIN/../lib`** | **`[$ORIGIN/../lib]` / `[]`** | **`dist/lib/`** | **`rc=0`** | **Clean (`<UNSET>`)** | **`rc=0` (immune!)** | `DT_RPATH` beats `LD_LIBRARY_PATH`; `dist/lib/../lib` resolves `libLLVM.so` |

### 3. `rust-toolchain.toml` Proxy Hijacking and `google/zerocopy/build.rs` Invariance

Basis: execution (`./support/probe_expndata_and_linkage.py --part proxy`).

| Target Directory `rust-toolchain.toml` | `~/.cargo/bin/cargo` (No Override) | `~/.cargo/bin/cargo` + `RUSTUP_TOOLCHAIN=nightly-2026-11-25` | Direct `<sysroot>/bin/cargo` + `RUSTC=<sysroot>/bin/rustc` |
| :--- | :--- | :--- | :--- |
| `channel = "1.100.0"` | `cargo 1.100.0`; passes `1.100.0/bin/rustc` (lacks `rustc-dev`) as `argv[1]` to `RUSTC_WRAPPER` | `cargo 1.102.0-nightly` (`rc=0`) | **`rc=0`** (bypasses `rustup` proxy entirely) |
| `channel = "nightly-2026-09-30"` | `cargo 1.101.0-nightly` (ABI mismatch against `1.102` `librustc_driver`) | `cargo 1.102.0-nightly` (`rc=0`) | **`rc=0`** |
| `path = "<tmp>/fake_tc"` | **Executes `<tmp>/fake_tc/bin/cargo` (`rc=42`, `HIJACKED_BY_RUST_TOOLCHAIN_PATH`)** | `cargo 1.102.0-nightly` (`rc=0`) | **`rc=0`** |

Running `google/zerocopy@d633d6be`'s `build.rs` with `RUSTC` pointing to `1.100.0`, `nightly-2026-09-30`, and `nightly-2026-11-25` produces identical `35`-line `cargo:rerun-if-changed` / `cargo:rustc-check-cfg` stdout and `0` `cargo:rustc-cfg=` lines across all three toolchains (since `zerocopy`'s highest version threshold is `1.100.0`).

## Boundaries

- **Not examined:** Non-ELF platforms (macOS `dyld` `@rpath` / `LC_RPATH`, Windows DLL loading) and `AT_SECURE=1` (setuid/capability-elevated) `$ORIGIN` suppression by `ld.so`.
- **Known not to apply:** `$ORIGIN/../lib` `DT_RPATH` immunity to `LD_LIBRARY_PATH` applies to direct `DT_NEEDED` libraries of the executable (`librustc_driver-*.so`) when `DT_RUNPATH` is absent on the executable; `librustc_driver-*.so` itself carries `DT_RUNPATH: [$ORIGIN/../lib]`, so transitive dependencies (`libLLVM.so`) still search `LD_LIBRARY_PATH` if `LD_LIBRARY_PATH` is not cleared by the outer gate (and fail if the library directory is not named `lib`).
- **Unknown:** Whether future `rustc` `AttributeKind::DocComment` refactorings will retain `include_str!` expansion context or alter `span_to_snippet` behavior across macro-expanded doc attributes.

## Evidence

- `rustc` `ExpnData` / `AttributeKind::DocComment` behavior: inspected `rustc_span/src/hygiene.rs` and `rustc_attr_ir/src/attr.rs` in `rust-lang/rust` commit `739adecd444342128b4ef32cbbd8352856cb1651` (`nightly-2026-11-25`), and executed `probe1_driver` (`rustc_private`) across 8 synthetic controls/attacks plus unmodified `google/zerocopy@d633d6be90c9699564b24e856b1d51b4bcbe8f47` (`2026-12-11`).
- ELF dynamic linkage headers (`readelf -d`, `readelf -l`), `bwrap` relocated execution tests (`ext_default`, `ext_origin_runpath`, `ext_origin_rpath`, `ext_badname_rpath`, `probe2_static_gate`), and `rustup 1.29.3` / `zerocopy/build.rs` probes: executed on Linux `x86_64` on `2026-12-11` via `./support/probe_expndata_and_linkage.py`.

## Revalidation

Run the self-contained probe script in a clean temporary directory (requires `nightly-2026-11-25-x86_64-unknown-linux-gnu` with `rustc-dev`, `1.100.0-x86_64-unknown-linux-gnu`, `bwrap`, `gcc`, and `readelf`, plus optional `--zerocopy-dir <path>`):

```bash
python3 ./support/probe_expndata_and_linkage.py --part all
```

Verify that `#[doc = include_str!(...)]` still reports `item_root=True` + `attr_root=True` while `snippet` begins with `#[doc = include_str!`, and that `origin_rpath_lib_with_hostile_ld` exits `0` while `origin_badname_tc_lib_fails_on_libLLVM` exits `127`.
