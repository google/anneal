# `rustc_private` `mir_keys` Snapshot Completeness, `RemovePlaceMention` Pass Timing, and Cargo Wrapper Precedence Realities

## Summary

Four compiler-internal and build-orchestration behaviors govern sound, deterministic MIR extraction from `rustc` (`1.102.0-nightly` `739adecd4`) and isolated Cargo invocation (`1.102.0-nightly` / `1.100.0`):

1. **Pre-steal `override_queries` plus full `tcx.mir_keys(())` traversal captures 100% of local MIR bodies (`9,373/9,373` on unmodified `zerocopy 0.8.66`) where naive borrowing or `hir_body_owners()` fails.** In `Callbacks::after_analysis`, directly calling `mir_drops_elaborated_and_const_checked(def).borrow()` triggers `114` stolen-value panics on `zerocopy 0.8.66` (`32` on a `101`-key feature torture crate), while walking only `tcx.hir_body_owners()` silently drops `22` `DefKind::Ctor` shims on `zerocopy 0.8.66` (`9` keys on the torture crate: `4` `SyntheticCoroutineBody` items from `AsyncFnOnce`/`AsyncFnMut` plus `5` `Ctor` items). Routing `DefKind::Ctor(..)` through `tcx.optimized_mir(def.to_def_id())` and all other `tcx.mir_keys(())` entries through an `override_queries` wrapper on `mir_drops_elaborated_and_const_checked` captures `100%` of bodies with `0` panics (`[execution]`).
2. **`RemovePlaceMention` (`3-1-002`) strips `PlaceMention` statements before `mir_drops_elaborated_and_const_checked` returns.** On `rustc 1.102.0-nightly`, `PlaceMention` counts remain intact through `1-1-000.built.after`, `2-2-000.analysis-post-cleanup.after`, `3-1-000.runtime.after`, and `3-1-002.RemovePlaceMention.before` (`2` in `pm_field`), then drop to `0` at `3-1-002.RemovePlaceMention.after` and `3-2-000.runtime-post-cleanup.after`. Snapshotting `mir_drops_elaborated_and_const_checked` in default builds therefore yields `Runtime(PostCleanup)` MIR with `0` `PlaceMention` statements (while retaining `is_cleanup` blocks) unless `-Zmir-preserve-ub` or `opts.unstable_opts.mir_preserve_ub` is enabled in `Callbacks::config` (`[execution]`).
3. **Aggressive Cargo wrapper sanitization has four non-obvious failure modes:**
   - Unstable `cargo-features = ["profile-rustflags"]` (`[profile.<p>]`, dotted top-level keys, and `[profile.<p>.package.<pkg>]`) injects `-L crate=` and `-Zcodegen-backend=` past clean working directories and `CARGO_ENCODED_RUSTFLAGS=""`, whereas `[profile.<p>.package."*"]` affects only dependencies.
   - Explicit `cargo --config <file>` overrides exported `CARGO_TARGET_<HOST>_LINKER` and can force `LD_PRELOAD` via `[env]`, requiring `-C linker` verification and wrapper-side environment scrubbing.
   - Generating `[source.vendored-sources] directory = "<path>"` without strict validation lets legal Linux paths containing `"` and newlines inject `[env]` tables; character gating plus TOML escaping plus strict re-parsing closes the injection while round-tripping TOML metacharacters and Unicode.
   - Unconditional `Command::env_clear()` forwarding only static package metadata drops Cargo-injected `cargo:rustc-env=KEY=VALUE` variables, causing `env!` failures (`rc=101`) and silent `Runtime(PostCleanup)` MIR divergence when `option_env!` is bound to a local variable (`[execution]`).
4. **Feature-flag-blind `cargo metadata` misses optional proc-macro/build-script dependencies, and real `zerocopy 0.8.66` builds require specific `RUSTC_WRAPPER` argv allowances.** Omitting `--features` / `--all-features` / `--no-default-features` on `cargo metadata` leaves optional proc-macro targets unenumerated (`zerocopy` masks this via an additional `cfg(any())` target dependency edge). Real `zerocopy 0.8.66 + zerocopy-derive` builds require host library `--emit=...,link`, joined `--flag=value` compiler probes, `-C linker=<pinned>` on host-targeted target units, and nightly `-Z embed-metadata=no` on allowlisted host link units (`[execution]`).

## Applicability

- **Compiler & Cargo versions:** Measurements were executed on `rustc 1.102.0-nightly (739adecd4 2026-11-24)` (`LLVM 23.1.6`), `cargo 1.102.0-nightly (ae8f06eb4 2026-11-21)`, and `cargo 1.100.0 (3acc79c0c 2026-11-05)` on `x86_64-unknown-linux-gnu` Linux (with `bubblewrap 0.12.0`).
- **Real crate target:** Unmodified crates.io `zerocopy 0.8.66` (`google/zerocopy@6ad9091bae1e9e2d7007c3c77ee85a3386e688e2`) with `features = ["derive"]`, vendored offline alongside `zerocopy-derive 0.8.66`, `proc-macro2 1.0.107`, `quote 1.0.47`, `syn 2.0.119`, and `unicode-ident 1.0.27`.
- **Relation to prior corpus reports:** Extends `rustc-mir-steal-lifetimes-and-dual-profile-capture` (`hir_body_owners` omission vs `tcx.mir_keys(())`, `Ctor` routing, and real `zerocopy` counts), `rustc-mir-preserve-ub-place-mention-and-postcleanup-seam-soundness` (exact pass placement of `RemovePlaceMention` relative to `override_queries`), `cargo-env-force-warm-target-bypass-and-rustc-sourcemap-binding`, and `cargo-wrapper-precedence-rustc-private-and-patch-isolation` (`profile-rustflags`, explicit `--config` precedence, vendor-dir TOML sanitization, `cargo:rustc-env` loss under `env_clear()`, and feature-selected `cargo metadata`).

## Findings

### 1. Pre-Steal `override_queries` + `tcx.mir_keys(())` vs. `hir_body_owners()` and Naive Borrowing

Basis: `execution` (`support/probe_rustc_mir_keys_and_cargo_wrapper.py`).

Because `rustc` steals `Body<'tcx>` values from `mir_drops_elaborated_and_const_checked` during borrow-checking and codegen/metadata serialization (`rustc-mir-steal-lifetimes-and-dual-profile-capture`), a `rustc_driver::Callbacks` extractor can only observe every `Runtime(PostCleanup)` body reliably by installing a `config.override_queries` wrapper on `providers.queries.mir_drops_elaborated_and_const_checked` that borrows and snapshots the `Steal<Body<'tcx>>` before returning it, and then sweeping any keys not demanded during normal compilation in `after_analysis`.

In `after_analysis`, two pitfalls break completeness or soundness:
1. **`hir_body_owners()` omits compiler-generated MIR keys:** `DefKind::SyntheticCoroutineBody` (created by `AsyncFnOnce` / `AsyncFnMut` / nested async closures) and `DefKind::Ctor` (tuple-struct and tuple-variant function constructors) appear in `tcx.mir_keys(())` but not in `tcx.hir_body_owners()`.
2. **`DefKind::Ctor(..)` cannot use `mir_drops_elaborated_and_const_checked`:** Constructor shims require `tcx.optimized_mir(def.to_def_id())`, whereas non-constructor keys route cleanly through `mir_drops_elaborated_and_const_checked` (plus `tcx.promoted_mir(def)` for promoted constants).

| Workload & Mode | Total `mir_keys` | Override Captured | `Ctor` Captured | Promoted Bodies | Missing Keys | Naive `.borrow()` Stolen Panics | `hir_body_owners()` Missing Keys |
| :--- | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| Torture crate (`--emit=metadata`, ed2021) | `101` | `96` | `5` | `2` | `0` | `32` | `9` (`4` `SyntheticCoroutineBody` + `5` `Ctor`) |
| Torture crate (`--emit=link -C opt-level=1`) | `101` | `96` | `5` | `2` | `0` | — | — |
| Torture crate (`-C overflow-checks=off` / `on`) | `101` | `96` | `5` | `2` | `0` | — | — |
| Torture crate (`--emit=link --edition=2024`) | `101` | `96` | `5` | `2` | `0` | — | — |
| `zerocopy 0.8.66` (`dev` in `bwrap`) | `9,373` | `9,351` | `22` | `3` | `0` | `114` | `22` (`18` `Ctor(Struct, Fn)` + `4` `Ctor(Variant, Fn)`) |
| `zerocopy 0.8.66` (`--release` in `bwrap`) | `9,373` | `9,351` | `22` | `3` | `0` | — | — |

Exact `tcx.def_kind` distribution measured across all `9,373` local `mir_keys` of `zerocopy 0.8.66` (`dev` and `--release` identical, `bwrap` wall time `5.04 s` dev / `5.11 s` release):
- `AssocFn`: `4,406`
- `AnonConst`: `4,111`
- `Const`: `487`
- `Fn`: `162`
- `AssocConst`: `143`
- `Closure`: `42`
- `Ctor(Struct, Fn)`: `18`
- `Ctor(Variant, Fn)`: `4`

On the torture crate (`101` keys), `tcx.sess.overflow_checks()` tracked profile/flag selection (`true` on default `metadata`, `-C overflow-checks=on`, and `ed2024`; `false` on `-C opt-level=1` and `-C overflow-checks=off`) and `cleanup_blocks` ranged from `83` to `88`. On `zerocopy 0.8.66`, `overflow_checks` and `ub_checks` were `true` under `dev` and `false` under `--release`.

### 2. `RemovePlaceMention` (`3-1-002`) vs. `mir_drops_elaborated_and_const_checked` Timing

Basis: `execution` (`support/probe_rustc_mir_keys_and_cargo_wrapper.py`).

Inspecting `-Zdump-mir=pm_field` on `pub fn pm_field(x: &(u8, u8)) { let _ = x.0; match *x { _ => {} } }` under `rustc 1.102.0-nightly` establishes exactly where `PlaceMention` statements disappear inside the MIR pipeline:

| MIR Pass Dump File | `PlaceMention(` Count in `pm_field` |
| :--- | ---: |
| `1-1-000.built.after.mir` | `2` |
| `2-2-000.analysis-post-cleanup.after.mir` | `2` |
| `3-1-000.runtime.after.mir` | `2` |
| `3-1-002.RemovePlaceMention.before.mir` | `2` |
| `3-1-002.RemovePlaceMention.after.mir` | `0` |
| `3-2-000.runtime-post-cleanup.after.mir` | `0` |

Because `mir_drops_elaborated_and_const_checked` returns `Runtime(PostCleanup)` MIR after `3-1-002.RemovePlaceMention`, an `override_queries` hook on `mir_drops_elaborated_and_const_checked` observes:
- **Default `--emit=metadata` and `--emit=link`:** `phase = Runtime(PostCleanup)`, `is_cleanup` basic blocks retained (`2` across the `5`-function probe crate), **`0` `PlaceMention` statements**.
- **With `-Zmir-preserve-ub`:** `phase = Runtime(PostCleanup)`, `2` `is_cleanup` blocks, **`4` `PlaceMention` statements** retained across the same fixture.

If an unprivileged wrapper blocks `-Z*` flags on the CLI (such as `-Zmir-preserve-ub`), preserving `PlaceMention` statements at `mir_drops_elaborated_and_const_checked` requires setting `opts.unstable_opts.mir_preserve_ub = true` inside `Callbacks::config` rather than passing CLI flags.

### 3. Cargo Config, Flag Injection, and Environment Scrubbing Precedence

Basis: `execution` (`support/probe_rustc_mir_keys_and_cargo_wrapper.py`).

| Vector / Mechanism | Observed Cargo / `rustc` Behavior (`nightly Cargo 1.102`) | Verified Containment / Failure Behavior |
| :--- | :--- | :--- |
| **`profile-rustflags` (`Cargo.toml`)** | Standard `[profile.dev] rustflags`, dotted `profile.dev.rustflags`, `[profile.dev.package.<name>]`, and single-quoted string variants inject `-L crate=` and `-Zcodegen-backend=` past clean CWD, `RUSTC_WORKSPACE_WRAPPER=""`, and `CARGO_ENCODED_RUSTFLAGS=""`. `[profile.dev.package."*"]` without dependencies does not inject flags into the root crate (`cargo rc=0`). | Enforcing a positive argv allowlist in `RUSTC_WRAPPER` rejects `-L crate=` and `-Zcodegen-backend=` (`cargo rc=101`, `1` deny per variant). |
| **Explicit `cargo --config <file>`** | Passing `--config <file>` overrides `CARGO_TARGET_<HOST>_LINKER` (`unwrapped_explicit_config_linker_beats_env = true`, running custom `[target.<host>].linker` even when env var is exported) and applies `[env] force = true` (`10` `LD_PRELOAD` ctor executions in Cargo children). | Checking exact `-C linker=<pinned>` equality plus `Command::env_clear()` in a statically linked (`+crt-static`, no `PT_INTERP`) `RUSTC_WRAPPER` blocks custom linkers (`rc=101`) and yields `0` preload executions. |
| **Synthesized `[source.vendored-sources]` directory quoting** | Unescaped path interpolation lets legal Linux directory paths containing `"` and `\n` break out of the TOML string and inject `[env] LD_PRELOAD = { value = ..., force = true }`. | A 3-stage pipeline — character gate rejecting `"`, `\`, NUL, `<0x20`, `0x7f`; TOML basic-string escaping; strict `tomllib` re-parse asserting exact `{source: {crates-io, vendored-sources}}` schema — catches unescaped injection (`tomllib` decode error) before Cargo runs, blocks hostile paths, and round-trips `'#[]={}`, `U+2028`, BOM (`U+FEFF`), and `U+202E`. |
| **`Command::env_clear()` vs. `cargo:rustc-env`** | Clearing parent environment variables in `RUSTC_WRAPPER` (forwarding only `CARGO_PKG_*`, `CARGO_CRATE_NAME`, `CARGO_MANIFEST_DIR`, `CARGO_MANIFEST_PATH`, `OUT_DIR`, `CARGO_PRIMARY_PACKAGE`, `CARGO_BIN_NAME`) strips Cargo-delivered `cargo:rustc-env=MODE=checked`. | `env!("MODE")` fails compilation (`rc=101`). Binding `let m: Option<&str> = option_env!("MODE");` before branching silently flips `idx`'s `Runtime(PostCleanup)` `basic_blocks` Debug hash (`60555acec706677e` un-scrubbed vs. `131d4f6ba7f6d543` with `env_clear()`, `rc=0`) while non-env function `plain` stays identical. *(Control note: writing `if option_env!("MODE").is_some()` inline yielded identical `PostCleanup` `basic_blocks` Debug strings `d88a7122bd9f94a5` on both settings.)* |
| **`cargo metadata` without feature forwarding** | `cargo metadata --locked --offline --format-version 1` without `--features` / `--all-features` / `--no-default-features` omits optional proc-macro dependency `pm = ["dep:pmx"]` (`enumerated_build = []`). | Subsequent `cargo check --features pm` invokes `pmx`, and a wrapper allowlist built from un-parameterized metadata fails closed (`rc=101`). Forwarding `--features pm` enumerates `["pmx"]` and succeeds (`rc=0`). |
| **Build-script directives (`build.rs`)** | Even when `.cargo/config.toml` and `RUSTFLAGS` are neutralized, dependencies execute `cargo:rustc-link-search=...`, `cargo:rustc-flags=...`, `cargo:rustc-link-arg=...`, and `cargo:rustc-link-lib=...`, translating directly into `rustc` CLI flags (and `$OUT_DIR` symlinks can target external directories). | Canonicalizing paths in `-L dependency=<target_dir>` / `-L native=<target_dir|sysroot_lib>`, rejecting `-L crate=`, `-L` bare/all, `-C link-arg`, and `-l ...` on `--emit=link` rejects all `6` hostile directives (`cargo rc=101`) while permitting benign `native=$OUT_DIR` + `rustc-cfg` (`rc=0`, `0` denies). |

### 4. Real `zerocopy 0.8.66 + zerocopy-derive` Cargo `argv` Profile

Basis: `execution` (`support/probe_rustc_mir_keys_and_cargo_wrapper.py`).

Checking a downstream crate (`zc_user`) depending on `zerocopy = { version = "=0.8.66", features = ["derive"] }` through the strict positive `RUSTC_WRAPPER` allowlist succeeds with `0` denies under both `cargo 1.102.0-nightly` (`15/15` invocations allowed, `rc=0`) and `cargo 1.100.0` (`17/17` invocations allowed, `rc=0`), exercising four behaviors that overly rigid allowlists reject:

1. **Host library dependencies carry `--emit=...,link`:** Proc-macro dependencies (`unicode-ident`, `proc-macro2`, `quote`, `syn`) omit `--target` and emit `link` artifacts for the host proc-macro `.so` (`zerocopy-derive`).
2. **Nightly Cargo `-Z embed-metadata=no` on host link units:** `cargo 1.102.0-nightly` passes `-Z embed-metadata=no` on host link units (`true` on `nightly`, `false` on `cargo 1.100.0`).
3. **`-C linker=` propagates to `--target` units when `CARGO_TARGET_<HOST>_LINKER` is set:** Cargo forwards `-C linker=<cc>` onto host-targeted `--target x86_64-unknown-linux-gnu` compilations alongside host builds.
4. **Joined `--flag=value` forms on build-script `rustc` probes:** `proc-macro2 1.0.107`'s build script invokes `rustc` using joined `--crate-name=proc_macro2`, `--crate-type=`, `--cap-lints=`, and `--cfg=` tokens rather than space-separated pairs.

## Boundaries

- **Linux `x86_64` toolchain scope (`known not to apply` untested OS loaders):** Shim compilation (`-C target-feature=+crt-static` glibc) and `bwrap` isolation were measured on `x86_64-unknown-linux-gnu`; non-Linux dynamic loaders (`DYLD_INSERT_LIBRARIES`, Windows DLL search paths) and `musl` targets were **not examined**.
- **Compiler flag/constant folding scope on `option_env!` (`not examined` across all AST shapes):** While binding `option_env!("MODE")` to a `let` local visibly diverged `Runtime(PostCleanup)` `basic_blocks` Debug digests (`60555acec706677e` vs. `131d4f6ba7f6d543`), calling `if option_env!("MODE").is_some()` inline yielded identical `PostCleanup` `basic_blocks` Debug digests (`d88a7122bd9f94a5`) on this tiny fixture. Downstream proof-checking consequences of stripped `cargo:rustc-env` values were **not examined**.
- **Miri UB divergence on `PlaceMention` (`unknown` for tested snippet):** The measurements establish MIR pass pipeline behavior (`RemovePlaceMention` stripping before `mir_drops_elaborated_and_const_checked` returns), not an end-to-end unsoundness reproducer; actual undefined-behavior misclassification depends on whether the verification semantics relies on `PlaceMention` statements rather than explicit `Deref` projections or reads.
- **`zerocopy 0.8.66` feature-enum masking (`not examined` for full feature matrix):** `zerocopy 0.8.66` was exercised with `features = ["derive"]` on `cargo check -p zerocopy` and downstream `zc_user`. Its full Cargo feature matrix (`simd`, `alloc`, `std`) was **not examined** in this run; only the MIR capture completeness (`9,373/9,373`) of `zerocopy` itself was verified, not downstream proof generation over its MIR.

## Evidence

- Standalone parameterized reproduction script: [`support/probe_rustc_mir_keys_and_cargo_wrapper.py`](support/probe_rustc_mir_keys_and_cargo_wrapper.py) (`python3 -B`, zero persistent state outside `tempfile.TemporaryDirectory`, auto-discovers `RUSTUP_HOME` / `CARGO_HOME` registry cache and `bwrap` or accepts explicit CLI flags).
- Verified crates.io VCS identities recorded in-tree from `.cargo_vcs_info.json` inside vendored tarballs (`2026-12-11`):
  - `google/zerocopy` (`zerocopy 0.8.66`, `zerocopy-derive 0.8.66`): `6ad9091bae1e9e2d7007c3c77ee85a3386e688e2`
  - `proc-macro2 1.0.107`: `ed8a5497669cd63db33bf24646f261b012bbbc4a`
  - `quote 1.0.47`: `723dcb47d3f0ddc896e17287c8a8d3f2ea2317d5`
  - `syn 2.0.119`: `3295f9e9841785ac88a5e558c884854d5fb7d67f`
  - `unicode-ident 1.0.27`: `c1ac3afb721f3cea6527bc2255340a04d0de3ca0`
- Related corpus reports (checked for deduplication `2026-12-11`):
  - `rustc-mir-steal-lifetimes-and-dual-profile-capture`
  - `rustc-mir-preserve-ub-place-mention-and-postcleanup-seam-soundness`
  - `rustc-unpretty-expanded-fileloader-and-wasm-proc-macro-limits`
  - `cargo-env-force-warm-target-bypass-and-rustc-sourcemap-binding`
  - `cargo-wrapper-precedence-rustc-private-and-patch-isolation`

## Revalidation

Re-run whenever upgrading the pinned nightly `rustc` / stable `cargo` toolchains, `rustc_private` MIR query/pass ordering, or target `zerocopy` versions:

```bash
python3 -B reports/rustc-private-mir-keys-placemention-and-cargo-wrapper-realities/support/probe_rustc_mir_keys_and_cargo_wrapper.py \
  --nightly-toolchain ~/.rustup/toolchains/nightly-2026-11-25-x86_64-unknown-linux-gnu \
  --stable-toolchain ~/.rustup/toolchains/1.100.0-x86_64-unknown-linux-gnu \
  --json-out /tmp/rustc_cargo_reval.json
```

Pass `--no-zerocopy` if running in an environment without cached crates.io `.crate` archives. Confirm `missing_mir_keys == 0`, `pm_field_dump` vs `driver_captures.preserve_ub_meta`, `env_clear_rustc_env.digests_differ == true`, `metadata_feature_forwarding.forwarded_features.cargo_check_rc == 0`, all hostile `build_script_directives` fail (`cargo_rc == 101`) while `benign_out_dir_and_cfg` passes (`0`), and `zerocopy_capture.runs.{dev,release}` report `9,373` `mir_keys` with `0` denies.
