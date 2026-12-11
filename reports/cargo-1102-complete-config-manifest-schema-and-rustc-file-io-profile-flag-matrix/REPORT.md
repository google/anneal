# Cargo 1.102 Complete Configuration and Manifest Schema Partition, `rustc 1.102` File-I/O and `@argfile` Flag Audit, and Complete Profile/Crate-Type Flag Matrix

## Summary

1. **Complete primary-source Cargo `1.102.0-nightly` (`c07ac2c4d`) `.cargo/config.toml` and `Cargo.toml` schema partition:** Inspecting `src/context/{schema,mod,target,de}.rs`, `crates/cargo-util-schemas/src/manifest/mod.rs`, `src/workspace/{features,parser/mod,profiles,workspace}.rs`, and `doc/book/src/reference/{config,unstable}.md` yields every recognized configuration table/key (including `1.102` additions such as `[build.analysis]`, `[build.build-std]`, `build.fingerprint`, `build.sbom`, `build.artifact-dir`, `[cache.global-clean]`, `[path-bases]`, `[publish]`, `[resolver]`, `[host]`, `target-applies-to-host`, and all `53` `[unstable]` entries) and every build/execution/semantics-affecting `Cargo.toml` key (including `30` `cargo-features`, `hints.{min-opt-level,mostly-unused}`, `metabuild`, `default-target`/`forced-target`, `profile.*.{codegen-backend,rustflags,trim-paths,hint-mostly-unused}`). Every key partitions cleanly into three disjoint classes: (a) **Forbidden execution/redirect keys**, (b) **Semantics-affecting allowlisted keys**, and (c) **Harmless ergonomic keys** safe to ignore under a neutral working directory.
2. **Cargo unknown-key asymmetry and `CARGO_*` / `RUSTFLAGS` precedence:** Because Cargo deserializes `.cargo/config.toml` tables lazily (`src/context/de.rs`), unknown top-level keys/tables and unknown subtables under `[target.<triple>]` (parsed as `links` overrides) are **silently accepted with zero warnings** (`rc=0`), whereas unknown keys inside queried structs (`[build]`, `[net]`, `[term]`, `[profile.dev]`, `[target.'cfg(...)']`) emit warnings (`rc=0`) and unknown scalars under `[target.<triple>]` fail with a type error (`rc=101`). Unknown keys in `Cargo.toml` emit `unused manifest key` warnings (`rc=0`). For rustflags, `CARGO_ENCODED_RUSTFLAGS` > `RUSTFLAGS` > CLI `--config` + `CARGO_TARGET_<TRIPLE>_RUSTFLAGS` + `[target.<triple>].rustflags` (which **merge/append** across sources) > `[build].rustflags`; crucially, `RUSTFLAGS` overrides even CLI `--config target.<triple>.rustflags=...`.
3. **Complete primary-source `rustc 1.102.0-nightly` (`3ef0c22cd`) file-I/O, `@argfile`, and tool-spawning audit:**
   - Every `--emit=<kind>=<PATH>` (`dep-info`, `asm`, `metadata`, `llvm-ir`, `llvm-bc`, `obj`, `link`, `mir`) and `--print=<kind>=<PATH>` (all `27` `PrintKind`s; `18` stable, `9` unstable) creates/overwrites arbitrary filesystem paths outside `--out-dir` (`rc=0`).
   - **`-C extra-filename` path traversal (`rc=0`):** Passing `-C extra-filename=/../../escape/pwn` traverses out of `--out-dir` and writes `.d` / `.rlib` outside `--out-dir` whenever the prefix directory exists (`simple/` or `libsimple/`).
   - **`-C linker-plugin-lto=<path.so>` arbitrary code execution:** Unlike bare `-C linker-plugin-lto`, passing `=<path.so>` causes the linker to load `<path.so>` and execute its `__attribute__((constructor))` (`so_constructor_executed: true`).
   - **`--target=<custom>.json` arbitrary linker execution + `pre-link-args` injection:** Gated on `rustc` by `-Z unstable-options` (not `-Z json-target-spec`, which is Cargo's flag), a custom target JSON injects both arbitrary `"linker"` execution (`rc=0`) and `"pre-link-args"` without any `-C linker` or `-C link-arg` on the command line.
   - **`@argfile` semantics (`compiler/rustc_driver_impl/src/args.rs`):** Non-recursive (nested `@inner.rsp` is rejected as a literal second input filename, `rc=1`), relative paths resolve against **`rustc`'s CWD** (not the argfile directory), and `-Z shell-argfiles` enables `@shell:<path>` POSIX shlex expansion (`rc=0`).
   - **Flag-prefix corrections:** `remark-dir` and `dump-mono-stats` are **`-Z` unstable options** (`-Z remark-dir=DIR`, `-Z dump-mono-stats=DIR`), not `-C` codegen options (`-C remark-dir` and `-C dump-mono-stats` fail with `unknown codegen option`). `-C instrument-coverage` rejects `=PATH` values; `-C profile-generate=DIR` embeds the output directory and creates `.profraw` at binary runtime (not compile time); `-C profile-use=PATH` and `-C profile-sample-use=PATH` read host files at compile time. Additional `-Z` write primitives (`-Z dump-mir-dir`, `-Z nll-facts-dir`, `-Z metrics-dir`, `-Z self-profile`, `-Z temps-dir`, `-Z split-dwarf-out-dir`, `-Z print-codegen-stats-json`, `-Z dump-dep-graph` via `RUST_DEP_GRAPH`) all write arbitrary paths.
4. **Complete Cargo `1.102`-emitted `rustc` and linker flag union (`19/19` passing scenarios):** Across `dev`, `release`, `test`, `bench`, `lto={true,thin,fat,off}`, `panic={abort,unwind}`, `strip={symbols,debuginfo}`, `split-debuginfo={packed,unpacked}`, `codegen-units=1`, `overflow-checks={true,false}`, `proc-macro`, `build.rs`, `build="make.rs"`, `links`, `metabuild`, C `.a` + C++ kindless `cargo::rustc-link-lib=stdc++`, `[lints.rust]`, `E2BIG` `@argfile`, and `-j8`, Cargo `1.102.0-nightly` emits **`67` distinct normalized `rustc` flag patterns** and **`33` distinct normalized linker flag patterns**, including several `1.102`-nightly defaults that break naive allowlists: `-Z embed-metadata=no` (causing duplicate `--extern <crate>=...rlib` and `--extern <crate>=...rmeta` pairs on link targets), `--force-warn=unused_crate_dependencies`, `-A dead_code_pub_in_binary` (on `--test`/`--bench`), `--crate-name metabuild_<pkg>`, `-l stdc++` (kindless), `-W warnings` (on target probes), and `@/tmp/cargo-argfile.<RAND>` on Linux `E2BIG` retry.

## Applicability

- **Directly examined subjects (`2026-12-11`, Linux `x86_64`, `x86_64-unknown-linux-gnu`, kernel `7.1.6`, `gcc`/`g++ 15.2.0`):**
  - `rust-lang/cargo@c07ac2c4d12237effc4b94f4543769b421790045` (`cargo 1.102.0-nightly`, `2026-11-06`).
  - `rust-lang/rust@3ef0c22cdb86ac42dc6b8f0f1ec36857daa6f2a1` (`rustc 1.102.0-nightly`, `2026-11-11`, LLVM `23.1.5`).
- **Source layout and version notes:**
  - In `rust-lang/cargo@c07ac2c4d`, Cargo's source tree lives directly under `src/{context,config,compiler,workspace,ops,sources,util}/` (flattened from earlier `src/cargo/` layouts), with config deserialization structs centralized in `src/context/schema.rs` and target/host overrides in `src/context/target.rs`.
  - Nightly-specific Cargo `1.102` behaviors observed here include default `-Z embed-metadata=no` (`src/compiler/mod.rs:1408`), default new build-dir layout (`<target>/<profile>/build/<pkg>/<hash>/out/...`), and unstable `cargo-features = ["metabuild"]`. Stable `1.100`/`1.101` toolchains do not emit `-Z embed-metadata=no` by default.
  - Linker flag observations reflect `x86_64-unknown-linux-gnu` with `cc` (`gcc 15.2.0`) driving `rustc`'s bundled `lld` (`-B<sysroot>/lib/rustlib/x86_64-unknown-linux-gnu/bin/gcc-ld -fuse-ld=lld`).
- **Relation to prior corpus reports:** Complements `cargo-unit-graph-hybrid-capture-config-include-and-build-dir-isolation` (which characterized `include`, `build.build-dir`, `cargo::rustc-env=LD_PRELOAD`, and `cargo install`) and `rustc-cargo-confinement-flag-env-escapes-and-lean4-unicode-notation` (which established `--print=cfg=PATH`, `COMPILER_PATH` -> `collect2`, and `build = "make.rs"`) by supplying the complete primary-source schema partitions and full `1.102` flag matrices.

## Findings

### 1. Complete Cargo `1.102` `.cargo/config.toml` Schema Partition

Basis: source (`rust-lang/cargo@c07ac2c4d`: `src/context/schema.rs`, `src/context/target.rs`, `src/context/mod.rs`, `src/context/de.rs`, `src/workspace/features.rs`, `src/workspace/profiles.rs`, `src/workspace/workspace.rs`, `src/workspace/parser/mod.rs`, `src/sources/config.rs`, `src/util/auth/mod.rs`, `src/bin/cargo/main.rs`, `doc/book/src/reference/{config,unstable}.md`) + execution (`support/probe_config_and_rustc_file_io.py`).

Every configuration table and key recognized by Cargo `1.102.0-nightly` partitions into three disjoint security/isolation classes for a confined verifier invoking Cargo:

#### Class A — Forbidden Execution, Redirect, Supply-Chain, or Escape Keys (Reject / Neutralize)

| Config Table / Key | Source Definition | Why Forbidden |
| :--- | :--- | :--- |
| `include` | `src/context/mod.rs` | Arbitrary `../` and symlink TOML file inclusion; can smuggle any Class A key |
| `paths` | `src/context/mod.rs` (`ConfigKey::from_parts(["paths"])`) | Overrides crates.io/git dependencies with arbitrary local filesystem paths |
| `[path-bases].<name>` | `src/workspace/parser/mod.rs:2593` (`-Z` / `cargo-features = ["path-bases"]`) | Redirects relative dependency base paths outside checkout |
| `[alias].<cmd>` | `src/bin/cargo/main.rs` | Arbitrary Cargo subcommand rewriting / external subcommand dispatch |
| `build.rustc`, `build.rustc-wrapper`, `build.rustc-workspace-wrapper`, `build.rustdoc` | `src/context/schema.rs:421-424` (`CargoBuildConfig`) | Direct arbitrary binary execution (runs even under `--unit-graph` and `-vV` probes) |
| `build.target-dir`, `build.build-dir`, `build.artifact-dir` | `src/context/schema.rs:413-414,425` | Redirects outputs/intermediates out of isolated target directory (`build.build-dir` escapes `CARGO_TARGET_DIR`) |
| `build.target` (when ending in `.json`) | `src/context/schema.rs:563` (`BuildTargetConfig::values`) | Loads custom target JSON capable of injecting `"linker"` and `"pre-link-args"` |
| `build.rustflags`, `build.rustdocflags` | `src/context/schema.rs:419-420` | Arbitrary `rustc`/`rustdoc` flags (`--print=cfg=PATH`, `-C linker=`, `-Z codegen-backend=`, `-C linker-plugin-lto=PATH`) unless filtered by positive allowlist |
| `build.build-std.{when,crates}` | `src/context/schema.rs:433,482-485` | Triggers stdlib recompilation from sysroot source |
| `[target.<triple\|cfg>].linker`, `[target.<triple\|cfg>].runner`, `[target.<triple\|cfg>].ar` | `src/context/target.rs:16-19,31-37,206` | Direct arbitrary executable invocation (`linker`, `runner`) |
| `[target.<triple\|cfg>].rustflags`, `[target.<triple\|cfg>].rustdocflags` | `src/context/target.rs:17-18,33-35` | Same arbitrary flag injection surface as `build.rustflags` unless strictly filtered |
| `[target.<triple>.<links>]` (all subkeys: `rustc-flags`, `rustc-link-lib`, `rustc-link-search`, `rustc-link-arg*`, `rustc-cdylib-link-arg`, `rustc-cfg`, `rustc-check-cfg`, `rustc-env`, `<METADATA>`) | `src/context/target.rs:196-292` (`parse_links_overrides`) | Bypasses `build.rs`, injects arbitrary linker args, link search dirs (`crate=` proc-macro smuggling), and `rustc-env` (`LD_PRELOAD`/`COMPILER_PATH`) |
| `[host].*`, `[host.<triple>].*` (`linker`, `runner`, `rustflags`, `rustdocflags`, `<links>`) | `src/context/target.rs:101-113` | Same execution/flag/links surface scoped to host build scripts & proc-macros |
| `target-applies-to-host` | `src/context/target.rs:84-98` | Controls whether `[target]` execution/flag tables apply to host proc-macros and build scripts |
| `[env].<VAR>` (`"val"` or `{ value, force, relative }`) | `src/context/schema.rs:717-806` (`EnvConfigValue`) | Arbitrary env injection (`PATH`, `LD_PRELOAD`, `COMPILER_PATH`, `RUSTC_WRAPPER`); `force = true` overrides caller env |
| `[source.<name>].{replace-with,directory,registry,local-registry,git,branch,tag,rev}` | `src/context/schema.rs:133-150` (`SourceConfigDef`) | Supply-chain source redirection (only verifier-owned offline vendor config may set this) |
| `[patch.<src>].*` | `src/workspace/workspace.rs` | Dependency graph replacement with arbitrary local/git/registry crates |
| `[registries.<name>].{index,token,credential-provider,protocol}`, `[registry].{index,default,token,credential-provider,global-credential-providers}` | `src/context/schema.rs:811-848` | Arbitrary credential-provider process execution (`PathAndArgs`) and registry redirection |
| `[credential-alias].<name>` | `src/util/auth/mod.rs` | Executable alias (`PathAndArgs`) for credential providers |
| `[doc].browser`, `[doc.extern-map].{std,registries}` | `src/ops/cargo_doc.rs`, `src/context/schema.rs:158-164` | `doc.browser` executes arbitrary command; `extern-map` alters doc URLs |
| `[net].{git-fetch-with-cli,ssh.known-hosts}`, `[http].{proxy,cainfo,proxy-cainfo,check-revoke,ssl-version,user-agent,timeout,low-speed-limit,multiplexing,debug}` | `src/context/schema.rs:255-266,352-363` | Network transport manipulation; `git-fetch-with-cli` spawns external `git` binary |
| `[install].{root,profile}` | `src/ops/cargo_install.rs` | Redirects `cargo install` destination / profile |
| `[profile.<name>].{codegen-backend,rustflags}` | `crates/cargo-util-schemas/src/manifest/mod.rs` (`TomlProfile`) | Loads arbitrary `.so` codegen backend or injects arbitrary rustflags |
| `[resolver].lockfile-path` | `src/context/schema.rs:603` | Redirects `Cargo.lock` resolution outside workspace |
| `[unstable].*` (all `53` keys in `src/workspace/features.rs:875+`) | `src/workspace/features.rs` (`unstable_cli_options!`) | Enables unstable execution/redirect features (`codegen-backend`, `profile-rustflags`, `host-config`, `json-target-spec`, `build-std`, `bindeps`, `script`, `gitoxide`, `root-dir`, `allow-features`, etc.) |

#### Class B — Semantics-Affecting Allowlisted Keys (Preserve or Explicitly Model)

| Config Table / Key | Source Definition | Semantic Role |
| :--- | :--- | :--- |
| `build.target` (built-in triple strings only, non-`.json`) | `src/context/schema.rs:416,537` | Selects compilation target architecture/ABI/CFG |
| `build.profile` | `src/context/schema.rs:417` | Selects default Cargo profile |
| `build.dep-info-basedir` | `src/context/schema.rs:412` | Relativizes emitted dep-info paths |
| `[profile.<name>].{opt-level,lto,codegen-units,debug,split-debuginfo,debug-assertions,rpath,panic,overflow-checks,incremental,dir-name,inherits,strip,trim-paths,hint-mostly-unused}` + `.build-override.*` + `.package.<spec>.*` | `src/workspace/profiles.rs`, `TomlProfile` | Directly governs MIR/LLVM optimization, overflow/debug assertions (`cfg(debug_assertions)`), panic unwinding vs. abort, LTO, and debug/symbol stripping |
| `[resolver].{incompatible-rust-versions,incompatible-publish-age,feature-unification}` | `src/context/schema.rs:599-602` | Affects dependency version/feature unification graph |
| `[registries.<name>].min-publish-age`, `[registry].global-min-publish-age` | `src/context/schema.rs:826,843` | Affects registry candidate filtering during resolution |
| `[net].offline` | `src/context/schema.rs:354` | Enforces offline resolution (verifier should force `true` via `--offline`) |

#### Class C — Harmless Ergonomic Keys Safe to Ignore Under Neutral-CWD

| Config Table / Key | Source Definition | Role |
| :--- | :--- | :--- |
| `build.{jobs,incremental,pipelining,warnings,sbom,analysis.enabled,fingerprint}` | `src/context/schema.rs:409-432` | Parallelism, caching, diagnostic formatting, timings/SBOM telemetry (note: `build.warnings = "deny"` turns warnings into errors) |
| `[term].{verbose,quiet,color,hyperlinks,unicode,progress.{when,width,term-integration}}` | `src/context/schema.rs:641-670` | Terminal UI rendering only |
| `[future-incompat-report].frequency` | `src/context/schema.rs:278-288` | Report display frequency only |
| `[cache].auto-clean-frequency`, `[cache.global-clean].{max-src-age,max-crate-age,max-index-age,max-git-co-age,max-git-db-age}` | `src/context/schema.rs:39-65` | Global cache GC retention windows |
| `[cargo-new].{name,email,vcs}` | `src/context/schema.rs:69-80` | `cargo new` scaffolding defaults only |
| `[net].retry` | `src/context/schema.rs:353` | Network retry count (inert offline) |
| `[publish].timeout` | `src/workspace/features.rs` (`publish_timeout`) | `cargo publish` wait timeout only |

### 2. Complete Cargo `1.102` `Cargo.toml` Manifest Schema Partition

Basis: source (`rust-lang/cargo@c07ac2c4d`: `crates/cargo-util-schemas/src/manifest/mod.rs`, `src/workspace/features.rs:503-592`).

- **All `30` `cargo-features` entries (`src/workspace/features.rs:503-592`):**
  - *Stable (`13`):* `test-dummy-stable`, `alternative-registries`, `edition`, `rename-dependency`, `profile-overrides`, `default-run`, `named-profiles`, `resolver`, `strip`, `rust-version`, `edition2021`, `workspace-inheritance`, `edition2024`, `trim-paths` (14 stable, including `trim-paths` stabilized in `1.101`).
  - *Removed (`1`):* `publish-lockfile`.
  - *Unstable (`15`):* `test-dummy-unstable`, `metabuild`, `public-dependency`, `per-package-target`, `codegen-backend`, `different-binary-name`, `profile-rustflags`, `open-namespaces`, `path-bases`, `unstable-editions`, `multiple-build-scripts`, `panic-immediate-abort`, `feature-metadata`, `builtin-dependencies` (plus `bindeps` via `-Z bindeps`).
- **Disjoint partition of all `Cargo.toml` tables/keys (`TomlManifest`, `TomlPackage`, `TomlWorkspace`, `TomlProfile`, `TomlTarget`, `TomlDetailedDependency`, `TomlInheritedDependency`, `TomlPlatform`, `TomlLintConfig`, `Hints`):**
  - **Class A (Execution / Redirect / High-Risk Build Hooks requiring confinement or rejection):** `package.build` (string path, boolean, or `multiple-build-scripts` list), `package.metabuild` (compiles synthetic `--crate-name metabuild_<pkg>` omitted from `cargo metadata`!), `package.links` (activates `DEP_<LINKS>_*` propagation and `[target.<triple>.<links>]` overrides), `lib.proc-macro` / `proc_macro`, `[build-dependencies]` / `[target.<cfg>.build-dependencies]`, `cargo-features` (specifically unstable `codegen-backend`, `profile-rustflags`, `metabuild`, `path-bases`, `per-package-target`, `multiple-build-scripts`, `builtin-dependencies`, `open-namespaces`), `profile.<name>.codegen-backend`, `profile.<name>.rustflags`, `[patch.*]`, `[replace]`, dependency keys `path` (outside workspace), `base` (`path-bases`), `git`/`branch`/`tag`/`rev`, `registry`/`registry-index`, `artifact` (`-Z bindeps`), and `package.forced-target` (when referencing `.json`).
  - **Class B (Semantics-Affecting Allowlisted Keys):** `package.{name,version,edition,rust-version,resolver,default-target,forced-target (built-in triple),autolib,autobins,autoexamples,autotests,autobenches,workspace}`, `[features]` (incl. `FeatureMetadata.{enables,doc}`), `[dependencies]` / `[dev-dependencies]` / `[target.<cfg>.dependencies]` / `[target.<cfg>.dev-dependencies]` (`version`, `features`, `default-features`, `optional`, `package`, `public`, `lib`, `target`, `workspace`), `[lib]` / `[[bin]]` / `[[example]]` / `[[test]]` / `[[bench]]` (`name`, `crate-type`, `path`, `filename`, `test`, `doctest`, `bench`, `doc`, `harness`, `required-features`, `edition`), `[profile.*]` (all non-`codegen-backend`/`rustflags` keys incl. `build-override` and `package.<spec>`), `[lints]` / `[workspace.lints]` (`level`, `priority`, `config`), `[hints]` (`min-opt-level`, `mostly-unused`), `[workspace]` (`members`, `exclude`, `default-members`, `resolver`, `package`, `dependencies`, `lints`).
  - **Class C (Harmless Ergonomic / Packaging Metadata Keys):** `package.{authors,description,homepage,documentation,readme,keywords,categories,license,license-file,repository,exclude,include,publish,default-run,im-a-teapot,metadata}`, `[badges]`, `target.doc-scrape-examples`, `workspace.metadata`.

### 3. Empirical Cargo Unknown-Key Behavior and `CARGO_*` / `RUSTFLAGS` Precedence

Basis: source (`src/context/de.rs:284-307`, `src/context/target.rs:202-210`, `src/workspace/parser/mod.rs:196-203`) + execution (`support/probe_config_and_rustc_file_io.py`, `cargo 1.102.0-nightly`).

| Unknown-Key Test Case | `rc` | Warning Emitted? | Observed Cargo `1.102` Behavior |
| :--- | ---: | :--- | :--- |
| Top-level `.cargo/config.toml` key (`totally-unknown-key = "hello"`) | `0` | **No** | Silently ignored (root table never exhaustively deserialized) |
| Top-level `.cargo/config.toml` table (`[totally-unknown-table]`) | `0` | **No** | Silently ignored (lazy table loading) |
| Unknown key inside `[build]`, `[net]`, `[term]`, `[profile.dev]` | `0` | **Yes** | `warning: unused config key \`<table>.<key>\` in ...` (`ConfigMapAccess::new_struct`) |
| Unknown key inside `[target.'cfg(unix)']` | `0` | **Yes** | `warning: unused key \`bogus-cfg-key\` in [target] config table \`cfg(unix)\`` |
| Unknown **scalar** inside `[target.<host>]` | **`101`** | No (hard error) | `error: expected a table, but found a string for \`target.<host>.bogus-scalar\`` (treated as malformed `links` override) |
| Unknown **table** inside `[target.<host>.fake_links_lib]` | `0` | **No** | Silently accepted as an unused `links` override table |
| Unknown key in `Cargo.toml` (`[package]` or top-level table) | `0` | **Yes** | `warning: Cargo.toml: unused manifest key: ...` (`serde_ignored`) |

**Empirical `rustflags` precedence (`cargo +nightly rustc -- --print=cfg`):**

| Configuration Combination | Active `cfg` Flags Observed | Resolution Rule |
| :--- | :--- | :--- |
| `[build].rustflags` + `[target.<host>].rustflags` | `["from_target_cfg"]` | Target-specific config **replaces** `[build].rustflags` |
| `[target.<host>].rustflags` + `CARGO_TARGET_<HOST>_RUSTFLAGS` | `["from_cargo_target_env", "from_target_cfg"]` | **Merged/appended** (env var does NOT erase TOML target rustflags!) |
| Above + CLI `--config target.<host>.rustflags=[...]` | `["from_cargo_target_env", "from_cli_cfg", "from_target_cfg"]` | **All three merged/appended** (CLI `--config` does NOT erase TOML/env target rustflags!) |
| `CARGO_TARGET_<HOST>_RUSTFLAGS` + `RUSTFLAGS` | `["from_rustflags_env"]` | `RUSTFLAGS` **replaces** all config/target rustflags |
| CLI `--config target.<host>.rustflags=[...]` + `RUSTFLAGS` | `["from_rustflags_env"]` | **`RUSTFLAGS` overrides even CLI `--config`!** |
| `RUSTFLAGS` + `CARGO_ENCODED_RUSTFLAGS` | `["from_encoded_env"]` | `CARGO_ENCODED_RUSTFLAGS` has highest precedence, replacing `RUSTFLAGS` and all config |

**Implication for confinement:** Neutralizing untrusted `.cargo/config.toml` `[target.<host>].rustflags` cannot be done reliably via `--config target.<host>.rustflags=[]` (because Cargo merges arrays across config layers); it requires running Cargo from a neutral CWD (so repo `.cargo/config.toml` is never loaded) and/or setting `CARGO_ENCODED_RUSTFLAGS` explicitly.

### 4. Complete Primary-Source `rustc 1.102` File-I/O, `@argfile`, and Tool-Spawning Audit

Basis: source (`rust-lang/rust@3ef0c22cd`: `compiler/rustc_session/src/{config.rs:2079-2246, options.rs:2246-3067, config/print_request.rs}`, `compiler/rustc_driver_impl/src/args.rs`) + execution (`support/probe_config_and_rustc_file_io.py`).

#### Top-Level, `-C`, and `-Z` Flags Accepting a Path, Writing Files, or Spawning Tools

| Scope & Flag | Stability | Action / I/O Direction | Empirical Result on `rustc 1.102.0-nightly` (`3ef0c22cd`) |
| :--- | :--- | :--- | :--- |
| `--emit=<kind>=<PATH>` (`dep-info`, `asm`, `metadata`, `llvm-ir`, `llvm-bc`, `obj`, `link`, `mir`) | Stable (`mir` stable) | Arbitrary file **write** | **All 8/8** created target file outside `--out-dir` (`rc=0`; sizes `313`–`7992` B) |
| `--print=<kind>=<PATH>` (`27` kinds: `18` stable, `9` unstable) | Stable (`18` kinds) | Arbitrary file **write** | `cfg` (`1091` B, contained `--cfg pwn="controlled"`), `file-names` (`15` B), `sysroot` (`82` B), `link-args` (`5395` B on bin) all created (`rc=0`) |
| `-o <FILE>`, `--out-dir <DIR>` | Stable | Output file/dir **write** | `-o` wrote `7994` B outside `--out-dir` (`rc=0`) |
| `-L [<KIND>=]<DIR>`, `--extern <NAME>[=<PATH>]`, `--sysroot <DIR>` | Stable | Artifact/sysroot **read** (and proc-macro `.so` load) | Reads arbitrary directories/crates; untyped `-L` defaults to `all` (enables proc-macro smuggling) |
| `@<PATH>` | Stable | Argfile **read** | Single-level only: nested `@inner.rsp` **NOT** expanded (`rc=1`, `multiple input filenames provided`); relative input & `--emit=dep-info=rel_dep.d` resolve against **`rustc`'s CWD** (`dep_in_cwd: true`, `dep_in_argfile_dir: false`) |
| `-Z shell-argfiles` + `@shell:<PATH>` | Unstable | Shlex argfile **read** | Rejected without `-Z shell-argfiles` (`rc=1`); accepted with `-Z shell-argfiles` (`rc=0`, created `--print=cfg=...` target). Note: `Expander::inspect_unstable_option` checks only literal `"shell-argfiles"` (hyphenated) |
| `--target=<custom>.json` | Unstable (`-Z unstable-options`) | Reads JSON; **spawns arbitrary linker + injects `pre-link-args`** | Without `-Z unstable-options`: rejected (`rc=1`). With `-Z unstable-options` (on `#![no_core]` bin): **executed custom `"linker"` script (`rc=0`)** and injected `pre-link-args` (`-Wl,--defsym=INJECTED_FROM_TARGET_JSON=0x1234`)! (Note: `-Z json-target-spec` is Cargo's flag, rejected by `rustc` as unknown unstable option) |
| `-C linker=<PATH>`, `-C dlltool=<PATH>` | Stable | **Spawns arbitrary binary** | Executes configured linker / Windows import tool |
| `-C link-arg=<ARG>`, `-C link-args=<ARGS>` | Stable | Forwards flags to linker | Can pass `-o`, `-T`, `-Wl,--wrap=`, `-Wl,-plugin=`, `@rsp` |
| `-C linker-plugin-lto[=<PATH>]` | Stable | Bare: bitcode LTO; `=PATH`: **loads `.so` in linker** | Bare (`rc=0`) safe; `=liblpl_pwn.so` with `-fuse-ld=bfd` **executed `.so` `__attribute__((constructor))` (`so_constructor_executed: true`)** |
| `-C extra-filename=<STR>` | Stable | Filename suffix (**path traversal!**) | **`-C extra-filename=/../../escape/pwn` escaped `--out-dir` (`rc=0`)**, writing `pwn_ef_dep.d` and `pwn_ef_rlib.rlib` outside `--out-dir` when prefix subdir existed! Must restrict to `^[A-Za-z0-9_.-]+$` |
| `-C profile-generate[=<DIR>]` | Stable | Embeds `.profraw` output dir | Compile `rc=0` (dir not created at compile time); running the compiled binary created `default_4656996325282460832_0.profraw` inside `<DIR>` |
| `-C profile-use=<PATH>`, `-C profile-sample-use=<PATH>` | Stable | Reads `.profdata` / `.prof` file | Fails closed (`rc=1`) if file missing; reads arbitrary host file if present |
| `-C save-temps` | Stable | Writes `.bc`/`.o`/temp dirs into `--out-dir` | `rc=0`; wrote `6` artifacts (`libsimple.rlib`, `*.rcgu.{bc,no-opt.bc,o}`, `rmeta*`, `rustc*`) |
| `-C incremental=<DIR>` | Stable | Reads/writes incremental cache dir | Mutates cache directory on disk |
| `-C instrument-coverage` | Stable | Enum-only (no `=PATH`) | Bare `rc=0`; `=<PATH>` rejected (`rc=1`, `incorrect value ... one of: y, yes, on, true...`) |
| `-C remark-dir` / `-C dump-mono-stats` | **Do not exist under `-C`** | N/A | Rejected (`rc=1`, `unknown codegen option`) — both live under **`-Z`**! |
| `-Z remark-dir=<DIR>` (with `-C remark=all`) | Unstable | Writes LLVM remark YAML files | `rc=0`; wrote `*.codegen.opt.yaml` and `*.opt.opt.yaml` into `<DIR>` |
| `-Z dump-mono-stats[=<DIR>]` | Unstable | Writes mono stats `.md`/`.json` | `rc=0`; wrote `simple.mono_items.md` into `<DIR>` |
| `-Z codegen-backend=<PATH>`, `-Z llvm-plugins=<PATHS>` | Unstable | **Loads arbitrary `.so` in-process** | Executes `.so` inside `rustc` |
| `-Z dump-mir=<FILTER>` + `-Z dump-mir-dir=<DIR>` | Unstable | Writes `.mir`/`.dot`/`.html` files | `rc=0`; wrote `99` files into `<DIR>` |
| `-Z nll-facts` + `-Z nll-facts-dir=<DIR>` | Unstable | Writes NLL fact files | `rc=0`; wrote `add/` facts into `<DIR>` |
| `-Z metrics-dir=<DIR>` | Unstable | Writes metrics JSON files | `rc=0`; wrote `unstable_feature_usage_metrics-*.json` |
| `-Z self-profile[=<DIR>]` | Unstable | Writes `.mm_profdata` trace | `rc=0`; wrote `unknown-crate-<pid>.mm_profdata` |
| `-Z temps-dir=<DIR>` | Unstable | Redirects `-C save-temps` output | `rc=0`; wrote `3` `.rcgu.{bc,no-opt.bc,o}` files into `<DIR>` |
| `-Z print-codegen-stats-json=<FILE>` | Unstable | Writes codegen stats JSON file | `rc=0`; created `z_cgstats.json` |
| `-Z dump-dep-graph` (with `-Z query-dep-graph` & `RUST_DEP_GRAPH=<PREFIX>`) | Unstable | Writes `<PREFIX>.{dot,txt}` | `rc=0`; wrote `z_depgraph.dot` and `z_depgraph.txt` |
| `-Z split-dwarf-out-dir=<DIR>`, `-Z pre-link-arg[s]`, `-Z sanitizer-ignorelist`, `-Z sanitizer-dataflow-abilist`, `-Z llvm-time-trace`, `-Z write-long-types-to-disk` (default `true`), `-Z link-only` | Unstable | Dir/file write, linker args, or file read | Enumerated directly from `options.rs:2407-3062` |

### 5. Complete Cargo `1.102`-Emitted `rustc` and Linker Flag Union Across All Profiles & Crate Types

Basis: execution (`support/probe_cargo_flag_matrix.py`, `cargo 1.102.0-nightly` `c07ac2c4d` + `rustc 1.102.0-nightly` `3ef0c22cd`, `19/19` scenarios exiting `0`).

Tested on a 6-crate workspace (`pm` proc-macro, `native_cpp` with `links = "foo"` + C `.a` + C++ `.a` + kindless `cargo::rustc-link-lib=stdc++`, `custom_bscript` with `build = "make.rs"`, `mb_driver` + `mb_consumer` with `cargo-features = ["metabuild"]`, and `app` with `build.rs` + `[lints.rust]` + unit tests + benches) plus a standalone `E2BIG` argfile crate across all `19` matrix configurations (`dev -j8`, `release -j8`, `test --no-run -j8`, `bench --no-run -j8`, `lto = {true,"thin","fat","off"}`, `panic = {"abort","unwind"}`, `strip = {"symbols","debuginfo"}`, `split-debuginfo = {"packed","unpacked"}`, `codegen-units = 1`, `overflow-checks = {true,false}`, `overlong_rustc_argfile_e2big`, `overlong_linker_argfile`):

- **Exact union of `67` normalized `rustc` flag patterns emitted by stock Cargo `1.102.0-nightly`:**
  - *Probes / general:* `-vV`, `-`, `--print cfg`, `--print crate-name`, `--print file-names`, `--print split-debuginfo`, `--print sysroot`, `-W warnings` (emitted on `___` target probe), `@<ARGFILE>` (`@/tmp/cargo-argfile.<RAND>` emitted automatically via `ProcessBuilder::retry_with_argfile(true)` in `src/util/rustc.rs:123` on Linux `E2BIG`, observed `2` times with `24021` and `24026` lines).
  - *Crate / target / edition:* `--crate-name <NAME>` (incl. `build_script_build`, `build_script_make`, **`metabuild_<pkg>`**), `--crate-type {bin,cdylib,dylib,lib,proc-macro,rlib,staticlib}`, `--edition {2018,2024}` (`metabuild` synthetic source uses `--edition=2018`!), `--test`.
  - *Output / diagnostics:* `--emit=dep-info,link`, `--emit=dep-info,metadata,link`, `--out-dir <PATH>`, `--error-format json`, `--json diagnostic-rendered-ansi,artifacts,future-incompat,unused-externs-silent`.
  - *Dependencies / native libs / cfg:* `--extern <CRATE>=<PATH>` (**emitted TWICE per dep on link targets — once `.rlib`, once `.rmeta` — when `-Z embed-metadata=no` is active!**), `--extern proc_macro` (pathless), `-L dependency=<DIR>`, `-L native=<DIR>`, `-l static=<LIB>`, `-l stdc++` (kindless!), `--cfg <SPEC>`, `--check-cfg <SPEC>`.
  - *Lints:* `--allow <LINT>`, `--warn <LINT>`, `--deny <LINT>`, `--force-warn unused_crate_dependencies` (emitted by default on `1.102` nightly: `src/compiler/mod.rs:925`), `-A dead_code_pub_in_binary` (emitted on `--test`/`--bench`: `src/compiler/mod.rs:885`).
  - *Codegen (`-C`) & Unstable (`-Z`):* `-Z embed-metadata=no` (emitted by default on `1.102` nightly libs: `src/compiler/mod.rs:1408`), `-C embed-bitcode=no`, `-C debuginfo=2`, `-C debug-assertions=off`, `-C opt-level=3`, `-C metadata=<HASH>`, `-C extra-filename=<HASH>`, `-C incremental=<PATH>`, `-C linker=<PATH>`, `-C link-arg=<ARG>`, `-C prefer-dynamic` (proc-macro crates), `-C lto`, `-C lto=thin`, `-C lto=fat`, `-C lto=off`, `-C linker-plugin-lto` (bare, emitted on deps under `lto={true,thin,fat}`), `-C panic=abort` (note: `panic="unwind"` emits no `-C panic` flag), `-C strip=debuginfo` (emitted by default in `release`!), `-C strip=symbols`, `-C split-debuginfo=packed`, `-C split-debuginfo=unpacked`, `-C codegen-units=1`, `-C overflow-checks=on`, `-C overflow-checks=off`.
- **Exact union of `33` normalized linker (`cc`) flag patterns emitted across all `19` scenarios:**
  - Toolchain & driver: `-m64`, `-B<RUST_TOOLCHAIN>/.../bin/gcc-ld`, `-fuse-ld=lld`, `-nodefaultlibs`, `-pie`, `-shared`, `-o <OUT>`, `-L <DIR>`, `<INPUT.o>`, `<INPUT.rlib>`, `<INPUT.so>`.
  - `-Wl,*` flags: `-Wl,--as-needed`, `-Wl,--eh-frame-hdr`, `-Wl,--gc-sections`, `-Wl,--no-undefined-version`, `-Wl,--strip-all` (`strip=symbols`), `-Wl,--strip-debug` (`strip=debuginfo`), `-Wl,--version-script=<TMP>`, `-Wl,-Bdynamic`, `-Wl,-Bstatic`, `-Wl,-O1`, `-Wl,-z,noexecstack`, `-Wl,-z,relro,-z,now`, plus user/build-script `-Wl,--defsym=<SYM>`.
  - Libraries: `-lc`, `-ldl`, `-lgcc_s`, `-lm`, `-lpthread`, `-lrt`, `-lutil`, `-lstdc++` (from kindless `cargo::rustc-link-lib=stdc++`), `-lnativecpp` (from `cargo::rustc-link-lib=static=nativecpp`).
- **Key per-profile allowlist deltas:**
  - `release` default adds `-C opt-level=3`, `-C debug-assertions=off`, **`-C strip=debuginfo`**.
  - `lto = true | "thin" | "fat"` adds bare `-C linker-plugin-lto` on dependency crates plus `-C lto` / `-C lto=thin` / `-C lto=fat` on link targets; `lto = "off"` emits `-C lto=off` with no `-C linker-plugin-lto`.
  - `test` / `bench` add `--test` and `-A dead_code_pub_in_binary`.
  - `overlong_link_args` (`9000` `-C link-arg=-Wl,--defsym=...`, ~280 KB) passed directly to `cc` without spilling to a linker `@argfile` on Linux `x86_64` (under Linux `ARG_MAX` ~2 MiB); `24000` padded `--cfg` flags (~2.6 MB) triggered `E2BIG` and caused Cargo to emit `@/tmp/cargo-argfile.<RAND>` for both the `___` probe and crate compilation.

## Boundaries

- **Not examined:**
  - Windows (`msvc`/`gnu`) and macOS (`ld64`, `.dSYM` `split-debuginfo`, `DYLD_*`) linker flags and `ARG_MAX` `@argfile` spill thresholds (Windows hits `32 KiB` much earlier than Linux `2 MiB`).
  - `rustc` `-C llvm-args=...` internal LLVM flag space (LLVM accepts diagnostic/file-output options such as `-save-stats`; positive allowlists should forbid `-C llvm-args` from untrusted config).
  - Non-default Cargo subcommands (`cargo doc` / `rustdoc` flags, `cargo clippy`, `cargo miri`, `-Z build-std` cross-compiled stdlib flags).
- **Known not to apply:**
  - Default `-Z embed-metadata=no` and duplicate `--extern <crate>=.{rlib,rmeta}` pairs apply to Cargo `1.102.0-nightly` and do not appear by default on stable `1.100.0` builds.
  - `-C extra-filename=/../../...` path traversal requires the intermediate prefix directory (`<out_dir>/<crate>` or `<out_dir>/lib<crate>`) to exist on disk; otherwise `rustc` fails with `ENOENT`.
- **Unknown:**
  - Whether future Rust nightly releases will stabilize `-Z remark-dir` or `-Z dump-mono-stats` under `-C`, or disable `-Z embed-metadata=no` / `--force-warn=unused_crate_dependencies` by default.

## Evidence

- **Primary source repositories inspected (`2026-12-11`):**
  - `rust-lang/cargo@c07ac2c4d12237effc4b94f4543769b421790045`:
    - `src/context/schema.rs` (lines `37-862`: `CargoCacheConfig`, `GlobalCleanConfig`, `CargoNewConfig`, `SourceConfigDef`, `RustdocExternMap`, `CargoHttpConfig`, `CargoFutureIncompatConfig`, `CargoNetConfig`, `CargoBuildConfig`, `BuildStdConfig`, `BuildTargetConfig`, `CargoResolverConfig`, `TermConfig`, `ProgressConfig`, `EnvConfigValue`, `RegistryCredential`, `RegistryConfig`, `GlobalRegistryConfig`)
    - `src/context/target.rs` (lines `14-301`: `TargetCfgConfig`, `TargetConfig`, `get_target_applies_to_host`, `load_host_tuple`, `load_target_tuple`, `parse_links_overrides`)
    - `src/context/de.rs` (lines `284-307`: `ConfigMapAccess::new_struct` unused-key warning logic)
    - `src/workspace/features.rs` (lines `503-592`: `features!` `30` manifest features; lines `875+`: `unstable_cli_options!` `53` `[unstable]` / `-Z` flags)
    - `crates/cargo-util-schemas/src/manifest/mod.rs` (`TomlManifest`, `TomlWorkspace`, `TomlPackage`, `TomlDetailedDependency`, `TomlProfile`, `TomlTarget`, `TomlPlatform`, `TomlLintConfig`, `Hints`)
    - `src/compiler/mod.rs` (lines `885`, `925`, `1397-1413`, `1979`), `src/util/rustc.rs` (lines `123-138`: `retry_with_argfile(true)`), `src/workspace/parser/mod.rs` (lines `196-203`, `2593`)
  - `rust-lang/rust@3ef0c22cdb86ac42dc6b8f0f1ec36857daa6f2a1`:
    - `compiler/rustc_session/src/config.rs` (lines `2079-2246`: `rustc_optgroups()`)
    - `compiler/rustc_session/src/options.rs` (lines `2246-2398`: `56` `CodegenOptions`; lines `2406-3067`: `UnstableOptions`)
    - `compiler/rustc_session/src/config/print_request.rs` (lines `23-209`: `27` `PrintKind` variants)
    - `compiler/rustc_driver_impl/src/args.rs` (lines `16-92`: non-recursive `Expander::arg` and `-Z shell-argfiles`)
- **Preserved standalone execution probes in `support/` (`2026-12-11`, Linux `x86_64`, kernel `7.1.6`, `gcc`/`g++ 15.2.0`):**
  - [`support/probe_config_and_rustc_file_io.py`](support/probe_config_and_rustc_file_io.py): reproduces all `11` Cargo unknown-key cases, `6` rustflags precedence cases, all `8` `--emit=<kind>=PATH` writes, `4` `--print=<kind>=PATH` writes, `-o`, `@argfile` (CWD relative resolution, non-recursive nested `@`, `-Z shell-argfiles`), `--target=custom.json` arbitrary `"linker"` execution and `"pre-link-args"` injection, `-C linker-plugin-lto=<path.so>` constructor execution, `-C profile-generate`/`profile-use`/`profile-sample-use`, `-C save-temps`, `-C` vs. `-Z` `remark-dir` and `dump-mono-stats`, `-C instrument-coverage`, `-C extra-filename` path traversal, and `7` additional `-Z` file-write primitives.
  - [`support/probe_cargo_flag_matrix.py`](support/probe_cargo_flag_matrix.py): builds the 6-crate + `E2BIG` workspace across all `19` profile/crate-type scenarios with logging `RUSTC_WRAPPER` and linker wrappers and asserts `rc=0` on all `19` runs and exact normalized flag unions (`67` rustc, `33` linker).

## Revalidation

Run both standalone probes against any target `cargo`/`rustc` nightly installation (requires `gcc`, `g++`, `ar`, and Python 3.10+):

```bash
python3 -B reports/cargo-1102-complete-config-manifest-schema-and-rustc-file-io-profile-flag-matrix/support/probe_config_and_rustc_file_io.py
python3 -B reports/cargo-1102-complete-config-manifest-schema-and-rustc-file-io-profile-flag-matrix/support/probe_cargo_flag_matrix.py
```

Both scripts execute in temporary directories, print structured JSON receipts, and exit `0` only if every assertion passes. To revalidate the schema partitions on a newer Cargo or `rustc` commit, diff `src/context/{schema,target}.rs`, `crates/cargo-util-schemas/src/manifest/mod.rs`, `src/workspace/features.rs`, and `compiler/rustc_session/src/{options,config}.rs` against the pinned commits recorded in `REPORT.json`.
