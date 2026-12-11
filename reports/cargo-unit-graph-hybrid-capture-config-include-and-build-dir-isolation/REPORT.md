# Cargo `--unit-graph` Fidelity, Hybrid Two-Phase Capture, `.cargo/config.toml` `include`, `build.build-dir` Isolation, `VerifyingFileLoader`, and `cargo install` Security

## Summary

1. **`cargo check/build -Z unstable-options --unit-graph` executes zero `build.rs` and zero `proc-macro` code, but still executes untrusted `.cargo/config.toml` `[build].rustc-wrapper`:** Across both `check` and `build` on `cargo 1.102.0-nightly`, `--unit-graph` runs zero build scripts, compiles zero proc-macros, and creates no target directory, yet invokes a configured `.cargo/config.toml` `build.rustc-wrapper` `3` times (`-vV`, target probe `--print=file-names ... --print=cfg`, `-vV`) unless neutralized via `--config build.rustc-wrapper=""`.
2. **A custom per-unit `bwrap` executor driven solely from `--unit-graph` fails structurally and semantically, whereas Hybrid Two-Phase capture succeeds cleanly at scale:** On a 6-crate Cargo feature torture workspace (`rustflags`, `[env]`, `links` + `[target.<triple>.foo]` overrides, renamed deps, `--all-targets`, decoupled host/target shared dep, `no_std` cross-target, C static archive + `-Wl,--wrap` hijack), `--unit-graph` omits `rustflags`, `[env]`, `links_overrides`, `dep_hash`/`-C extra-filename`, and `cargo::metadata` -> `DEP_<LINKS>_<KEY>` wiring; under `[target.<triple>.foo]`, `--unit-graph` drops the `custom-build` compilation unit while keeping an orphan `run-custom-build` node with no override payload. Replaying from `--unit-graph` alone suffers artifact filename collisions (`7/15` failures raw) and, even after adding per-unit `-C metadata`/`-C extra-filename`, silently corrupts `4` semantic outputs (`rf_target`, `cfg_env`, `dep_key`, `hooked`) and still fails `5/14` units under `links` overrides. By contrast, **Hybrid Two-Phase capture** (Phase 1: run Cargo once in `bwrap --ro-bind <src> --unshare-net` to build deps and record workspace target `rustc` invocations, then freeze `<dep_target>` `0555`; Phase 2: replay each workspace target directly in a fresh `bwrap` against frozen `<dep_target>`) passes `14/14` torture-normal, `14/14` torture-override, `1/1` `riscv64gc-unknown-none-elf` `no_std`, and **`107/107` primary targets on unmodified `google/zerocopy --all-targets`** (`12.9 s` Phase 1, `17.9 s` Phase 2, `0` failures).
3. **`.cargo/config.toml` `include`, `build.build-dir`, `cargo::rustc-env=LD_PRELOAD`, out-of-`OUT_DIR` reads, vendored `.cargo-checksum.json`, and `cargo install` each expose non-obvious isolation gaps across Cargo `1.100.0` and `1.102.0-nightly`:**
   - `include = [...]` allows arbitrary `../` parent escapes, symlink escapes, `{ path, optional = true }`, and nested includes (rejecting cycles with `rc=101`), with precedence `--config` CLI > local `.cargo/config.toml` > later `include` entries > child included files > parent-directory `.cargo/config.toml`.
   - Untrusted `.cargo/config.toml` `[build] build-dir` redirects all `68` intermediate artifacts (`debug/build/<pkg>/<hash>/{out,run/stdout}`) *out* of an isolated `CARGO_TARGET_DIR` on both `1.100.0` and `1.102.0-nightly` unless overridden via `CARGO_BUILD_BUILD_DIR`; furthermore, `cargo::rustc-env=LD_PRELOAD=...` propagates directly into `rustc`'s environment on both versions, requiring `env_clear()` wrappers to recover benign `cargo::rustc-env` keys from `run/stdout` (or `output`) while rejecting `LD_*`/`DYLD_*`/`RUSTC*`/`CARGO*`/`PATH`.
   - Out-of-`OUT_DIR` channels (`include_bytes!(concat!(env!("OUT_DIR"), "/../x.bin"))`, `include!(.../x.rs)`, and `#[path = "..."]`) succeed under stock `rustc`, and `cargo::rustc-link-arg=-Wl,--wrap=hooked_fn` leaves zero trace in `tcx.optimized_mir` (`42_u32`) while hijacking the linked binary (`RUNTIME=999`). A `#![feature(rustc_private)]` `VerifyingFileLoader` allowlisting `{checkout, pinned_sysroot, exact_unit_OUT_DIR}` (handling non-existent speculative `file_exists` probes cleanly) blocks all `3` hostile file channels (`rc=101`) with **`0` false rejections** across unmodified `google/zerocopy` (`46` ops on `--lib`, `303` ops on `--all-targets`).
   - Vendored `.cargo-checksum.json` verifies only listed keys: dropping an unlisted `src/evil.rs`, `src/bin/evil.rs`, or auto-discovered `build.rs` into a vendored crate directory is accepted (`rc=0`) on both `1.100.0` and `1.102.0-nightly`, and Cargo compiles and executes the unlisted `build.rs`.
   - `cargo install` ignores an untrusted caller CWD `.cargo/config.toml` when installing a registry crate or `--path <other>`, but **does** execute `<target_pkg>/.cargo/config.toml` (including CWD `.cargo/config.toml` for `--path .`). For lockfiles, Cargo `1.100.0` and `1.102.0-nightly` honor a crate's compatible bundled `Cargo.lock` even without `--locked` (unlike Cargo `1.99.0`, which upgrades to a newer semver patch without `--locked`), yet **`cargo install --locked` still succeeds (`rc=0`) and silently resolves newer dependencies when `Cargo.lock` is missing or stale/incompatible** on `1.99.0`, `1.100.0`, and `1.102.0-nightly`.

## Applicability

- **Observed toolchains and host (`2026-12-11`, Linux `x86_64`, `x86_64-unknown-linux-gnu`, kernel `7.1.6`, `gcc 15.2.0`, `bubblewrap 0.12.0`):**
  - Nightly: `cargo 1.102.0-nightly` (`ae8f06eb41b8c4a534d0f280f1b9d287f45ead73`) + `rustc 1.102.0-nightly` (`739adecd444342128b4ef32cbbd8352856cb1651`, with `rustc-dev` and `riscv64gc-unknown-none-elf`).
  - Stable: `cargo 1.100.0` (`3acc79c0c841844675bc53a605922dbfc441e750`) + `rustc 1.100.0` (`0ef1bc386059596dada8fb65b50425aab2ea637a`).
  - Prior-stable comparison for `cargo install` lockfile transition: `cargo 1.99.0` (`5f94df4789f005f9a352888e8355ffc645b7ed0e`).
  - Real crate workload: unmodified `google/zerocopy@d633d6be90c9699564b24e856b1d51b4bcbe8f47` (`zerocopy 0.8.66`, offline vendored dependencies, `--features __internal_use_only_features_that_work_on_stable`).
- **Version-shared vs. version-specific behavior:**
  - Identical across `1.100.0` and `1.102.0-nightly`: `.cargo/config.toml` `include` semantics, `build.build-dir` escape and `CARGO_BUILD_BUILD_DIR` neutralization, `debug/build/<pkg>/<hash>/{out,run/stdout}` layout, `cargo::rustc-env=LD_PRELOAD` propagation, unlisted vendored `build.rs` auto-execution, and `cargo install` config/lockfile behavior.
  - Differs across versions: `cargo::rustc-env=RUSTC_BOOTSTRAP=1` fails (`rc=101`) on `1.100.0` stable and succeeds (`rc=0`, variable withheld from `rustc`) on `1.102.0-nightly`; `cargo install` without `--locked` ignores a compatible bundled `Cargo.lock` on `1.99.0` (and earlier `1.89.0`/`1.94.0`) but honors it by default starting in `1.100.0`; `-Z unstable-options --unit-graph`, `-Z json-target-spec`, and `#![feature(rustc_private)]` are nightly-only.
- **Relation to prior corpus reports:** Builds on `cargo-unit-graphs-feature-resolution-and-rustc-invocations` (which established `UnitInner` vs. `SerializedUnit` schema fields), `cargo-env-force-warm-target-bypass-and-rustc-sourcemap-binding` (which established `[env] force=true`, warm-target wrapper skips, and `SourceMap` binding), `rustc-private-mir-keys-placemention-and-cargo-wrapper-realities` (which established `env_clear()` stripping `cargo::rustc-env` and `profile-rustflags`), and `rustc-unpretty-expanded-fileloader-and-wasm-proc-macro-limits` (which documented `FileLoader` proc-macro blind spots).

## Findings

### 1. `--unit-graph` Zero-Code-Execution Audit

Basis: execution (`support/probe_unit_graph_and_hybrid_capture.py`, `cargo 1.102.0-nightly`).

Running `cargo check -Z unstable-options --unit-graph` and `cargo build -Z unstable-options --unit-graph` on a workspace containing a canary `build.rs`, a canary `proc-macro`, and a `.cargo/config.toml` `[build] rustc-wrapper` establishes:

| Command | `build.rs` Executed | `proc-macro` Executed | `CARGO_TARGET_DIR` Created | `.cargo/config.toml` `rustc-wrapper` Calls |
| :--- | :--- | :--- | :--- | ---: |
| `cargo check -Z unstable-options --unit-graph` | No (`false`) | No (`false`) | No (`false`) | `3` (`-vV`, `--print=file-names ... --print=cfg`, `-vV`) |
| `cargo build -Z unstable-options --unit-graph` | No (`false`) | No (`false`) | No (`false`) | `3` (`-vV`, `--print=file-names ... --print=cfg`, `-vV`) |
| `cargo build -Z unstable-options --unit-graph --config 'build.rustc-wrapper=""'` | No (`false`) | No (`false`) | No (`false`) | `0` |

`--unit-graph` therefore guarantees zero Rust package code execution (`build.rs` and `proc-macro`), **but is not zero-code-execution on an untrusted checkout unless `[build].rustc-wrapper` (and `build.rustc` / `build.rustc-workspace-wrapper`) are explicitly neutralized** via CLI `--config` or environment overrides before invoking Cargo.

### 2. `--unit-graph` Executor Failure Census vs. Hybrid Two-Phase Capture

Basis: execution (`support/probe_unit_graph_and_hybrid_capture.py`, `cargo/rustc 1.102.0-nightly`, `bwrap 0.12.0`, `google/zerocopy@d633d6be`).

A 6-crate torture workspace (`shared_dep`, `real_dep` renamed to `renamed_dep`, `pm` proc-macro depending on `shared_dep` with `host_f`, `native_foo` with `links = "foo"` compiling a C static archive via `gcc`+`ar` and emitting `cargo::metadata=KEY=val_from_brs`, `nostd_crate` targeting `riscv64gc-unknown-none-elf` and a custom target JSON via `-Z json-target-spec`, and `app` with `lib`/`bin`/`example`/`test` + `build.rs` reading `DEP_FOO_KEY` and emitting `cargo::rustc-link-arg=-Wl,--wrap=hooked_target`) establishes both Cargo's ground-truth semantics and `--unit-graph`'s exact blind spots:

- **Config `rustflags` precedence:** Setting both `[build].rustflags = ["--cfg=from_build_rf"]` and `[target.<host>].rustflags = ["--cfg=from_target_rf"]` causes `[target.<host>].rustflags` to replace `[build].rustflags` (`rf_build=false|rf_target=true`).
- **`[target.<triple>.foo]` build-script override:** Adding `[target.x86_64-unknown-linux-gnu.foo]` with `rustc-cfg = ["from_links_override"]` and `KEY = "val_from_override"` skips `native_foo/build.rs` completely (`native_foo_build_rs_ran: false`), injects `from_links_override` and `DEP_FOO_KEY=val_from_override` directly from config, and changes `--unit-graph` from `15` units to `14` units by **removing `native_foo`'s `custom-build` compilation unit while leaving an orphan `run-custom-build` node (`ug_has_run_custom_build_for_foo: true`, `ug_has_custom_build_bin_for_foo: false`) with zero serialized override payload**.
- **Custom target JSON:** `cargo build -p nostd_crate -Z unstable-options -Z json-target-spec --target <path>/custom-riscv64.json --unit-graph` succeeds (`rc=0`) and serializes the full JSON file path in `units[0]["platform"]`.

Comparing a ~150-LOC custom per-unit `bwrap` executor driven solely from `--unit-graph` (+ `cargo metadata` manifest paths) against **Hybrid Two-Phase capture**:

| Workload / Mode | Ground Truth (`app` stdout / status) | Naive `--unit-graph` `bwrap` Executor (Raw) | Naive `--unit-graph` `bwrap` Executor (`-C extra-filename`) | Hybrid Two-Phase (`bwrap` Phase 1 -> frozen `0555` -> per-unit `bwrap` Phase 2) |
| :--- | :--- | :--- | :--- | :--- |
| Torture normal (`-p app --all-targets` / workspace) | `rf_build=false\|rf_target=true\|cfg_env=from_cfg_env\|dep_key=val_from_brs\|host=host_only\|target=target_only\|ren=7\|fmode=from_foo_brs\|cval=10\|gen=123\|hooked=999` | **`7/15` failed**: `build_script_build` and `libshared_dep.rlib` filename collisions (`native_foo` overwrote `app`'s build script; `app` failed on missing `OUT_DIR`) | `0/15` compile errors, **4 silent semantic corruptions**: `rf_target=false`, `cfg_env=NONE`, `dep_key=MISSING_DEP_FOO_KEY`, `hooked=42` (instead of `999`) | **Phase 1 `rc=0` (`0.64 s`); Phase 2 `14/14` ok (`1.04 s`, `0` failures)** |
| Torture `links` override (`[target.<host>.foo]`) | `rf_target=true\|cfg_env=from_cfg_env\|dep_key=val_from_override\|fmode=links_override\|cval=0\|hooked=42` (`native_foo/build.rs` skipped) | **`5/14` failed**: orphan `run-custom-build` has no binary; `native_foo` compiles missing `from_links_override` cfg and link fails on undefined `c_helper` | **`5/14` failed**: identical orphan `run-custom-build` + link failures | **Phase 1 `rc=0` (`0.65 s`); Phase 2 `14/14` ok (`1.03 s`, `0` failures)** |
| `nostd_crate` (`--target riscv64gc-unknown-none-elf`) | `rc=0` | N/A | N/A | **Phase 1 `rc=0` (`0.26 s`); Phase 2 `1/1` ok (`0.04 s`, `0` failures)** |
| Unmodified `google/zerocopy --all-targets` (offline) | `rc=0` | Not viable without reimplementing Cargo config/links/env | Not viable | **Phase 1 `rc=0` (`12.91 s`); Phase 2 `107/107` ok (`17.87 s`, `0` failures)** |

In Hybrid Two-Phase capture, Phase 2 rewrites only `--out-dir`, `-o`, `--emit=<kind>=<path>`, and strips `-C incremental=`, executing `rustc` directly in a fresh read-only `bwrap` against the `0555`-frozen Phase 1 `<dep_target>` with zero Cargo or `build.rs` execution.

### 3. `.cargo/config.toml` `include` Semantics (`1.100.0` vs. `1.102.0-nightly`)

Basis: execution (`support/probe_config_build_dir_vfl_and_install.py`).

Both `cargo 1.100.0` and `cargo 1.102.0-nightly` exhibit identical `include` behavior:

| `include` Case | `cargo 1.100.0` | `cargo 1.102.0-nightly` | Observed Effect |
| :--- | :--- | :--- | :--- |
| Relative parent traversal (`include = ["../../outside.toml"]`) | Allowed (`rc=0`) | Allowed (`rc=0`) | Loads `TEST_K="from_parent_escape"` from outside checkout |
| Symlink escape (`include = ["link.toml"]` -> outside file) | Allowed (`rc=0`) | Allowed (`rc=0`) | Loads `TEST_K="from_symlink_escape"` |
| Optional entries (`{ path = "missing.toml", optional = true }`, existing) | Allowed (`rc=0`) | Allowed (`rc=0`) | Skips missing file; loads `TEST_K="from_opt_present"` |
| Nested transitive includes (`config.toml -> a.toml -> b.toml`) | Allowed (`rc=0`) | Allowed (`rc=0`) | Loads `TEST_K="from_nested_b"` |
| Cyclic includes (`a.toml -> b.toml -> a.toml`) | Rejected (`rc=101`) | Rejected (`rc=101`) | Fails with `config include cycle detected with path ...` |
| Precedence (`--config` vs. local vs. `[first, second]` vs. parent dir) | Identical | Identical | `--config` (`from_cli_config`) > local file (`from_local_file`) > later include (`second_inc` > `first_inc`) > child's include (`from_child_include`) > parent dir `.cargo/config.toml` (`from_parent_dir`) |

### 4. `build.build-dir` Isolation, Build-Script Layout, and `cargo::rustc-env` Scrubbing

Basis: execution (`support/probe_config_build_dir_vfl_and_install.py`, `cargo 1.100.0` and `1.102.0-nightly`).

- **Untrusted `[build] build-dir` escapes isolated `CARGO_TARGET_DIR`:** On both `cargo 1.100.0` and `cargo 1.102.0-nightly`, setting only `CARGO_TARGET_DIR=<isolated>` does **not** contain intermediates when `.cargo/config.toml` sets `[build] build-dir = "<escape>"`: Cargo writes `68` intermediate files (including `OUT_DIR`, `run/stdout`, and `.rmeta`/fingerprints) to `<escape>` while leaving only `2` files in `<isolated>`. Setting `CARGO_BUILD_BUILD_DIR=<isolated_build_dir>` (or `--config build.build-dir=...`) neutralizes the config override (`escaped_build_dir2_created: false`).
- **Unified build-script directory layout (`1.100.0` and `1.102.0-nightly`):** Both toolchains place build-script execution artifacts at `<build_dir>/<profile>/build/<pkg>/<hash>/out/...`, `<build_dir>/<profile>/build/<pkg>/<hash>/run/stdout`, and `<build_dir>/<profile>/build/<pkg>/<hash>/run/root-output` (contrasting with Cargo `<=1.99`'s `<target_dir>/<profile>/build/<pkg>-<hash>/output`).
- **`cargo::rustc-env=LD_PRELOAD` propagation and safe `env_clear()` preservation:**
  - On **both `1.100.0` and `1.102.0-nightly`**, a crate's `build.rs` emitting `cargo::rustc-env=LD_PRELOAD=/nonexistent/evil.so` causes Cargo to inject `LD_PRELOAD=/nonexistent/evil.so` directly into `rustc`'s process environment (`rc=0`).
  - `cargo::rustc-env=RUSTC_BOOTSTRAP=1` is rejected by `cargo 1.100.0` (`rc=101`, `crates cannot set RUSTC_BOOTSTRAP themselves`) and silently withheld by `cargo 1.102.0-nightly` (`rc=0`, `RUSTC_BOOTSTRAP=null` in `rustc`).
  - A wrapper clearing its child environment (`env_clear()`) can safely preserve legitimate `cargo::rustc-env` values without letting ambient or malicious loader/toolchain variables leak by reading `<OUT_DIR>/../run/stdout` (falling back to `<OUT_DIR>/../output` for `<=1.99`), extracting `cargo::rustc-env=` / `cargo:rustc-env=` keys, rejecting `PATH` and prefixes `LD_*`, `DYLD_*`, `RUSTC*`, `CARGO*`, and forwarding only the remaining keys alongside an explicit allowlist of Cargo metadata vars (`CARGO_PKG_*`, `CARGO_MANIFEST_*`, `CARGO_CRATE_NAME`, `CARGO_PRIMARY_PACKAGE`, `OUT_DIR`). Tested on both `1.100.0` and `1.102.0-nightly`: `discovered: ["LD_PRELOAD", "SAFE_BUILD_KEY"]`, `forwarded: ["SAFE_BUILD_KEY"]`, `rejected: ["LD_PRELOAD"]`, `rc=0`.

### 5. Out-of-`OUT_DIR` File Channels, `-Wl,--wrap` MIR Blindness, and `VerifyingFileLoader`

Basis: execution (`support/probe_config_build_dir_vfl_and_install.py`, `rustc 1.102.0-nightly`, `google/zerocopy@d633d6be`).

| Channel / Workload | Stock `rustc` `rc` | `VerifyingFileLoader` `rc` | Observed Mechanism / Detail |
| :--- | ---: | ---: | :--- |
| `include_bytes!(concat!(env!("OUT_DIR"), "/../x.bin"))` | `0` | **`101`** | Blocked at `FileLoader::read_binary_file` (canonical path outside `OUT_DIR`) |
| `include!(concat!(env!("OUT_DIR"), "/../x.rs"))` | `0` | **`101`** | Blocked at `FileLoader::read_file` |
| `#[path = "../../../outside_secret.rs"]` | `0` | **`101`** | Blocked at `FileLoader::read_file` |
| `cargo::rustc-link-arg=-Wl,--wrap=hooked_fn` | `0` | `0` (linker-level, outside `FileLoader`) | `tcx.optimized_mir("hooked_fn")` contains only `_0 = const 42_u32` (zero trace of `999` or `__wrap_`), while the linked binary prints **`RUNTIME=999`** |
| Unmodified `google/zerocopy --lib` | `0` | **`0`** | `46` existing-file `FileLoader` ops, **`0` false rejections** |
| Unmodified `google/zerocopy --all-targets` | `0` | **`0`** | `303` existing-file `FileLoader` ops, **`0` false rejections** |

Implementation detail required for `0` false rejections: `rustc`'s module resolver speculatively calls `FileLoader::file_exists` on non-existent candidate paths (`src/util.rs` when `src/util/mod.rs` exists; `27` such probes on `zerocopy --lib`). Calling `fs::canonicalize` unconditionally inside `file_exists` fails with `ENOENT` on those probes; `VerifyingFileLoader::file_exists` must return `false` immediately when `!RealFileLoader.file_exists(path)` and enforce the canonical allowlist `{checkout, pinned_sysroot, exact_unit_OUT_DIR}` on every existing path and unconditionally on `read_file` / `read_binary_file`.

### 6. Vendored `.cargo-checksum.json` Unlisted File Execution

Basis: execution (`support/probe_config_build_dir_vfl_and_install.py`, `cargo 1.100.0` and `1.102.0-nightly`).

Under `[source.crates-io] replace-with = "vendored-sources"` with `cargo check --offline --locked`:

| Modification in `vendor/vfoo/` (`.cargo-checksum.json` Unchanged) | `cargo 1.100.0` | `cargo 1.102.0-nightly` | Unlisted `build.rs` Executed? |
| :--- | :--- | :--- | :--- |
| Tamper checksum-listed `src/lib.rs` | Rejected (`rc=101`) | Rejected (`rc=101`) | No |
| Drop unlisted `src/evil.rs` | **Accepted (`rc=0`)** | **Accepted (`rc=0`)** | No |
| Drop unlisted `src/bin/evil.rs` | **Accepted (`rc=0`)** | **Accepted (`rc=0`)** | No |
| Drop unlisted `build.rs` (when `package.build` is unset) | **Accepted (`rc=0`)** | **Accepted (`rc=0`)** | **Yes (`true`)** |

Cargo's directory-source verifier validates only files enumerated in `.cargo-checksum.json["files"]`; it does not reject unlisted files on disk, allowing an attacker with write access to a vendored tree (or a tampered vendor snapshot whose listed file hashes remain valid) to achieve arbitrary build-time code execution via an unlisted `build.rs`.

### 7. `cargo install` Config Discovery and Lockfile Traps (`1.99.0` vs. `1.100.0` / `1.102.0-nightly`)

Basis: execution (`support/probe_config_build_dir_vfl_and_install.py`).

| `cargo install` Scenario | `cargo 1.99.0` | `cargo 1.100.0` | `cargo 1.102.0-nightly` |
| :--- | :--- | :--- | :--- |
| `cargo install <registry_crate>` from CWD containing `.cargo/config.toml` (`rustc-wrapper`) | CWD wrapper **not** run (`rc=0`) | CWD wrapper **not** run (`rc=0`) | CWD wrapper **not** run (`rc=0`) |
| `cargo install --path <other_pkg>` from CWD containing `.cargo/config.toml` | Caller CWD wrapper **not** run; **`<other_pkg>/.cargo/config.toml` wrapper RUNS** | Caller CWD wrapper **not** run; **`<other_pkg>/.cargo/config.toml` wrapper RUNS** | Caller CWD wrapper **not** run; **`<other_pkg>/.cargo/config.toml` wrapper RUNS** |
| `cargo install --path .` inside CWD containing `.cargo/config.toml` | **CWD wrapper RUNS** | **CWD wrapper RUNS** | **CWD wrapper RUNS** |
| `cargo install mybin` (without `--locked`; `.crate` bundles compatible `Cargo.lock` pinning `rdep 0.1.0`, local registry also has `rdep 0.1.1`) | Ignores `Cargo.lock` -> **`rdep 0.1.1`** | **Honors `Cargo.lock` -> `rdep 0.1.0`** | **Honors `Cargo.lock` -> `rdep 0.1.0`** |
| `cargo install mybin --locked` (compatible bundled `Cargo.lock`) | Honors `Cargo.lock` -> `rdep 0.1.0` | Honors `Cargo.lock` -> `rdep 0.1.0` | Honors `Cargo.lock` -> `rdep 0.1.0` |
| `cargo install mybin2 --locked` (**missing** `Cargo.lock` in `.crate`) | Warns & **succeeds (`rc=0`) -> `rdep 0.1.1`** | Warns & **succeeds (`rc=0`) -> `rdep 0.1.1`** | Warns & **succeeds (`rc=0`) -> `rdep 0.1.1`** |
| `cargo install streg --locked` (**stale/incompatible** `Cargo.lock`: `Cargo.toml` requires `rdep 0.1.1`, `Cargo.lock` pins `0.1.0`) | **Succeeds (`rc=0`) -> `rdep 0.1.1`** | **Succeeds (`rc=0`) -> `rdep 0.1.1`** | **Succeeds (`rc=0`) -> `rdep 0.1.1`** |

By contrast, `cargo check --locked` on the exact same stale-lockfile package (`streg` / `Cargo.toml` `0.1.1` vs. `Cargo.lock` `0.1.0`) fails closed (`rc=101`, `cannot update the lock file ... because --locked was passed`). Consequently, `--locked` on `cargo install` does **not** provide the same fail-closed guarantee against missing or stale lockfiles as `cargo build --locked` / `cargo check --locked`.

## Boundaries

- **Not examined:**
  - Windows or macOS path semantics for `.cargo/config.toml` `include`, `DYLD_INSERT_LIBRARIES` propagation via `cargo::rustc-env`, or non-Linux `bwrap` equivalents.
  - `cargo install --git` config discovery (only `--path` and local-registry `.crate` installs were executed).
  - Non-default Cargo artifact-dependency (`-Z bindeps`) or `-Z build-std` units in Hybrid Two-Phase replay.
  - Link-time symbol hijacking via non-GNU linkers (`lld`, `mold`, Apple `ld64`) beyond GNU `ld` `-Wl,--wrap=<sym>`.
- **Known not to apply:**
  - `VerifyingFileLoader` governs only files opened through `rustc`'s `FileLoader` (`include!`, `include_str!`, `include_bytes!`, `#[path]`, source modules); it does **not** intercept `std::fs` reads performed directly by in-process procedural macros (documented in `rustc-unpretty-expanded-fileloader-and-wasm-proc-macro-limits`) or link-time overrides (`-Wl,--wrap`).
  - `cargo 1.100.0` rejects `-Z unstable-options --unit-graph` and `-Z json-target-spec`; those probes apply only to nightly toolchains.
  - `cargo 1.99.0` (and earlier `1.89.0`/`1.94.0`) does not honor bundled `Cargo.lock` in `cargo install` without `--locked`; that default changed in `1.100.0`.
- **Unknown:**
  - Whether a future Cargo release will tighten `cargo install --locked` to fail closed on missing or stale lockfiles, or make `[source.vendored-sources]` reject unlisted files not present in `.cargo-checksum.json`.

## Evidence

- Parameterized standalone probe scripts preserved in `support/`:
  - [`support/probe_unit_graph_and_hybrid_capture.py`](support/probe_unit_graph_and_hybrid_capture.py): reproduces `--unit-graph` zero-code-execution audit, 6-crate torture workspace (normal + `[target.<triple>.foo]` override + `riscv64gc-unknown-none-elf` + custom target JSON), raw and disambiguated naive `--unit-graph` `bwrap` executors, and Hybrid Two-Phase capture on the torture workspace and unmodified `google/zerocopy --all-targets`.
  - [`support/probe_config_build_dir_vfl_and_install.py`](support/probe_config_build_dir_vfl_and_install.py): reproduces `.cargo/config.toml` `include` matrix, `build.build-dir` escape and `CARGO_BUILD_BUILD_DIR` neutralization, `cargo::rustc-env=LD_PRELOAD` / `RUSTC_BOOTSTRAP` and `env_clear()` scrubbing, out-of-`OUT_DIR` channels + `-Wl,--wrap` MIR vs. runtime hijack + `VerifyingFileLoader` on hostile cases and `google/zerocopy`, vendored `.cargo-checksum.json` unlisted-file tests, and `cargo install` config/lockfile tests across `1.99.0`, `1.100.0`, and `1.102.0-nightly`.
- All measurements acquired on `2026-12-11` on Linux `x86_64` (`kernel 7.1.6`, `bubblewrap 0.12.0`, `gcc 15.2.0`) against `cargo 1.102.0-nightly` (`ae8f06eb4`), `rustc 1.102.0-nightly` (`739adecd4`), `cargo 1.100.0` (`3acc79c0c`), `rustc 1.100.0` (`0ef1bc386`), `cargo 1.99.0` (`5f94df478`), and `google/zerocopy@d633d6be90c9699564b24e856b1d51b4bcbe8f47`.

## Revalidation

Run both self-contained probes on any Linux `x86_64` host with `bwrap`, `gcc`/`ar`, `rustc-dev`-enabled nightly (with `riscv64gc-unknown-none-elf`), stable `1.100.0`, optional `1.99.0`, and an optional offline `google/zerocopy` checkout:

```bash
python3 -B reports/cargo-unit-graph-hybrid-capture-config-include-and-build-dir-isolation/support/probe_unit_graph_and_hybrid_capture.py \
  --nightly-bin /path/to/nightly/bin \
  --zerocopy-dir /path/to/zerocopy

python3 -B reports/cargo-unit-graph-hybrid-capture-config-include-and-build-dir-isolation/support/probe_config_build_dir_vfl_and_install.py \
  --nightly-bin /path/to/nightly/bin \
  --stable-bin /path/to/1.100.0/bin \
  --old-stable-bin /path/to/1.99.0/bin \
  --zerocopy-dir /path/to/zerocopy
```

Both scripts exit `0` when all assertions pass, confirming `--unit-graph` wrapper execution and neutralization, Hybrid Two-Phase `0`-failure replay (`107/107` on `zerocopy`), `config.include` escapes and precedence, `build.build-dir` escape and `CARGO_BUILD_BUILD_DIR` containment, `cargo::rustc-env=LD_PRELOAD` scrubbing, `VerifyingFileLoader` blocking all `3` out-of-`OUT_DIR` channels with `0` false rejections on `zerocopy`, unlisted vendored `build.rs` execution, and `cargo install` config/lockfile behavior.
