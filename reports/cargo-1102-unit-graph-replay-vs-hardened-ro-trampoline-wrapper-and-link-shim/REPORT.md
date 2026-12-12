# Cargo 1.102 `--unit-graph` Replay vs. Hardened Read-Only Trampoline `RUSTC_WRAPPER`, `anneal-link-shim`, and `--anneal-user-env-file` Composition

## Summary

1. **Cargo-free `--unit-graph` + `cargo metadata` replay is deceptively green on simple pure-Rust crates yet fundamentally brittle and semantically non-faithful on general Cargo workspaces:**
   - A `~300`-LOC Cargo-free replayer (`748`-LOC probe script) compiled `10/10` units of unmodified `google/zerocopy --lib --features derive` (`5.957 s`) and `167/167` units of unmodified `google/zerocopy --all-targets --features derive,alloc` (`44.632 s`) strictly because `zerocopy` uses no `links` crates, no `metabuild`, no `CARGO_BIN_EXE_*` test lookups, no dual-semver diamond collisions, and no `.cargo/config.toml` `[env]` variables read via `env!()`.
   - On general multi-crate workspaces where Cargo ground truth passes (`rc=0`), `--unit-graph` replay fails structurally: `8/21` units fail or block (`13/21` ok) on a combined workspace (`DEP_<LINKS>_<KEY>` missing on downstream `run-custom-build`, `metabuild` serialized with `"src_path": null`), and `5/15` units fail on an isolated failure-mode workspace without synthesized `-C metadata` (dual-semver `shared 1.0.0`/`2.0.0` triggers `error: found crates (shared and shared) with colliding StableCrateId values`, integration test fails with `CARGO_BIN_EXE_tool_crate not defined at compile time`, `[env]` crate fails with `CONFIG_TOKEN not defined at compile time`). Even when a replayer invents synthetic `-C metadata` hashes (`12/15` ok), `std::any::TypeId` silently diverges from Cargo ground truth (`0xdd40004bce5128bb7f3495cbe5f0de1b` vs. `0x5a3846091c93cb7f8de73c2b69663d14`).
2. **A hardened read-only trampoline `RUSTC_WRAPPER` closes inherited recorder FDs, sibling `build-script-build` overwrites, and `E2BIG` `@argfile` TOCTOU without replacing Cargo:**
   - Hosting the wrapper and Landlock helper in a gate-owned `0555` directory and reporting invocation records over an abstract Unix domain socket leaves **zero** recorder FDs inherited by Cargo (`0` extra FDs beyond stdio and Cargo's jobserver pipe).
   - Running each `rustc` unit inside a per-unit staging directory under Linux Landlock ABI 9 with Cargo's `target/` strictly **read-only** plus `LANDLOCK_SCOPE_ABSTRACT_UNIX_SOCKET | LANDLOCK_SCOPE_SIGNAL` blocks an adversarial proc-macro from overwriting or unlinking sibling `build-script-build` executables (`EACCES`, errno `13`) and from connecting to the gate's recorder socket (`EPERM`, errno `1`), whereas a naive wrapper allows both (`OVERWRITTEN`, `UNLINKED`, `CONNECTED`).
   - Atomically snapshotting `@<TMPDIR>/cargo-argfile.XXXXXX` before `rustc` executes closes `E2BIG` `@argfile` TOCTOU: on a synthetic crate emitting `30,000` `--cfg` flags (`3,060,560` bytes, `60,026` args), Cargo deletes the argfile immediately after `rustc` returns (`leftover_argfiles: []`), breaking naive raw-argv replay (`ENOENT`), whereas snapshot replay succeeds offline (`rc=0`, bit-identical runtime output).
3. **Composing a post-expansion `--anneal-user-env-file` `rustc_private` driver with `anneal-link-shim` passes `122/122` (`100%`) linked targets of unmodified `google/zerocopy --all-targets --features derive,alloc` with `0` false rejections and `100%` (`4/4`) negative-control enforcement:**
   - Across `158` wrapped `rustc` units and `122` linked ELF64 executables and proc-macro `.so` files (`25.562 s`), `anneal-link-shim` cleared the linker environment (`0/122` leaked env vars), validated `cc` argv against a positive allowlist, classified `7,679/7,679` resolved `-Wl,-t` linker inputs (`3,241` Class 1 Rust unit objects/archives, `3,222` Class 2 Rust sysroot `.rlib` members, `1,216` Class 3 pinned system CRT/libc libraries, `0` Class 4 native libraries, `0` unclassified), and verified `.init` (relocation-aware over `[7..11)`), `.fini`, `.preinit_array`, `.init_array` (allowing only `frame_dummy` and `libstd`'s `.init_array.00099` `ARGV_INIT_ARRAY::init_wrapper`), and `.fini_array`.
   - All negative controls were rejected or contained (`#[link(kind="link-arg", modifiers="+verbatim")]`, `OUT_DIR/libgcc_s.so` `INPUT(evil.o)` shadowing, hostile `.init_array` injection, and hostile `LIBRARY_PATH`/`COMPILER_PATH` via `--anneal-user-env-file`). The same driver + link-shim passes direct non-Cargo `rustc` invocations (`0` `CARGO_*` env vars, `--extern` + `@rsp` parity for Bazel `rules_rust`, GN, and Kbuild).
4. **Cargo automatically injects `--cap-lints allow` for non-path (registry/vendored) dependencies, silently overriding `#![forbid(unsafe_code)]`, while HIR/MIR inspection catches `unsafe` unconditionally:**
   - A vendored registry crate containing `#![forbid(unsafe_code)]` plus `unsafe fn` and `unsafe { ... }` blocks fails direct `cargo check` (`rc=101`) and fails as a `path` dependency (`rc=101`), yet **compiles and runs (`rc=0`)** as a vendored registry dependency because Cargo passes `--cap-lints allow`. Inspecting HIR (`BlockCheckMode::UnsafeBlock(UserProvided)` and `FnHeader::is_unsafe()`) detects every `unsafe` item even under `--cap-lints allow`.

## Applicability

- **Directly examined subjects (`2026-12-12`, Linux `x86_64`, `x86_64-unknown-linux-gnu`, kernel `7.1.6`, Landlock ABI 9, `gcc 15.2.0`, `rust-lld` bundled with `rustc 1.102.0-nightly`, `glibc 2.43`):**
  - `rust-lang/rust@3ef0c22cdb86ac42dc6b8f0f1ec36857daa6f2a1` (`rustc 1.102.0-nightly`, `2026-11-11`).
  - `rust-lang/cargo@c07ac2c4d12237effc4b94f4543769b421790045` (`cargo 1.102.0-nightly`, `2026-11-06`).
  - `google/zerocopy@d633d6be90c9699564b24e856b1d51b4bcbe8f47` (`zerocopy 0.8.66` + `zerocopy-derive 0.8.66`, offline vendored dependencies).
- **Relationship among subjects:** `cargo 1.102` orchestrates `rustc 1.102` builds of unmodified `google/zerocopy` and synthetic multi-crate workspaces; findings characterize Cargo's `--unit-graph` schema, `RUSTC_WRAPPER` security boundary, `--cap-lints` behavior, and `rustc 1.102`'s linker driver contract (`rust-lld` via `cc` with `-B<sysroot>/.../gcc-ld -fuse-ld=lld`).
- **Platform and toolchain constraints:**
  - Hardened wrapper confinement relies on Linux Landlock ABI `>= 6` (`LANDLOCK_SCOPE_ABSTRACT_UNIX_SOCKET`, kernel `>= 6.12`) for kernel-enforced abstract Unix socket blocking and Landlock ABI `>= 1` (kernel `>= 5.13`) for read-only filesystem confinement, plus `close_range(3, ~0U, CLOSE_RANGE_CLOEXEC)` (kernel `>= 5.11`).
  - Under Cargo `1.102.0-nightly`'s default `build-dir` layout, compilation artifacts for both `build-script-build` and crate targets live under `target/<profile>/build/<pkg>/<hash>/out/`.
  - Post-link `.init` byte comparison masking `[7..11)` (`R_X86_64_REX_GOTPCRELX` against `__gmon_start__`) applies to `x86_64` Debian `glibc 2.43` `crti.o` + `crtn.o`.

## Findings

### 1. End-to-End Cargo-Free `--unit-graph` + `cargo metadata` Replay

Basis: execution (`support/probe_unit_graph_replay.py`, `cargo 1.102.0-nightly`, `rustc 1.102.0-nightly`, `google/zerocopy@d633d6be`).

We implemented a Cargo-free topological executor (`UnitGraphReplayer`, `~300` LOC core; `748` LOC full probe harness) driven solely by `cargo ... -Z unstable-options --unit-graph` and `cargo metadata --format-version=1` (with an optional second pass reading `.cargo/config.toml` `[env]`, and no hand-populated per-crate environment variables).

| Workload | Cargo Ground Truth | Strict `--unit-graph` + `metadata` | With `.cargo/config.toml` `[env]` | Exact Failure / Fidelity Gap |
| :--- | :--- | :--- | :--- | :--- |
| `google/zerocopy --lib --features derive` (`10` units: `8` `rustc`, `2` `run-custom-build`) | `rc=0` | **`10/10` ok** (`5.957 s`) | **`10/10` ok** (`5.706 s`) | Compiles cleanly, but `-C metadata` / `OUT_DIR` hashes are absent from `--unit-graph` (`TypeId` / `OUT_DIR` path drift). |
| `google/zerocopy --all-targets --features derive,alloc` (`167` units: `49` `build`, `12` `run-custom-build`, `106` `test`) | `rc=0` | **`167/167` ok** (`44.632 s`) | **`167/167` ok** (`44.483 s`) | Deceptively green because `zerocopy` has no `links`, `metabuild`, `CARGO_BIN_EXE_*`, dual-semver diamonds, or `env!()` reads of `__ZEROCOPY_LOCAL_DEV`. |
| Synthetic combined workspace (`21` units: `links`, `metabuild`, dual-semver diamond, dynamic `build.rs`, `CARGO_BIN_EXE_app`) | **`rc=0`** | **`13/21` ok, `2` failed, `6` blocked** (`0.614 s`) | Same (`13/21` ok) | `app/build.rs` panics: `missing DEP_NATIVE_DEMO_API_VER: NotPresent`; `metabuild-mb_user` fails: `src_path: null` (blocks `6` downstream units). |
| Synthetic isolated failure-mode workspace (`15` units), **no synthetic `-C metadata`** | **`rc=0`** | **`10/15` ok, `5` failed** | `12/15` if `[env]` parsed | `diamond_app` (`2` units): `found crates (shared and shared) with colliding StableCrateId values`; `tool_crate/tests/uses_bin.rs`: `CARGO_BIN_EXE_tool_crate not defined`; `cfg_env_crate` (`2` units): `CONFIG_TOKEN not defined`. |
| Synthetic isolated failure-mode workspace (`15` units), **with synthetic `-C metadata`** | **`rc=0`** | **`12/15` ok, `3` failed** | `14/15` if `[env]` parsed | `tool_crate` (`CARGO_BIN_EXE_*`) and `cfg_env_crate` (`[env]`) still fail; `diamond_app` compiles but **`TypeId` silently diverges** from Cargo ground truth. |

#### Exact Missing Metadata in Cargo 1.102 `--unit-graph`

1. **`-C metadata` / `-C extra-filename` (`UnitHash`) and `OUT_DIR` hash:** Absent from `--unit-graph`. Without `-C metadata`, dual-semver diamonds (`shared 1.0.0` + `shared 2.0.0` linked into `diamond_app`) fail to compile (`error: found crates (shared and shared) with colliding StableCrateId values`). With a synthetic hash, `diamond_app` compiles but emits `TypeId(0xdd40004bce5128bb7f3495cbe5f0de1b)` / `TypeId(0xb0ff1cf19f18d67a10e890e51ae5bfb8)` instead of Cargo ground truth `TypeId(0x5a3846091c93cb7f8de73c2b69663d14)` / `TypeId(0xe9cb43d5142e4a1315b3d816603e2348)`.
2. **Cross-package `links` `DEP_<LINKS>_<KEY>` dependency edges and overrides:** `--unit-graph` attaches `run-custom-build` edges only to the owning package's compile unit, not to downstream packages' `run-custom-build` units, and omits `[target.<triple>.<links>]` override tables.
3. **`metabuild` source generation (`src_path: null`):** Cargo emits `"src_path": null` for `metabuild-<pkg>` because `.metabuild/metabuild-<pkg>-<hash>.rs` is synthesized only during Cargo execution.
4. **Integration-test `CARGO_BIN_EXE_<name>` bindings:** `--unit-graph` contains no edge or environment record binding an integration test unit to the binary artifact path required by `env!("CARGO_BIN_EXE_*")`.
5. **`.cargo/config.toml` `[env]`, `rustflags`, and Cargo-synthesized `--check-cfg` / `[lints]`:** Absent from `--unit-graph` and `cargo metadata`.

**Derived verdict:** Cargo-free `--unit-graph` replay is **not** a clean `<500`-LOC Cargo replacement for general Rust workspaces; retaining Cargo as the build planner behind a hardened `RUSTC_WRAPPER` + `anneal-link-shim` preserves full Cargo fidelity without reimplementing Cargo's unit-hash, `links`, `metabuild`, and config resolution engines.

### 2. Hardened Read-Only Trampoline `RUSTC_WRAPPER` Closing Sibling Overwrites & `E2BIG` `@argfile` TOCTOU

Basis: execution (`support/probe_ro_wrapper_and_argfile.py`, Linux `7.1.6`, Landlock ABI 9, `cargo 1.102.0-nightly`, `rustc 1.102.0-nightly`).

#### Architecture

1. **Zero recorder FD inheritance by Cargo:** The outer gate listens on a per-session Linux abstract Unix domain socket (`\0anneal_gate_probe_<pid>_...`) and exposes a gate-owned `0555` directory containing the `0555` `RUSTC_WRAPPER` and a compiled C Landlock launcher (`ll_exec`). Inspecting `/proc/self/fd` inside every wrapped `rustc` invocation confirms Cargo passes **zero** recorder FDs (only FD `0` `/dev/null`, stdio pipes `1,2`, and Cargo's jobserver pipe `3,5`).
2. **Per-unit staging + Landlock ABI 9 read-only `target/` + abstract-socket scoping:**
   - Before executing `rustc`, the wrapper connects to the abstract socket, transmits the invocation record, closes the socket, creates a private per-unit staging directory (`stage_root/{out,tmp}`), and rewrites `--out-dir` and `-C incremental=` into `stage_root`.
   - `ll_exec` executes `close_range(3, ~0U, CLOSE_RANGE_CLOEXEC)`, unsets `CARGO_MAKEFLAGS` and `MAKEFLAGS`, and applies Linux Landlock ABI 9 (`handled_access_fs = fs_rw`, `scoped = LANDLOCK_SCOPE_ABSTRACT_UNIX_SOCKET | LANDLOCK_SCOPE_SIGNAL`) with Cargo's entire `target/`, workspace, and sysroot **strictly read-only** and only `stage_root` + `/dev/null` read-write.
   - After `rustc` exits `0`, the unsandboxed wrapper installs finished artifacts from `stage_out` into Cargo's `--out-dir`, sealing compiled `build_script_build` binaries `0555` and archiving immutable copies in a gate-owned store.
   - **Kernel nuance observed empirically:** Linux Landlock `LANDLOCK_ACCESS_FS_*` does **not** restrict `connect()` on pathname-bound `AF_UNIX` sockets; using an **abstract** Unix socket with Landlock ABI `>= 6` `LANDLOCK_SCOPE_ABSTRACT_UNIX_SOCKET` enforces kernel-level isolation (`EPERM`, errno `1`).
3. **Atomic pre-exec `@argfile` snapshotting:** Before executing `rustc`, the wrapper inspects `argv` for `@<path>` tokens and atomically reads and stores the complete file contents in the gate's sealed record (materializing a private rewritten `@staged.argfile` inside `stage_tmp` for the confined `rustc` child).

#### Empirical Results

| Security / Replay Property | Naive Wrapper (`RW target/`, No Landlock, Raw `argv`) | Hardened RO-Trampoline Wrapper |
| :--- | :--- | :--- |
| Recorder FD inherited by Cargo | `false` (abstract socket) | **`false` (`0` recorder FDs in `/proc/self/fd`)** |
| Adversarial proc-macro locating sibling `target/debug/build/<pkg>/<hash>/build_script_build` | `found=1` | `found=1` |
| Adversarial proc-macro `O_WRONLY` overwrite of sibling `build_script_build` | **`OVERWRITTEN`** (compromised!) | **`ERR_13` (`EACCES`, blocked by kernel Landlock + `0555`)** |
| Adversarial proc-macro `unlink()` of sibling `build_script_build` | **`UNLINKED`** (compromised!) | **`ERR_13` (`EACCES`, blocked by kernel Landlock)** |
| Adversarial proc-macro `connect()` to gate recorder socket | **`CONNECTED`** (compromised!) | **`ERR_1` (`EPERM`, blocked by `LANDLOCK_SCOPE_ABSTRACT_UNIX_SOCKET`)** |
| `E2BIG` crate (`30,000` `--cfg` flags, `3,060,560` bytes, `60,026` args): Cargo emits `@<TMPDIR>/cargo-argfile.XXXXXX` and deletes it on exit | `leftover_argfiles: []`; offline replay **`rc=1`** (`No such file or directory (os error 2)`) | Atomic pre-exec snapshot replays offline **`rc=0`**, stdout **`e2big_ok=exact_replay_verified`** (`exact_runtime_match: true`) |

*Threshold observation:* On Linux `x86_64` with default `8 MiB` stack (`ARG_MAX ≈ 2 MiB`), `3,500` `--cfg` flags (`~280 KiB`, `7,026` args) still pass directly via `execve` without triggering Cargo's `@argfile` fallback (`argfile_count = 0`); `30,000` `--cfg` flags (`3.06 MiB`, `60,026` args) trigger real Linux `E2BIG` and Cargo's `@<TMPDIR>/cargo-argfile.XXXXXX` fallback.

### 3. Full `122/122` `google/zerocopy` Composition of `anneal-link-shim` + `--anneal-user-env-file`, Non-Cargo Parity, and `--cap-lints allow`

Basis: execution (`support/probe_zerocopy_link_shim_and_env_file.py`, `support/anneal_env_driver.rs`, `support/anneal_link_shim.py`).

#### Composition Mechanism

- **`anneal-env-driver` (`rustc_private` driver):** Strips `--anneal-user-env-file <path>` before `rustc_driver::compiler_entrypoint`, injects user/Cargo/build-script env vars via `std::env::set_var` in `Callbacks::config` (making them available to `env!()` / `option_env!()` and proc-macros during expansion), and calls `std::env::remove_var` on all injected keys in `Callbacks::after_expansion` — **before** codegen and **before** `rustc` spawns the linker.
- **`anneal-link-shim` (`-C linker=...`):**
  1. Clears all environment variables (`PATH=/usr/bin:/bin`, `LC_ALL=C`) before invoking `/usr/bin/cc` (defense-in-depth behind `after_expansion` scrubbing).
  2. Expands only `rustc`'s own `.../rustcXXXXXX/linker-arguments` response file and enforces a **positive `cc` driver-argv allowlist** (blocking `-Wl,--script=`, `-T`, `-Wl,--wrap=`, `-specs=`, arbitrary `-B` outside sysroot, arbitrary `-l` outside standard C/runtime libs, and non-`rustc` positional inputs).
  3. Appends `-Wl,-t` internally (capturing stdout without forwarding noise to `rustc`) and classifies **100%** of resolved linker inputs into four disjoint classes:
     - **Class 1 (`rust_unit_object`):** `.rcgu.o`, `.rlib`, `.so`, or `rustcXXXXXX/{symbols.o,rmeta.o}` **explicitly passed as positional `cc` argv** (crucial under Cargo 1.102's `build/<pkg>/<hash>/out/` layout: prevents conflating legitimate `rustc` `.rcgu.o` files with `OUT_DIR` linker-script-pulled `.o` files, and accounts for `rmeta.o` on proc-macro `.so` links).
     - **Class 2 (`rust_sysroot`):** `<sysroot>/lib/rustlib/...` archives/objects.
     - **Class 3 (`system_crt_libc`):** Canonicalized paths under `/usr/lib` or `/lib64` matching pinned CRT objects (`Scrt1.o`, `crti.o`, `crtn.o`, `crtbeginS.o`, `crtendS.o`, etc.) and standard runtime libs (`libgcc_s.so*`, `libc.so*`, `libm.so*`, `libmvec.so*`, `ld-linux-x86-64.so.2`, etc.).
     - **Class 4 (`allowlisted_native`):** Explicit native library allowlist (empty for pure-Rust `zerocopy`).
  4. Runs a post-link ELF64 audit on the output binary: relocation-aware `.init` comparison against `crti.o + crtn.o` masking `[7..11)`, exact `.fini` byte match, empty/absent `.preinit_array`, `.init_array` entries restricted to `frame_dummy` and `libstd`'s `.init_array.00099` (`ARGV_INIT_ARRAY::init_wrapper`), and `.fini_array` restricted to `__do_global_dtors_aux`. Unlinks the output on any failure.

#### Empirical Matrix

| Test Target / Control | Result | Exact Measurement / Rejection Reason |
| :--- | :--- | :--- |
| **Unmodified `google/zerocopy --all-targets --features derive,alloc`** | **PASS (`122/122` links, `0` false rejects)** | `cargo_rc=0`, `25.562 s`, `158` wrapped `rustc` units, `122/122` `anneal-link-shim` ok, `0/122` leaked env vars (`USER_SECRET_ENV` scrubbed). Total `-Wl,-t` inputs classified: **`7,679`** (`3,241` Class 1, `3,222` Class 2, `1,216` Class 3, `0` Class 4, `0` rejected). |
| **NC1:** `#[link(name="-Wl,--wrap=malloc", kind="link-arg", modifiers="+verbatim")]` | **REJECTED (`rc=101`)** | `status="rejected_argv"`: `disallowed flag (not in positive allowlist): -Wl,--wrap=malloc`. |
| **NC2:** `OUT_DIR/libgcc_s.so` `INPUT(evil.o)` via `-L native=<OUT_DIR>` | **REJECTED (`rc=101`)** | `status="rejected_trace"`, `output_deleted=true`: `unclassified linker inputs: ['.../build/evil_pkg/out/evil.o']`. |
| **NC3:** Hostile `#[unsafe(link_section=".init_array")] #[used]` | **REJECTED (`rc=101`)** | `status="rejected_elf"`, `output_deleted=true`: `disallowed .init_array entry ... (syms=['...hostile_ctor'])`. |
| **NC4:** Hostile `LIBRARY_PATH` + `COMPILER_PATH` via `--anneal-user-env-file` | **CONTAINED (`rc=0`)** | Visible to `env!()` during expansion (`seen_lp=.../out\|seen_cp=/nonexistent/hijack`); `leaked_env_seen_by_shim=[]`; binary passes audit cleanly. |
| **Non-Cargo Parity (`Bazel rules_rust` / `GN` / `Kbuild`)** | **PASS (`rc=0`)** | `0` `CARGO_*` env vars; direct `libmylib.rlib` + `--extern` + `@mybin.rsp` through `anneal-env-driver` + `anneal-link-shim` -> `bazel_style_sum=42`, `status="ok"`. |

#### Cargo `--cap-lints allow` Silently Overriding `#![forbid(unsafe_code)]`

| Compilation Mode of Crate Declaring `#![forbid(unsafe_code)]` + `unsafe fn` + `unsafe { ... }` | Exit Code | Cargo Passed `--cap-lints allow`? | Observed Behavior |
| :--- | ---: | :--- | :--- |
| Direct `cargo check` inside crate | `101` | No | Fails with `E0453` / `unsafe_code` forbidden. |
| Downstream `path` dependency (`ext_forbid_dep = { path = "..." }`) | `101` | No | Fails; Cargo preserves lints on `path` dependencies. |
| Downstream vendored crates.io registry dependency (`[source.crates-io] replace-with = "vendored-sources"`) | **`0`** | **Yes** | **Silently overrides `#![forbid(unsafe_code)]`**; builds and executes (`sneaky=77`). |
| `anneal-env-driver --anneal-report-unsafe` with `--cap-lints allow` | `0` | Yes | HIR visitor (`BlockCheckMode::UnsafeBlock(UserProvided)` + `FnHeader::is_unsafe()`) detects all `3/3` unsafe sites (`unsafe_fn:sneaky_unsafe_fn` + both `unsafe_block`s) unconditionally. |

## Boundaries

- **Not examined:**
  - Cross-compilation targets (`aarch64-unknown-linux-gnu`, `musl`, `wasm32`, Windows MSVC/PE, macOS Mach-O) for `anneal-link-shim`'s `.init`/`.fini` relocation mask and positive `cc` argv allowlist.
  - Non-default linkers (`mold`, GNU `bfd`/`gold`) inside the full `122/122` `zerocopy` composition (this run exercised `rustc 1.102`'s default `rust-lld` via `cc -B.../gcc-ld -fuse-ld=lld`).
  - Workspaces requiring non-empty Class 4 native C/C++ libraries (handled via explicit Class 4 allowlist entries; `zerocopy` has `0` native libraries).
  - Non-Linux OS sandboxes (macOS Seatbelt, Windows AppContainer) as equivalents to Linux Landlock ABI 9.
- **Known not to apply:**
  - Passing `--anneal-user-env-file` alone without `after_expansion` scrubbing (or without `anneal-link-shim`'s `env_clear()`) would still leak env vars into codegen/linking; both layers are retained for defense-in-depth.
  - Linux Landlock filesystem rules (`LANDLOCK_ACCESS_FS_*`) do not block `connect()` on pathname-bound `AF_UNIX` sockets; isolating the recorder channel under Landlock requires an abstract Unix socket paired with Landlock ABI `>= 6` (`LANDLOCK_SCOPE_ABSTRACT_UNIX_SOCKET`).
  - Cargo's `--cap-lints allow` override applies to non-path (registry/vendored/git) dependencies, not to workspace members or direct `path` dependencies.

## Evidence

Preserved standalone source and probe scripts in `support/` (`2026-12-12`, Linux `x86_64`, kernel `7.1.6`, Landlock ABI 9, `gcc 15.2.0`, `rustc 1.102.0-nightly` `3ef0c22cd`, `cargo 1.102.0-nightly` `c07ac2c4d`, `google/zerocopy@d633d6be90c9699564b24e856b1d51b4bcbe8f47`):

- [`support/probe_unit_graph_replay.py`](support/probe_unit_graph_replay.py): Cargo-free `--unit-graph` + `cargo metadata` replayer tested on unmodified `google/zerocopy` (`--lib --features derive` and `--all-targets --features derive,alloc`), the combined `21`-unit torture workspace, and the isolated `15`-unit failure-mode and `TypeId`-drift workspace.
- [`support/probe_ro_wrapper_and_argfile.py`](support/probe_ro_wrapper_and_argfile.py): Compiles the C Linux Landlock ABI 9 + `close_range` launcher, builds the read-only `0555` trampoline `RUSTC_WRAPPER`, verifies zero inherited recorder FDs, runs the adversarial proc-macro sibling `build-script-build` overwrite and abstract-socket attack (naive vs. hardened), and tests `30,000`-cfg `E2BIG` `@argfile` TOCTOU replay.
- [`support/anneal_env_driver.rs`](support/anneal_env_driver.rs): Minimal `rustc_private` driver (`rustc_driver::compiler_entrypoint`) implementing `--anneal-user-env-file` (`set_var` in `config`, `remove_var` in `after_expansion`) and `--anneal-report-unsafe` (HIR unsafe visitor immune to `--cap-lints allow`).
- [`support/anneal_link_shim.py`](support/anneal_link_shim.py): Minimal `anneal-link-shim` implementing `env_clear()`, positive `cc` argv allowlist, `-Wl,-t` 4-class total input classifier, and relocation-aware ELF64 `.init`/`.fini`/`.preinit_array`/`.init_array`/`.fini_array` audit.
- [`support/probe_zerocopy_link_shim_and_env_file.py`](support/probe_zerocopy_link_shim_and_env_file.py): Runs the full `122/122` `google/zerocopy --all-targets --features derive,alloc` composition, all 4 negative controls, non-Cargo (`Bazel`/`GN`/`Kbuild`) invocation parity, and the `--cap-lints allow` vs. `#![forbid(unsafe_code)]` probe.

## Revalidation

On Linux `x86_64` (kernel `>= 6.12` for Landlock ABI `>= 6`, `gcc`, nightly `rustc` + `rustc-dev` + `cargo`, and a local offline checkout of `google/zerocopy` with vendored dependencies):

```bash
PKG=reports/cargo-1102-unit-graph-replay-vs-hardened-ro-trampoline-wrapper-and-link-shim
SYSROOT=$(rustc --print sysroot)

# 1. Cargo-free --unit-graph replay shootout
python3 -B "$PKG/support/probe_unit_graph_replay.py" \
  --zerocopy-dir /path/to/zerocopy --out-json /tmp/p1_ug.json

# 2. Hardened RO-trampoline RUSTC_WRAPPER & E2BIG @argfile TOCTOU
python3 -B "$PKG/support/probe_ro_wrapper_and_argfile.py" \
  --out-json /tmp/p1_wrapper.json

# 3. Full zerocopy link-shim + --anneal-user-env-file composition, negative controls & --cap-lints
rustc --edition=2024 -O -C "link-arg=-Wl,-rpath,$SYSROOT/lib" \
  "$PKG/support/anneal_env_driver.rs" -o /tmp/anneal_env_driver
python3 -B "$PKG/support/probe_zerocopy_link_shim_and_env_file.py" \
  --zerocopy-dir /path/to/zerocopy \
  --driver /tmp/anneal_env_driver \
  --link-shim "$PKG/support/anneal_link_shim.py" \
  --out-json /tmp/p1_compose.json
```

Revalidation passes if: (1) `p1_ug.json` reproduces `zerocopy` `10/10` + `167/167`, combined synthetic `13/21` (`links` + `metabuild`), and isolated `10/15` (`StableCrateId` collision + `CARGO_BIN_EXE_*` + `[env]`) with `TypeId` drift when synthetic hashes are added; (2) `p1_wrapper.json` shows `zero_recorder_fd_inherited_by_cargo == true`, `ERR_13` on overwrite/unlink and `ERR_1` on socket connect under hardened mode, and `exact_runtime_match == true` on `E2BIG` `@argfile` snapshot replay; and (3) `p1_compose.json` shows `link_shim_ok == total_link_shim_invocations == 122`, `link_shim_rejected_count == 0`, `links_with_leaked_env == 0`, `4/4` negative controls caught/contained, `non_cargo_invocation_parity.bin_rc == 0`, and `vendored_registry_dep_cargo_build_rc == 0` with `3` HIR unsafe findings under `--cap-lints allow`.
