# Cargo Phase-1 Recorder Channel Authentication, Transitive Proc-Macro `-L` Stripping, `-Zmir-preserve-ub` Codegen Reconciliation, Diamond Replay, and `rustc 1.102` Completeness

## Summary

Four empirical investigations on `rustc 1.102.0-nightly` (`739adecd4`), `cargo 1.102.0-nightly` (`ae8f06eb4`), `bubblewrap 0.12.0`, Linux `7.1.6` (`x86_64`), and unmodified `google/zerocopy` (`0.8.66`, `d633d6be`) resolve four subtle build-isolation and MIR-completeness traps:

1. **Closing the Phase-1 `cargo -> {build.rs, RUSTC_WRAPPER}` manifest-channel paradox requires exact parent-PID pinning (not merely `/proc/<pid>/exe` or `/proc/<ppid>/exe`) plus static `--unit-graph` parity:**
   - Storing Phase-1 manifests in a target directory writable by `build.rs` is defeated by both direct rewrites (`1/1`) and detached background-process races (`1/1`).
   - Moving the manifest channel to a host `AF_UNIX` socket outside `bwrap` with `SO_PEERCRED` + `stat("/proc/<pid>/exe")` inode matching (note: `readlink("/proc/<pid>/exe")` returns the *sandbox* mount path across `bwrap`, failing host-path string comparisons) is **still bypassed** by direct `build.rs -> recorder` invocation with `CARGO_PRIMARY_PACKAGE=1`.
   - Adding `stat("/proc/<ppid>/exe") == cargo` blocks direct `build.rs -> recorder` spoofing (`ppid_exe = build_script_build`), **yet is still bypassed** if `build.rs` spawns a nested `/sysroot/bin/cargo -> recorder` (`ppid_exe = /sysroot/bin/cargo`).
   - Pinning **`host_peer_ppid == real_cargo_host_pid`** (the host PID of the root `cargo` process inside `bwrap`, paired with `SO_PEERPIDFD` and `seccomp-bpf` blocking `ptrace`/`process_vm_writev`, because pre-exec `PR_SET_DUMPABLE(0)` is reset to `1` by `execve` of a normal ELF binary) rejects both direct and nested-`cargo` spoofing while accepting legitimate invocations. Independently, `cargo build -Z unstable-options --unit-graph` runs purely statically (`build.rs` never executes) and cross-checks crate names, editions, features, root `.rs` paths, and Cargo's per-crate `build.rs` stdout (`debug/build/<pkg>/<hash>/run/stdout` in Cargo `1.102`), rejecting forged `--cfg` flags and forged source paths.
2. **Transitive proc-macros are `dlopen`ed eagerly even when never invoked, live under `debug/build/<pkg>/<hash>/out/` in Cargo `1.102`, and fail closed cleanly before `dlopen` when ELF `ET_DYN` files are stripped from `-L`:**
   - In a 3-crate chain (`victim -> reexp -> pm`), Cargo omits `pm` and `.so` from `victim`'s `--extern` and passes `-L dependency=...`; `rustc` resolves `pm` from `reexp`'s `.rmeta` `CrateDep` table and eagerly `dlopen`s `libpm-*.so` via `host_dylib::dlsym_proc_macros`, running `pm`'s `.init_array` constructor and `atexit` hook **even when `victim` never invokes the macro**.
   - Staging a minimal Phase-2 `-L` mount (`--tmpfs` + per-file `--ro-bind` omitting every ELF `ET_DYN` file) causes `rustc` to fail closed with `E0463` **before `dlopen`** (`0` `.init_array`, `atexit`, or macro executions) on both invoking and non-invoking consumers. On Linux without unstable `-Z wasm-proc-macros`, `rustc` cannot load a proc-macro without an `ET_DYN` `.so` (`--crate-type=rlib`/`staticlib` rejected; `--extern pm=libpm.rmeta` ICEs at `creader.rs:767:59: no dylib for a proc-macro crate`).
   - Cargo `1.102.0-nightly` places proc-macro `.so` files in `debug/build/<pkg>/<hash>/out/lib<crate>-<hash>.so` (`0` `.so` files in `debug/deps/`). On `google/zerocopy@d633d6be`, `--no-default-features` has `0` `.so` files and passes Phase-2 replay cleanly (`rc = 0`) with all `ET_DYN` stripped, while `--features derive` produces `1` `.so` (`libzerocopy_derive-*.so`) deterministically mapped via `--unit-graph` + `cargo metadata` to `(crate_name, version, source_tree_sha256)` and fails closed (`rc = 1`) when omitted.
3. **`-Zmir-preserve-ub` `.text` divergence at `opt-level=0` vs. identity at `opt-level={1,2,3,s,z}` is explained by `PlaceMention` inhibiting `mir-opt-level=1` duplicate-`unreachable` block merging; diamond replay requires topological upward closure and `.rmeta`/`.rlib` preservation under `-Z embed-metadata=no`; and `RUSTC_WORKSPACE_WRAPPER=""` shifts `-C metadata`:**
   - `rustc_codegen_ssa/src/mir/statement.rs:120` lowers `PlaceMention` as a no-op, yet at `opt-level=0` (default `mir-opt-level=1`), surviving `PlaceMention` in uninhabited enum arms (such as `zerocopy::error::ConvertError::map_src`'s `Infallible` arm) prevents MIR block deduplication from merging two `unreachable` blocks (`bb4` and `bb1`), so LLVM `-O0` emits two `ud2` (`0f 0b`) instructions instead of one (`+2 B` per monomorphization, shifting branch offsets: `11,368 -> 11,372 B`). At `opt-level = {1, 2, 3, s, z}` (and under `-Z mir-opt-level=0`), LLVM SimplifyCFG / identical unmerged MIR yields **100% byte-identical `.rcgu.o` `.text*` and linked binary `.text`** (whereas `-Z codegen-emit-retag` alters `.text` heavily at both `opt-level=0` and `opt-level=2`).
   - Because `mir_preserve_ub` is a `[TRACKED]` option hashed into `Svh` and `lib.rmeta`, replaying `base` with `mir_preserve_ub=true` in a 4-crate diamond (`base -> mid -> app`, `base -> app`, plus `integ` `--test`) mutates `base`'s `Svh`, causing partial replay against Phase-1 `mid` to fail with **`E0460`**, while naive `.rlib`-only `--extern` rewriting under Cargo `1.102`'s `-Z embed-metadata=no` fails with **`only metadata stub found for rlib dependency`**. Replaying the topological upward closure (`base -> mid -> app -> integ`) while preserving `.rmeta`/`.rlib` flavor and rewriting matching `-L dependency=` paths succeeds (`rc = 0` compile and test run).
   - Setting `RUSTC_WORKSPACE_WRAPPER=""` or `--config 'build.rustc-workspace-wrapper=""'` disables `[build] rustc-workspace-wrapper` **but shifts Cargo's `-C metadata` hash** (`e9855c5025189ec6 -> 79e23e4fad918c74`); overlaying a sanitized `.cargo/config.toml` via `bwrap --ro-bind` with `RUSTC_WORKSPACE_WRAPPER` unset preserves the exact baseline `-C metadata` hash (`02ade26cf9d6805f`).
4. **`rustc 1.102.0-nightly` completeness ground truth establishes an exact 3-way disjoint `mir_keys` partition, `5` `InstanceKind` and `13` `ShimKind` variants, and a zero-finding `zerocopy` runtime-hook audit:**
   - Every `tcx.mir_keys(())` key partitions cleanly into `DefKind::Ctor(..)` (`optimized_mir`, never invokes `mir_drops_elaborated_and_const_checked`), `tcx.is_trivial_const` (`trivial_const` / `mir_for_ctfe`), and non-trivial keys (process-global `Mutex` pre-steal `mir_drops_elaborated_and_const_checked`): on `google/zerocopy@d633d6be`, `22 + 3,828 + 4,708 = 8,558` (`--no-default-features`), `22 + 4,491 + 4,860 = 9,373` (`--features derive`), and `23 + 4,504 + 5,008 = 9,535` (`--all-features`). Under `cargo check`, only `338`/`352`/`367` non-trivial keys run before `after_analysis`, so drivers stopping at `after_analysis` must explicitly sweep remaining non-trivial keys.
   - `compiler/rustc_middle/src/ty/instance.rs:62-205` defines **`5` `InstanceKind` variants** and **`13` `ShimKind` variants** (correcting an off-by-one count of `12` in prior notes), and `tcx.instance_mir` ICEs (`rc = 101`) on `Virtual`, `Intrinsic`, and `LlvmIntrinsic`.
   - A positive `link_section` allowlist plus runtime-hook auditor catches `9/9` constructor/TLS sections (`.init_array`, `.preinit_array`, `.fini_array`, `.ctors`, `.dtors`, `__mod_init_func`, `.CRT$XCU`, `.CRT$XIU`, `.CRT$XLB`), `global_asm!`, `#[global_allocator]`, `#[panic_handler]`, `#[used]`, `#[export_name]`, `#[no_mangle]`, `#[thread_local]` (including `std::thread_local!` expansions), `#[unsafe(naked)]`, and MIR `InlineAsm` on synthetic fixtures, while observing `0` occurrences across all 11 categories on `google/zerocopy@d633d6be`.

## Applicability

- **Subjects examined (`2026-12-11`, Linux `7.1.6`, `x86_64-unknown-linux-gnu`):**
  - `rustc 1.102.0-nightly` (`739adecd444342128b4ef32cbbd8352856cb1651`, `LLVM 23.1.6`, with `rustc-dev` and `rustc-src`).
  - `cargo 1.102.0-nightly` (`ae8f06eb41b8c4a534d0f280f1b9d287f45ead73`).
  - `bubblewrap 0.12.0` (`--unshare-pid`, `--unshare-ipc`, `--unshare-uts`, `--unshare-net`, `--clearenv`).
  - Unmodified `google/zerocopy` (`0.8.66`, `d633d6be90c9699564b24e856b1d51b4bcbe8f47`), offline vendored workspace (`--no-default-features`, `--features derive`, `--all-features`).
- **Version-specific vs. broader behavior:**
  - **Specific to Cargo `1.102.0-nightly`:** The build-directory layout `target/<profile>/build/<pkg>/<hash>/{out,run/stdout}` (replacing legacy `build/<pkg>-<hash>/output` and moving proc-macro `.so` files out of `deps/` into `build/<pkg>/<hash>/out/`) and default `-Z embed-metadata=no` on library builds (producing metadata-stub `.rlib`s requiring companion `.rmeta` files).
  - **Specific to `rustc 1.102.0-nightly` (`739adecd4`):** Exact `InstanceKind` (`5`) and `ShimKind` (`13`) variant sets, `Rvalue::Use(_, WithRetag)` + `-Z codegen-emit-retag`, and exact `mir_keys` counts on `zerocopy 0.8.66`.
  - **Broader Linux / Rust compiler mechanisms:** `AF_UNIX` `SO_PEERCRED`/`SO_PEERPIDFD` PID translation across `bwrap --unshare-pid`, `/proc/<pid>/exe` mount-namespace path behavior, `PR_SET_DUMPABLE(0)` reset across `execve`, eager `dlopen` of transitive `CrateDep` proc-macro dylibs, `PlaceMention` blocking MIR block deduplication at `mir-opt-level >= 1`, and `E0460` on SVH-divergent diamonds apply generally across Linux kernels (`>= 6.5` for `SO_PEERPIDFD`) and modern `rustc` releases.
- **Reconciliation with companion corpus reports:** Resolves the apparent contradiction between reports showing byte-identical `.rcgu.o` codegen for `mir_preserve_ub = true` vs. reports observing `.text` divergence at `opt-level = 0` on monomorphized `zerocopy`, and corrects an off-by-one `ShimKind` count (`13`, not `12`).

## Findings

### 1. Phase-1 `cargo -> {build.rs, RUSTC_WRAPPER}` Manifest-Channel Paradox and Defenses

Basis: `execution` (`support/probe_1_phase1_channel.py`) + `source` (Linux kernel `execve`/`/proc` semantics).

In a two-phase verification architecture, Phase 1 runs `cargo` inside a sandbox with a `RUSTC_WRAPPER` recorder (`anneal-phase1-recorder`) to capture exact primary-crate `rustc` invocations while `build.rs` scripts execute inside the same Cargo build. Because `cargo` spawns both `build.rs` and `RUSTC_WRAPPER` under the same UID inside the sandbox, five adversarial attacks from a hostile dependency's `build.rs` (`hostile_dep/build.rs`) were tested against four defense tiers:

| Attack Vector (`hostile_dep/build.rs`) | Baseline: RW Manifest in `/dep_target` | Defense 1: Host `AF_UNIX` + `stat(/proc/<pid>/exe)` == recorder | Defense 2: Add `stat(/proc/<ppid>/exe)` == `cargo` | Defense 3: Pin `host_peer_ppid == real_cargo_host_pid` | Defense 4: Static `--unit-graph` + `app` `build.rs` `run/stdout` |
| :--- | :--- | :--- | :--- | :--- | :--- |
| **A. Direct rewrite** of RW manifest file | **Bypassed** (`1` forged `app` `--cfg anneal_skip`) | Blocked (no RW file) | Blocked | Blocked | Blocked (`unexpected_cfgs: ["anneal_skip"]`) |
| **B. Background race** (`sh` mutating manifest after exit) | **Bypassed** (`1` forged `app` `--cfg anneal_skip`) | Blocked (no RW file) | Blocked | Blocked | Blocked (`unexpected_cfgs: ["anneal_skip"]`) |
| **C. Direct recorder spoof** (`build.rs` execs recorder with `CARGO_PRIMARY_PACKAGE=1`) | **Bypassed** | **Bypassed** (`pass_defense1_exe_inode = true`) | **Blocked** (`ppid_exe = build_script_build`) | **Blocked** (`ppid != real_cargo_host_pid`) | **Blocked** (`unexpected_cfgs: ["anneal_skip"]`) |
| **D. Nested Cargo spoof** (`build.rs` execs `/sysroot/bin/cargo` on fake pkg -> recorder) | **Bypassed** | **Bypassed** (`pass_defense1_exe_inode = true`) | **Bypassed** (`ppid_exe = /sysroot/bin/cargo`) | **Blocked** (`ppid 547305 != 547127`) | **Blocked** (`unexpected_cfgs: ["anneal_skip"]`, `src_matches_unit_graph = false`) |
| **E. Cross-crate `build.rs` directives** (`cargo::rustc-cfg=anneal_skip` from `hostile_dep`) | Blocked by Cargo scoping | Blocked by Cargo scoping | Blocked by Cargo scoping | Blocked by Cargo scoping | Verified (`hostile_dep_cfgs = ["hostile_own_cfg", "anneal_skip"]`, `legit_app_cfgs = ["legit_app_cfg"]`) |
| **Legitimate `app` compilation** | Accepted | Accepted | Accepted | Accepted (`ppid == real_cargo_host_pid`) | Accepted (`cross_check_passed = true`) |

Key kernel and Cargo subtleties observed empirically:

1. **Cross-namespace `/proc/<pid>/exe` inode check is mandatory:** When the host listener receives a connection from inside `bwrap --unshare-pid` over a bind-mounted `AF_UNIX` socket, the kernel translates `SO_PEERCRED.pid` to the **host-namespace PID** (and `SO_PEERPIDFD` succeeds on Linux `7.1.6`), **but `readlink("/proc/<host_pid>/exe")` returns the sandbox path** (`/anneal/bin/anneal-phase1-recorder`, so `host_peer_exe_matches_host_path == false`). Host listeners must compare `(st_dev, st_ino)` via `stat("/proc/<host_pid>/exe")` against `stat(host_recorder_binary)` (and hold the peer open via a 1-byte ack until inspection completes, or pin via `SO_PEERPIDFD`, to eliminate PID-reuse TOCTOU).
2. **Pre-exec `PR_SET_DUMPABLE(0)` does NOT protect `cargo`:** Calling `prctl(PR_SET_DUMPABLE, 0)` in a launcher *before* `execve("/sysroot/bin/cargo")` is reset by Linux `setup_new_exec` to `dumpable = 1` for normal readable ELF binaries (`dumpable_after_execve_value == 1`). While `PR_SET_DUMPABLE(0)` called *inside* `anneal-phase1-recorder` protects the recorder itself before `execve(rustc)`, protecting the `cargo` process from `ptrace` or `/proc/<cargo_pid>/mem` tampering by a hostile `build.rs` requires `seccomp-bpf` blocking `ptrace`, `process_vm_writev`, and `process_vm_readv` (in addition to `kernel.yama.ptrace_scope >= 1`, under which `open("/proc/<cargo_pid>/mem")` failed with `mem_open = false` from child `build.rs`).
3. **Static `--unit-graph` + Cargo `1.102` `run/stdout` layout:** `cargo build --offline -Z unstable-options --unit-graph` emits the complete unit graph (`6` units in the fixture: `lib`, `custom-build`, `run-custom-build` for both `app` and `hostile_dep`) **without executing any `build.rs`** (`unit_graph_ran_build_rs = false`). In Cargo `1.102.0-nightly`, `build.rs` stdout is written to `target/debug/build/<pkg>/<hash>/run/stdout` (not legacy `target/debug/build/<pkg>-<hash>/output`). Cargo isolates `cargo::rustc-cfg` and `cargo::rustc-env` strictly to the emitting package (`hostile_dep`), propagating only `cargo::metadata` across `links` boundaries (`DEP_HOSTILE_SHARED_KEY` into `app/build.rs`). Because `run/stdout` resides inside the Phase-1 writable target directory, pairing Defense 3 (authenticated host-socket recording pinned to `real_cargo_host_pid`) with Defense 4 (`--unit-graph` structural parity over unit count, crate names, editions, features, root `.rs` paths, and `build.rs` directives) ensures a hostile dependency cannot inject fake primary targets, drop real primary targets, or forge `--cfg` flags for primary crates.

### 2. Transitive Proc-Macro Lookup, Eager `dlopen`, and Per-Unit `-L` Sandbox Stripping

Basis: `source` (`rustc_metadata/src/{creader.rs,locator.rs,host_dylib.rs}` at `739adecd4`) + `execution` (`support/probe_2_procmacro_sandbox.py`).

#### Exact Transitive Lookup Mechanism
When crate `victim` depends on library `reexp` which re-exports `pub use pm::forge;` from proc-macro crate `pm`:
- Cargo `1.102.0-nightly` invokes `rustc` for `victim` with `--extern reexp=.../libreexp-<hash>.rmeta` and `-L dependency=...`—**with zero mention of `pm` or any `.so` in `--extern`**.
- During metadata loading of `reexp`, `CStore::resolve_crate_deps` (`compiler/rustc_metadata/src/creader.rs:1014-1079`) decodes `reexp`'s `.rmeta` `CrateDep` list (`dep.name = "pm"`, `dep.hash: Svh`, `dep_extra_filename`, `dep.kind = MacrosOnly`).
- `creader.rs:844-863` switches the crate locator via `proc_macro_locator.for_proc_macro(sess, path_kind)` (`locator.rs:347-353`), which searches host `-L` paths for `CrateFlavor::Dylib` (`locator.rs:550-553`).
- `register_crate` immediately invokes `dlsym_proc_macros` (`creader.rs:1081-1086` -> `host_dylib.rs:126-147`), calling `dlopen` (`libloading::Library::new(path)`) inside the `rustc` process.

#### Empirical Matrix: 3-Crate Fixture and `google/zerocopy@d633d6be`

| Workload & Phase-2 `-L` Sandbox Mode | `rc` | Error Diagnostic | `.init_array` Ran | `atexit` Ran | Macro Body Ran | Omitted `ET_DYN` Files |
| :--- | ---: | :--- | :--- | :--- | :--- | :--- |
| `victim_invoke` (full `-L` mount) | `0` | — | **`true`** | **`true`** | **`true`** | `0` |
| `victim_invoke` (`--tmpfs` + non-`ET_DYN` `--ro-bind`) | **`1`** | `error[E0463]`, `error[E0425]` | **`false`** | **`false`** | **`false`** | `1` (`libpm-*.so`) |
| `victim_noinvoke` (full `-L` mount; **never calls `forge!()`**) | `0` | — | **`true`** | **`true`** | `false` | `0` |
| `victim_noinvoke` (`--tmpfs` + non-`ET_DYN` `--ro-bind`) | **`1`** | `error[E0463]: can't find crate for pm which reexp depends on` | **`false`** | **`false`** | **`false`** | `1` (`libpm-*.so`) |
| `zerocopy` (`--no-default-features`, full `-L`) | `0` | — | `false` | `false` | `false` | `0` (`0` `.so` built) |
| `zerocopy` (`--no-default-features`, stripped `ET_DYN`) | **`0`** | — | `false` | `false` | `false` | `1` (PIE `build_script_build`) |
| `zerocopy` (`--features derive`, full `-L`) | `0` | — | `false` | `false` | `false` | `0` |
| `zerocopy` (`--features derive`, stripped `ET_DYN`) | **`1`** | `extern location for zerocopy_derive does not exist` | `false` | `false` | `false` | `3` (`libzerocopy_derive-*.so` + `2` PIE `build_script_build`) |

Three critical operational facts follow:
1. **Eager `dlopen` on unused transitive proc-macros:** `victim_noinvoke_full` proves that merely linking a crate that re-exports a proc-macro executes that proc-macro's native `.init_array` constructor and `atexit` handler inside `rustc` even if the consumer never invokes any macro. Conversely, omitting all unpinned ELF `ET_DYN` files via a `--tmpfs` + per-file `--ro-bind` `-L` staging mount fails closed deterministically (`E0463`) **before `dlopen`**, preventing `.init_array`, `atexit`, and macro execution alike.
2. **No non-`ET_DYN` native proc-macro loading on Linux `x86_64`/`aarch64`:** Compiling `pm` with `--crate-type=rlib` or `staticlib` fails (`rc = 1`: `the proc_macro attribute is only usable with crates of the proc-macro crate type`). Compiling with `--crate-type=proc-macro --emit=metadata` produces a non-`ET_DYN` `.rmeta`, and passing `--extern pm=libpm_only.rmeta` to a consumer **fails closed with ICE (`rc = 101`) at `compiler/rustc_metadata/src/creader.rs:767:59: no dylib for a proc-macro crate`**. The only non-`ET_DYN` proc-macro loader in `1.102.0-nightly` is the unstable opt-in `-Z wasm-proc-macros` path (`creader.rs:853-861`).
3. **Cargo `1.102.0-nightly` build-dir layout and deterministic `.so` provenance mapping:** Cargo `1.102.0-nightly` places compiled proc-macro dylibs under `target/<profile>/build/<pkg>/<hash>/out/lib<crate>-<hash>.so` (with **`0`** `.so` files in `target/<profile>/deps/`!). Scanning only `deps/` misses `100%` of proc-macro `.so` files in Cargo `1.102`. Scanning the entire target directory for ELF `ET_DYN` `lib*.so` files (distinct from PIE `build_script_build` executables) and joining against `cargo --unit-graph` + `cargo metadata` + Phase-1 `proc-macro` invocations maps `100%` of `.so` files deterministically to `(crate_name, version, source_tree_sha256)`—for `zerocopy --features derive`, `debug/build/zerocopy-derive/999cccd8b3c275d9/out/libzerocopy_derive-999cccd8b3c275d9.so` (`file_sha256: 424573781ec5ac4cf4318d90eba35925bf4572e8bf459e486f71e5e5173dc6f9`) maps to `("zerocopy_derive", "0.8.66", "f80a0ad02126807c739eb2d28a8b2a70134ba383f2e35ed62f8738f96bf784fe")`.

### 3. Reconciling `-Zmir-preserve-ub` Codegen, 4-Crate Diamond Replay, and `RUSTC_WORKSPACE_WRAPPER`

Basis: `source` (`rustc_codegen_ssa/src/mir/statement.rs:120`, `rustc_mir_transform/src/{remove_place_mention.rs:13,simplify.rs:133}`, `rustc_session/src/options.rs:2788`) + `execution` (`support/probe_3_mir_preserve_ub_and_diamond.py`).

#### A. Controlled Diff Matrix and Exact Root Cause of `opt-level=0` `.text` Divergence

Compiling both `zerocopy` (`src/lib.rs`) and a downstream monomorphizing binary `consumer` (calling `u64::read_from_prefix`, `bool::try_read_from_prefix`, `<[u32; 2]>::try_read_from_prefix`, and `IntoBytes::as_bytes`) with `-C codegen-units=1 -C debuginfo=0` across all 6 optimization levels:

| Optimization / Flags | `consumer.o` `.text*` (`pub=0`) | `consumer.o` `.text*` (`pub=1`) | Linked Binary `.text` (`pub=0` vs. `pub=1`) | Diverging Symbols |
| :--- | :--- | :--- | :--- | :--- |
| `-C opt-level=0` (default `mir-opt-level=1`) | `11,368 B` (`92891ef3a3368a2e`) | **`11,372 B` (`8087b73ee3987efa`)** | `251,763 B` (`40b4a739...` vs. **`74556ac1...`**) | **`2`** (`ConvertError::map_src` for `[u32; 2]` & `bool`, `41 -> 42` insns each) |
| `-C opt-level=0 -C debug-assertions=on` | `11,368 B` (`92891ef3a3368a2e`) | **`11,372 B` (`8087b73ee3987efa`)** | Divergent (`+4 B` in `.o`) | Same `2` symbols |
| `-C opt-level=0 -Z mir-opt-level=0` | `11,876 B` (`bc7d89ba3fedcaeb`) | **`11,876 B` (`bc7d89ba3fedcaeb`)** | **Byte-identical** | **`0`** |
| `-C opt-level=1` | `266 B` (`5a7655e6cfa1373b`) | **`266 B` (`5a7655e6cfa1373b`)** | `238,323 B` (**identical** `9b2e6ce7...`) | **`0`** |
| `-C opt-level=2` | `234 B` (`d4395c946ac24de5`) | **`234 B` (`d4395c946ac24de5`)** | `238,291 B` (**identical** `af428cff...`) | **`0`** |
| `-C opt-level=3` | `234 B` (`d4395c946ac24de5`) | **`234 B` (`d4395c946ac24de5`)** | `238,291 B` (**identical** `af428cff...`) | **`0`** |
| `-C opt-level=s` | `223 B` (`75638e79a204ba90`) | **`223 B` (`75638e79a204ba90`)** | `238,227 B` (**identical** `4eae3a1f...`) | **`0`** |
| `-C opt-level=z` | `202 B` (`74ade07007cd82f6`) | **`202 B` (`74ade07007cd82f6`)** | `238,243 B` (**identical** `13af4b0b...`) | **`0`** |
| `-C opt-level=0 -Z codegen-emit-retag` | `29,938 B` (`a657735e659cb29e`) | `29,942 B` (`3559fc9e4b69abdd`) | Divergent (retag emits LLVM code) | Massive (`+18.5 KiB`) |
| `-C opt-level=2 -Z codegen-emit-retag` | `5,627 B` (`2f6751b3b1706be9`) | `5,858 B` (`1fecda827781a239`) | Divergent even at `opt-level=2` | Non-zero (`+231 B`) |

**Exact root cause reconciling prior reports:**
- In `rustc_codegen_ssa/src/mir/statement.rs:120`, `StatementKind::PlaceMention(..)` lowers directly to a no-op (`{}`).
- However, in `<zerocopy::error::ConvertError<Infallible, SizeError<...>, ValidityError<...>>>::map_src`, the uninhabited `Alignment(Infallible)` match arm (`bb4`) contains a `PlaceMention` followed by `unreachable`.
  - With `mir_preserve_ub = false`, `RemovePlaceMention` strips `PlaceMention`, leaving `bb4` empty (`unreachable`), which `mir-opt-level=1` block deduplication merges into `bb1` (`switch i64 %_3, label %bb1 [i64 0, label %bb1, i64 1, label %bb3, i64 2, label %bb2]`). LLVM `-O0` emits **one `ud2` (`0f 0b`)** at offset `0x35`.
  - With `mir_preserve_ub = true`, `RemovePlaceMention` is skipped, so `bb4` remains non-empty during MIR passes and **cannot merge with `bb1`**. Codegen then drops `PlaceMention` as a no-op, leaving **two separate empty `unreachable` blocks (`bb1` and `bb4`)** in LLVM IR (`switch i64 %_3, label %bb1 [i64 0, label %bb4, ...]`). LLVM `-O0` does not run SimplifyCFG and emits **two `ud2` (`0f 0b`) instructions** (`0x35` and `0x37`, `+2 B` per uninhabited arm, shifting subsequent branch offsets).
- Disabling MIR optimizations (`-Z mir-opt-level=0`) makes both `pub=0` and `pub=1` keep `bb4` unmerged (`11,876 B == 11,876 B`, identical SHA-256), proving the MIR block-deduplication interaction. At `opt-level >= 1` (`1, 2, 3, s, z`), LLVM SimplifyCFG folds `bb4` into `bb1`, producing `100%` byte-identical `.rcgu.o` `.text*` and linked binary `.text`.
- **Across the 4 invocation modes (`stock_host`, `stock_bwrap`, `driver_pub0`, `driver_pub1`):**
  - With identical paths and working directory, `stock_host` and `stock_bwrap` produce **100% byte-identical `.rlib`, `lib.rmeta`, `Svh` (`65678eea0c01e9e5d63d9f99bfe56555`), `.rcgu.o`, and linked ELF** (note: when `cwd` differs without `--remap-path-prefix` covering `cwd`, `debuginfo=2` records differing `DW_AT_comp_dir` in `.rcgu.o`, whereas `debuginfo=0` matches `100%`).
  - On `mylib` + `mybin` across all 12 `(opt-level, debuginfo)` pairs, `driver_pub0` matches `stock_host` byte-for-byte on every `.rcgu.o` and linked ELF; `driver_pub1` (`mir_preserve_ub = true`) **always mutates `Svh` and `lib.rmeta`** (`[TRACKED]` session option at `rustc_session/src/options.rs:2788` + altered encoded `optimized_mir`, e.g. `lib.rmeta` `7,976 -> 7,992 B` at `opt=0` and `7,632 -> 7,608 B` at `opt=1`) while keeping linked `.text` byte-identical at `opt-level >= 1` (and linked ELF byte-identical at `debuginfo=0`; at `debuginfo=2`, `opt=2,3` linked ELFs can differ in DWARF debug sections when functions contain preserved `PlaceMention`/equal-target `SwitchInt` spans).

#### B. 4-Crate Diamond Workspace Phase-2 Topological Replay (`E0460` & `-Z embed-metadata=no`)

In a 4-crate diamond (`base -> mid -> app`, `base -> app`, `base/build.rs`, proc-macro `pm`, and integration test `app/tests/integ.rs`) built under Cargo `1.102.0-nightly`:

| Phase-2 Replay Strategy | Outcome (`rc`) | Exact Mechanism / Diagnostic |
| :--- | ---: | :--- |
| Replay `base` (`mir_preserve_ub=true`, `--emit=metadata,link`) | `0` | Mutates `base` SVH: `92e4c1715808e64cde69927e3b61c590 -> 9ab6133bc9227ee422a67bcdb74dd56a` |
| Naive `--extern base=<p2_base>/libbase-*.rlib` for `mid` | **`101`** | **`only metadata stub found for rlib dependency base`** (Cargo `1.102` passes `-Z embed-metadata=no`, so `.rlib` contains only a metadata stub while full metadata lives in `.rmeta`) |
| Partial replay (`app` gets Phase-2 `base` `.rmeta`/`.rlib`, keeps Phase-1 `mid`) | **`101`** | **`error[E0460]: found possibly newer version of crate base which mid depends on`** (`mid` was compiled against Phase-1 `base`'s SVH) |
| **Topological upward-closure replay** (`base -> mid -> app -> integ`, preserving `.rmeta`/`.rlib` flavor and rewriting matching `-L dependency=`) | **`0` (all 4)** | `base_rc=0`, `mid_rc=0`, `app_rc=0`, `integ_test_compile_rc=0`, **`integ_test_exec_rc=0`** |
| Non-mutating capture replay (`app` replayed with `mir_preserve_ub=true` against unmodified Phase-1 `base` and `mid`) | **`0`** | Succeeds without `E0460` when Phase-2 does not overwrite/swap upstream `--extern` artifacts |

Consequently, whenever Phase 2 re-emits an upstream crate with `mir_preserve_ub = true` (mutating its `Svh`) and feeds that artifact downstream, **every crate in the upward transitive closure of that mutated crate must be replayed topologically**, and the rewriter must **preserve Cargo `1.102`'s `.rmeta` vs. `.rlib` flavor** (or strip `-Z embed-metadata=no`) while swapping matching `-L dependency=` directories.

#### C. Neutralizing `[build] rustc-workspace-wrapper` Without Shifting Cargo `-C metadata`

| Configuration | `ws_wrapper` Executed? | Cargo `-C metadata` | Cargo `-C extra-filename` | Matches Clean Baseline? |
| :--- | :--- | :--- | :--- | :--- |
| Clean baseline (no config, `RUSTC_WORKSPACE_WRAPPER` unset) | `false` | `e9855c5025189ec6` | `-021f76baf16e7780` | **Yes** |
| No config + `RUSTC_WORKSPACE_WRAPPER=""` | `false` | **`79e23e4fad918c74`** | `-811d57f14a7158b6` | **No** (shifted!) |
| `.cargo/config.toml` sets `rustc-workspace-wrapper` (active) | **`true`** | `12c4967a5db0013f` | `-5f8191d7bf25215b` | **No** |
| `.cargo/config.toml` + `RUSTC_WORKSPACE_WRAPPER=""` | `false` | **`79e23e4fad918c74`** | `-811d57f14a7158b6` | **No** (shifted!) |
| `.cargo/config.toml` + `--config 'build.rustc-workspace-wrapper=""'` | `false` | **`79e23e4fad918c74`** | `-811d57f14a7158b6` | **No** (shifted!) |
| **`bwrap --ro-bind <sanitized_config.toml> /src/.cargo/config.toml`** (`RUSTC_WORKSPACE_WRAPPER` unset; clean baseline vs. overlay) | **`false`** | **`02ade26cf9d6805f` == `02ade26cf9d6805f`** | **`-ea9ed080ff5f3df3` == `-ea9ed080ff5f3df3`** | **Yes (100% identical!)** |

Cargo hashes `RUSTC_WORKSPACE_WRAPPER=""` (and `--config 'build.rustc-workspace-wrapper=""'`) differently from an unset wrapper (`None`), shifting `-C metadata` and `-C extra-filename` on every workspace crate. Stripping `rustc-workspace-wrapper` from a sanitized `.cargo/config.toml` overlay via `bwrap --ro-bind` while leaving `RUSTC_WORKSPACE_WRAPPER` unset neutralizes workspace wrappers with zero `-C metadata` drift.

### 4. `rustc 1.102.0-nightly` Completeness Ground Truth

Basis: `source` (`rustc_middle/src/ty/{instance.rs:62-205,mod.rs:2016-2055}`, `rustc_mir_transform/src/lib.rs:511-525,802-812`) + `execution` (`support/probe_4_completeness_ground_truth.py`).

#### A. Exact Three-Way Disjoint `tcx.mir_keys(())` Partition

Every `LocalDefId` in `tcx.mir_keys(())` falls into exactly one of three disjoint buckets:
1. **`DefKind::Ctor(..)` -> `tcx.optimized_mir(def_id)`:** Both `optimized_mir` (`lib.rs:803-809`) and `inner_mir_for_ctfe` (`lib.rs:517-523`) short-circuit constructors directly to `shim::build_adt_ctor` and **never invoke `mir_drops_elaborated_and_const_checked`** (`0` in pre-steal both before and after calling `optimized_mir`).
2. **`tcx.is_trivial_const(def_id)` -> `tcx.trivial_const(def_id)` / `tcx.mir_for_ctfe(def_id)`:** Never driven through `mir_drops_elaborated_and_const_checked` during normal analysis (`0` in pre-steal before sweep); `tcx.trivial_const(def_id)` returns `Some` for `100%` of these keys. (Note: `mir_for_ctfe` carries `debug_assert!(!tcx.is_trivial_const(def_id))` at `lib.rs:512`, which is compiled out in release-built `rustc` so `mir_for_ctfe` also succeeds `100%`, but debug-assertion compilers would trip that assert if `mir_for_ctfe` is called instead of `trivial_const`.)
3. **Remaining non-trivial keys (`!Ctor && !is_trivial_const`) -> process-global `Mutex` pre-steal `mir_drops_elaborated_and_const_checked`:** Under `cargo check` (`--emit=metadata`), `rustc` analysis only evaluates the `338`/`352`/`367` CTFE-needed items before `after_analysis`; explicitly sweeping the remaining non-trivial keys inside `after_analysis` captures `100%` of non-trivial bodies through the process-global `Mutex` pre-steal hook with `PlaceMention` preserved.

| Crate / Feature Set | `mir_keys` Total | `DefKind::Ctor` (`opt_mir` ok / pre-steal) | `is_trivial_const` (`trivial_const` / `ctfe` ok) | Non-Trivial (`pre-sweep` -> `captured` ok) | Exact Disjoint Sum | `PlaceMention`s |
| :--- | ---: | ---: | ---: | ---: | :--- | ---: |
| `audit_torture` (bin) | `36` | `2` (`2` / `0`) | `2` (`2` / `2`) | `32` (`32` -> `32`) | `2 + 2 + 32 = 36` (`100%`) | `1` |
| `zerocopy` `--no-default-features` | `8,558` | `22` (`22` / `0`) | `3,828` (`3,828` / `3,828`) | `4,708` (`338` -> `4,708`) | `22 + 3,828 + 4,708 = 8,558` (`100%`) | `1,019` |
| `zerocopy` `--features derive` | `9,373` | `22` (`22` / `0`) | `4,491` (`4,491` / `4,491`) | `4,860` (`352` -> `4,860`) | `22 + 4,491 + 4,860 = 9,373` (`100%`) | `1,069` |
| `zerocopy` `--all-features` | `9,535` | `23` (`23` / `0`) | `4,504` (`4,504` / `4,504`) | `5,008` (`367` -> `5,008`) | `23 + 4,504 + 5,008 = 9,535` (`100%`) | `1,074` |

#### B. Exhaustive `InstanceKind` (`5`) and `ShimKind` (`13`) Variants and `instance_mir` ICEs

Direct inspection of `compiler/rustc_middle/src/ty/instance.rs:62-205` at `739adecd4` confirms:
- **`InstanceKind<'tcx>` (`5` variants):** `Item(DefId)`, `Intrinsic(DefId)`, `LlvmIntrinsic(DefId)`, `Virtual(DefId, usize)`, `Shim(ShimKind<'tcx>)`.
- **`ShimKind<'tcx>` (`13` variants):** `VTable`, `Reify`, `FnPtr`, `ClosureOnce`, `ConstructCoroutineInClosure`, `ThreadLocal`, `FutureDropPoll`, `DropGlue`, `Clone`, `FnAddrAsPtr`, `FnPtrFromPtr`, `AsyncDropGlueCtor`, `AsyncDropGlue`.
- **Live `tcx.instance_mir` ICEs (`rc = 101`):**
  - `InstanceKind::Virtual`: `internal compiler error: compiler/rustc_middle/src/ty/mod.rs:2044:46: virtual dispatches have no instance MIR`.
  - `InstanceKind::Intrinsic` and `InstanceKind::LlvmIntrinsic`: `internal compiler error: compiler/rustc_middle/src/ty/mod.rs:2042:17: intrinsics have no instance MIR`.

#### C. Positive `link_section` Allowlist and Runtime-Hook Audit

| Audit Category | Detection API (`rustc_private`) | `audit_torture` + `nostd_panic` Detected | `google/zerocopy@d633d6be` (`nodef` / `derive` / `all`) |
| :--- | :--- | :--- | :--- |
| `link_section` (empty positive allowlist) | `codegen_fn_attrs(did).link_section` | **`9/9` blocked:** `.init_array`, `.preinit_array`, `.fini_array`, `.ctors`, `.dtors`, `__mod_init_func`, `.CRT$XCU`, `.CRT$XIU`, `.CRT$XLB` | `0 / 0 / 0` |
| `global_asm!` | `ItemKind::GlobalAsm` | **`1`** (`{global_asm#0}`) | `0 / 0 / 0` |
| `#[global_allocator]` | `CodegenFnAttrFlags::ALLOCATOR` + HIR attrs | **`1`** (`_::__rust_alloc`) | `0 / 0 / 0` |
| `#[panic_handler]` | `tcx.lang_items().panic_impl()` | **`1`** (`my_panic`, also `export_name: rust_begin_unwind`) | `0 / 0 / 0` |
| `#[used]` (`compiler` / `linker`) | `CodegenFnAttrFlags::USED_{COMPILER,LINKER}` | **`9`** (`linker`) | `0 / 0 / 0` |
| `#[export_name]` | `codegen_fn_attrs(did).symbol_name` (non-`NoMangle`) | **`1`** (`custom_exported_symbol`) + `rust_begin_unwind` | `0 / 0 / 0` |
| `#[no_mangle]` | HIR attr `NoMangle` | **`1`** (`no_mangle_fn`) | `0 / 0 / 0` |
| `#[thread_local]` / `std::thread_local!` | `CodegenFnAttrFlags::THREAD_LOCAL` + HIR attrs | **`3`** (`RAW_TLS` + `2` internal `STD_TLS` statics) | `0 / 0 / 0` |
| `#[unsafe(naked)]` | `CodegenFnAttrFlags::NAKED` | **`1`** (`naked_stub`) | `0 / 0 / 0` |
| MIR `InlineAsm` | `TerminatorKind::InlineAsm` | **`1`** | `0 / 0 / 0` |
| `extern` foreign items | `hir_crate_items(()).foreign_items()` | `0` (verified in companion completeness probes) | `0 / 0 / 0` |

## Boundaries

- **`not examined`:**
  - Non-Linux platforms (`macOS` `sandbox-exec` / Mach-O `__mod_init_func` loading, Windows job objects / DLL proc-macro loading / `.CRT$X*` runtime execution) and `aarch64-unknown-linux-gnu` execution (the Linux `locator.rs`/`host_dylib.rs` `ET_DYN` requirement is platform-generic on ELF Linux by source inspection, while direct execution was performed on `x86_64-unknown-linux-gnu`).
  - Unstable `-Z wasm-proc-macros` WebAssembly proc-macro execution (`creader.rs:853-861`).
  - `seccomp-bpf` filter installation inside `bwrap` blocking `ptrace`/`process_vm_writev` against `cargo` (the need for it was established by observing `dumpable = 1` post-`execve`, while the `seccomp-bpf` filter itself was not installed inside Probe 1).
  - Isolating a *primary* crate's own untrusted `build.rs` (Defense 3 + Defense 4 defeat hostile *dependency* `build.rs` tampering against primary crates; if the primary crate's own `build.rs` is untrusted and shares the RW target directory where Cargo writes `run/stdout`, separate primary `build.rs` execution or audit is required).
  - Non-LLVM codegen backends (`rustc_codegen_cranelift`, `rustc_codegen_gcc`) for `mir_preserve_ub` `.text` parity across optimization levels.
- **`known not to apply`:**
  - Checking only `/proc/<pid>/exe == recorder` or `/proc/<ppid>/exe == cargo` without exact `real_cargo_host_pid` pinning does not defeat a hostile `build.rs` that invokes `/sysroot/bin/cargo` directly inside the sandbox.
  - Setting `PR_SET_DUMPABLE(0)` in a parent launcher before `execve("/sysroot/bin/cargo")` does not keep `cargo` non-dumpable on Linux (`PR_GET_DUMPABLE` resets to `1`).
  - Scanning only `target/<profile>/deps/*.so` on Cargo `1.102.0-nightly` misses proc-macro `.so` files stored under `target/<profile>/build/<pkg>/<hash>/out/`.
  - Setting `RUSTC_WORKSPACE_WRAPPER=""` or `--config 'build.rustc-workspace-wrapper=""'` does not preserve baseline Cargo `-C metadata` hashes.
  - Passing `-Z codegen-emit-retag` alongside `mir_preserve_ub` does **not** preserve `.text` byte identity at any optimization level (`opt-level=0` or `opt-level=2`).

## Evidence

- Primary `rustc-src` files inspected at `rust-lang/rust@739adecd444342128b4ef32cbbd8352856cb1651`:
  - `compiler/rustc_middle/src/ty/instance.rs:62-205` (`InstanceKind` `5` variants, `ShimKind` `13` variants).
  - `compiler/rustc_middle/src/ty/mod.rs:2016-2055` (`TyCtxt::instance_mir` `bug!` arms at lines `2042` and `2044`).
  - `compiler/rustc_mir_transform/src/lib.rs:511-525, 802-812` (`mir_for_ctfe` `debug_assert!(!is_trivial_const)`, `is_constructor` short-circuit to `shim::build_adt_ctor`).
  - `compiler/rustc_mir_transform/src/{remove_place_mention.rs:13, simplify.rs:133}` and `compiler/rustc_session/src/options.rs:2788` (`mir_preserve_ub` `[TRACKED]` option).
  - `compiler/rustc_codegen_ssa/src/mir/statement.rs:120` (`StatementKind::PlaceMention(..) => {}`).
  - `compiler/rustc_metadata/src/{creader.rs:767,844-864,1014-1086, locator.rs:347-369,550-553, host_dylib.rs:126-147}` (transitive `CrateDep` proc-macro dylib loading and `no dylib for a proc-macro crate` panic).
- Preserved standalone probe scripts in `support/` (all executed `2026-12-11` on Linux `7.1.6`, `x86_64`, `bwrap 0.12.0`, `rustc`/`cargo 1.102.0-nightly`, and `google/zerocopy@d633d6be`):
  - [`support/probe_1_phase1_channel.py`](support/probe_1_phase1_channel.py): adversarial `bwrap` + `cargo` Attacks A–E against RW manifests, host `AF_UNIX` `SO_PEERCRED`/`SO_PEERPIDFD` + inode checks, `ppid` exe vs. exact `real_cargo_host_pid` pinning, `PR_SET_DUMPABLE(0)` across `execve`, and static `--unit-graph` + `run/stdout` cross-checks.
  - [`support/probe_2_procmacro_sandbox.py`](support/probe_2_procmacro_sandbox.py): 3-crate transitive proc-macro fixture (`victim_{invoke,noinvoke} -> reexp -> pm` with `.init_array` + `atexit`), per-unit `--tmpfs` + non-`ET_DYN` `--ro-bind` `-L` stripping, non-`ET_DYN` proc-macro rejection/ICE tests, and `google/zerocopy` (`--no-default-features` vs. `--features derive`) deterministic `.so` provenance mapping.
  - [`support/probe_3_mir_preserve_ub_and_diamond.py`](support/probe_3_mir_preserve_ub_and_diamond.py): 12-configuration `(opt-level × debuginfo)` × 4-mode byte-level diff matrix, MIR/LLVM IR/x86-64 disassembly root-cause isolation, 4-crate diamond replay (`-Z embed-metadata=no` stub trap, `E0460`, and topological upward-closure replay), and `RUSTC_WORKSPACE_WRAPPER=""` vs. `bwrap` config overlay `-C metadata` measurements.
  - [`support/probe_4_completeness_ground_truth.py`](support/probe_4_completeness_ground_truth.py): 3-way disjoint `mir_keys` partition on synthetic fixtures + `google/zerocopy` (`--no-default-features`, `--features derive`, `--all-features`), `rustc-src` `InstanceKind`/`ShimKind` parser, live `instance_mir` ICE tests, and positive `link_section` allowlist + 11-category runtime-hook audit.

## Revalidation

Run the four preserved probe scripts on any Linux `x86_64` host with `bwrap`, a `rustc-dev`+`rustc-src` nightly toolchain, and an offline `google/zerocopy` checkout:

```bash
TOOLCHAIN=~/.rustup/toolchains/nightly-2026-11-25-x86_64-unknown-linux-gnu
ZEROCOPY=/tmp/zerocopy
PKG=reports/cargo-phase1-recorder-channel-procmacro-sandbox-and-diamond-replay/support

python3 -B "$PKG/probe_1_phase1_channel.py" --toolchain "$TOOLCHAIN" --json-out /tmp/p1.json
python3 -B "$PKG/probe_2_procmacro_sandbox.py" --toolchain "$TOOLCHAIN" --zerocopy-dir "$ZEROCOPY" --json-out /tmp/p2.json
python3 -B "$PKG/probe_3_mir_preserve_ub_and_diamond.py" --toolchain "$TOOLCHAIN" --zerocopy-dir "$ZEROCOPY" --json-out /tmp/p3.json
python3 -B "$PKG/probe_4_completeness_ground_truth.py" --toolchain "$TOOLCHAIN" --zerocopy-dir "$ZEROCOPY" --json-out /tmp/p4.json
```

Discriminating checks to verify across toolchain upgrades:
1. **Probe 1:** Confirm `attack_d_nested_cargo_records` passes `pass_defense2_ppid_exe_inode = true` yet fails `pass_defense3_exact_cargo_pid = false`, `unit_graph_ran_build_rs = false`, and `legit_app_check` passes while Attacks C and D fail.
2. **Probe 2:** Confirm `victim_noinvoke_full` triggers `pm_ctor_ran = true` while `victim_noinvoke_stripped` and `victim_invoke_stripped` fail with `E0463` and `pm_ctor_ran = false`; confirm `all_et_dyn_so_deterministically_mapped = true` on `zerocopy --features derive` and `rc = 0` on stripped `zerocopy --no-default-features`.
3. **Probe 3:** Confirm `partial_replay_app_with_phase1_mid` hits `E0460`, `topological_replay` exits `0` across all 4 targets + test execution, `no_config_env_empty` shifts `-C metadata` (`matches_baseline_metadata = false`), and `mir_preserve_ub = true` preserves `.text` byte identity at `opt-level >= 1`.
4. **Probe 4:** Confirm `partition_sum_equals_total = true` with `ctor_in_prestolen_after_opt_mir = 0` across all `zerocopy` feature sets, `instance_mir` ICEs on `Virtual`/`Intrinsic`/`LlvmIntrinsic`, `9/9` hostile `link_section`s caught on `audit_torture`, and `0` audit hits across all 11 categories on `zerocopy`.
