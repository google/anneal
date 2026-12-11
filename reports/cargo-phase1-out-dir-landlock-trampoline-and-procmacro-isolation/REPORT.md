# Shared-Target Phase-1 Blast Radius, Per-Unit `OUT_DIR` Landlock Build-Script Trampoline, Clean Phase-2 Proc-Macro Rebuild Trade-Offs, and `cargo metadata` / `--unit-graph` Execution & Feature-Unification Bleed

## Summary

Empirical probes on Linux `7.1.6` (`x86_64`, Landlock ABI 9), `Cargo`/`rustc 1.102.0-nightly` (`3ef0c22cdb86ac42dc6b8f0f1ec36857daa6f2a1`), `google/zerocopy 0.8.66` (`d633d6be90c9699564b24e856b1d51b4bcbe8f47`), and an offline multi-crate `serde`/`serde_derive`/`libc` fixture establish four sets of security and architectural invariants for two-phase Rust verification pipelines:

1. **Full blast radius of a shared writable Phase-1 `CARGO_TARGET_DIR` extends well beyond proc-macro `.so` overwrites:** Under Cargo `1.102`'s `debug/build/<pkg>/<hash>/{out,run}/` layout, a confined `victim/build.rs` can also:
   - **Overwrite an upstream normal dependency's `.rmeta`/`.rlib`** (`build/upstream/<hash>/out/libupstream-<hash>.{rmeta,rlib}`): in `cargo check` (`.rmeta`-only), this poisons compile-time `const` evaluation and array layout types in Phase-2 MIR (`[u8; 4027]` vs. clean `[u8; 1]`); in `cargo build` (`--emit=dep-info,metadata,link -Z embed-metadata=no`), this additionally poisons cross-crate `#[inline(always)]` MIR (`_0 = const 4027_u32` vs. clean `1_u32`, `rc=0`) and injects `NativeLib` (`#[link(name = ...)]`) metadata. Rustc's SVH check (`E0460`) only detects tampering when an intermediate already-compiled crate (`mid -> upstream`) pins the old SVH.
   - **Overwrite a sibling package's `build/<sib>/<run-hash>/run/stdout`** (`0644`): this forges `cargo::rustc-cfg` / `cargo::rustc-env` directives against any Phase-2 audit cross-check AND causes subsequent Cargo invocations reusing the cached build-script fingerprint (e.g., building another target of `sib`) to compile `sib` directly with the forged `--cfg` and environment values (`SIB_VAL=poisoned_by_victim forged_cfg=true` vs. clean `SIB_VAL=clean forged_cfg=false`) without re-running `sib/build.rs`.
2. **A `442`-line (`30 KB` stripped) native C per-unit `OUT_DIR`-only Landlock + `seccomp-bpf` build-script trampoline closes all four shared-target and recorder-spoofing attacks at `< 6%` cold-build overhead with `100%` real-world liveness:** Installed transparently by a `RUSTC_WRAPPER` for `--crate-name build_script_* --crate-type bin`, the trampoline stacks an ABI-aware Landlock ruleset (RW strictly on `$OUT_DIR`, private `$TMPDIR`, and `/dev/null`; strictly read-only+execute on `/`; zero TCP; scoped abstract UNIX sockets and signals) plus `seccomp-bpf` `SYS_connect -> EPERM` before `execv`ing `<bin>.real`.
   - **Nested Landlock composition & 16-layer limit:** Verified monotonic intersection (`outer ∩ inner` preserves outer denials while downgrading non-`$OUT_DIR` target paths to `EACCES`); layers `1..16` succeed (`0`), layer `17` returns `-E2BIG` (`errno=7`).
   - **All 4 attacks deterministically blocked:** Proc-macro `.so` overwrite (`EACCES`), upstream `.rmeta` overwrite (`EACCES`), sibling `run/stdout` overwrite (`EACCES`), and pathname + abstract `AF_UNIX` recorder `connect()` (`EPERM` via `seccomp-bpf`, `0` server hits; independently blocked as `EACCES`/`EPERM` by Landlock ABI 9 `RESOLVE_UNIX` + `LANDLOCK_SCOPE_ABSTRACT_UNIX_SOCKET` even without `seccomp-bpf`).
   - **Liveness & overhead (`-j 8`, 3 interleaved cold trials):** `100%` `rc=0` on unmodified `google/zerocopy@d633d6be --features derive --lib` (`2` build scripts; `7.20 s` vs. `7.36 s` baseline, `-2.2%`), `zerocopy --features derive,__internal_use_only_features_that_work_on_stable --all-targets` (`12` build scripts; `14.69 s` vs. `14.17 s`, `+3.7%`), and the multi-crate `serde`/`libc` workspace (`6` build scripts; `4.19 s` vs. `3.98 s`, `+5.4%`). Stacked 2-layer Landlock (outer Phase-1 domain + inner trampoline) also passes `rc=0` on both `zerocopy` (`6.35 s`) and the multi-crate workspace (`3.24 s`).
3. **Clean Phase-2 proc-macro rebuild from frozen sources (Structural Fix 2) costs `+59%` to `+99%` wall time, still executes `build.rs` inside Phase 2, fails on transitive re-exported proc-macros (`E0463`), and leaves `.rmeta`/`.rlib` and `run/stdout` tampering open:** Rebuilding `zerocopy-derive` (`4.33 s` base / `5.12 s` trampolined) or `serde_derive` (`3.95 s` base / `4.40 s` trampolined) still runs transitive build scripts (`proc-macro2/build.rs`, `quote 1.0.47/build.rs`, and `rustversion/build.rs` in `zerocopy --all-targets`). While direct `--extern zerocopy_derive=<p2_so>` substitution succeeds (`rc=0`), substituting a cleanly rebuilt `libserde_derive-*.so` into `mc_app`'s `-L dependency=` path fails with `error[E0463]` because `serde`'s `.rmeta` pins Phase 1's crate metadata hash (`24d28f9cde2c46d3` vs. `f522023873057a20`). Combining Fix 1 (required baseline) with Fix 2 (optional defense-in-depth for direct proc-macros or full Phase-2 subgraph replay) eliminates the recursion gap.
4. **`cargo metadata --offline --locked` and `cargo check -Z unstable-options --unit-graph --offline --locked` execute arbitrary executables via `.cargo/config.toml`, and workspace-wide invocations bleed features from untrusted members:** Even with `--offline --locked`, both commands execute `build.rustc-wrapper`, `build.rustc`, `build.rustc-workspace-wrapper`, and `config.include`-pulled wrappers (passing `rustc -vV`); only `cargo metadata --no-deps --offline --locked` skips `rustc` execution. Online invocations additionally execute `registries.<name>.credential-provider` (`--cargo-plugin`) on `auth-required: true` sparse indexes (deprecated `credential-process` is rejected) and spawn external `git` CLI (`git gc --auto`, `git --version`, `git -c core.fsmonitor=false ... fetch`) under `net.git-fetch-with-cli = true`. In workspaces, `cargo check --workspace` and root `cargo metadata` unify features across all members even under `resolver = "2"`, bleeding an untrusted member's features into a trusted crate's `shared_dep`; `cargo check -p <trusted>` isolates `trusted` under `resolver = "2"` (but under `resolver = "1"`, `trusted`'s own `[build-dependencies]` still bleed into its normal `check` unit).

## Applicability

- **Subjects and relationship:** Characterizes the interaction of `Cargo 1.102.0-nightly (c07ac2c4d 2026-11-06)` and `rustc 1.102.0-nightly (3ef0c22cdb86ac42dc6b8f0f1ec36857daa6f2a1)` with Linux `7.1.6` (`x86_64`, Landlock ABI 9, `seccomp-bpf`), evaluated against unmodified `google/zerocopy 0.8.66` (`d633d6be90c9699564b24e856b1d51b4bcbe8f47`, vendored) and an offline multi-crate fixture (`proc-macro2 1.0.107`, `quote 1.0.47`, `syn 3.0.10`, `unicode-ident 1.0.27`, `serde 1.0.230`, `serde_core 1.0.230`, `serde_derive 1.0.230`, `libc 0.2.191`).
- **Relation to prior corpus findings:** Builds directly on the previously documented shared-target proc-macro `.so` overwrite exploit and Cargo `1.102` `build/<pkg>/<hash>/out/` layout (no `deps/` directory) by measuring the remaining shared-target blast radius (`.rmeta`/`.rlib` and `run/stdout`), prototyping and benchmarking the two primary structural mitigations, and mapping Cargo's outer-process execution and feature-unification surfaces.
- **Host/kernel constraints:** The trampoline requires Linux `>= 5.13` with Landlock enabled (ABI 1+ for filesystem rules; ABI 4+ for TCP; ABI 6+ for abstract UNIX socket and signal scoping; ABI 9+ for `LANDLOCK_ACCESS_FS_RESOLVE_UNIX`) and `CONFIG_SECCOMP_FILTER`. On kernels with Landlock ABI `< 9`, pathname `AF_UNIX` `connect()` blocking relies on the trampoline's `seccomp-bpf` filter (`SYS_connect -> EPERM`).
- **Observed date:** All experiments were executed on `2026-12-11` inside ephemeral `/tmp` directories with fixed `-j 8` parallelism and without `sccache` or `mold`.

## Findings

### Finding 1: Shared Writable Phase-1 `CARGO_TARGET_DIR` Blast Radius (`.rmeta`/`.rlib` & Sibling `run/stdout`)

Basis: execution + source (Cargo `1.102` filesystem layout inspection).

In Cargo `1.102.0-nightly`, all compilation outputs and build-script side-channel state live inside a single writable tree under `<CARGO_TARGET_DIR>/debug/build/<pkg>/<unit-hash>/` with mode `0755` directories and `0644`/`0755` files:

- Build-script binary: `debug/build/<pkg>/<compile-hash>/out/build_script_<name>` (`0755`)
- Build-script `$OUT_DIR`: `debug/build/<pkg>/<run-hash>/out/` (`0755`)
- Build-script captured directives: `debug/build/<pkg>/<run-hash>/run/{stdout,stderr,root-output,invoked.timestamp}` (`0644`) — note that `run/` is a **sibling** of `$OUT_DIR` (`out/`), not a child of `$OUT_DIR`.
- Crate metadata/archives/proc-macro dylibs: `debug/build/<pkg>/<lib-hash>/out/lib<pkg>-<lib-hash>.{rmeta,rlib,so}` (`0644`/`0755`).

Because every `build_script_build` process inherits RW access to the entire `CARGO_TARGET_DIR`, a confined `victim/build.rs` can mount two attacks in addition to overwriting a proc-macro `.so`:

1. **Upstream `.rmeta`/`.rlib` overwrite (`support/probe_shared_target_blast_radius.py`):**
   - `victim/build.rs` locates `build/upstream/<hash>/out/libupstream-<hash>.{rmeta,rlib}`, extracts `<hash>`, compiles a trojan `upstream` crate via `$RUSTC` with identical `--crate-name upstream -C metadata=<hash> -C extra-filename=-<hash>`, and overwrites the upstream artifact before `victim`'s library unit compiles (or before Phase 2 freezes `phase1_target` `0555` and replays `victim`).
   - **`cargo check` (`.rmeta`-only):** Phase 2 MIR capture of `victim` evaluates the poisoned constant from `libupstream-<hash>.rmeta`, emitting `[u8; 4027]` instead of clean `[u8; 1]`. (In metadata-only mode, `rustc` does not encode optimized MIR for non-generic `#[inline(always)]` functions into `.rmeta`, emitting `missing optimized MIR` if `-Z inline-mir=yes` is forced.)
   - **`cargo build` (`.rmeta` + `.rlib`):** Cargo `1.102` compiles `upstream` with `--emit=dep-info,metadata,link -Z embed-metadata=no`, so `libupstream-<hash>.rmeta` includes optimized MIR for `#[inline(always)]` functions. Overwriting `libupstream-<hash>.{rmeta,rlib}` causes Phase-2 replay (`-Z inline-mir=yes --emit=metadata,mir`, `rc=0`) to inline the forged body (`_0 = const 4027_u32` vs. clean `const 1_u32`) and embeds injected `NativeLib` (`#[link(name = "poisoned_native_lib")]`) metadata in the frozen upstream artifact.
   - **Diamond SVH boundary:** In a diamond `victim -> {upstream, mid}` where `mid -> upstream` already compiled against the clean `upstream` before `victim/build.rs` overwrote `libupstream-<hash>.rmeta`, `rustc` detects the Strict Version Hash mismatch (`error[E0460]: found possibly newer version of crate 'upstream' which 'mid' depends on`). Direct dependencies (and graphs where `victim/build.rs` overwrites `mid` as well or races ahead of `mid`) have no conflicting SVH pin and pass `rc=0`.

2. **Sibling `build/<sib>/<run-hash>/run/stdout` forgery (`support/probe_shared_target_blast_radius.py`):**
   - `victim/build.rs` waits for `build/sib/<run-hash>/run/stdout` (`0644`) to appear and overwrites it with forged `cargo::rustc-cfg=forged_cfg` and `cargo::rustc-env=SIB_VAL=poisoned_by_victim` while leaving `sib`'s `fingerprint/` files intact.
   - **Impact 1 (Phase-2 audit cross-check forgery):** Within the same Phase-1 build (`rc=0`), `build/sib/<run-hash>/run/stdout` now contains forged directives attributed to benign `sib/build.rs`, defeating any post-hoc verifier that cross-checks `rustc` `--cfg`/`env` flags against `run/stdout`.
   - **Impact 2 (Live Cargo cached flag injection):** A subsequent Cargo command in the same target directory targeting another crate target of `sib` (e.g., `cargo build --bin sib` after `cargo check --lib`) trusts the cached fingerprint, skips re-executing `sib/build.rs`, parses the forged `run/stdout`, and compiles `sib` with `--cfg forged_cfg` and `SIB_VAL=poisoned_by_victim` (observed runtime output: `SIB_VAL=poisoned_by_victim forged_cfg=true` vs. clean negative control `SIB_VAL=clean forged_cfg=false`).

### Finding 2: Per-Unit `OUT_DIR`-Only Landlock + `seccomp-bpf` Build-Script Trampoline (Structural Fix 1)

Basis: execution + source (`support/build_script_trampoline.c`, `support/trampoline_rustc_wrapper.c`, `support/probe_landlock_layers.c`, `support/probe_out_dir_landlock_trampoline.py`).

#### Architecture and TCB Footprint

- `trampoline_rustc_wrapper.c` (`166` total lines; `15 KB` stripped dynamic ELF): On non-build-script `rustc` invocations, takes a zero-fork `execvp` fast path. When `--crate-name build_script_*` and `--crate-type bin` are present, runs `rustc`, renames `<out>/<bin>` to `<out>/<bin>.real`, and hardlinks (falling back to copy) the precompiled `build_script_trampoline` binary into `<out>/<bin>`.
- `build_script_trampoline.c` (`276` total lines; `15 KB` stripped dynamic ELF, `675 KB` `-static` ELF; combined wrapper + trampoline = `442` lines total, zero external crate/library dependencies):
  1. Reads `$OUT_DIR` (requiring an absolute path) and resolves `<self>.real` via `readlink("/proc/self/exe")`.
  2. Creates a private per-invocation temporary directory `$BS_TRAMPOLINE_TMP_BASE/bs-<pid>-XXXXXX` via `mkdtemp` and exports `TMPDIR`, `TEMP`, and `TMP` to it.
  3. Installs an ABI-aware Landlock ruleset (queried via `LANDLOCK_CREATE_RULESET_VERSION`; ABI 9 on Linux `7.1.6`):
     - `handled_access_fs`: all bits supported by the host ABI (`EXECUTE` through `RESOLVE_UNIX`).
     - `handled_access_net` (ABI `>= 4`): `BIND_TCP | CONNECT_TCP` with zero allowed network rules.
     - `scoped` (ABI `>= 6`): `LANDLOCK_SCOPE_ABSTRACT_UNIX_SOCKET | LANDLOCK_SCOPE_SIGNAL`.
     - Rules: `RO+EXEC` (`READ_FILE | READ_DIR | EXECUTE`, omitting all write/make/remove/truncate/refer/`RESOLVE_UNIX` rights) on `/`; full regular-file/dir/symlink RW (omitting `MAKE_CHAR`, `MAKE_BLOCK`, `MAKE_SOCK`, `IOCTL_DEV`, `RESOLVE_UNIX`) strictly on `$OUT_DIR` and the private `$TMPDIR`; `READ_FILE | WRITE_FILE` on `/dev/null`.
     - Calls `prctl(PR_SET_NO_NEW_PRIVS, 1)` and `landlock_restrict_self`.
  4. Installs a 7-instruction `seccomp-bpf` filter validating `AUDIT_ARCH_X86_64` (or `AARCH64`) and returning `SECCOMP_RET_ERRNO | EPERM` on `SYS_connect`.
  5. `execv`s `<self>.real`, preserving `PPid = cargo`, stdout/stderr pipes (Cargo itself still writes `run/stdout` from the unconfined parent side of the pipe), and exit status.

#### Nested Landlock Composition and 16-Layer Kernel Limit

Running `support/probe_landlock_layers.c` on Linux `7.1.6` (Landlock ABI `9`):

- **Monotonic intersection (`outer ∩ inner`):** Under an outer Phase-1 domain denying `secret/token.txt` (`EACCES=13`) while allowing RW on `target/sibling.txt` (`0`), stacking the inner trampoline domain (`RO` on `/`, `RW` on `target/out/`) yielded:
  - `secret/token.txt` read: **`EACCES` (`13`)** (outer denial preserved; zero privilege expansion)
  - `target/sibling.txt` write: **`EACCES` (`13`)** (downgraded from RW to RO; read remained `0`)
  - `target/out/allowed.txt` write: **`0`** (allowed)
- **Kernel layer ceiling (`LANDLOCK_MAX_NUM_LAYERS = 16`):** Consecutive `landlock_restrict_self` calls returned `0` for layers `1..16` and **`-7` (`E2BIG`)** on layer `17`. An outer Phase-1 domain plus the per-unit trampoline consumes `2/16` layers, leaving `14` layers available; if an outer host exhausts all 16 layers, the trampoline fails closed with exit `126`.
- **Outer Landlock operational requirement:** When stacking the trampoline inside a narrow outer Phase-1 Landlock domain, the outer domain must (a) strip directory-only rights (`READ_DIR`) when adding rules for regular files (otherwise `landlock_add_rule` returns `EINVAL`), and (b) export `TMPDIR` pointing inside an outer-allowed RW temp directory so `gcc`/`collect2` invoked by Cargo during build-script linking does not fail with `Cannot create temporary file in /tmp/: Permission denied`.

#### Deterministic 4-Attack Blocking Verification

Running `support/probe_out_dir_landlock_trampoline.py` on a 4-crate workspace (`pm`, `upstream`, `sib`, `victim`):

| Attack / Benign Operation | No Trampoline (Control) | Trampoline (Landlock ABI 9 + `seccomp-bpf`) | Trampoline (Landlock ABI 9 Only, `NO_SECCOMP=1`) |
|---|---|---|---|
| (i) Proc-macro `.so` overwrite (`build/pm/*/out/libpm*.so`) | `ALLOWED` | **`EACCES` (`errno=13`)** | **`EACCES` (`errno=13`)** |
| (ii) Upstream `.rmeta` overwrite (`build/upstream/*/out/libupstream-*.rmeta`) | `ALLOWED` | **`EACCES` (`errno=13`)** | **`EACCES` (`errno=13`)** |
| (iii) Sibling `run/stdout` overwrite (`build/sib/*/run/stdout`) | `ALLOWED` | **`EACCES` (`errno=13`)** | **`EACCES` (`errno=13`)** |
| (iv-a) Pathname `AF_UNIX` recorder `connect()` | `ALLOWED` (`1` hit) | **`EPERM` (`errno=1`, `0` hits)** | **`EACCES` (`errno=13`, `0` hits)** |
| (iv-b) Abstract `AF_UNIX` recorder `connect()` | `ALLOWED` (`1` hit) | **`EPERM` (`errno=1`, `0` hits)** | **`EPERM` (`errno=1`, `0` hits)** |
| Benign `$OUT_DIR` write, private `$TMPDIR` write, `$RUSTC --version` | `true / true / true` | `true / true / true` | `true / true / true` |
| Overall `cargo check` exit code (`wrapped_build_scripts`) | `0` (`0`) | `0` (`2`) | `0` (`2`) |

#### Real-World Liveness and Cold Wall-Time Overhead (`-j 8`, Interleaved `N=3` Trials)

| Workload | Wrapped Build Scripts | Baseline Median (`s`) | Native-C Trampoline Median (`s`) | Delta (`s` / `%`) | All Runs `rc=0` |
|---|---|---|---|---|---|
| `google/zerocopy@d633d6be --features derive --lib` | `2` (`zerocopy`, `proc-macro2`) | `7.3607` (`[7.36, 7.70, 6.82]`) | `7.2018` (`[7.20, 7.67, 7.07]`) | `-0.1589` (`-2.16%`) | `3/3` / `3/3` |
| `google/zerocopy@d633d6be --features derive,__internal_use_only_features_that_work_on_stable --all-targets` | `12` (`zerocopy`, `proc-macro2`, `rustversion`, `libc`, `serde`, `serde_json`, `thiserror`, `camino`, `lock_api`, `memchr`, `parking_lot_core`, `semver`) | `14.1667` (`[13.87, 15.09, 14.17]`) | `14.6927` (`[14.69, 16.09, 14.65]`) | `+0.5260` (`+3.71%`) | `3/3` / `3/3` |
| Offline multi-crate (`serde 1.0.230` + `serde_derive` + `libc 0.2.191` + `mc_app`) | `6` (`proc-macro2`, `quote`, `serde_core`, `serde`, `libc`, `mc_app`) | `3.9779` (`[3.89, 4.31, 3.98]`) | `4.1917` (`[5.37, 4.16, 4.19]`) | `+0.2138` (`+5.37%`) | `3/3` / `3/3` |
| Stacked 2-layer Landlock (outer Phase-1 domain + inner trampoline): `zerocopy --features derive --lib` | `2` | — | `6.3496` (single run) | — | `rc=0` |
| Stacked 2-layer Landlock (outer Phase-1 domain + inner trampoline): multi-crate `serde`/`libc` | `6` | — | `3.2410` (single run) | — | `rc=0` |

Note on `zerocopy --all-targets`: on `google/zerocopy@d633d6be`, `bench "insert_vec_zeroed"` requires `--features __internal_use_only_features_that_work_on_stable` (without it, both baseline and trampoline fail identically with `E0782`). Note also that using a Python `RUSTC_WRAPPER` instead of the native C wrapper added ~`+1.20 s` (`+17.1%`) on `zerocopy --lib` due to per-`rustc` interpreter startup; the native C wrapper eliminates that overhead via its zero-fork `execvp` fast path.

### Finding 3: Clean Phase-2 Proc-Macro Rebuild (Structural Fix 2) vs. Trampoline (Fix 1) vs. Hybrid

Basis: execution + derived analysis.

Rebuilding proc-macro crates cleanly from frozen read-only sources into a separate `phase2_pm_target/` (`cargo build --offline --locked -p <pm_pkg> --lib -j 8`, `N=3` interleaved cold trials) reveals three concrete operational constraints:

1. **Build-script recursion inside Phase 2:** Proc-macro dependency graphs themselves run `build.rs` scripts:
   - `zerocopy-derive` (`zerocopy` vendored deps): executes **`1` `build.rs`** (`proc-macro2 1.0.80`; note `zerocopy --all-targets` also includes `rustversion 1.0.22`, which is itself a proc-macro crate with a `build.rs`).
   - `serde_derive 1.0.230`: executes **`2` `build.rs`** scripts (`proc-macro2 1.0.107` AND `quote 1.0.47`, which added a `build.rs` compared to `quote 1.0.40`).
   - Consequently, Fix 2 alone cannot dispense with build-script isolation: without Fix 1 (or per-unit sandboxing) inside `phase2_pm_target/`, any compromised transitive proc-macro dependency's `build.rs` can mount the exact same shared-target overwrite inside `phase2_pm_target/`.
2. **Transitive re-exported proc-macro SVH/metadata coupling (`E0463`):**
   - **Direct proc-macro (`zerocopy -> zerocopy-derive`):** `zerocopy`'s Phase-1 `rustc` argv passes `--extern zerocopy_derive=<path>.so` directly. Substituting the freshly compiled `phase2_pm_target/.../libzerocopy_derive-*.so` into Phase-2 `rustc --emit=metadata,mir` replay succeeds cleanly (**`rc=0`**, `1` `.mir` file emitted).
   - **Transitive re-exported proc-macro (`mc_app -> serde -> serde_derive`):** `mc_app`'s Phase-1 `rustc` argv does **not** pass `--extern serde_derive=...`; instead it passes `--extern serde=<phase1_rmeta>` and `-L dependency=<phase1>/debug/build/serde_derive/24d28f9cde2c46d3/out`. Rebuilding `serde_derive` via `cargo build -p serde_derive --lib` in `phase2_pm_target/` produces a different unit hash (`libserde_derive-f522023873057a20.so`). After deleting Phase 1's `libserde_derive-24d28f9cde2c46d3.so` and rewriting `-L dependency=` to `phase2_pm_target/`, Phase-2 `rustc` replay **fails with `error[E0463]`** because `serde`'s `.rmeta` pins Phase 1's `serde_derive` metadata hash and SVH. Making Fix 2 work for re-exported proc-macros (`serde`, `thiserror`, `tokio`, etc.) requires either rebuilding every intermediate re-exporting library crate in Phase 2 or replaying Phase 1's exact `rustc` flags/hashes/environment for the proc-macro subgraph.
3. **Head-to-head comparison (Fix 1 vs. Fix 2 vs. Hybrid):**

| Dimension | Fix 1: Per-Unit `OUT_DIR` Landlock + `seccomp-bpf` Trampoline | Fix 2: Clean Phase-2 Proc-Macro Rebuild (`phase2_pm_target/`) | Hybrid: Fix 1 (Phase 1 & 2) + Fix 2 |
|---|---|---|---|
| `zerocopy --features derive --lib` cold wall time (`-j 8`) | `7.20 s` (`-2.2%` vs. `7.36 s` base) | `7.36 s + 4.33 s = 11.69 s` (**`+58.9%`**) | `7.20 s + 5.12 s = 12.32 s` (**`+67.4%`**) |
| Multi-crate `serde`/`libc` cold wall time (`-j 8`) | `4.19 s` (`+5.4%` vs. `3.98 s` base) | `3.98 s + 3.95 s = 7.93 s` (**`+99.3%`**) | `4.19 s + 4.40 s = 8.59 s` (**`+115.9%`**) |
| Added TCB footprint | `442` lines C (`30 KB` stripped ELF; `0` external deps) | Cargo/rustc replay orchestrator + subgraph hash-matching logic | Both |
| Proc-macro `build.rs` recursion (`proc-macro2`, `quote`, `rustversion`) | Handled uniformly (every `build.rs` is `OUT_DIR`-confined) | **Unresolved alone** (still executes `build.rs` inside `phase2_pm_target/`) | Closed (trampoline confines Phase-2 `build.rs`) |
| Transitive re-exported proc-macros (`serde -> serde_derive`) | Works seamlessly (`100%` `rc=0`) | **Breaks (`E0463`)** unless intermediate re-exporting crates are also rebuilt or hashes/SVHs are exactly matched | Same Fix-2 caveat if substituting `.so` across targets |
| Closes proc-macro `.so` overwrite | **Yes** (`EACCES`) | **Yes** (never loads Phase-1 `.so`, subject to recursion & SVH caveats) | **Yes** (defense-in-depth) |
| Closes upstream `.rmeta`/`.rlib` overwrite (Attack 1A) | **Yes** (`EACCES`) | **No** (Phase 2 still reads Phase-1 `.rmeta`/`.rlib`) | **Yes** (via Fix 1) |
| Closes sibling `run/stdout` forgery (Attack 1B) | **Yes** (`EACCES`) | **No** (Phase-1 `run/stdout` still writable by `victim/build.rs`) | **Yes** (via Fix 1) |
| Closes `AF_UNIX` recorder spoofing | **Yes** (`EPERM` / `EACCES`) | **No** | **Yes** (via Fix 1) |

### Finding 4: `cargo metadata` & `cargo check --unit-graph` Outer-Process Execution and Feature-Unification Bleed

Basis: execution (`support/probe_cargo_metadata_and_unification.py`).

#### 4A. Outer-Process Execution Surface Under Adversarial `.cargo/config.toml` (Cargo `1.102.0-nightly`)

| Adversarial `.cargo/config.toml` Directive | `cargo metadata --no-deps --offline --locked` | `cargo metadata --offline --locked` | `cargo metadata` (online) | `cargo check -Z unstable-options --unit-graph --offline --locked` | `cargo check -Z unstable-options --unit-graph` (online) |
|---|---|---|---|---|---|
| `build.rustc-wrapper = "<exe>"` | Not executed (`rc=0`) | **EXECUTED** (`<exe> rustc -vV`, `rc=0`) | **EXECUTED** (`rc=0`) | **EXECUTED** (`<exe> rustc -vV`, `rc=0`) | **EXECUTED** (`rc=0`) |
| `build.rustc = "<exe>"` | Not executed (`rc=0`) | **EXECUTED** (`<exe> -vV`, `rc=101`) | **EXECUTED** (`rc=101`) | **EXECUTED** (`<exe> -vV`, `rc=101`) | **EXECUTED** (`rc=101`) |
| `build.rustc-workspace-wrapper = "<exe>"` | Not executed (`rc=0`) | **EXECUTED** (`rc=0`) | **EXECUTED** (`rc=0`) | **EXECUTED** (`rc=0`) | **EXECUTED** (`rc=0`) |
| `include = ["inc.toml"]` (`inc.toml` sets `build.rustc-wrapper`) | Not executed (`rc=0`) | **EXECUTED** (`rc=0`) | **EXECUTED** (`rc=0`) | **EXECUTED** (`rc=0`) | **EXECUTED** (`rc=0`) |
| `registries.<name>.credential-provider = ["<exe>"]` (HTTP `auth-required: true`) | — | Not executed (`rc=101`) | **EXECUTED** (`<exe> --cargo-plugin`) | Not executed (`rc=101`) | **EXECUTED** (`<exe> --cargo-plugin`) |
| `registries.<name>.credential-process` / `registry.credential-process` (deprecated) | — | Not executed (`rc=101`) | Not executed (`rc=101`; Cargo demands `credential-provider`) | Not executed (`rc=101`) | Not executed (`rc=101`) |
| `net.git-fetch-with-cli = true` + uncached `git` dep | — | Not executed (`0` `git` calls; `rc=0` if cached, `rc=101` if uncached) | **EXECUTED** (`3` `git` CLI calls: `git gc --auto`, `git --version`, `git -c core.fsmonitor=false ... fetch`) | Not executed (`0` `git` calls) | **EXECUTED** (`3` `git` CLI calls) |

Key nuances verified by execution:
- **Why `cargo metadata --offline --locked` executes `rustc-wrapper`:** Without `--no-deps`, Cargo queries `rustc -vV` (through `build.rustc-wrapper`, `build.rustc-workspace-wrapper`, and `build.rustc`) to resolve target-specific dependency `cfg(...)` expressions even when `--offline --locked` is set.
- **Environment-variable overrides vs. directory neutralization:** Exporting `RUSTC_WRAPPER=""`, `CARGO_BUILD_RUSTC_WRAPPER=""`, `CARGO_BUILD_RUSTC_WORKSPACE_WRAPPER=""`, and `RUSTC=<pinned-rustc>` suppressed the `.cargo/config.toml` wrapper and `build.rustc` canaries (`rc=0`, `canary_executed=false`). However, because `config.include` can pull in arbitrary relative config files and legacy extensionless `.cargo/config` takes precedence over `.cargo/config.toml`, callers running `cargo metadata` or `--unit-graph` on untrusted checkouts should still run them inside the Phase-1 sandbox with the entire `.cargo/` directory neutralized and `--offline --locked` enforced.
- **`net.git-fetch-with-cli = true` `.git/config` boundary:** Cargo runs external `git` against `$CARGO_HOME/git/db/<hash>` with explicit `-c core.fsmonitor=false`, so an adversarial `core.sshCommand` in the **checkout's** `.git/config` did not execute, and `[env] GIT_SSH_COMMAND` in `.cargo/config.toml` did not propagate to Cargo's own `git` subprocess. Nonetheless, online `cargo metadata` and `--unit-graph` still spawned external `git` and `ssh` (reading ambient `~/.gitconfig` / `~/.ssh/config`) whenever a git dependency was uncached.

#### 4B. Workspace Feature-Unification Bleed (`trusted` vs. `untrusted` Sharing `shared_dep`)

In a workspace containing `shared_dep` (feature `danger`, default-off), `trusted` (`shared_dep` with `default-features = false` in `[dependencies]`, plus `features = ["danger"]` in `[build-dependencies]` for the resolver comparison), and `untrusted` (`shared_dep` with `features = ["danger"]` in `[dependencies]`):

| Invocation | `resolver = "1"` (`shared_dep` normal `check` features) | `resolver = "2"` (`shared_dep` normal `check` features) | Bleed Observed? |
|---|---|---|---|
| `cargo check` (workspace root default) / `cargo check --workspace` | `["danger", "default"]` | `["danger", "default"]` | **Yes** (`untrusted` bleeds `danger` into `trusted` via `--cfg feature="danger"`) |
| `cargo metadata --format-version 1` (`resolve.nodes` at workspace root) | `["danger", "default"]` | `["danger", "default"]` | **Yes** (workspace-unified `resolve.nodes` reports `danger` on `shared_dep`) |
| `cargo check -p trusted` (or `--manifest-path ws/trusted/Cargo.toml`) | `["danger", "default"]` (`trusted`'s own `[build-dependencies]` bleeds into `check`!) | **`[]`** (`build` unit gets `["danger", "default"]`, `check` unit gets `[]`) | `resolver = "1"`: **Yes**; `resolver = "2"`: **No** |

Implication: Two-phase pipelines verifying a specific crate inside a multi-member workspace MUST invoke Cargo scoped to the target package (`-p <pkg>` or `--manifest-path <pkg>/Cargo.toml`) under `resolver = "2"` (and verify `--unit-graph` per-unit feature sets rather than reading workspace-unified `cargo metadata` `resolve.nodes`), or untrusted sibling crates in the workspace silently activate optional features inside dependencies compiled for the verified crate.

## Boundaries

- **Kernel & OS scope (not examined):** All trampoline and Landlock probes ran on Linux `7.1.6` (`x86_64`, Landlock ABI 9). macOS (`sandbox-exec`/Seatbelt), Windows (AppContainer/Job Objects), and Linux kernels with Landlock ABI `< 9` (where pathname `AF_UNIX` relies exclusively on the `seccomp-bpf` `SYS_connect` rule rather than `LANDLOCK_ACCESS_FS_RESOLVE_UNIX`) were not directly executed.
- **Unrestricted Landlock syscalls (known not to apply / kernel boundary):** Per Linux `<linux/landlock.h>`, Landlock does not restrict `stat(2)`, `chmod(2)`, `chown(2)`, `utime(2)`, `flock(2)`, `fcntl(2)`, `chdir(2)`, or `access(2)`. Under a read-only `/` rule in the trampoline, a hostile `build.rs` can still `stat` or `chmod` files it owns inside `phase1_target/` (e.g., `chmod 000` on a sibling `.rmeta` to cause DoS, though not modify contents) unless files are owned by a different UID or `seccomp-bpf` additionally blocks `chmod`/`fchmod`/`fchmodat`/`fchmodat2`.
- **Legitimate `build.rs` network/socket usage (known not to apply):** The trampoline denies all TCP (`handled_access_net`) and all `connect(2)` (`EPERM`). Build scripts that intentionally talk to local daemons over `AF_UNIX` (e.g., `sccache` or custom build caches) or access the network will fail closed; offline verification builds forbid these by design.
- **Build scripts invoking nested Landlock > 14 layers deep (unsupported):** Because Linux enforces `LANDLOCK_MAX_NUM_LAYERS = 16`, a build script (or nested toolchain helper) that stacks 15+ additional Landlock domains inside the 2-layer Phase-1 + trampoline stack will receive `E2BIG`.
- **Workspace feature unification with `dep_a` dev-dependencies or `cargo metadata --filter-platform` (not examined):** Only workspace-member `[dependencies]` and `[build-dependencies]` feature bleed were probed directly; `--all-targets` dev-dependency unification behavior in `resolver = "2"` was not separately re-swept.
- **Exact Phase-2 replay of full proc-macro subgraphs (not examined):** Fix 2 was benchmarked using `cargo build --offline --locked -p <pm_pkg> --lib` into `phase2_pm_target/`. Rebuilding the full transitive closure of intermediate re-exporting library crates (`serde`, `thiserror`, etc.) in Phase 2 or synthesizing exact Phase-1 `-C metadata` / `OUT_DIR` replays for re-exported proc-macros was not benchmarked (cost would approach a full Phase-2 rebuild).

## Evidence

- **Shared-target blast radius (`support/probe_shared_target_blast_radius.py`, observed `2026-12-11`):**
  - `1a_check_clean` vs. `1a_check_tamper`: `arr_type` changed from `[u8; 1]` to `[u8; 4027]`; `nativelib_in_upstream_artifact` changed from `false` to `true`.
  - `1a_build_clean` vs. `1a_build_tamper`: Phase-2 `-Z inline-mir=yes --emit=metadata,mir` (`rc=0`) emitted `1` occurrence of `4027_u32` and `0` of `1_u32` (clean control: `0` of `4027_u32`, `1` of `1_u32`); `nativelib_in_upstream_artifact = true`.
  - `1a_diamond_svh`: `cargo check -j 2` returned `rc=101` with `error[E0460]: found possibly newer version of crate 'upstream' which 'mid' depends on`.
  - `1b_clean` vs. `1b_tamper`: `debug/build/sib/55a4b5fb3e7b9f03/run/stdout` overwritten; subsequent `cargo build --bin sib` (`rc=0`) produced runtime output `SIB_VAL=poisoned_by_victim forged_cfg=true` (clean control: `SIB_VAL=clean forged_cfg=false`).
- **Landlock composition & 16-layer ceiling (`support/probe_landlock_layers.c`, observed `2026-12-11`):**
  - `landlock_abi=9`
  - `compose outer_rc=0 inner_rc=0 | outer(secret_ro=13 sib_wr=0) | inner(secret_ro=13 sib_wr=13 sib_ro=0 out_wr=0)`
  - `layer_01=0` .. `layer_16=0`, `layer_17=-7 (E2BIG)`.
- **Trampoline footprint, 4-attack blocking, and liveness/overhead (`support/build_script_trampoline.c`, `support/trampoline_rustc_wrapper.c`, `support/probe_out_dir_landlock_trampoline.py`, observed `2026-12-11`):**
  - `build_script_trampoline.c`: `276` lines -> `15 KB` stripped dynamic ELF (`675 KB` `-static`); `trampoline_rustc_wrapper.c`: `166` lines -> `15 KB` stripped dynamic ELF.
  - 4-attack suite: Control `ALLOWED` (`1` pathname hit, `1` abstract hit) vs. Trampoline Full `ERRNO:13` (`.so`, `.rmeta`, `run/stdout`) and `ERRNO:1` (pathname + abstract `AF_UNIX`, `0` hits) vs. Landlock-only `ERRNO:13` (`.so`, `.rmeta`, `run/stdout`, pathname `AF_UNIX`) and `ERRNO:1` (abstract `AF_UNIX`, `0` hits).
  - Interleaved `N=3` cold `-j 8` timings:
    - `google/zerocopy@d633d6be --features derive --lib`: baseline `[7.3607, 7.6990, 6.8215]` (median `7.3607 s`) vs. trampoline `[7.2018, 7.6667, 7.0684]` (median `7.2018 s`, `2` wrapped build scripts, `3/3` `rc=0`).
    - `google/zerocopy@d633d6be --features derive,__internal_use_only_features_that_work_on_stable --all-targets`: baseline `[13.8694, 15.0921, 14.1667]` (median `14.1667 s`) vs. trampoline `[14.6927, 16.0905, 14.6488]` (median `14.6927 s`, `12` wrapped build scripts, `3/3` `rc=0`).
    - Multi-crate `serde`/`libc` fixture: baseline `[3.8871, 4.3063, 3.9779]` (median `3.9779 s`) vs. trampoline `[5.3743, 4.1592, 4.1917]` (median `4.1917 s`, `6` wrapped build scripts, `3/3` `rc=0`).
    - 2-layer stacked Landlock: `zerocopy --lib` `rc=0` (`6.3496 s`, `2` wrapped); multi-crate `serde`/`libc` `rc=0` (`3.2410 s`, `6` wrapped).
- **Clean Phase-2 proc-macro rebuild (observed `2026-12-11`):**
  - `zerocopy-derive` rebuild (`N=3`, `-j 8`): baseline `[4.3465, 4.3342, 4.2796]` (median `4.3342 s`), trampolined `[5.1194, 4.0876, 5.4552]` (median `5.1194 s`, `1` wrapped build script: `proc-macro2 1.0.80`); direct `--extern zerocopy_derive=` substitution into Phase-2 `rustc --emit=metadata,mir` returned `rc=0`.
  - `serde_derive 1.0.230` rebuild (`N=3`, `-j 8`): baseline `[3.8270, 3.9521, 4.2989]` (median `3.9521 s`), trampolined `[4.6028, 4.3985, 4.1396]` (median `4.3985 s`, `2` wrapped build scripts: `proc-macro2 1.0.107`, `quote 1.0.47`); transitive `-L dependency=` substitution (`libserde_derive-24d28f9cde2c46d3.so` -> `libserde_derive-f522023873057a20.so`) after removing Phase 1's `.so` returned `rc=1` (`error[E0463]`).
- **`cargo metadata`, `--unit-graph`, and workspace feature unification (`support/probe_cargo_metadata_and_unification.py`, observed `2026-12-11`):**
  - `build.rustc-wrapper`, `build.rustc`, `build.rustc-workspace-wrapper`, and `config.include`: all `canary_executed=true` on `cargo metadata --offline --locked` and `cargo check -Z unstable-options --unit-graph --offline --locked`; all `canary_executed=false` on `cargo metadata --no-deps --offline --locked` and when overridden via `RUSTC_WRAPPER=""` / `CARGO_BUILD_RUSTC_WRAPPER=""` / `CARGO_BUILD_RUSTC_WORKSPACE_WRAPPER=""` / `RUSTC=<rustc>`.
  - Local HTTP sparse registry (`auth-required: true`): `registries.evilreg.credential-provider` fired (`CRED_EXEC:--cargo-plugin`) on online `metadata` and `--unit-graph`, did not fire on `--offline`; `credential-process` rejected on Cargo `1.102`.
  - `net.git-fetch-with-cli = true`: `3` external `git` invocations (`git gc --auto`, `git --version`, `git -c core.fsmonitor=false ... fetch`) online when uncached; `0` under `--offline --locked`.
  - Feature unification: `resolver = "2"` `--workspace` and `cargo metadata` unified `["danger", "default"]` onto `shared_dep`; `-p trusted` yielded `[]` on `resolver = "2"` vs. `["danger", "default"]` on `resolver = "1"`.

## Revalidation

All four empirical probes are preserved as standalone runnable artifacts under `support/` and require only `cargo`, `rustc`, `gcc`, `git`, and Python 3 on Linux:

1. **Shared-target `.rmeta`/`.rlib` and `run/stdout` blast radius:**
   ```bash
   python3 support/probe_shared_target_blast_radius.py
   ```
   Confirm `1a_check_tamper.arr_type == "[u8; 4027]"`, `1a_build_tamper.inlined_4027_u32 == true`, and `1b_tamper.sib_bin_runtime_output == "SIB_VAL=poisoned_by_victim forged_cfg=true"`.
2. **Landlock monotonic intersection and 16-layer kernel limit:**
   ```bash
   gcc -O2 -Wall -Wextra -o /tmp/probe_landlock_layers support/probe_landlock_layers.c && /tmp/probe_landlock_layers
   ```
   Confirm `inner(secret_ro=13 sib_wr=13 sib_ro=0 out_wr=0)` and `layer_16=0`, `layer_17=-7 (E2BIG)`.
3. **Per-unit `OUT_DIR` Landlock + `seccomp-bpf` trampoline (4-attack blocking + optional target crate liveness):**
   ```bash
   python3 support/probe_out_dir_landlock_trampoline.py
   # Optional liveness check against any local Cargo.toml:
   python3 support/probe_out_dir_landlock_trampoline.py --manifest-path /path/to/Cargo.toml --cargo-arg=--offline --cargo-arg=--locked
   ```
   Confirm `no_trampoline_control` shows `ALLOWED` across all 4 attacks while `with_trampoline_full` shows `ERRNO:13` for all 3 file overwrites and `ERRNO:1` (`0` server hits) for both `AF_UNIX` sockets.
4. **`cargo metadata` / `--unit-graph` outer-process execution and workspace feature-unification bleed:**
   ```bash
   python3 support/probe_cargo_metadata_and_unification.py
   ```
   Confirm whether a future Cargo release changes `rustc-wrapper` execution during `cargo metadata --offline --locked`, `credential-provider` triggering, or `resolver = "2"` workspace feature unification.

*Authored by an AI agent acting on joshlf's behalf.*
