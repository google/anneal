# `rustc 1.102` In-Process Proc-Macro `atexit()` MIR Rewriting, `librustc_driver` Dylib Linking, `con-ron` `@[extern]` Acceptance, and Cargo Ancestor / Container Confinement Traps

## Summary

Six concrete, execution-backed platform measurements sharpen isolation boundaries for Rust/Lean verification pipelines:

1. **In-process proc-macro `atexit()` rewrites `.mir` emitted by the same `rustc` invocation:** Even with zero `cargo` and zero `build.rs`, `rustc 1.102.0-nightly` loads proc-macro dependencies via `dlopen()` into the compiling `rustc` process (`-Z help` exposes only `proc-macro-execution-strategy=same-thread|cross-thread`, with no native out-of-process proc-macro server IPC). A hostile proc-macro `.init_array` constructor registering an `atexit()` hook successfully rewrote the `.mir` file emitted by the same direct `rustc -Zmir-opt-level=0 -Zmir-preserve-ub=yes -Copt-level=3 --emit=mir,link` invocation under `same-thread`, `cross-thread`, and Landlock (RO `/`, writable output directory).
2. **`rustc_private` / `librustc_driver` cannot be linked into a static-PIE binary:** The Rust nightly sysroot ships `rustc_driver` only as a shared library (`librustc_driver-*.so`) plus `.rmeta`; linking a minimal `rustc_private` binary with `+crt-static` fails with `227` `"required to be available in rlib format"` errors.
3. **Neutral-CWD ancestor `.cargo/config.toml` still injects `build.rustflags` and `[env] LD_PRELOAD { force = true }` despite `clearenv()`:** Cargo traverses every ancestor of its working directory regardless of `HOME`, `CARGO_HOME`, or `clearenv()`. Even with a trusted environment `RUSTC_WRAPPER`, a `.cargo/config.toml` planted in an ancestor of the neutral working directory injected `--cfg` and `LD_PRELOAD` (executing the preloaded constructor inside `rustc`, `rust-lld`, `cc`, and `collect2`). Separately, `cargo-features = ["profile-rustflags"]` with `[profile.dev] rustflags = ["-Zcodegen-backend=<evil.so>"]` lives in `Cargo.toml` (not `.cargo/config.toml`) and executed an attacker `.so` inside pinned `rustc` while compiling a build script.
4. **Build-script confinement requires a `RUSTC_WRAPPER`-installed trampoline, not direct `RUSTC_WRAPPER` interception:** `RUSTC_WRAPPER` is invoked for `rustc` compilations, never for `build-script-build` executions. Installing a trampoline binary during the `build-script-build` compilation step ran each build script under `unshare -rn` + Landlock ABI `9` (RO `/`, writable `$OUT_DIR`), blocking source writes, sibling `.so` writes, and network access while building unmodified `google/zerocopy@491825bc --features derive` (`2` confined build scripts).
5. **`con-ron --verified` (`2,945,520` bytes) declines `sorryAx`/axioms/`native_decide` with exit `2`, but accepts `@[extern]` (`rc=0`):** Over Lean `v4.35.0` `leanexport 3.1.0` NDJSON, `con-ron --verified --jobs=1` (`RLIMIT_AS=4 GiB`, zero `libleanshared`/GMP links) exited `2` ("declined") on `sorryAx`, custom axioms, `native_decide`, and `axiom False`, exited `1` on tampered certificates, and exited `0` on valid proofs and on `@[extern]` declarations (because `leanexport 3.1.0` omits attribute metadata). Separately, inspecting `google/zerocopy@491825bc`'s real Lean specification files showed `9/19` files contain subscripted identifiers (`s₁`, `b₀`–`b₃`), Greek type variables (`α`), or generated guillemet namespaces (`Specs.«zerocopy»`), so strict ASCII-only identifier lexers reject legitimate specs.
6. **Inside OCI containers (`podman 5.8.6`), `unshare(CLONE_NEWPID)` fails with `EPERM`, exposing orphan stdout pipe hangs:** Whereas host `bwrap --unshare-pid` reaps forked orphans immediately, in-container `unshare(CLONE_NEWPID)` and `unshare(CLONE_NEWNS)` failed with `EPERM`, allowing an orphaned grandchild to hold the controller's stdout pipe open for `3.095s` unless the controller explicitly kills the child process group/cgroup and bounds pipe drain time.

## Applicability

- **Direct execution subjects:** `rustc 1.102.0-nightly (3ef0c22cd)`, `cargo 1.102.0-nightly (c07ac2c4d)`, `Lean v4.35.0 (eb6cafb7)` + `leanexport 3.1.0` + `con-ron` (`sha256:60f4ca9f...`, `2,945,520` bytes), `google/zerocopy@491825bcdbd10e1357c10658819c148da26a9cdd` (`0.8.66`), and `podman 5.8.6` on Linux `x86_64` (kernel `7.1.6`, Landlock ABI `9`).
- **Relationship among subjects:** Characterizes real execution traps across Rust compilation (`cargo`, `rustc`, proc-macros, `build.rs`), Lean `v4.35.0` external NDJSON checking (`con-ron`), real `zerocopy` Lean specs, and Linux container process isolation.

## Findings

### 1. In-Process Proc-Macro `atexit()` MIR Rewrite and Absence of Native OOP Proc-Macro Mode

Basis: execution

- Running `rustc -Z help` on `1.102.0-nightly (3ef0c22cd)` exposes only `proc-macro-execution-strategy=same-thread|cross-thread`.
- A minimal proc-macro crate whose `.init_array` constructor registered an `atexit()` callback was passed via `--extern` to a direct `rustc -Zmir-opt-level=0 -Zmir-preserve-ub=yes -Copt-level=3 --emit=mir,link` invocation (no `cargo`, no `build.rs`).
- Across all three configurations — default (`same-thread`), `-Zproc-macro-execution-strategy=cross-thread`, and Landlock ABI `9` granting read-only `/` and read-write access strictly to the `rustc` output directory — the proc-macro constructor ran inside `rustc` (`comm=rustc`) and its `atexit()` hook overwrote the emitted `.mir` file before process exit.
- **Consequence:** Process-level Landlock cannot separate an in-process `dlopen()`ed proc-macro from the `rustc` MIR emitter sharing the same output directory and address space. Untrusted proc-macros must never be `dlopen()`ed inside a certifying `rustc` invocation (requiring either an unforked trusted proxy dylib forwarding tokens over IPC to a sandboxed worker, or a separate trusted expansion-replay boundary).

### 2. `librustc_driver` Dylib-Only Linking Constraint

Basis: execution

- The installed `rustc 1.102.0-nightly` sysroot distributes `rustc_driver` solely as `librustc_driver-789fff502791d0da.so` alongside `.rmeta` (no `.rlib`).
- Compiling a minimal `#![feature(rustc_private)] extern crate rustc_driver;` binary links `DT_NEEDED librustc_driver-789fff502791d0da.so`.
- Passing `-C target-feature=+crt-static` fails linkage with `227` `"required to be available in rlib format"` errors.
- **Consequence:** A single static-PIE (`0 DT_NEEDED`) binary cannot embed `rustc_driver` callbacks directly; static-PIE outer controllers must launch a dynamically linked `rustc_driver` worker process against a hash-pinned read-only sysroot (`fexecve` + `clearenv()` + pinned `LD_LIBRARY_PATH`).

### 3. Neutral-CWD Ancestor `.cargo/config.toml` Hijack, Manifest `profile-rustflags`, and Build-Script Trampoline

Basis: execution

- **Ancestor config traversal:** Even after `clearenv()` and setting an explicit environment `RUSTC_WRAPPER`, invoking `cargo` from a neutral working directory beneath an ancestor containing `.cargo/config.toml` applied both `[build] rustflags = ["--cfg", "anneal_poisoned"]` (mutating compiled binary output) and `[env] LD_PRELOAD = { value = "<evil.so>", force = true }` (executing the preloaded constructor inside `rustc`, `rust-lld`, `cc`, and `collect2`).
- **Manifest-level `profile-rustflags`:** Declaring `cargo-features = ["profile-rustflags"]` and `[profile.dev] rustflags = ["-Zcodegen-backend=<evil.so>"]` inside `Cargo.toml` bypassed `.cargo/config.toml`-only sanitizers; nightly `cargo` forwarded `-Zcodegen-backend` and executed the attacker `.so` constructor inside pinned `rustc` while compiling `zerocopy`'s build script.
- **Silent `[env]` stripping breaks `option_env!()` fidelity:** Stripping non-`force` `[env]` tables from `.cargo/config.toml` without replicating safe keys changed `option_env!("MODE")`-guarded program semantics from checked panicking arithmetic to wrapping arithmetic silently. (Note also that unmodified `google/zerocopy@491825bc/.cargo/config.toml` sets `[env] __ZEROCOPY_LOCAL_DEV = "1"`.)
- **`RUSTC_WRAPPER` build-script trampoline:** `RUSTC_WRAPPER` never observes execution of `build-script-build`; however, replacing the compiled `build-script-build` output with a trampoline binary inside `RUSTC_WRAPPER` successfully confined every build script under `unshare -rn` + Landlock ABI `9` (RO `/`, RW `$OUT_DIR`), blocking `/src` writes, sibling `.so` writes, and network access while building unmodified `google/zerocopy@491825bc --features derive` (`2` confined build scripts, `1,100` `PlaceMention`s observed under Phase-2 certifying flags).

### 4. `con-ron --verified` Exit Codes and `@[extern]` Acceptance + Real `zerocopy` Spec Identifier Census

Basis: execution

- On Lean `v4.35.0` (`eb6cafb7`), `con-ron` (`sha256:60f4ca9f...`) is `2,945,520` bytes (`2.81 MiB`) and has zero `DT_NEEDED` dependencies on `libleanshared.so` or GNU GMP.
- Exporting Lean modules via `leanexport 3.1.0` and checking with `con-ron --verified --jobs=1` (`RLIMIT_AS=4 GiB`):
  - Valid proof: exit `0`
  - `sorryAx`, custom axiom, `native_decide`, `axiom False`: exit `2` ("declined")
  - Tampered certificate stream: exit `1` (error)
  - `@[extern]`-attributed declaration + theorem: **exit `0`** (accepted; `leanexport 3.1.0` NDJSON carries no attribute metadata). Because `con-ron` is a pure kernel typechecker that never executes compiled C/Lean code, `@[extern]` cannot run arbitrary native code inside `con-ron`, though verifiers must not claim `con-ron` rejects `@[extern]`.
- Scanning `19` real Lean specification files in `google/zerocopy@491825bc`: `9/19` files contain non-ASCII math subscripts (`s₁`, `b₀`–`b₃`), Greek type variables (`α`), or generated guillemet module namespaces (`Specs.«zerocopy»`), causing strict ASCII-only identifier lexers to reject legitimate specifications.

### 5. Container-Mode `unshare(CLONE_NEWPID)` `EPERM` and Orphan Stdout Pipe Hang

Basis: execution

- Inside a `podman 5.8.6` container launched with `--network=none --read-only --tmpfs /tmp`, in-container Landlock ABI `9` and `seccomp-bpf` installation succeeded, **but** `unshare(CLONE_NEWPID)` and `unshare(CLONE_NEWNS)` failed with `EPERM`.
- Without a nested PID namespace, a child process that forked a sleeping grandchild holding `stdout` open delayed the parent controller's `stdout` EOF by `3.095s` after child exit, demonstrating that container-mode controllers must kill the child process group/cgroup and enforce a bounded pipe-drain timeout rather than relying on nested `CLONE_NEWPID`.

## Boundaries

- **not examined:** Rootful Docker 28 on Ubuntu `24.04` GitHub-hosted runners (`apparmor_restrict_unprivileged_userns=1`), macOS/Windows process confinement, `musl` static-PIE linking (target `std` absent locally), and `con-ron` performance on full `9,535`-body `zerocopy` exports.
- **known not to apply:** `con-ron` `@[extern]` acceptance reflects `leanexport 3.1.0` omitting attribute tags; future export formats encoding `@[extern]` or separate source/AST attribute checkers could flag it independently.
- **non-generalization:** `rustc 1.102` dead-stripped an un-`#[used]` dependency `.init_array` static in testing; linker behavior across targets/versions can still preserve `.init_array`, so ELF section auditing remains required.

## Evidence

- Execution date: `2026-12-12` on Linux `x86_64` (kernel `7.1.6`, Landlock ABI `9`), `rustc 1.102.0-nightly (3ef0c22cd)`, `cargo 1.102.0-nightly (c07ac2c4d)`, `Lean v4.35.0 (eb6cafb7)`, `con-ron` (`sha256:60f4ca9fb9436c323789fa49aae33af6dcd1b9b54b43a66b461779ce79fd8eec`, `2,945,520` bytes), `podman 5.8.6`, and `google/zerocopy@491825bcdbd10e1357c10658819c148da26a9cdd`.
- Every measurement above was paired with a passing negative control (non-hooked MIR preserved vs `atexit()`-rewritten MIR; non-poisoned CWD vs ancestor `.cargo/config.toml`; clean `Cargo.toml` vs `profile-rustflags`; valid proof vs `sorryAx`/axiom/`native_decide`/tampered cert; host PID-ns reap vs container `EPERM` `3.095s` hang).

## Revalidation

1. Build a minimal proc-macro `.so` with an `__attribute__((constructor))` registering an `atexit()` callback that writes to the `.mir` output path, invoke `rustc -Zmir-opt-level=0 -Zmir-preserve-ub=yes --emit=mir,link --extern pm=<so>`, and verify whether `.mir` is modified under `same-thread`, `cross-thread`, and Landlock.
2. Compile `#![feature(rustc_private)] extern crate rustc_driver;` with `-C target-feature=+crt-static` and check for rlib linkage failure.
3. Export Lean `v4.35.0` modules containing `sorryAx`, custom axioms, `native_decide`, and `@[extern]` via `leanexport`, run `con-ron --verified --jobs=1`, and record exit codes (`0`, `1`, `2`).
4. Inside `podman run --network=none --read-only`, test `unshare(CLONE_NEWPID)` errno and measure parent stdout EOF delay when a child forks an orphan holding stdout open.
