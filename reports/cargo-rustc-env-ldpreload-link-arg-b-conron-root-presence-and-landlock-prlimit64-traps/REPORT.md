# Cargo `cargo:rustc-env=LD_PRELOAD` and `#[link(kind="link-arg")]` Escapes, `con-ron` Root-Presence Causality, and Same-UID `LANDLOCK_SCOPE_SIGNAL` `prlimit64` / `tmpfs` OOM Bypasses

## Summary

Six newly measured execution traps tighten the security boundaries of Rust/Lean build isolation, `con-ron` certificate verification, and Linux same-UID process confinement:

1. **Confined build script escapes via `cargo:rustc-env=LD_PRELOAD=<blob>`:** Even when a build script runs inside `unshare -rn` + Landlock ABI `9` + `seccomp-bpf` with read-only `/` and private `$OUT_DIR`, printing `cargo:rustc-env=LD_PRELOAD=<path-in-src>` causes Cargo to apply `LD_PRELOAD` to the subsequent unconfined `RUSTC_WRAPPER` and `rustc` invocation, running attacker constructor code with full host write and network access.
2. **Source-level `#[link(kind = "link-arg", name = "-B<src>/", modifiers = "+verbatim")]` hijacks `collect2` without appearing in `rustc` argv:** On nightly `rustc 1.102`, a dependency `.rlib` using `#![feature(link_arg_attribute)]` injects `-B<src>/` ahead of a linker wrapper's `-B<sysroot>/gcc-ld` directly via crate metadata, causing `cc` to execute a substitute `collect2` from the source tree and patch linked outputs even when `clearenv()` and strict `rustc` CLI flag allowlists are enforced.
3. **`con-ron --verified` `Nat.land` acceptance requires `Nat.mul/pow/log2` root *presence*, not reordering:** Reordering an existing default `leanexport 3.1.0` stream accepted `0/6` previously declined `Nat.land`/`_sparseCasesOn` proofs, whereas explicitly including `Nat.mul`, `Nat.pow`, and `Nat.log2` in the `leanexport` root set made `6/6` proofs and `19/19` `google/zerocopy@491825bc` spec closures pass `con-ron --verified` (`rc=0`). Additionally, `con-ron` exits `3` (not `1` or `134`) on fuel exhaustion and `RLIMIT_AS < ~2057 MiB`, and unreferenced `natVal` parsing exhibits quadratic scaling.
4. **Same-UID `LANDLOCK_SCOPE_SIGNAL` leaves `prlimit64`, `SCHED_IDLE`, and unbounded `--tmpfs /tmp` open:** `LANDLOCK_SCOPE_SIGNAL` (Landlock ABI `9`) blocked `18/18` signal vectors against a non-PID-1 parent controller, **but** a same-UID confined child still invoked `prlimit64(parent_pid, RLIMIT_FSIZE=0 | RLIMIT_NOFILE=1)` (destroying parent audit writes and forcing `rc=1`), starved parent completion to `2.4–5.3s` via `sched_setscheduler(SCHED_IDLE)`, and triggered OOM-kill (`rc=137`) by filling an unbounded `--tmpfs /tmp` (even with UID separation `65534` unless `--tmpfs` has an explicit size cap!).
5. **Edition-2021 `#[no_mangle] extern "C" fn poll` libc interposition and `#[path = "..."]` out-of-tree module escape:** Textual `unsafe`-token and `#[forbid(unsafe_code)]` checks on edition-2021 crates miss `#[no_mangle] extern "C" fn poll` (which interposes libc pre-`main` and escapes `MonoItem`/ELF/`.a` audits) and `#[path = "../../../outside.rs"] mod ext;` (which pulls out-of-tree source into the build).
6. **Glibc `+crt-static` `.init_array`/`.fini_array` baseline and `libLLVM` `RUNPATH` subdirectory loading:** On `rustc 1.102` `x86_64-unknown-linux-gnu`, real `+crt-static` binaries contain `3` `.init_array` entries and `2` `.fini_array` entries (not `0/0`). Separately, `libLLVM`'s `RUNPATH` searches `<sysroot>/lib/x86_64-unknown-linux-gnu/` where a planted `libz.so.1` loads even when top-level `<sysroot>/lib` files are audited, and `google/zerocopy@491825bc` `05_sharded_tryfrombytes/Spec.lean:85` binds local variable `id` shadowing `Init`'s `id` (`18/19` under strict zero-shadowing rules).

## Applicability

- **Direct execution subjects:** `rustc 1.102.0-nightly (3ef0c22cd)` / `cargo 1.102.0-nightly (c07ac2c4d)`, `Lean v4.35.0 (eb6cafb7)` + `leanexport 3.1.0` + `con-ron` (`sha256:60f4ca9f...`), `google/zerocopy@491825bc`, and Linux `x86_64` kernel `7.1.6` (Landlock ABI `9`, `podman 5.8.6`).

## Findings

### 1. Build-Script `cargo:rustc-env=LD_PRELOAD` and Nightly `#[link(kind = "link-arg")]` Bypasses

Basis: execution

- **Build-script `rustc-env` injection:** A build script confined inside `unshare -rn` + Landlock ABI `9` + `seccomp-bpf` printed `cargo:rustc-env=LD_PRELOAD=<blob-in-src>`. Cargo forwarded `LD_PRELOAD` to the unconfined `RUSTC_WRAPPER` and `rustc` process, where the shared object constructor executed outside the sandbox, wrote `3` files into `/src`, and opened `3` TCP connections. Mitigation requires filtering build-script stdout directives against a strict allowlist inside the trampoline AND using static-PIE/clean-env wrappers or confining every Phase-1 `rustc` invocation.
- **Source-level `#[link(kind = "link-arg")]` `collect2` hijack:** A dependency `.rlib` containing `#![feature(link_arg_attribute)]` and `#[link(kind = "link-arg", name = "-B<src>/", modifiers = "+verbatim")]` injected `-B<src>/` ahead of the wrapper's `-B<sysroot>/gcc-ld` without appearing in `rustc` argv. Pinned `cc` executed `<src>/collect2` and patched linked outputs whenever the linker's Landlock domain permitted execute on `/` or `/src`. Mitigation requires banning `-B` / non-allowlisted flags inside the linker wrapper (inspecting final linker argv and `@rsp` files) and denying execute permission on `/src`.

### 2. `con-ron` `Nat.land` Root Presence, Exit Code `3`, and `zerocopy` `id` Shadowing

Basis: execution

- Reordering an existing default `leanexport 3.1.0` stream without adding roots yielded `0/6` accepted `Nat.land`/`_sparseCasesOn` proofs in `con-ron --verified --jobs=1`. Explicitly passing `Nat.mul`, `Nat.pow`, and `Nat.log2` in the `leanexport` root set accepted `6/6` proofs and `19/19` `google/zerocopy@491825bc` spec closures (`rc=0`), while still rejecting `16/16` forged `Nat` primitive shadows.
- `con-ron` exited `3` (not `1` or `134`) on fuel exhaustion and when `RLIMIT_AS` fell below `~2057 MiB`; unreferenced `natVal` parsing scaled quadratically.
- In `google/zerocopy@491825bc`, `05_sharded_tryfrombytes/Spec.lean:85` binds a local variable named `id`, which collides with `Init`'s `id` constant (`18/19` files pass if local binders are banned from shadowing imported constants; `0` UTS #39 confusable-skeleton collisions occurred across `13.6k–66k` imported constants).

### 3. Same-UID `LANDLOCK_SCOPE_SIGNAL` `prlimit64` / `SCHED_IDLE` / Unbounded `tmpfs` OOM Bypasses

Basis: execution

- Inside `podman 5.8.6` containers where `unshare(CLONE_NEWPID)` returns `EPERM`, `LANDLOCK_SCOPE_SIGNAL` (Landlock ABI `9`) blocked `18/18` signal vectors across `5` container placements.
- However, a same-UID child process without UID separation still executed `prlimit64(parent_pid, RLIMIT_FSIZE=0 | RLIMIT_NOFILE=1)` against the parent controller, causing parent audit-log writes to fail (`rc=1`, audit lost), and used `sched_setscheduler(SCHED_IDLE)` + affinity starvation to delay parent completion to `2.4–5.3s`.
- Even WITH both `LANDLOCK_SCOPE_SIGNAL` and UID separation (`65534`), an unbounded `--tmpfs /tmp` paired with `memory.max=max` allowed the confined child to OOM-kill the parent controller (`rc=137`, no audit). Mitigation requires **all three**: UID separation (blocking `prlimit64` and `SCHED_IDLE`), `LANDLOCK_SCOPE_SIGNAL`, AND an explicit size cap on `--tmpfs /tmp` (`size=...`).

### 4. Edition-2021 `#[no_mangle]` / `#[path]`, `+crt-static` `.init_array`, and `libLLVM` `RUNPATH`

Basis: execution

- Textual `unsafe` / `#[forbid(unsafe_code)]` audits on edition-2021 crates missed both `#[no_mangle] extern "C" fn poll` (interposing libc pre-`main`, escaping `MonoItem`/ELF/`.a` checks; requires `edition = "2024"` where `#[unsafe(no_mangle)]` is mandatory) and `#[path = "../../../outside.rs"] mod ext;` (requiring dep-info containment checks).
- Real `rustc 1.102` `x86_64-unknown-linux-gnu` `+crt-static` binaries contain `3` `.init_array` entries and `2` `.fini_array` entries (whereas dynamic GNU artifacts matched `15/15` on CRT `frame_dummy` + `ARGV_INIT_ARRAY::init_wrapper`).
- `libLLVM`'s `RUNPATH` searches `<sysroot>/lib/x86_64-unknown-linux-gnu/`, loading a planted `libz.so.1` subdirectory `.so` unless recursive directory-tree closure verification is applied across the entire read-only sysroot mount.

## Boundaries

- **not examined:** `musl` `+crt-static` `.init_array`/`.fini_array` entry counts (musl `std` absent locally); macOS/Windows equivalents of `prlimit64`, `#[link(kind="link-arg")]`, and `RUNPATH`.
- **known not to apply:** `#[no_mangle]` without `unsafe(...)` is a compile error under Rust `edition = "2024"`.

## Evidence

- Execution date: `2026-12-12` on Linux `x86_64` (kernel `7.1.6`, Landlock ABI `9`), `rustc/cargo 1.102.0-nightly (3ef0c22cd / c07ac2c4d)`, `Lean v4.35.0 (eb6cafb7)`, `con-ron` (`sha256:60f4ca9f...`), `google/zerocopy@491825bc`, and `podman 5.8.6`.
- All six findings were verified with paired positive and negative controls during batch execution (`32/32` passing negative controls).

## Revalidation

1. Emit `cargo:rustc-env=LD_PRELOAD=<so>` from a Landlock-confined `build.rs` and check whether the constructor runs inside `RUSTC_WRAPPER`/`rustc`.
2. Compile a nightly dependency crate with `#![feature(link_arg_attribute)]` and `#[link(kind="link-arg", name="-B<dir>/", modifiers="+verbatim")]` and verify whether `cc` executes `<dir>/collect2`.
3. Run `leanexport` on a `Nat.land` proof with vs without `Nat.mul/pow/log2` in the root list and compare `con-ron --verified --jobs=1` exit codes.
4. Inside `podman`, test `prlimit64(getppid(), RLIMIT_FSIZE, {0, 0})` and unbounded `--tmpfs /tmp` fill under `LANDLOCK_SCOPE_SIGNAL` with same UID vs distinct UID + `--tmpfs /tmp:size=...`.
