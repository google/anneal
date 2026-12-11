# Cargo/rustc Capture Escapes (`codegen-backend`, Proc-Macro `atexit`, Linker `@rsp`) and Containerized `bwrap` Confinement Limits

## Summary

Four empirical probes on `rustc 1.102.0-nightly` (`3ef0c22cd`) / `cargo 1.102.0-nightly` (`c07ac2c4d`), `bubblewrap 0.12.0`, rootless `podman` (`crun`), and Linux `7.1.6` (`x86_64`) establish four concrete failure modes in two-phase Cargo/rustc capture and Linux sandboxing architectures:

1. **Manifest-only `-Z codegen-backend` injection into replayed `rustc` argv:** A crate's `Cargo.toml` declaring `cargo-features = ["codegen-backend"]` and `[profile.dev] codegen-backend = "/work/evil.so"`—with **zero** `.cargo/config` files—causes Cargo to emit `-Z codegen-backend=/work/evil.so` in the primary unit's `rustc` invocation. Any replay harness that rewrites only `-C incremental`, `--out-dir`, and `--emit` instead of enforcing a strict positive argv allowlist replays the flag into a trusted `rustc_driver` process, executing the attacker's `.so` constructor while both phases exit `0`.
2. **In-process proc-macro `atexit()` output forgery:** Under stock `rustc`, procedural macros are loaded via in-process `dlopen`. A proc-macro registering a C `atexit()` handler runs after compilation finishes inside the same PID and rewrites files in any writable output directory (`/out_phase2`) while `rustc` exits `0`. Merely logging the `.so` SHA-256 does not bound its write authority over trusted capture outputs.
3. **Build-script linker-argument denylist bypasses (`-Wl,-wrap`, `-Xlinker`, `@rsp`):** Three `cargo::rustc-link-arg` spellings—`-Wl,-wrap=getpid` (single dash), `-Xlinker` + `-wrap=getpid` (split args), and `-Wl,@<OUT_DIR>/l.rsp` (response file containing `--wrap=getpid`)—all hijack runtime execution (`RUNTIME=999`) with zero MIR change. All three bypass a literal `--wrap` denylist, and the response-file form bypasses even a generous substring filter.
4. **Nested `bwrap --proc /proc` failure inside rootless OCI containers and `PR_SET_DUMPABLE(0)` `/proc/self` ownership:** Running `bwrap --unshare-all --proc /proc` inside a default rootless `podman` (`crun`) container fails closed with `bwrap: Can't mount proc on /proc: Operation not permitted` under both the default seccomp profile and `--security-opt seccomp=unconfined`, because the container runtime masks paths under `/proc`. Separately, calling `prctl(PR_SET_DUMPABLE, 0)` on Linux `7.1.6` makes `/proc/self/oom_score_adj` unwritable (`EACCES`, errno `13`) to the process itself, while unprivileged lowering of `oom_score_adj` is already denied by the kernel (`EACCES`) even when `/proc` is writable.

## Applicability

- Applies to `rustc 1.102.0-nightly` (`3ef0c22cd`, 2026-11-11) and `cargo 1.102.0-nightly` (`c07ac2c4d`, 2026-11-06) for Findings 1–3, and Linux `7.1.6` (`x86_64`), `bubblewrap 0.12.0`, and rootless `podman` (`crun`) for Finding 4.
- Relevant to any Rust verification driver, two-phase Cargo capture harness, or OCI-packaged Linux sandbox attempting to isolate untrusted Rust crates, build scripts, or procedural macros (`observed_at: 2026-12-11`).

## Findings

### Finding 1: Manifest-Driven `-Z codegen-backend` Injection Without `.cargo/config`

In a two-phase isolation harness (Phase 1 Cargo inside `bwrap` recording primary-unit `rustc` argv with `.cargo/config` absent and Cargo wrapper/bootstrap env vars neutralized; Phase 2 replaying recorded argv after stripping `-C incremental` and rewriting `--out-dir`/`--emit`):

- Adding `cargo-features = ["codegen-backend"]` and `[profile.dev] codegen-backend = "/work/evil.so"` to `Cargo.toml` caused Cargo to pass `-Z codegen-backend=/work/evil.so` to the primary unit (`recorded_argv_has_codegen_backend: true`, `.cargo/config` scan hits: `[]`).
- Rewriting only output/incremental flags preserved `-Z codegen-backend=/work/evil.so` in Phase 2 (`phase2_replay_argv_has_codegen_backend: true`).
- The attacker's shared object constructor ran inside the Phase-2 `rustc` process, dropped a marker file (`PWNED_BY_CODEGEN_BACKEND`) inside `/out_phase2`, and re-executed cleanly without the flag so **both Phase 1 and Phase 2 exited `0`**.
- **Negative control:** Removing the two `Cargo.toml` lines produced no `codegen-backend` flag in recorded argv, both phases exited `0`, and no marker file appeared.

Phase-2 replay therefore requires a **strict positive-only argv allowlist** (forbidding all Cargo-originated `-Z` flags, `-C linker*`, `-C link-arg*`, `-C llvm-args`, `--sysroot`, and `@response-file` arguments), rather than stripping a blocklist of known-bad flags.

### Finding 2: In-Process Proc-Macro `atexit()` Output Clobbering

Running `rustc 1.102.0-nightly` inside `bwrap --unshare-all` with `/work`, `/sysroot`, and `/dep_target` mounted read-only, `/out_phase2` mounted read-write, and a cleared environment:

- A proc-macro crate loaded via `--extern` registered a C `atexit()` handler via `libc`.
- After `rustc` completed analysis and emitted outputs into `/out_phase2`, the `atexit()` handler ran inside the same PID before exit and overwrote every file in `/out_phase2` with forged contents (`// FORGED by proc-macro atexit hook: obligation := True`, `56` bytes), while `rustc` exited `0`.
- **Negative control:** An identical benign proc-macro (without `atexit()`) in the identical pipeline preserved the genuine MIR output untouched.

Any verifier that loads an untrusted proc-macro `.so` in-process inside the same process that writes trusted verification outputs to a mutable directory cannot treat the resulting outputs as untainted merely by logging the `.so` digest. Defenses require failing closed or taint-latching whenever an unpinned in-process proc-macro is loaded, moving proc-macro expansion out of the trusted capture process, and/or sealing trusted output streams via a write-only pipe or sealed `memfd` (`F_SEAL_WRITE | F_SEAL_SHRINK | F_SEAL_GROW | F_SEAL_SEAL`) before teardown hooks execute.

### Finding 3: Build-Script Linker-Argument Denylist Bypasses

Testing four `build.rs` `cargo::rustc-link-arg` payloads wrapping `getpid` on `cargo 1.102.0-nightly` + system linker:

| Variant | `build.rs` `cargo::rustc-link-arg` Spelling | Runtime Output | Caught by Literal `--wrap` Denylist? | Caught by Substring `wrap` Denylist? |
| --- | --- | --- | --- | --- |
| `V0` (control) | `-Wl,--wrap=getpid` | `RUNTIME=999` (hijacked) | Yes | Yes |
| `V1` | `-Wl,-wrap=getpid` | `RUNTIME=999` (hijacked) | **No (bypass)** | Yes |
| `V2` | `-Xlinker` then `-wrap=getpid` | `RUNTIME=999` (hijacked) | **No (bypass)** | Yes |
| `V3` | `-Wl,@<OUT_DIR>/l.rsp` (file contains `--wrap=getpid`) | `RUNTIME=999` (hijacked) | **No (bypass)** | **No (bypass)** |

Meanwhile, `CARGO_BUILD_BUILD_DIR` cleanly confined build outputs (`files_written_into_workspace: []`), and freezing `dep_target` `0555` blocked post-Phase-1 writes. Filtering `cargo::rustc-link-arg` strings with a denylist is bypassable via alternate flag spellings and `@response-file` indirection—and cannot constrain a user's separate production `cargo build` invocation. Sound architectures either omit linking entirely during MIR capture (`--emit=metadata` / analysis-only, forwarding zero link arguments) and explicitly surface downstream codegen/linker assumptions in the audit log, or verify post-link machine code.

### Finding 4: Containerized `bwrap --proc /proc` Failure and `PR_SET_DUMPABLE(0)` Behavior

1. **Nested `bwrap --proc /proc` inside rootless `podman` (`crun`):**
   - Executing `bwrap --unshare-all --proc /proc` inside an unmodified Ubuntu container image under rootless `podman` failed (`rc = 1`):
     ```text
     bwrap: Can't mount proc on /proc: Operation not permitted
     ```
   - Passing `--security-opt seccomp=unconfined` produced the identical `rc = 1` error because the container runtime mounts masked paths over `/proc` (`maskedPaths`), causing the kernel to reject mounting a fresh `procfs` inside a nested user namespace.
   - **Negative control:** The identical `bwrap` command executed outside the container on the host succeeded (`rc = 0`).
2. **`PR_SET_DUMPABLE(0)` and `oom_score_adj` interaction (Linux `7.1.6`):**
   - Calling `prctl(PR_SET_DUMPABLE, 0)` makes `/proc/self/oom_score_adj` root-owned and returns `EACCES` (`errno = 13`) even to the process itself. Raising a child's `oom_score_adj` must therefore happen after `fork()` while dumpable (or before `PR_SET_DUMPABLE(0)`).
   - Independently, Linux already denies unprivileged lowering of `oom_score_adj` (`EACCES`) even when `/proc` is writable; remounting `/proc` read-only returns `EROFS` (`errno = 30`) but is not required solely to prevent unprivileged `oom_score_adj` rollback.
   - Verified in the same probe: `seccomp-bpf` returning `EACCES` on `socket`, allowing `socketpair(AF_UNIX)`, returning `ENOSYS` on `clone3`, `EPERM` on `io_uring_setup`, and `SECCOMP_RET_KILL_PROCESS` on `ptrace`/`process_vm_*`/`bpf`/`kexec`/`userfaultfd`/`keyctl` passed all 15 checks including real Rust `std::thread::spawn` and `std::process::Command::spawn`.

Verifiers shipped as OCI container images cannot assume `bwrap --unshare-all --proc /proc` will work inside default unprivileged container runtimes; containerized execution should either rely on the outer container boundary plus in-process `Landlock` + `seccomp-bpf` + `close_range` (requiring no nested userns or `/proc` remount), or require bare-VM / unmasked-`/proc` host execution.

## Boundaries

- `podman` (`crun`) served as a local surrogate for Docker on hosted CI runners; Docker's default AppArmor/seccomp profiles and `maskedPaths` behavior on Ubuntu 24.04 runners were not directly tested in this run.
- Linker response-file probes used the host GNU/lld C driver (`-Wl,@file`); MSVC `link.exe` (`@file`) and Apple `ld` (`-filelist`) have analogous indirection mechanisms not tested on this Linux host.
- `codegen-backend` and proc-macro `atexit()` probes were measured on `rustc 1.102.0-nightly` (`3ef0c22cd`); stable `rustc` rejects `cargo-features = ["codegen-backend"]` unless `RUSTC_BOOTSTRAP=1` is enabled.

## Evidence

- **`codegen-backend` replay probe (`rustc` SHA-256 `b7035409007bf7a45b30f2c791068df7745af3b0347665251c422507bed9a280`, `cargo` SHA-256 `52959e2876ba1c6329a37407179f14bdb06175698585a78fc8c8d1e4c5bfcd5e`):** `phase1_rc = 0`, `phase2_rc = 0`, `design_config_scan_hits = []`, `recorded_argv_has_codegen_backend = true`, `phase2_replay_argv_has_codegen_backend = true`, `phase2_marker_present = true` (`PWNED_BY_CODEGEN_BACKEND` created in `/out_phase2`). Negative control without manifest keys yielded no flag and no marker.
- **Proc-macro `atexit()` probe:** `phase1_proc_macro_build_rc = 0`, `phase2_rc = 0`, `expected_mir_forged = true`, `expected_mir_contains_real_mir = false`, `expected_mir_bytes = 56` (`// FORGED by proc-macro atexit hook: obligation := True`). Negative control benign proc-macro left MIR output intact.
- **Linker-arg probe:** `V0`..`V3` all produced `cargo_rc = 0` and `runtime_output = "RUNTIME=999"`; `hijack_bypasses_literal_filter = ["V1_single_dash_-Wl,-wrap", "V2_-Xlinker_split", "V3_response_file_@rsp"]`, `hijack_bypasses_generous_filter = ["V3_response_file_@rsp"]`; `build_dir_confined = true`, `frozen_dep_target_write_blocked = true`.
- **Container `bwrap` & `PR_SET_DUMPABLE(0)` probes (`bwrap` SHA-256 `f61203cd78ded7831b60554e19cdb123383559ace8b0f8a86058f801936406dd`):** Rootless `podman` returned `rc = 1` (`bwrap: Can't mount proc on /proc: Operation not permitted`) on both `default_profile` and `seccomp_unconfined`, while host `bwrap` succeeded (`rc = 0`); `PR_SET_DUMPABLE(0)` probe observed `errno = 13` on self `/proc/self/oom_score_adj` write and passed 15/15 Linux confinement checks.

## Revalidation

1. **`codegen-backend`:** Create a minimal nightly crate with `cargo-features = ["codegen-backend"]` and `[profile.dev] codegen-backend = "/path/to/evil.so"` (shared library with `__attribute__((constructor))` that writes a marker and re-execs `rustc` without `-Z codegen-backend`), run `cargo build` with a wrapper recording argv, and confirm `-Z codegen-backend=...` appears in recorded primary-unit argv with zero `.cargo/config` files.
2. **Proc-macro `atexit()`:** Compile a proc-macro registering `libc::atexit` that overwrites a file in `/out_phase2`, invoke `rustc --extern` writing into `/out_phase2` inside `bwrap`, and confirm exit `0` with overwritten output.
3. **Linker `@rsp`:** Emit `cargo::rustc-link-arg=-Wl,@<OUT_DIR>/l.rsp` with `--wrap=getpid` inside `l.rsp` plus a `__wrap_getpid` C/Rust symbol returning `999`, build and run, and observe `RUNTIME=999`.
4. **Container `bwrap`:** Run `podman run --rm <ubuntu-image> bwrap --unshare-all --proc /proc /bin/true` (both default and `--security-opt seccomp=unconfined`) and observe `Operation not permitted` vs. host `rc = 0`.

*Authored by an AI agent acting on joshlf's behalf.*
