# OCI `seccomp` `setsid`/`setpgid` Toolchain Survival, Container PID-1 `SIGKILL` Immunity, Reproducible Multi-Arch OCI Images, Static-PIE `musl` Determinism, and `.NET` `actions/runner` Command Channels

## Summary

- **Blocking `SYS_setsid` (`112`) and `SYS_setpgid` (`109`) with `EPERM` closes PID-shared OCI orphan escapes while preserving 100% survival across all six verification toolchains:**
  - Under `seccomp-bpf` (`support/seccomp_setsid_launcher.c`), a grandchild calling `setsid()` / `setpgid(0, 0)` fails with `EPERM` (`errno = 1`), stays trapped in its parent's process group, and is atomically reaped by `kill(-pgid, SIGKILL)` (`orphan_mutated = false` vs. `true` without the filter) on both host Linux `7.1.6` and rootless `podman 5.8.6` (`crun`).
  - Unmodified **`rustc 1.102.0-nightly`**, **`cargo 1.102.0-nightly`**, **`lean v4.35.0`** (`prelude` `MirBase` plus `Init` `omega`/`native_decide`), **`leanexport 3.1.0`**, **`con-ron --verified`** (`--jobs=1` and `--jobs=4`), and **`nanoda_bin 0.4.19`** all exit **`rc = 0`** under `SYS_setsid`/`SYS_setpgid -> EPERM` **and** even when additionally blocking `SYS_kill`/`SYS_tkill`/`SYS_tgkill`/`SYS_pidfd_send_signal -> EPERM`, both bare on Linux `7.1.6` and inside rootless `podman 5.8.6` (`crun`, Ubuntu `24.04`). Under `SYS_tgkill -> EPERM`, `libc::abort()` still fails closed via hardware fault (`SIGSEGV`, signal `11`) rather than returning `0`.
- **Container PID-1 `SIGNAL_UNKILLABLE` semantics have two sharp boundaries, and `PR_SET_DUMPABLE(0)` alone does *not* block same-UID `SIGKILL`:**
  - Live PID-namespace probes (`support/pid1_signal_probe.c`, both `unshare(CLONE_NEWUSER|CLONE_NEWPID)` and container PID 1 inside rootless `podman`) confirm that when the outer gate runs as PID 1 with no handler, child `kill(1, SIGKILL)` and `kill(1, SIGTERM)` both return `0` yet are silently dropped (`pid1_survived = true`), whereas an ancestor PID namespace's `kill(pid1_host_pid, SIGKILL)` terminates PID 1 immediately (`signal = 9`).
  - **Two critical traps:** (1) Installing a `SIGTERM` handler on PID 1 re-exposes PID 1 to child-sent `SIGTERM` (`sigterm_handler_invoked = true`), because `SIGNAL_UNKILLABLE` drops only *uncaught* signals. (2) For a **non-PID-1** gate, `PR_SET_DUMPABLE(0)` blocks `/proc/<gate>/mem` (`EACCES = 13`) **but does not stop a same-UID child from killing the gate with `kill(gate_pid, SIGKILL)` (`killed_by_signal = 9`)**; defending a non-PID-1 gate requires `seccomp` filtering `kill`/`tkill`/`tgkill`/`pidfd_send_signal -> EPERM` (`gate_survived = true`) or Landlock ABI `>= v6` `LANDLOCK_SCOPE_SIGNAL`.
- **Current GitHub-hosted Ubuntu runners (`actions/runner-images@1937559d`) run Linux `7.0.0` (Landlock ABI `>= v6`), retain `apparmor_restrict_unprivileged_userns = 1`, omit `/dev/kvm`, and omit custom cgroup v2 delegation:**
  - `ubuntu-24.04` (x64/arm64, Podman `4.9.3`) and `ubuntu-26.04` (x64/arm64, Podman `5.7.0`, default `ubuntu-latest` as of Nov 2026) all ship kernel **`7.0.0-1020-azure`** (AWS: `7.0.0-1018-aws`), providing Landlock ABI `>= v6` (`LANDLOCK_SCOPE_SIGNAL`). However, `bubblewrap` is not preinstalled, Ubuntu's path-attached `/etc/apparmor.d/bwrap` profile rejects vendored/custom-path `bwrap` binaries with `EPERM` under `apparmor_restrict_unprivileged_userns = 1`, `/dev/kvm` is unavailable on hosted VMs, and `runner-images` configures no custom `Delegate=yes` cgroup v2 sub-slices.
- **Minimal OCI rootfs closure, Lean `v4.35.0` static-GMP licensing, exact layer economics, bit-for-bit deterministic multi-arch OCI Indexes, and GHCR/OCI Referrers rules:**
  - Running a static-musl outer gate alongside dynamic `rustc 1.102`, `cargo`, `rust-lld`, `con-ron`, `nanoda_bin`, `lean v4.35.0`, and `leanexport 3.1.0` requires **only `8` host shared libraries (`3.56 MiB` raw / `1.65 MiB` `zstd -3`)**: 6 from `libc6` (`LGPL-2.1-or-later`), `libgcc_s.so.1` (`GPL-3.0-or-later WITH GCC-exception-3.1`), and `libz.so.1` (`Zlib`).
  - **Licensing discovery:** `libleanshared.so` (`220.41 MiB`) **statically embeds `libgmp`** (`513` exported `__gmp*` symbols; `LICENSES:L1200` cites **GNU LGPL v3**), so Mode-A+B images carry LGPL-3.0 obligations for GMP, whereas Mode-A-only images exclude `libgmp`, `bwrap` (`LGPL-2.0+`/`LGPL-2.1+`), and GNU userland (`GPL-3.0+`).
  - **Lean `v4.35.0` `Init` closure discovery:** Batch `lean -o` compilation strictly requires **`.olean` + `.olean.private` + `.olean.server`** (`349.32 MiB`; omitting `.olean.server` fails with `No such file or directory`), while dropping `.ilean` (`19.81 MiB`), `.ir`/`.ir.sig` (`17.70 MiB`), `Lean/` (`1,278.66 MiB`), and `Lake/` (`110.74 MiB`) passes `omega`, `native_decide`, and `leanexport` cleanly.
  - **Real-sysroot OCI layer sizes (`zstd -3 -T1` / `zstd -10 -T1` / `gzip -6`):**
    - Mode-A runtime (`rustc`+`cargo`+`librustc_driver`+`libLLVM`+`rust-std`+`rust-lld`+`con-ron`+`MirBase`+8 glibc libs): **`557.98 MiB` raw -> `193.06 MiB` (`zstd -3`) / `173.06 MiB` (`zstd -10`) / `202.11 MiB` (`gzip -6`)** (`+718.51 MiB` raw / `+239.77 MiB` `zstd -3` if adding `rustc-dev` `.rlib`s).
    - Minimal `Init`-only Lean `v4.35.0` layer (`lean`+`leanexport`+`libleanshared.so`+`Init` `.olean`/`.private`/`.server`): **`571.88 MiB` raw -> `155.76 MiB` (`zstd -3`) / `141.49 MiB` (`zstd -10`) / `166.79 MiB` (`gzip -6`)** (measured merged Mode-A+B image: **`1,129.85 MiB` raw / `348.88 MiB` `zstd -3` / `314.58 MiB` `zstd -10`**; full `Init/` including `.ilean`/`.ir`: `1,168.85 MiB` raw / `355.72 MiB` `zstd -3`).
  - **Bit-for-bit reproducible multi-arch OCI Image Indexes (`support/deterministic_oci_builder.py`):** Normalizing tar entries (`SOURCE_DATE_EPOCH=0`, `uid/gid=0`, sorted UTF-8 paths, `ustar`, single-threaded `zstd -T1` or `gzip mtime=0`) and canonical JSON produces **bit-for-bit identical** layer `diff_id`, compressed blob, config, per-arch manifest (`amd64`/`arm64`), and multi-arch Image Index SHA-256 digests across distinct build directories and mtimes, and executes cleanly in rootless `podman`.
  - **GHCR deletion & Sigstore OCI Referrers:** Public GHCR versions with **`> 5,000` downloads** cannot be admin-deleted (only `<= 5,000` or private); tags remain mutable while digests are content-addressed. `actions/attest@badbb428` (`push-to-registry: true`) requires **exactly one `sha256` subject** and attaches a Sigstore v0.3 bundle via OCI Referrers API v1.1 (`@sigstore/oci`). Attaching only to the **Image Index digest** leaves per-arch manifest referrers empty unless verified from the Index digest or attested per arch.
- **Static-PIE `musl` target specs (`x86_64` vs. `aarch64`), complete `.NET` `actions/runner` C# command/channel closure, and POSIX exit-code traps:**
  - In `rust-lang/rust@739adecd4` + `musl 1.2.5`, both `x86_64` and `aarch64` musl targets default to `crt_static_default = true`, `static_position_independent_executables = true` (`rcrt1.o` self-relocation), `stack_probes = Inline`, and `128 KiB` default pthread stack; `aarch64` diverges in TLS Variant I (`TLS_ABOVE_TP`), `NO_LEGACY_INITFINI`, `FramePointer::NonLeaf`, `+v8a,+outline-atomics`, and `max_atomic_width = 128`. Reproducible static-PIE compilation (`rustc 1.102`, `support/posix_exit_and_repro_probe.py`) requires `--remap-path-prefix` + `-C codegen-units=1 -C lto=false -C symbol-mangling-version=v0` (optionally `-C link-arg=-Wl,--build-id=none`).
  - In `actions/runner@75697f7d` + `dotnet/runtime@9cb3b725`: **both `stdout` and `stderr`** feed `OutputManager` -> `ActionCommandManager` (`16` registered commands); `StreamReader.ReadLine()` splits strictly on `\r`, `\n`, and `\r\n` (not `U+0085`/`U+2028`/`U+2029`), while `TryParseV2` calls `String.TrimStart()` (`Char.IsWhiteSpace`, stripping all 25 Unicode `White_Space` code points) and legacy V1 `TryParse` matches `##[` at any substring offset via `IndexOf`. In `run:` steps (`ScriptHandler.cs:318`), `ACTIONS_RUNTIME_TOKEN` is absent, **but `ACTIONS_ID_TOKEN_REQUEST_TOKEN` (when `id-token: write` is granted) carries the identical `SystemVssConnection` `AccessToken`**, and `FileCommandManager.ProcessFiles()` reads `_runner_file_commands/*` at step end regardless of env vars — so closing 100% of runner channels requires `env_clear()` **plus** filesystem/FD isolation excluding `_runner_file_commands` **plus** piping and sanitizing both `stdout` and `stderr`. Finally, POSIX `exit(256)` truncates to `code = Some(0)` (`success = true`) and signal termination produces `ExitStatus::code() == None`, both causing fail-open bugs unless outer gates check `status.success()` and normalize failure exit codes to bounded non-zero values (`1`–`125`).

## Applicability

This report extends — without duplicating — three companion corpus reports:
- [`linux-seccomp-landlock-network-closure-podman-and-outer-gate-hardening`](../linux-seccomp-landlock-network-closure-podman-and-outer-gate-hardening/REPORT.md) covers baseline 65-instruction `seccomp-bpf` + Landlock network closure, `clone3 -> ENOSYS`, `socketpair(AF_UNIX)`, and `::add-mask::` / `PR_SET_PDEATHSIG` / `oom_score_adj` hardening.
- [`static-musl-hermetic-c-toolchains-and-cross-platform-confinement-ceilings`](../static-musl-hermetic-c-toolchains-and-cross-platform-confinement-ceilings/REPORT.md) covers `x86_64-unknown-linux-musl` `PT_INTERP` elimination, `128 KiB` vs. `2 MiB` thread stacks, `mallocng` contention, and bundled `rust-lld` zero-C linking.
- [`lean4-transitive-prim-shadow-rust-transitive-procmacro-and-oci-setsid-escapes`](../lean4-transitive-prim-shadow-rust-transitive-procmacro-and-oci-setsid-escapes/REPORT.md) establishes the PID-shared OCI `setsid()` orphan escape and unanchored legacy `##[` command behavior.

Findings in this report apply to:
1. **Linux `x86_64` hosts and rootless OCI containers** verified live on **Linux `7.1.6`** (`Landlock ABI v9`, `podman 5.8.6` / `crun`, `bubblewrap 0.12.0`), running **`rustc`/`cargo 1.102.0-nightly`** (`rust-lang/rust@739adecd444342128b4ef32cbbd8352856cb1651`) and **`Lean v4.35.0`** (`leanprover/lean4@eb6cafb7290e8bd5f2937522d8d804f58f02bafc`, `leanexport 3.1.0`, `con-ron`, `nanoda_bin 0.4.19`).
2. **GitHub Actions hosted runners and attestation pipelines** audited at **`actions/runner@75697f7df6b1104a47f8109b276e38f700fd921f`**, **`actions/runner-images@1937559d16e74ef8152d9c781d2ebafd2501d8b5`**, **`actions/attest@badbb428b0055a04f53d6ce00bda98cf1c04e56e`**, **`actions/attest-build-provenance@9d57eef8c06cd9d6b433effeeb7a6a77b3ff94ad`**, **`dotnet/runtime@9cb3b725e3ad2b57ddc9fb2dd48d2d170563a8f5`** (`v8.0.11`), and **`opencontainers/distribution-spec@97274622c11112caa21efb8c52acca3c6b8fa7f1`**.
3. **`x86_64` and `aarch64` static-PIE `musl 1.2.5`** targets audited from **`rust-lang/rust@739adecd4`** and **`musl@0784374d561435f7c787a555aeab8ede699ed298`**, with live static-PIE byte-identity measurements executed on `x86_64` `rustc 1.102.0-nightly`.

## Findings

### 1. OCI `seccomp` `SYS_setsid`/`SYS_setpgid -> EPERM`, Toolchain Survival, PID-1 `SIGKILL` Immunity, and `runner-images` Audit

Basis: `execution` (`support/seccomp_setsid_launcher.c`, `support/pid1_signal_probe.c` on Linux `7.1.6` and rootless `podman 5.8.6`) + `source` (`actions/runner-images@1937559d`) + `documentation`

#### 1.1 Empirical Orphan Closure & Six-Toolchain Survival Matrix

`support/seccomp_setsid_launcher.c` validates `AUDIT_ARCH_X86_64`, rejects x32 syscalls (`nr >= 0x40000000`), and returns `SECCOMP_RET_ERRNO | EPERM` for `SYS_setsid` (`112`) and `SYS_setpgid` (`109`) — and in its tighter `--block-signals` mode also returns `EPERM` for `SYS_kill` (`62`), `SYS_tkill` (`200`), `SYS_tgkill` (`234`), and `SYS_pidfd_send_signal` (`424`), alongside `PR_SET_DUMPABLE(0)`.

- **Negative control (`--test-orphan`):** Placing the child in its own process group (`setpgid(0, 0)`) *before* installing `seccomp`, then forking a grandchild that attempts `setsid()` / `setpgid(0, 0)` and writes a marker `250 ms` later after the parent calls `kill(-child, SIGKILL)` at `80 ms`:
  - **Without `--block-setsid`:** Host Linux `7.1.6` -> `setsid=491024`, **`orphan_mutated=true`**; rootless `podman` -> `setsid=3`, **`orphan_mutated=true`**.
  - **With `--block-setsid`:** Host Linux `7.1.6` -> `setsid=-1(errno=1)`, `setpgid=-1(errno=1)`, **`orphan_mutated=false`**; rootless `podman` -> `setsid=-1(errno=1)`, `setpgid=-1(errno=1)`, **`orphan_mutated=false`**.
- **Positive control across all six unmodified toolchains:**

| Toolchain / Workload | Host `setsid`/`setpgid -> EPERM` | Host `+ kill/tkill/tgkill/pidfd -> EPERM` | Rootless `podman` `setsid`/`setpgid -> EPERM` | Rootless `podman` `+ signals -> EPERM` | Notes |
| :--- | :---: | :---: | :---: | :---: | :--- |
| **`rustc 1.102.0-nightly`** (`-O`, multi-thread binary / `--crate-type=lib`) | **`rc=0`** | **`rc=0`** | **`rc=0`** | **`rc=0`** | Compiles cleanly with zero `setsid`/`setpgid`/signal syscalls on happy path |
| **`cargo 1.102.0-nightly`** (`build --offline` w/ `build.rs` on host; `check --offline` in `podman`) | **`rc=0`** | **`rc=0`** | **`rc=0`** | **`rc=0`** | `ubuntu:latest` lacks `cc`, so `podman` exercised `cargo check --offline` on lib crate |
| **`lean v4.35.0`** (`MirBase.lean` `prelude` + `Probe.lean` `omega` & `native_decide`) | **`rc=0`** (both) | **`rc=0`** (both) | **`rc=0`** (both) | **`rc=0`** (both) | Requires `-R <root>` or matching CWD for relative module resolution |
| **`leanexport 3.1.0`** (`MirBase` -> `173,887` B NDJSON) | **`rc=0`** | **`rc=0`** | **`rc=0`** | **`rc=0`** | Exact byte-identical `173,887` B export across all 4 cells |
| **`con-ron --verified`** (`--jobs=1` and `--jobs=4`, `--no-pins`) | **`rc=0`** (both) | **`rc=0`** (both) | **`rc=0`** (both) | **`rc=0`** (both) | Multi-threaded arena checker unaffected by `setsid`/`setpgid` or signal filtering |
| **`nanoda_bin 0.4.19`** (`148` decls, `0` errors) | **`rc=0`** | **`rc=0`** | **`rc=0`** | **`rc=0`** | Checked all `148` declarations cleanly |

- **Crash-path nuance when blocking `SYS_tgkill -> EPERM`:** Running `std::process::abort()` (`libc::abort()`) under `--block-signals` (`support/posix_exit_and_repro_probe.py`) caused `tgkill(SIGABRT)` to return `EPERM`, after which glibc fell through to its unconditional crash trap and terminated the process with **`SIGSEGV` (signal `11`)** — still failing closed cleanly (`success = false`). Conversely, an explicit `kill(getpid(), SIGKILL)` returns `EPERM` and continues execution if the caller ignores the return value.

#### 1.2 Container PID-1 `SIGNAL_UNKILLABLE` Immunity vs. Non-PID-1 `PR_SET_DUMPABLE(0)`

Running `support/pid1_signal_probe.c` inside both an unprivileged `unshare(CLONE_NEWUSER | CLONE_NEWPID)` namespace and directly as container PID 1 inside rootless `podman 5.8.6` (`--direct-pid1`) yields identical kernel semantics across all five cases:

| Case | Gate Role & Defenses | Action | Observed Syscall Return | Gate Outcome |
| :--- | :--- | :--- | :--- | :--- |
| **A** | **PID 1** in PID ns, `SIGTERM = SIG_DFL` (no handler) | Same-ns child calls `kill(1, SIGKILL)` and `kill(1, SIGTERM)` | Both return **`0`** (silent kernel drop, not `EPERM`) | **`pid1_survived = true`** (kernel `SIGNAL_UNKILLABLE` drops uncaught signals from same PID ns) |
| **B** | **PID 1** in PID ns, **custom `SIGTERM` handler installed** | Same-ns child calls `kill(1, SIGTERM)` and `kill(1, SIGKILL)` | Both return `0` | **`sigterm_handler_invoked = true`**, `SIGKILL` still dropped (`pid1_survived = true`) |
| **C** | **Non-PID-1** (`PID > 1`), **`PR_SET_DUMPABLE(0)`**, no signal seccomp | Same-UID child opens `/proc/<gate>/mem` and calls `kill(gate, SIGKILL)` | `open("/proc/.../mem") = -1 (EACCES=13)`; **`kill(gate, SIGKILL) = 0`** | **`gate_survived = false` (`killed_by_signal = 9`)** — `PR_SET_DUMPABLE(0)` does NOT prevent same-UID `SIGKILL` |
| **D** | **Non-PID-1** (`PID > 1`), `PR_SET_DUMPABLE(0)` + `seccomp` blocking `kill`/`tkill`/`tgkill`/`pidfd_send_signal` | Same-UID child invokes all 4 signal syscalls targeting `gate_pid` | All 4 return **`-1 (EPERM = 1)`** | **`gate_survived = true`** |
| **E** | **PID 1** in child PID ns | **Ancestor PID namespace** calls `kill(pid1_host_pid, SIGKILL)` | `kill = 0` | **`killed_by_signal = 9`** (preserves host / CI timeout cancellation) |

**Operational rules (derived):**
1. Running the outer gate as **container PID 1** grants free kernel `SIGKILL` immunity against all in-container children *only* if the gate does **not** install an unauthenticated `SIGTERM` exit handler (otherwise a child can send `SIGTERM` to trigger graceful shutdown; inspect `siginfo_t.si_pid == 0` via `SA_SIGINFO` to accept `SIGTERM` only from the ancestor PID namespace, or block signal syscalls in children).
2. Whenever the outer gate is **not PID 1** (e.g., invoked under a shell or host runner), `PR_SET_DUMPABLE(0)` is insufficient on its own; pair it with either `seccomp` blocking `kill`/`tkill`/`tgkill`/`pidfd_send_signal -> EPERM` or Landlock ABI `>= v6` `LANDLOCK_SCOPE_SIGNAL` (or `bwrap --unshare-pid`).

#### 1.3 `actions/runner-images@1937559d` Ubuntu Runner Surface (`ubuntu24`, `ubuntu24-arm`, `ubuntu26`, `ubuntu26-arm`)

Inspecting `images/ubuntu/Ubuntu{2404,2404-Arm64,2604,2604-Arm64}-Readme.md` and `images/ubuntu/scripts/build/{configure-system.sh,configure-environment.sh,configure-limits.sh,install-container-tools.sh}` at `1937559d16e74ef8152d9c781d2ebafd2501d8b5`:

| Runner Image | Kernel Version | Landlock ABI Capability (derived from kernel version) | Systemd / Podman / `bwrap` | `apparmor_restrict_unprivileged_userns` & `/dev/kvm` & cgroup v2 |
| :--- | :--- | :--- | :--- | :--- |
| **`ubuntu-24.04`** (x64) | **`7.0.0-1020-azure`** (AWS: `7.0.0-1018-aws`) | **`>= v6`** (`LANDLOCK_SCOPE_SIGNAL` & `SCOPE_ABSTRACT_UNIX_SOCKET`, added in Linux `6.12`; vs. stock Ubuntu `24.04` GA `6.8` ABI `v4`) | systemd `255.4-1ubuntu8.19`, Podman `4.9.3`, `bwrap` **not preinstalled** | `apparmor_restrict_unprivileged_userns = 1` (Ubuntu default, not lowered by `99-runner-images.conf`); `/dev/kvm` **absent** on hosted VMs; unified cgroup v2 without custom runner `Delegate=yes` sub-slices |
| **`ubuntu-24.04-arm`** (arm64) | **`7.0.0-1020-azure`** | **`>= v6`** | systemd `255.4-1ubuntu8.19`, Podman `4.9.3`, `bwrap` **not preinstalled** | Same Ubuntu `24.04` AppArmor, `/dev/kvm` absent, unified cgroup v2 |
| **`ubuntu-26.04`** (x64, `ubuntu-latest` as of Nov 2026) | **`7.0.0-1020-azure`** (AWS: `7.0.0-1018-aws`) | **`>= v6`** | systemd `259.9-0ubuntu0.1`, Podman `5.7.0` (`install-container-tools.sh` patches `/etc/apparmor.d/usr.bin.pasta`), `bwrap` **not preinstalled** | Same Ubuntu AppArmor `userns` restriction; `/dev/kvm` absent; unified cgroup v2 |
| **`ubuntu-26.04-arm`** (arm64) | **`7.0.0-1020-azure`** | **`>= v6`** | systemd `259.9-0ubuntu0.1`, Podman `5.7.0`, `bwrap` **not preinstalled** | Same Ubuntu AppArmor `userns` restriction; `/dev/kvm` absent; unified cgroup v2 |

**Vendored/custom-path `bwrap` vs. `/usr/bin/bwrap` under Ubuntu AppArmor:** Ubuntu's `apparmor` profile `/etc/apparmor.d/bwrap` grants `userns` permission strictly by executable path attachment (`profile bwrap /usr/bin/bwrap`). Consequently, executing a vendored or relocated `bwrap` binary outside `/usr/bin/bwrap` fails with `EPERM` on `CLONE_NEWUSER` under `kernel.apparmor_restrict_unprivileged_userns = 1` unless `/usr/bin/bwrap` is installed via `apt`, a custom AppArmor profile is loaded, or `sysctl -w kernel.apparmor_restrict_unprivileged_userns=0` is applied (on runners with `sudo`). Similarly, `configure-limits.sh` sets only `DefaultLimitNOFILE=65536` and `DefaultLimitSTACK=16M:infinity` without configuring unprivileged `cgroup.kill` / `memory.max` sub-cgroup delegation for the `runner` user, so unprivileged per-phase `cgroup.kill` is not guaranteed out of the box on hosted runners.

---

### 2. Reproducible Multi-Arch OCI Images, Minimal `glibc`+`musl` Rootfs Closure, Licensing, Sizing, and GHCR/Sigstore Semantics

Basis: `execution` (`readelf -d`, `ldd`, `nm -D`, `support/deterministic_oci_builder.py`, real-sysroot tar/`zstd`/`gzip` benchmarks, `podman run oci:...`) + `source` (`actions/attest@badbb428`, `LEAN_TC/LICENSES`) + `normative` (`opencontainers/distribution-spec@97274622`) + `documentation`

#### 2.1 Minimal Dynamic Shared-Library Closure & Licensing Inventory

Running `readelf -d` and `ldd` across all 13 binaries/shared libraries in `rustc 1.102.0-nightly` (`rustc`, `cargo`, `librustc_driver-*.so` `157.44 MiB`, `libLLVM.so.23.1-rust-1.102.0-nightly` `197.99 MiB`, `rust-lld` `11.33 MiB`) and `Lean v4.35.0` (`lean`, `libleanshared.so` `220.41 MiB`, `libleanshared_{1,2}.so`, `libInit_shared.so`, `leanexport` `0.67 MiB`, `con-ron` `2.81 MiB`, `nanoda_bin` `1.28 MiB`) yields an exact **8-file system library closure totaling `3,728,856 B` (`3.56 MiB` raw, `1.65 MiB` `zstd -3`)**:

| Component / Shared Library | Uncompressed Size | Linkage / Presence | License (Primary Source) | Redistribution / Compliance Impact in Public GHCR Image |
| :--- | ---: | :--- | :--- | :--- |
| `ld-linux-x86-64.so.2`, `libc.so.6`, `libm.so.6`, `libdl.so.2`, `libpthread.so.0`, `librt.so.1` (`libc6`) | `3.27 MiB` (6 files) | Dynamic (`DT_NEEDED`) | **LGPL-2.1-or-later** (`glibc`) | Dynamic linking satisfies relinkability; image distribution still requires copyright notice + Corresponding Source offer (e.g., pinned distro source archive/tarball). |
| `libgcc_s.so.1` (`libgcc-s1`) | `0.17 MiB` (1 file) | Dynamic (`DT_NEEDED` by Rust/LLVM/checkers) | **GPL-3.0-or-later WITH GCC-exception-3.1** | Exception covers binaries linked against it; redistributing `libgcc_s.so.1` itself still requires GCC source offer. |
| `libz.so.1` (`zlib1g`) | `0.12 MiB` (1 file) | Dynamic (`DT_NEEDED` by `libLLVM` & `rust-lld` only) | **Zlib** (permissive) | Notice only; not needed by Lean/checkers. |
| **`libgmp`** (embedded inside `libleanshared.so`) | *(inside `220.41 MiB` `.so`)* | **Statically linked into `libleanshared.so`** (`513` `__gmp*` dynamic symbols via `nm -D`) | **LGPL-3.0-or-later** (`LEAN_TC/LICENSES:L1200`; upstream dual LGPL-3.0+/GPL-2.0+) | **Key Mode-A vs. Mode-A+B split:** Mode-A+B images shipping `libleanshared.so` inherit LGPL-3.0 obligations for statically linked GMP (notice + Corresponding Source + relinkability). Mode-A-only images exclude `libgmp` completely. |
| `bwrap` (`containers/bubblewrap`) | *(optional)* | Excluded if using in-process `seccomp`+Landlock | **LGPL-2.0-or-later / LGPL-2.1-or-later** (`/usr/share/doc/bubblewrap/copyright`) | Avoided entirely when container outer gate uses direct `seccomp` + Landlock + PID-1 isolation. |
| GNU `coreutils` / `bash` / `dash` | *(optional)* | Excluded in scratch + static-musl entrypoint image | **GPL-3.0-or-later** (`coreutils`, `bash`) | Eliminating a shell/coreutils base image eliminates all GPL-3.0 userland obligations and shrinks attack surface. |
| Static `musl 1.2.5` outer gate, `rustc`/`cargo`/`rust-std`, `LLVM`, `lean4`/`Init`/`lean4export`/`nanoda_bin`, `CaDiCaL` | — | Permissive core | `musl` **MIT**; Rust **Apache-2.0 OR MIT**; LLVM **Apache-2.0 WITH LLVM-exception**; Lean/`lean4export`/`nanoda_lib` **Apache-2.0**; `CaDiCaL` **MIT** | Permissive (attribution/notice retention only). |

#### 2.2 Minimal `Init`-Only Lean `v4.35.0` Closure (Empirical Requirement for `.olean.server`)

Breaking down `Lean v4.35.0`'s `2,992.57 MiB` full toolchain (`lib/lean/Init` `386.82 MiB`, `Lean/` `1,278.66 MiB`, `Lake/` `110.74 MiB`) and empirically testing `Init` subsets against `lean -o` (`omega` and `native_decide`) and `leanexport`:

| `Init/` File Subset | Uncompressed `Init` Size | `lean -o` (`omega`) | `lean -o` (`native_decide`) | `leanexport` (`Simple`) | Observed Error / Notes |
| :--- | ---: | :---: | :---: | :---: | :--- |
| `.olean` only | `91.84 MiB` | `rc=1` | `rc=1` | `rc=1` | `failed to open file '.../Init.olean.server': No such file or directory` |
| `.olean` + `.olean.private` | `338.22 MiB` | `rc=1` | `rc=1` | `rc=1` | Same `Init.olean.server` error (Lean `v4.35.0` module system loads `.olean.server` unconditionally even in batch CLI) |
| **`.olean` + `.olean.private` + `.olean.server`** | **`349.32 MiB`** | **`rc=0`** | **`rc=0`** | **`rc=0`** (`345.7 MB`) | **Minimal working `Init` closure!** Safely drops `.ilean` (`19.81 MiB`), `.ir`/`.ir.sig` (`17.70 MiB`), `Lean/` (`1,278.66 MiB`), and `Lake/` (`110.74 MiB`) |
| `.olean` + `.olean.private` + `.olean.server` + `.ir`/`.ir.sig` | `367.02 MiB` | `rc=0` | `rc=0` | `rc=0` (`345.7 MB`) | `.ir`/`.ir.sig` not required for `omega`/`native_decide`/`leanexport` |

#### 2.3 Measured Real-Sysroot OCI Layer Sizes (`rustc 1.102` + `Lean v4.35.0`)

Packing deterministic `ustar` layers directly from the installed `rustc 1.102.0-nightly` and `Lean v4.35.0` toolchains (`mtime=0`, `uid/gid=0`, sorted paths) and compressing with single-threaded `zstd -3 -T1`, `zstd -10 -T1`, and `gzip -6 -n`:

| OCI Layer / Image Profile | Files | Uncompressed Tar | `zstd -3 -T1` (Ratio / Time) | `zstd -10 -T1` (Ratio) | `gzip -6 -n` (Ratio / Time) |
| :--- | ---: | ---: | ---: | ---: | ---: |
| **Minimal 8-file `glibc`/`libgcc_s`/`zlib` layer** | `8` | `3.56 MiB` (`3,737,600 B`) | **`1.65 MiB`** (`2.16x`, `0.03 s`) | `1.55 MiB` (`2.31x`) | `1.71 MiB` (`2.08x`, `0.19 s`) |
| **(a1) Mode-A-only runtime** (static gate + `rustc` + `cargo` + `librustc_driver` + `libLLVM` + `rust-std` + `rust-lld` + `con-ron` + `MirBase.ndjson` + 8 sys libs) | `78` | **`557.98 MiB`** (`585,082,880 B`) | **`193.06 MiB`** (`2.89x`, `2.87 s`) | **`173.06 MiB`** (`3.22x`) | `202.11 MiB` (`2.76x`, `23.46 s`) |
| **(a2) Mode-A + full `rustc-dev` `.rlib`s** (`+244` compile-time `rustc_private` `.rlib`/`.rmeta` files) | `322` | `1,276.49 MiB` (`1,338,501,120 B`) | `432.83 MiB` (`2.95x`, `8.01 s`) | `389.00 MiB` (`3.28x`) | `457.59 MiB` (`2.79x`, `52.48 s`) |
| **Minimal `Init`-only Lean `v4.35.0` layer** (`lean` + `leanexport` + `libleanshared.so` + stubs + `Init` `.olean`/`.private`/`.server`) | `1,965` | **`571.88 MiB`** (`599,664,640 B`) | **`155.76 MiB`** (`3.67x`, `2.67 s`) | **`141.49 MiB`** (`4.04x`) | `166.79 MiB` (`3.43x`, `21.21 s`) |
| **(b1) Mode-A+B (`Init`-only Lean, minimal)** (`(a1)` + Lean `Init` `.olean`/`.private`/`.server`) | `2,043` | **`1,129.85 MiB`** (`1,184,737,280 B`) | **`348.88 MiB`** (`3.24x`, `5.68 s`) | **`314.58 MiB`** (`3.59x`) | `368.90 MiB` (`3.06x`, `44.03 s`) |
| **(b2) Mode-A+B (`Init`-only Lean, full `Init/`)** (`(b1)` + `.ilean` + `.ir`/`.ir.sig`) | `4,002` | `1,168.85 MiB` (`1,225,625,600 B`) | `355.72 MiB` (`3.29x`, `5.80 s`) | `320.48 MiB` (`3.65x`) | `376.44 MiB` (`3.10x`, `45.43 s`) |

Key takeaways:
1. Pre-compiling the `rustc_private` MIR extractor outside the runtime image avoids bundling `718.51 MiB` raw (`239.77 MiB` `zstd -3`) of `rustc-dev` `.rlib`s — cutting the Mode-A image by **`55.4%`** (`432.83 MiB -> 193.06 MiB` `zstd -3`).
2. `zstd -3 -T1` is **`8.0x–8.2x` faster** to build (`2.87 s` vs. `23.46 s`) and **`4.5%–6.6%` smaller** than `gzip -6`, while preserving strict cross-host determinism via `-T1` (single-threaded framing avoids core-count-dependent chunk boundaries).

#### 2.4 Bit-for-Bit Deterministic Multi-Arch OCI Image Layout + Image Index Construction

Running `support/deterministic_oci_builder.py --self-test` across two distinct temporary build directories with deliberately skewed file mtimes (`1700012345` vs. `1700024690`) and distinct timestamps produced **bit-for-bit identical digests** at every layer of the OCI Merkle tree:

| Codec | Uncompressed `amd64` `diff_id` | Compressed `amd64` Layer Digest | `amd64` Manifest Digest | `arm64` Manifest Digest | Multi-Arch OCI Image Index Digest | Run 1 == Run 2 |
| :--- | :--- | :--- | :--- | :--- | :--- | :---: |
| **`zstd -3 -T1`** (`layer.v1.tar+zstd`) | `sha256:542880ec...` | `sha256:0bcb007a...` | `sha256:54735969...` | `sha256:1daac807...` | **`sha256:753418ad691e8363...`** | **`true`** |
| **`gzip -6` (`mtime=0`)** (`layer.v1.tar+gzip`) | `sha256:542880ec...` | `sha256:20f8382d...` | `sha256:ab4b899e...` | `sha256:4c4a73dc...` | **`sha256:c8e3c91eac95e2b5...`** | **`true`** |

Runtime validation: packing a static ELF binary into a `zstd -3 -T1` OCI Image Layout via `deterministic_oci_builder.py` and executing `podman run --rm --network=none oci:<layout>` succeeded cleanly (`rc = 0`, stdout `OCI_DETERMINISTIC_RUN_OK`).

#### 2.5 GHCR Deletion Rules & Sigstore v0.3 OCI Referrers API v1.1 Semantics

- **GHCR deletion & tag mutability (GitHub Packages documentation):**
  - **Private packages/versions:** Repository/org admins can delete any version or package regardless of download count.
  - **Public packages/versions:** Admins **can delete** versions with **`<= 5,000` downloads**; once a public package version exceeds **`5,000` downloads**, self-service deletion is blocked (requires GitHub Support).
  - **Tag mutability:** GHCR tags (`:latest`, `:v1`) are mutable and overwritable by any actor with `packages:write`; only content-addressed `@sha256:<digest>` pulls are cryptographically immutable while retained.
- **Sigstore v0.3 attachment to Multi-Arch OCI Image Index vs. Per-Arch Manifests (`actions/attest@badbb428b005`, `src/main.ts:277-291`, `src/attest.ts:45-68`, `opencontainers/distribution-spec@97274622`):**
  - When `push-to-registry: true` is passed to `actions/attest` / `actions/attest-build-provenance`, `validateRegistrySubjects` enforces **`subjects.length === 1`** with a `sha256` digest.
  - `createAttestation` calls `@sigstore/oci`'s `attachArtifactToImage`, uploading the JSON Sigstore bundle (`mediaType: attestation.bundle.mediaType`, i.e., `application/vnd.dev.sigstore.bundle.v0.3+json`, with annotations `dev.sigstore.bundle.content = "dsse-envelope"` and `dev.sigstore.bundle.predicateType = predicate.type`) as an OCI 1.1 referrer manifest whose `subject` descriptor points to `imageDigest` (`/v2/<name>/referrers/<digest>`, with OCI 1.1 tag-schema fallback `sha256-<hex>` when a registry lacks native referrers).
  - **Critical multi-arch verification trap:** Because OCI Referrers queries are keyed strictly by the exact queried manifest digest, attaching a Sigstore attestation solely to the **top-level OCI Image Index digest** means `gh attestation verify` / `cosign verify-attestation` succeeds against `ghcr.io/<repo>@sha256:<index_digest>`, **but returns zero referrers if a verifier queries a per-arch child manifest digest** (`@sha256:<amd64_digest>`). Verifiers must either pin and verify the Image Index digest directly (resolving the platform manifest from the verified Index JSON) or publish separate attestations per platform manifest digest alongside the Index.

---

### 3. `x86_64`/`aarch64` Static-PIE `musl` Reproducibility, `.NET` `actions/runner` C# Command/Channel Audit, and POSIX Exit Traps

Basis: `source` (`rust-lang/rust@739adecd4`, `musl@0784374d`, `actions/runner@75697f7d`, `dotnet/runtime@9cb3b725`) + `execution` (`support/posix_exit_and_repro_probe.py`) + `derived`

#### 3.1 `x86_64-unknown-linux-musl` vs. `aarch64-unknown-linux-musl` Specs & Static-PIE Reproducibility

Inspecting `compiler/rustc_target/src/spec/{base/linux_musl.rs,crt_objects.rs,targets/x86_64_unknown_linux_musl.rs,targets/aarch64_unknown_linux_musl.rs}` at `rust-lang/rust@739adecd444342128b4ef32cbbd8352856cb1651` and `musl 1.2.5` (`ifduyue/musl@0784374d561435f7c787a555aeab8ede699ed298`):

| Property | `x86_64-unknown-linux-musl` | `aarch64-unknown-linux-musl` | Source Reference |
| :--- | :--- | :--- | :--- |
| **Static-PIE & CRT defaults** | `crt_static_default = true`, `static_position_independent_executables = true`, `link_self_contained = InferredForMusl`, `pre_musl_self_contained(StaticPicExe) = [rcrt1.o, crti.o, crtbeginS.o]`, `post = [crtendS.o, crtn.o]` | Identical (`rcrt1.c` includes `ldso/dlstart.c` for self-relocation; zero `PT_INTERP`) | `base/linux_musl.rs:3-11`, `crt_objects.rs:70,81`, `crt/rcrt1.c:1-14` |
| **Stack probes & default pthread stack** | `StackProbeType::Inline`; `musl` `DEFAULT_STACK_SIZE = 131072` (`128 KiB`), `DEFAULT_GUARD_SIZE = 8192` (`8 KiB`) | Identical `StackProbeType::Inline` and `128 KiB` stack (note: on `64 KiB`-page ARM64 hosts, kernel/musl rounds guard pages to `64 KiB`) | `x86_64_*.rs:10`, `aarch64_*.rs:9`, `src/internal/pthread_impl.h:197-198` |
| **TLS ABI & Init/Fini sections** | ELF TLS **Variant II** (`TLS_ABOVE_TP` unset; static TLS at negative offsets below `%fs:0`), `R_X86_64_TLSDESC` | ELF TLS **Variant I** (`TLS_ABOVE_TP` defined; `TP_ADJ(p) = p + sizeof(pthread) + TP_OFFSET`), `R_AARCH64_TLSDESC`, **`NO_LEGACY_INITFINI`** (`.init_array`/`.fini_array` only) | `arch/x86_64/reloc.h:1-20`, `arch/aarch64/reloc.h:9-24`, `pthread_impl.h:117-121` |
| **CPU features, atomics, frame pointer** | `cpu = "x86-64"`, `max_atomic_width = Some(64)`, `plt_by_default = false`, GNU cc `-m64`, default omit-FP | **`features = "+v8a,+outline-atomics"`**, **`max_atomic_width = Some(128)`**, **`frame_pointer = FramePointer::NonLeaf`** (required by AAPCS64 unwinding), `mcount = "\u{1}_mcount"` | `x86_64_*.rs:6-10`, `aarch64_*.rs:6-35` |

**Empirical static-PIE reproducibility across two distinct build directories (`rustc 1.102.0-nightly`, `+crt-static`, `relocation-model=pie`, `support/posix_exit_and_repro_probe.py`):**
- Naive build (no `--remap-path-prefix`): **`identical = false`** (`file!()` and debug/path strings embed the build directory).
- `--remap-path-prefix <dir>=/src --remap-path-prefix $HOME=/home -C codegen-units=1 -C lto=false -C symbol-mangling-version=v0`: **`identical = true`** (`5,473,264 B`, `ET_DYN`, zero `PT_INTERP`, SHA-256 `4072eaf28e785763...`).
- Same plus `-C link-arg=-Wl,--build-id=none`: **`identical = true`** (`5,473,184 B`, `ET_DYN`, zero `PT_INTERP`, SHA-256 `fc2b41144f3b4b63...`). On `musl` targets, add `-C link-self-contained=yes -C linker=<sysroot>/.../rust-lld -C linker-flavor=ld.lld` so zero host `cc`/CRT paths enter the link.

#### 3.2 Complete `.NET` `actions/runner@75697f7d` Command, Line-Splitting, Whitespace, and File/Token Channel Audit

Inspecting `src/Runner.Common/ActionCommand.cs`, `src/Runner.Worker/ActionCommandManager.cs`, `src/Runner.Worker/FileCommandManager.cs`, `src/Runner.Worker/Handlers/{OutputManager.cs,ScriptHandler.cs,NodeScriptActionHandler.cs,ContainerActionHandler.cs}`, `src/Runner.Sdk/ProcessInvoker.cs`, and `dotnet/runtime@9cb3b725` (`StreamReader.cs`, `Char.cs`):

1. **Both `stdout` AND `stderr` execute workflow commands and issue matchers:** `ScriptHandler.cs:332-336` and `NodeScriptActionHandler.cs:157-161` instantiate `new OutputManager(ExecutionContext, ActionCommandManager)` for **both** `StepHost.OutputDataReceived` and `StepHost.ErrorDataReceived`. `OutputManager.OnDataReceived` (`OutputManager.cs:77-91`) dispatches every non-empty line containing `##[` or `::` to `ActionCommandManager.TryProcessCommand`, and then runs every non-command line through registered `IssueMatcher` regexes (`L62`) plus strips `##[start-action`/`##[end-action` markers (`L94-99`).
2. **Exact `.NET` line-terminator splitting vs. `String.TrimStart()` Unicode whitespace:**
   - `ProcessInvoker.cs:507-513` reads child pipes via `StreamReader.ReadLine()`. In `dotnet/runtime@9cb3b725` (`StreamReader.cs:815,833-841`), `ReadLine()` executes `charBufferSpan.IndexOfAny('\r', '\n')` and consumes a trailing `'\n'` after `'\r'`. Thus **only `'\r'` (`0x0D`), `'\n'` (`0x0A`), and `"\r\n"` split lines** — Unicode `U+0085` (NEL), `U+2028` (LS), and `U+2029` (PS) do **not** split lines in `StreamReader.ReadLine()`. However, a bare `'\r'` inside a single `\n`-delimited child line **does** forge a brand-new runner command line (e.g., `"ok\r::add-mask::TAINTED"`).
   - `ActionCommand.TryParseV2` (`ActionCommand.cs:62-66`) calls `message = message.TrimStart();` before `message.StartsWith("::")`. In .NET (`Char.cs:371-379`), `String.TrimStart()` removes every character satisfying `Char.IsWhiteSpace(char)` — **all 25 Unicode `White_Space` code points** (Latin-1 `U+0009..U+000D`, `U+0020`, `U+0085`, `U+00A0`, plus Unicode `Zs`/`Zl`/`Zp` separators `U+1680`, `U+2000..U+200A`, `U+2028`, `U+2029`, `U+202F`, `U+205F`, `U+3000`). A sanitizer checking only ASCII leading whitespace misses `"\u00a0::add-mask::TAINTED"` or `"\u2028::error::..."`.
   - Legacy V1 `ActionCommand.TryParse` (`ActionCommand.cs:132-136`) uses **`message.IndexOf("##[")`** — **unanchored** anywhere on a line — so `[child] ##[add-mask]TAINTED` still executes unless `#` or `[` is escaped.
3. **Complete inventory of all `16` workflow commands registered in `ActionCommandManager.cs`:**
   - **`stop-commands`** (`L23,86-119`): Pauses command parsing until `::<token>::` (also registers `<token>` in `SecretMasker.AddValue`!).
   - **`add-mask`** (`L420-450`, `OmitEcho = true`): Registers `command.Data` (and `\r`/`\n`-split trimmed lines) in job-wide singleton `HostContext.SecretMasker`.
   - **`set-env`** (`L234-296`) & **`add-path`** (`L453-493`): Disabled by default unless `ACTIONS_ALLOW_UNSECURE_COMMANDS=true` (`Constants.Variables.Actions.AllowUnsupportedCommands`).
   - **`set-output`** (`L308-354`), **`save-state`** (`L361-413`), **`add-matcher`** (`L495-540`), **`remove-matcher`** (`L542-603`): Active (`OmitEcho = false`); `add-matcher` loads a JSON matcher file from disk!
   - **`debug`** (`L610-621`), **`warning`** (`L623-628`), **`error`** (`L630-635`), **`notice`** (`L637-642`, gated by `EnhancedAnnotationsEnabled`): Active (`OmitEcho = true`).
   - **`group`** (`L785-788`), **`endgroup`** (`L790-793`), **`echo`** (`L809-830`, toggles `EchoOnActionCommand`): Active (`OmitEcho = false`).
   - **`internal-set-repo-path`** (`L42,49-59,204-226`): Internal plugin-only command (enabled only during checkout plugin hooks).
4. **File commands (`FileCommandManager.cs`) and runtime token exposure (`ScriptHandler.cs`, `NodeScriptActionHandler.cs`, `ContainerActionHandler.cs`):**
   - `FileCommandManager.InitializeFiles` creates five per-step files in `_temp/_runner_file_commands/` (container: `/github/file_commands/`): `add_path_<guid>` (`$GITHUB_PATH`), `set_env_<guid>` (`$GITHUB_ENV`), `step_summary_<guid>` (`$GITHUB_STEP_SUMMARY`), `save_state_<guid>` (`$GITHUB_STATE`), and `set_output_<guid>` (`$GITHUB_OUTPUT`). `FileCommandManager.ProcessFiles()` reads them unconditionally after the step exits.
   - `ACTIONS_RUNTIME_TOKEN` and `ACTIONS_RUNTIME_URL` are injected into JavaScript actions (`NodeScriptActionHandler`) and Docker container actions (`ContainerActionHandler.cs:222-223`), **not** into `run:` steps (`ScriptHandler.cs`). **However**, whenever `id-token: write` is active on the job, `ScriptHandler.cs:315-319` injects `ACTIONS_ID_TOKEN_REQUEST_TOKEN` set to the **exact same `systemConnection.Authorization.Parameters[EndpointAuthorizationParameters.AccessToken]`**!
   - **Closure requirement:** `env_clear()` alone does **not** close file-command channels if an untrusted child can still browse and write to `$RUNNER_TEMP/_runner_file_commands/` (or `/github/file_commands/`) on disk, nor does it close stdout/stderr workflow commands. Closing **100%** of runner command, file, and token channels requires **all three**: (1) `env_clear()` with a strict allowlist (never passing `GITHUB_*`, `ACTIONS_*`, `RUNNER_*`, `LD_*`), (2) filesystem + FD isolation (`Landlock` or `bwrap` mount namespace excluding `_runner_file_commands`, plus `close_range(3, u32::MAX, CLOSE_RANGE_CLOEXEC)`), and (3) piping and byte-sanitizing **both `stdout` and `stderr`** (escaping all bytes outside printable ASCII `0x20..=0x7E` — neutralizing `\r`, ANSI escapes, and all Unicode `White_Space` — plus escaping `#` and `\` and prefixing every line so neither `::` nor `##[` nor active `IssueMatcher` patterns can trigger).

#### 3.3 POSIX Exit-Code Truncation (`exit(256) == 0`), `SIGPIPE`, and Signal `code() == None` Fail-Open Traps

Empirically verified via `support/posix_exit_and_repro_probe.py` (`rustc 1.102.0-nightly`, Linux `7.1.6`):

| Child Termination Mode | `status.success()` | `status.code()` | `status.signal()` | Raw `waitpid` Status | Fail-Open Trap & Required Defense |
| :--- | :---: | :---: | :---: | :---: | :--- |
| `std::process::exit(256)` | **`true`** | **`Some(0)`** | `None` | `0x0` | POSIX `waitpid` keeps only `status & 0xff`; passing raw error counts (e.g., `256` failed checks) to `exit(n)` returns success! Always clamp non-zero failures to a fixed code (`1` or `2`). |
| `std::process::exit(257)` | `false` | `Some(1)` | `None` | `0x100` | Modulo-256 wrap (`257 & 0xff == 1`). |
| `std::process::abort()` | `false` | **`None`** | `Some(6)` | `0x86` | `if status.code().unwrap_or(0) != 0` treats signal kills (OOM `SIGKILL`, `SIGABRT`, `SIGSEGV`) as `0` (success)! Always check `status.success()` (i.e. `code() == Some(0)`). |
| `kill(getpid(), SIGKILL)` | `false` | **`None`** | `Some(9)` | `0x9` | Same `code() == None` trap on OOM-killer / timeout `SIGKILL`. |
| Child closes stdin pipe early | — | — | `SIGPIPE (13)` | — | Default `SIGPIPE` terminates the outer gate before emitting receipts; install `signal(SIGPIPE, SIG_IGN)` at gate startup. |

## Boundaries

- **Live `musl` target binary execution on `rustc 1.102.0-nightly` (`not examined` dynamically):** The local `rustc 1.102.0-nightly` sysroot did not have `x86_64-unknown-linux-musl` or `aarch64-unknown-linux-musl` `rust-std` targets installed. Static-PIE cross-directory byte-identity (`support/posix_exit_and_repro_probe.py`) was measured live on `rustc 1.102.0-nightly` using `x86_64-unknown-linux-gnu` with `-C target-feature=+crt-static -C relocation-model=pie` (zero `PT_INTERP`), while `x86_64`/`aarch64` musl CRT, TLS, and target-spec flags were verified directly from `rust-lang/rust@739adecd4` and `musl 1.2.5@0784374d` source. Cross-arch `aarch64` host execution was not run live.
- **Live GHCR push & GitHub-hosted runner execution (`not examined` dynamically):** GHCR `< 5,000` vs. `> 5,000` deletion limits, `actions/attest` OCI Referrers v1.1 attachment, and GitHub-hosted `ubuntu-24.04`/`ubuntu-26.04` runner behavior were established from immutable upstream source (`actions/runner-images@1937559d`, `actions/runner@75697f7d`, `actions/attest@badbb428`) and official GitHub documentation rather than live GHCR pushes or hosted workflow runs.
- **Non-`x86_64` `seccomp-bpf` syscall tables (`known not to apply` verbatim):** `support/seccomp_setsid_launcher.c` and `support/pid1_signal_probe.c` check `AUDIT_ARCH_X86_64` and `x86_64` syscall numbers (`setsid=112`, `setpgid=109`, `kill=62`, `tkill=200`, `tgkill=234`, `pidfd_send_signal=424`). On `aarch64` (`AUDIT_ARCH_AARCH64 = 0xc00000b7`), swap to `asm-generic` numbers (`setsid=157`, `setpgid=154`, `kill=129`, `tkill=130`, `tgkill=131`, `pidfd_send_signal=424`).

## Evidence

All live experiments and primary-source audits were executed on `2026-12-11` on Linux `7.1.6` (`x86_64`, Landlock ABI v9, `podman 5.8.6` / `crun`, `bubblewrap 0.12.0`, `rustc`/`cargo 1.102.0-nightly`, `Lean v4.35.0`):

- **Preserved runnable artifacts in `support/`:**
  - [`support/seccomp_setsid_launcher.c`](support/seccomp_setsid_launcher.c): static C `seccomp-bpf` launcher (`gcc -O2 -static`). Verified `block_setsid=0 -> orphan_mutated=true` vs. `block_setsid=1 -> orphan_mutated=false` on host and rootless `podman`, and verified `rc = 0` across all 6 unmodified toolchains (`rustc 1.102`, `cargo 1.102`, `lean v4.35.0`, `leanexport 3.1.0`, `con-ron --verified --jobs={1,4}`, `nanoda_bin 0.4.19`) under both `--block-setsid` and `--block-setsid --block-signals`.
  - [`support/pid1_signal_probe.c`](support/pid1_signal_probe.c): static C PID-1 `SIGNAL_UNKILLABLE` and `PR_SET_DUMPABLE(0)` probe. Verified Cases A–E on host `unshare(CLONE_NEWUSER|CLONE_NEWPID)` and Cases A–D as container PID 1 inside rootless `podman`.
  - [`support/deterministic_oci_builder.py`](support/deterministic_oci_builder.py): pure-Python deterministic OCI Image Layout + multi-arch Image Index builder. Verified `bit_identical = true` across distinct build directories/mtimes for `zstd -3 -T1` (`index_digest: sha256:753418ad...`) and `gzip -6` (`sha256:c8e3c91e...`), plus live execution via `podman run --rm --network=none oci:<layout>` (`rc = 0`).
  - [`support/posix_exit_and_repro_probe.py`](support/posix_exit_and_repro_probe.py): verified static-PIE cross-directory byte identity (`identical = false` naive vs. `identical = true` with `--remap-path-prefix` + `-C codegen-units=1 -C lto=false -C symbol-mangling-version=v0`), POSIX `exit(256) -> Some(0)`, `abort -> code=None, signal=Some(6)`, and `abort` under `SYS_tgkill -> EPERM` (`signal = 11`).
- **Real-sysroot ELF & sizing measurements:** `readelf -d`, `ldd`, `nm -D`, and `zstd`/`gzip` tar packing against `rustc 1.102.0-nightly` (`739adecd444342128b4ef32cbbd8352856cb1651`) and `Lean v4.35.0` (`eb6cafb7290e8bd5f2937522d8d804f58f02bafc`, `LICENSES:L1200` for GMP LGPL-3.0).
- **Pinned upstream sources:**
  - `actions/runner-images@1937559d16e74ef8152d9c781d2ebafd2501d8b5`: `images/ubuntu/Ubuntu{2404,2404-Arm64,2604,2604-Arm64}-Readme.md`, `scripts/build/{configure-environment.sh,configure-limits.sh,install-container-tools.sh}`.
  - `actions/runner@75697f7df6b1104a47f8109b276e38f700fd921f`: `src/Runner.Common/ActionCommand.cs:51-189`, `src/Runner.Worker/ActionCommandManager.cs:21-830`, `src/Runner.Worker/FileCommandManager.cs:14-355`, `src/Runner.Worker/Handlers/{OutputManager.cs:62-99,ScriptHandler.cs:291-349,NodeScriptActionHandler.cs:157-161,ContainerActionHandler.cs:209-240}`, `src/Runner.Sdk/ProcessInvoker.cs:507-515`.
  - `dotnet/runtime@9cb3b725e3ad2b57ddc9fb2dd48d2d170563a8f5` (`v8.0.11`): `src/libraries/System.Private.CoreLib/src/System/IO/StreamReader.cs:795-842`, `src/libraries/System.Private.CoreLib/src/System/Char.cs:360-380`.
  - `rust-lang/rust@739adecd444342128b4ef32cbbd8352856cb1651`: `compiler/rustc_target/src/spec/{base/linux_musl.rs,crt_objects.rs:67-85,targets/x86_64_unknown_linux_musl.rs,targets/aarch64_unknown_linux_musl.rs}`.
  - `ifduyue/musl@0784374d561435f7c787a555aeab8ede699ed298` (`1.2.5`): `crt/rcrt1.c`, `arch/{x86_64,aarch64}/reloc.h`, `src/internal/pthread_impl.h:117-121,197-198`.
  - `actions/attest@badbb428b0055a04f53d6ce00bda98cf1c04e56e`: `src/main.ts:277-291`, `src/attest.ts:45-68`; `actions/attest-build-provenance@9d57eef8c06cd9d6b433effeeb7a6a77b3ff94ad`; `opencontainers/distribution-spec@97274622c11112caa21efb8c52acca3c6b8fa7f1`.

## Revalidation

1. **Re-verify `setsid`/`setpgid` orphan closure, toolchain survival, and PID-1 `SIGNAL_UNKILLABLE` semantics:**
   ```bash
   gcc -O2 -static support/seccomp_setsid_launcher.c -o /tmp/setsid_launcher
   gcc -O2 -static support/pid1_signal_probe.c -o /tmp/pid1_probe
   /tmp/setsid_launcher --test-orphan /tmp/m1                  # expect orphan_mutated=true
   /tmp/setsid_launcher --block-setsid --test-orphan /tmp/m2   # expect orphan_mutated=false
   /tmp/pid1_probe                                             # verify Cases A-E
   podman run --rm --network=none -v /tmp/pid1_probe:/tmp/p:ro ubuntu:latest /tmp/p --direct-pid1
   ```
   Wrap each updated `rustc`, `cargo`, `lean`, `leanexport`, `con-ron`, and `nanoda_bin` invocation with `/tmp/setsid_launcher --block-setsid --block-signals -- <cmd>` and confirm `rc = 0`.
2. **Re-verify deterministic multi-arch OCI Index construction:**
   ```bash
   python3 support/deterministic_oci_builder.py --self-test
   ```
   Confirm `"bit_identical": true` for both `zstd-3` and `gzip-6`.
3. **Re-verify static-PIE determinism and POSIX exit/signal traps:**
   ```bash
   python3 support/posix_exit_and_repro_probe.py --rustc "$(which rustc)" --launcher /tmp/setsid_launcher
   ```
   (Add `--target x86_64-unknown-linux-musl` when the musl target is installed.)
4. **Check upstream drift:** Diff `actions/runner` (`ActionCommand.cs`, `ActionCommandManager.cs`, `OutputManager.cs`, `ScriptHandler.cs`), `actions/runner-images` (`Ubuntu*-Readme.md`), `actions/attest` (`src/attest.ts`), and `rust-lang/rust` (`compiler/rustc_target/src/spec/targets/*_unknown_linux_musl.rs`) against the revisions pinned in `REPORT.json`.
