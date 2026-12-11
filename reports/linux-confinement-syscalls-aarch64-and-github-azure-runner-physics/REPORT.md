# Linux Confinement Syscall Audit, Landlock ABI v9 Pathname `AF_UNIX`, `aarch64` `seccomp-bpf` Parity, and GitHub Azure `7.0` Runner Physics

## Summary

- **Pathname `AF_UNIX` `connect()` / `sendmsg()` escapes Landlock ABI v1–v8 (including GitHub's `7.0.0-1020-azure` ABI v8 runners) and closes only at Landlock ABI v9 (`LANDLOCK_ACCESS_FS_RESOLVE_UNIX = 1ULL << 16`, Linux `7.1+`) or via `seccomp-bpf` `--socketpair-only`:**
  - Live probing on Linux `7.1.6` (`Landlock ABI v9`, `support/probe_landlock_unix.c`) confirms that under Landlock ABI v6–v8 (`handled_access_fs = 0xFFFF`, `handled_access_net = 0x3`, `scoped = SCOPE_ABSTRACT_UNIX_SOCKET | SCOPE_SIGNAL`), abstract Unix sockets return `EPERM (1)` **but pathname `AF_UNIX` `SOCK_STREAM` `connect()` and `SOCK_DGRAM` `sendmsg()` to an outside-sandbox Unix socket still succeed (`OK`)**.
  - Enabling Landlock ABI v9's **`LANDLOCK_ACCESS_FS_RESOLVE_UNIX` (`0x10000`, bit 16)** denies outside-domain pathname `connect()` and `sendmsg()` with **`EACCES (13)`** while leaving inside-domain Unix sockets connectable (`OK`) and supporting **single-socket-inode allowlisting** via `LANDLOCK_RULE_PATH_BENEATH` on an `O_PATH` FD to the socket file.
  - Because GitHub-hosted `ubuntu-24.04` / `ubuntu-24.04-arm` / `ubuntu-26.04` / `ubuntu-26.04-arm` runners ship **`7.0.0-1020-azure` (Landlock ABI v8, not v9)**, closing pathname `AF_UNIX` on current hosted runners still requires `seccomp-bpf` `--socketpair-only` (`SYS_socket -> EPERM`, `SYS_socketpair(AF_UNIX) -> ALLOW`).
- **`cargo 1.102.0-nightly` does *not* strip non-stdio FDs: any `O_CLOEXEC`-cleared recorder FD (or Landlock ABI v9 Unix socket grant) passed into `cargo` is inherited identically by `RUSTC_WRAPPER`, `build.rs`, and in-process proc-macros:**
  - Live execution (`support/probe_cargo_fd_and_ancestor_config.py`) proves that an `O_CLOEXEC`-cleared `SOCK_SEQPACKET` (or `pipe`) FD passed into `cargo check --offline` under `--socketpair-only` arrives live in `RUSTC_WRAPPER`, `build.rs`, and proc-macros (`wrapper=True build_rs=True procmacro=True`, all writing `fd=5`). Closing `RECORDER_FD` inside `RUSTC_WRAPPER` before `exec`ing `rustc` isolates proc-macros, **but `build.rs` is spawned directly by `cargo` and still inherits any Cargo-level FD or Landlock `RESOLVE_UNIX` rule**. Isolating a recorder channel from `build.rs` requires separating untrusted `build.rs` execution from trusted recording/replay (e.g., treating Phase-1 Cargo recording as untrusted and executing Phase-2 direct `rustc` replay without Cargo/`build.rs`, or running `build.rs` under a separate `SYS_connect -> EPERM` + `close_range` sandbox).
- **Exhaustive pre-ABI-6 and ABI-6+ same-UID interference audit (`support/probe_linux_confinement_syscalls.c`, Linux `7.1.6`) exposes four high-impact gaps that Landlock and `PR_SET_DUMPABLE(0)` alone do *not* close:**
  1. **`prlimit64(ppid, RLIMIT_NOFILE, {64, 64}, NULL)` succeeds (`OK(0)`) even under `PR_SET_DUMPABLE(0)`, `yama.ptrace_scope = 1`, AND Landlock ABI v6–v9 `LANDLOCK_SCOPE_SIGNAL`**, shrinking the target gate's `RLIMIT_NOFILE` from `131072` to `64`. Closing it requires `seccomp-bpf` filtering `SYS_prlimit64` (`arg0 != 0`, and optionally `arg2 != NULL`).
  2. **Pre-ABI-6 `SIGIO` parent-gate kill via shared FD:** Without `LANDLOCK_SCOPE_SIGNAL`, `fcntl(F_SETOWN / F_SETOWN_EX / F_SETSIG / F_SETFL|O_ASYNC)` and `ioctl(FIOSETOWN / SIOCSPGRP / FIOASYNC)` on any shared pipe or socket FD deliver `SIGIO` (default fatal) and `SIGUSR2` to the target (`u2=1 sigio=2`). On ABI v6+, Landlock's `hook_file_send_sigiotask` silently drops cross-domain `SIGIO` (`u2=0 sigio=0`), while `seccomp-bpf` closes both pre-ABI-6 and ABI-6+ directly with `EPERM (1)`.
  3. **`io_uring` live `seccomp-bpf` bypass & shared open-file-description (OFD) erasure:** Leaving `io_uring_setup` unfiltered allows `IORING_OP_OPENAT` and `IORING_OP_SOCKET(AF_INET)` to succeed even when `openat`, `openat2`, and `socket` are denied (`EPERM`). Separately, an inherited regular-file stdout FD permits `lseek(1, 0, SEEK_SET)` + `write` + `ftruncate(1, ...)` to overwrite a parent's pre-committed `TAINTED` banner **even under a Landlock ruleset with zero path rules**; pipe isolation (`ESPIPE`/`EINVAL`) is mandatory.
  4. **Unprivileged `oom_score_adj = +1000` is reversible back to `oom_score_adj_min`, `PR_SET_CHILD_SUBREAPER` does not kill escaped `setsid()` grandchildren, and `x86_64` `int $0x80` bypasses `arch`-unchecked `seccomp-bpf`:** Because `fs/proc/base.c:__set_oom_adj` raises `oom_score_adj_min` only with `CAP_SYS_RESOURCE`, an unconfined child reverts `1000 -> 200` (its inherited floor; `0` on default CI runners) unless `/proc` is Landlock read-only (`EACCES`). `PR_SET_CHILD_SUBREAPER` reparents double-forked `setsid()` grandchildren (`gc_ppid == subreaper_pid`) without killing them (`mutated_without_hunt = 1`), unlike PID-namespace PID-1 exit (`grandchild_mutated = 0`). Omitting `seccomp_data.arch == AUDIT_ARCH_X86_64` allowed `int $0x80` (`i386` `SYS_getpid = 20`) to bypass an `x86_64` `SYS_getpid` denylist live on Linux `7.1.6`.
- **`aarch64` (`AUDIT_ARCH_AARCH64 = 0xC00000B7`) `seccomp-bpf` + Landlock parity:** Every confined syscall number diverges from `x86_64` for numbers `< 424` (matching `include/uapi/asm-generic/unistd.h` and `arch/arm64/tools/syscall_64.tbl`), 30+ legacy `x86_64` syscalls (`open`, `stat`, `fork`, `vfork`, `dup2`, `pipe`, `poll`, `unlink`, `rename`, `access`, `chmod`, `mkdir`, etc.) do not exist, raw syscalls pass `nr` in `x8` and args in `x0`–`x5` via `svc #0`, `glibc` falls back from `clone3 -> ENOSYS` identically while `musl 1.2.5` calls `clone` directly, and `openat` flag bits `O_DIRECTORY` (`1<<14`), `O_NOFOLLOW` (`1<<15`), `O_DIRECT` (`1<<16`), and `O_LARGEFILE` (`1<<17`) differ numerically from `x86_64`.
- **GitHub-hosted Ubuntu `24.04` / `26.04` Azure `7.0` runner physics, ancestor `.cargo/config.toml` `EACCES`, Moby `default.json`, and `GITHUB_STEP_SUMMARY` drop-all semantics:**
  - `actions/runner-images@c0ba054d`, `Swatinem/rust-cache@eedcf2fb`, `dtolnay/rust-toolchain@d915a31d`, and `taiki-e/install-action@6b1983e8` **do not** create `/home/runner/.cargo/config[.toml]` by default. However, **if any workflow step creates `/home/runner/.cargo/config.toml`** outside a Landlock allowlist, `cargo` aborts (`rc = 101`, `Permission denied (os error 13)`) even when `HOME` and `CARGO_HOME` are overridden, because `rust-lang/cargo@c07ac2c4` `walk_tree()` checks `possible_with_extension.exists()` (`statx`, unrestricted by Landlock) on every ancestor of `$PWD` (whereas legacy `.cargo/config` uses `same_file::Handle::from_path` -> `open()` -> `EACCES` and is silently skipped!).
  - Inside Docker `container:` jobs (`moby/moby@846d7a95` `default.json`), `landlock_*`, `openat2`, `ptrace`, `process_vm_{readv,writev}` (kernel `>= 4.8`), `prlimit64`, `pidfd_{open,send_signal}`, `setsid`/`setpgid`, `kill`/`tgkill`/`rt_sigqueueinfo`, `shmget`/`msgget`/`semget`/`mq_open`, `ioctl`, and `fcntl` are **allowed**; `io_uring_*`, `userfaultfd`, `unshare`, `clone(CLONE_NEW*)`, `pidfd_getfd`, `process_madvise`, `kcmp`, and `bpf` are **blocked (`EPERM`)**, and `clone3` returns `ENOSYS (38)`. All four Ubuntu images use a `75 GB` ext4 root disk with `/tmp` on root ext4 (`systemctl mask tmp.mount` on `26.04`, no `noexec`).
  - In `actions/runner@75697f7d`, `$GITHUB_STEP_SUMMARY` exceeding `1 MiB` (`1,048,576 B`) does **not** truncate head or tail — `CreateStepSummaryCommand.ProcessCommand` (`FileCommandManager.cs:247-253`) **aborts the entire upload (`return;`)**! `::stop-commands::<token>` resets per step (`Handler.cs:172` creates a fresh `ActionCommandManager`), **but** any `<token>` with length `> 6` (such as `"TAINTED"`) is permanently added to the job-wide `HostContext.SecretMasker` singleton (`ActionCommandManager.cs:116-119`), and `$GITHUB_ENV` blocks only `NODE_OPTIONS`, leaving `LD_PRELOAD`, `RUSTC_WRAPPER`, `CARGO_BUILD_RUSTC_WRAPPER`, and `BASH_ENV` open for intra-job step contamination.

## Applicability

This report extends — without duplicating — two companion corpus reports:
- [`linux-seccomp-landlock-network-closure-podman-and-outer-gate-hardening`](../linux-seccomp-landlock-network-closure-podman-and-outer-gate-hardening/REPORT.md) establishes the baseline 65-instruction `x86_64` `seccomp-bpf` + Landlock filter, `clone3 -> ENOSYS`, `socketpair(AF_UNIX)` compatibility for unmodified Cargo/Lean 4, startup latency, and baseline `::add-mask::` / `PR_SET_PDEATHSIG` / `oom_score_adj` findings.
- [`oci-seccomp-setsid-pid1-reproducible-images-musl-and-runner-commands`](../oci-seccomp-setsid-pid1-reproducible-images-musl-and-runner-commands/REPORT.md) establishes `setsid`/`setpgid -> EPERM` survival, container PID-1 `SIGNAL_UNKILLABLE` semantics, static-PIE `musl` target specs, and the 16-command `actions/runner` parser inventory.

Findings in this report apply to:
1. **Linux `x86_64` and `aarch64` unprivileged sandboxes** using Landlock (`ABI v1`–`v9`, Linux `5.13`–`7.1+`) and `seccomp-bpf`. Live kernel execution probes were run on **Linux `7.1.6` (`x86_64`, Landlock ABI v9, `errata = 0x7`, `dev.tty.legacy_tiocsti = 0`, `vm.unprivileged_userfaultfd = 0`, `kernel.yama.ptrace_scope = 1`)**; `aarch64` syscall numbers, `fcntl`/`ioctl` constants, and `glibc`/`musl` `clone3` behavior are verified directly from upstream Linux (`torvalds/linux@c283b6cb`), `glibc@04e750e7`, and `musl 1.2.5@0784374d` source.
2. **Cargo `1.102.0-nightly`** (`rust-lang/cargo@c07ac2c4d12237effc4b94f4543769b421790045`) for `RECORDER_FD` inheritance and ancestor `.cargo/config[.toml]` discovery under Landlock.
3. **GitHub-hosted Ubuntu runners (`ubuntu-24.04`, `ubuntu-24.04-arm`, `ubuntu-26.04`, `ubuntu-26.04-arm`) and `container:` jobs** audited at **`actions/runner-images@c0ba054dfb3d1a8c4d74e4b0e854bf8b92173b09`**, **`actions/runner@75697f7df6b1104a47f8109b276e38f700fd921f`**, **`moby/moby@846d7a951669cdda9ca6989e02a066ab91cbac87`**, **`Swatinem/rust-cache@eedcf2fb`**, **`dtolnay/rust-toolchain@d915a31d`**, and **`taiki-e/install-action@6b1983e8`**.

## Findings

### 1. Pathname `AF_UNIX` Across Landlock ABI v4–v9 vs. `--socketpair-only`, and Cargo FD Inheritance

Basis: `execution` (`support/probe_landlock_unix.c`, `support/probe_cargo_fd_and_ancestor_config.py` on Linux `7.1.6` and `cargo 1.102.0-nightly`) + `source` (`torvalds/linux@c283b6cb` `include/uapi/linux/landlock.h`, `security/landlock/syscalls.c`, `Documentation/userspace-api/landlock.rst`) + `derived`

#### 1.1 Linux Kernel Tag to Landlock ABI Mapping & Exact ABI v9 UAPI Constant

Direct inspection of `security/landlock/syscalls.c` (and `limits.h` on `v6.8`–`v6.12`) across upstream `torvalds/linux` release tags establishes the exact ABI progression:

| Linux Release Tag | Landlock ABI Version | Key Confinement Feature Added |
| :--- | :---: | :--- |
| `v6.8` (stock Ubuntu `24.04` GA) | **v4** | `LANDLOCK_ACCESS_NET_{BIND,CONNECT}_TCP` (`0x3`) |
| `v6.10` | **v5** | `LANDLOCK_ACCESS_FS_IOCTL_DEV` (`1ULL << 15`) |
| `v6.12` | **v6** | `LANDLOCK_SCOPE_ABSTRACT_UNIX_SOCKET` (`1ULL << 0`), `LANDLOCK_SCOPE_SIGNAL` (`1ULL << 1`) |
| `v6.15` – `v6.19` | **v7** | `LANDLOCK_RESTRICT_SELF_LOG_*` audit logging controls |
| **`v7.0`** (**GitHub `7.0.0-1020-azure`**) | **v8** | `LANDLOCK_RESTRICT_SELF_TSYNC` (`1U << 3`, multithreaded enforcement) — **still lacks pathname `AF_UNIX` restriction** |
| **`v7.1`** (`7.1.6` live probe host) | **v9** | **`LANDLOCK_ACCESS_FS_RESOLVE_UNIX = (1ULL << 16)` (`0x10000`)** — pathname `AF_UNIX` `connect(2)` & `sendmsg(2)` restriction |

Per `include/uapi/linux/landlock.h:253-273,358`, **`LANDLOCK_ACCESS_FS_RESOLVE_UNIX` (`1ULL << 16`)**:
- Restricts looking up pathname Unix domain sockets in both `connect(2)` and `sendmsg(2)` with an explicit recipient `sockaddr_un`.
- Applies **only** to connections targeting Unix server sockets created **outside** the newly created Landlock domain (mirroring `LANDLOCK_SCOPE_*` semantics); servers created inside the same domain remain connectable without granting `RESOLVE_UNIX`.
- Returns **`EACCES` (`13`)** on denial (unlike `LANDLOCK_SCOPE_ABSTRACT_UNIX_SOCKET`, which returns **`EPERM` (`1`)**).

#### 1.2 Live Pathname & Abstract `AF_UNIX` Matrix (`support/probe_landlock_unix.c`, Linux `7.1.6`)

Probing an outside-sandbox pathname `SOCK_STREAM` server, an outside-sandbox pathname `SOCK_DGRAM` server (`sendmsg` with explicit `sockaddr_un`), an outside-sandbox abstract `SOCK_STREAM` server, an inside-domain pathname `SOCK_STREAM` server, and `socketpair(AF_UNIX, SOCK_SEQPACKET|SOCK_CLOEXEC)`:

| Mode | Outside Pathname `connect()` | Outside Pathname `sendmsg()` | Outside Abstract `connect()` | Inside-Domain Pathname `connect()` | `socketpair(AF_UNIX, SOCK_SEQPACKET)` |
| :--- | :--- | :--- | :--- | :--- | :--- |
| `0: unconfined` | `OK` | `OK` | `OK` | `OK` | `OK` |
| `1: landlock_abi4_5` (`fs=0xFFFF`, `net=0x3`, `scoped=0`) | **`OK`** | **`OK`** | **`OK`** | `OK` | `OK` |
| `2: landlock_abi6_8` (`fs=0xFFFF`, `net=0x3`, `scoped=0x3`) | **`OK`** | **`OK`** | `ERR(1:EPERM)` | `OK` | `OK` |
| `3: landlock_abi9` (`fs=0x1FFFF`, no `RESOLVE_UNIX` rule) | **`ERR(13:EACCES)`** | **`ERR(13:EACCES)`** | `ERR(1:EPERM)` | **`OK`** | `OK` |
| `4: landlock_abi9` (`RESOLVE_UNIX` on server dir) | `OK` | `OK` | `ERR(1:EPERM)` | `OK` | `OK` |
| `5: landlock_abi9` (`RESOLVE_UNIX` on `srv_stream.sock` file only) | **`OK`** | **`ERR(13:EACCES)`** | `ERR(1:EPERM)` | `OK` | `OK` |
| `6: seccomp --socketpair-only` (`SYS_socket -> EPERM`) | **`SOCKET_ERR(1:EPERM)`** | **`SOCKET_ERR(1:EPERM)`** | **`SOCKET_ERR(1:EPERM)`** | `SOCKET_ERR(1:EPERM)` | **`OK`** |

Key architectural consequences:
1. **Landlock ABI v6–v8 (`7.0.0-1020-azure`) does NOT close outside-sandbox pathname Unix sockets** (e.g., `/run/docker.sock`, `/run/user/$UID/bus`, SSH agent sockets), even when those directories are completely absent from the Landlock path allowlist.
2. **Landlock ABI v9 (`7.1+`) supports exact single-socket-inode allowlisting** (Row 5: granting `LANDLOCK_ACCESS_FS_RESOLVE_UNIX` on an `O_PATH` FD to `srv_stream.sock` allows connecting to `srv_stream.sock` while denying sibling `srv_dgram.sock` in the exact same directory with `EACCES`).
3. **`seccomp --socketpair-only`** closes pathname and abstract Unix sockets across **all** kernel versions (`>= 5.13`, including `6.8` ABI v4 and `7.0` ABI v8) at `socket()` creation time while preserving `socketpair(AF_UNIX, SOCK_SEQPACKET|SOCK_CLOEXEC)` needed by Rust's `std::process::Command::spawn`.

#### 1.3 Phase-1 Recorder Channel FD Inheritance Through `cargo 1.102.0-nightly`

Running `support/probe_cargo_fd_and_ancestor_config.py` (passing an `O_CLOEXEC`-cleared `SOCK_SEQPACKET` socketpair or `pipe` FD via `RECORDER_FD=5` into `cargo check --offline` with `RUSTC_WRAPPER`, `build.rs`, and a proc-macro crate):

| Channel Kind | Confinement Mode | `cargo check` `rc` | Frames Received | `RUSTC_WRAPPER` Inherited & Sent | `build.rs` Inherited & Sent | Proc-Macro Inherited & Sent |
| :--- | :--- | :---: | :---: | :---: | :---: | :---: |
| `SOCK_SEQPACKET` | Unconfined | `0` | `8` (atomic packets) | **`True`** (`fd=5`) | **`True`** (`fd=5`) | **`True`** (`fd=5`) |
| `SOCK_SEQPACKET` | Landlock + `--socketpair-only` | `0` | `8` (atomic packets) | **`True`** (`fd=5`) | **`True`** (`fd=5`) | **`True`** (`fd=5`) |
| `pipe()` | Unconfined | `0` | `1` (concatenated stream) | **`True`** (`fd=5`) | **`True`** (`fd=5`) | **`True`** (`fd=5`) |
| `pipe()` | Landlock + `--socketpair-only` | `0` | `1` (concatenated stream) | **`True`** (`fd=5`) | **`True`** (`fd=5`) | **`True`** (`fd=5`) |

**Architectural trade-off (derived from execution):**
- **`cargo` does not close inherited non-stdio FDs.** Consequently, **both** (a) an inherited `O_CLOEXEC`-cleared `SOCK_SEQPACKET` FD passed to `cargo` under `--socketpair-only` **and** (b) a Landlock ABI v9 `LANDLOCK_ACCESS_FS_RESOLVE_UNIX` single-socket grant passed to `cargo` are **equally accessible to untrusted `build.rs`**, because `cargo` forks and execs `build_script_build` directly without going through `RUSTC_WRAPPER`.
- Having `RUSTC_WRAPPER` call `close(RECORDER_FD)` (or `fcntl(fd, F_SETFD, FD_CLOEXEC)`) immediately before `exec`ing `rustc` prevents **in-process proc-macros** from writing to `RECORDER_FD`, and `SOCK_SEQPACKET` prevents concurrent `rustc` workers from interleaving partial pipe writes.
- **No Cargo-level channel is isolated from `build.rs`.** Achieving cryptographic or OS-enforced separation between `build.rs` and `RUSTC_WRAPPER` recording requires either:
  1. **Two-phase untrusted-record / trusted-replay architecture:** Treat Phase-1 `cargo` + `RUSTC_WRAPPER` output (over an inherited `SOCK_SEQPACKET` FD under `--socketpair-only`) purely as an untrusted build plan, and perform trusted compilation/capture in Phase 2 by invoking `rustc` directly without `cargo` or `build.rs`; OR
  2. **Per-unit `build.rs` confinement:** Intercept `build.rs` execution (e.g., via custom Cargo runner/wrapper or pre-execution phase) and apply `close_range(3, u32::MAX, CLOSE_RANGE_CLOEXEC)` plus `SYS_connect -> EPERM` (or omit `LANDLOCK_ACCESS_FS_RESOLVE_UNIX` on ABI v9+) strictly to `build.rs` child processes.

---

### 2. Exhaustive Pre-ABI-6 & ABI-6+ Same-UID Cross-Process Interference Syscall Audit

Basis: `execution` (`support/probe_linux_confinement_syscalls.c` on Linux `7.1.6 x86_64`, `dev.tty.legacy_tiocsti = 0`, `vm.unprivileged_userfaultfd = 0`, `kernel.yama.ptrace_scope = 1`) + `source` (`torvalds/linux@c283b6cb` `security/landlock/task.c:387-532`, `fs/proc/base.c:1106-1166,1258-1284`)

#### 2.1 Same-UID Interference Matrix Across Confinement Layers

A same-UID attacker child targets a sacrificial sibling/parent gate process (`target_dumpable=1` in `M0a`; `target_dumpable=0` in `M0b`–`M3`) sharing a pipe (`sh_pipe[0]`), a Unix socketpair (`sh_sock[0]`), and an allocated PTY (`pty_s`):

| Vector / Syscall | `M0a` Unconfined (`dumpable=1`) | `M0b` Unconfined (`dumpable=0`) | `M1` Pre-ABI-6 Landlock (ABI 5, no `SCOPE_SIGNAL`) | `M2` ABI-6+ Landlock (`SCOPE_SIGNAL`, no `seccomp`) | `M3` Landlock ABI 6+ + Hardened `seccomp-bpf` |
| :--- | :--- | :--- | :--- | :--- | :--- |
| `kill(target, SIGUSR1)` | `OK(0)` | `OK(0)` | **`OK(0)`** | `ERR(1:EPERM)` | `ERR(1:EPERM)` |
| `tkill` / `tgkill` (`SIGUSR1`) | `OK(0)` | `OK(0)` | **`OK(0)`** | `ERR(1:EPERM)` | `ERR(1:EPERM)` |
| `rt_sigqueueinfo` / `rt_tgsigqueueinfo` | `OK(0)` | `OK(0)` | **`OK(0)`** | `ERR(1:EPERM)` | `ERR(1:EPERM)` |
| `pidfd_open(target)` | `OK(4)` | `OK(4)` | `OK(4)` | **`OK(4)`** | `ERR(1:EPERM)` |
| `pidfd_send_signal(pfd, SIGUSR1)` | `OK(0)` | `OK(0)` | **`OK(0)`** | `ERR(1:EPERM)` | Blocked (`pidfd_open -> EPERM`) |
| `pidfd_getfd(pfd, 1)` | `ERR(1:EPERM)`* | `ERR(1:EPERM)` | `ERR(1:EPERM)` | `ERR(1:EPERM)` | Blocked (`pidfd_open -> EPERM`) |
| `fcntl(F_SETOWN / F_SETOWN_EX / F_SETSIG / F_SETFL\|O_ASYNC)` | `OK(0)` (delivers `SIGIO`+`SIGUSR2`) | `OK(0)` (delivers `SIGIO`+`SIGUSR2`) | **`OK(0)` (delivers `SIGIO`+`SIGUSR2`!)** | `OK(0)` (**signals dropped by `hook_file_send_sigiotask`**) | **`ERR(1:EPERM)`** |
| `ioctl(FIOSETOWN / SIOCSPGRP / FIOASYNC)` | `OK(0)` (delivers `SIGIO`) | `OK(0)` (delivers `SIGIO`) | **`OK(0)` (delivers `SIGIO`!)** | `OK(0)` (**signals dropped**) | **`ERR(1:EPERM)`** |
| `ioctl(pty, TIOCSTI)` / `ioctl(pty, TIOCLINUX)` | `EIO(5)`* / `ENOTTY(25)` | `EIO(5)`* / `ENOTTY(25)` | `EIO(5)`* / `ENOTTY(25)` | `EIO(5)`* / `ENOTTY(25)` | **`ERR(1:EPERM)`** (both) |
| **`prlimit64(target, RLIMIT_NOFILE=64)`** | **`OK(0)` (`nofile -> 64`)** | **`OK(0)` (`nofile -> 64`)** | **`OK(0)` (`nofile -> 64`)** | **`OK(0)` (`nofile -> 64`!)** | **`ERR(1:EPERM)` (`nofile = 131072`)** |
| `process_vm_readv` / `process_vm_writev` | `ERR(1:EPERM)`* | `ERR(1:EPERM)` | `ERR(1:EPERM)` | `ERR(1:EPERM)` | `ERR(1:EPERM)` |
| `process_madvise(pfd, MADV_COLD)` | `ERR(1:EPERM)`* | `ERR(13:EACCES)` | `ERR(13:EACCES)` | `ERR(13:EACCES)` | `ERR(1:EPERM)` |
| `process_mrelease(pfd)` | `ERR(22:EINVAL)`** | `ERR(22:EINVAL)`** | `ERR(22:EINVAL)`** | `ERR(22:EINVAL)`** | `ERR(1:EPERM)` |
| `kcmp(self, target, KCMP_FILE)` | **`OK(0)`** | `ERR(1:EPERM)` | `ERR(1:EPERM)` | `ERR(1:EPERM)` | `ERR(1:EPERM)` |
| `userfaultfd(O_CLOEXEC)` | `ERR(1:EPERM)`* | `ERR(1:EPERM)` | `ERR(1:EPERM)` | `ERR(1:EPERM)` | `ERR(1:EPERM)` |
| SysV IPC (`shmget` / `msgget` / `semget`) | `OK` | `OK` | **`OK`** | **`OK`** | **`ERR(1:EPERM)`** |
| POSIX `mq_open` | `OK(4)` | `OK(4)` | `ERR(13:EACCES)` (Landlock VFS) | `ERR(13:EACCES)` | **`ERR(1:EPERM)`** |
| `io_uring_setup(4)` | `OK(4)` | `OK(4)` | **`OK(4)`** | **`OK(4)`** | **`ERR(1:EPERM)`** |
| **Target observed delivery & limit** | `u1=6 u2=1 sigio=2 nofile=64` | `u1=6 u2=1 sigio=2 nofile=64` | **`u1=5 u2=1 sigio=2 nofile=64`** | `u1=0 u2=0 sigio=0` **`nofile=64`** | **`u1=0 u2=0 sigio=0 nofile=131072`** |

*\*Host-sysctl-dependent in `M0a`: `kernel.yama.ptrace_scope = 1` blocked sibling `pidfd_getfd`, `process_vm_{readv,writev}`, and `process_madvise`; `dev.tty.legacy_tiocsti = 0` blocked `TIOCSTI` with `EIO`; `vm.unprivileged_userfaultfd = 0` blocked `userfaultfd` with `EPERM`. On hosts with `yama.ptrace_scope = 0`, `legacy_tiocsti = 1`, or `unprivileged_userfaultfd = 1`, these vectors succeed unless blocked by `PR_SET_DUMPABLE(0)`, `setsid()`, and `seccomp-bpf`.*  
*\*\*`process_mrelease` returns `EINVAL` when the target is not dying/OOM-reapable; blocking it in `seccomp` removes the syscall unconditionally.*

**Critical audit findings:**
1. **`prlimit64(ppid, ...)` is an unguarded DoS hole across ALL Landlock ABIs (v1–v9) and `PR_SET_DUMPABLE(0)`:** Any same-UID child can shrink its parent gate's `RLIMIT_NOFILE`, `RLIMIT_AS`, or `RLIMIT_FSIZE` to `0` or `64` via `prlimit64(ppid, ...)` unless blocked by `seccomp-bpf`! Filtering `SYS_prlimit64` with `arg0 != 0 -> EPERM` closes cross-process tampering while allowing self-queries and self-adjustments (`arg0 == 0`); adding `arg2 != NULL -> EPERM` (checking both 32-bit halves of 64-bit pointer `args[2]`) additionally locks the child's own limits against mutation.
2. **Pre-ABI-6 `SIGIO` parent-gate kill (`F_SETOWN` / `FIOSETOWN` + `O_ASYNC` / `FIOASYNC`):** On kernels `< 6.12` (ABI `< 6`), blocking `kill`/`tkill`/`tgkill`/`rt_sigqueueinfo`/`pidfd_send_signal` is **insufficient**: a child sharing any pipe or socketpair FD with its parent gate can register `F_SETOWN(ppid)` + `O_ASYNC` (or `FIOSETOWN` + `FIOASYNC`) and trigger fatal `SIGIO` on the parent (`M1: u2=1 sigio=2`). On ABI `>= 6`, `security/landlock/task.c:457-523` (`hook_file_send_sigiotask`) blocks cross-domain `SIGIO` delivery using the Landlock domain recorded at `hook_file_set_fowner()`. Blocking `fcntl` (`F_SETOWN`, `F_SETOWN_EX`, `F_SETSIG`, `F_SETFL` with `O_ASYNC`) and `ioctl` (`FIOSETOWN`, `SIOCSPGRP`, `FIOASYNC`, `TIOCSTI`, `TIOCLINUX`) in `seccomp-bpf` closes this vector across all kernel versions.

#### 2.2 Live Verification of Five Non-Obvious Bypass & Lifecycle Traps

Executed directly in `support/probe_linux_confinement_syscalls.c` on Linux `7.1.6`:

| Trap / Vector | Test Configuration | Observed Empirical Result | Required Defense |
| :--- | :--- | :--- | :--- |
| **`io_uring` `seccomp-bpf` bypass** | `seccomp` denies `openat`, `openat2`, `socket` (`EPERM`); `io_uring_setup` allowed vs. denied | `block_uring=0`: direct `openat=ERR(1)`, `socket=ERR(1)`, **yet `IORING_OP_OPENAT` opened canary (`fd=5, 'SECRET_CANARY'`) and `IORING_OP_SOCKET(AF_INET)` returned `fd=7`!** `block_uring=1`: `io_uring_setup=ERR(1:EPERM)`. | Always deny `io_uring_setup` (`EPERM`, never `KILL_PROCESS` so `libuv`/Lean falls back to `epoll`). |
| **Shared open-file-description (OFD) erasure** | Parent writes `TAINTED_BANNER_DO_NOT_ERASE\n` to regular-file FD 1; child runs `lseek(1,0,SEEK_SET)` + `write("VERIFIED_OK\n")` + `ftruncate(1,12)` | `regfile_unconfined`: **`parent_file_after='VERIFIED_OK|'`**; **`regfile_landlock_zero_rules` (ZERO path rules!): STILL `lseek=0, write=12, ftruncate=0 -> parent_file_after='VERIFIED_OK|'`** (already-open FDs bypass Landlock!); `pipe_isolated`: `lseek=-1(ESPIPE=29)`, `ftruncate=-1(EINVAL=22)`, **`parent_file_after='TAINTED_BANNER_DO_NOT_ERASE|'`**! | Never inherit regular-file `stdout`/`stderr` into untrusted children; always interpose pipes. |
| **Unprivileged `oom_score_adj = +1000` irreversibility** | Host initial `oom_score_adj = 200` (`oom_score_adj_min = 200`); child raises to `1000`, then attempts lowering to `200` and `0` | `landlock_proc_ro=0`: **`lower_to_orig(200) = 0 (OK, final_val=200)`**, `lower_to_0 = -1 (EACCES=13)`! `landlock_proc_ro=1`: **both fail `ERR(13:EACCES)` (`final_val=1000`)**. Confirmed in `fs/proc/base.c:1131-1157`: `__set_oom_adj` updates `oom_score_adj_min` *only* if `has_capability_noaudit(current, CAP_SYS_RESOURCE)`. On CI runners starting at `oom_score_adj_min = 0`, unprivileged `+1000` is fully reversible to `0` without `/proc` read-only! | Pair `pre_exec` `oom_score_adj = 1000` with Landlock `/proc` read-only (never writable) and/or cgroup v2 `memory.max` + `memory.oom.group=1`. |
| **Double-fork `setsid()` grandchild: `PR_SET_CHILD_SUBREAPER` vs. PID namespace** | Intermediate child double-forks a `setsid()` grandchild sleeping `120 ms` before writing a marker, then exits | `PR_SET_CHILD_SUBREAPER`: `gc_ppid == subreaper_pid`, **`alive_after_child_exit=1`**, **`mutated_without_hunt=1`** (subreaper only reparents and reaps after exit; it does NOT kill live orphans!). `PID_NAMESPACE` (`unshare(CLONE_NEWUSER\|CLONE_NEWPID)`): PID 1 exits -> kernel atomically `SIGKILL`s grandchild (**`grandchild_mutated=0`**). | Use PID namespace (`--unshare-pid`), cgroup v2 `cgroup.kill`, or `seccomp` `setsid`/`setpgid -> EPERM` + `kill(-pgid, SIGKILL)`. |
| **`x86_64` `ia32` (`int $0x80`) & `x32` (`nr \| 0x40000000`) `seccomp-bpf` bypass** | Naive denylist blocks `nr == SYS_getpid (39)` without checking `arch` or `nr >= 0x40000000` vs. hardened filter | `hardened=0`: `x86_64_getpid=-1(EPERM=1)`, **`ia32_int80_getpid=2245891 (OK, bypassed live!)`**, `x32_getpid=-1(ENOSYS=38)` (host kernel has `CONFIG_IA32_EMULATION=y`, `CONFIG_X86_X32_ABI` disabled). `hardened=1`: all 3 return **`-1 (EPERM=1)`**. | Always check `seccomp_data.arch == AUDIT_ARCH_X86_64` (`KILL_PROCESS`) AND `seccomp_data.nr < 0x40000000` (`EPERM`) as the first instructions of every `x86_64` cBPF filter. |

---

### 3. `aarch64` Linux `seccomp-bpf` + Landlock Parity

Basis: `source` (`torvalds/linux@c283b6cb`: `arch/arm64/tools/syscall_64.tbl`, `include/uapi/asm-generic/unistd.h`, `include/uapi/linux/audit.h`, `include/uapi/linux/elf-em.h`, `arch/arm64/include/uapi/asm/fcntl.h`, `include/uapi/asm-generic/{fcntl,ioctls,sockios}.h`; `bminor/glibc@04e750e7`; `ifduyue/musl@0784374d`) + `normative` (Linux kernel UAPI)

#### 3.1 Architecture Guard, Raw-Syscall ABI, and `fcntl`/`ioctl` Flag Parity

- **Audit architecture constant (`include/uapi/linux/audit.h:394-404`, `elf-em.h`):**
  - **`AUDIT_ARCH_AARCH64` = `EM_AARCH64 (183) | __AUDIT_ARCH_64BIT (0x80000000) | __AUDIT_ARCH_LE (0x40000000)` = `0xC00000B7`**.
  - On AArch64 kernels with `CONFIG_COMPAT=y` (32-bit AArch32 EL0 support), compat tasks enter `seccomp` with **`AUDIT_ARCH_ARM` (`EM_ARM (40) | __AUDIT_ARCH_LE` = `0x40000028`)**. Checking `seccomp_data.arch != AUDIT_ARCH_AARCH64 -> SECCOMP_RET_KILL_PROCESS` as the first filter guard closes AArch32 compat syscall-number confusion (analogous to `ia32` on `x86_64`). There is no `__X32_SYSCALL_BIT` on `aarch64`.
- **Direct raw-syscall ABI on `aarch64` Linux (AAPCS64 kernel entry):**
  - Syscall number in **`x8`**; arguments 0–5 in **`x0`, `x1`, `x2`, `x3`, `x4`, `x5`**; trap instruction **`svc #0`**; return value in **`x0`** (values in `[-4095, -1]` encode `-errno`). Unlike `x86_64` `syscall` (which clobbers `rcx` and `r11`), `svc #0` preserves `x9`–`x30` except `x0` (return); in inline asm, mark `x0` as input/output and `"memory"` clobber.
- **64-bit `seccomp_data.args[i]` endianness:** Both `x86_64` and `aarch64` (little-endian) store the low 32 bits of `args[i]` at `offsetof(seccomp_data, args[i])` and the high 32 bits at `offsetof(seccomp_data, args[i]) + 4`.
- **`clone3 -> ENOSYS` fallback on `aarch64`:**
  - **`glibc` (`bminor/glibc@04e750e7`):** `sysdeps/unix/sysv/linux/aarch64/clone3.S` implements `__clone3`, called by generic `sysdeps/unix/sysv/linux/clone-internal.c:72-110` (`__clone3_internal` / `__clone_internal`), which checks **`if (ret != -1 || errno != ENOSYS) return ret;`** and caches `clone3_supported = 0` before calling `__clone_internal_fallback` (`SYS_clone = 220`). Returning `ENOSYS (38)` on `SYS_clone3 (435)` is therefore just as mandatory on `aarch64` glibc as on `x86_64` (and `EPERM` equally breaks `std::thread::spawn`).
  - **`musl 1.2.5` (`ifduyue/musl@0784374d`):** `src/thread/pthread_create.c:355` calls `__clone` (`SYS_clone = 220`) directly and does not call `clone3`.
- **Subtle `fcntl` / `ioctl` constant parity trap (`arch/arm64/include/uapi/asm/fcntl.h:20-23`):**
  - **Identical on `x86_64` and `aarch64`:** `F_SETFL` (`4`), `F_SETOWN` (`8`), `F_SETSIG` (`10`), `F_SETOWN_EX` (`15`), `O_ASYNC`/`FASYNC` (`1 << 13 = 0x2000`), `O_CLOEXEC` (`1 << 19 = 0x80000`), `O_PATH` (`1 << 21 = 0x200000`), `TIOCSTI` (`0x5412`), `TIOCLINUX` (`0x541C`), `FIOASYNC` (`0x5452`), `FIOSETOWN` (`0x8901`), `SIOCSPGRP` (`0x8902`), `MSG_FASTOPEN` (`0x20000000`), `CLONE_NEW_MASK` (`0x7e020000`), and all `LANDLOCK_*` constants.
  - **DIFFERENT on `aarch64` vs. `x86_64` (AArch32 compat heritage):** `O_DIRECTORY` (`0x4000` on `aarch64` vs. `0x10000` on `x86_64`), `O_NOFOLLOW` (`0x8000` vs. `0x20000`), `O_DIRECT` (`0x10000` vs. `0x4000`), `O_LARGEFILE` (`0x20000` vs. `0x8000`). Raw-syscall `openat`/`openat2` confinement wrappers must use target-conditional `O_*` constants rather than hardcoded `x86_64` hex values.

#### 3.2 Complete Verified `AUDIT_ARCH_AARCH64` vs. `AUDIT_ARCH_X86_64` Confinement Syscall Table

Every number below was cross-checked mechanically against **both** `arch/arm64/tools/syscall_64.tbl` and `include/uapi/asm-generic/unistd.h` at `torvalds/linux@c283b6cb`:

| Category | Syscall | `x86_64` (`0xC000003E`) | `aarch64` (`0xC00000B7`) | Confinement Role |
| :--- | :--- | ---: | ---: | :--- |
| **Sockets / Net** | `socket` / `socketpair` / `connect` | `41` / `53` / `42` | **`198` / `199` / `203`** | `--socketpair-only`: `198 -> EPERM`, `199(AF_UNIX) -> ALLOW` |
| **Sockets / Net** | `bind` / `listen` / `accept` / `accept4` | `49` / `50` / `43` / `288` | **`200` / `201` / `202` / `242`** | Network endpoint creation |
| **Sockets / Net** | `sendto` / `sendmsg` / `sendmmsg` | `44` / `46` / `307` | **`206` / `211` / `269`** | `MSG_FASTOPEN (0x20000000)` flag check |
| **Sockets / Net** | `recvfrom` / `recvmsg` / `recvmmsg` | `45` / `47` / `299` | **`207` / `212` / `243`** | Socket receive family |
| **Process / NS** | `clone` / `clone3` | `56` / `435` | **`220` / `435`** | `435 -> ENOSYS (38)`; `220` denies `arg0 & 0x7e020000 != 0` |
| **Process / NS** | `unshare` / `setns` | `272` / `308` | **`97` / `268`** | Deny namespace escape (`EPERM`) |
| **Process / NS** | `setsid` / `setpgid` | `112` / `109` | **`157` / `154`** | Deny PID-shared orphan escape (`EPERM`) |
| **Mount API** | `mount` / `umount2` / `pivot_root` | `165` / `166` / `155` | **`40` / `39` / `41`** | Deny legacy mount manipulation (`EPERM`) |
| **Mount API** | `open_tree` / `move_mount` / `fsopen` / `fsconfig` / `fsmount` / `fspick` / `mount_setattr` | `428`..`433`, `442` | **`428`..`433`, `442`** | Unified post-424 numbering; deny (`EPERM`) |
| **Signals / pidfd** | `kill` / `tkill` / `tgkill` | `62` / `200` / `234` | **`129` / `130` / `131`** | Deny cross-process signaling (`EPERM`) |
| **Signals / pidfd** | `rt_sigqueueinfo` / `rt_tgsigqueueinfo` | `129` / `297` | **`138` / `240`** | Deny queued cross-process signals (`EPERM`) |
| **Signals / pidfd** | `pidfd_open` / `pidfd_send_signal` / `pidfd_getfd` | `434` / `424` / `438` | **`434` / `424` / `438`** | Unified post-424 numbering; deny (`EPERM`) |
| **Cross-Proc / FD** | `prlimit64` / `ioctl` / `fcntl` | `302` / `16` / `72` | **`261` / `29` / `25`** | `261` (`arg0 != 0`); `29` (`TIOCSTI`/`TIOCLINUX`/`FIO*`); `25` (`F_SETOWN*`/`F_SETSIG`/`O_ASYNC`) |
| **Cross-Proc / VM** | `ptrace` / `process_vm_readv` / `process_vm_writev` | `101` / `310` / `311` | **`117` / `270` / `271`** | Deny cross-process memory inspection/tampering (`EPERM`) |
| **Cross-Proc / VM** | `process_madvise` / `process_mrelease` / `kcmp` / `userfaultfd` / `bpf` | `440` / `448` / `312` / `323` / `321` | **`440` / `448` / `272` / `282` / `280`** | Deny cross-process paging/FD/eBPF attacks (`EPERM`) |
| **IPC & `io_uring`** | `shmget` / `shmat` / `semget` / `msgget` / `mq_open` | `29` / `30` / `64` / `68` / `240` | **`194` / `196` / `190` / `186` / `180`** | Deny SysV IPC & POSIX MQ (`EPERM`) |
| **IPC & `io_uring`** | `io_uring_setup` / `io_uring_enter` / `io_uring_register` | `425` / `426` / `427` | **`425` / `426` / `427`** | Unified post-424 numbering; deny (`EPERM`) |
| **Sandbox / Core** | `landlock_create_ruleset` / `landlock_add_rule` / `landlock_restrict_self` | `444` / `445` / `446` | **`444` / `445` / `446`** | Unified post-424 numbering; Landlock setup |
| **Sandbox / Core** | `seccomp` / `prctl` / `close_range` / `openat` / `openat2` / `ftruncate` / `lseek` | `317` / `157` / `436` / `257` / `437` / `77` / `8` | **`277` / `167` / `436` / `56` / `437` / `46` / `62`** | Harness setup & file operations |

**Missing legacy syscalls on `aarch64` (`asm-generic` clean slate):** The following 30 legacy `x86_64` syscalls **do not exist** on `aarch64` (referencing `__NR_<name>` fails to compile on `aarch64`): `open`, `creat`, `stat`, `lstat`, `access`, `pipe`, `dup2`, `poll`, `select`, `fork`, `vfork`, `mkdir`, `rmdir`, `unlink`, `rename`, `link`, `symlink`, `readlink`, `chmod`, `chown`, `lchown`, `mknod`, `utime`, `utimes`, `epoll_create`, `epoll_wait`, `inotify_init`, `eventfd`, `signalfd`, and `alarm`. Any cross-arch `seccomp` policy or raw-syscall confinement wrapper must target their `*at` / `pipe2` / `dup3` / `clone` / `ppoll` / `pselect6` / `epoll_create1` / `epoll_pwait` counterparts (`openat=56`, `fstatat/newfstatat=79`, `faccessat=48`, `pipe2=59`, `dup3=24`, `clone=220`, `unlinkat=35`, `renameat2=276`, `mkdirat=34`, `fchmodat=53`).

---

### 4. GitHub-Hosted `ubuntu-24.04` / `ubuntu-24.04-arm` / `ubuntu-26.04` Azure `7.0` Runner Confinement, Ancestor `.cargo/config.toml`, Moby `seccomp`, & Actions Log Taint Audit

Basis: `source` (`actions/runner-images@c0ba054d`, `actions/runner@75697f7d`, `moby/moby@846d7a95`, `rust-lang/cargo@c07ac2c4`, `Swatinem/rust-cache@eedcf2fb`, `dtolnay/rust-toolchain@d915a31d`, `taiki-e/install-action@6b1983e8`) + `execution` (`support/probe_cargo_fd_and_ancestor_config.py` Part B on `cargo 1.102.0-nightly`)

#### 4.1 Ancestor `.cargo/config[.toml]` Audit Across Runner Images & Standard Rust CI Actions

1. **Default runner images & standard Rust CI actions do *not* create `/home/runner/.cargo/config[.toml]`:**
   - `actions/runner-images@c0ba054d` (`images/ubuntu/scripts/build/install-rust.sh:10-28`): installs `rustup 1.29.3` / `cargo 1.100.1` into `/etc/skel/.rustup` and `/etc/skel/.cargo` (which populates `/home/runner/.cargo` with `bin/`, `env`, `env.fish` when the `runner` user is created, and cleans `registry/*`), creating **no** `config` or `config.toml`.
   - `Swatinem/rust-cache@eedcf2fb` (`src/config.ts:14,157,166,276-281`): reads workspace `.cargo/config.toml` files for cache key hashing and caches `CARGO_HOME/{registry,git,bin,.crates.toml,.crates2.json}`; does **not** write `~/.cargo/config[.toml]`.
   - `dtolnay/rust-toolchain@d915a31d` (`action.yml:60,131,138`): appends `CARGO_HOME`, `CARGO_INCREMENTAL=0`, and `CARGO_TERM_COLOR=always` to `$GITHUB_ENV`; does **not** write `~/.cargo/config[.toml]`.
   - `taiki-e/install-action@6b1983e8` (`main.sh:679-703`): installs binaries into `CARGO_HOME/bin` (or fallback dir) and exports `CARGO_NET_RETRY=10`; does **not** write `~/.cargo/config[.toml]`.
2. **Sharp Cargo `EACCES` asymmetry when a workflow *does* create `/home/runner/.cargo/config.toml` (`rust-lang/cargo@c07ac2c4`, `src/context/mod.rs:1570-1630` + live execution):**

| Scenario (`$PWD = .../home/runner/work/repo/repo`, `CARGO_HOME = .../isolated`, Landlock omits `.../home/runner/.cargo`) | `cargo 1.102` `rc` | Observed Mechanism |
| :--- | :---: | :--- |
| `B1`: Empty ancestor `.cargo/` directory (matches default `install-rust.sh` image) | **`0`** | `statx` on `config.toml` returns `ENOENT`; Cargo never calls `open()`. |
| `B2`: Ancestor `.cargo/config.toml` exists (even empty/comment-only) | **`101`** | `possible_with_extension.exists()` (`statx`, **unrestricted by Landlock**) returns `true`; subsequent `open()` fails **`Permission denied (os error 13)`** (`error: could not load Cargo configuration`). |
| `B3`: Legacy ancestor `.cargo/config` exists (no `.toml` suffix) | **`0`** | `get_file_path` checks `same_file::Handle::from_path(&possible)` (`src/context/mod.rs:1579`), which calls **`open(O_RDONLY)`** -> `EACCES` -> falls through to `else` branch and silently skips the file! |
| `B4`: Ancestor `.cargo/config.toml` exists + **`HOME` overridden** to a Landlock-allowed clean dir | **`101`** | `walk_tree()` (`src/context/mod.rs:1623`) walks `paths::ancestors(pwd, ...)` regardless of `$HOME`! |
| `B5`: Repo staged/copied outside `/home/runner` (e.g., `/tmp/work/repo`) + clean `HOME` | **`0`** | No unreadable `.cargo/config.toml` on any ancestor of `$PWD`. |

**Confinement rule:** Because any prior user step (e.g., `sccache`, custom registry mirror, linker setup) may write `/home/runner/.cargo/config.toml`, Landlock-only Cargo sandboxes running under `/home/runner/work/<repo>/<repo>` must either (a) check ancestors of `$PWD` for `.cargo/config.toml` and allowlist them read-only (or warn/fail explicitly), or (b) stage the build workspace under a clean non-descendant path such as `/tmp/...` alongside an isolated `CARGO_HOME` and `HOME`.

#### 4.2 Runner Kernel, AppArmor, Disk/Mount Layout, and Moby `default.json` Container Seccomp

- **Host runner kernel, Landlock ABI, AppArmor, and disk layout (`actions/runner-images@c0ba054d`):**
  - All four Ubuntu runner images (`ubuntu-24.04`, `ubuntu-24.04-arm`, `ubuntu-26.04`, `ubuntu-26.04-arm`) ship **`7.0.0-1020-azure`** (AWS: `7.0.0-1018-aws`) — providing **Landlock ABI v8** (`SCOPE_SIGNAL`, `SCOPE_ABSTRACT_UNIX_SOCKET`, `LOG_*`, `TSYNC`), **not** ABI v9 (`RESOLVE_UNIX`, Linux `7.1+`).
  - `configure-environment.sh` does **not** disable `kernel.apparmor_restrict_unprivileged_userns` (remains `1` by Ubuntu default; only `vm.mmap_rnd_bits=28` and `fs.inotify.*` are written to `/etc/sysctl.d/99-runner-images.conf`).
  - **Disk & mount flags (`locals.ubuntu.pkr.hcl:2-30`, `configure-environment.sh:22-36,86-126`):**
    - All six Ubuntu templates allocate **`os_disk_size_gb = 75`** on a single **`ext4`** root filesystem (`GRUB_CMDLINE_LINUX_DEFAULT` adds `rootflags=nobarrier,data=writeback,journal_async_commit,commit=30`; **no `noexec`**, **no `nosuid`** on `/`, `/tmp`, `/var/tmp`, or `/home/runner/work`).
    - On **Ubuntu `26.04`**, upstream systemd mounts `/tmp` as RAM-backed `tmpfs` (`50%` RAM), **but `configure-environment.sh:114-126` explicitly runs `systemctl mask tmp.mount`** so `/tmp` stays on the `75 GB` root `ext4` disk (and `/etc/tmpfiles.d/tmp.conf` clears `/tmp` on boot).
    - For **`/mnt`**: `configure-environment.sh:29-36` configures cloud-init `99-azure-resource-disk-timeout.cfg` with `mounts: [ ephemeral0, /mnt, auto, "defaults,nofail,x-systemd.device-timeout=1s,_netdev", "0", "2" ]` (no `noexec`), noting that **Azure Ephemeral-OS runner VMs have no separate Azure resource disk** (so `/mnt` is on root ext4 or absent as a separate mount, whereas standard VMs with a resource disk host a `4096 MB` swapfile via `waagent.conf` plus ephemeral space on `/mnt`).
- **Docker `container:` jobs — Moby default `seccomp.json` (`moby/moby@846d7a95`, `vendor/github.com/moby/profiles/seccomp/default.json`):**
  - Default action: `SCMP_ACT_ERRNO` with `defaultErrnoRet = 1` (`EPERM`).
  - **Explicitly ALLOWED (no extra caps needed):** `landlock_create_ruleset`, `landlock_add_rule`, `landlock_restrict_self`, `openat2`, `prlimit64`, `pidfd_open`, `pidfd_send_signal`, `process_mrelease`, `setsid`, `setpgid`, `kill`, `tkill`, `tgkill`, `rt_sigqueueinfo`, `rt_tgsigqueueinfo`, `shmget`, `msgget`, `semget`, `mq_open`, `ioctl`, `fcntl`, AND on kernels `>= 4.8` (`includes.minKernel = "4.8"`): **`ptrace`, `process_vm_readv`, `process_vm_writev`**!
  - **Conditional / Blocked (`EPERM` unless noted):**
    - `clone3`: **`SCMP_ACT_ERRNO(38)` (`ENOSYS`)** unless `CAP_SYS_ADMIN` (allows glibc thread fallback).
    - `clone`: allowed only when `arg0 & 0x7e020000 == 0` (`2114060288`), so **`clone(CLONE_NEWUSER)` and all `CLONE_NEW*` fail with `EPERM`** unless `CAP_SYS_ADMIN`.
    - `unshare`, `setns`, `mount`: **`EPERM`** unless `CAP_SYS_ADMIN`.
    - `io_uring_setup`, `io_uring_enter`, `io_uring_register`, `userfaultfd`: **absent from allowlist -> `EPERM`**!
    - `pidfd_getfd`, `process_madvise`, `kcmp`: **`EPERM`** unless `CAP_SYS_PTRACE`.
    - `bpf`: **`EPERM`** unless `CAP_SYS_ADMIN` or `CAP_BPF`.
  - **Net implication:** Inside a GitHub Actions `container:` job (default Docker `28.0.4` on `24.04` / `29.4.2` on `26.04`), **in-process Landlock + nested `seccomp-bpf` works out of the box** (`landlock_*` and `openat2` are allowed, `io_uring` and `userfaultfd` are already blocked by Docker), **whereas `unshare`/`clone(CLONE_NEWUSER)` (`bwrap`) is blocked (`EPERM`)**, and **same-container cross-process `prlimit64`, `kill`/`tgkill`, `F_SETOWN` `SIGIO`, `setsid`, `ptrace`/`process_vm_*`, and SysV IPC remain wide open** unless closed by a nested `seccomp-bpf` + Landlock filter!

#### 4.3 `actions/runner@75697f7d` Log Taint, `::stop-commands::`, `$GITHUB_ENV`/`$GITHUB_PATH`, and `GITHUB_STEP_SUMMARY` 1 MiB Semantics

Direct inspection of `src/Runner.Worker/{ActionCommandManager.cs,FileCommandManager.cs}`, `src/Runner.Worker/Handlers/Handler.cs`, and `src/Runner.Common/Constants.cs`:

1. **`GITHUB_STEP_SUMMARY` `1 MiB` (`1,048,576 B`) limit drops the ENTIRE summary (neither head nor tail truncation):**
   - `FileCommandManager.cs:223,240-253` (`CreateStepSummaryCommand.ProcessCommand`): checks `if (fileSize > AttachmentSizeLimit)` (`1024 * 1024`). When exceeded, it logs `Constants.Runner.UnsupportedSummarySize` (`"$GITHUB_STEP_SUMMARY upload aborted, supports content up to a size of {0}k, got {1}k..."`) and executes **`return;`** — **aborting the upload completely**! An untrusted child with write access to `$GITHUB_STEP_SUMMARY` can erase an outer gate's `TAINTED` summary merely by appending `1 MiB + 1 B` of spaces.
   - When `fileSize <= 1 MiB`, lines 258–267 stream every line through **`HostContext.SecretMasker.MaskSecrets(line)`** into `<filePath>-scrubbed` before uploading to both Checks and Results Service — so a prior `::add-mask::TAINTED` (or `::stop-commands::TAINTED`) redacts the step summary too.
2. **`::stop-commands::<token>` is per-step for parsing, *job-wide* for secret masking (`len > 6`):**
   - `Handler.cs:172` instantiates `ActionCommandManager = hostContext.CreateService<IActionCommandManager>()` per step, so `_stopProcessCommand` resets at the next step boundary.
   - **Within the same step**, emitting `::stop-commands::<token>` disables all subsequent `::error::`, `::warning::`, `::notice::`, and `::add-mask::` commands from the outer gate until `::<token>::` is emitted.
   - **Across the entire job**, `ActionCommandManager.cs:116-119` executes `if (_stopToken.Length > 6) { HostContext.SecretMasker.AddValue(_stopToken); }`. Because `"TAINTED"` has length `7 > 6`, emitting `::stop-commands::TAINTED` silently registers `"TAINTED"` in the job-wide `SecretMasker` singleton — redacting `"TAINTED"` to `***` in all subsequent steps' logs, annotations, and step summaries!
3. **`::add-mask::TAINTED`:** `ActionCommandManager.cs:420-450` sets `OmitEcho = true` (hiding the attack line from logs) and adds `command.Data` (with no minimum length `> 6`) to the job-wide `HostContext.SecretMasker` singleton.
4. **`$GITHUB_ENV` / `$GITHUB_PATH` intra-job contamination (`FileCommandManager.cs:127-219`):**
   - `SetEnvFileCommand` (`L215-218`) blocks **only `"NODE_OPTIONS"`** (case-insensitive) in `_setEnvBlockList`. Every other execution-hijacking variable (`LD_PRELOAD`, `LD_LIBRARY_PATH`, `RUSTC_WRAPPER`, `CARGO_BUILD_RUSTC_WRAPPER`, `BASH_ENV`, `PYTHONSTARTUP`, `HOME`, `CARGO_HOME`, `RUSTUP_HOME`) is written directly into `context.Global.EnvironmentVariables` for every subsequent step in the job.
   - `AddPathFileCommand` (`L134-157`) appends arbitrary directories to `context.Global.PrependPath`, hijacking binary lookup (`cargo`, `rustc`, `git`, `gh`, `bash`) in every subsequent step.

## Boundaries

- **Live `aarch64` kernel execution (`not examined` dynamically):** The `aarch64` syscall table, `AUDIT_ARCH_AARCH64` constant, `O_*` flag divergence, and `glibc`/`musl` `clone3` behavior were verified mechanically against upstream `torvalds/linux@c283b6cb`, `bminor/glibc@04e750e7`, and `ifduyue/musl@0784374d` source rather than executed on physical ARM64 hardware. Both C probes in `support/` include `#elif defined(__aarch64__)` support for direct revalidation on `ubuntu-24.04-arm` / `ubuntu-26.04-arm`.
- **Live GitHub-hosted Azure runner execution (`not examined` dynamically):** Runner kernel versions (`7.0.0-1020-azure`), `os_disk_size_gb = 75`, `/tmp` ext4 masking on `26.04`, `/mnt` cloud-init options, and absence of default `/home/runner/.cargo/config.toml` were verified from immutable `actions/runner-images@c0ba054d`, `moby/moby@846d7a95`, `actions/runner@75697f7d`, and Rust CI action sources rather than executed inside a live hosted GitHub Actions job. Exact free-disk gigabytes on `/` at runtime vary with image toolcache contents (`~14–25 GB` typical on `75 GB` OS disks, not measured live).
- **`CONFIG_X86_X32_ABI=y` kernels (`not examined` dynamically on x32-enabled kernel):** The live Linux `7.1.6` probe host had `CONFIG_IA32_EMULATION=y` (demonstrating live `int $0x80` bypass) and `CONFIG_X86_X32_ABI` disabled (`x32` returned `ENOSYS=38` in the naive filter and `EPERM=1` in the hardened filter). On kernels compiled with `CONFIG_X86_X32_ABI=y`, omitting `nr < 0x40000000` allows `nr | 0x40000000` to bypass a naive `nr == X` denylist identically to `ia32`.
- **Landlock ABI v10–v12 (`not examined` dynamically):** Upstream `torvalds/linux@c283b6cb` documentation (`Documentation/userspace-api/landlock.rst`) describes future ABI v10 (UDP), v11 (`no_new_privs` flag), and v12 (capabilities/namespaces); live execution in this report covers Landlock ABI v1–v9 on Linux `7.1.6`.
- **`process_mrelease` on an actively dying OOM target (`not examined` dynamically):** Probed against a live non-dying target (`EINVAL` without `seccomp`, `EPERM` with `seccomp`).

## Evidence

All live measurements and upstream source audits were conducted on `2026-12-11` on **Linux `7.1.6` (`x86_64`, Landlock ABI v9, `errata = 0x7`)** with **`gcc 15.2.0`**, **`Python 3.13.18`**, and **`cargo 1.102.0-nightly (c07ac2c4d 2026-11-06)`**:

- **Preserved standalone runnable probes in `support/` (all C probes compiled cleanly with `gcc -O2 -Wall -Wextra -Werror`):**
  - [`support/probe_landlock_unix.c`](support/probe_landlock_unix.c): Verified `host_landlock_abi=9`, `host_landlock_errata=0x7`, `RESOLVE_UNIX=0x10000`; confirmed ABI v6–v8 allows outside pathname `AF_UNIX` `connect()` and `sendmsg()` (`OK`) while ABI v9 blocks both (`ERR(13:EACCES)`), allows inside-domain pathname sockets (`OK`), supports single-socket-file `RESOLVE_UNIX` allowlisting (`stream=OK`, `dgram=ERR(13:EACCES)`), and confirmed `--socketpair-only` blocks all `socket()` (`ERR(1:EPERM)`) while allowing `socketpair(AF_UNIX, SOCK_SEQPACKET|SOCK_CLOEXEC)` (`OK`).
  - [`support/probe_cargo_fd_and_ancestor_config.py`](support/probe_cargo_fd_and_ancestor_config.py): Verified Part A (`SOCK_SEQPACKET` and `pipe` inherited `fd=5` survive `cargo check --offline` into `RUSTC_WRAPPER`, `build.rs`, and proc-macros both unconfined and under Landlock + `--socketpair-only`, `rc=0`) and Part B (`B1` empty `.cargo` `rc=0`, `B2` `.cargo/config.toml` `rc=101` `Permission denied (os error 13)`, `B3` legacy `.cargo/config` `rc=0`, `B4` `.cargo/config.toml` + clean `HOME` `rc=101`, `B5` moved repo + clean `HOME` `rc=0`).
  - [`support/probe_linux_confinement_syscalls.c`](support/probe_linux_confinement_syscalls.c): Verified the full `M0a`–`M3` same-UID interference matrix (`prlimit64` shrinking `nofile` `131072 -> 64` even under `PR_SET_DUMPABLE(0)` + Landlock ABI v6 `SCOPE_SIGNAL`; `F_SETOWN`/`FIOSETOWN`+`O_ASYNC`/`FIOASYNC` delivering `SIGIO`/`SIGUSR2` on pre-ABI-6 vs. dropped by `SCOPE_SIGNAL` vs. `EPERM` under `seccomp`; `M3` 100% `EPERM` + `nofile=131072`), live `io_uring` bypass of `openat`/`openat2`/`socket` seccomp denylist (`IORING_OP_OPENAT fd=5`, `IORING_OP_SOCKET fd=7`), shared OFD `lseek`+`write`+`ftruncate` erasure even under zero-rule Landlock vs. pipe isolation (`ESPIPE`/`EINVAL`), unprivileged `oom_score_adj` rollback `1000 -> 200` vs. Landlock `/proc` RO (`EACCES`), `PR_SET_CHILD_SUBREAPER` (`mutated_without_hunt=1`) vs. PID namespace (`grandchild_mutated=0`), and live `x86_64` `int $0x80` `seccomp-bpf` bypass (`ia32_int80_getpid=2245891` vs. `-1 (EPERM)` hardened).
- **Pinned immutable upstream sources inspected:**
  - `torvalds/linux@c283b6cbdd9cc1c8e658d629297abf7a8a309273`: `include/uapi/linux/landlock.h` (`LANDLOCK_ACCESS_FS_RESOLVE_UNIX = 1ULL << 16`), `Documentation/userspace-api/landlock.rst`, `security/landlock/syscalls.c` (plus tags `v6.8`..`v7.1`), `security/landlock/task.c:387-532` (`hook_task_kill`, `hook_file_send_sigiotask`), `fs/proc/base.c:1106-1166,1258-1284` (`__set_oom_adj`), `arch/arm64/tools/syscall_64.tbl`, `include/uapi/asm-generic/{unistd.h,fcntl.h,ioctls.h,sockios.h}`, `arch/arm64/include/uapi/asm/{unistd.h,fcntl.h}`, `include/uapi/linux/{audit.h,elf-em.h}`.
  - `rust-lang/cargo@c07ac2c4d12237effc4b94f4543769b421790045`: `src/context/mod.rs:1570-1630` (`get_file_path`, `walk_tree`).
  - `bminor/glibc@04e750e75b73957cf1c791535a3f4319534a52fc`: `sysdeps/unix/sysv/linux/{clone-internal.c:71-110,aarch64/clone3.S}`.
  - `ifduyue/musl@0784374d561435f7c787a555aeab8ede699ed298`: `src/thread/pthread_create.c:355`.
  - `actions/runner-images@c0ba054dfb3d1a8c4d74e4b0e854bf8b92173b09`: `images/ubuntu/Ubuntu{2404,2404-Arm64,2604,2604-Arm64}-Readme.md`, `images/ubuntu/templates/locals.ubuntu.pkr.hcl`, `images/ubuntu/scripts/build/{install-rust.sh,configure-environment.sh,configure-system.sh,install-docker.sh}`.
  - `moby/moby@846d7a951669cdda9ca6989e02a066ab91cbac87`: `vendor/github.com/moby/profiles/seccomp/default.json`.
  - `actions/runner@75697f7df6b1104a47f8109b276e38f700fd921f`: `src/Runner.Worker/{FileCommandManager.cs:127-293,ActionCommandManager.cs:83-188,420-450}`, `src/Runner.Worker/Handlers/Handler.cs:169-173`, `src/Runner.Common/Constants.cs:202-205,277-279`.
  - `Swatinem/rust-cache@eedcf2fb1c22f010a0eb66b92f378c110977f266` (`src/config.ts:14,157,166,276-281`), `dtolnay/rust-toolchain@d915a31d3cb64096b97269d1c7dd6373c82e7d31` (`action.yml:60,131,138`), `taiki-e/install-action@6b1983e84476c97f6b18dcdbcd440e2c7b9cb579` (`main.sh:679-703`).

## Revalidation

1. **Re-run the Landlock ABI v4–v9 `AF_UNIX` and Cargo FD/ancestor-config probes** on any target `x86_64` or `aarch64` Linux host:
   ```bash
   gcc -O2 -Wall -Wextra -Werror support/probe_landlock_unix.c -o /tmp/probe_landlock_unix
   /tmp/probe_landlock_unix
   python3 -B support/probe_cargo_fd_and_ancestor_config.py /tmp/probe_landlock_unix
   ```
   Check `host_landlock_abi` (`>= 9` required for `RESOLVE_UNIX`), confirm ABI v6–v8 allows pathname `AF_UNIX` while ABI v9 returns `ERR(13:EACCES)` and `--socketpair-only` returns `SOCKET_ERR(1:EPERM)`, and verify `B2`/`B4` return `rc=101` vs. `B1`/`B3`/`B5` `rc=0`.
2. **Re-run the exhaustive same-UID interference & bypass suite** (works on both `x86_64` and `aarch64`; `ia32`/`x32` test compiles on `x86_64` only):
   ```bash
   gcc -O2 -Wall -Wextra -Werror support/probe_linux_confinement_syscalls.c -lutil -lrt -o /tmp/probe_syscalls
   /tmp/probe_syscalls
   ```
   Confirm `M2` still permits `prlimit64` (`target_nofile_cur=64`) while `M3` blocks 100% of vectors (`target_nofile_cur=131072`), `io_uring` bypasses `block_uring=0` and is closed at `block_uring=1`, `regfile_landlock_zero_rules` still erases the parent banner while `pipe_isolated` preserves it, and `landlock_proc_ro=1` locks `oom_score_adj=1000`.
3. **Check GitHub runner kernel upgrade to Linux `>= 7.1` (Landlock ABI v9):** Inspect `Kernel Version:` in `actions/runner-images` `images/ubuntu/Ubuntu{2404,2604}-Readme.md` and check `moby/profiles/seccomp/default.json` for changes to `landlock_*`, `io_uring_*`, `clone3`, or `ptrace`/`process_vm_*`.
4. **Check `actions/runner` and `rust-lang/cargo` drift:** Diff `FileCommandManager.cs` (`CreateStepSummaryCommand.AttachmentSizeLimit`, `SetEnvFileCommand._setEnvBlockList`), `ActionCommandManager.cs` (`_stopToken.Length > 6`), and `cargo`'s `src/context/mod.rs` (`get_file_path` / `walk_tree`) against the pinned revisions above.
