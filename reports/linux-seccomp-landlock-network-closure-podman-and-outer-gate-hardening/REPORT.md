# Unprivileged Linux `seccomp-bpf` + Landlock Network Closure, Rootless Podman and CI Container Limits, and Outer-Gate Hardening

## Summary

- **Complete unprivileged network and escape closure is achievable *without* `--network=none` or `CLONE_NEWUSER` via a 65-instruction `seccomp-bpf` filter paired with Landlock:** On Linux `7.1.6` (`x86_64`, Landlock ABI v9) — both directly on the host and inside a **networked** rootless Podman Ubuntu `24.04` container (where unconfined `AF_INET` TCP/UDP, `AF_INET6`, and `AF_NETLINK` succeed) — the zero-dependency Rust harness (`support/landlock_seccomp_harness.rs`) rejects 100% of tested network and escape probes: x32 syscall bit (`0x40000000` -> `EPERM`), `clone3` (`ENOSYS`), `AF_INET` TCP/UDP/raw-ICMP, `AF_INET6`, `AF_PACKET`, `AF_NETLINK`, `AF_VSOCK`, `IPPROTO_MPTCP` (`262`), `MSG_FASTOPEN` (`0x20000000`) on `sendto`/`sendmsg`/`sendmmsg`, abstract Unix sockets (Landlock ABI v6 -> `EPERM`), `io_uring_setup`, `userfaultfd`, `bpf`, `unshare`, `clone(CLONE_NEW*)`, `ioctl(TIOCSTI/TIOCLINUX)`, SysV IPC (`shmget`/`msgget`), `ptrace`, `process_vm_readv`, `/proc/<ppid>/mem` (`EACCES`), `kill(ppid)` (Landlock ABI v6 -> `EPERM`), and out-of-allowlist file reads (`EACCES`).
- **Three non-obvious compiler/runtime syscalls determine whether real Rust and Lean 4 workloads survive `seccomp-bpf`:**
  1. **`clone3` MUST return `ENOSYS`, never `EPERM`:** Blocking `clone3` with `EPERM` breaks `std::thread::spawn` (`PermissionDenied`, os error 1); returning `ENOSYS` forces glibc/musl `pthread_create` and `posix_spawn` to fall back to `clone(2)` (where `CLONE_NEW*` mask `0x7e020000` is denied while `CLONE_THREAD` is allowed).
  2. **Rust `std::process::Command` on Linux requires `socketpair(AF_UNIX, SOCK_SEQPACKET|SOCK_CLOEXEC)` (`library/std/src/sys/process/unix/unix.rs:78`), NOT `socket()`:** Denying all sockets (`socket` + `socketpair`) immediately breaks `cargo check` (`Operation not permitted (os error 1)` before `rustc` executes). Unconditionally denying `SYS_socket` across **every** address family (including `AF_UNIX`) while permitting strictly `SYS_socketpair(AF_UNIX)` allows unmodified `google/zerocopy` (`cargo check --features derive --offline`, running `build.rs` and `zerocopy-derive`) to finish with `rc = 0` (`5.89 s`), while closing abstract and filesystem Unix sockets even on Linux `< 6.12` kernels lacking Landlock ABI v6.
  3. **Lean `v4.35.0` (`libuv`) probes `io_uring_setup` twice at startup (`IORING_SETUP_SQPOLL` and `flags=0`), and calls zero sockets:** Returning `EPERM` (never `SECCOMP_RET_KILL_PROCESS`) lets `libuv` fall back cleanly to `epoll`, allowing multi-threaded `Task.spawn` + `omega` + `native_decide` elaboration to succeed with `rc = 0` even with all sockets (`socket` and `socketpair`) denied.
- **Startup latency and CI container realities strongly favor per-subprocess Landlock + `seccomp-bpf` inside host or container steps, with separate CI jobs for high-assurance boundaries:**
  - Measured median `/bin/true` startup latency on Linux `7.1.6`: direct `0.82 ms`, Landlock + `seccomp-bpf` **`2.18 ms`** (`+1.36 ms`), `bwrap --unshare-all` **`8.49 ms`** (`3.9x`), and rootless `podman run --rm --network=none --read-only` **`247.23 ms`** (`113x`).
  - On GitHub-hosted `ubuntu-24.04` (`actions/runner-images@1937559d`, Podman `4.9.3`), rootless Podman still requires valid `/etc/subuid`/`/etc/subgid` mappings for the `runner` user and suffers AppArmor `userns` restrictions for custom binaries; meanwhile GitHub Actions `container:` jobs unconditionally bind-mount `WellKnownDirectory.Work` (`$GITHUB_WORKSPACE`), `Temp`, `/github/home`, and `/github/workflow` read-write (`ContainerOperationProvider.cs:293-327`), so `options: --read-only` leaves `$GITHUB_WORKSPACE` writable and breaks `/tmp`-writing tools unless paired with `--tmpfs`. Running `build.rs` and MIR capture co-resident inside one container without sub-process isolation lets a hostile `build.rs` forge capture outputs while leaving every `.rs` source SHA-256 unchanged.
- **Outer-gate hardening requires closing four in-band and lifecycle traps beyond `PR_SET_DUMPABLE(0)`:**
  1. **Job-wide `::add-mask::` poisoning (`actions/runner@75697f7d`):** Child stdout emitting `::add-mask::TAINTED` or `##[add-mask]TAINTED` registers `"TAINTED"` in `HostContext.SecretMasker` (job-wide singleton) with `OmitEcho = true`, silently redacting subsequent outer-gate `TAINTED` banners, annotations, and step summaries to `***`. Outer gates must pipe and sanitize all child output (escaping C0/C1/ANSI CSI/OSC/CR/BiDi bytes and neutralizing `::` / `##[` prefixes).
  2. **`PR_SET_PDEATHSIG(SIGKILL)` is NOT inherited across `fork()`:** Live execution (`support/outer_gate_hardening_probe.rs`) proves a `setsid()` grandchild escapes parent `SIGKILL` under raw `PR_SET_PDEATHSIG` and mutates files `200 ms` later (`pdeathsig_only_grandchild_mutated = true`), whereas `bwrap --unshare-pid --die-with-parent` kills the entire PID namespace (`bwrap_pidns_grandchild_mutated = false`).
  3. **Read-only `/proc` under Landlock closes unprivileged `oom_score_adj` rollback:** Raising `oom_score_adj = 1000` in `pre_exec` before applying Landlock with `/proc` read-only blocks the child from lowering `/proc/self/oom_score_adj` back to its inherited floor (`EACCES = 13`, value remains `1000`).
  4. **Explicit `SIG_IGN` on `SIGPIPE`:** Prevents an adversarial child closing stdin/pipes early from terminating the outer gate with signal 13 (`BrokenPipe` handled cleanly).

## Applicability

This report extends — without duplicating — three companion corpus reports:
- [`bwrap-userns-docker-and-landlock-confinement-on-github-runners`](../bwrap-userns-docker-and-landlock-confinement-on-github-runners/REPORT.md) establishes Ubuntu `24.04`'s `kernel.apparmor_restrict_unprivileged_userns = 1`, the five layers blocking `bwrap` inside stock Docker containers, and Rule #0 Landlock/seccomp availability inside default Docker containers.
- [`ci-happens-before-sinks-outer-gate-taint-latching-and-cross-platform-confinement`](../ci-happens-before-sinks-outer-gate-taint-latching-and-cross-platform-confinement/REPORT.md) establishes GitHub Actions step-vs-job privilege boundaries, happens-before external sinks, and the eight baseline Linux outer-gate subversion vectors (including `PR_SET_DUMPABLE(0)`, inherited FDs, `openat2`, and unprivileged `oom_score_adj` rollback mechanics).
- [`io-uring-async-rings-seccomp-landlock-and-container-path-toctou-isolation`](../io-uring-async-rings-seccomp-landlock-and-container-path-toctou-isolation/REPORT.md) establishes `io_uring` SQE bypass of `seccomp-BPF` and Landlock VFS hook enforcement.

Findings here apply to:
1. **Linux `x86_64` hosts and unprivileged Linux containers** (Docker/Podman/OCI without `--network=none` or `--privileged`) running kernels `>= 5.13` with Landlock enabled (specifically verified live on **Linux `7.1.6`**, Landlock ABI v9, **`bubblewrap 0.12.0`**, and rootless **`podman 5.8.6`** with `crun` + `netavark` hosting an Ubuntu `24.04` `GLIBC 2.39` rootfs). Version-specific Landlock ABI degradations (`v1`–`v3` FS-only, `v4` TCP, `v5` `IOCTL_DEV`, `v6` `SCOPE_ABSTRACT_UNIX_SOCKET` & `SCOPE_SIGNAL`) are noted explicitly.
2. **Rust `1.100.0`** (`rust-lang/rust@0ef1bc386059596dada8fb65b50425aab2ea637a`), **unmodified `google/zerocopy@491825bcdbd10e1357c10658819c148da26a9cdd`**, and **Lean `v4.35.0`** (`leanprover/lean4@eb6cafb7290e8bd5f2937522d8d804f58f02bafc`).
3. **GitHub Actions runners and images** at **`actions/runner@75697f7df6b1104a47f8109b276e38f700fd921f`** and **`actions/runner-images@1937559d16e74ef8152d9c781d2ebafd2501d8b5`**.

## Findings

### 1. Minimal `seccomp-bpf` + Landlock Filter for Full Network and Escape Closure Without `--network=none`

Basis: execution (`support/landlock_seccomp_harness.rs` on host Linux `7.1.6` and inside networked rootless Podman `5.8.6` Ubuntu `24.04` container) + source (`rust-lang/rust@0ef1bc386`, `torvalds/linux` UAPI) + derived

#### 1.1 Exact Filter Architecture (65 cBPF Instructions + Landlock ABI Auto-Negotiation)

The harness installs confinement in strict order before `execvp`:
1. `prctl(PR_SET_DUMPABLE, 0)` (flips `/proc/<pid>/mem` to `root:root 0600`; also set on the outer-gate parent).
2. `close_range(3, u32::MAX, CLOSE_RANGE_CLOEXEC)` (closes all non-stdio inherited FDs atomically on `execve`).
3. `setsid()` (detaches controlling `/dev/tty`, preventing `TIOCSTI` regardless of `dev.tty.legacy_tiocsti`).
4. `prctl(PR_SET_NO_NEW_PRIVS, 1)` (unprivileged prerequisite for both Landlock and `seccomp`).
5. **Landlock ruleset (`landlock_create_ruleset` / `landlock_add_rule` / `landlock_restrict_self`):** Probes host ABI via `LANDLOCK_CREATE_RULESET_VERSION`, sets `handled_access_fs` gated to host ABI (`v1` `0x1FFF`, `v2` `REFER`, `v3` `TRUNCATE`, `v5` `IOCTL_DEV`), sets `handled_access_net = BIND_TCP | CONNECT_TCP` (`0x3`) on ABI `>= 4` with **zero** allowed net rules, and sets `scoped = SCOPE_ABSTRACT_UNIX_SOCKET | SCOPE_SIGNAL` (`0x3`) on ABI `>= 6`. Regular-file allowlist entries are masked to `FILE_ONLY_MASK` (`EXECUTE | WRITE_FILE | READ_FILE | TRUNCATE | IOCTL_DEV`) because directory-only rights cause `EINVAL` on non-directory FDs.
6. **`seccomp(SECCOMP_SET_MODE_FILTER, 0, &prog)` (65 cBPF instructions on `x86_64`):**
   - `seccomp_data.arch != AUDIT_ARCH_X86_64 (0xc000003e)` -> `SECCOMP_RET_KILL_PROCESS` (blocks `i386` `int 0x80` compat syscall-number confusion).
   - `seccomp_data.nr >= 0x40000000` (`__X32_SYSCALL_BIT`) -> `EPERM` (blocks x32 ABI syscall aliasing).
   - `clone3` (`435`) -> **`ENOSYS` (`38`)** (forces glibc/musl `pthread_create` and `posix_spawn` fallback to `clone(2)`).
   - `clone` (`56`) with `arg0 & 0x7e020000 != 0` (`CLONE_NEWNS | CLONE_NEWCGROUP | CLONE_NEWUTS | CLONE_NEWIPC | CLONE_NEWUSER | CLONE_NEWPID | CLONE_NEWNET`) -> `EPERM`; `CLONE_THREAD` (`0x10000`) permitted.
   - `socket` (`41`): in `--socketpair-only` mode, **unconditionally denied (`EPERM`) for all domains**; in default mode, allows only `arg0 == AF_UNIX (1)` with high 32 bits `== 0` and `arg2 (protocol) == 0` (blocking `AF_INET`, `AF_INET6`, `AF_PACKET`, `AF_NETLINK`, `AF_VSOCK`, `IPPROTO_MPTCP (262)`, and all other families).
   - `socketpair` (`53`): allows only `arg0 == AF_UNIX (1)` with high 32 bits `== 0` (anonymous connected IPC pair; zero addressability).
   - `sendto` (`44`) / `sendmmsg` (`307`) with `arg3 & MSG_FASTOPEN (0x20000000) != 0` and `sendmsg` (`46`) with `arg2 & MSG_FASTOPEN != 0` -> `EPERM` (blocks TCP Fast Open data-on-SYN even over any pre-existing FD).
   - `ioctl` (`16`) with `arg1 == TIOCSTI (0x5412)` or `TIOCLINUX (0x541c)` -> `EPERM`.
   - Unconditionally denied (`EPERM`, **not** `KILL_PROCESS`): `io_uring_setup` (`425`), `io_uring_enter` (`426`), `io_uring_register` (`427`), `userfaultfd` (`323`), `ptrace` (`101`), `process_vm_readv` (`310`), `process_vm_writev` (`311`), `bpf` (`321`), `unshare` (`272`), `setns` (`308`), `mount` (`165`), `umount2` (`166`), `pivot_root` (`155`), `open_tree` (`428`), `move_mount` (`429`), `fsopen` (`430`), `fsconfig` (`431`), `fsmount` (`432`), `fspick` (`433`), `mount_setattr` (`442`), and SysV IPC (`shmget` `29`, `shmat` `30`, `semget` `64`, `msgget` `68`).

#### 1.2 Negative Controls: Host vs. Networked Rootless Podman (No `--network=none`)

Inside the networked rootless Podman container (without `--network=none`), unconfined probes first verified `AF_INET` TCP, `AF_INET` UDP, `AF_INET6` TCP, and `AF_NETLINK` all return `OK`. Under the static-linked harness (`landlock_seccomp_harness --self-test`), **every negative control returned identical kernel rejections on both the Linux `7.1.6` host and inside networked rootless Podman:**

| Probe / Vector | Unconfined Networked Podman | Confined Host (`Linux 7.1.6`) | Confined Networked Podman (No `--network=none`) | Enforcement Layer |
| :--- | :--- | :--- | :--- | :--- |
| `std::thread::spawn` (positive) | `Ok(42)` | **`Ok(42)`** | **`Ok(42)`** | `clone3 -> ENOSYS` -> `clone(CLONE_THREAD)` |
| `socketpair(AF_UNIX, SOCK_STREAM)` (positive) | `OK(0)` | **`OK(0)`** | **`OK(0)`** | `seccomp` allowlist |
| Landlock allowed dir write (positive) | `OK` | **`OK`** | **`OK`** | Landlock `PATH_BENEATH` |
| x32 `SYS_getpid \| 0x40000000` | — | **`EPERM (1)`** | **`EPERM (1)`** | `seccomp` `nr >= 0x40000000` |
| `clone3()` direct | — | **`ENOSYS (38)`** | **`ENOSYS (38)`** | `seccomp` `clone3 -> ENOSYS` |
| `socket(AF_INET, SOCK_STREAM)` (TCPv4) | `OK` | **`EPERM (1)`** | **`EPERM (1)`** | `seccomp` `socket` domain check |
| `socket(AF_INET6, SOCK_STREAM)` (TCPv6) | `OK` | **`EPERM (1)`** | **`EPERM (1)`** | `seccomp` `socket` domain check |
| `socket(AF_INET, SOCK_DGRAM)` (UDP/DNS) | `OK` | **`EPERM (1)`** | **`EPERM (1)`** | `seccomp` `socket` domain check |
| `socket(AF_INET, SOCK_RAW, IPPROTO_ICMP)` | — | **`EPERM (1)`** | **`EPERM (1)`** | `seccomp` `socket` domain check |
| `socket(AF_PACKET, SOCK_RAW)` | — | **`EPERM (1)`** | **`EPERM (1)`** | `seccomp` `socket` domain check |
| `socket(AF_INET, SOCK_STREAM, IPPROTO_MPTCP)` | — | **`EPERM (1)`** | **`EPERM (1)`** | `seccomp` `socket` domain/proto |
| `socket(AF_NETLINK, SOCK_RAW, NETLINK_ROUTE)` | `OK` | **`EPERM (1)`** | **`EPERM (1)`** | `seccomp` `socket` domain check |
| `socket(AF_VSOCK, SOCK_STREAM)` | — | **`EPERM (1)`** | **`EPERM (1)`** | `seccomp` `socket` domain check |
| `sendto` / `sendmsg` / `sendmmsg` (`MSG_FASTOPEN`) | — | **`EPERM (1)`** (all 3) | **`EPERM (1)`** (all 3) | `seccomp` flag bitmask `0x20000000` |
| Abstract Unix socket `connect("\0...")` to parent | — | **`EPERM (1)`** | **`EPERM (1)`** | Landlock ABI v6 `SCOPE_ABSTRACT_UNIX_SOCKET` (or `socket` deny) |
| `io_uring_setup` / `userfaultfd` / `bpf` | — | **`EPERM (1)`** (all 3) | **`EPERM (1)`** (all 3) | `seccomp` denylist |
| `unshare(CLONE_NEWUSER)` / `clone(CLONE_NEWUSER)` | — | **`EPERM (1)`** (both) | **`EPERM (1)`** (both) | `seccomp` denylist + `CLONE_NEW_MASK` |
| `ioctl(TIOCSTI)` / `ioctl(TIOCLINUX)` | — | **`EPERM (1)`** (both) | **`EPERM (1)`** (both) | `seccomp` `ioctl` request filter |
| `shmget` / `msgget` | — | **`EPERM (1)`** (both) | **`EPERM (1)`** (both) | `seccomp` SysV IPC denylist |
| `ptrace(PTRACE_ATTACH, ppid)` / `process_vm_readv` | — | **`EPERM (1)`** (both) | **`EPERM (1)`** (both) | `seccomp` + `PR_SET_DUMPABLE=0` |
| `open("/proc/<ppid>/mem")` | — | **`EACCES (13)`** | **`EACCES (13)`** | `PR_SET_DUMPABLE=0` + Landlock FS |
| `kill(ppid, SIGUSR1)` | — | **`EPERM (1)`** (`0` received) | **`EPERM (1)`** (`0` received) | Landlock ABI v6 `SCOPE_SIGNAL` |
| Out-of-allowlist canary file read | — | **`EACCES (13)`** | **`EACCES (13)`** | Landlock FS allowlist |

A standalone control (`clone3 -> EPERM` vs. `clone3 -> ENOSYS`) confirmed that returning `EPERM` on `clone3` breaks `std::thread::Builder::new().spawn` immediately (`ERR(PermissionDenied, os=Some(1))`), whereas returning `ENOSYS` succeeds (`OK(42)`).

#### 1.3 Positive Controls & Internal Syscall Census: Unmodified `google/zerocopy` and Lean `v4.35.0`

Running `strace -f -e trace=socket,socketpair,connect,clone3,io_uring_setup` alongside live execution under three socket-policy modes produced two decisive findings for real toolchains:

| Workload | Observed Internal Syscalls (`strace -f`) | Default (`AF_UNIX` `socket` + `socketpair`) | `--socketpair-only` (ALL `socket()` denied; only `socketpair(AF_UNIX)`) | `--deny-all-sockets` (ALL `socket()` + `socketpair()` denied) |
| :--- | :--- | :--- | :--- | :--- |
| **Unmodified `google/zerocopy@491825bcdb`** (`cargo +1.100.0 check --features derive --offline`, runs `build.rs` + `proc-macro2`/`quote`/`syn`/`zerocopy-derive`) | `0` `socket()`, `0` `connect()`, `0` `AF_NETLINK`, `0` `io_uring_setup`; **`13` `socketpair(AF_UNIX, SOCK_SEQPACKET\|SOCK_CLOEXEC, 0)`**; `clone3(CLONE_THREAD\|...)` + `clone3(CLONE_VM\|CLONE_VFORK\|CLONE_CLEAR_SIGHAND)` | **`rc = 0`** (`5.09 s`) | **`rc = 0`** (`5.89 s`) | **`rc = 101` FAIL** (`could not execute process rustc (never executed): Operation not permitted (os error 1)`) |
| **Lean `v4.35.0`** (`lean -o probe.olean` with `Task.spawn` multithreading, `omega`, `native_decide`) | `0` `socket()`, `0` `socketpair()`, `0` `connect()`, `0` `AF_NETLINK`; **`2` `io_uring_setup` (`64, SQPOLL` and `256, flags=0`)**; `8` `clone3(CLONE_THREAD\|...)` | **`rc = 0`** (`(610, 987)`) | **`rc = 0`** | **`rc = 0`** (`(610, 987)`) |

**Root-cause source verification (`rust-lang/rust@0ef1bc386`):** In `library/std/src/sys/process/unix/unix.rs:77-78`, whenever `posix_spawn` is bypassed on Linux (e.g., Cargo configuring `current_dir`, environment/FD hooks, or `pidfd`), `std::process::Command::spawn` unconditionally executes:
```rust
#[cfg(target_os = "linux")]
let (input, output) = sys::net::Socket::new_pair(libc::AF_UNIX, libc::SOCK_SEQPACKET)?;
```
This establishes a clean, strictly tighter policy: **unconditionally deny `SYS_socket` across all address families and permit only `SYS_socketpair(AF_UNIX)`**. Because `socketpair(2)` creates an anonymous, already-connected pair that cannot be bound or connected to any abstract, filesystem, or network endpoint, `--socketpair-only` closes abstract Unix sockets and host Unix daemons even on Linux `< 6.12` (Landlock ABI v4) while preserving full `cargo`/`rustc`/`build.rs`/proc-macro and Lean 4 compatibility. Equally critical: `io_uring_setup` **must** return `EPERM` (or `ENOSYS`), never `SECCOMP_RET_KILL_PROCESS`, because Lean `v4.35.0`'s bundled `libuv` probes `io_uring_setup` unconditionally during runtime initialization and relies on error fallback to `epoll`.

---

### 2. Startup Latency, Rootless Podman on `ubuntu-24.04`, and GitHub Actions `container:` Realities

Basis: execution (`support/bench_sandbox_startup.py`, adversarial `build.rs` PoC) + source (`actions/runner@75697f7d`, `actions/runner-images@1937559d`, `actions/toolkit@0c3a9c33`) + documentation

#### 2.1 Per-Invocation Startup Latency Benchmark (`Linux 7.1.6 x86_64`)

| Mechanism | Samples (`n`) | Min | Median | P95 | Max | Relative to Landlock+seccomp |
| :--- | ---: | ---: | ---: | ---: | ---: | ---: |
| Direct `/bin/true` | 15 | `0.70 ms` | `0.82 ms` | `2.36 ms` | `2.36 ms` | `0.38x` |
| **Landlock + `seccomp-bpf` (`landlock_seccomp_harness`)** | 15 | `1.98 ms` | **`2.18 ms`** | `2.30 ms` | `2.30 ms` | **`1.0x`** (`+1.36 ms` overhead) |
| **`bwrap --unshare-all --new-session --die-with-parent`** (`0.12.0`) | 15 | `7.75 ms` | **`8.49 ms`** | `9.53 ms` | `9.53 ms` | **`3.9x`** |
| **Rootless `podman run --rm --network=none --read-only`** (`5.8.6`, `crun`, local Ubuntu image) | 10 | `205.85 ms` | **`247.23 ms`** | `290.41 ms` | `290.41 ms` | **`113.4x`** (`29.1x` slower than `bwrap`) |

#### 2.2 Rootless Podman on GitHub-Hosted `ubuntu-24.04` Runners

Inspecting `actions/runner-images@1937559d` (`images/ubuntu/Ubuntu2404-Readme.md`, `images/ubuntu/scripts/build/install-container-tools.sh`, and `images/ubuntu/scripts/tests/Tools.Tests.ps1:317-357`):
- `ubuntu-24.04` preinstalls Ubuntu's packaged **`/usr/bin/podman` (`4.9.3`)**, `buildah` (`1.33.7`), and `skopeo` (`1.13.3`) alongside Ubuntu `apparmor`'s `/etc/apparmor.d/podman` and `/etc/apparmor.d/crun` profiles.
- However, `install-container-tools.sh` runs image-build validation (`Tools.Tests.ps1`) as **`root`**, not as the unprivileged `runner` user, and neither `install-container-tools.sh` nor `configure-system.sh` pre-provisions `/etc/subuid` or `/etc/subgid` ranges for `runner`. On `ubuntu-24.04`, workflows invoking rootless `podman run` frequently require configuring `/etc/subuid`/`/etc/subgid` (plus `podman system migrate`) or lowering `kernel.apparmor_restrict_unprivileged_userns=0` whenever helper binaries (`rootlesskit`, custom `crun`/`pasta`, or non-`/usr/bin` paths) lack path-matching AppArmor profiles. (Ubuntu `26.04` additionally required an explicit in-place patch to `/etc/apparmor.d/usr.bin.pasta` in `install-container-tools.sh` for `signal (receive) set=(term) peer=podman,` to let rootless Podman tear down `pasta`.)
- Combined with its **`~247 ms`** per-invocation latency (vs. `2.18 ms` for Landlock+seccomp and `8.49 ms` for `bwrap`), rootless Podman is viable as a coarse outer phase boundary when preconfigured, but unsuitable as a fine-grained per-`rustc` wrapper.

#### 2.3 GitHub Actions `container:` Jobs, `options: --read-only`, Artifact Integrity, and Co-Resident `build.rs` Forgery

1. **`container:` cannot mount `$GITHUB_WORKSPACE` read-only (`actions/runner@75697f7d`):**
   - `ContainerOperationProvider.cs:293-327` (`MountWellKnownDirectories`) unconditionally appends read-write `MountVolume` entries (`ReadOnly = false`) for `WellKnownDirectory.Work` (`/__w`, containing `$GITHUB_WORKSPACE`), `Temp`, `Actions`, `Tools`, `/github/home`, and `/github/workflow` (only `Externals` sets `readOnly: true` on Linux/macOS).
   - `DockerCommandManager.cs:115-169` (`DockerCreate`) emits `container.ContainerCreateOptions` (L132) verbatim *before* appending the `-v` mounts from `MountVolumes` (L154-169) and unconditionally adds `--network github_network_<guid>` (L122).
   - Consequently, passing `options: --read-only` makes only the container's overlayfs `/` read-only: **`$GITHUB_WORKSPACE` (`/__w/...`), `/__w/_temp`, and `/github/home` remain read-write**, passing a duplicate `-v ...:/__w:ro` conflicts with Docker's duplicate mount-point check, and omitting `--tmpfs /tmp` breaks standard actions/compilers writing to `/tmp`.
2. **Cross-job `actions/upload-artifact@v4` / `download-artifact@v4` integrity:** As established in sibling report `ci-happens-before-sinks-outer-gate-taint-latching-and-cross-platform-confinement` (§2.1), `upload-artifact@v4` blocks in-place append (`409 Conflict`), but `@actions/artifact`'s `deleteArtifactInternal` authenticates with the run-scoped `ACTIONS_RUNTIME_TOKEN` (`Actions.Results:<runId>:<jobId>`), not `GITHUB_TOKEN`, so downstream untrusted jobs in the same workflow run cannot be assumed unable to invoke `DeleteArtifact`/`overwrite: true` unless verified or cross-checked via a cryptographic digest carried through an immutable job `outputs:` / external witness.
3. **Live PoC: Co-resident `build.rs` + MIR capture forgery without per-subprocess isolation:** Running `cargo +1.100.0 check --offline` on a crate whose `build.rs` shares filesystem write access with the `RUSTC_WRAPPER` capture output directory (`CAPTURE_OUT_DIR`) allowed `build.rs` to plant/overwrite `mir_capture.json` with `{"fn":"critical_check","mir_ops":[],"forged_by":"build.rs"}` while leaving `src/lib.rs`'s SHA-256 hash 100% identical before and after the build (`7b7b42831e5825781fde88de5317c988caeee3cc6da2cf5211e296eba0971f6b`). Even when `RUSTC_WRAPPER` overwrites output on `rustc` exit, a co-resident `build.rs` without PID/FS isolation can spawn a `setsid()` background mutator (Section 3.2) to replace the capture file *after* `rustc` completes. Closing this requires either isolating `build.rs` from the capture output directory via per-subprocess Landlock/bwrap OR splitting untrusted build-script execution and trusted capture/verification across separate jobs/sandboxes with content-hashed handoff.

---

### 3. Outer-Gate In-Band Log, TTY, Signal, Surviving-Grandchild, and OOM Hardening

Basis: source (`actions/runner@75697f7d`) + execution (`support/outer_gate_hardening_probe.rs` on Linux `7.1.6`, `bwrap 0.12.0`) + derived

#### 3.1 Job-Wide `::add-mask::TAINTED` Poisoning in `actions/runner`

Inspecting `actions/runner@75697f7d`:
- `ActionCommandManager.cs:60-150` parses every stdout line through `ActionCommand.TryParseV2` (`::command::data`) and `ActionCommand.TryParse` (`##[command]data`).
- `AddMaskCommandExtension` (`ActionCommandManager.cs:420-450`) sets `OmitEcho => true` (so the attacker's raw `::add-mask::TAINTED` line never appears in logs; only `::add-mask::***` if command echoing is enabled) and calls `HostContext.SecretMasker.AddValue(command.Data)` (plus each `\r`/`\n`-split trimmed line).
- `HostContext.SecretMasker` (`src/Runner.Common/HostContext.cs:141-210`, `src/Sdk/DTLogging/Logging/SecretMasker.cs`) is a **process-wide (`Runner.Worker`) singleton lasting the entire job**, never reset between steps.
- Every subsequent `ExecutionContext.Write` (`ExecutionContext.cs:1101-1109`), `AddIssue` (`L812`), and `CreateStepSummaryCommand` (`FileCommandManager.cs:256-285`) runs `HostContext.SecretMasker.MaskSecrets(...)`, **silently rewriting any later trusted outer-gate `TAINTED` banner, error annotation, or step summary line to `***`**.

#### 3.2 Empirical Verification of Rust Outer-Gate Defenses (`support/outer_gate_hardening_probe.rs`)

| Attack Vector | Naive Outer-Gate Behavior | Hardened Outer-Gate Defense | Live Probe Result (`Linux 7.1.6`) |
| :--- | :--- | :--- | :--- |
| **`::add-mask::TAINTED`, `##[add-mask]TAINTED`, ANSI CSI/OSC (`\x1b[2K\x1b[1A\r`), BiDi** | Registers job-wide secret mask in `Runner.Worker` or erases prior terminal lines to spoof `VERIFIED_OK`. | Capture child `stdout`/`stderr` over pipes (never inherit TTY/CI stdout directly); escape all C0 (`< 0x20`), DEL (`0x7f`), C1 (`0x80..=0x9f`), and BiDi overrides (`U+202A..202E`, `U+2066..2069`) as `\u{xxxx}`, and prefix lines starting (after whitespace) with `::` or `##[` (e.g., `[child] `). | `inband_sanitization_ok=true` (all 4 payloads neutralized: `[child] ::add-mask::TAINTED`, `[child]   ##[add-mask]TAINTED`, `\u{001b}[2K\u{001b}[1A\u{000d}VERIFIED_OK`, `\u{001b}]0;spoofed-title\u{0007}normal`). |
| **Child closes pipe / floods to kill outer gate via `SIGPIPE`** | Default `SIGPIPE` disposition terminates outer gate with signal 13 before writing final status/receipt. | Install `signal(SIGPIPE, SIG_IGN)` at outer-gate startup and handle `ErrorKind::BrokenPipe` explicitly. | `sigpipe_survived_epipe=BrokenPipe` (256 KiB write to closed child pipe returned `BrokenPipe` without crashing). |
| **Surviving `setsid()` grandchild daemon outliving parent `SIGKILL`** | **`PR_SET_PDEATHSIG(SIGKILL)` is NOT inherited across `fork()`.** A direct child with `PR_SET_PDEATHSIG` dies when its parent is `SIGKILL`ed, but a grandchild that called `setsid()` is reparented to PID 1 with `pdeathsig == 0` and mutates workspace files `200 ms` later! | Run untrusted subtrees inside a **PID namespace** (`bwrap --unshare-pid --new-session --die-with-parent`, where PID 1 exit causes the kernel to `SIGKILL` every process in the namespace) OR a dedicated delegated **cgroup v2** leaf torn down via `cgroup.kill`. | **`pdeathsig_only_grandchild_mutated=true`** vs. **`bwrap_pidns_grandchild_mutated=false`**. |
| **Unprivileged `oom_score_adj = 1000` rollback** | Without `CAP_SYS_RESOURCE`, writing `1000` to `/proc/self/oom_score_adj` does not raise `oom_score_adj_min`, so an unconfined child resets it back to `200`. | Write `1000` in `pre_exec` **and** apply Landlock with `/proc` read-only (never granting write access to `/proc`), denying subsequent child writes to `/proc/self/oom_score_adj`. (Pair with cgroup v2 `memory.max` + `memory.oom.group=1` when available.) | `oom_landlock_observed=1000`, `lower_to_200_res=ERR(PermissionDenied, os=Some(13))`, **`after=1000`**. |

## Boundaries

- **Live GitHub Actions `ubuntu-24.04` execution of rootless Podman (`not examined` dynamically on GitHub infrastructure):** Local rootless Podman (`5.8.6`, `crun`, `netavark`) ran live on Debian Linux `7.1.6`; GitHub-hosted `ubuntu-24.04` runner behavior (`podman 4.9.3`, `/etc/subuid` absence, AppArmor userns) is established from `actions/runner-images@1937559d` source and Ubuntu `24.04` AppArmor documentation rather than a live GitHub Actions workflow run.
- **Landlock ABI `< 6` (e.g., stock Ubuntu `24.04` Linux `6.8` ABI v4) signal isolation (`known not to apply` to Landlock alone):** On kernels `< 6.12`, `LANDLOCK_SCOPE_SIGNAL` and `LANDLOCK_SCOPE_ABSTRACT_UNIX_SOCKET` are absent. While `--socketpair-only` closes abstract Unix sockets via `seccomp-bpf` regardless of kernel version, blocking `kill(ppid)` without ABI v6 requires either `bwrap --unshare-pid` or denying `kill`/`tgkill`/`tkill`/`pidfd_send_signal` in `seccomp` (which may interfere with runtimes that send intra-process signals via `tgkill`).
- **Non-`x86_64` architectures (`not examined` dynamically):** The cBPF offsets and syscall numbers in `support/landlock_seccomp_harness.rs` target `AUDIT_ARCH_X86_64`. Porting to `AUDIT_ARCH_AARCH64` (`0xc00000b7`) requires swapping to the `asm-generic` syscall table (`clone3=435`, `socket=198`, `socketpair=199`, `sendto=206`, `sendmsg=211`, `sendmmsg=269`, `ioctl=29`, `clone=220`, `io_uring_setup=425`, etc.).
- **Shared-kernel threat model (`unsupported`):** Neither Landlock + `seccomp-bpf` nor `bwrap` nor rootless Podman protects against Linux kernel privilege-escalation CVEs or speculative side channels when untrusted code shares the host kernel with secrets; separate ephemeral VMs (separate CI jobs) remain required for that threat model.

## Evidence

All live measurements and upstream source inspections were conducted on `2026-12-11` on Linux `7.1.6` (`x86_64`, Landlock ABI v9, `bubblewrap 0.12.0`, `podman 5.8.6`, `rustc 1.100.0`, `Lean 4.35.0`):

- **Preserved runnable probes in `support/`:**
  - `support/landlock_seccomp_harness.rs`: compiled with `rustc -O` (and `-C target-feature=+crt-static` for container execution). Verified identical 100% negative-control rejection (`landlock_abi=9`, `seccomp_bpf_insns=65`, `child_exit_status=Some(0)`, `parent_received_sigusr1=0`) on both host Linux `7.1.6` and inside networked rootless Podman (`docker.io/library/ubuntu` Ubuntu GLIBC `2.39`, without `--network=none`). Verified positive controls on unmodified `google/zerocopy@491825bcdbd10e1357c10658819c148da26a9cdd` (`cargo +1.100.0 check --features derive --offline`: `rc=0` in `5.09 s` default and `5.89 s` `--socketpair-only`; `rc=101` under `--deny-all-sockets`) and `leanprover/lean4@eb6cafb7290e8bd5f2937522d8d804f58f02bafc` (`v4.35.0`, `rc=0` under both default and `--deny-all-sockets`).
  - `support/outer_gate_hardening_probe.rs`: verified `inband_sanitization_ok=true`, `sigpipe_survived_epipe=BrokenPipe`, `pdeathsig_only_grandchild_mutated=true` vs. `bwrap_pidns_grandchild_mutated=false`, and `oom_landlock_observed=1000` -> `lower_to_200_res=ERR(PermissionDenied, os=Some(13))`, `after=1000`.
  - `support/bench_sandbox_startup.py`: measured `direct` (`0.82 ms`), `landlock_seccomp` (`2.18 ms`), `bwrap` (`8.49 ms`), and rootless `podman` (`247.23 ms`).
- **Upstream source pins:**
  - `rust-lang/rust@0ef1bc386059596dada8fb65b50425aab2ea637a`: `library/std/src/sys/process/unix/unix.rs:77-78,133,159` (`Socket::new_pair(AF_UNIX, SOCK_SEQPACKET)` on Linux `Command::spawn`).
  - `actions/runner@75697f7df6b1104a47f8109b276e38f700fd921f`: `src/Runner.Worker/ActionCommandManager.cs:60-150,420-450` (`AddMaskCommandExtension`, `OmitEcho = true`, `HostContext.SecretMasker.AddValue`); `src/Runner.Common/HostContext.cs:141-210` (job-wide `SecretMasker`); `src/Runner.Worker/ExecutionContext.cs:812,1101-1109` (`MaskSecrets`); `src/Runner.Worker/ContainerOperationProvider.cs:293-327` (`MountWellKnownDirectories`); `src/Runner.Worker/Container/DockerCommandManager.cs:115-169` (`DockerCreate`).
  - `actions/runner-images@1937559d16e74ef8152d9c781d2ebafd2501d8b5`: `images/ubuntu/Ubuntu2404-Readme.md` (Podman `4.9.3`, kernel `7.0.0-1020-azure`), `images/ubuntu/scripts/build/install-container-tools.sh`, `images/ubuntu/scripts/tests/Tools.Tests.ps1:317-357`.

## Revalidation

1. **Re-run the Landlock + `seccomp-bpf` negative-control suite** on any target Linux `x86_64` host or networked OCI container (without `--network=none`):
   ```bash
   rustc -O -C target-feature=+crt-static support/landlock_seccomp_harness.rs -o /tmp/ll_harness
   /tmp/ll_harness --self-test
   ```
   Verify `pos_std_thread_spawn=Ok(42)`, `pos_af_unix_socketpair=OK(rc=0)`, `parent_received_sigusr1=0`, and every `neg_*` line returns `ERR(EPERM=1)`, `ERR(ENOSYS=38)` (for `clone3`), or `ERR(EACCES=13)` (for `/proc/<ppid>/mem` and Landlock forbidden read).
2. **Re-run positive controls on Cargo + `rustc` and Lean 4** under `--socketpair-only`:
   ```bash
   /tmp/ll_harness --std-sys-ro --socketpair-only --ro "$RUSTUP_HOME" --ro "$CARGO_HOME" --ro "$REPO" --rw /tmp/target --rw /tmp/scratch -- env CARGO_TARGET_DIR=/tmp/target TMPDIR=/tmp/scratch cargo check --offline
   ```
   Confirm `rc = 0`. If a future Rust/Lean release fails, run `strace -f -e trace=socket,socketpair,connect,clone3,io_uring_setup` to identify newly introduced runtime syscalls.
3. **Re-run outer-gate hardening and latency probes:**
   ```bash
   rustc -O support/outer_gate_hardening_probe.rs -o /tmp/og_probe
   /tmp/og_probe /tmp/ll_harness
   python3 support/bench_sandbox_startup.py --harness /tmp/ll_harness
   ```
4. **Check `actions/runner` drift:** Diff `ActionCommandManager.cs` (`AddMaskCommandExtension`) and `ContainerOperationProvider.cs` (`MountWellKnownDirectories`) against `actions/runner@75697f7df6b1104a47f8109b276e38f700fd921f`.
