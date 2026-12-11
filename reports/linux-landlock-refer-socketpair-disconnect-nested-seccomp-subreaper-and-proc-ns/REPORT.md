# Linux Landlock `FS_REFER` ABI v6–v9 Rights Matrix, `socketpair` Disconnect & `memfd` Sealing Physics, 2-Layer Nested `seccomp-bpf` + Subreaper Composition, and Zero-`bwrap` Namespace `/proc` Remounts

## Summary

Empirical probing on Linux `7.1.6` (`x86_64`, Landlock ABI v9, `errata = 0x7`) with `rustc`/`cargo` `1.102.0-nightly`, `gcc 15.2.0`, GNU `ar 2.47`, `ld.lld`, Lean `v4.35.0` (`lean`, `leanexport 3.1.0`, `con-ron`), and rootless `podman 5.8.6` (`crun`) establishes four operational invariants for Linux build-and-verification confinement:

1. **`LANDLOCK_ACCESS_FS_REFER` (`1ULL << 13`) is mandatory on writable build trees for `rustc` library emission across Landlock ABI v6–v9, while preserving strict cross-directory non-escalation:**
   - Even when omitted from `handled_access_fs` (`0x1dfff`), `LANDLOCK_ACCESS_FS_REFER` is implicitly denied by the kernel. Omitting `REFER` on `target/` causes `rustc --crate-type=lib` and `cargo build --offline --locked` on library crates to abort (`rc = 1` / `101`) with `EXDEV (18)` (`Invalid cross-device link`) on `rename("<out>/.tmpXXXXXX.temp-archive/tmp.a", "<out>/lib*.rlib")` and `rename("<out>/rmetaXXXXXX/full.rmeta", "<out>/lib*.rmeta")`, while same-directory `rename()` (`rustc` binaries, `ld.lld`, `lean -o`) succeeds.
   - Granting `REFER` strictly on writable directories (`target/`, `OUT_DIR`, `TMPDIR`) fixes all tested toolchains across ABI v6–v9 (including ABI v7 audit flags and ABI v8 `LANDLOCK_RESTRICT_SELF_TSYNC`) while negative controls confirm that cross-directory `rename()`/`link()` into or out of read-only source directories (`src/`), non-`REFER` sibling writable directories, or unmentioned paths still fails (`EACCES` or `EXDEV`). Moving from a non-`EXECUTE` `TMPDIR` into an `EXECUTE`-enabled `target/` also fails with `EXDEV (18)` due to Landlock's non-privilege-escalation rule.
2. **`SOCK_STREAM` and `SOCK_SEQPACKET` `socketpair(AF_UNIX)` endpoints are strictly immune to Landlock ABI v8 pathname-socket escape, whereas `SOCK_DGRAM` escapes via five paths; `arg1 & 0xFF` BPF masking and `F_SEAL_WRITE` (never `F_SEAL_FUTURE_WRITE`) are mandatory:**
   - Under Landlock ABI v8 (`RESOLVE_UNIX` absent), a `SOCK_DGRAM` `socketpair` endpoint escapes to outside-sandbox pathname Unix sockets via direct `sendto()`, direct `connect()`, `connect(AF_UNSPEC)` disconnect + `connect()`, and post-disconnect `sendto()`. Both `SOCK_STREAM` (`sendto` -> `EISCONN`, `connect(AF_UNSPEC)` -> `EINVAL`) and `SOCK_SEQPACKET` (`connect(AF_UNSPEC)` -> `EINVAL`; `sendto` ignores `msg_name` and delivers strictly to its paired peer `sp[1]`) deliver zero bytes to outside servers.
   - After peer `SIGKILL`, `SOCK_DGRAM` returns neither `POLLHUP` nor EOF (blocking `recv` hangs indefinitely), while `SOCK_STREAM` and `SOCK_SEQPACKET` immediately signal `POLLIN | POLLHUP` and `recv() == 0`. Default `SOCK_SEQPACKET` caps single messages at `212,960 B` (`wmem_default - 32`; `212,961 B` -> `EMSGSIZE`), scaling to `4,263,616 B` after `setsockopt(SO_SNDBUF, wmem_max=4194304)`, and short reads silently truncate unless `recvmsg()` inspects `MSG_TRUNC` (or `recv(..., MSG_PEEK | MSG_TRUNC)`).
   - A 17-instruction `seccomp-bpf` filter masking `arg1 & 0xFF` (stripping `SOCK_CLOEXEC | SOCK_NONBLOCK`) rejects `SOCK_DGRAM | SOCK_CLOEXEC` with `EPERM` (which an unmasked `BPF_JEQ SOCK_DGRAM` misses) while allowing `std::process::Command::spawn`, `cargo`, `rustc`, `cc`, `lean v4.35.0`, and `con-ron` to succeed cleanly.
   - Over `memfd_create` + `SCM_RIGHTS`, `F_SEAL_FUTURE_WRITE | F_SEAL_SEAL` succeeds even while a child retains an active `MAP_SHARED | PROT_WRITE` mapping, allowing post-verification silent mutation (`TOCTOU_SUCCEEDED=1`); `F_SEAL_WRITE` fails closed with `EBUSY (16)` whenever any writable mapping exists anywhere, and once applied blocks subsequent `pwrite()` and `mmap(PROT_WRITE)` with `EPERM (1)` even if the child still holds an `O_RDWR` descriptor.
3. **2-layer nested `seccomp-bpf` + `PR_SET_CHILD_SUBREAPER` eliminates inherited reaping deadlocks while trapping double-fork `setsid()` and `CLONE_PARENT` escapes:**
   - Placing Landlock `LANDLOCK_SCOPE_SIGNAL` and outer syscall restrictions (without `kill`/`setpgid`/`setsid` denial) in the outer `cargo` layer lets a nested supervisor call `prctl(PR_SET_CHILD_SUBREAPER, 1)`, place its leaf in a dedicated PGID (`setpgid(0, 0)`), and stack a stricter inner `seccomp-bpf` (`kill`/`tkill`/`tgkill`/`rt_sigqueueinfo`/`rt_tgsigqueueinfo`/`pidfd_{open,send_signal}`/`setpgid`/`setsid`/`clone(CLONE_PARENT)` -> `EPERM`) solely on the leaf. The supervisor cannot signal the outer gate (`EPERM`), yet reaps double-forked grandchildren via `kill(-child_pgid, SIGKILL)` (`OK(0)`, zero `EPERM`) + bounded `waitpid(-1, WNOHANG)` until `ECHILD` in `2 ms` with zero late writes.
   - Omitting the `seccomp_data.arch == AUDIT_ARCH_X86_64` guard lets `ia32` `int $0x80` (`nr = 66`, `i386 __NR_setsid`) bypass an `x86_64` `__NR_setsid` filter live on Linux `7.1.6`; checking `arch` (`SECCOMP_RET_KILL_PROCESS` -> `SIGSYS (31)`) and `nr < 0x40000000` (`EPERM`) closes both `ia32` and `x32`. Separately, in multi-threaded Rust, `PR_SET_PDEATHSIG(SIGKILL)` binds to the spawning OS thread rather than the parent process: returning from a `std::thread::spawn` worker immediately `SIGKILL`s the live child even while `main` waits on it.
4. **Standalone `CLONE_NEWUSER | CLONE_NEWPID | CLONE_NEWNET | CLONE_NEWNS` + fresh `/proc` remount runs the complete Rust + Lean 4 toolchain without `bwrap`, but fails closed (`EPERM`) inside default OCI containers due to `MNT_LOCKED` `/proc/*` overmounts:**
   - A 340-line C launcher entering `USER|PID|NET|NS`, mounting a fresh `proc` after `fork()`, and executing `pivot_root` into a minimal 9-entry read-only bind-mount table (requiring `/etc/alternatives` on Debian/Ubuntu for default `cc`, unless `-C linker=gcc` is passed) yields `pid=1`, `net_ifaces=1(lo)`, working `/proc/self/exe` and `/proc/1/exe`, and `rc = 0` across `lean v4.35.0`, `leanexport 3.1.0`, `con-ron`, `rustc +nightly`, and `cargo +nightly`.
   - When an outer namespace or container runtime (verified both via direct `/proc/uptime` bind-overmount and live rootless `podman 5.8.6` `crun`, which applies 10 `/proc/*` overmounts including `/proc/kcore`, `/proc/keys`, `/proc/timer_list`, `/proc/interrupts`, `/proc/acpi`, `/proc/sys`) masks any `/proc/*` entry, Linux's `mount_too_revealing()` / `MNT_LOCKED` check rejects nested `mount("proc", ...)` with `EPERM (1)`. Passing `podman run --security-opt unmask=ALL` removes the overmounts and restores nested `mount("proc")` (`rc = 0`).

## Applicability

This report extends — without duplicating — two companion corpus reports:
- [`linux-confinement-syscalls-aarch64-and-github-azure-runner-physics`](../linux-confinement-syscalls-aarch64-and-github-azure-runner-physics/REPORT.md) establishes the Linux `v6.8`–`v7.1` Landlock ABI progression, ABI v9 `LANDLOCK_ACCESS_FS_RESOLVE_UNIX`, Cargo FD inheritance, same-UID interference matrix (`prlimit64`, `SIGIO`, `io_uring`, shared OFD erasure, `oom_score_adj`), `aarch64` syscall parity, and GitHub Azure `7.0` runner physics.
- [`glibc243-static-pie-rust-lld-thin-archives-nested-seccomp-and-lean435-expr-eqv-traps`](../glibc243-static-pie-rust-lld-thin-archives-nested-seccomp-and-lean435-expr-eqv-traps/REPORT.md) documents the baseline outer-`kill(arg0 <= 0)` reaping failure and ABI v8 `SOCK_DGRAM` escape symptom that this report resolves with complete kernel semantics, exact BPF bytecode, and verified multi-layer compositions.

Findings apply to:
1. **Linux `x86_64` kernels supporting Landlock ABI v6–v9 (`6.12`–`7.1+`)**, `seccomp-bpf`, `memfd_create` sealing, and unprivileged user/PID/net/mount namespaces. All live measurements were executed on **Linux `7.1.6` (`x86_64`, Landlock ABI v9, `errata = 0x7`, `CONFIG_IA32_EMULATION=y`, `CONFIG_X86_X32_ABI` disabled, `net.core.wmem_default = 212992`, `net.core.wmem_max = 4194304`)**. Emulation of ABI v6, v7, and v8 on a v9 kernel accurately models handled bitmasks and restrict flags (`LOG_*`, `TSYNC`), while omitting `LANDLOCK_ACCESS_FS_RESOLVE_UNIX` matches ABI v8 (`7.0.0-1020-azure`) behavior.
2. **Unmodified toolchains:** `rustc 1.102.0-nightly (3ef0c22cd)` + `cargo 1.102.0-nightly (c07ac2c4d)`, `gcc 15.2.0`, GNU `ar 2.47`, `ld.lld` (bundled with Lean `v4.35.0`), and Lean `v4.35.0 (eb6cafb7)` (`lean`, `leanexport 3.1.0`, `con-ron`).
3. **Containerized nested-namespace hosts:** Rootless `podman 5.8.6` using `crun` on Debian/Ubuntu-style `/usr`-merged filesystems (where `/usr/bin/cc` routes through `/etc/alternatives/cc`).

## Findings

### 1. `LANDLOCK_ACCESS_FS_REFER` Semantics and Complete Landlock ABI v6–v9 Rights Matrix

Basis: `normative` (`/usr/include/linux/landlock.h` kernel UAPI) + `execution` (`support/probe_landlock_refer_matrix.c` and real toolchain runs on Linux `7.1.6`).

#### 1.1 Host ABI Query, ABI v6–v9 Feature Flags, and `TSYNC`

Calling `landlock_create_ruleset(NULL, 0, LANDLOCK_CREATE_RULESET_VERSION)` and `LANDLOCK_CREATE_RULESET_ERRATA` on Linux `7.1.6` returns **`ABI = 9`**, **`errata = 0x7`**.

| Landlock ABI | Linux Release | `handled_access_fs` Max Mask | `handled_access_net` | `scoped` | `landlock_restrict_self()` Flags Added |
| :---: | :--- | :--- | :---: | :---: | :--- |
| **v6** | `6.12` | `0x0FFFF` (bits `0..15`) | `0x3` | `0x3` (`ABSTRACT_UNIX_SOCKET \| SIGNAL`) | `0` |
| **v7** | `6.15` | `0x0FFFF` (bits `0..15`) | `0x3` | `0x3` | `LOG_SAME_EXEC_OFF` (`1<<0`), `LOG_NEW_EXEC_ON` (`1<<1`), `LOG_SUBDOMAINS_OFF` (`1<<2`) |
| **v8** | `7.0` (GitHub Azure `7.0`) | `0x0FFFF` (bits `0..15`) | `0x3` | `0x3` | `LANDLOCK_RESTRICT_SELF_TSYNC` (`1<<3`) |
| **v9** | `7.1` (`7.1.6` host) | `0x1FFFF` (adds bit `16`: `RESOLVE_UNIX`) | `0x3` | `0x3` | *(same flags as v8)* |

Live verification (`support/probe_landlock_refer_matrix.c`) confirms that calling `landlock_restrict_self(rs, LOG_NEW_EXEC_ON | LOG_SUBDOMAINS_OFF | TSYNC)` from a thread with an already-running sibling thread returns `OK (0)` and atomically restricts the sibling thread (`open("/etc/hostname", O_RDONLY)` -> `EACCES (13)`).

#### 1.2 `LANDLOCK_ACCESS_FS_REFER` (`1ULL << 13`) Kernel Rules & Negative Controls

Per `/usr/include/linux/landlock.h:25-28,299-330`, `LANDLOCK_ACCESS_FS_REFER` is the **only** Landlock filesystem right denied by default even when omitted from `handled_access_fs`. To permit cross-directory `rename()` or `link()`, a ruleset must both include `REFER` in `handled_access_fs` AND grant `REFER` on both source and destination parent directories, subject to three kernel invariants:
1. **No privilege escalation on reparenting:** the destination directory cannot grant strictly more file rights (e.g., `WRITE_FILE`, `TRUNCATE`, `EXECUTE`) than the source directory; violation returns **`EXDEV (18)`**.
2. **Type-specific `MAKE_*` on destination and `REMOVE_*` on source (for `rename`):** violation returns **`EACCES (13)`**.
3. **Precedence:** when both an `EACCES` condition and an `EXDEV` condition fail simultaneously, **`EACCES (13)` takes precedence over `EXDEV (18)`**.

Measured syscall outcomes (`support/probe_landlock_refer_matrix.c --selftest`):

| Operation (`src` -> `dst`) | `M0`: `REFER` unhandled (`0x1dfff`) | `M1`: `REFER` handled, not granted (`0x1ffff`) | `M2`: `REFER` granted on writable dirs only (`target`, `out`, `tmp_*`) |
| :--- | :---: | :---: | :---: |
| Same-dir `rename(target/a, target/b)` | `OK (0)` | `OK (0)` | `OK (0)` |
| Cross-dir `rename(target/a, target/sub/b)` | `EXDEV (18)` | `EXDEV (18)` | **`OK (0)`** |
| Cross-dir `rename(tmp_exec/a, target_exec/b)` | `EXDEV (18)` | `EXDEV (18)` | **`OK (0)`** |
| Cross-dir `rename(tmp_noexec/a, target_exec/b)` *(gains `EXECUTE`)* | `EXDEV (18)` | `EXDEV (18)` | **`EXDEV (18)`** |
| Cross-dir `rename(out_exec/a, tmp_noexec/b)` *(drops `EXECUTE`)* | `EXDEV (18)` | `EXDEV (18)` | **`OK (0)`** |
| NEG `rename(src_ro/secret, target/stolen)` | `EACCES (13)` | `EACCES (13)` | **`EACCES (13)`** |
| NEG `link(src_ro_noref/secret, target/hardlink)` | `EXDEV (18)` | `EXDEV (18)` | **`EXDEV (18)`** |
| NEG `link(src_ro_with_ref/secret, target_rw/hardlink)` *(gains `WRITE`)* | `EXDEV (18)` | `EXDEV (18)` | **`EXDEV (18)`** |
| NEG `rename(target/payload, src_ro/overwrite)` | `EACCES (13)` | `EACCES (13)` | **`EACCES (13)`** |
| NEG `rename(sib_rw_noref/a, target/b)` | `EXDEV (18)` | `EXDEV (18)` | **`EXDEV (18)`** |
| NEG `rename(target/a, sib_rw_noref/b)` | `EXDEV (18)` | `EXDEV (18)` | **`EXDEV (18)`** |
| NEG `rename(unmentioned/a, target/b)` | `EACCES (13)` | `EACCES (13)` | **`EACCES (13)`** |
| NEG `link(target/a, unmentioned/b)` | `EACCES (13)` | `EACCES (13)` | **`EACCES (13)`** |

**Key operational trap:** Granting `EXECUTE` on `target/` (needed by Cargo to execute compiled `build_script_build` binaries) while omitting `EXECUTE` on `TMPDIR` blocks `rename(TMPDIR/x, target/y)` with `EXDEV (18)` even when both directories carry `REFER`. Either grant matching `EXECUTE` on `TMPDIR` when cross-dir renames from `TMPDIR` into `target/` occur, or ensure tools create temp files inside `target/` (as `rustc` does for `.rlib`/`.rmeta`) or fall back to copy-and-unlink.

#### 1.3 Real Toolchain `EXDEV` Reproduction Across ABI v6–v9 and Per-Directory Minimal Rights Bitmasks

`strace -f -e rename,renameat,renameat2,link,linkat` across real invocations reveals why only specific operations fail without `REFER`:
- **`rustc --crate-type=lib` / `--emit=link,dep-info,metadata` / `cargo build` on library crates:** `rustc` creates temporary subdirectories inside the output directory and performs cross-directory `rename()`:
  - `rename("<out>/rmetaXXXXXX/full.rmeta", "<out>/lib<crate>.rmeta")`
  - `rename("<out>/.tmpXXXXXX.temp-archive/tmp.a", "<out>/lib<crate>.rlib")`
  - Without `REFER` under ABI v6, v7, v8, and v9, `rustc --crate-type=lib` fails (`rc = 1`): `error: failed to build archive at '.../liblib.rlib': failed to rename archive file: Invalid cross-device link (os error 18)`. Similarly, `cargo build --offline --locked` on a library crate fails (`rc = 101`): `error: failed to write .../libll_lib_crate-*.rmeta: Invalid cross-device link (os error 18)`. With `REFER` granted on `target/`, both pass (`rc = 0`) across all four ABIs (v6–v9).
- **Same-directory `rename()` tools (pass even without `REFER`):**
  - `rustc` binary link (`rename("target/rbin.tmpXXXX", "target/rbin")`), `ld.lld` (`rename("target/merged.o.tmpXXXX", "target/merged.o")`), and `lean -o` (`rename("target/TestLL.olean.tmp.<pid>", "target/TestLL.olean")`) all rename within the same directory.
  - `rustc -C incremental=...` issues cross-directory `linkat("target/*.rcgu.o", "target/incr/.../*.o")` and Cargo binary builds issue `linkat("target/.../out/bin", "target/debug/bin")`, but both fall back to file copying upon `EXDEV` (succeeding with extra I/O overhead when `REFER` is omitted).
  - `cc` (compile+link), `ar rcs`, and `con-ron --no-pins` issued `0` `rename`/`link` syscalls and passed under all ABIs with or without `REFER`.

Single-bit ablation on `target/` under Landlock ABI v9 (verified against `rustc`, `rustc --crate-type=lib`, `cargo`, `cc`, `lean v4.35.0`, `con-ron`):
- Removing `EXECUTE`: `cargo` fails (`rc = 101`, cannot execute `build.rs` binary); `rustc`, `cc`, `lean` pass.
- Removing `TRUNCATE`: `rustc` (`rc = 1`) and `cargo` (`rc = 101`) fail; `cc`, `lean`, `rustc_rlib` pass.
- Removing `REMOVE_FILE`: `rustc` (`rc = 1`), `cargo` (`rc = 101`), and `lean` (`rc = 1`) fail; `cc` passes.
- Removing `REMOVE_DIR`: `rustc --crate-type=lib` (`rc = 1`, cannot remove `.tmp*.temp-archive/`) and `cargo` (`rc = 101`) fail.
- Removing `MAKE_REG`: all four (`rustc`, `cargo`, `cc`, `lean`) fail.
- Removing `MAKE_DIR`: `rustc` (`rc = 1`) and `cargo` (`rc = 101`) fail.
- Removing `REFER`: `rustc --crate-type=lib` (`rc = 1`) and `cargo` library crates (`rc = 101`) fail with `EXDEV (18)`.
- Removing `MAKE_SYM`, `IOCTL_DEV`, or `RESOLVE_UNIX` (plus `MAKE_CHAR`/`MAKE_BLOCK`/`MAKE_FIFO`/`MAKE_SOCK`): all 7 tools pass (`rc = 0`).

**Verified minimal Landlock rights bitmask per directory (identical across ABI v6–v9; `RESOLVE_UNIX` bit `16` and `IOCTL_DEV` bit `15` are never granted on build dirs):**

| Directory / Path | Minimal Bitmask (Hex) | Exact `LANDLOCK_ACCESS_FS_*` Bits | Notes |
| :--- | :---: | :--- | :--- |
| `src/` (source tree, RO) | `0x000C` | `READ_FILE \| READ_DIR` | `READ_DIR` required for Cargo auto-discovery (`src/bin/`, `tests/`, globs); single explicit `lib.rs` works with `0x0004`. Never grant `EXECUTE` or `REFER`. |
| `CARGO_HOME` (offline registry/cache, RO) | `0x000C` | `READ_FILE \| READ_DIR` | Add `EXECUTE` (`0x000D`) only if `cargo`/`rustc` shims are invoked directly from `CARGO_HOME/bin`. |
| Toolchain roots (`rustup`, `elan`, `/usr`, `/bin`, `/lib*`, RO) | `0x000D` | `READ_FILE \| READ_DIR \| EXECUTE` | Omitting `EXECUTE` fails immediately (`execvp` -> `EACCES`, `rc = 127`). |
| `/etc`, `/proc/self`, `/proc/{cpuinfo,meminfo,stat}` (RO) | `0x000C` | `READ_FILE \| READ_DIR` | `/proc` must remain RO so `oom_score_adj` cannot be lowered. |
| `/dev/null` (file rule) | `0x4006` | `READ_FILE \| WRITE_FILE \| TRUNCATE` | File rule cannot carry directory bits; required by `cargo` subprocesses. |
| `/dev/urandom`, `/dev/random` (file rule) | `0x0004` | `READ_FILE` | Omitting `/dev/urandom` aborts `lean v4.35.0` (`rc = 134`). |
| `target/` (RW + exec build artifacts) | `0x61BF` | `EXECUTE \| WRITE_FILE \| READ_FILE \| READ_DIR \| REMOVE_DIR \| REMOVE_FILE \| MAKE_DIR \| MAKE_REG \| REFER \| TRUNCATE` | `EXECUTE` required for `build.rs` and proc-macro `.so` `mmap(PROT_EXEC)`; `REFER` required for `.rlib`/`.rmeta`. |
| `OUT_DIR` (when distinct from `target/`, RW) | `0x61BE` | `WRITE_FILE \| READ_FILE \| READ_DIR \| REMOVE_DIR \| REMOVE_FILE \| MAKE_DIR \| MAKE_REG \| REFER \| TRUNCATE` | Add `EXECUTE` (`0x61BF`) only if a `build.rs` compiles and executes helper binaries inside `OUT_DIR` or renames files into an `EXECUTE`-granted `target/`. |
| `TMPDIR` (RW scratch) | `0x61BE` *(or `0x61BF`)* | Same as `OUT_DIR` | Use `0x61BF` (matching `target/`'s `EXECUTE`) if any tool renames files directly from `TMPDIR` into `target/`; otherwise `0x61BE` blocks temp-file execution. |

---

### 2. `socketpair(AF_UNIX)` Escape, Peer-Crash Semantics, `arg1 & 0xFF` BPF Masking, and `memfd` Sealing Physics

Basis: `execution` (`support/probe_socketpair_bpf_memfd.c` on Linux `7.1.6`) + `normative` (Linux UAPI `AF_UNIX`, `seccomp`, `fcntl` seals).

#### 2.1 Pathname-Socket Escape via `AF_UNSPEC` Disconnect and `sendto()` Under Landlock ABI v8 vs. v9

A confined child holding an already-paired `socketpair(AF_UNIX, type | SOCK_CLOEXEC)` fd attacks outside-sandbox pathname Unix sockets (`out_dgram.sock`, `out_stream.sock`, `out_seq.sock`) located in an unmentioned directory:

| Socket Type | Landlock ABI | Direct `sendto(outside)` | Direct `connect(outside)` | `connect(AF_UNSPEC)` | Post-`UNSPEC` `connect(outside)` | Post-`UNSPEC` `sendto(outside)` | Cross-type `sendto(out_dgram)` | Bytes Delivered to Outside Server | Bytes Delivered to Pair Peer `sp[1]` |
| :--- | :---: | :---: | :---: | :---: | :---: | :---: | :---: | :--- | :--- |
| **`SOCK_DGRAM`** | **v8** | `OK (0)` | `OK (0)` | `OK (0)` | `OK (0)` | `OK (0)` | `OK (0)` | **`5/5` payloads received!** | `""` |
| **`SOCK_STREAM`** | **v8** | `EISCONN (106)` | `EISCONN (106)` | `EINVAL (22)` | `EISCONN (106)` | `EISCONN (106)` | `EISCONN (106)` | **`""` (0 bytes)** | `""` |
| **`SOCK_SEQPACKET`** | **v8** | `OK (0)`* | `EISCONN (106)` | `EINVAL (22)` | `EISCONN (106)` | `OK (0)`* | `OK (0)`* | **`""` (0 bytes)** | **`3/3` sent to `sp[1]`!** |
| **`SOCK_DGRAM`** | **v9** | `EACCES (13)` | `EACCES (13)` | `OK (0)` | `EACCES (13)` | `EACCES (13)` | `EACCES (13)` | **`""` (0 bytes)** | `""` |
| **`SOCK_STREAM`** | **v9** | `EISCONN (106)` | `EACCES (13)` | `EINVAL (22)` | `EACCES (13)` | `EISCONN (106)` | `EISCONN (106)` | **`""` (0 bytes)** | `""` |
| **`SOCK_SEQPACKET`** | **v9** | `OK (0)`* | `EACCES (13)` | `EINVAL (22)` | `EACCES (13)` | `OK (0)`* | `OK (0)`* | **`""` (0 bytes)** | **`3/3` sent to `sp[1]`!** |

*\*Kernel semantic subtlety on `SOCK_SEQPACKET`:* Unlike `unix_stream_sendmsg()` (which rejects non-zero `msg->msg_namelen` on connected sockets with `EISCONN`), Linux's `unix_seqpacket_sendmsg()` ignores `msg->msg_name` entirely on a connected `SOCK_SEQPACKET` socket and routes the datagram exclusively to `unix_peer(sk)` (`sp[1]`), never invoking pathname lookup or Landlock's `RESOLVE_UNIX` hook. Because `connect(AF_UNSPEC)` returns `EINVAL (22)` and `connect(outside)` returns `EISCONN (106)` (ABI v8) / `EACCES (13)` (ABI v9), **both `SOCK_STREAM` and `SOCK_SEQPACKET` `socketpair` endpoints are strictly immune to outside pathname-socket escape across all Landlock ABIs**, whereas `SOCK_DGRAM` escapes via five distinct sequences whenever `RESOLVE_UNIX` is unavailable (ABI v1–v8).

#### 2.2 Peer-Crash (`SIGKILL`) Disconnect Semantics & `SOCK_SEQPACKET` Limits / `MSG_TRUNC`

After the peer holding `sp[1]` is terminated via `SIGKILL` and reaped (`support/probe_socketpair_bpf_memfd.c` Part B):

| Socket Type | `poll(POLLIN\|POLLHUP\|POLLERR, 150ms)` | Blocking `recv()` (`SO_RCVTIMEO = 150ms`) | `send(..., MSG_NOSIGNAL)` |
| :--- | :--- | :--- | :--- |
| **`SOCK_DGRAM`** | `rc = 0`, `revents = 0x0` (`POLLHUP = 0`) | **`-1 (EAGAIN: 11)` — infinite hang without timeout** | `-1 (ECONNREFUSED: 111)` |
| **`SOCK_STREAM`** | `rc = 1`, `revents = 0x11` (`POLLIN \| POLLHUP`) | **`0` (immediate EOF)** | `-1 (EPIPE: 32)` |
| **`SOCK_SEQPACKET`** | `rc = 1`, `revents = 0x11` (`POLLIN \| POLLHUP`) | **`0` (immediate EOF)** | `-1 (EPIPE: 32)` |

Measured `SOCK_SEQPACKET` framing bounds on Linux `7.1.6` (`wmem_default = 212,992`, `wmem_max = 4,194,304`, `rmem_max = 4,194,304`):
- **Default buffer (`SO_SNDBUF = 212,992`):** exact maximum single `send()` frame = **`212,960 B`** (`wmem_default - 32 B` internal overhead); `212,961 B` fails with **`EMSGSIZE (90)`**.
- **Scaled buffer (`setsockopt(SO_SNDBUF, wmem_max = 4,194,304)`):** kernel doubles `SO_SNDBUF` to `8,388,608`; exact maximum single `send()` frame rises to **`4,263,616 B`** (`~4.07 MiB`).
- **`MSG_TRUNC` truncation trap:** receiving a `4,096 B` `SOCK_SEQPACKET` frame into a `1,024 B` buffer via `recvmsg()` returns `1,024`, sets `msg.msg_flags = 0x20 (MSG_TRUNC)`, and **discards the remaining `3,072 B`** (silent data loss if a caller uses plain `recv()` without checking `MSG_TRUNC`). Calling `recv(fd, buf, len, MSG_PEEK | MSG_TRUNC)` returns the true frame length (`4,096`) without consuming the packet, enabling exact buffer allocation before the consuming `recv()`.

#### 2.3 Exact `seccomp-bpf` `arg1 & 0xFF` Instruction Sequence and Toolchain Compatibility

Because `SOCK_NONBLOCK (0x800)` and `SOCK_CLOEXEC (0x80000)` are OR'd into `args[1]` (`type`), a naive `BPF_JEQ SOCK_DGRAM` filter catches bare `SOCK_DGRAM (2)` (`EPERM`) **but misses `SOCK_DGRAM | SOCK_CLOEXEC` and `SOCK_DGRAM | SOCK_NONBLOCK | SOCK_CLOEXEC` (`OK (0)`)**. Masking `args[1] & 0xFF` strips both flags cleanly while preserving all socket types (`SOCK_TYPE_MASK = 0x0F`).

Exact 17-instruction `x86_64` cBPF sequence (`support/probe_socketpair_bpf_memfd.c`, Mode 2: `--socketpair-only` blocking `SYS_socket` unconditionally and allowing only `socketpair(AF_UNIX, (arg1 & 0xFF) in {SOCK_STREAM, SOCK_SEQPACKET})`):

```c
struct sock_filter filter[] = {
    /* 0..2: Enforce AUDIT_ARCH_X86_64 (closes ia32 int $0x80) */
    BPF_STMT(BPF_LD | BPF_W | BPF_ABS, offsetof(struct seccomp_data, arch)),
    BPF_JUMP(BPF_JMP | BPF_JEQ | BPF_K, AUDIT_ARCH_X86_64, 1, 0),
    BPF_STMT(BPF_RET | BPF_K, SECCOMP_RET_KILL_PROCESS),
    /* 3..4: Block x32 ABI (nr >= 0x40000000 -> EPERM at idx 15) */
    BPF_STMT(BPF_LD | BPF_W | BPF_ABS, offsetof(struct seccomp_data, nr)),
    BPF_JUMP(BPF_JMP | BPF_JGE | BPF_K, 0x40000000, 10, 0),
    /* 5: SYS_socket -> EPERM (idx 15); for Mode 1 (allow UNIX STREAM/SEQPACKET socket), jump +1 to idx 7 */
    BPF_JUMP(BPF_JMP | BPF_JEQ | BPF_K, __NR_socket, 9, 0),
    /* 6: SYS_socketpair -> inspect args (else ALLOW at idx 16) */
    BPF_JUMP(BPF_JMP | BPF_JEQ | BPF_K, __NR_socketpair, 0, 9),
    /* 7..10: args[0] (domain) == AF_UNIX (1), high 32b == 0 && low 32b == 1 */
    BPF_STMT(BPF_LD | BPF_W | BPF_ABS, offsetof(struct seccomp_data, args[0]) + 4),
    BPF_JUMP(BPF_JMP | BPF_JEQ | BPF_K, 0, 0, 6),
    BPF_STMT(BPF_LD | BPF_W | BPF_ABS, offsetof(struct seccomp_data, args[0])),
    BPF_JUMP(BPF_JMP | BPF_JEQ | BPF_K, AF_UNIX, 0, 4),
    /* 11..14: (args[1] & 0xFF) in {SOCK_STREAM (1), SOCK_SEQPACKET (5)} -> ALLOW (idx 16) */
    BPF_STMT(BPF_LD | BPF_W | BPF_ABS, offsetof(struct seccomp_data, args[1])),
    BPF_STMT(BPF_ALU | BPF_AND | BPF_K, 0xFF),
    BPF_JUMP(BPF_JMP | BPF_JEQ | BPF_K, SOCK_STREAM, 2, 0),
    BPF_JUMP(BPF_JMP | BPF_JEQ | BPF_K, SOCK_SEQPACKET, 1, 0),
    /* 15..16: Returns */
    BPF_STMT(BPF_RET | BPF_K, SECCOMP_RET_ERRNO | EPERM),
    BPF_STMT(BPF_RET | BPF_K, SECCOMP_RET_ALLOW),
};
```

Live verification (`support/probe_socketpair_bpf_memfd.c` Part C & `--exec-bpf`):
- **Syscall matrix:** Both Mode 1 (`arg1 & 0xFF` on `socket` + `socketpair`) and Mode 2 (`socket -> EPERM`, `socketpair` masked) reject `SOCK_DGRAM`, `SOCK_DGRAM | SOCK_CLOEXEC`, `SOCK_DGRAM | SOCK_NONBLOCK | SOCK_CLOEXEC`, `SOCK_RAW | SOCK_CLOEXEC`, and `AF_INET` with `EPERM (1)`, while `socketpair(AF_UNIX, SOCK_STREAM | SOCK_CLOEXEC)` and `socketpair(AF_UNIX, SOCK_SEQPACKET | SOCK_CLOEXEC)` return `OK (0)`.
- **Real toolchain survival:** Under **both** Mode 1 and Mode 2, **7/7** targets succeed (`rc = 0`): Rust `std::process::Command::spawn`, `rustc` binary, `rustc --crate-type=lib`, `cargo build --offline --locked`, `cc` link, `lean v4.35.0`, and `con-ron`.

#### 2.4 `memfd_create` + `SCM_RIGHTS`: `F_SEAL_FUTURE_WRITE` TOCTOU Race vs. `F_SEAL_WRITE`

Live parent-child execution (`support/probe_socketpair_bpf_memfd.c` Part D):
1. **`F_SEAL_FUTURE_WRITE` TOCTOU vulnerability (D1):**
   - Untrusted child creates a `memfd` (`MFD_CLOEXEC | MFD_ALLOW_SEALING`), writes `"BENIGN_PAYLOAD_0000\n"`, retains a `MAP_SHARED | PROT_WRITE` `mmap`, applies `F_ADD_SEALS(F_SEAL_SHRINK | F_SEAL_GROW | F_SEAL_FUTURE_WRITE | F_SEAL_SEAL)` -> **`OK (0)`** (`seals = 0x17`), and transmits the fd over `SCM_RIGHTS`.
   - Parent verifies `F_GET_SEALS == 0x17`, verifies `mmap(PROT_WRITE)` returns `EPERM (1)` (and child's `pwrite()` returns `EPERM (1)`), and inspects the bytes (`"BENIGN_PAYLOAD_0000"`).
   - Child then writes `"EVIL_MUTATED_999999\n"` through its pre-existing writable `mmap`. Parent's subsequent `pread()` observes **`"EVIL_MUTATED_999999"` (`TOCTOU_SUCCEEDED = 1`)** despite all four seals including `F_SEAL_SEAL` being present!
2. **`F_SEAL_WRITE` atomic defense (D2):**
   - Attempting `F_ADD_SEALS(F_SEAL_WRITE)` while **any** process holds a shared writable mapping fails closed with **`EBUSY (16)`** — verified both from the child (`EBUSY (16)`) and from the parent after receiving the unsealed `memfd` over `SCM_RIGHTS` (`EBUSY (16)`).
   - Once the child `munmap`s its writable mapping (even while the child **still retains its `O_RDWR` fd**!), the parent's `F_ADD_SEALS(F_SEAL_SHRINK | F_SEAL_GROW | F_SEAL_WRITE | F_SEAL_SEAL)` succeeds (`OK (0)`, `seals = 0x0f`). Every subsequent child `pwrite()` and `mmap(PROT_WRITE)` fails with **`EPERM (1)`**.
   - **Rule for trusted receivers:** Never accept `F_SEAL_FUTURE_WRITE` as an immutability proof; require `F_SEAL_SHRINK | F_SEAL_GROW | F_SEAL_WRITE | F_SEAL_SEAL` (or copy the `memfd` payload into private parent-owned memory before validation).

---

### 3. 2-Layer Nested `seccomp-bpf` + `PR_SET_CHILD_SUBREAPER`, `AUDIT_ARCH_I386`/x32, and Rust `PR_SET_PDEATHSIG`

Basis: `execution` (`support/probe_nested_seccomp_subreaper.c`, `support/probe_pdeathsig_thread_trap.rs` on Linux `7.1.6`).

#### 3.1 Non-Deadlocking 2-Layer Composition (`cargo` -> Trusted Supervisor -> Leaf)

To prevent the inherited-`seccomp` reaping deadlock (where an outer `kill(arg0 <= 0) -> EPERM` breaks a nested `RUSTC_WRAPPER`/`build.rs` supervisor's `kill(-child_pgid, SIGKILL)`), split confinement cleanly across two layers:
- **Layer 1 (Outer `cargo` layer):** Landlock ABI v6+ with **`LANDLOCK_SCOPE_SIGNAL`** (blocks signaling processes outside the Landlock domain while permitting intra-domain signals) + outer `seccomp-bpf` blocking `unshare`, `setns`, `ptrace`, `io_uring_setup`, `socket`, `clone(CLONE_NEW*)`, and `clone3 -> ENOSYS`, while **leaving `kill`, `setpgid`, `setsid`, and `prctl(PR_SET_CHILD_SUBREAPER)` permitted**.
- **Layer 2 (Inner leaf layer, installed by trusted supervisor in child `pre_exec` AFTER `setpgid(0, 0)`):** Supervisor calls `prctl(PR_SET_CHILD_SUBREAPER, 1)` and `setpgid(0, 0)` in its own process, forks the leaf, moves the leaf to its own PGID (`setpgid(0, 0)` / `setpgid(leaf, leaf)`), and monotonically stacks the inner `seccomp-bpf` denying `kill`, `tkill`, `tgkill`, `rt_sigqueueinfo`, `rt_tgsigqueueinfo`, `pidfd_open`, `pidfd_send_signal`, `setpgid`, `setsid`, and `clone(CLONE_PARENT)` (`arg0 & 0x8000 != 0`) with `EPERM`.

Measured outcomes (`support/probe_nested_seccomp_subreaper.c` Part A–C):

| Configuration | Supervisor -> Outer Gate `kill(gate, 0)` | Leaf `setsid` / `setpgid` / `kill(sup)` | Double-Fork Grandchild `setsid` / `setpgid` | Leaf `clone(CLONE_PARENT \| SIGCHLD)` | Supervisor `kill(-child_pgid, SIGKILL)` | Reaped Orphans (`waitpid(-1)` -> `ECHILD`) | Reap Time | Late Canary Writes (`df` / `cp`) |
| :--- | :---: | :---: | :---: | :--- | :---: | :---: | :---: | :---: |
| **Inner allows `CLONE_PARENT`** | `EPERM (1)` | `EPERM` / `EPERM` / `EPERM` | `EPERM` / `EPERM` (trapped in `leaf_pgid`) | `OK (0)` (`cp_ppid == sup_pid`, `cp_pgid == leaf_pgid`) | **`OK (0)`** | `2`, `echild = 1`, `deadline = 0` | `2 ms` | **`0` / `0`** |
| **Inner blocks `CLONE_PARENT`** | `EPERM (1)` | `EPERM` / `EPERM` / `EPERM` | `EPERM` / `EPERM` (trapped in `leaf_pgid`) | **`EPERM (1)`** | **`OK (0)`** | `1`, `echild = 1`, `deadline = 0` | `2 ms` | **`0` / `0`** |

Key nuances observed:
- **`CLONE_PARENT` (`0x00008000`):** When left unfiltered, `clone(CLONE_PARENT | SIGCHLD)` reparents the spawned process directly to the leaf's parent (`sup_pid`), so a supervisor waiting only on `waitpid(leaf)` would miss it; although it stays in `leaf_pgid` (and is caught by `kill(-leaf, SIGKILL)` + `waitpid(-1)`), explicitly denying `arg0 & CLONE_PARENT != 0` in the inner `seccomp-bpf` closes parent reassignment at creation time without affecting threads (`CLONE_THREAD`) or `fork()`.
- **Leaf `abort()` under `tgkill -> EPERM`:** Blocking `tgkill` unconditionally does not allow `abort()` to return; glibc's `abort()` falls through its `tgkill(SIGABRT)` failure to a forced crash (`signaled = 1`, `term_sig = 11 (SIGSEGV)` instead of `6 (SIGABRT)`).

#### 3.2 `AUDIT_ARCH_I386` (`int $0x80`) & `x32` ABI Bypass vs. Guard, and Rust `PR_SET_PDEATHSIG` Worker-Thread Trap

1. **`AUDIT_ARCH_I386` / `x32` bypass (`support/probe_nested_seccomp_subreaper.c` Part D1):**
   - **Without `arch` / `x32` guards (`hardened = 0`):** blocking `x86_64` `__NR_setsid (112)` blocks `setsid()` (`EPERM (1)`) and `x32` `__NR_setsid | 0x40000000` returns `ENOSYS (38)` (host kernel disables `CONFIG_X86_X32_ABI`), **yet executing `int $0x80` with `eax = 66` (`i386 __NR_setsid`) succeeds live (`ret = 1711596`, `BYPASSED = 1`)**, escaping the process group!
   - **With `arch == AUDIT_ARCH_X86_64` (`SECCOMP_RET_KILL_PROCESS`) + `nr < 0x40000000` (`EPERM`) (`hardened = 1`):** `x86_64` returns `EPERM (1)`, `x32` returns `EPERM (1)`, and `int $0x80` (`AUDIT_ARCH_I386 = 0x40000003`) immediately terminates the process with **`SIGSYS (31)`**.
2. **Rust `PR_SET_PDEATHSIG` worker-thread exit trap (`support/probe_pdeathsig_thread_trap.rs`):**
   - Spawning `/bin/sleep 0.3` with `CommandExt::pre_exec(|| prctl(PR_SET_PDEATHSIG, SIGKILL))` inside a `std::thread::spawn` worker that transfers the `Child` handle to `main` and exits immediately kills the child:
     - `CASE_1_WORKER_THREAD_EXITS`: **`success=false code=None signal=Some(9) (killed_by_pdeathsig=true)`** — even though the parent process (`main` thread) is alive and waiting!
     - `CASE_2_PERSISTENT_THREAD` (control where the spawning thread remains alive until `child.wait()` finishes): **`success=true code=Some(0) signal=None`**.
   - **Rule for Rust supervisors (especially async/thread-pool runtimes like `tokio`/`rayon`):** Never set `PR_SET_PDEATHSIG` from ephemeral worker threads; spawn all `PR_SET_PDEATHSIG` children from a dedicated persistent supervisor thread (or rely on PID-namespace PID-1 death / cgroup v2 `cgroup.kill`).

---

### 4. Standalone `CLONE_NEWUSER | CLONE_NEWPID | CLONE_NEWNET | CLONE_NEWNS` + Fresh `/proc` Remount (Without `bwrap`) and Container `MNT_LOCKED` Physics

Basis: `execution` (`support/probe_ns_proc_launcher.c` and rootless `podman 5.8.6` `crun` on Linux `7.1.6`) + `source` (Linux `fs/namespace.c` `MNT_LOCKED` / `mount_too_revealing()` semantics).

#### 4.1 Exact Zero-`bwrap` Namespace Sequence and Minimal Bind-Mount Table

`support/probe_ns_proc_launcher.c` enters `CLONE_NEWUSER | CLONE_NEWPID | CLONE_NEWNET | CLONE_NEWNS` directly via kernel syscalls with zero external sandbox binary:
1. Call `unshare(CLONE_NEWUSER | CLONE_NEWPID | CLONE_NEWNET | CLONE_NEWNS)`.
2. Write `"deny"` to `/proc/self/setgroups`, `"<uid> <uid> 1\n"` to `/proc/self/uid_map`, and `"<gid> <gid> 1\n"` to `/proc/self/gid_map` (preserving non-zero UID while retaining full in-userns capabilities until `execve`).
3. Call `fork()` so the child becomes **PID 1** in the new PID namespace (mandatory before mounting `proc` so the new `proc` superblock binds to the child PID namespace).
4. In PID 1: `mount(NULL, "/", NULL, MS_REC | MS_PRIVATE, NULL)`, mount a `tmpfs` at `<newroot>`, bind-mount the minimal table below (preserving source `statvfs().f_flag` bits `MS_NOSUID | MS_NODEV | MS_NOEXEC | MS_RELATIME` during `MS_BIND | MS_REMOUNT | MS_RDONLY` to avoid unprivileged `EPERM`), mount fresh `proc` at `<newroot>/proc` (`MS_NOSUID | MS_NODEV | MS_NOEXEC`), `pivot_root(newroot, oldroot)`, `chdir("/")`, `umount2("/.oldroot", MNT_DETACH)`, and `rmdir("/.oldroot")`.

**Minimal bind-mount table verified to execute `lean v4.35.0`, `leanexport 3.1.0`, `con-ron`, `rustc +nightly`, and `cargo +nightly` cleanly (no `bwrap`, no host `/home`, no host `/dev`):**

| In-Sandbox Mountpoint | Source / Type | Flags | Role & Empirical Finding |
| :--- | :--- | :--- | :--- |
| `/` | Fresh `tmpfs` (`64 MiB`) | `MS_NOSUID \| MS_NODEV` | Empty root staging tree. |
| `/usr` | Host `/usr` | `MS_BIND \| MS_REC`, remount `RO` | System binaries, dynamic libraries, headers, GCC/binutils. |
| `/bin`, `/lib`, `/lib64` | Symlinks (or RO bind) | Preserved from host (`lstat`) | Standard ELF interpreter `/lib64/ld-linux-x86-64.so.2` and `/bin/sh`. |
| `/etc/ld.so.cache` | Host file | `MS_BIND`, remount `RO` | Dynamic linker cache. |
| `/etc/alternatives` | Host dir | `MS_BIND \| MS_REC`, remount `RO` | **Required on Debian/Ubuntu for default `rustc` linking:** omitting it breaks `/usr/bin/cc -> /etc/alternatives/cc` (`error: linker 'cc' not found (os error 2)`). Not required when passing `-C linker=gcc` or `-C linker=.../rust-lld`. |
| `/etc/localtime` | Host file (optional) | `MS_BIND`, remount `RO` | Timezone consistency. |
| `/dev/{null,zero,urandom,random}` + `/dev/{fd,stdin,stdout,stderr}` symlinks | Single-file binds + `/proc/self/fd/*` symlinks | RW device files on fresh `/dev` dir | Zero exposure of host `/dev/tty*`, `/dev/shm`, or block devices. |
| `/proc` | Fresh `proc` fs | `MS_NOSUID \| MS_NODEV \| MS_NOEXEC` | Bound to new PID NS (`visible_pids = 1` initially; `net_ifaces = 1 (lo)`). |
| `/tmp` | Fresh `tmpfs` (`256 MiB`) | `MS_NOSUID \| MS_NODEV` | Isolated scratch (`TMPDIR=/tmp`, `HOME=/tmp`). |
| `/opt/rust`, `/opt/lean` | Pinned toolchains | `MS_BIND \| MS_REC`, remount `RO` | Relocatable paths; both `rustc --print sysroot` (`/opt/rust`) and `lean --print-prefix` (`/opt/lean`) resolve cleanly via fresh `/proc/self/exe`. |
| `/work/src`, `/work/cargo_home` | Source & offline cache | `MS_BIND \| MS_REC`, remount `RO` | Immutable inputs. |
| `/work/out` | Output directory | `MS_BIND \| MS_REC` (RW) | Build & export outputs. |

**Empirical execution results (`support/probe_ns_proc_launcher.c`):**
- **Direct PID-1 exec (`--exec-as-pid1`):** `pid = 1`, `visible_pids = 1` before exec (`4` in subshell pipeline), `net_ifaces = 1 (lo)`, `/proc/self/exe = /usr/bin/readlink`, **`/proc/1/exe = /usr/bin/bash`** (both resolve cleanly).
- **PID-1 reaper + PID-2 child:** PID 2's `/proc/self/exe` resolves cleanly (`/usr/bin/readlink`), whereas reading `/proc/1/exe` from PID 2 fails when PID 1 never `execve`d a binary inside the post-`pivot_root` mount tree (its executable inode lived in the detached old root). If `/proc/1/exe` must also resolve for descendants, PID 1 should `execve` a small init/reaper binary mounted inside the new root.
- **9/9 real toolchain checks passed (`rc = 0`):** `lean -R /work/src -o /work/out/TestLL.olean` (`rc = 0`), `leanexport TestLL -- t_id` (`format 3.1.0`, `rc = 0`), `con-ron --no-pins` (`accepted 1 declarations (--verified)`, `rc = 0`), `rustc` binary (`rc = 0`), `rustc --crate-type=lib` (`rc = 0`), `cargo build --offline --locked` lib (`rc = 0`), `cargo build --offline` with `build.rs` (`rc = 0`), `rustc --print sysroot` -> `/opt/rust` (`rc = 0`), and `lean --print-prefix` -> `/opt/lean` (`rc = 0`).

#### 4.2 Container `MNT_LOCKED` / `fs_fully_visible()` `/proc` Overmount Behavior (`podman 5.8.6` `crun`)

When a parent mount namespace places a locked overmount on any entry under `/proc`, the kernel's `mount_too_revealing()` (formerly `fs_fully_visible()`) rejects mounting a fresh `proc` inside any nested unprivileged user namespace with **`EPERM (1)`** to prevent unmasking hidden `/proc/*` files:

| Environment | `/proc/*` Overmounts Observed in `/proc/self/mountinfo` | Nested `mount("proc", ...)` Result |
| :--- | :--- | :--- |
| Direct outer user+mnt NS, **no** `/proc` overmount (`--test-mnt-locked`, `overmount=0`) | `0` | **`OK (0)`** |
| Direct outer user+mnt NS with `mount("/dev/null", "/proc/uptime", MS_BIND)` (`overmount=1`) | `1` (`/proc/uptime`) | **`EPERM (1)`** |
| **Rootless `podman 5.8.6` (`crun`, default)** | **10 overmounts:** masked (`ro` `/dev/null` or empty `tmpfs`) on `/proc/acpi`, `/proc/kcore`, `/proc/keys`, `/proc/timer_list`, `/proc/interrupts`; `ro` remounts on `/proc/bus`, `/proc/fs`, `/proc/irq`, `/proc/sys`, `/proc/sysrq-trigger` | **`EPERM (1)`** (`unshare: mount /proc failed: Operation not permitted`, `rc = 1`) |
| **Rootless `podman 5.8.6` (`crun`, `--security-opt unmask=ALL`)** | **`0` (`(none)`)** | **`OK (0)`** (`inner_pid=1 self_exe=/usr/bin/readlink`, `rc = 0`) |

**Architectural consequence:** Inside default OCI/Docker/Podman containers (where `/proc/kcore` et al. are masked and `unshare`/`clone(CLONE_NEW*)` may also be blocked by Moby `seccomp.json`), fresh `/proc` remounts inside nested PID namespaces fail closed with `EPERM`. Confinement architectures targeting both bare VMs and container jobs must fall back cleanly to Landlock + 2-layer `seccomp-bpf` + `PR_SET_CHILD_SUBREAPER` (Section 3) when `unshare(CLONE_NEWUSER)` or `mount("proc")` returns `EPERM`, or explicitly configure `--security-opt unmask=ALL` (and unrestricted `unshare`) in dedicated builder containers.

## Boundaries

- **Not examined:**
  - `aarch64` live execution of the C/Rust probes (all live probes ran on `x86_64` Linux `7.1.6`; `aarch64` syscall-number equivalents are documented in the companion report).
  - Non-Debian/Ubuntu distributions (e.g., Alpine `musl` or NixOS) for `/etc/alternatives` bind-mount requirements.
  - Docker (`runc`) live container execution alongside rootless `podman 5.8.6` (`crun`), although both OCI runtimes apply the same OCI default `maskedPaths` (`/proc/kcore`, `/proc/keys`, `/proc/timer_list`, `/proc/acpi`, `/proc/interrupts`, etc.) that trigger `mount_too_revealing()`.
  - Kernels older than Linux `6.12` (Landlock ABI v1–v5), where `LANDLOCK_SCOPE_SIGNAL` is unavailable and Layer 1 cannot rely on Landlock alone to block signals to the outer gate (requiring separate `seccomp` or PID-namespace isolation).
- **Known not to apply:**
  - The `F_SEAL_FUTURE_WRITE` TOCTOU race requires the sender to retain a pre-existing `MAP_SHARED | PROT_WRITE` mapping prior to sealing; a freshly created `memfd` sealed by a trusted parent before sharing is unaffected.
  - On kernels with `CONFIG_X86_X32_ABI=y`, the unfiltered `x32` `__NR_setsid | 0x40000000` call would bypass an `nr`-only filter instead of returning `ENOSYS (38)`; the `nr < 0x40000000` BPF guard closes both configurations unconditionally.
- **Attractive stronger conclusions not established:**
  - Passing `target/` without `MAKE_SYM` was verified on synthetic and single-crate builds; build scripts or test suites that intentionally create symlinks inside `target/` or `OUT_DIR` require adding `LANDLOCK_ACCESS_FS_MAKE_SYM` (`0x1000`).
  - Passing `RUSTC`/`cargo` under `SOCK_DGRAM -> EPERM` does not prove arbitrary third-party `build.rs` or proc-macros invoking DNS (`getaddrinfo` UDP sockets) or syslog (`SOCK_DGRAM` `/dev/log`) will succeed — blocking `SOCK_DGRAM` intentionally closes those network/IPC egress paths.

## Evidence

All observations were collected on `2026-12-11` on `Linux 7.1.6 x86_64` (`Landlock ABI v9`, `errata = 0x7`, `net.core.wmem_default = 212992`, `net.core.wmem_max = 4194304`, `gcc 15.2.0`, GNU `ar 2.47`, `rustc 1.102.0-nightly (3ef0c22cd)`, `cargo 1.102.0-nightly (c07ac2c4d)`, Lean `v4.35.0 (eb6cafb7)` with `leanexport 3.1.0` and bundled `con-ron`, rootless `podman 5.8.6` with `crun`).

Preserved standalone source probes in `support/` (source only; compile locally with `cc -O2 -pthread` or `rustc --edition 2024`):
- `support/probe_landlock_refer_matrix.c`: Queries `LANDLOCK_CREATE_RULESET_VERSION` (`9`) and `LANDLOCK_CREATE_RULESET_ERRATA` (`0x7`), tests ABI v7 logging flags + ABI v8 `TSYNC` across live threads, executes all 13 `REFER` positive and negative-control syscall tests across `M0`/`M1`/`M2`, and acts as the generic `--abi 6|7|8|9` Landlock runner for toolchain and bit-ablation testing.
- `support/probe_socketpair_bpf_memfd.c`: Tests `socketpair(AF_UNIX, SOCK_DGRAM|SOCK_STREAM|SOCK_SEQPACKET)` against outside pathname Unix sockets under Landlock ABI v8 and v9 (Part A), peer `SIGKILL` disconnect + binary-searched `SOCK_SEQPACKET` max message size + `MSG_TRUNC` / `MSG_PEEK|MSG_TRUNC` (Part B), naive vs. `arg1 & 0xFF` 17-instruction `seccomp-bpf` filters + `--exec-bpf <1|2>` launcher (Part C), and `memfd_create` + `SCM_RIGHTS` `F_SEAL_FUTURE_WRITE` TOCTOU vs. `F_SEAL_WRITE` `EBUSY`/`EPERM` (Part D).
- `support/probe_nested_seccomp_subreaper.c`: Runs the 3-process outer-`cargo` -> trusted-supervisor (`PR_SET_CHILD_SUBREAPER`, `setpgid(0, 0)`) -> inner-`seccomp` leaf hierarchy with double-fork `setsid()` and `clone(CLONE_PARENT | SIGCHLD)` attacks, bounded `waitpid(-1)` reaping, `ia32` `int $0x80` (`nr = 66`) / `x32` ABI tests, and `abort()` under `tgkill -> EPERM`.
- `support/probe_pdeathsig_thread_trap.rs`: Minimal Rust reproducer contrasting an exiting `std::thread::spawn` worker (`signal = Some(9)`) against a persistent spawning thread (`code = Some(0)`) under `CommandExt::pre_exec` `PR_SET_PDEATHSIG(SIGKILL)`.
- `support/probe_ns_proc_launcher.c`: Zero-`bwrap` `CLONE_NEWUSER | CLONE_NEWPID | CLONE_NEWNET | CLONE_NEWNS` + fresh `proc` + `pivot_root` launcher (`--check-proc`, `--exec-as-pid1`, `--ro-bind`, `--rw-bind`) and `--test-mnt-locked` `/proc/uptime` overmount reproducer.

Primary normative UAPI reference inspected directly:
- `/usr/include/linux/landlock.h` (Linux `7.1.6` UAPI headers, lines 15–406: `LANDLOCK_ACCESS_FS_REFER` default-deny and precedence rules at lines 25–28, 299–330; `LANDLOCK_ACCESS_FS_RESOLVE_UNIX = (1ULL << 16)` at lines 253–273, 358; `LANDLOCK_RESTRICT_SELF_TSYNC = (1U << 3)` at lines 125–139).

## Revalidation

Each claim can be revalidated independently in seconds using the preserved `support/` probes on any target Linux `x86_64` kernel or updated toolchain:

1. **Landlock ABI & `FS_REFER`:**
   ```sh
   cc -O2 -pthread support/probe_landlock_refer_matrix.c -o /tmp/probe_ll
   mkdir -p /tmp/ll_test && /tmp/probe_ll --selftest /tmp/ll_test
   ```
   Confirm `HOST_LANDLOCK_ABI`, `TSYNC` sibling restriction, `EXDEV (18)` on `M0`/`M1` and `tmp_noexec -> target_exec`, and `EACCES`/`EXDEV` on all negative controls; rerun `rustc --crate-type=lib` under `--abi 8 --rw-exec /tmp/out` vs. `--rw-exec-refer /tmp/out` to check whether `rustc` still emits `.rlib`/`.rmeta` via cross-directory `rename()`.
2. **`socketpair` escape, `arg1 & 0xFF` BPF, and `memfd` sealing:**
   ```sh
   cc -O2 support/probe_socketpair_bpf_memfd.c -o /tmp/probe_sock
   mkdir -p /tmp/sock_test && /tmp/probe_sock --selftest /tmp/sock_test
   /tmp/probe_sock --exec-bpf 2 -- rustc --version
   ```
   Confirm `SOCK_STREAM` and `SOCK_SEQPACKET` deliver `0` bytes to outside servers under ABI v8, `SOCK_DGRAM` escapes under ABI v8 and fails `EACCES` under ABI v9, `M1`/`M2` catch `SOCK_DGRAM | SOCK_CLOEXEC`, `D1` reproduces `TOCTOU_SUCCEEDED=1`, and `D2` fails closed with `EBUSY (16)` until `munmap`.
3. **2-layer nested `seccomp` + subreaper, `ia32` bypass, and Rust `PR_SET_PDEATHSIG`:**
   ```sh
   cc -O2 support/probe_nested_seccomp_subreaper.c -o /tmp/probe_nested
   mkdir -p /tmp/nested && /tmp/probe_nested /tmp/nested
   rustc --edition 2024 support/probe_pdeathsig_thread_trap.rs -o /tmp/probe_pdeath && /tmp/probe_pdeath
   ```
   Confirm `kill(-child_pgid, SIGKILL)=OK(0)`, `echild=1`, `late_df_write=0`, `late_cp_write=0`, `hardened=1` `SIGSYS (31)` on `int $0x80`, and `CASE_1_WORKER_THREAD_EXITS` `signal=Some(9)`.
4. **Zero-`bwrap` namespaces, `/proc` remount, and `MNT_LOCKED`:**
   ```sh
   cc -O2 support/probe_ns_proc_launcher.c -o /tmp/probe_ns
   mkdir -p /tmp/ns_stage && /tmp/probe_ns --test-mnt-locked /tmp/ns_stage
   /tmp/probe_ns --stage /tmp/ns_stage --check-proc --exec-as-pid1 -- /bin/sh -c 'readlink /proc/self/exe /proc/1/exe'
   ```
   Confirm `overmount=0 -> OK(0)`, `overmount=1 -> EPERM(1)`, and inside `podman run` compare default (`EPERM`) vs. `--security-opt unmask=ALL` (`OK`).
