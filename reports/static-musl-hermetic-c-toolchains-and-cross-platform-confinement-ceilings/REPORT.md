# Static `x86_64-unknown-linux-musl` Binaries, Hermetic C Toolchains vs. `rust-lld`, and macOS/Windows Confinement Ceilings

## Summary

- **Static `x86_64-unknown-linux-musl` eliminates dynamic-loader hijacking (`PT_INTERP`, `LD_PRELOAD`, `LD_AUDIT`), preserves full raw Linux UAPI syscalls, and forces a process boundary from `rustc_private`:**
  - Compiling with `rustc 1.100.0` (`--target x86_64-unknown-linux-musl -C target-feature=+crt-static -C link-self-contained=yes`) yields a **`4.75 MiB` static-PIE (`ET_DYN` with `PT_DYNAMIC` and ZERO `PT_INTERP`)** binary (or `ET_EXEC` with `-C relocation-model=static`), completely immune to both `LD_PRELOAD` and `LD_AUDIT` (which both executed injected `.so` code on the `gnu` dynamic binary), while executing raw `prctl(PR_SET_DUMPABLE, 0)`, `close_range`, `landlock_create_ruleset`, and `openat2` identically to `glibc`.
  - **Empirical nuance on `rustc-dev` for `*-musl`:** Contrary to outdated folklore that `rustc-dev` is absent for musl, Rust `1.100.0` and `nightly-2026-11-25` manifests **do** ship `rustc` and `rustc-dev` for 6 musl hosts (including `x86_64-unknown-linux-musl`; `llvm-tools` has `0` musl hosts). However, inspecting the released `1.100.0-x86_64-unknown-linux-musl/bin/rustc` via `readelf` proves it is **dynamically linked** (`PT_INTERP: /lib/ld-musl-x86_64.so.1`, `DT_NEEDED: [librustc_driver-acefe5a7d5555ad0.so (296 MiB), libc.so]`) and fails immediately on standard glibc Linux hosts (`rc = 127`, missing `/lib/ld-musl-x86_64.so.1`). Because a zero-`PT_INTERP` static-musl binary cannot dynamically link `librustc_driver-*.so`, an outer gate/checker compiled as static musl must still remain a **separate process** from any dynamic `rustc_private` MIR extractor.
- **Musl's `128 KiB` thread-stack trap and `-Wl,-z,stack-size` interact non-trivially with Rust `std::thread::spawn`:**
  - Live `pthread_getattr_np` + recursive-frame probes (`support/musl_stack_and_alloc_probe.rs`) establish the exact rule: **raw C/FFI `pthread_create(NULL)`** under musl gets **`133,824 B` (~128 KiB)** and crashes with `SIGSEGV` (`rc = 139`) at `~196 KiB` recursion; linking **`-C link-arg=-Wl,-z,stack-size=8388608`** (`PT_GNU_STACK.p_memsz = 0x800000`) raises `pthread_create(NULL)` to **`8,391,360 B` (~8 MiB)**.
  - **Critical trap:** Rust `std::thread::spawn` (`library/std/src/thread/lifecycle.rs:37-43`, `sys/thread/unix.rs:32,78`) ALWAYS calls `pthread_attr_setstacksize(..., 2 MiB)` (`DEFAULT_MIN_STACK_SIZE = 2 * 1024 * 1024`), **completely ignoring `-Wl,-z,stack-size=8388608` and capping `std::thread::spawn` at `2,099,904 B`** (`SIGABRT` `rc = 134` at `~2.4 MiB` recursion)! Raising Rust thread stacks requires `std::thread::Builder::new().stack_size(...)` or `RUST_MIN_STACK`, whereas `-Wl,-z,stack-size=...` governs only C/FFI `pthread_create(NULL)` threads.
- **Musl `mallocng` suffers up to `55x` multi-threaded heap-allocation contention vs. `glibc`, disappearing completely on zero-allocation hot loops:**
  - Concurrent small/medium heap churn (`250k` alloc+free/thread): `musl` (`mallocng`) **anti-scales** from `2.41 Mops/s` (1T) to `1.34 Mops/s` (4T, `0.56x`) and `1.53 Mops/s` (8T, `0.63x`), whereas `glibc` scales from `14.62 Mops/s` (1T) to `57.49 Mops/s` (4T) and **`83.98 Mops/s` (8T — `54.9x` faster than musl)**.
  - Zero-allocation parallel SHA-256 (`32 MiB/thread`): `musl` scales linearly to `1,005.20 MiB/s` at 8T, achieving parity with `glibc` (`1,068.26 MiB/s`).
- **True zero-C pure-Rust linking works ONLY with bundled `rust-lld` + `x86_64-unknown-linux-musl` (`+crt-static`, `link-self-contained=yes`), NOT default `x86_64-unknown-linux-gnu`:**
  - On `rustc 1.100.0`, `x86_64-unknown-linux-gnu` defaults to bundled `rust-lld` (`LLD 23.1.5` in `.comment`), **but still executes host `"cc"` as the linker driver** (`-B.../gcc-ld -fuse-ld=lld`, failing with `PATH=/nonexistent`), and invoking `rust-lld` directly fails for lack of host `-lgcc_s ... -lc`. Moreover, `-C linker-flavor=gnu-lld` is unstable on `1.100.0` and looks up external `lld` on `PATH` even on `nightly-2026-11-25`.
  - Conversely, **`--target x86_64-unknown-linux-musl -C target-feature=+crt-static -C link-self-contained=yes -C linker=<sysroot>/.../bin/rust-lld -C linker-flavor=ld.lld`** links pure-Rust executables with **`env -i PATH=/nonexistent` (`rc = 0`, zero host `gcc`/`cc`/`ld`/glibc)** and builds the full `google/zerocopy@491825bcdb` unit-test suite (`142` tests, `49.99 MiB` static-PIE, zero `PT_INTERP`) cleanly (`rc = 0`).
  - Whenever a build invokes the `cc` crate (`cc 1.5.1`), five ambient host levers (`CFLAGS`, `CC`, `AR`, `CPATH`/headers, `PATH`) silently mutate `lib*.a` SHA-256 digests and runtime behavior (`ambient_val`: `1` vs. `42`, `777`, `888`, `999`).
- **macOS (`macos-15` Apple Silicon) and Windows (`windows-2022`/`windows-2025`) impose hard architectural ceilings on unprivileged local confinement:**
  - On **macOS**, `sandbox-exec` (Seatbelt) is deprecated with broad Mach/XPC (`pboard`, `SecurityServer`, `cfprefsd`) escape surfaces if misconfigured; Apple Silicon requires signatures on all binaries, yet ad-hoc signed binaries (`CS_ADHOC`) without Hardened Runtime (`CS_RUNTIME = 0x10000`) remain vulnerable to `DYLD_INSERT_LIBRARIES`; default APFS is case-insensitive and **normalization-preserving on disk yet normalization-insensitive on lookup** (unlike HFS+'s forced NFD rewrite); and `Virtualization.framework` requires entitlements unavailable on nested GitHub-hosted `macos-15` VMs.
  - On **Windows**, unprivileged `AppContainer` (`DeriveAppContainerSidFromAppContainerName`) denies access to arbitrary `%USERPROFILE%`/`.rustup`/workspace directories lacking `ALL APPLICATION PACKAGES` (`S-1-15-2-1`) ACEs, breaking `rustc`/`link.exe`/MSVC without recursive NTFS DACL mutation; DLL hijacking requires BOTH `/DEPENDENTLOADFLAG:0x800` (static imports) and `SetDefaultDllDirectories(LOAD_LIBRARY_SEARCH_SYSTEM32)` (dynamic loads); NTFS exposes reserved device names, trailing dot/space stripping, unprivileged directory junctions (`IO_REPARSE_TAG_MOUNT_POINT`), and Alternate Data Streams (`:$DATA`); `.bat`/`.cmd` spawning triggered `CVE-2024-24576` (mitigated in Rust `>= 1.77.2` via `make_bat_command_line`); and shared consoles remain exposed to `WriteConsoleInput` unless isolated via `CREATE_NEW_CONSOLE`/`DETACHED_PROCESS`.

## Applicability

This report builds on companion corpus reports without repeating their coverage:
- [`toolchain-multiplexers-dynamic-loader-isolation-and-component-economics`](../toolchain-multiplexers-dynamic-loader-isolation-and-component-economics/REPORT.md) covers `glibc` `DT_RPATH`/`DT_RUNPATH` non-inheritance and `rustc-dev` sizing on `x86_64-unknown-linux-gnu`.
- [`hermetic-ffi-build-graph-binding-linker-attestation-and-inlined-asm-tracking`](../hermetic-ffi-build-graph-binding-linker-attestation-and-inlined-asm-tracking/REPORT.md) covers Cargo `build.rs` verify-vs-build divergence, `.rlib` bundling, and `rust-lld` `--no-dependent-libraries`.
- [`ci-happens-before-sinks-outer-gate-taint-latching-and-cross-platform-confinement`](../ci-happens-before-sinks-outer-gate-taint-latching-and-cross-platform-confinement/REPORT.md) covers high-level Linux/macOS/Windows confinement asymmetry and GitHub Actions runner specs.

Findings here apply to:
1. **Static Linux `x86_64-unknown-linux-musl` vs. `x86_64-unknown-linux-gnu`** on **`rustc 1.100.0`** (`0ef1bc386059596dada8fb65b50425aab2ea637a`) and **`rustc 1.102.0-nightly`** (`2026-11-25`), **`google/zerocopy@491825bcdbd10e1357c10658819c148da26a9cdd`**, and **`cc 1.5.1`** (`rust-lang/cc-rs@fa70fd3ca7dd`), verified live on Debian Linux `7.1.6` (`x86_64`, `gcc 15.2.0-17`).
2. **macOS `macos-15` Apple Silicon (`arm64`)** and **Windows Server `2022`/`2025` (`x64`)**, synthesized from primary upstream OS and compiler documentation and Rust `1.100.0` `library/std` source.

## Findings

### 1. Static `x86_64-unknown-linux-musl` Compilation, ELF Security, Stack-Size Trap, `mallocng`, and `rustc-dev`

Basis: execution (`support/musl_stack_and_alloc_probe.rs`, `readelf`, Channel v2 manifests) + source (`rust-lang/rust@0ef1bc386` `library/std/src/thread/lifecycle.rs`, `sys/thread/unix.rs`) + derived

#### 1.1 ELF Structure, `LD_PRELOAD`/`LD_AUDIT` Immunity, and Raw Syscalls (`rustc 1.100.0`)

| Build Target & Flags | Size | ELF Type | `PT_INTERP` | `PT_DYNAMIC` | `PT_GNU_STACK` `MemSiz` | `LD_PRELOAD` / `LD_AUDIT` | Raw Syscalls (`dumpable0`, `close_range`, `landlock`, `openat2`) |
| :--- | ---: | :--- | :--- | :--- | :--- | :--- | :--- |
| `x86_64-unknown-linux-musl` `+crt-static` `link-self-contained=yes` (default) | `4,753,864 B` | **`ET_DYN`** (static-PIE) | **None** | Present (`0x180 B`, self-reloc) | `0x0` | **Immune** / **Immune** | `0`, `0`, ABI `9`, `ENOENT (2)` |
| `x86_64-unknown-linux-musl` `+crt-static` `relocation-model=static` | `4,732,360 B` | **`ET_EXEC`** | **None** | **None** | `0x0` | **Immune** / **Immune** | Identical |
| `x86_64-unknown-linux-musl` `+crt-static` `-Wl,-z,stack-size=2097152` | `4,753,944 B` | **`ET_DYN`** (static-PIE) | **None** | Present | **`0x200000`** (`2 MiB`) | **Immune** / **Immune** | Identical |
| `x86_64-unknown-linux-gnu` `+crt-static` | `5,638,856 B` | **`ET_DYN`** (static-PIE) | **None** | Present (`0x130 B`) | `0x0` | **Immune** / **Immune** | Identical *(caveat: static glibc NSS/DNS calls `dlopen` host `.so`s and lacks cross-distro portability)* |
| `x86_64-unknown-linux-gnu` (default dynamic) | `4,602,232 B` | `ET_DYN` (PIE) | `/lib64/ld-linux-x86-64.so.2` | Present (`0x1d0 B`) | `0x0` | **`LD_PRELOAD_HIJACKED`** / **`LD_AUDIT_FIRED`** | Identical |

Note that static-PIE (`ET_DYN` with zero `PT_INTERP`) retains ASLR randomization (unlike `ET_EXEC`) while completely eliminating the kernel's invocation of a userspace ELF interpreter (`ld-linux.so`), guaranteeing `LD_PRELOAD`, `LD_AUDIT`, and `LD_LIBRARY_PATH` have zero effect before `main()`.

#### 1.2 The Musl `128 KiB` Thread-Stack Trap vs. Rust `std::thread::spawn` (`2 MiB`) and `-Wl,-z,stack-size`

Each recursive frame in `parse_nested_expr` allocates a `4,096 B` stack buffer (`depth=48` consumes `~196 KiB`; `depth=600` consumes `~2.4 MiB`). Measuring actual allocated stack size via `pthread_getattr_np` inside the spawned thread yields:

| Binary & Link Flags | Thread API / Env | Observed Stack (`pthread_getattr_np`) | Depth `48` (`~196 KiB`) | Depth `600` (`~2.4 MiB`) |
| :--- | :--- | ---: | :--- | :--- |
| `musl` default (`PT_GNU_STACK = 0`) | Raw `pthread_create(NULL)` (C/FFI) | **`133,824 B`** (`~128 KiB` + TLS) | **`SIGSEGV` (`rc = 139`)** | `SIGSEGV` (`rc = 139`) |
| `musl` default (`PT_GNU_STACK = 0`) | Raw `pthread_create(NULL)`, depth `16` (`~64 KiB`) | `133,824 B` | `OK` (`rc = 0` at depth `16`) | — |
| `musl` `-C link-arg=-Wl,-z,stack-size=8388608` | Raw `pthread_create(NULL)` (C/FFI) | **`8,391,360 B`** (`~8 MiB`) | **`OK` (`rc = 0`)** | **`OK` (`rc = 0`)** |
| `musl` default | `std::thread::spawn` | **`2,099,904 B`** (`~2 MiB`) | **`OK` (`rc = 0`)** | **`SIGABRT` (`rc = 134`, stack overflow)** |
| **`musl` `-C link-arg=-Wl,-z,stack-size=8388608`** | **`std::thread::spawn`** | **`2,099,904 B` (`-z,stack-size` IGNORED!)** | `OK` (`rc = 0`) | **`SIGABRT` (`rc = 134`, stack overflow!)** |
| `musl` default + `RUST_MIN_STACK=8388608` | `std::thread::spawn` | **`8,391,360 B`** (`~8 MiB`) | `OK` (`rc = 0`) | **`OK` (`rc = 0`)** |
| `musl` default | `thread::Builder::new().stack_size(8 MiB)` | **`8,391,360 B`** (`~8 MiB`) | `OK` (`rc = 0`) | **`OK` (`rc = 0`)** |
| `glibc` dynamic | Raw `pthread_create(NULL)` | `8,388,608 B` (`RLIMIT_STACK`) | `OK` (`rc = 0`) | **`OK` (`rc = 0`)** |
| `glibc` dynamic | `std::thread::spawn` | `2,097,152 B` (`2 MiB`) | `OK` (`rc = 0`) | **`SIGABRT` (`rc = 134`, stack overflow)** |

**Source cause (`rust-lang/rust@0ef1bc386`):** `library/std/src/thread/lifecycle.rs:37-43` computes `stack_size` from `RUST_MIN_STACK` or `DEFAULT_MIN_STACK_SIZE` (`2 * 1024 * 1024` in `library/std/src/sys/thread/unix.rs:32`), and `sys/thread/unix.rs:78-80` unconditionally invokes `pthread_attr_setstacksize(attr, max(stack, min_stack_size(attr)))`. Consequently:
- Musl's `128 KiB` default hits **C/C++ FFI threads (`pthread_create(NULL)`)** immediately and is raised by `-Wl,-z,stack-size=...`.
- Rust `std::thread::spawn` threads ignore `PT_GNU_STACK` (`-Wl,-z,stack-size`) entirely and are capped at `2 MiB` on **both** musl and glibc unless explicitly raised via `thread::Builder::new().stack_size(...)` (or `RUST_MIN_STACK`). Deep recursive parsers (NDJSON/AST/expression evaluators) running on worker threads must therefore pass explicit `Builder::stack_size` in code rather than relying on linker flags.

#### 1.3 Multi-Threaded `mallocng` Contention vs. Zero-Allocation Parallel SHA-256 (`1`, `4`, `8` Threads)

| Workload | Threads | `musl` static-PIE (`mallocng`) | `glibc` dynamic (`ptmalloc2`) | `glibc / musl` Ratio |
| :--- | ---: | ---: | ---: | ---: |
| **Heap churn (`250k` alloc+free/thread, `64–2048 B`)** | 1 | `2.41 Mops/s` (`103.64 ms`) | `14.62 Mops/s` (`17.10 ms`) | **`6.1x`** |
| **Heap churn (`250k` alloc+free/thread, `64–2048 B`)** | 4 | **`1.34 Mops/s`** (`744.26 ms`, `0.56x` vs 1T) | `57.49 Mops/s` (`17.40 ms`, `3.93x` vs 1T) | **`42.9x`** |
| **Heap churn (`250k` alloc+free/thread, `64–2048 B`)** | 8 | **`1.53 Mops/s`** (`1,308.56 ms`, `0.63x` vs 1T) | `83.98 Mops/s` (`23.82 ms`, `5.74x` vs 1T) | **`54.9x`** |
| **Zero-alloc parallel SHA-256 (`32 MiB/thread`)** | 1 | `181.63 MiB/s` (`176.18 ms`) | `199.60 MiB/s` (`160.32 ms`) | `1.10x` |
| **Zero-alloc parallel SHA-256 (`32 MiB/thread`)** | 4 | `756.08 MiB/s` (`169.29 ms`) | `569.01 MiB/s` (`224.95 ms`) | `0.75x` |
| **Zero-alloc parallel SHA-256 (`32 MiB/thread`)** | 8 | **`1,005.20 MiB/s`** (`254.68 ms`, `5.53x` vs 1T) | **`1,068.26 MiB/s`** (`239.64 ms`, `5.35x` vs 1T) | **`1.06x` (parity)** |

#### 1.4 `rustc-dev` Musl Manifest Audit & Process-Boundary Architecture

Inspecting both `1.100.0` (`manifest sha256: 8265ca1d...`) and `nightly-2026-11-25` (`manifest sha256: dea8ac6f...`) Channel v2 manifests plus the unpacked `1.100.0-x86_64-unknown-linux-musl` toolchain:
- **Shipped targets:** `rustc` and `rustc-dev` are `available = true` for `6` musl host triples (`x86_64`, `aarch64`, `loongarch64`, `powerpc64`, `powerpc64le`, `riscv64gc`), while `llvm-tools` has `0` musl hosts and `rust-std` has `13` musl targets.
- **Dynamic linkage constraint:** `1.100.0-x86_64-unknown-linux-musl/bin/rustc` has `Type: DYN`, **`PT_INTERP: /lib/ld-musl-x86_64.so.1`**, `DT_RPATH: [$ORIGIN/../lib]`, and `DT_NEEDED: [librustc_driver-acefe5a7d5555ad0.so (296 MiB), libc.so]`. Running it on a glibc Linux host exits immediately with **`rc = 127` (`cannot execute: required file not found`)**.
- **Architectural consequence (derived):** Even though `rustc-dev` exists for *dynamic* musl hosts (e.g., Alpine Linux), a portable zero-`PT_INTERP` static-musl executable **cannot** link `librustc_driver-*.so` or `dlopen` proc-macros. High-assurance verification architectures targeting standard Debian/Ubuntu glibc hosts therefore require a clean process boundary: a static-musl outer gate/auditor binary (`ET_DYN`, zero `PT_INTERP`) orchestrating a dynamically linked `rustc_private` MIR extractor subprocess (inside a scrubbed environment/sandbox).

---

### 2. Hermetic C Toolchains (`c-sysroot`, OCI Digest, `zig cc`, Zero-C) and Bundled `rust-lld`

Basis: execution (`support/probe_cc_ambient_inputs.sh`, `rustc 1.100.0` & `nightly-2026-11-25` linking probes on `google/zerocopy@491825bcdb`) + documentation + derived

#### 2.1 Bundled `rust-lld` vs. Ambient `cc` Driver on Pure-Rust Builds

| Configuration (`rustc 1.100.0` / `nightly-2026-11-25`) | `PATH=/nonexistent` Result | Exact Mechanism Observed |
| :--- | :--- | :--- |
| `x86_64-unknown-linux-gnu` default | **FAIL** (`could not exec the linker 'cc'`) | `.comment` confirms `rustc 1.100.0` already uses bundled `LLD 23.1.5` by default (`-C linker-features=+lld`), **but still invokes host `"cc"`** (`-B<sysroot>/bin/gcc-ld -fuse-ld=lld`) to locate host CRT objects and glibc (`-lgcc_s -lutil -lrt -lpthread -lm -ldl -lc`). |
| `x86_64-unknown-linux-gnu` `-C linker-flavor=gnu-lld` | **FAIL** (`unstable` on `1.100.0`; `could not exec 'lld'` on `nightly`) | Requires `-Z unstable-options` on `1.100.0`; on `nightly-2026-11-25`, invokes bare `"lld"` from `PATH` (not bundled `rust-lld`) and still requires host `-lgcc_s ... -lc`. |
| `x86_64-unknown-linux-gnu` `-C linker=<sysroot>/.../rust-lld -C linker-flavor=ld.lld` | **FAIL** (`unable to find library -lgcc_s ... -lc`) | Bypasses `cc`, proving `x86_64-unknown-linux-gnu` lacks self-contained CRT/libc objects. |
| `x86_64-unknown-linux-musl` `+crt-static` `link-self-contained=yes` (default linker) | **FAIL** (`could not exec the linker 'cc'`) | Supplies self-contained `rcrt1.o`, `crti.o`, `crtbeginS.o`, `libc.a`, `libunwind.a`, but still invokes `"cc"` as the linker driver unless `-C linker` is overridden. |
| **`x86_64-unknown-linux-musl` `+crt-static` `link-self-contained=yes` `-C linker=<sysroot>/.../rust-lld -C linker-flavor=ld.lld`** | **`PASS (rc = 0)`** (`zero_c_pure_rust_ok`) | **100% zero-C, zero-`cc`, zero-host-glibc linking!** Built a working static-PIE (`ET_DYN`, zero `PT_INTERP`) binary with `env -i PATH=/nonexistent`, and linked the full **`google/zerocopy@491825bcdb`** unit-test binary (`142` tests, `49,995,616 B` unstripped static-PIE, zero `PT_INTERP`, `rc = 0` in `16.97 s`). |

#### 2.2 Ambient Host Inputs Read by `cc` Crate (`cc 1.5.1`)

Running `support/probe_cc_ambient_inputs.sh` against byte-identical `helper.c` and `src/main.rs` produced **five distinct `libambient_helper.a` SHA-256 digests and four distinct runtime outputs** solely from ambient environment/PATH changes:

| Probe Variant | Ambient Mutation | Runtime Output (`ambient_val`) | `ar` Intercepted? | `libambient_helper.a` SHA-256 (prefix) |
| :--- | :--- | :--- | :--- | :--- |
| `baseline` | Clean (`CC`, `CFLAGS`, `AR`, `CPATH` unset) | `1` | no | `aef277d50d086b26` |
| `cflags_mod` | `CFLAGS="-DAMBIENT_MAGIC=42"` | **`42`** | no | `4f03aa9ae74e28f2` |
| `cc_mod` | `CC=<wrapper injecting -DAMBIENT_MAGIC=777>` | **`777`** | no | `7a3ce49edf551780` |
| `path_hijack` | `PATH=<dir with cc shim>:/usr/bin:/bin` | **`888`** | no | `bd4dc7a3ddd6b40e` |
| `cpath_header` | `CPATH=<dir shadowing <stdint.h>>` | **`999`** | no | `0703bbcc7034c0ee` |
| `ar_mod` | `AR=<wrapper>` | `1` | **`yes`** | `aef277d50d086b26` |

#### 2.3 Quantitative Comparison of Hermetic C-Toolchain Strategies

| Strategy | Approximate Artifact Footprint | Host Ambient Coupling Eliminated | Complexity & Limitations |
| :--- | :--- | :--- | :--- |
| **(a) Zero-C Pure-Rust (`rust-lld` + `x86_64-unknown-linux-musl` `link-self-contained=yes`)** | **`+12 MiB`** (`rust-lld`, already in toolchain) + **`~39 MiB`** (`rust-std-x86_64-unknown-linux-musl.tar.xz`) | **100%** (zero `cc`, zero `/usr/include`, zero host `libc`) | Works **only** for pure-Rust crates (no `cc`/`cmake`/C-FFI `build.rs`, no dynamic `rustc_private` linking). |
| **(b) `zig cc` (`hermetic_cc_toolchain`)** | **`~40–50 MiB`** compressed tarball (bundles Clang + `lld` + multi-target `musl`/`glibc` headers & CRT) | Eliminates host `gcc`/`clang`, `/usr/include`, host `glibc` version drift | Non-standard C compiler driver (occasional `cc-rs` flag/ASM quirks with GCC-only extensions; adds Zig/Clang to build TCB; `minisign`-pinned via ZSF key). |
| **(c) Pinned Minimal OCI Base Digest (`ubuntu@sha256:...` + pinned `gcc`/headers)** | **`~81 MiB`** base rootfs (`docker.io/library/ubuntu` `80.7 MiB` observed) + **`~559 MiB`** unpacked `/usr/include` (`147 MiB`) + `/usr/lib/gcc` (`412 MiB`) | Seals full filesystem/header/compiler tree via OCI digest + container mount namespace | Coarse granularity (`~247 ms` startup per invocation); requires OCI runtime/registry; does not cross-compile natively to macOS/Windows. |
| **(d) Merkle-Pinned `c-sysroot` (Nix/Bazel `cc_toolchain` closure)** | **`~400–600 MiB`** unpacked (`gcc` + `binutils` + `glibc`/`linux-headers`, e.g., `559 MiB` measured locally for `/usr/include` + `/usr/lib/gcc`) | Seals exact compiler, archiver, headers, and CRT with `--sysroot` + scrubbed `CC`/`CFLAGS`/`CPATH`/`PATH` | Highest initial packaging/relocation effort (`-isysroot`, `-nostdinc`, `rpath`/wrapper scripts), but supports unmodified GCC/Clang C/C++ FFI builds without container daemon overhead. |

---

### 3. macOS (`macos-15` Apple Silicon) and Windows (`windows-2022`/`windows-2025`) Confinement Ceilings

Basis: documentation (Apple Developer Documentation, Microsoft Learn Win32 Security) + source (`rust-lang/rust@0ef1bc386` `library/std/src/sys/process/windows.rs:295-355`) + derived

#### 3.1 macOS (`macos-15` Apple Silicon `arm64`) Confinement Ceilings and Portability Traps

| Surface | Authoritative Platform Behavior | Confinement Ceiling / Failure Mode |
| :--- | :--- | :--- |
| **`sandbox-exec(1)` / Seatbelt (`sandbox_init(3)`)** | Formally **deprecated** since OS X `10.8` / macOS `10.12`; undocumented Scheme-like SBPL rules executed by XNU's TrustedBSD MACF hook. No unprivileged mount/PID/network namespace equivalent exists in XNU. | Allow-default profiles or broad `(allow mach-lookup)` rules expose privileged XPC/Mach brokers (`com.apple.pasteboard.1` clipboard exfiltration/poisoning, `com.apple.SecurityServer` Keychain requests, `com.apple.cfprefsd.*` preferences, `com.apple.distributed_notifications.*`). Conversely, over-tightening `(deny mach-lookup)` breaks CoreFoundation/`dyld` startup in standard CLI tools. |
| **`DYLD_INSERT_LIBRARIES`, Hardened Runtime, and Ad-Hoc Signing** | On Apple Silicon (`arm64`), XNU/AMFI requires every executable to carry a code signature — including locally built tools, which receive **ad-hoc (`CS_ADHOC = 0x0002` / `CS_LINKER_SIGNED = 0x20000`)** signatures via `codesign -s -` / `ld`. `dyld` ignores `DYLD_INSERT_LIBRARIES` (and other `DYLD_*` vars) **only** when the binary carries **Hardened Runtime (`CS_RUNTIME = 0x10000`)** without `com.apple.security.cs.allow-dyld-environment-variables` (or is setuid/restricted). | Locally compiled Rust/C binaries on Apple Silicon are ad-hoc signed **without** `CS_RUNTIME`, leaving `DYLD_INSERT_LIBRARIES` fully active. Hardening an outer gate against loader injection requires signing with `codesign --options runtime` (Hardened Runtime) **and** scrubbing all `DYLD_*` variables before spawning children. |
| **APFS Case-Insensitivity & Unicode Normalization** | Default macOS APFS is **case-insensitive, case-preserving, normalization-preserving on disk, and normalization-insensitive on lookup** (hashing case-folded + canonically normalized names in `j_drec_hashed_key_t`). Unlike legacy HFS+ (which forcibly rewrote filenames to NFD on disk), APFS stores exact submitted UTF-8 bytes (NFC or NFD) while treating NFC and NFD forms as colliding paths. | Path-allowlist or receipt-manifest checks that compare raw UTF-8 path strings (`"Cargo.toml"` vs. `"cargo.toml"`, or NFC vs. NFD accented names) can suffer check-vs-use mismatches: a denylist rule matching exact byte string `A` can be bypassed via differently-cased or differently-normalized alias `A'` that APFS resolves to the identical inode. Directory traversal (`readdir`) also returns hash order rather than lexicographic order. |
| **`Virtualization.framework` (`VZVirtualMachine` / `apple/container`)** | Hardware-accelerated lightweight **Linux** guest microVMs on Apple Silicon (not native macOS binary confinement); requires `com.apple.security.virtualization` entitlement and a Linux kernel + rootfs image. | **Unavailable on GitHub-hosted `macos-15` runners** (nested virtualization is absent on hosted macOS VMs); on developer Macs, incurs VM boot + virtio-fs overhead and cannot execute native Mach-O binaries inside the Linux guest. |

#### 3.2 Windows (`windows-2022` / `windows-2025`) Confinement Ceilings and Portability Traps

| Surface | Authoritative Platform Behavior | Confinement Ceiling / Failure Mode |
| :--- | :--- | :--- |
| **Unprivileged `AppContainer` + Job Objects with `rustc`/`link.exe`/MSVC** | `CreateAppContainerProfile` / `DeriveAppContainerSidFromAppContainerName` (`userenv.h`) + `PROC_THREAD_ATTRIBUTE_SECURITY_CAPABILITIES` runs a child with a low-privilege AppContainer token that denies network (absent `internetClient` capability SID) and denies access to any securable object lacking an ACE for either the specific AppContainer SID or `ALL APPLICATION PACKAGES` (`S-1-15-2-1`). `JOB_OBJECT_LIMIT_KILL_ON_JOB_CLOSE` tears down the full process tree on handle close. | Windows grants `ALL APPLICATION PACKAGES` read/execute on `C:\Windows\System32` and `C:\Program Files`, **NOT** on `%USERPROFILE%`, `.rustup`, `.cargo`, `%TEMP%`, or arbitrary developer repository workspaces. Spawning `rustc` or MSVC `link.exe` inside an AppContainer therefore fails with `ERROR_ACCESS_DENIED` unless the outer gate recursively mutates NTFS DACLs on toolchain, temp, and workspace trees (slow, leaves residual ACLs on crash, fails on non-NTFS/network volumes, and provides zero mount virtualization). |
| **DLL Search-Order Hijacking (`SetDefaultDllDirectories` + `/DEPENDENTLOADFLAG`)** | Default Win32 DLL loading searches the executable's directory (and historically CWD) before `System32`, enabling DLL planting if untrusted files coexist in or near the binary directory. `SetDefaultDllDirectories(LOAD_LIBRARY_SEARCH_SYSTEM32)` (`0x800`) restricts runtime `LoadLibrary` calls, **but executes only after `main()` starts**. | Static import-table DLL dependencies load *before* `main()`. Full closure requires **both** linking the outer gate with MSVC `/DEPENDENTLOADFLAG:0x800` (`IMAGE_LOAD_CONFIG_DIRECTORY.DependentLoadFlags = LOAD_LIBRARY_SEARCH_SYSTEM32`, or `0xA00` if app-dir DLLs are required) **and** calling `SetDefaultDllDirectories(LOAD_LIBRARY_SEARCH_SYSTEM32)` + `SetDllDirectoryW("")` at startup. |
| **NTFS Path Traps (Reserved Names, Trailing Dots/Spaces, Junctions, ADS)** | Win32 path parsing intercepts legacy DOS device names (`CON`, `PRN`, `AUX`, `NUL`, `COM1`–`COM9`, `LPT1`–`LPT9`, `CONIN$`, `CONOUT$`) in any directory; silently strips trailing `.` and space characters (unless bypassed via `\\?\` verbatim paths); supports Alternate Data Streams (`file.txt:stream:$DATA`); and lets **unprivileged users create NTFS Directory Junctions (`IO_REPARSE_TAG_MOUNT_POINT = 0xA0000003`)** without `SeCreateSymbolicLinkPrivilege` (which gates `IO_REPARSE_TAG_SYMLINK = 0xA000000C` outside Developer Mode). | Unprivileged adversarial build scripts can plant directory junctions to redirect outer-gate reads/deletes outside the workspace, hide payloads in ADS (`:$DATA`), or bypass extension/filename allowlists via trailing dots/spaces or reserved device names. Defenses require rejecting reparse points (`FILE_FLAG_OPEN_REPARSE_POINT` + attribute check), rejecting `:` in relative path components, rejecting reserved names/trailing dots, and opening paths relative to directory handles (`NtCreateFile` / `GetFinalPathNameByHandleW`). |
| **`PATHEXT` / `.bat`/`.cmd` Quoting (`CVE-2024-24576`)** | On Windows, `CreateProcessW` cannot directly execute `.bat`/`.cmd` scripts; `std::process::Command` resolves `PATHEXT` and delegates batch targets to `cmd.exe`, whose metacharacter quoting differs from CRT `argv` splitting (`CVE-2024-24576`, CVSS `10.0` in Rust `< 1.77.2`). | Verified in `rust-lang/rust@0ef1bc386` (`library/std/src/sys/process/windows.rs:299-330`): Rust `>= 1.77.2` checks `has_bat_extension` (via `GetFullPathNameW` for non-verbatim paths) and routes through `args::make_bat_command_line`, returning `InvalidInput` for unescapably hazardous arguments. Outer gates should still resolve explicit `.exe` paths directly and never spawn untrusted `.bat`/`.cmd` shims. |
| **`WriteConsoleInput` Console Injection** | Any process sharing an attached Windows console session can call `WriteConsoleInputW` to inject synthetic keystrokes into the parent shell's input buffer (analogous to Linux `TIOCSTI`). | Spawn untrusted children with `CREATE_NO_WINDOW` or `DETACHED_PROCESS` (or `CREATE_NEW_CONSOLE` / isolated ConPTY pseudoconsole) and redirected pipe handles (`PROC_THREAD_ATTRIBUTE_HANDLE_LIST`) so the child cannot attach to the parent's console buffer. |

## Boundaries

- **Live macOS and Windows host execution (`not examined` dynamically):** All Linux static-musl, `rust-lld`, `google/zerocopy`, and `cc 1.5.1` findings were verified by live execution on Linux `7.1.6` (`x86_64`). macOS (`macos-15`) and Windows (`windows-2022`/`windows-2025`) confinement ceilings are synthesized from authoritative Apple/Microsoft documentation and Rust `1.100.0` `library/std` source, not live macOS/Windows execution probes.
- **`zig cc` live compilation probe (`not examined` dynamically):** `zig` was not installed on the test host; `zig cc` footprint (`~40–50 MiB`) and bundling properties are drawn from upstream `ziglang/zig` and `hermetic_cc_toolchain` documentation rather than a local build benchmark.
- **Alternative Rust global allocators on musl (`not examined` dynamically):** Swapping `#[global_allocator]` to `mimalloc` or `jemalloc` is the standard mitigation for `mallocng`'s `55x` multi-threaded heap contention, but was not benchmarked inside `support/musl_stack_and_alloc_probe.rs` (which kept zero external crate dependencies).
- **`x86_64-unknown-linux-gnu` `+crt-static` NSS/DNS behavior (`known not to apply` as a drop-in musl substitute):** Although `rustc -C target-feature=+crt-static` linked our syscall-only binary on glibc with zero `PT_INTERP`, static glibc binaries still attempt runtime `dlopen` of host `libnss_*.so` on DNS/user lookups and are tied to the exact host glibc version; static `musl` remains the portable zero-`PT_INTERP` Linux target.

## Evidence

All live measurements and source inspections were conducted on `2026-12-11` on Debian Linux `7.1.6` (`x86_64`, `gcc 15.2.0-17`):

- **Rust `1.100.0` (`0ef1bc386059596dada8fb65b50425aab2ea637a`) & `nightly-2026-11-25` (`739adecd4`):**
  - Channel v2 manifests (`1.100.0` SHA-256 `8265ca1d3ad5912461c870284754eed75541b0d52afbe2c06331d5066d4896a3`, `nightly-2026-11-25` SHA-256 `dea8ac6ff59d01c786c98389eab7d1c715cac3dfe9eb7cb8a3fd8cc4583bf2b7`): verified `rustc` and `rustc-dev` available for 6 musl hosts, `llvm-tools` available for `0` musl hosts, `rust-std-1.100.0-x86_64-unknown-linux-musl.tar.xz` SHA-256 `9d5211bc7b40195f9700a6f9133831832a32f50d0e2a2c0ae8af801e7656de5c`.
  - Unpacked `1.100.0-x86_64-unknown-linux-musl/bin/rustc` inspected with `readelf -h -l -d`: `ET_DYN`, `PT_INTERP: /lib/ld-musl-x86_64.so.1`, `DT_NEEDED: [librustc_driver-acefe5a7d5555ad0.so, libc.so]`, `rc = 127` on glibc host.
  - `library/std/src/thread/lifecycle.rs:25-55`, `library/std/src/sys/thread/unix.rs:25-115` (`DEFAULT_MIN_STACK_SIZE = 2 * 1024 * 1024`, `pthread_attr_setstacksize`).
  - `library/std/src/sys/process/windows.rs:295-355` (`has_bat_extension`, `GetFullPathNameW`, `make_bat_command_line`).
- **Preserved runnable probes in `support/`:**
  - `support/musl_stack_and_alloc_probe.rs`: live execution produced the exact ELF table (`readelf -h -l`), `LD_PRELOAD`/`LD_AUDIT` immunity receipts, `pthread_getattr_np` stack-size and overflow matrix (`133,824 B` vs. `2,099,904 B` vs. `8,391,360 B`), and `1/4/8`-thread `mallocng` vs. `glibc` allocation & SHA-256 throughput tables.
  - `support/probe_cc_ambient_inputs.sh`: live execution against `cc 1.5.1` (`rust-lang/cc-rs@fa70fd3ca7dd`) produced all 6 ambient mutation receipts (`baseline` `1`, `CFLAGS` `42`, `CC` `777`, `PATH` `888`, `CPATH` `999`, `AR` intercepted).
- **`google/zerocopy@491825bcdbd10e1357c10658819c148da26a9cdd`:** linked targeting `x86_64-unknown-linux-musl` with bundled `rust-lld` (`-C linker-flavor=ld.lld -C target-feature=+crt-static -C link-self-contained=yes`), producing a `49,995,616 B` `ET_DYN` zero-`PT_INTERP` test binary executing `142` registered unit tests cleanly (`rc = 0`).
- **Primary OS documentation:** Apple Developer Documentation (APFS case/normalization hashing, Hardened Runtime `CS_RUNTIME`, `sandbox-exec`/`sandbox_init` deprecation, `Virtualization.framework`); Microsoft Learn Win32 Security (`CreateAppContainerProfile`/`DeriveAppContainerSidFromAppContainerName`, `ALL APPLICATION PACKAGES` `S-1-15-2-1`, Job Objects, `SetDefaultDllDirectories`/`/DEPENDENTLOADFLAG:0x800`, NTFS reparse tags `IO_REPARSE_TAG_MOUNT_POINT` vs. `IO_REPARSE_TAG_SYMLINK`, ADS, `WriteConsoleInput`).

## Revalidation

1. **Re-run the static-musl ELF, stack-trap, `LD_AUDIT`, and `mallocng` benchmark suite** (using an isolated `RUSTUP_HOME` so host toolchains remain untouched):
   ```bash
   rustc -O --target x86_64-unknown-linux-musl -C target-feature=+crt-static -C link-self-contained=yes \
     support/musl_stack_and_alloc_probe.rs -o /tmp/musl_def
   rustc -O --target x86_64-unknown-linux-musl -C target-feature=+crt-static -C link-self-contained=yes \
     -C link-arg=-Wl,-z,stack-size=8388608 support/musl_stack_and_alloc_probe.rs -o /tmp/musl_z8m
   readelf -h -l /tmp/musl_def | grep -E "Type:|INTERP|GNU_STACK"
   /tmp/musl_def raw-pthread 48   # expect rc=139 (128 KiB overflow)
   /tmp/musl_z8m raw-pthread 600  # expect rc=0 (8 MiB via PT_GNU_STACK)
   /tmp/musl_z8m std-spawn 600    # expect rc=134 (std ignores -z,stack-size!)
   RUST_MIN_STACK=8388608 /tmp/musl_def std-spawn 600  # expect rc=0
   for t in 1 4 8; do /tmp/musl_def bench-alloc "$t" 250000; /tmp/musl_def bench-sha256 "$t" 32; done
   ```
2. **Re-verify zero-C pure-Rust `rust-lld` linking with empty `PATH`:**
   ```bash
   SYSROOT=$(rustc --print sysroot)
   env -i PATH=/nonexistent "$SYSROOT/bin/rustc" -O --target x86_64-unknown-linux-musl \
     -C target-feature=+crt-static -C link-self-contained=yes \
     -C linker="$SYSROOT/lib/rustlib/x86_64-unknown-linux-gnu/bin/rust-lld" -C linker-flavor=ld.lld \
     /tmp/hello.rs -o /tmp/hello_musl && /tmp/hello_musl
   ```
3. **Re-run the `cc` crate ambient input probe:**
   ```bash
   CC_CRATE_PATH=/path/to/cc-1.5.1 bash support/probe_cc_ambient_inputs.sh
   ```
4. **Re-check `rust-lang/rust` Channel v2 manifests and `std` defaults:** Inspect `pkg.rustc-dev.target."x86_64-unknown-linux-musl"` in newer `channel-rust-*.toml` manifests, and diff `library/std/src/sys/thread/unix.rs` (`DEFAULT_MIN_STACK_SIZE`) and `library/std/src/sys/process/windows.rs` (`make_bat_command_line`) against `0ef1bc386059596dada8fb65b50425aab2ea637a`.
