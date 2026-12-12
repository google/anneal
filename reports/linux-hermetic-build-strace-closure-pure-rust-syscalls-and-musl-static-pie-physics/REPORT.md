# Linux Hermetic Build `strace` Closures, Pure-Rust Direct-Syscall Confinement (`x86_64`/`aarch64`), and Genuine `musl 1.2.5` Static-PIE Physics

## Summary

Empirical `strace` build-closure audits, live Linux `7.1.6` kernel confinement tests, ELF64 binary discrimination, `x86_64`/`aarch64` machine-code stack-probe disassembly, and an `18/18` real `google/zerocopy@d633d6be` proof-cone benchmark on `rustc 1.102.0-nightly (3ef0c22cd)` (LLVM `23.1.5`), bundled `musl 1.2.5`, `glibc 2.43`, `gcc 15.2.0`, and `leanprover/con-ron@cc268a98` establish four concrete results:

1. **Eliminating C shims and host `cc` reduces unpinned host semantic build inputs from `95` files to `0` (`193` -> `77` -> `32` total opened files):**
   - **Regime A** (`gcc 15.2.0 -O2 -fPIE -c` C confinement shim + `ar rcs` + `rustc 1.102.0-nightly (3ef0c22cd, x86_64-unknown-linux-gnu, +crt-static, static-PIE)`) executes `6` host C-toolchain binaries (`gcc`, `cc1`, `x86_64-linux-gnu-as`, `ar`, `cc`, `collect2`) and opens **`193` unique files**, including **`95` unpinned host semantic build inputs** (`27` Linux UAPI headers, `49` C/GCC headers, `15` host CRT objects and static archives, and `4` BFD/LTO plugins under `/usr/lib/bfd-plugins/` that transitively load host `libLLVM.so.19.1`, `libLLVM.so.21.1`, `libz3.so.4`, and `libxml2.so.16` just to archive one `.o` file) plus `17` C-toolchain/plugin shared libraries and `2` locale/gconv files (`[execution]`).
   - **Regime B0** (pure-Rust `std` compiled with `rustc 1.102.0-nightly (3ef0c22cd, x86_64-unknown-linux-gnu, +crt-static, static-PIE)`, zero C shim) eliminates all `76` headers and BFD plugins but still invokes host `cc` and `collect2`, opening **`15` unpinned host CRT/archive files** (`88` unique files total) (`[execution]`).
   - **Regime B** (pure-Rust `std` compiled with `rustc 1.102.0-nightly (3ef0c22cd, x86_64-unknown-linux-musl, +crt-static, -C link-self-contained=yes, -C linker=<sysroot>/rust-lld, -C linker-flavor=ld.lld)` under `env -i PATH=/nonexistent`) executes **`0` host C-toolchain binaries**, reads **`0` `/usr/include/*` headers**, and has **`0` unpinned host semantic build inputs** (`77` unique files total: `48` pinned sysroot files including `7` self-contained `musl 1.2.5` CRT/libc objects, `12` kernel pseudo-fs paths, `9` workspace/temp files, and only the `8` host runtime files required to run the dynamically linked `rustc`/`rust-lld` host processes themselves) (`[execution]`).
   - **Regime C** (`#![no_std] #![no_main]` pure-Rust direct-syscall confinement trampoline linked with `rust-lld -nostdlib`) eliminates `crt*.o`, `libc.a`, and `libunwind.a` completely (`0` host semantic inputs, `32` unique files total, only **`2` pinned `.rlib`s**: `libcore` + `libcompiler_builtins`), producing a working **`2,968 B` unstripped (`2,520 B` stripped) `ET_DYN` static-PIE** or **`2,088 B` unstripped (`1,680 B` stripped) `ET_EXEC`** binary that requires a `#[unsafe(naked)]` `_start` stack-alignment stub on `x86_64` to avoid `movaps` `SIGSEGV` (`[execution]`).
2. **A zero-`libc`, zero-C-header pure-Rust `core::arch::asm!` confinement binary (`support/pure_rust_confinement.rs`) enforces full Landlock + seccomp-bpf + `close_range` + `prctl` + `setrlimit`/`prlimit64` confinement live on Linux `7.1.6`, exposing three non-obvious Linux ABI traps:**
   - Executed live as a static-PIE `musl 1.2.5` binary compiled with `env -i PATH=/nonexistent`, `pure_rust_confinement --self-test` verifies Landlock ABI `9`, `PR_SET_CHILD_SUBREAPER == 1`, `PR_SET_NO_NEW_PRIVS == 1`, `RLIMIT_CORE == (0, 0)`, leaked FD `3` closed by `close_range` (`EBADF = 9`), allowed read-only sentinel read (`true`), allowed-dir write denied by Landlock (`EACCES = 13`), out-of-sandbox read denied by Landlock (`EACCES = 13`), and `socket`/`ptrace` blocked by seccomp-bpf (`EPERM = 1`) — requiring **only `1` Landlock directory rule** (zero `/lib`, `/lib64`, `/usr/lib`, or `/etc/ld.so.cache` exposure, vs. `3` directories + `/etc/ld.so.cache` for the dynamically linked `glibc 2.43` build) (`[execution]`).
   - **Three critical Linux UAPI traps verified empirically:** (i) `struct landlock_path_beneath_attr` is `#[repr(C, packed)]` (`12 B`, `parent_fd` at offset `8`), whereas `struct sock_fprog` is `#[repr(C)]` (`16 B`, `filter` at offset `8`, NOT packed); (ii) `O_DIRECTORY` and `O_NOFOLLOW` are **permuted between `x86_64` and `aarch64`** (`O_DIRECTORY`: `0x10000` on `x86_64` vs. `0x4000` on `aarch64`; `O_NOFOLLOW`: `0x20000` on `x86_64` vs. `0x8000` on `aarch64`, where `0x10000` is `O_DIRECT` and `0x20000` is `O_LARGEFILE`), so hardcoding `x86_64` bits silently drops symlink/directory enforcement on `aarch64`; (iii) Linux `execve(2)` **resets `PR_SET_DUMPABLE` back to `1`** for readable non-setuid executables (`dumpable_post_exec = 1`), so `PR_SET_DUMPABLE(0)` protects only the pre-`execve` trampoline unless re-applied in the child alongside `RLIMIT_CORE = 0` (`[source]` + `[execution]`).
3. **A 2-part positive ELF64 static-PIE `musl` discriminator (`support/elf_musl_discriminator.py`) achieves `0/8` false rejections on genuine `musl 1.2.5` / `#![no_std]` static-PIE binaries and `9/9` (`100%`) rejection of `glibc 2.43` static-PIE, dynamic PIE, and `ET_EXEC` binaries — even after `strip --strip-all`:**
   - Genuine `musl 1.2.5` static-PIE binaries emit `ET_DYN`, `0` `PT_INTERP`, `0` `DT_NEEDED`, **`0` `NT_GNU_ABI_TAG` (`type 1`)** (while optionally carrying `NT_GNU_BUILD_ID` `type 3` when linked with `--build-id=sha1`), **`0` `R_X86_64_IRELATIVE`**, `0` `STT_GNU_IFUNC`, `1` `.init_array` entry (`0` for `#![no_std]`), and `0` `_dl_open`/`gconv`/`nss` symbols. Every tested `glibc 2.43` static-PIE binary retains `NT_GNU_ABI_TAG = 1`, `22–29` `R_X86_64_IRELATIVE`, `2–3` `.init_array` entries, and the `GNU C Library` banner even after full symbol stripping (`[execution]`).
   - Direct disassembly (`objdump -d` / `--emit=asm`) confirms `rustc 1.102.0-nightly (3ef0c22cd)` emits **inline 4 KiB stack-probe loops** (`"stack-probes": {"kind": "inline"}`) on BOTH `x86_64-unknown-linux-musl` (`sub $0x1000, %rsp; movq $0x0, (%rsp)`) and `aarch64-unknown-linux-musl` (`sub sp, sp, #1, lsl #12; ldr xzr, [sp]`) (`[source]` + `[execution]`).
4. **Genuine `musl 1.2.5` static-PIE `con-ron@cc268a98 --no-default-features` (built with zero host `gcc`) passes all `18/18` real `google/zerocopy@d633d6be` proof cones cleanly at `LEAN_STACK_SIZE_KB=32768` (`32 MiB`) and confirms `mallocng` multi-thread anti-scaling:**
   - All `18` exported `zerocopy` cones (`19`th unit `05_layout_add_scaled_metadata` fails earlier in Lean `v4.35.0` kernel elaboration with `maxRecDepth`, producing no NDJSON export) pass `18/18` (`rc = 0`) across all five tested binary/thread configurations.
   - At `--jobs=1`, `con-ron (cc268a98, x86_64-unknown-linux-musl static-PIE, mallocng, --jobs=1)` completes all `18/18` cones in **`38.24 s`** total wall time (`1.07x–1.28x`, median `1.19x` vs. `con-ron (cc268a98, x86_64-unknown-linux-gnu dynamic PIE, glibc 2.43 ptmalloc2, --jobs=1)` at `32.08 s`) with **`11.5%` lower peak RSS** (`161.96 MiB` vs. `182.95 MiB`). At `--jobs=4`, `musl 1.2.5` `mallocng` **anti-scales to `44.27 s`** (`55.19 s` kernel `sys` time vs. `1.10 s` on `glibc 2.43 --jobs=4` at `13.72 s` — **`1.84x–4.87x` slower**, median `2.93x`, aggregate `3.23x`). On `con-ron@cc268a98`, `LEAN_STACK_SIZE_KB` of `128`, `2048`, and `16384` KiB all abort with `SIGABRT` (`rc = 134`), while `32768` KiB (`32 MiB`) passes `18/18` (`[execution]`).

## Applicability

This report builds on and extends three companion corpus reports without repeating their settled mechanics:
- [`linux-static-pie-glibc-gc-sections-vs-musl-and-elf64-rlib-audit-baseline`](../linux-static-pie-glibc-gc-sections-vs-musl-and-elf64-rlib-audit-baseline/REPORT.md) established `glibc 2.43` `--gc-sections` `_dl_open`/NSS/`gconv` retention chains, pre/post-`main` CRT templates, and `.rlib` LTO-bitcode auditing.
- [`static-musl-hermetic-c-toolchains-and-cross-platform-confinement-ceilings`](../static-musl-hermetic-c-toolchains-and-cross-platform-confinement-ceilings/REPORT.md) established `rustc 1.100.0` static-musl `LD_PRELOAD`/`LD_AUDIT` immunity, synthetic `mallocng` microbenchmarks, `cc 1.5.1` ambient mutation levers, and macOS/Windows confinement ceilings.
- [`con-ron-musl-overflow-checks-parser-differentials-and-proof-holes`](../con-ron-musl-overflow-checks-parser-differentials-and-proof-holes/REPORT.md) established `con-ron@dd8d8218` and `f8771bc9` reproducibility, parser differentials, Lean proof-hole audits, and 4-cone + `Init` scaling on `rustc 1.100.0`.

Findings in this report apply to:
1. **Build-input closure & pure-Rust confinement (`x86_64` live execution + `aarch64` ABI/asm verification):** `rustc 1.102.0-nightly (3ef0c22cdb86ac42dc6b8f0f1ec36857daa6f2a1)` (LLVM `23.1.5`) with bundled `rust-lld` and self-contained `musl 1.2.5` (`rust-std-x86_64-unknown-linux-musl`), contrasted against `gcc 15.2.0` (`x86_64-linux-gnu`) and `glibc 2.43` on Linux `7.1.6` (`x86_64`, Landlock ABI `9`, `strace 6.18`).
2. **`con-ron` `18/18` real `zerocopy` proof-cone scaling:** `leanprover/con-ron@cc268a983e189e86385df0c671c4c494a9bf8eb8` compiled from source (`--no-default-features`, `[profile.release]` `overflow-checks = true`, `lto = "fat"`, `codegen-units = 1`, system allocator) with `rustc 1.102.0-nightly (3ef0c22cd)` across all `18` Lean `v4.35.0` NDJSON exports from `google/zerocopy@d633d6be90c9699564b24e856b1d51b4bcbe8f47` (`v0.8.66`).

On `rustc 1.102.0-nightly (3ef0c22cd)`, `-C linker-flavor=ld.lld` is stable for direct `rust-lld` invocation without host `cc`, whereas `-C linker-flavor=gnu-lld` still requires `-Z unstable-options`. Exact opened-file counts for host C toolchains vary across Linux distributions (e.g., Debian usrmerge symlink paths `/usr/lib/linux/uapi/x86/asm/*.h` and installed `/usr/lib/bfd-plugins/*.so`), whereas the `0` unpinned host semantic build-input invariant for Regimes B and C depends only on `rust-lld` + `link-self-contained=yes` (Regime B) or `-nostdlib` (Regime C).

## Findings

### 1. Complete `strace` Build-Input Closure Audit Across Four Linux `x86_64` Regimes

Basis: `execution` (`support/strace_closure_audit.py` running `strace -f -e trace=%file,execve -s 256` on clean offline builds with `rustc 1.102.0-nightly (3ef0c22cd)` and `gcc 15.2.0`)

#### 1.1 Exact Opened-File and Subprocess Closure Matrix

Every regime produced an executable verified live (`runtime_check_rc = 0`). Files opened by `strace` are partitioned into mutually exclusive categories separating **semantic build inputs** (headers, CRT objects, static archives, BFD/LTO plugins whose bytes or code flow into the emitted binary) from **host process runtime files** (shared libraries and `/etc/ld.so.cache` required merely to launch the dynamically linked `rustc`/`rust-lld` host processes):

| Build Regime (Explicit Comparator Label) | Host C-Toolchain `execve`s | Unpinned Host Semantic Build Inputs | Unpinned Host C-Toolchain / Plugin Runtime `.so` & Locale | Unpinned Host `rustc`/`rust-lld` Runtime (`.so` + `ld.so.cache`) | Pinned Rust Sysroot Files (`.rlib`/`.rmeta`/CRT/`.so`) | Kernel Pseudo-FS (`/proc`/`/sys`/`/dev`) | Workspace / Temp Files | Total Unique Opened Files | Emitted Binary (Unstripped / Stripped) |
| :--- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| **Regime A:** `gcc 15.2.0 (-O2 -fPIE -c)` C confinement shim + `ar rcs` + `rustc 1.102.0-nightly (3ef0c22cd, x86_64-unknown-linux-gnu, +crt-static, static-PIE)` | **`6`** (`gcc`, `cc1`, `x86_64-linux-gnu-as`, `ar`, `cc`, `collect2`) | **`95`** (`27` UAPI + `49` C headers + `15` CRT/archives + `4` BFD plugins) | **`19`** (`7` compiler libs + `10` plugin `.so`s + `2` locale/gconv) | `8` (`7` `.so` + `ld.so.cache`) | `41` (`19` rlib, `19` rmeta, `3` `.so`) | `13` | `17` | **`193`** | `5,547,440 B` / `1,195,824 B` |
| **Regime B0 (contrast):** Pure-Rust `std` (`support/pure_rust_confinement.rs`), `rustc 1.102.0-nightly (3ef0c22cd, x86_64-unknown-linux-gnu, +crt-static, static-PIE)`, zero C shim | **`2`** (`cc`, `collect2`) | **`15`** (host CRT + static archives) | `0` | `8` | `41` (`19` rlib, `19` rmeta, `3` `.so`) | `12` | `12` | **`88`** | `5,603,016 B` / `1,239,088 B` |
| **Regime B:** Pure-Rust `std` (`support/pure_rust_confinement.rs`), `rustc 1.102.0-nightly (3ef0c22cd, x86_64-unknown-linux-musl, +crt-static, link-self-contained=yes, rust-lld, ld.lld)` under `env -i PATH=/nonexistent` | **`0`** | **`0`** | **`0`** | `8` | `48` (`19` rlib, `19` rmeta, `7` musl CRT/libc, `3` `.so`) | `12` | `9` | **`77`** | `4,981,800 B` / `480,200 B` |
| **Regime C (`ET_DYN` static-PIE):** `#![no_std] #![no_main]` direct-syscall confinement trampoline, `rustc 1.102.0-nightly (3ef0c22cd, x86_64-unknown-linux-musl, -C opt-level=z -C panic=abort, -C link-self-contained=no, rust-lld -nostdlib -pie --no-dynamic-linker)` | **`0`** | **`0`** | **`0`** | `8` | **`6`** (`2` rlib [`libcore`, `libcompiler_builtins`], `2` rmeta, `2` `.so`) | `11` | `7` | **`32`** | **`2,968 B` / `2,520 B`** |
| **Regime C (`ET_EXEC` static):** Same `#![no_std] #![no_main]` trampoline with `-C relocation-model=static` and `rust-lld -nostdlib -static` | **`0`** | **`0`** | **`0`** | `8` | **`6`** (`2` rlib, `2` rmeta, `2` `.so`) | `11` | `7` | **`32`** | **`2,088 B` / `1,680 B`** |

#### 1.2 Exact Categorized Unpinned Host Inventory in Regime A (`122` Non-Sysroot Host Files)

1. **Linux UAPI headers (`27` files):** `20` under `/usr/include/{linux,asm-generic}/` (`linux/{audit,bpf_common,close_range,elf-em,errno,falloc,filter,landlock,openat2,posix_types,prctl,seccomp,stddef,types}.h` and `asm-generic/{bitsperlong,errno-base,errno,int-ll64,posix_types,types}.h`) plus `7` resolved Debian UAPI targets under `/usr/lib/linux/uapi/x86/asm/{bitsperlong,errno,posix_types,posix_types_64,types,unistd,unistd_64}.h`.
2. **Host C / glibc / GCC headers (`49` files):** `/usr/include/{errno,fcntl,features,features-time64,stdc-predef,stdint,unistd}.h`, `40` headers under `/usr/include/x86_64-linux-gnu/{bits,gnu,sys}/`, and `2` GCC private headers (`/usr/lib/gcc/x86_64-linux-gnu/15/include/{stddef,stdint}.h`).
3. **Host CRT objects and static C archives (`15` files — identical set in Regime A and Regime B0):** `/usr/lib/x86_64-linux-gnu/{rcrt1.o,crti.o,crtn.o,libc.a,libm.a,libm-2.43.a,libmvec.a,libpthread.a,librt.a,libdl.a,libutil.a}` and `/usr/lib/gcc/x86_64-linux-gnu/15/{crtbeginS.o,crtendS.o,libgcc.a,libgcc_eh.a}`.
4. **Host BFD/LTO plugins (`4` files) + plugin-pulled host `.so`s (`10` files) — hidden `ar` closure blast radius:** Simply running `ar rcs libconfine_shim.a confinement_shim.o` scans `/usr/lib/bfd-plugins/` and `/usr/lib/x86_64-linux-gnu/bfd-plugins/` and `dlopen`s **`LLVMgold-19.so`, `LLVMgold-21.so`, `liblto_plugin.so`, and `libdep.so`**, which transitively load `10` unrelated host shared libraries (`libLLVM.so.19.1`, `libLLVM.so.21.1`, `libz3.so.4`, `libxml2.so.16`, `libstdc++.so.6`, `libedit.so.2`, `libffi.so.8`, `libtinfo.so.6`, `libbsd.so.0`, `libmd.so.0`) into the build process.
5. **Host GCC/binutils compiler-support libraries (`7` files):** `libgmp.so.10`, `libmpfr.so.6`, `libmpc.so.3`, `libisl.so.23`, `libzstd.so.1`, `libbfd-2.47-system.so`, `libsframe.so.3`.
6. **Host OS config/locale (`3` files in Regime A; `1` in Regimes B0/B/C):** `/etc/ld.so.cache` (all regimes), plus `/usr/lib/locale/locale-archive` and `/usr/lib/x86_64-linux-gnu/gconv/gconv-modules.cache` (Regime A only).
7. **Host `rustc`/`rust-lld` process runtime `.so`s (`7` files — irreducible floor for dynamically linked host `rustc`):** `/usr/lib/x86_64-linux-gnu/{libc.so.6,libdl.so.2,libgcc_s.so.1,libm.so.6,libpthread.so.0,librt.so.1,libz.so.1}`.

#### 1.3 Pinned Sysroot Closure Delta (Regime B vs. Regime C) and `#![no_std]` `_start` Alignment Trap

- **Regime B** links `7` pinned self-contained `musl 1.2.5` objects from `<sysroot>/lib/rustlib/x86_64-unknown-linux-musl/lib/self-contained/` (`rcrt1.o`, `crti.o`, `crtbeginS.o`, `crtendS.o`, `crtn.o`, `libc.a`, `libunwind.a`) plus `19` `.rlib` + `19` `.rmeta` sysroot crates and `3` sysroot `.so`s (`librustc_driver`, `libLLVM`, `libstd-*.so`).
- **Regime C** (`-C link-self-contained=no -C link-arg=-nostdlib`) reduces the pinned sysroot closure to **`0` CRT objects, `0` `libc.a`, `0` `libunwind.a`**, and only **`2` `.rlib`s** (`libcore-*.rlib` and `libcompiler_builtins-*.rlib`) plus `2` `.rmeta`s and `2` sysroot `.so`s (`librustc_driver`, `libLLVM`).
- **`x86_64` `_start` stack-alignment trap (observed live):** Writing `pub extern "C" fn _start() -> !` directly in `#![no_std] #![no_main]` causes **`SIGSEGV` (`rc = -11`)** when LLVM emits aligned SSE `movaps` stack-buffer stores (e.g., initializing `[SockFilter; 7]`), because the Linux `x86_64` kernel enters `_start` with `RSP % 16 == 0` whereas System V `extern "C"` expects `RSP % 16 == 8` (after a `call`). Wrapping `_start` in `#[unsafe(naked)]` (`and rsp, -16; call rust_entry`) eliminates the fault (`rc = 0`, `nostd_confined_ok`).

---

### 2. Pure-Rust Direct-Syscall Confinement Prototype and `x86_64` vs. `aarch64` Linux ABI Invariants

Basis: `execution` (`support/pure_rust_confinement.rs` live on Linux `7.1.6` + host C UAPI `sizeof`/`offsetof` verifier) + `source` (`/usr/include/linux/{landlock,seccomp,filter,audit,prctl,close_range}.h`, `/usr/include/x86_64-linux-gnu/asm/unistd_64.h`, `/usr/include/asm-generic/unistd.h`, `libc 0.2.191`)

#### 2.1 Live Kernel Enforcement Receipt (`support/pure_rust_confinement.rs --self-test`)

Compiled cleanly under `-D warnings` with zero `libc` crate and zero C headers, both the static-PIE `musl 1.2.5` build (`env -i PATH=/nonexistent`, `4,981,800 B`) and the dynamic `glibc 2.43` build (`4,666,696 B`) passed every kernel confinement assertion (`rc = 0`):

| Confinement Check (Executed in Confined Child After `execve`) | Static-PIE `musl 1.2.5` (`rustc 1.102`, `rust-lld`) | Dynamic `glibc 2.43` (`rustc 1.102`) | Kernel Mechanism Proven |
| :--- | :--- | :--- | :--- |
| Parent `landlock_create_ruleset(VERSION)` | ABI **`9`** | ABI **`9`** | `NR_LANDLOCK_CREATE_RULESET (444)` |
| Parent `prctl(PR_SET_CHILD_SUBREAPER, 1)` -> `PR_GET_CHILD_SUBREAPER` | **`1`** | **`1`** | `NR_PRCTL (157)` |
| Landlock directory rules required to `execve` self | **`1`** (`<allow_dir>` only + binary file FD) | **`3`** (`<allow_dir>`, `/usr/lib`, `/usr/lib64` + `/etc/ld.so.cache`) | Static-PIE `musl` needs zero `/lib`/`/usr` Landlock exposure |
| Pre-`execve` `PR_SET_DUMPABLE(0)` -> `PR_GET_DUMPABLE` | `0` (verified pre-exec) | `0` (verified pre-exec) | Fails closed (`exit 112`) if not `0` |
| Post-`execve` `PR_GET_DUMPABLE` (before child re-lock) | **`1`** *(kernel reset!)* | **`1`** *(kernel reset!)* | Linux `execve(2)` resets dumpable on readable non-setuid binaries |
| Post-`execve` child `PR_SET_DUMPABLE(0)` -> `PR_GET_DUMPABLE` | **`0`** | **`0`** | Child can re-lock dumpable to `0` |
| Child `PR_GET_NO_NEW_PRIVS` | **`1`** | **`1`** | Survives `execve`; gates unprivileged Landlock & seccomp |
| Child `getrlimit(RLIMIT_CORE)` | **`(0, 0)`** | **`(0, 0)`** | Survives `execve`; disables core dumps even after dumpable reset |
| Child `read(leaked_fd = 3)` (opened without `O_CLOEXEC` in parent) | **`EBADF (9)`** | **`EBADF (9)`** | `close_range(3, u32::MAX, 0)` (`NR 436`) closed leaked FD |
| Child `openat(<allow_dir>/ok.txt, O_RDONLY)` + `read` | **`true`** (`ALLOWED_SENTINEL`) | **`true`** (`ALLOWED_SENTINEL`) | Landlock `LANDLOCK_RULE_PATH_BENEATH` read allowlist |
| Child `openat(<allow_dir>/ok.txt, O_WRONLY)` | **`EACCES (13)`** | **`EACCES (13)`** | Landlock read-only enforcement |
| Child `openat(<deny_dir>/secret.txt, O_RDONLY)` | **`EACCES (13)`** | **`EACCES (13)`** | Landlock out-of-sandbox denial |
| Child `socket(AF_INET, SOCK_STREAM, 0)` | **`EPERM (1)`** | **`EPERM (1)`** | `seccomp(SECCOMP_SET_MODE_FILTER)` BPF `SECCOMP_RET_ERRNO \| EPERM` |
| Child `ptrace(PTRACE_TRACEME, 0, 0, 0)` | **`EPERM (1)`** | **`EPERM (1)`** | `seccomp` BPF filter + `AUDIT_ARCH_X86_64` verification |

#### 2.2 Exact `x86_64` vs. `aarch64` Linux UAPI ABI Matrix & Divergence Traps

| ABI Surface | `x86_64` Linux UAPI | `aarch64` Linux UAPI (`asm-generic`) | Verified Ground Truth / Pitfall |
| :--- | :--- | :--- | :--- |
| **Syscall instruction & registers** | `syscall`; nr=`rax`, args=`rdi,rsi,rdx,r10,r8,r9`, ret=`rax`, clobbers `rcx`,`r11` | `svc #0`; nr=`x8`, args=`x0..x5`, ret=`x0`, preserves callee-saved `x19..x29,sp` | Must declare `lateout("rcx") _, lateout("r11") _` on `x86_64` |
| **Error return decoding (`IS_ERR_VALUE`)** | `(raw as usize) >= (-4095isize as usize)` (`-4095..=-1`) | Identical (`-4095..=-1`) | Do **not** test `raw < 0` (high `mmap` addresses can set bit 63 on some configs) |
| **`openat` / `close` / `read` / `exit_group`** | `257` / `3` / `0` / `231` | `56` / `57` / `63` / `94` | `aarch64` has **no** legacy `open(2)` syscall; always use `openat(AT_FDCWD, ...)` |
| **`fork` / `vfork` / `clone` / `clone3`** | `57` / `58` / `56` / `435` | *none* / *none* / `220` / `435` | `aarch64` has **no** `fork(2)` or `vfork(2)`; use `clone(SIGCHLD=17, 0, 0, 0, 0)` or `clone3`. Never return from a Rust function after `vfork` (corrupts parent stack frame); `clone3` with a new child stack requires an assembly trampoline before touching Rust locals; in multithreaded parents, run only async-signal-safe raw syscalls between `fork`/`clone` and `execve` (zero allocator/stdio locks). |
| **`execve` / `wait4` / `prctl` / `seccomp`** | `59` / `61` / `157` / `317` | `221` / `260` / `167` / `277` | Completely different numbers across arches |
| **`getrlimit` / `setrlimit` / `prlimit64`** | `97` / `160` / `302` | `163` / `164` / `261` | `prlimit64` uniformly handles 64-bit limits and target PIDs |
| **`socket` / `ptrace`** | `41` / `101` | `198` / `117` | BPF seccomp filters MUST match arch-specific numbers after checking `seccomp_data.arch` |
| **`close_range` / `landlock_{create,add,restrict}`** | `436` / `444` / `445` / `446` | `436` / `444` / `445` / `446` | Unified across all architectures (`>= 424` kernel syscall numbering) |
| **`AUDIT_ARCH_*`** | `0xc000_003e` (`EM_X86_64 = 62`) | `0xc000_00b7` (`EM_AARCH64 = 183`) | Mandatory first check in seccomp-bpf to block x32/compat syscall-table confusion |
| **`O_CLOEXEC` / `O_PATH`** | `0x80000` (`0o2000000`) / `0x200000` (`0o10000000`) | `0x80000` / `0x200000` | Identical across `x86_64` and `aarch64` |
| **`O_DIRECTORY` / `O_NOFOLLOW` / `O_DIRECT`** | **`0x10000` / `0x20000` / `0x4000`** | **`0x4000` / `0x8000` / `0x10000`** | **CRITICAL TRAP:** Permuted between `x86_64` and `aarch64` (`0x20000` is `O_LARGEFILE` on `aarch64`). Hardcoding `x86_64` values silently disables `O_DIRECTORY` and `O_NOFOLLOW` on `aarch64`! Also, on usrmerge Debian/Ubuntu, `/lib` and `/lib64` are symlinks, so `O_PATH \| O_DIRECTORY \| O_NOFOLLOW` returns `ELOOP` unless paths are canonicalized first. |
| **`struct landlock_path_beneath_attr`** | `size = 12 B`, `allowed_access@0`, `parent_fd@8` | Identical (`12 B`) | **`#[repr(C, packed)]` REQUIRED** (`__attribute__((packed))` in `/usr/include/linux/landlock.h:181`). Unpacked `#[repr(C)]` is `16 B`. |
| **`struct landlock_ruleset_attr`** | `size = 24 B` (Linux `7.1.6` ABI `9`: `fs`, `net`, `scoped`; `8 B` for ABI `1` prefix) | Identical | `landlock_create_ruleset` takes explicit `size` parameter (`>= 8`, `<= sizeof(kernel struct)`) |
| **`struct sock_fprog` & `struct sock_filter`** | `sock_fprog`: `size = 16 B` (`len: u16 @ 0`, `6 B` pad, `filter: *const @ 8`); `sock_filter`: `8 B` | Identical (`16 B`, `8 B`) | **`#[repr(C)]` (NOT packed!)** — packing `sock_fprog` shifts `filter` to offset `2` and fails `seccomp` with `EFAULT`/`EINVAL` |
| **`struct seccomp_data` & `struct rlimit64`** | `seccomp_data`: `64 B` (`nr@0`, `arch@4`); `rlimit64`: `16 B` | Identical | BPF loads `nr` at byte offset `0`, `arch` at byte offset `4` |

---

### 3. Genuine `musl 1.2.5` Static-PIE ELF Audit, 2-Part Positive Discriminator, Inline `probe-stack`, and Thread-Stack Cliff

Basis: `execution` (`support/elf_musl_discriminator.py`, `readelf -n`, `objdump -d`, `rustc --print target-spec-json`, `--emit=asm`, live thread-stack probes)

#### 3.1 2-Part Positive Static-PIE `musl` ELF64 Discriminator (`17`-Binary Empirical Matrix)

`support/elf_musl_discriminator.py` parses ELF64 headers, program headers, dynamic table, sections, notes, relocations, and symbols directly from binary bytes (avoiding `readelf` text-format pitfalls) and enforces a **2-part positive predicate**:
- **Part 1 (Static-PIE Structural Invariant):** `e_type == ET_DYN (3)`, `PT_INTERP` absent (`0`), `PT_DYNAMIC` present, and `DT_NEEDED == 0`.
- **Part 2 (Zero-`glibc` / Zero-IFUNC / Zero-`dlopen` Invariant):** `NT_GNU_ABI_TAG` (`owner == "GNU"`, `type == 1`) == `0` *(while explicitly permitting optional `NT_GNU_BUILD_ID` `type == 3`)*, `R_X86_64_IRELATIVE` (or `R_AARCH64_IRELATIVE`) == `0`, `STT_GNU_IFUNC` (`st_info & 0xf == 10`) == `0`, `.init_array` entries `<= 1`, `_dl_open`/`dlopen`/`gconv`/`nss` symbols == `0`, and `GNU C Library` string marker absent.

| Binary (Explicit Comparator Label) | Size (B) | `e_type` | `PT_INTERP` | `DT_NEEDED` | `NT_GNU_ABI_TAG` (`type 1`) | `NT_GNU_BUILD_ID` (`type 3`) | `IRELATIVE` | `STT_GNU_IFUNC` | `.init_array` Entries | `dlopen` / `gconv` / `nss` Syms | Discriminator Verdict |
| :--- | ---: | :--- | :--- | ---: | ---: | ---: | ---: | ---: | ---: | :--- | :--- |
| `01` `rustc 1.102 (musl 1.2.5 static-PIE, fn main(){})` | `4,926,416` | `ET_DYN` | None | `0` | **`0`** | `0` | **`0`** | **`0`** | `1` | `0 / 0 / 0` | **ACCEPT** |
| `02` `rustc 1.102 (musl 1.2.5 static-PIE, --build-id=sha1)` | `4,926,456` | `ET_DYN` | None | `0` | **`0`** | **`1`** | **`0`** | **`0`** | `1` | `0 / 0 / 0` | **ACCEPT** *(allows build-id!)* |
| `03` `01` after `strip --strip-all` | `409,872` | `ET_DYN` | None | `0` | **`0`** | `0` | **`0`** | **`0`** | `1` | `0 / 0 / 0` | **ACCEPT** |
| `04` `pure_rust_confinement` (`rustc 1.102, musl 1.2.5 static-PIE`) | `4,981,800` | `ET_DYN` | None | `0` | **`0`** | `0` | **`0`** | **`0`** | `1` | `0 / 0 / 0` | **ACCEPT** |
| `05` `04` after `strip --strip-all` | `480,200` | `ET_DYN` | None | `0` | **`0`** | `0` | **`0`** | **`0`** | `1` | `0 / 0 / 0` | **ACCEPT** |
| `06` `con-ron (cc268a98, musl 1.2.5 static-PIE, --no-default-features)` | `4,154,488` | `ET_DYN` | None | `0` | **`0`** | `0` | **`0`** | **`0`** | `1` | `0 / 0 / 0` | **ACCEPT** |
| `07` `06` after `strip --strip-all` | `1,158,368` | `ET_DYN` | None | `0` | **`0`** | `0` | **`0`** | **`0`** | `1` | `0 / 0 / 0` | **ACCEPT** |
| `16` Regime C `#![no_std]` trampoline (`musl`, `rust-lld -nostdlib -pie`) | `2,968` | `ET_DYN` | None | `0` | **`0`** | `0` | **`0`** | **`0`** | `0` | `0 / 0 / 0` | **ACCEPT** |
| `08` `rustc 1.102 (glibc 2.43 static-PIE, fn main(){})` | `5,535,088` | `ET_DYN` | None | `0` | **`1`** | `1` | **`24`** | **`38`** | **`3`** | `4 / 53 / 0` | **REJECT** (Part 2) |
| `09` `08` after `strip --strip-all` | `1,192,168` | `ET_DYN` | None | `0` | **`1`** | `1` | **`24`** | `0` *(stripped)* | **`3`** | `0 / 0 / 0` *(stripped)* | **REJECT** (Part 2: ABI tag, `IRELATIVE`, `.init_array`, banner) |
| `10` `con-ron (cc268a98, glibc 2.43 static-PIE, --no-default-features)` | `5,080,016` | `ET_DYN` | None | `0` | **`1`** | `1` | **`29`** | **`46`** | **`3`** | `4 / 53 / 2` | **REJECT** (Part 2) |
| `11` `10` after `strip --strip-all` | `1,843,536` | `ET_DYN` | None | `0` | **`1`** | `1` | **`29`** | `0` | **`3`** | `0 / 0 / 0` | **REJECT** (Part 2) |
| `12` `gcc 15.2.0 (-O2 -static-pie, glibc 2.43, int main(){})` | `801,448` | `ET_DYN` | None | `0` | **`1`** | `1` | **`22`** | **`37`** | **`2`** | `4 / 61 / 0` | **REJECT** (Part 2) |
| `13` `12` after `strip --strip-all` | `722,520` | `ET_DYN` | None | `0` | **`1`** | `1` | **`22`** | `0` | **`2`** | `0 / 0 / 0` | **REJECT** (Part 2) |
| `14` `con-ron (cc268a98, glibc 2.43 dynamic PIE, --no-default-features)` | `4,027,160` | `ET_DYN` | `ld-linux` | **`2`** | `1` | `1` | `0` | `0` | `2` | `0 / 0 / 0` | **REJECT** (Part 1 & 2) |
| `15` `rustc 1.102 (musl 1.2.5 static ET_EXEC, relocation-model=static)` | `4,904,912` | **`ET_EXEC`** | None | `0` | `0` | `0` | `0` | `0` | `1` | `0 / 0 / 0` | **REJECT** (Part 1: not PIE) |
| `17` Regime C `#![no_std]` trampoline (`rust-lld -nostdlib -static`) | `2,088` | **`ET_EXEC`** | None | `0` | `0` | `0` | `0` | `0` | `0` | `0 / 0 / 0` | **REJECT** (Part 1: not PIE) |

**Result:** **`8/8` (`0%` false rejection)** on genuine `musl 1.2.5` + `#![no_std]` static-PIE binaries (unstripped, stripped, and `--build-id=sha1`), and **`9/9` (`100%` rejection)** across all `glibc 2.43` static-PIE (unstripped and stripped), dynamic PIE, and `ET_EXEC` binaries. Notice specifically why rejecting `NT_GNU_ABI_TAG` (`type 1`) rather than all `PT_NOTE` segments is essential: `02_musl_min_spie_buildid` carries `.note.gnu.build-id` (`owner = "GNU"`, `type = 3`) while still having `NT_GNU_ABI_TAG = 0`. Meanwhile, stripping `glibc 2.43` static-PIE (`09`, `11`, `13`) removes `.symtab` (`dlopen`/`gconv`/`nss`/`STT_GNU_IFUNC` drop to `0`), yet `NT_GNU_ABI_TAG = 1`, `R_X86_64_IRELATIVE = 22–29`, `.init_array = 2–3`, and the `GNU C Library` `.rodata` banner remain intact.

#### 3.2 Inline `probe-stack` Codegen Verification (`x86_64-unknown-linux-musl` and `aarch64-unknown-linux-musl`)

Querying `rustc -Z unstable-options --print target-spec-json` on `rustc 1.102.0-nightly (3ef0c22cd)` confirms `"stack-probes": {"kind": "inline"}` and `"metadata": {"description": "... with musl 1.2.5"}` for **both** `x86_64-unknown-linux-musl` and `aarch64-unknown-linux-musl`. Direct disassembly of a `32 KiB` stack-frame function confirms live 4 KiB guard-page probing on both architectures:

- **`x86_64-unknown-linux-musl` (`objdump -d --disassemble=big_frame_32k` on static-PIE binary):**
  ```asm
  mov    %rsp,%r11
  sub    $0x8000,%r11
  .loop:
  sub    $0x1000,%rsp
  movq   $0x0,(%rsp)
  cmp    %r11,%rsp
  jne    .loop
  ```
- **`aarch64-unknown-linux-musl` (`rustc -O --target aarch64-unknown-linux-musl --emit=asm` + `--emit=llvm-ir`, emitting `"probe-stack"="inline-asm"`):**
  ```asm
  sub    x9, sp, #8, lsl #12
  .LBB0_1:
  sub    sp, sp, #1, lsl #12
  ldr    xzr, [sp]
  cmp    sp, x9
  b.ne   .LBB0_1
  ```

Because both architectures probe every `4,096 B` (`0x1000`), large Rust stack frames cannot leap over `musl 1.2.5`'s `4 KiB` thread guard page (or `16 KiB`/`64 KiB` pages on `aarch64`) into adjacent heap/thread mappings.

#### 3.3 Non-Main Thread Stack Cliff on `rustc 1.102.0-nightly (3ef0c22cd)` + `rust-lld`

Re-verifying `musl 1.2.5` thread stacks under `rustc 1.102.0-nightly (3ef0c22cd)` linked with direct `rust-lld` (`-C link-arg=-z -C link-arg=stack-size=8388608`, note no `-Wl,` prefix with `ld.lld`!) confirms:
- Raw `pthread_create(NULL)` with unset `PT_GNU_STACK = 0` allocates **`133,824 B`** (`~128 KiB`), passes `~64 KiB` recursion (`depth = 16`, `rc = 0`), and crashes with **`SIGSEGV` (`rc = -11`)** at `~192 KiB` (`depth = 48`).
- Linking `rust-lld -z stack-size=8388608` raises raw `pthread_create(NULL)` to **`8,391,360 B`** (`~8 MiB`, passes `depth = 600` / `~2.4 MiB`, `rc = 0`).
- Rust `std::thread::spawn` allocates **`2,099,904 B`** (`~2 MiB`) and **ignores `-z stack-size=8388608`**, aborting with `SIGABRT` (`rc = -6`, `has overflowed its stack`) at `depth = 600` (`~2.4 MiB`) on BOTH the `PT_GNU_STACK = 0` and `-z stack-size=8388608` binaries; `std::thread::Builder::new().stack_size(8 * 1024 * 1024)` allocates **`8,391,360 B`** and passes cleanly (`rc = 0`).

---

### 4. Genuine `musl 1.2.5` Static-PIE `con-ron@cc268a98` Scaling Across All `18/18` Real `google/zerocopy@d633d6be` Proof Cones

Basis: `execution` (`leanprover/con-ron@cc268a983e189e86385df0c671c4c494a9bf8eb8 --no-default-features --verified`, compiled with `rustc 1.102.0-nightly (3ef0c22cd)`, `overflow-checks = true`, `lto = "fat"`, `codegen-units = 1`, system allocator, measured via `/usr/bin/time -v` across all `18` exported NDJSON cones of `google/zerocopy@d633d6be`)

#### 4.1 `con-ron@cc268a98` `LEAN_STACK_SIZE_KB` Cliff on `musl 1.2.5` Static-PIE (`--jobs=1`)

In `leanprover/con-ron@cc268a98`, `crates/con-ron/src/driver.rs:49-61` sets worker stack size from `LEAN_STACK_SIZE_KB` (defaulting to `STACK_BYTES = 1 << 30`, i.e., `1 GiB`, when unset). Probing `01_usize_pointer_metadata` (`9.32 MiB`) and `06_byte_slice_into_byte_slice` (`33.96 MiB`, largest cone) establishes the exact survival floor at **`32 MiB`**:

| `LEAN_STACK_SIZE_KB` (`con-ron cc268a98`, `musl 1.2.5` static-PIE, `--jobs=1`) | `01_usize_pointer_metadata` (`9.32 MiB`) | `06_byte_slice_into_byte_slice` (`33.96 MiB`) |
| :--- | :--- | :--- |
| `128` (`128 KiB`) | **`SIGABRT` (`rc = 134`)** (`0.16 s`, `15.2 MiB`) | **`SIGABRT` (`rc = 134`)** (`0.36 s`, `35.3 MiB`) |
| `2048` (`2 MiB`) | **`SIGABRT` (`rc = 134`)** (`0.20 s`, `17.3 MiB`) | **`SIGABRT` (`rc = 134`)** (`0.34 s`, `38.3 MiB`) |
| `16384` (`16 MiB`) | **`SIGABRT` (`rc = 134`)** (`0.17 s`, `27.2 MiB`) | **`SIGABRT` (`rc = 134`)** (`0.36 s`, `42.9 MiB`) |
| **`32768` (`32 MiB`)** | **`PASS` (`rc = 0`, `0.81 s`, `39.0 MiB`)** | **`PASS` (`rc = 0`, `2.25 s`, `89.7 MiB`)** |

#### 4.2 Full `18/18` `zerocopy` Proof-Cone Benchmark (`LEAN_STACK_SIZE_KB=32768`, `--verified`)

The `19`th `zerocopy` unit, `05_layout_add_scaled_metadata`, fails prior to NDJSON export during Lean `v4.35.0` kernel elaboration (`(kernel) deep recursion detected, use set_option maxRecDepth <num>` in `Ops.lean:1874`, `rc = 2`), so it produces no NDJSON stream for external checkers. Every one of the **`18` exported `zerocopy` proof cones** passed (`rc = 0`, identical accepted declaration counts) across all five configurations:

| `zerocopy@d633d6be` Proof Cone | NDJSON Bytes | Accepted Decls | `con-ron (musl 1.2.5 static-PIE, mallocng, -j1)` Wall / Peak RSS | `con-ron (musl 1.2.5 static-PIE, mallocng, -j4)` Wall / `sys` / RSS | `con-ron (glibc 2.43 dyn PIE, ptmalloc2, -j1)` Wall / Peak RSS | `con-ron (glibc 2.43 dyn PIE, ptmalloc2, -j4)` Wall / `sys` / RSS | `con-ron (glibc 2.43 static-PIE, ptmalloc2, -j1)` Wall / Peak RSS | `musl -j1 / glibc dyn -j1` | `musl -j4 / glibc dyn -j4` |
| :--- | ---: | ---: | :--- | :--- | :--- | :--- | :--- | ---: | ---: |
| `01_usize_pointer_metadata` | `9,771,177` | `1,544` | `0.77 s` / `39.4 MiB` | `0.62 s` / `0.54 s` / `48.7 MiB` | `0.65 s` / `46.2 MiB` | `0.30 s` / `0.04 s` / `53.8 MiB` | `0.67 s` / `44.6 MiB` | `1.19x` | `2.10x` |
| `02_unit_pointer_metadata` | `14,154,368` | `1,558` | `0.94 s` / `45.2 MiB` | `1.00 s` / `1.22 s` / `56.5 MiB` | `0.76 s` / `53.3 MiB` | `0.35 s` / `0.02 s` / `67.2 MiB` | `0.80 s` / `50.6 MiB` | `1.23x` | `2.90x` |
| `03_macros_unsafe` | `9,533,640` | `1,505` | `0.75 s` / `38.3 MiB` | `0.89 s` / `1.16 s` / `41.7 MiB` | `0.65 s` / `43.8 MiB` | `0.28 s` / `0.03 s` / `51.7 MiB` | `0.69 s` / `42.3 MiB` | `1.15x` | `3.18x` |
| `04_substantive_and_frombytes_markers` | `14,353,181` | `1,607` | `1.14 s` / `49.1 MiB` | `1.20 s` / `1.35 s` / `54.8 MiB` | `0.89 s` / `64.2 MiB` | `0.44 s` / `0.04 s` / `70.1 MiB` | `0.91 s` / `62.6 MiB` | `1.28x` | `2.73x` |
| `05_sharded_tryfrombytes` | `17,081,882` | `1,967` | `1.87 s` / `50.1 MiB` | `2.40 s` / `3.24 s` / `64.5 MiB` | `1.51 s` / `71.4 MiB` | `0.54 s` / `0.05 s` / `97.6 MiB` | `1.44 s` / `68.7 MiB` | `1.24x` | `4.48x` |
| `06_byte_slice_into_byte_slice` | `35,614,454` | `2,737` | `2.19 s` / `87.3 MiB` | `1.99 s` / `1.77 s` / `112.6 MiB` | `1.84 s` / `115.7 MiB` | `0.87 s` / `0.05 s` / `161.9 MiB` | `1.82 s` / `114.1 MiB` | `1.19x` | `2.30x` |
| `08_byte_slice_split_at_unchecked` | `23,971,646` | `2,619` | `1.72 s` / `71.9 MiB` | `1.39 s` / `1.07 s` / `70.9 MiB` | `1.46 s` / `89.4 MiB` | `0.76 s` / `0.07 s` / `112.8 MiB` | `1.44 s` / `85.3 MiB` | `1.18x` | `1.84x` |
| `10_byteorder_endian_wrappers` | `16,182,127` | `2,113` | `5.25 s` / `162.0 MiB` | **`8.42 s` / `12.46 s` / `214.1 MiB`** | `4.48 s` / `182.9 MiB` | `1.73 s` / `0.09 s` / `258.2 MiB` | `4.25 s` / `181.2 MiB` | `1.17x` | **`4.87x`** |
| `11_primitive_bit_validity` | `16,294,554` | `1,947` | `2.46 s` / `95.4 MiB` | `3.93 s` / `5.78 s` / `123.3 MiB` | `2.19 s` / `113.2 MiB` | `0.92 s` / `0.10 s` / `146.8 MiB` | `2.19 s` / `113.3 MiB` | `1.12x` | `4.27x` |
| `12_nonzero_niche_bit_validity` | `16,476,824` | `2,053` | `3.33 s` / `130.9 MiB` | `4.49 s` / `6.24 s` / `139.0 MiB` | `2.62 s` / `144.5 MiB` | `1.11 s` / `0.08 s` / `173.3 MiB` | `2.62 s` / `144.0 MiB` | `1.27x` | `4.05x` |
| `13_float_str_and_atomic_bit_validity` | `18,758,590` | `2,228` | `2.47 s` / `95.8 MiB` | `2.55 s` / `3.02 s` / `137.4 MiB` | `2.21 s` / `109.9 MiB` | `0.86 s` / `0.09 s` / `149.2 MiB` | `2.14 s` / `109.5 MiB` | `1.11x` | `2.96x` |
| `14_known_layout_and_dst_layout` | `13,954,812` | `2,171` | `1.97 s` / `84.2 MiB` | `1.97 s` / `2.47 s` / `110.9 MiB` | `1.66 s` / `94.1 MiB` | `0.64 s` / `0.07 s` / `149.2 MiB` | `1.59 s` / `91.7 MiB` | `1.18x` | `3.06x` |
| `15_generic_wrapper_and_array_markers` | `17,665,230` | `2,153` | `3.97 s` / `149.6 MiB` | `3.60 s` / `4.14 s` / `166.7 MiB` | `3.20 s` / `171.2 MiB` | `1.41 s` / `0.13 s` / `223.7 MiB` | `3.36 s` / `170.8 MiB` | `1.24x` | `2.55x` |
| `16_enum_impls_and_pointer_to_metadata` | `14,183,484` | `2,554` | `1.68 s` / `60.1 MiB` | `1.99 s` / `2.26 s` / `58.8 MiB` | `1.35 s` / `70.3 MiB` | `0.59 s` / `0.03 s` / `89.9 MiB` | `1.37 s` / `69.3 MiB` | `1.24x` | `3.38x` |
| `17_slice_array_ref_tuple_instantiations` | `12,001,700` | `2,451` | `2.07 s` / `66.0 MiB` | `2.06 s` / `2.21 s` / `64.3 MiB` | `1.63 s` / `75.1 MiB` | `0.75 s` / `0.07 s` / `90.2 MiB` | `1.65 s` / `73.8 MiB` | `1.27x` | `2.76x` |
| `18_must_use_profile_v2_identities` | `22,761,310` | `2,532` | `1.85 s` / `71.2 MiB` | `2.00 s` / `2.19 s` / `76.5 MiB` | `1.72 s` / `88.7 MiB` | `0.76 s` / `0.06 s` / `114.3 MiB` | `1.59 s` / `87.6 MiB` | `1.07x` | `2.61x` |
| `19_must_use_profile_v2_aggregates` | `22,772,482` | `2,552` | `2.03 s` / `71.9 MiB` | `1.53 s` / `1.38 s` / `83.8 MiB` | `1.66 s` / `90.8 MiB` | `0.71 s` / `0.05 s` / `111.8 MiB` | `1.67 s` / `89.0 MiB` | `1.22x` | `2.15x` |
| `29_array_metadata_and_trailing_slice_bounds` | `11,934,905` | `2,467` | `1.79 s` / `61.0 MiB` | `2.23 s` / `2.69 s` / `57.9 MiB` | `1.58 s` / `74.6 MiB` | `0.71 s` / `0.03 s` / `88.7 MiB` | `1.67 s` / `70.9 MiB` | `1.13x` | `3.14x` |
| **Aggregate (`18/18` PASS)** | **`307,466,356`** | **`38,758`** | **`38.24 s`** (`35.26 u` / `2.74 s`), max **`161.96 MiB`** | **`44.27 s`** (`85.78 u` / **`55.19 s`**), max `214.07 MiB` | **`32.08 s`** (`30.97 u` / `0.90 s`), max `182.95 MiB` | **`13.72 s`** (`32.68 u` / `1.10 s`), max `258.16 MiB` | **`31.88 s`** (`30.85 u` / `0.79 s`), max `181.25 MiB` | **`1.19x`** (agg `1.19x`) | **`2.93x`** (agg **`3.23x`**) |

**Operational takeaway (derived):** Static-PIE `musl 1.2.5` `con-ron@cc268a98 --no-default-features` achieves `100%` (`18/18`) completeness on real `zerocopy` proof cones with zero host `gcc` at build time and zero `PT_INTERP`/`dlopen`/IFUNC at runtime, but MUST be invoked with **`--jobs=1`** (parallelizing across independent proof cones at the process level rather than inside one `mallocng` process, where `--jobs=4` increases total wall time by `+15.8%` and kernel `sys` time by `20.1x` vs. `musl --jobs=1`, and `50.2x` vs. `glibc --jobs=4`).

## Boundaries

- **Live `aarch64` kernel execution (`not examined` dynamically):** The `aarch64` `core::arch::asm!` syscall layer in `support/pure_rust_confinement.rs` and `aarch64` Linux UAPI constants (`O_DIRECTORY = 0x4000`, `O_NOFOLLOW = 0x8000`, `AUDIT_ARCH_AARCH64 = 0xc000_00b7`, `asm-generic` syscall numbers) were verified from Linux UAPI headers, `libc 0.2.191`, and `rustc 1.102.0-nightly (3ef0c22cd)` `--target aarch64-unknown-linux-musl` target spec + `--emit=asm`/`--emit=llvm-ir` codegen, not executed on a live `aarch64` Linux kernel.
- **`05_layout_add_scaled_metadata` (`unsupported` by upstream Lean `v4.35.0` elaboration):** This 19th `zerocopy` unit fails during Lean `v4.35.0` kernel elaboration (`maxRecDepth` in `Ops.lean:1874`) before producing an NDJSON export and therefore cannot be benchmarked in `con-ron`.
- **Host `rustc`/`rust-lld` dynamic runtime floor (`known not to apply` to build-host OS isolation):** Even in Regime B and Regime C (`0` unpinned host semantic build inputs), the released `x86_64-unknown-linux-gnu` `rustc` and `rust-lld` host executables still dynamically load `7` host `.so` files (`libc.so.6`, `libm.so.6`, `libdl.so.2`, `libpthread.so.0`, `librt.so.1`, `libgcc_s.so.1`, `libz.so.1`) and `/etc/ld.so.cache` to execute on the build host. Sealing those `8` build-host process runtime files requires a pinned container/rootfs or statically linked build-host toolchain.
- **Alternative allocators (`mimalloc`/`jemalloc`) on static-PIE `musl` (`not examined` here):** `con-ron` benchmarks deliberately used `--no-default-features` (zero external crates, zero `cc` invocation, system `mallocng` vs. `glibc 2.43 ptmalloc2`). Adding a C-based allocator (`mimalloc`/`jemalloc`) would re-introduce a C compiler (`cc`/`gcc`) into the build closure.
- **Adversarial ELF forging against the 2-part discriminator (`known not to apply` as a substitute for full pre/post-link auditing):** `support/elf_musl_discriminator.py` discriminates genuine `musl 1.2.5` static-PIE binaries from `glibc 2.43` static-PIE / dynamic / `ET_EXEC` binaries with `0%` false rejection and `100%` rejection across normal builds; a malicious linker script could strip `NT_GNU_ABI_TAG` or rename sections, so high-assurance verification should pair this discriminator with full CRT/entry-point/`--wrap` auditing (see [`linux-static-pie-glibc-gc-sections-vs-musl-and-elf64-rlib-audit-baseline`](../linux-static-pie-glibc-gc-sections-vs-musl-and-elf64-rlib-audit-baseline/REPORT.md)).

## Evidence

All live measurements, disassemblies, and source inspections were acquired on `2026-12-12` on Linux `7.1.6` (`x86_64`) with `rustc 1.102.0-nightly (3ef0c22cdb86ac42dc6b8f0f1ec36857daa6f2a1)` (LLVM `23.1.5`), bundled `musl 1.2.5` (`rust-std-x86_64-unknown-linux-musl` in an isolated `RUSTUP_HOME`), `gcc 15.2.0`, `glibc 2.43`, `strace 6.18`, `leanprover/con-ron@cc268a983e189e86385df0c671c4c494a9bf8eb8`, and `google/zerocopy@d633d6be90c9699564b24e856b1d51b4bcbe8f47` (`v0.8.66`):

- **Preserved runnable support scripts in `support/`:**
  - [`support/strace_closure_audit.py`](support/strace_closure_audit.py): executes `strace -f -e trace=%file,execve` across Regimes A, B0, B, and C (`ET_DYN` static-PIE and `ET_EXEC`), verifies live execution of every emitted binary (`rc = 0`), and outputs categorized opened-file and `execve` inventories.
  - [`support/pure_rust_confinement.rs`](support/pure_rust_confinement.rs): zero-`libc`, zero-C-header pure-Rust `core::arch::asm!` confinement binary (`x86_64` + `aarch64` ABI modules, compile-time `size_of`/`offset_of` assertions, `--self-test`, `--confine`, `--child-probe`).
  - [`support/elf_musl_discriminator.py`](support/elf_musl_discriminator.py): zero-dependency ELF64 binary parser implementing the 2-part positive static-PIE `musl` discriminator (`NT_GNU_ABI_TAG` vs. `NT_GNU_BUILD_ID`, `IRELATIVE`, `STT_GNU_IFUNC`, `.init_array`, `dlopen`/`gconv`/`nss`, `GNU C Library` banner).
- **Direct execution receipts recorded on `2026-12-12`:**
  - `strace` closures: Regime A (`193` files, `95` unpinned host semantic inputs, `6` C-toolchain `execve`s), Regime B0 (`88` files, `15` unpinned host semantic inputs, `2` `execve`s), Regime B (`77` files, `0` unpinned host semantic inputs, `0` C-toolchain `execve`s), Regime C (`32` files, `0` unpinned host semantic inputs, `2` pinned `.rlib`s, `2,520 B` stripped static-PIE / `1,680 B` stripped `ET_EXEC`).
  - Live `pure_rust_confinement --self-test` on Linux `7.1.6` (ABI `9`): `rc = 0` on both `musl 1.2.5` static-PIE (`landlock_allow_dir_count = 1`) and `glibc 2.43` dynamic PIE (`landlock_allow_dir_count = 3`), verified against host C UAPI `sizeof`/`offsetof` ground truth (`landlock_path_beneath_attr = 12`, `sock_fprog = 16`, `seccomp_data = 64`, `rlimit = 16`).
  - `17`-binary ELF64 discriminator matrix (`8/8` genuine `musl`/no_std static-PIE accepted; `9/9` `glibc` static-PIE/dynamic/`ET_EXEC` rejected), cross-checked against `readelf -n`.
  - Inline stack-probe verification: `rustc -Z unstable-options --print target-spec-json` (`"stack-probes": {"kind": "inline"}` on `x86_64-unknown-linux-musl` and `aarch64-unknown-linux-musl`), `objdump -d` on `x86_64-unknown-linux-musl` (`sub $0x1000, %rsp; movq $0x0, (%rsp)`), and `rustc --target aarch64-unknown-linux-musl --emit=asm` (`sub sp, sp, #1, lsl #12; ldr xzr, [sp]`).
  - `con-ron@cc268a98 --no-default-features` compiled cleanly for `x86_64-unknown-linux-musl` static-PIE with `PATH` stripped of `/usr/bin` (`4,154,488 B`, `this build's global allocator: system`) and benchmarked across all `18/18` real `zerocopy@d633d6be` cones (`90` runs total, `100%` `rc = 0`, plus `8` stack-cliff runs confirming `16 MiB` -> `rc = 134` vs. `32 MiB` -> `rc = 0`).

## Revalidation

1. **Re-run the `strace` build-input closure audit** (requires `rustc` with `x86_64-unknown-linux-musl` target installed, `gcc`, `ar`, `strip`, `strace`):
   ```bash
   python3 reports/linux-hermetic-build-strace-closure-pure-rust-syscalls-and-musl-static-pie-physics/support/strace_closure_audit.py
   ```
   Expected result: `regime_a_c_shim_gnu_spie` reports `gcc_or_cc_invocations >= 5` and `unpinned_host_semantic_inputs > 0`; `regime_b_pure_rust_musl_spie_lld`, `regime_c_nostd_pie_lld`, and `regime_c_nostd_exec_lld` all report `gcc_or_cc_invocations == 0`, `unpinned_host_semantic_inputs == 0`, and `runtime_check_rc == 0`.
2. **Re-compile and run the pure-Rust direct-syscall confinement prototype with zero host `gcc`:**
   ```bash
   SYSROOT=$(rustc --print sysroot)
   env -i PATH=/nonexistent "$SYSROOT/bin/rustc" --edition=2021 -O -D warnings \
     --target x86_64-unknown-linux-musl -C target-feature=+crt-static \
     -C relocation-model=pie -C link-self-contained=yes \
     -C linker="$SYSROOT/lib/rustlib/x86_64-unknown-linux-gnu/bin/rust-lld" \
     -C linker-flavor=ld.lld \
     reports/linux-hermetic-build-strace-closure-pure-rust-syscalls-and-musl-static-pie-physics/support/pure_rust_confinement.rs \
     -o /tmp/pure_rust_confinement && /tmp/pure_rust_confinement --self-test
   ```
   Expected result: exit code `0`, `"landlock_allow_dir_count":1`, `"child_ok":true`, `"leaked_fd_errno":9`, `"allowed_write_errno":13`, `"denied_read_errno":13`, `"socket_errno":1`, `"ptrace_errno":1`.
3. **Re-run the 2-part positive static-PIE `musl` ELF64 discriminator and stack-probe check:**
   ```bash
   python3 reports/linux-hermetic-build-strace-closure-pure-rust-syscalls-and-musl-static-pie-physics/support/elf_musl_discriminator.py /tmp/pure_rust_confinement
   rustc -Z unstable-options --print target-spec-json --target x86_64-unknown-linux-musl | grep -A2 stack-probes
   rustc -Z unstable-options --print target-spec-json --target aarch64-unknown-linux-musl | grep -A2 stack-probes
   ```
   Expected result: `"accept_musl_static_pie": true`, `"nt_gnu_abi_tag": 0`, `"irelative": 0`, `"dlopen_syms": 0`, and `"kind": "inline"` on both targets.
4. **Re-validate `con-ron` static-PIE `musl` scaling:** Build `leanprover/con-ron@cc268a98` with `--no-default-features --target x86_64-unknown-linux-musl` using `RUSTFLAGS="-C target-feature=+crt-static -C relocation-model=pie -C link-self-contained=yes -C linker-flavor=ld.lld"` and `CARGO_TARGET_X86_64_UNKNOWN_LINUX_MUSL_LINKER="$SYSROOT/lib/rustlib/x86_64-unknown-linux-gnu/bin/rust-lld"`, then run `LEAN_STACK_SIZE_KB=32768 con-ron --verified --jobs=1 <cone.ndjson>` vs. `--jobs=4`.
