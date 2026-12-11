# Linux Static-PIE glibc `--gc-sections` `_dl_open`/NSS Reachability vs. Static `musl`, Complete Pre/Post-`main` ELF64 Baselines, and `#![forbid(unsafe_code)]` ELF64 / `.rlib` Auditing

## Summary

Empirical probes on Linux `7.1.6` (`x86_64`), `rustc 1.102.0-nightly (3ef0c22cd 2026-11-11)` (LLVM `23.1.5`), `cargo 1.102.0-nightly (c07ac2c4d)`, glibc `2.43`, bundled `musl` (`rust-std-x86_64-unknown-linux-musl`), and `google/zerocopy@491825bcdb` settle four binary-isolation and ELF64/archive-auditing questions:

1. **Linker `--gc-sections` (even combined with `-C panic=abort -C lto=fat`) cannot eliminate `_dl_open`, `__libc_dlopen_mode`, `dlopen`, or `gconv_dl` from static-PIE glibc `2.43` binaries:**
   - Every object in glibc `2.43` `libc.a` is compiled without `-ffunction-sections` (single monolithic `.text`), and `rcrt1.o` -> `__libc_start_main` -> `cxa_atexit` -> `exit` -> `malloc`/`fileops`/`xlocale`/`wcsmbsload` -> `gconv_db` -> `gconv_dl` -> `dl-libc` -> `dl-open` pulls `_dl_open` unconditionally—even in `int main(void) { return 0; }` (`800,504 B`, `17` dlopen/dlsym + `61` gconv symbols) and Rust `fn main() {}` with `-C panic=abort -C lto=fat -Wl,--gc-sections` (`2,838,360 B`, `16` dlopen/dlsym + `53` gconv symbols, also pulled via `pthread_getattr_np` -> `iofclose` -> `gconv_db`).
   - In a realistic Rust `std` binary avoiding `home_dir()` and `ToSocketAddrs` (`std::fs`, `std::process::Command`, `std::io`, `std::env`, `std::thread`, `std::panic`, `HashMap`), linking without LTO still retains **`113` live NSS symbols** (`__nss_module_load`, `__nss_database_get`, `getaddrinfo`, `getpwuid_r`) because prebuilt `libstd` is a single CGU (`cgu.0.rcgu.o`); `-C lto=fat` drops NSS symbols to **`2`** (`fork` hooks only) but retains all `16` `dlopen`/`_dl_open` and `53` `gconv` symbols. At runtime, static-PIE glibc binaries invoking NSS or `iconv_open` load and execute attacker `.so` constructors in-process via `LD_LIBRARY_PATH` (`libnss_*.so.2`) or `GCONV_PATH` (`gconv-modules` -> custom `.so`), despite zero `PT_INTERP` and zero `DT_NEEDED`.
2. **Static `x86_64-unknown-linux-musl` eliminates `dlopen`/NSS/`gconv` completely, interoperates cleanly with glibc host subprocesses, and bounds `#![no_std]` raw-syscall gates to `1.2–2.1 KiB`:**
   - On `rustc 1.102.0-nightly (3ef0c22cd)` with `-C target-feature=+crt-static -C link-self-contained=yes` and bundled `rust-lld` (`-C linker-flavor=ld.lld`), realistic `std` and `home_dir()`/`ToSocketAddrs` musl static-PIE binaries contain **`0` `_dl_open`/`dlopen`/`nss`/`gconv` symbols**, ignore `LD_PRELOAD`/`LD_LIBRARY_PATH`/`GCONV_PATH`, and cleanly spawn glibc `rustc`, `/usr/bin/cc -B<sysroot>/.../gcc-ld -fuse-ld=lld`, and glibc `con-ron` under scrubbed environments.
   - Recursive `~2 KiB`-frame AST traversal confirms musl's `128 KiB` (`133,824 B`) raw `pthread_create(NULL)` cliff (`SIGSEGV` at depth `80`), Rust `std::thread::spawn`'s `2 MiB` (`2,099,904 B`) cap (`SIGABRT` at depth `1,200`), and clean recovery at depth `1,200` via `std::thread::Builder::new().stack_size(8 * 1024 * 1024)` (`8,391,360 B`).
   - A `#![no_std]` Linux `x86_64` raw-syscall outer gate executing `prctl(PR_SET_DUMPABLE, 0)` + `prctl(PR_SET_NO_NEW_PRIVS, 1)` compiles to **`2,112 B` stripped static-PIE (`ET_DYN`, `152 B` `.text`)** or **`1,272 B` stripped `ET_EXEC` (`148 B` `.text`)** with zero libc, zero `.init`/`.fini`, zero `.init_array`/`.fini_array`, and zero `IFUNC`/`IRELATIVE`.
3. **Complete pre-`main` / post-`main` ELF64 baselines quantify a steep complexity delta from static `musl` (`1` init, `1` fini, `0` IFUNC) to static-PIE `glibc` (`3` init, `2` fini, `24–27+` `IRELATIVE` / `38–51+` `STT_GNU_IFUNC`):**
   - Clean `musl` static-PIE emits identical 3-byte `.init`/`.fini` stubs (`push %rax; pop %rax; ret`), `1` `.init_array` (`__do_init`), `1` `.fini_array` (`__do_fini`), and **`0` `STT_GNU_IFUNC`/`R_X86_64_IRELATIVE`** even when linking `f64::sin`/`exp`/`powf`.
   - Clean `glibc` static-PIE emits `23 B` `.init`, `9 B` `.fini`, `3` `.init_array` (`ARGV_INIT_ARRAY::init_wrapper`, `frame_dummy`, `_IO_stdfiles_init`), `2` `.fini_array` (`__do_global_dtors_aux`, `release_registered_frames`), **`24` `R_X86_64_IRELATIVE` / `38` `STT_GNU_IFUNC`** on `std` hello, and **`27` `R_X86_64_IRELATIVE` / `51` `STT_GNU_IFUNC`** with `f64::sin`/`exp`/`powf`. Furthermore, `readelf -sW` prints `STT_GNU_IFUNC` as `<OS specific>: 10` (not `IFUNC`) when `EI_OSABI == ELFOSABI_NONE (0)`, defeating naive text-grep audits.
4. **A zero-dependency `#![forbid(unsafe_code)]` pre-link + post-link auditor (`support/elf_rlib_auditor.rs`) closes all five ELF64 bypass vectors and `.rlib` LTO-bitcode smuggling with `32/32` expected outcomes (`0` false positives):**
   - In `rustc 1.102`, `.rlib` archives contain `lib.rmeta`, `lib.rmeta-link`, and `*.rcgu.o`. Under default `rustc` (`-C embed-bitcode=yes`), `.rcgu.o` embeds `.llvmbc`/`.llvmcmd`; under Cargo `CARGO_PROFILE_RELEASE_LTO=fat`, `.rcgu.o` is **raw LLVM bitcode (`BC\xc0\xde`) rather than ELF**. Crucially, an adversarial hybrid `.rlib` with clean ELF sections (`0` `.init_array`) and a poisoned `.llvmbc` executes cleanly under `no_lto` (`ctor_fired='NONE'`) yet **injects and executes the hidden `.init_array` constructor under both `-C lto=thin` and `-C lto=fat`**. Enforcing `-C embed-bitcode=no` pre-link (rejecting `.llvmbc` and raw bitcode) plus combined pre-link/post-link ELF64 verification closes `--entry`, user `__libc_start_main`, `--wrap=__libc_start_main`, `no_std`/`std` `.init_array` symbol spoofing, byte-copied `libc.a(strlen.o)` IFUNCs, GNU thin archives (`!<thin>`), `global_asm!` IFUNC/`.init`, and foreign bundled C `.o` members while passing clean `google/zerocopy@491825bcdb` `.rlib`s and all 8 clean binary baselines.

## Applicability

This report builds on and extends three companion corpus reports without duplicating their coverage:
- [`glibc243-static-pie-rust-lld-thin-archives-nested-seccomp-and-lean435-expr-eqv-traps`](../glibc243-static-pie-rust-lld-thin-archives-nested-seccomp-and-lean435-expr-eqv-traps/REPORT.md) establishes the 15-file glibc `2.43` static-PIE closure, `rust-lld` thin-archive `--dependency-file` omission, and initial NSS static `dlopen` observation.
- [`static-musl-hermetic-c-toolchains-and-cross-platform-confinement-ceilings`](../static-musl-hermetic-c-toolchains-and-cross-platform-confinement-ceilings/REPORT.md) establishes `rustc 1.100.0` static-musl `LD_PRELOAD`/`LD_AUDIT` immunity, `mallocng` contention, zero-C `rust-lld` linking, and `rustc-dev` musl dynamic linkage.
- [`cargo-links-env-metabuild-lean-binderinfo-scoped-instances-and-elf-entry-traps`](../cargo-links-env-metabuild-lean-binderinfo-scoped-instances-and-elf-entry-traps/REPORT.md) documents `--wrap=__libc_start_main` pre-main execution.

Findings here apply to `x86_64` Linux (`7.1.6`) toolchains combining:
- `rustc 1.102.0-nightly (3ef0c22cdb86ac42dc6b8f0f1ec36857daa6f2a1)` (LLVM `23.1.5`) and `cargo 1.102.0-nightly (c07ac2c4d)`, targeting both `x86_64-unknown-linux-gnu` and `x86_64-unknown-linux-musl` (`+crt-static`, `link-self-contained=yes`, bundled `rust-lld`);
- glibc `2.43` (`libc.a`, `libm-2.43.a`, `libgcc_eh.a`, `Scrt1.o`, `rcrt1.o`, `crti.o`, `crtn.o`, `crtbeginS.o`);
- `google/zerocopy@491825bcdbd10e1357c10658819c148da26a9cdd` library `.rlib` artifacts.

Exact byte templates for CRT `.init`/`.fini` (`23 B` / `9 B` on glibc, `3 B` on musl) and `_start` call sequences are specific to `x86_64` ELF64 System V ABI (`EM_X86_64 = 62`) and glibc `2.43` / `rust-std` bundled musl; exact `IRELATIVE` counts vary across glibc releases and linked math/string functions.

## Findings

### 1. Static-PIE glibc `2.43` `--gc-sections` `_dl_open` / NSS / `gconv` Reachability

Basis: execution (`rustc` + `rust-lld -Wl,--gc-sections -Wl,--why-extract` + `gcc -static-pie` + live `LD_LIBRARY_PATH`/`GCONV_PATH` decoy probes) + source (ELF section inspection of `libc.a` members)

#### 1.1 Empirical Symbol Retention Matrix (`-C target-feature=+crt-static -C relocation-model=pie -C link-arg=-Wl,--gc-sections`)

The realistic Rust `std` binary (`realistic.rs`) exercises `std::fs`, `std::process::Command` (scrubbing child env via `.env_clear()`), `std::io`, `std::env::args`, `std::thread::spawn`, `std::panic::catch_unwind`, and `std::collections::HashMap`, while deliberately avoiding `home_dir()` and `ToSocketAddrs`:

| Binary & Build Flags | Size (B) | `PT_INTERP` | `dlopen`/`_dl_open` Syms | `nss` Syms | `gconv` Syms | Live Decoy `.so` Fired (`LD_PRELOAD` + `LD_LIBRARY_PATH` + `GCONV_PATH`) |
| :--- | ---: | :--- | ---: | ---: | ---: | :--- |
| `realistic` (`panic=unwind`, no LTO) | `5,885,648` | None | **`16`** | **`113`** | **`53`** | None (clean `std` runtime path) |
| `realistic` (`panic=unwind`, `-C lto=fat`) | `3,548,968` | None | **`16`** | **`2`** (`fork` hooks only) | **`53`** | None |
| `realistic` (`panic=abort`, no LTO) | `5,864,744` | None | **`16`** | **`113`** | **`53`** | None |
| `realistic` (`panic=abort`, `-C lto=fat`) | `3,526,952` | None | **`16`** | **`2`** (`fork` hooks only) | **`53`** | None |
| `minimal` (`fn main() {}`, `panic=unwind`, no LTO) | `5,538,336` | None | **`16`** | `0` | **`53`** | None |
| `minimal` (`fn main() {}`, `panic=abort`, `-C lto=fat`) | `2,838,360` | None | **`16`** | `0` | **`53`** | None |
| `c_minimal` (`int main(void) { return 0; }`, `gcc -O2 -ffunction-sections -static-pie`) | `800,504` | None | **`17`** | `0` | **`61`** | None |
| `nss_ctrl` (`home_dir()` + `ToSocketAddrs`, static-PIE) | `5,805,080` | None | **`16`** | **`136`** | **`53`** | **`libnss_cache.so.2`, `libnss_systemd.so.2` FIRED in-process** |
| `gconv_probe` (C `iconv_open("UTF-8","ISO-8859-1")`, static-PIE) | `800,792` | None | **`17`** | `0` | **`61`** | **`DEC_GCONV.so` FIRED in-process via `GCONV_PATH`** |
| **Contrast: `musl_realistic` (`x86_64-unknown-linux-musl` static-PIE)** | `5,066,568` | None | **`0`** | **`0`** | **`0`** | **None** |
| **Contrast: `musl_nss_ctrl` (`home_dir()` + `ToSocketAddrs`, musl static-PIE)** | `4,975,032` | None | **`0`** | **`0`** (libc) | **`0`** | **None (`addr=127.0.0.1:80`)** |

#### 1.2 Exact `--why-extract` Causal Chains Explaining Unconditional Retention

1. **Monolithic `.text` in glibc `2.43` `libc.a`:** Extracting `dl-open.o`, `gconv_dl.o`, `libc-start.o`, and `rtld_static_init.o` from `/usr/lib/x86_64-linux-gnu/libc.a` shows each object is compiled **without `-ffunction-sections`** (each has one monolithic `.text` section). Linker `--gc-sections` therefore can only discard unreferenced `.data`/`.bss` sections while retaining the entire `.text` of every extracted `libc.a` object.
2. **Unconditional `c_minimal` startup chain (`rcrt1.o` -> `_dl_open`):**
   `rcrt1.o` -> `__libc_start_main` (`libc-start.o`) -> `__cxa_atexit` (`cxa_atexit.o`) -> `__exit_funcs_done` (`exit.o`) -> `free` (`malloc.o`) -> `_IO_fputs` (`iofputs.o`) -> `__io_vtables` (`vtables.o`) -> `_IO_new_file_seekoff` (`fileops.o`) -> `_nl_C_locobj` (`xlocale.o`) -> `_nl_C_LC_CTYPE` (`C-ctype.o`) -> `__wcsmbs_gconv_fcts_c` (`wcsmbsload.o`) -> `__gconv_find_transform` (`gconv_db.o`) -> `__gconv_release_shlib` (`gconv_dl.o`) -> `__libc_dlopen_mode` (`dl-libc.o`) -> `_dl_open` (`dl-open.o`) -> `__rtld_static_init` (`rtld_static_init.o`) -> `__dlopen` (`dlopen.o`).
3. **Unconditional Rust `std` chains (even under `fn main() {}` + `panic=abort` + `lto=fat`):**
   - `minimal_abort_fatlto`: main-thread stack guard setup calls `pthread_getattr_np` -> `_IO_new_fclose` (`iofclose.o`) -> `__gconv_lock` (`gconv_db.o`) -> `__gconv_release_shlib` (`gconv_dl.o`) -> `__libc_dlopen_mode` (`dl-libc.o`) -> `_dl_open` (`dl-open.o`) -> `__rtld_static_init` -> `__dlopen`.
   - `realistic` (both no-LTO and `lto=fat`): `libstd`'s weak-symbol runtime feature probing calls `dlsym` -> `_dlerror_run` (`dlerror.o`) -> `__dcgettext` -> `__dcigettext` -> `_nl_load_domain` (`loadmsgcat.o`) -> `__gconv_close` -> `gconv_db.o` -> `gconv_dl.o` -> `dl-libc.o` -> `_dl_open`.
4. **Why non-LTO `realistic` pulls `113` live NSS symbols despite zero NSS calls:** Prebuilt `libstd-*.rlib` is a single codegen unit (`std-*.cgu.0.rcgu.o`). Referencing any symbol in `libstd` (e.g., `SpawnHooks::drop` via `std::thread::spawn`) extracts `cgu.0.rcgu.o`, whose unpruned archive-resolution references pull `libc.a(getaddrinfo.o)` and `libc.a(getpwuid_r.o)` -> `nss_database.o` -> `nsswitch.o` -> `nss_module.o` -> `nss_files_functions.o`, leaving live `FUNC` definitions (`__nss_module_load`, `__nss_database_get`, `_nss_files_getpwuid_r`) in the final `.text`. Enabling `-C lto=fat` dead-code-eliminates `getaddrinfo`/`getpwuid_r` from LLVM bitcode before archive extraction, dropping NSS symbols from `113` to `2` (`__nss_database_fork_prepare_parent` and `__nss_database_fork_subprocess`, referenced by `fork()`), while leaving all `16` `dlopen`/`_dl_open` and `53` `gconv` symbols intact.

**Auditing consequence (derived):** A post-link static-PIE binary audit asserting the absence of `_dl_open` / `dlopen` / `gconv` has a **100% false-positive rate on glibc `2.43`**, even on `fn main() {}` with `-C panic=abort -C lto=fat -Wl,--gc-sections`. Eliminating in-process `dlopen`/NSS/`gconv` at the binary level requires static `musl` or `#![no_std]`.

---

### 2. Static `x86_64-unknown-linux-musl` Interop, Thread-Stack Cliff, and `#![no_std]` Outer Gate

Basis: execution (isolated `RUSTUP_HOME` with `rustc 1.102.0-nightly (3ef0c22cd)` + `x86_64-unknown-linux-musl`, live interop, recursive AST stack probe, raw-syscall `#![no_std]` gate)

1. **Zero-`dlopen` isolation and glibc host subprocess interop:**
   - Building `x86_64-unknown-linux-musl` with `-C target-feature=+crt-static -C link-self-contained=yes -C linker=<sysroot>/.../rust-lld -C linker-flavor=ld.lld -C link-arg=--gc-sections` into an isolated `RUSTUP_HOME` (without mutating global toolchains) produces `ET_DYN` static-PIE binaries with `0` `PT_INTERP`, `0` `DT_NEEDED`, and **`0` `_dl_open`/`dlopen`/`nss`/`gconv` symbols**.
   - Executed under poisoned `LD_PRELOAD=<decoy.so>`, `LD_LIBRARY_PATH=<decoy_dir>`, and `GCONV_PATH=<decoy_dir>`, the static-musl orchestrator triggered **`0` decoys** and cleanly spawned (with `.env_clear()`):
     - glibc host `rustc --version` (`rc = 0`, `rustc 1.102.0-nightly (3ef0c22cd 2026-11-11)`);
     - glibc `/usr/bin/cc -B<sysroot>/lib/rustlib/x86_64-unknown-linux-gnu/bin/gcc-ld -fuse-ld=lld` compiling and executing a C program (`cc_rc = 0`, `cc_bin_rc = 0`, `stdout = cc_ok`);
     - glibc `con-ron --help` (`rc = 0`, `usage: con-ron [--verified|--trusted] [--jobs=<n>] [--no-mark-persistent]`).
   - Note that even when a static-musl binary itself ignores `LD_PRELOAD`, any dynamically linked child it spawns *will* honor inherited `LD_PRELOAD`/`LD_LIBRARY_PATH` unless the static parent scrubs the child's environment (`env_clear()` + allowlisted variables).
2. **Musl `128 KiB` raw-pthread cliff and `2 MiB` `std::thread::spawn` cliff on recursive AST traversal (`rustc 1.102.0-nightly`):**
   Confirming and extending the `rustc 1.100.0` thread-stack finding to recursive Rust enum/AST parsing (`~2 KiB` frame per depth):

| Thread Creation Mode | Observed Stack (`pthread_getattr_np`) | Depth `32` (`~64 KiB`) | Depth `80` (`~160 KiB`) | Depth `1,200` (`~2.4 MiB`) |
| :--- | ---: | :--- | :--- | :--- |
| Raw `pthread_create(NULL)` (C/FFI) | **`133,824 B`** (`~128 KiB`) | `PASS (rc = 0)` | **`SIGSEGV` (`rc = -11`)** | `SIGSEGV` |
| `std::thread::spawn` (default) | **`2,099,904 B`** (`~2 MiB`) | `PASS` | `PASS (rc = 0)` | **`SIGABRT` (`rc = -6`, stack overflow)** |
| `std::thread::Builder::new().stack_size(8 MiB)` | **`8,391,360 B`** (`~8 MiB`) | `PASS` | `PASS` | **`PASS (rc = 0)`** |

3. **Tiny `#![no_std]` Linux `x86_64` raw-syscall outer-gate prototype:**
   A `#![no_std] #![no_main]` gate executing `prctl(PR_SET_DUMPABLE, 0)`, `prctl(PR_SET_NO_NEW_PRIVS, 1)`, `write`, and `exit_group` directly via `core::arch::asm!("syscall", ...)` and linked with `rust-lld -nostdlib -static --gc-sections --build-id=none` (`-C opt-level=z -C panic=abort`):
   - **Static-PIE (`-C relocation-model=pie`):** `2,472 B` unstripped, **`2,112 B` stripped** (`152 B` `.text`, `ET_DYN`, `8` phdrs including minimal empty `.dynamic`, `0` `PT_INTERP`, `0` `DT_NEEDED`, `0` `.init`/`.fini`/`.init_array`/`.fini_array`/`IFUNC`/`IRELATIVE`).
   - **Static non-PIE (`-C relocation-model=static`):** **`1,272 B` stripped** (`148 B` `.text`, `ET_EXEC`, `5` phdrs, `7` sections, zero `.dynamic`/`.dynsym`/`.hash`).

---

### 3. Complete Pre-`main` / Post-`main` ELF64 Baseline Matrix (`glibc` Dynamic vs. `glibc` Static-PIE vs. `musl` Static-PIE vs. `#![no_std]`)

Basis: execution (`readelf -h/-l/-S/-d/-r/-s`, `objdump -d`, direct ELF64 pointer-table & `R_X86_64_RELATIVE` decoding across 9 clean artifacts built with `rustc 1.102.0-nightly (3ef0c22cd)`)

| Clean Artifact | `e_type` / `PT_INTERP` | `DT_NEEDED` | `.init` / `.fini` | `.init_array` Entries (Resolved) | `.fini_array` Entries (Resolved) | `R_X86_64_IRELATIVE` / `STT_GNU_IFUNC` | `e_entry` -> Startup Chain |
| :--- | :--- | :--- | :--- | :--- | :--- | ---: | :--- |
| **`glibc` dynamic** `std` hello (`4.61 MiB`) | `ET_DYN` / `ld-linux-x86-64.so.2` | `libgcc_s.so.1`, `libc.so.6`, `ld-linux` | `23 B` (7 insns) / `9 B` (3 insns) | **2:** `std::...::ARGV_INIT_ARRAY::init_wrapper`, `frame_dummy` | **1:** `__do_global_dtors_aux` | **`0` / `0`** *(hidden in `.so`s)* | `_start` -> `call *GOT[__libc_start_main@GLIBC_2.34]` |
| **`glibc` dynamic** `std` + `sin`/`exp`/`powf` (`4.64 MiB`) | `ET_DYN` / `ld-linux-x86-64.so.2` | `+ libm.so.6` | `23 B` / `9 B` | **2:** same | **1:** same | **`0` / `0`** | same |
| **`glibc` dynamic** `cdylib` (`4.58 MiB`) & `proc-macro` (`5.80 MiB`) | `ET_DYN` / None | `libgcc_s.so.1`, `libc.so.6`, `ld-linux` | `23 B` / `9 B` | **2:** `ARGV_INIT_ARRAY::init_wrapper`, `frame_dummy` | **1:** `__do_global_dtors_aux` | **`0` / `0`** | `e_entry = 0x0` (shared library) |
| **`glibc` static-PIE** `std` hello (`5.55 MiB`) | `ET_DYN` / **None** | `[]` | `23 B` / `9 B` | **3:** `ARGV_INIT_ARRAY::init_wrapper`, `frame_dummy`, **`_IO_stdfiles_init`** | **2:** `__do_global_dtors_aux`, **`release_registered_frames`** | **`24` / `38`** (`libc.a` string/mem/wchar resolvers) | `_start` -> `addr32 call <__libc_start_main>` |
| **`glibc` static-PIE** `std` + `sin`/`exp`/`powf` (`5.61 MiB`) | `ET_DYN` / **None** | `[]` | `23 B` / `9 B` | **3:** same | **2:** same | **`27` / `51`** (`+3` `libm-2.43.a`: `__sin_ifunc`, `__powf_ifunc`, `__ieee754_exp_ifunc`) | same |
| **`musl` static-PIE** `std` hello (`4.92 MiB`) | `ET_DYN` / **None** | `[]` | **`3 B`** (`50 58 c3`) / **`3 B`** (`50 58 c3`) | **1:** `__do_init` *(no `ARGV_INIT_ARRAY`!)* | **1:** `__do_fini` | **`0` / `0`** | `_start` -> `call _start_c` -> `__dls2b` -> `__libc_start_main` |
| **`musl` static-PIE** `std` + `sin`/`exp`/`powf` (`4.97 MiB`) | `ET_DYN` / **None** | `[]` | **`3 B`** / **`3 B`** | **1:** `__do_init` | **1:** `__do_fini` | **`0` / `0`** | same |
| **`#![no_std]` raw-syscall PIE** (`2,112 B` stripped) | `ET_DYN` / **None** | `[]` | **None / None** | **0** | **0** | **`0` / `0`** | `_start` -> direct `syscall` |

**Key baseline nuances and audit-brittleness delta:**
- **Exact CRT `.init`/`.fini` machine code:**
  - `musl`: both `.init` and `.fini` are exact 3-byte stubs `50 58 c3` (`push %rax; pop %rax; ret`).
  - `glibc`: `.init` is an exact 23-byte template (`sub $8,%rsp; mov __gmon_start__(%rip),%rax; test %rax,%rax; je +2; call *%rax; add $8,%rsp; ret`); `.fini` is an exact 9-byte stub `48 83 ec 08 48 83 c4 08 c3` (`sub $8,%rsp; add $8,%rsp; ret`).
- **Complete `glibc` static-PIE `R_X86_64_IRELATIVE` inventory (`24` in `std` hello, `27` with `sin`/`exp`/`powf`):** `__new_memcpy_ifunc`, `memcmp_ifunc` (2 slots: `memcmp`/`bcmp`), `__libc_memmove_ifunc`, `memset_ifunc`, `strlen_ifunc`, `__mempcpy_ifunc`, `strcpy_ifunc`, `strncmp_ifunc`, `strcmp_ifunc`, `strchr_ifunc`, `__strchrnul_ifunc`, `__libc_strstr_ifunc`, `strcspn_ifunc`, `__stpcpy_ifunc`, `__strnlen_ifunc`, `memchr_ifunc`, `__strcasecmp_l_ifunc`, `strrchr_ifunc`, `__strncasecmp_l_ifunc`, `strspn_ifunc`, `__wcslen_ifunc`, `__wcsnlen_ifunc`, `__wmemchr_ifunc`, plus `+3` in `std_math` (`__sin_ifunc`, `__powf_ifunc`, `__ieee754_exp_ifunc`). Every additional glibc string or `libm` function changes this set, making post-link allowlisting on static-PIE glibc inherently brittle compared to static `musl`'s invariant **`0` IFUNCs, `1` init, `1` fini, `0` `dlopen`/`nss`/`gconv`**.
- **`readelf -sW` `IFUNC` parsing trap:** When `e_ident[EI_OSABI]` is `ELFOSABI_NONE (0)` (default for `rust-lld`-linked static-PIE binaries), GNU `readelf -sW` prints `STT_GNU_IFUNC` (`st_type == 10`) as `<OS specific>: 10` rather than `IFUNC`. Binary auditors must inspect the raw ELF64 `st_info & 0x0f == 10` field directly rather than grepping `readelf` text output.

---

### 4. `.rlib` Layout (`rustc 1.102`), LTO Bitcode-vs-Object Precedence, and `#![forbid(unsafe_code)]` Reference Auditor

Basis: execution (`support/elf_rlib_auditor.rs`, `support/revalidate.py`, `google/zerocopy@491825bcdb`, `rustc 1.102.0-nightly`)

#### 4.1 Real `google/zerocopy@491825bcdb` `.rlib` Layout Under Three Build Modes

| Build Invocation (`--features std,alloc`) | `.rlib` Size | Archive Magic | Members | CGU Member Format & Special Sections |
| :--- | ---: | :--- | :--- | :--- |
| `cargo build --lib --release` (Cargo passes `-C embed-bitcode=no -Z embed-metadata=no`) | `2,374 B` | `!<arch>\n` | `lib.rmeta` (`704 B`), `lib.rmeta-link` (`656 B`), `zerocopy-*.cgu.0.rcgu.o` (`632 B`) | ELF64 `ET_REL`, **`0` `.llvmbc`, `0` `.llvmcmd`, `0` hook sections** |
| `cargo build --lib --release` with `RUSTFLAGS="-C embed-bitcode=yes"` (same as direct `rustc --crate-type=rlib` default) | `5,070 B` | `!<arch>\n` | `lib.rmeta`, `lib.rmeta-link`, `zerocopy-*.cgu.0.rcgu.o` (`3,328 B`) | ELF64 `ET_REL` containing **`.llvmbc` (`2,544 B`) + `.llvmcmd`** |
| `cargo build --lib --release` with `CARGO_PROFILE_RELEASE_LTO=fat` | `4,286 B` | `!<arch>\n` | `lib.rmeta`, `lib.rmeta-link`, `zerocopy-*.cgu.0.rcgu.o` (`2,544 B`) | **NON-ELF raw LLVM bitcode (`BC\xc0\xde...`)** |

#### 4.2 Empirical LTO Bitcode-vs-Object Precedence Hijack

Constructing a hybrid `.rlib` (`libmylib_hyb2.rlib`) whose `*.rcgu.o` has **100% clean ELF64 object code** (`pub fn tag() -> u32 { 111 }`, `has .init_array == False`) while its `.llvmbc` section holds LLVM bitcode from a crate containing a `#[unsafe(link_section = ".init_array")]` constructor:

| Downstream Link Mode | `tag()` Output | Hidden `.init_array` Constructor Executed? |
| :--- | :--- | :--- |
| Default (`no_lto`) | `tag=111` | `NONE` (uses ELF `.text`) |
| `-C lto=thin` | `tag=111` | **`EVIL_BITCODE_CTOR` EXECUTED BEFORE `main()`** |
| `-C lto=fat` | `tag=111` | **`EVIL_BITCODE_CTOR` EXECUTED BEFORE `main()`** |

**Security invariant (derived):** Pre-link ELF section auditing of `.rlib`s is **unsound** if `.llvmbc` or raw `BC\xc0\xde` bitcode is allowed into an LTO link. Pre-link auditors must fail closed on both raw bitcode members and `.llvmbc`/`.llvmcmd` sections (requiring `-C embed-bitcode=no`), or be paired with post-link ELF64 auditing of the final binary.

#### 4.3 `#![forbid(unsafe_code)]` Reference Auditor (`support/elf_rlib_auditor.rs`) — `32/32` Verification Matrix

The zero-dependency `#![forbid(unsafe_code)]` Rust reference auditor (`support/elf_rlib_auditor.rs`, compiles cleanly under `rustc --edition=2024 -O -D warnings`) implements strict Unix `ar` parsing (rejecting `!<thin>\n` and GNU `ld` scripts), `.rlib`/`.a`/`.o` pre-link auditing, and 4-profile post-link ELF64 auditing (`glibc-dynamic`, `glibc-static-pie`, `musl-static-pie`, `nostd-pie`). Every case in the 32-case matrix matched its expected outcome (`0` false positives, `0` false negatives):

| Category | Test Cases Executed | Auditor Verdict | Key Enforced Mechanism |
| :--- | :--- | :--- | :--- |
| **Clean binaries (8)** | `glibc-dynamic` (`std` hello, `std` math), `glibc-static-pie` (`std` hello, `std` math with `libm` IFUNCs + `libstd` `.init_array.00099` + `libgcc_eh` `.fini_array`), `musl-static-pie` (`std` hello, `std` math, `realistic`), `nostd-pie` | **8/8 PASS** (`0` false positives) | Exact CRT `.init`/`.fini` byte templates, `_start` call-target verification, `R_X86_64_RELATIVE` array decoding, profile-scoped `IRELATIVE`/`IFUNC` & zero-`dlopen` checks |
| **Bypass (a): `--entry` redirect (2)** | `glibc-dynamic` & `musl-static-pie` with `--entry=evil_entry` (verified live `rc = 42`) | **2/2 FAIL (caught)** | `e_entry` != `_start` + `_start` call-chain mismatch |
| **Bypass (b): user `__libc_start_main` (2)** | Post-link `glibc-dynamic` (`rc = 43`) + pre-link `.rlib` | **2/2 FAIL (caught)** | Post-link: `__libc_start_main` defined (`shndx != 0`) instead of dynamic `SHN_UNDEF`; pre-link: forbidden startup symbol |
| **Bypass (c): `-Wl,--wrap=__libc_start_main` (3)** | Post-link `glibc-dynamic` & `glibc-static-pie` (verified live hook execution) + pre-link `.rlib` | **3/3 FAIL (caught)** | Forbidden `__wrap_*`/`__real_*` symbol ban + `_start` call target resolves to `__wrap___libc_start_main` |
| **Bypass (d): `.init_array` symbol-name spoof (3)** | `nostd-pie` naming ctor `frame_dummy`, `glibc-dynamic` & `.rlib` spoofing `ARGV_INIT_ARRAY::init_wrapper` | **3/3 FAIL (caught)** | `nostd-pie` enforces `0` `.init_array` slots; `glibc-dynamic` exceeds 2-slot cap; pre-link `.rlib` bans all `SHT_INIT_ARRAY`/`.init_array*` sections |
| **Bypass (e): IFUNC & thin archive (4)** | Byte-copied `libc.a(strlen.o)` inside user `.a`, hostile IFUNC `.a`, hostile IFUNC linked into `glibc-dynamic` & `glibc-static-pie`, GNU thin archive (`!<thin>`) | **4/4 FAIL (caught)** | Pre-link `.a` bans all `STT_GNU_IFUNC` (`st_type == 10`) & `!<thin>\n`; post-link rejects non-allowlisted `STT_GNU_IFUNC`/`R_X86_64_IRELATIVE` |
| **Real `google/zerocopy` `.rlib`s (4)** | `-C embed-bitcode=no` (`PASS`), `-C embed-bitcode=yes` strict (`FAIL`) & `--allow-llvmbc` (`PASS`), fat-LTO raw `BC\xc0\xde` (`FAIL`) | **4/4 MATCH** | Strict `.llvmbc`/`.llvmcmd` and raw `BC\xc0\xde` bitcode enforcement |
| **Adversarial `.rlib`s (5)** | Hybrid Trojan `.llvmbc`, `#[unsafe(link_section = ".init_array")]`, `global_asm!` `STT_GNU_IFUNC`, `global_asm!` `.init` + unmangled func, foreign bundled C `.o` (`#[link(kind="static", modifiers="+bundle")]`) | **5/5 FAIL (caught)** | Hook section name+type ban, `STT_GNU_IFUNC` ban, unmangled executable symbol check in CGUs, foreign non-`.rcgu.o` member rejection |

## Boundaries

- **Not examined:** `aarch64-unknown-linux-gnu` / `aarch64-unknown-linux-musl` `_start`/`.init`/`.fini` instruction templates and relocation types (`R_AARCH64_IRELATIVE`); `ld.bfd` vs. `mold` vs. `rust-lld` differences in `lib.rmeta-link` emission; stripped-symbol binaries (`-C strip=symbols`) for post-link `glibc-static-pie` `IRELATIVE` allowlisting (when `.symtab` is stripped, post-link auditors must match pinned resolver byte hashes rather than symbol names).
- **Known not to apply (glibc static-PIE post-link IFUNC allowlist):** A post-link-only allowlist over `glibc-static-pie` `IRELATIVE` resolver names cannot distinguish a byte-copied `libc.a(strlen.o)` in an untrusted user `.a` from pinned `libc.a`; closing Bypass (e) on `glibc-static-pie` strictly requires pairing post-link auditing with pre-link `.a`/`.rlib` auditing (which bans `STT_GNU_IFUNC` in all non-pinned-libc inputs). On `musl-static-pie`, `0` `IRELATIVE` / `0` `STT_GNU_IFUNC` closes Bypass (e) even post-link alone.
- **Known not to apply (`global_asm!` unmangled symbol heuristic):** Legitimate FFI crates exporting `#[unsafe(no_mangle)] pub extern "C" fn` intentionally emit unmangled executable symbols; `audit_relocatable_obj` flags unmangled executable symbols in Rust CGUs to surface `global_asm!`/`#[no_mangle]` entry points, and callers auditing FFI-exporting crates should gate such exports via an explicit export allowlist while keeping hook-section, IFUNC, and startup-symbol bans unconditional.
- **Known limitation (bitcode-only LTO builds):** `support/elf_rlib_auditor.rs` rejects raw LLVM bitcode CGUs (`BC\xc0\xde`) and `.llvmbc` by default rather than parsing LLVM bitcode IR; verifying LTO builds requires auditing the post-link ELF64 binary (and, on `glibc-static-pie`, ensuring untrusted archives do not contribute IFUNCs).

## Evidence

All observations were acquired via direct execution on `2026-12-11` on `x86_64` Linux `7.1.6` with `rustc 1.102.0-nightly (3ef0c22cdb86ac42dc6b8f0f1ec36857daa6f2a1)` (LLVM `23.1.5`), `cargo 1.102.0-nightly (c07ac2c4d)`, glibc `2.43`, `gcc 15`, `rust-std-x86_64-unknown-linux-musl` (installed in an isolated temporary `RUSTUP_HOME`), and `google/zerocopy@491825bcdbd10e1357c10658819c148da26a9cdd`:

- **Preserved support artifacts:**
  - [`support/elf_rlib_auditor.rs`](support/elf_rlib_auditor.rs): zero-dependency `#![forbid(unsafe_code)]` Rust pre-link (`audit-rlib`, `audit-ar`, `audit-obj`) and post-link (`audit-elf`) ELF64 auditor (`-D warnings` clean).
  - [`support/revalidate.py`](support/revalidate.py): self-contained revalidation script reproducing the glibc `--gc-sections` `_dl_open` retention check, LTO `.llvmbc` Trojan constructor execution, clean baseline zero-false-positive checks, all 5 ELF64 bypass vectors, thin archives, adversarial `.rlib`s, and optional real `zerocopy` and `musl` target checks inside a temporary directory.
- **Direct execution measurements recorded during investigation:**
  - glibc `2.43` static-PIE `--gc-sections` + `--why-extract` across 7 Rust variants (`realistic` and `minimal` across `panic=unwind`/`panic=abort` and `no-LTO`/`lto=fat`, plus `nss_ctrl`) and 2 C variants (`c_minimal`, `gconv_probe`), paired with direct runtime `LD_PRELOAD`/`LD_LIBRARY_PATH`/`GCONV_PATH` decoy `.so` execution.
  - Real static `x86_64-unknown-linux-musl` (`3ef0c22cd`) symbol audits (`0` `dlopen`/`nss`/`gconv`), live `LD_PRELOAD`/`LD_LIBRARY_PATH`/`GCONV_PATH` immunity + clean spawning of glibc `rustc`, `/usr/bin/cc -B<sysroot>/.../gcc-ld -fuse-ld=lld`, and `con-ron`, recursive AST stack cliff (`133,824 B` / `2,099,904 B` / `8,391,360 B`), and `#![no_std]` raw-syscall outer gate (`2,112 B` stripped PIE / `1,272 B` stripped `ET_EXEC`).
  - Full ELF64 pre/post-`main` enumeration across 9 clean artifacts (`std` hello, `std` math, `cdylib`, `proc-macro`, `no_std`) and the 32-case `elf_rlib_auditor` verification matrix (`32/32` matched).

## Revalidation

Run the preserved self-contained revalidation suite from the corpus root (requires `rustc`, `gcc`, `ar`, `objcopy`, `readelf`; optionally set `ZEROCOPY_MANIFEST=/path/to/zerocopy/Cargo.toml` and run with a `RUSTUP_HOME` that has `x86_64-unknown-linux-musl` installed):

```bash
python3 -B reports/linux-static-pie-glibc-gc-sections-vs-musl-and-elf64-rlib-audit-baseline/support/revalidate.py
```

Expected output: JSON with `"glibc_minimal_fatlto_retains_dl_open": true`, `"lto_llvmbc_trojan_fired": true`, every entry in `"checks"` having `"ok": true`, and exit code `0`.

To spot-check glibc `libc.a` `-ffunction-sections` or `_dl_open` pull-in on a newer glibc release:

```bash
rustc -O -C target-feature=+crt-static -C relocation-model=pie -C panic=abort -C lto=fat \
  -C link-arg=-Wl,--gc-sections -C link-arg=-Wl,--why-extract=/tmp/why.txt \
  -o /tmp/min_spie - <<< 'fn main() {}'
readelf -sW /tmp/min_spie | grep -E ' (_dl_open|__libc_dlopen_mode)$'
grep 'dl-open.o' /tmp/why.txt
```
