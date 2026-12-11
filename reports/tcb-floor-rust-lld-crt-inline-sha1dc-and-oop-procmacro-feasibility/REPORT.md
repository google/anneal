# Minimal `rust-lld` + CRT Linking, Compact Inline SHA-1DC vs. GitHub SHA-256 Readiness, and Out-of-Process Proc-Macro Feasibility in `rustc 1.102`

## Summary

- **Host `/usr/bin/gcc`, `/usr/bin/cc`, `/usr/libexec/gcc`, and `/usr/bin/ld` can be eliminated completely from pure-Rust `x86_64-unknown-linux-gnu` `build.rs` and host proc-macro `.so` builds using bundled `rust-lld` plus a minimal pinned glibc CRT directory:**
  - Invoking `rustc 1.102.0-nightly (3ef0c22cd 2026-11-11)` with `-C linker=<sysroot>/.../bin/rust-lld -C linker-flavor=ld.lld` and a staged CRT directory under `env -i PATH=<empty>` links and runs `google/zerocopy@d633d6be` `zerocopy/build.rs` (stdout byte-for-byte identical across all 35 `cargo:` lines to a `cc`-linked build script), `proc-macro2/build.rs`, **and** the `ET_DYN` host proc-macro `libzerocopy_derive.so` (`9,548,000 B`) — which `rustc` subsequently `dlopen`s to expand `#[derive(FromBytes, IntoBytes, Immutable, KnownLayout)]` and run a downstream consumer binary (`rc = 0`).
  - A full offline `cargo build --offline --features derive` of `google/zerocopy@d633d6be` (`proc-macro2`, `unicode-ident`, `quote`, `syn`, `zerocopy-derive`, `zerocopy`) completes in `7.90 s` (`rc = 0`) via a 15-line `rust-lld` CRT wrapper that switches between `-shared` (proc-macro `.so`, omitting `Scrt1.o`) and executables (prepending `Scrt1.o` + `--dynamic-linker=/lib64/ld-linux-x86-64.so.2`). `strace -f -e execve` confirms **zero** executions of `gcc`, `cc`, `collect2`, `/usr/libexec/*`, or `/usr/bin/ld`.
  - **Minimal CRT closure footprint:** The conservative glibc CRT closure (supporting `libm` float calls, `atexit`/`pthread_atfork` via `libc_nonshared.a`, and `.init`/`.fini`/`__dso_handle` via `crti.o`/`crtn.o`/`crtbeginS.o`/`crtendS.o`) comprises **15 regular files (`3,576,618 B` / `3.41 MiB`)**, of which **`3,564,160 B` (`libc.so.6`, `ld-linux-x86-64.so.2`, `libgcc_s.so.1`, `libm.so.6`) are already in `rustc` + `rust-lld`'s own `DT_NEEDED` runtime closure** — an incremental delta of only **`12,458 B` (`12.2 KiB`)** across 11 small files, replacing `76.57 MB` of host GCC/binutils binaries (`~559 MiB` with `/usr/include` + `/usr/lib/gcc`). For `ET_DYN` proc-macros that do not call `libm` or `atexit`, `rust-lld` links `libzerocopy_derive.so` with **zero `.o` CRT files** (`112 B` incremental delta over `librustc_driver`'s runtime `.so`s).
  - **Hard structural split:** Pure-Rust `build.rs` crates require zero host C compiler, whereas crates invoking `cc`/`cmake`/C-FFI still require a hermetic C compiler toolchain (`zig cc`, pinned OCI rootfs, or Merkle-pinned `c-sysroot`).
- **The `~200` vs. `6,037` LOC gap in SHA-1DC is an artifact of `c2rust`/`rustfmt` table expansion and loop unrolling, not intrinsic algorithmic complexity — and GitHub's December 2026 SHA-256 Public Preview does not eliminate SHA-1DC for existing repositories:**
  - `sha1collisiondetection 0.4.0` (`lib/` total `6,128` lines, **`6,037` non-blank**, `5,739` code) spends **`70.6%` (`4,261` non-blank lines)** in `lib/ubc_check.rs` (`3,032` lines of 1-word-per-line `32 × 80` disturbance-vector tables + `1,229` lines of `ubc_check()`) and **`24.0%` (`1,451` non-blank lines)** in four manually unrolled 80-round SHA-1 functions (`lib/sha1.rs`).
  - All `32 × 80 = 2,560` disturbance-vector words in `cr-marcstevens/sha1collisiondetection@a06f1adbe552:lib/ubc_check.c` are exact bit-rotations (`B ∈ {0, 2}`) and SHA-1 linear message-schedule shifts of **two** 16-word seed patterns (`SEED_I`, `SEED_II`), verified bit-for-bit identical (`SHA-256: 0c9ab8736a839581a5716b66bace5048fdde4984d63006f71affeac30f99e199`).
  - Our standalone zero-dependency, zero-`unsafe` pure-Rust UBC-free prototype (`support/compact_sha1dc.rs`, **`201` non-blank / `198` code LOC** — a **`30.0x` reduction** vs. `sha1collisiondetection 0.4.0`'s `lib/` and `160x` vs. its `32,139` transitive LOC) achieves **100% collision detection and exact safe-hash parity** on NIST vectors, authentic SHAttered (320 B), and authentic SHA-1-is-a-Shambles (640 B) pairs, at **`14.0 MiB/s`** (`712.4 ms` / `10 MiB`, **`19.6x` slower** than plain rolled-loop pure-Rust SHA-1 at `274.7 MiB/s` and **`25.7x` slower** than `sha1-checked 0.10.0` at `360.3 MiB/s`). Adding compact `ubc_check` (`+506` non-blank LOC, total `~707` LOC, still `0` crates / `0` `unsafe`) raises throughput **`15.0x`** to **`210.6 MiB/s`** (`47.5 ms` / `10 MiB`, `1.30x` vs. plain rolled SHA-1).
  - **GitHub SHA-256 readiness (`2026-12-11`):** `github/docs@670f79d1998c` (`data/features/sha256-repositories.yml`, `about-repositories.md`) and live `GET /repos/google/zerocopy/hash-algorithm` (`{"hash_algorithm": "sha1"}`) confirm GitHub SHA-256 repositories are in **Public Preview** on `github.com` and GitHub Enterprise Cloud (not scheduled for GHES), **cannot convert existing SHA-1 repositories in-place**, and **cannot push/fetch between SHA-1 and SHA-256 repositories**. SHA-1DC therefore remains mandatory for existing GitHub repositories.
- **Stock `rustc 1.102.0-nightly (3ef0c22cd)` has ZERO hooks to run proc-macros out-of-process, despite `proc_macro::bridge::server::Dispatcher` already speaking a pure byte-buffer RPC protocol:**
  - `CStore::register_crate` (`compiler/rustc_metadata/src/creader.rs:696-709`) unconditionally executes `host_dylib::dlsym_proc_macros` -> `libloading::Library::new(path)` (`host_dylib.rs:36`, in-process `dlopen()` running `.init_array` immediately) and intentionally leaks the handle (`std::mem::forget(lib)` at `host_dylib.rs:121`).
  - Neither `rustc_driver::Callbacks` (`4` methods), `rustc_interface::Config` (`0` proc-macro fields), `override_queries` (`CStore::load_macro_untracked` is a direct method on `Untracked.cstore`, not a `Providers` query), `make_codegen_backend` (only provides `.rustc` metadata extraction), nor `EXPAND_DERIVE_MACRO_CACHED` (runs after `dlopen()`, covers derive macros only) can intercept proc-macro loading. Even `-Z wasm-proc-macros` in `3ef0c22cd` is incomplete locator plumbing that still falls through to `host_dylib::dlsym_proc_macros`.
  - Because `library/proc_macro/src/bridge/server.rs:100-215` already serializes every `TokenStream`, `Span`, `Symbol`, and `tracked::*` call over byte `Buffer`s through `Dispatcher::dispatch(&mut self, Buffer) -> Buffer`, adding an out-of-process Landlock-jailed proc-macro runner requires a small (~80–150 LOC) 4-file upstream seam (`bridge/server.rs`, `rustc_metadata/{creader,rmeta/decoder}.rs`, `rustc_expand/src/proc_macro.rs`, `rustc_interface/{interface,passes}.rs`), closing both in-process memory corruption/`.init_array` RCE and untracked `std::fs::read_to_string()` / `std::env::var()` blind spots.

## Applicability

This report extends two companion corpus reports without repeating their settled measurements:
- [`static-musl-hermetic-c-toolchains-and-cross-platform-confinement-ceilings`](../static-musl-hermetic-c-toolchains-and-cross-platform-confinement-ceilings/REPORT.md) establishes static `x86_64-unknown-linux-musl` zero-C linking (`+crt-static`, `link-self-contained=yes`, `rust-lld` + `-C linker-flavor=ld.lld`), `cc 1.5.1` ambient host-input sensitivity, and host `/usr/include` + `/usr/lib/gcc` (`~559 MiB`) sizing.
- [`rust-nightly-retention-verified-crypto-footprints-and-git-sha1dc-bounds`](../rust-nightly-retention-verified-crypto-footprints-and-git-sha1dc-bounds/REPORT.md) establishes `sha1@0.10.7` (`1,499.0 MiB/s`), `sha1-checked@0.10.0` (`360.3 MiB/s`, `10` crates, `29,571` LOC), and `sha1collisiondetection@0.4.0` (`311.6 MiB/s`, `4` crates, `32,139` LOC) baselines and SHAttered/Shambles Git-wrapping semantics.

All execution probes and source inspections in this report were performed on `2026-12-11` on Linux `x86_64` (`glibc` >= `2.34`, `gcc 15.2.0`) against:
1. **`rust-lang/rust@3ef0c22cdb86ac42dc6b8f0f1ec36857daa6f2a1`** (`rustc 1.102.0-nightly 2026-11-11`, LLVM `23.1.5`, bundled `rust-lld`) and **`google/zerocopy@d633d6be90c9699564b24e856b1d51b4bcbe8f47`** (`zerocopy` & `zerocopy-derive` `0.8.66`, with vendored `proc-macro2 1.0.80`, `quote 1.0.40`, `syn 2.0.56`, `unicode-ident 1.0.22`): examined jointly for zero-`gcc` direct `rust-lld` + minimal pinned glibc CRT linking, and `rust-lang/rust` alone for out-of-process proc-macro feasibility.
2. **`cr-marcstevens/sha1collisiondetection@a06f1adbe5522f3c939cd6a3f13d5ec7f4c1a988`**, **`sequoia-pgp/sha1collisiondetection@2c3a1758411e4000506360e5fdfbb5631e84b12c`** (`0.4.0`), **`RustCrypto/hashes@e766aecfe34f29a5628fa9047775b2eb8e713aa9`** (`sha1-checked 0.10.0`), **`git 2.56.1`**, and **`github/docs@670f79d1998c3d8f0ad13a6c890e88ad0a85e68b`**: compared directly for SHA-1DC TCB floor, throughput, and SHA-256 transition readiness.

## Findings

### 1. Eliminating Host `gcc` / `/usr/libexec` / `/usr/bin/ld` via Bundled `rust-lld` and Minimal Pinned CRT

Basis: execution (`support/probe_rust_lld_minimal_crt.py`, `strace -f -e execve,openat`, `readelf -h -d`, `nm --defined-only`, offline `cargo build --features derive` on `google/zerocopy@d633d6be`) + derived.

#### 1.1 Why Default `x86_64-unknown-linux-gnu` Still Calls `cc`, and How Direct `rust-lld` Eliminates It

On `x86_64-unknown-linux-gnu`, `rustc 1.102.0-nightly` ships bundled `rust-lld` (`11,880,816 B`) and enables `-C linker-features=+lld` by default, yet still executes host `cc` (`-B<sysroot>/bin/gcc-ld -fuse-ld=lld`) solely to supply CRT startup objects (`Scrt1.o`, `crti.o`, `crtbeginS.o`, `crtendS.o`, `crtn.o`), `--dynamic-linker`, and `-L` paths for `-lgcc_s -lutil -lrt -lpthread -lm -ldl -lc`.

Switching to `-C linker=<sysroot>/.../bin/rust-lld -C linker-flavor=ld.lld` bypasses `cc` completely (`rustc` invokes `rust-lld -flavor gnu ...` directly). Two exact mechanics govern direct `rust-lld` linking on `x86_64-unknown-linux-gnu`:
1. **`-C linker-flavor=ld.lld` always prepends `-flavor gnu` as `$1 $2`** to whatever executable is named in `-C linker=...` (including wrapper scripts). A custom wrapper must shift `-flavor <flavor>` before inserting CRT flags, otherwise `rust-lld` fails with `error: unknown argument '-flavor'`.
2. **Executables (`build.rs`) vs. shared libraries (`proc-macro` `.so`) require distinct CRT prologues:**
   - Executables (`-pie`, no `-shared`) **must** receive `Scrt1.o` and `--dynamic-linker=/lib64/ld-linux-x86-64.so.2`. Omitting `Scrt1.o` produces an executable that links (`rc = 0`) and immediately crashes with **`SIGSEGV` (`rc = -11`)** at startup.
   - Proc-macro shared objects (`--crate-type=proc-macro`, `-shared`) **must not** receive `Scrt1.o`: empirically passing `Scrt1.o` into `libzerocopy_derive.so` linked (`rc = 0`) only because `-shared` tolerates undefined symbols, leaving a dangling `U main` reference inside the `.so` (which would fail under `-z defs` or inside any host binary that does not export `main`).
   - Consequently, global `RUSTFLAGS="-C link-arg=Scrt1.o"` cannot cleanly drive a mixed `build.rs` + `proc-macro` Cargo build; either use a ~15-line `rust-lld` wrapper that checks for `-shared` in `argv` (tested below), or compile pure-Rust `build.rs` executables for `x86_64-unknown-linux-musl` (`+crt-static`, `link-self-contained=yes`, zero host CRT; see companion report) and pass `-L <min_crt>` without `Scrt1.o` for glibc proc-macro `.so`s.

#### 1.2 Live `strace`-Verified Linking & CRT Ablation Matrix (`rustc 1.102.0-nightly 3ef0c22cd`, `env -i PATH=<empty>`)

| Target / Artifact Linked via `rust-lld` (`-C linker-flavor=ld.lld`) | CRT Configuration | Link `rc` | Runtime / Expansion Result | `strace` `execve` Closure |
|---|---|---:|---|---|
| `google/zerocopy@d633d6be` `zerocopy/build.rs` (exe) | Full minimal CRT (`15` files, `3.41 MiB`) | `0` | **`rc = 0`**, stdout **byte-for-byte identical** (`35` lines) to `cc`-linked binary | `rustc` -> `rust-lld` (**0** `gcc`/`cc`/`collect2`/`ld`) |
| `proc-macro2 1.0.80` `build.rs` (exe) | Full minimal CRT (`15` files) | `0` | **`rc = 0`** (`cargo:rerun-if-changed=build.rs`) | `rustc` -> `rust-lld` (**0** `gcc`/`cc`/`collect2`/`ld`) |
| Ablation probe (`f64::sin()`, `catch_unwind`, `thread::spawn`) | Full minimal CRT (`Scrt1.o` + `crt{i,n,beginS,endS}.o` + `libc_nonshared.a` + `libm.so.6`) | `0` | **`rc = 0`** (`ABLATION_OK 0.997495`, panic unwound cleanly, thread joined) | `rustc` -> `rust-lld` |
| Ablation probe (`f64::sin()`, `catch_unwind`, `thread::spawn`) | **`Scrt1.o` only** (no `crt{i,n,beginS,endS}.o`, no `libc_nonshared.a`) | `0` | **`rc = 0`** (`ABLATION_OK 0.997495`) | `rustc` -> `rust-lld` |
| Ablation probe | **No `Scrt1.o`** (zero `.o` files) | `0` | **`SIGSEGV` (`rc = -11`)** at process entry | `rustc` -> `rust-lld` |
| Ablation probe vs. `zerocopy/build.rs` | Replace `libm.so.6` with 8-byte empty `libm.a` | `1` (probe) / `0` (`zerocopy/build.rs`) | Probe fails link (`undefined symbol: sin`); `zerocopy/build.rs` links & runs | `rustc` -> `rust-lld` |
| **`zerocopy-derive 0.8.66` (`libzerocopy_derive.so`, `9,548,000 B`, `ET_DYN`)** | **Zero `.o` files** (`-L <crt_v4>`, no `Scrt1.o`/`crt*`/`libc_nonshared.a`/`libm.so.6`) | `0` | **`rustc` `dlopen`s `.so`**, builds `zerocopy` rlib, expands `#[derive(FromBytes, IntoBytes, Immutable, KnownLayout)]`, downstream binary exits **`rc = 0`** (`PROCMACRO_EXPAND_AND_RUN_OK`) | `rustc` -> `rust-lld` (**0** `gcc`/`cc`/`collect2`/`ld`) |
| **Full `cargo build --offline --features derive` on `google/zerocopy@d633d6be`** | 15-line `rust-lld-crt-wrapper` + `15`-file minimal CRT (`7.90 s`) | `0` | Compiles & runs both `build.rs` scripts, links `libzerocopy_derive.so`, builds `zerocopy 0.8.66` | `cargo`, `rustc`, `rust-lld-crt-wrapper`, `rust-lld`, 2 `build_script_build`s (**0** `gcc`/`cc`/`collect2`/`ld`/`/usr/libexec`) |

*(Note: `nm --defined-only libc_nonshared.a` confirms that on glibc `>= 2.34` it still provides `atexit`, `at_quick_exit`, `pthread_atfork`, and `__stack_chk_fail_local`. Keeping `libc_nonshared.a` (`5,106 B`) plus `crt{i,n,beginS,endS}.o` (`5,608 B`) costs only `10.5 KiB` and avoids subtle failures in crates calling `atexit` or linking C++ static initializers.)*

#### 1.3 Exact Minimal Pinned CRT File Closure & Byte Breakdown (vs. Host GCC/Binutils)

| File in Pinned Minimal CRT Directory | Exact Bytes | Role in Link | Already in `rustc` + `rust-lld` `DT_NEEDED`? | Needed for Proc-Macro `.so` (minimal / conservative)? | Needed for `build.rs` Exe (minimal / conservative)? |
|---|---:|---|---|---|---|
| `libc.so.6` | `2,018,344` | glibc runtime + merged pthread/dl/rt/util (glibc >= 2.34) | **Yes** (`rustc`, `librustc_driver`, `rust-lld`) | Yes / Yes | Yes / Yes |
| `libm.so.6` (+ symlink `libm.so`) | `1,132,760` | Math library (`sin`, `cos`, etc.) | **Yes** (`rust-lld`) | No* / Yes | No* / Yes |
| `ld-linux-x86-64.so.2` | `230,200` | Dynamic linker / `_dl_*` symbols | **Yes** (`librustc_driver`, `rust-lld`) | Yes / Yes | Yes / Yes |
| `libgcc_s.so.1` (+ symlink `libgcc_s.so`) | `182,856` | DWARF unwinder (`_Unwind_*`) | **Yes** (`librustc_driver`, `rust-lld`) | Yes / Yes | Yes / Yes |
| `libc_nonshared.a` | `5,106` | `atexit`, `at_quick_exit`, `pthread_atfork`, `__stack_chk_fail_local` | No | No / Yes | No / Yes |
| `crtbeginS.o` | `2,736` | PIE/DSO `__dso_handle` + `.init`/`.fini` begin | No | No / Yes | No / Yes |
| `Scrt1.o` | `1,640` | PIE executable `_start` -> `__libc_start_main` | No | **Must omit** | **Yes / Yes** |
| `crtendS.o` | `1,152` | PIE/DSO `.eh_frame`/`.init`/`.fini` end | No | No / Yes | No / Yes |
| `crti.o` | `1,072` | `.init`/`.fini` prologue | No | No / Yes | No / Yes |
| `crtn.o` | `648` | `.init`/`.fini` epilogue | No | No / Yes | No / Yes |
| `libc.so` (local GNU ld script) | `72` | `GROUP ( libc.so.6 libc_nonshared.a AS_NEEDED ( ld-linux-x86-64.so.2 ) )` | No | Yes / Yes | Yes / Yes |
| `lib{dl,pthread,rt,util}.a` (`4 × 8 B`) | `32` | Empty `!<arch>\n` stubs satisfying `rustc`'s `-ldl -lpthread -lrt -lutil` | No | Yes / Yes | Yes / Yes |
| **Total Conservative Pinned CRT** | **`3,576,618` (`3.41 MiB`)** | **`15` regular files + `2` symlinks** | **`3,564,160 B` shared** -> **`12,458 B` (`12.2 KiB`) incremental delta** | `14` files (omit `Scrt1.o`) | `15` files |
| **Total Strict Minimal (no float/atexit/.init)** | **`2,431,512` / `2,433,152` (`2.32 MiB`)** | **`9` / `10` regular files** (with empty 8 B `libm.a`) | **`2,431,400 B` shared** -> **`112 B` (`.so`) / `1,752 B` (exe) delta** | `9` files | `10` files |
| *Reference: bundled `rust-lld` binary* | *`11,880,816` (`11.33 MiB`)* | *Already inside `rustc` sysroot; shares `libLLVM.so`* | *Toolchain-bundled (`+libz.so.1` `121,328 B`)* | *Required* | *Required* |
| *Comparator: host GCC 15 + binutils `ld.bfd`* | *`76,574,352` (`73.03 MiB`)* | *`gcc-15` (`1.28 MB`), `cc1` (`37.27 MB`), `lto1` (`36.00 MB`), `collect2` (`463 KB`), `ld.bfd` (`1.56 MB`); `~559 MiB` w/ `/usr/include` + `/usr/lib/gcc`* | *Not in `rustc` closure* | *Eliminated* | *Eliminated* |

*(\*`libm.so.6` is unnecessary when a crate invokes no `libm` transcendentals, as verified on `zerocopy/build.rs` and `libzerocopy_derive.so`, but required for `f64::sin()`, etc.)*

#### 1.4 Structural Split: Pure-Rust `build.rs` Crates vs. C-Compiling `build.rs` Crates

Basis: execution + companion report (`static-musl-hermetic-c-toolchains-and-cross-platform-confinement-ceilings` §2.2–2.3) + derived.

- **Pure-Rust `build.rs` crates** (e.g., `zerocopy/build.rs`, `proc-macro2/build.rs`, `serde`, `syn`, `libc`, `semver`, `autocfg`): invoke only `rustc` (for feature probes) and standard library file/env operations. Under direct `rust-lld` + the `15`-file (`12.2 KiB` delta) pinned glibc CRT (or static `x86_64-unknown-linux-musl` `link-self-contained=yes` for `build.rs` executables), **zero host C compiler, zero `/usr/include`, zero `/usr/libexec/gcc`, and zero `/usr/bin/ld` exist inside the build confinement boundary or TCB**.
- **C-compiling `build.rs` crates** (`cc`, `cmake`, `bindgen`, `*-sys` crates such as `ring`, `zstd-sys`, `openssl-sys`): invoke a C/C++ compiler driver (`CC`), archiver (`AR`), and system headers (`CPATH`/`/usr/include`). Direct `rust-lld` cannot substitute for `cc1`/Clang; these crates must either remain outside the pure-Rust tier or execute inside a dedicated hermetic C toolchain boundary (`zig cc`, Merkle-pinned `c-sysroot`, or OCI-digest-pinned container).

---

### 2. Inline SHA-1DC LOC Reality (`~200` vs. `6,037` LOC) vs. Hardened `git` Plumbing vs. GitHub SHA-256 Readiness

#### 2.1 Exact Non-Blank / Code LOC Breakdown of Upstream SHA-1DC Implementations

Basis: source (`sequoia-pgp/sha1collisiondetection@2c3a1758411e` `0.4.0`, `RustCrypto/hashes@e766aecfe34f` `sha1-checked 0.10.0`, `cr-marcstevens/sha1collisiondetection@a06f1adbe552`).

| Implementation & Module | Total Lines | Non-Blank Lines | Non-Comment Code Lines | Breakdown & Structural Cause of Line Count |
|---|---:|---:|---:|---|
| **`sha1collisiondetection 0.4.0` (`lib/` total)** | **`6,128`** | **`6,037`** | **`5,739`** | `c2rust` machine translation + `rustfmt` expansion |
| — `lib/ubc_check.rs` | `4,266` | **`4,261`** (`70.6%`) | `4,236` | **`3,032`** non-blank lines = raw `32 × 80` `SHA1_DVS` word arrays (1 element/line); **`1,229`** lines = `ubc_check()` |
| — `lib/sha1.rs` | `1,503` | **`1,451`** (`24.0%`) | `1,354` | 4× manually unrolled 80-round SHA-1 (`sha1_compression_W`, `sha1_compression_states`, `recompress_fast_{58,65}`) |
| — `lib/lib.rs` | `359` | `325` (`5.4%`) | `149` | Public API, `Digest` trait glue, doc comments (`+390` lines in CLI `src/{cli,main}.rs`, `+41` in `build.rs`) |
| **`sha1-checked 0.10.0` (`src/` total)** | **`2,331`** | **`2,183`** | **`2,098`** | Hand-cleaned Rust port (4-step macros + compact `ubc_check.rs`) |
| — `src/ubc_check.rs` | `1,175` | `1,170` (`53.6%`) | `1,154` | `696` non-blank lines = `SHA1_DVS` table; `474` lines = `pub const fn ubc_check` |
| — `src/compress.rs` | `787` | `689` (`31.6%`) | `665` | 4-round macro-assisted compression & fast recompression (`58`, `65`) |
| — `src/lib.rs` | `369` | `324` (`14.8%`) | `279` | `Sha1`, `Builder`, `CollisionResult`, `Digest` integration |
| **C Reference (`cr-marcstevens/sha1collisiondetection` `lib/`)** | **`2,445`** | **`2,153`** | **`2,002`** | Upstream Marc Stevens / Dan Shumow C reference |
| — `lib/sha1.c` + `lib/sha1.h` | `2,021` | `1,746` | `1,639` | Preprocessor-unrolled SHA-1 + `recompress_fast_{0..79}` dispatch |
| — `lib/ubc_check.c` + `lib/ubc_check.h` | `424` | `407` | `363` | `99` non-blank lines = dense `sha1_dvs[32]` rows (80 words/line); `266` lines = `ubc_check()` |
| **Compact UBC-Free Pure-Rust Prototype (`support/compact_sha1dc.rs`, `mod sha1dc`)** | **`217`** | **`201`** | **`198`** | Rolled 80-round forward/backward loops + **2 16-word DV seeds** expanded via SHA-1 message schedule; **0 crates, 0 `unsafe`** |

#### 2.2 Disturbance-Vector Seed Compression & Empirical Throughput / Detection Pareto Frontier

Basis: source + execution (`support/compact_sha1dc.rs` compiled with `rustc 1.102.0-nightly -C opt-level=3` on Linux `x86_64`, plus compact-UBC variant using `sha1-checked 0.10.0`'s `ubc_check`, plus `git 2.56.1` `fsck --full --strict` on a 1-commit `zerocopy/` pack).

Inspecting all 32 active entries of `sha1_dvs` in `cr-marcstevens/sha1collisiondetection@a06f1adbe552:lib/ubc_check.c` confirms two exact algebraic invariants:
1. Every 80-word disturbance vector `dm[0..80]` satisfies the invertible SHA-1 message recurrence (`dm[t] = rotl(dm[t-3] ^ dm[t-8] ^ dm[t-14] ^ dm[t-16], 1)` forward and `dm[t] = rotr(dm[t+16], 1) ^ dm[t+13] ^ dm[t+8] ^ dm[t+2]` backward) from a 16-word window at step `K`.
2. Across all 32 vectors (`16` Type-I for `K ∈ 43..52, B ∈ {0, 2}`; `16` Type-II for `K ∈ 45..56, B ∈ {0, 2}`; all using `test_t ∈ {58, 65}`), every `K..K+16` window is literally **`SEED_I.rotate_left(B)`** or **`SEED_II.rotate_left(B)`**. Expanding those two 16-word constants + 32 4-tuples reproduces all `32 × 80 = 2,560` words bit-for-bit identically (`SHA-256 = 0c9ab8736a839581a5716b66bace5048fdde4984d63006f71affeac30f99e199`).

| SHA-1 / SHA-1DC Option | Core LOC (Non-Blank / Code) | Total TCB Crates / Binary & `unsafe` | NIST (4) + SHAttered (2) + Shambles (2) | 1 MiB Time & Speed | 10 MiB Time & Speed | Slowdown vs. Plain Rolled SHA-1 |
|---|---:|---|---|---:|---:|---:|
| **Plain rolled-loop pure-Rust SHA-1 (no DC)** | ~95 | 0 crates / 0 `unsafe` | NIST 4/4; **Coll 0/4 (vulnerable)** | `3.8 ms` (`266.6 MiB/s`) | `36.4 ms` (`274.7 MiB/s`) | `1.00x` |
| **Compact UBC-free inline SHA-1DC (`support/compact_sha1dc.rs`)** | **`201` / `198`** | **0 crates / 0 `unsafe`** | **NIST 4/4; Coll 4/4 (exact safe hash)** | **`69.6 ms` (`14.4 MiB/s`)** | **`712.4 ms` (`14.0 MiB/s`)** | **`19.57x`** (`25.7x` vs. `sha1-checked`) |
| **Compact UBC-accelerated inline SHA-1DC** (`mod sha1dc` + `ubc_check`) | **`707`** (`201` + `506`) | **0 crates / 0 `unsafe`** | **NIST 4/4; Coll 4/4 (exact safe hash)** | **`5.1 ms` (`194.2 MiB/s`)** | **`47.5 ms` (`210.6 MiB/s`)** | **`1.30x`** (`1.71x` vs. `sha1-checked`) |
| **`sha1-checked 0.10.0`** *(companion report baseline, 64 MiB)* | `2,183` / `2,098` (`29,571` total) | 10 crates / 96 `unsafe` (`0` proc-macros) | NIST + Coll 4/4 | — | **`360.3 MiB/s`** *(64 MiB)* | `0.76x` *(4-way unrolled)* |
| **`sha1collisiondetection 0.4.0`** *(companion report baseline, 64 MiB)* | **`6,037`** / `5,739` (`32,139` total) | 4 crates / 184 `unsafe` (`1` proc-macro `rustversion`) | NIST + Coll 4/4 | — | **`311.6 MiB/s`** *(64 MiB)* | `0.88x` |
| **Hardened `git 2.56.1` plumbing (`git fsck --full --strict`)** | `4.53 MiB` ELF + `4` `.so`s = **`7.26 MiB`** | Host C binary (`/usr/bin/git` `4,525,808 B`, `libpcre2-8` `719,520 B`, `libz` `121,328 B`, `libc` `2,018,344 B`, `ld-linux` `230,200 B`) + config/hook/cache surface | Coll 4/4 (raw `sha1dc` built in) | — | **`494.8 ms` on `73.17 MiB` 1-commit `zerocopy/` pack** (`~148 MiB/s` incl. zlib + tree fsck) | — |

**Practical sizing takeaway:**
- On small-to-medium single-commit trees (e.g., `1–10 MiB`), **UBC-free compact inline SHA-1DC (`198` code LOC, `0` crates, `0` `unsafe`)** costs `70–712 ms` (`~5.2 s` on `google/zerocopy@d633d6be`'s `73.17 MiB` `zerocopy/` crate subtree including vendored crates, or `~10.2 s` on the full `143.44 MiB` monorepo HEAD tree).
- When hashing multi-hundred-MiB trees or historical packs, **adding the `~506`-line zero-`unsafe` `ubc_check()` function** yields **`210.6 MiB/s`** (`~348 ms` on `73.17 MiB`, `15.0x` faster than UBC-free) at **`~707` total non-blank LOC and zero external crate dependencies** — beating both `sha1collisiondetection 0.4.0` (`6,037` lib LOC + `rustversion` proc-macro) and `git 2.56.1` (`7.26 MiB` C binary + auxiliary-cache/config/hook attack surface).

#### 2.3 GitHub `objectFormat = sha256` Readiness Status (Observed `2026-12-11`)

Basis: documentation (`github/docs@670f79d1998c3d8f0ad13a6c890e88ad0a85e68b`) + execution (`gh api repos/google/zerocopy/hash-algorithm`).

Primary-source inspection of `github/docs@670f79d1998c`:
- `data/features/sha256-repositories.yml`: `# SHA-256 repositories (public preview)` / `# Not currently scheduled for GHES` / `versions: { fpt: '*', ghec: '*' }`.
- `content/repositories/creating-and-managing-repositories/about-repositories.md:120-139` (`## About SHA-256 repositories`):
  - New repositories on `github.com` and GitHub Enterprise Cloud can select SHA-256 via the web UI or REST API (Public Preview launched December 2026); SHA-1 remains the default.
  - **Immutable at creation:** *"You can't change a repository's hash algorithm after you create it. Repositories created with SHA-1 continue to use SHA-1, and you can't convert them to SHA-256 in place."*
  - **No cross-algorithm interoperability:** *"Git can't push or fetch between repositories that use different hash algorithms. Clones and forks use the same hash algorithm as the original repository."*
  - **Client/tooling gaps:** Requires Git `>= 2.30` (`>= 2.41` for cloning empty SHA-256 repos); neither `gh` CLI nor GitHub Desktop supports creating SHA-256 repositories; GHES is unscheduled.
- **Live REST API verification (`2026-12-11`):** `GET https://api.github.com/repos/google/zerocopy/hash-algorithm` returns `{"hash_algorithm": "sha1"}`.

**Architectural consequence (derived):** While greenfield repositories on `github.com` can now opt into SHA-256, all existing SHA-1 repositories (`google/zerocopy`, `rust-lang/rust`, existing crates) cannot migrate in-place. Any verifier handling existing GitHub or GHES repositories must retain SHA-1DC collision detection indefinitely.

---

### 3. Out-of-Process Proc-Macro Expansion Feasibility in Stock `rustc 1.102`

Basis: source (`rust-lang/rust@3ef0c22cdb86ac42dc6b8f0f1ec36857daa6f2a1`, verified via `support/probe_rustc_oop_procmacro_audit.py`) + derived.

#### 3.1 Exact Hardcoded In-Process `dlopen` Call Chain in `rustc 1.102.0-nightly (3ef0c22cd)`

1. **`CStore` creation is hardcoded inside `rustc_interface::passes`:**
   `compiler/rustc_interface/src/passes.rs:970-971` constructs `CStore` directly inside `create_and_enter_global_ctxt`:
   ```rust
   let cstore =
       FreezeLock::new(Box::new(CStore::new(compiler.codegen_backend.metadata_loader())) as _);
   ```
   stored in `Untracked { cstore, ... }` (`passes.rs:975-981`). No field on `Config` or `Callbacks` can substitute `CStore`.
2. **Eager in-process `dlopen()` during crate registration:**
   `CStore::maybe_resolve_crate` (`compiler/rustc_metadata/src/creader.rs:884`) -> `load_proc_macro` (`creader.rs:730-803`) -> `register_crate` (`creader.rs:696-709`):
   ```rust
   let raw_proc_macros = if crate_root.is_proc_macro_crate() {
       ...
       let dlsym_dylib = dlsym_source.dylib.as_ref().expect("no dylib for a proc-macro crate");
       Some(self.dlsym_proc_macros(dlsym_dylib, dlsym_root.stable_crate_id())?)
   } else {
       None
   };
   ```
   `CStore::dlsym_proc_macros` (`creader.rs:1021-1027`) delegates directly to `compiler/rustc_metadata/src/host_dylib.rs:126-147` (`dlsym_proc_macros`) -> `load_symbol_from_dylib` (`host_dylib.rs:106-124`) -> `load_dylib` (`host_dylib.rs:43-90`) -> `attempt_load_dylib` (`host_dylib.rs:36`):
   ```rust
   unsafe { libloading::Library::new(path) }
   ```
   This invokes `dlopen()` in `rustc`'s own process (immediately executing any ELF `.init_array` constructors inside the untrusted `.so`), resolves `__rustc_proc_macro_decls_<stable_crate_id>__` (`*const &[ProcMacroClient]`), and **intentionally leaks the `Library` handle via `std::mem::forget(lib)` (`host_dylib.rs:121`)**.
3. **Untracked macro loading & raw C function-pointer dispatch:**
   `Resolver::get_macro_by_def_id` (`compiler/rustc_resolve/src/build_reduced_graph.rs:205`) invokes `self.cstore().load_macro_untracked(self.tcx, def_id)` (`compiler/rustc_metadata/src/rmeta/decoder/cstore_impl.rs:634-650`), which calls `CrateMetadata::load_proc_macro` (`compiler/rustc_metadata/src/rmeta/decoder.rs:1115-1146`) -> `raw_proc_macro` (`decoder.rs:1045-1059`) to wrap each `ProcMacroClient` into `SyntaxExtensionKind::{Bang, Attr, Derive}`.
   During expansion (`compiler/rustc_expand/src/proc_macro.rs:49, 77, 179`), `BangProcMacro`, `AttrProcMacro`, and `DeriveProcMacro` call `self.client.run1(&strategy, proc_macro_server::Rustc::new(ecx), ...)` / `run2(...)`, where `Client` (`library/proc_macro/src/bridge/client.rs:219-223`) is an in-process C ABI function pointer:
   ```rust
   #[repr(C)]
   #[derive(Copy, Clone)]
   pub struct Client {
       pub(super) run: extern "C" fn(BridgeConfig<'_>) -> Buffer,
   }
   ```
   Passing `-Z proc-macro-execution-strategy=cross-thread` (`rustc_expand/src/proc_macro.rs:16-21`, `library/proc_macro/src/bridge/server.rs:186-223`) spawns a `std::thread::spawn` worker **in the same OS process and address space**, providing zero memory or OS-level isolation.

#### 3.2 Exhaustive Audit of `rustc_private` Hooks (Conclusively Ruling Out Unpatched OOP Substitution)

| Stock `rustc_private` / CLI Surface (`3ef0c22cd`) | Exact Source Location | Can Substitute an Out-of-Process Proc-Macro Server? | Exact Reason |
|---|---|---|---|
| `rustc_driver::Callbacks` | `compiler/rustc_driver_impl/src/lib.rs:120-151` | **No** | Exposes only `config`, `after_crate_root_parsing`, `after_expansion`, `after_analysis`. `after_expansion` runs after `dlopen` + expansion have already executed. |
| `rustc_interface::Config` | `compiler/rustc_interface/src/interface.rs:318-375` | **No** | Contains `opts`, `crate_cfg`, `crate_check_cfg`, `input`, `output_dir`, `output_file`, `ice_file`, `file_loader`, `lint_caps`, `psess_created`, `track_state`, `register_lints`, `override_queries`, `extra_symbols`, `make_codegen_backend`, `using_internal_features`. Zero proc-macro fields. |
| `Config::override_queries` (`Providers`) | `passes.rs:995-997`, `cstore_impl.rs:634` | **No** | `CStore::register_crate`, `dlsym_proc_macros`, and `load_macro_untracked` are direct `CStore` methods, not `rustc_middle::util::Providers` queries. |
| `Config::file_loader` (`FileLoader`) | `interface.rs:335, 403` | **No** | Abstracts `SourceMap` `.rs` reads only; `host_dylib::load_dylib` passes a raw filesystem `&Path` directly to `libloading::Library::new`. |
| `Config::make_codegen_backend` | `interface.rs:368-369`, `passes.rs:971` | **No** | Supplies `MetadataLoader` for extracting `.rustc` sections from `.rlib`/`.so`; `creader.rs:706` still hardcodes `host_dylib::dlsym_proc_macros`. |
| `EXPAND_DERIVE_MACRO_CACHED` (`AtomicRef`) | `rustc_expand/src/proc_macro.rs:116, 197-205` | **No** | Runs only for `DeriveProcMacro` when incremental + `-Z cache-proc-macros` are active (misses `Bang` and `Attr`), and executes **after** `creader.rs:706` has already `dlopen()`-ed the `.so`. |
| `-Z wasm-proc-macros` | `options.rs:3058`, `session.rs:1407`, `locator.rs:363`, `creader.rs:791-798` | **No (WIP in `3ef0c22cd`)** | Only adds `wasm32-wasip2` target/locator plumbing; `creader.rs:705-706` still unconditionally calls `host_dylib::dlsym_proc_macros` with zero Wasm or IPC runtime execution. |

*(Note: `compiler/rustc_metadata/src/locator.rs:986-1008` exposes `pub fn get_proc_macros` specifically for `rust-analyzer-proc-macro-srv`, which runs out-of-process in `rust-analyzer`, not inside `rustc` itself.)*

#### 3.3 Minimal Upstream Patch Seam & Security Closure of an OOP Landlock-Jailed Proc-Macro Server

Although stock `rustc` lacks the hook, `library/proc_macro/src/bridge/server.rs:90-215` **already isolates all compiler state (`ExtCtxt`, `TokenStream`, `Span`, `Symbol`, diagnostics, `tracked::*`) behind a pure byte-buffer RPC dispatcher**:
```rust
while let Some(b) = server.recv() {
    server.send(dispatcher.dispatch(b));
}
```
Every request and reply crosses `Dispatcher::dispatch(&mut self, buf: Buffer) -> Buffer` as serialized `ApiTags` + opaque `u32` `HandleStore` IDs with zero raw pointers.

**Estimated minimal upstream patch seam (~80–150 LOC across 4 areas):**
1. `library/proc_macro/src/bridge/server.rs`: Expose `Dispatcher::dispatch` (or a `run_server_with_transport` helper) decoupled from `extern "C" fn(BridgeConfig<'_>) -> Buffer`.
2. `compiler/rustc_metadata/src/{creader.rs, rmeta/decoder.rs}`: Generalize `CrateMetadata::raw_proc_macros` from `Option<&'static [ProcMacroClient]>` to an enum distinguishing `InProcess(&'static [ProcMacroClient])` from `OutOfProcess { dylib_path: PathBuf, stable_crate_id: StableCrateId, count: usize }`, bypassing `host_dylib::dlsym_proc_macros` (`dlopen`) completely when an OOP runner is configured.
3. `compiler/rustc_expand/src/proc_macro.rs`: Dispatch `BangProcMacro`, `AttrProcMacro`, and `DeriveProcMacro` over the OOP runner's length-prefixed `socketpair` loop (`while let Some(req) = recv() { send(dispatcher.dispatch(req)); }`) to a child worker that loads the `.so` inside its own jail and proxies `BridgeConfig.dispatch` back over the socket.
4. `compiler/rustc_interface/src/{interface.rs, passes.rs}`: Add an optional `pub proc_macro_runner: Option<Arc<dyn ProcMacroRunner + Send + Sync>>` hook on `Config` (or `-Z proc-macro-server=<path>`) threaded into `CStore` and `Session`.

**Security blind spots closed (and residual limits):**
- **Closes in-process memory corruption & `.init_array` RCE:** Untrusted `.so` code and `.init_array` constructors never map into `rustc`'s address space and cannot mutate `TyCtxt`, MIR, dep-graphs, or output files in memory.
- **Closes untracked `std::fs::read_to_string()` / ambient env-var / network blind spots:** In stock `rustc`, `proc_macro_server.rs:509-519` (`track_env_var` / `track_path`) records dependencies into `sess.env_depinfo` / `sess.file_depinfo` **only** when a proc-macro voluntarily invokes unstable `proc_macro::tracked::*`; direct `std::fs::read_to_string()` or `std::env::var()` succeeds silently with zero tracking. Executing the worker in a scrubbed environment (`env -i` + allowlisted `CARGO_*`) with **Landlock read-only confinement** (restricted to the `.so`, dynamic loader `.so`s, and explicitly allowed workspace roots — or zero workspace filesystem access if forcing file reads through a brokered RPC) plus **`seccomp-bpf` denying network syscalls** causes undeclared host reads and network access to fail closed with `EACCES`/`EPERM`.
- **Residual surface:** An OOP proc-macro can still emit malicious valid Rust tokens (mitigated by downstream analysis/verification, not OS sandboxing) or exhaust CPU/RAM (mitigated by `RLIMIT_*`/cgroup quotas).

## Boundaries

- **Static `x86_64-unknown-linux-musl` `build.rs` compilation on `rustc 1.102.0-nightly (3ef0c22cd)` (`not examined` directly on `1.102`):** The `rust-std-x86_64-unknown-linux-musl` target archive for `2026-11-11` was not installed in the offline test environment; static-musl zero-C pure-Rust linking via `rust-lld -C linker-flavor=ld.lld -C link-self-contained=yes -C target-feature=+crt-static` is already established on `rustc 1.100.0` (`google/zerocopy` test suite) in companion report `static-musl-hermetic-c-toolchains-and-cross-platform-confinement-ceilings` (§2.1).
- **Non-`x86_64` and non-Linux CRT closures (`not examined`):** Minimal glibc CRT file lists and byte counts were measured specifically on Linux `x86_64` with glibc `>= 2.34` (where `libdl`, `libpthread`, `librt`, and `libutil` are merged into `libc.so.6`, making empty 8-byte `.a` stubs sufficient). Older glibc (`< 2.34`), `aarch64-unknown-linux-gnu` (`ld-linux-aarch64.so.1`), macOS (`ld64.lld` + Apple SDK TBD stubs), and Windows (`lld-link` + MSVC/MinGW import libs) require platform-specific CRT closures.
- **C-compiling `build.rs` crates (`known not to apply` to zero-C `rust-lld`):** Crates calling `cc`/`cmake` cannot link without a C compiler and C headers; see §1.4.
- **Unpatched `rustc` workarounds such as `LD_PRELOAD`-intercepting `dlopen` (`not examined` / fragile):** Intercepting `libloading::Library::new` externally via `LD_PRELOAD` cannot safely proxy `proc_macro::bridge::client::Client`'s in-process `BridgeConfig` callback ABI without patching `rustc` or rewriting the proc-macro ABI, and violates dynamic-loader hardening invariants.
- **Upstream `rustc` patch implementation (`derived` estimate, not compiled):** The 4-file OOP proc-macro patch seam in §3.3 is derived directly from `rust-lang/rust@3ef0c22cdb86ac42dc6b8f0f1ec36857daa6f2a1` source; an actual patched `rustc` build and IPC benchmark were not executed.

## Evidence

All empirical runs, `strace` captures, `readelf`/`nm` inspections, LOC audits, and API queries were acquired on `2026-12-11` on Linux `x86_64` (`rustc 1.102.0-nightly (3ef0c22cd 2026-11-11)`, `git 2.56.1`, `gcc 15.2.0`):

1. **`rust-lld` + Minimal Pinned CRT linking probes:**
   - [`support/probe_rust_lld_minimal_crt.py`](support/probe_rust_lld_minimal_crt.py) — constructs the `15`-file (`3,576,618 B`) minimal pinned glibc CRT directory, compiles/runs self-contained executable + proc-macro `.so` probes under `env -i PATH=<empty>` and `strace -f -e execve,openat` (asserting 0 `gcc`/`cc`/`collect2`/`/usr/libexec`/`/usr/bin/ld` executions), and optionally runs an end-to-end `cargo build --offline --features derive` against `google/zerocopy@d633d6be90c9699564b24e856b1d51b4bcbe8f47` (`7.90 s`, `rc = 0`).
   - Direct `readelf -h -d` and `nm --defined-only` measurements on `rustc` (`646,464 B`), `librustc_driver-789fff502791d0da.so` (`165,349,728 B`), `rust-lld` (`11,880,816 B`), `libzerocopy_derive.so` (`9,548,000 B`), host glibc/GCC CRT objects, and host GCC 15 / binutils binaries (`76,574,352 B`).
2. **Inline SHA-1DC LOC, correctness, throughput, and GitHub SHA-256 evidence:**
   - [`support/compact_sha1dc.rs`](support/compact_sha1dc.rs) — standalone zero-dependency, zero-`unsafe` pure-Rust SHA-1DC (`mod sha1dc`: `217` total / `201` non-blank / `198` code LOC) with NIST, SHAttered (320 B), and SHA-1-is-a-Shambles (640 B) self-tests and 1 MiB / 10 MiB benchmarks (`14.0 MiB/s` UBC-free; `210.6 MiB/s` with `sha1-checked 0.10.0`'s `506`-line `ubc_check`).
   - Exact line-count audits of `sequoia-pgp/sha1collisiondetection@2c3a1758411e4000506360e5fdfbb5631e84b12c` (`0.4.0`), `RustCrypto/hashes@e766aecfe34f29a5628fa9047775b2eb8e713aa9` (`sha1-checked 0.10.0`), and `cr-marcstevens/sha1collisiondetection@a06f1adbe5522f3c939cd6a3f13d5ec7f4c1a988` (`lib/{sha1,ubc_check}.{c,h}`, 32×80 DV table `SHA-256 = 0c9ab8736a839581a5716b66bace5048fdde4984d63006f71affeac30f99e199`).
   - `git 2.56.1` binary + `ldd` closure (`7,615,200 B`, 5 files) and `git fsck --full --strict --no-dangling` (`494.8 ms` on a 1-commit `73.17 MiB` `zerocopy/` pack).
   - `github/docs@670f79d1998c3d8f0ad13a6c890e88ad0a85e68b`: `data/features/sha256-repositories.yml`, `content/repositories/creating-and-managing-repositories/about-repositories.md:120-139`, `creating-a-new-repository.md:30-51`; live `GET /repos/google/zerocopy/hash-algorithm` -> `{"hash_algorithm": "sha1"}`.
3. **Out-of-process proc-macro audit (`rust-lang/rust@3ef0c22cdb86ac42dc6b8f0f1ec36857daa6f2a1`):**
   - [`support/probe_rustc_oop_procmacro_audit.py`](support/probe_rustc_oop_procmacro_audit.py) — verifies all primary-source anchors across `compiler/rustc_metadata/src/{host_dylib.rs:36,106-147, creader.rs:696-709,791-798,1021-1027, locator.rs:363-369,986-1008, rmeta/decoder.rs:1045-1059,1115-1146, rmeta/decoder/cstore_impl.rs:634-650}`, `compiler/rustc_expand/src/{proc_macro.rs:16-205, proc_macro_server.rs:509-519}`, `compiler/rustc_resolve/src/build_reduced_graph.rs:200-216`, `compiler/rustc_interface/src/{interface.rs:318-375, passes.rs:970-997}`, `compiler/rustc_driver_impl/src/lib.rs:120-151`, `compiler/rustc_session/src/{options.rs:3058, session.rs:1407}`, and `library/proc_macro/src/bridge/{client.rs:219-223, server.rs:90-223}`.

## Revalidation

1. **Re-verify `rust-lld` + minimal pinned glibc CRT linking (executables, proc-macro `.so`, and full `google/zerocopy` build):**
   ```bash
   python3 -B reports/tcb-floor-rust-lld-crt-inline-sha1dc-and-oop-procmacro-feasibility/support/probe_rust_lld_minimal_crt.py
   # Optional full offline zerocopy build check (pass path to a zerocopy crate dir with vendored deps):
   python3 -B reports/tcb-floor-rust-lld-crt-inline-sha1dc-and-oop-procmacro-feasibility/support/probe_rust_lld_minimal_crt.py --zerocopy-dir /path/to/zerocopy
   ```
   Expected: exits `0`, prints `EXE_OK` and `PM_EXPAND_OK`, and asserts zero `gcc`/`cc`/`collect2`/`/usr/libexec`/`/usr/bin/ld` executions in `strace`.
2. **Re-verify compact UBC-free SHA-1DC correctness and throughput:**
   ```bash
   rustc -C opt-level=3 --edition=2021 \
     reports/tcb-floor-rust-lld-crt-inline-sha1dc-and-oop-procmacro-feasibility/support/compact_sha1dc.rs \
     -o /tmp/compact_sha1dc && /tmp/compact_sha1dc
   ```
   Expected: exits `0`, passes all 4 NIST vectors (`coll=false`), detects all 4 SHAttered/Shambles vectors (`detected=true`) with matching safe-mitigated digests, and prints 1 MiB / 10 MiB throughput.
3. **Re-check GitHub SHA-256 repository status and `rustc` OOP proc-macro hooks on newer revisions:**
   ```bash
   gh api repos/google/zerocopy/hash-algorithm
   python3 -B reports/tcb-floor-rust-lld-crt-inline-sha1dc-and-oop-procmacro-feasibility/support/probe_rustc_oop_procmacro_audit.py
   ```
   On newer `rust-lang/rust` revisions, additionally diff `compiler/rustc_metadata/src/creader.rs` (`register_crate` / `wasm_proc_macros`), `compiler/rustc_interface/src/interface.rs` (`Config`), and `library/proc_macro/src/bridge/server.rs` (`ExecutionStrategy`) to detect whether upstream lands an out-of-process or Wasm proc-macro executor.
