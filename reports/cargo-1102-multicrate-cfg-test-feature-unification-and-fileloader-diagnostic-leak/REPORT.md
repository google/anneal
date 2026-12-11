# Cargo 1.102 Multi-Crate `cfg(test)` & `dev-dependencies` Feature Unification, Scope Evasion, and `rustc` `FileLoader` Diagnostic `std::fs::read` Fallback Leak

## Summary

On `rustc 1.102.0-nightly` (`3ef0c22cdb86ac42dc6b8f0f1ec36857daa6f2a1`) and `cargo 1.102.0-nightly` (`c07ac2c4d12237effc4b94f4543769b421790045`) on Linux (`x86_64`, Landlock ABI 9):

1. **Multi-crate `cfg(test)` / `dev-dependencies` / workspace feature unification silently mutates `Svh`, `StableCrateId`, `-C metadata`, `mir_keys`, and `DropGlue` shims across compilation modes:**
   - Under Cargo `resolver = "2"` and `resolver = "3"` (identical on all tested unification axes), `cargo check -p <pkg>` isolates normal `[dependencies]` from `[dev-dependencies]`, whereas **`cargo check -p <pkg> --all-targets` and `cargo test -p <pkg> --no-run` unify `[dev-dependencies]` features into the library build of every upstream dependency** (and `cargo check --workspace` unifies features across all workspace members). Under `resolver = "1"`, even plain `cargo check -p <pkg>` unifies `[dev-dependencies]`.
   - In a targeted 3-crate workspace (`core_lib` -> `mid_lib` -> `app`) where `app` adds `[dev-dependencies] core_lib = { features = ["safe_mode"] }`, verifying under `--all-targets`, `cargo test --no-run`, or `cargo check --workspace` compiles `core_lib` with `feature="safe_mode"` (`mir_keys=4`, null-checked safe body, real 2-BB `DropGlue` shim for `Guard`), whereas a downstream consumer's `cargo check -p app` compiles `core_lib` **without** `safe_mode` (`mir_keys=2`, unchecked `unsafe { *p }`, no `DropGlue`), with completely different `-C metadata`, `-C extra-filename`, `StableCrateId`, and `Svh` across `core_lib`, `mid_lib`, and `app`. Furthermore, `cargo test --no-run` changes `-C metadata`, `StableCrateId`, and `Svh` **again** relative to `cargo check --all-targets` because it emits `.rlib`s instead of metadata-only `.rmeta`s.
   - The same divergence reproduces on verbatim `google/zerocopy@d633d6be90c9699564b24e856b1d51b4bcbe8f47` (`v0.8.66`) + `zerocopy-derive` + a consumer crate with `[dev-dependencies] zerocopy = { features = ["std", "alloc", "derive"] }`: `zerocopy` shifts from `mir_keys=9,373` (`derive` only) under `cargo check` to `mir_keys=9,400` (`alloc,std,derive`) with distinct `-C metadata`, `StableCrateId`, and `Svh` under `--all-targets` and `cargo test --no-run`.
2. **Duplicate semver versions and workspace scope-evasion traps:**
   - Cargo forbids two workspace members with the same package name (`error: two packages named foo in this workspace`), but allows a crate to depend on two semver-incompatible versions (`foo 1.0.0` + `foo 2.0.0`) via path/registry dependencies. Inside `rustc`, `tcx.crates(())` exposes **two distinct `CrateNum`s with the identical `crate_name == "foo"`**, distinguished only by `StableCrateId`, `Svh`, `-C metadata`, and `-C extra-filename`.
   - `workspace.exclude` silently hides in-tree crates from `cargo metadata --no-deps` and `cargo check --workspace`; `workspace.default-members` causes bare `cargo check` to skip listed workspace members; `cargo check --workspace --lib` skips `src/bin/`, `examples/`, `tests/`, and `benches/`; and `autobins = false` / `autoexamples = false` / `autotests = false` / `autobenches = false` hide unreferenced `src/bin/*.rs`, `examples/*.rs`, `tests/*.rs`, and `benches/*.rs` files even from `cargo metadata` and `--all-targets`.
3. **`rustc_parse::new_parser_from_file` bypasses `Config.file_loader` via direct `std::fs::read` (and `std::fs::read_dir`) and leaks denied out-of-tree file contents to `stderr`:**
   - In `compiler/rustc_parse/src/lib.rs:118-164`, whenever `SourceMap::load_file(path)` fails (including when a custom `VerifyingFileLoader::read_file` denies out-of-tree paths with `ErrorKind::PermissionDenied` without making any syscall), `rustc` unconditionally falls back to `if let Ok(contents) = std::fs::read(path)` (`line 155`) bypassing `FileLoader` completely.
   - For any denied out-of-tree file containing invalid UTF-8 or UTF-16 (`include!("../secret_nonutf8.rs")`, `include!("../secret_utf16.rs")`, `#[path = "../outside_nonutf8.rs"] mod outside;`, `#[path = "link_out.rs"] mod link_out;` via an escaping symlink, or direct out-of-tree input), `utf8_error` (`lines 168-215`) **prints the denied file's contents directly to `stderr`**. Even for valid UTF-8 out-of-tree files, `rustc` silently `openat()`s and `read()`s the entire file into compiler memory (acting as a UTF-8/binary existence oracle). Separately, `ErrorKind::NotFound` triggers `std::fs::read_dir(parent)` (`line 138`) to suggest sibling filenames from out-of-tree directories, and `@../secret.txt` response-file arguments bypass `FileLoader` pre-config and print file text directly in diagnostics.
4. **In-process Linux Landlock (ABI v3+) closes all bypass leaks with `EACCES` while preserving legitimate workspace patterns — provided `LANDLOCK_ACCESS_FS_REFER` is granted:**
   - Confining the `rustc_private` process with a Linux Landlock ruleset scoped to workspace RO + toolchain RO + explicit `OUT_DIR` RO + output dir RW causes every out-of-tree `std::fs::read` fallback, escaping symlink, and `@../secret.txt` argfile to fail in the kernel with `openat(...) = -1 EACCES`, yielding `0` bytes read and `0` bytes leaked to `stderr`.
   - **Critical Landlock ABI v2+ requirement:** `rustc` writes `.rmeta`/`.rlib` artifacts into a temporary subdirectory under `--out-dir` (e.g., `out/rmetaXXXXXX/full.rmeta`) and `rename()`s across directory levels into `out/lib<crate>.rmeta`. Omitting `LANDLOCK_ACCESS_FS_REFER` (`1 << 13`) causes `rename()` to fail with `EXDEV (os error 18)` even inside an RW-allowed output directory. With `LANDLOCK_ACCESS_FS_REFER | LANDLOCK_ACCESS_FS_TRUNCATE`, all legitimate patterns succeed (`rc=0`): workspace sibling path dependencies (`--extern` and workspace-scoped `#[path]`), intra-workspace symlinks, duplicate `mod a; #[path = "a.rs"] mod b;` (noting `FileLoader::read_file` is invoked **twice** for `src/a.rs`), and `include_bytes!(concat!(env!("OUT_DIR"), "/blob.bin"))` (when `OUT_DIR` is allowlisted).

## Applicability

- **Direct subjects:**
  - `rust-lang/rust@3ef0c22cdb86ac42dc6b8f0f1ec36857daa6f2a1` (`rustc 1.102.0-nightly`, 2026-11-11) including `rustc-src` (`compiler/rustc_parse/src/lib.rs`) and `rustc-dev`.
  - `rust-lang/cargo@c07ac2c4d12237effc4b94f4543769b421790045` (`cargo 1.102.0-nightly`, 2026-11-06).
  - `google/zerocopy@d633d6be90c9699564b24e856b1d51b4bcbe8f47` (`v0.8.66`, unmodified) as the real-world library + proc-macro workspace fixture.
  - Linux kernel `7.1.6` (`x86_64`, Landlock ABI 9; ruleset requires Landlock ABI v3+ for `LANDLOCK_ACCESS_FS_REFER` and `LANDLOCK_ACCESS_FS_TRUNCATE`, available since Linux 6.2).
- **Relationship among subjects:** Complements the companion report on `FileLoader` proc-macro blind spots (`rustc-unpretty-expanded-fileloader-and-wasm-proc-macro-limits`) by characterizing (a) Cargo's multi-crate feature-unification and workspace-scoping interactions with `rustc` crate identities (`Svh`, `StableCrateId`, `-C metadata`, `DropGlue`), and (b) `rustc`'s own non-proc-macro `std::fs::read` / `std::fs::read_dir` bypass of `Config.file_loader` and its kernel-enforced Landlock closure.
- **Host/OS scope:** Cargo resolver and `rustc_parse` `std::fs::read` findings are OS-independent. Linux Landlock confinement (`SYS_landlock_{create_ruleset,add_rule,restrict_self}` = `444`/`445`/`446` on `x86_64`) is Linux-specific (kernel >= 6.2 for ABI v3 `REFER` + `TRUNCATE`).

## Findings

### 1. Multi-Crate `cfg(test)` & `dev-dependencies` Feature Unification Binding

Basis: execution (`support/svh_mir_inspector.rs`, `support/probe_multicrate_unification.py`).

#### 1.1 Real 3-Crate Workspace (`zerocopy` v0.8.66 + `zerocopy-derive` + `zc_consumer`)

With `zc_consumer` declaring `zerocopy = { path = "...", default-features = false, features = ["derive"] }` under `[dependencies]` and `zerocopy = { path = "...", features = ["std", "alloc", "derive"] }` under `[dev-dependencies]` (`resolver = "2"`):

| Cargo command | `zerocopy` `--cfg` features | `zerocopy` `-C metadata` / `-C extra-filename` | `zerocopy` `StableCrateId` | `zerocopy` `Svh` (seen by `zc_consumer`) | `zerocopy` `mir_keys` | `zc_consumer` units compiled |
|---|---|---|---|---|---:|---|
| `cargo check -p zc_consumer` | `derive`, `zerocopy-derive` | `59ab018d4b4ff883` / `-adb44dcd91a8c668` | `18349846715510189468` | `ec17b443690d8c5bd85b4252bebf7d14` | **9,373** | 1 (`[Rlib]`, `mir_keys=71`) |
| `cargo check -p zc_consumer --all-targets` | **`alloc`, `derive`, `std`, `zerocopy-derive`** | `a6d6e2a03a7b17b6` / `-2ac5d0759395e94b` | `5305489907206002981` | `3cfc0a1c68220cde77e5bf1ec48af876` | **9,400** | 2 (`[Rlib]` `mir_keys=71` + `[Executable]` `cfg(test)` `mir_keys=75`, distinct `StableCrateId`s) |
| `cargo test -p zc_consumer --no-run` | **`alloc`, `derive`, `std`, `zerocopy-derive`** | `1adaef79c62a166b` / `-6d76c9ee2baec30f` | `13064945607418668772` | `7a1252ac3116138a826c8213fd063f2e` | **9,400** | 2 (`[Rlib]` `mir_keys=71` + `[Executable]` `cfg(test)` `mir_keys=75`, distinct `StableCrateId`s) |

(`zerocopy-derive`, compiled as a host `proc-macro`, kept identical `-C metadata=c1162078d5f36d1a`, `StableCrateId=17903028388973127513`, and `Svh=98a245490bebed5571b659c97df715f9` across all three commands.)

#### 1.2 Adversarial 3-Crate + Sibling Workspace Across `resolver = "1"`, `"2"`, and `"3"`

Setup: `core_lib` defines `pub struct Guard(pub u32)` and `pub fn critical(p: *const u32) -> u32`. Under `#[cfg(feature = "safe_mode")]`, `Guard` implements `Drop` (producing a 2-BB `Shim(DropGlue(..., Some(Guard)))`), `critical()` null-checks `p`, and `extra_safe_helper()` exists (`mir_keys=4`). Under `#[cfg(not(feature = "safe_mode"))]`, `Guard` has **no** `Drop` impl, and `critical()` dereferences `unsafe { *p }` unconditionally (`mir_keys=2`). `mid_lib` depends on `core_lib` (no features). `app` depends on `mid_lib` and `core_lib` (no features), **and adds `[dev-dependencies] core_lib = { path = "../core_lib", features = ["safe_mode"] }`**. Sibling workspace member `ws_sibling` depends on `core_lib` with `features = ["safe_mode"]`.

| Resolver | Command | `core_lib` `feature="safe_mode"`? | `core_lib` `mir_keys` | `core_lib` / `mid_lib` / `app` `Guard` `DropGlue` | `core_lib` `-C metadata` / `StableCrateId` | `app` `[Rlib]` `StableCrateId` | `mid_lib` `Svh` (seen by `app`) |
|---|---|:---:|---:|---|---|---|---|
| **`1`** | `cargo check -p app` | **YES** (dev-dep leaked!) | 4 | `real_drop:true` (2 BBs) | `9c50e7a98e8af49e` / `8472572519149626907` | `12859618789102526150` | `d1e4014714cd31780b68f7611dfa6a80` |
| **`2` & `3`** | **`cargo check -p app` (consumer build)** | **NO (unchecked `unsafe { *p }`)** | **2** | **None (trivial no-op)** | `98289ec32d52d374` / `4693141366910299095` | `16570533875524432539` | `a4470c8cc09d5c88c995d1e743556387` (r2) |
| **`2` & `3`** | `cargo check -p app --all-targets` | **YES (safe branch!)** | **4** | **`real_drop:true` (2 BBs)** | `9c50e7a98e8af49e` / `8472572519149626907` | `12859618789102526150` | `b35de9c96bf77eecc5884df95506c6c6` (r2) |
| **`2` & `3`** | `cargo test -p app --no-run` | **YES (safe branch!)** | **4** | **`real_drop:true` (2 BBs)** | `e96e6e51a15ab5f0` / `12157258643377050138` | `4076745849277096290` | `f9d91a81300423683a75610bbb3b4098` (r2) |
| **`2` & `3`** | `cargo check --workspace` | **YES (sibling unified!)** | **4** | **`real_drop:true` (2 BBs)** | `9c50e7a98e8af49e` / `8472572519149626907` | `12859618789102526150` | `b35de9c96bf77eecc5884df95506c6c6` (r2) |

**Verification soundness consequence (derived from execution):**
1. A verifier invoked via `cargo check --all-targets`, `cargo test --no-run`, or `cargo check --workspace` verifies the **`safe_mode` MIR + 2-BB `DropGlue`** in `core_lib`, `mid_lib`, and `app` — while any external consumer building `app` as a library (`cargo check -p app` / `cargo build`) executes the **unverified `unsafe { *p }` MIR with no `DropGlue`**.
2. Even when features match (`--all-targets` vs. `cargo test --no-run`), Cargo computes distinct `-C metadata`, `StableCrateId`, and `Svh` hashes between metadata-only check units and `.rlib`-emitting test/build units. Binding verification certificates to exact `(StableCrateId, Svh, --cfg set, crate_type)` — and verifying the exact consumer library unit graph (`cargo check -p <pkg> --lib` without `--all-targets` or workspace-wide sibling unification) — prevents silent certificate drift.

#### 1.3 Duplicate Semver Versions (`foo 1.0.0` + `foo 2.0.0`) & Workspace Scope-Evasion Edge Cases

Basis: execution (`support/probe_multicrate_unification.py`).

- **Duplicate semver versions:**
  - Listing two packages named `foo` inside `workspace.members` is rejected by Cargo (`error: two packages named foo in this workspace`).
  - Moving `foo1` (`foo 1.0.0`) and `foo2` (`foo 2.0.0`) out of `members` (e.g., path dependencies in `workspace.exclude` or registry crates) compiles cleanly (`rc=0`). Inside `app`, `tcx.crates(())` observes **two distinct `CrateNum`s both named `"foo"`**:
    - `cnum=20`: `crate_name="foo"`, `-C metadata=d196c88eeb56a35a`, `-C extra-filename=-52624c6362a35274`, `StableCrateId(14495548854515846988)`, `Svh=0072a08a1eba1e4893d14742ca86c15b`, `mir_keys=1` (`val`).
    - `cnum=21`: `crate_name="foo"`, `-C metadata=3c5b35119af5455d`, `-C extra-filename=-551b6602a50cffbf`, `StableCrateId(3452695764711548536)`, `Svh=4bfe1963f4c8acd511ee60f1da463f25`, `mir_keys=2` (`extra`, `val`).
  - Tooling that maps crate identities by bare `crate_name` collides on duplicate semver graphs; keying by `(crate_name, StableCrateId)` / `Svh` is required.
- **Workspace scope-evasion matrix** (workspace with `members = ["safe_member", "unsafe_member"]`, `default-members = ["safe_member"]`, `exclude = ["excluded_crate"]`; `safe_member` sets `autobins = false`, `autoexamples = false`, `autotests = false`, `autobenches = false` while containing `src/bin/hidden_bin.rs`, `examples/hidden_ex.rs`, `tests/hidden_test.rs`, `benches/hidden_bench.rs`; `unsafe_member` keeps default auto-discovery with `auto_bin`, `auto_ex`, `auto_test`):

| Discovery / build invocation | Targets observed / compiled | Silently missed in-tree targets |
|---|---|---|
| `cargo metadata --no-deps` | `safe_member` (`lib` only); `unsafe_member` (`lib`, `auto_bin`, `auto_ex`, `auto_test`) | `excluded_crate`; `safe_member`'s `hidden_{bin,ex,test,bench}.rs` |
| `cargo check` (bare) | `safe_member` (`[Rlib]`) only | `unsafe_member` (all targets), `excluded_crate`, all `safe_member` hidden files |
| `cargo check --workspace --lib` | `safe_member` (`[Rlib]`), `unsafe_member` (`[Rlib]`) | `unsafe_member`'s `auto_bin`, `auto_ex`, `auto_test`; `excluded_crate`; all `safe_member` hidden files |
| `cargo check --workspace` | `safe_member` (`[Rlib]`), `unsafe_member` (`[Rlib]`), `auto_bin` (`[Executable]`) | `unsafe_member`'s `auto_ex`, `auto_test`; `excluded_crate`; all `safe_member` hidden files |
| `cargo check --workspace --all-targets` | `safe_member` (`[Rlib]` + test `[Executable]`), `unsafe_member` (`[Rlib]` + test `[Executable]`), `auto_bin` (×2: bin + test), `auto_ex`, `auto_test` | **`excluded_crate`** (only seen by `--manifest-path excluded_crate/Cargo.toml`) and **`safe_member`'s `hidden_{bin,ex,test,bench}.rs`** |

---

### 2. `rustc` `FileLoader` Diagnostic `std::fs::read` Fallback Leak & Linux Landlock Closure

Basis: source (`rust-lang/rust@3ef0c22cd` `compiler/rustc_parse/src/lib.rs:111-215`) + execution (`support/verifying_fileloader_probe.rs`, `support/probe_fileloader_leak_and_landlock.py`, `strace -f -e trace=openat,read,statx`).

#### 2.1 Primary-Source Root Cause (`compiler/rustc_parse/src/lib.rs:118-164`)

In `rustc_parse::new_parser_from_file`, when `sm.load_file(path)` returns `Err(e)` from a custom `Config.file_loader`, the error closure directly invokes two `std::fs` calls that **completely bypass `FileLoader`**:

1. **Line 138 (`ErrorKind::NotFound`):** `if let Ok(entries) = std::fs::read_dir(parent)` enumerates the out-of-tree parent directory to suggest similar filenames (`help: you might have meant to open ...`).
2. **Lines 155–159 (unconditional on ALL `io::ErrorKind`s, including `PermissionDenied`):**
   ```rust
   if let Ok(contents) = std::fs::read(path)
       && let Err(utf8err) = std::str::from_utf8(&contents)
   {
       utf8_error(sm, &path.display().to_string(), sp, &mut err, utf8err, &contents);
   }
   ```
   `utf8_error` (`lines 168-215`) runs `String::from_utf8_lossy(contents)`, registers a `SourceFile` with those bytes, and renders the line containing the invalid UTF-8 offset directly to `stderr`.

#### 2.2 Empirical Reproduction & Linux Landlock Closure Matrix

Using a `rustc_private` driver installing `VerifyingFileLoader` (which denies lexically out-of-tree paths with `Err(PermissionDenied)` **making zero syscalls**, and canonicalizes in-tree paths to catch escaping symlinks), tested with and without Linux Landlock ABI v3 (`FS_RO` on workspace + sysroot + `OUT_DIR`; `FS_RW` with `LANDLOCK_ACCESS_FS_REFER | LANDLOCK_ACCESS_FS_TRUNCATE` on output dir):

| Adversarial input (target outside workspace) | Without Landlock (`VerifyingFileLoader` only) | With Linux Landlock (ABI v3+) |
|---|---|---|
| `include!("../secret_nonutf8.rs")` (`const S = "TOP_SECRET...";\xff`) | **`openat` = FD, `read()` reads secret, `stderr` PRINTS literal secret line** (`note: byte 255 is not valid utf-8`) | `openat` = **`-1 EACCES`**, `0` bytes read, **`0` stderr leak** |
| `include!("../secret_utf16.rs")` (UTF-16LE BOM + secret) | **`openat` = FD, `stderr` PRINTS NUL-interleaved UTF-16 secret text** | `openat` = **`-1 EACCES`**, `0` bytes read, **`0` stderr leak** |
| `include!("../secret_utf8.rs")` (valid UTF-8 secret) | **`openat` = FD, `read()` reads entire file into compiler RAM** (silent UTF-8/binary oracle; `stderr` omits snippet only because `from_utf8` succeeded) | `openat` = **`-1 EACCES`**, `0` bytes read, **`0` stderr leak** |
| `#[path = "../outside_nonutf8.rs"] mod outside;` | **`openat` = FD, `read()` reads secret, `stderr` PRINTS literal secret line** | `openat` = **`-1 EACCES`**, `0` bytes read, **`0` stderr leak** |
| `#[path = "../outside_utf8.rs"] mod outside;` | **`openat` = FD, `read()` reads entire file into compiler RAM** | `openat` = **`-1 EACCES`**, `0` bytes read, **`0` stderr leak** |
| `#[path = "link_out.rs"] mod link_out;` (symlink in `src/` -> out-of-tree non-UTF-8 file) | **`openat` = FD, `stderr` PRINTS literal secret line** | `openat` = **`-1 EACCES`**, `0` bytes read, **`0` stderr leak** |
| `@../secret.txt` (RSP argfile on CLI) | **Pre-`FileLoader` bypass: `openat` = FD, `stderr` PRINTS `TOP_SECRET...`** (`multiple input filenames provided`) | `openat` = **`-1 EACCES`**, `0` bytes read, **`0` stderr leak** (`IO error: ../secret.txt: Permission denied`) |
| Direct out-of-tree input `rustc ../secret_nonutf8.rs` | **`openat` = FD, `read()` reads secret, `stderr` PRINTS literal secret line** | `openat` = **`-1 EACCES`**, `0` bytes read, **`0` stderr leak** |
| `include_str!("../secret.txt")` / `include_bytes!("../secret.txt")` | Denied via `FileLoader::read_binary_file` (`0` `openat` on secret; emits `statx` probes on sibling paths for typo suggestions) | Denied (`0` leak) |

#### 2.3 Legitimate Workspace Edge Cases & Landlock `EXDEV` (`LANDLOCK_ACCESS_FS_REFER`) Requirement

Under `VerifyingFileLoader` + Linux Landlock ABI v3 (`FS_RW` including `LANDLOCK_ACCESS_FS_REFER | LANDLOCK_ACCESS_FS_TRUNCATE` and `TMPDIR` pointing to the RW output dir):

| Edge case | Result (`rc`) | Exact observed behavior |
|---|---:|---|
| **Landlock without `LANDLOCK_ACCESS_FS_REFER` (`1 << 13`)** | **1 (fails!)** | `rustc` writes metadata into a temp subdir (`out/rmetaXXXXXX/full.rmeta`) and calls `rename()` into parent `out/lib<crate>.rmeta`, failing with **`Invalid cross-device link (os error 18)` (`EXDEV`)** even when `out/` is RW-allowed. Adding `LANDLOCK_ACCESS_FS_REFER` fixes it cleanly. |
| **Workspace sibling path dependency (`path = "../sibling"`)** | **0** | Building `sibling` into `.rlib` and compiling `crate_a --extern sibling=...` exits `0`. Direct `#[path = "../../sibling/src/lib.rs"]` exits `0` when both `VerifyingFileLoader` and Landlock allow the **workspace root**, and cleanly fails (`rc=1`, `PermissionDenied`) when scoped to `crate_a` alone. |
| **Symlinks inside `src/`** | **0** (in-tree) / **1** (escaping) | Intra-workspace symlink `src/link_in.rs -> real_in.rs` compiles cleanly (`rc=0`). Escaping symlink `src/link_out.rs -> ../../secret_nonutf8.rs` is blocked (`rc=1`, `0` leak) by **both** canonicalizing `VerifyingFileLoader` and Landlock independently (`openat` = `-1 EACCES` even when `VerifyingFileLoader` is permissive). |
| **Duplicate `mod a; #[path = "a.rs"] mod b;`** | **0** | Compiles cleanly (`mir_keys=3`), **invoking `FileLoader::read_file("src/a.rs")` twice** (after `file_exists("src/a.rs")` and `file_exists("src/a/mod.rs")`). Any custom `FileLoader` must therefore treat repeated reads of the same canonical path idempotently (not as single-use reads). |
| **`include_bytes!(concat!(env!("OUT_DIR"), "/blob.bin"))`** | **0** (if allowlisted) / **1** (if omitted) | Routed through `FileLoader::read_binary_file`. Succeeds (`rc=0`) when `OUT_DIR` is explicitly added to both `VerifyingFileLoader`'s allowlist and Landlock `FS_RO`; fails cleanly (`rc=1`, `VerifyingFileLoader denied binary ...`) when `OUT_DIR` is omitted. |

## Boundaries

- **Known not to apply:**
  - Installing a custom `Config.file_loader` alone does **not** prevent `rustc 1.102` from opening, reading, or printing denied out-of-tree files to `stderr`; OS-level filesystem confinement (such as Linux Landlock or a read-only mount namespace) is strictly required.
  - Linux Landlock ABI v1 rulesets (omitting `LANDLOCK_ACCESS_FS_REFER`, introduced in ABI v2 / Linux 5.19) do **not** allow `rustc` to write `.rmeta`/`.rlib` outputs when `rustc` renames temporary files from `out/rmetaXXXXXX/` into `out/` (`EXDEV`).
  - `cargo check --workspace --all-targets` does **not** discover crates listed in `workspace.exclude` or files suppressed by `autobins = false` / `autoexamples = false` / `autotests = false` / `autobenches = false`.
  - Cargo `resolver = "2"` and `resolver = "3"` do **not** prevent `[dev-dependencies]` feature unification during `cargo check --all-targets` or `cargo test --no-run`, nor do they prevent sibling-member feature unification during `cargo check --workspace`.
- **Not examined:**
  - Non-Linux OS sandboxing equivalents (macOS Seatbelt / `sandbox-exec`, Windows AppContainer / Job Objects) for closing the `rustc_parse` `std::fs::read` fallback.
  - Cargo `resolver = "3"` MSRV-aware dependency version selection differences versus `resolver = "2"` (only feature-unification behavior on identical path graphs was compared; feature-unification semantics were identical between v2 and v3).
  - Target-specific `[target.'cfg(...)'.dev-dependencies]` unification across cross-compilation host/target splits (e.g., `build-dependencies` unifying features onto target dependencies under resolver v1 vs. v2/v3).

## Evidence

- **Upstream source inspected (2026-12-11):**
  - `rust-lang/rust@3ef0c22cdb86ac42dc6b8f0f1ec36857daa6f2a1`: `compiler/rustc_parse/src/lib.rs` (lines 111–215: `new_parser_from_file` calling `std::fs::read_dir(parent)` at line 138 and `std::fs::read(path)` at line 155, feeding `utf8_error` at lines 168–215).
  - `google/zerocopy@d633d6be90c9699564b24e856b1d51b4bcbe8f47` (`Cargo.toml` + `src/` + `zerocopy-derive/`).
- **Preserved standalone runnable support artifacts (zero compiled binaries or host-specific paths):**
  - `support/svh_mir_inspector.rs` — standalone `rustc_private` 1.102 `RUSTC_WRAPPER` recording `crate_name`, `crate_types`, `-C metadata`, `-C extra-filename`, `--cfg`, `StableCrateId`, dependency `Svh` (`tcx.crate_hash`), `mir_keys` count, and resolved `DropGlue` shims.
  - `support/probe_multicrate_unification.py` — reproduces the resolver v1/v2/v3 adversarial 3-crate + sibling workspace, optional verbatim `zerocopy` 3-crate workspace (`--zerocopy-dir`), duplicate semver `foo 1.0.0` + `foo 2.0.0`, and `workspace.exclude` / `default-members` / `autobins` scope-evasion checks.
  - `support/verifying_fileloader_probe.rs` — standalone `rustc_private` 1.102 driver implementing `VerifyingFileLoader` plus zero-dependency raw-syscall Linux Landlock ABI v3 confinement (`LANDLOCK_ACCESS_FS_REFER | LANDLOCK_ACCESS_FS_TRUNCATE`).
  - `support/probe_fileloader_leak_and_landlock.py` — reproduces the `std::fs::read` diagnostic content leak (`include!`, `#[path]`, escaping symlink, `@argfile`, direct input), verifies Landlock `EACCES` closure via `strace`, and verifies all 4 legitimate workspace edge cases.

## Revalidation

1. Revalidate Cargo multi-crate feature unification, duplicate semver `CrateNum` collision, and workspace scope evasion (optionally pass `--zerocopy-dir /path/to/zerocopy`):
   ```bash
   python3 -B reports/cargo-1102-multicrate-cfg-test-feature-unification-and-fileloader-diagnostic-leak/support/probe_multicrate_unification.py
   ```
   Expected: exits `0` with `[PASS]` on resolver v1/v2/v3 `Svh`/`StableCrateId`/`DropGlue` divergence assertions, duplicate semver dual-`CrateNum` assertion, and scope-evasion assertions.
2. Revalidate the `FileLoader` diagnostic `std::fs::read` fallback leak, Linux Landlock `EACCES` closure, and all 4 workspace edge cases (requires Linux kernel >= 6.2 with Landlock enabled and `strace` for syscall assertions):
   ```bash
   python3 -B reports/cargo-1102-multicrate-cfg-test-feature-unification-and-fileloader-diagnostic-leak/support/probe_fileloader_leak_and_landlock.py
   ```
   Expected: exits `0` with `[PASS]`, confirming `stderr_leak=True` without Landlock and `stderr_leak=False` + `EACCES` with Landlock across `include!`, `#[path]`, escaping symlink, and `@argfile`, and `rc=0` on all 4 legitimate edge cases.
