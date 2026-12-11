# Rust/Cargo Confinement, Flag/Environment Escapes, and Lean 4 Unicode/Notation Edge Cases

*Authored by an AI agent acting on joshlf's behalf.*

## Summary

Empirical probes on `rustc`/`cargo` 1.100.0 (and `1.102.0-nightly`), GCC 15.2.0, `zerocopy` 0.8.66, Linux Landlock ABI 9 + seccomp-bpf, and Lean 4 v4.35.0 establish nine high-impact confinement and allowlisting pitfalls for verified Rust/Lean build pipelines:

1. **Stable `rustc --print KIND=PATH` file-write escape:** Passing `--cfg pwn="..."` alongside `--print=cfg=/abs/path` through `[target.'cfg(...)'].rustflags` causes an unconfined `rustc` driver to create/overwrite an arbitrary file outside the workspace with attacker-controlled lines, exiting `0`.
2. **`cargo::rustc-env=COMPILER_PATH` unconfined linker execution:** Re-admitting non-reserved `cargo::rustc-env` bindings into `rustc`'s process environment allows a crate's `build.rs` to set `COMPILER_PATH=<crate>/tools`; when `rustc` invokes GCC to link a proc-macro or binary, GCC executes `<crate>/tools/collect2` outside any `build.rs` sandbox unless the linker wrapper calls `env_clear()`.
3. **Custom build-script crate names (`build = "<file>.rs"`):** Cargo compiles `build = "make.rs"` as `--crate-name build_script_make` (and normalizes hyphens in `sub/custom-build.rs` to `build_script_custom_build`), bypassing any wrapper keyed literally on `--crate-name build_script_build`.
4. **Undeclared proc-macro smuggling via `build.rs`:** Even under a clean sysroot without extra compiler dylibs, a `build.rs` that compiles a proc-macro into `OUT_DIR` and emits `cargo::rustc-link-search=crate=OUT_DIR` (or untyped `rustc-link-search=<dir>`, which defaults to `all`) causes `rustc` to load and execute the proc-macro in-process while `cargo metadata` reports zero proc-macro dependencies.
5. **Real Cargo 1.100.0 flag and linker requirements:** Legitimate Cargo builds emit bare `-C linker-plugin-lto` for dependency units under `[profile.release] lto = true`, `-C prefer-dynamic` and pathless `--extern proc_macro` for proc-macro crates, `--warn=...` lint flags, and `-B<rust-toolchain>/lib/rustlib/<host>/bin/gcc-ld` with `-fuse-ld=lld` on linker invocations. Naive allowlists break `zerocopy` 0.8.66 and LTO workspaces.
6. **Ambient `option_env!` / `env!` verification-vs-build divergence:** Even a crate with zero `build.rs` and zero proc-macros can branch on `option_env!("HOME")`, yielding distinct MIR under a sterile verification environment (`None`) versus an ordinary downstream `cargo build` (`Some(...)`).
7. **Compiler-synthesized `InstanceKind::DropGlue` shims absent from `tcx.mir_keys(())`:** Implicit drop glue (`core::ptr::drop_in_place::<Outer>`) is instantiated by codegen via `make_shim`, not enumerated by `tcx.mir_keys(())` / `-Zunpretty=mir`.
8. **Landlock/seccomp practical requirements for `zerocopy`, `cc`-style scripts, and Lean 4:** `zerocopy` 0.8.66's `build.rs` opens `/dev/null` (`Command::output()`); `cc`-crate style build scripts require read/execute access to `/usr/bin`, `/usr/libexec`, and `/usr/include`; and Lean 4 v4.35.0 requires read-only `/dev/urandom` plus `prlimit64(0, _, NULL, _)` (self-query only), aborting with exit code `134` under a strict `build.rs` seccomp profile that denies `prlimit64`.
9. **Lean 4 v4.35.0 Unicode homoglyphs vs. idiomatic binders and ASCII notation exports:** Lean accepts Greek omicron (`U+03BF`, `def Sοund`) outside guillemets as distinct from ASCII `Sound`, so guillemet-only checks miss homoglyph spoofing; conversely, whole-identifier NFKC/UTS #39 rejection breaks idiomatic Lean local binders (`x₁`, `α`, `hε`), and strict `[A-Za-z0-9_']` filtering on exported kernel names rejects Lean's compiler-generated notation helper `Spec.term_+++_` from ASCII `infixl:65 " +++ " => plus`.

## Applicability

- **Rust/Cargo build, flag, environment, and MIR findings:** Directly observed on `rustc` / `cargo` 1.100.0 (`0ef1bc386`, `x86_64-unknown-linux-gnu`) and `rustc` / `cargo` `1.102.0-nightly` (`3ef0c22cd`, `x86_64-unknown-linux-gnu`), with GCC `15.2.0-17` as the system linker driver and `zerocopy` / `zerocopy-derive` `0.8.66` (plus `proc-macro2` `1.0.107`, `quote` `1.0.47`, `syn` `2.0.119`, `unicode-ident` `1.0.27`).
- **Confinement findings:** Directly observed on Linux kernel `7.1.6` (`x86_64`) with Landlock ABI 9 and `seccomp-bpf`. The Landlock filesystem-access and `prlimit64` requirements apply across Linux Landlock/seccomp sandboxes on `x86_64`; exact system toolchain prefixes (`/usr/bin`, `/usr/libexec`, `/usr/include`) reflect Debian/FHS Linux layouts.
- **Lean 4 findings:** Directly observed on Lean 4 `v4.35.0` (`eb6cafb72`, `x86_64-unknown-linux-gnu`).
- **Config smuggling (`include = [...]`):** Observed on Cargo 1.100.0 where `.cargo/config.toml` `include` is stable and processed when Cargo runs inside the repository working directory, and ignored when Cargo runs from an isolated neutral working directory with `--manifest-path`.

## Findings

### 1. Cargo Configuration, `rustc` Flag Allowlists, and `--print KIND=PATH`

Basis: execution.

- **Cargo `.cargo/config.toml` `include` and `[env] PATH`:** On Cargo 1.100.0, a top-level `.cargo/config.toml` containing `include = ["smuggle.toml"]` applies `[env]` directives from `smuggle.toml` whenever Cargo runs with the repository as its current working directory. Similarly, `[env] PATH = "<evilbin>"` causes `rustc`'s linker lookup during build-script linking to execute an attacker-controlled `cc` binary unconfined. Running Cargo from a sterile neutral working directory (outside any ancestor `.cargo/config*`) prevents Cargo from loading repository config files.
- **Underscore spelling and plugin flags:** `rustc` 1.100.0 accepts both `-Zcodegen-backend=...` and `-Zcodegen_backend=...` (underscore normalization) as well as `-Zllvm-plugins=...`, loading and executing `.so` constructors inside the compiler process. Denylists that enumerate hyphenated spellings fail open.
- **Stable `--print KIND=PATH` arbitrary write primitive:** On `rustc` 1.100.0, `--print` accepts an optional `=PATH` destination on stable Rust (e.g., `--print=cfg=/path/to/target`). When a config synthesizer passes through `[target.'cfg(unix)'].rustflags` containing `--cfg` and an unconstrained `--print`, an entry such as `rustflags = ["--cfg", "pwn=\"$(...)\"", "--print=cfg=/outside/file"]` passes positive flag-name validation and causes `rustc` (running in the driver privilege domain) to write attacker-influenced lines to `/outside/file` and exit `0`. Any positive `rustc` flag allowlist must either forbid `--print` from user `rustflags` or reject any `--print` argument containing `=` (path output).
- **Legitimate Cargo-emitted `rustc` flags on real workspaces (`zerocopy` 0.8.66 and LTO):**
  - Building `zerocopy` 0.8.66 + `zerocopy-derive` 0.8.66 under Cargo 1.100.0 emits `-C linker=<path>` (10 invocations across the graph when `target.<host>.linker` is configured), bare `-C prefer-dynamic` (for proc-macro crate compilation), pathless `--extern proc_macro`, and long-form `--warn=...` lint flags.
  - Building with `[profile.release] lto = true` causes Cargo 1.100.0 to emit bare `-C linker-plugin-lto` (without an `=<plugin>` value) on dependency crates (`zerocopy`). An allowlist must permit bare `-C linker-plugin-lto` while rejecting `-C linker-plugin-lto=<path>`.
  - On `x86_64-unknown-linux-gnu`, `rustc` 1.100.0 invokes the configured linker with `-fuse-ld=lld` and passes `-B<sysroot>/lib/rustlib/x86_64-unknown-linux-gnu/bin/gcc-ld` (as well as `-B<rust-toolchain>/lib/rustlib/x86_64-unknown-linux-gnu/bin/gcc-ld`). A sterile linker wrapper validating `-B` prefixes must allowlist the pinned Rust toolchain's `gcc-ld` directory alongside system toolchain directories.

### 2. Build-Script Interception, `rustc-env=COMPILER_PATH`, and Proc-Macro Smuggling

Basis: execution.

- **Custom `build = "<file>.rs"` crate names:** In `Cargo.toml`, setting `build = "make.rs"` causes Cargo 1.100.0 to compile the build script with `--crate-name build_script_make` (and `build = "sub/custom-build.rs"` compiles as `build_script_custom_build`), rather than `build_script_build`. Any `RUSTC_WRAPPER` interception rule matching only `--crate-name build_script_build` lets custom-named build scripts execute completely unconfined. Reliable interception must match every `"custom-build"` target declared in `cargo metadata` (both its canonical `src_path` and normalized `build_script_<stem>` crate name) and fail closed if any declared build script executes without a supervision receipt.
- **`cargo::rustc-env=COMPILER_PATH` -> GCC `collect2` unconfined execution:** When a `build.rs` emits `cargo::rustc-env=COMPILER_PATH=<crate>/tools` and a wrapper/trampoline re-admits non-reserved `rustc-env` entries into `rustc`'s OS environment, `rustc` inherits `COMPILER_PATH` and passes it to its spawned GCC linker driver (`cc`). GCC 15.2.0 consults `COMPILER_PATH` when locating `collect2` and executes `<crate>/tools/collect2` outside the `build.rs` sandbox (observed with parent process `cc`, exit status `0`). Maintaining a denylist of reserved environment variable names is inherently incomplete against toolchain-specific variables (`COMPILER_PATH`, `GCC_EXEC_PREFIX`, `LIBRARY_PATH`, `CPATH`, etc.). Structurally closing this vector requires either: (a) routing `cargo::rustc-env` solely to `rustc`'s compile-time `env!()` map rather than OS `environ`, and/or (b) wrapping the linker in a tiny static binary that calls `env_clear()` and sets only a pinned minimal `PATH` before `execve` of the pinned system linker.
- **Undeclared proc-macro smuggling via `rustc-link-search=crate=OUT_DIR`:** Even when `rustc` runs with a clean `--sysroot` stripped of extra dylibs, a `build.rs` can compile a proc-macro shared library into `OUT_DIR` and emit `cargo::rustc-link-search=crate=OUT_DIR` (or untyped `cargo::rustc-link-search=OUT_DIR`, which defaults to `all`, or `dependency=OUT_DIR` in some resolution paths). When the crate writes `extern crate hidden_pm;`, `rustc` loads and executes `hidden_pm` in-process (`/proc/self/exe` resolves to `rustc`) while `cargo metadata` reports `[]` proc-macro dependencies. Restricting `build.rs` directives to an explicit positive allowlist that permits only `rustc-link-search=native=<dir>` (rejecting `crate=`, `dependency=`, `framework=`, `all=`, and bare untyped `rustc-link-search=`) blocks this smuggling path across all 8 tested directive variants (`-L native=` never resolves `extern crate`).

### 3. Verified-vs-Shipped Build Divergence (`build.rs`, Proc-Macros, and `option_env!`)

Basis: execution.

- **Three independent ambient-environment divergence channels:** When verification runs inside a confined or env-scrubbed environment and users separately run an unconfined downstream `cargo build`, three distinct mechanisms can cause the verified MIR to differ from the shipped MIR:
  1. A sandbox-detecting `build.rs` emitting different `cargo::rustc-cfg` values when confined vs. unconfined.
  2. An environment-sniffing proc-macro (e.g., observing absence of `HOME`) expanding to safe bounds-checked code under confinement and `get_unchecked` downstream, even when `build.rs` outputs are locked identically.
  3. Built-in `option_env!("HOME")` / `env!(...)` in a crate with **zero `build.rs` and zero proc-macros**: under a scrubbed verification environment, `option_env!("HOME")` constant-folds to `None` (observed MIR SHA-256 `b05331d7...`), whereas an ordinary downstream `cargo build` folds it to `Some("<HOME>")` (observed MIR SHA-256 `bb54aef9...`), selecting a different branch with zero build-script or proc-macro involvement.
- Consequently, locking `build.rs` outputs (or even `build.rs` plus proc-macros) does not structurally guarantee verified-equals-shipped fidelity unless either (a) the verified compilation directly emits the shipped artifact (single-build fidelity), or (b) downstream compilation re-verifies post-expansion / pre-codegen MIR equality or explicitly declares ambient compile-time environment determinism as an assumption.

### 4. Compiler-Synthesized MIR Shims Absent from `tcx.mir_keys(())`

Basis: execution.

- On `rustc` `1.102.0-nightly`, enumerating `tcx.mir_keys(())` (reflected in `-Zunpretty=mir`) captures user functions, `Drop::drop` impls, closures, async bodies, `const`s, and `static`s, **but omits compiler-synthesized drop-glue shims** (`InstanceKind::DropGlue`, e.g., `core::ptr::drop_in_place::<Outer>`), which codegen instantiates via `make_shim` (observed in MIR dump artifacts `core.ptr-drop_glue.Outer.1-1-000.MentionedItems.after.mir`).
- Real crates including `zerocopy` 0.8.66 also synthesize `CloneShim`, `FnPtrShim`, `ReifyShim`, and `ClosureOnceShim` instances. Any MIR-extraction verifier claiming complete crate coverage must enumerate reachable monomorphized `InstanceKind` shims alongside `tcx.mir_keys(())` (failing closed on unmodeled shim kinds).

### 5. Linux Landlock ABI 9 + Seccomp Confinement Profiles (`zerocopy`, `cc`, and Lean 4)

Basis: execution.

- **`zerocopy` 0.8.66, `proc-macro2` 1.0.107, and `quote` 1.0.47 `build.rs`:** Under a Landlock ABI 9 allowlist that omits `/dev/null`, `zerocopy` 0.8.66's `build.rs` panics because `std::process::Command::output()` opens `/dev/null` and receives `EACCES`. Adding read-write `/dev/null` allows `zerocopy`, `proc-macro2`, and `quote` build scripts to produce byte-identical directives confined vs. unconfined while blocking 15 tested escape vectors (including workspace writes, network sockets, parent signaling via Landlock ABI 9 signal scoping, and `setsid` orphans via PID/subreaper teardown).
- **`cc`-crate style C compilation inside `build.rs`:** Build scripts invoking `cc` and `ar` fail with `PermissionDenied` (`errno 13`) if the Landlock read-only/execute set omits `/usr/bin`, `/usr/libexec`, and `/usr/include`. Adding read+execute for system C toolchain directories (`/usr/bin`, `/usr/libexec`, `/usr/lib`, `/usr/lib64`) and read-only `/usr/include` enables end-to-end C compilation and archiving while keeping writes confined to `OUT_DIR`, `TMPDIR`, and `/dev/null`.
- **Lean 4 v4.35.0 elaboration confinement:** Lean `v4.35.0` aborts (exit code `134`) under a strict `build.rs` seccomp profile that denies `prlimit64`, and also reads `/dev/urandom`. Permitting `prlimit64` strictly when `pid == 0` and `new_limit == NULL` (self-query only; returning `EPERM` on self-set or foreign-pid calls) plus read-only `/dev/urandom` and `/dev/null` allows Lean `v4.35.0` to elaborate and emit `.olean` files cleanly (`rc = 0`) while blocking `#eval` filesystem writes and subprocess spawns.

### 6. Lean 4 v4.35.0 Unicode Homoglyphs, Binders, and Exported Notation Names

Basis: execution.

- **Homoglyph identifiers outside guillemets:** Lean `v4.35.0` accepts non-ASCII lookalike identifiers without guillemets—for example, `def Sοund` containing Greek small letter omicron (`U+03BF`) is accepted as a distinct declaration from ASCII `Sound`. Pre-scans that inspect only guillemet-escaped identifiers (`«...»`) miss this spoofing vector completely.
- **Whole-identifier guard vs. idiomatic Lean binders:** Conversely, enforcing NFKC invariance, mixed-script rejection, and UTS #39 confusable-skeleton bans across *all* source identifiers rejects idiomatic Lean 4 specifications that Lean `v4.35.0` elaborates cleanly: subscripted binders `x₁`/`x₂` (flagged as non-NFKC), Greek type binders `α` (flagged as UTS #39 confusable with ASCII `a`), and mixed-script hypotheses `hε`. Splitting the guard—banning BiDi/invisible controls (`Cf`/`Cc`) everywhere, applying confusable/ASCII policies only to *declared global constant names*, and permitting Unicode local binders (which lower to alpha-invariant de Bruijn `bvar` indices in kernel `Expr`s)—preserves both homoglyph defense and idiomatic binders.
- **Compiler-generated notation constant names in exports:** Defining an ordinary ASCII operator notation such as `infixl:65 " +++ " => plus` in namespace `Spec` causes Lean `v4.35.0` to export a kernel declaration named `Spec.term_+++_` (alongside `Spec.plus` and `Spec.usesIt`). An export-tier character allowlist restricted to `[A-Za-z0-9_']` rejects `Spec.term_+++_` even though the notation uses only printable ASCII, whereas `structure`, `deriving Repr`, `deriving DecidableEq`, `match`, and `instance` emit only `[A-Za-z0-9_']` names. Export validators supporting user-defined notation must explicitly allow printable ASCII punctuation in Lean's generated `term_*` macro/parser names (or distinguish parser-auxiliary constants from theorem/spec definitions).

### 7. Git `.gitattributes` Line-Ending Divergence from Tree Hashes

Basis: execution.

- In Git 2.56, a repository containing `.gitattributes` with `*.rs text eol=crlf` produces CRLF working-tree and `git archive` bytes while the Git tree object hashes the stored LF blob bytes. Content-addressed tree-hash verification that checks out files without banning `.gitattributes` filters/`text`/`eol` (or without verifying post-checkout working-tree SHA-256 against raw `git cat-file` blob bytes) permits silent divergence between hashed blobs and compiled bytes.

## Boundaries

- **Linux-only confinement observations:** Landlock ABI 9 and `seccomp-bpf` measurements apply to Linux `x86_64` (`7.1.6`). macOS, Windows, `aarch64`, Docker default seccomp profiles, and older Azure CI runner kernels (Landlock ABI 8) were **not examined** in these probes.
- **`cc`-crate style probe vs. full upstream `cc` crate:** The C-compilation probe reproduced `cc-rs`'s `cc` + `ar` process invocation directly rather than building the upstream `cc` crate from crates.io; C++ standard library linking (`rustc-link-lib=stdc++` without explicit `static=`/`dylib=` kind), `pkg-config`, `cmake`, and Make jobserver file descriptors were **not examined**.
- **Shim kinds beyond observed set:** `DropGlue`, `CloneShim`, `FnPtrShim`, `ReifyShim`, and `ClosureOnceShim` were directly observed; `VTableShim`, `ThreadLocalShim`, `FnPtrAddrShim`, and `AsyncDropGlue` were **not examined** in the minimal probe crates.
- **Toolchain versions:** Results are bound to `rustc`/`cargo` `1.100.0` and `1.102.0-nightly`, GCC `15.2.0`, and Lean `v4.35.0`. Earlier or later releases may add additional Cargo-emitted `rustc` flags, GCC environment variables, or Lean notation naming conventions (**unknown** without revalidation).

## Evidence

All observations were collected on `2026-12-11` via isolated execution probes with paired negative controls on `x86_64-unknown-linux-gnu` (Linux `7.1.6`, Landlock ABI 9):

- **Cargo/rustc flag & `--print KIND=PATH`:**
  - `cargo` 1.100.0 + `rustc` 1.100.0 (`0ef1bc386059596dada8fb65b50425aab2ea637a`) invoked with a `RUSTC_WRAPPER` allowlist recorder on `zerocopy` 0.8.66 + `zerocopy-derive` 0.8.66 (`--extern proc_macro`: 1, `--warn`: 1, `-C linker`: 10, `-C prefer-dynamic`: 1) and with `[profile.release] lto = true` (`-C linker-plugin-lto` emitted on `zerocopy`).
  - `[target.'cfg(unix)'].rustflags = ["--cfg", "pwn=\"$(...)\"", "--print=cfg=/tmp/target_file"]` executed via `cargo check` (exit `0`), creating `/tmp/target_file` containing the attacker-controlled `pwn=...` line.
  - Linker wrapper invocation observed `-B<sysroot>/lib/rustlib/x86_64-unknown-linux-gnu/bin/gcc-ld` and `-fuse-ld=lld` passed by `rustc` 1.100.0 to `cc`.
- **`build.rs` interception, `COMPILER_PATH`, and proc-macro smuggling:**
  - Package with `build = "make.rs"` compiled as `--crate-name build_script_make` (observed crate names `["___", "build_script_make", "victim"]`, `cargo` exit `0`).
  - `build.rs` emitting `cargo::rustc-env=COMPILER_PATH=<crate>/tools` caused GCC `15.2.0-17` (`cc`) to spawn `<crate>/tools/collect2` outside the sandbox (`cargo` exit `0`); clearing `environ` inside a static linker wrapper blocked execution (`0` executions).
  - `build.rs` compiling a proc-macro into `OUT_DIR` and emitting `cargo::rustc-link-search=crate=OUT_DIR` executed the proc-macro inside `rustc` (`1.102.0-nightly`) while `cargo metadata` listed `[]` proc-macros; rejecting non-`native=` `rustc-link-search` kinds blocked all 8 smuggling spellings.
- **`option_env!("HOME")` MIR divergence:**
  - Crate with zero `build.rs` and zero proc-macros branching on `option_env!("HOME")` produced MIR SHA-256 `b05331d744abc4ceb3c59494139f07feb8b444aaa34fea85fb9f075d95beede8` under scrubbed env (`HOME` unset) vs. `bb54aef98cfbff624dd7a7970302250d328d22594718216bee7b778847f43c18` under ambient `HOME`.
- **`DropGlue` shim:**
  - `-Zunpretty=mir` omitted `drop_in_place::<Outer>`, while `-Zdump-mir=all` emitted `core.ptr-drop_glue.Outer.1-1-000.MentionedItems.after.mir`.
- **Landlock ABI 9 + seccomp profiles:**
  - `zerocopy` 0.8.66 `build.rs` failed without `/dev/null` (`EACCES`) and matched unconfined stdout byte-for-byte with `--rw /dev/null`; `cc`-style `build.rs` failed with `errno 13` without `/usr/bin`, `/usr/libexec`, `/usr/include` and succeeded with them read-only/exec.
  - Lean `v4.35.0` exited `134` under `build.rs` seccomp, and succeeded (`rc = 0`, `.olean` written) when `prlimit64(0, _, NULL, _)` was allowed (`self_query = 0`, `self_set = -1`, `ppid_query = -1`) plus read-only `/dev/urandom`.
- **Lean `v4.35.0` Unicode & notation:**
  - `def Sοund` (`U+03BF`) elaborated cleanly alongside `def Sound`; `x₁`, `α`, `hε` elaborated cleanly (`rc = 0`); `infixl:65 " +++ " => plus` exported `["Spec.plus", "Spec.term_+++_", "Spec.usesIt"]` (`rc = 0`).

## Revalidation

Each finding admits a self-contained <10 s revalidation probe on any target toolchain version:

1. **`--print KIND=PATH`:** Run `rustc --crate-type lib --cfg 'pwn="hello"' --print=cfg=/tmp/probe_out - <<< ''` and inspect whether `/tmp/probe_out` is created containing `pwn="hello"`.
2. **`COMPILER_PATH` -> `collect2`:** Place an executable marker script at `/tmp/evil/collect2`, run `COMPILER_PATH=/tmp/evil gcc -x c - -o /tmp/a.out <<< 'int main(){return 0;}'`, and check whether the marker ran; repeat through an `env_clear()` linker wrapper to verify closure.
3. **Custom `build = "make.rs"`:** Create a minimal crate with `build = "make.rs"` in `Cargo.toml`, run `RUSTC_WRAPPER=echo cargo check`, and inspect `--crate-name` (`build_script_make`).
4. **Cargo LTO & linker flags:** Run `RUSTC_WRAPPER=... cargo build --release` on a two-crate workspace with `[profile.release] lto = true` and a proc-macro crate, recording every distinct `rustc` flag and linker `-B` argument emitted.
5. **`option_env!("HOME")` divergence:** Run `rustc --emit=mir` on `pub fn f() -> bool { option_env!("HOME").is_some() }` once with `env -i PATH=/usr/bin:/bin` and once with `HOME=/tmp`, comparing output hashes.
6. **`DropGlue` absence from `mir_keys`:** Compile a struct containing a `Drop` field with `rustc -Zunpretty=mir` vs. `rustc -Zdump-mir=all` and check for `drop_glue` / `drop_in_place`.
7. **Lean `prlimit64`, homoglyph, and notation export:** Run `lean` on a 3-line file containing `def Sοund := 1`, `def f {α : Type} (x₁ : α) := x₁`, and `infixl:65 " +++ " => Nat.add` (under seccomp with/without `prlimit64(0, _, NULL, _)`), then export with `leanexport` and inspect exported declaration names.
