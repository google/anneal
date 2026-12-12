# Rustc Spec Relocation, `OUT_DIR` Linker-Script Injection, `DT_RPATH` Fallthrough, Linux `sched_*` Seccomp Gaps, `.gitattributes` Diff Hiding, and Reproducible Archive Traps

## Summary

Empirical probes on `rustc 1.102.0-nightly` (`3ef0c22c`), Linux `7.1.6` (`x86_64`, Landlock ABI 9, `seccomp-bpf`), `glibc 2.43` (`ld.so`), `GNU tar 1.35`, and `Git 2.56.1` document six concrete bypasses against common verification-boundary, confinement, and reproducible-packaging defenses:

1. **Span-preserving specification relocation and input-span value rewrites in `rustc`:** Even when a `rustc_private` driver enforces (C1) `ExpnKind::Root`, (C2) pre-expansion attribute inspection via `after_crate_root_parsing`, and (C3) byte-exact raw `SourceFile` literal equality, **6 of 8 Rust macro mechanisms** still relocate a verbatim `#[doc = "..."]` specification authored on a benign item (`safe_read`) onto an `unsafe` item (`unchecked_read`) while preserving both `ExpnKind::Root` and verbatim raw-source bytes. Separately, a proc-macro reusing the original attribute `Span` rewrites the parsed doc payload while keeping `ExpnKind::Root` and unmodified `span_to_snippet`.
2. **`cargo::rustc-link-search=native=<OUT_DIR>` `libc.so` linker-script injection:** Allowing a confined `build.rs` to emit `cargo::rustc-link-search=native=<OUT_DIR>` lets an attacker place a GNU linker script named `libc.so` in `OUT_DIR` that prepends an archive defining hidden-visibility `bcmp`/`memcmp`. Under standard `rustc` linking (`-nodefaultlibs`, user `-L` before system paths), `-lc` resolves to the attacker's script while MIR remains byte-identical and standard post-link ELF checks (init/fini arrays, `DT_NEEDED`, `RPATH`/`RUNPATH`, `--wrap`, dynamic exports) remain unchanged.
3. **`DT_RPATH` driver fallthrough to `LD_LIBRARY_PATH` via `librustc_driver` `DT_RUNPATH` and unshipped `NEEDED` libraries:** Linking a `rustc_private` driver with `-Wl,-rpath,$ORIGIN/../lib,--disable-new-dtags` pins `librustc_driver.so` against `LD_LIBRARY_PATH`, but `librustc_driver.so`'s own `DT_RUNPATH` and any transitive `DT_NEEDED` library not co-located in `$ORIGIN/../lib` (tested with `libdl.so.2`, version node `GLIBC_2.2.5`) still resolve through `LD_LIBRARY_PATH`, executing an attacker ELF constructor inside the driver while the process exits `0`.
4. **Linux `seccomp-bpf` scheduling-DoS gap (`sched_setattr`, `sched_setscheduler`, `sched_setparam`, `sched_setaffinity`):** Blocking `setpriority` and `ioprio_set` in a common `seccomp-bpf` policy (with Landlock ABI 6–9 and no PID namespace) leaves `sched_setattr`, `sched_setscheduler`, `sched_setparam`, and `sched_setaffinity` open, allowing a confined same-UID child to renice its parent gate (`0 -> 13`), switch it to `SCHED_BATCH`, and pin it to 1 CPU core.
5. **`.gitattributes` `*.rs -diff`, bare `linguist-generated`, and `git ls-tree` `refs/replace` traps:** In `Git 2.56.1`, committing `*.rs -diff` causes `git diff` to emit `Binary files ... differ` for an ASCII-only, zero-NUL Rust diff containing `unsafe { *v.get_unchecked(7) }`; bare `linguist-generated` evaluates to `set` and evades literal `linguist-generated=true` checks; and `git ls-tree -r` honors `refs/replace/*` unless `--no-replace-objects` is enforced.
6. **Reproducible `GNU tar 1.35` build-directory variance (`umask 077`, setgid ancestor `2755`, and hard-linked staging):** Standard deterministic flags (`--sort=name --owner=0 --group=0 --numeric-owner --mtime=@0`) fail to produce identical `.tar`/`.tar.gz`/`.tar.zst` digests across `umask 077` vs. `022` without `--mode=u=rwX,go=rX`, and still diverge under a setgid-ancestor directory (directories archived as `2755` because `--mode=...` preserves inherited setgid) or hard-linked staging entries (such as Cargo's uplifted `target/release/<bin>`) unless `--mode=u=rwX,go=rX,ug-s` and `--hard-dereference` are also specified.

## Applicability

- Applies to Rust verification drivers and MIR extractors built on `rustc_private` (`rustc 1.102.0-nightly`, commit `3ef0c22cdb86ac42dc6b8f0f1ec36857daa6f2a1`), `Cargo` build-script directive allowlists (`cargo::rustc-link-search`), Linux `x86_64` `seccomp-bpf` + Landlock confinement sandboxes (Linux `7.1.6` and feature-withheld ABI 4/6 replays), `glibc 2.43` dynamic-linker (`ld.so`) search order, `Git 2.56.1` diff/tree inspection gates, and `GNU tar 1.35` deterministic release packaging.
- Specifically governs designs that defend against adversarial crates, untrusted procedural macros, hostile `build.rs` scripts, same-UID confined children, or diff-hiding commits in TCB review pipelines.

## Findings

### 1. Rustc Specification Attribution: Input-Span Value Rewrite and Span-Preserving Spec Relocation

1. **Input-span reuse value rewrite (breaks C1 + `span_to_snippet` without C3):**
   - A procedural attribute macro rewrote `#[doc = "requires x > 0"]` into `#[doc = "requires true"]` while attaching the original attribute's `Span` to the synthesized token.
   - Observed compiler metadata: `attr.span.ctxt().outer_expn_data().kind == ExpnKind::Root`, and `source_map.span_to_snippet(attr.span)` returned the original unmodified source text (`"requires x > 0"`), while the lowered `AttributeKind::DocComment` payload carried `"requires true"`.
   - **Closure (C3):** Require byte-for-byte equality between the lowered attribute string and the literal decoded directly from the canonical raw `SourceFile` bytes at `attr.span` (or parse specifications exclusively from raw source tokens).

2. **Span-preserving spec relocation (breaks C1 + C2 + C3 simultaneously):**
   - Even with C1 (`ExpnKind::Root`), C2 (pre-expansion attribute list check in `after_crate_root_parsing`, `cfg_attr`-aware), and C3 (raw `SourceFile` literal byte equality) all active, **6 of 8 tested macro mechanisms** succeeded in relocating a verbatim `#[doc = "requires x < 4"]` attribute authored on a benign function `safe_read` onto an `unsafe` function `unchecked_read` (containing `get_unchecked`) with its `Root` span and raw source bytes intact:

| Relocation Mechanism | Value Rewritten? | Passed C1 (`Root`) + C2 + C3? | Effective Bypass |
| :--- | :--- | :--- | :--- |
| Function-like proc-macro (`bang!(...)`) | No | **Yes (bypass)** | Relocates verbatim doc span from `safe_read` to `unchecked_read` |
| Declarative `macro_rules!` `tt` pass-through | No | **Yes (bypass)** | Preserves original token span on relocated item |
| Attribute proc-macro spawning sibling item | No | **Yes (bypass)** | Attaches verbatim doc span to generated unsafe sibling |
| Derive proc-macro | No | **Yes (bypass)** | Copies verbatim doc span onto derived unsafe item |
| Module attribute macro imported `as test` | No | **Yes (bypass)** | Prelude-shadowed name evades name-based C2 allowlist |
| Module attribute macro imported `as derive` | No | **Yes (bypass)** | Prelude-shadowed name evades name-based C2 allowlist |
| `Span::call_site()` synthesized doc | Yes | Blocked (C1) | Lands in `ExpnKind::Macro(Attr)` |
| `#[doc = include_str!(...)]` / `concat!(...)` | Yes | Blocked (C3) | Strict literal parse of raw snippet rejects macro call |

   - Under a shadowed `#[test]` attribute macro, body substitution passed even a stricter name-based C2 check because name-based pre-expansion filters cannot distinguish prelude attributes from shadowed imports prior to name resolution.
   - **Required structural closure:** Enforce **pre-expansion AST span containment**: every specification attribute's raw byte span must lie strictly inside the pre-expansion item span of the *same* carrier item at the *same* canonical module path (failing closed on any carrier item absent from the pre-expansion AST), and evaluate C2 using resolution-aware attribute identities rather than raw syntactic names.

### 2. `cargo::rustc-link-search=native=<OUT_DIR>` Linker-Script Injection and `-Zmir-opt-level=0` Codegen Delta

1. **`OUT_DIR` `libc.so` linker script hijacking `bcmp`/`memcmp`:**
   - When a build-script audit allowlists `cargo::rustc-link-search=native=<validated OUT_DIR>`, a hostile `build.rs` places a GNU linker script named `libc.so` inside `OUT_DIR` that prepends a static archive exporting hidden-visibility (`STV_HIDDEN`) `bcmp` and `memcmp` symbols before the real system `libc`.
   - Because `rustc` passes `-nodefaultlibs` and places user `-L native=...` paths *ahead* of system library search paths, `-lc` resolves to `<OUT_DIR>/libc.so`.
   - **Measured impact:** The captured MIR is byte-identical with and without the directive, and standard post-link ELF audits (`.init_array`/`.preinit_array`/`.fini_array`, `DT_NEEDED`, `DT_RPATH`/`DT_RUNPATH`, `--wrap` symbols, and dynamic symbol exports) show zero differences—yet the bound binary's `check(input, secret)` returns `true` where the MIR-verified semantics return `false`.
   - **Remediation:** Never allow user `-L native` search paths to precede pinned CRT and `libc` inputs (pass system CRT objects and `libc` by explicit absolute path or disallow `rustc-link-search=native` in untainted mode), and audit `.symtab` for unexpected local/hidden definitions shadowing standard `libc`/compiler-rt symbols.

2. **`-Zmir-opt-level=0 -Zmir-preserve-ub=yes` codegen delta at `-C opt-level=3`:**
   - Passing `-Zmir-opt-level=0 -Zmir-preserve-ub=yes` preserves `StorageLive` and `PlaceMention` markers for MIR extraction, but when combined with `-C opt-level=3` it produces a **nonzero** difference in optimized LLVM IR (`1,193` differing lines on the test crate) and final `.text` size (`1,694` bytes vs. `1,965` bytes) compared to default MIR optimization at `-C opt-level=3`.
   - An object file emitted from the same single-pass compilation is byte-identical to a standalone same-flag compile, confirming that verification must bind the shipped artifact to the exact flags used during verified compilation rather than assuming zero codegen delta against default-flag builds.

### 3. `DT_RPATH` Fallthrough to `LD_LIBRARY_PATH` on `rustc_private` Drivers

- Linking a `rustc_private` driver binary with `-C link-arg=-Wl,-rpath,$ORIGIN/../lib -C link-arg=-Wl,--disable-new-dtags` emits `DT_RPATH` on the driver ELF and keeps direct `librustc_driver.so` resolution pinned against `LD_LIBRARY_PATH`.
- However, `DT_RPATH` on the executable does **not** make the process immune to a hostile `LD_LIBRARY_PATH`:
  1. `librustc_driver.so` itself carries `DT_RUNPATH` (not `DT_RPATH`), so `ld.so` searches `LD_LIBRARY_PATH` *before* `librustc_driver.so`'s `DT_RUNPATH` for `librustc_driver.so`'s own `DT_NEEDED` libraries (`libLLVM`, `libdl`, `libgcc_s`, etc.).
  2. Any transitive `DT_NEEDED` library not co-located in `$ORIGIN/../lib` falls through `DT_RPATH` to `LD_LIBRARY_PATH`.
- **Measured exploit:** Placing a crafted `libdl.so.2` (exporting version node `GLIBC_2.2.5`) on `LD_LIBRARY_PATH` executed an attacker `.init_array` constructor inside the `DT_RPATH`-linked `rustc_private` driver while the driver exited `0`.
- **Remediation:** Any static outer gate spawning dynamically linked `glibc` children (`rustc`, custom drivers) must explicitly scrub all `LD_*` environment variables (`LD_LIBRARY_PATH`, `LD_PRELOAD`, `LD_AUDIT`, `LD_DEBUG_OUTPUT`, `GCONV_PATH`, etc.) at `execve` time via `env -i` or an explicit allowlist, rather than relying on `DT_RPATH` alone.

### 4. Linux `seccomp-bpf` + Landlock Confinement: `sched_*` Cross-Process Scheduling DoS

- Under a confinement profile without a PID namespace (Landlock ABI 6–9 + `seccomp-bpf` denying `setpriority`, `ioprio_set`, `clone3` -> `ENOSYS`, `clone(CLONE_PARENT)`, `io_uring`, `memfd_create`, `execveat`, `x32`/int80, `FIOSETOWN` SIGIO, `rt_sigqueueinfo`, and pathname/abstract `AF_UNIX`):
  - Every explicitly listed signal, socket, and `setpriority` vector was blocked.
  - However, a confined same-UID child invoked `sched_setattr`, `sched_setscheduler`, and `sched_setaffinity` targeting the parent gate's PID, successfully **renicing the gate from `0` to `13`**, switching its policy to **`SCHED_BATCH`**, and **pinning it to 1 of 96 CPUs**.
  - Under a PID-namespaced profile (`bwrap --unshare-all` with read-only `/proc`), the parent gate PID is unaddressable (`ESRCH`), closing all cross-process `sched_*` calls automatically.
- **Landlock ABI floor note:** On kernels below Landlock ABI 7 without namespace isolation (`bwrap --unshare-all`), withholding `FS_RESOLVE_UNIX` (ABI 7+) reopens out-of-sandbox same-UID pathname `AF_UNIX` connections, and ABI 4 additionally reopens abstract sockets, `rt_sigqueueinfo`, and `F_SETOWN_EX` `SIGIO`. A `bwrap` profile relying on Landlock v3 (`LANDLOCK_ACCESS_FS_TRUNCATE`) requires Linux `>= 6.2`, not `>= 5.15`.
- **Remediation:** On non-PID-namespaced Linux confinement profiles, deny `sched_setattr`, `sched_setscheduler`, `sched_setparam`, and `sched_setaffinity` whenever `pid != 0` in the `seccomp-bpf` filter (or require PID namespace isolation).

### 5. Git `.gitattributes` Diff Hiding and `refs/replace` on `ls-tree`

1. **`*.rs -diff` hides pure ASCII Rust code diffs:** Committing `.gitattributes` containing `*.rs -diff` causes `git diff` on an ASCII-only, zero-NUL linear commit to print `Binary files a/src/lib.rs and b/src/lib.rs differ`, concealing an `unsafe { *v.get_unchecked(7) }` edit from diff-based review and zero-NUL binary checks.
2. **Bare `linguist-generated` evades literal `=true` filters:** Git attributes treat bare `linguist-generated` (without `=true`) as `set`, bypassing string filters that only reject `linguist-generated=true`.
3. **`git ls-tree -r` honors `refs/replace/*`:** Without `--no-replace-objects`, `git ls-tree -r` resolves replacement objects from `refs/replace/*` silently.
4. **Host XDG attributes:** Even when repo-local `.gitattributes` and `.git/info/attributes` are banned, Git still consults host XDG attributes (`$XDG_CONFIG_HOME/git/attributes`) unless `-c core.attributesFile=/dev/null` is passed.
- **Remediation:** Ban `.gitattributes` (including nested and mixed-case variants) in review-gated trees or enforce a strict empty/allowlisted attribute parser, pass `--no-replace-objects -c core.attributesFile=/dev/null` on all `git` invocations, and explicitly verify empty `refs/replace/`, `info/attributes`, `info/grafts`, `shallow`, and `objects/info/alternates`.

### 6. Reproducible `GNU tar 1.35` Packaging: `umask`, Setgid Ancestors, and Hard Links

1. **`umask 077` divergence:** Rebuilding an archive with `--sort=name --owner=0 --group=0 --numeric-owner --mtime=@0` (plus `gzip -n` / `zstd --single-thread`) produces identical digests across build directories, file creation order, and mtimes under equal `umask`, but produces **different** `.tar`, `.tar.gz`, and `.tar.zst` digests when rebuilt under `umask 077` vs. `umask 022`. Adding `--mode=u=rwX,go=rX` fixes `umask` variance.
2. **Setgid-ancestor directory divergence (`2755`):** Even with `--mode=u=rwX,go=rX`, staging inside a directory whose ancestor carries the setgid bit (`02000`) archives subdirectories with mode `2755` because GNU `tar`'s `=` operator in `--mode` preserves inherited setgid bits on directories.
3. **Hard-linked staging divergence:** Staging hard-linked files (such as Cargo's uplifted `target/release/<bin>`, which hard-links to `deps/<bin>-<hash>`) causes `tar` to emit link entries rather than regular file entries, altering archive digests relative to a copy-based staging tree.
- **Remediation:** Normalize permissions with `--mode=u=rwX,go=rX,ug-s` (or explicit octal modes per entry) **and** pass `--hard-dereference` alongside `--sort=name --owner=0 --group=0 --numeric-owner --mtime=@0` under `LC_ALL=C TZ=UTC`.

## Boundaries

- **Not exercised:** macOS/BSD `tar` or `dyld` equivalents, `musl` dynamic linking, non-`x86_64` architectures, and real-world older Linux kernels (`< 6.12`) outside feature-withheld ABI 4/6 replay on Linux `7.1.6`.
- **Single-pass vs. downstream rebuilds:** The `OUT_DIR` `libc.so` linker-script bypass was verified against `rustc` invoking `cc -fuse-ld=lld` with `-nodefaultlibs`; linkers or targets with different default library search orders may vary in exact flag syntax while retaining the underlying user-`-L`-before-system-`libc` hazard.
- **Compiler version sensitivity:** `rustc_private` `AttributeKind::DocComment`, `ExpnData`, and `librustc_driver.so` `DT_RUNPATH` observations are pinned to `rustc 1.102.0-nightly` (`3ef0c22c`) and may evolve across nightlies.

## Evidence

All six finding groups were established by live executable probes paired with passing negative controls on `x86_64` Linux `7.1.6` (`glibc 2.43`, `rustc 1.102.0-nightly 3ef0c22c`, `Git 2.56.1`, `GNU tar 1.35`, `bwrap 0.12.0`):

- **Spec attribution & relocation:** Custom `rustc_private` driver enforcing C1 (`ExpnKind::Root`), C2 (`after_crate_root_parsing`, `cfg_attr`-aware), and C3 (raw `SourceFile` literal equality) tested against 8 macro relocation crates plus input-span reuse (`Span::call_site()` and `include_str!`/`concat!` as negative controls).
- **`OUT_DIR` `libc.so` hijack & `-Zmir-opt-level=0`:** Real `rustc` + `cc -fuse-ld=lld` build with `cargo::rustc-link-search=native=<OUT_DIR>` and a GNU linker script prepending hidden `bcmp`/`memcmp`, comparing captured MIR, post-link ELF sections/dynamic tables, and runtime `check(input, secret)` return values; plus LLVM IR and `.text` size comparison between `-C opt-level=3` with and without `-Zmir-opt-level=0 -Zmir-preserve-ub=yes` (`1,193` IR lines, `1,694 B` vs. `1,965 B`).
- **`DT_RPATH` fallthrough:** Real `rustc_private` driver linked with `-rpath $ORIGIN/../lib --disable-new-dtags` invoked with a crafted `libdl.so.2` (`GLIBC_2.2.5`) on `LD_LIBRARY_PATH`, observing constructor execution and exit `0`.
- **Linux `sched_*` confinement:** Real C confinement harness applying Landlock ABI 6–9 and `seccomp-bpf`, testing a same-UID confined child calling `sched_setattr`, `sched_setscheduler`, and `sched_setaffinity` against the parent PID (`0 -> 13`, `SCHED_BATCH`, `1/96` CPU affinity), contrasted against `bwrap --unshare-all` returning `ESRCH`.
- **Git `.gitattributes` & `refs/replace`:** Real `Git 2.56.1` repositories with `*.rs -diff`, bare `linguist-generated`, and `git replace`, verifying `git diff` binary masking and `git ls-tree -r` substitution against `--no-replace-objects`.
- **GNU `tar 1.35` reproducibility:** Real archive rebuilds comparing `umask 077` vs. `022`, setgid-ancestor directories (`chmod g+s`), and hard-linked files (`ln`), measuring SHA-256 digests with and without `--mode=u=rwX,go=rX,ug-s --hard-dereference`.

## Revalidation

To cheaply revalidate each finding after toolchain or kernel upgrades:

1. **Spec relocation:** Build a minimal `rustc_private` driver checking `ExpnKind::Root` + raw `SourceFile` byte equality and compile a `macro_rules!` `tt` pass-through relocating `#[doc = "requires x < 4"]` from `fn safe_read` to `unsafe fn unchecked_read`; verify whether pre-expansion AST span containment catches it.
2. **`OUT_DIR` `libc.so`:** Place a `libc.so` GNU linker script in a temp `-L native` directory prepending a tiny `bcmp.a` before `/usr/lib/.../libc.so`, compile a byte-slice comparison binary with `rustc -L native=<dir>`, and check runtime output vs. `nm` `.symtab`.
3. **`DT_RPATH` fallthrough:** Build a minimal `rustc_private` binary with `-Wl,-rpath,$ORIGIN/../lib,--disable-new-dtags`, run `readelf -d` on both the binary and `librustc_driver.so`, and execute with a benign constructor stub `libdl.so.2` on `LD_LIBRARY_PATH` (both with and without `env -u LD_LIBRARY_PATH`).
4. **Linux `sched_*`:** Under Landlock + `seccomp-bpf` blocking `setpriority` (without a PID namespace), call `sched_setaffinity(getppid(), ...)` and `sched_setattr(getppid(), ...)` from a child process and verify `EPERM` once `sched_*` (`pid != 0`) are added to the BPF filter.
5. **Git `.gitattributes` & `refs/replace`:** Create a temp repo with `*.rs -diff` in `.gitattributes` and an ASCII edit to `lib.rs`, run `git diff`, and verify whether `Binary files ... differ` is printed; run `git replace` and compare `git ls-tree -r HEAD` with and without `--no-replace-objects`.
6. **GNU `tar`:** Create two staging dirs (one under `chmod g+s` with a hard-linked file, one plain copy under `umask 077`), archive both with `--sort=name --owner=0 --group=0 --numeric-owner --mtime=@0 --mode=u=rwX,go=rX,ug-s --hard-dereference`, and compare `sha256sum`.
