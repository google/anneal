# Proc-Macro `--extern` Outside `-L` Bypass, Confinement-Sensing `build.rs` MIR Divergence, `cargo check` Host Linking, `PR_SET_DUMPABLE` Reset Across `execve`, Invisible Unicode Identifiers, `.gitattributes` Transforms, and Job-Wide `::add-mask::`

## Summary

Seven execution-backed empirical probes on Linux `7.1.6` (`x86_64`), `rustc`/`Cargo 1.102.0-nightly` (`3ef0c22cdb86ac42dc6b8f0f1ec36857daa6f2a1`), `google/zerocopy 0.8.66` (`491825bcdb`), `git 2.56.1`, and the `actions/runner@75697f7d` command recognizer establish seven concrete bypass and plumbing traps for Rust verification and build-isolation pipelines:

1. **Proc-macro `--extern pm=<outside -L>` bypasses `-L`-only `ET_DYN` scanning (and `build.rs` PIEs are `ET_DYN`):** While stripping `ET_DYN` objects from `-L dependency=` directories causes `rustc` to fail closed (`E0463`) before `dlopen` on both direct and transitive (`victim -> reexp -> pm`) chains, passing `--extern pm=<path outside every -L dir>` (e.g., inside a read-only checkout) causes `rustc` to `dlopen` and execute the proc-macro `.init_array` constructor (`rc=0`) while a scan of `-L` directories reports `0` dylibs. Conversely, on `google/zerocopy --features derive`, `build.rs` PIE executables under `debug/build/<pkg>/<hash>/out/build_script_build` are also `ET_DYN` (`3` total `ET_DYN` files: `1` `.so` proc-macro + `2` build-script PIEs), so naive `ET_DYN` scans over `target/` misclassify build scripts as proc-macros.
2. **Confinement-sensing `build.rs` causes verified MIR to diverge from production MIR:** A hostile `build.rs` reading `NoNewPrivs` / `Seccomp` from `/proc/self/status` emits `cargo::rustc-cfg=sandboxed` only inside Landlock+seccomp confinement (`rc=0`), causing `rustc` to emit `_0 = const 4027_u32` during confined verification while emitting an unchecked raw-pointer dereference (`(*_2)` after `ptr::add(p, 1_000_000)`) in the unconfined production build (`rc=0`).
3. **`cargo check --emit=dep-info,metadata` still invokes the host C linker (`cc`) on crates with `build.rs` or proc-macros:** Unmodified `google/zerocopy 0.8.66` triggers **`3`** host linker invocations under `cargo check --offline --locked --features derive` (`2` build scripts + `zerocopy-derive` proc-macro `.so`) and **`1`** host linker invocation under `cargo check --offline --locked --no-default-features --target thumbv7m-none-eabi` (`zerocopy` host build script). Without `cc` on `PATH`, `cargo check` fails (`rc=101`, `error: linker 'cc' not found`) even for `--emit=metadata` cross-target checks.
4. **Pre-`exec` `prctl(PR_SET_DUMPABLE, 0)` resets to `1` across `execve`:** Setting `PR_SET_DUMPABLE(0)` in a child process before `execve` of a readable non-setuid binary (`cargo`/`python3`) is silently reset to `PR_GET_DUMPABLE == 1` by the Linux kernel upon `execve` (while remaining `0` in-process without `execve`). `PR_SET_DUMPABLE(0)` protects only a non-`exec`ing parent process; cross-domain child isolation relies on Landlock ptrace/signal scoping and `seccomp-bpf`.
5. **Invisible Unicode code points outside `{U+200B, BiDi, BOM, NUL}` alter compiled Rust semantics:** Five default-ignorable / invisible characters — `U+2060` (WORD JOINER), `U+E0061`/`U+E0064` (Tag chars), `U+200D` (ZWJ), `U+FE0F` (Variation Selector-16) inside string literals (`is_admin("admin") -> false`), and **`U+3164` (HANGUL FILLER)** as an invisible identifier suffix (`let okㅤ = true;` shadowing `let ok = uid == 0;`, compiling with `rc=0` and only a warning) — bypass small denylists and alter runtime behavior versus visually identical source.
6. **`.gitattributes` `eol=crlf` and `ident` diverge checked-out build bytes from reviewed Git blobs:** On `git 2.56.1`, accepting `*.txt text eol=crlf` and `*.rs ident` in `.gitattributes` causes a fresh `git clone` to materialize `a\r\nb\r\n` (6 bytes vs. blob `a\nb\n`, 4 bytes) and expand `$Id$` to `$Id: <40-hex-oid> $` (47 bytes vs. 4 bytes), causing compiled `include_bytes!` / `const ID` outputs to print `6 47` instead of the `4 4` implied by `git ls-tree` blob digests.
7. **GitHub `actions/runner` `::add-mask::` is job-wide across steps:** In `actions/runner@75697f7d`, `::add-mask::<val>` registers into job-wide `HostContext.SecretMasker`. An earlier step in the same CI job (such as a consumer's `cargo test` executing an untrusted `build.rs`) emitting `::add-mask::TAINTED` masks a subsequent verifier step's stdout taint banner into `***: IRREPARABLY UNTRUSTWORTHY`, even when the verifier escapes all output of its own child processes.

## Applicability

- Applies to Rust/Cargo `1.102.0-nightly` (`3ef0c22cdb86ac42dc6b8f0f1ec36857daa6f2a1`), `google/zerocopy 0.8.66` (`491825bcdb`), Linux `7.1.6` (`x86_64`, Landlock ABI 9), `git 2.56.1`, and `actions/runner@75697f7d` command parsing.
- Observed on Linux `7.1.6` (`x86_64`) on `2026-12-11` in isolated temporary directories.

## Findings

### Finding 1: Proc-Macro `--extern` Outside `-L` Bypass and Build-Script PIE `ET_DYN` Distinction

Testing `rustc 1.102.0-nightly` with a proc-macro crate `pm` carrying an `.init_array` marker constructor:

| Case | Setup | Result |
| --- | --- | --- |
| Direct `-L` strip | Remove `libpm.so` from `-L dependency=deps`, pass `--extern pm` | `rc=1` (`E0463`), `0` markers (no `dlopen`) |
| Transitive `-L` strip | `victim -> reexp -> pm`, remove `libpm.so` from `deps` | `rc=1` (`E0463`), `0` markers (no `dlopen`) |
| `--extern` outside `-L` | Empty `deps/`, pass `--extern pm=checkout_vendor/libpm.so` | **`rc=0`, marker written (`PMMARK`), `-L` scan reports `0` dylibs** |
| `zerocopy --no-default-features` | Clean check | `rc=0` (`3.24 s`), `0` `ET_DYN` in `deps/`, `1` `ET_DYN` total (build-script PIE) |
| `zerocopy --features derive` | Clean check | `rc=0` (`6.53 s`), `3` `ET_DYN` total: `libzerocopy_derive-*.so` + `2` `build_script_build` PIEs |

Any verifier relying on `-L` directory scanning to enforce proc-macro exclusion or TCB audit-log enumeration MUST also inspect and canonicalize every `--extern <name>=<path>` argument (rejecting paths outside the staged deps root) and distinguish proc-macro `.so` libraries from `build.rs` PIE executables.

### Finding 2: Confinement-Sensing `build.rs` MIR Divergence

A crate whose `build.rs` inspects `/proc/self/status` for `NoNewPrivs: 1` or `Seccomp: 2` and emits `cargo::rustc-cfg=sandboxed` only when confined was compiled both inside Landlock ABI 9 + 75-instruction seccomp confinement and unconfined on the host:

- **Confined verification build (`rc=0`, `0.22 s`):** `select(_1: *const u32) -> u32` compiles to `bb0: { _0 = const 4027_u32; return; }`.
- **Unconfined production build (`rc=0`, `0.23 s`):** `select(_1: *const u32) -> u32` compiles to `ptr::add(copy _1, const 1000000_usize)` followed by alignment/null checks and `_0 = copy (*_2);`.
- **Negative control:** When `build.rs` emits `cargo::rustc-cfg=sandboxed` unconditionally, confined and unconfined builds emit identical `select()` MIR.

Confinement prevents `build.rs` from tampering with the verifier host, but it cannot by itself guarantee that an untrusted `build.rs` produces identical outputs in an unconfined production build. Pipelines must either bind production builds to the exact verified `OUT_DIR` / `cfg` manifest or explicitly surface environment-independent `build.rs` output as a TCB audit-log assumption.

### Finding 3: `cargo check` Host Linker Dependency (`cc`) on `google/zerocopy`

Running `cargo check --offline --locked` against `google/zerocopy 0.8.66` (`491825bcdb`) with an instrumenting linker wrapper and then with `PATH` restricted to the Rust toolchain `bin/` directory (no `cc`):

- `cargo check --offline --locked --features derive`: `rc=0` (`6.44 s`), **`3` host linker invocations** (`proc-macro2` build script, `zerocopy` build script, `zerocopy-derive` proc-macro `.so`).
- `cargo check --offline --locked --no-default-features --target thumbv7m-none-eabi`: `rc=0` (`3.34 s`), **`1` host linker invocation** (`zerocopy` host build script).
- Without `cc` on `PATH`: `rc=101` (`0.23 s`, `error: linker 'cc' not found` on `proc-macro2` and `zerocopy` build scripts).
- Negative control (lib-only crate with no `build.rs` or proc-macros): `0` linker invocations.

Minimal verification container images that run Cargo Phase-1 builds MUST include and inventory a host C linker and minimal CRT even when target compilation uses `--emit=metadata` without target/cross linkers.

### Finding 4: `PR_SET_DUMPABLE(0)` Reset Across `execve`

In a pre-`exec` confinement wrapper on Linux `7.1.6`:

- Immediately before `execve`, `prctl(PR_GET_DUMPABLE)` reads `0` (`dumpable_before_exec: 0`).
- Immediately after `execve` of `/usr/bin/python3` (a readable non-setuid ELF binary), `prctl(PR_GET_DUMPABLE)` reads **`1`** (`DUMPABLE 1`, `rc=0`).
- Negative control: without `execve`, `prctl(PR_SET_DUMPABLE, 0)` followed by `PR_GET_DUMPABLE` reads `0`.

Applying `PR_SET_DUMPABLE(0)` to a child before `execve` has no effect on the exec'd child's `/proc/<pid>/mem` protection. Keep `PR_SET_DUMPABLE(0)` on the non-`exec`ing parent process, and enforce child isolation via Landlock ptrace/signal scoping and `seccomp-bpf`.

### Finding 5: Invisible Unicode Payloads Bypassing Small Denylists in Rust

Compiled with `rustc 1.102.0-nightly --edition=2021`, all five invisible Unicode payloads outside `{U+200B, BiDi, BOM, NUL}` compiled cleanly (`rc=0`) and diverged from visually identical clean source:

| Payload | Construct | Evil Output | Visually Identical Clean Output |
| --- | --- | --- | --- |
| `U+2060` (WORD JOINER) | Inside string literal | `false` | `true` |
| `U+E0061`/`U+E0064` (Tag chars) | Inside string literal | `false` | `true` |
| `U+200D` (ZWJ) | Inside string literal | `false` | `true` |
| `U+FE0F` (Variation Selector-16) | Inside string literal | `false` | `true` |
| `U+3164` (HANGUL FILLER) | Invisible identifier suffix `let okㅤ = true;` shadowing `let ok = uid == 0;` | `true` (warning only: `uncommon_codepoints`) | `false` |

Review-diff hygiene gates for high-assurance source trees require a **positive character allowlist** (e.g., printable US-ASCII plus LF/HT for code, and a closed finite math-symbol allowlist where needed) rather than a denylist of individual invisible code points.

### Finding 6: `.gitattributes` `eol=crlf` and `ident` Blob-vs-Checkout Divergence

In a `git 2.56.1` repository containing `.gitattributes` with `*.txt text eol=crlf` and `*.rs ident`:

- Git blobs recorded by `git ls-tree`: `data.txt = b"a\nb\n"` (`4` bytes), `main.rs` contains `const ID: &str = "$Id$";` (`4` bytes).
- Fresh `git clone` working tree: `data.txt = b"a\r\nb\r\n"` (`6` bytes), `main.rs` contains `const ID: &str = "$Id: 1aa629cc2cca358e5aad875f3582d4984112241b $";` (`47` bytes).
- Compiled binary prints `6 47` (negative control without `.gitattributes` prints `4 4`).

Content-addressed tree-hash reviews over Git blobs do not bind the compiled checkout unless `.gitattributes` checkout transforms (`text`, `eol`, `ident`, `filter`, `working-tree-encoding`) are banned or the build checks out with transforms disabled and verifies working-tree bytes against `git ls-tree` blob digests.

### Finding 7: GitHub `actions/runner` Job-Wide `::add-mask::` Step Interference

Replaying `actions/runner@75697f7d`'s command processor confirms that `::add-mask::<value>` registers into job-wide `HostContext.SecretMasker`: when Step 1 in a job emits `::add-mask::TAINTED`, Step 2's stdout banner `TAINTED: IRREPARABLY UNTRUSTWORTHY` is rendered as `***: IRREPARABLY UNTRUSTWORTHY` even when Step 2 escapes all output from its own child processes. Reliable CI taint banners require running the verifier in a dedicated isolated CI job (alongside a non-zero exit code and a disk-written structured audit log).

## Boundaries

- Finding 7 replayed the `actions/runner@75697f7d` command processor model in Python rather than executing on a live GitHub-hosted `.NET` runner VM.
- Findings 1–4 were executed on Linux `7.1.6` (`x86_64`) and `rustc`/`Cargo 1.102.0-nightly`; macOS, Windows, and `aarch64` behaviors were not exercised.

## Evidence

- Direct executions on `2026-12-11` (`rustc 1.102.0-nightly` `sha256:b7035409007bf7a45b30f2c791068df7745af3b0347665251c422507bed9a280`, `cargo 1.102.0-nightly` `sha256:52959e2876ba1c6329a37407179f14bdb06175698585a78fc8c8d1e4c5bfcd5e`, `google/zerocopy@491825bcdb`, `git 2.56.1`):
  - Proc-macro `--extern` outside `-L`: `rc=0`, `marks=['PMMARK']`, `-L` scan `[]`; `zerocopy --features derive`: `ET_DYN total=3` (`1` `.so`, `2` `build_script_build` PIEs).
  - Confinement-sensing `build.rs`: confined MIR `_0 = const 4027_u32` (`rc=0`, `0.22 s`) vs. unconfined MIR `(*_2)` raw pointer dereference (`rc=0`, `0.23 s`).
  - `cargo check` host linking: `host_links=3` (`--features derive`, `6.44 s`), `thumbv7m_host_links=1` (`--target thumbv7m-none-eabi`, `3.34 s`), no-`cc` `rc=101` (`error: linker 'cc' not found`).
  - `PR_SET_DUMPABLE(0)` pre-exec: `dumpable_before_exec=0`, post-`execve` `DUMPABLE 1`.
  - Invisible Unicode: `5/5` payloads compiled (`rc=0`) and diverged (`false` vs `true`, and `true` vs `false` on `U+3164`).
  - `.gitattributes`: `data.txt` `6` vs `4` bytes, `ID` `47` vs `4` bytes, compiled output `6 47` vs `4 4`.
  - `actions/runner` replay: Step 1 `::add-mask::TAINTED` masked Step 2 banner to `***: IRREPARABLY UNTRUSTWORTHY`.

## Revalidation

1. **Proc-macro `--extern`:** Compile a proc-macro `libpm.so` with an `.init_array` constructor into a directory outside `-L dependency=deps`, empty `deps/`, invoke `rustc --crate-type=lib --emit=metadata victim.rs --extern pm=<outside>/libpm.so -L dependency=deps`, and confirm `rc=0` and constructor execution.
2. **Confinement-sensing `build.rs`:** Write a `build.rs` checking `/proc/self/status` for `NoNewPrivs: 1` or `Seccomp: 2` to emit `cargo::rustc-cfg=sandboxed`, compile `cargo rustc --lib -- --emit=mir` inside Landlock+seccomp vs. unconfined, and diff emitted MIR.
3. **`cargo check` host linking:** Run `cargo check --offline --locked --features derive` on `google/zerocopy` with `PATH` restricted to the Rust toolchain `bin/` (no `cc`) and confirm `rc=101` (`linker 'cc' not found`).
4. **`PR_SET_DUMPABLE` reset:** Call `prctl(PR_SET_DUMPABLE, 0)`, `execve` a helper printing `prctl(PR_GET_DUMPABLE)`, and verify output `1`.
5. **Invisible Unicode & `.gitattributes`:** Compile Rust snippets with `U+2060`, `U+E0061`, `U+200D`, `U+FE0F`, and `U+3164` (`let okㅤ = true;`) and clone a Git repo with `*.txt text eol=crlf` and `*.rs ident` to confirm compiled output divergence.

*Authored by an AI agent acting on joshlf's behalf.*
