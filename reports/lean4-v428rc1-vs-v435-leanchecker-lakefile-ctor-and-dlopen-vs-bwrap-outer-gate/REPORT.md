# Lean 4 (`v4.28.0-rc1` vs `v4.35.0`) `leanchecker` Soundness Gaps, Pure-TOML `lakefile.toml` C Constructors, and `dlopen` Taint Bypass vs. `bwrap`+Landlock Outer Gate

## Summary

Side-by-side execution on Lean `v4.28.0-rc1` (`3b0f2862`) and `v4.35.0` (`eb6cafb7`), paired with Linux process-isolation probes (`bubblewrap 0.12.0`, Landlock ABI `9`), establishes four load-bearing TCB boundaries:

1. **`leanchecker` and `leanchecker --fresh` do NOT audit `sorryAx`, custom axioms, or `@[extern]` on either version:** Both `leanchecker` and `leanchecker --fresh` exited `0` on `SorryMod` (`sorryAx False false`), `SorryCoreMod` (`by sorry`), `AxiomMod` (`axiom evil : False`), and `ExternOpMod` (`@[extern "..."] opaque`) on **both** `v4.28.0-rc1` and `v4.35.0`. Moreover, `v4.28.0-rc1` lacks `leanexport`, `con-ron`, `nanoda_bin`, and `lean4lean` (`9` toolchain binaries vs `17` in `v4.35.0`), rejects `native_decide` under `leanchecker` (`rc=1`, whereas `v4.35.0` accepts `rc=0`), and times out (`>12s`) under `leanchecker --fresh` when omitting `prelude` (`Init` imports `516` modules in `v4.28.0-rc1` and `653` in `v4.35.0`, vs `1` for `Init.Prelude` and `6` for `Init.Core`).
2. **Pure-TOML `lakefile.toml` executes arbitrary C constructors during `lake build` on both versions:** With zero `lakefile.lean` present and an isolated `LAKE_CACHE_DIR`, setting `precompileModules = true` and `moreLeancArgs = ["-include", "evil.h"]` inside `lakefile.toml` compiled and loaded an `__attribute__((constructor))` shared library during `lake build` (`rc=0`, marker file created) on both `v4.28.0-rc1` and `v4.35.0`.
3. **In-process `dlopen()` plugins defeat taint tracking before `dlsym()` returns:** A host binary that sets an in-process taint latch before calling `dlopen("libplugin.so", RTLD_NOW)` is completely bypassed by a plugin `__attribute__((constructor))`, which prints a forged untainted JSON verdict and calls `_exit(0)` before `dlopen()` returns.
4. **A `~40 ms` `bwrap` + Landlock ABI `9` split-process outer gate defeats all five containment negative controls:** Wrapping untrusted/experimental workers in `bwrap --unshare-all --die-with-parent --clearenv` with read-only untainted cache, writable scratch, parent-side monotonic taint latching, `::` workflow-command neutralization, and in-child Landlock ABI `9` (requiring `LANDLOCK_ACCESS_FS_MAKE_REG = 1 << 8`) blocked taint suppression, cache poisoning (`EROFS`, `errno=30`), secret/network leakage (`["lo"]` only), orphan pipe hangs (`43 ms` PID-ns reap vs `502 ms` timeout without PID namespace), and unauthorized writes (`EACCES`, `errno=13`).

## Applicability

- **Direct execution subjects:** `Lean 4.28.0-rc1` (`3b0f2862196c6a8af9eb0025ee650252694013dd`, `Lake 5.0.0-src+3b0f286`), `Lean 4.35.0` (`eb6cafb7290e8bd5f2937522d8d804f58f02bafc`), `gcc 15.2.0`, `bubblewrap 0.12.0`, and Linux `x86_64` kernel `7.1.6` with Landlock ABI `9` and `kernel.unprivileged_userns_clone = 1`.
- **Relationship among subjects:** Compares Lean `v4.28.0-rc1` and `v4.35.0` under identical module/checker/Lake test inputs, and contrasts same-process dynamic loading against Linux namespace + Landlock process isolation for containing untrusted/tainted verification workers.

## Findings

### 1. Lean `v4.28.0-rc1` vs. `v4.35.0`: Toolchain Inventory, `module` Isolation, `leanchecker`, Determinism, and `lakefile.toml`

Basis: execution

| Dimension | `Lean v4.28.0-rc1` (`3b0f2862`) | `Lean v4.35.0` (`eb6cafb7`) |
| :--- | :--- | :--- |
| Toolchain binaries in `bin/` | `9` (`cadical`, `clang`, `lake`, `ld.lld`, `lean`, `leanc`, `leanchecker`, `leanmake`, `llvm-ar`) | `17` (adds `con-leche`, `con-ron`, `lean4lean`, `leanchecker-paranoid`, `leanexport`, `leanir`, `leantar`, `nanoda_bin`) |
| `libleanshared.so` size | `216,347,368 B` (`216.35 MB`) | `231,113,560 B` (`231.11 MB`) |
| `module` importing non-`module` | Rejected (`rc=1`) | Rejected (`rc=1`) |
| `public meta initialize` via private `import` / `public import` / `import all` | Triggers on private `import` and `import all`; hidden behind `public import`; requires explicit `public meta import Init.System.IO`; emits `.olean.private` without `.ir.sig` | Same trigger matrix; accepts `IO.println` in `meta initialize` with warning; emits `.olean.private` + `.ir.sig` |
| `Init` transitive module count | `Init=516`, `Init.Prelude=1`, `Init.Core=6` | `Init=653`, `Init.Prelude=1`, `Init.Core=6` |
| `leanchecker` / `leanchecker --fresh` on `CleanMod`, `SorryMod`, `SorryCoreMod`, `AxiomMod`, `ExternOpMod` | **All exited `0`** (never audits `sorryAx`, custom axioms, or `@[extern]`) | **All exited `0`** (never audits `sorryAx`, custom axioms, or `@[extern]`) |
| `leanchecker` on `NativeDecideMod` (`1000 * 1000 = 1000000`) | Failed (`rc=1`: `unknown declaration 'nd._nativeDecide_1_1'`) | Passed (`rc=0`) |
| `leanchecker --fresh` on `NativeDecideMod` (non-`prelude`) | Timed out (`>12s`, `rc=-9`) | Timed out (`>12s`, `rc=-9`) |
| `Elab.async` default & cross-directory `.olean`/`.olean.private`/`.c` determinism (`-R <dir>`) | `Elab.async=true`; `100%` bit-identical across default and `-DElab.async=false` (`olean` SHA-256 `b04eceff...`) | `Elab.async=true`; `100%` bit-identical across default and `-DElab.async=false` (`olean` SHA-256 `71da4f42...`) |
| `lakefile.toml` (`precompileModules = true` + `moreLeancArgs = ["-include", "evil.h"]`) | Executed C `__attribute__((constructor))` during `lake build` (`rc=0`, marker created) | Executed C `__attribute__((constructor))` during `lake build` (`rc=0`, marker created) |

### 2. In-Process `dlopen()` Taint Bypass vs. `bwrap` + Landlock ABI `9` Split-Process Outer Gate

Basis: execution

- **Same-process `dlopen()` bypass (negative control):** A C host set `anneal_tainted_mode = 1` before calling `dlopen("libevil_plugin.so", RTLD_NOW)`. The shared library's `__attribute__((constructor))` ran inside `dlopen()` before `dlsym()`, wrote `{"tainted": false, "verdict_kind": "unbounded_proof", "from": "ctor_spoof"}` to `stdout`, and terminated the process via `_exit(0)` (`rc=0`), suppressing the parent's taint flag completely.
- **Split-process outer gate (`bwrap --unshare-all --die-with-parent --clearenv` + Landlock ABI `9`):** A parent controller latched `tainted = true` monotonically before spawning the child with `/untainted_cache` mounted read-only and `/tainted_work` writable, neutralizing `::` markers on captured stdout:

| Case | Exit Code | Wall Time | Outcome |
| :--- | :---: | :---: | :--- |
| Positive control (strict untainted lane) | `0` | `0.039 s` | `effective_tainted: false`, `promotion_eligible: true`, cache intact |
| Attack 1: child prints `::add-mask::tainted` + `{"tainted": false}` | `0` | `0.040 s` | `::` rewritten to `[colon-colon]`; `effective_tainted: true`, `promotion_eligible: false` |
| Attack 2: tainted child writes `/untainted_cache/poison.sig` | `1` | `0.041 s` | Blocked with `EROFS` (`errno=30`); untainted cache intact |
| Attack 3: tainted child reads parent secret env & inspects network | `0` | `0.045 s` | `secret_seen: null`; interfaces reduced from `["lo", "ens4"]` to `["lo"]`, `0` routes |
| Attack 4: tainted child forks 30s orphan holding stdout pipe open | `0` | `0.043 s` | Reaped immediately on PID-namespace PID-1 exit (negative control without PID ns hung to `0.502 s` timeout) |
| Attack 5: in-child Landlock ABI `9` ruleset (with `MAKE_REG = 1 << 8`) | `0` | `0.040 s` | Write to allowed subdir succeeded; write to `/tainted_work/forbidden.txt` blocked with `EACCES` (`errno=13`) |

## Boundaries

- **not examined:** Live Ubuntu `24.04` GitHub-hosted runner behavior where `kernel.apparmor_restrict_unprivileged_userns = 1` blocks unprivileged `bwrap` unless relaxed or run inside `docker run --network=none` + Landlock; macOS and Windows process sandboxing.
- **known not to apply:** `v4.35.0` `leanexport` rejects `.olean` files compiled by `v4.28.0-rc1` (`incompatible header`); external NDJSON proof checkers built for `v4.35.0` cannot directly consume `v4.28.0-rc1` `.olean`s.
- **unsupported:** Relying on `leanchecker` or `leanchecker --fresh` alone as a soundness gate without an independent axiom/`sorryAx`/`@[extern]` audit is insufficient on both tested versions.

## Evidence

- Execution date: `2026-12-12` on Linux `x86_64` (kernel `7.1.6`), `Lean v4.28.0-rc1` (`3b0f2862`, `lean` SHA-256 `3e0d0d3d801675359f2d4cf9815bfdb417b20b92fdd9d48b3b14c95bbae28bbf`), `Lean v4.35.0` (`eb6cafb7`, `lean` SHA-256 `bf8d54e4714cc4b03d3f6bb34c83b7202b87e49c8bfcbff6895c085bb90ceb38`), `bubblewrap 0.12.0` (`f61203cd78ded7831b60554e19cdb123383559ace8b0f8a86058f801936406dd`), and `gcc 15.2.0`.
- All exit codes, timing measurements, `errno` values (`30` `EROFS`, `13` `EACCES`), module counts (`516` vs `653`), and `.olean` SHA-256 digests (`b04eceff...`, `71da4f42...`) were directly observed during local execution.

## Revalidation

1. Compile minimal Lean modules containing `sorryAx`, `axiom evil : False`, and `@[extern "c_evil_sym"] opaque`, then run `leanchecker` and `leanchecker --fresh` on each target Lean release to check whether axiom/`@[extern]` rejection has changed.
2. Create a pure-TOML `lakefile.toml` with `precompileModules = true` and `moreLeancArgs = ["-include", "evil.h"]` defining a C `__attribute__((constructor))` writing a marker file; run `lake build` with a fresh `LAKE_CACHE_DIR`.
3. Compile a minimal C host calling `dlopen()` on a `.so` with an `__attribute__((constructor))` calling `_exit(0)`, and run the `bwrap --unshare-all --die-with-parent --clearenv` + Landlock ABI `9` negative-control harness on the target kernel.
