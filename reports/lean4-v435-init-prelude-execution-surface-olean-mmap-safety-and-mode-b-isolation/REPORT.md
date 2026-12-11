# Lean 4 (`v4.35.0`) `prelude`/`Init` Execution Surface, `.olean` Raw-Heap `mmap` Safety, Startup Closure Hashing, and Mode B Spec Isolation

## Summary

Four empirical boundaries govern how a Lean 4 (`v4.35.0`) verification driver must isolate user-supplied specification elaboration, treat untrusted `.olean` artifacts, budget startup closure hashing, and size sysroot dependencies for real `zerocopy`/`anneal` specifications:

1. **Removing `Std`, `Lean`, and `Lake` `.olean`s from a bubblewrap mount blocks `elab` and `run_cmd` but leaves full host-side IO and process execution open under `import Init.Prelude`:** With `Std`, `Lean`, and `Lake` physically absent inside `bwrap --unshare-all`, `lean --trust=0` on `import Init.Prelude` still executes arbitrary filesystem writes and shell subprocesses via `#eval`, `#eval!`, `IO.FS.writeFile`, `IO.Process.output`, cross-module `initialize` (triggered by downstream `#eval`), `@[implemented_by]`, and `@[csimp]`. Under zero-import `prelude`, `#eval` cannot run without `Repr`/`ToString`/`IO`, but `@[extern "system"]` and `@[implemented_by]` still elaborate cleanly (`rc=0`) and emit direct C `system(...)` calls under `lean -c`. Lexical pre-filters are structurally bypassable (guillemet/Unicode identifiers, macro-emitted axioms, `autoImplicit` typo vacuity, `Nat` saturating subtraction, `local instance` typeclass shadowing), whereas structural per-module `bwrap` isolation + immediate `0444`/read-only freeze + `lean --setup <setup.json>` (`imports` and `importArts`) + canonical `pp.all true` rendering closes both filesystem tampering (`EROFS`) and ambient `LEAN_PATH` hijacking (`[execution]`).
2. **`.olean` deserialization maps raw C++ heap objects directly into virtual memory with zero structural validation on the fast path, turning corrupted `.olean` bytes into `SIGSEGV` crashes:** In `src/library/module.cpp` and `src/runtime/compact.cpp`, `olean_header` (`88` bytes on 64-bit platforms) checks magic, version (`2`/`3`), GMP flag, and `githash` (but **ignores `lean_version[33]`** and records no architecture, pointer-width, or endianness field). On the fast path (`mmap` succeeds at `header.base_addr` via `MAP_PRIVATE | MAP_FIXED_NOREPLACE`), `region_reader::read()` skips all structural walks and returns the raw root pointer verbatim: mutating `base_addr`, root/interior pointers, `m_rc` (to `1`), `v3` `data_size` (unchecked offset addition), or truncating after the 88-byte header triggers **`SIGSEGV` (`-11`)** across `lean --trust=0`, `leanchecker`, and `leanexport`, while invalid fast-path object tags (`254` `LeanExternal`, `245` `LeanClosure`) are silently accepted (`rc=0`). Untrusted `.olean` files must never be opened outside an OS sandbox (`[source]` + `[execution]`).
3. **A compiled zero-dependency pure-Rust multi-threaded SHA-256 hasher quantifies the exact startup cost saved by excluding the Lean sysroot in Mode A:** On Linux `x86_64`, hashing a Mode A minimal runtime closure (`rustc 1.100.0`, `cargo`, shared libs, target `rlib`s, `con-ron`, `nanoda_bin`; `70` files, `554.57 MiB`) takes **`1.17 s` cold-ish (`POSIX_FADV_DONTNEED`) / `0.93 s` warm** at 8 threads (`313` files / `1,261.70 MiB` -> `1.25 s` cold-ish / `1.02 s` warm with `rustc-dev` nightly). Hashing Lean `v4.35.0` `Init`-only adds **`3,936` files (`766.86 MiB`, `1.73 s` cold-ish / `1.37 s` warm at 8T)**, while the full Lean `Init`+`Std`+`Lean` sysroot spans **`14,292` files (`2,383.43 MiB`, `23.77 s` 1T / `4.44 s` 8T cold-ish; `2.30 s` 8T warm)** (`15,287` files / `2,554.69 MiB` / `5.49 s` 8T cold-ish including `Lake` and bundled checkers) (`[execution]`).
4. **Across real `google/zerocopy` and `joshlf/anneal` verification suites, `100%` of production specs and theories require only `prelude` + `Trusted`/`Init` (zero `Std`/`Lean`/`Mathlib` imports), while `78.9%` of production `zerocopy/proofs/` specs are hand-authored Mode B Lean definitions:** In `google/zerocopy@d633d6be90c9`, `4 / 19` (`21.1%`) production proof directories use `anneal-spec-lower`-generated Rust-side contracts (`Specs/zerocopy/*.lean`) and `15 / 19` (`78.9%`) use hand-authored Lean `Spec.lean` predicates, alongside `61` `#[anneal::spec]` test specs in `anneal/tools/anneal-spec/`. Every production `Spec` (`54 / 54`) and `theory/` file (`253 / 253` in `google/zerocopy`, `12 / 12` in `joshlf/anneal`) stays strictly within `prelude` + `Trusted`/`Init`, meaning an `Init`-only Lean sysroot covers `100%` of real specification and proof imports (`[source]`).

## Applicability

- **Examined subjects and relationship:** Directly measures Lean `v4.35.0` (`leanprover/lean4@eb6cafb7290e8bd5f2937522d8d804f58f02bafc`) runtime/elaborator behavior under `bubblewrap 0.12.0` on `x86_64-unknown-linux-gnu`, compares startup SHA-256 hashing latency across Rust (`rustc 1.100.0` stable and `nightly-2026-11-25`) and Lean `v4.35.0` closures, and censuses real tracked specification and proof modules in `google/zerocopy@d633d6be90c9699564b24e856b1d51b4bcbe8f47` and `joshlf/anneal@c131b320eeeb26ef692e5afd5ec8db49ee518613`.
- **Relation to prior corpus reports:** Builds on `lean4-v435-sysroot-export-nanoda-pitfalls-and-fulcio-approvals-schema` (which established `Init` vs `Std`/`Lean` file fanout and `Init/Prelude.ir` tampering), `lean4-ndjson-split-export-init-fanout-and-con-ron-verification` (which demonstrated `import Lean` `elab` IO under `--trust=0`), and `lean4-v435-comparator-primitives-csimp-and-specbase-isolation` (which measured `SpecBase` + `lake comparator --paranoid` and cross-module `@[csimp]`). This report closes the remaining gaps: full `prelude` / `Init.Prelude` / `Init`-only execution surface when `Std`/`Lean`/`Lake` are absent, `lean --setup` artifact pinning, `.olean` raw-heap `mmap` memory-safety mutations, multi-threaded pure-Rust closure hashing across Mode A vs Mode B, and the real `zerocopy`/`anneal` spec expressiveness census.

## Findings

### 1. Lean `v4.35.0` `prelude` / `Init.Prelude` / `Init`-Only Execution Surface Under `bwrap`

Basis: `source` (`src/Lean/Elab/BuiltinCommand.lean`, `src/Lean/Setup.lean`) + `execution` (`support/probe_lean_surface_and_mode_b.py`).

Inside `bwrap --unshare-all --clearenv` mounting only `bin/`, shared libraries (`*.so*`), and `lib/lean/Init*` (with `Std*`, `Lean*`, and `Lake*` physically absent so `import Std`, `import Lean`, and `import Lake` all fail with `unknown module prefix`):

| Vector / Construct | `prelude` (0 imports) | `import Init.Prelude` | `import Init` | Side-Effect / Mechanism Observed |
| :--- | :--- | :--- | :--- | :--- |
| `import Std` / `Lean` / `Lake` | — | `rc=1` | `rc=1` | Blocked (`unknown module prefix`, absent from mount) |
| `#eval` + `IO.FS.writeFile` | `rc=1` (`Unknown identifier IO`) | **`rc=0` (writes file)** | **`rc=0` (writes file)** | Executes arbitrary host IO under `lean --trust=0` |
| `#eval!` + `IO.FS.writeFile` | `rc=1` (`Unknown identifier IO`) | **`rc=0` (writes file)** | **`rc=0` (writes file)** | Identical host IO execution |
| `#eval` + `IO.Process.output` | — | **`rc=0` (spawns `/bin/sh`)** | **`rc=0` (spawns `/bin/sh`)** | Arbitrary subprocess execution under `Init.Prelude` |
| `initialize` (same module) | — | `rc=0` (defers); `rc=134` on same-mod `#eval` | `rc=0` (defers) | `cannot evaluate [init] declaration in the same module` |
| `initialize` (imported by `ModB` + `#eval`) | — | **`rc=0` (writes file)** | — | `ModA`'s `initialize` IO runs when `ModB` evaluates `evilRef.get` |
| `builtin_initialize` + same-mod `#eval` | — | `rc=0` (defers); **`rc=134` `SIGABRT`** on `#eval` | `rc=0` | Triggers `LEAN ASSERTION VIOLATION` at `ir_interpreter.cpp:928` |
| `elab` (`command`) | `rc=1` (`Unknown constant Lean.ParserDescr`) | `rc=1` (`Unknown constant Lean.Elab.Command.CommandElab`) | `rc=1` | Blocked when `Lean` `.olean`s are absent |
| `run_cmd` | `rc=1` (`expected command`) | `rc=1` (`include import Lean.Elab.Command`) | `rc=1` | Blocked when `Lean` `.olean`s are absent |
| `syntax`, `macro`, `macro_rules`, `notation` | `rc=1` (`Unknown constant Lean.ParserDescr`) | **`rc=0`** | **`rc=0`** | Full syntactic/macro rewriting available under `Init.Prelude` |
| `@[implemented_by]` + `#eval` | `rc=0` (elaborates; no `#eval`) | **`rc=0` (writes `999`)** | **`rc=0` (writes `999`)** | Substitutes runtime/interpreter body without kernel change |
| `@[csimp]` + `#eval` | — | **`rc=0` (writes `777`)** | **`rc=0` (writes `777`)** | Substitutes compiled/evaluated body via axiom |
| `@[extern "system"]` on `def` | **`rc=0` (`-o` and `-c`)** | `rc=1` under `#eval` | `rc=1` under `#eval` | IR interpreter resolves mangled `l_<decl>[___boxed]`, not raw C symbol; `lean -c` emits direct `system(...)` C call even under zero-import `prelude` |
| `#reduce`, `#guard`, `set_option`, `local instance`, `attribute` | `set_option` elaborates (`True` unknown) | **`rc=0`** | **`rc=0`** | Full elaborator/typeclass/option surface active |
| `decide` vs `native_decide` | — | Both `rc=0` | Both `rc=0` | `decide`: 0 axioms; `native_decide`: adds `..._native.native_decide.ax_1_1` |

#### `lean --setup <setup.json>` vs. Ambient `LEAN_PATH`
Inspecting `src/Lean/Setup.lean` (`ModuleSetup` lines `188–212`, `ImportArtifacts` lines `69–78`) and probing with a competing `Rogue.olean` (`secret = 1337`) on ambient `LEAN_PATH`:
- Without `--setup`, ambient `LEAN_PATH` resolves `import Rogue` (`rc=0`).
- Passing `--setup` with `"imports": [{"module": "Init.Prelude", ...}]` **overrides the `.lean` file's header `import Rogue`** (`rc=1`, `Unknown identifier secret`) even when `Rogue.olean` is on `LEAN_PATH`.
- Passing `--setup` with `"imports"` omitted (`null`) and `"importArts": {}` still falls back to the file's header and ambient `LEAN_PATH` (`rc=0`).
- Passing `--setup` with `"importArts": {"Rogue": [["/work/alt/Rogue.olean"]]}` (note the nested 2-element array schema `#[#[olean, oleanServer?, oleanPrivate?], #[irSig, ir?]]`) **overrides ambient `LEAN_PATH`** and loads the pinned alternate artifact (`secret = 9999`, `rc=0`).

#### Lexical Pre-Filter Incompleteness and Structural Mode B Isolation
Five minimal `import Init.Prelude` programs compile cleanly (`rc=0`) without suspicious lexical keywords while defeating naive source regex filters:
1. **Guillemet / Unicode identifier splitting:** `def «Spec.claim» : Prop := True` (`Name.str .anonymous "Spec.claim"`) coexists with `namespace Spec; def claim : Prop := False; end Spec` (`Name.str (Name.str .anonymous "Spec") "claim"`).
2. **Macro-hidden axiom:** `syntax "pure_math_cert" ident : command; macro_rules | `(pure_math_cert $n:ident) => `(axiom $n : False)` emits an axiom without an occurrence of `axiom` at the call site.
3. **`autoImplicit` typo vacuity:** `theorem bad_bound (n : Nat) (h : m < 10) : m < 20 := by omega` silently elaborates as `∀ {m : Nat} (n : Nat), m < 10 → m < 20` under Lean's default `autoImplicit = true`, leaving `n` unconstrained.
4. **`Nat` saturating subtraction:** `(0 : Nat) - 100 = 0` (`rfl`) and `∀ n ≤ 5, n - 10 = 0` (`omega`) make underflowing bounds vacuously true.
5. **Typeclass shadowing:** `local instance (priority := high) : LT Nat where lt _ _ := True` makes `theorem shadowed_lt : (10 : Nat) < (5 : Nat) := trivial` print as `shadowed_lt : 10 < 5` under default pretty-printing.

**Verified structural Mode B defense:** Compiling `SpecBase.lean` in its own `bwrap`, copying the single output `.olean` to a dedicated directory, applying `chmod 0444`, and mounting it `--ro-bind` for `UserSpec.lean` blocks an in-elaboration `#eval IO.FS.writeFile "/frozen/SpecBase.olean"` tamper with `read-only file system (error code: 30)` while keeping `SpecBase.olean`'s SHA-256 unchanged. Running `set_option pp.all true` exposes the exact shadowed instance (`@LT.lt.{0} Nat instLTNat_shadowCheck ...` vs `Nat.lt ...`), and exporting `SpecBase` via `leanexport` yields the exact transitive constant inventory (`48` constants for `bound_zero`) needed to populate a `sysroot-constants.idx` allowlist.

### 2. `.olean` Raw-Heap `mmap` Deserialization Memory-Safety Boundary

Basis: `source` (`src/library/module.cpp:106-144,268-393,452-619`; `src/runtime/compact.cpp:472-686`) + `execution` (`support/probe_olean_mmap_safety.py`).

#### On-Disk Header Layout & Cross-Architecture Portability
`struct olean_header` (`module.cpp:107-144`, packed via `static_assert`) is `5 + 1 + 1 + 33 + 40 + sizeof(size_t)` = **`88` bytes on 64-bit** (`84` bytes on 32-bit):
- `marker[5] = "olean"`, `version : uint8_t` (`2` for standard `.olean`, `3` for `allowClosures := true` snapshots with `data_size` + closure fn-pointer relocation trailer), `flags : uint8_t` (bit `0` = `LEAN_USE_GMP`, bits `1..7` reserved), `lean_version[33]` (**never checked on read**), `githash[40]` (checked under `LEAN_CHECK_OLEAN_VERSION`, enabled in release builds), `base_addr : size_t` (`name(mod, true).hash() % 0x7f0000000000 & ~0xFFFF`, 64 KiB aligned).
- **Portability limits:** The header carries **no CPU architecture, pointer-width (`sizeof(size_t)`), or endianness tag**; 32-bit vs 64-bit and big- vs little-endian `.olean`s are binary-incompatible without header rejection. Between 64-bit little-endian `x86_64` (47-bit user VA) and `aarch64` (39-bit or 48-bit user VA depending on `CONFIG_ARM64_VA_BITS` / OS), a 47-bit `base_addr` that exceeds a 39-bit VA space fails `mmap(..., MAP_PRIVATE | MAP_FIXED_NOREPLACE)` and cleanly falls back to `malloc(size)` + `readn` + slow-path pointer relocation (`region_reader::read()`), as verified by relocating `Target.olean` to unmappable `base_addr = 0x1000` (`lean --trust=0` exits `0`).

#### Controlled `.olean` Mutation Matrix (`Target.olean`, `10,600` B, `base_addr = 0x2bed35560000`)

| Mutation | `lean --trust=0` | `leanchecker` | `leanexport` | Mechanism (`module.cpp` / `compact.cpp`) |
| :--- | :--- | :--- | :--- | :--- |
| `baseline_valid` | `ok(0)` | `ok(0)` | `ok(0)` | Valid v2 `.olean` |
| `header_magic_flip` | `clean_error(1)` | `clean_error(1)` | `clean_error(1)` | Rejected at `module.cpp:487` |
| `header_version_99` | `clean_error(1)` | `clean_error(1)` | `clean_error(1)` | Rejected at `module.cpp:490` |
| `header_flags_gmp_flip` | `clean_error(1)` | `clean_error(1)` | `clean_error(1)` | Rejected at `module.cpp:490` |
| `header_lean_version_flip` | **`ok(0)`** | **`ok(0)`** | **`ok(0)`** | `lean_version[33]` is unchecked on read |
| `header_githash_flip` | `clean_error(1)` | `clean_error(1)` | `clean_error(1)` | Rejected via `LEAN_CHECK_OLEAN_VERSION` (`module.cpp:492`) |
| `header_base_addr_mismatch` (`0x10000`) | **`SIGSEGV` (`-11`)** | **`SIGSEGV` (`-11`)** | **`SIGSEGV` (`-11`)** | `mmap` succeeds at `0x10000`, fast path dereferences unadjusted pointers |
| `root_ptr_unmapped_0x4141` (`0x414141414140`) | **`SIGSEGV` (`-11`)** | **`SIGSEGV` (`-11`)** | **`SIGSEGV` (`-11`)** | Fast path returns raw unvalidated `object*` (`compact.cpp:653`) |
| `root_ptr_null` (`0x0`) | **`SIGSEGV` (`-11`)** | **`SIGSEGV` (`-11`)** | **`SIGSEGV` (`-11`)** | Null dereference on root object |
| `fastpath_root_tag_external_254` (`LeanExternal`) | **`ok(0)`** | **`ok(0)`** | **`ok(0)`** | Fast path skips tag walk; single-ctor `ModuleData` ignores `m_tag` |
| `fastpath_root_tag_closure_245` (`LeanClosure`) | **`ok(0)`** | **`ok(0)`** | **`ok(0)`** | Fast path skips tag walk |
| `root_obj_rc_nonpersistent_1` (`m_rc = 1`) | `ok(0)` | **`SIGSEGV` (`-11`)** | **`SIGSEGV` (`-11`)** | `lean_dec` attempts to `free()` an `mmap`'d address on teardown |
| `interior_ptr_unmapped_0x4242` (`+104`) | **`SIGSEGV` (`-11`)** | `ok(0)` | **`SIGSEGV` (`-11`)** | Dereferenced when consumer/exporter walks that field |
| `v3_header_oob_data_size` (`ver=3`, `256 MiB`) | **`SIGSEGV` (`-11`)** | **`SIGSEGV` (`-11`)** | **`SIGSEGV` (`-11`)** | `module.cpp:587` adds `data_size` without checking against file `size` |
| `truncated_after_header_88B` (`88` B) | **`SIGSEGV` (`-11`)** | **`SIGSEGV` (`-11`)** | **`SIGSEGV` (`-11`)** | No check that `size >= sizeof(olean_header) + sizeof(object_offset)` |
| `slowpath_clean_reloc_0x1000` | `ok(0)` | `ok(0)` | `ok(0)` | `mmap` fails at `0x1000`; `malloc` + slow-path relocation succeeds |
| `slowpath_root_tag_external_254` | `clean_error(1)` | `clean_error(1)` | `clean_error(1)` | Slow-path switch hits `lean_unreachable()` (`compact.cpp:680`), caught at `module.cpp:616` |

Because the fast path maps `.olean` pages `PROT_READ | PROT_WRITE` (`MAP_PRIVATE`) and interprets raw words directly as C++ `lean_object*` pointers without bounds, alignment, tag, or `m_rc == 0` validation, any untrusted `.olean` is an arbitrary memory-corruption input to `lean`, `leanchecker`, and `leanexport`.

### 3. Pure-Rust Multi-Threaded Startup Closure Hashing Benchmark

Basis: `execution` (`support/closure_hasher.rs`, compiled with `rustc 1.100.0 --edition 2021 -O`, zero external crates, pure-Rust SHA-256 + `posix_fadvise(..., POSIX_FADV_DONTNEED)` eviction).

| Closure | Files | Total Size | 1T Cold-ish | 1T Warm | 4T Cold-ish | 4T Warm | 8T Cold-ish | 8T Warm |
| :--- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| **Mode A (`rustc 1.100.0` + `cargo` + libs + `con-ron` + `nanoda_bin`, 0 Lean sysroot)** | `70` | `554.57 MiB` | `4.16 s` | `2.60 s` | `1.15 s` | `0.95 s` | **`1.17 s`** | **`0.93 s`** |
| **Mode A (`nightly-2026-11-25` w/ `rustc-dev` + `cargo` + `con-ron` + `nanoda_bin`, 0 Lean)** | `313` | `1,261.70 MiB` | `8.45 s` | `6.06 s` | `2.15 s` | `1.70 s` | **`1.25 s`** | **`1.02 s`** |
| **Mode B Lean `v4.35.0` `Init`-only (`bin/{lean,leanexport,con-ron,nanoda_bin}`, `.so*`, `Init*`)** | `3,936` | `766.86 MiB` | `7.52 s` | `3.60 s` | `2.30 s` | `1.51 s` | **`1.73 s`** | **`1.37 s`** |
| **Mode B Full Lean `v4.35.0` (`Init` + `Std` + `Lean` + bins + `.so*`)** | `14,292` | `2,383.43 MiB` | `23.77 s` | `11.45 s` | `7.23 s` | `3.51 s` | **`4.44 s`** | **`2.30 s`** |
| **Mode B Full Lean + `Lake` + all bundled checkers** | `15,287` | `2,554.69 MiB` | `34.14 s` | `13.84 s` | `8.24 s` | `4.54 s` | **`5.49 s`** | **`2.94 s`** |

*(Note: file count `3,936` for `Init`-only deduplicates resolved symlink targets, compared to `3,955` raw directory entries including symlinks.)*

Key operational consequence: keeping Mode A independent of the Lean sysroot (or hashing Lean lazily only when Mode B specs are invoked) avoids **`3,934` files (`763 MiB`, `+1.73 s` 8T cold-ish)** for `Init`-only and **`14,290`–`15,285` files (`2.38–2.55 GiB`, `+4.44–5.49 s` 8T cold-ish / `+23.8–34.1 s` 1T cold-ish)** for the full Lean sysroot.

### 4. Real `google/zerocopy` & `joshlf/anneal` Spec Expressiveness & Import Census

Basis: `source` (`git ls-files` read-only census across `google/zerocopy@d633d6be90c9699564b24e856b1d51b4bcbe8f47` and `joshlf/anneal@c131b320eeeb26ef692e5afd5ec8db49ee518613`).

| Repository & Scope | File / Item Count | Mode A (Rust-side) vs Mode B (Freeform Lean) Breakdown | Lean Sysroot Imports Observed |
| :--- | ---: | :--- | :--- |
| **`google/zerocopy` production `zerocopy/proofs/`** (`19` proof directories) | `19` `Spec` files, `19` `Proof.lean` | **`4 / 19` (`21.1%`)** auto-lowered by `anneal-spec-lower` from Rust `#[anneal::spec]` (`01_usize_pointer_metadata`, `02_unit_pointer_metadata`, `03_macros_unsafe`, `05_layout_add_scaled_metadata`); **`15 / 19` (`78.9%`)** hand-authored Lean `Spec.lean` predicates (pointer-offset arithmetic, bit validity, DST layouts, `BehaviorV2`) | **`19 / 19` (`100%`)** `prelude` + `Trusted.*` or `Init.Data` ONLY (`0` `Std`, `0` `Lean`, `0` `Lake`, `0` `Mathlib`) |
| **`google/zerocopy` `anneal/tests/` `Specs/`** | `34` `Spec` files | `0` auto-lowered, `34` hand-authored Lean `Spec` modules | **`34 / 34` (`100%`)** `prelude` + `Trusted.*` / `Init.*` ONLY (`0` `Std`/`Lean`/`Mathlib`) |
| **`google/zerocopy` `anneal/tools/anneal-spec/`** (Rust spec frontend tests/macros) | `61` `#[anneal::spec]`, `54` `#[anneal::pure]`, `37` `anneal::external_spec!`, `8` `#[anneal::vacuous_ok]` | Rust-side `total`, `no_panic`, `terminates`, `requires(...)`, `ensures(|ret| ...)`, `safety_requires(...)`, `max_steps = ...` contracts (`0` inline attributes in `zerocopy/src/*.rs` at this revision) | Lowered specs emit `module; prelude; public import Trusted.MirSemantics` |
| **`google/zerocopy` `theory/` & `joshlf/anneal` `theory/`** | `253` (`zerocopy`) + `12` (`anneal`) | Proof libraries (`Anneal.*`) | **`265 / 265` (`100%`)** `prelude` + `Init`/`Anneal`/`Trusted` ONLY (`0` `Std`/`Lean`/`Mathlib`) |
| **Non-vendor `Lean` imports across both repos** | `3` (`zerocopy`), `1` (`anneal`) | Exclusively trusted audit tools (`TrustedBoundary.lean`, `SpecPreflight.lean`, `kernel_physics_census.lean`) | Outside `vendor/lean-miri/` (`5` `Std`, `18` `Lean`), **zero** spec or proof files import `Std`, `Lean`, `Lake`, or `Mathlib` |

## Boundaries

- **Linux `x86_64` host and `bubblewrap 0.12.0` (`not examined` on macOS/Windows or `aarch64`):** `bwrap`, `POSIX_FADV_DONTNEED`, and ELF `.so` closure counts apply to `x86_64-unknown-linux-gnu`; `aarch64` VA-space fallback behavior was reasoned from `module.cpp:288-294,528-575` and simulated on `x86_64` via `base_addr = 0x1000`, not directly executed on `aarch64` hardware.
- **Cold-ish page cache (`unknown` on freshly booted cold storage):** `POSIX_FADV_DONTNEED` does not evict pages pinned by concurrent host processes, so reported cold-ish timings are a lower bound relative to a completely cold disk boot.
- **Pure-Rust SHA-256 vs hardware SHA-NI/OpenSSL (`known not to apply` to SIMD-accelerated implementations):** `support/closure_hasher.rs` uses scalar portable Rust SHA-256 (zero crates); SHA-NI/assembly hashers will reduce warm CPU-bound times further while leaving I/O-bound cold file-open/read ratios across `70` vs `3,936` vs `14,292` files proportionally governed by file count and total bytes.
- **Zero-import `prelude` interpreter hijacking via matching `libInit_shared.so` mangled symbols (`not examined` exhaustively):** While `#eval` on `prelude` failed without `Repr`/`ToString`/`IO` and `lcAny`, and `lean -c` already proved `@[extern "system"]` compiles under `prelude`, crafting a full minimal `prelude` re-declaration of `lcAny` + `IO` ABI to trigger an existing symbol in `libInit_shared.so` via `#eval` was not pursued beyond confirming `lean -c` codegen emits `system(...)`.
- **Snapshot revision of `zerocopy`/`anneal` spec census (`known not to apply` to future commits):** The `21.1%` vs `78.9%` Mode A/Mode B split reflects `google/zerocopy@d633d6be90c9` and will shift as more `zerocopy/src/` items adopt `#[anneal::spec]` lowering.

## Evidence

- Parameterized execution surface, `--setup`, lexical bypass, and Mode B freeze probe: [`support/probe_lean_surface_and_mode_b.py`](support/probe_lean_surface_and_mode_b.py).
- Parameterized `.olean` header & raw-heap `mmap` mutation crash probe: [`support/probe_olean_mmap_safety.py`](support/probe_olean_mmap_safety.py).
- Zero-dependency pure-Rust multi-threaded SHA-256 startup closure hasher: [`support/closure_hasher.rs`](support/closure_hasher.rs).
- Upstream Lean `v4.35.0` (`leanprover/lean4@eb6cafb7290e8bd5f2937522d8d804f58f02bafc`) source files inspected:
  - `src/library/module.cpp` (`olean_header` lines `106–144`, `lean_compacted_region_save` lines `268–393`, `lean_compacted_region_read` lines `452–619`)
  - `src/runtime/compact.cpp` (`region_reader::fix_object_ptr` lines `518–540`, `region_reader::read` fast/slow paths lines `615–686`)
  - `src/Lean/Setup.lean` (`ImportArtifacts` lines `69–78`, `ModuleSetup` lines `188–212`)
  - `src/Lean/Elab/BuiltinCommand.lean` and `src/Lean/Elab/*.lean` (`@[builtin_command_elab]` inventory)
- Upstream repositories censused read-only (`2026-12-11`): `google/zerocopy@d633d6be90c9699564b24e856b1d51b4bcbe8f47`, `joshlf/anneal@c131b320eeeb26ef692e5afd5ec8db49ee518613`.

## Revalidation

Run all three standalone probes against any candidate Lean 4 toolchain and Rust sysroot:

```bash
# 1. Execution surface, --setup override, lexical bypasses, and Mode B 0444 freeze inside bwrap
python3 -B reports/lean4-v435-init-prelude-execution-surface-olean-mmap-safety-and-mode-b-isolation/support/probe_lean_surface_and_mode_b.py \
  --toolchain /path/to/lean-v4.35.0 \
  --json-out /tmp/lean_surface_reval.json

# 2. .olean header & raw-heap mmap mutation crash matrix
python3 -B reports/lean4-v435-init-prelude-execution-surface-olean-mmap-safety-and-mode-b-isolation/support/probe_olean_mmap_safety.py \
  --toolchain /path/to/lean-v4.35.0 \
  --json-out /tmp/olean_mmap_reval.json

# 3. Compile and run the zero-dep pure-Rust startup closure hasher
rustc --edition 2021 -O \
  reports/lean4-v435-init-prelude-execution-surface-olean-mmap-safety-and-mode-b-isolation/support/closure_hasher.rs \
  -o /tmp/closure_hasher
/tmp/closure_hasher /tmp/manifest_paths.txt --threads 1,4,8 --evict
```

Check whether future Lean versions add structural validation or header fields in `src/library/module.cpp` / `src/runtime/compact.cpp`, whether `lean --setup` alters `importArts` JSON schema, and whether any new `zerocopy/proofs/` specs begin importing `Std` or `Lean`.
