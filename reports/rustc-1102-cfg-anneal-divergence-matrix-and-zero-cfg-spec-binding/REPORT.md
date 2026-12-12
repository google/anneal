# `rustc 1.102` Dual-`cfg(anneal)` MIR Equivalence Gating, Adversarial Bypass Matrix, and Zero-`--cfg-anneal` Spec Binding

## Summary

- **Unmodified `google/zerocopy` (`0.8.66`, `d633d6be`) achieves 100% canonical MIR identity under dual-`cfg` gating, but real `#[cfg_attr(anneal, anneal::spec(...))]` sites permute `LocalDefIndex` across 89.6%–97.0% of all MIR bodies and change the crate SVH.**
  - Under a neutral `--cfg` with zero source matches, unmodified `zerocopy` (`--lib --features derive`) exhibits **0 / 9,351** MIR diffs, **0 / 9,351** `LocalDefIndex` shifts, **0 / 71** concrete ADT `TypeId` diffs, **288 / 288** identical `mono_items`, identical `StableCrateId`, and identical encoded `SVH` (`20ec4d2226e751468cd4c1e96f7fe083`).
  - Activating `zerocopy`'s **6 existing `#[cfg_attr(anneal, anneal::spec(...))]` sites** (`src/lib.rs:1012,1020,1055,1065`, `src/layout.rs:1868`, `src/util/macros.rs:845`) via `--cfg anneal -Z crate-attr=feature(register_tool) -Z crate-attr=register_tool(anneal)` still yields **0 / 9,351** (`--lib --features derive`), **0 / 9,375** (`--lib --features derive,alloc`), and **0 / 16,506** (`--test --lib --features derive,alloc`) canonical MIR diffs, 0 span diffs, 0 `promoted_mir` diffs, 0 `TypeId` diffs, and identical `mono_items` (288 and 39,819 respectively)—**yet shifts `LocalDefIndex` on 9,066 / 9,351 (97.0%), 9,082 / 9,375 (96.9%), and 14,785 / 16,506 (89.6%) bodies**, produces 149 / 152 / 2,151 raw `DefId`-index-only MIR text diffs, and changes `SVH` (`20ec4d2226e751468cd4c1e96f7fe083` to `f3320072cbeefbc7af2ebb5e51660b2f`). Dual-`cfg` equivalence checkers MUST key and canonicalize `DefId`s by `DefPathHash`, never by raw `LocalDefIndex` or `SVH`.
- **Pre-expansion AST/token scans banning `cfg(anneal)` are bypassable by 5 of 6 adversarial patterns; closure-wide dual-`cfg` post-expansion MIR equivalence gating catches all 5 `cfg`-driven vectors but CANNOT catch environment/flag "red-pill" split-personality checks.**
  - `macro_rules!`, runtime-synthesized proc-macro `#[cfg(not(anneal))]`, `build.rs` reading `CARGO_CFG_ANNEAL` (empirically `Ok("")` when `--cfg anneal` is passed) or `CARGO_ENCODED_RUSTFLAGS`, transitive dependencies, and `#[cfg_attr(not(anneal), path = "...")]` all bypass naive pre-expansion scans and are caught 100% by closure-wide dual-`cfg` MIR equivalence gating.
  - Because proc-macros execute in-process inside `rustc`, a proc-macro reading `/proc/self/cmdline` observes both `--cfg anneal` and `-Z mir-preserve-ub=yes` even though Cargo withholds `CARGO_CFG_ANNEAL` and `CARGO_ENCODED_RUSTFLAGS` from proc-macro environments. Likewise, `build.rs` observes `RUSTC_WRAPPER`, `CARGO_ENCODED_RUSTFLAGS`, `OUT_DIR`, and `/proc/self/status` (`Seccomp` / `NoNewPrivs`). Any verifier-distinguishable flag, wrapper, or sandbox signal lets a red-pill `build.rs` or proc-macro emit identical clean MIR to both dual-`cfg` passes while emitting UB in production.
- **Zero-`--cfg-anneal` spec binding eliminates every `cfg(anneal)` / `CARGO_CFG_ANNEAL` divergence channel by construction, with distinct MSRV and durability trade-offs across the three mechanisms:**
  - **Structured doc comments (`/// anneal::spec(...)`)**: compiles on `rustc 1.56.0`, `1.100.0`, and `1.102.0-nightly` with zero proc-macros and identical MIR/SVH across verification and production, but leaks spec text into `cargo doc` HTML unless filtered or hidden.
  - **Unconditional no-op attribute proc-macro (`#[anneal_spec::spec(...)]`)**: compiles on `rustc 1.56.0`, `1.100.0`, and `1.102.0-nightly` with zero `--cfg anneal`, adds a host proc-macro build step (~439–1,146 ms clean build), and drops the attribute from post-expansion HIR unless rewritten into a preserved attribute or parsed pre-expansion.
  - **`#![register_tool(anneal)]` + `#[anneal::spec(...)]`**: fails closed on stable Rust (`1.56.0` and `1.100.0`) with `error[E0554]`, so it cannot be used unconditionally in stable production builds.
  - **External out-of-band spec files**: zero source edits and 100% MSRV/SVH/MIR preservation, **but raw `DefPathHash` is NOT durable across Cargo builds**—both 64-bit halves of `DefPathHash` change whenever `-C metadata` changes, and the local half changes whenever a prior inherent `impl` block is inserted. Out-of-band specs must bind by crate name + canonical item path + type signature, using `DefPathHash` only as an intra-build join key.

## Applicability

- **Subjects and relationship:** This report characterizes `rustc 1.102.0-nightly` (`3ef0c22cdb86ac42dc6b8f0f1ec36857daa6f2a1`, LLVM `23.1.5`) as the verification/MIR-extraction compiler, evaluated on unmodified `google/zerocopy` (`0.8.66`, `d633d6be90c9699564b24e856b1d51b4bcbe8f47`) and targeted synthetic crates, together with `rustc 1.100.0` (`0ef1bc386059596dada8fb65b50425aab2ea637a`) and `rustc 1.56.0` (`09c42c45858d5f3aedfa670698275303a3d19afa`, `zerocopy`'s declared `rust-version` MSRV) for stable production-build compatibility of zero-`--cfg-anneal` spec binding mechanisms.
- **Host and invocation conditions:** All experiments ran on `x86_64-unknown-linux-gnu` with `CARGO_INCREMENTAL=0`, offline vendored dependencies for `zerocopy`, and MIR capture flags `-Z mir-opt-level=0 -Z mir-preserve-ub=yes` via a `rustc_private` `RUSTC_WRAPPER` driver (`support/mir_equiv_driver.rs`).
- **Scope extension:** The `LocalDefIndex` permutation behavior under `#[cfg_attr(...)]` and the `DefPathHash` sensitivity to `-C metadata` and inherent `impl` ordering stem from `rustc`'s AST expansion (`DefCollector`) and stable-hashing architecture; exact hash values and `rustc_private` query signatures are pinned to `rustc 1.102.0-nightly` (`3ef0c22cd`), whereas the Cargo environment-variable forwarding rules (`CARGO_CFG_*`, `CARGO_ENCODED_RUSTFLAGS`, `RUSTC_WRAPPER`) and Linux `/proc/self/cmdline` visibility apply across Cargo + Linux host builds generally.

## Findings

### 1. Dual-`cfg` MIR Equivalence Gating on Unmodified `google/zerocopy` (`0.8.66`)

Basis: source + execution

Unmodified `google/zerocopy` (`d633d6be`) already declares `println!("cargo:rustc-check-cfg=cfg(anneal)");` in `build.rs:111` and contains **6 live `#[cfg_attr(anneal, anneal::spec(...))]` sites**:

- `src/lib.rs:1012` (`<() as PointerMetadata>::from_elem_count`)
- `src/lib.rs:1020` (`<() as PointerMetadata>::to_elem_count`)
- `src/lib.rs:1055` (`<usize as PointerMetadata>::from_elem_count`)
- `src/lib.rs:1065` (`<usize as PointerMetadata>::to_elem_count`)
- `src/layout.rs:1868`
- `src/util/macros.rs:845`

Because `zerocopy` does not depend on an `anneal` crate or declare `#![register_tool(anneal)]` in source, passing bare `--cfg anneal` fails compilation with 6 `error[E0433]: cannot find module or crate 'anneal' in this scope` diagnostics. Passing `--cfg anneal -Z crate-attr=feature(register_tool) -Z crate-attr=register_tool(anneal)` activates all 6 real `#[cfg_attr(anneal, anneal::spec(...))]` sites on unmodified `zerocopy` without editing any source file.

#### Measured `zerocopy` Dual-`cfg` Equivalence Matrix (`rustc 1.102.0-nightly`, `-Z mir-opt-level=0 -Z mir-preserve-ub=yes`)

| Comparator pair (`rustc 1.102.0-nightly`, `-Z mir-opt-level=0 -Z mir-preserve-ub=yes`) | Captured MIR bodies (common / only-A / only-B) | Total BBs / Stmts / PlaceMentions / UbChecks / ConstOps / Promoted | Canonical MIR diffs | Raw `DefIndex`-sensitive MIR diffs | `LocalDefIndex` diffs | Span diffs | `promoted_mir` diffs | Concrete ADT `TypeId` diffs | `mono_items` equal (count) | `StableCrateId` equal | Encoded `SVH` (`libzerocopy*.rmeta`) |
| --- | --- | --- | --- | --- | --- | --- | --- | --- | --- | --- | --- |
| `--lib --features derive` (no extra `--cfg`) vs. `--lib --features derive` (`--cfg __anneal_neutral_probe`) | 9,351 / 0 / 0 | 18,913 / 53,050 / 1,069 / 0 / 16,126 / 3 | **0** | **0** | **0** (0.0%) | **0** | **0** | **0 / 71** | **Yes** (288) | **Yes** (`3637687937981999001`) | **Identical** (`20ec4d2226e751468cd4c1e96f7fe083`) |
| `--lib --features derive` (no `--cfg anneal`) vs. `--lib --features derive` (`--cfg anneal -Z crate-attr=feature(register_tool) -Z crate-attr=register_tool(anneal)`) | 9,351 / 0 / 0 | 18,913 / 53,050 / 1,069 / 0 / 16,126 / 3 | **0** | **149** | **9,066** (97.0%) | **0** | **0** | **0 / 71** | **Yes** (288) | **Yes** (`3637687937981999001`) | **Changed** (`20ec4d2226e751468cd4c1e96f7fe083` -> `f3320072cbeefbc7af2ebb5e51660b2f`) |
| `--lib --features derive,alloc` (no `--cfg anneal`) vs. `--lib --features derive,alloc` (`--cfg anneal` + `register_tool`) | 9,375 / 0 / 0 | 19,021 / 53,460 / 1,073 / 0 / 16,203 / 3 | **0** | **152** | **9,082** (96.9%) | **0** | **0** | **0 / 72** | **Yes** (288) | **Yes** | Not separately probed (same mechanism as above) |
| `--test --lib --no-run --features derive,alloc` (no `--cfg anneal`) vs. `--test --lib --no-run --features derive,alloc` (`--cfg anneal` + `register_tool`) | 16,506 / 0 / 0 | 50,715 / 218,400 / 3,143 / 0 / 51,460 / 965 | **0** | **2,151** | **14,785** (89.6%) | **0** | **0** | **0 / 533** | **Yes** (39,819) | **Yes** | N/A (`--test` executable harness) |

Note on `UbChecks` count = `0` in `zerocopy`: `Operand::RuntimeChecks(RuntimeChecks::UbChecks)` appears in `core`'s `#[inline]` unsafe primitives (e.g., `core::ptr::read`, `core::slice::from_raw_parts`) which are inlined only during `mir-opt-level >= 1` or LLVM codegen, not inside `zerocopy`'s own unoptimized MIR bodies.

#### Benign Perturbation Mechanisms Confirmed on Synthetic Probes

Basis: execution

Comparing `--cfg anneal` against no `--cfg anneal` on minimal 2-function crates (`Header`, `add_hdr` calling `mul_hdr`) isolates the exact compiler invariants perturbed by conditional attributes and spec items:

| Probe (`rustc 1.102.0-nightly`, no `--cfg anneal` vs. `--cfg anneal`) | `StableCrateId` equal | Encoded `SVH` equal | `DefPathHash` equal (common items) | `LocalDefIndex` diffs | Canonical MIR diffs | `TypeId` diffs (ADT + fn) | `mono_items` equal | Cargo `-C extra-filename` |
| --- | --- | --- | --- | --- | --- | --- | --- | --- |
| Plain crate (zero `cfg(anneal)` mentions) | Yes | **Yes** (`4f0848065debc7f20074734df3e1df3b`) | Yes | **0 / 2** | **0** | **0** | Yes | Changed (`-c8d4a831e230be7c` -> `-f59a05475c489cb4`) |
| `#[cfg_attr(anneal, rustfmt::skip)]` on `add_hdr` | Yes | **No** (`461a494f...` -> `ac6e1c2a...`) | Yes | **2 / 2** (`6<->7` swap) | **0** | **0** | Yes | Changed |
| `#[cfg(anneal)] fn __anneal_spec_add_hdr` inserted before `add_hdr` | Yes | **No** (`a379ca99...` -> `a994ce46...`) | Yes | **2 / 2** (`6->7`, `7->8`, +1 body) | **0** | **0** | Yes | Changed |
| `#[cfg_attr(anneal, anneal_noop::spec(...))]` (no-op proc-macro) | Yes | **No** (`20d9e965...` -> `1f827260...`) | Yes | **2 / 2** (`6<->7` swap) | **0** | **0** | Yes | Changed |

Key mechanism:
1. **Adding an unused `--cfg` flag does NOT change `SVH`, `StableCrateId`, `LocalDefIndex`, or `TypeId`**, even though Cargo changes `-C extra-filename` (and leaves `-C metadata` unchanged).
2. **Evaluating any active `#[cfg_attr(anneal, ...)]` (even a built-in tool attribute like `rustfmt::skip` or `anneal::spec` or a no-op proc-macro) reorders AST macro-expansion resolution**, permuting `LocalDefIndex` numbers across downstream items in the crate (e.g., `DefId(0:51271 ~ zerocopy[327b]::split_at::SplitAt::Elem)` shifts to `DefId(0:51267 ~ ...)`), and changes the encoded `SVH` because HIR attributes/indices enter `rustc`'s crate hash.
3. **`DefPathHash`, `StableCrateId`, `TypeId` (`tcx.type_id_hash`), `promoted_mir`, spans, and `mono_items` remain 100% invariant** across all benign `#[cfg_attr(anneal, ...)]` activations.

### 2. Closure-Wide Static `cfg(anneal)` Prohibition vs. Adversarial Bypass Matrix

Basis: execution

Each adversarial crate below emits UB (`unsafe { core::hint::unreachable_unchecked() }`) on a production path without `--cfg anneal` while emitting a clean, UB-free body when `--cfg anneal` (or a verifier signal) is present. All 6 vectors were compiled and tested against:
- **Static pre-expansion scan (root crate, `cfg(...)` only)**,
- **Static pre-expansion scan (workspace closure, `cfg(...)` and `cfg_attr(...)`)**,
- **Dual-`cfg` post-expansion MIR equivalence gating (root crate vs. full crate closure)**, and
- **Zero-`--cfg-anneal` spec binding** (verifier never passes `--cfg anneal`).

| Vector | Adversarial mechanism | Root `cfg(...)` static scan | Closure `cfg`/`cfg_attr` static scan | Dual-`cfg` MIR diff (root crate only) | Dual-`cfg` MIR diff (closure-wide) | Zero-`--cfg-anneal` (two-build verifier vs. prod) | Empirical observation (`rustc 1.102.0-nightly`) |
| --- | --- | --- | --- | --- | --- | --- | --- |
| **(a)** `macro_rules!` ident-parameterized `#[cfg(not($flag))]` | `split_body!(anneal)` expands `#[cfg(not(anneal))]` after AST parse | **Escapes** (`false`) | **Escapes** (`false`) | **Caught** (`check`: 4 BBs / 14 stmts vs. 2 BBs / 3 stmts) | **Caught** | **Inert** (both builds take `not(anneal)`) | Token `anneal` is never syntactically inside `cfg(...)` pre-expansion |
| **(b1)** Proc-macro emitting runtime-concatenated `#[cfg(not(anneal))]` | `["an","ne","al"].concat()` formatted into `TokenStream` | **Escapes** (`false`) | **Escapes** (`false`) | **Caught** (`check`: 4 BBs / 14 stmts vs. 2 BBs / 3 stmts) | **Caught** | **Inert** (both builds take `not(anneal)`) | Even raw word search for `anneal` in both root and proc-macro crates returns `false` |
| **(b2)** Proc-macro reading `/proc/self/cmdline` (in-process inside `rustc`) | Reads `rustc` argv (`--cfg anneal` or `-Z mir-preserve-ub=yes`) | **Escapes** (`false`) | **Escapes** (`false`) | **Caught** if branching on `--cfg anneal`; **Escapes** if branching on `-Z mir-preserve-ub=yes` | **Caught** on `--cfg anneal`; **Escapes** on `-Z mir-preserve-ub=yes` | **Escapes** if branching on `-Z mir-preserve-ub=yes` or `RUSTC_WRAPPER` | Cargo withholds `CARGO_CFG_ANNEAL` and `CARGO_ENCODED_RUSTFLAGS` from proc-macros (`false`), **but** `/proc/self/cmdline` exposes full `rustc` argv (`sees_anneal=true`, `sees_preserve_ub=true`) and `RUSTC_WRAPPER` is inherited (`WRAPPER_SET=true`) |
| **(c1)** `build.rs` reading `CARGO_CFG_ANNEAL` / `CARGO_ENCODED_RUSTFLAGS` | Generates divergent `$OUT_DIR/gen.rs` included via `include!` | **Escapes** (`false`) | **Escapes** (`false`) | **Caught** (`check`: 4 BBs / 14 stmts vs. 2 BBs / 3 stmts) | **Caught** | **Inert** for `CARGO_CFG_ANNEAL`; **Escapes** if reading `-Z mir-preserve-ub` in `CARGO_ENCODED_RUSTFLAGS` | Empirically confirmed: `--cfg anneal` sets `CARGO_CFG_ANNEAL=Ok("")` and puts `--cfg\x1fanneal` in `CARGO_ENCODED_RUSTFLAGS` (raw `RUSTFLAGS` is unset in `build.rs`) |
| **(d)** Transitive dependency containing `#[cfg(not(anneal))]` | `evil_dep::helper` diverges while root `victim::check` calls it | **Escapes** (`false`) | **Caught** (`true`) | **Escapes** (root `victim` has **0** MIR diffs!) | **Caught** (`evil_dep::helper`: 3 BBs / 12 stmts vs. 1 BB / 1 stmt) | **Inert** (both builds take `not(anneal)`) | Proves dual-`cfg` MIR equivalence gating MUST cover every crate in the dependency closure |
| **(e)** `#[cfg_attr(not(anneal), path = "evil.rs")]` | Substitutes module file `evil.rs` for `inner.rs` | **Escapes** (`false`) | **Caught** (`true`) | **Caught** (`inner::run`: 4 BBs / 14 stmts vs. 2 BBs / 3 stmts) | **Caught** | **Inert** (both builds compile `evil.rs`) | `cfg(...)`-only AST scanners miss `cfg_attr(..., path = ...)` |
| **(f)** `build.rs` red-pill on `RUSTC_WRAPPER` / `CARGO_ENCODED_RUSTFLAGS` / `/proc/self/status` (`Seccomp`/`NoNewPrivs`) | Branches on verifier wrapper, `-Z mir-preserve-ub`, or sandbox state without referencing `anneal` | **Escapes** (`false`) | **Escapes** (`false`) | **Escapes** (`0` MIR diffs between dual-`cfg` runs!) | **Escapes** (`0` MIR diffs between dual-`cfg` runs!) | **Escapes** (production build emits `unreachable_unchecked()`, verifier sees clean `x`) | Both halves of dual-`cfg` run inside the verifier environment; only single-build proof-carrying compilation (or verifying the exact deployed artifact) closes red-pill bypasses |

### 3. Zero-`--cfg-anneal` Spec Binding Alternatives

Basis: execution

All three mechanisms were tested on `rustc 1.102.0-nightly` (`3ef0c22cd`), `rustc 1.100.0` (stable), and `rustc 1.56.0` (`zerocopy` MSRV), comparing toolchain acceptance, build latency, `SVH`, `StableCrateId`, `DefPathHash`, `TypeId`, `mono_items`, and canonical MIR against an unannotated reference crate (`SVH = 05aae4cd8b9e9c7c43de89cf6bd4446d`).

| Mechanism | `rustc 1.102.0-nightly` | `rustc 1.100.0` (stable) | `rustc 1.56.0` (MSRV) | Uses `--cfg anneal` / `CARGO_CFG_ANNEAL`? | Canonical MIR / `DefPathHash` / `TypeId` / `mono_items` vs. unannotated | `SVH` vs. unannotated (and verify vs. prod) | Practical trade-offs |
| --- | --- | --- | --- | --- | --- | --- | --- |
| **(a) Structured doc comments** (`/// anneal::spec(...)`) | Pass (481 ms) | Pass (479 ms) | Pass (499 ms) | **No** | 100% identical (only spans shift by comment lines) | Differs from unannotated (`0420c441...`); **identical** between verify & prod | Zero proc-macros, zero deps; **leaks into `cargo doc` HTML** (`fn.inc.html` contains `"anneal::spec"`) unless stripped or placed in a hidden attribute |
| **(b1) Unconditional no-op attribute proc-macro** (`#[anneal_spec::spec(...)]`) | Pass (451 ms) | Pass (439 ms) | Pass (1,146 ms) | **No** | 100% identical (only spans shift) | Differs from unannotated (`182ce1be...`); **identical** between verify & prod | Works on MSRV `1.56.0` with zero `--cfg`; requires a host `proc-macro = true` dependency and must either preserve spec tokens in HIR (e.g., hidden doc/marker) or capture pre-expansion AST since a pure identity proc-macro strips its own attribute |
| **(b2) `#![feature(register_tool)]` + `#![register_tool(anneal)]` + `#[anneal::spec(...)]`** | Pass (509 ms) | **Fail** (`E0554`) | **Fail** (`E0554`) | **No** (if unconditional) | 100% identical on nightly | Differs from unannotated (`f5cb4ffe...`) on nightly | **Incompatible with stable Rust production builds** (`error[E0554]: #![feature] may not be used on the stable release channel`) |
| **(c) External out-of-band spec files** | Pass (474 ms) | Pass (519 ms) | Pass (535 ms) | **No** | **100% identical** (including spans!) | **100% identical** (`05aae4cd...`) to unannotated & between verify/prod | Zero source edits, zero `cargo doc` impact, zero proc-macro overhead; **binding key cannot be raw `DefPathHash`** (see stability matrix below) |

#### `DefPathHash` Stability Audit for External Out-of-Band Spec Binding (`rustc 1.102.0-nightly`)

Basis: execution

| Perturbation relative to `base` (`-C metadata=aaa111`, `-C opt-level=0`) | `StableCrateId` | `Header::sum` `DefPathHash` | `add_hdr` `DefPathHash` | Stable? |
| --- | --- | --- | --- | --- |
| `base` (`-C metadata=aaa111`) | `1707321305678677836` | `Fingerprint(1707321305678677836, 14038059959124748882)` | `Fingerprint(1707321305678677836, 8278022790617047954)` | Unperturbed |
| Change `-C opt-level=0` -> `-C opt-level=3` (same `-C metadata=aaa111`) | `1707321305678677836` | `Fingerprint(1707321305678677836, 14038059959124748882)` | `Fingerprint(1707321305678677836, 8278022790617047954)` | **Yes** |
| Insert unrelated sibling function `pub fn unrelated_sibling()` before `Header` | `1707321305678677836` | `Fingerprint(1707321305678677836, 14038059959124748882)` | `Fingerprint(1707321305678677836, 8278022790617047954)` | **Yes** |
| Change `-C metadata=aaa111` -> `-C metadata=bbb222` (as Cargo does on feature/dep/Cargo changes) | `6208244208855715383` | `Fingerprint(6208244208855715383, 3345712107667658566)` | `Fingerprint(6208244208855715383, 347569113043012921)` | **No — BOTH 64-bit halves change** |
| Insert a prior `impl Header { pub fn extra(...) }` block before `impl Header { pub fn sum(...) }` | `1707321305678677836` | `Fingerprint(1707321305678677836, 13103685588334744290)` | `Fingerprint(1707321305678677836, 8278022790617047954)` | **No — inherent `impl` ordinal shifts local hash** |

Derived conclusion: Because Cargo computes `-C metadata` from feature flags, dependency hashes, and Cargo version—and `rustc` feeds `StableCrateId` into the root hash chain for both halves of `DefPathHash`—persisting raw `DefPathHash` values in external out-of-band spec files will break across builds and refactors. Out-of-band specs must key on `(crate_name, canonical item path, type/signature disambiguator)` and resolve to `DefPathHash` only within a single build session.

## Boundaries

- **Not examined:**
  - Non-Linux hosts (macOS / Windows) for proc-macro argv/environment inspection (e.g., `std::env::args()` works cross-platform inside in-process proc-macros even where `/proc/self/cmdline` does not exist, though only `/proc/self/cmdline` was executed here).
  - `zerocopy` integration tests under `tests/` (`--tests` across all integration test binaries) and `simd-nightly`/`float-nightly` feature combinations; only `--lib --features derive`, `--lib --features derive,alloc`, and `--test --lib --no-run --features derive,alloc` were diffed.
  - Non-`rust-lang/rust` build systems (e.g., Bazel / GN) that invoke `rustc` without Cargo's `CARGO_CFG_*` / `CARGO_ENCODED_RUSTFLAGS` forwarding.
- **Known not to apply:**
  - Claiming that dual-`cfg` post-expansion MIR equivalence gating prevents all split-personality build attacks is **false** (disproved by vectors **(b2)** and **(f)**): whenever verification and production differ in `RUSTC_WRAPPER`, `RUSTFLAGS` (`-Z mir-preserve-ub=yes`), `OUT_DIR`, or seccomp/sandbox observables, a malicious `build.rs` or proc-macro can feed identical clean MIR to both dual-`cfg` builds while emitting UB in production.
  - Claiming that `SVH` equality or raw `LocalDefIndex` equality holds across `--cfg anneal` when `#[cfg_attr(anneal, ...)]` is present is **false** (disproved on unmodified `google/zerocopy` `0.8.66` and synthetic probes).
  - Claiming that raw `DefPathHash` is a build-independent external spec key is **false** (disproved by `-C metadata` and inherent-`impl` perturbation probes).

## Evidence

- **Primary upstream subjects:**
  - `rust-lang/rust` `1.102.0-nightly` (`3ef0c22cdb86ac42dc6b8f0f1ec36857daa6f2a1`, LLVM `23.1.5`), `1.100.0` (`0ef1bc386059596dada8fb65b50425aab2ea637a`), `1.56.0` (`09c42c45858d5f3aedfa670698275303a3d19afa`).
  - `google/zerocopy` `0.8.66` (`d633d6be90c9699564b24e856b1d51b4bcbe8f47`): `build.rs:108-111`, `src/lib.rs:1012-1071`, `src/layout.rs:1868`, `src/util/macros.rs:845`.
- **Preserved support artifacts in this package:**
  - `support/mir_equiv_driver.rs` — `rustc_private` `RUSTC_WRAPPER` capturing `StableCrateId`, external `.rmeta` `SVH`s (`tcx.crate_hash`), `adt_type_ids` (`tcx.type_id_hash`), `DefPathHash`, `LocalDefIndex`, `promoted_mir`, `mono_items` (`tcx.collect_and_partition_mono_items`), raw and `DefIndex`-canonicalized MIR hashes, and `PlaceMention` / `UbChecks` / `Const` operand counts. Note: `tcx.crate_hash(LOCAL_CRATE)` panics in `after_analysis` (`crate_hash(LOCAL_CRATE) called before metadata encoding`), and Cargo `1.102` passes `-Z embed-metadata=no` so downstream SVH extraction must pass the `.rmeta` artifact to `--extern <crate>=<path>.rmeta`.
  - `support/adversarial_bypass_probes.py` — runnable harness reproducing all 6 bypass vectors `(a)`–`(f)` against static pre-expansion scans and dual-`cfg` MIR equivalence gating.
  - `support/zero_cfg_spec_probes.py` — runnable harness reproducing the `DefPathHash` stability matrix under `-C metadata`, `-C opt-level`, sibling insertion, and prior inherent `impl` insertion.
- **Observation date:** All executions were performed on `2026-12-12` on Linux `x86_64` (`Intel Xeon 2.60 GHz`).

## Revalidation

1. **Build the MIR capture driver** against the target nightly `rustc-dev` sysroot:
   ```bash
   SR="$(rustc +nightly --print sysroot)"
   rustc +nightly --edition=2024 -O \
     -L "dependency=${SR}/lib/rustlib/x86_64-unknown-linux-gnu/lib" \
     -C "link-arg=-Wl,--disable-new-dtags,-rpath,${SR}/lib" \
     -o /tmp/mir_equiv_driver support/mir_equiv_driver.rs
   ```
2. **Revalidate dual-`cfg` MIR equivalence on `google/zerocopy`:** Compile `google/zerocopy` (`--lib --features derive`) twice with `RUSTC_WRAPPER=/tmp/mir_equiv_driver`, `MIR_CAPTURE_CRATE=zerocopy`, and `RUSTFLAGS="-Z mir-opt-level=0 -Z mir-preserve-ub=yes"` (run 1) vs. adding `--cfg anneal -Z crate-attr=feature(register_tool) -Z crate-attr=register_tool(anneal)` (run 2). Confirm `canonical_mir_hash` matches on 100% of captured bodies while `local_def_index` diverges across the crate.
3. **Revalidate the adversarial bypass matrix and `DefPathHash` stability:**
   ```bash
   python3 support/adversarial_bypass_probes.py --driver /tmp/mir_equiv_driver
   python3 support/zero_cfg_spec_probes.py --driver /tmp/mir_equiv_driver
   ```
4. **Revalidate stable-channel rejection of `#![register_tool]`:** Compile a 2-line crate containing `#![feature(register_tool)] #![register_tool(anneal)]` with `rustc +stable --crate-type=lib` and confirm `error[E0554]` persists (if `register_tool` is ever stabilized upstream, re-evaluate alternative **(b2)**).
