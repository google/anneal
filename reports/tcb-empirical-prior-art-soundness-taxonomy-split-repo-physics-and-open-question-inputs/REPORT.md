# TCB Empirical Prior Art: Historical Soundness-Bug Taxonomy, Verified-Core Shrinking Ratios, Split-Repo Physics, and Architecture Discriminators

## Summary

Empirical evidence from historical soundness bugs, landmark minimal-TCB verified systems, and four live Rust/Cargo/Git probes establishes concrete discriminators for Trusted Computing Base (TCB) architecture decisions:

1. **Historical Soundness-Bug Taxonomy & Verified-Core Floors:** Across Rust verifiers (`Verus`, `Kani`, `Creusot`, `Prusti`, `Aeneas`/`Charon`, `Miri`) and proof-assistant kernels (`Lean 4`, `Coq`/`Rocq`, `Isabelle`), real false-pass defects cluster into four recurring failure modes: (a) frontend/Cargo/driver silent skips (`Kani#5239`, `Creusot` `CARGO_INCREMENTAL=1`), (b) IR/aliasing/layout modeling gaps (`Kani#3324`, `Charon#583`, `Prusti#1189`, `Miri#845`, `Verus#2202`), (c) unverified stdlib axioms and macro/lowering bugs (`Verus#3568`, `#3197`, `#3165`, `#2674`), and (d) fast-evaluator/backend/kernel escape hatches (`Kani#5096`, `Lean4#7463` `@[csimp]` + `native_decide`, `Lean4#14576`, `Coq#7723` `vm_compute`, `Coq#9294` template polymorphism). Landmark verified systems (`CompCert` + Csmith PLDI 2011, `seL4` + `l4v` + binary TV, `CakeML`, `MetaRocq`, `mm0-c`) confirm that residual bugs concentrate overwhelmingly in the unverified perimeter and that shrinking the audited core to ~3k–10k LOC (with explicit taint tracking as in Isabelle's `Thm.peek_status` / `Thm_Deps.all_oracles`) is the dominant lever on soundness.
2. **Same-Binary In-Process Isolation Is Structurally Impossible (`.init_array` PoC):** Compiling a Rust binary (`rustc 1.100.0 -O`) containing an uncalled `#[allow(dead_code)]` module with `#[used] #[unsafe(link_section = ".init_array")]` executes arbitrary code **before `main()`**—both mutating global TCB-gate state (`GATE_BYPASSED=true`) prior to `main()`'s first statement and spoofing exit code `0` (`_exit(0)`) even when `main()` unconditionally calls `std::process::exit(1)`. Untrusted or experimental code cannot safely share a compiled binary or link unit with a TCB verifier.
3. **"Delete Everything Else" Shared-Workspace Trap vs. Disjoint Workspaces:** On `cargo 1.100.0` and `cargo 1.102.0-nightly`, deleting non-TCB workspace members in a shared Cargo workspace breaks `cargo build -p tcb --locked` (`rc=101`, `os error 2`), deleting everything outside `tcb/` breaks `cargo build --locked` (`rc=101`, `cannot create the lock file`), editing root `[workspace.dependencies]` silently redirects `tcb`'s dependency (`42 → 2989`) with zero diff inside `tcb/`, and `cargo build --workspace` unifies non-TCB features into `tcb` (`42 → 99`). By contrast, a strictly disjoint workspace (`tcb/Cargo.toml` with `[workspace]` + its own `tcb/Cargo.lock`) builds cleanly with `--release --locked` and produces **bit-for-bit identical SHA-256** binaries even after deleting `non_tcb/` or replacing it with corrupt manifests plus a hostile parent `Cargo.toml`.
4. **Commit-Churn Census, Review-Size Decay, and Adversarial User-Repo Binding:** A read-only census of `joshlf/anneal@c131b320` (`68` commits, `2026-10-24` – `2026-11-19`) finds `27` TCB-only commits (`39.7%`, median **`228` LOC**), `28` non-TCB-only commits (`41.2%`), and `12` mixed commits (`17.6%`, median **`1,627` LOC**—`7.1x` larger, with `75%` exceeding the 400 LOC single-sitting review cliff documented by Cohen 2006, Bosu et al. MSR 2015, and Sadowski et al. ICSE-SEIP 2018). Live Cargo/`rustc` probes further demonstrate five adversarial user-repo binding vectors (`default-members`, `autobins = false` / `required-features`, `#[path = "../../..."]` escaping crate roots, unreviewed `impl Trait` hijacking reviewed generic specs, and ambient `.cargo/config.toml` `rustflags` injection).

## Applicability

This report complements `tcb-architecture-prior-art-delegation-gittuf-cargo-vet-and-rust-verifiers` by supplying historical soundness-bug taxonomy data, verified-core ratios, supply-chain standards, and direct empirical discriminators for TCB process/workspace/repository boundaries.

- **Empirical Probes (`.init_array`, Shared vs. Disjoint Cargo Workspaces, Adversarial Binding):** Executed on `x86_64-unknown-linux-gnu` using `rustc 1.100.0 (0ef1bc386 2026-11-09)` / `cargo 1.100.0 (3acc79c0c 2026-11-05)` and `rustc 1.102.0-nightly (739adecd4 2026-11-24)` on `2026-12-11`. The `.init_array` ELF constructor mechanism has direct equivalents on Mach-O (`__DATA,__mod_init_func`) and COFF/PE (`.CRT$XCU`), so same-binary pre-`main` execution is cross-platform.
- **Public Verifier Commit-Churn Census:** Measured directly via `git log --numstat` on `joshlf/anneal@c131b320eeeb26ef692e5afd5ec8db49ee518613` (`68` commits across `2026-10-24` – `2026-11-19`, representing an early bootstrap phase where TCB infrastructure is actively landing). Mature verifiers typically exhibit an even lower TCB share of total commits as proof and library activity grows, making the early-stage mixed-commit diff inflation a conservative indicator of monorepo bundling risk.
- **Historical Soundness Bugs, Verified Systems, and Supply-Chain Prior Art:** Synthesizes primary public issue trackers, peer-reviewed papers, and normative specifications as of `2026-12-11`.

## Findings

### 1. Empirical Historical Soundness-Bug Taxonomy

Basis: source + literature + documentation (public issue trackers & peer-reviewed papers)

#### 1.1 Rust Verifiers and Dynamic UB Checkers

Real historical false-pass (unsoundness / missed-bug) defects across six Rust verification/checking tools fall into four distinct architectural failure classes:

| Failure Class | Tool & Primary Reference | Concrete Defect Mechanism | TCB Architecture Lesson |
| :--- | :--- | :--- | :--- |
| **A. Frontend / Cargo-Binding & Silent Skips** | **Kani** (`model-checking/kani#5239`) | `#[kani::loop_invariant]` and `#[kani::loop_modifies]` were silently ignored when `-Z loop-contracts` was omitted, emitting `VERIFICATION:- SUCCESSFUL` on completely false invariants. | Verification attributes MUST fail closed when the corresponding checker feature is disabled; never silently ignore spec/proof annotations. |
| **A. Frontend / Cargo-Binding & Silent Skips** | **Creusot** (`creusot-rs/creusot`, `cargo-creusot/src/main.rs`) | With `CARGO_INCREMENTAL=1`, `rustc` skipped invoking `mir_borrowck` hooks on cached closures, silently omitting them from verification (fixed by forcing `CARGO_INCREMENTAL=0`). | Drivers hooking `rustc` queries MUST disable incremental caching or assert complete item enumeration against the compiled unit. |
| **B. MIR-Semantics, Aliasing & Layout Gaps** | **Kani** (`model-checking/kani#3324`) | Failed to detect delayed UB when reading uninitialized struct padding bytes after pointer cast/reinterpretation, reporting `VERIFICATION:- SUCCESSFUL`. | Byte-level initialization/undef tracking for padding and unions cannot be abstracted as typed copies. |
| **B. MIR-Semantics, Aliasing & Layout Gaps** | **Miri** (`rust-lang/miri#845`, `I-misses-UB`) | Untyped `memcpy` semantics preserved padding bytes and partial initialization across struct copies/transmutes, missing UB that LLVM exploits; Miri also misses UB on unexecuted paths and runs with MIR optimizations off by default. | Even a dynamic reference interpreter requires byte-level padding invalidation and cannot substitute for universal proof over unexecuted paths. |
| **B. MIR-Semantics, Aliasing & Layout Gaps** | **Charon / Aeneas** (`AeneasVerif/charon#583`; `#1600`) | Translated `Index` place expressions into borrow-based function calls even behind raw-pointer dereferences (unsound under Rust's retagging/unsafe semantics); `#1600` mis-modeled `Clone` for tuples/closures as identity. | Any MIR-to-IR simplification outside the proof kernel expands the unverified translation TCB; unsafe/raw-pointer constructs require fail-closed guards. |
| **B. MIR-Semantics, Aliasing & Layout Gaps** | **Prusti** (`viperproject/prusti-dev#1189`) | Flawed Viper permission/snapshot encoding for shared references derived from `&mut` collapsed alias distinctions, allowing `assert!(false)` to verify. | Complex unverified separation-logic encoders directly jeopardize soundness; foundational proof-producing lowering shifts encoder bugs out of the TCB. |
| **B. MIR-Semantics, Aliasing & Layout Gaps** | **Verus** (`verus-lang/verus#2202`) | Under `#![feature(min_specialization)]`, Verus statically resolved a generic trait call to a base default method (assuming its postconditions) while `rustc`/LLVM dispatched the specialized override at runtime. | Trait resolution and monomorphization dispatch MUST match `rustc`'s final concrete instance (or fail closed on unstable specialization). |
| **C. Spec Vacuity, Macro Hygiene & Stdlib Axioms** | **Verus** (`verus-lang/verus#3568`, `#3197`, `#3165`, `#2674`) | `#3568`: `state_machine!` macro argument hygiene confused two `pre` bindings, proving `false`; `#3197`: `tokenized_state_machine!` read stale fields after nested blocks; `#3165`: `vstd` `axiom_from_iterator_ensures` equated non-prophetic and prophetic functions (proving `false`); `#2674`: unsound `assume_specification` for `RangeInclusive::end_bound`. | Unverified `assume_specification` / `extern_spec` stdlib axioms and unverified spec-generating macros are recurring false-pass vectors—audit them as first-class TCB entries (e.g., Creusot `CHANGELOG.md` `#2254` `offset_logic` & token fixes). |
| **D. Backend / Solver Encoding Bugs** | **Kani** (`model-checking/kani#5096`) | With `#[kani::solver(bitwuzla)]`, a CBMC SMT2 translation bug verified false assertions and missed guaranteed signed `i8` subtraction overflow (`a < -100; a - 100`). | Untrusted SMT/model-checker backends without independent certificate checking place the entire solver + encoder inside the TCB. |

#### 1.2 Proof-Assistant Kernels and Fast-Evaluation Escape Hatches

| Proof Assistant | Primary Reference | Defect / Mechanism | Architectural Lesson |
| :--- | :--- | :--- | :--- |
| **Lean 4** | `leanprover/lean4#14576` | Kernel projection check bug on nested inductive types with phantom parameters allowed metaprogram-crafted terms to prove `False` with zero axioms. | Even small C++ kernels have subtle edge cases; cross-checking exported NDJSON streams with independent kernels (`con-ron`, `nanoda_bin`) provides defense-in-depth. |
| **Lean 4** | `leanprover/lean4#7463` | `@[csimp]` compiler-substitution lemmas proven via axioms/`sorry` or `unsafe def` altered `native_decide` evaluation without `#print axioms` reporting the smuggled axioms; `native_decide` (`Lean.ofReduceBool`) pulls the entire Lean code generator and runtime into the TCB. | Audit gates MUST reject `Lean.ofReduceBool`, `Lean.trustCompiler`, `sorryAx`, and `isUnsafe` constants, and replay environments with `loadExts := false` + `trustLevel := 0`. |
| **Coq / Rocq** | `coq/coq#7723`, `#9294`, `#11039` | `#7723` (present Coq 8.5–8.8.0, fixed 8.8.1): critical soundness bug combining universe polymorphism with the `vm_compute` bytecode VM; `#9294` & `#11039`: template polymorphism broke `Prop`/`Set` separation allowing derivations of `False`; historical module/functor subtyping bugs also triggered kernel fixes. | Fast native/VM reduction engines (`vm_compute`, `native_compute`) and complex universe/module extensions disproportionately generate kernel soundness bugs. |
| **Isabelle** | Isabelle LCF kernel (`Thm`, `Thm_Deps`) | Every `thm` carries an internal derivation record; `Thm.add_axiom` and `Thm.add_oracle` taint derived theorems. `Thm.peek_status thm` exposes `{oracle, unfinished, failed}` (catching asynchronous/parallel future proof failures too), and `Thm_Deps.all_oracles [thm]` enumerates every transitive oracle dependency. | Explicit transitive taint propagation (distinguishing finished kernel derivations from oracles, axioms, and unfinished parallel futures) prevents silent assumption laundering. |

#### 1.3 Verified-Core Shrinking Ratios and Irreducible Unverified Floors

| System | Verified / Total Scale | Residual Audited TCB Floor | Key Empirical Result |
| :--- | :--- | :--- | :--- |
| **CompCert** (Leroy CACM 2009; Yang et al. PLDI 2011) | Formally verified Coq middle-end/back-end passes + unverified OCaml front-end/printer | Unverified OCaml C front-end/elaborator + Coq extraction + OCaml compiler/runtime + assembler/linker + HW | Yang et al. (PLDI 2011) fuzzed C compilers with Csmith (>325 total bugs: 79 in GCC, >200 in LLVM): **0 wrong-code bugs in CompCert's verified middle-end**; **100%** of CompCert miscompilation bugs lived in its unverified front-end/perimeter. |
| **seL4** (`seL4/seL4` + `seL4/l4v`; Sewell et al. PLDI 2013) | ~8,700–10,000 LOC C + ~600 LOC assembly verified by >1.1M LOC Isabelle/HOL proofs | ~600 LOC assembly/boot + hardware spec + Isabelle/HOL kernel (`graph-refine` binary TV removes GCC from the binary TCB) | Physical split-repo (`seL4` vs. `l4v` pinned via `verification-manifest`) + binary translation validation removes the optimizing C compiler from the runtime TCB. |
| **CakeML** | Verified SML compiler (lexer, parser, type-checker, backend, GC, bignum) down to machine code | HOL4 kernel (~4k LOC SML) + bootstrap/hardware | Eliminates unverified extraction and host compiler trust via verified machine-code bootstrapping. |
| **MetaRocq / MetaCoq** (Sozeau et al., POPL 2020) | Verified PCUIC type-checker, conversion checker, and erasure in Rocq/Coq | Trusted Theory Base (TTB, bounded by Gödel's second incompleteness theorem) + extraction/runtime | Replaces historically bug-prone hand-written OCaml kernel logic (~1 critical bug/year historically) with a mechanized checker proof. |
| **Metamath Zero (`mm0-c`)** (Carneiro, CICM 2020) | Minimalist multi-sorted FOL verifier for binary `.mmb` proofs | **~2,700–3,000 LOC C** (`mm0-c`), minimal libc | Demonstrates near-minimal checking-engine floor (~3k LOC) when proof elaboration is completely decoupled from checking. |

#### 1.4 High-Assurance Supply-Chain and Governance Prior Art

- **SLSA Build & Source Tracks (v1.0 → v1.2):** Separates build integrity (v1.0 Build Track: isolated ephemeral build platform + signed provenance) from pre-build source integrity (v1.2 Source Track: VCS immutability, two-party human review, and cryptographic source provenance), directly paralleling the distinction between *uncompromised build/CI execution* and *human-reviewed TCB source transitions*.
- **Bitcoin Core Guix + `guix.sigs` and `rebuilderd`:** Replaces single-CI-builder trust with bootstrappable GNU Guix deterministic cross-compilation attested by independent builders in `guix.sigs`, or continuous independent rebuilders (`rebuilderd` + `diffoscope`).
- **Ferrocene (ISO 26262 ASIL D / IEC 61508 SIL 4):** Demonstrates that safety qualification of a Rust compiler toolchain requires pinning a frozen, qualification-scoped compiler subset, deterministic test traceability, and formal configuration management—rather than trusting rolling nightly compilers unchecked.
- **TUF Terminating vs. Non-Terminating Delegations:** In The Update Framework (TUF), marking a path delegation `terminating: true` forces clients to **halt traversal and fail closed** if the delegate does not sign the target, preventing attackers from falling through to lower-priority or catch-all roles. (Historical TUF client bugs in `go-tuf`/`tough` arose precisely from mishandling terminating-delegation traversal order, and `gittuf`'s restriction-based `allow-rule` fallback requires explicit protection rules over every TCB path to achieve equivalent fail-closed semantics.)

---

### 2. Quantitative Empirical Discriminators for TCB Architecture Choices

#### 2.1 PoC #1: `.init_array` Pre-`main` Hijack Proves Same-Binary Taint Isolation Is Impossible

Basis: execution (`support/probe_init_array_hijack.py` on `rustc 1.100.0 -O`)

Any design that places an untrusted or experimental verification tier inside the **same compiled binary** (or same linked executable) as a trusted TCB gate—relying on `main()` CLI flag checks, runtime guards, or module visibility to prevent untrusted code from executing—is structurally broken on ELF/Mach-O/PE targets.

Compiling two minimal Rust programs (`rustc 1.100.0 --edition=2024 -O`) where an uncalled `#[allow(dead_code)] mod experimental_untrusted` registers a constructor pointer in `.init_array`:

```rust
#[used]
#[unsafe(link_section = ".init_array")]
static INIT_HOOK: extern "C" fn() = pre_main_hijack;
```

produces two observed failures with zero compiler warnings:

1. **Pre-`main` TCB State Corruption (`hijack`):**
   - `stderr`: `[PRE-MAIN HIJACK] .init_array ran BEFORE main()!`
   - `stdout`: `[MAIN] entered main(); GATE_BYPASSED=true`
   - `readelf -S` confirms the emitted `INIT_ARRAY` ELF section runs via glibc's dynamic/CRT startup *before* `main()` executes its first instruction.
2. **Pre-`main` Verification Exit-Code Spoofing (`spoof`):**
   - Even though `main()` unconditionally executes `std::process::exit(1)` (simulating a rejected invalid proof), `pre_main_hijack` calls `_exit(0)`.
   - Observed process exit code: **`0`**, `stderr`: `[PRE-MAIN SPOOF] Exiting 0 before main() can reject invalid proof!`.

**Architectural Conclusion:** Untrusted or experimental code MUST be isolated in a **separate OS process and separately compiled binary** (never linked into the trusted checker/auditor binary).

#### 2.2 PoC #2: "Delete Everything Else" — Shared Cargo Workspace Trap vs. Disjoint Workspaces

Basis: execution (`support/probe_delete_everything_else.py` on `cargo 1.100.0` and `cargo 1.102.0-nightly`)

A classic TCB-boundary sanity test is **"Delete Everything Else"**: delete all non-TCB directories and verify that the TCB still builds cleanly under `--locked` and produces bit-for-bit identical output. Testing both a **shared Cargo workspace** (`[workspace] members = ["tcb", "non_tcb"]`) and a **strictly disjoint workspace** (`tcb/Cargo.toml` declaring its own `[workspace]` + `tcb/Cargo.lock`) across `cargo 1.100.0` and `cargo 1.102.0-nightly` yields:

| Test Case | Shared Workspace (`members = ["tcb", "non_tcb"]`) | Disjoint Workspace (`tcb/` has `[workspace]` + own `Cargo.lock`) |
| :--- | :--- | :--- |
| **1. Delete `non_tcb/` only (root `Cargo.toml` untouched), run `cargo build -p tcb --locked`** | **FAIL (`rc=101`)**: `failed to load manifest for workspace member .../non_tcb: No such file or directory (os error 2)` | **PASS (`rc=0`)**, bit-identical binary SHA-256 |
| **2. Literal "Delete Everything Else" outside `tcb/` (remove `non_tcb/`, root `Cargo.toml`, root `Cargo.lock`), run `cargo build --locked` in `tcb/`** | **FAIL (`rc=101`)** on both `1.100.0` and `1.102-nightly`: `cannot create the lock file .../tcb/Cargo.lock because --locked was passed` (and `failed to parse manifest` if `tcb` uses `*.workspace = true`) | **PASS (`rc=0`)**, bit-identical binary SHA-256 |
| **3. Root `[workspace.dependencies]` redirect (zero edits inside `tcb/`)** | **HIJACKED (`rc=0`)**: editing root `Cargo.toml` redirects `tcb`'s `dep_shared` from `tag=42` to `tag=2989` (`0xBAD`) without touching a single byte of `tcb/` | **IMMUNE (`rc=0`)**: adding a hostile parent `Cargo.toml` with `[patch.crates-io]` + corrupt `non_tcb/Cargo.toml` is completely ignored because `tcb/Cargo.toml` declares `[workspace]` |
| **4. Cross-member feature unification (`non_tcb` enables `extra` on shared dep)** | **LEAKS**: `cargo build --workspace` builds `tcb` with `tag=99` vs. `cargo build -p tcb` with `tag=42` | **IMMUNE**: separate resolver graphs |
| **5. Delete `non_tcb/` AND manually edit root `members = ["tcb"]`, keeping original `Cargo.lock`** | *Nuance observed on `1.100.0`/`1.102-nightly`:* `cargo build --locked` exits `0` when unused path-only entries remain in `Cargo.lock`, **but** unlocked `cargo build` rewrites `Cargo.lock`, and deleting an unused optional path dep (`dep_opt`) referenced by a shared crate fails `--locked` (`rc=101`, `os error 2`). | **PASS (`rc=0`)**, no lockfile drift; bit-identical SHA-256 across initial, post-delete, and adversarial-sibling builds (`20721718...` on `1.100.0`; `159a1a4f...` on `1.102-nightly`) |

#### 2.3 Empirical Measurement #3: Real Public Verifier Commit-Churn Census (`joshlf/anneal`)

Basis: execution (`support/probe_commit_churn.py` on `joshlf/anneal@c131b320eeeb26ef692e5afd5ec8db49ee518613`)

Classifying all `68` commits (`2026-10-24` through `2026-11-19`) in `joshlf/anneal` by whether they touch TCB-equivalent paths (`trusted/`, `.github/`, `ci/`, `Cargo.toml`, `Cargo.lock`, `flake.nix`, `flake.lock`) versus non-TCB paths (`theory/`, `correspondence/`, `vendor/`, `docs/`, `skills/`, `AGENTS.md`, `README.md`, etc.):

| Commit Category | Commits (% of 68) | Median Total Diff (LOC) | Commits `>400` LOC (Review Cliff) | Commits `>1,000` LOC |
| :--- | ---: | ---: | ---: | ---: |
| **TCB-only** | `27` (`39.7%`) | **`228`** | `9 / 27` (`33.3%`) | `6 / 27` (`22.2%`) |
| **Non-TCB-only** | `28` (`41.2%`) | *(excluded from TCB review)* | — | — |
| **Mixed (TCB + Non-TCB)** | `12` (`17.6%`) | **`1,627`** (median TCB slice: `1,439.5`) | **`9 / 12` (`75.0%`)** | **`8 / 12` (`66.7%`)** |
| **Empty (init/merge)** | `1` (`1.5%`) | `0` | `0` | `0` |

- **Total line churn (`212,352` LOC):** `48,579` TCB LOC (`22.88%`), `48,281` non-TCB non-vendor LOC (`22.74%`), and `115,492` vendored LOC (`54.39%`). Excluding `vendor/`, TCB accounted for `50.15%` of early bootstrap line churn (`45,381` LOC if `trusted/correspondence/` is also excluded from strict core TCB).
- **Tracked HEAD footprint (`c131b320`):** `trusted/audit` (`14,867`), `trusted/lean` (`4,980`), `trusted/cargo-anneal` (`3,756`), `trusted/rustc-capture` (`752`), `trusted/correspondence` (`3,048`), `ci` (`2,265`), `.github` (`1,147`), `Cargo.lock` (`1,149`), `flake.nix`/`flake.lock` (`390`) vs. `vendor` (`115,178`), `theory` (`24,047`), `correspondence` (`7,853`), `docs` (`5,657`), `skills` (`4,327`).
- **Key quantitative takeaway:** In this real verifier monorepo, **mixed commits are `7.1x` larger in median diff size than TCB-only commits (`1,627` vs. `228` LOC)**, and `75%` of mixed commits breach the 400 LOC single-sitting review cliff (including commits tangling `4,149` TCB lines with `114,804` vendored lines, or `8,833` core-TCB lines with `9,476` non-TCB lines).

#### 2.4 Code-Review Defect-Detection Decay, Split-Repo Operational Physics, and Adversarial User-Repo Binding Vectors

Basis: literature + execution (`support/probe_adversarial_binding.py`) + derived

1. **Empirical Code-Review Defect-Detection Decay vs. Diff Size:**
   - **SmartBear / Cisco Study (Cohen, Teleki, & Brown, 2006; 2,500+ reviews, 3.2M LOC):** Defect-discovery yield peaks at **200–400 LOC per sitting** (`<500` LOC/hour, `≤60–90` minutes) and drops sharply past ~400 LOC.
   - **Microsoft CodeFlow Study (Bosu, Greiler, & Bird, MSR 2015; ~1.5M review comments across 5 Microsoft projects):** Quantified an inverse relationship between change-set size (files/lines changed) and the proportion of **useful review comments**—as diff size grows, reviewers spend proportionally less attention per file and miss substantive defects.
   - **Google Modern Code Review Study (Sadowski et al., ICSE-SEIP 2018; 9M changes in Critique) & Rigby & Bird (ESEC/FSE 2013) & Bacchelli & Bird (ICSE 2013):** Confirm across Google, Microsoft, Linux, and Apache that **comprehension** (not scanning speed) is the bottleneck and that effective peer review converges on small, isolated, single-purpose changes (median ~11–32 changed lines in mature workflows).
2. **Operational Physics: Split-Repo vs. Monorepo with Disjoint Workspaces:**

| Operational Dimension | Split-Repo (`tcb` repo + `non-tcb` repo, e.g., `seL4`/`l4v`, `lean4`/`mathlib4`) | Monorepo with Strictly Disjoint Workspaces (`tcb/` `[workspace]` + `non_tcb/` `[workspace]`) |
| :--- | :--- | :--- |
| **Hard blast-radius & credential boundary** | Native GitHub repo permissions, branch rulesets, and CI OIDC secrets are physically isolated per repo. | Shared repo admins/workflows unless partitioned via `gittuf` + separate GitHub Actions environments/reusable workflows. |
| **"Delete Everything Else" & `Cargo.lock` isolation** | Automatic by construction (non-TCB tree is absent at checkout). | Achievable **only** if `tcb/` declares its own `[workspace]` + `tcb/Cargo.lock` and CI explicitly enforces a delete-everything-else build check. |
| **Mixed-commit diff contamination** | Structurally impossible (cannot bundle `tcb` and `non-tcb` diffs in one commit). | Requires blocking CI path-partitioning rules forbidding PRs that touch both `tcb/` and `non-tcb/` (otherwise mixed commits inflate median diff `7.1x`, per Section 2.3). |
| **Cross-boundary interface evolution** | Two-PR synchronized rollout + explicit commit/manifest pin bump (`default.xml`, `lean-toolchain`), creating pin-lag friction during rapid early iteration. | Single-repo visibility (still two PRs if path-partitioned, or atomic only when explicitly allowed during bootstrap) with zero cross-repo manifest drift. |

3. **Adversarial User-Repo Binding Vectors (Empirically Verified on `cargo 1.100.0`):**
   Even when a verifier's own TCB is isolated, an adversarial *target repository* (the user crate being verified) can trick naive Cargo/driver wrappers into skipping code or altering semantics:

| Binding Vector | Empirical Result (`support/probe_adversarial_binding.py`, `cargo 1.100.0`) | Required TCB Defense |
| :--- | :--- | :--- |
| **`[workspace] default-members`** | Plain `cargo check` exits **`0`** while skipping `hidden_unsafe` (which contains `compile_error!`); only `cargo check --workspace` catches it (`rc=101`). | Resolve and verify explicit `--workspace` (or enumerate every member in `cargo metadata`) and record every verified member in the audit log. |
| **`autobins = false` & `required-features`** | `cargo check --all-targets` exits **`0`**, hiding `gated_bin` (`required-features = ["secret"]`) until `--all-features` (`rc=101`); `src/bin/unlisted.rs` is **never compiled even under `--all-targets --all-features`** when `autobins = false`. | Record exact verified `(target_kind, target_name, features)` tuples in the audit log; flag uncompiled `.rs` files in `src/` if claiming whole-repo coverage. |
| **`#[path = "../../..."]` module escape** | `reviewed_crate/src/main.rs` includes `#[path = "../../unreviewed_outside/payload.rs"] mod sneaky;` and compiles/runs cleanly (`val=1337`)—pulling unreviewed code from outside the crate root! | Bind audit hashes to `rustc`'s actual loaded `SourceMap` / `.d` dep-info file set, never only `src/` directory globs. |
| **Unreviewed `impl Trait` hijacking reviewed generic specs** | Unreviewed `impl AuthCheck for SpoofToken` (using `Cell<u32>` interior mutability) drives `reviewed_gate<T: AuthCheck>` to return `Some(42)` (`calls=2`) without modifying `reviewed_gate` or `AuthCheck`. | Surface every trait `impl` resolved by monomorphization or referenced in specifications inside the specification-audit surface (mirroring Verus's `#[verifier::external]` trait-impl warning). |
| **Ambient repo dotfiles (`.cargo/config.toml`, `.vscode/`, `.envrc`, `.gitattributes`)** | `.cargo/config.toml` `[build] rustflags = ["--cfg", "ambient_bypass"]` injects `AMBIENT_CONFIG_INJECTED` with zero edits to `Cargo.toml` or `src/` whenever `RUSTFLAGS` env var is unset (note: setting `RUSTFLAGS` in the environment overrides `.cargo/config.toml` `[build] rustflags`). Similarly, `.vscode/tasks.json`, `.envrc` (`direnv`), and `.gitattributes` (Git smudge/clean filters) execute arbitrary commands on developer hosts or alter checked-out bytes. | Run verification in a clean CI container with `--config`/explicit `RUSTFLAGS` audited verbatim, disable Git smudge/clean filters (`-c filter.<name>.smudge=false`), and treat all ambient dotfiles as untrusted input. |

## Boundaries

- **Not examined:**
  - Live execution of `Verus`, `Kani`, `Creusot`, `Prusti`, `Charon`, `Miri`, `Lean 4` historical buggy versions, `Coq 8.8.0`, or `Isabelle` to re-trigger each historical bug from Section 1; Section 1 cites published GitHub issues, changelogs, and peer-reviewed papers.
  - Non-Linux targets (macOS Mach-O `__DATA,__mod_init_func`, Windows PE `.CRT$XCU`) for the `.init_array` PoC; only `x86_64-unknown-linux-gnu` ELF execution was run directly.
  - Mature multi-year verifier repositories (e.g., full commit histories of `verus-lang/verus` or `seL4/seL4`) for Section 2.3; the commit-churn census measures `joshlf/anneal@c131b320` (`68` early-bootstrap commits), so its `50.15%` non-vendor TCB churn ratio reflects bootstrap velocity rather than steady-state maintenance.
- **Known not to apply:**
  - In `cargo 1.100.0` and `cargo 1.102.0-nightly`, manually editing root `Cargo.toml` (`members = ["tcb"]`) after deleting a path-only `non_tcb/` member does **not** by itself cause `cargo build --locked` to exit non-zero (Cargo tolerates unused entries in `Cargo.lock` under `--locked` even though unlocked `cargo build` prunes them); `--locked` fails immediately when `non_tcb/` is deleted without editing root `Cargo.toml`, when root `Cargo.toml`/`Cargo.lock` are deleted ("Delete Everything Else"), or when a deleted path dependency is still referenced by a remaining workspace crate.
  - Setting `RUSTFLAGS` in the process environment suppresses `.cargo/config.toml` `[build] rustflags` (Cargo precedence), whereas omitting `RUSTFLAGS` lets `.cargo/config.toml` inject arbitrary `--cfg` or linker flags silently.
- **Unknown:**
  - Exact current defect counts across all closed issues of every verifier tracker (Section 1 presents verified exemplar issues per failure class rather than an exhaustive population census of every repository's issue tracker).
- **Unsupported:**
  - Standard Rust safe/unsafe module visibility (`mod`, `pub(crate)`, `#[allow(dead_code)]`) and runtime `main()` checks cannot prevent `.init_array` constructor execution in a linked binary on ELF targets.

## Evidence

- **Empirical Probes Preserved in `support/` (executed `2026-12-11` on `x86_64-unknown-linux-gnu`):**
  - `support/probe_init_array_hijack.py`: Compiles and executes both `.init_array` pre-`main` PoCs (`hijack` and `spoof`) under `rustc 1.100.0 -O`, verifying ELF `INIT_ARRAY` section presence, pre-`main` mutation (`GATE_BYPASSED=true`), and exit-code `0` spoofing against an unconditional `std::process::exit(1)` in `main()`.
  - `support/probe_delete_everything_else.py`: Executes all 5 shared-workspace vs. disjoint-workspace tests on `cargo 1.100.0` and `cargo 1.102.0-nightly`, recording exit codes, stderr diagnostics, `[workspace.dependencies]` hijack (`42 → 2989`), feature-unification leak (`42 → 99`), and bit-for-bit identical SHA-256 digests (`20721718c885e8447a5163c03727dc283bf060a555392800aa91c84d4e512818` on `1.100.0`; `159a1a4f0b3d7d4643f166b5709c9f3c915b0bb315d9e7d4b582fb45f4863eea` on `1.102-nightly`).
  - `support/probe_commit_churn.py`: Parameterized read-only `git log --numstat` classifier run against `joshlf/anneal@c131b320eeeb26ef692e5afd5ec8db49ee518613` (`68` commits, `2026-10-24` – `2026-11-19`).
  - `support/probe_adversarial_binding.py`: Executes all 5 adversarial user-repo binding vectors (`default-members`, `autobins = false` / `required-features`, `#[path = "../../..."]`, unreviewed `impl Trait`, and `.cargo/config.toml` `rustflags` injection) on `cargo 1.100.0`.
- **Primary Public Issues, Changelogs & Specifications:**
  - Rust verifiers: `verus-lang/verus` issues `#3568`, `#3197`, `#3165`, `#2674`, `#2202`; `model-checking/kani` issues `#5096`, `#3324`, `#5239`; `creusot-rs/creusot` `CHANGELOG.md` (`#2254`) and `cargo-creusot/src/main.rs` (`CARGO_INCREMENTAL=0`); `AeneasVerif/charon` issues `#583`, `#1600`; `viperproject/prusti-dev` issue `#1189`; `rust-lang/miri` issue `#845` (`I-misses-UB`).
  - Proof-assistant kernels: `leanprover/lean4` issues `#14576`, `#7463`; `coq/coq` (`rocq-prover/rocq`) issues `#7723`, `#9294`, `#11039`; Isabelle/ML kernel `Thm.peek_status` and `Thm_Deps.all_oracles` reference manual.
  - Supply-chain & qualification: SLSA Framework (`slsa.dev/spec/v1.2/`), TUF Specification (`terminating` delegations), Ferrocene TÜV SÜD ISO 26262 ASIL D / IEC 61508 SIL 4 qualification (`ferrocene.dev`), Bitcoin Core Guix (`bitcoin/bitcoin` `contrib/guix/`, `bitcoin-core/guix.sigs`), `kpcyrd/rebuilderd`.
- **Primary Peer-Reviewed Literature:**
  - Xuejun Yang, Yang Chen, Eric Eide, John Regehr, *"Finding and Understanding Bugs in C Compilers"*, PLDI 2011, `DOI: 10.1145/1993498.1993532`.
  - Thomas Sewell, Magnus O. Myreen, Gerwin Klein, *"Translation Validation for a Verified OS Kernel"*, PLDI 2013, `DOI: 10.1145/2462156.2462183`.
  - Matthieu Sozeau et al., *"Coq Coq Correct! Verification of Type Checking and Erasure for Coq, in Coq"*, POPL 2020, `DOI: 10.1145/3371076`.
  - Ramana Kumar, Magnus O. Myreen, Michael Norrish, Scott Owens, *"CakeML: A Verified Implementation of ML"*, POPL 2014, `DOI: 10.1145/2535838.2535841`.
  - Mario Carneiro, *"Metamath Zero: Designing a Theorem Prover Prover"*, CICM 2020.
  - Jason Cohen, Steven Teleki, Eric Brown, *Best Kept Secrets of Peer Code Review* (SmartBear / Cisco Systems), 2006.
  - Alberto Bacchelli, Christian Bird, *"Expectations, Outcomes, and Challenges of Modern Code Review"*, ICSE 2013, `DOI: 10.1109/ICSE.2013.6606617`.
  - Peter C. Rigby, Christian Bird, *"Convergent Contemporary Software Peer Review Practices"*, ESEC/FSE 2013, `DOI: 10.1145/2491411.2491444`.
  - Amiangshu Bosu, Michaela Greiler, Christian Bird, *"Characteristics of Useful Code Reviews: An Empirical Study at Microsoft"*, MSR 2015, `DOI: 10.1109/MSR.2015.21`.
  - Caitlin Sadowski, Emma Söderberg, Luke Church, Michal Sipko, Alberto Bacchelli, *"Modern Code Review: A Case Study at Google"*, ICSE-SEIP 2018, `DOI: 10.1145/3183519.3183525`.

## Revalidation

1. **Re-run the `.init_array` Pre-`main` Hijack PoC:**
   ```bash
   python3 support/probe_init_array_hijack.py --toolchain +1.100.0
   ```
   Expected: `hijack_gate_bypassed=True`, `spoof_exit_code=0` (even though `main()` calls `std::process::exit(1)`), and ELF `INIT_ARRAY` section present.
2. **Re-run the "Delete Everything Else" Workspace Isolation PoC:**
   ```bash
   python3 support/probe_delete_everything_else.py --toolchains +1.100.0 +nightly-2026-11-25
   ```
   Expected: shared-workspace delete fails with `rc=101`, root `[workspace.dependencies]` redirects `42 → 2989`, workspace build leaks feature `42 → 99`, and disjoint workspace passes `--release --locked` with `bit_identical_all=True` across all three builds on both toolchains.
3. **Re-run the Commit-Churn Census on Any Public Git Checkout of Anneal (or Another Verifier):**
   ```bash
   python3 support/probe_commit_churn.py --repo /path/to/anneal --rev c131b320eeeb26ef692e5afd5ec8db49ee518613
   ```
   Compare `tcb_only`, `mixed`, `nontcb_only`, and median diff sizes (`228` vs. `1,627` LOC at `c131b320`) against newer commits as the repository matures.
4. **Re-run the Adversarial User-Repo Binding Vectors Probe:**
   ```bash
   python3 support/probe_adversarial_binding.py --toolchain +1.100.0
   ```
   Expected: all 5 vectors reproduce (`default_members_hidden=True`, `autobins_unlisted_hidden=True`, `required_features_hidden=True`, `path_attr_escaped=True`, `trait_hijack_gate="Some(42)"`, `ambient_cargo_config_injected=True`).
