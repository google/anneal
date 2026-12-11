# Compositional Multi-Crate Verification, Cross-Crate Trust Boundaries, and General Framework Certificate Primitives

## Summary

Extending a single-crate MIR verifier to multi-crate Rust workspaces and to general verification backends beyond Lean 4 exposes four concrete architectural constraints verified empirically on `rustc 1.102.0-nightly`, `rustc 1.100.0`, and Lean `v4.35.0`:

1. **Cross-Crate `rustc` Identity vs. Metadata Encoding:** Across eight compilation mutations of an upstream crate (`crate_a`), `rustc`'s `StableCrateId` (`tcx.stable_crate_id`) remains invariant under `RUSTFLAGS`, `--cfg`, and `unsafe` body edits (changing only under `-C metadata`), whereas `rustc`'s 128-bit Strict Version Hash (`Svh`, `tcx.crate_hash`) changes on *every* tested mutation—including edits to non-inline, non-generic `unsafe fn` bodies whose MIR is not exported—and causes downstream `rustc` to reject `.rlib` substitution with `E0460`. However, `Svh` is a non-cryptographic `Fingerprint` unavailable for `LOCAL_CRATE` during `after_analysis` (panicking with `crate_hash(LOCAL_CRATE) called before metadata encoding`), and `tcx.mir_drops_elaborated_and_const_checked` is statically restricted to `LocalDefId` (`E0277`), while `tcx.is_mir_available` for external items defaults to `false` on non-inline/non-generic functions at `opt-level=0`. Meanwhile, Cargo workspace feature unification silently compiles `crate_a` with `F1 ∪ F2` under `--workspace` rather than `F1` under `-p crate_b`, invalidating standalone single-feature certificates.
2. **Minimal Compositional Linking Hooks:** Drawing on CompCertO open-module rely/guarantee simulation conventions, Verus crate-level `.vir` metadata, and Creusot `extern_spec!` mappings, multi-crate verification fits onto `joshlf/anneal@c131b320` (`Trusted/MirAst.lean` + `Trusted/MirSemantics.lean`) without redesigning the core TCB by adding: (a) `CallTarget.external` + an `ExternalContracts` rely/guarantee predicate table in `MirSemantics`, (b) an `external_crate_dependencies` audit-log array binding `(crate_name, stable_crate_id, svh, rlib_sha256, cargo_features, rustflags_digest, spec_digest, certificate_digest | "trusted_waiver")`, and (c) an NDJSON compositional certificate linking envelope.
3. **Anti-Vacuity Witnesses and Downstream Preservation Boundaries:** A Lean `v4.35.0` kernel check (and `#print axioms`) accepts `False → (0 = 1)`, uninhabited preconditions (`x < 5 ∧ x > 10 → 0 = 1`), and empty-set quantification (`∀ x ∈ [], x = x + 1`) with zero or only standard axioms (`propext`, `Quot.sound`); catching silent vacuity without bloating the kernel requires pairing functional claims with positive-inhabitation witnesses (`∃ x, Pre x ∧ Realistic x`) and out-of-TCB guard-mutation canaries. Downstream of MIR, live `rustc 1.100.0` probes show LLVM Dead-Store Elimination (`-C opt-level=2`) completely erasing a plain secret-zeroizing loop (0 stores vs. 32 volatile stores + `#MEMBARRIER`) and linker `-Wl,--wrap=verified_add_one` silently hijacking an unmangled call (`42` → `0xDEADBEEF`) with zero MIR changes—requiring audit logs to separate IR-level from final-binary trust boundaries and admit translation-validation plugins (`seL4` `graph-refine`, CompCert validated passes, Alive2).
4. **Certificate-Checker Diversity and Minimal Outer-Gate Envelope:** Comparing independent checkers across SAT (DRAT/LRAT/FRAT: `lrat-check`, CakeML-verified `cake_lpr`, Lean `Std.Sat.LRAT` / `bv_decide` with `Lean.ofReduceBool`), SMT (Alethe: Rust `Carcara`, `lean-smt`; `cvc5` CPC / `Ethos`), and foundational logics (`mm0-c`, Dedukti `kontroli`/`kocheck`, Rocq `coqchk`, HOL Light / `Candle`, Lean 4 NDJSON `con-ron` / `nanoda_bin` / `lean4checker`) isolates a minimal five-field tool-agnostic outer-gate envelope: `(input_digest, claim_spec_digest, checker_id, certificate_stream, audit_log)`.

## Applicability

This report builds on—rather than repeating—the operational single-verifier audit, `gittuf`/`cargo-vet` delegation, and Cargo crate-footprint analysis in `tcb-architecture-prior-art-delegation-gittuf-cargo-vet-and-rust-verifiers`.

- **Cross-Crate `rustc_private` and Cargo Probes:** Executed on `x86_64-unknown-linux-gnu` using `rustc 1.102.0-nightly (739adecd4 2026-11-24)` (with `rustc-dev` / `librustc_driver` `compiler_entrypoint`) and `rustc 1.100.0 (0ef1bc386 2026-11-09)` / `cargo 1.100.0 (3acc79c0c 2026-11-05)` on `2026-12-11`. Internal `rustc_private` query signatures (`rustc_driver::compiler_entrypoint`, `tcx.crate_hash`, `tcx.mir_drops_elaborated_and_const_checked`) are compiler-internal and vary across nightly releases; the underlying architectural invariants (local-only pre-optimization MIR, SVH-based `.rlib` staleness checking, Cargo feature unification) hold broadly across modern Rust/Cargo releases using resolver v2.
- **Anti-Vacuity Lean Probe:** Executed on Lean `v4.35.0` (`eb6cafb7290e8bd5f2937522d8d804f58f02bafc`, `x86_64-unknown-linux-gnu`) on `2026-12-11`. The logical behavior of vacuous implication and empty-list quantification applies to any dependent type theory or higher-order logic.
- **Downstream Optimizer & Linker Probes:** Executed on `rustc 1.100.0` (`x86_64-unknown-linux-gnu`, GNU/ELF linker supporting `--wrap`) on `2026-12-11`. Exact emitted assembly varies by LLVM version, optimization level, and target ISA; linker symbol-interposition mechanisms exist on ELF (`--wrap`, `LD_PRELOAD`, symbol precedence), Mach-O (`-alias`/interposing), and COFF/PE.
- **Anneal MIR Interface Mapping:** Grounded in direct source inspection of `joshlf/anneal@c131b320eeeb26ef692e5afd5ec8db49ee518613` (`trusted/lean/Trusted/MirAst.lean` and `trusted/lean/Trusted/MirSemantics.lean`).
- **Certificate-Checker Comparative Matrix:** Synthesizes primary-source papers, documentation, and upstream project architectures across SAT, SMT, and foundational proof checkers as of `2026-12-11`; exact LOC and throughput figures vary across upstream revisions and benchmark suites.

## Findings

### 1. Cross-Crate `rustc` Identity, MIR Availability, `.rlib` Substitution, and Cargo Feature Unification

Basis: execution (`support/probe_multicrate_svh.py`) + source

#### 1.1 Empirical `rustc_private` Matrix (`rustc 1.102.0-nightly`)

Compiling a two-crate pair (`crate_a` library with 7 representative functions + `crate_b` consumer inspected via a `rustc_private` `Callbacks::after_analysis` driver) across 8 compilation configurations yields four structural constraints for multi-crate verification:

| Scenario (`crate_a` compilation) | `StableCrateId(crate_a)` | `Svh = crate_hash(crate_a)` (`Fingerprint`) | `DefPathHash` changed? | `is_mir_available` (`plain`, `inline`, `generic`, `const`, `unsafe_plain`, `unsafe_inline`, `feature_sensitive`) | `rustc` `.rlib` swap into `crate_c` (`crate_b` built against `s1`) |
| :--- | :--- | :--- | :--- | :--- | :--- |
| `s1_baseline` (`-C overflow-checks=on -C opt-level=0`) | `11929625091197906914` | `(18311355546688361714, 5083413083191100268)` | *(baseline)* | `F, T(2), T(1), F, F, T(3), F` | **PASS** (control, `stdout=8`) |
| `s2_rustflags_overflow_off` (`-C overflow-checks=off`) | `11929625091197906914` *(same)* | `(1439252275198421289, 17703576599772037762)` *(changed)* | No | `F, T(1), T(1), F, F, T(3), F` (`inline_fn` drops panic BB: `2 → 1`) | **REJECT (`E0460`)** |
| `s3_rustflags_opt3` (`-C opt-level=3`) | `11929625091197906914` *(same)* | `(8103276635918278850, 12517417666071000168)` *(changed)* | No | **`T(2), T(2), T(1), T(2), T(1), T(1), T(1)`** (all 7 exported!) | **REJECT (`E0460`)** |
| `s4_cfg_feature_extra` (`--cfg feature="extra"`) | `11929625091197906914` *(same)* | `(4739705795643357738, 10850522700041285389)` *(changed)* | No (existing); `+feature_gated` added | `F, T(2), T(1), F, F, T(3), F` | **REJECT (`E0460`)** |
| `s5_unsafe_plain_body_edit` (edit non-inline `unsafe_plain` body) | `11929625091197906914` *(same)* | `(104459457624164904, 11739552634815273367)` *(changed)* | No | `F, T(2), T(1), F, F, T(3), F` | **REJECT (`E0460`)** |
| `s5b_unsafe_inline_body_edit` (edit `#[inline] unsafe_inline` body) | `11929625091197906914` *(same)* | `(18224367809222342058, 9462133543706125643)` *(changed)* | No | `F, T(2), T(1), F, F, T(4), F` (`unsafe_inline` BBs `3 → 4`) | **REJECT (`E0460`)** |
| `s6_metadata_change` (`-C metadata=alt123`) | **`377686510463047785`** *(changed)* | `(15399333121619935730, 12337019090117162721)` *(changed)* | **Yes (all items)** | `F, T(2), T(1), F, F, T(3), F` | *(not swapped; distinct `StableCrateId`)* |
| `s7_always_encode_mir` (`-Z always-encode-mir=yes`) | `11929625091197906914` *(same)* | `(6681690922789486429, 12794661373709263932)` *(changed)* | No | **`T(2), T(2), T(1), T(2), T(3), T(3), T(2)`** (all 7 exported!) | *(distinct `Svh`)* |

*(Numbers in parentheses beside `T(...)` denote `tcx.optimized_mir(def_id).basic_blocks.len()`.)*

Five concrete invariants follow directly from these measurements:

1. **`StableCrateId` and `DefPathHash` Identify Slots, Not Compiled Semantics:** `DefPathHash` embeds `StableCrateId` in its upper 64 bits and hashes the item's path inside the crate. Neither changes when `RUSTFLAGS` (`-C overflow-checks=off`, `-C opt-level=3`), `--cfg` flags, or `unsafe` function bodies change. Binding a cross-crate certificate solely to `(crate_name, version, def_path_hash)` is therefore unsound against flag, feature, or body drift.
2. **`Svh` Detects Non-Malicious Body/Flag/Cfg Drift Inside `rustc`, Including Unexported `unsafe` Bodies, but Is Neither Cryptographic Nor Available Pre-Metadata:** Even when `unsafe_plain` has `is_mir_available = false`, editing its body changes `crate_a`'s `Svh`, and attempting to compile downstream `crate_c` against `crate_b` (built against `s1`) plus any mutated `libcrate_a.rlib` (`s2`, `s3`, `s4`, `s5`, `s5b`) fails with `error[E0460]: found possibly newer version of crate crate_a which crate_b depends on`. However:
   - Calling `tcx.crate_hash(LOCAL_CRATE)` inside `Callbacks::after_analysis` panics (`crate_hash(LOCAL_CRATE) called before metadata encoding` in `compiler/rustc_middle/src/hir/map.rs:1199`), so a crate's own `Svh` can only be recorded after metadata encoding (or alongside the post-build `.rlib`/`.rmeta` SHA-256 digest).
   - `Svh` is a 128-bit non-cryptographic `StableHasher` `Fingerprint`, not a collision-resistant cryptographic hash; adversarial `.rlib` substitution after `rustc` invocation (for example, directly at the native linker `ld` step) bypasses `rustc`'s `E0460` check completely. Certificates therefore MUST bind *both* `Svh` (for `rustc` graph coherence) and a cryptographic SHA-256 digest of the `.rlib`/`.rmeta` (and final linked inputs).
3. **Pre-Optimization Elaborated MIR Is Statically Local-Only (`E0277`):** Attempting to call `tcx.mir_drops_elaborated_and_const_checked(def_id)` with an external `DefId` fails to compile with `error[E0277]: the trait bound rustc_span::def_id::DefId: IntoQueryKey<LocalDefId> is not satisfied` (`compiler/rustc_middle/src/queries.rs:664`). External crates expose *only* `optimized_mir(def_id)` when `is_mir_available(def_id)` is `true`—and at `opt-level=0`, `is_mir_available` is `false` for non-inline, non-generic functions (`plain_fn`, `const_fn`, `unsafe_plain`, `feature_sensitive`) unless upstream was compiled with `-C opt-level=3` or `-Z always-encode-mir=yes`. Even when `optimized_mir` *is* present, it has already undergone upstream MIR optimizations (`s3_rustflags_opt3` collapses `unsafe_plain` and `unsafe_inline` from 3 basic blocks to 1; `s2_rustflags_overflow_off` deletes `inline_fn`'s overflow-check block).
4. **Cargo Feature Unification Invalidates Standalone Certificates (`F1` vs. `F1 ∪ F2`):** In a 3-crate Cargo workspace (`crate_b` depends on `crate_a` with `features = ["f1"]`; sibling `crate_c` depends on `crate_a` with `features = ["f2"]`), observed execution on `cargo 1.100.0` and `cargo 1.102.0-nightly --unit-graph` shows:
   - `cargo build -p crate_b` compiles `crate_a` with `features = ["f1"]` → `crate_b` prints `b_out=11`.
   - `cargo build --workspace` unifies features across workspace members and compiles `crate_a` with `features = ["f1", "f2"]` → the *exact same* `crate_b` binary now prints `b_out=111`!
   - Therefore, a verification certificate proved for `crate_a(F1)` is **invalid** for a downstream build whose resolved Cargo unit graph compiles `crate_a(F1 ∪ F2)`. Certificate lookup MUST key on the exact resolved `(package_id, target_triple, features_sorted, rustflags_digest, svh, rlib_sha256)` tuple from the concrete compilation unit.

---

### 2. Compositional Certificate Linking: Prior Art and Minimal TCB Interfaces

Basis: literature + source (`joshlf/anneal@c131b320`) + derived

#### 2.1 Prior Art Comparison

| System | Cross-Unit Boundary Mechanism | What Flows Across Crate / Module Boundaries | Trust & Invalidation Coupling |
| :--- | :--- | :--- | :--- |
| **CompCertO** (Koenig & Shao, PLDI 2021) | Open-module simulation conventions $\mathbb{R} \twoheadrightarrow \mathbb{S}$ over call/return interaction traces | Formal rely/guarantee interface invariants at external call and return events (abstracting internal memory frames) | Sound vertical + horizontal linking theorem: if module $M_1$ refines $S_1$ under $\mathbb{R}$ and $M_2$ refines $S_2$ under $\mathbb{R}$, then $M_1 \oplus M_2$ refines $S_1 \oplus S_2$ without whole-program re-verification. |
| **Verus** (`verus-lang/verus`) | Cargo package metadata (`[package.metadata.verus]`) + serialized crate-level VIR (`.vir`) artifacts | Exported `spec`/`proof` definitions and `requires`/`ensures` contracts of upstream verified crates (`vstd`, library crates) | Downstream crate trusts upstream contracts without re-solving upstream bodies; requires exact crate/feature/toolchain match and explicit `trusted_crates` tracking when an upstream crate is waived. |
| **Creusot** (`creusot-rs/creusot`) | Serialized crate metadata + `extern_spec!` shadow contracts | Logical function models, trait laws, and `#[requires]`/`#[ensures]` contracts for upstream or unverified `std` items | `extern_spec!` contracts for unverified crates are unproved TCB axioms; cross-crate `--erasure-check` checks ghost/exec consistency across crate boundaries. |

#### 2.2 Minimal Interfaces for Multi-Crate Compositional Verification Without TCB Redesign

Inspecting `joshlf/anneal@c131b320` (`trusted/lean/Trusted/MirAst.lean:L785-796, L937-943` and `trusted/lean/Trusted/MirSemantics.lean:L1766-1809`) shows that `TerminatorKind.call` currently takes only a local `callee : DefId` (`Nat` indexing `Program.bodies`), and `ProgramVerified` verifies all bodies inside one closed `Program`. Adding compositional multi-crate verification requires **three narrow, additive seams** rather than a TCB rewrite:

1. **`MirAst` / `MirSemantics` Rely-Guarantee External-Call Hook:**
   - Extend `TerminatorKind.call` to take `CallTarget := .local (callee : DefId) | .external (sym : ExternalSymId)` where `Program.externalDeps : List ExternalCrateRef` binds each `ExternalSymId` to `(crateName, stableCrateId, svhHex, defPathHashHex)`.
   - Extend `Specs` with an explicit `externalContracts : ExternalSymId → (List Val → CallerMemory → Prop) × (List Val → CallerMemory → TerminalOut → Prop)` (precondition + postcondition relation).
   - In `evalStep`, stepping `.call (.external sym) args dst target unwind` checks the external precondition `pre args callerMem` (faulting with `.ub` if violated) and non-deterministically transitions to any `(out, callerMem')` satisfying `post args callerMem out` (matching CompCertO's open-module simulation convention). A closed single-crate program simply has `externalDeps = []`, preserving full backward compatibility.
2. **Minimal `external_crate_dependencies` Audit-Log Schema:**
   Every consumer crate's TCB audit log MUST enumerate every external crate loaded by `rustc` (`tcx.crates(())` plus linked native libraries) with explicit provenance status:
   ```json
   {
     "external_crate_dependencies": [
       {
         "crate_name": "crate_a",
         "stable_crate_id": "11929625091197906914",
         "svh": "fd82...0f3c",
         "rlib_sha256": "e3b0c442...",
         "target_triple": "x86_64-unknown-linux-gnu",
         "cargo_features": ["f1"],
         "rustflags_sha256": "9f86d081...",
         "consumed_symbols": [
           {
             "def_path": "crate_a::unsafe_plain",
             "def_path_hash": "a59c...92ce",
             "contract_sha256": "4b227777..."
           }
         ],
         "disposition": "certified",
         "upstream_certificate_sha256": "7d865e95..."
       }
     ]
   }
   ```
   Here `disposition` is strictly one of `"certified"` (discharged by an upstream certificate whose `(svh, rlib_sha256, cargo_features, rustflags_sha256, contract_sha256)` matches byte-for-byte) or `"trusted_waiver"` (unproved assumption surfaced prominently in the TCB audit log, analogous to Creusot `extern_spec!` or Verus `assume_specification`).
3. **NDJSON Compositional Certificate Linking Envelope:**
   Each line of a streaming `.ndjson` verification bundle is a self-describing JSON object of `kind ∈ {"crate_certificate", "link_obligation", "composition_receipt"}`:
   - `crate_certificate` records `(crate_id, svh, rlib_sha256, cargo_features, rustflags_sha256, exported_contracts_sha256, assumed_external_contracts_sha256, checker_id, proof_digest)`.
   - `link_obligation` pairs one consumer's assumed `(def_path_hash, contract_sha256, svh, rlib_sha256)` against a producer's exported `(def_path_hash, contract_sha256, svh, rlib_sha256)`.
   - A tiny, zero-logic **certificate linker** (requiring only SHA-256 + DAG acyclicity + exact tuple equality, zero theorem proving) checks that every `disposition == "certified"` edge in the dependency DAG resolves to a verified `crate_certificate` with identical `(svh, rlib_sha256, cargo_features, rustflags_sha256, contract_sha256)`, and emits a `composition_receipt` listing any remaining `"trusted_waiver"` leaves.

---

### 3. General Verification Framework TCB Primitives Beyond Rust MIR

#### 3.1 Non-Degeneracy / Anti-Vacuity Witnesses and Out-of-TCB Guard-Mutation Canaries

Basis: execution (`support/AntiVacuityProbe.lean` on Lean `v4.35.0`) + derived

A proof-assistant kernel checks *logical validity* (`⊢ P → Q`), not *non-vacuity* (`∃ x, P x`) or *coverage completeness* (that the quantified set of functions/items is non-empty). Running `support/AntiVacuityProbe.lean` under Lean `v4.35.0` produces exit code `0` with the exact kernel `#print axioms` output below:

| Theorem in `AntiVacuityProbe.lean` | Statement | Kernel Checks? | `#print axioms` Output |
| :--- | :--- | :--- | :--- |
| `valid_claim` | `∀ x, (x ≥ 10 ∧ x < 100) → x + 1 ≤ 100` | Yes | `[propext, Quot.sound]` |
| `valid_pre_inhabited` | `∃ x, ValidPre x ∧ x = 42` | Yes | *(no axioms)* |
| `vacuous_false_implies_absurd` | `False → (0 = 1)` | **Yes (vacuous!)** | *(no axioms)* |
| `vacuous_uninhabited_claim` | `∀ x, (x < 5 ∧ x > 10) → (0 = 1)` | **Yes (vacuous!)** | `[propext, Quot.sound]` |
| `vacuous_mutation_canary_passes` | `∀ x, (x < 5 ∧ x > 10) → False` | **Yes (catches vacuity!)** | `[propext, Quot.sound]` |
| `valid_refutes_false_post` | `¬ (∀ x, ValidPre x → False)` | Yes (from witness) | *(no axioms)* |
| `vacuous_empty_set_quantification` | `∀ x ∈ ([] : List Nat), x = x + 1` | **Yes (vacuous!)** | *(no axioms)* |

**Pattern for Non-Degeneracy Without Kernel Bloat (Derived):**
1. **In-Logic Positive-Inhabitation Witnesses (Zero TCB Addition):** Pair every specification `∀ x, Pre x → Post x` with a companion theorem `∃ x, Pre x ∧ Realistic x` (where `Realistic` constrains concrete non-trivial inputs, e.g., non-zero length, non-empty slice, valid pointer alignment). As `valid_refutes_false_post` proves, `∃ x, Pre x` mathematically refutes `∀ x, Pre x → False`, ruling out contradictory preconditions at zero kernel-TCB cost. Similarly, non-emptiness guards inside collection claims (such as `!p.bodies.isEmpty = true` in `Trusted.MirSemantics.ProgramVerified`) block `all([]) == true`.
2. **Out-of-TCB Guard-Mutation Canary Harness:** Keep mutation checks strictly *outside* the TCB (as CI/harness regression gates) so they add zero trusted code while catching silent coverage erosion:
   - *Postcondition-negation / `False`-substitution canary:* Attempt to prove `∀ x, Pre x → False` (or `¬ Post x`) with bounded automated search; if it succeeds, `Pre` is uninhabited (demonstrated by `vacuous_mutation_canary_passes`).
   - *Target-omission / `#[cfg(test)]` canary:* Inject a known-unsound or intentionally failing sentinel item (or flip a `#[cfg(...)]` guard, `assert!`, or precondition boundary) into a shadow copy of the target crate and require the verification driver to **fail** (exit non-zero) and report the exact expected item identity in the audit log; if verification still exits `0`, the driver silently skipped the item or quantified over an empty set.
   - *Manifest cardinality guard:* Record `verified_item_count` and exact `DefPathHash` lists in the audit log so silently dropping items via `#[cfg(test)]`, `default-members`, or `autobins = false` produces an explicit, diff-visible drop in the audit log.

#### 3.2 Downstream Compiler, Optimizer, and Linker Preservation Boundaries

Basis: execution (`support/probe_downstream_preservation.py` on `rustc 1.100.0`) + literature

Verification performed at MIR (or any high/mid-level IR) proves properties of the **IR abstract machine**, NOT of the final linked machine binary unless downstream lowering, optimization, and linking preserve those properties. Three concrete post-IR hazards illustrate why the audit log MUST separate IR-level from binary-level trust boundaries:

1. **LLVM Dead-Store Elimination (DSE) Erasing Secret Zeroization (Observed, `rustc 1.100.0 -C opt-level=2`):**
   Compiling two functions that allocate a 32-byte stack secret `[key_byte; 32]`, compute `secret[0].wrapping_add(secret[31])`, and zero the array before return yields:
   - `use_secret_plain_zeroize` (plain `*b = 0` loop): LLVM DSE deletes the entire zeroing loop and stack frame, emitting only **2 instructions**:
     ```asm
     leal (%rdi,%rdi), %eax
     retq
     ```
   - `use_secret_volatile_zeroize` (`core::ptr::write_volatile(b, 0)` + `compiler_fence(Ordering::SeqCst)`): emits all **32 `movb $0, -N(%rsp)`** stores plus `#MEMBARRIER` before `leal`/`retq`.
   *(Even `write_volatile` does not cover compiler-inserted register spills or stack copies outside the explicit buffer—a binary-level residual hazard.)*
2. **Linker Symbol Interposition (`-Wl,--wrap=<sym>`) Post-MIR (Observed, `rustc 1.100.0`):**
   Compiling a binary whose `#[unsafe(no_mangle)] pub extern "C" fn verified_add_one(x: u32) -> u32 { x.wrapping_add(1) }` is called from `main` with `black_box(41)`:
   - Baseline build: `verified_add_one(41) = 0x0000002A (42)`.
   - Identical Rust source and MIR, adding `-C link-arg=-Wl,--wrap=verified_add_one` (with an unverified `__wrap_verified_add_one` symbol): `verified_add_one(41) = 0xDEADBEEF (3735928559)`.
   Because `--wrap` rewrites symbol references inside the linker *after* `rustc` MIR capture and codegen, any IR-only verifier that omits linker flags and final binary/link-map digests from its audit log is blind to link-time substitution.
3. **Constant-Time Branch Folding (`SimplifyCFG` / `SelectOptimize`):**
   Simon, Chisnall, and Anderson (*What You Get Is What You C*, IEEE EuroS&P 2018) demonstrated that standard LLVM optimization passes (`SimplifyCFG`, jump threading, switch-to-table, and select-to-branch lowering) routinely transform branchless, masked constant-time IR back into secret-dependent conditional branches or variable-time memory lookups in native machine code.

**Separating Trust Boundaries in the Audit Log & Plugging In Translation Validators (Derived):**
An audit log should represent verification coverage as an explicit **layered provenance chain** rather than a flat pass/fail bit:
- `ir_verification`: covers `(source_digest → mir_digest, semantic_profile, verifier_tcb_digest, unproved_assumptions)` — explicitly listing `rustc_codegen_llvm`, LLVM passes, and the system linker as **downstream unverified components** unless discharged by a subsequent layer.
- `lowering_validation` (optional plug-in stage): records translation-validation receipts linking IR to machine code/assembly, such as:
  - **CompCert validated passes** (unverified OCaml heuristics like register allocation / scheduling paired with Coq-verified per-run validators);
  - **seL4 binary translation validation** (`graph-refine`, Sewell, Myreen, & Klein, PLDI 2013), which verifies equivalence between C semantics and the final compiled ELF binary to remove GCC from the binary TCB;
  - **Alive2** (Lopes et al., PLDI 2021), bounded/SMT translation validation of LLVM IR-to-IR optimization passes.
- `link_manifest`: records exact linker binary digest, `-C link-arg` / `RUSTFLAGS`, linked `.rlib`/`.a`/`.o` SHA-256 digests, and final output binary SHA-256 so post-verification flag injection (`--wrap`, linker scripts) cannot silently diverge from audited inputs.

---

### 4. Comparative Matrix of Non-Lean and Lean Certificate Checkers

Basis: literature + documentation + source

| Domain | Format | Independent Checker(s) | Checker Language | Approximate Checker TCB Size & Deps | Formally Verified? | Memory Safe? | Throughput / Scaling Profile | Trust-Model Caveats (`ofReduceBool` vs. Pure Kernel) |
| :--- | :--- | :--- | :--- | :--- | :--- | :--- | :--- | :--- |
| **SAT** | DRAT / LRAT | `lrat-check` (`drat-trim` suite, Heule) | C | ~600–1,000 LOC C, libc only | No (uncertified reference) | No (C) | Very high (linear-time hint-guided checking; GB-scale UNSAT proofs in seconds) | Hints in LRAT eliminate clause-search overhead vs. DRAT; FRAT (`frat-rs`, Rust) bridges solver traces to LRAT. |
| **SAT** | LRAT / LPR | `cake_lpr` (Tan, Heule, Myreen, TACAS 2021) | CakeML → x86-64 machine code | Verified in HOL4; hard TCB is HOL4 kernel (~4k LOC SML) + CakeML bootstrap | **Yes** (end-to-end down to machine code) | Yes (CakeML verified) | High (comparable to `lrat-check` on SAT Competition benchmarks) | Eliminates unverified C compiler and C memory-safety risks from SAT checking. |
| **SAT (in-Lean)** | LRAT (via `bv_decide`) | Lean `Std.Tactic.BVDecide.LRAT` | Lean 4 (compiled native via `ofReduceBool`) | Lean 4 compiler + C runtime + GMP + Lean kernel (when using `ofReduceBool`) | Checker algorithm verified in Lean 4 | Depends on Lean C runtime | Fast natively via compiled evaluator; much slower under pure kernel reduction | **`Lean.ofReduceBool` gap:** `bv_decide` emits `Lean.ofReduceBool`, trusting Lean's code generator/runtime rather than only the pure Lean kernel; pure kernel checking (`decide`) avoids `ofReduceBool` at large speed cost. |
| **SMT** | Alethe | `Carcara` (Andreotti et al., TACAS 2023) | Rust | ~12k LOC Rust (+ ~2k LOC parser) | No | Yes (Rust) | High (checks and elaborates large SMT-LIB suites rapidly; parallelizable) | Coarse-grained Alethe steps (`lia_generic`, etc.) require elaboration or oracle trust unless expanded. |
| **SMT (in-Lean)** | Alethe / CPC | `lean-smt` | Lean 4 tactics → Lean kernel | Lean 4 kernel (untrusted reconstruction tactics) | Proof terms re-checked by Lean kernel | Kernel C++ / external Rust kernel | Moderate (proof-term reconstruction overhead on large arithmetic/quantifier proofs) | Avoids `ofReduceBool` when reconstructing pure kernel proof terms; partial rule coverage falls back to `sorry`/gaps if unsupported. |
| **SMT** | `cvc5` CPC | `Ethos` (with `Eunoia` logical framework) | C++ | <10k LOC C++ (`Ethos`) + ~8,025 lines of `Eunoia` CPC rules | No | No (C++) | Very high (mirrors `cvc5` native rules directly, avoiding translation blowup) | TCB includes both the C++ `Ethos` engine AND the ~8k-line declarative `Eunoia` rule set (an unsound rule in Eunoia breaks soundness). |
| **Foundational** | MM0 / `.mmb` | `mm0-c` (Carneiro) | C | ~2,700–3,000 LOC C, minimal libc | Specification formal; verified self-hosting target (`mm0-rs`/MMC) | No (C) | Extreme (checks millions of steps in milliseconds; binary `.mmb` format) | Minimalist multi-sorted first-order logic; encoding higher-level type theories requires trusted/audited translation or embedding. |
| **Foundational** | Dedukti / Lambdapi ($\lambda\Pi/\equiv$) | `kontroli` / `kocheck` | Rust | Small, minimal Rust codebase (low-dependency core) | No | Yes (Rust) | High (streaming / parallelized checking of exported proofs) | Rewrite-rule termination/confluence is critical: unsound rewrite rules in user signatures break consistency. |
| **Foundational** | Rocq `.vo` | `coqchk` (standalone Rocq checker) | OCaml | Standalone OCaml kernel (separate from interactive prover/tactics) | Separate unverified OCaml; MetaRocq verifies PCUIC core | Yes (OCaml GC/type-safe) | Moderate–high (native OCaml; checks compiled `.vo` graphs) | Drops tactics/elaborator from TCB; historically smaller than full Rocq, though `vm_compute`/template-polymorphism bugs require careful isolation. |
| **Foundational** | HOL (OpenTheory / HOL Light) | `Candle` (CakeML HOL Light clone) | CakeML → machine code | Verified in HOL4; hard TCB is HOL4 kernel + bootstrap | **Yes** (soundness proved down to machine code) | Yes (CakeML verified) | Moderate (LCF-style replay) | Minimalist HOL kernel (~hundreds of LOC conceptually); mirrors John Harrison's HOL Light. |
| **Foundational (Lean 4)** | Lean 4 `.olean` / `lean4export` NDJSON | `lean4checker` (C++ kernel), `nanoda_bin` (Rust), `con-ron` (Rust port of verified `con-leche`) | C++ (`lean4checker`); Rust (`nanoda_bin`, `con-ron`) | `nanoda_lib`: <5k LOC Rust; `con-ron`: compact Rust kernel checking NDJSON | `con-ron` ports verified `con-leche` (`Lean4Lean` lineage); `nanoda_bin` unverified | Yes (Rust for `nanoda_bin`/`con-ron`); No (C++ `lean4checker`) | High (parallel / streaming NDJSON checking across Mathlib-scale exports) | External NDJSON checkers decouple checking from `.olean` environment extensions and elaborator code, and explicitly reject `Lean.ofReduceBool` / `Lean.trustCompiler` / `sorryAx`. |

---

### 5. Minimal Tool-Agnostic Outer-Gate Envelope

Basis: derived (synthesized from Sections 1–4)

A verification framework core that supports Lean 4 today while remaining open to SAT (`cake_lpr`), SMT (`Carcara`/`Ethos`), translation validators (`graph-refine`, Alive2), or alternate foundational checkers (`mm0-c`, `con-ron`, `nanoda_bin`, `coqchk`) does **not** need a speculative universal logic IR or plugin ABI inside its TCB. Instead, the outer verification gate needs only a **five-field canonical envelope** (plus deterministic digest binding):

```json
{
  "schema_version": "verification-envelope/1",
  "input_digest": {
    "algorithm": "sha256",
    "subject_kind": "rust-crate-mir | c-elf-pair | smt2-formula | cnf-dimacs",
    "digest": "<hex>",
    "build_context_digest": "<sha256 of target, features, flags, external_crate_dependencies>"
  },
  "claim_spec_digest": {
    "algorithm": "sha256",
    "format": "lean4-expr | smt2-assert | mm0-stmt | tv-relation",
    "digest": "<hex>",
    "non_degeneracy_witness_digest": "<optional hex>"
  },
  "checker_id": {
    "name": "con-ron | nanoda_bin | lean4-kernel | cake_lpr | carcara | ethos | mm0-c",
    "version": "<pinned version/commit>",
    "binary_sha256": "<hex>",
    "policy_flags": ["no-ofReduceBool", "no-sorryAx"]
  },
  "certificate_stream": {
    "format": "lean4-ndjson | lrat-bin | alethe | cpc | mmb",
    "encoding": "stream-or-content-addressed-blob",
    "sha256": "<hex>"
  },
  "audit_log": {
    "tcb_components": [],
    "external_crate_dependencies": [],
    "unproved_assumptions": [],
    "downstream_trust_boundary": "mir-only | ir-plus-tv | linked-binary",
    "digest": "<hex>"
  }
}
```

**Why this envelope avoids both Lean lock-in and over-abstraction:**
- The outer gate treats `certificate_stream` and `claim_spec_digest` as opaque content-addressed byte streams validated by the pinned `checker_id` binary—so Lean-specific concepts (`.olean`, Lake, Lean elaborator) never leak into the outer gate, while no common cross-logic AST needs to be invented or maintained inside the TCB.
- All cross-crate provenance (`external_crate_dependencies` with `svh` + `rlib_sha256` + `cargo_features`), anti-vacuity witness hashes (`non_degeneracy_witness_digest`), and downstream compiler/linker boundaries (`downstream_trust_boundary`) live uniformly in the outer envelope and `audit_log`, allowing a single compositional certificate linker to compose Lean MIR proofs, SAT/SMT sub-certificates, and binary translation-validation receipts cleanly.

## Boundaries

- **Not examined:**
  - Live execution of `Verus`, `Creusot`, `Carcara`, `Ethos`, `cake_lpr`, `mm0-c`, `kontroli`, `coqchk`, `Candle`, `con-ron`, or `nanoda_bin` on a shared benchmark suite; Section 2.1 and Section 4 rest on primary peer-reviewed papers, upstream documentation, and source inspection rather than head-to-head runtime benchmarking.
  - Link-time substitution directly via raw `ld` bypassing `rustc` metadata loading (we empirically verified `rustc`'s `E0460` rejection on `.rlib` swaps and linker `--wrap` interposition separately).
  - Non-ELF linkers (Mach-O `ld64`, Windows `link.exe` / `lld-link`) and non-`x86_64` targets (`aarch64`, `riscv64`) for the DSE and `--wrap` probes.
  - Procedural-macro or `build.rs` cross-crate certificate propagation (out of scope of MIR-level `.rlib` SVH checks; covered operationally in `tcb-architecture-prior-art-delegation-gittuf-cargo-vet-and-rust-verifiers`).
- **Known not to apply:**
  - `tcx.crate_hash(LOCAL_CRATE)` cannot be queried inside `Callbacks::after_analysis` on `rustc 1.102.0-nightly` (panics because local SVH is computed only during metadata encoding).
  - `tcx.mir_drops_elaborated_and_const_checked` cannot be invoked on external `DefId`s (`E0277: DefId: IntoQueryKey<LocalDefId> is not satisfied`).
  - `Svh` alone does *not* provide cryptographic collision resistance against an active adversary who controls `.rlib` generation; SHA-256 digests over `.rlib`/`.rmeta` artifacts are required alongside `Svh`.
  - Pure Lean kernel type-checking and `#print axioms` do *not* detect vacuous preconditions, `False → Claim`, or empty-set quantification (`all([]) == true`).
- **Unknown:**
  - Exact current SLOC counts of `con-ron`, `cake_lpr`, `coqchk`, and `kontroli` at their latest `2026-12` commits (table reports published/documented order-of-magnitude TCB footprints rather than live `tokei` runs on cloned repos).
  - Whether future `rustc` releases will stabilize a cross-crate pre-optimization MIR encoding flag beyond unstable `-Z always-encode-mir=yes`.
- **Unsupported:**
  - `joshlf/anneal@c131b320` does not yet implement `CallTarget.external` or `ExternalContracts` in `Trusted/MirAst.lean` / `Trusted/MirSemantics.lean`; Section 2.2 documents the minimal additive interface derived from the existing definitions.

## Evidence

- **Empirical Probes Preserved in `support/` (executed `2026-12-11` on `x86_64-unknown-linux-gnu`):**
  - `support/probe_multicrate_svh.py`: Compiles a minimal `rustc_private` inspector (`rustc 1.102.0-nightly (739adecd4 2026-11-24)`, `rustc_driver::compiler_entrypoint`) and runs all 8 `crate_a`/`crate_b` scenarios, 6 `.rlib` substitution checks (`E0460`), the `mir_drops_elaborated_and_const_checked(DefId)` `E0277` compile check, and the 3-crate Cargo feature unification (`F1` vs. `F1 ∪ F2`, `cargo 1.100.0` + `cargo 1.102.0-nightly --unit-graph`) check.
  - `support/AntiVacuityProbe.lean`: Executed directly with Lean `v4.35.0` (`eb6cafb7290e8bd5f2937522d8d804f58f02bafc`), emitting exit `0` and verifying `#print axioms` across positive-inhabitation witnesses, `False → (0 = 1)`, uninhabited preconditions, guard-mutation canaries, and empty-list quantification.
  - `support/probe_downstream_preservation.py`: Executed with `rustc 1.100.0 (0ef1bc386 2026-11-09)`, confirming `-C opt-level=2` LLVM DSE erasure of plain zeroization (`2` instructions vs. `32` volatile `movb $0` + `#MEMBARRIER`) and `-C link-arg=-Wl,--wrap=verified_add_one` post-MIR hijack (`42` → `0xDEADBEEF`).
- **Inspected Public Source:**
  - `joshlf/anneal` @ `c131b320eeeb26ef692e5afd5ec8db49ee518613`:
    - `trusted/lean/Trusted/MirAst.lean:L785-796, L862-882, L937-943` (`TerminatorKind`, `Body`, `VerificationScope`, `Program`).
    - `trusted/lean/Trusted/MirSemantics.lean:L1766-1869` (`Specs`, `Crate`, `ProgramVerified`, `CrateTheorem`, `UnitTheorem`, `PositiveCanaryClaim`, `NegativeCanaryClaim`).
    - `trusted/rustc-capture/src/driver.rs:L1-152` (`rustc_driver` callback architecture).
- **Primary Peer-Reviewed Literature & Upstream Documentation:**
  - Jérémie Koenig, Zhong Shao, *"CompCertO: Compiling Certified Open C Components"*, PLDI 2021, `DOI: 10.1145/3453483.3454032`.
  - Bruno Andreotti, Hanna Lachnitt, Haniel Barbosa, *"Carcara: An Efficient Proof Checker and Elaborator for SMT Proofs in the Alethe Format"*, TACAS 2023, `DOI: 10.1007/978-3-031-30823-9_19`.
  - Yong Kiam Tan, Marijn J. H. Heule, Magnus O. Myreen, *"cake_lpr: Verified Propagation Redundancy Checking in CakeML"*, TACAS 2021, `DOI: 10.1007/978-3-030-72013-1_10`.
  - Laurent Simon, David Chisnall, Ross Anderson, *"What You Get Is What You C: Controlling Side Effects in Mainstream C Compilers"*, IEEE EuroS&P 2018, `DOI: 10.1109/EuroSP.2018.00010`.
  - Thomas Sewell, Magnus O. Myreen, Gerwin Klein, *"Translation Validation for a Verified OS Kernel"*, PLDI 2013, `DOI: 10.1145/2462156.2462183`.
  - Nuno P. Lopes, Juneyoung Lee, Chung-Kil Hur, Zhengyang Liu, John Regehr, *"Alive2: Bounded Translation Validation for LLVM"*, PLDI 2021, `DOI: 10.1145/3453483.3454030`.
  - Mario Carneiro, *"Metamath Zero: Designing a Theorem Prover Prover"*, CICM 2020 (`mm0-c`, `frat-rs`, `Lean4Lean`).
  - Oskar Abrahamsson, Magnus O. Myreen, Ramana Kumar, Thomas Sewell, *"Candle: A Verified Implementation of HOL Light"*, ITP 2022.
  - Upstream checker repositories and docs: `leanprover/con-ron`, `ammkrn/nanoda_lib`, `leanprover/lean4checker`, `cvc5/ethos`, `01mf02/kontroli-rs`, `rocq-prover/rocq` (`coqchk`), `verus-lang/verus`, `creusot-rs/creusot`.

## Revalidation

1. **Re-run the Multi-Crate `rustc_private` SVH / MIR / Feature-Unification Probe:**
   Requires a nightly Rust toolchain with `rustc-dev` installed (e.g., `nightly-2026-11-25`) and a stable Cargo toolchain:
   ```bash
   python3 support/probe_multicrate_svh.py --nightly +nightly-2026-11-25 --stable +1.100.0
   ```
   Verify that: (a) `StableCrateId` stays invariant across `s1..s5b` and changes only in `s6`, (b) `Svh` changes across every mutation including `s5_unsafe_plain_body_edit`, (c) all 5 mutated `.rlib` substitutions fail with `E0460` while `s1` passes, (d) `mir_drops_elaborated_and_const_checked(DefId)` fails with `E0277`, and (e) Cargo feature unification changes `crate_b`'s output from `11` (`-p crate_b`) to `111` (`--workspace`). Note: if `rustc_driver::compiler_entrypoint` is renamed in a newer nightly, update the single entry-point call in `support/probe_multicrate_svh.py`.
2. **Re-run the Lean 4 Anti-Vacuity Probe:**
   ```bash
   lean support/AntiVacuityProbe.lean
   ```
   Expected: exit `0`, with `#print axioms` showing zero non-standard axioms for all three vacuous negative-control theorems (`vacuous_false_implies_absurd`, `vacuous_uninhabited_claim`, `vacuous_empty_set_quantification`) and proving `valid_refutes_false_post` from `valid_pre_inhabited`.
3. **Re-run the Downstream Optimizer & Linker Preservation Probe:**
   ```bash
   python3 support/probe_downstream_preservation.py --toolchain +1.100.0
   ```
   Expected: `plain_zero_stores=0`, `volatile_zero_stores=32`, `wrap_normal=42`, `wrap_interposed=3735928559` (exit `0`).
4. **Targeted Upstream Diff Check on Anneal:**
   Diff `trusted/lean/Trusted/MirAst.lean` (`TerminatorKind.call`) and `trusted/lean/Trusted/MirSemantics.lean` (`Specs`, `ProgramVerified`) past `joshlf/anneal@c131b320` to check whether external callee targets and rely/guarantee contract tables have landed.
