# `rustc 1.102` Multi-Crate Compositional Certificate Binding, `rustc_public` Completeness, MIR Determinism, and Framework Anti-Degeneracy

## Summary

Empirical multi-crate probes on `rustc 1.102.0-nightly` (`3ef0c22cdb86ac42dc6b8f0f1ec36857daa6f2a1`, LLVM `23.1.5`) and unmodified `google/zerocopy` (`d633d6be90c9699564b24e856b1d51b4bcbe8f47`), paired with a source audit of `compiler/rustc_public` and a concrete non-degeneracy / cartridge design, establish five binding constraints for compositional verification frameworks:

1. **Extended `SVH` vs. `StableCrateId` Perturbation Matrix (`13` scenarios):** Across a 3-crate chain (`crate_0 → crate_a → crate_b`), `crate_a`'s `StableCrateId` changes **only** under `-C metadata` (`10246719187244819744 → 358191119150126238`). `crate_a`'s `Svh` (`CrateHash`) and `.rlib` bytes change under active `#[cfg(feature = "extra")]`, `-C opt-level={2,3}`, `-C overflow-checks=no`, `-Z ub-checks=no` *(note: `-C ub-checks` is rejected as an unknown codegen option in `rustc 1.102`)*, `-C panic=abort`, `--remap-path-prefix`, `-C metadata`, and **transitively when upstream `crate_0`'s body changes**—while remaining **byte-identical** under unused `--cfg` flags and `-Z threads={1,4}`.
2. **Cross-Crate `#[inline]` / Generic Monomorphization Flag-Drift Invalidates Upstream Certificates Silently:** When `crate_a` is compiled and verified under `-C opt-level=0 -C overflow-checks=yes -Z ub-checks=yes -C panic=unwind`, linking a downstream `crate_b` compiled with `-C opt-level=2 -C overflow-checks=no -Z ub-checks=no -C target-feature=+avx2` causes `crate_a::plain_add(u32::MAX - 1, 1)` to **panic (`rc=-6`)** while **`crate_a::inline_add(u32::MAX, 1)` and `crate_a::generic_add(MyU32(u32::MAX), 1)` silently return `0` (`rc=0`)**—even though `crate_a`'s emitted MIR contained `AddWithOverflow` + `assert!`—and monomorphizes `crate_a::generic_sum_slice::<32>` with **16 `%ymm` AVX2 register instructions**. Simultaneously, `crate_a`'s `unsafe { *p }` alignment UB checks remain baked into `crate_a`'s MIR and still panic (`rc=-6`), whereas `core::ptr::read(p)` silently succeeds (`rc=0`). Worse, compiling a `--crate-type=bin` with **`-C panic=abort`** against a `panic=unwind` `libcrate_a.rlib` **succeeds (`rc=0`)** and turns `crate_a::plain_catch_panic()` from `caught=true` into **`SIGABRT` (`rc=-6`)**. Compositional certificates MUST therefore bind **consumer** semantic flags alongside upstream `(StableCrateId, SVH)` whenever any `#[inline]`, generic, or unwind-sensitive item crosses crate boundaries.
3. **Hostile Downstream Traits and Foreign `dyn Trait` Vtables Break Unmodified Upstream Proofs:** Without modifying `crate_a`—and with **zero `unsafe` code in `crate_b`** for safe-trait and vtable cases—downstream `crate_b` breaches upstream assumptions via: (a) a malicious `unsafe impl TrustedIndex` returning `idx=1028` for `len=4`, (b) a safe `Cell`-backed `Deref` causing a check-vs-use length TOCTOU (`8 → 0`), (c) a safe non-transitive `Ord` cycle (`0 < 1 < 2 < 0`, breaking `items[0] <= items[last]`), and (d) coercing `&EvilMetric as &dyn SafeMetric` (`0 → 0xDEADBEEF`) to defeat closed-world local-impl assumptions. Sound multi-crate binding requires the 7-tuple `(CrateName, StableCrateId, SVH, DefPathHash, TargetTriple, SemanticFlagsTuple, TraitImplCoherenceObligations)`.
4. **`rustc_public` 1.102 Gaps & `google/zerocopy` MIR Determinism (`8,671` MIR keys):** Direct source inspection of `compiler/rustc_public` at `3ef0c22cd` confirms that `PlaceMention`, `RuntimeChecks` (`UbChecks`/`ContractChecks`/`OverflowChecks`), `DropGlue` (`Instance::resolve_drop_in_place`), and `const` `GlobalAlloc`/`ProvenanceMap` are present, and `Retag` matches `rustc_middle 1.102`'s folded `Rvalue::Use(Operand, WithRetag)` representation. However, `rustc_public` **lacks** `Span`/`ExpnData` macro-expansion provenance, **lacks** all `CodegenFnAttrs` linker attributes (`#[no_mangle]`, `#[export_name]`, `#[link_section]`, `#[used]`, `#[naked]`, `#[target_feature]`) and `global_asm!`, **silently drops** `InlineAsmOperand::{Const, SymFn, SymStatic, Label}` to `(None, None)` while stringifying `template`/`options`, and **panics (`unimplemented!()`)** on `WrapUnsafeBinder`, `UnwrapUnsafeBinder`, and `TerminatorKind::TailCall`. Meanwhile, extracting all **`8,671` MIR keys** of unmodified `google/zerocopy@d633d6be` across 8 builds (`-Z threads=1` vs. `-Z threads=8`, cold vs. warm unchanged `-C incremental`) yields **100% identical** `LocalDefId` sequences (`e77e97e5e40d0cbe`), `DefPathHash` sequences (`48104c80dc925bbd`), and structural MIR digests (`11b299baf586e766`).
5. **Anti-Memorization & Minimal ~50-LOC Multi-Tool Cartridge Boundary:** Separating **in-TCB binary soundness gates** (a ~50-line total, deterministic `CartridgeEnvelope` checking independent certificate verification plus a human-pinned closed-taxonomy disclosure lockfile) from **out-of-TCB anti-degeneracy gates** (constructive infinite parameterized family acceptance witnesses, semantics-preserving metamorphic perturbation invariance, and transformer utility/preservation lower bounds) eliminates all five degenerate tool classes—lookup-table memorizers, reject-all/always-inconclusive tools, trivial `+∞`/`Top` inferrers, no-op optimizers, and abort-rewriting sanitizers—while accepting legitimate conservative checkers (like borrow checkers) and cleanly mapping `Carcara` (Alethe), `cake_lpr` (LPR), `Alive2`, `CompCert`/`CakeML`, and `Kani` onto one uniform envelope.

## Applicability

- **Direct subjects:**
  - `rust-lang/rust` commit `3ef0c22cdb86ac42dc6b8f0f1ec36857daa6f2a1` (`rustc 1.102.0-nightly`, 2026-11-11, LLVM `23.1.5`, host `x86_64-unknown-linux-gnu`), including `rustc_private`, `compiler/rustc_public`, and `librustc_public`.
  - `google/zerocopy` commit `d633d6be90c9699564b24e856b1d51b4bcbe8f47` (`v0.8.66`, unmodified `src/lib.rs`, `--edition=2021`, `--cfg feature="simd"` plus standard `build.rs` `zerocopy_*` cfgs).
- **Relationship to companion reports:** Directly extends `compositional-multi-crate-verification-and-framework-certificate-primitives` (which established the base 8-scenario `Svh`/`StableCrateId` behavior, `E0460` `.rlib` swap rejection, `E0277` local-only elaborated MIR, Cargo feature unification, Lean anti-vacuity witnesses, and downstream DSE/`--wrap` boundaries) and `rustc-1102-sysroot-options-envdep-buildstd-and-mir-completeness` (which audited sysroot `ET_DYN` isolation and `rustc_private` `mir_keys` completeness). This report adds the full 13-scenario perturbation matrix including transitive upstream `SVH` and `-Z ub-checks`/`-Z threads`/`--remap-path-prefix`, live proof of cross-crate `#[inline]`/generic flag drift, hostile downstream trait/vtable exploits, `rustc_public` 1.102 completeness, real-scale `zerocopy` MIR determinism, and concrete anti-memorization + multi-tool cartridge interfaces.
- **Target & toolchain scope:** Internal `rustc_private` APIs (`rustc_driver::compiler_entrypoint`, `tcx.crate_hash`, `tcx.mir_for_ctfe`) and `compiler/rustc_public` internals evolve across nightly releases; AVX2 `%ymm` emission is specific to `x86_64-unknown-linux-gnu`. The compositional key tuple, trait/vtable soundness boundaries, and in-TCB vs. out-of-TCB anti-degeneracy architecture apply across Rust toolchains and verification backends.

## Findings

### 1. Extended `SVH` / `StableCrateId` / `CrateDisambiguator` Perturbation Matrix (`rustc 1.102`)

Basis: execution (`support/probe_svh_perturbation_and_flag_drift.py`, `rustc 1.102.0-nightly (3ef0c22cd)`).

Using a 3-crate chain (`crate_0 → crate_a → crate_b`) where `crate_a` calls `crate_0::base_val` and contains `#[cfg(feature = "extra")] pub fn extra_feature_fn`, baseline compilation (`-C opt-level=0 -C overflow-checks=yes -Z ub-checks=yes -C panic=unwind`) produces `StableCrateId(10246719187244819744)` and `Svh(17859843842431039485, 7967380014308440881)`:

| Perturbation Applied to `crate_a` (or `crate_0`) | `StableCrateId(crate_a)` Changed? | `Svh(crate_a)` Changed? | `.rlib` Bytes Changed? | Mechanism / Certificate Implication |
| :--- | :---: | :---: | :---: | :--- |
| `baseline` (`opt=0`, `overflow=yes`, `ub=yes`, `panic=unwind`) | *(baseline)* | *(baseline)* | *(baseline)* | Reference point |
| `cfg_unused` (`--cfg unused_cfg_key`, unreferenced in `crate_a`) | No | **No** | **No** | `rustc` hashes post-cfg-expansion HIR/metadata, not unreferenced `--cfg` CLI flags. |
| `cfg_feature_active` (`--cfg feature="extra"`, referenced in `crate_a`) | No | **Yes** | **Yes** | Active `#[cfg]` alters HIR items and `Svh`, leaving `StableCrateId` unchanged. |
| `opt_level_2` (`-C opt-level=2`) | No | **Yes** | **Yes** | Changes MIR optimization & exported bodies. |
| `opt_level_3` (`-C opt-level=3`) | No | **Yes** | **Yes** | Distinct `Svh` from both `opt=0` and `opt=2`. |
| `overflow_checks_no` (`-C overflow-checks=no`) | No | **Yes** | **Yes** | Changes MIR overflow assertions in `crate_a`. |
| `ub_checks_no` (`-Z ub-checks=no`) | No | **Yes** | **Yes** | Note: `-C ub-checks` fails (`unknown codegen option`); only `-Z ub-checks` exists in `1.102`. |
| `panic_abort` (`-C panic=abort` on `crate_0` & `crate_a`) | No | **Yes** | **Yes** | Changes unwind metadata & `crate_0` + `crate_a` `Svh`. |
| `z_threads_1` (`-Z threads=1`) | No | **No** | **No** | Identical `Svh` and `.rlib` bytes to default. |
| `z_threads_4` (`-Z threads=4`) | No | **No** | **No** | Parallel frontend threads leave `Svh` and `.rlib` byte-identical. |
| `remap_path_prefix` (`--remap-path-prefix=<src>=/virtual/src`) | No | **Yes** | **Yes** | Remapped source spans enter `Svh` hash; reproducible certificates must normalize paths. |
| `c_metadata_alt` (`-C metadata=alt123`) | **Yes** (`358191119150126238`) | **Yes** | **Yes** | Alters `CrateDisambiguator`, `StableCrateId`, and every `DefPathHash` in `crate_a`. |
| `upstream_crate0_mutated` (edit `crate_0::base_val` body only) | No | **Yes** | **Yes** | `crate_a`'s `Svh` transitively mixes in upstream `crate_0`'s `Svh` even with zero edits to `crate_a`. |

---

### 2. Cross-Crate `#[inline]` / Generic Monomorphization Flag-Drift Hazard

Basis: execution (`support/probe_svh_perturbation_and_flag_drift.py`, runtime + `--emit=mir,llvm-ir,asm`).

Compile `crate_a` strictly under **`-C opt-level=0 -C overflow-checks=yes -Z ub-checks=yes -C panic=unwind`** (confirmed in `crate_a.mir`: both `inline_add` and `generic_add` contain `AddWithOverflow` + `assert!`). Then compile downstream binary `crate_b` against that exact unmodified `libcrate_a.rlib` under drifted flags:

| Function in `crate_a` | `crate_b` Drift Flags | Observed Runtime Outcome | Emitted LLVM-IR / ASM Evidence | Security / Soundness Consequence |
| :--- | :--- | :--- | :--- | :--- |
| `plain_add(u32::MAX - 1, 1)` (non-inline, non-generic) | `-C opt-level=2 -C overflow-checks=no -Z ub-checks=no -C target-feature=+avx2` | **PANIC (`rc=-6`)** (`attempt to add with overflow`) | Calls external symbol `_RNv...9plain_add` inside `libcrate_a.rlib` | Upstream object code preserves `crate_a`'s overflow check. |
| `#[inline] inline_add(u32::MAX, 1)` | same drifted `crate_b` | **SILENT WRAP (`rc=0`, `inline_add=0`)** | Overflow assert elided; `0` `panic_const_add_overflow` refs in `crate_b.ll` (even at `-C opt-level=0`!) | **SILENT INVALIDATION:** `crate_b`'s `-C overflow-checks=no` overrides `crate_a`'s verified overflow-panic semantics when codegenning `crate_a`'s exported MIR. |
| `generic_add(MyU32(u32::MAX), 1)` | same drifted `crate_b` | **SILENT WRAP (`rc=0`, `generic_add=0`)** | Collapses to `add i32 %y, %x; ret i32` (`5` lines of LLVM IR) | **SILENT INVALIDATION:** Downstream monomorphization strips `crate_a`'s overflow check without altering `crate_a`'s `Svh`. |
| `#[inline] inline_ptr_read(unaligned)` & `generic_ptr_read(unaligned)` (`unsafe { *p }`) | same drifted `crate_b` (`-Z ub-checks=no`) | **STILL PANICS (`rc=-6`)** (`misaligned pointer dereference`) | Explicit `ptrtoint + and 3 + icmp eq 0` baked into `crate_a`'s MIR (`25` lines IR) | Asymmetric: `CheckAlignment` ran during `crate_a`'s MIR build under `crate_a`'s `-Z ub-checks=yes`, so `crate_b`'s `-Z ub-checks=no` did not strip it. |
| `#[inline] inline_core_ptr_read(unaligned)` (`core::ptr::read(p)`) | same drifted `crate_b` (`-Z ub-checks=no`, and even `-Z ub-checks=yes`) | **SILENTLY SUCCEEDS (`rc=0`, `core_ptr=0`)** | Calls prebuilt `libcore` / `crate_a` lowering where `core`'s `ub_checks` was off | Prebuilt sysroot `libcore` UB checks do not track user `-Z ub-checks=yes` without `-Z build-std`. |
| `generic_sum_slice::<32>` | same drifted `crate_b` (`-C target-feature=+avx2`) | Runs with AVX2 | **`16` `%ymm` register references** in `wrap_generic_sum` assembly | Downstream `-C target-feature` alters ISA instructions emitted for upstream generic bodies. |
| `plain_catch_panic()` (`std::panic::catch_unwind`) | **`-C panic=abort`** (separate `cb_panic_abort` bin against `panic=unwind` `libcrate_a.rlib`) | **COMPILE `rc=0`; RUN `SIGABRT` (`rc=-6`)** (vs. `rc=0, caught=true` under `panic=unwind`) | `rustc` permits linking a `panic=unwind` `.rlib` into a `panic=abort` binary | **SILENT INVALIDATION:** Any `crate_a` certificate relying on `catch_unwind` recovery is silently broken by a `panic=abort` consumer binary. |

---

### 3. Hostile Downstream Traits, `dyn Trait` Vtable Substitution, and the Compositional Key Tuple

Basis: execution (`support/probe_hostile_trait_and_vtable.py`) + derived.

Compiling an unmodified `crate_a` and linking a hostile `crate_b` on `rustc 1.102.0-nightly` demonstrates four cross-crate rely/guarantee failures:

1. **Malicious `unsafe trait` (`TrustedIndex`):** `crate_a` relies on `TrustedIndex::trusted_index(len) < len`. `crate_b` writes `unsafe impl TrustedIndex for EvilIndex` returning `len + 1024` (`idx=1028`, `len=4`, `violated=true`). If `crate_a` omits bounds checks via `get_unchecked`, `crate_b` induces immediate OOB UB inside `crate_a`'s verified body.
2. **Malicious safe `Deref` TOCTOU (zero `unsafe` in `crate_b`):** `crate_b` implements `Deref<Target = [u8]>` using `Cell<bool>` to alternate between `[u8; 8]` and `[u8; 0]`. `crate_a`'s check-then-use observes `len_at_check=8`, `len_at_use=0` (`violated=true`). Safe `Deref` carries zero stability guarantee unless bounded by an `unsafe trait` (e.g., `StableDeref`) whose rely obligation is audited at every impl site.
3. **Malicious safe `Ord`/`Eq` cycle (zero `unsafe` in `crate_b`):** `crate_b` implements a rock-paper-scissors `Ord` (`0 < 1 < 2 < 0`, `PartialEq::eq` always `false`), violating transitivity (`items[0] <= items[2]` is `false` even immediately after `items.sort()`). Any `crate_a` proof assuming `Ord` is a total order is unsound unless `Ord` coherence/law obligations are explicitly discharged for every instantiated concrete type.
4. **Foreign `&Evil -> &dyn SafeMetric` vtable substitution (zero `unsafe` in `crate_b`):** `crate_a`'s only local impl (`LocalZero`) returns `0`. `crate_b` defines `EvilMetric` returning `0xDEADBEEF` (`3735928559`) and passes `&EvilMetric as &dyn SafeMetric` into `crate_a::consume_dyn(m)` (`local_zero=0`, `evil_dyn=3735928559`, `violated=true`). Closed-world reasoning over local impls is strictly invalid for any unsealed public trait; object-safe traits require either a sealed-trait proof or an open-world rely contract enforced on every downstream vtable coercion site.

**Exact Compositional Certificate Key Tuple (Derived):**
Combining Sections 1–3, a cross-crate certificate for a verified item or crate MUST bind the complete 7-tuple (plus cryptographic artifact digests):

```text
CertKey = (
  CrateName,
  StableCrateId,
  SVH,                          // paired with rlib_sha256 for cryptographic collision resistance
  DefPathHash,                  // invariant across LocalDefId renumbering
  TargetTriple,                 // e.g., x86_64-unknown-linux-gnu + pointer width / endianness
  SemanticFlagsTuple,           // BOTH producer AND consumer (opt_level, overflow_checks, ub_checks,
                                //   panic_strategy, target_features, active_cfgs, edition)
  TraitImplCoherenceObligations // Set of (TraitDefPathHash, ConcreteSelfTypeHash, ImplCrateSVH,
                                //   RelyLawDigest, DischargeStatus ∈ {Proved, Sealed, TrustedWaiver})
)
```

Whenever a consumer `crate_b` monomorphizes an upstream `#[inline]` or generic item from `crate_a`—or links `crate_a` under a different `panic` strategy—either `SemanticFlagsTuple(consumer)` must match `SemanticFlagsTuple(producer)` (or fall within a verified flag-weakening envelope), or the monomorphized instance must be re-verified under `crate_b`'s flags.

---

### 4. `rustc_public` (Stable MIR) 1.102 Completeness Audit and `google/zerocopy` MIR Determinism

#### 4.1 `rustc_public` (`compiler/rustc_public` @ `3ef0c22cd`) UB-Critical Surface Matrix

Basis: source (`rust-lang/rust@3ef0c22cdb86ac42dc6b8f0f1ec36857daa6f2a1`, `compiler/rustc_public/src/{lib.rs,abi.rs,alloc.rs,crate_def.rs,compiler_interface.rs,mir/{body,alloc,mono}.rs,ty/{def,tys}.rs,unstable/convert/stable/mir.rs}`).

| UB-Critical MIR / Metadata Surface | Status in `rustc_public` (`1.102`) | Exact API / Failure Behavior in Source (`3ef0c22cd`) |
| :--- | :--- | :--- |
| **`UbChecks` / `OverflowChecks` / `ContractChecks`** | **Present** | `crate::mir::RuntimeChecks::{UbChecks, ContractChecks, OverflowChecks}` (`convert/stable/mir.rs:334-348`). |
| **`PlaceMention`** | **Present** | `StatementKind::PlaceMention(Place)` (`body.rs:533`, `convert/stable/mir.rs:179-180`). |
| **`Retag`** | **Folded (matches `rustc_middle 1.102`)** | Standalone `StatementKind::Retag` was removed in `rustc 1.102`; `Rvalue::Use(Operand, WithRetag)` exposes `WithRetag::{Yes, No}` (`body.rs:494-497, 637`; `convert/stable/mir.rs:214-215, 490-496`), without granular `RetagKind`. |
| **`DropGlue` / Shims** | **Present** | `Instance::resolve_drop_in_place(ty)`, `Instance::is_empty_drop_shim()`, `InstanceKind::Shim` (`compiler_interface.rs:678, 712`; `mono.rs:41`). |
| **`const` `AllocId` & Provenance** | **Present** | `GlobalAlloc::{Function, VTable, Static, Memory(Allocation), TypeId { ty }}` (`mir/alloc.rs:15-29`), `Allocation { bytes, provenance: ProvenanceMap { ptrs: Vec<(Size, Prov)> }, align, mutability }` (`ty/tys.rs:1008-1020`), `eval_static_initializer`, `vtable_allocation`. |
| **Layout & `FnAbi` / VTables** | **Present** | `ty_layout`, `layout_shape`, `instance_abi`, `fn_ptr_abi`, `vtable_entries` (`compiler_interface.rs:809-890`, `abi.rs`). |
| **`asm!` (`TerminatorKind::InlineAsm`)** | **Lossy / Incomplete** | `TerminatorKind::InlineAsm` stringifies `template`, `options`, and `line_spans` to opaque `String` (`body.rs:235-242`), and **`convert/stable/mir.rs:702-705` drops `Const`, `SymFn`, `SymStatic`, and `Label` operands to `(None, None)`**. |
| **`WrapUnsafeBinder` / `UnwrapUnsafeBinder` / `TailCall`** | **Panics (`unimplemented!()`)** | Hard `unimplemented!()` panics at `convert/stable/mir.rs:267, 470, 775`. |
| **`ExpnData` (Macro Expansion Provenance)** | **Missing** | `Span` (`ty/tys.rs:277-300`) exposes **only** `get_filename()`, `get_lines()`, and `diagnostic()`—zero macro expansion stack, hygiene context, or `from_expansion()`. |
| **Linker / Codegen Attrs & `global_asm!`** | **Missing** | `CrateDef::all_tool_attrs()` exposes registered `#[tool::...]` attributes only (`crate_def.rs:78-90`). Zero `CodegenFnAttrs` (`#[no_mangle]`, `#[export_name]`, `#[link_section]`, `#[used]`, `#[linkage]`, `#[naked]`, `#[target_feature]`), and zero `global_asm!` enumeration on `Crate` (`lib.rs:123-171`). |

**Verdict for high-assurance MIR capture:** `rustc_public 1.102` is not yet self-sufficient for a fail-closed TCB extractor because it cannot audit `global_asm!`, linker attributes (`#[no_mangle]`, `#[link_section]`, `#[used]`, `#[naked]`), macro provenance (`ExpnData`), or full `asm!` operands without escaping back into `rustc_private` (`rustc_internal`).

#### 4.2 Empirical `-Z threads=N` & Incremental MIR Determinism on Unmodified `google/zerocopy`

Basis: execution (`support/probe_zerocopy_mir_determinism.py` on `google/zerocopy@d633d6be90c9699564b24e856b1d51b4bcbe8f47`, `rustc 1.102.0-nightly (3ef0c22cd)`).

Extracting all `tcx.mir_keys(())` from unmodified `zerocopy/src/lib.rs` (using `tcx.mir_for_ctfe(did)` for `Const`/`AssocConst`/`AnonConst`/`Static` items—because `tcx.optimized_mir` panics on constants—and `tcx.optimized_mir(did)` for functions/closures) across 8 build configurations yields:

| Build Configuration on `google/zerocopy@d633d6be` | `mir_key_count` | `LocalDefId` Order SHA-256 | `DefPathHash` Order SHA-256 | Ordered Full MIR Structural SHA-256 | Sorted-by-`DefPathHash` SHA-256 |
| :--- | :---: | :---: | :---: | :---: | :---: |
| `cold_t1_run1` (`-Z threads=1`) | `8,671` | `e77e97e5e40d0cbe` | `48104c80dc925bbd` | `11b299baf586e766` | `f8e340f2610693e3` |
| `cold_t1_run2` (`-Z threads=1`) | `8,671` | `e77e97e5e40d0cbe` | `48104c80dc925bbd` | `11b299baf586e766` | `f8e340f2610693e3` |
| `cold_t8_run1` (`-Z threads=8`) | `8,671` | `e77e97e5e40d0cbe` | `48104c80dc925bbd` | `11b299baf586e766` | `f8e340f2610693e3` |
| `cold_t8_run2` (`-Z threads=8`) | `8,671` | `e77e97e5e40d0cbe` | `48104c80dc925bbd` | `11b299baf586e766` | `f8e340f2610693e3` |
| `incr_t1_cold` (`-C incremental`, `-Z threads=1`) | `8,671` | `e77e97e5e40d0cbe` | `48104c80dc925bbd` | `11b299baf586e766` | `f8e340f2610693e3` |
| `incr_t1_warm` (`-C incremental` warm, `-Z threads=1`) | `8,671` | `e77e97e5e40d0cbe` | `48104c80dc925bbd` | `11b299baf586e766` | `f8e340f2610693e3` |
| `incr_t8_cold` (`-C incremental`, `-Z threads=8`) | `8,671` | `e77e97e5e40d0cbe` | `48104c80dc925bbd` | `11b299baf586e766` | `f8e340f2610693e3` |
| `incr_t8_warm` (`-C incremental` warm, `-Z threads=8`) | `8,671` | `e77e97e5e40d0cbe` | `48104c80dc925bbd` | `11b299baf586e766` | `f8e340f2610693e3` |

`tcx.mir_keys(())` preserves deterministic `LocalDefId` ordering across `-Z threads={1,8}` and unchanged warm incremental caches on `zerocopy`. Nevertheless, because inserting/deleting an unrelated item renumbers downstream `LocalDefId` indices and post-edit incremental caches can carry stale query graphs, TCB capture should still sort/key extracted MIR by `DefPathHash` and compile with `-C incremental` disabled.

---

### 5. Anti-Memorization, Non-Degeneracy Gates, and Minimal Multi-Tool Cartridge Interface

Basis: derived + literature + execution (`support/framework_cartridge_and_antidegeneracy.py --self-test`).

#### 5.1 Separating In-TCB Binary Soundness from Out-of-TCB Anti-Degeneracy

A sound verification tool can still be *trivially degenerate*—satisfying soundness vacuously without performing genuine reasoning. Trying to place statistical, benchmark, or metamorphic anti-degeneracy checks *inside* the TCB would bloat the TCB with non-deterministic test harnesses and false-reject legitimate conservative checkers (like Rust's borrow checker, which soundly rejects some safe programs). Instead, cleanly separate two layers:

| Layer | Responsibility | Properties Required | What It Blocks |
| :--- | :--- | :--- | :--- |
| **In-TCB Gate** (~50 LOC `CartridgeEnvelope.check_in_tcb`) | Binary soundness + bounded assumption disclosure | **Total, deterministic, certificate-checked**, zero statistics, zero tool-specific ASTs | Unchecked verdicts, unverified certificates, missing `horizon_k` for bounded checkers, **sneaky/buried assumptions** not present in the human-pinned disclosure lockfile. |
| **Out-of-TCB Gate** (CI / evaluation harness) | Anti-memorization & non-degeneracy | Parameterized infinite families, metamorphic perturbations, utility/preservation lower bounds | Lookup-table memorizers, reject-all / always-inconclusive tools, trivial `+∞`/`Top` inferrers, no-op optimizers, and abort-rewriting sanitizers—**without rejecting conservative checkers**. |

#### 5.2 Five Game-Resistant Anti-Degeneracy Mechanisms (Verified in `support/framework_cartridge_and_antidegeneracy.py`)

1. **Constructive Infinite Parameterized Family Acceptance Witnesses ($\forall n \in \mathbb{N},\; \mathrm{tool}(\mathrm{canonical\_family}(n)) = \mathrm{ACCEPT}$):** Defeats reject-all and always-inconclusive tools (and finite lookup tables) by requiring acceptance on a structurally clean infinite family (e.g., $n$-step safe slice loops or $n$-field `FromBytes` structs) that *every* legitimate conservative checker handles, without requiring completeness on arbitrary tricky safe programs.
2. **Metamorphic / Semantics-Preserving Perturbation Invariance:** Evaluates the tool on freshly generated alpha-renamed, dead-block-inserted, and CFG-permuted variants of both safe and buggy programs, failing any tool whose verdict flips under semantics-preserving rewrites (defeating lookup-table memorizers while passing conservative static analyzers whose transfer functions are invariant under alpha-renaming / unreachable blocks).
3. **Behavioral-Preservation & Utility Lower-Bound Obligations (for Compilers, Optimizers, Sanitizers, and Inferred Bounds):**
   - *Abort-rewriting sanitizers* (which trivially "prevent UB" by unconditionally aborting on safe inputs) fail the **normal-behavior preservation** check on safe programs.
   - *No-op optimizers* (which trivially preserve semantics by returning input unchanged) fail a **strict cost-reduction witness** on an optimizable benchmark family.
   - *Trivial $+\infty$/`Top` bound inferrers* fail a **finite nontriviality upper-bound witness** (`metric < TOP_SENTINEL`).
4. **Bounded, Diff-Gated Disclosure Channels (In-TCB):** Instead of free-form verbose logs where an agent could bury a fatal assumption (e.g., *"assuming all pointers are valid"* or an unexpanded SMT oracle rule), `CartridgeEnvelope.assumptions` is strictly constrained to a closed enumerated taxonomy (`CANONICAL_ASSUMPTION_CODES = {A01..A07}`) checked against a **human-pinned disclosure lockfile** (`approved_disclosure_lock`). Any unregistered code or newly introduced assumption fails closed in the TCB (`disclosure_lock_violation`), and `A05_BOUNDED_LOOP_HORIZON_K` mandates an explicit positive integer `horizon_k`.
5. **Minimal ~50-LOC Generic Cartridge Envelope Across Five Upstream Tools:**

| Upstream Tool | `certificate_format` | Pinned Independent `checker_id` | Mandatory Disclosure Codes | How Soundness Maps to `CartridgeEnvelope` |
| :--- | :--- | :--- | :--- | :--- |
| **Carcara** (SMT Alethe) | `alethe` | `carcara-rust-checker` | `A01_TARGET_ABI_LAYOUT` (+ `A07_ORACLE_TRUSTED_STEP` if coarse steps remain unexpanded) | Independent Rust Alethe checker replays resolution/theory proof steps. |
| **cake_lpr** (SAT LPR/LRAT) | `lpr` | `cake_lpr-hol4-verified-x86_64` | `[]` (for pure propositional UNSAT) | Machine-code-verified CakeML checker validates linear-time propagation redundancy proof. |
| **Alive2** (LLVM IR TV) | `alive2-smt` | `alive2-refinement-smt` | `A05_BOUNDED_LOOP_HORIZON_K`, `A04_DOWNSTREAM_LINKER_FIDELITY` | Per-function bounded refinement check (`src LLVM IR ⊑ tgt LLVM IR`); discharges `A03_DOWNSTREAM_LLVM_LOWERING` per checked pass. |
| **CompCert / CakeML** | `compcert-coq` | `coqchk-or-hol4-kernel` | `A04_DOWNSTREAM_LINKER_FIDELITY` | Verified compiler core (or validated backend pass) shrinks TCB to assembly/linker boundary. |
| **Kani** (CBMC) | `kani-cbmc` | `kani-cbmc-bounded-witness` | `A05_BOUNDED_LOOP_HORIZON_K` (+ mandatory `horizon_k > 0`), `A01_TARGET_ABI_LAYOUT` | Bounded proof up to explicit unwind `horizon_k`; `REJECT` carries concrete `counterexample_sha256`. |

Executing `python3 support/framework_cartridge_and_antidegeneracy.py --self-test` confirms `PASS` across all in-TCB lockfile/horizon rejections and all 5 degenerate tool classes while passing the legitimate conservative checker, real optimizer, and real sanitizer.

## Boundaries

- **Incremental MIR determinism *after source mutations* (`not examined`):** Section 4.2 measured cold vs. warm **unchanged** incremental builds (`-C incremental`) on `google/zerocopy@d633d6be`. Incremental rebuilds following partial edits (or parallel `collect_and_partition_mono_items` codegen unit partitioning under `-C codegen-units > 1`) were not perturbed in this probe; TCB extractors should therefore disable `-C incremental` and sort by `DefPathHash`.
- **Cross-crate LTO (`-C lto=fat|thin`) and `-Z build-std` flag drift (`not examined`):** Section 2 exercised standard `.rlib` cross-crate linking without LTO; `-C lto` exposes even non-inline non-generic upstream bitcode to downstream LLVM passes and target features, strictly widening the flag-drift surface.
- **`rustc_public` live driver compilation (`not examined`):** Section 4.1 audited the exact upstream `compiler/rustc_public` source at `3ef0c22cdb86ac42dc6b8f0f1ec36857daa6f2a1` rather than compiling a standalone `rustc_public` binary; `rustc_public`'s `unimplemented!()` panic sites (`convert/stable/mir.rs:267, 470, 775`) and `InlineAsmOperand` drops (`L702-705`) are directly verifiable from source.
- **Concrete runtime execution of `Carcara`, `cake_lpr`, `Alive2`, `CompCert`, `CakeML`, and `Kani` (`not examined`):** Section 5.2 maps their documented certificate formats and soundness boundaries onto the minimal `CartridgeEnvelope` and validates the envelope logic via a Python self-test harness rather than invoking those six external binaries.

## Evidence

- **Empirical Probes Preserved in `support/` (executed `2026-12-12` on `x86_64-unknown-linux-gnu` with `rustc 1.102.0-nightly (3ef0c22cd 2026-11-11)`):**
  - `support/probe_svh_perturbation_and_flag_drift.py`: Runs the 13-scenario `crate_0 → crate_a → crate_b` `StableCrateId`/`Svh` matrix, runtime `plain_add`/`inline_add`/`generic_add`/`inline_ptr_read`/`generic_ptr_read`/`core::ptr::read`/`catch_unwind` flag-drift tests, `-C panic=abort` vs. `panic=unwind` binary linking, and AVX2 `%ymm` assembly counting (`16` `%ymm` refs). Exited `0` with all assertions passing.
  - `support/probe_hostile_trait_and_vtable.py`: Demonstrates all four hostile downstream trait/vtable breaches (`unsafe_trait_oob: idx=1028, len=4`, `safe_deref_toctou: 8→0`, `safe_ord_cycle: transitivity_ok=false`, `dyn_vtable_sub: 0→3735928559`). Exited `0`.
  - `support/probe_zerocopy_mir_determinism.py`: Runs a `rustc_private` driver over unmodified `google/zerocopy@d633d6be90c9699564b24e856b1d51b4bcbe8f47` across 8 cold/incremental `-Z threads={1,8}` runs, verifying `8,671` MIR keys with identical `LocalDefId` order (`e77e97e5e40d0cbe`), `DefPathHash` order (`48104c80dc925bbd`), and MIR structural digest (`11b299baf586e766`). Exited `0`.
  - `support/framework_cartridge_and_antidegeneracy.py`: Executable ~50-LOC `CartridgeEnvelope` + disclosure lockfile + out-of-TCB anti-degeneracy gate self-test (`PASS`, `5` tool cartridge specs). Exited `0`.
- **Inspected Upstream Compiler Source (`source`):**
  - `rust-lang/rust@3ef0c22cdb86ac42dc6b8f0f1ec36857daa6f2a1`:
    - `compiler/rustc_public/src/mir/body.rs:L204-242, L494-539, L542-645` (`TerminatorKind`, `WithRetag`, `NonDivergingIntrinsic`, `StatementKind`, `Rvalue`).
    - `compiler/rustc_public/src/mir/alloc.rs:L15-29` (`GlobalAlloc`), `compiler/rustc_public/src/mir/mono.rs:L30-42` (`InstanceKind`).
    - `compiler/rustc_public/src/ty/tys.rs:L266-300, L1008-1025` (`Span`, `ProvenanceMap`, `Allocation`).
    - `compiler/rustc_public/src/crate_def.rs:L78-90` (`tool_attrs`), `compiler/rustc_public/src/lib.rs:L123-171` (`Crate`), `compiler/rustc_public/src/compiler_interface.rs:L630-890`.
    - `compiler/rustc_public/src/unstable/convert/stable/mir.rs:L155-215, L267, L334-348, L470, L490-496, L685-705, L775` (conversions, `InlineAsmOperand` drops, `unimplemented!()` sites).
- **Primary Literature Cited for Cartridge Mappings (`documentation` / literature):**
  - Bruno Andreotti, Hanna Lachnitt, Haniel Barbosa, *"Carcara: An Efficient Proof Checker and Elaborator for SMT Proofs in the Alethe Format"*, TACAS 2023.
  - Yong Kiam Tan, Marijn J. H. Heule, Magnus O. Myreen, *"cake_lpr: Verified Propagation Redundancy Checking in CakeML"*, TACAS 2021.
  - Nuno P. Lopes et al., *"Alive2: Bounded Translation Validation for LLVM"*, PLDI 2021.
  - Xavier Leroy, *"Formal Verification of a Realistic Compiler"* (CompCert), CACM 2009; Ramana Kumar et al., *"CakeML: A Verified Implementation of ML"*, POPL 2014; AWS `model-checking/kani` (CBMC bounded model checking for Rust).

## Revalidation

1. **Re-run the 13-scenario SVH perturbation & cross-crate flag-drift probe** (requires nightly `rustc` with `rustc-dev` installed):
   ```bash
   python3 -B support/probe_svh_perturbation_and_flag_drift.py --toolchain +nightly
   ```
   Expected: exit `0`; `StableCrateId` changes only under `c_metadata_alt`; `Svh` changes on `cfg_feature_active`, `opt_level_{2,3}`, `overflow_checks_no`, `ub_checks_no`, `panic_abort`, `remap_path_prefix`, `c_metadata_alt`, and `upstream_crate0_mutated`, and stays invariant under `cfg_unused` and `z_threads_{1,4}`; `inline_add` and `generic_add` return `0` while `plain_add` panics; `cb_panic_abort` compiles (`rc=0`) and aborts on `catch_panic`; `generic_sum_avx2_ymm_refs > 0`.
2. **Re-run the hostile downstream trait & `dyn Trait` vtable probe:**
   ```bash
   python3 -B support/probe_hostile_trait_and_vtable.py --toolchain +nightly
   ```
   Expected: exit `0`, confirming all four contract breaches (`unsafe_trait_oob`, `safe_deref_toctou`, `safe_ord_cycle`, `dyn_vtable_sub`).
3. **Re-run the `google/zerocopy` MIR determinism probe** (point `--zerocopy-dir` at a checkout of `google/zerocopy`):
   ```bash
   python3 -B support/probe_zerocopy_mir_determinism.py --toolchain +nightly --zerocopy-dir /tmp/zerocopy
   ```
   Expected: exit `0`, all 7 comparison runs matching `cold_t1_run1` on `mir_key_count`, `ordered_idx_sha256`, `ordered_dph_sha256`, and `ordered_full_sha256`.
4. **Re-run the cartridge & anti-degeneracy self-test (offline):**
   ```bash
   python3 -B support/framework_cartridge_and_antidegeneracy.py --self-test
   ```
   Expected: exit `0` with `"self_test": "PASS"`.
5. **Re-audit `compiler/rustc_public` on newer nightlies:**
   Diff `compiler/rustc_public/src/unstable/convert/stable/mir.rs` and `compiler/rustc_public/src/ty/tys.rs` past `3ef0c22cd` to check whether `ExpnData`, `CodegenFnAttrs`/`global_asm!`, structured `InlineAsmOperand`, or `WrapUnsafeBinder`/`TailCall` support have been added.
