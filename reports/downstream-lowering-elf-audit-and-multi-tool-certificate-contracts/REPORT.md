# Downstream Lowering, Compact ELF Post-Link Auditing, and Multi-Tool Outer-Gate Certificate Contracts

## Summary

Three empirical investigations close concrete trust-boundary gaps between IR-level verification and shipped native artifacts, and ground a tool-agnostic outer verification gate in four real non-Lean verification ecosystems:

1. **Zero-Divergence Phase-2 Manifest Replay & Single-Invocation Certifying Codegen (`rustc 1.102.0-nightly`, `google/zerocopy@d633d6be`):**
   - Capturing `zerocopy`'s Phase-1 build outputs (`effective_cfgs`, `--check-cfg` set, minimal `CARGO_PKG_*` + frozen `OUT_DIR` snapshot) allows replaying `rustc` directly in an empty working directory with **zero `build.rs` execution and zero `cargo` invocation** (`rc=0`), emitting MIR, `.rmeta`, and a production `libzerocopy.rlib` (9,036,962 B) that links and executes cleanly in a downstream binary. A companion synthetic crate whose `build.rs` generates Rust code in `OUT_DIR`, `--cfg`, and `cargo:rustc-env` also replays cleanly after `build.rs` is deleted from disk. However, `rustc` embeds the working directory inside `lib.rmeta`: independent replays in distinct directories produce identical `.mir` digests but distinct `.rlib`/`.rmeta` hashes unless `--remap-path-prefix <cwd>=/build` is supplied, which yields **bit-for-bit identical** `.rlib`, `.rmeta`, and `.mir` outputs.
   - `rustc 1.102.0-nightly` natively supports **single-invocation certifying builds** combining `-Z mir-opt-level=0 -Z mir-preserve-ub=yes` with `-C opt-level=3` and `--emit=mir,llvm-ir,link` (`rc=0` on both `zerocopy` and a downstream benchmark binary). `-Z mir-preserve-ub=yes` retains **1,105 `PlaceMention` UB markers** in `zerocopy.mir` (vs. `0` under default `-C opt-level=3` and `0` under `-Z mir-opt-level=0` alone) while generating **bit-for-bit identical LLVM IR** to `-Z mir-opt-level=0 -C opt-level=3`. Relative to default `-C opt-level=3`, the certifying build produces an **identical `.text` section size** (`262,822 B`, `0` B delta) and statistically indistinguishable runtime throughput (`46.651 ms` vs. `46.472 ms` median over 400 MiB scanned, `+0.39%`), while reducing `libzerocopy.rlib` size by `5.75%` (`9,195,098 B` vs. `9,756,302 B`) and compile time by `10.9%` (`2.600 s` vs. `2.919 s`).
2. **Compact Post-Link ELF64 Auditing (`support/elf_postlink_audit.rs`, 228 non-blank LOC, `#![forbid(unsafe_code)]`, zero dependencies):**
   - A 228-line pure-Rust ELF64 auditor reliably catches (`rc=2`) undeclared `.init_array`, `.preinit_array`, and `.fini_array` constructors (resolving PIE `R_X86_64_RELATIVE` addends to exact symbol names when unstripped, and still detecting slot-count violations via `SHT_*_ARRAY` and `DT_*_ARRAYSZ` even under `-C strip=symbols`), as well as injected `DT_NEEDED` shared libraries and `DT_RPATH`/`DT_RUNPATH` entries in both unstripped and stripped binaries.
   - On unstripped binaries (both non-LTO and `-C lto=fat`), it catches `-Wl,--wrap=<sym>` redirection (`__wrap_*` symbols) and forbidden `#[export_name]`/`#[no_mangle]` exports. Under `-C strip=symbols`, internal `--wrap` and `#[export_name]` artifacts disappear from `.dynsym` and become invisible to post-link inspection unless the policy fails closed on missing `.symtab` (`--require-symtab`). Crucially, when a strong static archive silently interposes on a weak symbol (`__attribute__((weak))`), the linker discards the weak object and emits only a single `STB_GLOBAL` definition—proving empirically that static-archive interposition is invisible post-link and must be prevented via pre-link input/archive auditing and link-manifest pinning.
3. **Second-Domain Grounding & Tool-Agnostic Outer-Gate Contract (`cake_lpr`, `Carcara`, SV-COMP Witnesses 2.0, Kani):**
   - Real-world checkers violate naive POSIX exit-code assumptions: CakeML-verified `cake_lpr` (`v1.0.0`, 642 KiB binary, `libc`-only, 309-LOC `basis_ffi.c`) exits **`rc=0` on rejected proofs** (empty proof, tampered CNF, missing args), communicating acceptance strictly via stdout `s VERIFIED UNSAT`; Rust Alethe SMT checker `Carcara` (`1.1.0`, 69 `Cargo.lock` packages, 6 proc-macros, 13 `build.rs` crates including `gmp-mpfr-sys`, 3 `unsafe` sites in `src/`) exits **`rc=0` for both `valid` and `holey`** (and `--allowed-rules` skips checking rules *without* even marking `holey`).
   - Incorporating bounded model checkers (`Kani` `--default-unwind` / `--no-unwinding-checks` / `--concrete-playback`) and witness validators (SV-COMP Witness 2.0 `violation_sequence` vs. `invariant_set` YAML) refines the outer gate into a canonical `VerdictEnvelope` with a six-variant `verdict_kind` taxonomy (`unbounded_proof`, `bounded_check(horizon)`, `refuted(replayable_witness)`, `holey_or_partial`, `inconclusive`, `rejected`), a 3-layer audit log, and strict isolation of Rust/MIR-specific details inside a domain cartridge.

## Applicability

This report extends—without duplicating—the cross-crate `StableCrateId`/`Svh` measurements, anti-vacuity probe, and initial five-field outer envelope in `compositional-multi-crate-verification-and-framework-certificate-primitives`.

- **Phase-2 Manifest Replay & Single-Invocation Codegen Probes (Section 1):** Executed on `x86_64-unknown-linux-gnu` using `rustc 1.102.0-nightly (3ef0c22cd 2026-11-11)` against `google/zerocopy@d633d6be90c9699564b24e856b1d51b4bcbe8f47` (`v0.8.66`, features `alloc,std,simd`) on `2026-12-11`. `-Z mir-opt-level`, `-Z mir-preserve-ub`, and `-Z ub-checks` are unstable nightly flags whose defaults and pass pipelines can change across compiler revisions. The microbenchmark characterizes memory-scanning and byte-casting workloads representative of `zerocopy`; compute-heavy or deeply abstracted generic crates where MIR inlining enables cross-function LLVM optimization may experience larger `-Z mir-opt-level=0` vs. default deltas.
- **ELF64 Post-Link Auditor & Negative Controls (Section 2):** Executed on `x86_64-unknown-linux-gnu` (`rustc 1.102.0-nightly`, GNU `ld` / `cc`, PIE ELF64 executables) on `2026-12-11`. Baseline `.init_array` counts depend on the Rust standard library and target CRT (specifically, `std` on Linux/glibc emits `std::sys::args::unix::imp::ARGV_INIT_ARRAY::init_wrapper` alongside `frame_dummy`, giving a baseline of 2 `.init_array` entries rather than 1). Findings about ELF sections and symbol visibility apply to ELF64 targets (`x86_64`, `aarch64`, `riscv64`, noting architecture-specific `R_*_RELATIVE` relocation type constants); Mach-O (`__mod_init_func`, `LC_LOAD_DYLIB`) and PE/COFF (`.CRT$XC*`, import tables) exhibit analogous structural boundaries with different container formats.
- **Multi-Tool Checker & Witness Contracts (Section 3):** Grounded in direct source inspection and live binary execution of `tanyongkiam/cake_lpr@033aad53d1733bd4b8ca41cf6f1b5fb5d84f8de2` (`cake_lpr/v1.0.0`, built on `x86_64-unknown-linux-gnu`), source inspection of `CakeML/cakeml@fcd52c7f1aef72f7588ced2855cbaadf1306704c` (`examples/lpr_checker/`), source and `cargo metadata` inspection of `ufmg-smite/carcara@7043482ea0335e4146a13449e264299fbb904e8b` (`v1.1.0`), source inspection of `model-checking/kani@2ab619d529aca4f3f24a175a4874adc0ae5b3f02` (`kani-0.68.0` lineage), and schema inspection of SV-COMP Witnesses (`sosy-lab/sv-witnesses@49f0e026928e76a1e0a095aa9b5f71cc3751b40c`, Witness 2.0 specification, and `goblint/analyzer@99091376887ebc76d8798a99367e699e8969b972` `src/witness/yamlWitnessType.ml`), all acquired on `2026-12-11`.

## Findings

### 1. Zero-Divergence Production Reuse of Frozen Phase-2 Manifests and Single-Invocation Certifying Codegen

Basis: execution (`support/probe_phase2_replay_and_codegen.py`) + source (`google/zerocopy@d633d6be`)

#### 1.1 Replaying Frozen Phase-2 Manifests Without `build.rs` Execution

In a two-phase verification architecture, Phase 1 runs untrusted build scripts (`build.rs`) and captures a frozen manifest—exact `OUT_DIR` files, emitted `cargo:rustc-cfg` / `cargo:rustc-check-cfg` / `cargo:rustc-env` directives, and normalized `rustc` arguments—so that Phase 2 (verification and/or production compilation) never re-executes `build.rs`.

Running `support/probe_phase2_replay_and_codegen.py` on `google/zerocopy@d633d6be` (`--features alloc,std,simd`) and on a synthetic `OUT_DIR`-generating crate established:

| Experiment | Phase-1 Build Script Output | Phase-2 Replay Environment | Replay `rc` | Emitted Artifacts & Downstream Link/Exec | Bit-for-Bit Determinism Across Independent Dirs |
| :--- | :--- | :--- | :--- | :--- | :--- |
| `zerocopy` (`v0.8.66`, `alloc,std,simd`) | 35 `cargo:` directives (`2` `rerun-if-changed`, `33` `rustc-check-cfg`), empty `OUT_DIR` (`0` files); `effective_cfgs`: `feature="alloc"`, `feature="simd"`, `feature="std"` | Empty working directory, `PATH`/`HOME` + minimal `CARGO_PKG_*` + frozen `OUT_DIR` only; **zero `cargo`, zero `build.rs`** | `0` (2.80–2.92 s) | `libzerocopy.rlib` (`9,036,962 B`), `libzerocopy.rmeta` (`8,773,419 B`), `zerocopy.mir` (`4,649,586 B`). Downstream consumer using `Unalign::read_from_bytes`, `transmute!`, `Ref::from_bytes`, `IntoBytes::as_bytes` links (`rc=0`) and prints `zerocopy_consumer_ok sum=0xaa403020583a2758` (`rc=0`). | **Without `--remap-path-prefix`:** `.mir` identical (`6d868e06...`), `.rlib`/`.rmeta` **differ** (different `cwd` strings embedded in `lib.rmeta`). **With `--remap-path-prefix <cwd>=/build`:** `.rlib` (`82d16065...`), `.rmeta`, and `.mir` are **100% bit-for-bit identical**. |
| Synthetic `OUT_DIR` codegen crate (`synth_outdir`) | `build.rs` writes `OUT_DIR/gen.rs` (`pub const GEN_MAGIC: u64 = 0x51a7_cafe;`), emits `cargo:rustc-cfg=synth_phase1_ok` and `cargo:rustc-env=SYNTH_STAMP=frozen_2026` | **`build.rs` deleted from disk** prior to replay; frozen `OUT_DIR` snapshot + `--cfg synth_phase1_ok` + `SYNTH_STAMP=frozen_2026` | `0` | `libsynth_outdir.rlib`, `.rmeta`, `.mir` emitted directly; downstream consumer links (`rc=0`) and prints `frozen_2026:0x51a7cafe` (`rc=0`). | Deterministic under fixed paths. |

**Key operational invariant (derived + execution):** Replaying a frozen Phase-2 manifest directly into `rustc` eliminates TOCTOU divergence between verification and production builds caused by non-deterministic or adversarial `build.rs` re-execution. However, `rustc` embeds the invocation working directory (`cwd`) inside the `.rmeta` member of `.rlib` archives (`ar tv` confirms identical `1970-01-01` timestamps and identical byte sizes, while `strings libzerocopy.rmeta` shows the raw `cwd` path). Reproducible certificate-to-artifact digest binding across machines or sandbox directories therefore requires canonicalizing paths with `--remap-path-prefix <cwd>=/build` (and remapping `OUT_DIR` / source roots).

#### 1.2 Single-Invocation Certifying Build (`-Z mir-opt-level=0 -Z mir-preserve-ub=yes` + `-C opt-level=3`)

A critical design question for MIR-based Rust verifiers is whether UB-preserved MIR capture (`-Z mir-opt-level=0 -Z mir-preserve-ub=yes`) and optimized production codegen (`-C opt-level=3`) can occur in the **exact same `rustc` invocation** (eliminating separate verification-vs.-release builds), and what code-size or runtime penalty disabling MIR optimizations incurs when LLVM `-C opt-level=3` remains enabled.

Note from `rustc -Z help` (`1.102.0-nightly`, `3ef0c22cd`):
- `-Z mir-preserve-ub=val`: *"keep place mention statements and reads in trivial SwitchInt terminators, which are interpreted e.g., by miri; implies -Zmir-opt-level=0 (default: no)"*.
- `-Z ub-checks=val`: *"emit runtime checks for Undefined Behavior (default: -Cdebug-assertions)"*.

Running four single-invocation `--emit=mir,llvm-ir,link` regimes on `google/zerocopy@d633d6be` and a downstream benchmark binary (`bench_zerocopy`, performing aligned `Ref::<&[u8], [u64]>::from_prefix_with_elems` + unaligned `Unalign::<u64>::read_from_bytes` + `transmute!` + `IntoBytes::as_bytes` over `25 × 16 MiB = 400 MiB`, checksum `0x2e66053a5c6049b6`, 9 timed trials each) yields:

| Regime (single `rustc` invocation, `--emit=mir,llvm-ir,link`) | `zerocopy` `rc` / compile time | `libzerocopy.rlib` size | `zerocopy.mir` `PlaceMention` count | `zerocopy.ll` lines / `define`s | `bench` `.text` size / bin size | `bench` `PlaceMention` / `scan_and_checksum` `.ll` lines | `bench` runtime median [min, max] (ms) | Delta vs. `M0` (`.text` / median runtime) |
| :--- | :--- | :--- | :--- | :--- | :--- | :--- | :--- | :--- |
| `M0_default_opt3`: `-C opt-level=3` (default MIR opt level 2) | `0` / `2.919 s` | `9,756,302 B` | `0` | `18` / `0` | `262,822 B` / `4,642,408 B` | `0` / `142` | `46.472` [`45.081`, `51.468`] | *(baseline)* |
| `M1_mir0_opt3`: `-Z mir-opt-level=0 -C opt-level=3` | `0` / `2.726 s` | `9,186,058 B` (`-5.84%`) | `0` | `103` / `8` | `262,822 B` / `4,642,408 B` | `0` / `142` | `46.710` [`45.721`, `51.741`] | `0 B` (`0.00%`) / `+0.51%` |
| `M2_mir0_preserve_ub_opt3`: `-Z mir-opt-level=0 -Z mir-preserve-ub=yes -C opt-level=3` | `0` / `2.600 s` | `9,195,098 B` (`-5.75%`) | **`1,105`** | `103` / `8` | **`262,822 B`** / `4,642,408 B` | **`8`** / `142` | **`46.651`** [`44.455`, `53.763`] | **`0 B` (`0.00%`)** / `+0.39%` |
| `M3_mir0_preserve_ub_ubchecks_opt3`: `M2` + `-Z ub-checks=yes` | `0` / `2.651 s` | `9,195,970 B` (`-5.74%`) | `1,105` | `103` / `8` | `262,822 B` / `4,642,408 B` | `8` / `142` | `55.572` [`47.227`, `76.701`] *(transient host jitter; identical `.ll`)* | `0 B` (`0.00%`) / *(LLVM proved checks away here)* |

Four concrete observations stand out:
1. **Single-invocation capture + `-C opt-level=3` works cleanly:** `rustc 1.102.0-nightly` emits UB-preserved MIR (`1,105` `PlaceMention` statements in `zerocopy.mir`, `8` in `bench_zerocopy.mir`) and fully LLVM-optimized `-C opt-level=3` object code in the same compiler invocation (`rc=0`).
2. **`-Z mir-opt-level=0` alone does NOT preserve `PlaceMention`:** `M1` still records `0` `PlaceMention` statements; `-Z mir-preserve-ub=yes` is strictly required for UB-faithful MIR capture.
3. **`-Z mir-preserve-ub=yes` has literally zero LLVM codegen cost over `-Z mir-opt-level=0`:** Running `diff -u` on `zerocopy.ll` and `bench_zerocopy.ll` between `M1` and `M2` produces **0 lines of diff** (bit-for-bit identical LLVM IR), because `PlaceMention` is a MIR-only semantic marker lowered to a no-op by `rustc_codegen_llvm`.
4. **LLVM `-C opt-level=3` absorbs MIR-level de-optimization on `zerocopy`:** Across `M0` vs. `M2`, the compiled benchmark binary has identical `.text` size (`262,822 B`), identical `scan_and_checksum` LLVM IR length (`142` lines), and equivalent median throughput (`46.472 ms` vs. `46.651 ms`), while `libzerocopy.rlib` is `5.75%` smaller and compiles `10.9%` faster in `M2` because MIR inlining does not inflate encoded crate metadata. (On `M3`, `zerocopy.mir` grows by `+2,164 B` due to runtime `ub_checks` branches; LLVM eliminated them on the aligned slice in `bench_zerocopy.ll`—`diff -u` vs. `M2` is empty—though crates with non-provable raw-pointer dereferences would retain runtime checks under `-Z ub-checks=yes`.)

---

### 2. Compact Pure-Rust Post-Link ELF64 Section and Symbol Auditing

Basis: execution (`support/elf_postlink_audit.rs` + `support/probe_elf_postlink_audit.py`) + source

#### 2.1 Zero-Dependency Pure-Rust Auditor Footprint

`support/elf_postlink_audit.rs` implements a standalone ELF64 little-endian section and symbol auditor under `#![forbid(unsafe_code)]` with **zero external crate dependencies** (Rust `std` only):
- **Size:** `244` total lines, **`228` non-blank lines**, `225` code-only lines.
- **Parsed ELF64 structures:** `Elf64_Ehdr`, `Elf64_Shdr` (`SHT_SYMTAB`, `SHT_DYNSYM`, `SHT_STRTAB`, `SHT_DYNAMIC`, `SHT_RELA`, `SHT_INIT_ARRAY`, `SHT_FINI_ARRAY`, `SHT_PREINIT_ARRAY`), `Elf64_Sym` (binding `STB_GLOBAL`/`STB_WEAK`, type `STT_GNU_IFUNC`, `st_shndx`, `st_value`), `Elf64_Dyn` (`DT_NEEDED`, `DT_RPATH`, `DT_RUNPATH`, `DT_INIT_ARRAYSZ`, `DT_FINI_ARRAYSZ`, `DT_PREINIT_ARRAYSZ`), and `Elf64_Rela` (`R_X86_64_RELATIVE` addends so PIE constructor tables resolve to their real target symbol addresses even when raw table slots are zero or pre-relocation).
- **Important Linux Rust baseline detail:** A clean `std` binary compiled on `x86_64-unknown-linux-gnu` has **2** `.init_array` entries (`_RNvNvNtNtNtNt...3std3sys4args4unix3imp15ARGV_INIT_ARRAY12init_wrapper` + `frame_dummy`), **1** `.fini_array` entry (`__do_global_dtors_aux`), **0** `.preinit_array` entries, and `DT_NEEDED = ["libgcc_s.so.1", "libc.so.6", "ld-linux-x86-64.so.2"]`. Setting `--max-init-array 1` on a Linux `std` binary would false-positive on Rust's own `argv` initializer; policies must baseline against the target's exact runtime CRT/std profile (and allow `0` or `1` only for `no_std` / static targets).

#### 2.2 Negative-Control Matrix: Catchable vs. Post-Link-Blind Surfaces

Executing `support/probe_elf_postlink_audit.py` across 13 compiled Rust/C ELF64 binaries establishes exact detection coverage and hard post-link blindness boundaries:

| Negative Control Case | Observed Runtime Effect | Stripped (`-C strip=symbols`)? | Auditor Result (without `--require-symtab`) | Auditor Result (with `--require-symtab`) | Exact Violation / Mechanism |
| :--- | :--- | :--- | :--- | :--- | :--- |
| `0_baseline_unstripped` | `out=42` | No (`has_symtab: true`) | **PASS** (`rc=0`) | **PASS** (`rc=0`) | 2 `.init_array`, 1 `.fini_array`, 0 `.preinit_array`, allowlisted `DT_NEEDED` |
| `0b_baseline_stripped` | `out=42` | Yes (`has_symtab: false`) | **PASS** (`rc=0`) | **FAIL** (`rc=2`: `missing_symtab`) | Fail-closed policy rejects stripped binaries |
| `a1_init_array_unstripped` (`#[link_section = ".init_array"]`) | `EVIL_INIT_CTOR_EXECUTED` before `main` | No | **FAIL** (`rc=2`) | **FAIL** (`rc=2`) | `init_array_exceeded: count=3 dt=3 max=2`; resolves `0x14dc0` → `...attack_init_array14evil_init_ctor` via `R_X86_64_RELATIVE` |
| `a1_init_array_stripped` | `EVIL_INIT_CTOR_EXECUTED` before `main` | Yes | **FAIL** (`rc=2`) | **FAIL** (`rc=2`) | `init_array_exceeded: count=3 dt=3 max=2` (**survives stripping** because loader requires `SHT_INIT_ARRAY`/`DT_INIT_ARRAYSZ`) |
| `a2_preinit_fini_unstripped` (`.preinit_array` + `.fini_array`) | `EVIL_PREINIT_EXECUTED` + `EVIL_FINI_EXECUTED` | No | **FAIL** (`rc=2`) | **FAIL** (`rc=2`) | `fini_array_exceeded: count=2 dt=2 max=1`, `preinit_array_exceeded: count=1 dt=1 max=0` (resolves both symbol names) |
| `a2_preinit_fini_stripped` | `EVIL_PREINIT_EXECUTED` + `EVIL_FINI_EXECUTED` | Yes | **FAIL** (`rc=2`) | **FAIL** (`rc=2`) | Both violations still caught (**survives stripping**) |
| `b_dt_needed_unstripped` (`#[link(name="evil_dep")]` + `-Wl,-rpath`) | `EVIL_SO_CTOR_EXECUTED`, `out=101` | No | **FAIL** (`rc=2`) | **FAIL** (`rc=2`) | `unexpected_dt_needed:libevil_dep.so`, `forbidden_rpath:<dir>` |
| `b_dt_needed_stripped` | `EVIL_SO_CTOR_EXECUTED`, `out=101` | Yes | **FAIL** (`rc=2`) | **FAIL** (`rc=2`) | Both violations still caught (**survives stripping** via `SHT_DYNAMIC`) |
| `c1_wrap_unstripped` (`-Wl,--wrap=verified_add_one`) | Hijacked: `0xdeadbeef` (disasm: `call <__wrap_verified_add_one>`) | No | **FAIL** (`rc=2`) | **FAIL** (`rc=2`) | `wrap_artifact:__wrap_verified_add_one(symtab)` |
| `c2_wrap_stripped` (`-Wl,--wrap=verified_add_one` + `-C strip=symbols`) | Hijacked: `0xdeadbeef` | Yes | **MISSED (`PASS`, `rc=0`)** | **FAIL** (`rc=2`: `missing_symtab`) | **Hard post-link limit:** `__wrap_*` is non-dynamic (`SHT_SYMTAB` only); stripping erases all symbol evidence |
| `c3_wrap_lto_unstripped` (`-C lto=fat` + `--wrap`) | Hijacked: `0xdeadbeef` (`call <__wrap_verified_add_one>`) | No | **FAIL** (`rc=2`) | **FAIL** (`rc=2`) | `wrap_artifact:__wrap_verified_add_one(symtab)` (fat LTO does not inline external C `.o` wrapper) |
| `c4_wrap_lto_stripped` (`-C lto=fat -C strip=symbols` + `--wrap`) | Hijacked: `0xdeadbeef` | Yes | **MISSED (`PASS`, `rc=0`)** | **FAIL** (`rc=2`: `missing_symtab`) | Same blindness as `c2`; requires `--require-symtab` or pre-link flag/object auditing |
| `d1_export_name_unstripped` / `d1_export_name_stripped` | Hijacked: `out=0xbad00029` | No / Yes | **FAIL** (`forbidden_symbol:hijacked_api`) / **MISSED (`PASS`)** | **FAIL** / **FAIL (`missing_symtab`)** | Unstripped `.symtab` catches unexpected `#[export_name]`; stripping erases internal non-exported symbol names |
| `d2_weak_only_unstripped` (`__attribute__((weak)) target_op`) | `target_op(41)=0x2a` (`readelf`: `FUNC WEAK DEFAULT`) | No | **FAIL** (`rc=2`, `--forbid-weak-defined`) | **FAIL** (`rc=2`) | `weak_defined:target_op` |
| `d2_weak_interposed_by_strong_archive` (`-lstatic=strong_hijack -lstatic=weak_verified`) | Hijacked: `target_op(41)=0xcafebabe` (`readelf`: `FUNC GLOBAL DEFAULT`) | No | **MISSED (`PASS`, `rc=0`)** | **MISSED (`PASS`, `rc=0`)** | **Hard post-link limit:** static `ld` discards the weak object entirely; final ELF shows only a normal `STB_GLOBAL` symbol! |

**Design consequence (derived from execution):** Post-link ELF64 auditing is cheap (~230 LOC, `#![forbid(unsafe_code)]`) and **100% effective even on stripped binaries** for loader-visible tables (`.init_array`, `.preinit_array`, `.fini_array`, `DT_NEEDED`, `DT_RPATH`/`DT_RUNPATH`), and effective on **unstripped** binaries for `--wrap` artifacts, `#[export_name]`, `STB_WEAK`, and `STT_GNU_IFUNC`. However, it is **provably incomplete** against (1) stripped binaries (where the gate MUST audit pre-strip or fail closed via `--require-symtab`), and (2) static-archive symbol interposition (strong-over-weak or duplicate-object link-order hijacking), which leaves no anomalous ELF metadata after `ld` resolves references. Closing those gaps requires pinning the linker invocation (`-C link-arg` allowlist, forbidding `--wrap` and custom linker scripts) and SHA-256 digests of every input `.rlib`/`.a`/`.o` in a pre-link manifest alongside the post-link ELF audit.

---

### 3. Concrete Second-Domain Grounding for Tool-Agnostic Outer Gates

To avoid designing a "tool-agnostic" outer verification gate that accidentally embeds Rust/MIR or Lean 4 assumptions, we inspected four concrete non-Lean verification checkers and witness contracts directly from primary repositories and live executions.

#### 3.1 `cake_lpr` (CakeML-Verified SAT LRAT/LPR Proof Checker)

Basis: source (`tanyongkiam/cake_lpr@033aad53`, `CakeML/cakeml@fcd52c7f`) + execution (`cake_lpr` built & run on `x86_64-unknown-linux-gnu`)

- **Repository, Tag & Verified Pedigree:** `tanyongkiam/cake_lpr@033aad53d1733bd4b8ca41cf6f1b5fb5d84f8de2` (tag `cake_lpr/v1.0.0`, final planned update of `cake_lpr`). The proof-checker logic and soundness theorem live in `CakeML/cakeml/examples/lpr_checker/` (`lprScript.sml`, `lpr_parsingScript.sml`, `satSemScript.sml`, `array/lpr_arrayFullProgScript.sml`). As recorded in `tanyongkiam/cake_lpr/README.md`, the pre-compiled assembly files `cake_lpr.S` (x86-64, `2,839,456 B`, SHA-256 `d20ceae0d8fe973a03a1ba8db623b2594161721ab9091305ae60cd581dcc78f7`) and `cake_lpr_arm8.S` (ARMv8, `2,668,365 B`, SHA-256 `50b63e18facbf1e6a814ab4bd5c9c9175d59ba3eb271286ffaabff5499c4852b`) were compiled from `CakeML@665f9b21712ad093e10a404ccc2f78e64a34aeef` verified in `HOL4@9783a49979c94c401ff8c0e51b2eefae7ea95ae3`.
- **Binary Size, Build & Dependencies:** Compiling `cc -O2 basis_ffi.c cake_lpr.S -o cake_lpr` (where `basis_ffi.c` is `309` lines of C, SHA-256 `bd498883fdc0577d734a771fe8197c5ff571f2abdd769b8dc95d46818db5cbbc`) produces a **`642 KiB` ELF64 binary** (`size`: `.text=516,292 B`, `.data=51,656 B`, `.bss=32 B`) dynamically linked **only** against `libc.so.6`, `linux-vdso.so.1`, and `ld-linux-x86-64.so.2`. Heap/stack limits default to `4096 MiB` each and are configured via wrapper flags `--CML_HEAP_SIZE=<n>` / `--CML_STACK_SIZE=<n>` (since July 2026, env vars `CML_HEAP_SIZE`/`CML_STACK_SIZE` are ignored).
- **Exact CLI, Stdout/Stderr, and Exit-Code Contract (Observed Execution):**
  - Valid proof (`./cake_lpr example.cnf example.lpr`): stdout `s VERIFIED UNSAT\n`, stderr empty, **`rc=0`**. Repeated runs are byte-for-byte deterministic (`diff` empty).
  - Empty/incomplete proof (`./cake_lpr example.cnf empty.lpr`): stdout empty, stderr `c empty clause not derived at end of proof\n`, **`rc=0`**!
  - Tampered CNF formula (`./cake_lpr tampered.cnf example.lpr`): stdout empty, stderr `c Checking failed at line: 10. Reason: clause not empty or singleton after reduction\n`, **`rc=0`**!
  - No arguments (`./cake_lpr`): usage printed to stderr, **`rc=0`**!
  - Only runtime/FFI fatal errors call non-zero `exit(3)` in `basis_ffi.c:57` (e.g., CakeML heap exhaustion).
  - **Outer-gate implication:** An outer gate that trusts POSIX `exit_code == 0` alone would accept **every rejected SAT proof**. The adapter contract for `cake_lpr` MUST require `exit_code == 0 ∧ stdout == "s VERIFIED UNSAT\n" ∧ stderr == ""` AND independently pin the SHA-256 of the DIMACS `.cnf` file passed as `argv[1]` (statement-origin binding: `lpr_arrayFullProgScript.sml`'s whole-program spec binds `s VERIFIED UNSAT` directly to the parsed DIMACS bytes of `argv[1]`, supporting text and binary LPR/LRAT proofs plus two-level transformation checking).

#### 3.2 `Carcara` (Rust Alethe SMT Proof Checker)

Basis: source + `cargo metadata` (`ufmg-smite/carcara@7043482ea0335e4146a13449e264299fbb904e8b`, `v1.1.0`)

- **Supply-Chain & TCB Footprint:**
  - `Cargo.lock` contains **`69` packages** (`3` workspace members: `carcara`, `carcara-macros`, `test-generator` + **`66` external packages**).
  - **Proc-macro crates (`6`):** `carcara-macros`, `clap_derive`, `rustversion`, `serde_derive`, `test-generator` (dev), `thiserror-impl`.
  - **`build.rs` crates (`13`):** `crossbeam-utils`, `getrandom`, `gmp-mpfr-sys`, `libc`, `libm`, `proc-macro2`, `quote`, `rug`, `rustix`, `rustversion`, `serde`, `serde_core`, `thiserror`. Notably, `rug` + `gmp-mpfr-sys` compile/link native C arbitrary-precision arithmetic (GMP/MPFR) via `build.rs`, placing C arithmetic FFI inside the checker binary's TCB.
  - **Codebase & `unsafe` footprint:** `carcara/src/` spans `98` `.rs` files (`38,728` total lines, `34,355` non-blank lines); `carcara-macros/src/` spans `4` files (`1,047` total / `956` non-blank lines). Within `carcara/src/`, `unsafe` appears in **only `3` locations** (`src/ast/rc.rs:97` `unsafe fn new_raw`, invoked at `src/ast/node.rs:125` and `src/ast/pool/storage.rs:50`), enforced by `#![deny(clippy::undocumented_unsafe_blocks)]` (`src/lib.rs:14`).
- **Exact CLI & Exit-Code Contract (`src/bin/cli/main.rs:48-63`, `src/lib.rs:82-95`):**
  - `carcara check <proof_file> [problem_file]` outputs one of three statuses:
    * `Status::Valid` → prints **`valid`** on stdout, **`exit 0`**.
    * `Status::Holey` → prints **`holey`** on stdout, **`exit 0`**!
    * `Err(e)` → logs error on stderr, prints **`invalid`** on stdout, **`exit 1`**.
  - **Outer-gate implication:** Like `cake_lpr`, `exit 0` is **insufficient** to signify a complete proof: a `holey` proof exits `0` and MUST map to `verdict_kind = "holey_or_partial"` rather than `"unbounded_proof"`.
- **Statement-Origin Binding (`src/checker/mod.rs:299-350`):**
  - Every Alethe `(assume ...)` command is checked by `Checker::check_assume` against `problem.premises` parsed from the SMT-LIB2 `problem_file`. In default `--check-granularity normal` mode, `check_assume` accepts polymorphic equality modulo equality-reordering and n-ary associativity (`Polyeq::new().mod_reordering(true).mod_nary(true)`); in strict `--check-granularity elaborated` mode (`config.elaborated = true`), exact structural equality (`premises.contains(term)`) is enforced. Furthermore, if `problem_file` is omitted on the CLI, Carcara infers its path from `proof_file`—an outer gate must always pass an explicit, SHA-256-pinned `problem_file`.
- **Exact Soundness Caveats & Policy-Sensitive Flags (`src/checker/mod.rs:134-156, 429-456`, `src/bin/cli/app.rs:118-235`):**
  1. **`hole` & `lia_generic` rules:** Both set `self.is_holey = true` (unverified proof obligations that produce `Status::Holey` with `exit 0`).
  2. **`--ignore-unknown-rules` (`-i`):** Downgrades unrecognized Alethe rules from `CheckerError::UnknownRule` to `self.is_holey = true`.
  3. **`--allowed-rules <rule>...` (CRITICAL):** Skips checking listed rules **without setting `is_holey = true`** (`src/checker/mod.rs:139`: *"Steps that use these rules do not make the proof holey"*). An outer gate MUST forbid `--allowed-rules` (and record exact CLI flags in its audit log) to prevent silent soundness bypass.
  4. **`--allow-int-real-subtyping`:** Permits `Int`-sorted terms inside `Real` arithmetic operators during parsing, relaxing standard SMT-LIB2 strict sort checking.
  5. **External rule delegation (`-x <rule>=<tool>`, `--sat-ref-checker`, `--check-hole-rewrites`):** Delegates proof steps to unverified external tools (or RARE/egglog); notably `src/checker/mod.rs:432` carries an explicit `// TODO: only passing args, not conclusion?` caveat on custom `-x` rule checkers.
  6. **Skolemization & Hilbert choice (`sko_ex`, `sko_forall`, `choice`/`epsilon`):** Alethe encodes quantifier skolemization via Hilbert's $\varepsilon$-operator (`choice` binders in `src/checker/rules/subproof.rs:478-571` and `src/checker/sat_refutation.rs:158-246`), requiring classical choice plus context capture-avoidance checks (`check_outbound_capture`, `check_non_idempotent_context`).

#### 3.3 SV-COMP Verification Witnesses 2.0 and Kani Bounded Model Checking

Basis: normative specification (`SV-COMP Witnesses 2.0`) + source (`sosy-lab/sv-witnesses@49f0e026`, `goblint/analyzer@99091376`, `model-checking/kani@2ab619d5`)

- **SV-COMP Verification Witnesses 2.0 YAML Schema:**
  Replacing legacy GraphML (v1.0) and the early v0.1 `loop_invariant` prototype (`sosy-lab/sv-witnesses@49f0e026` `README-YAML.md`), SV-COMP Witness 2.0 (implemented e.g. in `goblint/analyzer@99091376` `src/witness/yamlWitnessType.ml`) represents every witness file as a UTF-8 YAML array of self-describing entries:
  - **`entry_type`:** Strictly distinguishes **`violation_sequence`** (a counterexample / refutation trace) from **`invariant_set`** (a correctness witness supplying inductive invariants).
  - **`metadata`:**
    * `format_version`: `"2.0"` (or `"2.1"` with function-contract / transition-invariant extensions).
    * `uuid`: RFC 4122 unique entry identifier; `creation_time`: ISO 8601 timestamp.
    * `producer`: `{ name, version, configuration?, description?, command_line? }`.
    * `task`: `{ input_files: [path...], input_file_hashes: { path: sha256... }, specification: "CHECK(...)", data_model: "ILP32" | "LP64", language: "C" | ... }` — providing cryptographic statement-origin binding between the witness and exact source file SHA-256 digests plus ABI data model.
  - **`content`:**
    * For `violation_sequence`: ordered list of `segment`s, each containing zero or more `avoid` waypoints followed by one `follow` waypoint (with `type ∈ {assumption, branching, function_enter, function_return, target}`, `location: {file_name, line, column?, function?}`, and optional `constraint: {value, format}`), terminating at a single `target` waypoint marking the property violation.
    * For `invariant_set`: set of `invariant` entries (`type ∈ {loop_invariant, location_invariant}`, plus v2.1 `loop_transition_invariant`, `location_transition_invariant`, `function_contract`) bound to `location` + `value` + `format`.
- **Kani / CBMC Bounded-Check & Concrete-Playback Contract (`model-checking/kani@2ab619d5`, `kani-0.68.0`):**
  - **Bounded horizon & unwinding soundness (`kani-driver/src/args/mod.rs:255,416,617,630-632`, `kani-driver/src/call_cbmc.rs:351-355`):**
    * Loop/recursion horizons are set via `--default-unwind <N>`, `--unwind <N>`, or `#[kani::unwind(N)]`.
    * By default (`CheckArgs::unwinding_on() == true`), Kani passes `--no-self-loops-to-assumptions` and enables CBMC unwinding assertions—so if any loop exceeds bound `N`, verification **fails** rather than silently truncating executions, meaning a passing run with unwinding assertions enabled has actually covered all reachable loop iterations within `N` (though still bounded by input/collection sizes and CBMC memory/stubs!).
    * Passing `--no-unwinding-checks` (or `--no-default-checks`) instructs Kani to emit CBMC's `--no-unwinding-assertions` (`call_cbmc.rs:351-352`), which turns exceeded loop bounds into **silent assumptions**—a passing result under `--no-unwinding-checks` is strictly a **bounded check up to horizon `N`** (`bounded_check(horizon)`), NEVER an unbounded proof!
  - **Outcome & Replayable Counterexample Contract (`kani-driver/src/cbmc_output_parser.rs`, `kani-driver/src/call_cbmc.rs:108-120`, `kani-driver/src/concrete_playback/test_generator.rs`):**
    * Kani distinguishes `VerificationStatus::{Success, Failure}` and `FailedProperties::{None, PanicsOnly, Other}` over per-property `CheckStatus` values (including `Success`, `Failure`, `Unreachable`, `Undetermined`, `Satisfied`/`Unsatisfiable` for `cover`, and `Error`).
    * With `-Z concrete-playback --concrete-playback=print|inplace`, Kani extracts concrete `kani::any()` byte sequences from CBMC counterexample traces (`extract_harness_values`) and synthesizes a runnable Rust `#[test]` unit test (`kani playback`), turning a solver refutation into an independently **replayable concrete witness** (`refuted(replayable_witness)`).

#### 3.4 Minimal Tool-Agnostic Outer-Gate Contract (`VerdictEnvelope` + 3-Layer Audit Log)

Basis: derived (synthesized from Sections 1–3, extending the five-field envelope of `compositional-multi-crate-verification-and-framework-certificate-primitives`)

The four concrete tools above (`cake_lpr`, `Carcara`, SV-COMP Witnesses 2.0, Kani) plus Lean 4 MIR verification demonstrate that a genuinely tool-agnostic outer gate CANNOT assume (a) `exit_code == 0` implies valid proof, (b) every tool returns a binary `PASS`/`FAIL`, or (c) every verified subject is a Rust crate. Instead, the minimal outer-gate contract consists of:

1. **Canonical `VerdictEnvelope` Schema (`verdict-envelope/1`):**
   ```json
   {
     "schema_version": "verdict-envelope/1",
     "verdict_kind": "unbounded_proof | bounded_check | refuted | holey_or_partial | inconclusive | rejected",
     "verdict_detail": {
       "horizon": { "kind": "unwind_bound", "value": 16, "unwinding_assertions": false },
       "witness": { "format": "sv-witness-2.0 | kani-playback-test", "sha256": "<hex>", "replayed": true },
       "holes": { "count": 0, "rules": [] }
     },
     "subject_binding": {
       "subject_kind": "rust-crate | dimacs-cnf | smtlib2-problem | c-program",
       "input_digests": { "<canonical-path>": "<sha256>" },
       "claim_spec_digest": "<sha256>",
       "context_digest": "<sha256 of canonicalized flags, target/data_model, feature set>"
     },
     "checker": {
       "name": "lean4-kernel | con-ron | cake_lpr | carcara | kani-cbmc | witness-validator",
       "version": "<pinned commit/tag>",
       "binary_sha256": "<hex>",
       "effective_flags": [],
       "adapter_parse_rule": "exact-stdout-token | status-enum | json-schema"
     },
     "certificate": {
       "format": "lean4-ndjson | lrat-bin | alethe | sv-witness-2.0-yaml | kani-cbmc-trace",
       "sha256": "<hex>"
     },
     "audit_layers": {
       "layer1_capture": { "manifest_sha256": "<hex>", "build_scripts_executed_in_phase2": false },
       "layer2_ir_or_logic_check": { "tcb_components": [], "unproved_assumptions": [], "external_dependencies": [] },
       "layer3_downstream_artifact": {
         "trust_boundary": "logic-only | ir-only | single-invocation-codegen-plus-elf-audit | binary-tv",
         "artifact_sha256": "<hex>",
         "postlink_audit_sha256": "<optional hex>"
       }
     }
   }
   ```
2. **Six-Variant `verdict_kind` Taxonomy (Mandatory Mapping Across Tools):**

| `verdict_kind` | Meaning & Promotion Eligibility | Concrete Mapping Across Grounded Tools |
| :--- | :--- | :--- |
| `unbounded_proof` | Complete, hole-free proof for all inputs under stated semantics/TCB | Lean kernel (`0 sorry`, allowed axioms only); `cake_lpr` (`rc=0 ∧ stdout=="s VERIFIED UNSAT\n" ∧ stderr==""`); `Carcara` (`rc=0 ∧ stdout=="valid\n"`, no `--allowed-rules`); SV-COMP validated `invariant_set`; Kani only when all loops proved bounded with `unwinding_assertions=true` and unbounded inputs (never when `--no-unwinding-checks` is set). |
| `bounded_check(horizon)` | No counterexample found within explicit finite bound(s) | Kani with `--no-unwinding-checks` or bounded symbolic collection sizes (`horizon` explicitly records `unwind_bound`, input size bounds, `unwinding_assertions`). Never silently promoted to `unbounded_proof`. |
| `refuted(replayable_witness)` | Concrete property violation with attached machine-checkable/replayable witness | SV-COMP `violation_sequence` validated by independent validator; Kani `VerificationStatus::Failure` with `--concrete-playback` passing `cargo test` reproduction. |
| `holey_or_partial` | Structurally checked proof containing unproved gaps, trusted rewrites, or waivers | `Carcara` `rc=0 ∧ stdout=="holey\n"` (`hole`/`lia_generic`/`--ignore-unknown-rules`); Lean proofs with `sorryAx` or `trusted_waiver` dependencies. **Strictly distinct from `unbounded_proof` even when checker exits `0`.** |
| `inconclusive` | Resource exhaustion, timeout, solver `unknown`, or `Undetermined` check | `cake_lpr` `exit(3)` heap exhaustion; CBMC `CheckStatus::Undetermined` / `Error`; timeout/OOM. |
| `rejected` | Invalid certificate, syntax/parse error, statement-origin mismatch, or policy violation | `cake_lpr` `rc=0` with `c ...` on stderr; `Carcara` `exit 1` (`invalid`); ELF auditor `rc=2` (`init_array_exceeded`, `unexpected_dt_needed`, `missing_symtab`, `wrap_artifact`). |

3. **Three-Layer Audit Log Separation:**
   - **Layer 1 (`layer1_capture`):** Frozen build/preprocessing manifest (for Rust: `OUT_DIR` snapshot, `effective_cfgs`, `effective_envs`, `--remap-path-prefix`, proving `build_scripts_executed_in_phase2: false`; for C/SV-COMP: preprocessed translation unit + `data_model`; for SAT/SMT: raw `.cnf`/`.smt2` SHA-256).
   - **Layer 2 (`layer2_ir_or_logic_check`):** Logic/IR proof checker identity, exact policy flags (explicitly banning flag-level soundness escapes like Carcara's `--allowed-rules` or Lean's `ofReduceBool`), unproved assumptions, and compositional dependency digests.
   - **Layer 3 (`layer3_downstream_artifact`):** Explicit downstream trust boundary—whether the artifact is pure logic (`cake_lpr`/`Carcara`), IR-only, single-invocation certifying codegen + link-manifest + ELF64 post-link audit (Sections 1–2), or full binary translation validation.
4. **Domain-Cartridge Boundary — Rust/MIR Assumptions That MUST Stay Out of the Generic Outer Gate:**
   The outer gate processes only `VerdictEnvelope` JSON, content-addressed byte digests, pinned checker binaries, and explicit adapter parse rules. The following Rust/MIR concepts belong **strictly inside a Rust/MIR domain cartridge** and must NOT leak into the outer gate schema or verification logic:
   - Cargo workspace graphs, feature unification, `build.rs` directives (`cargo:rustc-cfg`/`OUT_DIR`), and proc-macro expansion mechanics;
   - `rustc` internals (`StableCrateId`, `Svh`, `DefId`/`DefPathHash`, `.rlib`/`.rmeta` archive structure, `-Z mir-opt-level=0 -Z mir-preserve-ub=yes`, `PlaceMention` semantics);
   - Rust aliasing/borrow/validity semantics (Stacked/Tree Borrows, `UnsafeCell`, niche validity, `#[repr(C)]`/layout rules);
   - Target-specific ABI/CRT expectations (such as Linux `std`'s `ARGV_INIT_ARRAY::init_wrapper` + `frame_dummy` baseline, ELF `R_X86_64_RELATIVE` relocations, or `DT_NEEDED` libc allowlists);
   - Lean-specific formats (`.olean`, Lake toolchains, `#print axioms`, `MirAst`/`MirSemantics` ASTs).

## Boundaries

- **Not examined:**
  - Single-invocation `-Z mir-opt-level=0 -Z mir-preserve-ub=yes -C opt-level=3` runtime deltas on heavily generic, iterator-dense, or async-state-machine crates beyond `zerocopy` and the 400 MiB memory-scanning benchmark (where MIR inlining or NRVO could have larger effects than observed on `zerocopy`).
  - Live execution of `Carcara` or `Kani` binaries on a benchmark corpus (their CLI contracts, dependency footprints, and soundness flags were established by direct source inspection and `cargo metadata`; `cake_lpr` was both source-inspected and live-executed).
  - Non-ELF binary formats (Mach-O on macOS, PE/COFF on Windows) and non-`x86_64` ELF relocations (`R_AARCH64_RELATIVE`, `R_RISCV_RELATIVE`) in `support/elf_postlink_audit.rs`.
  - Pre-link static-archive (`.a`/`.rlib`) object-by-object symbol auditing (e.g., parsing `ar` headers to reject duplicate or weak-overriding definitions across archives before invoking `ld`).
  - `PT_DYNAMIC`-only parsing for ELF binaries whose section header table (`e_shoff == 0`) has been completely stripped with `sstrip` (our compact auditor fails closed with `"Missing section header table"` on such binaries).
- **Known not to apply:**
  - Relying solely on POSIX `exit_code == 0` is **unsound** for both `cake_lpr` (`rc=0` on rejected proofs) and `Carcara` (`rc=0` on `holey` proofs).
  - Replaying a frozen Phase-2 manifest across distinct working directories does **not** yield bit-for-bit identical `.rlib`/`.rmeta` outputs without `--remap-path-prefix` (because `rustc` embeds `cwd` into `lib.rmeta`).
  - `-Z mir-opt-level=0` alone does **not** preserve MIR `PlaceMention` UB statements (`0` preserved vs. `1,105` with `-Z mir-preserve-ub=yes`).
  - Post-link ELF64 inspection alone **cannot** detect `-Wl,--wrap` or `#[export_name]` hijacking after `-C strip=symbols` (unless failing closed on `missing_symtab`), and **cannot** detect strong-over-weak static-archive symbol interposition even on unstripped binaries.
  - `Kani` passing under `--no-unwinding-checks` (`--no-unwinding-assertions`) is **not** an unbounded proof.

## Evidence

### Preserved Runnable Probes in `support/`

- `support/probe_phase2_replay_and_codegen.py`: Reproduces Section 1 (Phase-1 `zerocopy` capture, clean Phase-2 frozen-manifest replay with and without `--remap-path-prefix`, downstream binary link/execution, synthetic deleted-`build.rs` `OUT_DIR` replay, and the 4-regime `M0`–`M3` single-invocation certifying build + benchmark).
- `support/elf_postlink_audit.rs`: Zero-dependency `#![forbid(unsafe_code)]` ELF64 section/symbol auditor (`244` total lines, `228` non-blank lines, `225` code-only lines).
- `support/probe_elf_postlink_audit.py`: Reproduces all 13 negative-control ELF64 binaries and audit checks reported in Section 2.2.

### Primary Upstream Sources & Exact Coordinates (Observed `2026-12-11`)

- **`rust-lang/rust`** `rustc 1.102.0-nightly (3ef0c22cd 2026-11-11)` on `x86_64-unknown-linux-gnu`: `rustc -Z help` definitions of `-Z mir-opt-level`, `-Z mir-preserve-ub`, and `-Z ub-checks`; live execution via `support/probe_phase2_replay_and_codegen.py` and `support/probe_elf_postlink_audit.py`.
- **`google/zerocopy@d633d6be90c9699564b24e856b1d51b4bcbe8f47`** (`v0.8.66`): `zerocopy/Cargo.toml`, `zerocopy/build.rs`, `zerocopy/src/lib.rs` compiled with `--features alloc,std,simd`.
- **`tanyongkiam/cake_lpr@033aad53d1733bd4b8ca41cf6f1b5fb5d84f8de2`** (`cake_lpr/v1.0.0`): `README.md`, `Makefile`, `basis_ffi.c` (`309` lines, `exit(3)` at `L57`, `exit(0)` at `L248`), `cake_lpr.sha256` (`cake_lpr.S` SHA-256 `d20ceae0d8fe973a03a1ba8db623b2594161721ab9091305ae60cd581dcc78f7`, `2,839,456 B`), `example.cnf`, `example.lpr`; compiled with `cc -O2` to a `642 KiB` ELF64 binary and executed on valid, empty, tampered-CNF, and zero-arg inputs.
- **`CakeML/cakeml@fcd52c7f1aef72f7588ced2855cbaadf1306704c`**: `examples/lpr_checker/README.md` and `examples/lpr_checker/array/lpr_arrayFullProgScript.sml`.
- **`ufmg-smite/carcara@7043482ea0335e4146a13449e264299fbb904e8b`** (`v1.1.0`): `Cargo.toml`, `Cargo.lock` (`69` packages; `cargo metadata` confirming `6` proc-macro crates and `13` `build.rs` crates), `src/lib.rs:L14,L82-95` (`Status::{Valid, Holey}`), `src/bin/cli/main.rs:L48-63` (`exit 0` on both `Valid`/`Holey`, `exit 1` on `Err`), `src/bin/cli/app.rs:L118-235` (`--allow-int-real-subtyping`, `--ignore-unknown-rules`, `--allowed-rules`, `--check-granularity`, `-x`, `--check-hole-rewrites`), `src/checker/mod.rs:L134-156,L299-350,L429-456` (`check_assume`, `is_holey`, `allowed_rules`), `src/checker/rules/subproof.rs:L478-571` (`sko_ex`/`sko_forall`), `src/checker/sat_refutation.rs:L158-246` (`choice`/`epsilon`), and `src/ast/{rc.rs:L97,node.rs:L125,pool/storage.rs:L50}` (the `3` `unsafe` occurrences).
- **`sosy-lab/sv-witnesses@49f0e026928e76a1e0a095aa9b5f71cc3751b40c`** (`README-YAML.md`), **`goblint/analyzer@99091376887ebc76d8798a99367e699e8969b972`** (`src/witness/yamlWitnessType.ml`), and the SV-COMP Witnesses 2.0 YAML specification (`violation_sequence` vs. `invariant_set`, `metadata.task.input_file_hashes`, `segment`/`waypoint` `follow`/`avoid`/`target`).
- **`model-checking/kani@2ab619d529aca4f3f24a175a4874adc0ae5b3f02`** (`kani-0.68.0`): `kani-driver/src/args/mod.rs:L247-260,L414-417,L615-633`, `kani-driver/src/call_cbmc.rs:L108-120,L351-355`, `kani-driver/src/cbmc_output_parser.rs:L158-175,L364-386`, and `kani-driver/src/concrete_playback/test_generator.rs:L1-95`.

## Revalidation

Each claim can be revalidated cheaply and independently:

1. **Phase-2 Replay & Single-Invocation Certifying Build (after upgrading `rustc` or `zerocopy`):**
   ```bash
   python3 support/probe_phase2_replay_and_codegen.py --zerocopy-dir /path/to/zerocopy/crate
   ```
   Confirm `deterministic_with_remap_rlib == true`, `consumer_exec_rc == 0`, `M2.zerocopy.mir_place_mentions > 0`, and that `M2.bench.text_bytes` and `M2.bench.median_ms` stay within budget of `M0`. If `rustc` adds a new `PlaceMention`-affecting pass or alters `-Z mir-preserve-ub`, `mir_place_mentions` or `diff` between `M1` and `M2` LLVM IR will flag it immediately.
2. **ELF64 Post-Link Auditor (after upgrading `rustc`, `glibc`, or linker `ld`/`lld`/`mold`):**
   ```bash
   python3 support/probe_elf_postlink_audit.py --auditor-src support/elf_postlink_audit.rs
   ```
   Confirm baseline `.init_array` / `DT_NEEDED` counts for the target CRT/std, that `a1`/`a2`/`b` fail (`rc=2`) on both unstripped and stripped binaries, that `c1`/`c3`/`d1_unstripped`/`d2_weak_only` fail (`rc=2`), and that `--require-symtab` fails closed (`rc=2`) on all stripped cases.
3. **Upstream Checker CLI & Soundness-Flag Contracts (after bumping `cake_lpr`, `Carcara`, Witness 2.0, or `Kani`):**
   - `cake_lpr`: run `./cake_lpr example.cnf /dev/null; echo $?` to check whether rejected proofs still exit `0` and verify `sha256sum -c cake_lpr.sha256`.
   - `Carcara`: diff `src/bin/cli/main.rs` (`Command::Check`), `src/lib.rs` (`Status`), and `src/checker/mod.rs` (`is_holey`, `allowed_rules`, `check_assume`) and re-run `cargo metadata --format-version 1` to audit proc-macro and `build.rs` dependency growth.
   - `Kani`: diff `kani-driver/src/call_cbmc.rs` (`--no-unwinding-assertions`) and `kani-driver/src/args/mod.rs` (`CheckArgs::unwinding_on`, `concrete_playback`).
