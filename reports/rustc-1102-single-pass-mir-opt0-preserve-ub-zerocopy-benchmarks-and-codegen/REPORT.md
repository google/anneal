# `rustc 1.102` Single-Pass `-Z mir-opt-level=0 -Z mir-preserve-ub=yes` Codegen Audit, `google/zerocopy` Throughput/Size Benchmarks, and Pre-Steal Capture

## Summary

- **`-Z mir-preserve-ub=yes` emits ZERO live runtime UB-check traps, `precondition_check` calls, or `panic_nounwind` calls into `-C opt-level={3,s,z}` release binaries.**
  - On `rustc 1.102.0-nightly` (`3ef0c22cd`, LLVM `23.1.5`), `-Z mir-preserve-ub=yes` solely preserves MIR `PlaceMention` statements (18 vs. 0 across our 12-symbol `zerocopy` probe) and reads in trivial `SwitchInt` terminators while implying `-Z mir-opt-level=0`. `PlaceMention` lowers to **0** LLVM IR and **0** machine instructions in `rustc_codegen_ssa`.
  - Runtime UB precondition checks are controlled by the **orthogonal unstable flag `-Z ub-checks=yes|no`** (note: `-C ub-checks=no` does **not** exist and fails with `error: unknown codegen option: 'ub-checks'`), which defaults to `-C debug-assertions` (**off** in release builds). Across all 12 probe symbols on both `x86_64-unknown-linux-gnu` and `thumbv7m-none-eabi`, `rustc 1.102.0-nightly (-C opt-level=3 -Z mir-opt-level=0 -Z mir-preserve-ub=yes)` produces **100% identical** LLVM IR instruction counts (`175` x86-64 / `172` thumbv7m), `0` UB-check/panic calls, `0` trap instructions, identical assembly instruction counts (`129` x86-64 / `191` thumbv7m), and identical `.text` bytes (`707 B` x86-64 / `626 B` thumbv7m) as both `-Z mir-opt-level=0` alone and explicit `-Z ub-checks=no`.
  - Enabling `-Z ub-checks=yes` explicitly adds **10 `core::panicking::panic_nounwind_fmt` calls**, inflates probe `.text` by **3.69x** on x86-64 (`707 B` -> `2,609 B`) and **4.19x** on `thumbv7m-none-eabi` (`626 B` -> `2,622 B`), and adds **+25,024 B (+7.6%)** `.text` on the full x86-64 benchmark binary (`329,272 B` -> `354,296 B`).
- **Disabling MIR optimizations (`-Z mir-opt-level=0`) causes a 1.76x–1.79x throughput regression on non-`#[inline]` cross-crate calls without LTO, which `-C lto=thin` completely recovers; all intra-crate/`#[inline]` `google/zerocopy` hot loops and `async fn` `Future` sizes show zero regression.**
  - On 9 of 10 x86-64 workloads exercising unmodified `google/zerocopy` (`0.8.66`) and `core` indexing (`ref_from_bytes`, `mut_from_bytes`, `read_from_bytes`, `as_bytes`, `transmute_ref!`, slice `ref_from_bytes`, checked/unchecked indexing, and big-endian packet framing + Adler-32), `rustc 1.102.0-nightly (LLVM 23.1.5, -C opt-level=3 -Z mir-opt-level=0 -Z mir-preserve-ub=yes)` runs at **0.82x–1.01x** of `rustc 1.102.0-nightly (LLVM 23.1.5, -C opt-level=3, default MIR opt=2)`.
  - On the non-`#[inline]` cross-crate wrapper workload (`w7_cross_crate_wrapper`, no LTO), disabling MIR `Inline` (`3-2-004.Inline`) regresses median latency from **`1.54 ns/op` to `2.71 ns/op` (1.76x slower)** because LLVM `-O3` cannot see non-`#[inline]` callee bodies across `.rlib` boundaries without LTO. Enabling `-C lto=thin` eliminates the regression entirely (`1.25 ns/op` vs. `1.23 ns/op`, **0.98x**).
  - Stripped `.text` binary-size overhead of `-Z mir-opt-level=0 -Z mir-preserve-ub=yes` relative to default MIR opt=2 is **`+0 B` at `-C opt-level=s` and `-C opt-level=z`** on both `x86_64-unknown-linux-gnu` and `thumbv7m-none-eabi` (both with and without `-C lto=thin`), and **`+16 B` (+0.005%)** on x86-64 / **`+28 B` (+0.99% no LTO) and `+2 B` (+0.45% thin LTO)** on `thumbv7m-none-eabi` at `-C opt-level=3`.
  - Coroutine `StateTransform` runs in MIR Phase 2 (`2-2-010.StateTransform`), *before* `mir-opt-level` Phase 3; across 7 tested `async fn` patterns, `size_of_val(&fut)` is **100% identical** between `mir-opt-level=2`, `mir-opt-level=0`, `-Z mir-preserve-ub=yes`, and `mir-opt-level=4`.
- **Single-process `rustc_driver::Callbacks` pre-steal capture eliminates `-Z mir-opt-level=0` entirely while producing byte-for-byte identical release object code.**
  - Hooking `providers.queries.mir_drops_elaborated_and_const_checked` via `config.override_queries` captures unoptimized MIR before `optimized_mir` steals it while emitting a **100% SHA-256-identical `.o` file** (`f207607483fdfacf4f3a41b60fc9e5ffef3c527314fffe1989e5109567ffd16c`) to `rustc 1.102.0-nightly (LLVM 23.1.5, -C opt-level=3, default MIR opt=2)`.
  - Because `3-1-002.RemovePlaceMention` runs inside `mir_drops_elaborated_and_const_checked` whereas trivial-`SwitchInt` removal (`3-2-027.SimplifyCfg-final`) runs later inside `optimized_mir`, pairing the `override_queries` hook with `-Z mir-enable-passes=-RemovePlaceMention` (keeping full `mir-opt-level=2`) captures both `PlaceMention` statements and trivial `SwitchInt` terminators in one process and still emitted the exact same SHA-256 `.o` on the probe crate.

## Applicability

- **Subjects and relationship:** This report characterizes `rustc 1.102.0-nightly` (`3ef0c22cdb86ac42dc6b8f0f1ec36857daa6f2a1`, LLVM `23.1.5`) compiling unmodified `google/zerocopy` (`0.8.66`, `d633d6be90c9699564b24e856b1d51b4bcbe8f47`, `--no-default-features --features derive`) and targeted `core`/`async` probes on both `x86_64-unknown-linux-gnu` (Linux host, Intel Xeon 2.60 GHz) and `thumbv7m-none-eabi` (ARM Cortex-M3 bare-metal `no_std`, linked with `rust-lld --gc-sections`).
- **Compilation configuration:** All codegen-audit and binary-size builds used `CARGO_INCREMENTAL=0` and `-C codegen-units=1`. LTO configurations were enabled via Cargo `profile.release.lto="thin"` (passing `-C lto=thin` directly in `RUSTFLAGS` conflicts with Cargo's default `-C embed-bitcode=no`). Precompiled `core` from the `rustup` nightly sysroot was used (not `-Z build-std`).
- **Scope extension:** The separation between `-Z mir-preserve-ub=yes` (MIR-only `PlaceMention`/trivial-`SwitchInt` retention + `mir-opt-level=0`) and `-Z ub-checks=yes|no` (runtime UB precondition emission), as well as the placement of `StateTransform` before Phase 3 MIR optimizations, reflects `rustc`'s MIR pipeline structure in `1.102.0-nightly`. Exact instruction counts, `.text` sizes, and ns/op latencies are specific to LLVM `23.1.5`, the tested workload set, and the host CPU.

## Findings

### 1. Exact Flag Semantics and Codegen Audit (`-Z mir-preserve-ub=yes` vs. `-Z ub-checks=yes|no`)

Basis: source + execution

#### Verified `rustc 1.102.0-nightly` Flag Spellings

- `-C ub-checks=no`: **rejected** (`rc=1`, `error: unknown codegen option: 'ub-checks'`).
- `-Z ub-checks=no` / `-Z ub-checks=yes`: **accepted** (`rc=0`); `rustc -Z help` documents `emit runtime checks for Undefined Behavior (default: -Cdebug-assertions)`.
- `-Z mir-preserve-ub=yes`: **accepted** (`rc=0`); `rustc -Z help` documents `keep place mention statements and reads in trivial SwitchInt terminators, which are interpreted e.g., by miri; implies -Zmir-opt-level=0 (default: no)`.

#### Aggregate 12-Symbol Codegen Audit Matrix (`support/zc_codegen_probe.rs`, `google/zerocopy 0.8.66`, `-C codegen-units=1`)

Symbols audited: `zc_ref_from_bytes_aligned`, `zc_mut_from_bytes_aligned`, `zc_read_from_bytes_unaligned`, `zc_as_bytes`, `zc_transmute_ref`, `zc_try_ref_from_bytes_enum`, `zc_slice_ref_from_bytes`, `core_slice_from_raw_parts`, `core_ptr_read`, `core_slice_get_unchecked`, `core_ptr_copy_nonoverlapping`, and `place_mention_only`.

| Target | Compiler configuration (`rustc 1.102.0-nightly`, LLVM `23.1.5`) | MIR `PlaceMention` | LLVM IR instrs (12 syms) | LLVM IR `panic_nounwind_fmt` calls | Disassembled asm instrs (12 syms) | Trap instrs (`ud2`/`udf`) | Probe object `.text` (B) |
| --- | --- | --- | --- | --- | --- | --- | --- |
| `x86_64-unknown-linux-gnu` | `-C opt-level=3` (`-Z mir-opt-level=2`, no LTO) | 0 | 175 | **0** | 128 | 0 | 703 |
| `x86_64-unknown-linux-gnu` | `-C opt-level=3 -Z mir-opt-level=0` (no LTO) | 0 | 175 | **0** | 129 | 0 | 707 |
| `x86_64-unknown-linux-gnu` | `-C opt-level=3 -Z mir-opt-level=0 -Z mir-preserve-ub=yes` (no LTO) | **18** | **175** | **0** | **129** | **0** | **707** |
| `x86_64-unknown-linux-gnu` | `-C opt-level=3 -Z mir-opt-level=0 -Z mir-preserve-ub=yes -Z ub-checks=no` (no LTO) | 18 | 175 | **0** | 129 | 0 | 707 |
| `x86_64-unknown-linux-gnu` | `-C opt-level=3 -Z mir-opt-level=0 -Z mir-preserve-ub=yes -Z ub-checks=yes` (no LTO) | 18 | **266** | **10** | **241** | 0 | **2,609** |
| `x86_64-unknown-linux-gnu` | `-C opt-level=3 -Z ub-checks=yes` (`-Z mir-opt-level=2`, no LTO) | 0 | 264 | **10** | 241 | 0 | 2,609 |
| `x86_64-unknown-linux-gnu` | `-C opt-level=s` (`-Z mir-opt-level=2`) vs. `-C opt-level=s -Z mir-opt-level=0 -Z mir-preserve-ub=yes` | 0 vs. 18 | 124 vs. 124 | **0** vs. **0** | 98 vs. 98 | 0 vs. 0 | **574** vs. **574** |
| `x86_64-unknown-linux-gnu` | `-C opt-level=s -Z mir-opt-level=0 -Z mir-preserve-ub=yes -Z ub-checks=yes` | 18 | 215 | **10** | 206 | 0 | **2,460** |
| `x86_64-unknown-linux-gnu` | `-C opt-level=z` (`-Z mir-opt-level=2`) vs. `-C opt-level=z -Z mir-opt-level=0 -Z mir-preserve-ub=yes` | 0 vs. 18 | 136 vs. 136 | **0** vs. **0** | 108 vs. 108 | 0 vs. 0 | **594** vs. **594** |
| `x86_64-unknown-linux-gnu` | `-C opt-level=z -Z mir-opt-level=0 -Z mir-preserve-ub=yes -Z ub-checks=yes` | 18 | 240 | **9** | 254 | 0 | **3,528** |
| `thumbv7m-none-eabi` | `-C opt-level=3` (`-Z mir-opt-level=2`, no LTO) | 0 | 172 | **0** | 191 | 0 | 624 |
| `thumbv7m-none-eabi` | `-C opt-level=3 -Z mir-opt-level=0` (no LTO) | 0 | 172 | **0** | 191 | 0 | 626 |
| `thumbv7m-none-eabi` | `-C opt-level=3 -Z mir-opt-level=0 -Z mir-preserve-ub=yes` (no LTO) | **18** | **172** | **0** | **191** | **0** | **626** |
| `thumbv7m-none-eabi` | `-C opt-level=3 -Z mir-opt-level=0 -Z mir-preserve-ub=yes -Z ub-checks=no` (no LTO) | 18 | 172 | **0** | 191 | 0 | 626 |
| `thumbv7m-none-eabi` | `-C opt-level=3 -Z mir-opt-level=0 -Z mir-preserve-ub=yes -Z ub-checks=yes` (no LTO) | 18 | **263** | **10** | **308** | 0 | **2,622** |
| `thumbv7m-none-eabi` | `-C opt-level=s` (`-Z mir-opt-level=2`) vs. `-C opt-level=s -Z mir-opt-level=0 -Z mir-preserve-ub=yes` | 0 vs. 18 | 129 vs. 129 | **0** vs. **0** | 149 vs. 149 | 0 vs. 0 | **498** vs. **498** |
| `thumbv7m-none-eabi` | `-C opt-level=z` (`-Z mir-opt-level=2`) vs. `-C opt-level=z -Z mir-opt-level=0 -Z mir-preserve-ub=yes` | 0 vs. 18 | 141 vs. 141 | **0** vs. **0** | 157 vs. 157 | 0 vs. 0 | **484** vs. **484** |

#### Per-Symbol Breakdown at `-C opt-level=3` (`x86_64-unknown-linux-gnu` / `thumbv7m-none-eabi`)

| Exported symbol | `rustc 1.102.0-nightly (LLVM 23.1.5, -C opt-level=3, MIR opt=2)` (IR / asm x86-64 / asm thumbv7m) | `rustc 1.102.0-nightly (LLVM 23.1.5, -C opt-level=3 -Z mir-opt-level=0 -Z mir-preserve-ub=yes)` (IR / asm x86-64 / asm thumbv7m) | `rustc 1.102.0-nightly (LLVM 23.1.5, -C opt-level=3 -Z mir-opt-level=0 -Z mir-preserve-ub=yes -Z ub-checks=yes)` (IR / `panic_nounwind_fmt` / asm x86-64 / asm thumbv7m) |
| --- | --- | --- | --- |
| `zc_ref_from_bytes_aligned` | 24 / 14 / 23 | 24 / 14 / 23 | 32 / **1** / 24 / 32 |
| `zc_mut_from_bytes_aligned` | 15 / 11 / 16 | 15 / 11 / 16 | 22 / **1** / 22 / 27 |
| `zc_read_from_bytes_unaligned` | 16 / 11 / 18 | 16 / 12 / 18 | 24 / **1** / 22 / 28 |
| `zc_as_bytes` | 5 / 3 / 7 | 5 / 3 / 7 | 5 / **0** / 3 / 7 |
| `zc_transmute_ref` | 5 / 3 / 6 | 5 / 3 / 6 | 5 / **0** / 3 / 6 |
| `zc_try_ref_from_bytes_enum` | 17 / 10 / 16 | 17 / 10 / 16 | 25 / **1** / 20 / 26 |
| `zc_slice_ref_from_bytes` | 80 / 63 / 77 | 80 / 63 / 77 | 93 / **2** / 77 / 96 |
| `core_slice_from_raw_parts` | 1 / 2 / 4 | 1 / 2 / 4 | 13 / **1** / 15 / 17 |
| `core_ptr_read` | 2 / 2 / 4 | 2 / 2 / 4 | 2 / **0** / 2 / 4 |
| `core_slice_get_unchecked` | 5 / 2 / 7 | 5 / 2 / 7 | 21 / **2** / 24 / 30 |
| `core_ptr_copy_nonoverlapping` | 2 / 4 / 7 | 2 / 4 / 7 | 21 / **1** / 26 / 29 |
| `place_mention_only` | 3 / 3 / 6 | 3 / 3 / 6 | 3 / **0** / 3 / 6 |

Notes from direct source inspection (`library/core/src/ptr/mod.rs:1739-1749` in `rustc 1.102.0-nightly`):
- `core_ptr_read` stays at `2` IR / `2` x86-64 / `4` thumbv7m instructions even under `-Z ub-checks=yes` because `core::ptr::read` still guards its `assert_unsafe_precondition!` behind `#[cfg(debug_assertions)]` (which is false in the precompiled `rustup` `core` sysroot), whereas `core::slice::from_raw_parts`, `core::slice::index::get_unchecked`, and `core::ptr::copy_nonoverlapping` use runtime `Operand::RuntimeChecks(RuntimeChecks::UbChecks)` and emit live `precondition_check` + `core::panicking::panic_nounwind_fmt` calls when `-Z ub-checks=yes` is set.
- `place_mention_only` compiles to identical `3` IR / `3` x86-64 / `6` thumbv7m instructions across all profiles regardless of `-Z mir-preserve-ub=yes`, confirming `PlaceMention` emits zero runtime instructions.

### 2. MIR-Level Passes Disabled by `-Z mir-opt-level=0`: What LLVM `-O3` Cannot Recover

Basis: source + execution

| MIR-level pass / phenomenon | Tested probe | `rustc 1.102.0-nightly (LLVM 23.1.5, -C opt-level=3, MIR opt=2, no LTO)` | `rustc 1.102.0-nightly (LLVM 23.1.5, -C opt-level=3 -Z mir-opt-level=0 -Z mir-preserve-ub=yes, no LTO)` | `rustc 1.102.0-nightly (LLVM 23.1.5, -C opt-level=3 -Z mir-opt-level=0 -Z mir-preserve-ub=yes -C lto=thin)` | Can LLVM `-O3` recover without LTO? |
| --- | --- | --- | --- | --- | --- |
| Cross-crate MIR `Inline` (`3-2-004.Inline`) on non-`#[inline]` callees | `caller_loop` calling `helper::tiny_mix` and `helper::tiny_add` across `.rlib` | 0 cross-crate calls in IR; loop unrolled to 55 asm instrs | **2 opaque cross-crate `call`s in IR** (`tiny_mix`, `tiny_add`); 29 asm instrs | 0 cross-crate calls; loop unrolled to **55 asm instrs** | **No** — non-`#[inline]` cross-crate bodies are opaque to LLVM without LTO; `-C lto=thin` recovers 100% |
| Coroutine `StateTransform` (`2-2-010.StateTransform`) & `async fn` `Future` size | 7 `async fn`s (`inner_step`, `multi_await`, `nested_const_await`, `dead_copy`, `ref_const`, `dead_branch_false`, `seq_scopes`) | `1040, 2096, 24, 1027, 528, 4098, 1048` B | **`1040, 2096, 24, 1027, 528, 4098, 1048` B** (0 B diff; identical at `mir-opt-level=4` too) | N/A (layout fixed before codegen) | **Not affected by `-Z mir-opt-level=0`** because `StateTransform` runs in Phase 2 prior to Phase 3 MIR opts |
| Large-struct (4,096 B) RVO / `DestinationPropagation` / `CopyProp` | `wrap_big` returning `BigBuf([u64; 512])` through local copies `x -> y` | 1 `alloca`, 2 `llvm.memcpy` in IR; `wrap_big` tail-jumps in 1 asm instr (`0` stack sub) | 1 `alloca`, 2 `llvm.memcpy` in IR; `wrap_big` tail-jumps in **1 asm instr** (`0` stack sub) | Identical | **Yes** (within same CGU, LLVM `MemCpyOpt` + `SROA` recovers simple move chains) |

### 3. Real-World Runtime Throughput (`x86_64-unknown-linux-gnu`) and Binary-Size Benchmarks (`x86_64` + `thumbv7m-none-eabi`)

Basis: execution

#### Runtime Throughput on `x86_64-unknown-linux-gnu` (`support/bench_harness_x86.rs`, 21 trials after 3 warmups, median [IQR] in ns/op; ratios relative to `rustc 1.102.0-nightly (LLVM 23.1.5, -C opt-level=3, MIR opt=2, no LTO)`)

| Workload | `rustc 1.102.0-nightly (LLVM 23.1.5, -C opt-level=3, MIR opt=2, no LTO)` | `rustc 1.102.0-nightly (LLVM 23.1.5, -C opt-level=3 -Z mir-opt-level=0, no LTO)` | `rustc 1.102.0-nightly (LLVM 23.1.5, -C opt-level=3 -Z mir-opt-level=0 -Z mir-preserve-ub=yes, no LTO)` | `rustc 1.102.0-nightly (LLVM 23.1.5, -C opt-level=3 -Z mir-opt-level=0 -Z mir-preserve-ub=yes -Z ub-checks=no, no LTO)` | `rustc 1.102.0-nightly (LLVM 23.1.5, -C opt-level=3 -Z mir-opt-level=0 -Z mir-preserve-ub=yes -Z ub-checks=yes, no LTO)` | `rustc 1.102.0-nightly (LLVM 23.1.5, -C opt-level=3 -C lto=thin, MIR opt=2)` | `rustc 1.102.0-nightly (LLVM 23.1.5, -C opt-level=3 -Z mir-opt-level=0 -Z mir-preserve-ub=yes -C lto=thin)` |
| --- | --- | --- | --- | --- | --- | --- | --- |
| `w1_ref_from_bytes_aligned` | 0.46 [0.01] (1.00x) | 0.46 [0.02] (1.01x) | 0.46 [0.01] (1.00x) | 0.46 [0.00] (1.00x) | 0.46 [0.01] (1.01x) | 0.46 [0.03] (1.02x) | 0.46 [0.01] (1.01x) |
| `w2_mut_from_bytes_aligned` | 0.35 [0.01] (1.00x) | 0.33 [0.01] (0.96x) | 0.28 [0.00] (0.82x) | 0.29 [0.04] (0.84x) | 0.34 [0.04] (0.97x) | 0.30 [0.00] (0.86x) | 0.30 [0.01] (0.86x) |
| `w3_read_from_bytes_unaligned` | 0.59 [0.01] (1.00x) | 0.61 [0.04] (1.03x) | 0.59 [0.01] (1.00x) | 0.59 [0.01] (1.00x) | 0.59 [0.01] (1.00x) | 0.59 [0.01] (1.00x) | 0.59 [0.00] (1.00x) |
| `w4_as_bytes_fold` | 0.48 [0.04] (1.00x) | 0.47 [0.02] (0.98x) | 0.45 [0.01] (0.93x) | 0.48 [0.01] (0.98x) | 0.45 [0.00] (0.92x) | 0.44 [0.01] (0.92x) | 0.45 [0.01] (0.92x) |
| `w5_transmute_ref` | 0.33 [0.01] (1.00x) | 0.34 [0.05] (1.02x) | 0.33 [0.00] (1.00x) | 0.33 [0.01] (1.00x) | 0.33 [0.01] (1.00x) | 0.33 [0.00] (1.00x) | 0.33 [0.01] (1.00x) |
| `w6_slice_ref_from_bytes` | 0.30 [0.00] (1.00x) | 0.33 [0.02] (1.10x) | 0.30 [0.00] (1.00x) | 0.30 [0.00] (0.98x) | 0.32 [0.01] (1.07x) | 0.30 [0.00] (1.00x) | 0.30 [0.00] (0.99x) |
| **`w7_cross_crate_wrapper`** | **1.54 [0.04] (1.00x)** | **2.75 [0.04] (1.79x)** | **2.71 [0.02] (1.76x)** | **2.70 [0.02] (1.76x)** | **2.41 [0.03] (1.57x)** | **1.25 [0.03] (0.81x)** | **1.23 [0.02] (0.80x)** |
| `w8a_checked_indexing` | 0.53 [0.00] (1.00x) | 0.54 [0.03] (1.03x) | 0.53 [0.01] (1.00x) | 0.53 [0.00] (1.00x) | 0.53 [0.00] (1.00x) | 0.53 [0.00] (1.00x) | 0.53 [0.00] (1.00x) |
| `w8b_unchecked_indexing` | 0.31 [0.00] (1.00x) | 0.32 [0.03] (1.03x) | 0.31 [0.01] (1.00x) | 0.31 [0.00] (1.00x) | 0.32 [0.01] (1.03x) | 0.31 [0.00] (1.00x) | 0.31 [0.00] (1.00x) |
| `w9_packet_adler32_codec` | 140.80 [0.57] (1.00x) | 141.29 [1.15] (1.00x) | 141.37 [1.30] (1.00x) | 140.40 [0.28] (1.00x) | 140.77 [0.13] (1.00x) | 140.79 [0.52] (1.00x) | 141.10 [0.69] (1.00x) |

#### Stripped `.text` and `.rodata` Binary Sizes (`llvm-strip` + `readelf -SW`, `-C codegen-units=1`)

| Opt level & LTO | Compiler configuration (`rustc 1.102.0-nightly`, LLVM `23.1.5`) | `x86_64-unknown-linux-gnu` `.text` (B) | `x86_64` `.rodata` (B) | `thumbv7m-none-eabi` `.text` (B) | `thumbv7m` `.rodata` (B) |
| --- | --- | --- | --- | --- | --- |
| `-C opt-level=3`, no LTO | `rustc 1.102.0-nightly (LLVM 23.1.5, MIR opt=2)` | 329,256 | 26,452 | 2,818 | 380 |
| `-C opt-level=3`, no LTO | `rustc 1.102.0-nightly (LLVM 23.1.5, -Z mir-opt-level=0)` | 329,272 (+16 B) | 26,452 | 2,846 (+28 B) | 380 |
| `-C opt-level=3`, no LTO | `rustc 1.102.0-nightly (LLVM 23.1.5, -Z mir-opt-level=0 -Z mir-preserve-ub=yes)` | **329,272 (+16 B)** | **26,452** | **2,846 (+28 B)** | **380** |
| `-C opt-level=3`, no LTO | `rustc 1.102.0-nightly (LLVM 23.1.5, -Z mir-opt-level=0 -Z mir-preserve-ub=yes -Z ub-checks=no)` | 329,272 (+16 B) | 26,452 | 2,846 (+28 B) | 380 |
| `-C opt-level=3`, no LTO | `rustc 1.102.0-nightly (LLVM 23.1.5, -Z mir-opt-level=0 -Z mir-preserve-ub=yes -Z ub-checks=yes)` | **354,296 (+25,040 B / +7.6%)** | **29,220 (+2,768 B)** | **2,930 (+112 B / +4.0%)** | **676 (+296 B)** |
| `-C opt-level=3`, `-C lto=thin` | `rustc 1.102.0-nightly (LLVM 23.1.5, MIR opt=2)` | 322,568 | 26,644 | 444 | 28 |
| `-C opt-level=3`, `-C lto=thin` | `rustc 1.102.0-nightly (LLVM 23.1.5, -Z mir-opt-level=0 -Z mir-preserve-ub=yes)` | **322,744 (+176 B / +0.05%)** | **26,644** | **446 (+2 B / +0.45%)** | **28** |
| `-C opt-level=s`, no LTO | `rustc 1.102.0-nightly (LLVM 23.1.5, MIR opt=2)` vs. `-Z mir-opt-level=0 -Z mir-preserve-ub=yes` | 308,152 vs. **308,152 (+0 B)** | 26,388 vs. 26,388 | 2,758 vs. **2,758 (+0 B)** | 380 vs. 380 |
| `-C opt-level=s`, no LTO | `rustc 1.102.0-nightly (LLVM 23.1.5, -Z mir-opt-level=0 -Z mir-preserve-ub=yes -Z ub-checks=yes)` | **319,400 (+11,248 B)** | **29,404 (+3,016 B)** | **2,826 (+68 B)** | **676 (+296 B)** |
| `-C opt-level=s`, `-C lto=thin` | `rustc 1.102.0-nightly (LLVM 23.1.5, MIR opt=2)` vs. `-Z mir-opt-level=0 -Z mir-preserve-ub=yes` | 293,448 vs. **293,448 (+0 B)** | 26,412 vs. 26,412 | 298 vs. **298 (+0 B)** | 28 vs. 28 |
| `-C opt-level=z`, no LTO | `rustc 1.102.0-nightly (LLVM 23.1.5, MIR opt=2)` vs. `-Z mir-opt-level=0 -Z mir-preserve-ub=yes` | 310,472 vs. **310,472 (+0 B)** | 26,508 vs. 26,508 | 2,742 vs. **2,742 (+0 B)** | 380 vs. 380 |
| `-C opt-level=z`, no LTO | `rustc 1.102.0-nightly (LLVM 23.1.5, -Z mir-opt-level=0 -Z mir-preserve-ub=yes -Z ub-checks=yes)` | **314,840 (+4,368 B)** | **31,572 (+5,064 B)** | **2,970 (+228 B / +8.3%)** | **1,340 (+960 B)** |
| `-C opt-level=z`, `-C lto=thin` | `rustc 1.102.0-nightly (LLVM 23.1.5, MIR opt=2)` vs. `-Z mir-opt-level=0 -Z mir-preserve-ub=yes` | 295,320 vs. **295,320 (+0 B)** | 26,572 vs. 26,572 | 280 vs. **280 (+0 B)** | 28 vs. 28 |

### 4. Single-Process `rustc_driver::Callbacks` Pre-Steal MIR Capture Alternative

Basis: source + execution

Tracing `-Z dump-mir` across `rustc 1.102.0-nightly` reveals the exact pipeline ordering inside MIR lowering:

1. `2-2-004.ElaborateDrops` and `2-2-010.StateTransform`: both `PlaceMention` and trivial `SwitchInt` are still intact.
2. `3-1-000.runtime` -> `3-1-001.LowerIntrinsics` -> **`3-1-002.RemovePlaceMention`**: strips `PlaceMention` inside `mir_drops_elaborated_and_const_checked` unless `-Z mir-preserve-ub=yes` or `-Z mir-enable-passes=-RemovePlaceMention` is passed.
3. `3-1-003.SimplifyCfg-pre-optimizations`: retains trivial `SwitchInt` (`switchInt=1`).
4. `3-2-004.Inline` ... `3-2-027.SimplifyCfg-final` (inside `optimized_mir`, Phase 3): performs MIR optimization and finally removes trivial `SwitchInt` (`switchInt=0`).

Empirical verification of `support/presteal_capture_driver.rs` hooking `providers.queries.mir_drops_elaborated_and_const_checked`:

| Invocation (`rustc 1.102.0-nightly`, `-C opt-level=3`) | Pre-steal `PlaceMention` (`test_place_mention` / `test_trivial_switch`) | Pre-steal `switchInt` (`test_trivial_switch`) | Emitted `.o` SHA-256 | Emitted `.o` size (B) |
| --- | --- | --- | --- | --- |
| `rustc 1.102.0-nightly (LLVM 23.1.5, -C opt-level=3, MIR opt=2)` (no driver) | N/A | N/A | `f207607483fdfacf4f3a41b60fc9e5ffef3c527314fffe1989e5109567ffd16c` | 624 |
| `presteal_capture_driver (rustc 1.102.0-nightly, -C opt-level=3, MIR opt=2)` | 0 / 0 (stripped by `3-1-002.RemovePlaceMention`) | **1** | **`f207607483fdfacf4f3a41b60fc9e5ffef3c527314fffe1989e5109567ffd16c`** | **624** |
| `presteal_capture_driver (-C opt-level=3 -Z mir-enable-passes=-RemovePlaceMention)` | **2 / 1** | **1** | **`f207607483fdfacf4f3a41b60fc9e5ffef3c527314fffe1989e5109567ffd16c`** | **624** |
| `presteal_capture_driver (-C opt-level=3 -Z mir-opt-level=0)` | 0 / 0 | 1 | `4a0c6fd0e250153785ac552d2928d8c0c4efe68cf1b3234da88f7b462c5cd7b2` | 1,424 |
| `presteal_capture_driver (-C opt-level=3 -Z mir-opt-level=0 -Z mir-preserve-ub=yes)` | **2 / 1** | **1** | `4a0c6fd0e250153785ac552d2928d8c0c4efe68cf1b3234da88f7b462c5cd7b2` | 1,424 |

Architectural trade-off:
- **Global `-Z mir-opt-level=0 -Z mir-preserve-ub=yes` + `-C lto=thin`** requires no custom `override_queries` hook and leaves `0` runtime UB checks in release builds, while relying on ThinLTO to recover cross-crate non-`#[inline]` inlining.
- **Single-process `override_queries` on `mir_drops_elaborated_and_const_checked` + `-Z mir-enable-passes=-RemovePlaceMention`** keeps full `mir-opt-level=2` (avoiding the 1.76x non-LTO cross-crate regression entirely), captures pre-steal MIR including `PlaceMention` and trivial `SwitchInt` in one `rustc` process, and leaves Phase 3 MIR optimization + LLVM `-O3` intact. However, unlike global `-Z mir-opt-level=0`, Phase 3 MIR optimization passes (`Inline`, `Gvn`, `CopyProp`, `InstSimplify`, etc.) now sit inside the trusted compilation boundary between the captured pre-steal MIR and the emitted LLVM IR.

## Boundaries

- **Not examined:**
  - Full-crate `-Z build-std` rebuilds of `core`/`alloc`/`std` with `-Z mir-opt-level=0 -Z mir-preserve-ub=yes` or `-Z ub-checks=yes` (which would also activate `#[cfg(debug_assertions)]`-gated checks inside `core::ptr::read` if `-C debug-assertions=yes` were set).
  - Non-x86-64 hardware runtime measurements (execution throughput was measured on `x86_64` Intel Xeon; `thumbv7m-none-eabi` was measured for LLVM IR, Thumb-2 disassembly, and stripped ELF `.text`/`.rodata` size, not hardware cycle counts).
  - Large multi-hundred-crate application compile-time impact of `-C lto=thin` vs. single-process `override_queries` capture.
  - Whether leaving `PlaceMention` alive through Phase 3 (`-Z mir-enable-passes=-RemovePlaceMention`) inhibits specific MIR passes (such as `DeadStoreElimination` or `SimplifyLocals`) on large real-world crates beyond our 4-function probe; a driver that snapshots `Body` and then runs `RemovePlaceMention` on the `Steal<Body>` avoids that interaction altogether.
- **Known not to apply:**
  - Claiming that `-Z mir-preserve-ub=yes` emits runtime UB traps into `-C opt-level=3` release binaries is **false** (disproved by IR, disassembly, and `.text` equality against `-Z ub-checks=no`).
  - Claiming that `-C ub-checks=no` is a valid `rustc 1.102` flag is **false** (it is `-Z ub-checks=no`).
  - Claiming that `-Z mir-opt-level=0` bloats `async fn` `Future` `size_of_val` is **false** in `rustc 1.102.0-nightly` (disproved across 7 `async fn` patterns; `StateTransform` runs in Phase 2).
  - Claiming that LLVM `-O3` without LTO recovers all performance lost under `-Z mir-opt-level=0` is **false** (disproved by `w7_cross_crate_wrapper`, which regresses **1.76x** without `-C lto=thin`).

## Evidence

- **Primary upstream subjects:**
  - `rust-lang/rust` `1.102.0-nightly` (`3ef0c22cdb86ac42dc6b8f0f1ec36857daa6f2a1`, LLVM `23.1.5`): `rustc -Z help`, `rustc -C help`, and `library/core/src/ptr/mod.rs:1710-1751`.
  - `google/zerocopy` `0.8.66` (`d633d6be90c9699564b24e856b1d51b4bcbe8f47`).
- **Preserved support artifacts in this package:**
  - `support/zc_codegen_probe.rs` — 12-symbol `#![no_std]` `google/zerocopy` + `core` codegen audit crate.
  - `support/zc_helper.rs` — non-`#[inline]` cross-crate helper crate (`parse_hdr_sum`, `mix_u64`).
  - `support/bench_harness_x86.rs` — 10-workload `x86_64-unknown-linux-gnu` runtime benchmark harness (21 trials + 3 warmups, median + IQR).
  - `support/thumbv7m_size_probe.rs` and `support/thumbv7m_link.x` — bare-metal `thumbv7m-none-eabi` `#![no_std]` binary-size harness and linker script.
  - `support/presteal_capture_driver.rs` — single-process `rustc_driver::Callbacks` driver hooking `providers.queries.mir_drops_elaborated_and_const_checked`.
- **Observation date:** All measurements were collected on `2026-12-12` on Linux `x86_64` (`Intel Xeon CPU @ 2.60 GHz`, 96 logical CPUs).

## Revalidation

1. **Revalidate flag semantics and zero runtime UB traps under `-Z mir-preserve-ub=yes`:** Build a `staticlib` crate containing `support/zc_codegen_probe.rs` against `google/zerocopy 0.8.66` (`--release --target x86_64-unknown-linux-gnu` and `--target thumbv7m-none-eabi`) with `--emit=llvm-ir,mir,obj,link` across `-C opt-level=3`, `-C opt-level=3 -Z mir-opt-level=0 -Z mir-preserve-ub=yes`, `-Z ub-checks=no`, and `-Z ub-checks=yes`. Confirm `0` `panic_nounwind_fmt` calls under `-Z mir-preserve-ub=yes` and `10` under `-Z ub-checks=yes`.
2. **Revalidate cross-crate throughput regression and ThinLTO recovery:** Build `support/bench_harness_x86.rs` + `support/zc_helper.rs` with `profile.release.lto=false` vs. `profile.release.lto="thin"` and run the compiled binary to compare `w7_cross_crate_wrapper` median ns/op.
3. **Revalidate `thumbv7m-none-eabi` stripped `.text` sizes:** Build `support/thumbv7m_size_probe.rs` with `-C link-arg=-Tthumbv7m_link.x -C link-arg=--gc-sections` at `opt-level={3,s,z}`, strip with `llvm-strip`, and inspect `.text`/`.rodata` via `readelf -SW`.
4. **Revalidate single-process pre-steal MIR capture:** Compile `support/presteal_capture_driver.rs` against nightly `rustc-dev`, run it with `-C opt-level=3 -Z mir-enable-passes=-RemovePlaceMention --emit=obj`, and compare the emitted `.o` SHA-256 against plain `rustc +nightly -C opt-level=3 --emit=obj` while verifying `PRESTEAL_LOG` reports non-zero `place_mentions` and `switch_ints`.
