# Cross-Crate LTO Flag Drift and `-C embed-bitcode=no` Isolation on `rustc 1.102.0-nightly`

## Summary

On `rustc 1.102.0-nightly (3ef0c22cd 2026-11-11)` (`LLVM 23.1.5`, `x86_64-unknown-linux-gnu`), compiling a downstream binary with `-C lto=thin` or `-C lto=fat` re-optimizes and re-lowers **even `#[inline(never)]`, non-generic** functions exported from an already-compiled upstream `.rlib`. Downstream flags (`-C opt-level=3 -C target-feature=+avx2 -C panic=abort`) inject AVX2 `%ymm` vector instructions (`0 -> 9` `%ymm` instructions), convert caught upstream unwinding panics into `SIGABRT` (`rc=-6`), and eliminate non-volatile stack-wiping stores (`47` instructions reduced to `3–15` instructions / trivial `ret`). Compiling the upstream `.rlib` with `-C embed-bitcode=no` causes downstream `-C lto=thin` and `-C lto=fat` builds to fail closed at link time (`rc=1`, `Can't find section .llvmbc`), enforcing cross-crate codegen isolation without custom linker plugins.

## Applicability

These findings apply to `rustc 1.102.0-nightly (3ef0c22cd 2026-11-11)` targeting `x86_64-unknown-linux-gnu` (`LLVM 23.1.5`) when linking a downstream executable (`crate_b`) against a precompiled upstream `--crate-type=rlib` (`crate_a`, Rust edition 2024).

- Upstream `crate_a` was compiled with `-C opt-level=0 -C overflow-checks=yes -Z ub-checks=yes -C panic=unwind`, both with default embedded bitcode and with `-C embed-bitcode=no`.
- Downstream `crate_b` was compiled across 7 regimes comparing `-C lto=off`, `-C lto=thin`, and `-C lto=fat` under mismatched codegen/panic flags (`-C opt-level=3 -C overflow-checks=no -Z ub-checks=no -C target-feature=+avx2`, with `-C panic=unwind` or `-C panic=abort`).
- Behavior for `#[inline]` and generic functions (which are re-monomorphized even with `-C lto=off`) is covered separately in the corpus; this report specifically tests non-generic `#[inline(never)]` items and the `-C embed-bitcode=no` gate.

## Findings

### 1. Downstream LTO Mutates `#[inline(never)]` Non-Generic Upstream Codegen

Basis: execution (`probe_cross_crate_lto_drift.py`, `objdump -d`, runtime exit codes).

With `-C lto=off`, mismatched downstream flags (`-C opt-level=3 -C overflow-checks=no -Z ub-checks=no -C target-feature=+avx2 -C panic=unwind`) leave `#[inline(never)]` non-generic functions in `crate_a` insulated: instruction counts (`38` in `plain_sum_loop`, `47` in `plain_secret_wipe`), AVX2 `%ymm` usage (`0`), and runtime behaviors (`plain_add` overflow panic `rc=101`, `plain_catch_add` returning `CATCH=-99` with `rc=0`) match the baseline build identically.

With `-C lto=thin` or `-C lto=fat`, LLVM re-optimizes the bitcode embedded in `libcrate_a.rlib` under downstream codegen settings:

| Scenario | Compile `rc` | `plain_add` `rc` | `plain_catch_add` `rc` | `plain_sum_loop` (`%ymm` / insns) | `plain_secret_wipe` insns |
| :--- | :--- | :--- | :--- | :--- | :--- |
| `baseline_lto_off_match` (`opt=0, overflow=yes, panic=unwind`) | `0` | `101` | `0` (`CATCH=-99`) | `0` / `38` | `47` |
| `drift_lto_off` (`opt=3, overflow=no, ub=no, +avx2, unwind`) | `0` | `101` | `0` (`CATCH=-99`) | `0` / `38` | `47` |
| `drift_lto_thin` (`lto=thin, opt=3, overflow=no, ub=no, +avx2, unwind`) | `0` | `101` | `0` (`CATCH=-99`) | `9` / `19` | `4` |
| `drift_lto_fat` (`lto=fat, opt=3, overflow=no, ub=no, +avx2, unwind`) | `0` | `101` | `0` (`CATCH=-99`) | `9` / `19` | `15` |
| `drift_lto_fat_panic_abort` (`lto=fat, opt=3, ..., panic=abort`) | `0` | `-6` (`SIGABRT`) | `-6` (`SIGABRT`) | `9` / `19` | `3` |
| `nobc_vs_lto_thin` (`crate_a -C embed-bitcode=no`, `lto=thin`) | `1` | — | — | — | — |
| `nobc_vs_lto_fat` (`crate_a -C embed-bitcode=no`, `lto=fat`) | `1` | — | — | — | — |

Key consequences:

1. **ISA/target-feature injection:** `plain_sum_loop` gains `9` AVX2 `%ymm` instructions under both `lto=thin` and `lto=fat` despite `crate_a` being compiled without `+avx2`.
2. **Dead-store elimination across crate boundaries:** `plain_secret_wipe` (64-byte non-volatile stack buffer zeroing) collapses from `47` instructions (`memset@plt` + wipe loop) down to `4` instructions under `lto=thin` (`mov $0x40, %eax; ret` sequence) and `3–15` instructions under `lto=fat` (body collapsed to `ret` + alignment padding).
3. **Panic-strategy override:** Under `lto=fat` with downstream `-C panic=abort`, both `plain_add` and `plain_catch_add` (which catches panics via `std::panic::catch_unwind`) terminate with `SIGABRT` (`rc=-6`) instead of returning `CATCH=-99`.
4. **Upstream MIR checks retained:** Because `crate_a`'s MIR already lowered checked arithmetic (`plain_add`) and alignment checks (`plain_read_ptr`) before bitcode emission, `plain_add` still panicked on `u32::MAX + 1` and `plain_read_ptr` still aborted (`rc=-6`) under `lto=thin`/`lto=fat`; the drift affects post-MIR LLVM optimization, target-feature lowering, and panic-runtime ABI.

### 2. `-C embed-bitcode=no` Enforces Fail-Closed Rejection of Downstream LTO

Basis: execution (`nobc_vs_lto_thin`, `nobc_vs_lto_fat`).

When `crate_a` is compiled with `-C embed-bitcode=no`, both `-C lto=thin` and `-C lto=fat` in `crate_b` fail compilation with `rc=1` and diagnostic:

```text
error: failed to get bitcode from object file for LTO (Can't find section .llvmbc)
```

For compositional verification architectures that certify upstream `.rlib` machine code or MIR-to-object fidelity under pinned flags, requiring `-C embed-bitcode=no` on verified upstream `.rlib` artifacts both prevents LTO `.llvmbc` constructor smuggling and structurally blocks silent downstream LTO re-lowering.

## Boundaries

- **Not examined:** `-C linker-plugin-lto`, `-C lto=thin` with `-C panic=abort`, `dylib`/`cdylib`/`staticlib` crate types, and non-`x86_64` targets (`aarch64`).
- **Known not to apply:** `-C embed-bitcode=no` does **not** prevent downstream re-monomorphization of upstream `#[inline]` or generic functions (which are expanded from `.rmeta` MIR rather than `.llvmbc` bitcode); those still require binding the downstream crate's semantic flags (`overflow-checks`, `ub-checks`, `panic`, `target-feature`).
- **Negative control scope:** Overflow/alignment checks already emitted into upstream MIR survived LLVM LTO in this probe; this does not imply LLVM cannot eliminate checks under UB-based assumptions or cross-crate constant propagation when call-site invariants are visible.

## Evidence

- Preserved reproducer: `probe_cross_crate_lto_drift.py` (self-contained Python 3 script invoking `rustc` and `objdump` inside `tempfile.TemporaryDirectory`).
- Preserved raw output: `probe_output.json` (captured `2026-12-12` on `Linux-7.1.6-1rodete1-amd64-x86_64` with `rustc 1.102.0-nightly (3ef0c22cd 2026-11-11)`).

## Revalidation

Run the preserved script against any target `rustc` toolchain on Linux `x86_64`:

```console
python3 probe_cross_crate_lto_drift.py
```

Confirm that `drift_lto_thin` and `drift_lto_fat` show `plain_sum_loop_ymm_count > 0` and reduced `plain_secret_wipe_insn_count`, `drift_lto_fat_panic_abort` exits `-6` on `catch`, and both `nobc_vs_lto_thin` and `nobc_vs_lto_fat` exit `1` with `Can't find section .llvmbc`.
