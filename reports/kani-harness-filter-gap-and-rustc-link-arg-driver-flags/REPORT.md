# Kani `0.67.0` Partial `--harness` Filter Exit-`0` and Nightly `rustc` `#[link(kind="link-arg", modifiers="+verbatim")]` Driver Flags

## Summary

Empirical probes on `cargo-kani 0.67.0` and `rustc 1.102.0-nightly` establish two verifier/toolchain adapter hazards:

1. **Kani `0.67.0` silently ignores unmatched `--harness` filters when any sibling `--harness` filter matches (`rc = 0`):** Invoking `cargo kani --harness legit_simple --harness zzz_missing` checks only `legit_simple` and exits `0` (`VERIFICATION:- SUCCESSFUL`), whereas a lone unmatched `--harness zzz_missing` exits `1`. Additionally, Kani emits CBMC's `SAT checker: instance is UNSATISFIABLE` on ordinary successful proofs; vacuity appears instead as `Status: UNREACHABLE` / `(K unreachable)`.
2. **Nightly `#[link(kind = "link-arg", modifiers = "+verbatim")]` passes raw compiler-driver flags into `cc` `argv`:** A crate using `#![feature(link_arg_attribute)]` can inject driver-level flags such as `-specs=...`, `-B...`, and `-wrapper ...` verbatim into the linker-driver invocation—bypassing linker-flag-only (`-Wl,...` / `ld`) denylists.

## Applicability

Findings apply to `cargo-kani 0.67.0` and `rustc 1.102.0-nightly (3ef0c22cd 2026-11-11)` on `x86_64-unknown-linux-gnu`.

## Findings

### 1. Kani `0.67.0` Partial `--harness` Silently Skips Missing Harnesses (`rc = 0`)

Basis: execution (`cargo-kani 0.67.0`, `support/probe_kani_and_link_arg.py`).

| Invocation | Exit Code | Checked Harnesses | Key CBMC/Kani Markers |
| :--- | :--- | :--- | :--- |
| `--harness legit_simple` | `0` | `["legit_simple"]` | `VERIFICATION:- SUCCESSFUL` + `SAT checker: instance is UNSATISFIABLE` |
| `--harness vacuous` | `0` | `["vacuous"]` | `VERIFICATION:- SUCCESSFUL` + `Status: UNREACHABLE` |
| `--harness legit_simple --harness zzz_missing` | `0` | `["legit_simple"]` | `VERIFICATION:- SUCCESSFUL` (silent skip of `zzz_missing`) |
| `--harness zzz_missing` | `1` | `[]` | Fails (`no harnesses matched`) |

**Consequence (derived):** Wrapper adapters must verify `checked_harnesses == requested_harnesses` (failing closed on missing requested harnesses) and must not treat `SAT checker: instance is UNSATISFIABLE` as vacuity.

### 2. Nightly `link-arg` `+verbatim` Driver-Flag Channel

Basis: execution (`rustc 1.102.0-nightly`, `support/probe_kani_and_link_arg.py`).

Compiling a crate containing `#![feature(link_arg_attribute)]` and `#[link(kind = "link-arg", name = "<flag>", modifiers = "+verbatim")]` for `-specs=probe.specs`, `-Bprobe_dir`, and `-wrapper probe_wrapper` passes all four arguments verbatim to the configured linker/driver binary (`-C linker=...`).

**Consequence (derived):** Linker-driver wrappers or MIR captures must either enforce a positive driver-argv allowlist or reject `NativeLibKind::LinkArg` from untrusted user crates rather than filtering only `ld` flags (`-Wl,*`, `-T`, `--wrap`, etc.).

## Boundaries

- **Single-crate / driver-recorder scope (`not examined`):** The `link-arg` probe records driver `argv` via an inert recorder script rather than executing a full `-specs=`/`-wrapper` payload through `gcc`.

## Evidence

- Standalone reproducible probe: [`support/probe_kani_and_link_arg.py`](support/probe_kani_and_link_arg.py).

## Revalidation

```bash
python3 support/probe_kani_and_link_arg.py
```

Verify `link_arg_driver_flags.injected_flags_present == true`, `kani_harness_filter.legit_simple.has_sat_unsat == true`, `kani_harness_filter.vacuous.has_status_unreachable == true`, `kani_harness_filter.partial_match.rc == 0`, `kani_harness_filter.partial_match.checked == ["legit_simple"]`, and `kani_harness_filter.zero_match.rc == 1`.
