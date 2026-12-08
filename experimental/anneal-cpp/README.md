<!-- Copyright 2026 The Fuchsia Authors

Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
<LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
This file may not be copied, modified, or distributed except according to
those terms. -->

# `experimental/anneal-cpp`: C/C++ Frontend, Differential Oracle, Semantics, and Binary Tools

> [!NOTE]
> **Experimental incubator — not audited, not shipped.**
> This experiment is excluded from the root Cargo workspace, Ring-0 Lean
> bundles, repository verification gates, release archives, and release notes
> (see [`experimental/README.md`](../README.md)). Nothing outside
> `experimental/anneal-cpp/` may depend on or import it.

`experimental/anneal-cpp/` incubates Anneal's C11 and `-fno-exceptions`
C++17/C++20 verification stack:

1. A standalone Cargo workspace ([`Cargo.toml`](Cargo.toml)) containing six
   Rust crates for C/C++ lowering, semantics and ISA differential testing,
   C/C++-to-Rust FFI parity checking, and post-link ELF64 auditing (pairing
   with the Clang LibTooling extractor
   [`tools/anneal-clang-dump`](../../tools/anneal-clang-dump/README.md)).
2. The experimental C11/C++20 Lean 4 operational semantics modules under
   `lean/Trusted/` (`CppAst.lean`, `CppSemantics.lean`, and
   `CppSemantics/{Eval,Memory,State,Step}.lean`).
3. The experimental C++-specific Lean 4 proof-theory and canary modules under
   `lean/Anneal/` (`CppEquiv.lean`, `CppEquivCanaries.lean`,
   `Framework/MixedBinaryCanary.lean`, `PureLift/CppBridge.lean`,
   `SafeTwin/Refines.lean`, `SafeTwin/SymBridge.lean`, and
   `SafeTwin/SymBridgeCanaries.lean`).

## Scope and Trust Boundary

The root workspace ([`Cargo.toml`](../../Cargo.toml)) excludes `experimental`,
and `ci/check_experimental_isolation.py` enforces that no code outside
`experimental/anneal-cpp/` imports or depends on any crate or Lean module here.
Every Rust member crate sets `publish = false`, contains no `build.rs` or
`proc-macro` targets, and locks external dependencies strictly to crates
already pinned in the root or registered `tools/`/`crates/` lockfiles.

Because `anneal-clang-dump` and `anneal-lower-cpp` perform semantic gating and
normalization outside `trusted/`, and `TrustedBoundary` does not admit
`CapturedCpp` modules on `main`, standalone C/C++ verification claims are not
part of Anneal's shipped TCB.

## Workspace Crates

`experimental/anneal-cpp/Cargo.toml` defines six workspace members:

| Member | Package | Targets | Summary | Details |
| :--- | :--- | :--- | :--- | :--- |
| `lower-common` | `anneal-lower-common` | lib | Dependency-free Tarjan callee-first SCC ordering, 16-element balanced-tree Lean list chunking, and SHA-256 helpers shared by `anneal-lower-cpp`, `anneal-cpp-diff`, and `anneal-postlink`. | [`lower-common/README.md`](lower-common/README.md) |
| `lower-cpp` | `anneal-lower-cpp` | lib, bin | Pure-Rust, fail-closed lowerer from `anneal-clang-dump` `RawCppBundle` JSON to `CapturedCpp.lean` (`Trusted.CppAst.CppProgram`), enforcing language policy, ABI cross-checks, SSENF, scope lifetimes, and return-slot normalization. | [`lower-cpp/README.md`](lower-cpp/README.md) |
| `cpp-diff` | `anneal-cpp-diff` | lib, bin | `#![forbid(unsafe_code)]` C11/C++20 operational-semantics differential oracle comparing `Trusted.CppSemantics` against `clang`/`clang++` (UBSan+ASan) and optional `gcc`/`g++` (UBSan) over a built-in inline corpus. | [`cpp-diff/src/main.rs`](cpp-diff/src/main.rs) |
| `ffi-check` | `anneal-ffi-check` | lib, bin | Fail-closed C/C++ to Rust FFI layout, calling-convention, ABI-passing, `const`-consistency, and unwind-safety checker consuming `RawCppBundle` JSON with a Rust FFI descriptor and/or `rustc -Z print-type-sizes`; optionally emits C `_Static_assert` headers and Lean layout-parity modules. | [`ffi-check/README.md`](ffi-check/README.md) |
| `isa-oracle` | `anneal-isa-oracle` | lib, bin | Dual-ISA (`x86-64` and `AArch64`) differential decoder oracle comparing Anneal's Lean decoders ([`Anneal.ElfX86`](../../theory/Anneal/ElfX86.lean) and [`Anneal.ElfAArch64`](../../theory/Anneal/ElfAArch64.lean)) against `llvm-objdump` and GNU `objdump`, plus an `exec` subcommand replaying JSONL x86-64 execution traces against `Anneal.ElfX86.ScalarEval` across three coverage bands (`scalar`, `rep`, `sandbox`). | [`isa-oracle/src/main.rs`](isa-oracle/src/main.rs) |
| `postlink` | `anneal-postlink` | lib, bin | `#![forbid(unsafe_code)]` post-link ELF64 (`ET_EXEC` / `ET_DYN`) auditor for `x86-64` and `AArch64` checking `.text` byte fidelity outside allowlisted relocations, `.rodata` immutability, GOT/PLT binding, and binary hardening (`W^X`, `PT_GNU_STACK`, `PT_GNU_RELRO`, CET/BTI/PAC, `.stack_sizes`, syscall absence). | [`postlink/README.md`](postlink/README.md) |

### Differential Oracles Without Dedicated READMEs

- **`anneal-cpp-diff`** ([`cpp-diff/src/lib.rs`](cpp-diff/src/lib.rs),
  [`cpp-diff/src/main.rs`](cpp-diff/src/main.rs)): runs the inline C11/C++20
  corpus (`--list`, `--filter SUBSTR`, `--json`, `--json-out PATH`) through both
  the Lean `Trusted.CppSemantics` leg (using `anneal-clang-dump` and `lean`,
  overridable via `--clang-dump` / `$ANNEAL_CLANG_DUMP` and `--lean`) and native
  compiler legs (`--cc`, `--cxx`, and optional `--gcc`/`--gxx`). Exits `0` when
  all cases pass, `1` on differential failures, and `2` on CLI, environment, or
  tool errors.
- **`anneal-isa-oracle`** ([`isa-oracle/src/lib.rs`](isa-oracle/src/lib.rs),
  [`isa-oracle/src/exec.rs`](isa-oracle/src/exec.rs),
  [`isa-oracle/src/main.rs`](isa-oracle/src/main.rs)): checks the built-in
  dual-ISA adversarial corpus (`--adversarial`), raw hex bytes
  (`--hex <BYTES> --arch <x86-64|aarch64>`), or an ELF64 section
  (`--elf <PATH> [--section .text]`) against `llvm-objdump` and GNU `objdump`
  (requiring `--lean-bin <PATH>` unless `--disasm-only` is passed; supports
  `--lane <base|word-simd>`, `--olean-dir <DIR>`, `--require-reloc`, and
  `--pretty`). The `exec` subcommand replays JSONL x86-64 execution traces
  (`--corpus <PATH>`, or `--self-test` for the built-in corpus) against
  `Anneal.ElfX86.ScalarEval` across the `scalar`, `rep`, and `sandbox` bands
  (requiring `--lean-bin <PATH>`, and `--olean-dir <DIR>` when loading compiled
  `.olean`s; supports `--band`, `--fuel`, `--batch-size`, `--strict-coverage`,
  and `--pretty`).

## Relocated Lean Modules

| Directory | Modules | Notes |
| :--- | :--- | :--- |
| `lean/Trusted/` | [`CppAst.lean`](lean/Trusted/CppAst.lean), [`CppSemantics.lean`](lean/Trusted/CppSemantics.lean), `CppSemantics/{Eval,Memory,State,Step}.lean` | Experimental C11/C++20 CFG AST and small-step operational semantics over `Trusted.Framework` and `Trusted.MirAst.TargetProfile`. |
| `lean/Anneal/` | [`CppEquiv.lean`](lean/Anneal/CppEquiv.lean), [`CppEquivCanaries.lean`](lean/Anneal/CppEquivCanaries.lean), [`Framework/MixedBinaryCanary.lean`](lean/Anneal/Framework/MixedBinaryCanary.lean), [`PureLift/CppBridge.lean`](lean/Anneal/PureLift/CppBridge.lean), [`SafeTwin/Refines.lean`](lean/Anneal/SafeTwin/Refines.lean), [`SafeTwin/SymBridge.lean`](lean/Anneal/SafeTwin/SymBridge.lean), [`SafeTwin/SymBridgeCanaries.lean`](lean/Anneal/SafeTwin/SymBridgeCanaries.lean) | Experimental C11 equivalence laws, `StepWp` bridge, `SafeTwin` C-to-Rust refinement bridges, and execution canaries. |

## Local Reproduction and CI

The incubator CI entrypoint (`ci_command = ["./ci.sh"]` in
[`EXPERIMENT.toml`](EXPERIMENT.toml)) runs offline inside `bwrap` without
crates.io downloads or a Lean/Cargo toolchain and checks manifest, lockfile,
and relocated Lean file layout sanity:

```bash
cd experimental/anneal-cpp
./ci.sh
```

To run the full Rust lint, formatting, and test suites locally (with Cargo
dependencies cached, add `--offline`):

```bash
cd experimental/anneal-cpp
cargo clippy --locked --workspace --all-targets -- -D warnings
cargo test --locked --workspace
cargo fmt --all --check
```

The workspace test suite runs against checked-in JSON fixtures
(`lower-cpp/tests/fixtures/`) and inline corpora (`cpp-diff`, `isa-oracle`),
with no C++, LLVM, or Lean installation required. Live end-to-end runs of
`anneal-clang-dump`, `anneal-cpp-diff`, or `anneal-isa-oracle` additionally
require external tools (see
[`tools/anneal-clang-dump/README.md`](../../tools/anneal-clang-dump/README.md)
for building `anneal-clang-dump` against Clang/LLVM 22+).

To elaborate the relocated Lean modules locally against the repository's
`trusted/lean/` and `theory/` trees, point `LEAN_PATH` at built `trusted/lean`
and `theory` `.olean` libraries plus a temporary output directory for
`experimental/anneal-cpp/lean` (never commit `.olean` files, `lakefile.*`,
`lean-toolchain`, or `target/` inside `experimental/`).

## Graduation Criteria

To graduate components out of `experimental/anneal-cpp/` (or renew/retire on
`expires_on` in [`EXPERIMENT.toml`](EXPERIMENT.toml)), see
https://github.com/google/anneal/issues/834 and
[`experimental/README.md`](../README.md):

1. Decide whether the C/C++ stack graduates into a dedicated repository or back
   into `-Z`-gated production modules with Pass-2 translation validation / TCB
   promotion and audited `TrustedBoundary` admission rules for `CapturedCpp`.
2. Delete the graduated or retired source under `experimental/anneal-cpp/` in
   the graduation/retirement PR and satisfy the target home's full CI,
   bundle-manifest, and CODEOWNERS gates.
