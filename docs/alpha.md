<!-- Copyright 2026 The Fuchsia Authors

Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
<LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
This file may not be copied, modified, or distributed except according to
those terms. -->

# MIR verifier alpha

> [!WARNING]
> **This is alpha software!** Anneal (`0.2.0-alpha`, Stage 0) is an
> experimental verifier under active development and has **not** yet completed
> an independent audit of its Trusted Computing Base (TCB). Do not rely on
> alpha runs as a production security or soundness guarantee, and expect
> frequent breaking changes. Public soundness bug reports and false proofs are
> actively encouraged on
> [GitHub Issues](https://github.com/google/anneal/issues) (report
> `cargo-anneal` sandbox escapes or host security bugs via
> [`SECURITY.md`](../SECURITY.md)). Track maturity across
> [Stage 0 (`#32`)](https://github.com/google/anneal/issues/32) ->
> [Stage 1 (`#27`)](https://github.com/google/anneal/issues/27) ->
> [Stage 2 (`#33`)](https://github.com/google/anneal/issues/33).

The Anneal alpha guide has been split into four focused documents:

| Guide | What it covers |
| :--- | :--- |
| **[Quickstart](quickstart.md)** | Pinned `cargo install`, `cargo anneal setup` (`~842 MiB` / `~3.6 GiB`), `init --standalone`, mutating a proof, `inspect`, flagship `unsafe` example, and macOS/Windows Docker & DevContainer setup. |
| **[CLI Reference](cli-reference.md)** | Subcommands, global and `verify` flags, exit codes, Cargo config checks, `verify rustc`, taint flags, `--fast-check`, batch verification, and offline Receipt v3 `inspect`. |
| **[Supported Rust](supported-rust.md)** | Exact Profile v1 scalar subset, experimental Profile v2 slice/raw-pointer/heap subset, `--overflow-checks`, bundled `Anneal.*` libraries, and links to the auto-generated MIR coverage matrix and semantics profile card. |
| **[Releasing Anneal](contributing/releasing.md)** | Building a local omnibus archive with Nix (`nix build .#omnibus-archive`) and cutting published `cargo-anneal` releases. |

On `x86_64` Linux (glibc `>= 2.35`), `ExecSeal` isolates target Lean preflight,
elaboration, and audit by default inside Tier 1 `linux_bwrap` or Tier 2
`linux_landlock_seccomp` (see
[elaborator containment](trust/elaborator-containment-design.md)). Rust
compilation (`rustc`) runs as the caller, so supply an isolated execution
environment for untrusted crates or build scripts.

## Try a proof

Start with the step-by-step **[Quickstart](quickstart.md)** (`cargo install`,
`cargo anneal setup`, `cargo anneal init --standalone`, `cargo anneal verify`,
and the flagship `unsafe` Rust example under
[`examples/01-flagship/`](../examples/01-flagship/)).

## Stage 0 / MIR Profile v1: supported vs. refused

See **[Supported Rust: Profile v1][supported-v1]**, the auto-generated
**[MIR Coverage Matrix](generated/mir_coverage.md)**, and the
**[Semantics Profile Card](semantics/PROFILE_CARD.md)**.

## Experimental MIR Profile v2: borrowed slices and raw pointers

See **[Supported Rust: Profile v2][supported-v2]**.

## Inspect receipts offline

See **[CLI Reference: Inspect receipts offline][cli-inspect]**.

## Install a published alpha

See **[Quickstart: Install `cargo-anneal`][quickstart-install]** (including the
macOS/Windows Docker and DevContainer escape hatch).

## Cut the release

See **[Releasing Anneal (Maintainers)][releasing-cut]**.

[cli-inspect]: cli-reference.md#inspect-receipts-offline-cargo-anneal-inspect
[quickstart-install]: quickstart.md#1-install-cargo-anneal
[releasing-cut]: contributing/releasing.md#cut-the-release
[supported-v1]: supported-rust.md#stage-0--mir-profile-v1-supported-vs-refused
[supported-v2]: supported-rust.md#experimental-mir-profile-v2-borrowed-slices-and-raw-pointers
