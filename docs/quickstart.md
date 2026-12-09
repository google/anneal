<!-- Copyright 2026 The Fuchsia Authors

Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
<LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
This file may not be copied, modified, or distributed except according to
those terms. -->

# Anneal Quickstart

> [!WARNING]
> **Alpha software:** Anneal (`0.2.0-alpha`, Stage 0) is under rapid
> development and its Trusted Computing Base (TCB) has **not** yet completed an
> independent soundness audit. Do not rely on alpha runs as a production
> security guarantee. Public soundness bug reports and false proofs are
> actively encouraged on
> [GitHub Issues](https://github.com/google/anneal/issues) (report
> `cargo-anneal` sandbox escapes or host security bugs via
> [`SECURITY.md`](../SECURITY.md)).

## Platform requirements and non-Linux options

- **Native CLI (`cargo-anneal`):** `x86_64` Linux with **glibc `>= 2.35`**
  (for example, Ubuntu 24.04 or Debian 12+) and Rust **`>= 1.89.0`** to compile
  `cargo-anneal` from crates.io. On Linux, `ExecSeal` isolates Lean elaboration
  inside Tier 1 `linux_bwrap` (`/usr/bin/bwrap`) or Tier 2
  `linux_landlock_seccomp` automatically; `rustc` still runs as the caller.
- **Zero-install browser playground (any OS):** Try Anneal directly in your
  browser at [https://anneal.rs](https://anneal.rs).
- **macOS (Apple Silicon / Intel) and Windows:**
  - **GitHub Codespaces / VS Code Dev Containers:** Open this repository in a
    Dev Container using
    [`.devcontainer/devcontainer.json`](../.devcontainer/devcontainer.json),
    which provisions an `x86_64` Ubuntu 24.04 environment with Rust `1.89.0` and
    `bubblewrap`.
  - **Docker one-liner** (runs `x86_64` Linux via Rosetta/QEMU on Apple Silicon
    or WSL2 on Windows):

    ```sh
    docker run --rm -it --platform linux/amd64 \
      -v "$PWD:/work" -w /work rust:1.89-bookworm bash
    ```

    Inside the container, follow the Linux install steps below. If your
    container runtime restricts both user namespaces (`bwrap`) and Landlock,
    `cargo anneal verify` fails closed (exit `2`) unless you pass
    `--allow-unsandboxed-elaboration` (which marks the receipt tainted).

## 1. Install `cargo-anneal`

Because Anneal currently publishes prerelease versions only, Cargo requires an
explicit `@<VERSION>` pin (bare `cargo install cargo-anneal` fails to resolve
prereleases). Replace `<VERSION>` with the latest `anneal-v<VERSION>` release
tag from
[GitHub Releases](https://github.com/google/anneal/releases) (for example,
`0.2.0-alpha.16`, without the `anneal-v` prefix):

<!-- FIXME(alpha-release): pin exact 0.2.0-alpha.<N> at Thursday release cut -->

```sh
cargo install --locked cargo-anneal@<VERSION>
```

To install alongside another version of `cargo-anneal`, add
`--root <directory>` and invoke `<directory>/bin/cargo-anneal` directly.

## 2. Download the pinned toolchain

```sh
cargo anneal setup
```

`cargo anneal setup` downloads the SHA-256-pinned `x86_64` Linux omnibus
toolchain archive (**`~842 MiB`** compressed download, **`~3.6 GiB`** unpacked
under `$XDG_CACHE_HOME/anneal/toolchain/`, containing the pinned `rustc`,
`anneal-rustc-capture`, Lean `v4.35.0`, independent replay kernels, and bundled
Lean sources). Subsequent runs reuse the cached toolchain immediately; pass
`--clear-old` to remove older cached versions.

> [!NOTE]
> Building from a git checkout? `main` stays at `0.0.0-dev` with remote setup
> disabled. See [Scaffolding and testing](contributing/scaffolding.md) and
> [Releasing Anneal](contributing/releasing.md) to build and install a local
> omnibus archive.

## 3. Scaffold and verify your first proof

Create a self-contained runnable example outside any repository and verify it:

```sh
cargo anneal init --standalone --proof-dir ./hello-anneal
cargo anneal verify \
  --request ./hello-anneal/request.json \
  --receipt-out ./hello-anneal/receipt.json
```

`init --standalone` writes four files: `lib.rs` (a `zero() -> u64` function),
`request.json`, `Spec.lean`, and `Proof.lean`. Expect roughly **`15–17s`** for
a warm single-unit `verify` run. A passing run exits `0` and prints a
`[SCOPED] VERIFIED` card (`[OK]` is reserved for untainted whole-crate
verification).

## 4. Mutate the code and watch verification fail

Edit `./hello-anneal/lib.rs` so `zero()` returns `1` instead of `0`, then rerun
`cargo anneal verify`:

```sh
sed -i 's/    0/    1/' ./hello-anneal/lib.rs
cargo anneal verify --request ./hello-anneal/request.json
```

Anneal rejects the mismatch (`[FAIL]`, exit code `1`) with the exact Lean
defeq error. Change `1` back to `0` and rerun to return to exit `0`.

## 5. Inspect the receipt offline

`cargo anneal inspect` validates Receipt Schema v3 cross-checks and displays
the 6-axis assurance profile offline:

```sh
cargo anneal inspect ./hello-anneal/receipt.json \
  --allow-anneal-unstable=capture_alpha,mir_ast,mir_semantics
```

Every alpha receipt records the unstable capture and candidate Lean semantics
features it used (`capture_alpha`, `mir_ast`, `mir_semantics`, and `refinement`
for envelope specs), so bare `inspect` fails closed unless you admit them with
`--allow-anneal-unstable=...` (or pass `--passive` for read-only viewing
without pass/taint gating).

## 6. Try the flagship `unsafe` Rust example

In a checkout of `google/anneal`, verify the stable `unsafe` Rust example
(`u64::unchecked_sub`) under
[`examples/01-flagship/`](../examples/01-flagship/):

```sh
cargo anneal verify \
  --manifest-path examples/01-flagship/Cargo.toml \
  --proof-dir examples/01-flagship/proof
```

If your `~/.cargo/config.toml` sets compiler or linker overrides (such as
`[build]`, `[target.*]`, or `[env]` for `sccache`, `mold`, `lld`, or `jobs`),
`--manifest-path` fails closed because compiler overrides can alter MIR. Run
with an isolated `CARGO_HOME` (or pass an explicit `--request` file):

```sh
CARGO_HOME="$(mktemp -d)" cargo anneal verify \
  --manifest-path examples/01-flagship/Cargo.toml \
  --proof-dir examples/01-flagship/proof
```

## 7. Verify your own Cargo crate

Inside a single-target Cargo library or binary crate with no required normal or
build dependencies:

```sh
cargo anneal init              # Profile v1 scalar starter (proof/Spec.lean, Proof.lean)
cargo anneal init --profile v2 # Experimental Profile v2 starter (refs, slices, raw ptrs)
```

Cargo-mode `init` intentionally scaffolds a placeholder `exact ?_` proof stub
(which fails exit `1` until you complete the proof). Run
`cargo anneal skill --example` (or `--example --profile v2`) to print a complete
worked proof, or `cargo anneal skill` to view the bundled agent instructions.

## Next steps

- **[CLI Reference](cli-reference.md):** Subcommands, flags, exit codes, batch
  runs, taint flags, and Receipt v3 inspection.
- **[Supported Rust](supported-rust.md):** Exact Profile v1 and experimental
  Profile v2 construct tables, plus links to the auto-generated MIR coverage
  matrix and semantics profile card.
- **[How Anneal Earns Your Trust](how-anneal-earns-trust.md):** Assurance
  model, TCB components, and formal grounding.
