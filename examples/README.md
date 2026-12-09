<!-- Copyright 2026 The Fuchsia Authors

Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
<LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
This file may not be copied, modified, or distributed except according to
those terms. -->

# Anneal Examples

Runnable examples verified against `cargo anneal verify`.

## Included examples

| Example | Profile | What it demonstrates |
| :--- | :--- | :--- |
| [`01-flagship/`](01-flagship/) | Profile v1 | Stable `unsafe` Rust (`u64::unchecked_sub`), formal safety precondition (`rhs <= lhs`), functional postcondition (`lhs - rhs`), and mutation rejection. |

## Running the flagship example

After installing `cargo-anneal` and running `cargo anneal setup` (see
[`docs/quickstart.md`](../docs/quickstart.md)):

```sh
cargo anneal verify \
  --manifest-path examples/01-flagship/Cargo.toml \
  --proof-dir examples/01-flagship/proof
```

To see verification fail closed on a bug, edit
[`examples/01-flagship/src/lib.rs`](01-flagship/src/lib.rs) (for example, swap
`lhs` and `rhs` or return `lhs.wrapping_sub(rhs).wrapping_add(1)`) and rerun
the command above: `cargo anneal verify` exits `1` with a Lean proof failure.

If your `~/.cargo/config.toml` sets compiler or linker overrides (such as
`sccache`, `mold`, `lld`, or `[build]`/`[env]` tables), run with a clean
`CARGO_HOME`:

```sh
CARGO_HOME="$(mktemp -d)" cargo anneal verify \
  --manifest-path examples/01-flagship/Cargo.toml \
  --proof-dir examples/01-flagship/proof
```
