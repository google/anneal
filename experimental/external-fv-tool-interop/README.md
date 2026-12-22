<!--
Copyright 2026 The Fuchsia Authors

Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
<LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
This file may not be copied, modified, or distributed except according to
those terms.
-->

# External Verification Tool Interoperability (`external-fv-tool-interop`)

> [!NOTE]
> **Experimental incubator — not audited, not shipped.**
> This prototype lives under `experimental/external-fv-tool-interop/` and is
> isolated from the root Cargo workspace, `trusted/`, release archives, and
> core merge gates.

## Scope

Zero-TCB out-of-tree prototype for interoperability between single-authored
Anneal specifications and external verification tools:

- **Shared specification core (`src/spec_core.rs`):** Typed `Expr` AST with
  injective canonical encoding, short-circuiting boolean operators, checked
  narrow integer semantics outside `Expr::Math` (including signed `MIN % -1`
  trap parity and `checked_*` lowering) vs. wide `i128` semantics inside
  `Expr::Math`, static executability classification (`Executable`,
  `FinitelyQuantified`, `NonExecutable`), exhaustive `FnContract`
  (`spec_closure_sha256`, including pointer-sized integer widths) and
  `ProtocolSpec` (`protocol_spec_sha256`) digests, and three explicit
  state-bridge modes (`in_crate_view`, `model_view_trait`, `shadow_wrapper`).
- **Per-tool emitters (`src/emitters.rs`):** Identifier-validated,
  digest-pinned emitters that lower checked clauses into concrete checks and
  disclose unlowered clauses in `unchecked_clauses` (and assumed preconditions
  in `assumed_clauses`): `#[cfg(anneal_checks)]` runtime wrappers (`assert!`),
  guard-directed `proptest` harnesses (`prop_assume!`/`prop_assert!` and
  accepted/generated habitation counters), Kani contract wrappers
  (`kani::requires`/`kani::ensures` on a parameter-bearing wrapper paired with
  `kani::proof_for_contract`, `kani::cover!`, and a shared stock `cargo test`
  playback shim), Stateright `impl Model` lowering real guards, Cartesian
  argument domains, `rust_handler` transitions, and `last_action` updates
  (with `in_crate_view` wrapped inside one
  `#[cfg(all(test, anneal_model_view))]` module), and TLA+/TLC `.tla`/`.cfg`
  (`EXTENDS Integers, Sequences`, `CONSTANTS`, `_action` + `VIEW`, and one
  isolated `Next<Action>BugControl` + `<Name><Action>BugControl.cfg` per
  mutated action).
- **ITF v1 encoder and TLC `-tool` decoder (`src/trace_itf.rs`):** ITF v1
  JSON encoder (`#bigint` integers, tagged initial `_action`, and all declared
  variables defined in every state), TLC 2.15 `-tool` safety trace decoder
  supporting BFS (`2217`) and DFID (`2216`) frames with 80-column wrapped
  continuation-line joining, contiguous 1..n state validation, and TLC string
  unescaping (rejecting liveness `2122`/`2218`), Kani `concrete_vals`
  extractor, and identifier-validated Rust `#[test]` replay code generator
  asserting invariants at initial state 0 and every step while honoring
  `shadow_wrapper` observer allowlists.
- **External evidence and assurance algebra (`src/evidence.rs`):**
  Exhaustively content-addressed `anneal-external-evidence/1` sidecar records
  (safe path-component validation, leaving Receipt v3 untouched), four-axis
  composition (`anneal-composite-claim/1`) enforcing link well-formedness on
  all parts, structural `external:` attribution and normalized effective-trust
  `lean-kernel` anti-impersonation, single implementation digest + exact
  `refines` set equality + non-sampled model checks in mixed composites,
  commutative `Coverage::combine`, non-laundering census tier projection
  (blocking `clauses_unchecked`), and discrimination-gated statement rendering.

## Not Exercised (Prototype Surrogates)

This out-of-tree incubator crate has zero external dependencies and is isolated
from `zerocopy`; in-tree unit tests exercise local surrogates rather than live
external tools:

- Emitted Kani contracts are compiled against the crate-level
  `emit_kani_playback_shim()` harness (not real `cargo-kani`).
- Emitted Stateright models are compiled against an in-test mock `stateright`
  crate (not the real `stateright` crate). `ProtocolSpec.state_type` is
  validated and pinned in `protocol_spec_sha256`, while emitted harnesses
  operate on `<Name>State` rather than binding directly to an external Rust
  struct type (`shadow_wrapper` demotes invariants to `unchecked_clauses`
  under `partial_field_observability`).
- Emitted `proptest` harnesses are not compiled in-tree.
- `ProtocolSpec` TLA+ strings (`guard_tla`, `effect_tla`, `tla_body`) and Rust
  strings (`rust_guard`, `rust_handler`, `rust_predicate`) are authored
  independently per backend with no cross-tool equivalence check, and
  `protocol_spec_sha256` pins handler path strings rather than handler bodies.
- `fixtures/DstLayout.golden.tla` is string-compared in unit tests (not run
  through SANY/TLC during `cargo test`), TLC `-tool` decoder tests (including
  80-column wrapped multi-line state values) use synthetic trace fixtures, and
  `fixtures/tlc_evidence.golden.json` is a synthetic record carrying SHA-256
  digests of sample payloads.
- `padding_needed_for` and `DstLayout` are local stand-in models rather than
  real `zerocopy` items (integer-only `ParamSpec` cannot yet express
  `NonZeroUsize`, and `experimental/` may not depend on external crates).

## Graduation Target

Once specification-core newtype admission and protocol lowering stabilize,
graduate the core library into `tools/anneal-spec/` and `tools/anneal-evidence/`
in a follow-up PR that deletes `experimental/external-fv-tool-interop/`.

## Local Reproduction

Run the zero-dependency Rust test suite directly with Cargo. Because the
offline `bwrap` sandbox used by `ci/run_experimental_ci.py` has no bundled
`rustc` toolchain and suppresses stdout on passing runs, a green experimental
CI run provides **no** Rust compile, Rust test, or Rust-emitter-vs-golden
parity signal (the `NOTICE: rustc not on sandbox PATH` skip banner is visible
only when running `./ci.sh` directly). Always run `cargo test --offline`
locally when modifying Rust files:

```bash
cargo test --offline --locked \
  --target-dir "${TMPDIR:-/tmp}/anneal-ext-fv-target" \
  --manifest-path experimental/external-fv-tool-interop/Cargo.toml
```

Run the sandboxed experimental CI check (offline `bwrap`, validating committed
golden fixtures under `fixtures/` with the mirrored Python validator and
running `rustc --test` only when `rustc` is on `$PATH`):

```bash
python3 -I -B ci/run_experimental_ci.py --mode changed --base origin/main
```
