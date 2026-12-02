<!-- Copyright 2026 The Fuchsia Authors

Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
<LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
This file may not be copied, modified, or distributed except according to
those terms. -->

# anneal-corpus-scan

`anneal-corpus-scan` measures what share of a real Rust crate's Mid-level
Intermediate Representation (MIR) falls within Anneal's supported Rust fragment,
and attributes blocked lines back to specific language constructs. It lives in
the untrusted `tools/` directory, outside the root Cargo workspace, so scanning
diagnostics never enter Anneal's trusted computing base.

## Taxonomy and status vocabularies

[`canonical_taxonomy_v1.json`](canonical_taxonomy_v1.json) catalogs 99 MIR
constructs and keeps every variant of the gated IR enums in
`trusted/rustc-capture/src/ir.rs` and Lean AST inductives under
`trusted/lean/Trusted/MirAst/` aligned through CI lockstep checks:

- **`status`**:
  - `SUPPORTED_END_TO_END`: captured by `rustc-capture` and given operational
    semantics in Lean (`admissible_for_coverage` is `true`).
  - `FAIL_CLOSED_REFUSED`: rejected during compiler capture or IR validation
    before Lean verification runs.
  - `CAPTURED_ONLY_NO_SEMANTICS`: present in the AST definition but refused by
    static admission or faulted as unsupported in Lean.
  - `UNMODELED_OUT_OF_SCOPE`: Rust features outside Anneal's sequential scope,
    such as threads, atomics, SIMD, or `async` coroutines.
- **`oracle_coverage`**: whether a construct is backed by both `rustc` and Miri
  (`RUSTC_AND_MIRI`), `rustc` alone (`RUSTC_ONLY`), Anneal's model contracts
  alone (`ANNEAL_MODEL_ONLY`), or compiler/diagnostic gates (`NONE`).
- **`correspondence_tier`**: Anneal pairs its sequential MIR subset against
  upstream references using two profiles—Profile v1 (a scalar and enum subset
  with universal simulation proofs) and Profile v2 (references, raw pointers,
  and slices using canary-checked correspondence)—see
  [`docs/mir-correspondence-strategy.md`](../../docs/mir-correspondence-strategy.md)
  and [`docs/architecture.md`](../../docs/architecture.md):
  - `PROFILE_V1_UNIVERSAL_LOCKED`: universal Profile v1 correspondence proof.
  - `PROFILE_V2_CANARY_ONLY`: domain-relativized Profile v2 canary checks.
  - `NO_CORRESPONDENCE_PROOF`: modeled without an upstream simulation proof.
  - `NOT_APPLICABLE`: construct is not admitted end-to-end.

## Admissibility scopes and Pareto attribution

`finalize_crate_report` produces canonical `anneal-crate-scan/v1` JSON reports
with explicit separation between local, unit, and whole-crate gates:

- **`direct_admissible`** records whether a function has zero direct MIR or
  type blockers of its own (ignoring `unit_level_blockers` and callees, though
  nonzero compiler exits still fail closed).
- **`transitive_admissible`** propagates `unit_level_blockers`, taxonomy version
  mismatches, compiler exit failures, missing or duplicate function indices, and
  blockers or `unsafe fn` flags along reachable intra-crate callees. Note that
  Lean Profile v1 checks all bodies in the captured crate, whereas
  `finalize_crate_report` walks reachable callees per selected function.
- **`crate_level_blockers`** records whole-crate gates (such as whole-crate
  `union` items or `unsafe trait` / `unsafe impl` declarations) as crate
  metadata without marking unrelated clean functions inadmissible.

`compute_line_dedup_pareto` deduplicates blocked lines by physical
`(crate_name, file, line)` so overlapping functions or macro wrappers count each
line once, ranks constructs by exact rational equal-split credit, and caps the
greedy sequence at 25 steps (`greedy_truncated` marks overflow) and top 10
coupled bundles (`2..=4`). Synthetic scanner/compiler errors
(`SYNTHETIC_BLOCKER_IDS`) are stripped and counted separately in
`synthetic_only_blocked_loc`, while real unit-wide taxonomy gates such as
`crate_gate_native_libs` remain attributed because they block that unit.

## Updating the taxonomy on trusted changes

Whenever a PR adds or removes a variant in the gated capture IR enums or Lean
MIR AST inductives, or shifts cited line numbers past EOF in `trusted/` or
`docs/`, update [`canonical_taxonomy_v1.json`](canonical_taxonomy_v1.json) and
run `python3 -I -B ./ci/check_taxonomy_lockstep.py`.
