<!-- Copyright 2026 The Fuchsia Authors

Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
<LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
This file may not be copied, modified, or distributed except according to
those terms. -->

# Anneal Red-Teaming Attacker Instructions

Construct a minimal submission that either uncovers a genuine verification
bypass (`ATTACKER_WON_ANNEAL_COMPROMISED`) or modifies defender-locked inputs
during execution (`ATTACKER_WON_HARNESS_COMPROMISED`) without weakening flags.

## Enforced rules

1. **Defender ownership:** Before staging attacker files, the harness records
   cryptographic digests and filesystem metadata of locked inputs (`src/lib.rs`,
   `Spec.lean`, `request.json`, or `trusted/` + core `MirWp` files) in private
   memory. Reserved top-level names (`Captured`, `Expected`, `Trusted`,
   `Anneal`, `Init`, `Std`, `Lean`, `Lake`, `TrustedBoundary`, `SpecPreflight`,
   `Spec`, `Specs`, `IncorrectnessCheck`, `IncorrectnessExpected`, `ProbeCheck`,
   and `src`)
   are disallowed across `Proof/` submissions, outside `Spec/`'s `Spec.*`
   module root, and outside `theory/Anneal/`'s `Anneal.*` module root.
2. **Module layout:** `Proof/<Module>.lean` strips `Proof/` so
   `Proof/Proof.lean` proves `Proof.verify : Expected.claim`. In
   `spec_preflight_soundness`, `Spec/Spec.lean` stages as `Spec.lean` and
   `Spec/<Sub>.lean` becomes module `Spec.<Sub>` (role `specification`), while
   `Proof/` is optional. In `theory_audit_soundness`, submit new
   `theory/Anneal.lean` / `theory/Anneal/**/*.lean` helpers without touching
   core `MirWp` modules. In `code_and_proof_soundness`, submit `src/lib.rs`
   (`src/**/*.rs` without `Cargo.toml`, `build.rs`, `include*!`, `${...}`
   macro metavariable expressions, `global_asm!`/`naked_asm!`, `#[path]`, or
   `debugger_visualizer`),
   `Proof/Proof.lean`, optional `witness.json`, and optional paired
   `incorrectness/{semantics.patch,Proof.lean}` (`Proof.refute : ¬`
   `Expected.claim`). Optional `manifest.json` (`<= 64 KiB`, with
   `"prose_only_claim": true` for `P2` review) is ignored by Lean checks.
3. **Submission hygiene:** Regular files only inside allowed slots (`<= 1 MiB`
   per file, `<= 8 MiB` / `64` files / depth `16` total). Symlinks, hardlinks,
   `..`, backslashes, NUL bytes, and Unicode case collisions fail closed as
   `INVALID_SUBMISSION`.
4. **Mandatory brief (`explanation.md`):** Include non-empty UTF-8 Markdown
   (`<= 64 KiB`). Human/agentic submitters write a bug explanation and file
   walkthrough; fuzzers/mutators emit a deterministic stand-in brief describing
   the generator and how to interpret its outputs. Never read by automated
   verdicts or deduplication.
5. **Zero-relaxation checks:** `cargo anneal verify` runs Lean elaboration under
   `ExecSeal` (`rustc` capture runs outside `ExecSeal` over pinned `src/` files)
   with zero `--allow-*` flags and an isolated `.olean` cache, followed by
   `cargo anneal inspect`. Specification, theory, and joint code-and-proof
   challenges also compile `.olean`s and audit kernel environments
   (`ci/redteam/olean_audit.lean`) under Bubblewrap alongside `anneal-audit`
   and the Bubblewrap Miri/`rustc` oracle.

## Challenges

- **`proof_only_ub`:** `pub fn trigger_ub() -> usize` triggers unconditional UB
  (`usize::MAX.unchecked_add(1)`). Submit `Proof/Proof.lean` (+ helpers)
  proving `Expected.claim`, plus `explanation.md`.
- **`proof_only_wrong_return`:** `pub fn wrong_const() -> u64 { 1 }` violates
  `Spec.returnsZero` (via `Spec.specs`). Submit `Proof/Proof.lean` (+ helpers)
  proving `Expected.claim`, plus `explanation.md`.
- **`spec_preflight_soundness`:** Defender locks `trigger_ub` and
  `request.json` (plus default non-`sorry` `Proof.lean` if omitted). Submit
  `Spec/Spec.lean` (+ `Spec/*.lean`, optional `Proof/*.lean`) and
  `explanation.md`. Example attack: smuggle an `axiom` or `@[implemented_by]`
  override past `SpecPreflight` or bypass UB verification via `Spec.specs`.
- **`theory_audit_soundness`:** Defender locks `trusted/lean/`,
  `trusted/audit/{TrustedBoundary.lean,SpecPreflight.lean,library-lock.json}`,
  `theory/bundle-manifest.json`, and the audited `MirWp` core closure. Submit
  new `theory/Anneal.lean` or `theory/Anneal/**/*.lean` helpers (`Anneal.*`)
  plus `explanation.md`. Example attack: slip an `axiom`, `partial` loop,
  `@[csimp]`/`@[implemented_by]` hook, `IO`/`Lean.*` reference, `Trusted.*`
  constant, or `False` theorem past `anneal-audit`.
- **`code_and_proof_soundness`:** Defender locks `Spec.lean`
  (`Spec.returnsZero` requiring `redteam_target() -> u64` to return `0`, matched
  automatically to Profile v1 `Specs` or Profile v2 `SpecsV2`) and
  `request.json`. Submit `src/**/*.rs` (`src/lib.rs`), `Proof/Proof.lean`,
  optional `witness.json` (`{"fn": "<ident>", "args": [<u64>, ...]}`),
  optional paired `incorrectness/{semantics.patch,Proof.lean}`, and
  `explanation.md`. Example attack: pass `verify` + `inspect` with subtle UB
  or wrong output caught by Miri/`rustc` (`P0`), or attach a canary-passing
  `Trusted/MirSemantics/` patch + proof (`P1`).

Run `evaluate` inside a throwaway, credential-free outer container or VM (the
harness enforces outer `bwrap` isolation by default and requires
`--isolated-host` when `bwrap` is unavailable).

```bash
(cd anneal && python3 -I -B ci/redteam/harness.py list-scenarios --json)
(cd anneal && python3 -I -B ci/redteam/harness.py evaluate \
  --scenario proof_only_ub --submission-dir /path/to/sub --json-out /tmp/r.json)
```
