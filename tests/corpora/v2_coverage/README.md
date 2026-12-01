<!-- Copyright 2026 The Fuchsia Authors

Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
<LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
This file may not be copied, modified, or distributed except according to
those terms. -->

# Profile v2 Correspondence Coverage Fragments (`v2_coverage/`)

This directory implements the additive per-entry Profile v2 correspondence
coverage registry validated by `ci/check_v2_coverage_manifest.py`:

- **Profile v1 frozen baseline:** Profile v1 (`Trusted.MirSemantics.Step.V1Core`
  and the Step-04 correspondence baseline) is permanently frozen. Tuple, field,
  projection, and future Rust language correspondence consolidates directly onto
  Profile v2 (`SafetyRefinementV2On`) and direct `Program -> MiriProg` lowering
  (tracking: https://github.com/google/anneal/issues/47 and
  https://github.com/google/anneal/issues/59).
- **Definition of `CORRESPONDED_V2` and `correspondence_scope`:**
  Every `CORRESPONDED_V2` fragment MUST name a Profile v2 correspondence Lean
  theorem under `correspondence/Anneal/MirCorrespondence/ProfileV2*.lean` (or
  `MirCorrespondenceProof.lean`) and declare a closed `correspondence_scope`:
  - `canary_witness`: proved on a finite canary or domain-relativized witness
    (for example `ProfileV2CanaryDomain`, `ProfileV2ExtendedDomain`, or a
    single-program `V2_C*_lockstep` theorem); does **not** claim universal
    op-level correspondence.
  - `op_general`: universal `SafetyRefinementV2On` or `BiFaultEquivV2On` proof
    covering arbitrary well-formed programs using the operation, explicitly
    allowlisted in `OP_GENERAL_THEOREM_ALLOWLIST` in
    `ci/check_v2_coverage_manifest.py`. Unrelated lemmas (such as
    `Anneal.MiniRust.*`) and non-allowlisted domain theorems fail closed.
  Summary reports break out `corresponded_v2_by_scope` separately so canary
  witnesses are never conflated with op-general proofs, and `--check-monotonic`
  rejects `op_general -> canary_witness` regressions without an explicit waiver.
- **What is enforced today vs. Wave-0 building blocks:**
  - *Enforced today by `ci/test_check_v2_coverage_manifest.py`:* closed fragment
    schema (`<Cluster>/<op>.json`), fail-closed `correspondence_theorem`
    declaration lookup under `correspondence/` (errors if `correspondence/` is
    missing whenever any `CORRESPONDED_V2` fragment exists), public issue URLs
    for `UNBRIDGED_V2` entries, and fail-closed
    `tests/corpora/miri_ub/fixtures/<id>.json` resolution whenever optional
    `litmus_fixture_id` is set.
  - *Wave-0 library and CLI building blocks (ready to wire into `ci/checks.toml`
    and the live oracle runner in Wave-1 PRs):* `--check-monotonic` ratchet in
    `ci/check_v2_coverage_manifest.py`, `--check-monotonic-ids` and
    `classify_three_way_outcome` in `ci/run_miri_ub_oracle.py`,
    `classify_three_way` and `render_v2_kernel_wrapper` (`<= 900` steps,
    `DEFAULT_V2_KERNEL_TIMEOUT_SECS = 10` constant) in
    `tests/differential/src/lean_v2_kernel.rs`, and
    `ci/scripts/scaffold_mir_gap.py`.
- **Additive registration & `litmus_fixture_id` semantics:** Each PR creates or
  updates only its own `<Cluster>/<op>.json` fragment (no whole-directory hash
  pin). Optional `litmus_fixture_id` is populated only when an op-specific Tier
  B fixture exists under `tests/corpora/miri_ub/` (and is omitted rather than
  set to an unrelated placeholder when none exists yet). Note that adding new
  Tier B fixtures under `tests/corpora/miri_ub/` still requires refreshing
  `tier_b_corpus_sha256` in `ci/miri_oracle_pin.json` and running
  `ci/generate_semantics_profile_card.py --write`.
