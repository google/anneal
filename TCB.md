<!-- Copyright 2026 The Fuchsia Authors

Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
<LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
This file may not be copied, modified, or distributed except according to
those terms. -->

# Trusted Computing Base (TCB) Goals

This document records the goals governing Anneal's Trusted Computing Base (TCB),
its isolation boundary, and its integration with CI and release infrastructure.
It is anchored in [`META_PRINCIPLES.md`](META_PRINCIPLES.md) and
[`PRINCIPLES.md`](PRINCIPLES.md).

## Hard goals

These are binary requirements. Any acceptable TCB and assurance architecture
must satisfy both.

### 1. Operational TCB completeness

The top-level verification command that a user configures to run in CI
(currently `cargo anneal verify`, though the entry point may change) is the
authoritative entry point. Whatever that entry point produces must uphold the
promise in [`PRINCIPLES.md`](PRINCIPLES.md):

- It never fails open, and it emits an honest TCB audit log listing the code
  and assumptions trusted to compile the user's code and verify it.
- If the entry point supports any development-only or experimental tainted mode
  ([`PRINCIPLES.md`](PRINCIPLES.md), Footnote 2), it must guarantee that an
  experimental module cannot hijack the parent verification process, suppress
  or alter taint reporting, or influence untainted results. Any bug permitting
  such interference is a TCB bug.

**Definition of the first-party TCB.** Everything first-party—code, build and
packaging logic, configuration, pinned external dependencies and toolchains, CI
and release pipelines, delegation rules, and the TCB isolation enforcement
mechanism itself—belongs to the first-party TCB if a bug or adversarial change
in it could either:

1. cause the distributed verification entry point to fail to uphold
   [`PRINCIPLES.md`](PRINCIPLES.md) (even something as basic as unconditionally
   exiting `0` with no output), or
2. allow an un-signed-off change to enter the first-party TCB or reach a
   distributed release.

External dependencies (such as `rustc`, the Lean 4 kernel, the host OS, and
code-hosting or distribution platforms) are part of the total TCB and belong in
the user's TCB audit log or explicit threat-model assumptions. The first-party
TCB covers first-party artifacts plus the selection and pinning of external
inputs.

### 2. Authorized human sign-off and maintainer-side bounded review

Every distributed version of the verification entry point (for example,
packages published on `crates.io` or distributed release artifacts) must
contain only first-party TCB that has been signed off by an authorized human,
optionally via human-authorized delegation to other humans, agents, or
mechanical processes. Keeping a trunk branch continuously compliant is
instrumental to this end rather than an end in itself.

Because delegation rules and enforcement mechanisms are themselves part of the
first-party TCB under Goal 1, no component can self-delegate or silently widen
delegation scope.

- **Maintainer-side bounded review:** As the maintainer-side dual of
  [`META_PRINCIPLES.md`](META_PRINCIPLES.md) §1, a human reviewer signing off
  on TCB changes must be able to safely ignore everything outside the
  first-party TCB—no matter how complex or adversarial it is (including proofs,
  theories, tests, tools, build-time execution, elaboration, and caches).
- **Account-identity assumption:** Per
  [`META_PRINCIPLES.md`](META_PRINCIPLES.md) §2, access to an authorized
  human's account is explicitly assumed sufficient for human sign-off.
  Defending against compromised or agent-held human accounts, or requiring
  hardware-presence cryptographic sign-off, is a non-goal.

## Continuous and nice-to-have goals

Once the hard goals above are satisfied, we optimize the following continuous
properties within reason:

1. **Minimal TCB size:** Keep the first-party TCB—covering both the
   verification entry point and the isolation, CI, and release enforcement
   machinery—as small as possible.
2. **Minimal TCB complexity and structural enforcement:** Keep the TCB simple
   enough that a qualified human reviewer is unlikely to miss bugs. Prefer
   structural impossibility (cannot import, link, mount, execute, or poison a
   trusted cache) and a single source of truth over sprawling path lists or
   duplicative policy scripts.
3. **Minimal, easily reviewable TCB diffs:** Structure the TCB and its
   surrounding boundaries so that routine changes touching the TCB produce
   small, localized, easily reviewable diffs.
4. **High non-TCB autonomous velocity and low human-review friction:** Allow
   non-TCB code—including agent-authored proofs, theories, tests, tools, and
   documentation—to evolve and merge rapidly without human TCB sign-off, and
   avoid spuriously invalidating TCB sign-off on non-TCB edits or rebases.
5. **Minimal, explicitly declared external assumptions:** Minimize residual
   external and platform trust assumptions where practical, and state every
   remaining assumption explicitly ([`META_PRINCIPLES.md`](META_PRINCIPLES.md)
   §2) rather than relying on bypassable partial defenses.
6. **High TCB flexibility for future Anneal features:** Keep the TCB flexible
   enough to accommodate future expansions to the properties and Rust features
   built with Anneal ([`PRINCIPLES.md`](PRINCIPLES.md), "Don't foreclose
   increasing expressive power").
7. **Eventual verification-framework readiness:** Where it does not
   significantly complicate or worsen the design, keep the TCB, CI, and
   assurance infrastructure flexible enough to evolve toward a general
   verification framework as described in
   [`FRAMEWORK_PRINCIPLES.md`][framework-principles].
8. **External auditability and inspectability:** Make it straightforward for
   downstream adopters and external auditors to inspect what is in the TCB and
   verify that it was signed off. Whether any part of external auditability
   should remain a continuous goal or be elevated to a hard goal is an open
   trade-off against TCB size and complexity.

## Second-level hard goals

The goals below are logically implied by the top-level hard goals above. To
avoid over-constraining the design space, each goal is stated alongside a
logically total set of exception conditions under which it may be relaxed
without violating the top-level hard goals.

### 1. Total, fail-closed TCB classification

Every artifact, dependency, build step, and configuration input that
participates in producing or running the distributed entry point, or in
enforcing sign-off, must be unambiguously classified as either in-TCB or
non-TCB, failing closed on anything unclassified.

- **Exception:** An artifact may be omitted from classification only if it is
  provably unreachable from both (a) building, packaging, or executing the
  distributed entry point and (b) enforcing sign-off—and the reachability check
  itself fails closed.

### 2. No silent transitive influence from non-TCB to TCB (monotonicity)

No non-TCB component `U` may influence any behavior of a TCB component `T`,
where *behavior* is construed broadly across `T`'s entire lifecycle (from
authoring and build through packaging, distribution, and runtime). Otherwise
`U` could cause `T` to fail [`PRINCIPLES.md`](PRINCIPLES.md) or bypass
sign-off without human review, contradicting Hard Goals 1 and 2. (Note that
components whose sign-off is satisfied via delegation remain in the TCB and are
governed by §7 below rather than treated as non-TCB.)

- **Exceptions (logically total):**
  1. **Certificate-checked, fail-closed boundary:** `U` executes inside a
     containment boundary that prevents side effects on `T`, and `T` accepts
     `U`'s output only after independently checking a self-sufficient
     certificate against `T`'s own trusted inputs—failing closed otherwise (so
     at worst `U` affects completeness or performance, never soundness).
  2. **Irreversibly observed tainted channel
     ([`PRINCIPLES.md`](PRINCIPLES.md), Footnote 2):** `T` guarantees—via
     containment or irreversible happens-before observation—that `U` cannot
     prevent taint reporting or influence any untainted result.
  3. **Explicit out-of-scope assumption
     ([`META_PRINCIPLES.md`](META_PRINCIPLES.md) §2):** The influence vector
     lies outside the threat model and is explicitly declared as an external or
     environment assumption.

### 3. Build-, elaboration-, and cache-time execution isolation

Building, compiling, elaborating, caching, or packaging a TCB artifact must
never execute arbitrary non-TCB code in the same privilege domain (for example,
Rust `build.rs` scripts or procedural macros, Lean metaprogramming or
elaboration hooks, unisolated Python imports or bytecode, shell scripts, or
shared mutable caches).

- **Exceptions (logically total):**
  1. **Strict containment plus a §2 exception:** Non-TCB code executes inside
     an isolation boundary (for example, an OS sandbox, separate VM, container,
     separate CI job, verified pure language subset enforced before execution,
     or any other isolation boundary) whose outputs cross back into the TCB
     only via a §2 exception.
  2. **Cache trust monotonicity or mechanical re-verification:** Every cache or
     prebuilt artifact read by a TCB step is either (a) writable exclusively by
     processes at least as trusted as the reader, or (b) mechanically
     re-verified by the TCB reader against trusted inputs so a poisoned cache
     can never produce a false pass.

### 4. Tamper-resistant enforcement and no self-approval (bootstrap closure)

A proposed change must never execute its own modified copy of the TCB boundary
definition, sign-off checker, CI control plane, delegation rules, or release
pipeline in order to approve or ship itself, nor weaken the boundary in the
same change to un-classify files it edits.

- **Exceptions (logically total):**
  1. **Trusted-base enforcement with monotonic boundary evaluation:**
     Enforcement runs from an already human-signed-off version of the
     gatekeeper and evaluates against the union of old and new TCB boundaries,
     requiring sign-off on any boundary or gatekeeper change before it takes
     effect.
  2. **Out-of-band human gate:** An authorized human directly reviews and
     executes the gatekeeper promotion or release outside the modified
     pipeline.

### 5. End-to-end provenance from sign-off to distributed entry point

Every distributed release of the verification entry point (for example, a
`crates.io` package, container image, or binary toolchain archive) must
faithfully correspond to a revision whose first-party TCB has authorized human
sign-off, with no un-signed-off mutations during build or packaging.

- **Exceptions (logically total):**
  1. **In-TCB isolated release pipeline:** Only a human-signed-off, isolated
     release process builds and publishes from a signed-off revision.
  2. **Direct human build and publication:** An authorized human performs and
     signs off the build and publication directly.
  3. **Independent reproducible verification:** Independent rebuilders or users
     deterministically verify that the distributed artifact matches a
     signed-off source revision bit-for-bit (removing the build pipeline from
     the TCB).
  4. **Explicit distribution-platform assumption
     ([`META_PRINCIPLES.md`](META_PRINCIPLES.md) §2):** Post-publication
     integrity of the distribution host is explicitly assumed.

### 6. Faithful entry-point input/output binding and audit-log honesty

At user runtime, the distributed entry point must faithfully bind the user's
actual source code, build configuration, and requested specifications to the
verified claim, and emit an exit status and TCB audit log that honestly reflect
every trusted component and any taint—never silently skipping code, reusing
stale verdicts, or omitting trusted components.

- **Exception:** Integrity of the user's execution environment (such as an
  uncompromised CI runner, OS, and operator-managed caches or installations) is
  explicitly declared as an out-of-scope environment assumption per
  [`META_PRINCIPLES.md`](META_PRINCIPLES.md) §2.

### 7. Scoped, non-self-weakening delegation

Delegated components remain part of the TCB; delegation governs how their
sign-off is satisfied. Valid delegation regimes include (among others,
including hybrids):

1. **No delegation machinery:** Every TCB change requires direct sign-off from
   an authorized human (no delegation subsystem exists in the TCB).
2. **Platform-level human-to-human authorization:** Adding or removing co-equal
   authorized human maintainers lives in the explicitly trusted hosting or
   distribution platform's access controls (consistent with the
   account-identity assumption).
3. **Scoped first-party delegation (humans, agents, or mechanical processes):**
   The delegation's scope, validity criteria, and revocation path are
   explicitly defined inside the TCB (or in an external human-controlled root
   explicitly declared in the TCB).

In every regime, a delegation rule must never grant a bounded or non-human
delegate authority to modify the enforcement mechanism or delegation rules in a
way that weakens or breaks enforcement going forward, because the effects of
such a change are permanent rather than scoped. Modifying enforcement—or adding
a co-equal authorized human maintainer—requires direct sign-off by an existing
authorized human.

## Second-level continuous goals

The properties below are logically implied by the top-level continuous goals
above and carry explicit exception conditions to avoid over-constraining the
design:

1. **Single source of truth for the TCB boundary:** Maintain one canonical
   definition of what is in the TCB, from which review gating, CI and build
   isolation, static and kernel audits, packaging, and audit-log generation all
   derive.
   - *Exception:* Multiple sources are acceptable if either (a) secondary
     checks are mechanically derived from a single authoritative source, or (b)
     multiple sources are co-equal and their semantic equivalence—not merely
     syntactic similarity, failing closed on parser divergence—is mechanically
     enforced.
2. **Structural and physical boundary alignment:** Align trust boundaries with
   coarse, immediately visible boundaries (for example, a separate directory,
   package, workspace, branch, repository, or any other separation mechanism)
   rather than fine-grained allowlists or carving untrusted holes inside a
   trusted tree.
   - *Exception:* Finer-grained boundaries are acceptable if enforced
     mechanically from a small canonical definition while remaining obvious to
     human reviewers and producing clean diffs.
3. **Intuition-faithful definitions, specifications, and guards:** Author every
   TCB definition, specification, policy rule, and guard so that a qualified
   human reviewer's first-impression intuition matches its actual mathematical
   and operational meaning. Guard against vacuous implications (`if X then Y`
   silently permitting arbitrary `Y` when `X` is uninhabited, unreachable, or
   accidentally skipped), hidden negative-list exceptions, parser divergence,
   formal-logic footguns, and misleadingly strong predicate names.
   - *Exception:* Where formal or platform constraints require an unintuitive
     encoding, isolate it behind a small, well-documented boundary and pair it
     with a positive non-vacuity check confirming the guard actually fires and
     fails when broken.
4. **Content-bound sign-off stability:** Avoid spuriously invalidating human
   TCB sign-off on non-TCB edits, rebases, or stacked non-TCB changes while
   requiring fresh sign-off on any change to TCB content.
   - *Exception:* Commit-level sign-off is acceptable if TCB changes are rare,
     small, and land independently ahead of non-TCB work.
5. **Decoupling high-churn non-TCB data from TCB artifacts:** Keep lists of
   untrusted modules, non-TCB test suites, lint fixtures, proof libraries, and
   non-policy documentation out of TCB files and TCB build or cache keys so
   routine non-TCB churn never creates TCB diffs.
   - *Exception:* Negative or adversarial tests guarding TCB invariants may
     remain review-gated when removing them would weaken assurance without a
     structural replacement.
6. **Checker-over-generator factoring:** Keep search, lowering, optimization,
   tactic execution, and user-facing ergonomics outside the TCB behind narrow,
   independently checkable interfaces so the TCB focuses on checking rather
   than computing.
   - *Exception:* Components where a checker is no simpler than the generator,
     or ergonomic front-ends sitting safely outside an authoritative verdict
     gate that cannot forge a passing exit status or audit log.
7. **Tool-agnostic core vs. domain-specific semantics:** Keep the generic
   assurance substrate (certificate checking, isolation, tainting and
   disclosure, receipt and audit-log emission) cleanly separable from
   Rust-specific definitions where it does not significantly complicate the
   TCB.
   - *Exception:* Avoid speculative abstractions that enlarge or obscure
     today's TCB without earning their keep.
8. **Human-legible diffs at lock, pin, and promotion boundaries:** Ensure
   routine TCB updates (pin bumps, lock refreshes, component graduations)
   produce small, semantically legible diffs without opaque generated blobs or
   mixed trusted/untrusted manifests.
   - *Exception:* Unavoidable large upstream bumps should still isolate
     mechanical churn from human-authored semantic changes.
9. **Offline-inspectable TCB inventory:** Make it trivial for a downstream
   adopter or external auditor to inspect the complete first-party TCB and
   external pins matching the user's TCB audit log.
   - *Exception:* Historical sign-off records may rely on the hosting platform
     API (consistent with the account-identity assumption), cleanly separated
     from the offline-inspectable TCB inventory.

## Design patterns and techniques

The following reusable patterns are illustrative, non-exhaustive examples—not
mandatory design choices and not a checklist. A strong design may use none of
them, combine only one or two, or invent entirely different mechanisms;
adopting more patterns than necessary often harms TCB simplicity.

1. **Untrusted pure producer + trusted verifier (certificate-producing
   pattern):** Move complex synthesis, lowering, extraction, optimization, or
   proof search into untrusted code that outputs `(artifact, certificate)`, and
   let a small trusted verifier check `(trusted_input, artifact, certificate)`.
   Two details are load-bearing: contain the producer against side effects on
   the verifier/host, and validate against the real trusted input rather than a
   producer-supplied summary.
2. **Irreversible happens-before observation (pre-committed taint):** When you
   only need to guarantee an observer sees that untrusted code ran (for
   example, emitting a taint marker under [`PRINCIPLES.md`](PRINCIPLES.md)
   Footnote 2), commit the observation strictly *before* running untrusted code
   (even unsandboxed). This requires strict happens-before ordering, zero
   erasure/masking capability held by the untrusted step (note shared-job vs.
   separate-job boundaries in CI), and no buffering or eventual-consistency
   reordering.
3. **The "delete everything else" build test (non-interference by
   construction):** Build and verify distributed TCB artifacts from a clean
   tree with every non-TCB file deleted (or replaced with adversarial content),
   establishing build-time non-interference by construction.
4. **Tiny authoritative outer gate (split-privilege verdict wrapper):**
   Separate complex orchestration and UX from a minimal verdict gate that owns
   the final exit code and TCB audit log—for example, flipping an irreversible
   taint latch before spawning sandboxed experimental code.
5. **Physical isolation via coarse separation boundaries:** Consider housing
   the minimal TCB in a strictly separate workspace, branch (for example, an
   orphan or disjoint-history branch), repository, or any other separation
   mechanism where every commit requires human review, while fast-moving
   non-TCB work pins the TCB by hash or version and evolves autonomously.
6. **Trust-eliminating mechanical delegation (verified-core shrinking):**
   Whenever a TCB component grows large, prove inside the proof kernel that it
   refines a much smaller trusted specification, moving the large
   implementation outside the TCB while keeping only the small specification
   and proof-checking boundary inside it.
7. **Build-graph-derived closure:** Make the compiler or build system enforce
   the trust boundary as a compile, link, or build error (for example, disjoint
   workspaces or packages where TCB targets physically cannot reference non-TCB
   targets) rather than relying solely on after-the-fact lints.
8. **Content-addressed TCB tree-hash sign-off:** Bind human approval to the
   cryptographic digest of the TCB tree rather than a full commit SHA or PR
   number, so rebases, stacked PRs, and non-TCB edits leave sign-off intact
   while any TCB change invalidates it.
9. **Monotonic cache stratification or zero-trust caches:** Either strictly
   partition caches so trusted builds read only caches written exclusively by
   trusted-input builds (untrusted builds get read-only access), or treat
   cached entries as untrusted hints mechanically re-verified before use.
10. **Pinned-base control-plane execution:** Always execute CI and enforcement
    code from the last human-signed-off revision rather than the candidate
    change, and evaluate boundary changes under the union of base and candidate
    rules so a change cannot de-classify and edit a TCB file simultaneously.
11. **Untrusted assurance amplifiers:** Use non-TCB differential testing,
    guard-mutation suites, and non-vacuity witnesses to catch semantic bugs and
    make human review of TCB diffs faster and more reliable without pulling the
    test harnesses into the TCB.
12. **Canonical, partitioned manifests:** Keep trusted and untrusted entries in
    separate, stably ordered, human-readable manifests rather than mixed files
    or opaque generated blobs so TCB diffs stay minimal and legible.
13. **Decoupled untrusted developer tool + tiny CI-only verifier:** Split the
    user workflow into an untrusted developer tool run locally (and optionally
    as an initial CI step) that emits a self-sufficient certificate bundle, and
    a tiny CI-only TCB verifier that checks it against the user's real inputs.
    Load-bearing conditions: the bundle must be independently checkable and
    bound to real sources/config/specs (not a trust-me summary), and the
    untrusted run must be isolated from mutating the verifier, toolchain, or
    user checkout (for example, separate CI jobs or sandboxing).

## Open questions for architecture design

Two questions are intentionally left open to be resolved during design:

- **Experimental or unvetted TCB tier:** How to handle rapidly evolving
  experimental capabilities—for example, supporting them behind a strictly
  contained tainted mode ([`PRINCIPLES.md`](PRINCIPLES.md), Footnote 2),
  keeping the TCB small and factored enough that all TCB code receives human
  sign-off while fast-moving code lives outside the TCB, or using another
  factoring or hybrid approach.
- **Trunk vs. release-time enforcement:** Where sign-off enforcement should
  live—for example, keeping a trunk branch continuously signed-off, decoupling
  trunk from release promotion, combining both, or using another gating model.

[framework-principles]: https://github.com/joshlf/anneal/blob/635160a3f9ba75c4cf6578e34ddafb87f5121844/FRAMEWORK_PRINCIPLES.md
