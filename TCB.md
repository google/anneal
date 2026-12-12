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
