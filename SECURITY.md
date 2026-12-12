<!-- Copyright 2026 The Fuchsia Authors

Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
<LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
This file may not be copied, modified, or distributed except according to
those terms. -->

# Security Policy

How to report an issue depends on whether it affects **host/sandbox security**
or **alpha verifier soundness**.

## Host Security, Sandbox Escapes, RCE, and Supply-Chain Vulnerabilities

Report security vulnerabilities in Anneal tooling privately via
[https://g.co/vulnz](https://g.co/vulnz). This includes:

- `cargo-anneal` elaborator sandbox containment escapes (`linux_bwrap`,
  `linux_landlock_seccomp`, or `ExecSeal`),
- arbitrary code execution (RCE) or unintended host filesystem/credential
  access when verifying an untrusted crate or proof, and
- supply-chain, release-artifact, or packaging security vulnerabilities.

If you are unsure whether a finding affects host or sandbox security, report it
privately at [https://g.co/vulnz](https://g.co/vulnz) first.

We use g.co/vulnz for our intake, and do coordination and disclosure here on
GitHub (including using GitHub Security Advisory). The Google Security Team
will respond within 5 working days of your report on g.co/vulnz.

Eligibility for the [Google Open Source Software Vulnerability Rewards
Program][oss-vrp] is determined by the [Google Open Source Software
Vulnerability Reward Program Rules][oss-vrp-rules].

## Alpha Verifier Soundness Bugs and False Proofs

Anneal is currently **alpha** software and has not yet completed an independent
audit of its Trusted Computing Base (TCB). Do not rely on alpha runs as a
production security or soundness guarantee.

During alpha, **verifier soundness bugs, false proofs, audit/receipt bypasses,
and MIR-to-Rust correspondence holes are explicitly encouraged as public GitHub
issues** so we can triage quickly and red-team the verifier in the open. File
them using the [Anneal verifier defect form][defect-form].

If you prefer private reporting for a soundness finding—or if a soundness bug
also enables a sandbox escape or RCE—please report it privately via
[https://g.co/vulnz](https://g.co/vulnz).

## Upstream Compiler and Prover Bugs

Unfixed soundness or security bugs in upstream dependencies that reproduce
without Anneal should be reported privately to their respective security teams
rather than in a public Anneal issue:

- **Rust (`rustc`)**: [Rust Security Policy][rust-sec]
- **LLVM**: [LLVM Security Group][llvm-sec]
- **Lean 4**: `security@lean-fro.org` ([Lean FRO Contact][lean-sec])

## Assurance Boundaries

For Anneal's assurance boundaries, trusted computing base, and known
limitations during alpha, see [`THREAT_MODEL.md`](THREAT_MODEL.md) and
[`docs/alpha.md`](docs/alpha.md).

[oss-vrp]: https://bughunters.google.com/open-source-security
[oss-vrp-rules]: https://bughunters.google.com/about/rules/open-source/google-open-source-software-vulnerability-reward-program-rules
[defect-form]: https://github.com/google/anneal/issues/new?template=anneal_defect.yml
[rust-sec]: https://www.rust-lang.org/policies/security
[llvm-sec]: https://llvm.org/docs/Security.html
[lean-sec]: https://lean-lang.org/fro/contact/
