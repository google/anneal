+++
# Copyright 2026 The Fuchsia Authors
#
# Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
# <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
# license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
# This file may not be copied, modified, or distributed except according to
# those terms.

title = "Frequently Asked Questions"
description = "Answers on MIR soundness, verifier comparisons, and alpha scope."
template = "faq.html"
path = "faq"
+++

## But isn't Rust's type system unsound?

Not a problem for Anneal — we do not trust `rustc`'s borrow checker or surface
type rules for soundness.

Rust has long-standing compiler soundness bugs (for example, lifetime-expansion
issues such as [`rust-lang/rust#25860`][rust-25860]) where `rustc` accepts safe
Rust code that produces a dangling reference at runtime. Because Anneal
captures `rustc`'s lowered Mid-level Intermediate Representation (MIR) and
verifies its **operational semantics** directly, a program that slips past
`rustc`'s borrow checker still has to prove that every MIR load, store, pointer
offset, and stack-slot lifetime (`StorageLive`/`StorageDead`) is free of
undefined behavior.

Try it directly below (or
<a href="{{ get_url(path='@/play/_index.md') }}#s=rust-soundness-specimen">open
it in the Playground</a>). Function-pointer capture for verbatim `#25860` is
not yet supported in Profile v2, so this example runs the exact
`StorageDead`-read MIR UB pattern alongside `zerocopy`'s out-of-bounds
`split_at_unchecked`:

{% set id = "rust-soundness-specimen" %}
{% set mode = "inline" %}
{% include "shortcodes/specimen.html" %}

## How does Anneal compare to Kani, Verus, Creusot, Aeneas, and Miri?

Each tool makes a different engineering trade-off between automation, proof
strength, input representation, and trusted computing base (TCB). They are
largely complementary — Anneal relies on Miri for differential testing and
builds on ideas from across the Rust verification community (see
<a href="{{ get_url(path='@/acknowledgments.md') }}">Acknowledgments</a>).

<div class="faq-table-wrap">
  <table class="faq-table">
    <thead>
      <tr>
        <th scope="col">Tool</th>
        <th scope="col">Input level</th>
        <th scope="col">Aliasing &amp; memory model</th>
        <th scope="col">Proof scope</th>
        <th scope="col">Checking &amp; TCB</th>
      </tr>
    </thead>
    <tbody>
      <tr>
        <th scope="row">Anneal</th>
        <td>Lowered <code>rustc</code> MIR</td>
        <td>Byte-level provenance (Profile v2); Tree Borrows in Profile v3</td>
        <td>Unbounded universal proofs (plus concrete MIR bug-finding)</td>
        <td>
          Lean 4 kernel + optional independent checkers (<code>con-ron</code>,
          <code>nanoda</code>); untrusted proofs
        </td>
      </tr>
      <tr>
        <th scope="row">Miri</th>
        <td>Lowered <code>rustc</code> MIR</td>
        <td>Full byte provenance + Stacked Borrows / Tree Borrows</td>
        <td>Concrete execution on specific test inputs (not universal)</td>
        <td>
          Interpreter inside <code>rustc</code>; de facto operational reference
          for Rust UB
        </td>
      </tr>
      <tr>
        <th scope="row">Kani</th>
        <td>Lowered <code>rustc</code> MIR</td>
        <td>CBMC byte-level memory model (pointer validity &amp; bounds)</td>
        <td>
          Bounded model checking (unwinds loops/inputs to configured bounds)
        </td>
        <td>CBMC + SAT/SMT solvers; high automation with minimal proof effort</td>
      </tr>
      <tr>
        <th scope="row">Verus</th>
        <td>Surface Rust + ghost/spec extensions</td>
        <td>
          Linear ghost permissions &amp; tracked ownership for verified
          <code>unsafe</code>
        </td>
        <td>Unbounded universal proofs</td>
        <td>Verus VIR encoder + Z3 SMT solver; high automation for systems code</td>
      </tr>
      <tr>
        <th scope="row">Creusot</th>
        <td><code>rustc</code> MIR (safe Rust &amp; prophecy logic)</td>
        <td>
          Mutable-borrow prophecies (safe Rust focus; <code>unsafe</code>
          trusted/axiomatized)
        </td>
        <td>Unbounded universal proofs</td>
        <td>Why3/Coma + SMT solvers (Alt-Ergo, Z3, CVC5)</td>
      </tr>
      <tr>
        <th scope="row">Aeneas</th>
        <td>Charon LLBC (structured MIR)</td>
        <td>
          Pure functional translation for safe Rust borrows (no raw-pointer
          aliasing)
        </td>
        <td>Unbounded universal proofs</td>
        <td>
          Interactive theorem provers (Lean 4, Rocq, F*, HOL4) with small
          kernels
        </td>
      </tr>
    </tbody>
  </table>
</div>

Anneal's specific niche is proving **unmodified `unsafe` Rust at the MIR
level** with **machine-checked proofs that sit outside the TCB**, backed by an
explicit audit receipt. To see how Anneal checks real MIR and why untrusted
proofs cannot fool independent kernels, try
<a href="{{ get_url(path='@/tour/break-the-bounds.md') }}">Tour Stop 2</a> and
<a href="{{ get_url(path='@/tour/cannot-cheat-the-kernels.md') }}">Tour
Stop 4</a>.

## Do I have to know Lean 4 to use Anneal?

Not to review or adopt Anneal — and increasingly not to write specifications
either.

Anneal separates **specifications** (which humans review) from **proofs**
(which Lean 4's kernel checks):

- **Proofs are untrusted and agent-friendly.** You never have to read or trust
  `Proof.lean` to rely on a verification result. Coding agents and proof
  tactics can write and repair `Proof.lean` while Lean's kernel rejects any
  invalid step, `sorry`, or unauthorized axiom. `cargo anneal skill` prints
  bundled user skills (`cargo-anneal`, `spec-authoring`, `proof-scaling`,
  `boundary-audit`), which are also published at
  <a href="{{ get_url(path='llms.txt') }}">/llms.txt</a>.
- **Inline Rust specifications.** Alongside out-of-line `Spec.lean` modules,
  Anneal provides an inline Rust specification surface (`#[anneal::spec(...)]`,
  `#[anneal::pure]`, and zero-dependency `#[cfg_attr(anneal, ...)]`
  attributes) that lowers Rust-syntax contracts directly into `Spec.lean`. You
  can edit an inline `#[anneal::spec(...)]` contract and check it against real
  captured MIR in
  <a href="{{ get_url(path='@/tour/live-rust-spec.md') }}">Tour Stop 8</a>.

For complex custom invariants in the current alpha, some familiarity with
reading Lean 4 specifications is still helpful — and our goal is to keep
shrinking the spec surface that humans need to read.

## What does "alpha / no soundness promise yet" mean, and how do I report a false proof?

Anneal is under rapid development and has not yet undergone an independent
soundness audit. During alpha:

- Verification receipts stamp `capture_alpha` and explicitly list the semantic
  profile assumptions in force (for example, Profile v2's no-aliasing-model
  assumption).
- Locked universal correspondence proofs against `lean-miri` cover Profile v1
  (pointer-free scalar Rust) today; extending full correspondence to Profile v2
  and Profile v3 is active work.
- You should treat alpha verification runs as a useful bug-finder and an early
  preview of Anneal's architecture, **not** as a production correctness
  guarantee.

Please help us find gaps — and route reports to the right place:

- **Soundness bugs, false proofs, MIR mismatches with Miri, or unsupported Rust
  constructs:** Open a **public GitHub issue** at
  [github.com/google/anneal/issues][issues]. Public red-teaming and false-proof
  reports are actively encouraged during alpha.
- **Security vulnerabilities in `cargo-anneal` itself** (such as a sandbox
  escape, unauthorized host file access, or code execution during
  verification): Report privately via [https://g.co/vulnz][vulnz], following
  [`SECURITY.md`][security].

## Why MIR instead of surface Rust? Why is `rustc` pinned and Linux x86-64 only?

Three separate design constraints explain these choices:

1. **Why MIR instead of surface Rust:** Surface Rust hides implicit drops,
   coercions, borrow lifetimes, integer overflow checks, and desugared control
   flow. Capturing `rustc`'s `Runtime(PostCleanup)` MIR (with
   `-Zmir-preserve-ub` and `-Zmir-opt-level=0`) lets Anneal model the exact
   operations `rustc` executes without re-implementing Rust's parser, macro
   expander, trait solver, or borrow checker.
2. **Why `rustc` is pinned:** `rustc`'s internal MIR representation is unstable
   and changes across compiler releases. Pinning a single `rustc` revision —
   downloaded and managed automatically by `cargo anneal setup` — keeps MIR
   capture deterministic and auditable across developers and CI.
3. **Why Linux x86-64 only today:** First, Anneal's current MIR semantics fix a
   64-bit little-endian target ABI (`x86_64-unknown-linux-gnu`). Second,
   `cargo-anneal` runs untrusted Lean proof elaboration inside OS-level Linux
   sandboxes (`bubblewrap` or Landlock + seccomp) so a buggy or hostile proof
   script cannot access host files or the network.

If you are on macOS or Windows, you can still explore Anneal right now in your
browser via the
<a href="{{ get_url(path='@/tour/_index.md') }}">Interactive Tour</a> and
<a href="{{ get_url(path='@/play/_index.md') }}">Playground</a>, or run the
native Linux CLI inside Docker or GitHub Codespaces (see the
[alpha guide][alpha-guide]).

## What Rust features work today vs. fail closed?

Anneal is designed to **fail closed**: if a function uses a Rust or MIR
construct that Anneal does not yet model, capture refuses it or evaluation
faults with `FaultKind.unsupported` rather than silently approximating its
behavior.

- **Profile v1 (default):** Pointer-free scalar Rust (`bool`, `char`,
  `i8`–`i128`, `u8`–`u128`, `isize`, `usize`, `()`, `!`, `Ordering`, fieldless
  enums, non-generic intra-crate calls, and wrapping/overflowing/unchecked
  integer operations), backed by locked Pass-2 correspondence proofs against
  `lean-miri` and `MiniRust`.
- **Profile v2 (experimental):** Adds byte-level memory and allocation
  provenance for slices (`&[T]`, `&mut [T]`, `&str`), raw pointers, fixed
  arrays, structs (including recursive structs via `Box`/`Vec`), payload enums,
  `Option`/`Result`/`?`, `NonZero`, `Vec`/`Box` heap contracts, `Drop` glue,
  `&dyn Trait`, and 97 closed `core`/`alloc` contracts. Because Profile v2 does
  not yet include an aliasing model, capture conservatively refuses bodies that
  mix references and raw pointers.
- **Profile v3 (in progress):** Formalizes Tree Borrows aliasing semantics in
  `Trusted.MirSemantics` to verify mixed references, raw pointers, and interior
  mutability (`UnsafeCell`).
- **Outside the Rust Abstract Machine:** FFI, inline assembly, and hardware I/O
  are outside MIR semantics; any assumptions about them must be stated
  explicitly and appear in the receipt.

For the exact, construct-by-construct breakdown, see the auto-generated
[`docs/generated/mir_coverage.md`][mir-coverage] and
[`docs/semantics/PROFILE_CARD.md`][profile-card].

## What is the relationship between Anneal and `google/zerocopy`?

[`google/zerocopy`][zerocopy] is Anneal's origin and first customer. Anneal
began inside the `zerocopy` repository to formally verify `zerocopy`'s `unsafe`
byte-casting, pointer-layout, and slice-splitting invariants — low-level code
where subtle preconditions are critical for memory safety and expensive to
re-audit by hand on every change.

Anneal now lives in its own standalone repository
([`github.com/google/anneal`][repo]) so any Rust project can use it, while
`google/zerocopy` remains our continuous first-customer testbed: Anneal's CI
verifies unmodified `zerocopy` functions (such as
`<&[u8] as SplitByteSlice>::split_at_unchecked` and
`<&[u8] as IntoByteSlice>::into_byte_slice`) directly from `zerocopy`'s source
tree. You can read a walkthrough of one of those proofs in our
<a href="{{ get_url(path='@/blog/hello-world.md') }}">Hello, Anneal launch
post</a>.

[alpha-guide]: https://github.com/google/anneal/blob/main/docs/alpha.md
[issues]: https://github.com/google/anneal/issues
[mir-coverage]: https://github.com/google/anneal/blob/main/docs/generated/mir_coverage.md
[profile-card]: https://github.com/google/anneal/blob/main/docs/semantics/PROFILE_CARD.md
[repo]: https://github.com/google/anneal
[rust-25860]: https://github.com/rust-lang/rust/issues/25860
[security]: https://github.com/google/anneal/blob/main/SECURITY.md
[vulnz]: https://g.co/vulnz
[zerocopy]: https://github.com/google/zerocopy
