+++
# Copyright 2026 The Fuchsia Authors
#
# Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
# <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
# license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
# This file may not be copied, modified, or distributed except according to
# those terms.

title = "Hello, Anneal"
date = 2026-12-10
description = "Introducing the Anneal public alpha for Rust MIR in Lean 4."

[extra]
author = "The Anneal Team"
+++

Rust gives safe code an unusually strong compile-time guarantee: if it
compiles, it is memory safe. The moment you write `unsafe`, that guarantee
stops at the braces, and keeping safety invariants intact falls back on human
code review and testing.

Today we are opening the public alpha of **Anneal**, a formal verification
framework built to extend Rust's compile-time promise to `unsafe` code — and
beyond memory safety to functional correctness.

> **Alpha status:** Anneal is alpha software in rapid development. Its
> soundness is not yet promised or independently audited. Today, Anneal is a
> useful bug-finder and an early look at our verification architecture — not a
> production correctness oracle. **Please try to break it.**

## Three artifacts and a receipt

Anneal separates *finding* a proof from *checking* it. A verification run takes
three artifacts:

1. **Your Rust program**, captured directly from `rustc`'s Mid-level
   Intermediate Representation (MIR) alongside the exact target layout and
   compiler flags.
2. **Your specification**, stating the safety preconditions an `unsafe`
   function requires and the behavior it guarantees.
3. **An untrusted proof** in [Lean 4][lean4] showing that the captured MIR
   obeys the specification.

Anneal checks the proof through Lean 4's kernel (and can replay the exported
proof term through independent checkers such as `con-ron` and `nanoda`).
Because the proof is outside the trusted computing base (TCB), a buggy or
adversarial proof — whether written by a human or an AI coding agent — can
cause verification to fail, but cannot smuggle a false theorem past the kernel.

Instead of returning a bare pass/fail exit code, `cargo anneal verify` emits a
machine-checkable **Receipt** (Receipt Schema v3) listing what was *proven*,
which axioms and semantic profile assumptions are being *assumed*, and what
*failed*. Human review stays bounded to your specifications and the explicit
trust boundary recorded in the receipt.

## Why MIR and Tree Borrows

Many Rust verifiers translate surface Rust into an idealized functional model.
Anneal starts from `rustc`'s lowered `Runtime(PostCleanup)` MIR instead.

Working at MIR brings two practical advantages for `unsafe` code:

- **No trust in the surface borrow checker.** MIR makes stack lifetimes
  (`StorageLive`/`StorageDead`), implicit drops, overflow checks, and pointer
  operations explicit. Anneal checks operational MIR semantics directly rather
  than assuming `rustc`'s surface type system is bug-free.
- **Direct grounding in Rust's semantic authorities.** We anchor our Lean 4 MIR
  semantics against pinned `lean-miri` and `MiniRust` reference models via
  kernel-checked correspondence proofs (covering the default pointer-free
  scalar profile, Profile v1, today), and run differential tests against
  `rustc` and Miri.

For `unsafe` code that mixes shared references, mutable references, and raw
pointers — such as interior mutability (`UnsafeCell`) or splitting `&mut [u8]`
via raw pointers — memory safety also depends on Rust's aliasing rules. Anneal
is formalizing **Tree Borrows** semantics in Profile v3 to verify those
patterns directly. Today's experimental Profile v2 models byte-level memory and
allocation provenance without an aliasing model yet, so capture fails closed
whenever a function mixes references and raw pointers rather than silently
assuming aliasing soundness.

## A real `zerocopy` proof point

We develop Anneal with [`google/zerocopy`][zerocopy] as our first customer,
targeting unmodified production code rather than toy fixtures.

<!-- FIXME: refresh verified zerocopy counts before Thursday launch -->
One unmodified `unsafe` function verified end-to-end in Anneal's CI today is
`<&[u8] as SplitByteSlice>::split_at_unchecked` from
`zerocopy/src/byte_slice.rs`:

```rust
// Unmodified google/zerocopy (src/byte_slice.rs)
pub unsafe fn split_at_unchecked(self, mid: usize) -> (Self, Self) {
    let len = self.len();
    // SAFETY: Caller must uphold `mid <= self.len()`.
    unsafe {
        (self.get_unchecked(..mid), self.get_unchecked(mid..len))
    }
}
```

Its Lean 4 specification (`Spec.lean`) states the exact safety precondition and
postcondition reviewed by humans — that `mid ≤ len`, and that for every valid
input slice the function returns `(self[..mid], self[mid..len])` with
unmodified caller memory and no undefined behavior:

```lean
def splitAtSafety (q : Query) : Prop :=
  match q.args with
  | [.slicePtr _ len, .scalar mid] => mid.bits.toNat ≤ len.toNat
  | _ => False

def splitAtBodyPost (p : Program) (defId : DefId) : Prop :=
  match Trusted.MirSemantics.getElem? p.bodies defId with
  | none => False
  | some body =>
    ∀ (q : Query),
      ValidEntryArgsV2 body q →
      splitAtSafety q →
      match q.args with
      | [.slicePtr ptr len, .scalar mid] =>
        let pR := match ptr.allocId with
          | none => ptr
          | some _ => { ptr with offsetBytes := UInt64.ofNat (ptr.offsetBytes.toNat + mid.bits.toNat) }
        let lenL := UInt64.ofNat mid.bits.toNat
        let lenR := UInt64.ofNat (len.toNat - mid.bits.toNat)
        ∃ out : TerminalOut,
          BehaviorV2 (entryProgForBody p defId) q out ∧
          out = TerminalOut.returned
            ⟨.tuple [.slicePtr ptr lenL, .slicePtr pR lenR], q.callerMem⟩ ∧
          lenL.toNat + lenR.toNat = len.toNat
      | _ => False
```

When `cargo anneal verify` checks `Proof.lean` against the captured MIR of
`zerocopy`, the receipt records:

- **Verdict:** `selected_unit_verified` (`UnitTheoremV2`), `0` taint flags.
- **Axioms:** `["propext"]` only (no `sorry`, no custom axioms).
- **Disclosed assumptions:** Profile v2's no-aliasing-model assumption is
  stamped directly into the receipt so reviewers cannot miss it.

Two companion negative tests in CI check that this guarantee fails closed:

1. Weakening `mid.bits.toNat ≤ len.toNat` to `True` in `Spec.lean` causes
   verification to fail closed.
2. Pointing Anneal at `<&mut [u8] as SplitByteSlice>::split_at_unchecked` —
   which mixes `&mut [u8]` with `*mut u8` — is refused at capture time until
   Profile v3's Tree Borrows model is enabled in the CLI.

You can run the exact captured MIR of `zerocopy::split_at_unchecked` in your
browser and drag `mid` past `len` to trigger concrete out-of-bounds UB in
<a href="{{ get_url(path='@/tour/break-the-bounds.md') }}">Stop 2 of the
interactive tour</a>.

## Try Anneal today

**In your browser (zero install, any OS):**

- Take the nine-stop
  <a href="{{ get_url(path='@/tour/_index.md') }}">Interactive Tour</a> to
  inspect receipts, trigger MIR UB, test independent proof kernels, and edit
  live inline `#[anneal::spec(...)]` contracts.
- Open the <a href="{{ get_url(path='@/play/_index.md') }}">Playground</a> to
  experiment with Rust code, Lean proofs, and Receipt auditing directly in your
  browser.
- Read the <a href="{{ get_url(path='@/faq.md') }}">FAQ</a> for honest answers
  on MIR soundness, how Anneal compares to Kani, Verus, Creusot, Aeneas, and
  Miri, and what Rust features work today.

**Locally on x86-64 Linux:**

<!-- FIXME: update link to docs/quickstart.md and fill pinned @<version> -->
```sh
cargo install --locked cargo-anneal@<version>
cargo anneal setup
cargo anneal init --standalone
cargo anneal verify
```

The native CLI currently requires x86-64 Linux (glibc) with a pinned toolchain
fetched by `cargo anneal setup`. On macOS or Windows, you can use the browser
<a href="{{ get_url(path='@/play/_index.md') }}">Playground</a> or run the
Linux CLI inside Docker or GitHub Codespaces (see the
[alpha guide][alpha-guide] and [README][readme]).

## Help us break it

Because Anneal is an alpha, the single most useful contribution right now is
trying to break it:

- **Found a false proof, a MIR semantics mismatch with Miri, or an unsupported
  Rust construct?** Please open a public issue on
  [github.com/google/anneal][issues].
- **Found a security vulnerability in `cargo-anneal` itself (such as a sandbox
  escape or code execution during verification)?** Please report it privately
  via [https://g.co/vulnz][vulnz] per [`SECURITY.md`][security].

You can follow future technical notes via the
<a href="{{ get_url(path='blog/atom.xml') }}">Atom feed</a> or watch
development on [GitHub][repo].

[alpha-guide]: https://github.com/google/anneal/blob/main/docs/alpha.md
[issues]: https://github.com/google/anneal/issues
[lean4]: https://lean-lang.org/papers/lean4.pdf
[readme]: https://github.com/google/anneal#readme
[repo]: https://github.com/google/anneal
[security]: https://github.com/google/anneal/blob/main/SECURITY.md
[vulnz]: https://g.co/vulnz
[zerocopy]: https://github.com/google/zerocopy
