# Anneal

**Anneal** is a formal verifier for Rust. As the Rust aphorism goes, if it compiles,
it works. Anneal is built to extend this aphorism beyond safe Rust (to unsafe Rust)
and beyond memory safety (to other safety or correctness properties).

Anneal requires three ingredients: your **program**, your **specification** of
intended program behavior, and your **proof** that your program conforms to your
specification. Anneal validates these artifacts against each other and produces
a human-readable **receipt** of what has been *proven* to be correct, what is
*assumed* to be correct, and what *isn't* correct.

> [!WARNING]
> **Alpha software — soundness not yet audited:** Anneal is under rapid
> development and its Trusted Computing Base (TCB) has **not** yet completed an
> independent audit. While it is not yet a trustworthy oracle for program
> correctness, it *is* a useful oracle for program bugginess. Public soundness
> bug reports and false proofs are actively encouraged on
> [GitHub Issues](https://github.com/google/anneal/issues) (please report
> `cargo-anneal` sandbox escapes or host security bugs via
> [`SECURITY.md`](SECURITY.md)).

## Quickstart

- **Supported native platform:** `x86_64` Linux with glibc `>= 2.35` (for
  example, Ubuntu 24.04) and Rust `>= 1.89.0`.
- **macOS (Apple Silicon / Intel), Windows, or zero-install:** Try Anneal in
  your browser at **[https://anneal.rs](https://anneal.rs)**, open this repo in
  GitHub Codespaces / VS Code Dev Containers
  ([`.devcontainer/devcontainer.json`][devcontainer]), or run an `x86_64` Linux
  container:
  `docker run --rm -it --platform linux/amd64 -v "$PWD:/work" -w /work rust:1.89-bookworm bash`.

<!-- FIXME(alpha-release): pin exact 0.2.0-alpha.<N> at Thursday release cut -->

```sh
# Replace <VERSION> with the latest anneal-v<VERSION> prerelease tag
# on GitHub Releases (e.g. 0.2.0-alpha.16; bare `cargo install cargo-anneal` cannot resolve prereleases).
cargo install --locked cargo-anneal@<VERSION>
cargo anneal setup                          # downloads ~842 MiB (~3.6 GiB unpacked)
cargo anneal init --standalone --proof-dir ./hello-anneal
cargo anneal verify --request ./hello-anneal/request.json
```

See the full **[Quickstart][quickstart]** for mutating a proof to see it fail
closed, inspecting Receipt v3 offline, and running inside an existing Cargo
crate.

## Why safe Rust is not enough for `unsafe` code

Rust promises that all safe Rust code is memory safe. It does this by encoding
the requirements for memory safety in the type system, ensuring that if a
program type checks, then it is memory safe.[^1] The same is not true of unsafe
Rust code.

[^1]: Barring compiler and platform bugs, which do exist.

One way to understand this distinction is that a safe Rust function must be
memory safe *no matter what value is passed in*. Consider
[`u64::strict_sub`](https://doc.rust-lang.org/std/primitive.u64.html#method.strict_sub):

```rust
impl u64 {
    /// # Panics
    ///
    /// This function will panic if `rhs > self`.
    pub fn strict_sub(self, rhs: u64) -> u64;
}
```

A safe implementation of `strict_sub` is forced to handle *all possible values*
of `self` and `rhs`, including `rhs > self`. It can choose to return an
arbitrary `u64` or, as it does in practice, panic — but it cannot exhibit a
memory safety bug, because `rustc` will reject any safe implementation that
could.

By contrast, consider the stable unsafe method
[`u64::unchecked_sub`](https://doc.rust-lang.org/std/primitive.u64.html#method.unchecked_sub),
wrapped in our runnable flagship example
([`examples/01-flagship/`][flagship-example]):

```rust
/// Subtracts `rhs` from `lhs` without checking for underflow.
///
/// # Safety
///
/// The caller must ensure `rhs <= lhs`.
pub unsafe fn unchecked_sub_u64(lhs: u64, rhs: u64) -> u64 {
    // SAFETY: Caller guarantees `rhs <= lhs`.
    unsafe { lhs.unchecked_sub(rhs) }
}
```

The Rust type system has no way to express "a pair of `u64`s such that
`rhs <= lhs`". The type signature of `unchecked_sub_u64` is therefore *too
permissive*: calling `unsafe { unchecked_sub_u64(0, 1) }` compiles cleanly and
triggers undefined behavior at runtime. In this view, unsafe Rust differs from
safe Rust in that **some type-safe values are still illegal**, while in safe
Rust **all type-safe values are legal** (where "illegal" means "will trigger
undefined behavior").

Anneal makes that `# Safety` contract machine-checked. In
[`examples/01-flagship/proof/Spec.lean`][flagship-spec], the caller safety
precondition and functional postcondition are stated directly over the captured
MIR:

```lean
def uncheckedSubSafety (args : List Val) : Prop :=
  match args with
  | [.scalar lhs, .scalar rhs] => rhs.bits.toNat ≤ lhs.bits.toNat
  | _ => False
```

And [`examples/01-flagship/proof/Proof.lean`][flagship-proof] proves that for
every valid pair `(lhs, rhs)` satisfying `rhs ≤ lhs`, `unchecked_sub_u64`
terminates without UB and returns `lhs - rhs`. Verify it from a checkout of
this repository:

```sh
cargo anneal verify \
  --manifest-path examples/01-flagship/Cargo.toml \
  --proof-dir examples/01-flagship/proof
```

Mutate `examples/01-flagship/src/lib.rs` (for example, swap `lhs` and `rhs`),
and `cargo anneal verify` rejects the crate immediately with exit code `1`.

Anneal's goal is to extend Rust's compile-time promise to `unsafe` code — and
beyond memory safety to developer-defined contracts — by making those contracts
machine-checked just like types already are.

| | Rust | Anneal |
| :--- | :--- | :--- |
| **Command** | `cargo check` | `cargo anneal verify` |
| **Contract surface** | Rust types | Rust types + formal specifications[^2] |
| **Guarantee** | Safe code is memory safe | Verified code is UB-free and obeys its stated specifications[^3] |
| **Boundary** | `unsafe` code is unchecked | Code outside the Rust Abstract Machine (FFI, inline asm) is unchecked and must be axiomatized |
| **Human review surface** | All `unsafe` blocks and their safety invariants | Specifications + TCB audit log |

[^2]: In the current alpha, specifications live out-of-line in Lean modules
  (with an untrusted Rust-syntax lowering tool in `tools/anneal-spec/`);
  first-class inline Rust specification syntax is roadmap work.
[^3]: Anneal's conditional promise: *if* the code in the TCB audit log is
  correct, its assumptions are valid, *and* Anneal emits no errors in an
  uncompromised environment, *then* the verified code is UB-free and satisfies
  its stated specifications. See [Principles][principles] and the
  [threat model][threat-model].

## Real-world Rust: verifying unmodified `google/zerocopy`

Beyond standalone examples, blocking CI on `main` verifies unmodified
production `unsafe` Rust from [`google/zerocopy`][zerocopy-pinned]
(`src/byte_slice.rs`, pinned in
[`ci/pins/zerocopy-dogfood.json`][zerocopy-pin]):

```rust
impl SplitByteSlice for &[u8] {
    unsafe fn split_at_unchecked(self, mid: usize) -> (Self, Self) {
        // SAFETY: By contract on caller, `mid` is not greater than
        // `self.len()`.
        #[allow(clippy::multiple_unsafe_ops_per_block)]
        unsafe {
            (<[u8]>::get_unchecked(self, ..mid), <[u8]>::get_unchecked(self, mid..))
        }
    }
}
```

In [`tests/cargo-anneal/tests/fixtures/profile_v2_zerocopy/Spec.lean`][zerocopy-spec],
Anneal encodes the exact `# Safety` precondition (`mid ≤ self.len()`) and
postcondition (returning two contiguous subslices whose lengths sum to
`self.len()`, with caller memory untouched):

```lean
def splitAtSafety (q : Query) : Prop :=
  match q.args with
  | [.slicePtr _ len, .scalar mid] => mid.bits.toNat ≤ len.toNat
  | _ => False
```

[`tests/cargo-anneal/tests/profile_v2_e2e/zerocopy.rs`][zerocopy-test]
verifies this unmodified `zerocopy` implementation end-to-end under
experimental Profile v2 (`UnitTheoremV2`, axioms `[propext]`, zero taint) — and
simultaneously tests that weakening `mid.bits.toNat ≤ len.toNat` to `True`
fails closed during audit.

## How Anneal earns your trust

Anneal is a large codebase which aspires to be used in security-critical domains.
***So why should you trust Anneal?***

Our answer is this: Anneal's architecture, development infrastructure, and team
practices follow three core principles:

1. **Keep the TCB simple, small, and auditable**: Anneal separates *finding* a
   proof from *checking* it. Every verification obligation is stated in
   [Lean 4][Lean 4], a proof assistant whose small typechecking kernel checks
   proof terms from first principles. Untrusted tactics, proof libraries, and
   proof scripts do the heavy lifting, while Anneal enforces strict isolation
   so a buggy or adversarial proof can make verification fail, but cannot
   smuggle a false theorem past the kernel. That confines soundness-critical
   code to a small Trusted Computing Base (TCB) under
   [`trusted/`][trusted-dir] with four components:
   - **Compiler-to-MIR capture**: translates `rustc`'s Mid-level Intermediate
     Representation (MIR) faithfully and records the exact compilation flags,
     target layout, and scope.
   - **Boundary and specification auditing**: ensures untrusted Lean code cannot
     exploit macros, elaborators, namespaces, or compiler overrides to bypass
     the kernel.
   - **Orchestration and receipt integrity**: binds source inputs, compiler
     configuration, specifications, and verification results into an auditable
     receipt so human review can stay bounded to stated specifications and the
     TCB audit log (automated complete review-surface reporting is still in
     progress).
   - **Mechanized Rust MIR semantics**: defines a semantics for MIR syntax that
     has been mechanically lowered to Lean data types.

2. **Ground semantics in existing semantic authorities**: Rather than judging
   our Rust MIR model solely by tests or definitions we wrote ourselves, we
   anchor it against established compilers, interpreters, and formal
   specifications:
   - **Formal refinement proofs against reference semantics (`lean-miri` and
     `MiniRust`)**: in blocking CI on `main`, Anneal proves kernel-checked
     refinement and fault-equivalence theorems showing that its MIR semantics
     soundly abstract a pinned `lean-miri` reference model, complemented by
     correspondence proofs anchored to a pinned `MiniRust` specification.[^4]
   - **Differential testing and fuzzing against real `rustc` and Miri**: we
     execute real and generated Rust programs through `rustc`, Miri, and
     Anneal's MIR semantics to surface semantic divergences that no internal
     proof can catch.[^5]

3. **Continuously check meaningfulness**: No model or boundary check is
   perfect, so we deploy continuous testing and structural defenses to surface
   bugs quickly and rule out whole classes of mistakes by construction:
   - **Mutation testing and adversarial red-teaming**: a continuous agent-driven
     red teaming harness deliberately mutates `trusted/` guards, semantic rules,
     and real user code, and runs red-team campaigns against the capture, sandbox,
     and audit boundaries to verify that broken code and hostile inputs fail
     closed rather than silently passing.
   - **Structural containment and non-oracle invariants**: we enforce dependency
     boundaries that align with our model of the TCB, isolate Lean elaboration
     inside OS sandboxes, enforce default-deny syntactic pre-flight checks
     before Lean elaboration, check proofs across independent kernels, and run
     structural lints to eliminate classes of bugs by construction.[^6]

[^4]: On `main` today, universal `lean-miri` refinement and fault-equivalence
  proofs cover the default pointer-free scalar profile (Profile v1). The
  experimental Profile v2 semantics (adding borrowed slices, arrays, and raw
  pointers without a pointer aliasing model) are not yet universally bridged;
  extending correspondence to Profile v2—starting with concrete canary proofs
  and progressing toward per-primitive lemmas—is active work.
[^5]: Today's differential harnesses (`tests/differential` and
  `tests/itree_diff`) compare scalar return values, observable call and branch
  traces, panics and aborts, divergence, and coarse UB/fault verdicts across
  `rustc` (`-O0` and `-O2`), Miri (with Tree Borrows), and Anneal's MIR
  semantics. Ongoing hardening extends these comparators to verify full
  provenance-aware caller memory images and exact fault classifications.
[^6]: In blocking CI on `main` today, `anneal-audit` enforces the Cargo
  workspace zone boundary (`trusted/` cannot depend on `tests/` or `tools/`),
  runs default-deny syntactic pre-flight checks, compiles and replays proofs
  through Lean's standalone kernel, and enforces repository hygiene and pin
  lints, while `cargo-anneal` sandboxes target Lean elaboration on Linux
  (`bwrap` or Landlock+seccomp). The bundled Lean `v4.35.0` toolchain runs
  out-of-process Universal NDJSON Comparator proof replay via `con-ron` by
  default (substituting `nanoda_bin` under `--allow-sorry-in-proof`, and
  cross-checking `con-ron`, `nanoda_bin`, `con-leche`, and `lean4lean` under
  `--paranoid-quorum`). Additional structural lints—such as exhaustive
  wildcard-match enforcement across `trusted/` and split spec/model cone
  hashing—are in progress.

For the full explanation of our assurance model—what does not need to be
trusted, where trust lives, and how we ground and test our trusted
components—read **[How Anneal Earns Your Trust][how-anneal-earns-trust]**.

## Trying the alpha and documentation map

Start with the **[Quickstart][quickstart]** for installation, local toolchain
setup, and running your first proof, or explore the
**[CLI Reference][cli-reference]** and **[Supported Rust][supported-rust]**
guides. Anneal's verification core also supports
[out-of-tree specification and proof modules][extensibility-quickstart] so
downstream projects can add custom models and witness checkers without
expanding the trusted computing base.

### Agent skills

Run `cargo anneal skill` to print the bundled `cargo-anneal` `SKILL.md`
without setting up the Anneal toolchain, or `cargo anneal skill list` to list
all bundled skills (including `spec-authoring`, `proof-scaling`, and
`boundary-audit`). Alternatively, with GitHub CLI's experimental
[`gh skill`][gh-skill] preview feature, install the skill into a project
repository by setting `ANNEAL_REV` to an explicit release tag or source commit:

```sh
gh skill install google/anneal \
  trusted/cargo-anneal/skills/cargo-anneal/SKILL.md \
  --agent codex --scope project --pin "${ANNEAL_REV:?set the source revision}"
```

See the [Anneal skills index][skills-index] for the companion
[spec-authoring][spec-authoring-skill], [proof-scaling][proof-scaling-skill],
and [boundary-audit][boundary-audit-skill] skills.

### What to read next

| Document | What it covers |
| :--- | :--- |
| **[Quickstart][quickstart]** | Pinned `cargo install`, `cargo anneal setup`, `init --standalone`, mutating a proof, `inspect`, and macOS/Windows container options. |
| **[CLI Reference][cli-reference]** | Subcommands, flags, exit codes, Cargo config checks, taint flags, batch runs, and offline Receipt v3 `inspect`. |
| **[Supported Rust][supported-rust]** | Exact Profile v1 and experimental Profile v2 construct tables, plus links to the auto-generated MIR coverage matrix and semantics profile card. |
| **[Examples][examples]** | Runnable examples verified against `cargo anneal verify`, starting with [`examples/01-flagship/`][flagship-example]. |
| **[How Anneal Earns Your Trust][how-anneal-earns-trust]** | Complete account of our assurance model, the four `trusted/` components, and external grounding vs. internal checks. |
| **[Project Principles][principles]** | Anneal's mission, conditional correctness promise, and design priorities. |
| **[Threat Model][threat-model]** | Adversarial assumptions, bounded two-surface human review, and explicit assumptions vs. total defenses. |
| **[Out-of-Tree Extensibility][extensibility-quickstart]** | Adding project-specific specification models, witness checkers, and rewrite rules outside `trusted/`. |
| **[Contributor & Architecture Docs][developing-anneal]** | Building from source, repository layout, CI checks, [releasing][releasing], and deep architecture references. |

[alpha-guide]: https://github.com/google/anneal/blob/main/docs/alpha.md
[boundary-audit-skill]: https://github.com/google/anneal/blob/main/skills/boundary-audit/SKILL.md
[cli-reference]: https://github.com/google/anneal/blob/main/docs/cli-reference.md
[devcontainer]: https://github.com/google/anneal/blob/main/.devcontainer/devcontainer.json
[developing-anneal]: https://github.com/google/anneal/blob/main/docs/README.md
[examples]: https://github.com/google/anneal/tree/main/examples
[extensibility-quickstart]: https://github.com/google/anneal/blob/main/docs/extensibility-quickstart.md
[flagship-example]: https://github.com/google/anneal/tree/main/examples/01-flagship
[flagship-proof]: https://github.com/google/anneal/blob/main/examples/01-flagship/proof/Proof.lean
[flagship-spec]: https://github.com/google/anneal/blob/main/examples/01-flagship/proof/Spec.lean
[gh-skill]: https://cli.github.com/manual/gh_skill_install
[how-anneal-earns-trust]: https://github.com/google/anneal/blob/main/docs/how-anneal-earns-trust.md
[principles]: https://github.com/google/anneal/blob/main/PRINCIPLES.md
[proof-scaling-skill]: https://github.com/google/anneal/blob/main/skills/proof-scaling/SKILL.md
[quickstart]: https://github.com/google/anneal/blob/main/docs/quickstart.md
[releasing]: https://github.com/google/anneal/blob/main/docs/contributing/releasing.md
[skills-index]: https://github.com/google/anneal/blob/main/skills/README.md
[spec-authoring-skill]: https://github.com/google/anneal/blob/main/skills/spec-authoring/SKILL.md
[supported-rust]: https://github.com/google/anneal/blob/main/docs/supported-rust.md
[threat-model]: https://github.com/google/anneal/blob/main/THREAT_MODEL.md
[trusted-dir]: https://github.com/google/anneal/tree/main/trusted
[zerocopy-pin]: https://github.com/google/anneal/blob/main/ci/pins/zerocopy-dogfood.json
[zerocopy-pinned]: https://github.com/google/zerocopy/tree/491825bcdbd10e1357c10658819c148da26a9cdd/src/byte_slice.rs
[zerocopy-spec]: https://github.com/google/anneal/blob/main/tests/cargo-anneal/tests/fixtures/profile_v2_zerocopy/Spec.lean
[zerocopy-test]: https://github.com/google/anneal/blob/main/tests/cargo-anneal/tests/profile_v2_e2e/zerocopy.rs

## Acknowledgments

Anneal builds on decades of research and engineering in formal verification,
programming languages, proof checking, and systems isolation, and is only
possible thanks to the work of countless researchers and software engineers.
For the full list of external papers, tools, and libraries that have shaped
Anneal, see [`ACKNOWLEDGMENTS.md`](ACKNOWLEDGMENTS.md).

## Security

If you discover a security vulnerability in Anneal, please follow the reporting
instructions in [`SECURITY.md`](SECURITY.md).

## License

Anneal is distributed under the terms of the 2-Clause BSD license
([`LICENSE-BSD`](LICENSE-BSD)), the Apache License, Version 2.0
([`LICENSE-APACHE`](LICENSE-APACHE)), or the MIT license
([`LICENSE-MIT`](LICENSE-MIT)), at your option (`BSD-2-Clause OR Apache-2.0 OR
MIT`).

All contributions to Anneal are governed by Google's Contributor License
Agreement; see [`CONTRIBUTING.md`](CONTRIBUTING.md).

Committed third-party components and static assets (including
[`vendor/lean-miri/`](vendor/lean-miri/),
[`vendor/minirust/`](vendor/minirust/), and
[`site/static/fonts/baskervville/`](site/static/fonts/baskervville/)) retain
their upstream open source licenses; see
[`THIRD_PARTY_NOTICES.md`](THIRD_PARTY_NOTICES.md).

[Lean 4]: https://lean-lang.org/papers/lean4.pdf
