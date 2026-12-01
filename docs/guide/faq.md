<!-- Copyright 2026 The Fuchsia Authors

Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
<LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
This file may not be copied, modified, or distributed except according to
those terms. -->

# Anneal FAQ and Common Traps

This guide collects the non-obvious engineering boundaries, fail-closed
refusals, Lean 4 proof pitfalls, and CLI invariants that most frequently trip
up new adopters and coding agents. For machine-readable live capabilities, see
[`docs/generated/capabilities.json`](../generated/capabilities.json) and
[`trusted/cargo-anneal/assets/cli-schema.json`](../../trusted/cargo-anneal/assets/cli-schema.json).

## 1. Trust and assurance honesty

### What is the difference between `assurance_stage` and `experimental` in Receipt v3?

Receipt Schema v3 tracks two orthogonal concepts:

- **`assurance_stage`** (`stage0_alpha`, `stage1_audited`, `stage2_hardened`)
  records the overall maturity of Anneal's TCB audit. All builds on `main`
  currently emit `"stage0_alpha"`.
- **`experimental`** is a boolean derived directly from
  `!candidate_features.is_empty()` in `cargo-anneal` (verified by the receipt
  inspector schema). It is **not** hardcoded to `true` for Stage 0: a receipt
  sets `"experimental": true` when it relies on candidate-tier TCB features
  recorded in `candidate_features`.

### Does Anneal guarantee I never have to read `Proof/`?

Eliminating human review of `Proof/` is a **Stage-1 audited target**, not an
unqualified Stage-0 alpha guarantee. At Stage 0, Lean's kernel plus Anneal's
import, axiom, and statement-origin checks already reject `sorry`, custom
axioms, `native_decide`, and compiler overrides, and Linux `ExecSeal`
isolates target elaboration. Until the independent TCB audit completes, however,
treat alpha receipts as strong engineering evidence rather than an audited
security boundary, and always review `Spec.lean`, scope flags, and the receipt's
`taint` / `assumptions` fields.

### Does `ExecSeal` sandbox `rustc`, `build.rs`, and proc-macros?

**No.** On Linux, `ExecSeal` (`linux_bwrap` or `linux_landlock_seccomp`)
sandboxes Lean preflight, elaboration, and target auditing—**not** `rustc`,
Cargo `build.rs` scripts, or procedural macros, which execute as the invoking
user during MIR capture. Run `cargo anneal verify` inside an isolated container
or VM whenever verifying untrusted crates, running on macOS/non-Linux hosts, or
passing `--allow-unsandboxed-elaboration`.

### How are `vendor/lean-miri/` and `vendor/minirust/` grounded?

Anneal pins upstream [`lean-miri`](https://github.com/proofs-rs/lean-miri) and
[`MiniRust`](https://github.com/minirust/minirust) commits in
`vendor/*/UPSTREAM_PIN.json` (surfaced in `capabilities.json`).
`vendor/lean-miri/` carries a small, human-audited local patch delta documented
in [`docs/trust-model.md`](../trust-model.md); correspondence proofs link
Anneal's MIR semantics to these pinned references.

## 2. Live capabilities and fail-closed refusals

### Why did `cargo anneal init` reject my slice or raw-pointer function?

`cargo anneal init` defaults to **Profile v1** (pointer-free scalar Rust).
Pass `cargo anneal init --profile v2` inside a Cargo package to scaffold a
`SpecsV2` starter for experimental **Profile v2** (slices, raw pointers,
`Box<T>`, `Vec<T>`). Note that `--profile` cannot be combined with
`--standalone`.

### Can Profile v2 verify a function that mixes `&T` and `*const T`?

**No—it fails closed.** Experimental Profile v2 models bodies using references
*or* raw pointers separately, but does not yet implement a Stacked Borrows or
Tree Borrows aliasing model. Bodies that mix `&T`/`&mut T` with raw pointers
(such as `as_ptr` / `from_raw_parts` patterns) are refused fail-closed.

### Does default Profile v1 support returning function calls?

**Yes, narrowly.** Profile v1 admits returning direct `Call` terminators to
non-generic intra-crate functions with supported scalar/unit signatures, as
well as pinned `core::num` wrapping/unchecked arithmetic ops (`SysrootNumKind`).
Generic, indirect, external, `unsafe fn`, and `#[track_caller]` calls fail
closed in Profile v1.

### Can Anneal verify `Box<T>` or `Vec<T>` drops?

Profile v1 refuses all `Drop` terminators. Experimental Profile v2 models
`Drop` for `Vec<T>`, `Box<T>`, and `Box<[T]>` locals (and tuples, structs, or
`Option` holding them), freeing their heap allocation; arbitrary user `Drop`
implementations remain refused.

### Why are `Specs.safety` obligations ignored on safe functions?

When a captured Rust function has `isUnsafe = false`, Rust's type system
already requires it to be sound for all well-typed inputs, so Anneal checks
safety without assuming caller-supplied `Specs.safety` preconditions. Reserve
`Specs.safety` for `unsafe fn` caller preconditions—and never write `False` in
`Specs.safety`, which vacuously admits zero callers.

### Why did verification fail on a crate with a `crates.io` dependency?

Required normal and build dependencies from external crates fail closed today
because Anneal must capture and bound the full call closure. Dev-dependencies
and inactive optional dependencies are ignored.

### Which platforms get prebuilt toolchains vs. local builds?

Platform support has three distinct axes (tracked in `capabilities.json`):

1. **Published prebuilt omnibus archive (`cargo anneal setup`):**
   `x86_64-unknown-linux-gnu` only.
2. **CI sandbox-tested hosts:** `x86_64-unknown-linux-gnu` and
   `aarch64-unknown-linux-gnu`.
3. **Lean foundation-locked hosts:** Linux (`x86_64`, `aarch64`) and macOS
   (`x86_64`, `arm64`).

On `aarch64` Linux or macOS, build locally (e.g. with Nix and
`cargo anneal setup --local-archive <path>`). macOS has no Linux `ExecSeal`
sandbox and requires `--allow-unsandboxed-elaboration` (which taints the
receipt with `unsandboxed_elaboration`).

## 3. Specification and Lean 4 proof traps

### Can I use `omega`, `bv_decide`, or `by_cases` in Anneal proofs?

It depends on **which boundary** your Lean file lives in:

- **Repository Pass-1 libraries (`theory/` and `correspondence/` inside
  `google/anneal`):** Strictly forbid `omega`, `bv_decide`, and `by_cases`
  under `prelude` + the pinned `Init.*` foundation. Use bundled Pass-1
  certificate libraries instead: `Anneal.LinearArith` (Farkas certificates),
  `Anneal.BitTrieLrat` / `Anneal.BitVec` (LRAT/bitvector proofs), and
  `Anneal.ClassicalEm` (excluded middle).
- **Target user `proof/Proof.lean` modules (`cargo anneal verify`):** Have no
  TCB tactic allowlist because elaboration runs inside `ExecSeal` containment
  and finished proof terms are replayed by Lean's kernel. Target proofs still
  import `prelude` + targeted `Init.*` modules (never monolithic `import Init`)
  and benefit from the same bundled `Anneal.*` certificate libraries shipped
  with `cargo anneal`.

### Why does `import Init` fail under pinned `cargo anneal verify`?

Pinned verification rejects monolithic `import Init` fail-closed (both to keep
the foundation surface small and to avoid ~473 MiB RSS vs. ~152 MiB for
targeted imports). Start Lean modules with `prelude` plus explicit `Init.*`
imports listed in `capabilities.json` (or pass `--allow-unpinned-lean`, which
taints the receipt with `unpinned_lean`).

### What Lean arithmetic and MIR traps bite specs and proofs most often?

- **Lean `Nat` partiality:** `0 - 1 = 0` (truncating subtraction) and
  `x / 0 = 0` (totalized division). Model fixed-width Rust integers with
  `BitVec w` and explicit bounds rather than unguarded `Nat`.
- **Signed shift RHS in MIR:** Rust integer literals such as `b >> 4` often
  lower with a signed `i32` shift-amount operand in MIR; use
  `Anneal.MirWp.Scalars`'s `evalBinOp_{shl,shr}_unsigned_signed_rhs_eq`
  lemmas.
- **`init` vs. `init --standalone`:** Package-mode `cargo anneal init`
  intentionally emits `exact ?_` holes in `proof/Proof.lean` that fail until
  you prove them. Use `cargo anneal init --standalone` (or
  `cargo anneal skill --example`) for an immediately passing `zero()` example.

## 4. CLI, exit codes, and CI integration

<!-- anneal-facts: receipt_and_exit_codes:begin -->
- **Receipt schema version:** `3`
- **Assurance stages:** `stage0_alpha`, `stage1_audited`, `stage2_hardened`
  (current default: `stage0_alpha`)
- **`experimental` boolean rule:** `!candidate_features.is_empty()`
  (derived from active candidate features, not hardcoded to Stage 0)
- **Allowed foundation axioms:** `Classical.choice`, `Quot.sound`, `propext`
- **Allowed taint atoms:**
  `sorry_in_proof`, `unmodeled_unstable_features`,
  `unpinned_lean`, `unsandboxed_elaboration`
- **Allowed sandboxes:** `linux_bwrap`, `linux_landlock_seccomp`, `none`
- **Allowed failure reasons:**
  `heartbeat_limit_exceeded`, `recursion_depth_exceeded`

| Exit Code | Meaning |
| :---: | :--- |
| `0` | Verified (or command succeeded). |
| `1` | Verification failure (proof failed, unsupported construct, or audit rejection). |
| `2` | Operational, argument, or tool error. |
| `3` | --fast-check elaboration passed without kernel replay (not kernel-verified). |
<!-- anneal-facts: receipt_and_exit_codes:end -->

### When should I pass `--overwrite-artifacts`?

`cargo anneal verify --artifacts <dir>` refuses to write into an existing
directory unless you pass `--overwrite-artifacts`, which replaces only an empty
directory or one carrying Anneal's `.cargo-anneal-artifacts` marker (never a
symlink or input directory).

### How do I gate CI pull requests against verification regressions?

Save the Receipt Schema v3 JSON via `--receipt-out receipt.json` and compare
against a base receipt offline with:

```sh
cargo anneal inspect --diff base-receipt.json head-receipt.json --no-regressions
```

Anneal runs out-of-line against unmodified Rust source, so adding Anneal checks
in CI introduces **zero MSRV impact** on your crate's downstream consumers.
