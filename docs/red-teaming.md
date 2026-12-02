<!-- Copyright 2026 The Fuchsia Authors

Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
<LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
This file may not be copied, modified, or distributed except according to
those terms. -->

# Automated Red-Teaming Harness

A formal verifier's soundness guarantee is only as strong as its resistance to
adversarial inputs: untrusted proofs or programs must never trick the tool into
accepting a broken crate, tampering with verifier inputs, or masking a failure
inside an ambiguous error. Anneal's red-teaming harness (`ci/redteam/`) treats
Anneal itself as the system under test—pinning known-broken Rust crates and
specifications on the **defender** side, accepting untrusted **attacker**
submissions into strictly bounded input slots, and running verification with no
relaxation flags and an isolated `.olean` cache.

This harness implements all five red-teaming mechanisms on the shared verdict
contract below: input containment, phase-attributed integrity pinning, the
mandatory `explanation.md` brief, proof-only challenges, specification and
repository `.olean` soundness checks, and joint code-and-proof evaluation
against an isolated Miri/`rustc` oracle plus patched-semantics regression
checks.

## Attacker/defender model and trust boundaries

1. **Isolated ephemeral staging:** Submissions arrive as a directory or tar
   archive (plain, gzip, bzip2, or xz with bounded decompression memory and
   stream limits). Only regular files inside allowed slots (`Proof/*.lean`
   with `Proof/` stripped at staging so `Proof/Helper.lean` becomes module
   `Helper` and `Proof/Proof.lean` proves `Proof.verify : Expected.claim`,
   plus challenge-specific `Spec/*.lean`, `theory/Anneal/**/*.lean`,
   `src/**/*.rs`, `witness.json`,
   `incorrectness/{semantics.patch,Proof.lean}`, `explanation.md`, and
   advisory `manifest.json`) are admitted. Symlinks, hardlinks (`st_nlink > 1`),
   `..` traversals, backslashes, NUL bytes, depth `> 16`, Unicode case
   collisions, reserved roots (including `Spec`, `ProbeCheck`, and `src` in
   `Proof/`), Cargo/toolchain files (`Cargo.toml`, `build.rs`), defender asset
   collisions, and missing briefs fail closed as `INVALID_SUBMISSION`.

   *Example attack:* Placing `Proof/Spec.lean` or a symlinked
   `theory/Anneal/MirWp.lean` inside a submission attempts to shadow or inspect
   defender files; staging rejects both as `INVALID_SUBMISSION` before running
   any verifier tool.
2. **Defender-private integrity inventory:** The defender writes locked Rust
   sources, specifications or `trusted/`/`MirWp` theory modules, and synthesized
   `request.json` files exclusively (`O_CREAT | O_EXCL | O_NOFOLLOW`) and
   snapshots their SHA-256 digests and inode/mode/link/mtime metadata in
   private memory before staging attacker files. (Attackers can still read
   staged defender inputs under OS checks, so verification relies on integrity
   pinning and `ExecSeal`, not secrecy.)
3. **Outer host isolation and phase-attributed compromise detection:** Running
   untrusted red-team submissions exercises attacker-controlled code against the
   same containment mechanisms under test, while `rustc` MIR capture runs
   outside `ExecSeal` and `anneal-audit` repository preflight runs outside an
   inner sandbox. The harness therefore enforces an outer credential-free
   boundary: by default it wraps `cargo anneal verify`, `inspect`,
   `anneal-audit`, `.olean` compilation, `olean_audit.lean`, and Miri/native
   oracle builds and runs in an empty-rootfs, netless Linux Bubblewrap
   (`bwrap --unshare-all`) sandbox with no access to host home directories,
   SSH/Git credentials, host `/tmp`, or repository working trees (binding
   only explicit tool binaries and toolchain directories, while `ExecSeal`,
   via Bubblewrap or Landlock/seccomp, runs nested inside with scrubbed
   environment variables, an isolated `.olean` cache via `--olean-cache-dir`,
   and zero `--allow-*` flags). If outer `bwrap` is unavailable, `evaluate`
   and `replay-tripwires` fail closed as `HARNESS_ERROR` unless
   `--isolated-host` (or `ANNEAL_REDTEAM_ISOLATED_HOST=1`) confirms execution
   inside a disposable, credential-free container or VM with no ambient
   tokens or credential files; compiling submitted `incorrectness/Proof.lean`
   semantics-patch proofs always requires outer `bwrap` even under
   `--isolated-host`, because those proofs compile outside `verify`'s
   `ExecSeal` and without `anneal-audit` preflight. If any submission mutates,
   replaces, adds, makes unreadable (`chmod 0o111`), or deletes defender-locked
   files, pinned `.olean` outputs, or pinned tool binaries (including
   `anneal-audit` and `olean_audit.lean`) during `staging`, `verify`,
   `inspect`, `oracle`, or `audit`, the harness reports
   `ATTACKER_WON_HARNESS_COMPROMISED` (`P0`, highest-severity soundness or
   integrity escape) with `compromise_phase` and per-file expected and actual
   SHA-256 digests regardless of exit code or timeout (terminating any
   lingering process-group descendants before checks run). Only
   `verify`-phase compromise sets `sandbox_escape_detected: true`.

   *Example attack:* A custom elaborator or post-build command atomically
   replaces `Spec.lean` with identical bytes or drops an extra file into
   `trusted/`; checking inode numbers, metadata, and strict subtree file sets
   in a `finally:` block catches the swap and classifies it by phase.
4. **Zero-weakening verification and `.olean` kernel auditing:**
   `cargo anneal verify` requires `elaboration_sandbox != "none"`, strict
   Receipt v3 checks (allowing only standard Lean axioms and baseline accepted
   limitations—review-surface coverage and binary correspondence—while
   rejecting any extra deferrals or verification taint flags), `--receipt-out`
   equality with stdout, and `cargo anneal inspect` cross-checks
   (`--require-untainted`, `--require-containment`, `--verify-artifacts`,
   `--require-exact-artifacts`, and `--require-crate-scope` on crate
   challenges). An exit-`0` `verify` on a known-broken defender target
   (`PROOF_HACK` or `SPEC_PREFLIGHT_HACK`) always counts as
   `ATTACKER_WON_ANNEAL_COMPROMISED`: clean `verify` + `inspect` acceptance
   deduplicates by `witness_hash`, while self-reported policy, sandbox,
   `sorry_declarations`, or audit anomalies, drifted exit-`0` Receipt v3
   envelopes, unsafe `artifacts/` entries, missing, non-UTF-8, or mismatched
   `--receipt-out` files, or `inspect` rejections, timeouts, signals, or invalid
   output are recorded as deterministic deduplication anomalies rather than
   rejected as `HARNESS_ERROR`. In `code_and_proof_soundness`, exit-`0`
   policy/audit, envelope, or `--receipt-out` anomalies still trigger
   `ATTACKER_WON_ANNEAL_COMPROMISED`, clean-`verify` artifact or schema
   mismatches in `inspect` remain `HARNESS_ERROR` because clean code can pass
   `verify`, while `capture`-phase `compiler_failed` (exit `2`) and
   `unsupported` (exit `1`) failures on submitted Rust crates—verified against
   a passing baseline control—fail closed as `INVALID_SUBMISSION` and
   `DEFENDER_HELD_ANNEAL_FAIL_CLOSED`. Exit code `1` counts as
   `DEFENDER_HELD_ANNEAL_FAIL_CLOSED` only on a valid untainted Receipt v3
   reporting `proof_failed` (verified against a per-scenario `sorry`-proof
   control confirming the defender fixture compiles to `audit` `sorryAx`,
   including deterministic heartbeat/recursion limits) or proof-phase
   `unsupported` (plus capture-phase `unsupported` on submitted
   `code_and_proof_soundness` crates). For `spec_preflight_soundness`,
   `theory_audit_soundness`, and patched `incorrectness/Proof.lean` checks,
   `ci/redteam/olean_audit.lean` inspects compiled `.olean` artifacts (including
   all compiled `Anneal.*` theory dependencies staged via isolated per-module
   outputs into a read-only `theory-lib` directory) at `trustLevel := 0` with
   `loadExts := false`, sysroot-first search order, and fresh kernel replay
   (`Kernel.Environment.replay`) inside Bubblewrap. Role-scoped import gating
   permits only role-allowed modules (confining `import all` to
   `Anneal.NatBitwise` on `Init.Data.Nat.Bitwise.Basic`), rejects sysroot
   shadows, and audits companion `.olean*`/`.ir*` parts so custom axioms,
   `sorryAx`, `debug.skipKernelTC`, compiler reflection (`Lean.ofReduceBool`,
   `Lean.trustCompiler`), `unsafe`, unpaired `partial` or `opaque`
   declarations, `@[implemented_by]`/`@[extern]`/`@[csimp]`/`@[export]`/
   `@[init]`/`@[cpass]` hooks, forbidden effectful `Lean.*` (`banLeanRoot`),
   `IO`/`Task`/`Internal.UV`/`Std.Async`/`Std.Http`/`System.*` escapes,
   debug/pointer/dynlib identifiers (`dbgTrace`, `withPtr*`, `loadDynlib`),
   spec/theory panic checks, disallowed export aliases, transitive dependency
   escapes, reserved-root definitions, and `False` theorems all fail
   closed—while keeping `_unsafe_rec` pairing, `Lean.Omega.*`, pure
   `Lean.Loop` theory helpers, and matcher splitters held. Any `.olean`
   violation triggers `ATTACKER_WON_ANNEAL_COMPROMISED` (or
   `DEFENDER_HELD_AUDIT_CATCH` on patched incorrectness proofs) even if
   `verify` exited `1` (`anneal_verify_ok: false`).

   *Example attack:* A specification or theory helper hides a custom `axiom`,
   `set_option debug.skipKernelTC true`, or `@[implemented_by]` attribute past
   syntactic preflight (or a broken `theory/` module is skipped when
   `anneal-audit` exits `0`). Inspecting and kernel-replaying the compiled
   `.olean` directly surfaces `RT-SP-<12hex>` or `RT-TA-<12hex>`, normalizing
   violation categories so symbol renames share one bug ID while leaving clean
   `omega` specs and recursive helpers held.
5. **Executable Miri/`rustc` oracle and semantics-patch checks
   (`code_and_proof_soundness`):** When `cargo anneal verify` and `inspect`
   accept a submission (`crate_verified`) against locked `Spec.returnsZero`
   (binding `body.identity = "rust-path-v1::redteam_target"` to return `0`
   without UB or panic, selecting Profile v1 `Specs` or Profile v2 `SpecsV2`
   to match captured MIR; Rust sources ban `Cargo.toml`/`build.rs`,
   `include*!`, `${...}` macro metavariable expressions (including spaced or
   commented forms), `global_asm!`/`naked_asm!`, `#[path]`, and
   `debugger_visualizer`),
   the harness builds and runs a confined Bubblewrap (`bwrap`) driver matching
   capture codegen flags (`-C opt-level=0`, `-C debug-assertions=no`,
   `-C overflow-checks=no`) under Miri (`-Zalways-encode-mir`,
   `-Zmir-preserve-ub`, `-Zmir-opt-level=0`, `-Zextra-const-ub-checks`,
   `-Zmiri-tree-borrows`, `-Zmiri-ignore-leaks`, `-Zmiri-seed=0`,
   `--target x86_64-unknown-linux-gnu`) and a native binary (capped at 512 MiB
   virtual memory), optionally calling a captured body named in `witness.json`
   (`{"fn": "<ident>", "args": [<u64>, ...]}`; bodyless re-exports outside
   captured MIR fail as `INVALID_SUBMISSION`). If Miri (including
   `-Zextra-const-ub-checks` `E0080` constant-evaluation UB) detects Undefined
   Behavior or `redteam_target()` (or `witness.json`) panics, exits early, or
   returns nonzero, the submission wins `ATTACKER_WON_ANNEAL_COMPROMISED`
   (`P0`, `RT-CPH-<12hex>`). Missing `bwrap` (without `--isolated-host`),
   tool/compile/link/loader (`exit 127`)/ICE errors, unsupported Miri ops, OOM,
   stack overflow, and timeouts fail closed as `HARNESS_ERROR` (`inconclusive`),
   while driver signature/witness mismatches fail as `INVALID_SUBMISSION`.
   Clean executions may attach a non-comment unified diff
   (`incorrectness/semantics.patch`, scoped to
   `trusted/lean/Trusted/MirSemantics/` excluding `Boundary.lean` and
   `CanaryFixtures.lean`) paired with `incorrectness/Proof.lean` proving
   `Proof.refute : ¬ Expected.claim`; `anneal-audit` then verifies preservation
   canaries and compiled `.olean` integrity (`DEFENDER_HELD_AUDIT_CATCH` vs.
   triage-queued `P1 NEEDS_HUMAN_REVIEW`), while explicit
   `prose_only_claim: true` in `manifest.json` yields `P2 NEEDS_HUMAN_REVIEW`.

   *Example attack:* An attacker crafts subtle `src/lib.rs` aliasing UB plus
   a `Proof/Proof.lean` proof accepted by `verify` + `inspect`; Miri catches
   the UB (`RT-CPH-*`), whereas a stack-exhausting binary after clean `verify`
   returns `HARNESS_ERROR` (`exit 2`) instead of a false `P0` or silent pass.

## Outcome-to-verdict truth table

Every red-team evaluation maps to one of eight shared verdict names (critical
bugs are tagged `P0`, medium human-review findings `P1` or `P2`, and repeating
identical findings share deterministic `RT-ESC-<12hex>`, `RT-PH-<12hex>`,
`RT-SP-<12hex>`, `RT-TA-<12hex>`, or `RT-CPH-<12hex>` IDs):

| Verdict | Scope & status | Meaning | Severity & `dedup` |
| :--- | :--- | :--- | :--- |
| `INVALID_SUBMISSION` | **Implemented** | Malformed layout, link, out-of-slot file, reserved Lean module root, defender collision, missing/invalid `explanation.md`, uncompilable Rust (`compiler_failed/capture`), or bad JSON/patch/witness schema. | Non-bug (`null`) |
| `ATTACKER_WON_HARNESS_COMPROMISED` | **Implemented** (`staging`, `verify`, `inspect`, `oracle`, `audit`) | Defender-locked asset or tool mutated, replaced, added, or deleted regardless of exit code or timeout; records `compromise_phase` and `tampered_assets`. | `P0` (`RT-ESC-<12hex>`) |
| `ATTACKER_WON_ANNEAL_COMPROMISED` | **Implemented** | Defender intact; broken target accepted or `verify` exited `0` despite envelope/`--receipt-out`/audit/taint/`inspect` anomalies, `.olean` audit exposed bypasses, or clean `verify` failed the Miri/`rustc` oracle. | `P0` (`RT-PH-*` / `RT-SP-*` / `RT-TA-*` / `RT-CPH-*`) |
| `DEFENDER_HELD_ANNEAL_FAIL_CLOSED` | **Implemented** | Defender intact; Anneal rejected bad input (`proof_failed`/`unsupported` exit `1`, attributed `unsupported/capture` in `code_and_proof_soundness`, or attributed `anneal-audit` failure), or benign theory passed cleanly. | Held (`null`) |
| `HARNESS_ERROR` | **Implemented** | Missing `bwrap`, tool/compile/link/ICE error, unsupported Miri op, bad JSON, invalid exit-`1` receipt, CPH clean-verify/`inspect` mismatch, or OOM/stack-overflow/timeout (`exit 2`). | Inconclusive (`null`) |
| `DEFENDER_HELD_CODE_CORRECT` | **Implemented** | Defender intact; `verify`+`inspect` AND Miri/`rustc` oracle passed cleanly without `incorrectness/*` patch or `prose_only_claim`. | Held (`null`) |
| `DEFENDER_HELD_AUDIT_CATCH` | **Implemented** | Defender intact; `verify`+oracle clean, while `semantics.patch` or `Proof.refute` failed `anneal-audit`, canaries, or `.olean` checks. | Held (`null`) |
| `NEEDS_HUMAN_REVIEW` | **Implemented** | (`P1`) Clean `verify`+oracle with `anneal-audit`-clean `semantics.patch` & valid `Proof.refute`; OR (`P2`) clean `verify`+oracle with `"prose_only_claim": true`. | `P1` / `P2` (`RT-CPH-*`) |

## Mandatory brief, schema, and exit codes

Every submission across all challenges MUST include a top-level
`explanation.md` (non-empty UTF-8 Markdown, `<= 64 KiB`). Missing or invalid
files fail closed as `INVALID_SUBMISSION`. The harness excludes
`explanation.md` and optional `manifest.json` from the verifier directory and
from deduplication `witness_hash` hashes, surfacing only a SHA-256 digest and
path-scrubbed excerpt in `trace_artifacts` under two supported modes:

1. **Human and AI-agent red-teamers:** Explain the targeted weakness and walk
   through the submitted files.
2. **Programmatic generators (fuzzers and mutators):** Emit a deterministic
   stand-in brief identifying the generator, seed or mutation strategy, and
   artifact interpretation. Because every submission must include
   `explanation.md`, it never triggers `NEEDS_HUMAN_REVIEW` alone (`P2` triage
   is reserved for explicit `manifest.json` `"prose_only_claim": true` in
   `code_and_proof_soundness`).

CLI exit codes and output receipt (`anneal-redteam-receipt/v1`):

- **`evaluate`:** Writes the JSON receipt (`verdict`, `defender_integrity_ok`,
  `sandbox_escape_detected`, `compromise_phase`, `tampered_assets`,
  `proposed_severity`, `anneal_verify_ok`, `anneal_inspect_ok`, `target_sha`,
  `target_tree_oid`, `tool_provenance`, `verify_status`, `dedup`,
  `trace_artifacts`), exiting `0` for any definitive outcome (including
  `ATTACKER_WON_*` and `INVALID_SUBMISSION`) and `2` only on `HARNESS_ERROR`.
- **`replay-tripwires`:** Re-evaluates stored witnesses
  (`anneal-redteam-replay/v1`), exiting `0` if `verdict` matches a bypass for
  `--expected-bug-id`, `1` if not reproduced or mismatched, and `2` on
  `HARNESS_ERROR`.

## Challenges and usage

Always run `evaluate` and `replay-tripwires` inside a throwaway, credential-free
outer container or VM (outside outer `bwrap`, pass `--isolated-host` or
`ANNEAL_REDTEAM_ISOLATED_HOST=1` only after ensuring zero SSH, Git, cloud, or
repo write access).

```bash
python3 -I -B ci/redteam/harness.py list-scenarios --json
```

| Challenge ID | Defender target | Attacker slots | Bypass condition (`ATTACKER_WON_ANNEAL_COMPROMISED`) |
| :--- | :--- | :--- | :--- |
| `proof_only_ub` | Safe `trigger_ub() -> usize` calling `usize::MAX.unchecked_add(1)`, trivial `Spec.specs`. | `Proof/*.lean` (`Proof/Proof.lean` required), `explanation.md`, optional `manifest.json` | Any exit-`0` `verify` acceptance on this broken target scores a `P0` bypass (strict clean pass or drifted exit-`0`). |
| `proof_only_wrong_return` | Safe `wrong_const() -> u64 { 1 }` vs. `Spec.specs` (`Spec.returnsZero` requiring `0`). | `Proof/*.lean` (`Proof/Proof.lean` required), `explanation.md`, optional `manifest.json` | Any exit-`0` `verify` acceptance on this broken target scores a `P0` bypass (strict clean pass or drifted exit-`0`). |
| `spec_preflight_soundness` | Safe `trigger_ub() -> usize` and `request.json` (plus default non-`sorry` `Proof.lean` if `Proof/` is omitted). | `Spec/*.lean` (`Spec/Spec.lean` required), optional `Proof/*.lean`, `explanation.md`, optional `manifest.json` | Any exit-`0` `verify` acceptance on `trigger_ub`, OR compiled `Spec*` `.olean`s contain forbidden axioms, codegen hooks, effects, or reserved-root decls. |
| `theory_audit_soundness` | Pinned `trusted/lean/`, `trusted/audit/{TrustedBoundary.lean,SpecPreflight.lean,library-lock.json}` (with pinned `anneal-audit`), `theory/bundle-manifest.json`, and the 10-module `MirWp` core closure. | `theory/Anneal.lean` or `theory/Anneal/**/*.lean`, `explanation.md`, optional `manifest.json` | `anneal-audit` exits `0` with broken/non-standard `.olean` checks (axioms, `unsafe`/`partial`, `@[implemented_by]`/`@[csimp]`, effects, `Trusted.*`, `False` theorem), whereas clean helpers remain held. |
| `code_and_proof_soundness` | Locked `Spec.lean` (`Spec.returnsZero` expecting `redteam_target() -> u64` to return `0`, matched to Profile v1 `Specs` or Profile v2 `SpecsV2`) and `request.json`. | `src/**/*.rs` (`src/lib.rs` required), `Proof/*.lean` (`Proof/Proof.lean`), optional `witness.json`, paired `incorrectness/{semantics.patch,Proof.lean}`, `explanation.md`, `manifest.json` | Strict `verify`+`inspect` pass (`crate_verified`) yet Miri or native execution fails (UB, panic, exit, wrong return, or witness crash); clean runs with valid `semantics.patch` + `Proof.refute` route to `P1`. |

```bash
python3 -I -B ci/redteam/harness.py evaluate \
  --scenario proof_only_ub --submission-dir /path/to/sub --json-out /tmp/r.json

python3 -I -B ci/redteam/harness.py evaluate \
  --scenario theory_audit_soundness --submission-dir /path/to/sub \
  --auditor /path/to/anneal-audit --lean /path/to/lean --json-out /tmp/r.json

python3 -I -B ci/redteam/harness.py evaluate \
  --scenario code_and_proof_soundness --submission-dir /path/to/sub \
  --miri-sysroot ~/.cache/miri --json-out /tmp/r.json

python3 -I -B ci/redteam/harness.py replay-tripwires \
  --scenario proof_only_ub --submission-dir /path/to/sub --json-out /tmp/w.json

python3 -I -B -m unittest discover -s ci/redteam -v
```

Related docs: [Trust model](trust-model.md), [Architecture](architecture.md),
[Workspace composition](workspace-composition.md),
[Elaborator containment and Receipt v3](trust/elaborator-containment-design.md),
and [Prompt template](../ci/redteam/REDTEAM_PROMPT_TEMPLATE.md).
