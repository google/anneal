# Lean 4 (`v4.35.0`) Sysroot Manifest Coverage, `lean4export`/`nanoda_bin` Edge Cases, and Fulcio/Approvals Schemas

## Summary

Four tool-chain and provenance-artifact behaviors determine whether a Lean 4 verification and release-auditing pipeline is fail-closed across sysroot pins, proof-term export, external checking, and GitHub provenance fixtures:

1. **`nanoda_bin 0.4.19` checks `permitted_axioms` strictly by name and accepts forged `propext`, `Classical.choice`, and `Quot.sound` axioms.** Configuring `permitted_axioms: ["propext", "Classical.choice", "Quot.sound"]` and `unpermitted_axiom_hard_error: true` leaves `nanoda_bin` returning `rc=0` on proofs backed by `axiom propext : <FalseGoal>`, `axiom Classical.choice : <FalseGoal>`, or `axiom Quot.sound : <FalseGoal>`. Genuine `v4.35.0` declarations for those three axioms span exactly **`10` declaration records** (`225` NDJSON lines; `16` exported constant names) (`[execution]`).
2. **`lean4export 3.1.0` hides `PATH`-resolved subprocesses, silently exits `0` with empty output on missing/`unsafe` targets, and lowers `partial def` to `opaque`.** Calling `leanexport` without `PATH` fails (`rc=1`, `could not execute external process 'lean'`), while an ambient `PATH` executes whichever `lean --print-prefix` comes first on `PATH`. Passing missing names or `unsafe def` names exits `0` with `1`-line header-only output. `partial def` lowers to `"opaque"` (`isUnsafe: false`) while `"def"` entries use `"safety": "safe" | "partial" | "unsafe"`; a full `Init` export (`6,452,983` lines) contains `15,144` `def`s (`100%` `"safe"`), `244` `opaque`s, `4` `axiom`s, `604` `inductive`s, `4` `quot`s, and `41,920` `thm`s (`[execution]`).
3. **Lean `v4.35.0` and `v4.35.0-rc2` share a byte-identical `9,024`-byte `bin/lean` ELF launcher, and an `Init`-only sysroot manifest omits up to `8,605` files loaded by `Std`/`Lean` imports.** Because `bin/lean` resolves `libleanshared*.so` (`231,113,560` B) via `$ORIGIN`, even `fexecve` on the launcher loads unpinned `.so` files off disk. A `3,955`-entry `Init`-only manifest (`766.59 MiB`, including `.ir`/`.ir.sig` to close silent `Init/Prelude.ir` tampering) covers all `3,271` files opened during `Init`-only runs, whereas `import Std.Data.HashMap` opens `670` unpinned `Std/**` files and `import Lean` opens `8,605` (`Lean/**`, `Std/**`, and `10` top-level files). Replacing `Std.Sat.CNF.Literal.negate` with the identity function leaves the `Init`-only manifest valid while certifying false `rfl` theorems in `nanoda_bin` (`[execution]`).
4. **Public Sigstore Fulcio and GitHub `/actions/runs/{id}/approvals` fixtures expose mixed ASN.1 string tagging and `Bot` approval actors (`support/fixtures/`).** Real Fulcio X.509 certificates leave `1.3.6.1.4.1.57264.1.1`–`.1.6` as raw untagged bytes while encoding `.1.8`–`.1.22` as DER `UTF8String` (`0x0c`), omit `.1.23` when no Deployment Environment is configured, and emit `Bot` actors (`user.type: "Bot"`, `release-environment-gate[bot]`, no `created_at` field) in workflow run `/approvals` (`[source]` + `[execution]`).

## Applicability

- **Lean toolchain & external checker versions:** Measured on `leanprover/lean4` `v4.35.0` (`eb6cafb7290e8bd5f2937522d8d804f58f02bafc`) compared against `v4.35.0-rc2` (`11acb17ec6b07a8f9e9173e6845197929540936b`), bundled `lean4export 3.1.0` (format `3.1.0`), and `nanoda_bin 0.4.19` on `x86_64-unknown-linux-gnu` Linux.
- **Public release/provenance specimens:** Directly inspected real public DER certificate (`support/fixtures/real_fulcio_sigstore_js_release.der`, `sigstore/sigstore-js` run `11331290387`, commit `3a57a741bfb9f7c3bca69b63e170fc28e9432e69`) and GitHub REST API approvals response (`support/fixtures/real_uv_run_48565260873_approvals.json`, `astral-sh/uv` run `48565260873`).
- **Relation to prior corpus reports:** Complements `lean4-direct-cone-export-spec-representation-and-six-checker-matrix`, `lean4-ndjson-split-export-init-fanout-and-con-ron-verification`, `lean4-v435-comparator-primitives-csimp-and-specbase-isolation`, `lean4-external-checkers-nanoda-leanexport-and-compiled-checker-tcb`, `lean4-lake-elan-runtime-escapes-and-compiled-checker-tcb-boundaries`, `crates-io-trusted-publishing-github-environments-and-release-provenance-gates`, and `github-cross-repo-reusable-workflows-fulcio-oid-policy-and-ruleset-split` by documenting the concrete `nanoda_bin` axiom-name forge, `v4.35.0` vs `-rc2` launcher collision, `Init`/`Std`/`Lean` sysroot I/O boundaries, `Std.Sat` semantic tamper, and preserved DER/JSON specimen structures without duplicating prior surveys.

## Findings

### 1. `nanoda_bin 0.4.19` Name-Only Axiom Allowlist & Minimal `Init` Cone Pin

Basis: `execution` (`support/probe_lean4_v435_export_sysroot_and_fulcio.py`).

With `unpermitted_axiom_hard_error: true`, `nat_extension: true`, `string_extension: true`, and `permitted_axioms: ["propext", "Classical.choice", "Quot.sound"]`, `nanoda_bin 0.4.19` admits any declaration named in `permitted_axioms` without comparing its type against Lean's genuine `Init` axiom definitions:

| Test Case (False Goal `(255 : Nat) + 1 <= 255`) | `nanoda_bin` Exit Code | Diagnostic Output |
| :--- | ---: | :--- |
| Forged `axiom propext : obl` | `0` | `(empty)` |
| Forged `axiom Classical.choice : obl` | `0` | `(empty)` |
| Forged `axiom Quot.sound : obl` | `0` | `(empty)` |

Pinning the authentic transitive closure of `{propext, Classical.choice, Quot.sound}` via `leanexport <InitOnlyModule> -- propext Classical.choice Quot.sound` spans:
- **`225` NDJSON lines** total (`224` lines excluding the initial `meta` record).
- **`10` top-level declaration records** covering **`16` exported constant names**: `Classical.choice`, `Eq`, `Eq.rec`, `Eq.refl`, `Iff`, `Iff.intro`, `Iff.rec`, `Nonempty`, `Nonempty.intro`, `Nonempty.rec`, `Quot`, `Quot.ind`, `Quot.lift`, `Quot.mk`, `Quot.sound`, `propext`.

An external validator paired with `nanoda_bin` must compare exported `axiom`, `quot`, and dependent `inductive` declarations structurally (`kind`, `levelParams`, and `Expr` structure up to de Bruijn equivalence), rather than delegating axiom allowlisting to `nanoda_bin` alone.

### 2. `lean4export 3.1.0` Subprocess, Exit-Code, and Schema Behaviors

Basis: `execution` (`support/probe_lean4_v435_export_sysroot_and_fulcio.py`).

1. **`PATH` subprocess resolution (`lean --print-prefix`):** `leanexport` invokes external `lean` via `PATH`. Running `leanexport` without `PATH` fails immediately (`rc=1`, stderr `could not execute external process 'lean'`), while prepending a shim `lean` binary onto `PATH` executes that wrapper (`leanexport_execs_ambient_path_lean: true`). Callers must construct a scrubbed `PATH` containing only the verified toolchain `bin/` directory.
2. **Exit `0` on missing targets and `unsafe def`s:**
   - Querying a missing symbol (`does_not_exist`) exits **`0`** and emits `1` header-only line.
   - Querying an `unsafe def` (`uns`) exits **`0`** with `1` header-only line (omitting `uns` cleanly from exports).
   - Querying `uns._unsafe_rec` exits **`0`** with `1` header-only line while writing diagnostics to stderr.
   External callers must verify every requested constant name is present in the parsed NDJSON rather than trusting exit code `0`.
3. **Asymmetric NDJSON safety fields and `partial def` lowering:**
   - `"def"` records carry `"safety": "safe" | "partial" | "unsafe"` (no `isUnsafe` field).
   - `"opaque"`, `"axiom"`, and `"inductive"` records carry `"isUnsafe": true | false` (no `safety` field).
   - `partial def loopy` exports as `"opaque"` (`isUnsafe: false`), while its compiler-generated `loopy._unsafe_rec` exports as `"def"` with `"safety": "partial"`.
4. **Full `Init` census (`v4.35.0`, `6,452,983` NDJSON lines) and `String.Internal.append`:**
   Exporting an empty `Init`-importing module (`leanexport Z`) produces:
   - `def` with `safety = "safe"`: `15,144` (`0` `"partial"` or `"unsafe"`)
   - `opaque` with `isUnsafe = false`: `244`
   - `axiom` with `isUnsafe = false`: `4`
   - `inductive` with all sub-entries `isUnsafe = false`: `604`
   - `quot`: `4`
   - `thm`: `41,920`
   An elementary axiom-free proof `([1, 2, 3] : List Nat)[1]? = some 2` by `rfl` passes `nanoda_bin` (`rc=0`, only `propext` in axiom table) and pulls `opaque String.Internal.append` into its transitive cone. External checkers banning all transitive `opaque` constants without pinning core safe `Init` opaques therefore reject ordinary `Init` `rfl` proofs.

### 3. Lean `v4.35.0` Sysroot Pinning, Launcher Collision, and `Std`/`Lean` Fanout

Basis: `execution` (`support/probe_lean4_v435_export_sysroot_and_fulcio.py`).

#### Launcher ELF Identity & `$ORIGIN` Resolution
`bin/lean` is a **`9,024`-byte** ELF binary with `RUNPATH = [$ORIGIN/../lib:$ORIGIN/../lib/lean]` and `NEEDED` shared libraries including `libInit_shared.so`, `libleanshared_2.so`, `libleanshared_1.so`, `libleanshared.so` (`231,113,560` bytes in `v4.35.0`), `libc.so.6`, `libpthread.so.0`, `libdl.so.2`, and `libm.so.6`. Across releases:
- `v4.35.0` (`eb6cafb7290e`) and `v4.35.0-rc2` (`11acb17ec6b0`) have **byte-identical `bin/lean` binaries** (SHA-256 `bf8d54e4714cc4b03d3f6bb34c83b7202b87e49c8bfcbff6895c085bb90ceb38`).
- `libleanshared.so` (`231,113,560` B vs. `231,201,176` B) and `bin/leanexport` differ across the two releases.
- Opening `v4.35.0-rc2`'s `bin/lean` read-only and invoking it via descriptor `execve` (`fexecve`) still resolves `libleanshared.so` from on-disk `$ORIGIN` and runs `Lean 4.35.0-rc2`. Pinning `bin/lean` alone fails to identify the compiler/kernel implementation.

#### `Init`-Only Manifest Coverage vs. `Std`/`Lean` Imports & Tampering

| Scope / Scenario | Artifact / File Count | Manifest / Coverage Result |
| :--- | ---: | :--- |
| **`Init`-only manifest (`bin/{lean,leanexport}`, `lib/**/*.so*`, `lib/lean/Init*`)** | `3,955` (`2` bin + `35` `.so*` w/ `13` symlinks + `3,918` `Init`; `766.59 MiB`) | Serial warm `0.939 s` / cold-ish (`POSIX_FADV_DONTNEED`, `3,942` evicted) `5.348 s`; 8-thread warm `0.606 s` / cold-ish `1.003 s`. Covers `3,271`/`3,271` sysroot files opened during `Init`-only `lean` + `leanexport` (`0` uncovered). |
| **Tampered `lib/lean/Init/Prelude.ir`** | `1` byte flipped | Manifest flags `mismatch:lib/lean/Init/Prelude.ir`; Lean itself silently accepts and exits `0` (`init_ir_tamper_lean_rc = 0`), showing `.ir` and `.ir.sig` must be included alongside `.olean*`. |
| **`import Std.Data.HashMap` (`strace` on `lean`)** | **`670`** uncovered sysroot files | All `670` reside under `lib/lean/Std/**`, unpinned by an `Init`-only manifest. |
| **`import Lean` (`strace` on `lean`)** | **`8,605`** uncovered sysroot files | `6,130` under `lib/lean/Lean/**`, `2,465` under `lib/lean/Std/**`, plus `10` top-level files (`lib/lean/{Lean,Std}.{ir,ir.sig,olean,olean.private,olean.server}`). |
| **Semantic `Std.Sat.CNF.Literal.negate` tamper** | Rebuilt `Std/Sat/CNF/Literal` (`negate` changed to identity) | `Init`-only manifest still **accepts** the sysroot (`init_manifest_accepts = true`), while `theorem bad_neg : Std.Sat.Literal.negate (1, true) = (1, true) := rfl` compiles (`rc=0`) and passes `nanoda_bin` (`rc=0`), whereas unmodified `v4.35.0` rejects it (`rc=1`). |

If user-authored Lean code is allowed to `import Std` or `import Lean`, sysroot verification must cover `lib/lean/Std*` and `lib/lean/Lean*` in addition to `lib/lean/Init*`.

### 4. Real Fulcio DER Extensions & GitHub `/actions/runs/{id}/approvals` Schemas

Basis: `source` + `execution` (`support/fixtures/real_fulcio_sigstore_js_release.der`, `support/fixtures/real_uv_run_48565260873_approvals.json`).

#### Real Fulcio X.509 Certificate (`real_fulcio_sigstore_js_release.der`, `1,721` bytes)
- **Header & SAN:** Empty `Subject`, `Issuer: O=sigstore.dev, CN=sigstore-intermediate`, 10-minute validity window (`2024-10-14 16:13:45 GMT` to `16:23:45 GMT`), SubjectAltName URI `https://github.com/sigstore/sigstore-js/.github/workflows/release.yml@refs/heads/main`.
- **Two distinct extension value encodings inside the same certificate:**
  - Legacy OIDs `1.3.6.1.4.1.57264.1.1` through `.1.6` store **raw untagged ASCII bytes** inside the extension value OCTET STRING.
  - Current OIDs `1.3.6.1.4.1.57264.1.8` through `.1.22` wrap values as **DER `UTF8String` (`0x0c` tag + length)**. Parsers that unwrap `0x0c` uniformly or fail when `0x0c` is absent must handle both encodings per OID.
- **OID presence and SHA correlation:** Commit SHA `3a57a741bfb9f7c3bca69b63e170fc28e9432e69` appears identically in `.1.3` (legacy raw), `.1.10`, `.1.13`, and `.1.19` (`UTF8String`), while extension `.1.23` (Deployment Environment) is **absent** when no GitHub Environment is attached to the workflow job.

#### Real GitHub Workflow Run Approvals (`real_uv_run_48565260873_approvals.json`, `2,405` bytes)
- Single array element with keys `comment`, `environments`, `state` (`"approved"`), and `user` (no `created_at` field).
- `environments` contains **`3` identical entries** (`name: "release"`), not necessarily a single unique element.
- `user` (`19` keys) carries **`type: "Bot"`**, `login: "release-environment-gate[bot]"`, and numeric `id: 272911011`. Approval allowlists checking `user.id` must verify `user.type == "User"` (and reject non-integer JSON numeric forms or duplicate JSON keys) so automated or `Bot` approvals cannot impersonate human reviewers.

## Boundaries

- **Linux ELF & `x86_64` sysroot layout (`not examined` on macOS/Windows):** Launcher `RUNPATH`, `strace` counts, and `.so` enumeration reflect `x86_64-unknown-linux-gnu` Lean toolchains; macOS `.dylib` / `@rpath` and Windows `.dll` layouts were **not examined**.
- **`POSIX_FADV_DONTNEED` cold-ish approximation (`unknown` under completely cold OS page cache):** Because `POSIX_FADV_DONTNEED` cannot evict pages actively mapped by unrelated host processes, `serial_cold_s` (`5.348 s`) and `parallel8_cold_s` (`1.003 s`) measure cold-ish unprivileged page-cache re-reads rather than a freshly booted host.
- **Standalone Lean file imports vs. Lake builds (`not examined` for full Lake builds):** Sysroot coverage was measured using direct `lean` + `leanexport` invocations (`LEAN_PATH`), not `lake build` with external Lake dependencies.
- **Single real Fulcio certificate & single GitHub approvals payload (`known not to apply` universally across all certificate profiles):** `real_fulcio_sigstore_js_release.der` represents a branch-triggered (`push` to `refs/heads/main`) job without a Deployment Environment (`1.3.6.1.4.1.57264.1.23` absent), whereas environment-gated tag workflows populate `@refs/tags/<tag>` and `.1.23`.

## Evidence

- Standalone parameterized verification harness: [`support/probe_lean4_v435_export_sysroot_and_fulcio.py`](support/probe_lean4_v435_export_sysroot_and_fulcio.py) (`python3 -B`, cleans temporary workspaces via `tempfile.TemporaryDirectory`).
- Preserved public fixtures:
  - [`support/fixtures/real_fulcio_sigstore_js_release.der`](support/fixtures/real_fulcio_sigstore_js_release.der) (`1,721` B, SHA-256 `1371c347db06e3dea5653a0a6cafe089ceb6346640a43593f9b10d2f0b383296`)
  - [`support/fixtures/real_uv_run_48565260873_approvals.json`](support/fixtures/real_uv_run_48565260873_approvals.json) (`2,405` B, SHA-256 `3b9dae10bd0a54a79e03776fe3ba5c704f921d6b36dc00c901a6c136b2676205`)
- Local toolchain digests recorded (`2026-12-11`):
  - `leanprover/lean4@eb6cafb7290e8bd5f2937522d8d804f58f02bafc`: `bin/lean` (`9,024` B, SHA-256 `bf8d54e4714cc4b03d3f6bb34c83b7202b87e49c8bfcbff6895c085bb90ceb38`), `bin/leanexport` (`700,728` B, SHA-256 `f6a6483d518a11b323c28b9bac176d2220df0e9fc3230833815db9586669c074`), `lib/lean/libleanshared.so` (`231,113,560` B).
- Related corpus reports (checked for deduplication `2026-12-11`):
  - `lean4-direct-cone-export-spec-representation-and-six-checker-matrix`
  - `lean4-ndjson-split-export-init-fanout-and-con-ron-verification`
  - `lean4-v435-comparator-primitives-csimp-and-specbase-isolation`
  - `lean4-external-checkers-nanoda-leanexport-and-compiled-checker-tcb`
  - `lean4-lake-elan-runtime-escapes-and-compiled-checker-tcb-boundaries`
  - `crates-io-trusted-publishing-github-environments-and-release-provenance-gates`
  - `github-cross-repo-reusable-workflows-fulcio-oid-policy-and-ruleset-split`

## Revalidation

Re-run whenever upgrading Lean 4, `lean4export`, `nanoda_bin`, or GitHub/Sigstore provenance parsers:

```bash
python3 -B reports/lean4-v435-sysroot-export-nanoda-pitfalls-and-fulcio-approvals-schema/support/probe_lean4_v435_export_sysroot_and_fulcio.py \
  --lean435 ~/.elan/toolchains/leanprover--lean4---v4.35.0 \
  --lean435-rc2 ~/.elan/toolchains/leanprover--lean4---v4.35.0-rc2 \
  --json-out /tmp/lean_fulcio_reval.json
```

Verify that forged `propext`/`Classical.choice`/`Quot.sound` exports continue returning `nanoda_rc == 0` under name-only configs (confirming external structural cone validation remains mandatory), confirm `lean_rfl` axioms/opaques, compare `bin/lean` vs `libleanshared.so` hashes across candidate releases, and check `sysroot.std_lean_fanout` whenever extending verified sysroot import subsets.
