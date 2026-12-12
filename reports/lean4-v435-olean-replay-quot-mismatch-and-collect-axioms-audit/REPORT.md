# Lean `v4.35.0` `.olean` Replay Forgery Acceptance vs. `CollectAxioms` Audit

## Summary

In Lean `v4.35.0` (`eb6cafb7290e8bd5f2937522d8d804f58f02bafc`), `Lean.Kernel.Environment.replay` (`Lean/Replay.lean`) and `.olean`-mode `leanchecker` / `leanchecker-paranoid` (both incremental and `--fresh`) **still exit `0`** on forged `.olean` modules containing either a forged `.quotInfo` (`Quot.mk : False`) or a `constNames[i] != constants[i].name` key mismatch (`BenignName -> SecretFalse`), while `leanchecker --from-export` and `leanchecker-paranoid --from-export` exit `0` on arbitrary non-standard axioms (`axiom customAx : False`). Conversely, `v4.35.0` fixed `Lean/Util/CollectAxioms.lean` to traverse `.opaqueInfo.value` (catching hidden axioms inside `opaque` definitions), whereas `con-ron --verified` (`rc=2`) and `nanoda_bin 0.4.19` (`rc=1`) both reject non-standard axioms in exported NDJSON streams.

## Applicability

These findings apply to Lean `v4.35.0` (`eb6cafb7290e8bd5f2937522d8d804f58f02bafc`, `x86_64-unknown-linux-gnu`) and its bundled binaries (`lean`, `leanexport 3.1.0`, `leanchecker`, `leanchecker-paranoid`, `con-ron`, `nanoda_bin 0.4.19`).

- Source inspection covered `src/lean/Lean/Replay.lean`, `src/lean/LeanChecker.lean`, and `src/lean/Lean/Util/CollectAxioms.lean` shipped in the `v4.35.0` toolchain.
- Execution probes ran directly against `Kernel.Environment.replay`, forged `.olean` files produced via `saveModuleData`, and `leanexport 3.1.0` NDJSON output.
- Earlier corpus reports documented the `.quotInfo`, `constNames`, and `CollectAxioms` `.opaqueInfo` issues on Lean `v4.34.1`; this report establishes which gaps persist in `v4.35.0` and which were fixed.

## Findings

### 1. `Replay.lean` and `.olean`-Mode `leanchecker` Accept Forged `.quotInfo` and `constNames` Mismatches

Basis: source (`Lean/Replay.lean`, `LeanChecker.lean`) + execution (`probe_lean_v435_replay_bypass.py`).

- In `v4.35.0`, `LeanChecker.lean:checkExport` (`--from-export` path) performs a post-check comparing exported quotient declarations against the kernel's built-in `Quot` constants, whereas `Lean/Replay.lean` handles `.quotInfo` by executing `addDecl .quotDecl` without verifying that the incoming `ConstantInfo` matches the kernel's installed `Quot` type or `kind`, and does not enforce `mapKey == ci.name` when replaying a `HashMap Name ConstantInfo` (`ModuleData.constNames` vs `ModuleData.constants`).
- Direct API execution against `Kernel.Environment.replay`:
  - Forged `Quot.mk` (`.quotInfo` with `type := .const ``False []`, `kind := .ctor`): **accepted** (`REPLAY_ACCEPTED_FORGED_QUOT (kernel_stored_type_is_False=false)` — kernel silently installs the real `Quot.mk` without flagging the forged `.olean` payload).
  - Key/name mismatch (`mapKey := ``BenignName`, `ci.name := ``SecretFalse`, `axiomInfo` of type `False`): **accepted** (`REPLAY_ACCEPTED_MISMATCH: hasSecret=true hasBenign=false`).
  - **Negative control** (`BadThm : False := True.intro`): **rejected** (`(kernel) declaration type mismatch, 'BadThm' has type True but it is expected to have type False`).
- Forged `.olean` execution across all 8 invocations of `leanchecker` and `leanchecker-paranoid`:

| Target `.olean` | `leanchecker` (inc) | `leanchecker --fresh` | `leanchecker-paranoid` (inc) | `leanchecker-paranoid --fresh` |
| :--- | :--- | :--- | :--- | :--- |
| `ModForgedQuot.olean` (`Quot.mk : False`) | `rc=0` | `rc=0` | `rc=0` | `rc=0` |
| `ModForgedName.olean` (`BenignName -> SecretFalse`) | `rc=0` | `rc=0` | `rc=0` | `rc=0` |

### 2. Non-Standard Axiom Acceptance Matrix on Exported NDJSON (`leanexport 3.1.0`)

Basis: execution (`ModTest.lean` containing `axiom customAx : False; theorem ax_witness : False := customAx`, exported via `leanexport ModTest -- ax_witness`, `22` NDJSON lines).

| Checker Invocation | Exit Code | Observed Output |
| :--- | :--- | :--- |
| `leanchecker --from-export ModTest.ndjson` | `0` | `Lean default kernel accepts the solution` |
| `leanchecker-paranoid --from-export ModTest.ndjson` | `0` | `Lean default kernel accepts the solution` |
| `con-ron --verified ModTest.ndjson` | `2` | `con-ron: declined: non-standard axiom [at axiom customAx, fold position 11] (--verified)` |
| `nanoda_bin nanoda_cfg.json` (`permitted_axioms`: standard 3) | `1` | `Error: export file declares unpermitted axiom "customAx"` |

Consequently, `leanchecker` and `leanchecker-paranoid` (in both `.olean` and `--from-export` modes) are kernel typecheckers only, not standalone axiom or `.olean`-integrity gates.

### 3. `CollectAxioms.lean` Fixed `.opaqueInfo.value` Traversal in `v4.35.0`

Basis: source (`Lean/Util/CollectAxioms.lean`) + execution.

In `v4.35.0`, `CollectAxioms.lean` traverses `v.value` for `.opaqueInfo` declarations. On `opaque hiddenOpaque : Unit := let _ := sneakyAx; ()` and `def usesHiddenOpaque : Unit := hiddenOpaque`, `#print axioms usesHiddenOpaque` reports:

```text
'usesHiddenOpaque' depends on axioms: [sneakyAx]
```

However, for imported modules, `CollectAxioms` continues to consult `exportedAxiomsExt` (precomputed per-module `.olean` axiom arrays) rather than re-walking imported definitions from scratch, so forged `.olean` environment extensions remain outside `#print axioms`'s trust boundary unless replayed/exported independently.

### 4. `findSysroot` `PATH` Resolution Hazard for Side-by-Side Toolchains

Basis: execution.

Invoking `v4.35.0`'s absolute `bin/lean` or `bin/leanexport` binary when another Lean version precedes it in `PATH` causes `findSysroot` to execute `lean --print-prefix` from `PATH`, resolving the wrong sysroot and failing on `incompatible header`. Trusted invocations must either prepend the pinned toolchain `bin/` to `PATH` or scrub `PATH` and set `LEAN_SYSROOT` explicitly.

## Boundaries

- **Known not to apply:** Although `Replay.lean` accepts `ModForgedQuot.olean` with `rc=0`, the C++ kernel installs the real `Quot.mk` type (`kernel_stored_type_is_False=false`) rather than trusting the forged `False` type inside kernel reduction; the hazard is silent acceptance of tampered `.olean` metadata/constant-name tables (`BenignName -> SecretFalse`) and divergence between `.olean`-inspection tools and kernel state.
- **Not examined:** `leanchecker` behavior on forged `exportedAxiomsExt` payloads inside `.olean` files, and Lean versions newer than `v4.35.0`.

## Evidence

- Preserved reproducer: `probe_lean_v435_replay_bypass.py` (portable Python 3 script locating the `v4.35.0` bin directory via `LEAN435_BIN` env var or `PATH`).
- Preserved raw output: `probe_output.json` (captured `2026-12-12` on `Linux-7.1.6-1rodete1-amd64-x86_64` against `Lean 4.35.0`, commit `eb6cafb7290e8bd5f2937522d8d804f58f02bafc`).

## Revalidation

With Lean `v4.35.0` (or a newer candidate toolchain) on `PATH` or pointed to by `LEAN435_BIN`:

```console
LEAN435_BIN=/path/to/lean-v4.35.0/bin python3 probe_lean_v435_replay_bypass.py
```

Check whether `leanchecker_fresh_ModForgedQuot` / `leanchecker_fresh_ModForgedName` still return `rc=0`, whether `NC_REJECTED_BAD_THM` still rejects, and whether `#print axioms usesHiddenOpaque` still reports `[sneakyAx]`.
