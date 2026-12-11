# Lean 4 `v4.35.0` Exhaustive 16-Primitive Forged-NDJSON Checker Matrix, `nanoda_bin` Duplicate-`Expr` Panic, and `prelude` Transitive `Init` Closures

## Summary

- **Deduplicating NDJSON `Expr` nodes eliminates `nanoda_bin 0.4.19`'s parser crash (`Attempted to insert duplicate Expr`) and exposes false-accept `rc=0` on all `14/14` forged binary/comparison `Nat` primitives:** Earlier tests saw `nanoda_bin` panic (`rc=101`) on both valid `Nat.add` streams and forged `Nat.add` exports. Deduplicating structurally identical `ie` nodes causes `CLEAN_SANITY` to pass (`rc=0`) across **all 6** checker invocations, and exposes **`nanoda_bin 0.4.19` falsely accepting (`rc=0`) `bad : False` with zero axioms across all `14` GMP/comparison primitives** (`Nat.add` with both `natVal` literals and `Nat.succ` constructors, `Nat.sub`, `Nat.mul`, `Nat.div`, `Nat.mod`, `Nat.gcd`, `Nat.land`, `Nat.lor`, `Nat.xor`, `Nat.shiftLeft`, `Nat.shiftRight`, `Nat.pow`, `Nat.beq`, `Nat.ble`), matching `leanchecker-paranoid --from-export` (`14/14` false accept `rc=0`).
- **`con-ron` and `lean4lean` reject/decline all `15` structural/pin primitives cleanly and validate authentic `Init.Omega` pins:** On the same 18-case NDJSON `3.1.0` suite, **`con-ron`** (`--verified`, `--verified --no-pins`, `--trusted`) declines (`rc=2`) all 15 primitives `add`..`pred` (splitting into `nonstandard structural Nat operation` for `add`, `sub`, `mul`, `pow`, `beq`, `ble`, `pred` vs. `unsupported Nat.div/mod` for `div`, `mod`, `gcd`, `land`, `lor`, `xor`, `shiftLeft`, `shiftRight`) and rejects (`rc=1`) `Nat.log2`. **`lean4lean --import`** rejects (`rc=1`) all 16. On an authentic `prelude\nimport Init.Omega` theorem (`76,582` NDJSON lines, `1,296` declarations), **`con-ron --verified`** accepts (`rc=0`) while **`con-ron --verified --no-pins`** declines (`rc=2` at `def Nat.div`).
- **Omitting `prelude` silently inflates Lean `v4.35.0` `Init` transitive closures from `1–89` modules (`5.00–59.33 MiB`) to all `653/653` `Init` modules (`367.02 MiB` Profile A / `109.54 MiB` Profile C):** Without `prelude`, Lean prepends `import Init`, pulling in every `Init` `.olean*`/`.ir*` artifact even for `import Init.Prelude`. Explicit `prelude` reduces transitive closures cleanly across `Init.Prelude`, `Init.Core`, `Init.Data.Array.Basic`, `Init.Omega`, and `Init.Data.BitVec.Basic`.

## Applicability

These findings apply to `leanprover/lean4` **`v4.35.0`** (`eb6cafb7290e8bd5f2937522d8d804f58f02bafc`, `x86_64-unknown-linux-gnu`) and its bundled checkers (`con-ron`, `nanoda_bin 0.4.19`, `lean4lean`, `leanchecker-paranoid`) tested over deduplicated `lean4export 3.1.0` NDJSON streams and `Lean.importModules` on Linux `x86_64` on `2026-12-11`.

## Findings

### 1. Exhaustive 18-Case Deduplicated NDJSON `3.1.0` Matrix Across 6 External Checker Invocations

Basis: `execution` (`support/probe_lean435_16prim_and_closures.py`).

Each stream shares an authentic `False`/`True`/`Bool`/`Nat`/`Eq` `lean4export 3.1.0` prefix with structural `Expr` deduplication (`CLEAN_SANITY` exits `0` across all 6 invocations), adds a forged `Nat.<prim>` definition returning zero (`Nat.zero` or `Bool.false`), and proves `bad : False` with zero axioms via `h_gmp` (literal/constructor GMP reduction) plus quantified `h_delta`:

| Stream (`lean4export 3.1.0`) | `con-ron --verified` | `con-ron --verified --no-pins` | `con-ron --trusted` | `lean4lean --import` | `leanchecker-paranoid --from-export` | `nanoda_bin 0.4.19` |
| --- | --- | --- | --- | --- | --- | --- |
| `CLEAN_SANITY` | `rc=0` (`6` decls) | `rc=0` (`6` decls) | `rc=0` (`6` decls) | `rc=0` (`6` decls) | `rc=0` | `rc=0` |
| `Nat.add` (`natVal`) -> `False` | `rc=2` (`nonstandard structural`) | `rc=2` | `rc=2` | `rc=1` (`invalid form`) | **`rc=0` (FALSE ACCEPT)** | **`rc=0` (FALSE ACCEPT)** |
| `Nat.add` (`Nat.succ` ctor) -> `False` | `rc=2` (`nonstandard structural`) | `rc=2` | `rc=2` | `rc=1` (`invalid form`) | **`rc=0` (FALSE ACCEPT)** | **`rc=0` (FALSE ACCEPT)** |
| `Nat.sub`, `Nat.mul`, `Nat.pow`, `Nat.beq`, `Nat.ble` -> `False` | `rc=2` (`nonstandard structural`) | `rc=2` | `rc=2` | `rc=1` (`invalid form`) | **`rc=0` (FALSE ACCEPT)** | **`rc=0` (FALSE ACCEPT)** |
| `Nat.div`, `Nat.mod`, `Nat.gcd`, `Nat.land`, `Nat.lor`, `Nat.xor`, `Nat.shiftLeft`, `Nat.shiftRight` -> `False` | `rc=2` (`unsupported Nat.div/mod`) | `rc=2` | `rc=2` | `rc=1` (`invalid form`) | **`rc=0` (FALSE ACCEPT)** | **`rc=0` (FALSE ACCEPT)** |
| `Nat.pred` (`natVal`) | `rc=2` (`nonstandard structural`) | `rc=2` | `rc=2` | `rc=1` (`invalid form`) | `rc=1` (`h_gmp` type mismatch) | `rc=101` (`panic at src/tc.rs:955:71`) |
| `Nat.log2` (`natVal`) | `rc=1` (`rejected: h_gmp`) | `rc=1` | `rc=1` | `rc=1` (rejected after `EnvExtension` panic msg) | `rc=1` (`h_gmp` type mismatch) | `rc=101` (`panic at src/tc.rs:955:71`) |

Key diagnostic behaviors observed:

- **Why `nanoda_bin 0.4.19` previously panicked on valid `Nat.add` exports:** Feeding an NDJSON `3.1.0` stream where two `ie` records encode structurally equal `Expr` ASTs (e.g., two `bvar 0` entries) immediately panics in `nanoda_bin` at `src/parser.rs:120:13: Attempted to insert duplicate Expr`. On structurally deduplicated streams (`CLEAN_SANITY rc=0`), `nanoda_bin` exhibits no parser crash and accepts all `14/14` forged `Nat` `False` proofs identically to `leanchecker-paranoid` unless an external auditor pins standard primitive definitions.
- **`Nat.pred` structural enforcement despite absent GMP reduction:** Although Lean `v4.35.0` does not GMP-reduce forged `Nat.pred`, both `con-ron` (`rc=2`) and `lean4lean` (`rc=1`) still enforce standard structure on `def Nat.pred`.
- **Genuine `Init.Omega` acceptance vs. `--no-pins`:** Exporting `theorem om (a b : Nat) (h : a < b) : a + 1 <= b := by omega` compiled under `prelude\nimport Init.Omega` (`76,582` NDJSON lines) causes **`con-ron --verified`** to accept **`1,296` declarations (`rc=0`)** (noting 2 hoisted declarations `Nat.mul._f`, `Nat.mul`), whereas **`con-ron --verified --no-pins`** declines **`rc=2`** (`unsupported Nat.div/mod spelling: no pin variant matched [at def Nat.div]`).

### 2. Implicit `import Init` vs. Explicit `prelude` Transitive `Init` Module Closures (`v4.35.0`)

Basis: `execution` (`support/probe_lean435_16prim_and_closures.py` calling `Lean.importModules`).

Measuring `env.allImportedModuleNames` filtered to `Init` / `Init.*` modules and summing on-disk `lib/lean/Init*` sizes for Profile A (`.olean`, `.olean.server`, `.olean.private`, `.ir`, `.ir.sig`) and Profile C (`.olean`, `.ir`, `.ir.sig`):

| Module Imports (`v4.35.0`) | Transitive `Init` Modules (`/653`) | Profile A Raw Size | Profile C Raw Size |
| --- | ---: | ---: | ---: |
| `import Init.Prelude` (omits `prelude`) | **`653`** | **`367.02 MiB`** | **`109.54 MiB`** |
| `prelude\nimport Init.Prelude` | **`1`** | **`5.00 MiB`** | **`3.64 MiB`** |
| `prelude\nimport Init.Core` | **`6`** | **`15.11 MiB`** | **`8.71 MiB`** |
| `prelude\nimport Init.Data.Array.Basic` | **`45`** | **`33.48 MiB`** | **`18.72 MiB`** |
| `prelude\nimport Init.Omega` | **`76`** | **`50.25 MiB`** | **`24.88 MiB`** |
| `prelude\nimport Init.Data.BitVec.Basic` | **`89`** | **`59.33 MiB`** | **`27.43 MiB`** |

## Boundaries

- **Not examined:** `String.ofList` / `Char.ofNat` literal primitive forging in deduplicated NDJSON; `nanoda_bin` versions newer than `0.4.19`; Profile B / runtime shared-library (`libleanshared.so`) bytes (covered separately in sibling `Init` closure baseline reports).
- **Known not to apply:** `Nat.pred` and `Nat.log2` do not bypass `leanchecker-paranoid` (`rc=1`) or `nanoda_bin` (`rc=101`) in `v4.35.0`.

## Evidence

- Lean `v4.35.0` binary digests (`x86_64-unknown-linux-gnu`, verified `2026-12-11`): `lean` `bf8d54e4...`, `con-ron` `60f4ca9f...`, `nanoda_bin` (`0.4.19`) `cbf13950...`, `lean4lean` `baaec030...`, `leanchecker-paranoid` `ca74d1e9...`.
- Preserved runnable reproducer: `support/probe_lean435_16prim_and_closures.py`.

## Revalidation

Run the packaged probe pointing at a Lean `v4.35.0` toolchain on Linux `x86_64`:

```bash
python3 -B reports/lean4-v435-16prim-checker-matrix-and-prelude-closures/support/probe_lean435_16prim_and_closures.py \
  --tc435 ~/.elan/toolchains/leanprover--lean4---v4.35.0
```

Expected: exits `0` with all assertions passing across the 18-case NDJSON matrix, `Init.Omega` pin verification, and `prelude` closure measurements.
