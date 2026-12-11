# Lean 4 `v4.28.0-rc1` vs. `v4.35.0` External Checker, `Init` Axiom/Sysroot, `module`, and Kernel API Drift

## Summary

- **Bundled external checkers and `lean4export` are absent from Lean `v4.28.0-rc1`:** Upstream `leanprover/lean4` `v4.28.0-rc1` (`3b0f2862`) ships only `9` toolchain binaries (`cadical`, `clang`, `lake`, `ld.lld`, `lean`, `leanc`, `leanchecker`, `leanmake`, `llvm-ar`) and omits `leanexport`, `con-ron`, `con-leche`, `nanoda_bin`, `lean4lean`, `leanchecker-paranoid`, `leanir`, `leantar`, and `lake comparator` (all bundled in `v4.35.0`, `eb6cafb7`). Furthermore, `v4.35.0` `leanexport` and `leanchecker` reject `v4.28.0-rc1` `.olean` artifacts with `incompatible header` (`rc=1`), so decoupled NDJSON verification pipelines using the bundled `leanexport`/`con-ron`/`nanoda_bin` stack require `v4.35.0+` (or building a compatible exporter explicitly for older toolchains).
- **`Init` shrinks from `14` to `12` global axioms and gains `.ir.sig` sysroot files between `v4.28.0-rc1` and `v4.35.0`:** In `v4.28.0-rc1`, `Init` spans `515` modules across `5` file types (`2,575` files, `366,298,600 B`, no `.ir.sig`) and `14` axioms including global `Lean.ofReduceNat`, `Lean.ofReduceBool`, and `Lean.trustCompiler`. In `v4.35.0`, `Init` spans `652` modules across `6` file types (`3,912` files, `405,614,866 B`, adding `.ir.sig`) and `12` axioms—removing those three global compiler-evaluation axioms in favor of per-site `._native.*` axioms while adding `isScalarObj`. Both releases statically link GNU GMP into `libleanshared.so` (`216.35 MB` / `430` `__gmp*` symbols in `v4.28.0-rc1`; `231.11 MB` / `513` symbols in `v4.35.0`) with zero `libgmp.so` `DT_NEEDED`.
- **Both `v4.28.0-rc1` and `v4.35.0` `leanchecker --fresh` accept arbitrary `axiom` declarations (`rc=0`), and both kernels exhibit identical GMP `Nat.add` primitive shadowing:** While `v4.28.0-rc1` `leanchecker --fresh` rejects `native_decide` `.olean`s (`unknown declaration 'nd_thm._nativeDecide_1_1'`, `rc=1`) where `v4.35.0` accepts (`rc=0`), both `v4.28.0-rc1` and `v4.35.0` `leanchecker --fresh` exit `0` on arbitrary axioms (`PreludeSorry`) and block indefinitely reading `stdin` on `--help` or no arguments. Both versions also support the `module` system (`module` + `prelude` rejecting non-`module` imports) and suffer identical zero-axiom GMP `Nat.add` shadowing in `Kernel.Environment.addDeclCore` (even though `v4.35.0` added a second `USize` parameter to `addDeclCore`).

## Applicability

These findings compare official `x86_64-unknown-linux-gnu` `leanprover/lean4` releases at `v4.28.0-rc1` (`3b0f2862196c6a8af9eb0025ee650252694013dd`, Lake `5.0.0-src+3b0f286`) and `v4.35.0` (`eb6cafb7290e8bd5f2937522d8d804f58f02bafc`). They complement earlier `v4.28.0-rc1` vs. `v4.35.0` escape/axiom measurements (`--trust=0`, `@[csimp]`, `native_decide` axiom shifts) by pinning the sysroot inventory, `module` outputs, `leanchecker` behavior, `Init` global axiom tables, and `Kernel.Environment.addDeclCore` API/shadowing drift needed when migrating verification pipelines pinned on `v4.28.0-rc1` to `v4.35.0+`.

## Findings

### 1. Toolchain Binary Inventory, `Init` Sysroot Closure, and Static GMP Drift

Basis: source/artifact inspection + execution (`support/probe_lean428_vs_435_drift.py`)

| Dimension | `v4.28.0-rc1` (`3b0f2862`) | `v4.35.0` (`eb6cafb7`) | Operational Impact |
| :--- | :--- | :--- | :--- |
| **`bin/` contents (`9` vs. `17`)** | `cadical`, `clang`, `lake`, `ld.lld`, `lean`, `leanc`, `leanchecker`, `leanmake`, `llvm-ar` | Adds `con-leche`, `con-ron`, `lean4lean`, `leanchecker-paranoid`, `leanexport`, `leanir`, `leantar`, `nanoda_bin` | Decoupled NDJSON checkers/exporter and `lake comparator` do not ship in `v4.28.0-rc1`. |
| **`lake comparator`** | **Absent** (`lake comparator --help` prints generic `lake` help, `rc=0`) | **Present** (`Judge a solution against a challenge`, `--paranoid`) | Cannot invoke `lake comparator` on `v4.28.0-rc1`. |
| **`Init` module & file count** | `515` modules, **`2,575` files**, **`366,298,600 B`** (`.olean`, `.olean.private`, `.olean.server`, `.ir`, `.ilean`) | `652` modules, **`3,912` files**, **`405,614,866 B`** (adds `652` `.ir.sig` files) | `.ir.sig` appears as a required 6th per-module artifact by `v4.35.0`. |
| **`libleanshared.so` & static GMP** | `216,347,368 B`, `0` `libgmp.so` `DT_NEEDED`, **`430`** exported `__gmp*` symbols | `231,113,560 B`, `0` `libgmp.so` `DT_NEEDED`, **`513`** exported `__gmp*` symbols | Both statically embed GNU GMP inside `libleanshared.so` (`LGPL-3.0`). |
| **`Init` global axioms (`env.constants`)** | **`14` axioms**: `propext`, `Classical.choice`, `Quot.sound`, `sorryAx`, `Lean.ofReduceNat`, `Lean.ofReduceBool`, `Lean.trustCompiler`, `Quot.lcInv`, `lcUnreachable`, `lcAny`, `lcProof`, `lcErased`, `lcCast`, `lcVoid` | **`12` axioms**: removes `Lean.ofReduceNat`, `Lean.ofReduceBool`, `Lean.trustCompiler`; adds **`isScalarObj`** | Axiom allowlists must accept `{propext, Classical.choice, Quot.sound}` positively rather than matching legacy `ofReduceBool` alone. |
| **Cross-version `.olean` compatibility** | — | `v4.35.0` `leanexport` / `leanchecker` fail on `v4.28.0-rc1` `.olean`s (`incompatible header`, `rc=1`) | Exporter and compiler must match exact toolchain commit. |

### 2. `module` System, `leanchecker --fresh`, and Kernel `addDeclCore` Behavior

Basis: execution (`support/probe_lean428_vs_435_drift.py`)

1. **`module` isolation exists in `v4.28.0-rc1`:** Compiling `module\nprelude\npublic inductive MyBool : Type where | t | f` under `v4.28.0-rc1` emits `ModClean.{olean,olean.private,olean.server,ir}` (`rc=0`) and rejects importing a non-`module` file (`error: cannot import non-'module' NonMod from 'module'`, `rc=1`), matching `v4.35.0` (which additionally emits `.ir.sig`).
2. **`leanchecker --fresh` diverges on `native_decide` and fails open on axioms in both versions:**
   - Passing `--help` or zero positional arguments to `leanchecker` causes an indefinite `stdin` read (`timeout` after 10 s) on **both** `v4.28.0-rc1` and `v4.35.0` unless EOF is closed or a module is supplied (`stdin=DEVNULL` still timed out on `--help` and zero args).
   - On a module containing `native_decide` + `sorry`, `v4.28.0-rc1` `leanchecker --fresh` fails (`rc=1`, `(kernel) (interpreter) unknown declaration 'nd_thm._nativeDecide_1_1'`) because the `.olean` references an unregistered interpreter native-eval constant, whereas `v4.35.0` `leanchecker --fresh` exits **`0`**.
   - On a clean `prelude` module proving `MyFalse` from `axiom mySorry : MyFalse`, **both** `v4.28.0-rc1` and `v4.35.0` `leanchecker --fresh` exit **`0`**—confirming `leanchecker` enforces kernel well-typedness only, never an axiom allowlist.
3. **Kernel `addDeclCore` API drift and shared GMP `Nat.add` shadowing:**
   - Between `v4.28.0-rc1` and `v4.35.0`, `Lean.Kernel.Environment.addDeclCore` gained a second `USize` parameter (`Environment -> USize -> Declaration -> Option CancelToken -> ...` in `v4.28.0-rc1` vs. `Environment -> USize -> USize -> Declaration -> Option CancelToken -> ...` in `v4.35.0`).
   - Despite that API change, forging `Nat.add := fun _ _ => Nat.zero` inside an empty `Kernel.Environment` produces identical `shadow_add_eq_zero=false shadow_add_eq_four=true` behavior on **both** `v4.28.0-rc1` and `v4.35.0`: GMP reduces `Nat.add 2 2` to `4` regardless of the forged body, while quantified/delta-unfolded terms expose `Nat.zero`.

## Boundaries

- **Not examined:** Intermediate releases between `v4.28.0-rc1` and `v4.35.0` (`v4.29.x`–`v4.34.x`) or versions newer than `v4.35.0` (`v4.36.0+`); exact commit introducing `isScalarObj`, `.ir.sig`, or the second `USize` argument on `addDeclCore`.
- **Known not to apply:** `v4.28.0-rc1` `.olean` artifacts cannot be fed directly to `v4.35.0` `leanexport` (`incompatible header`, `rc=1`).
- **Unsupported:** Built-in `leanexport`, `con-ron`, `nanoda_bin`, `lean4lean`, and `lake comparator` do not exist in official `v4.28.0-rc1` release binaries.

## Evidence

- **Runnable Probe (`support/probe_lean428_vs_435_drift.py`, executed `2026-12-11` on `x86_64-unknown-linux-gnu`):**
  - `leanprover/lean4` `v4.28.0-rc1` (`3b0f2862196c6a8af9eb0025ee650252694013dd`) and `v4.35.0` (`eb6cafb7290e8bd5f2937522d8d804f58f02bafc`).
  - Also cross-checked via live `leanchecker --fresh` execution on `NdMod` (`native_decide` + `sorry`: `v4.28.0-rc1` `rc=1` on `nd_thm._nativeDecide_1_1` vs. `v4.35.0` `rc=0`) and `Init` `module` / `InitAxioms` checks (`v4.28.0-rc1`: `14` axioms; `v4.35.0`: `12` axioms).

## Revalidation

Run the packaged probe pointing at both `leanprover/lean4` toolchains on Linux `x86_64`:

```bash
python3 -B reports/lean4-v428-to-v435-checker-sysroot-and-kernel-drift/support/probe_lean428_vs_435_drift.py \
  --tc428 ~/.elan/toolchains/leanprover--lean4---v4.28.0-rc1 \
  --tc435 ~/.elan/toolchains/leanprover--lean4---v4.35.0
```

Expected: exits `0` with all assertions passing and JSON report showing the exact binary, `Init`, `libleanshared.so`, `module`, `leanchecker`, `addDeclCore`, and cross-version `.olean` differences.
