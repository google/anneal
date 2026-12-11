# Lean 4 (`v4.35.0`) `Nat.log2` Reduction Boundary, Canonical-`div`/`mod` Forged `Nat.bitwise`, Full `Init` Axiom Census, and External Checker Multi-Thread Stack Limits

## Summary

Targeted empirical probes against the Lean `v4.35.0` release binaries (`lean`, `leanexport 3.1.0`, `con-ron`, and `nanoda_bin 0.4.19`) establish five previously unmeasured properties affecting external Lean kernel checking and primitive pinning:

1. **`Nat.log2` is not kernel-reduced in Lean `v4.35.0` (`[execution]`):** Under direct kernel `Environment.addDeclCore` shadowing in an empty environment (`Nat`, `Eq`), forging `Nat.log2 := fun _ => Nat.zero` yields `Nat.log2 4 = 0` by `Eq.refl 0` (`true`) and rejects `Nat.log2 4 = 2` (`false`), matching a pure non-special-cased definition, whereas forging `Nat.add := fun _ _ => Nat.zero` still reduces `Nat.add 2 2` to `4` via GMP (`eq0=false`, `eq4=true`). Likewise, `Nat.pred := fun _ => Nat.zero` applied to raw literal `Expr.lit (.natVal 4)` yields `0` rather than `3` in `addDeclCore` without `Init`.
2. **Forged `Nat.bitwise` with canonical `Nat.div` and `Nat.mod` still yields a zero-axiom `False` accepted by `nanoda_bin 0.4.19`, while `con-ron` rejects it (`[execution]`):** When a Lean `Init` subset exports canonical `BaseKernelPrims` (including canonical `Nat.div` and `Nat.mod`) and mutates only the innermost body of `Nat.bitwise` in-place to `Nat.zero`, **`nanoda_bin 0.4.19`** (`nat_extension: true`, `permitted_axioms: ["propext", "Classical.choice", "Quot.sound"]`, `unpermitted_axiom_hard_error: true`) accepts both the mutated environment (`567` declarations, `rc=0`) **and a zero-axiom derivation of `False` (`569` declarations, `rc=0`)** exploiting `Nat.land 12 10 = 8` (GMP) alongside `Nat.land = Nat.bitwise Bool.and` and forged `Nat.bitwise Bool.and 12 10 = 0`. Both **`con-ron --verified`** (`rc=2`, `0.213 s`) and **`con-ron --trusted`** (`rc=2`, `0.232 s`) decline the mutated stream at `def Nat.land` (`declined: application type mismatch [at def Nat.land, fold position 347]`).
3. **The full `v4.35.0` `Init` export (shared identically by `import Init` and `import Init.Prelude`) contains `4` `axiom` records—the `4`th axiom is `sorryAx`—and reconciles the exact `con-ron` vs. `nanoda_bin` declaration-count delta (`[execution]`):** Exporting `import Init` or `import Init.Prelude` via `leanexport 3.1.0` emits an identical **`6,452,983`-line** stream containing `57,920` declaration records (`41,920` `thm`, `15,144` `def`, `604` `inductive`, `244` `opaque`, `4` `quot`, and **`4` `axiom`**: `Classical.choice`, `propext`, `Quot.sound`, and **`sorryAx`**). Both `con-ron` and `nanoda_bin` check the exact same declarations: `con-ron` counts NDJSON declaration records (`458` on `37`-root `BaseKernelPrims`, `57,920` on `Init`), whereas `nanoda_bin` counts individual Environment entries after expanding `inductive` blocks into types + constructors + recursors (`458 + 100 = 558` on `BaseKernelPrims`; `57,920 + 1,429 = 59,349` on `Init`).
4. **Multi-threaded worker stacks in `nanoda_bin 0.4.19` ignore `ulimit -s` at `num_threads > 1` (`[execution]`):** On synthetic unary `MyNat.s^N(MyNat.z)` application chains (`N = 2,000..120,000`), `nanoda_bin` (`j=1`) succeeds up to `N = 30,000` under default `8 MiB` stack (`0.025 s`), overflows at **`N = 50,000` (`rc=-6` SIGABRT)** under `8 MiB`, and passes `N = 50,000`, `80,000`, and `120,000` (`0.087 s`) under `ulimit -s 65536` (`64 MiB`). However, with `num_threads = 4`, **`nanoda_bin` still crashes with `rc=-6` stack overflow inside `thread_0`/`thread_1`/`thread_2` at `N = 80,000` and `N = 120,000` even under `ulimit -s 65536`**.
5. **`con-ron` avoids OS stack overflow via heap iteration and fails closed on bounded fuel (`[execution]`):** `con-ron --verified --jobs=4` checks `N = 80,000` cleanly under default `8 MiB` OS stack (`0.128 s`, `rc=0`) and at `N = 120,000` fails **closed** with exit code `3` (`con-ron: error: fuel exhausted: annotate [at def deepVal, fold position 14]`), never aborting with `SIGABRT`.

## Applicability

- **Examined subjects:** Lean `v4.35.0` (`eb6cafb7290e8bd5f2937522d8d804f58f02bafc`), its bundled `leanexport 3.1.0`, `con-ron`, and `nanoda_bin 0.4.19` (`ammkrn/nanoda_lib`) binaries running on Linux `x86_64`.
- **Signature note (`Environment.addDeclCore` in `v4.35.0`):** Calling `Lean.Environment.addDeclCore` from Lean `v4.35.0` meta code takes `(env : Environment) (maxHeartbeats : USize) (opt2 : USize) (decl : Declaration) (cancelTk? : Option IO.CancelToken) (doCheck := true)`.
- **Export ordering/contiguity requirements in `nanoda_bin 0.4.19`:** `nanoda_bin` strictly requires contiguous zero-based `"ie"` and `"in"` IDs in `lean4export 3.1.0` NDJSON and panics (`src/parser.rs:120`, `"Attempted to insert duplicate Expr"`) if two distinct `"ie"` indices encode structurally identical expressions; structural DAG deduplication and in-place mutation preserve parser validity for negative controls.

## Findings

### 1. Kernel Reduction Boundary for `Nat.log2`, `Nat.pred`, and `Nat.add`

Basis: `execution` (`support/probe_lean_tcb_gaps.py` — `probe_nat_log2`, executing `lean --run` against `Lean.Environment.addDeclCore 0 0`).

In an empty kernel environment defining only `Eq`, `Eq.refl`, `Nat`, `Nat.zero`, `Nat.succ`, and a single forged definition returning `Nat.zero`:

| Forged Symbol | Test Equation | Forged Value RHS | `addDeclCore` Accepted? | Interpretation |
| :--- | :--- | :--- | :--- | :--- |
| `Nat.log2` (`Nat → Nat`) | `Nat.log2 4 = 0` | `Nat.zero` | **`true`** (`eq0=true`) | Reduced via definition (`fun _ => 0`), not GMP `log2` |
| `Nat.log2` (`Nat → Nat`) | `Nat.log2 4 = 2` | `Nat.zero` | **`false`** (`eq2=false`) | Confirms zero kernel acceleration for `Nat.log2` in `v4.35.0` |
| `Nat.pred` (`Nat → Nat`) | `Nat.pred 4 = 0` | `Nat.zero` | **`true`** (`eq0=true`) | On `.lit (.natVal 4)`, `Nat.pred` unfolds normally |
| `Nat.pred` (`Nat → Nat`) | `Nat.pred 4 = 3` | `Nat.zero` | **`false`** (`eq3=false`) | Confirms no fast-path literal reduction on shadowed `Nat.pred` |
| `Nat.add` (`Nat → Nat → Nat`) | `Nat.add 2 2 = 0` | `Nat.zero` | **`false`** (`eq0=false`) | Control: kernel bypasses definition and uses GMP `+` |
| `Nat.add` (`Nat → Nat → Nat`) | `Nat.add 2 2 = 4` | `Nat.zero` | **`true`** (`eq4=true`) | Control: GMP hijacks `Nat.add` purely by `Name` |

This resolves any ambiguity about `Nat.log2` in Lean `v4.35.0`: `Nat.log2` has zero special-cased kernel reduction (`@[extern]` / normal Lean body only) and does not belong in the kernel-primitive pin root set, whereas `Nat.pred` remains included transitively via `Nat.sub` and `BaseKernelPrims`.

### 2. Full `Init` / `Init.Prelude` Axiom Census and Declaration-Count Reconciliation

Basis: `execution` (`support/probe_lean_tcb_gaps.py` — `probe_init_and_prelude`).

Compiling standalone modules importing either `import Init` or `import Init.Prelude` and exporting them with `leanexport 3.1.0` produces identical streams (`6,452,983` NDJSON lines). Counting declaration records versus `nanoda_bin`'s per-entry Environment total reconciles the exact difference between checkers:

| Exported Scope | NDJSON Lines | `inductive` | `quot` | `axiom` | `def` | `thm` | `opaque` | Sum (`con-ron`) | `nanoda_bin` Checked | Delta (`+ctors/+recs`) | Axioms Present |
| :--- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | :--- |
| **`BaseKernelPrims` (`37` roots)** | `17,916` | `48` | `4` | `3` | `268` | `135` | `0` | **`458`** | **`558`** | **`+100`** | `propext`, `Classical.choice`, `Quot.sound` |
| **Full `Init` (`import Init`)** | `6,452,983` | `604` | `4` | `4` | `15,144` | `41,920` | `244` | **`57,920`** | **`59,349`** | **`+1,429`** | `Classical.choice`, `propext`, `Quot.sound`, **`sorryAx`** |
| **`import Init.Prelude`** | `6,452,983` | `604` | `4` | `4` | `15,144` | `41,920` | `244` | **`57,920`** | **`59,349`** | **`+1,429`** | Same (`Init.Prelude` pulls all `6,452,983` lines) |

Multi-threaded wall-clock scaling on the full `57,920`-record `Init` NDJSON stream (Linux `x86_64`):

| Threads / `--jobs` | `con-ron --trusted` (`57,920` decls) | `con-ron` Speedup vs `j=1` | `nanoda_bin 0.4.19` (`unpermitted_axiom_hard_error: false`) | `nanoda_bin` Speedup vs `j=1` |
| :---: | ---: | ---: | ---: | ---: |
| `1` | `35.525 s` | `1.00x` | `41.311 s` | `1.00x` |
| `4` | `12.098 s` | `2.94x` | `12.833 s` | `3.22x` |
| `8` | `8.146 s` | `4.36x` | `8.656 s` | `4.77x` |

Note that `con-ron --verified` refuses full `Init` unless `sorryAx` is stripped because `sorryAx` is explicitly declared in `Init`; subsets exported via `leanexport <Module> -- <targets...>` exclude `sorryAx` automatically when target theorems do not depend on it.

### 3. Forged `Nat.bitwise` with Canonical `Nat.div`/`Nat.mod`: `con-ron` vs. `nanoda_bin`

Basis: `execution` (`support/probe_lean_tcb_gaps.py` — `probe_forged_bitwise`).

Prior reports observed `con-ron --verified` failing with `unsupported Nat.div/mod env` on synthetic minimal streams omitting `Nat.div`/`Nat.mod`. Testing against a complete `37`-root `BaseKernelPrims` export (which includes canonical `Nat.div` and `Nat.mod` and passes `con-ron --verified` cleanly on baseline `467` declarations in `0.34 s`):

- **Mutation:** Replace only the innermost body of `Nat.bitwise`'s triple lambda (`(f : Bool → Bool → Bool) (m n : Nat) => ...`) in-place with `Const Nat.zero` (zero `inductive`/`Nat.div`/`Nat.mod` mutations, preserving all contiguous `"ie"` IDs). Construct `bw_eq_0 : Nat.bitwise Bool.and 12 10 = 0 := rfl` and `boom_false : False` from canonical `Nat.land 12 10 = 8` (`isZeroProp 8 = True`) and `∀ x y, Nat.land x y = Nat.bitwise Bool.and x y`.

| Stream Variant | `con-ron --verified` (`j=1`) | `con-ron --trusted` (`j=1`) | `nanoda_bin 0.4.19` (`nat_extension: true`, 3 std axioms, `hard_error: true`) |
| :--- | :--- | :--- | :--- |
| **Unmutated baseline (`BaseKernelPrims` + `BwClean` lemmas)** | **`rc=0`** (`467` decls) | **`rc=0`** (`467` decls) | **`rc=0`** (`567` entries) |
| **In-place forged `Nat.bitwise` only** | **`rc=2`** (`declined: application type mismatch [at def Nat.land, fold position 347]`, `0.197 s`) | **`rc=2`** (`declined: application type mismatch [at def Nat.land, fold position 347]`, `0.196 s`) | **`rc=0`** (**ACCEPTED `567` entries!**) |
| **In-place forged `Nat.bitwise` + zero-axiom `boom_false : False`** | **`rc=2`** (`declined` at `def Nat.land`, `0.213 s`) | **`rc=2`** (`declined` at `def Nat.land`, `0.232 s`) | **`rc=0`** (**ACCEPTED `569` entries including `boom_false : False`!**) |

`con-ron` detects and rejects forged `Nat.bitwise` cleanly even when canonical `Nat.div` and `Nat.mod` are supplied, whereas `nanoda_bin 0.4.19` relies solely on trusting the exported `Nat.bitwise` definition and admits an uninhabited `False` theorem with zero disallowed axioms unless `BaseKernelPrims` (including `Nat.bitwise` and its transitive closure) is externally pinned.

### 4. Stack-Overflow Boundaries Under Single- vs. Multi-Threaded Execution

Basis: `execution` (`support/probe_lean_tcb_gaps.py` — `probe_deep_stack`).

Evaluating synthetic deeply nested constructor terms `MyNat.s^D(MyNat.z)` (`prelude` + `inductive MyNat` + single `def deepVal`) across stack limits (`default` `8 MiB` vs. `RLIMIT_STACK = 64 MiB`):

| Nesting Depth `D` | `nanoda` (`8M`, `j=1`) | `nanoda` (`8M`, `j=4`) | `nanoda` (`64M`, `j=1`) | `nanoda` (`64M`, `j=4`) | `con-ron --verified -j4` (`8M` & `64M`) |
| ---: | :--- | :--- | :--- | :--- | :--- |
| `2,000` | `rc=0` (`0.006 s`) | `rc=0` (`0.005 s`) | `rc=0` (`0.005 s`) | `rc=0` (`0.005 s`) | `rc=0` (`0.047 s`) |
| `6,000` | `rc=0` (`0.008 s`) | `rc=0` (`0.008 s`) | `rc=0` (`0.008 s`) | `rc=0` (`0.008 s`) | `rc=0` (`0.054 s`) |
| `12,000` | `rc=0` (`0.012 s`) | `rc=0` (`0.012 s`) | `rc=0` (`0.012 s`) | `rc=0` (`0.012 s`) | `rc=0` (`0.059 s`) |
| `30,000` | `rc=0` (`0.025 s`) | `rc=0` (`0.024 s`) | `rc=0` (`0.024 s`) | `rc=0` (`0.025 s`) | `rc=0` (`0.079 s`) |
| `50,000` | **`rc=-6` (`SIGABRT` `main` stack overflow)** | `rc=0` (`0.038 s`) | `rc=0` (`0.038 s`) | `rc=0` (`0.037 s`) | `rc=0` (`0.101 s`) |
| `80,000` | **`rc=-6` (`SIGABRT` `main`)** | **`rc=-6` (`SIGABRT` `thread_0`)** | `rc=0` (`0.058 s`) | **`rc=-6` (`SIGABRT` `thread_2`)** | **`rc=0` (`0.128 s`)** |
| `120,000` | **`rc=-6` (`SIGABRT` `main`)** | **`rc=-6` (`SIGABRT` `thread_2`)** | `rc=0` (`0.087 s`) | **`rc=-6` (`SIGABRT` `thread_1`)** | **`rc=3` (fail-closed `fuel exhausted: annotate`)** |

**Operational takeaway:** In `nanoda_bin 0.4.19`, `ulimit -s 64M` rescues `num_threads = 1` (which runs on the main thread and inherits `RLIMIT_STACK`) but **does not rescue `num_threads > 1`**, because spawned worker threads use a fixed OS thread stack (`thread_0`/`thread_1`/`thread_2` abort at `D = 80,000` even when `RLIMIT_STACK = 64 MiB`). Conversely, `con-ron` uses heap allocation (`D = 80,000` succeeds under `8 MiB`) and fails closed cleanly with exit code `3` when annotation fuel runs out near `D ~ 100,000–120,000`.

## Boundaries

- **Other `Nat.*` kernel primitives:** `Nat.log2`, `Nat.pred`, and control `Nat.add` were directly tested here via `Environment.addDeclCore 0 0`; the remaining `13` GMP binary `Nat.*` primitives (`sub`, `mul`, `pow`, `gcd`, `div`, `mod`, `beq`, `ble`, `land`, `lor`, `xor`, `shiftLeft`, `shiftRight`) were tested in earlier sibling kernel-shadowing probes (`Nat.add` used as positive control here).
- **Exact `con-ron` annotation fuel cap:** Checked at discrete depths `80,000` (`rc=0`) and `120,000` (`rc=3` `fuel exhausted: annotate`); the exact integer transition point between `80,000` and `120,000` was not bisected.
- **Unmodified `nanoda_lib` versions beyond `0.4.19`:** Unknown whether upstream revisions newer than `0.4.19` check `Nat.bitwise` equivalence or replace worker-thread OS recursion with iterative traversal.

## Evidence

- Preserved standalone verification script (`2026-12-11`):
  - [`support/probe_lean_tcb_gaps.py`](support/probe_lean_tcb_gaps.py) — self-contained runner executing all four probes (`probe_nat_log2`, `probe_init_and_prelude` on `1/4/8` threads, `probe_forged_bitwise` with `con-ron` vs. `nanoda_bin` zero-axiom `boom_false`, and `probe_deep_stack` across `2,000..120,000` under `8 MiB` and `64 MiB` `RLIMIT_STACK`).
- Local execution environment (`2026-12-11`, Linux `7.1.6` `x86_64`):
  - `leanprover/lean4` `v4.35.0` (`eb6cafb7290e8bd5f2937522d8d804f58f02bafc`, `bin/lean` SHA-256 `bf8d54e4714cc4b03d3f6bb34c83b7202b87e49c8bfcbff6895c085bb90ceb38`).
  - `leanexport 3.1.0` (SHA-256 `f6a6483d518a11b323c28b9bac176d2220df0e9fc3230833815db9586669c074`).
  - `con-ron` (SHA-256 `60f4ca9fb9436c323789fa49aae33af6dcd1b9b54b43a66b461779ce79fd8eec`).
  - `nanoda_bin 0.4.19` (SHA-256 `cbf13950fc4a48f635a0beceeb5ed32dd82568b870cfd081b6391c1f2cf02ba5`).

## Revalidation

Run the standalone probe suite against any Lean `v4.35.0+` toolchain bin directory containing `lean`, `leanexport`, `con-ron`, and `nanoda_bin`:

```bash
python3 -B reports/lean4-v435-nat-log2-bitwise-forged-false-init-axioms-and-checker-stack-limits/support/probe_lean_tcb_gaps.py \
  --toolchain-bin /path/to/lean-v4.35.0/bin \
  --json-out /tmp/reval_lean_tcb_gaps.json
```

Omit `--skip-full-init` (default) to include the full `6.45M`-line `Init` multi-thread benchmark (`~90 s`), or pass `--skip-full-init` for the fast `< 5 s` run covering `Nat.log2`, forged `Nat.bitwise`, and deep-stack stack-limit bounds.
