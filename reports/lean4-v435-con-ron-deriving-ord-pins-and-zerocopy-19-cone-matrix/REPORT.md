# Lean 4 (`v4.35.0`) `con-ron` `deriving Ord` / `PINS_TEXT` Environment-Guard Root Cause, Attribute/DAG Audit, and Complete `19/19` `google/zerocopy` Proof-Cone Verification Matrix

## Summary

Source analysis of `leanprover/con-ron` (`dd8d8218`, bundled in Lean `v4.35.0`, and `master` `cc268a98`) paired with Lean `v4.35.0` `Init` inspection, a `37`-case `deriving`/primitive probe, a `7`-case runtime-attribute and `15`-case adversarial/DAG-bomb differential suite, and the full `19/19` real `google/zerocopy@d633d6be` proof-cone matrix establishes four results:

1. **Exact root cause of `con-ron --verified` `declined: unsupported Nat.div/mod environment [at def Nat.land]` (`rc=2`) — a missing syntactic prerequisite (`Nat.mul` or `Nat.sub`/`Nat.ble`), not pin drift and not specific to `deriving Ord`:** In Lean `v4.35.0` (`Init/Data/Nat/Bitwise/Basic.lean:27-42,50-66,156-157`), `Nat.bitwise` computes `2 * r` as `r + r` without ever referencing `Nat.mul`, and Lean's match compiler emits `Nat.hasNotBit` (`Nat.land 1 (Nat.shiftRight m n) ≠ 1`) for multi-case/wildcard pattern matchers (`Ordering.then.match_1` in `deriving Ord` on structures, `*.beq.match_1` in `deriving BEq` on recursive inductives, and plain user `match` arms with `_ =>`). When `leanexport <Mod> -- <target>` trims the stream to `<target>`'s transitive syntactic closure, `Nat.mul` is omitted, causing `con-ron`'s pre-pin guard `div_mod_env_guard` -> `nat_op_deps(Nat.land)` (`core.rs:2600-2606` in `dd8d8218`; `3529-3535` in `cc268a98`) to fail **before** consulting `PINS_TEXT` (which requires `Nat.mul` for its characteristic equation `2 * ((x/2) &&& (y/2)) + ...`). The identical mechanism hits `Nat.lor`, `Nat.xor` (missing `Nat.mul`), and `Nat.shiftLeft` (defined structurally via `2 * n` without `Nat.sub` or `Nat.ble`, whereas `nat_op_deps(Nat.shiftLeft)` requires both). Passing **`Nat.mul`** (for `land`/`lor`/`xor`/matchers) or **`Nat.sub Nat.ble`** (for `shiftLeft`) as extra `leanexport` targets — in **either** argument order, because `con-ron`'s `hoist_nat_op_ground` automatically hoists present declarations ahead of pinned `Nat` ops — turns every declined case (`7/7`) into **`rc=0`** on both `dd8d8218` and `cc268a98` (`[source]` + `[execution]`).
2. **Runtime codegen attributes (`@[implemented_by]`, `@[csimp]`, `@[extern]`) are `100%` invisible in `lean4export 3.1.0` NDJSON, `partial def` exports as safe `opaque`, and all four checkers survive `2^60`-node shared-DAG bombs in `7–63 ms`:** Inspecting exported NDJSON confirms zero occurrences of `implemented_by`, `implTarget`, `csimp`, `extern`, or C symbol names; `partial def` is elaborated by Lean into `{"opaque": {"isUnsafe": false, ...}}` (passing all checkers at `rc=0`). On crafted adversarial streams, all four checkers (`con-ron dd8d8218`, `con-ron cc268a98`, `nanoda_bin 0.4.19`, `leanchecker --from-export`) reject non-positive `Bad : (Bad → MyFalse) → Bad` and `Prop`-field projection attempting `MyFalse` (`con-ron`/`leanchecker`: `rc=1`; `nanoda_bin`: panic `rc=101`), and verify `2^60`-node binary DAGs across opaque `app`, reducible `app`, nested `letE`, forced zeta equality, beta-redex chains, and delta-def chains — plus reject a `2^30` single-rightmost-leaf mismatch — in **`0.006–0.373 s`** with flat RSS (`[execution]`).
3. **Complete `19/19` real `google/zerocopy@d633d6be` proof-cone matrix on Lean `v4.35.0`: `18/18` compiled cones (`293.22 MiB` NDJSON, `38,758` decls) pass `con-ron --verified` (`dd8d8218` & `cc268a98`) and `leanchecker --from-export` (`rc=0`), while `nanoda_bin 0.4.19` crashes with stack overflow on `5/18` (`27.8%`) and `1/19` (`05_layout_add_scaled_metadata`) hits a Lean `v4.34.1 -> v4.35.0` kernel recursion regression:**
   - Across all `18` unmodified cones that elaborate on Lean `v4.35.0`, `con-ron@dd8d8218 --verified --jobs=1` passes `18/18` in **`103.19 s`** total (`123.6–547.9 MiB` RSS), `con-ron@dd8d8218 --verified` (default `-j` = `16` workers on a 96-core host) passes `18/18` in **`27.49 s`** (`3.75x` faster, up to `7.03x` on `10_byteorder_endian_wrappers`, **but spikes peak RSS to `4,920.4 MiB` and `VmPeak` to `25.1 GiB`**), `con-ron@cc268a98` (`--no-default-features`, glibc, `--jobs=1`) passes `18/18` in **`31.37 s`** (`3.29x` faster single-threaded than `dd8d8218` at only `44.7–183.6 MiB` RSS!), and `leanchecker --from-export` (`addDeclCore` replay) passes `18/18` in **`155.27 s`** (`130.7–733.0 MiB` RSS, `3,371–3,435 MiB` `VmPeak`).
   - **`nanoda_bin 0.4.19` crashes with `fatal runtime error: stack overflow, aborting`** (`SIGABRT`, `rc=-6`; `SIGSEGV`, `exit 139` under `bwrap`) on all `5` late Profile v2 units (`16`, `17`, `18`, `19`, `29`), even with `RUST_MIN_STACK=256 MiB` or `ulimit -s 32768 KB`, and times out (`> 60 s`) at `ulimit -s 65536 KB` on `16` (`[execution]`).
   - **`05_layout_add_scaled_metadata` (`1/19`)** passes cleanly (`rc=0`, axioms `["propext"]`) on `zerocopy`'s pinned Lean `v4.34.1`, but fails Lean `v4.35.0` kernel checking prior to export with `(kernel) deep recursion detected` at `Anneal/MirTotal/Ops.lean:1874` (`decodeValComp_eq`) and `Anneal/MirTotal/StepCore.lean:686,2265` (`evalRvalueBy_eq`, `evalCallTerminatorBy_eq`) (`[execution]`).

## Applicability

- **Examined subjects and relationships:**
  - `leanprover/lean4` `v4.35.0` (`eb6cafb7290e8bd5f2937522d8d804f58f02bafc`: `lean`, `leanexport 3.1.0`, `leanchecker`, bundled `con-ron`, bundled `nanoda_bin 0.4.19`) compared with `leanprover/lean4` `v4.34.1` (`5045d0056413266e57c625dcd7c365b10e377c52`, pinned by `google/zerocopy@d633d6be`'s `anneal` harness).
  - `leanprover/con-ron@dd8d8218892c871276b1e569d3decbb368bba1b6` (Lean `v4.35.0` bundled binary, built with `mimalloc`) compared directly against upstream `master` `leanprover/con-ron@cc268a983e189e86385df0c671c4c494a9bf8eb8` (built from source with `--no-default-features`, glibc `malloc`, `[profile.release]` `overflow-checks = true`, `lto = "fat"`).
  - `ammkrn/nanoda_lib@3a2407216ee84a75f9e1aead6803d0578be06ae7` (`nanoda_bin 0.4.19`, bundled in Lean `v4.35.0`), invoked with `permitted_axioms: ["propext", "Classical.choice", "Quot.sound"]` and `unpermitted_axiom_hard_error: true`.
  - All `19` real proof packages under `zerocopy/proofs/` in `google/zerocopy@d633d6be90c9699564b24e856b1d51b4bcbe8f47` (`v0.8.66`), targeting `Proof.verify` on `x86_64-unknown-linux-gnu` Linux (`96` hardware threads, so `con-ron` default `--jobs` = `min(96, 16) = 16`).
- **Relation to prior corpus reports:** Builds directly on `lean4-v435-con-ron-vs-nanoda-completeness-soundness-and-adversarial-export-audit` (20-feature matrix and 23-case adversarial parser/axiom audit), `con-ron-musl-overflow-checks-parser-differentials-and-proof-holes` (from-source reproducibility, `musl` scaling, 52-case parser differentials, and Lean proof-hole audit, which sampled `4` `zerocopy` cones), and `zerocopy-real-scale-mir-ndjson-and-external-lean-checker-scaling` (synthetic-replica MIR-body scaling). This report resolves the `deriving Ord` / `PINS_TEXT` `Nat.div/mod` decline root cause, audits runtime codegen attributes and `2^60` shared-DAG bombs, and supplies the complete `19/19` real `google/zerocopy` proof-cone verification matrix.

## Findings

### 1. Root Cause of `con-ron --verified` `deriving Ord` / `Nat.land` / `Nat.shiftLeft` Declines and `PINS_TEXT` Contract

Basis: `source` (`con-ron@dd8d8218`, `con-ron@cc268a98`, `lean4@eb6cafb7`) + `execution` (`support/probe_deriving_nat_and_pins.py`, `support/repro_deriving_ord_and_match_hasnotbit.lean`).

#### Exact Source Mechanism (`div_mod_env_guard` vs. `PINS_TEXT` Pin Loop vs. `hoist_nat_op_ground`)

In both `con-ron@dd8d8218` and `master` `con-ron@cc268a98`, checking any of the eight pin-certified `Nat` operations (`Nat.div`, `Nat.mod`, `Nat.gcd`, `Nat.land`, `Nat.lor`, `Nat.xor`, `Nat.shiftLeft`, `Nat.shiftRight`) runs two strictly ordered gates inside `check_div_mod_pin` (`dd8d8218`: `crates/con-ron-core/src/arena/decl_check.rs:2576-2633`; `cc268a98`: `decl_check.rs:4240-4275`):

1. **Gate 1 — Environment prerequisite guard (`div_mod_env_guard`, `dd8d8218`: `decl_check.rs:2067-2096`; `cc268a98`: `decl_check.rs:2195-2220`):**
   Calls `nat_op_guard` (`dd8d8218`: `core.rs:3123-3158`; `cc268a98`: `core.rs:4135-4169`), which calls `nat_op_deps_stored` over the hardcoded dependency table `nat_op_deps` (`dd8d8218`: `core.rs:2563-2637`; `cc268a98`: `core.rs:3492-3566`), plus checks pinned `Eq` and `Bool.{true,false} : Bool`. If **any** operation in `nat_op_deps(c)` is missing from the environment when `def c` is installed, `check_div_mod_pin` immediately returns:
   `con-ron: declined: unsupported Nat.div/mod environment [at def <c>]` (`M_DIVMOD_ENV`, `rc=2`) **without ever consulting `PINS_TEXT`**.
2. **Gate 2 — Pin-variant matching (`check_div_mod_pin_loop`, `dd8d8218`: `decl_check.rs:2442-2475`; `cc268a98`: `decl_check.rs:2704-2736`):**
   Tries each toolchain variant `S` in `kernel::pins_text::PINS_TEXT` (`3` variants in `dd8d8218`: `nightly-2026-09-10`, `v4.33.0`, `v4.34.0-rc2`; `4` variants in `cc268a98`, adding `nightly-2026-11-16`). Each variant supplies pinned defining expressions and characteristic-equation proof certificates (`cert_land`, `cert_lor`, `cert_xor`, `cert_shift_left`, etc., `dd8d8218`: `decl_check.rs:1483-1767`). If Gate 1 passes but no variant matches `isDefEq` + certificates, `con-ron` returns the **distinct** error:
   `con-ron: declined: unsupported Nat.div/mod spelling: no pin variant matched [at def <c>]` (`M_DIVMOD_NO_VARIANT`, `rc=2`). Passing `--no-pins` empirically confirms this separation: `Nat.div` declines with `no pin variant matched` (`rc=2`), whereas structural `Nat.add` (certified directly by `natOpEquations`, not `PINS_TEXT`) still passes (`rc=0`).
3. **Why order is NOT the culprit, but omission IS (`hoist_nat_op_ground`):**
   `con-ron`'s preparation stage `prepare::prepare_d` runs `frontend::nat_op_ground::hoist_nat_op_ground` (`dd8d8218`: `frontend/nat_op_ground.rs:1-17,631`, `bin/con-ron.rs:457-474`; `cc268a98`: `nat_op_ground.rs:652`, `std_io.rs:256,657-660`). If a required `nat_op_deps` declaration appears *anywhere* later in the stream, `con-ron` automatically hoists it and its dependencies ahead of the pinned `Nat` op (printing `con-ron: 2 declarations hoisted ahead of the pinned Nat operations they ground: Nat.mul._f, Nat.mul`). However, `con-ron`'s built-in prelude synthesizes only the `7` basis inductives (`Eq`, `Nat`, `Empty`, `False`, `Quot`, `Bool`, `And`) — never `Nat.mul`, `Nat.sub`, or `Nat.ble`. Therefore, when `leanexport <Mod> -- <target>` prunes away a `nat_op_deps` symbol that is outside `<target>`'s syntactic transitive closure, `hoist_nat_op_ground` has nothing to hoist and Gate 1 declines.

#### Exact Gap Between Lean `v4.35.0` Syntactic Closures and `con-ron`'s `nat_op_deps`

| `Nat` Op (`c`) | `con-ron` `nat_op_deps(c)` (`core.rs`) | Lean `v4.35.0` Syntactic Closure (`Init/Data/Nat/Bitwise/Basic.lean`) | Missing from Trimmed Export | Isolated `leanexport -- t` Verdict (`dd8d` & `cc268`) | Minimal Exporter Fix (`rc=0`, both revs) |
| :--- | :--- | :--- | :--- | :--- | :--- |
| `Nat.div` | `pred, sub, ble, div` | Uses `pred`, `sub`, `ble` | None | `rc=0` (`137` decls) | — |
| `Nat.mod` | `pred, sub, ble, mod` | Uses `pred`, `sub`, `ble` | None | `rc=0` (`141` decls) | — |
| `Nat.gcd` | `ble, mod, gcd` | Uses `ble`, `mod` | None | `rc=0` (`213` decls) | — |
| `Nat.land` | `add, mul, ble, div, mod, land` | `bitwise and` (`Bitwise/Basic.lean:39,41` computes `r+r`, never `Nat.mul`!) | **`Nat.mul`** | **`rc=2`** (`at def Nat.land`) | `-- Nat.mul t` (or `-- t Nat.mul`, `318` decls) |
| `Nat.lor` | `add, sub, mul, ble, div, mod, lor` | `bitwise or` (pulls `sub` via `div`, never `Nat.mul`) | **`Nat.mul`** | **`rc=2`** (`at def Nat.lor`) | `-- Nat.mul t` (`319` decls) |
| `Nat.xor` | `add, mul, ble, div, mod, xor` | `bitwise bne` (never `Nat.mul`) | **`Nat.mul`** | **`rc=2`** (`at def Nat.xor`) | `-- Nat.mul t` (`322` decls) |
| `Nat.shiftLeft` | `sub, mul, ble, shiftLeft` | Structural recursion `shiftLeft (2*n) m` (`Bitwise/Basic.lean:79-81`: uses `add`, `mul`; never `sub` or `ble`!) | **`Nat.sub`, `Nat.ble`** | **`rc=2`** (`at def Nat.shiftLeft`) | `-- Nat.sub Nat.ble t` (or `-- t Nat.sub Nat.ble`, `39` decls; either alone still `rc=2`) |
| `Nat.shiftRight` | `sub, ble, div, shiftRight` | `shiftRight n m / 2` (pulls `div`, which pulls `sub`, `ble`) | None | `rc=0` (`146` decls) | — |
| `Nat.pow`, `beq`, `ble`, `add`, `sub`, `mul`, `pred` | Structural subsets | All syntactic deps present | None | `rc=0` (all `7/7`) | — |

#### Complete `deriving` Matrix (Enum, Structure, Recursive Inductive) + Non-`deriving` Wildcard `match`

Both `con-ron@dd8d8218` and `con-ron@cc268a98` returned identical verdicts across all `22` cases (`support/probe_deriving_nat_and_pins.py`):

| Clause / Pattern | Enum (`3` ctors) | Structure (`x : Nat; y : Bool`) | Recursive Inductive (`MyTree`) | Why Declined / Accepted |
| :--- | :--- | :--- | :--- | :--- |
| `deriving Repr` | `rc=0` (`4` d) | `rc=0` (`344` d) | `rc=0` (`347` d) | `Repr` pulls `Nat.mul` via formatting / `Nat.toDigits` |
| `deriving BEq` | `rc=0` (`48` d) | `rc=0` (`59` d) | **`rc=2` -> `rc=0` w/ `Nat.mul`** (`337` d) | Chain: `t -> instBEqMyTree -> instBEqMyTree.beq -> ...beq.match_1 -> Nat.hasNotBit -> Nat.land` (omits `Nat.mul`) |
| `deriving DecidableEq` | `rc=0` (`59` d) | `rc=0` (`66` d) | `rc=0` (`69` d) | Structural `casesOn`/`noConfusion`, no `Nat.hasNotBit` |
| `deriving Inhabited` | `rc=0` (`8` d) | `rc=0` (`16` d) | `rc=0` (`13` d) | Direct constructor term |
| `deriving Ord` | `rc=0` (`113` d) | **`rc=2` -> `rc=0` w/ `Nat.mul`** (`341` d) | `rc=0` (`17` d; `instOrdMyTree.ord` is `opaque`!) | Struct chain: `t -> instOrdMyStruct -> ...ord -> Ordering.then -> Ordering.then.match_1 -> Nat.hasNotBit -> Nat.land` (omits `Nat.mul`). Recursive `deriving Ord` elaborates `ord` as `partial` (`opaque`, `isUnsafe: false`, non-reducing on `rfl`, `10` decls) |
| `deriving Hashable` | `rc=0` (`218` d) | `rc=0` (`235` d) | `rc=0` (`237` d) | `mixHash` pulls `UInt64.mul` -> `Nat.mul` |
| `deriving Nonempty` | `rc=0` (`5` d) | `rc=0` (`16` d) | `rc=0` (`13` d) | `Nonempty.intro` witness |
| **Plain wildcard `match` (no `deriving`)** | **`rc=2` -> `rc=0` w/ `Nat.mul`** (`328` d) | — | — | `5`-variant `Color` enum with `\| .r => true \| .y => true \| _ => false` triggers `Nat.hasNotBit -> Nat.land` without `Nat.mul` |

**Actionable exporter rule:** Any `leanexport <Mod> -- <targets>` driver targeting `con-ron --verified` on trimmed cones should unconditionally append `Nat.mul Nat.sub Nat.ble` (or the full ground set `Nat.pred Nat.add Nat.sub Nat.mul Nat.ble Nat.div Nat.mod`) whenever `Init` is imported; `con-ron`'s `hoist_nat_op_ground` guarantees order independence regardless of CLI position.

---

### 2. Runtime Codegen Attributes (`opaque`, `partial`, `@[implemented_by]`, `@[csimp]`, `@[extern]`) and Adversarial NDJSON / `2^60` Shared-DAG Bombs

Basis: `execution` (`support/probe_attrs_and_adversarial_dags.py`).

#### Part A: Export Visibility & Multi-Checker Verdicts on Codegen / Abstraction Features

| Lean `v4.35.0` Construct | Exported NDJSON Record Kind & Flags | Runtime Attr Tokens in NDJSON? | `con-ron` (`dd8d` / `cc268`) | `nanoda_bin 0.4.19` | `leanchecker` (`--from-export` / `.olean`) |
| :--- | :--- | :--- | :--- | :--- | :--- |
| `opaque myOpaque : Nat := 42` | `opaque` (`isUnsafe: false`, body `42` typechecked) | None (`[]`) | `rc=0` / `rc=0` | `rc=0` | `rc=0` / `rc=0` |
| `opaque myOpaqueInhab : Nat` | `opaque` (`isUnsafe: false`, body `Inhabited.default`) | None (`[]`) | `rc=0` / `rc=0` | `rc=0` | `rc=0` / `rc=0` |
| `partial def myPartial (n : Nat) : Nat := myPartial (n+1)` | **`opaque` (`isUnsafe: false`, body `Inhabited.default`)** — Lean erases the non-terminating body to a separate unexported `unsafe` def! | None (`[]`) | `rc=0` / `rc=0` | `rc=0` | `rc=0` / `rc=0` |
| `@[implemented_by implTarget] def origFn := n` | `def` (`safety: "safe"`, body `n`) | **0 tokens** (`implemented_by`, `implTarget` absent!) | `rc=0` / `rc=0` | `rc=0` | `rc=0` / `rc=0` |
| `@[csimp] theorem f1_eq_f2 : @f1 = @f2` | `thm` (ordinary theorem) | **0 tokens** (`csimp` absent!) | `rc=0` / `rc=0` | `rc=0` | `rc=0` / `rc=0` |
| `@[extern "my_c_func"] def extFn := n + 1` | `def` (`safety: "safe"`, body `n + 1`) | **0 tokens** (`extern`, `my_c_func` absent!) | `rc=0` / `rc=0` | `rc=0` | `rc=0` / `rc=0` |
| `@[extern "my_c_opaque"] opaque extOpaque : Nat -> Nat` | `opaque` (`isUnsafe: false`) | **0 tokens** (`extern`, `my_c_opaque` absent!) | `rc=0` / `rc=0` | `rc=0` | `rc=0` / `rc=0` |

**Implication for external auditors:** Because `lean4export 3.1.0` strips all compiler attributes (`@[implemented_by]`, `@[csimp]`, `@[extern]`) and erases `partial def` into a safe `opaque`, NDJSON kernel checkers prove logical consistency of the exported kernel definitions, **never** that a compiled Lean executable or `#eval` runtime obeys those definitions (consistent with the `@[csimp]` runtime-hijack finding in `lean4-v435-comparator-primitives-csimp-and-specbase-isolation`).

#### Part B: Crafted Soundness Exploits & `2^30`–`2^60` Shared-DAG Bombs (`prelude`-only base)

| Adversarial NDJSON Case | NDJSON Bytes | `con-ron@dd8d8218` (`-j1`) | `con-ron@cc268a98` (`-j1`) | `nanoda_bin 0.4.19` | `leanchecker --from-export` |
| :--- | ---: | :--- | :--- | :--- | :--- |
| `baseline_control` (`MyFalse`, `MyBool`, `MyEq`, `PropBox`) | `10,962` B | `rc=0` (`0.048 s`) | `rc=0` (`0.058 s`) | `rc=0` (`0.007 s`) | `rc=0` (`0.052 s`) |
| `nonpos_bad_to_false` (`Bad : (Bad → MyFalse) → Bad`) | `13,864` B | **`rc=1`** (`nested positivity: non positive occurrence`) | **`rc=1`** (same) | **`rc=101`** (`panic src/inductive.rs:765:25`) | **`rc=1`** (`kernel rejects`) |
| `prop_proj_attempting_false` (`unpackProp : PropBox → MyBool`, `tt_eq_ff`, `boom_false : MyFalse`) | `14,612` B | **`rc=1`** (`projection from a propositional structure must be a proposition`) | **`rc=1`** (same) | **`rc=101`** (`panic src/tc.rs:505:21: infer_proj prop`) | **`rc=1`** (`kernel rejects`) |
| `dag_opq_2p30` / `2p60` (`e_{k+1} = opqPair e_k e_k`, `2^60` logical AST) | `14.9` / `17.5 KB` | `rc=0` (`0.048 s`, `59.4 MiB`) | `rc=0` (`0.058 s`, `28.9 MiB`) | `rc=0` (`0.007 s`, `12.3 MiB`) | `rc=0` (`0.052 s`, `102.1 MiB`) |
| `dag_red_2p30` / `2p60` (`pair a b := a`, `MyEq e_60 tt := refl`) | `15.2` / `17.8 KB` | `rc=0` (`0.048 s`, `59.4 MiB`) | `rc=0` (`0.058 s`, `28.7 MiB`) | `rc=0` (`0.007 s`, `12.3 MiB`) | `rc=0` (`0.053 s`, `102.0 MiB`) |
| `dag_let_2p30` / `2p60` (`60` nested `letE` doubling `opqPair`) | `16.3` / `20.3 KB` | `rc=0` (`0.048 s`, `59.6 MiB`) | `rc=0` (`0.058 s`, `28.8 MiB`) | `rc=0` (`0.007 s`, `12.3 MiB`) | `rc=0` (`0.053 s`, `102.2 MiB`) |
| `dag_zeta_true_2p15..2p60` (`MyEq (let^60 opqPair) e_60 := refl`, forced zeta!) | `26.0 KB` (`2^60`) | `rc=0` (`0.048 s`, `59.3 MiB`) | `rc=0` (`0.058 s`, `29.1 MiB`) | `rc=0` (`0.007 s`, `12.3 MiB`) | `rc=0` (`0.058 s`, `102.1 MiB`) |
| `beta_dag_2p15..2p60` (`MyEq ((fun x => opqPair x x)^60 tt) e_60 := refl`) | `20.6 KB` (`2^60`) | `rc=0` (`0.047 s`, `59.3 MiB`) | `rc=0` (`0.057 s`, `28.7 MiB`) | `rc=0` (`0.007 s`, `12.4 MiB`) | `rc=0` (`0.053 s`, `102.1 MiB`) |
| `delta_dup_2p15..2p60` (`df_0 := tt; df_{k+1} := opqPair df_k df_k; MyEq df_60 e_60 := refl`) | `36.2 KB` (`2^60`) | `rc=0` (`0.047 s`, `59.4 MiB`) | `rc=0` (`0.057 s`, `29.2 MiB`) | `rc=0` (`0.007 s`, `13.3 MiB`) | `rc=0` (`0.052 s`, `102.1 MiB`) |
| `dag_mismatch_2p30` (`2^30` DAG with single rightmost leaf `ff` vs `tt`) | `16.5 KB` | **`rc=1`** (`0.047 s`, `59.3 MiB`) | **`rc=1`** (`0.058 s`, `29.0 MiB`) | **`rc=101`** (`0.006 s`, `13.2 MiB`) | **`rc=1`** (`0.373 s`, `116.5 MiB`) |
| `linear_app_5000` (`5,000`-deep linear `ok_id` app chain) | `240.6 KB` | `rc=0` (`0.053 s`, `72.2 MiB`) | `rc=0` (`0.062 s`, `31.8 MiB`) | `rc=0` (`0.006 s`, `13.0 MiB`) | `rc=0` (`0.057 s`, `105.6 MiB`) |

All four checkers preserve `Expr` DAG sharing and memoize `inferType`/`isDefEq` across symmetric `2^60` `app`/zeta/beta/delta DAGs (`O(depth)` time, zero RSS blowup) and cleanly reject the `2^30` rightmost-leaf mismatch in sub-second time.

---

### 3. Complete `19/19` Real `google/zerocopy@d633d6be` Proof-Cone Verification Matrix (Lean `v4.35.0`)

Basis: `execution` (`support/verify_zerocopy_19_cones.py`; every unit targets `Proof.verify`; wall times exclude wrapper scheduling and measure direct process lifetime via `os.wait4` + `5 ms` `/proc/<pid>/status` `VmPeak`/`VmHWM` sampling).

| # | `zerocopy/proofs/` Unit (`Proof.verify`) | Prof. | Decls | NDJSON Bytes | `con-ron@dd8d` `-j1` (rc / wall / RSS / VM) | `con-ron@dd8d` def `-j` (rc / wall / RSS / VM) | `con-ron@cc268` `-j1` (rc / wall / RSS / VM) | `leanchecker --from-export` (rc / wall / RSS / VM) | `nanoda_bin 0.4.19` (rc / wall / RSS) |
| -: | :--- | :---: | ---: | ---: | :--- | :--- | :--- | :--- | :--- |
| 1 | `01_usize_pointer_metadata` | v1 | `1,544` | `9,771,177` | `0` / `0.98 s` / `139 M` / `3.2 G` | `0` / `0.63 s` / `349 M` / `19.1 G` | `0` / `0.66 s` / `47 M` / `2.2 G` | `0` / `1.09 s` / `149 M` / `3.4 G` | `0` / `0.59 s` / `36 M` |
| 2 | `02_unit_pointer_metadata` | v1 | `1,558` | `14,154,368` | `0` / `1.17 s` / `158 M` / `3.2 G` | `0` / `0.66 s` / `411 M` / `19.1 G` | `0` / `0.78 s` / `55 M` / `2.2 G` | `0` / `1.38 s` / `151 M` / `3.4 G` | `0` / `0.79 s` / `50 M` |
| 3 | `03_macros_unsafe` | v1 | `1,505` | `9,533,640` | `0` / `0.78 s` / `124 M` / `3.2 G` | `0` / `0.54 s` / `321 M` / `19.1 G` | `0` / `0.60 s` / `45 M` / `2.2 G` | `0` / `0.82 s` / `131 M` / `3.4 G` | `0` / `0.42 s` / `23 M` |
| 4 | `04_substantive_and_frombytes_markers` | v1 | `1,607` | `14,353,181` | `0` / `1.64 s` / `314 M` / `3.2 G` | `0` / `1.12 s` / `471 M` / `19.1 G` | `0` / `0.86 s` / `65 M` / `2.2 G` | `0` / `2.02 s` / `287 M` / `3.4 G` | `0` / `1.29 s` / `104 M` |
| 5 | `05_layout_add_scaled_metadata` | v1 | — | — | **Blocked before export on Lean `v4.35.0`** (passes Lean `v4.34.1` `rc=0`, axioms `["propext"]`; see note below) | — | — | — | — |
| 6 | `05_sharded_tryfrombytes` | v1 | `1,967` | `17,081,882` | `0` / `4.83 s` / `190 M` / `3.2 G` | `0` / `0.95 s` / `1,026 M` / `20.1 G` | `0` / `1.51 s` / `70 M` / `2.2 G` | `0` / `6.59 s` / `181 M` / `3.4 G` | `0` / `4.20 s` / `57 M` |
| 7 | `06_byte_slice_into_byte_slice` | v2 | `2,737` | `35,614,454` | `0` / `3.08 s` / `303 M` / `3.2 G` | `0` / `1.56 s` / `505 M` / `19.1 G` | `0` / `1.85 s` / `117 M` / `2.2 G` | `0` / `4.32 s` / `207 M` / `3.3 G` | `0` / `2.36 s` / `122 M` |
| 8 | `08_byte_slice_split_at_unchecked` | v2 | `2,619` | `23,971,646` | `0` / `2.01 s` / `274 M` / `3.2 G` | `0` / `1.37 s` / `444 M` / `19.1 G` | `0` / `1.40 s` / `88 M` / `2.2 G` | `0` / `3.03 s` / `193 M` / `3.4 G` | `0` / `1.96 s` / `94 M` |
| 9 | `10_byteorder_endian_wrappers` | v1 | `2,113` | `16,182,127` | `0` / `23.77 s` / `545 M` / `3.2 G` | `0` / **`3.38 s`** / **`4,920 M`** / **`25.1 G`** | `0` / **`4.41 s`** / `184 M` / `2.2 G` | `0` / `39.26 s` / `611 M` / `3.4 G` | `0` / `27.79 s` / `287 M` |
| 10 | `11_primitive_bit_validity` | v1 | `1,947` | `16,294,554` | `0` / `7.42 s` / `317 M` / `3.2 G` | `0` / `1.52 s` / `1,606 M` / `21.1 G` | `0` / `1.99 s` / `114 M` / `2.2 G` | `0` / `11.05 s` / `413 M` / `3.4 G` | `0` / `8.16 s` / `170 M` |
| 11 | `12_nonzero_niche_bit_validity` | v1 | `2,053` | `16,476,824` | `0` / `13.30 s` / `548 M` / `3.2 G` | `0` / `2.48 s` / `2,737 M` / `22.1 G` | `0` / `2.53 s` / `147 M` / `2.2 G` | `0` / `20.91 s` / `677 M` / `3.4 G` | `0` / `14.25 s` / `306 M` |
| 12 | `13_float_str_and_atomic_bit_validity` | v1 | `2,228` | `18,758,590` | `0` / `9.26 s` / `457 M` / `3.2 G` | `0` / `2.54 s` / `1,584 M` / `19.1 G` | `0` / `2.29 s` / `111 M` / `2.2 G` | `0` / `14.36 s` / `645 M` / `3.4 G` | `0` / `9.94 s` / `234 M` |
| 13 | `14_known_layout_and_dst_layout` | v1 | `2,171` | `13,954,812` | `0` / `6.03 s` / `470 M` / `3.2 G` | `0` / `2.47 s` / `1,048 M` / `19.1 G` | `0` / `1.61 s` / `95 M` / `2.2 G` | `0` / `9.02 s` / `733 M` / `3.3 G` | `0` / `5.79 s` / `302 M` |
| 14 | `15_generic_wrapper_and_array_markers` | v1 | `2,153` | `17,665,230` | `0` / `13.38 s` / `518 M` / `3.2 G` | `0` / `2.52 s` / `2,766 M` / `21.1 G` | `0` / `3.05 s` / `173 M` / `2.2 G` | `0` / `20.58 s` / `685 M` / `3.4 G` | `0` / `14.96 s` / `306 M` |
| 15 | `16_enum_impls_and_pointer_to_metadata` | v2 | `2,554` | `14,183,484` | `0` / `2.72 s` / `169 M` / `3.2 G` | `0` / `0.94 s` / `720 M` / `19.1 G` | `0` / `1.42 s` / `74 M` / `2.2 G` | `0` / `3.91 s` / `175 M` / `3.4 G` | **`-6` (`SIGABRT` stack ovf)** / `3.49 s` / `391 M` |
| 16 | `17_slice_array_ref_tuple_instantiations` | v2 | `2,451` | `12,001,700` | `0` / `3.90 s` / `208 M` / `3.2 G` | `0` / `1.12 s` / `825 M` / `19.1 G` | `0` / `1.67 s` / `76 M` / `2.2 G` | `0` / `5.08 s` / `225 M` / `3.4 G` | **`-6` (`SIGABRT` stack ovf)** / `2.82 s` / `375 M` |
| 17 | `18_must_use_profile_v2_identities` | v2 | `2,532` | `22,761,310` | `0` / `2.66 s` / `285 M` / `3.2 G` | `0` / `1.34 s` / `629 M` / `19.1 G` | `0` / `1.55 s` / `87 M` / `2.2 G` | `0` / `3.72 s` / `188 M` / `3.4 G` | **`-6` (`SIGABRT` stack ovf)** / `3.53 s` / `402 M` |
| 18 | `19_must_use_profile_v2_aggregates` | v2 | `2,552` | `22,772,482` | `0` / `3.11 s` / `284 M` / `3.2 G` | `0` / `1.35 s` / `675 M` / `19.1 G` | `0` / `1.68 s` / `91 M` / `2.2 G` | `0` / `4.20 s` / `188 M` / `3.4 G` | **`-6` (`SIGABRT` stack ovf)** / `3.68 s` / `401 M` |
| 19 | `29_array_metadata_and_trailing_slice_bounds` | v2 | `2,467` | `11,934,905` | `0` / `3.13 s` / `202 M` / `3.1 G` | `0` / `1.00 s` / `746 M` / `19.1 G` | `0` / `1.51 s` / `75 M` / `2.2 G` | `0` / `3.91 s` / `205 M` / `3.4 G` | **`-6` (`SIGABRT` stack ovf)** / `2.92 s` / `374 M` |
| **Σ** | **18 compiled cones (`1/19` v4.35 blocked)** | — | **`38,758`** | **`307,466,366` (`293.22 MiB`)** | **`18/18` PASS**, **`103.19 s`** | **`18/18` PASS**, **`27.49 s`** | **`18/18` PASS**, **`31.37 s`** | **`18/18` PASS**, **`155.27 s`** | **`13/18` PASS** (`92.51 s`), **`5/18` CRASH** |

Four concrete engineering conclusions emerge from the full `19/19` matrix:

1. **Zero `Nat.div/mod` declines on real `zerocopy` proofs (`18/18` clean, `0` hoists):** None of the `18` compiled `zerocopy` cones triggered `unsupported Nat.div/mod environment` or even required `hoist_nat_op_ground` (`0/18` hoisted declarations).
2. **`nanoda_bin 0.4.19` exhibits pathological stack-overflow / non-termination on `5/18` real `zerocopy` cones (`16`, `17`, `18`, `19`, `29`):** All five units compile cleanly on Lean `v4.35.0` and pass `con-ron --verified` (`0.94–1.35 s` default `-j`; `1.42–1.68 s` on `cc268a98 -j1`) and `leanchecker --from-export` (`3.72–5.08 s`), yet crash `nanoda_bin 0.4.19` with `fatal runtime error: stack overflow, aborting` (`rc=-6` / `SIGABRT` natively; `exit 139` / `SIGSEGV` inside `cargo-anneal`'s `bwrap` sandbox). Raising `RUST_MIN_STACK` up to `256 MiB` (for both `num_threads=1` and `num_threads=2`) or `ulimit -s` to `32,768 KB` still aborts with stack overflow; raising `ulimit -s` to `65,536 KB` on `16` prevents immediate abort only to time out past `60 s`.
3. **Default `--jobs` (`16`) in `con-ron@dd8d8218` causes a `9x` RSS spike (`4.81 GiB`) and `25.1 GiB` `VmPeak`, whereas `con-ron@cc268a98 -j1` (`--no-default-features`) matches 16-worker `dd8d8218` wall time at `1/27` the RSS:** On `10_byteorder_endian_wrappers`, `dd8d8218` default `-j` cuts wall time from `23.77 s` to `3.38 s` (`7.03x`), but allocates per-worker scratch arenas that push peak RSS from `544.7 MiB` to **`4,920.4 MiB`** (`VmPeak` `25,674 MiB`). Upstream `cc268a98` (`--no-default-features`, glibc) checks the same cone single-threaded in **`4.41 s`** at only **`183.6 MiB`** RSS (`2,284 MiB` `VmPeak`), and checks all `18` cones single-threaded in **`31.37 s`** vs. `27.49 s` for 16-worker `dd8d8218`.
4. **Lean `v4.34.1 -> v4.35.0` kernel recursion regression blocks unmodified `05_layout_add_scaled_metadata` (`1/19`) before export:** Unmodified `05_layout_add_scaled_metadata` verifies cleanly on `zerocopy`'s pinned Lean `v4.34.1` (`rc=0`, axioms `["propext"]`), but fails Lean `v4.35.0` elaboration/kernel checking with `(kernel) deep recursion detected` at `Anneal/MirTotal/Ops.lean:1874` (`decodeValComp_eq`) and `Anneal/MirTotal/StepCore.lean:686,2265` (`evalRvalueBy_eq`, `evalCallTerminatorBy_eq`) even with `ulimit -s 65536`, `-s 65536`, and `-DmaxRecDepth=32768`. Factoring the `19` identical fallback arms of `decodeValComp_eq` into a helper lemma immediately eliminates the `Ops.lean:1874` error (`< 2 s` on `v4.35.0`), confirming the regression arises from `v4.35.0`'s kernel recursion depth over large unfactored `cases`/`rw` proof terms.

## Boundaries

- **`unknown`:**
  - Exact internal `nanoda_bin 0.4.19` reduction cycle causing the stack overflow (`<= 32 MiB`) and `> 60 s` non-termination (`64 MiB` stack) on `16`, `17`, `18`, `19`, and `29` (the five failing cones all share `UnitTheoremV2` + `Anneal.MirWp.V2StepShield` + `Init.RCases`, while `06` and `08` also use `UnitTheoremV2` + `V2StepShield` and pass; inspecting `nanoda_lib`'s Rust `whnf`/`is_def_eq` trace on `16` was not performed).
  - Whether newer `ammkrn/nanoda_lib` revisions beyond bundled `0.4.19` (`3a240721`) resolve the `16`–`29` stack overflow / non-termination.
  - Exact NDJSON size and checker timings for `05_layout_add_scaled_metadata` on Lean `v4.35.0`: `05_layout_add_scaled_metadata` was verified cleanly on Lean `v4.34.1` (which does not bundle `leanexport`), while unmodified `Anneal/MirTotal/StepCore.lean:686,2265` blocked full Lean `v4.35.0` compilation before export.
- **`not examined`:**
  - Multi-worker (`--jobs > 1`) scaling of `con-ron@cc268a98` across all `18` `zerocopy` cones (`cc268a98` was measured at `--jobs=1` to establish the single-threaded baseline against bundled `dd8d8218`).
  - Unshared exponential computation bombs (e.g., Church-numeral Ackermann/hyperoperation reduction without DAG sharing): the shared-DAG suite specifically characterizes `2^30`–`2^60` DAG-sharing preservation and `isDefEq` memoization, not worst-case decidable-arithmetic complexity.
- **`known not to apply`:**
  - `con-ron`'s `hoist_nat_op_ground` pass cannot recover a missing `nat_op_deps` declaration (`Nat.mul`, `Nat.sub`, `Nat.ble`) that `leanexport` pruned from the stream; it only reorders declarations that exist somewhere in the NDJSON input.

## Evidence

- Preserved standalone reproducers and runnable harnesses (`2026-12-11`):
  - [`support/repro_deriving_ord_and_match_hasnotbit.lean`](support/repro_deriving_ord_and_match_hasnotbit.lean) — minimal Lean `v4.35.0` reproducer combining `deriving Ord`, recursive `deriving BEq`, plain wildcard `match` (`Nat.hasNotBit`), `Nat.land`, and `Nat.shiftLeft`.
  - [`support/probe_deriving_nat_and_pins.py`](support/probe_deriving_nat_and_pins.py) — parameterized harness covering all `21` `deriving` cases, wildcard `match`, all `15` `Nat.*` primitives, minimal exporter fixes (`Nat.mul`, `Nat.sub Nat.ble`), reverse-order `hoist_nat_op_ground` verification, and `--no-pins` behavior.
  - [`support/probe_attrs_and_adversarial_dags.py`](support/probe_attrs_and_adversarial_dags.py) — parameterized harness verifying `opaque`/`partial`/`@[implemented_by]`/`@[csimp]`/`@[extern]` NDJSON export visibility plus non-positive inductive, `Prop`-projection `False`, and `2^30`–`2^60` shared-DAG bombs across `con-ron`, `nanoda_bin`, and `leanchecker`.
  - [`support/verify_zerocopy_19_cones.py`](support/verify_zerocopy_19_cones.py) — parameterized batch exporter and verifier across all `19` `google/zerocopy` proof units recording wall time, peak RSS, and `VmPeak`.
- Primary upstream source artifacts inspected (`2026-12-11`):
  - `leanprover/con-ron@dd8d8218892c871276b1e569d3decbb368bba1b6` (`crates/con-ron-core/src/arena/{core.rs:2563-2637,3050-3158,3408-3427, decl_check.rs:81-97,1483-1767,2067-2161,2442-2633}`, `crates/con-ron-core/src/kernel/{nat_op_pins.rs:49-67, pins_text.rs:40}`, `crates/con-ron-core/src/frontend/nat_op_ground.rs:1-17,631`, `crates/con-ron/src/bin/con-ron.rs:457-474`).
  - `leanprover/con-ron@cc268a983e189e86385df0c671c4c494a9bf8eb8` (`crates/con-ron-core/src/arena/{core.rs:3492-3566,4059-4169, decl_check.rs:90-106,2195-2283,2704-2736,4240-4275}`, `crates/con-ron-core/src/kernel/pins_text.rs`, `crates/con-ron-core/src/frontend/nat_op_ground.rs:652`, `crates/con-ron/src/std_io.rs:256,657-660`).
  - `leanprover/lean4@eb6cafb7290e8bd5f2937522d8d804f58f02bafc` (`v4.35.0`: `src/lean/Init/Data/Nat/Bitwise/Basic.lean:27-42,50-66,79-97,156-157`) and `leanprover/lean4@5045d0056413266e57c625dcd7c365b10e377c52` (`v4.34.1`).
  - `ammkrn/nanoda_lib@3a2407216ee84a75f9e1aead6803d0578be06ae7` (`nanoda_bin 0.4.19`).
  - `google/zerocopy@d633d6be90c9699564b24e856b1d51b4bcbe8f47` (`zerocopy/proofs/{01..29}_*`, `anneal/theory/Anneal/MirTotal/{Ops.lean:1874, StepCore.lean:686,2265}`).

## Revalidation

```bash
# 1. Revalidate deriving Ord / match Nat.hasNotBit / Nat.* declines, exporter fixes, and --no-pins
python3 -B reports/lean4-v435-con-ron-deriving-ord-pins-and-zerocopy-19-cone-matrix/support/probe_deriving_nat_and_pins.py \
  --lean-bin /path/to/lean-v4.35.0/bin \
  --json-out /tmp/deriving_nat_reval.json

# 2. Revalidate opaque/partial/attributes NDJSON invisibility and adversarial / 2^60 shared-DAG bombs
python3 -B reports/lean4-v435-con-ron-deriving-ord-pins-and-zerocopy-19-cone-matrix/support/probe_attrs_and_adversarial_dags.py \
  --lean-bin /path/to/lean-v4.35.0/bin \
  --json-out /tmp/attrs_dags_reval.json

# 3. Revalidate the 19-unit google/zerocopy proof-cone verification matrix
python3 -B reports/lean4-v435-con-ron-deriving-ord-pins-and-zerocopy-19-cone-matrix/support/verify_zerocopy_19_cones.py \
  --proofs-dir /path/to/zerocopy/zerocopy/proofs \
  --cargo-anneal /path/to/cargo-anneal \
  --capture /path/to/anneal-rustc-capture \
  --sysroot /path/to/paired-rustc-sysroot \
  --lean-bin /path/to/lean-v4.35.0/bin \
  --work-dir /tmp/zc_19_reval \
  --json-out /tmp/zc_19_reval.json
```

When upgrading `con-ron`, `lean4`, or `nanoda_bin`, re-run probe (1) to check whether `con-ron` synthesizes `Nat.mul`/`Nat.sub`/`Nat.ble` in its built-in prelude (or removes `Nat.mul` from `nat_op_deps(Nat.land)`), re-run probe (3) on `05_layout_add_scaled_metadata` to check whether Lean resolves the `v4.35.0` kernel deep-recursion regression in `Anneal/MirTotal/{Ops,StepCore}.lean`, and re-run `nanoda_bin` on `16_enum_impls_and_pointer_to_metadata` to check whether its stack-overflow/non-termination bug is fixed.
