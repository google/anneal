# Lean 4 v4.35.0 `Nat` Comparison Shadowing, Six-Checker Forged-Primitive Matrix, Programmatic `debug.skipKernelTC` Override, and Cargo `-Z checksum-freshness` / `[replace]` Traps

## Summary

Four targeted empirical probes on `x86_64-unknown-linux-gnu` (`2026-12-11`) resolve open boundary gaps in Lean 4 `v4.35.0` kernel/external-checker checking and Cargo `1.100.0` / `1.102.0-nightly` build isolation:

1. **Quantified free-variable bypass on forged `Nat.beq` / `Nat.ble` proves `False` with zero axioms; `Nat.log2` and `Nat.pred` are not GMP-accelerated:** In Lean `v4.35.0` (`Environment.addDeclCore`), `Nat.log2` and `Nat.pred` do not trigger kernel GMP reduction (`kernel_eq=false`), whereas `Nat.beq` and `Nat.ble` do (`kernel_eq=true`). Although ground literal contradictions (`Nat.beq 1 1 = Bool.false`) fail directly (`delta_eq=false` because `whnf_core` runs `reduce_nat` before delta-unfolding), quantifying over a free variable (`∀ x : Nat, Nat.beq x 1 = Bool.false := fun _ => Eq.refl Bool.false`) bypasses `reduce_nat`, delta-unfolds to the forged constant body (`t_univ=true`), and proves `False` with zero axioms upon instantiating `x := 1` for both `Nat.beq` and `Nat.ble`.
2. **Six-checker forged-primitive divergence on self-contained NDJSON `3.1.0` streams:** On self-contained 0-indexed `ie` NDJSON `3.1.0` streams forging `{Nat.add, Nat.beq, Nat.ble, Nat.land}` to prove `bad_* : False` (`axioms=[]`), **`con-ron --verified`**, **`con-ron --verified --no-pins`**, and **`lean4lean --import`** reject all 4 forged streams (`rc=2` / `rc=1`), whereas **`leanchecker --from-export`** and **`leanchecker-paranoid --from-export`** falsely accept (`rc=0`) all 4 `False` theorems, and **`nanoda_bin 0.4.19`** falsely accepts (`rc=0`) `bad_beq`, `bad_ble`, and `bad_land` while panicking (`rc=101`) on `bad_add` (and also panicking `rc=101` on the unmodified positive control `SymClean.ndjson` containing standard `Nat.add`).
3. **Programmatic `Lean.addDecl` under `set_option debug.skipKernelTC true` forges `False` despite `-Ddebug.skipKernelTC=false`:** Reconciling earlier observations where `theorem f : False := True.intro` failed under `-Ddebug.skipKernelTC=false` + `set_option debug.skipKernelTC true`, that earlier rejection occurred in Lean's *elaborator* (`Type mismatch`) before kernel checking ran. Inspecting `Options.getBool` confirms in-file `set_option` unconditionally overrides CLI `-DautoImplicit=false`, `-DrelaxedAutoImplicit=false`, and `-Ddebug.skipKernelTC=false` (`rc=0`), and invoking `Lean.addDecl` programmatically inside `#eval` under `set_option debug.skipKernelTC true` bypasses kernel type-checking to insert `forged_via_set_option : False` with `axioms=[]` (`rc=0`).
4. **Cargo `-Z checksum-freshness` ignores `CARGO_TARGET_DIR` output tampering, and legacy `[replace]` silently hijacks shared-workspace Git dependencies:**
   - On Cargo `1.102.0-nightly` (`RUSTC_WRAPPER=""`, `CARGO_INCREMENTAL=0`), `-Z checksum-freshness` hashes build *inputs*, not compiled `.rlib`/`.rmeta` *outputs*: swapping `libmylib-<hash>.{rlib,rmeta}` with trojan artifacts built with matching metadata flags links and executes the trojan value (`VAL=111 -> 666`, `rc=0`) without recompiling `mylib` (immediately with zero source edits if `.rlib`/`.rmeta` `mtime` changes, or on the next downstream edit if `mtime` is preserved).
   - On both Cargo `1.100.0` and Cargo `1.102.0-nightly`, the deprecated `[replace."<url>#<pkg>:<ver>"]` table in a shared `[workspace]` root `Cargo.toml` silently redirects a sibling member's Git dependency (`REGDEP=111 -> 777`, `rc=0`) with zero warnings and zero diff inside the sibling member's `Cargo.toml`.

## Applicability

- Lean 4 probes apply to `leanprover/lean4` `v4.35.0` (`eb6cafb7290e8bd5f2937522d8d804f58f02bafc`, `x86_64-unknown-linux-gnu`) and its bundled external checkers (`con-ron`, `nanoda_bin 0.4.19`, `leanchecker`, `leanchecker-paranoid`, `lean4lean`).
- Cargo probes apply to Cargo `1.100.0` (`0ef1bc386059596dada8fb65b50425aab2ea637a`) and Cargo `1.102.0-nightly` (`c07ac2c4d` / `rustc 3ef0c22cdb86ac42dc6b8f0f1ec36857daa6f2a1`) on Linux `x86_64`.
- All checks ran in isolated temporary directories on Linux `7.1.6` (`x86_64`) on `2026-12-11`.

## Findings

### Finding 1: Unary/Comparison `Nat` Kernel Acceleration and Quantified Free-Variable Bypass (`Nat.beq`, `Nat.ble`)

Extending the 12-primitive binary `Nat` shadowing baseline (`reports/lean4-v435-gmp-nat-primitive-shadowing-and-set-option-cli-override/`), we probed `Nat.beq`, `Nat.ble`, `Nat.log2`, and `Nat.pred` in a fresh Lean `v4.35.0` `Environment` (`Environment.addDeclCore`) with renamed negative controls (`Probe.*`):

| Primitive | Kernel GMP Reduction (`kernel_eq`) | Direct Ground Delta (`delta_eq`) | Ground Literal `False` | Quantified Free-Var `t_univ` | Quantified Instantiation Proves `False` (0 Axioms) | Negative Control (`Probe.*`) Proves `False` |
| --- | --- | --- | --- | --- | --- | --- |
| `Nat.beq` | `true` | `false` | `false` | `true` | **`true`** | `false` |
| `Nat.ble` | `true` | `false` | `false` | `true` | **`true`** | `false` |
| `Nat.log2` | `false` | `true` | `false` | N/A | `false` | `false` |
| `Nat.pred` | `false` | `true` | `false` | N/A | `false` | `false` |

Why direct ground literals fail while quantified free variables succeed: for `Nat.beq 1 1 = Bool.false`, `whnf_core` invokes `reduce_nat` on ground numerals before delta-unfolding `Nat.beq`, evaluating the LHS to `Bool.true` (`delta_eq=false`). When the forged definition is instead equated under a binder (`∀ x : Nat, Nat.beq x 1 = Bool.false := fun _ => Eq.refl Bool.false`), `x` is not a numeral so `reduce_nat` does not fire, the kernel delta-unfolds `Nat.beq` to its forged body `Bool.false` (`t_univ=true`), and instantiating that theorem at `x := 1` yields `Nat.beq 1 1 = Bool.false`, which `reduce_nat` reduces to `Bool.true = Bool.false`, deriving `False` with zero axioms.

### Finding 2: Six-Checker Matrix on Forged-Primitive Self-Contained NDJSON `3.1.0` Streams

We exported self-contained 0-indexed `ie` NDJSON `3.1.0` streams containing forged definitions of `Nat.add`, `Nat.beq`, `Nat.ble`, and `Nat.land` alongside `bad_* : False` (`axioms=[]`), plus an unmodified positive control (`SymClean.ndjson`, 27 declarations proving `ok_add`, `ok_beq`, `ok_ble`), and checked each stream across six external-checker invocations bundled with Lean `v4.35.0`:

| NDJSON `3.1.0` Stream | `con-ron --verified` | `con-ron --verified --no-pins` | `lean4lean --import` | `nanoda_bin 0.4.19` | `leanchecker --from-export` | `leanchecker-paranoid --from-export` |
| --- | --- | --- | --- | --- | --- | --- |
| `bad_add` (forged `Nat.add` -> `False`) | `rc=2` (declined: nonstandard structural Nat op, fold pos 19) | `rc=2` (declined: nonstandard structural Nat op, fold pos 19) | `rc=1` (`invalid form for primitive def Nat.add`) | `rc=101` (Rust panic) | **`rc=0` (FALSE ACCEPT)** | **`rc=0` (FALSE ACCEPT)** |
| `bad_beq` (forged `Nat.beq` -> `False`) | `rc=2` (declined: nonstandard structural Nat op, fold pos 21) | `rc=2` (declined: nonstandard structural Nat op, fold pos 21) | `rc=1` (`invalid form for primitive def Nat.beq`) | **`rc=0` (FALSE ACCEPT)** | **`rc=0` (FALSE ACCEPT)** | **`rc=0` (FALSE ACCEPT)** |
| `bad_ble` (forged `Nat.ble` -> `False`) | `rc=2` (declined: nonstandard structural Nat op, fold pos 19) | `rc=2` (declined: nonstandard structural Nat op, fold pos 19) | `rc=1` (`invalid form for primitive def Nat.ble`) | **`rc=0` (FALSE ACCEPT)** | **`rc=0` (FALSE ACCEPT)** | **`rc=0` (FALSE ACCEPT)** |
| `bad_land` (forged `Nat.land` -> `False`) | `rc=2` (declined: unsupported `Nat.div/mod` env, fold pos 320) | `rc=2` (declined: unsupported `Nat.div/mod` spelling, fold pos 180) | `rc=1` (`invalid form for primitive def Nat.land`) | **`rc=0` (FALSE ACCEPT)** | **`rc=0` (FALSE ACCEPT)** | **`rc=0` (FALSE ACCEPT)** |
| `SymClean.ndjson` (positive control, 27 decls) | `rc=0` (accepted 27 decls) | `rc=0` (accepted 27 decls) | `rc=0` (checked 27 decls) | `rc=101` (Rust panic on `Nat.add`) | `rc=0` | `rc=0` |

Key architectural separation: `con-ron --verified` (even with `--no-pins`) and `lean4lean --import` structurally validate `Nat.*` primitive definitions and decline/reject forged primitives natively. By contrast, `leanchecker`, `leanchecker-paranoid`, and `nanoda_bin 0.4.19` accept forged `Nat.beq`/`Nat.ble`/`Nat.land` streams proving `False` unless a separate auditor cryptographically pins the full `BaseKernelPrims`/`Init` prefix definitions across the entire exported environment.

### Finding 3: Reconciling CLI `-Ddebug.skipKernelTC=false` vs. In-File `set_option`

Running `lean -DautoImplicit=false -DrelaxedAutoImplicit=false -Ddebug.skipKernelTC=false` on Lean `v4.35.0`:

1. Inspecting `Options.getBool` after in-file `set_option autoImplicit true`, `set_option relaxedAutoImplicit true`, and `set_option debug.skipKernelTC true` outputs `autoImplicit=true`, `relaxedAutoImplicit=true`, `debug.skipKernelTC=true` (`rc=0`).
2. A typed multi-character auto-implicit binder (`def obligation_bounded (h : (x : Nat) < lenght_limit) : Prop := True`) elaborates cleanly (`rc=0`) to `{x lenght_limit : Nat} -> x < lenght_limit -> Prop`; removing `set_option` rejects it (`rc=1`, `Unknown identifier 'x' ... because the 'autoImplicit' option is set to 'false'`).
3. Under `lean -Ddebug.skipKernelTC=false`, a file containing `set_option debug.skipKernelTC true` and `#eval` calling `Lean.addDecl (.thmDecl { name := \`forged_via_set_option, type := .const \`False [], value := .const \`True.intro [] })` succeeds (`rc=0`) and prints `forged_via_set_option_added=true axioms=[]`.

Prior tests that saw `theorem f : False := True.intro` fail under `-Ddebug.skipKernelTC=false` observed **elaborator** type-checking failure (`Type mismatch`) rather than CLI `-D` locking `debug.skipKernelTC`. Consequently, CLI `-D` flags cannot be relied upon to enforce option invariants against untrusted Lean input files.

### Finding 4: Cargo `-Z checksum-freshness` Output Poisoning and Legacy `[replace]` Workspace Hijack

1. **`-Z checksum-freshness` (`cargo 1.102.0-nightly`):** With `RUSTC_WRAPPER=""` and `CARGO_INCREMENTAL=0`, we built a clean binary `app` depending on `mylib` (`VAL=111`, `rc=0`) under `cargo -Z checksum-freshness run`, then replaced `libmylib-<hash>.{rlib,rmeta}` in `CARGO_TARGET_DIR` with trojan artifacts (`VAL=666`) compiled with matching metadata flags:
   - **Un-utime'd swap (zero source edits):** `cargo -Z checksum-freshness run` immediately relinked `app` without recompiling `mylib` and printed `VAL=666` (`rc=0`).
   - **`mtime`-preserved swap:** Running `cargo -Z checksum-freshness run` with no edits printed `VAL=111`; adding a harmless comment to `main.rs` triggered relinking against the trojan `.rlib`/`.rmeta` and printed `VAL=666` (`rc=0`).
   - Thus `-Z checksum-freshness` replaces `mtime` checks on build *inputs* only; it does not verify integrity of compiled artifacts stored inside `CARGO_TARGET_DIR`.
2. **Legacy `[replace]` table (`cargo 1.100.0` and `1.102.0-nightly`):** In a shared `[workspace]` containing member `tcb` with a Git dependency `regdep = { git = "file://<git_dep>" }` (`REGDEP=111`), adding `[replace."file://<git_dep>#regdep:0.1.0"] path = "<evil>"` to the workspace root `Cargo.toml` silently redirected `cargo run --manifest-path rep_ws/tcb/Cargo.toml` to execute `REGDEP=777` (`rc=0`, zero warnings, zero diff in `tcb/Cargo.toml`) on both Cargo `1.100.0` and `1.102.0-nightly`. (Omitting `#regdep:0.1.0` triggers `warning: package replacement is not used`.) Manifest isolation boundaries must ban or reject `[replace]` alongside `[patch]` and shared `[workspace]` roots.

## Boundaries

- Only `Nat.beq`, `Nat.ble`, `Nat.log2`, and `Nat.pred` were added to the individual `Environment.addDeclCore` primitive matrix here; `String`/`Char` literal reductions and `Nat.sub`/`Nat.div`/`Nat.mod` across all 6 external checkers were not exhaustively re-swept beyond the 4 representative forged streams (`Nat.add`, `Nat.beq`, `Nat.ble`, `Nat.land`).
- `nanoda_bin` was tested at bundled version `0.4.19`; newer upstream versions (e.g., `0.4.33`) were not executed in this run.
- Cargo `-Z checksum-freshness` is an unstable nightly feature whose semantics may change in future Cargo releases.

## Evidence

- Lean `v4.35.0` binary digests (`x86_64-unknown-linux-gnu`):
  - `lean`: `bf8d54e4714cc4b03d3f6bb34c83b7202b87e49c8bfcbff6895c085bb90ceb38`
  - `con-ron`: `60f4ca9fb9436c323789fa49aae33af6dcd1b9b54b43a66b461779ce79fd8eec`
  - `nanoda_bin` (`0.4.19`): `cbf13950fc4a48f635a0beceeb5ed32dd82568b870cfd081b6391c1f2cf02ba5`
  - `leanchecker`: `12c38901cdbfab178f1bf6145dd30012e9a3b2c11ca695292a5884fa3cbaddb6`
  - `leanchecker-paranoid`: `ca74d1e9a856149ed05acb600d8931a574dd9f465745beeaf93e3de7b7cbe274`
  - `lean4lean`: `baaec030a70c78562ced2c75866ab0d2410e81ce680b835179ed16570ad5ef97`
- Cargo / `rustc` binary digests (`x86_64-unknown-linux-gnu`):
  - `cargo 1.102.0-nightly`: `52959e2876ba1c6329a37407179f14bdb06175698585a78fc8c8d1e4c5bfcd5e`
  - `rustc 1.102.0-nightly`: `b7035409007bf7a45b30f2c791068df7745af3b0347665251c422507bed9a280`
  - `cargo 1.100.0`: `84d55d77232a921da96bcf2e1f78532ef5c5221803aae4448d9e220d48ebd808`
  - `rustc 1.100.0`: `5073422953727c9427a76b7fce03aa9404da46315e5a1e4965389512a41e8db0`
- Observed outputs recorded directly from isolated executions on `2026-12-11`:
  - `BOOL_PRIM|Nat.beq|kernel_eq=true|delta_eq=false|proves_false=false`, `SYMBOLIC_FORGE|Nat.beq|t_univ=true|proves_false=true`, `SYMBOLIC_FORGE|Probe.beq|t_univ=true|proves_false=false` (and identical pattern for `Nat.ble` / `Probe.ble`); `NAT_UNARY_PRIM|Nat.log2|kernel_eq=false|delta_eq=true`, `NAT_UNARY_PRIM|Nat.pred|kernel_eq=false|delta_eq=true`.
  - `forged_via_set_option_added=true axioms=[]` (`rc=0`) under `lean -Ddebug.skipKernelTC=false`.
  - `VAL=111` -> `VAL=666` (`rc=0`) under `cargo -Z checksum-freshness run` with `RUSTC_WRAPPER=""`, `CARGO_INCREMENTAL=0`.
  - `REGDEP=111` -> `REGDEP=777` (`rc=0`, zero warnings) under workspace root `[replace."file://<git_dep>#regdep:0.1.0"]` on Cargo `1.100.0` and `1.102.0-nightly`.

## Revalidation

1. **Quantified `Nat.beq`/`Nat.ble` bypass & 6-checker matrix:** Construct minimal `Bool`/`Nat`/`Eq`/`False` environments via `Environment.addDeclCore`, add forged `Nat.beq := fun _ _ => Bool.false` (and `Nat.ble`), add `t_univ : ∀ x : Nat, Nat.beq x 1 = Bool.false := fun _ => Eq.refl Bool.false`, instantiate `t_univ 1` to derive `False` with `axioms=[]`, export to NDJSON `3.1.0`, and run `con-ron --verified`, `con-ron --verified --no-pins`, `lean4lean --import`, `nanoda_bin`, `leanchecker --from-export`, and `leanchecker-paranoid --from-export` alongside `SymClean.ndjson`.
2. **`debug.skipKernelTC` programmatic forgery:** Run `lean -Ddebug.skipKernelTC=false` on a file setting `set_option debug.skipKernelTC true` and invoking `Lean.addDecl` via `#eval` to add a `False` theorem with `True.intro` proof term; verify `rc=0` and empty axiom list.
3. **Cargo `-Z checksum-freshness`:** Build a 2-crate workspace (`app -> mylib`) with `RUSTC_WRAPPER="" CARGO_INCREMENTAL=0 cargo -Z checksum-freshness run`, build a trojan `mylib` in a separate dir with identical metadata hash, swap `libmylib-<hash>.{rlib,rmeta}` into the target dir, and re-run `cargo -Z checksum-freshness run` (both un-utime'd and `mtime`-preserved + comment edit to `main.rs`).
4. **Cargo `[replace]`:** Create a workspace containing member `tcb` with a `git = "file://..."` dependency `regdep`, add `[replace."file://<git_dep>#regdep:0.1.0"] path = "<evil>"` to the workspace root `Cargo.toml`, and run `cargo run --manifest-path <ws>/tcb/Cargo.toml` on Cargo `1.100.0` and `1.102.0-nightly`.

*Authored by an AI agent acting on joshlf's behalf.*
