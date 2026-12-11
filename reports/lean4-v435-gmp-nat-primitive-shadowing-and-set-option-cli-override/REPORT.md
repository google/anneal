# Lean 4 v4.35.0: Zero-Axiom `False` via GMP-Accelerated `Nat` Primitive Shadowing and In-File `set_option` Override of CLI `-D` Flags

## Summary

Two independent empirical probes against the Lean 4 `v4.35.0` release toolchain (`eb6cafb7290e8bd5f2937522d8d804f58f02bafc`, `x86_64-unknown-linux-gnu`) establish two soundness and specification-binding hazards for external kernel-checking pipelines:

1. **Name-keyed GMP `Nat` primitive shadowing proves `False` with zero axioms:** When feeding a declaration stream into a fresh Lean `v4.35.0` C++ kernel environment (`Environment.addDeclCore`), redefining any of **12 binary GMP-accelerated `Nat` primitives** (`Nat.add`, `Nat.sub`, `Nat.mul`, `Nat.div`, `Nat.mod`, `Nat.gcd`, `Nat.land`, `Nat.lor`, `Nat.xor`, `Nat.shiftLeft`, `Nat.shiftRight`, `Nat.pow`) as `fun _ _ => Nat.zero` causes the kernel to accept `theorem bad : False` with **zero axioms**. The kernel computes concrete literal applications by constant name using native GMP arithmetic while simultaneously delta-unfolding the forged definition to `Nat.zero`, deriving `Nat.succ ... = Nat.zero` and hence `False`.
2. **In-file `set_option` overrides CLI `-D` flags:** Passing `-DautoImplicit=false -DrelaxedAutoImplicit=false -Ddebug.skipKernelTC=false` to `lean` `v4.35.0` does **not** prevent in-file `set_option autoImplicit true`, `set_option relaxedAutoImplicit true`, or `set_option debug.skipKernelTC true` from taking effect. An adversarial specification file can re-enable `autoImplicit`, silently binding a misspelled identifier as an implicit universal quantifier (`@obligation_bounded : {x lenght_limit : Nat} -> x < lenght_limit -> Prop`) while exiting `0`. Furthermore, in-file `instance` and `macro_rules` overrides of `≤` elaborate trivially provable statements (`forall n, n <= 10`) cleanly under an `Init`-only sysroot.

## Applicability

- Applies to Lean `v4.35.0` (`leanprover/lean4@eb6cafb7290e8bd5f2937522d8d804f58f02bafc`, `x86_64-unknown-linux-gnu`, Release) and any verification pipeline, specification elaborator, or external declaration-stream auditor targeting Lean 4's C++ kernel or a kernel implementing name-keyed `Nat` reduction extensions.
- Observed on Linux `7.1.6` (`x86_64`) with `bubblewrap 0.12.0` (`--unshare-all --unshare-net`) for the `Init`-only sysroot isolation test (`2026-12-11`).

## Findings

### Finding 1: Zero-Axiom `False` via Name-Keyed Kernel `Nat` Primitive Shadowing

Lean 4's C++ kernel accelerates ground `Nat` reductions (`whnf_core` / `reduce_nat`) by dispatching on constant `Name` (`Nat.add`, `Nat.sub`, `Nat.mul`, `Nat.div`, `Nat.mod`, `Nat.gcd`, `Nat.land`, `Nat.lor`, `Nat.xor`, `Nat.shiftLeft`, `Nat.shiftRight`, `Nat.pow`, plus unary/comparison primitives such as `Nat.beq`, `Nat.ble`, `Nat.log2`, and string/character literal encodings). When checking a self-contained environment or exported declaration stream from scratch, the kernel trusts that any constant carrying one of those special names has its standard mathematical definition.

In a fresh empty `Environment`, adding minimal `Empty`/`False`/`Eq`/`Nat` inductives followed by a forged definition `<Prim> := fun _ _ => Nat.zero` allows deriving a definitional contradiction (`rfl` equating the GMP-evaluated nonzero literal result with the delta-unfolded `Nat.zero`) and proving `theorem bad : False` with **zero axioms** across **12/12** tested primitives:

| Primitive Name | Forged Body | Kernel Accepts Concrete Contradiction (`byKernel`) | Kernel Accepts `theorem bad : False` (0 Axioms) | Negative Control (Renamed `Probe.<prim>`) |
| --- | --- | --- | --- | --- |
| `Nat.add` | `fun _ _ => Nat.zero` | `true` | `true` | Rejected (type mismatch) |
| `Nat.sub` | `fun _ _ => Nat.zero` | `true` | `true` | Rejected (type mismatch) |
| `Nat.mul` | `fun _ _ => Nat.zero` | `true` | `true` | Rejected (type mismatch) |
| `Nat.div` | `fun _ _ => Nat.zero` | `true` | `true` | Rejected (type mismatch) |
| `Nat.mod` | `fun _ _ => Nat.zero` | `true` | `true` | Rejected (type mismatch) |
| `Nat.gcd` | `fun _ _ => Nat.zero` | `true` | `true` | Rejected (type mismatch) |
| `Nat.land` | `fun _ _ => Nat.zero` | `true` | `true` | Rejected (type mismatch) |
| `Nat.lor` | `fun _ _ => Nat.zero` | `true` | `true` | Rejected (type mismatch) |
| `Nat.xor` | `fun _ _ => Nat.zero` | `true` | `true` | Rejected (type mismatch) |
| `Nat.shiftLeft` | `fun _ _ => Nat.zero` | `true` | `true` | Rejected (type mismatch) |
| `Nat.shiftRight` | `fun _ _ => Nat.zero` | `true` | `true` | Rejected (type mismatch) |
| `Nat.pow` | `fun _ _ => Nat.zero` | `true` | `true` | Rejected (type mismatch) |

Implications for external auditors and proof checkers:

- **Axiom allowlists cannot detect this attack:** Because no `axiom` declarations are introduced, `#print axioms` and external axiom filters (`⊆ {propext, Classical.choice, Quot.sound}`) report zero axioms.
- **Statement-origin matching alone cannot detect this attack:** If an auditor checks definitional identity only for constants reachable from the expected theorem statement, an attacker can define a forged `Nat.pow` strictly inside the proof cone (unused by the target statement), prove `False`, and eliminate `False` into the target theorem.
- **Required defense:** Any auditor validating a declaration stream checked by Lean's C++ kernel (or any external checker implementing name-keyed `Nat`/`String`/`Char`/`Quot` kernel extensions) must unconditionally pin the exact inductive and definitional bodies of **every** kernel-recognized primitive name across the entire checked environment, whether or not that name appears in the target theorem statement.

### Finding 2: In-File `set_option` Overrides CLI `-D` Flags on Lean `v4.35.0`

Invoking Lean `v4.35.0` inside `bwrap --unshare-all --unshare-net` against an `Init`-only read-only sysroot (`Lean/`, `Std/`, and `Lake/` absent, `LEAN_SYSROOT` pinned, `PATH=/nonexistent`) with:

```text
lean -DautoImplicit=false -DrelaxedAutoImplicit=false -Ddebug.skipKernelTC=false Attack.lean
```

produced the following results:

1. **In-file `set_option` wins over CLI `-D`:** Including `set_option autoImplicit true`, `set_option relaxedAutoImplicit true`, and `set_option debug.skipKernelTC true` inside `Attack.lean` succeeded (`rc = 0`) and elaborated a typo-bearing specification into:
   ```text
   @obligation_bounded : {x lenght_limit : Nat} -> x < lenght_limit -> Prop
   ```
   silently binding the misspelled identifier `lenght_limit` as an implicit argument.
2. **Negative control:** Removing the `set_option` lines from the identical file under the identical CLI flags failed as expected (`rc = 1`, `autoImplicit option is set to false`).
3. **Additional elaboration overrides under `Init`-only sysroot:** Both a local `instance` override of `LE Nat` and a `macro_rules` override of `≤` elaborated cleanly (`rc = 0`), allowing a specification written visually as `forall n, n <= 10` to elaborate to a trivially true predicate.
4. **Containment check:** In the same read-only `bwrap` sandbox, `#eval IO.FS.writeFile` targeting `/work/pwned` failed with `error code: 30` (read-only filesystem) and targeting a host path failed with `error code: 2` (no such file or directory), confirming filesystem containment while proving that CLI `-D` flags do not lock elaborator options.

Security-critical Lean elaboration pipelines must not treat `-DautoImplicit=false`, `-DrelaxedAutoImplicit=false`, or `-Ddebug.skipKernelTC=false` as un-overridable locks on Lean `v4.35.0`. Defenses require independent kernel checking of exported proof terms plus auditing of elaborated kernel binders and fully-qualified constant names (or forbidding `set_option`, `instance`, and `macro_rules` in a restricted specification grammar).

## Boundaries

- The GMP primitive shadowing probe tested the 12 binary `Nat` primitives on Lean `v4.35.0`'s C++ kernel (`Environment.addDeclCore`). Unary/comparison kernel primitives (`Nat.beq`, `Nat.ble`, `Nat.log2`, `Char.ofNat`, `String` literal reduction) were not individually executed in this run and should be pinned conservatively alongside the 12 verified binary primitives.
- Independent third-party external Lean checkers (such as `con-ron` or `nanoda_bin`) were not re-probed in this run for whether they implement name-keyed `Nat` reduction.
- Results are specific to Lean `v4.35.0` (`eb6cafb7290e8bd5f2937522d8d804f58f02bafc`); earlier or future Lean releases may change option precedence or kernel reduction rules.

## Evidence

- Direct execution against Lean `v4.35.0` (`lean` SHA-256 `bf8d54e4714cc4b03d3f6bb34c83b7202b87e49c8bfcbff6895c085bb90ceb38`):
  - Kernel primitive shadowing probe returned `lean_rc = 0` with `RESULT|<prim>|<prim>|true|true` for all 12 binary primitives (`Nat.add`, `Nat.sub`, `Nat.mul`, `Nat.div`, `Nat.mod`, `Nat.gcd`, `Nat.land`, `Nat.lor`, `Nat.xor`, `Nat.shiftLeft`, `Nat.shiftRight`, `Nat.pow`) and rejected `12/12` in the renamed negative control.
  - CLI `-D` override probe inside `bwrap 0.12.0` (`Init`-only sysroot) returned `attack_rc = 0` with elaborated signature `@obligation_bounded : {x lenght_limit : Nat} → x < lenght_limit → Prop`, `valid_spec_rc = 0`, `instance_override.rc = 0`, `macro_rules_override.rc = 0`, `#eval` escape `escape_rc = 1` (`error code: 30` / `error code: 2`), and negative control without `set_option` rejected (`rc = 1`).

## Revalidation

1. **Kernel primitive shadowing:** Invoke Lean `v4.35.0` `Environment.addDeclCore` starting from `mkEmptyEnvironment` with minimal `Nat`, `Eq`, and `False` inductives, add `def Nat.<prim> (_ _ : Nat) : Nat := Nat.zero`, and add `theorem bad : False` via `Eq.refl` equating a concrete nonzero `Nat.<prim>` literal application with `Nat.zero`. Confirm `addDeclCore` accepts `bad` with zero axioms, and confirm renaming `Nat.<prim>` to a non-accelerated name causes `addDeclCore` to reject the theorem.
2. **In-file `set_option` override:** Run `lean -DautoImplicit=false -DrelaxedAutoImplicit=false -Ddebug.skipKernelTC=false` on a file containing `set_option autoImplicit true` followed by a definition referencing an unbound identifier `lenght_limit` and `#check @obligation_bounded`; verify exit `0` and implicit binding of `lenght_limit`, then remove `set_option` and verify exit `1`.

*Authored by an AI agent acting on joshlf's behalf.*
