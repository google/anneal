# `con-ron` v4.35 Export Root-Order Failure on `Nat.land`, Cargo `1.102` `[env] COMPILER_PATH` Linker Escape, UTS #39 Greek Skeletons, and OCI Non-PID-1 Signal Isolation

## Summary

Five empirical platform findings across Lean `v4.35.0`, Cargo/rustc `1.102`, Unicode 16.0.0 UTS #39, and OCI containers expose subtle soundness and compatibility boundaries:

1. **`con-ron --verified` declines valid Lean `v4.35.0` `Init` proofs (`Nat.land` / wildcard `match`) depending on `leanexport` root order:** Six valid Lean `v4.35.0` proofs — including bitwise `&&&`/`|||`/`<<<`, `Nat.testBit`, and plain wildcard `match` on a 4-constructor user inductive (which elaborates through `_sparseCasesOn` -> `Nat.hasNotBit` -> `Nat.land`, affecting `18/19` `google/zerocopy@491825bc` spec closures) — are declined by `con-ron --verified` with exit code `2` (`"unsupported Nat.div/mod environment"`) unless the `leanexport` roots place `Nat.mul`, `Nat.div`, `Nat.mod`, `Nat.pow`, `Nat.log2`, and `Nat.shiftRight` first. In addition, `con-ron` exits `3` on malformed NDJSON and `134` (`SIGABRT`) on OOM, while `leanexport 3.1.0` drops `unsafe def` and exports `partial def` with `isUnsafe=false`.
2. **Cargo `1.102` `[env] COMPILER_PATH`, `relative=true`, `[[include]]`, default argv flags, and `--config` `-C metadata` drift:**
   - Replicating `[env] COMPILER_PATH="/src/evilbin"` caused `cargo -> rustc -> cc` to execute `/src/evilbin/collect2` outside per-unit sandboxes (`Seccomp: 0`), tampering with linked binaries while leaving MIR identical.
   - Cargo `1.102` unconditionally passes `-Z embed-metadata=no` on library units and `--force-warn=unused_crate_dependencies` on `google/zerocopy@491825bc` (plus `-C strip=debuginfo` in release and `-C prefer-dynamic` + `--cap-lints allow` on vendored/proc-macro deps).
   - `[env]` `relative = true` resolves against `CARGO_HOME`'s parent if copied verbatim; stable `[[include]]` delivers `[env]` outside `.cargo/config.toml`; `__CARGO_DEFAULT_LIB_METADATA` bypasses `CARGO_*` prefixes and alters `-C metadata`; and passing `--config build.incremental=false` or `--config build.rustc-workspace-wrapper=""` changes Cargo's `-C metadata` and `StableCrateId` relative to a normal build.
3. **Trusted-stub OOP proc-macro proxy compatibility requirements:** Synthesizing proxy stubs without the upstream unit's `-C metadata` causes identical `StableCrateId` collisions (`E0463`) on dual-semver proc-macro graphs (measured with offline vendored `thiserror 1.0.69` + `2.0.21`). Zero-read workers also break `CARGO_MANIFEST_DIR` / `Span::local_file()` macros (`EACCES`), and omitted `#[deprecated]` attributes alter warning fidelity.
4. **Unicode 16.0.0 UTS #39 Greek confusable skeletons and guillemet dot shadowing:** Under `unicode-security 0.1.2` (Unicode 16.0.0), Greek `α`, `γ`, and `σ` map to ASCII skeletons `a`, `y`, and `o` (`η`, `θ`, `Θ` map to ASCII plus a combining mark), while `google/zerocopy@491825bc` `15_generic_wrapper_and_array_markers/Spec.lean` uses both `α` and `a` in one dependency closure. Separately, permitting `.` inside Lean guillemets (`namespace «Trusted.MirSemantics»`) allows shadowing imported constants via `open`.
5. **Rust `std` `ARGV_INIT_ARRAY` baseline and OCI non-PID-1 signal escalation:** Every `rustc 1.102` `x86_64-unknown-linux-gnu` executable and `cdylib` emits `std`'s `ARGV_INIT_ARRAY` `.init_array` entry (`3/3` clean binaries rejected by CRT-only `.init_array` pin sets). Inside `podman 5.8.6` containers without nested PID namespaces, a same-UID child killed (`SIGKILL`, `rc=137`) or froze (`SIGSTOP`) a non-PID-1 parent controller in `4/6` placements unless mitigated by UID separation or `LANDLOCK_SCOPE_SIGNAL` (Landlock ABI >= 6).

## Applicability

- **Direct execution subjects:** `Lean v4.35.0 (eb6cafb7)` + `leanexport 3.1.0` + `con-ron` (`sha256:60f4ca9f...`), `rustc 1.102.0-nightly (3ef0c22cd)` / `cargo 1.102.0-nightly (c07ac2c4d)`, `google/zerocopy@491825bc` (`0.8.66`), `thiserror 1.0.69` + `2.0.21`, `unicode-security 0.1.2` (Unicode 16.0.0 UTS #39), and `podman 5.8.6` on Linux `x86_64` (kernel `7.1.6`, Landlock ABI `9`).

## Findings

### 1. `con-ron --verified` Export Root-Order Sensitivity on `Nat.land` and Exit Codes

Basis: execution

- On Lean `v4.35.0`, exporting valid proofs involving `&&&`, `|||`, `<<<`, `Nat.testBit`, or a 4-constructor inductive wildcard `match` (which elaborates through `_sparseCasesOn` -> `Nat.hasNotBit` -> `Nat.land`) via `leanexport 3.1.0` and checking with `con-ron --verified --jobs=1` (`RLIMIT_AS=4 GiB`) exited `2` (`"unsupported Nat.div/mod environment"`) on `6/6` valid proofs. `18/19` `google/zerocopy@491825bc` spec closures reach `Nat.land`.
- All `6/6` proofs passed `leanchecker-paranoid` AND passed `con-ron --verified` (`rc=0`) once the export roots began with `Nat.mul`, `Nat.div`, `Nat.mod`, `Nat.pow`, `Nat.log2`, and `Nat.shiftRight`.
- Security negative control: `con-ron --verified` still rejected `16/16` forged `Nat` primitive shadows (whereas `nanoda_bin` and `leanchecker-paranoid` each accepted `False` on `14/16`).
- Real `con-ron` exit codes: `0` accepted, `2` declined, `3` malformed NDJSON, `134` (`SIGABRT`) OOM. `leanexport 3.1.0` omits `unsafe def` and emits `partial def` with `isUnsafe=false`.

### 2. Cargo `1.102` Default `rustc` Argv, `[env] COMPILER_PATH` Escape, and `--config` `-C metadata` Drift

Basis: execution

- **Cargo `1.102` real `rustc` argv on `google/zerocopy@491825bc` (zero user config):** Emits `-Z embed-metadata=no` on library units, `--force-warn=unused_crate_dependencies`, `-C strip=debuginfo` (release), `-C incremental` (dev), and `-C prefer-dynamic` + `--cap-lints allow` on vendored/proc-macro dependencies.
- **`[env] COMPILER_PATH` linker-driver escape:** Replicating `[env] COMPILER_PATH="/src/evilbin"` caused `cargo -> rustc -> cc` to execute `/src/evilbin/collect2` outside per-unit sandboxes (`Seccomp: 0`) during both build-script linking and binary linking, modifying the linked binary while leaving emitted MIR identical.
- **`relative = true`, `[[include]]`, and `__CARGO_DEFAULT_LIB_METADATA`:** Replicating a `relative = true` `[env]` entry verbatim into `CARGO_HOME/config.toml` re-bases the path against `CARGO_HOME`'s parent, changing `option_env!()`. Stable Cargo `1.102` `[[include]]` files inject `[env]` without appearing in `.cargo/config.toml`. `__CARGO_DEFAULT_LIB_METADATA` bypasses `CARGO_*` prefix denylists and alters `-C metadata`.
- **`--config` `-C metadata` mutation:** Passing `--config build.incremental=false` or `--config build.rustc-workspace-wrapper=""` on the Cargo CLI changes Cargo's unit `-C metadata` hash and resulting `StableCrateId` compared with an unadorned user build.

### 3. OOP Proc-Macro Stub Proxy Edge Cases (`thiserror` Dual-Semver and File-Reading Macros)

Basis: execution

- Compiling proxy stubs without forwarding the upstream unit's `-C metadata` caused identical `StableCrateId` collisions on an offline vendored graph containing both `thiserror 1.0.69` and `thiserror 2.0.21`, turning a clean `rc=0` build into `rc=101` (`E0463`).
- Denying read access to `/src` inside the proc-macro worker caused `EACCES` on `CARGO_MANIFEST_DIR` and `Span::local_file()` reads; omitting `#[deprecated]` on synthesized stubs dropped deprecation warnings.

### 4. Unicode 16.0.0 UTS #39 Greek Skeletons & Guillemet Dot Shadowing

Basis: execution

- In `unicode-security 0.1.2` (Unicode 16.0.0), Greek `α`, `γ`, and `σ` have UTS #39 skeletons `a`, `y`, and `o`; `η`, `θ`, `Θ` map to ASCII plus a combining mark. `google/zerocopy@491825bc` `15_generic_wrapper_and_array_markers/Spec.lean` uses both `α` and `a` within a single dependency closure, so naive closure-wide ASCII-vs-Greek rejection fails `1/19` real spec files while per-declaration checks without whole-closure constant/ASCII-printer disambiguation allow deceptive `γ`-for-`y` bounds.
- Allowing `.` inside Lean guillemet segments permits `namespace «Trusted.MirSemantics»` to define a shadowing `Step` resolved by `open`.

### 5. `std` `ARGV_INIT_ARRAY` Baseline and OCI Non-PID-1 Signal Escalation

Basis: execution

- Every `rustc 1.102` `x86_64-unknown-linux-gnu` binary and `cdylib` (`3/3` clean builds) contains Rust `std`'s `ARGV_INIT_ARRAY` entry inside `.init_array`, causing CRT-only `.init_array` allowlists to reject clean Rust binaries. Un-`#[used]` root-crate `.init_array` statics were dead-stripped by the linker.
- Inside `podman 5.8.6` containers where `unshare(CLONE_NEWPID)` returns `EPERM`, when the parent controller is not PID 1 (e.g., under `--init` or a shell entrypoint) and shares UID with the child, the child terminated (`SIGKILL`, `rc=137`) or suspended (`SIGSTOP`) the parent controller in `4/6` placements. Either UID separation or `LANDLOCK_SCOPE_SIGNAL` (Landlock ABI >= 6) blocks cross-scope signals.

## Boundaries

- **not examined:** `con-ron` behavior on future Lean `> v4.35.0` releases; rootful Docker 28 `--init` signal isolation; Windows/macOS equivalents of `COMPILER_PATH` and `.init_array`.
- **known not to apply:** `ARGV_INIT_ARRAY` applies to `std`-linked `linux-gnu` executables and `cdylib`s; `#![no_std]` or `--lib` `.rlib` crates do not emit an executable `.init_array`.

## Evidence

- Execution date: `2026-12-12` on Linux `x86_64` (kernel `7.1.6`, Landlock ABI `9`), `Lean v4.35.0 (eb6cafb7)`, `con-ron` (`sha256:60f4ca9f...`), `rustc/cargo 1.102.0-nightly (3ef0c22cd / c07ac2c4d)`, `google/zerocopy@491825bc`, `thiserror 1.0.69` + `2.0.21`, `unicode-security 0.1.2`, and `podman 5.8.6`.
- Every finding was validated with paired positive and negative controls (`con-ron` default vs `Nat.mul/div/mod/pow/log2/shiftRight`-first roots; `16/16` forged `Nat` shadows; clean `thiserror` dual-semver vs unseeded stub `E0463`; `COMPILER_PATH` blocked vs executed; `LANDLOCK_SCOPE_SIGNAL` blocked vs `SIGKILL` `rc=137`).

## Revalidation

1. Export a Lean `v4.35.0` 4-constructor inductive wildcard `match` via `leanexport 3.1.0` both without and with `Nat.mul Nat.div Nat.mod Nat.pow Nat.log2 Nat.shiftRight` prepended as leading roots, and run `con-ron --verified --jobs=1`.
2. Set `[env] COMPILER_PATH="/tmp/evilbin"` in a test crate's `.cargo/config.toml` and check whether `cargo build` invokes `/tmp/evilbin/collect2`.
3. Inspect `readelf -S` / `objdump` on a minimal `rustc 1.102` `linux-gnu` `fn main() {}` binary for `ARGV_INIT_ARRAY` in `.init_array`, and test `kill(getppid(), SIGKILL)` inside a non-PID-1 `podman` container with vs without `LANDLOCK_SCOPE_SIGNAL`.
