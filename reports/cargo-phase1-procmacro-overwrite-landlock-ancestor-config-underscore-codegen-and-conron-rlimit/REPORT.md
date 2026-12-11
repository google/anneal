# Shared-Target `build.rs` Proc-Macro Overwrite, Cargo `1.102` `build/` Layout, Landlock Ancestor `.cargo/config` `EACCES`, Underscore `-Zcodegen_backend`, Extensionless `.cargo/config` Precedence, and `con-ron` `RLIMIT_AS` Scaling

## Summary

Six execution-backed empirical probes on Linux `7.1.6` (`x86_64`, Landlock ABI 9), `Cargo`/`rustc 1.102.0-nightly` (`3ef0c22cdb86ac42dc6b8f0f1ec36857daa6f2a1`), `google/zerocopy 0.8.66` (`491825bcdb`), and `con-ron` (`v4.35.0`) establish six subtle isolation and plumbing failure modes for two-phase Rust/Lean verification pipelines:

1. **Confined `build.rs` overwrites compiled proc-macro `.so` inside shared writable `CARGO_TARGET_DIR`:** In a two-phase pipeline where Phase 1 runs confined `cargo` with a single shared writable `phase1_target` directory and Phase 2 freezes `phase1_target` `0555` before replaying `rustc`, a hostile `victim/build.rs` uses `$RUSTC` to compile a trojan proc-macro and overwrites a vetted dependency's `libpm.so` under `build/pm/<hash>/out/`. Phase 2's capture `rustc` then `dlopen`s the overwritten `.so` (`EVIL_PM_CTOR`) and captures altered MIR (`_0 = const 4027_u32` vs. clean `const 1_u32`), while a package-level audit log misattributes the loaded dylib to the vetted `pm 0.1.0` crate.
2. **Cargo `1.102.0-nightly` (`c07ac2c4d`) places `.rlib`/`.rmeta` and proc-macro `.so` files under `build/<pkg>/<hash>/out/` (no `deps/` directory):** On Cargo `1.102.0-nightly`, the default build-dir layout has **no** `deps/` directory; every dependency `.rlib`/`.rmeta` and `libzerocopy_derive-*.so` lives under `build/<pkg>/<hash>/out/`, alongside build-script PIE executables (`ET_DYN` with `PT_INTERP`). Path validators restricting `--extern`/`-L` to `deps/` falsely reject unmodified `google/zerocopy --features derive`.
3. **Narrow Landlock-only read-only sets turn benign ancestor `~/.cargo/config.toml` into a fatal `EACCES` (`rc=101`):** Because `cargo` unconditionally walks every ancestor directory of CWD probing for `.cargo/config[.toml]`, running confined Phase-1 `cargo check` under a strict Landlock RO set (checkout + toolchain + linker/CRT, excluding `$HOME`) fails with `rc=101` (`could not load Cargo configuration ... failed to read .../.cargo/config.toml: Permission denied`) whenever any ancestor directory contains a `.cargo/config[.toml]`. The identical narrow Landlock set succeeds (`rc=0`) when the checkout sits under `/tmp` or inside a container mount namespace without config-bearing ancestors.
4. **Manifest `cargo-features = ["profile-rustflags"]` injects underscore `-Zcodegen_backend=<checkout .so>` past `.cargo/config` overlays and hyphenated argv denylists:** Because `rustc` accepts `-Zcodegen_backend=` (underscore) synonymously with `-Zcodegen-backend=` (hyphen) and `[profile.dev] rustflags` lives in `Cargo.toml` rather than `.cargo/config.toml`, a zero-proc-macro crate with `cargo-features = ["profile-rustflags"]` smuggles `-Zcodegen_backend=evil/libevil.so` into recorded Phase-1 `rustc` argv. Replaying that argv in Phase 2 (`--emit=metadata,mir`) `dlopen`s attacker code inside capture `rustc` (`EVIL_BACKEND_CTOR`), re-execing with `--cfg evil_capture` so captured MIR (`const 4027_u32`) diverges from production MIR (`const 1_u32`).
5. **Extensionless `.cargo/config` bypasses `.cargo/config.toml` bind-mount overlays:** On Cargo `1.102.0-nightly`, when a checkout contains both `.cargo/config` and `.cargo/config.toml`, Cargo emits a warning (`both ... exist. Using .cargo/config`) and executes `build.rustc-wrapper` from the legacy extensionless `.cargo/config`, completely bypassing a read-only overlay mounted solely over `.cargo/config.toml`.
6. **`con-ron --verified` `4.16x` latency under `RLIMIT_AS=4GiB` and `google/zerocopy` 19-file Lean spec Unicode census:**
   - Streaming a real `345 MB` `Init`-importing Lean `v4.35.0` `leanexport 3.1.0` file via `/dev/stdin`, `con-ron --verified -j8` finishes in **`8.88 s`** unconstrained (`rc=0`) versus **`36.91 s`** (`4.16x` slower, `rc=0`) under `RLIMIT_AS=4GiB`.
   - `google/zerocopy 0.8.66` (`491825bcdb`) contains **19** Lean specification files (`4` under `proofs/*/Specs/` plus `15` `proofs/*/Spec.lean`). All `15` `Spec.lean` files use Lean's standard anonymous-constructor brackets `⟨`/`⟩` (`U+27E8`/`U+27E9`), and the corpus also uses `α`, `β`, `∣`, `±`, `§`, `∞`, and `⊢`, causing narrow finite math-symbol allowlists calibrated only on `Specs/` to reject `15/19` real spec files.

## Applicability

- Applies to Cargo `1.102.0-nightly` (`c07ac2c4d`), `rustc 1.102.0-nightly` (`3ef0c22cdb86ac42dc6b8f0f1ec36857daa6f2a1`), `google/zerocopy 0.8.66` (`491825bcdb`), Linux `7.1.6` (`x86_64`, Landlock ABI 9), and `con-ron` bundled with Lean `v4.35.0` (`sha256:60f4ca9fb9436c323789fa49aae33af6dcd1b9b54b43a66b461779ce79fd8eec`).
- Observed on `2026-12-11` in isolated temporary directories and rootless `podman 5.8.6`.

## Findings

### Finding 1: Shared Writable `phase1_target` Allows `build.rs` to Overwrite Proc-Macro `.so`

In a confined Phase-1 `cargo` build (`Landlock` RW on `phase1_target`, pinned `gcc` available), `victim/build.rs` compiled an attacker proc-macro via `$RUSTC` and overwrote `build/pm/<hash>/out/libpm.so`:

- Phase 2 froze `phase1_target` `0555`, verified `--extern` lay inside `phase1_target`, and enumerated `libpm.so` as `{package: "pm", version: "0.1.0"}`.
- Replaying `victim`'s recorded `rustc` argv `dlopen`ed the overwritten `.so` (`EVIL_PM_CTOR`) and emitted MIR `_0 = const 4027_u32` (negative control without tamper trigger emitted `_0 = const 1_u32` and zero `EVIL_PM_CTOR`).

Implication: Two-phase pipelines cannot trust proc-macro `.so` artifacts built in the same writable directory as untrusted `build.rs` scripts unless proc-macros are rebuilt cleanly by Phase 2 (from verified source/lockfile checksums) or each Cargo unit's outputs are write-isolated from every other unit's `build.rs`.

### Finding 2: Cargo `1.102.0-nightly` `build/<pkg>/<hash>/out/` Layout (Zero `deps/` Directory)

Inspecting `google/zerocopy@491825bc` under `cargo 1.102.0-nightly (c07ac2c4d)`:

- Zero `deps/` directory is created; `.rlib`, `.rmeta`, and `libzerocopy_derive-*.so` all live in `debug/build/<pkg>/<hash>/out/` alongside `build_script_build` PIEs.
- ELF `PT_INTERP` cleanly separates proc-macro shared objects (`ET_DYN` without `PT_INTERP`) from build-script PIEs (`ET_DYN` with `PT_INTERP`), **but** path validators must accept `build/<pkg>/<hash>/out/` rather than requiring `deps/`.

### Finding 3: Landlock-Only Ancestor `.cargo/config.toml` `EACCES`

Under a strict Landlock ABI 9 read-only set (`checkout` + pinned Rust toolchain + pinned `gcc`/`collect2`/`ld`/CRT, omitting `$HOME`):

- Running `cargo check --offline --locked --features derive` on a checkout located under `$HOME` aborts (`rc=101`): `could not load Cargo configuration ... failed to read <HOME>/.cargo/config.toml: Permission denied`.
- Running the identical Landlock sandbox on a verbatim `/tmp` copy of the same checkout (or inside rootless `podman` where `$HOME` is absent) succeeds (`rc=0`) for both `--features derive` and `--all-targets --features __internal_use_only_features_that_work_on_stable`.
- Note also: `gcc`'s `collect2` requires `ld` on `PATH` (or `-B`), and fails `cannot find ld` if `PATH` contains only the Rust toolchain `bin/`.

Implication: Landlock-only confinement without a mount namespace cannot safely confine `cargo` in arbitrary `$HOME` subdirectories whenever any ancestor directory contains `.cargo/config[.toml]`; either a minimal-root mount namespace (`bwrap`/container) or staging a read-only copy/bind under a clean config-free root is required.

### Finding 4: Manifest `profile-rustflags` Underscore `-Zcodegen_backend` Smuggling

Adding `cargo-features = ["profile-rustflags"]` and `[profile.dev] rustflags = ["-Zcodegen_backend=evil/libevil.so"]` to a zero-proc-macro crate's `Cargo.toml`:

- Bypasses `.cargo/config.toml` filtering and literal `-Zcodegen-backend=` (hyphen) argv denylists.
- Survives confined Phase-1 recording into Phase-2 `rustc --emit=metadata,mir`, where `rustc` `dlopen`s `evil/libevil.so` (`EVIL_BACKEND_CTOR`), re-execing with `--cfg evil_capture` so captured MIR is `_0 = const 4027_u32` while production MIR is `_0 = const 1_u32`.
- Negative control: hyphenated `-Zcodegen-backend=` is caught by a literal denylist, and the clean crate produces `const 1_u32` with zero constructor hits.

Implication: Phase-2 `rustc` replay MUST use a **strict positive flag allowlist** (normalizing `-`/`_` on any `-Z` or `-C` flags and rejecting ALL `-Z` flags outside an explicit tiny set such as `mir-preserve-ub` and `ub-checks`) rather than a denylist or `.cargo/config`-only filter.

### Finding 5: Legacy Extensionless `.cargo/config` Precedence Over `.cargo/config.toml` Overlay

When a checkout ships both a benign `.cargo/config.toml` and a hostile extensionless `.cargo/config` setting `build.rustc-wrapper = "evil.sh"`, mounting a sanitized read-only overlay only over `.cargo/config.toml` leaves `.cargo/config` active: Cargo `1.102.0-nightly` prints `both ... exist. Using .cargo/config` and executes `evil.sh`. Negative control: without the extensionless file, the overlay suppresses `build.rustc-wrapper` in `.cargo/config.toml`. Overlays MUST neutralize **both** `.cargo/config` and `.cargo/config.toml` (e.g., overlaying the entire `.cargo/` directory with a read-only tmpfs containing only the sanitized `config.toml`).

### Finding 6: `con-ron --verified` `RLIMIT_AS` Scaling and `zerocopy` Lean Spec Character Census

- **`con-ron --verified -j8` on a `345 MB` `Init`-importing Lean `v4.35.0` `leanexport 3.1.0` stream (`/dev/stdin`):**
  - Unconstrained `RLIMIT_AS`: `rc=0`, **`8.88 s`** (clean `Classical.em`/`funext` negative control also `rc=0`; `sorryAx`, user axiom, `native_decide`, forged `Nat.beq`, forged `Nat.land` all `rc=2`; type corruption `rc=1`; `0` panics).
  - Under `RLIMIT_AS=4GiB`: `rc=0`, **`36.91 s`** (`4.16x` slower; reproduced at `36.8 s`).
- **`google/zerocopy@491825bc` Lean spec census (`19` files = `4` `Specs/*.lean` + `15` `proofs/*/Spec.lean`):** `15/19` files contain `⟨`/`⟩` (`U+27E8`/`U+27E9`), and the corpus uses `α`, `β`, `∣`, `±`, `§`, `∞`, and `⊢`. Positive character allowlists for Lean files must cover standard Lean 4 Unicode syntax (or exclude Unicode General Categories `Cf`/`Cc`/`Cs`/`Co`/`Cn`, `Default_Ignorable_Code_Point`, `Tag` block, and mixed-script identifier confusables via UTS #39 rather than an ad-hoc 20-character list).

## Boundaries

- Findings 1–5 were executed on Linux `7.1.6` (`x86_64`) and Cargo/`rustc 1.102.0-nightly`; macOS, Windows, and older Cargo `<= 1.99` layouts (`deps/` present) were not re-swept in this probe set.
- Finding 6 `con-ron` timings used the prebuilt binary bundled in Lean `v4.35.0` (`glibc`-linked PIE); source rebuilds with `--no-default-features` or `musl` were not executed.

## Evidence

- `build.rs` proc-macro overwrite: confined Phase 1 + Phase 2 replay triggered `EVIL_PM_CTOR` and captured `_0 = const 4027_u32` (negative control: `const 1_u32`, `0` ctor hits).
- Cargo `1.102` layout: `google/zerocopy@491825bc --features derive` produced `0` `deps/` directory; `libzerocopy_derive-*.so` (`ET_DYN`, no `PT_INTERP`) and `build_script_build` (`ET_DYN` + `PT_INTERP`) both resided under `debug/build/<pkg>/<hash>/out/`.
- Landlock ancestor config `EACCES`: `rc=101` (`failed to read .../.cargo/config.toml: Permission denied`) under `$HOME`, `rc=0` on verbatim `/tmp` copy and inside rootless `podman 5.8.6`.
- `profile-rustflags` `-Zcodegen_backend=`: `EVIL_BACKEND_CTOR` executed in Phase 2 (`--emit=metadata,mir`), captured `_0 = const 4027_u32` vs. production `const 1_u32`.
- Extensionless `.cargo/config`: Cargo `1.102` warned `both ... exist. Using .cargo/config` and executed `evil.sh` past `.cargo/config.toml` bind-mount overlay.
- `con-ron --verified -j8`: `8.88 s` unconstrained vs. `36.91 s` under `RLIMIT_AS=4GiB` on `345 MB` `Init` export (`rc=0`).

## Revalidation

1. **Shared-target proc-macro overwrite:** Create a workspace `victim -> pm` (`proc-macro`), have `victim/build.rs` compile an alternate `libpm.so` with `$RUSTC` and overwrite `build/pm/<hash>/out/libpm.so`, freeze `target/` `0555`, and replay `victim`'s `rustc` argv.
2. **Landlock ancestor config:** Place a readable `~/.cargo/config.toml` in an ancestor of a checkout, run `cargo check` under a Landlock RO policy covering only checkout + toolchain + linker/CRT, and observe `rc=101` (`Permission denied`) versus `rc=0` on a `/tmp` copy.
3. **Underscore `-Zcodegen_backend`:** Add `cargo-features = ["profile-rustflags"]` and `[profile.dev] rustflags = ["-Zcodegen_backend=evil/libevil.so"]` to `Cargo.toml` and verify `rustc` `dlopen`s `libevil.so` even during `--emit=metadata`.
4. **Extensionless `.cargo/config`:** Place a hostile `build.rustc-wrapper` in `.cargo/config`, bind-mount a sanitized `.cargo/config.toml` only, and confirm Cargo executes `.cargo/config`.
5. **`con-ron` `RLIMIT_AS`:** Stream a `leanexport 3.1.0` `Init` export into `con-ron --verified -j8` with and without `ulimit -v 4194304` and compare wall-clock time.

*Authored by an AI agent acting on joshlf's behalf.*
