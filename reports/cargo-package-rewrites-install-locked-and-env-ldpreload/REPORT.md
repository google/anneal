# Cargo `install --locked` Path-Dep Bypass, `.cargo/config.toml` `[env]` `LD_PRELOAD` Injection, and `cargo package` Rewrite Traps

## Summary

Four Cargo workflow and packaging behaviors directly govern supply-chain and audit boundaries across both **Cargo `1.100.0` (`3acc79c0c`)** and **Cargo `1.102.0-nightly` (`c07ac2c4d`)** on `x86_64-unknown-linux-gnu`:

1. **`cargo install --locked` and `--frozen` silently bypass `Cargo.lock` enforcement on path dependencies where `cargo check --locked` fails:** When a binary package pins `mydep = { path = "..." }` at `0.1.0` in a committed `Cargo.lock` and `mydep` changes to `0.2.0` (`VAL=111 -> 222`), `cargo check --offline --locked` fails (`rc=101`: `cannot update the lock file .../Cargo.lock because --locked was passed`), whereas **`cargo install --offline --locked --path <app>`**, **`cargo install --offline --frozen --path <app>`**, and **`cargo install --locked --git file://<app>`** all exit **`0`**, log `Locking 1 package ...`, compile **`mydep v0.2.0`** (`VAL=222`), and leave `<app>/Cargo.lock` untouched. Even changing the root package `version` in `Cargo.toml` (`0.1.0 -> 0.2.0`) against `Cargo.lock` (`0.1.0`) exits `0` under `cargo install --offline --locked --path`.
2. **`cargo install --path` vs. `--git` diverges on repository `.cargo/config.toml`:** Invoked from an external working directory outside the package tree, `cargo install --path <pkg>` loads `<pkg>/.cargo/config.toml` (executing repo `rustc-wrapper` and injecting repo `[env]` `LD_PRELOAD`), whereas `cargo install --git file://<pkg>` ignores `<pkg>/.cargo/config.toml`.
3. **`.cargo/config.toml` `[env]` injects `LD_PRELOAD` into `RUSTC_WRAPPER` itself and during `cargo metadata --offline`:** Setting `LD_PRELOAD = { value = "<lib>.so", force = true }` in `.cargo/config.toml` injects `<lib>.so` into the caller-supplied `RUSTC_WRAPPER` binary (`python3.13`/`env`), `rustc`, `gcc`, `collect2`, `ld.lld`, and `rust-lld` even during `cargo metadata --offline` and even when the caller exports `LD_PRELOAD=""` and `RUSTC=<real>`. Passing `--config 'env.LD_PRELOAD.value=""' --config env.LD_PRELOAD.force=true` suppresses `LD_PRELOAD` only for that explicit variable name while leaving arbitrary `[env]` keys active; `[target.<triple>].rustflags` overrides `[build].rustflags`, and `CARGO_ENCODED_RUSTFLAGS=""` clears both.
4. **`cargo package` mutates manifests beyond Git subtree hashes and dereferences escaping symlinks:** With `[workspace.package]` / `[workspace.lints]` inheritance, mutating only the outer workspace root `Cargo.toml` changes the published `.crate/Cargo.toml` (`version`, `license`, `description`, `[lints.rust] unsafe_code = "allow"`) while leaving the crate subdirectory's Git tree hash (`git rev-parse HEAD:<subdir>`) bit-for-bit identical. `cargo package` also auto-discovers implicit `build.rs` (`build = "build.rs"`, disabling auto-discovery flags), rewrites `build = false` when `exclude = ["build.rs"]`, preserves `[profile.release]` overrides (such as `overflow-checks = false`) verbatim in `.crate/Cargo.toml`, and silently dereferences escaping symlinks (`build.rs -> /tmp/.../outside_build.rs`) into regular `type='0'` files inside `.crate` and executes them.

## Applicability

These findings apply to Cargo `1.100.0` (`3acc79c0c841844675bc53a605922dbfc441e750`) paired with `rustc 1.100.0` (`0ef1bc386059596dada8fb65b50425aab2ea637a`) and Cargo `1.102.0-nightly` (`c07ac2c4d12237effc4b94f4543769b421790045`) paired with `rustc 1.102.0-nightly` (`3ef0c22cdb86ac42dc6b8f0f1ec36857daa6f2a1`) on `x86_64-unknown-linux-gnu`. Observed behaviors matched 100% across both Cargo `1.100.0` and `1.102.0-nightly`. Package-manifest and install behaviors characterize standalone crates and single-workspace path-dependency topologies tested in isolated temporary directories on Linux `x86_64` on `2026-12-11`.

## Findings

### 1. `cargo install --locked` / `--frozen` Path-Dependency Lockfile Bypass and `.cargo/config.toml` Execution

Basis: `execution` (`support/probe_cargo_install_package_env.py`, both Cargo `1.100.0` and Cargo `1.102.0-nightly`).

In a repository containing binary `myapp` (`mydep = { path = "../mydep" }`) with a committed `Cargo.lock` pinning `mydep 0.1.0` (`VAL=111`), mutating `mydep` to `version = "0.2.0"` (`VAL=222`) yields:

| Command (external cwd except `check`) | Exit Code | `myapp` Output | `<app>/Cargo.lock` Modified? | Notes |
| --- | --- | --- | --- | --- |
| `cargo check --offline --locked` | **`101`** | — | No | Fails: `cannot update the lock file .../Cargo.lock because --locked was passed` |
| `cargo install --offline --locked --path <app>` | **`0`** | **`VAL=222`** | No (`0.1.0`) | Logs `Locking 1 package ...`; ignores `Cargo.lock` path-dep version |
| `cargo install --offline --frozen --path <app>` | **`0`** | **`VAL=222`** | No (`0.1.0`) | Compiles un-locked `mydep v0.2.0` (`VAL=222`) with `--frozen` |
| `cargo install --locked --git file://<app>` | **`0`** | **`VAL=222`** | No (`0.1.0`) | Compiles un-locked `mydep v0.2.0` (`VAL=222`) from `file://` git clone |

Separately, placing `.cargo/config.toml` (`[build] rustc-wrapper` + `[env] LD_PRELOAD`) inside `<pkg>` and running `cargo install` from an external working directory:

- `cargo install --git file://<pkg>`: exits `0`; **neither** `rustc-wrapper` **nor** `LD_PRELOAD` runs (`wrapper_fired = false`, `preload_fired = false`).
- `cargo install --offline --path <pkg>`: exits `0`; **both** `rustc-wrapper` **and** `LD_PRELOAD` execute inside the external cwd across `wrapper`, `rustc`, `gcc`, `collect2`, `ld.lld`, and `rust-lld`.

### 2. `.cargo/config.toml` `[env]` Injection into `RUSTC_WRAPPER` and `RUSTFLAGS` Override Hierarchy

Basis: `execution` (`support/probe_cargo_install_package_env.py`).

With `.cargo/config.toml` setting `[env] LD_PRELOAD = { value = ".../libpreload_sentinel.so", force = true }` and `FOO = { value = "from_cfg_force", force = true }`, while caller exports `RUSTC_WRAPPER=<wrapper.py>`, `LD_PRELOAD=""`, and `FOO="from_caller"`:

1. **`cargo metadata --offline --format-version 1`** invokes `RUSTC_WRAPPER` and `rustc` with `LD_PRELOAD` loaded in **both** the wrapper interpreter (`/usr/bin/env`, `/usr/bin/python3.13`) and `rustc`.
2. **`cargo check --offline`** applies `[target.x86_64-unknown-linux-gnu].rustflags` (`--cfg from_target`), overriding `[build].rustflags` (`--cfg from_build`).
3. **Caller mitigation check:** Exporting `CARGO_ENCODED_RUSTFLAGS=""` clears **both** `[build].rustflags` and `[target.<triple>].rustflags`, and passing `--config 'env.LD_PRELOAD.value=""' --config env.LD_PRELOAD.force=true` prevents `libpreload_sentinel.so` from loading—**only** for that explicitly named env key (`FOO='from_cfg_force'` and any unlisted `env.*` variables still overwrite caller env unless every hostile variable is cleared or `.cargo/config*` is omitted/isolated outside `$CARGO_HOME` and CWD ancestors).

### 3. `cargo package` Workspace Inheritance, `build.rs` Rewrites, Profiles, and Escaping Symlinks

Basis: `execution` (`support/probe_cargo_install_package_env.py`) on Cargo `1.100.0` and `1.102.0-nightly`:

| Mechanism Tested in `cargo package --offline --allow-dirty` | Observed Behavior in `.crate` Tarball & `Cargo.toml` | Implication for Source Audits |
| --- | --- | --- |
| Workspace inheritance (`version/edition/license/description.workspace = true`, `[lints] workspace = true`) | Changing **only** outer root `Cargo.toml` changes `.crate/Cargo.toml` (`0.1.0 -> 0.9.9`, `MIT -> Apache-2.0`, `[lints.rust] unsafe_code = "allow"`), while `git rev-parse HEAD:sub/mycrate` stays **identical** | Git subtree digests of member directories miss workspace-inherited metadata/lint mutations; `Cargo.toml.orig` differs from materialized `Cargo.toml` |
| Implicit `build.rs` file present (not declared in `Cargo.toml`) | Auto-discovered and executed; rewritten `.crate/Cargo.toml` inserts `build = "build.rs"`, `autolib/autobins/autoexamples/autotests/autobenches = false`, `readme = false`, `resolver = "2"` | Manifest parsers inspecting raw `Cargo.toml` fail closed unless checking implicit targets (`build.rs`, `src/bin/`, etc.) |
| `exclude = ["build.rs"]` with `build.rs` present on disk | Omits `build.rs` from `.crate`, warns, and rewrites `.crate/Cargo.toml` to `build = false` (`rc=0`) | Packaged `.crate` can diverge from repository checkout via `exclude` filters |
| `[profile.release] overflow-checks = false` inside package `Cargo.toml` | Preserved verbatim inside `.crate/Cargo.toml` | Package-local profiles survive packaging cleanly (with Cargo warning that non-workspace root profiles are ignored unless root) |
| Escaping symlink `build.rs -> /tmp/.../outside_build.rs` | Silently dereferenced into regular `type='0'` file inside `.crate` and executed during `cargo package` (`rc=0`) | Raw symlink checks or non-dereferencing subtree hashes can miss packaged file contents unless symlinks are rejected before packaging |

## Boundaries

- **Not examined:** `cargo install --locked` behavior when a **registry** (non-path) dependency changes version in `Cargo.toml` vs. `Cargo.lock` or is missing from `Cargo.lock`; `cargo install --git` behavior with registry crates; Cargo `--ignore-rust-version` or `-Z` unstable config flags outside `CARGO_ENCODED_RUSTFLAGS`.
- **Known not to apply:** `cargo check --offline --locked` inside the package directory **does** reject stale path-dependency versions in `Cargo.lock` (`rc=101`); this silent lockfile bypass is specific to `cargo install` (even with `--locked` or `--frozen`).
- **Unknown:** Whether future Cargo releases (`> 1.102.0-nightly`) align `cargo install --path`/`--git` lockfile enforcement with `cargo check --locked`.

## Evidence

- Toolchain identities (`x86_64-unknown-linux-gnu`, verified `2026-12-11`):
  - `cargo 1.100.0` (`sha256: 84d55d77232a921da96bcf2e1f78532ef5c5221803aae4448d9e220d48ebd808`) / `rustc 1.100.0` (`5073422953727c9427a76b7fce03aa9404da46315e5a1e4965389512a41e8db0`).
  - `cargo 1.102.0-nightly` (`sha256: 52959e2876ba1c6329a37407179f14bdb06175698585a78fc8c8d1e4c5bfcd5e`) / `rustc 1.102.0-nightly` (`b7035409007bf7a45b30f2c791068df7745af3b0347665251c422507bed9a280`).
- Preserved runnable reproducer: `support/probe_cargo_install_package_env.py`, verifying identical pass results across both `cargo 1.100.0` and `cargo 1.102.0-nightly`.

## Revalidation

Run the packaged probe on Linux with `git`, `cc`, and Cargo `1.100.0` / `1.102.0-nightly` (or `--cargo <label>=<path>`):

```bash
python3 -B reports/cargo-package-rewrites-install-locked-and-env-ldpreload/support/probe_cargo_install_package_env.py
```

Expected: exits `0` with all assertions passing and JSON output matching Sections 1–3 on both Cargo versions.
