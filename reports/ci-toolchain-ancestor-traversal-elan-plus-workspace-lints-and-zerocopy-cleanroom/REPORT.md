# CI Toolchain Ancestor Traversal (`rustup`/`cargo`/`elan`/`lake`), `--cap-lints` Bypass of `#![forbid]`, and Air-Gapped `google/zerocopy` Clean-Room Vendor Topologies

## Summary

Four empirical platform traps govern any hardened Rust/Lean CI entry point invoked near an untrusted repository checkout:

1. **Four-tool upward ancestor hijack and silent `lean +toolchain` failure:** When a tool runs from a subdirectory nested beneath an untrusted workspace (`<untrusted>/_tool`), bare `rustc`, `cargo`, `lean`, and `lake` all walk upward to `<untrusted>/rust-toolchain.toml` (which can execute arbitrary binaries via `[toolchain] path = "..."`) and `<untrusted>/lean-toolchain` (which switches toolchains or triggers remote HTTPS downloads from `github.com` when uncached). Unlike `rustc +<tc>` and `RUSTUP_TOOLCHAIN`, invoking `lean +leanprover/lean4:v4.35.0 --version` **silently ignored the `+toolchain` argument (`rc=0`) and executed the ancestor `v4.28.0` toolchain instead**; only `ELAN_TOOLCHAIN` or invoking direct toolchain prefix binaries (`<prefix>/bin/{rustc,cargo,lean,lake}`) or running from a sibling directory outside the untrusted tree was immune.
2. **Cargo `--cap-lints allow` defeats crate-level `#![forbid(unsafe_code)]`, while `[workspace.lints]` cannot:** Under Cargo `1.102.0-nightly` (`edition = "2024"`), `[workspace.lints.rust] unsafe_code = "allow"` and `RUSTFLAGS="-A unsafe_code"` cannot weaken `#![deny(unsafe_code)]` or `#![forbid(unsafe_code)]` (`rc=101`), whereas passing `--cap-lints allow` (as Cargo does automatically for non-workspace dependencies) compiles `#![forbid(unsafe_code)]` containing `unsafe` items cleanly (`rc=0`).
3. **Cargo forbids combining `branch` and `rev` on Git dependencies:** Specifying both `branch` and `rev` in `Cargo.toml` fails manifest parsing (`rc=101`), so Cargo manifests alone cannot simultaneously constrain a branch policy and pin an immutable commit SHA.
4. **Masking `zerocopy/.cargo/config.toml` breaks even `--lib --no-default-features --offline --locked`:** On unmodified `google/zerocopy@491825bc` inside an air-gapped read-only `bubblewrap` mount (requiring `--tmpfs /tmp` so `cc`/`lld` do not abort with `SIGABRT`), masking `.cargo/config.toml` fails because Cargo validates `[dev-dependencies]` (`elain`) in `Cargo.lock` even under `--lib --no-default-features`. Placing an external disjoint consumer crate outside the `zerocopy` tree and passing explicit `--config source.crates-io.replace-with="vendored-sources"` + `--config source.vendored-sources.directory="<zc>/vendor"` builds unmodified `zerocopy` with `derive` cleanly offline in `6.10s`, locking only `6` runtime/derive packages without resolving `[dev-dependencies]`.

## Applicability

- **Direct execution subjects:** `rustup 1.29.3 (edbc831ce)`, `rustc 1.102.0-nightly (3ef0c22cd)` / `cargo 1.102.0-nightly (c07ac2c4d)`, `elan 4.2.1 (3d5138e15)`, `Lean 4.28.0-rc1 (3b0f2862)` and `Lean 4.35.0 (eb6cafb7)` (`Lake 5.0.0`), `bubblewrap 0.12.0`, and `google/zerocopy` `0.8.66` at `491825bcdbd10e1357c10658819c148da26a9cdd` on Linux `x86_64` (kernel `7.1.6`).
- **Compiler `--cfg` drift matrix:** Additionally executed `zerocopy/build.rs` across `rustc 1.84.0`, `1.96.0`, `1.100.0`, `1.101.0-nightly (2026-09-30)`, and `1.102.0-nightly (2026-11-11)`.
- **Relationship among subjects:** Characterizes how proxy multiplexers (`rustup`, `elan`) and Cargo manifest/config discovery interact with untrusted checkout directories and with a real vendored first-customer Rust workspace (`google/zerocopy`).

## Findings

### 1. Upward Ancestor Traversal Across `rustup`, `cargo`, `elan`, and `lake`

Basis: execution

A temporary tree was constructed with an untrusted root `<root>/user_repo/` containing:
- `<root>/user_repo/rust-toolchain.toml` pointing `[toolchain] path = "<root>/evil_tc"` (with stub `bin/rustc` and `bin/cargo` scripts),
- `<root>/user_repo/lean-toolchain` containing `leanprover/lean4:v4.28.0` (while the host default was `v4.28.0-rc1`),
- a nested subdirectory `<root>/user_repo/_tcb`, and
- a sibling directory `<root>/sibling_tcb` outside `user_repo/`.

| Invocation | Working Directory | Exit Code | Observed Behavior |
| :--- | :--- | :---: | :--- |
| `rustc --version` | `user_repo/_tcb` | `0` | Hijacked: executed `<root>/evil_tc/bin/rustc` (`HIJACKED_RUSTUP_RUSTC:...`) |
| `cargo --version` | `user_repo/_tcb` | `0` | Hijacked: executed `<root>/evil_tc/bin/cargo` (`HIJACKED_RUSTUP_CARGO:...`) |
| `RUSTUP_TOOLCHAIN=<tc> rustc --version` | `user_repo/_tcb` | `0` | Safe: ran pinned `rustc 1.102.0-nightly` |
| `rustc +<tc> --version` / `cargo +<tc> --version` | `user_repo/_tcb` | `0` | Safe: ran pinned `rustc`/`cargo 1.102.0-nightly` |
| `<sysroot>/bin/rustc --version` (direct binary) | `user_repo/_tcb` | `0` | Safe: bypassed `rustup` multiplexer completely |
| `rustc --version` | `sibling_tcb` | `0` | Safe: no ancestor `rust-toolchain.toml` |
| `lean --version` / `lake --version` | `user_repo/_tcb` | `0` | Hijacked: silently switched from default `v4.28.0-rc1` to ancestor `v4.28.0` |
| `lean +leanprover/lean4:v4.35.0 --version` | `user_repo/_tcb` | `0` | **Silent bypass:** ignored `+leanprover/lean4:v4.35.0`, exited `0`, and still executed ancestor `v4.28.0` |
| `ELAN_TOOLCHAIN=leanprover/lean4:v4.35.0 lean --version` | `user_repo/_tcb` | `0` | Safe: ran `v4.35.0` |
| `<prefix>/bin/lean --version` (direct binary) | `user_repo/_tcb` | `0` | Safe: bypassed `elan` multiplexer completely |
| `lean --version` | `sibling_tcb` | `0` | Safe: ran host default `v4.28.0-rc1` |
| `lean --version` with uncached `attacker/lean4:backdoor` in ancestor `lean-toolchain` inside `unshare --net` | `user_repo/_tcb` | `1` | Attempted remote download from `github.com` (`Could not resolve host: github.com`), demonstrating auto-download RCE exposure on networked CI runners |

**Design consequence:** Placing trusted tooling inside a subdirectory of an untrusted CI workspace (such as `$GITHUB_WORKSPACE/_tcb`) exposes all four toolchains to ancestor config/proxy hijacking, and `+toolchain` shorthand does **not** protect `lean` under `elan 4.2.1`. Trusted orchestrators must run from a sibling directory outside the untrusted checkout and invoke direct toolchain prefix binaries rather than `rustup`/`elan` proxies.

### 2. Cargo `[workspace.lints]`, `RUSTFLAGS`, `--cap-lints`, and Git `branch`+`rev` Exclusion

Basis: execution

In a Cargo `1.102.0-nightly` (`edition = "2024"`) workspace setting `[workspace.lints.rust] unsafe_code = "allow"`:

| Crate / Invocation | Exit Code | Result |
| :--- | :---: | :--- |
| Member inheriting `[lints] workspace = true` (default) | `0` | Allowed `unsafe` |
| Member inheriting workspace lints + `RUSTFLAGS="-D unsafe_code"` or `"-F unsafe_code"` | `101` | Rejected `unsafe` |
| Member with `#![deny(unsafe_code)]` (default or `RUSTFLAGS="-A unsafe_code"`) | `101` | Rejected `unsafe` |
| Member with `#![forbid(unsafe_code)]` (default or `RUSTFLAGS="-A unsafe_code"`) | `101` | Rejected `unsafe` |
| Member with `#![forbid(unsafe_code)]` + `cargo rustc -- --cap-lints allow` | `0` | **Bypassed `#![forbid(unsafe_code)]`** in `0.03s` |

Separately, declaring `foo = { git = "...", branch = "main", rev = "<40-hex>" }` in `Cargo.toml` fails manifest parsing immediately (`rc=101`: `Only one of 'branch', 'tag' or 'rev' is allowed`).

### 3. Air-Gapped Clean-Room Topologies on Unmodified `google/zerocopy@491825bc`

Basis: execution

Unmodified `google/zerocopy` (`0.8.66`, which commits `.cargo/config.toml`, `Cargo.lock`, `[workspace]`, and `vendor/`) was exported via `git archive` and mounted read-only (`/zc`) inside `bwrap --unshare-net` with empty `CARGO_HOME`, separate writable `CARGO_TARGET_DIR`, and `--tmpfs /tmp`.

- **Writable `/tmp` requirement:** Without `--tmpfs /tmp` inside read-only `bwrap`, `cc`/`lld` aborted with `SIGABRT`.
- **Native checkout with `.cargo/config.toml` intact (`1a`, `1b`):** Both `cargo check --lib --offline --locked --features derive` (`6` crates, `6.20s`, `rc=0`) and `--all-targets` (`~28` dev crates including `testutil`, `rc=0`) succeeded completely offline.
- **Masking `.cargo/config.toml` (`2a`, `2b`):** Overlaying an empty `.cargo/config.toml` caused **even `cargo check --lib --offline --locked --no-default-features` to fail (`rc=101`: `no matching package named 'elain' found`)**, because Cargo resolves all `[dev-dependencies]` recorded in `Cargo.lock` against configured sources even when building `--lib --no-default-features`.
- **Disjoint external consumer crate (`3a` vs `3b`):** A separate `verifier_harness` crate outside `/zc` with `zerocopy = { path = "/zc", features = ["derive"] }` failed offline (`3a`, `rc=101`: `no matching package named 'proc-macro2' found`) because Cargo ignores a `path` dependency's `.cargo/config.toml`. Passing explicit CLI config `--config 'source.crates-io.replace-with="vendored-sources"' --config 'source.vendored-sources.directory="/zc/vendor"'` succeeded (`3b`, `rc=0`, `6.10s`), locking only `6` runtime/derive packages (`proc-macro2`, `unicode-ident`, `quote`, `syn`, `zerocopy-derive`, `zerocopy`) while completely excluding `zerocopy`'s `[dev-dependencies]`.
- **5-compiler `zerocopy/build.rs` `--cfg` matrix:** Invoking `zerocopy/build.rs` across five installed `rustc` versions showed `3` version-gated `no_zerocopy_*` cfgs on `rustc 1.84.0` (`no_zerocopy_allocator_api_1_100_0`, `no_zerocopy_simd_x86_avx12_1_89_0`, `no_zerocopy_aarch64_simd_be_1_87_0`), `1` on `rustc 1.96.0` (`no_zerocopy_allocator_api_1_100_0`), and `0` across `1.100.0`, `1.101.0-nightly (2026-09-30)`, and `1.102.0-nightly (2026-11-11)` (all `rc=0`).

## Boundaries

- **not examined:** macOS and Windows proxy behavior (`rustup.exe` / `elan.exe` path normalization and NTFS junction traversal), and `cargo` workspaces using `[patch.crates-io]` inside `.cargo/config.toml` alongside disjoint consumers.
- **known not to apply:** `elan` `+toolchain` argument parsing was observed on `elan 4.2.1` invoking the `lean` proxy binary (`lean +<tc> --version`); `elan run <tc> <cmd>` uses explicit subcommand syntax rather than `+tc` proxy shorthand.
- **non-generalization:** The `0` `no_zerocopy_*` cfg stabilization holds for `zerocopy 0.8.66` on `rustc >= 1.100.0`; future `zerocopy` releases adding newer MSRV probes can reintroduce version-dependent cfgs.

## Evidence

- Execution date: `2026-12-12` on Linux `x86_64` (kernel `7.1.6`), `rustup 1.29.3`, `rustc 1.102.0-nightly (3ef0c22cd)`, `cargo 1.102.0-nightly (c07ac2c4d)`, `elan 4.2.1`, `Lean 4.28.0-rc1` (`3b0f2862`) / `v4.35.0` (`eb6cafb7`), `bwrap 0.12.0`, and `google/zerocopy@491825bcdbd10e1357c10658819c148da26a9cdd`.
- Observed command exit codes and stderr/stdout transcripts are recorded in the tables and prose above (including negative controls: hijacked stub execution under `user_repo/_tcb`, DNS failure on `github.com` inside `unshare --net`, `--cap-lints allow` compilation of `#![forbid(unsafe_code)]`, `rc=101` `elain` and `proc-macro2` failures under masked/unconfigured offline `zerocopy`).

## Revalidation

1. Create `/tmp/reval/user_repo/{rust-toolchain.toml,lean-toolchain,_tcb}` with a stub `path = ...` toolchain and an alternate installed Lean toolchain; run `rustc --version`, `cargo --version`, `lean --version`, and `lean +<other> --version` from `_tcb`, then compare against direct `<sysroot>/bin/rustc` and `<prefix>/bin/lean`.
2. Compile a crate with `#![forbid(unsafe_code)]` containing `pub unsafe fn u() {}` via `cargo rustc -- --cap-lints allow` and check whether exit code remains `0`.
3. Export `google/zerocopy` via `git archive` into a read-only `bwrap --unshare-net --tmpfs /tmp` mount and compare masked `.cargo/config.toml` (`cargo check --lib --offline --locked --no-default-features`) against an external path-dependency harness supplied with `--config source.crates-io.replace-with="vendored-sources"` and `--config source.vendored-sources.directory="/zc/vendor"`.
