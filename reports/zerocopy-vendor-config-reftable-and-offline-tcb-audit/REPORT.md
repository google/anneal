# `zerocopy` Vendored Config Isolation, `git` `reftable` Packaging Failure, and Offline Multi-Component TCB Audit Correspondence

## Summary

1. **Blindly shadowing `.cargo/config.toml` breaks offline `google/zerocopy` builds (`rc=101`), whereas re-synthesizing validated `[source.*]` vendoring while stripping `[env]` restores offline execution (`rc=0`):** Unmodified `google/zerocopy@d633d6be` ships `.cargo/config.toml` declaring both `[env] __ZEROCOPY_LOCAL_DEV = "1"` and `[source.crates-io] replace-with = "vendored-sources"` (`directory = "vendor"`). Masking `.cargo/config.toml` with an empty file inside `bwrap` causes `cargo check --offline --locked --lib --features derive` to fail immediately (`rc=101`: `no matching package named elain found`), whereas mounting a re-synthesized config containing strictly `[source.crates-io]` + `[source.vendored-sources]` (dropping `[env]`) passes cleanly in `5.16 s` (`rc=0`, vs. `5.05 s` intact).
2. **`google/zerocopy` implicit `[workspace]` members and dev-dependency unification shift unit counts (`3` -> `220`) and features (`[]` -> `["derive", "zerocopy-derive"]`):** Although `zerocopy/Cargo.toml` writes bare `[workspace]` without an explicit `members` array, Cargo resolves `3` workspace members (`zerocopy`, `zerocopy-derive`, `testutil`). Static `--unit-graph` inspection shows `-p zerocopy --lib --no-default-features` yields `3` units with `features: []`, whereas `--workspace --all-targets` expands to `220` units (`109` for `zerocopy`) and unifies `zerocopy`'s library target features to `["derive", "zerocopy-derive"]` via `[dev-dependencies]`. Meanwhile `cargo package --list` covers `417` files including `build.rs` and `Cargo.lock` while honoring `exclude = [".*", "/proofs"]`.
3. **Git `reftable` repositories (`ref: refs/heads/.invalid`) break `cargo package` (`gix`, `rc=101`):** Repositories initialized under host/system Git configurations enabling `extensions.refStorage = reftable` store the placeholder `ref: refs/heads/.invalid` in `.git/HEAD`. Because Cargo `1.100.0` (`gix`) attempts to instantiate `HEAD` via files-backend lookup, `cargo package --offline --locked` fails with `rc=101` (`The path "refs/heads/.invalid" to a symbolic reference within a ref file is invalid`), requiring `--ref-format=files` (`GIT_CONFIG_NOSYSTEM=1`).
4. **Pure bare-Git + `.crate` + `audit_log` offline correspondence verifies a standalone TCB crate in `~6.4 ms` and rejects `6/6` tampering vectors in `2.2–5.0 ms`:** A self-contained verifier computing canonical SHA-256 over `git ls-tree -r -z` + `git cat-file --batch` remains invariant across unrelated `non_tcb/` commits (`h_c1 == h_c2`), verifies `.crate` archives (ignoring `.cargo_vcs_info.json` repo-wide commit drift only when matching the audited commit, requiring `Cargo.lock`, rejecting symlinks/gitlinks/case collisions, and verifying `[workspace]` standalone isolation in `Cargo.toml.orig`), and catches forged audit-log hashes, `--exclude-lockfile` `.crate`s, injected `build.rs` scripts, `.cargo_vcs_info.json` commit mismatches, committed TCB symlinks, and shared-workspace `version.workspace = true` inheritance leaks.

## Applicability

- **Real-world workspace isolation (`google/zerocopy`):** Applies to `google/zerocopy` (`d633d6be90c9699564b24e856b1d51b4bcbe8f47`, `0.8.66`) on Linux `x86_64` with `cargo 1.100.0 (3acc79c0c841844675bc53a605922dbfc441e750)` and `cargo 1.102.0-nightly (ae8f06eb41b8c4a534d0f287f45ead73)`.
- **`reftable` and offline TCB audit:** Observed with `git 2.56.1` (`extensions.refStorage = reftable` vs. `--ref-format=files`) and `cargo 1.100.0` on Linux `x86_64` (`2026-12-11`).

## Findings

### 1. `google/zerocopy` `.cargo/config.toml` Overlay Ablation & Implicit Workspace Graph

Basis: source (`Cargo.toml`, `.cargo/config.toml` in `google/zerocopy@d633d6be`) + execution (`./support/probe_vendor_and_tcb_audit.py --zerocopy-dir <path>`).

| Scenario (`--offline --locked`, isolated `CARGO_HOME` & `CARGO_TARGET_DIR`) | Exit Code | Wall Time / Units | Observed Behavior |
| :--- | ---: | ---: | :--- |
| Intact `zerocopy/.cargo/config.toml` (`-p zerocopy --lib --features derive`) | **`0`** | `5,053.5 ms` | Compiles `proc-macro2`, `unicode-ident`, `quote`, `syn`, `zerocopy-derive`, `zerocopy` using `vendor/` |
| Masked `.cargo/config.toml` (`/dev/null` via `bwrap`) | **`101`** | `43.8 ms` | Fails closed: `no matching package named elain found` (lost `[source.crates-io] replace-with`) |
| Re-synthesized vendor-only config (strips `[env] __ZEROCOPY_LOCAL_DEV`) | **`0`** | `5,164.4 ms` | Clean offline build (`rc=0`) with zero `[env]` injection |
| `cargo check -Z unstable-options --unit-graph -p zerocopy --lib --no-default-features` (`1.102`) | **`0`** | `3` units | `zerocopy` library `features: []` |
| `cargo check -Z unstable-options --unit-graph --workspace --all-targets` (`1.102`) | **`0`** | `220` units (`109` in `zerocopy`) | Expands `zerocopy`, `zerocopy-derive`, `testutil`; unifies `zerocopy` lib features to `["derive", "zerocopy-derive"]` |

Note that running `cargo check` inside `bwrap --ro-bind / /` without a writable `--tmpfs /tmp` fails linking host build-scripts/proc-macros (`cc` `SIGABRT`) when `TMPDIR` resolves to read-only `/tmp`.

### 2. Git `reftable` Failure in `cargo package` (`gix`)

Basis: execution (`git 2.56.1` + `cargo 1.100.0`).

When a repository uses `extensions.refStorage = reftable` (storing `ref: refs/heads/.invalid` in `.git/HEAD`), `cargo package --offline --locked` fails with exit code `101`: `error: failed to begin git status for repo .../.git` / `The path "refs/heads/.invalid" to a symbolic reference within a ref file is invalid`. Re-initializing with `git init --ref-format=files` (or passing `GIT_CONFIG_NOSYSTEM=1` when host config defaults to `reftable`) restores `cargo package` cleanly (`rc=0`).

### 3. Offline Multi-Component TCB Inventory Correspondence Verifier

Basis: execution (`./support/probe_vendor_and_tcb_audit.py --part audit`).

Constructing a monorepo with disjoint `tcb/` (`[workspace]`, `Cargo.lock`, `pins.lock.json`) and `non_tcb/`, advancing `non_tcb/` across commits `c1 -> c2`, and running bare-plumbing canonical SHA-256 tree hashing (`git ls-tree -r -z` + `git cat-file --batch`, rejecting `120000` symlinks, `160000` gitlinks, and case collisions) paired with `.crate` and `audit_log.json` cross-checks yields:

| Test Case | Verified? | Runtime | Outcome / Rejection Reason |
| :--- | :---: | ---: | :--- |
| Clean `tcb/` across unrelated `non_tcb/` commit `c1 -> c2` | **`true`** | `6.39 ms` | `h_c1 == h_c2` (`99cef72d4595...`); `Cargo.lock`, `.cargo_vcs_info.json`, `Cargo.toml.orig`, binary SHA-256 match |
| Forged `audit_log.json` `tcb_tree_sha256` | **`false`** | `3.44 ms` | `AUDIT_LOG_TREE_HASH_MISMATCH` |
| `.crate` built with `--exclude-lockfile` | **`false`** | `4.60 ms` | `CRATE_MISSING_CARGO_LOCK` (closes silent `cargo install --locked` upgrade trap) |
| Extra `build.rs` injected inside `.crate` archive | **`false`** | `5.03 ms` | `CRATE_UNTRACKED_OR_OUTSIDE_FILE: build.rs` |
| Stale `.cargo_vcs_info.json` commit (`c1` presented for `c2`) | **`false`** | `4.49 ms` | `CRATE_VCS_SHA_MISMATCH` |
| Committed symlink `tcb/src/escape.rs -> ../non_tcb/src/lib.rs` | **`false`** | `2.17 ms` | `SYMLINK_IN_TCB: tcb/src/escape.rs` |
| Shared workspace `tcb/` missing `[workspace]` (`version.workspace = true`) | **`false`** | `4.10 ms` | `TCB_CARGO_TOML_MISSING_STANDALONE_WORKSPACE` |

## Boundaries

- **Not examined:** Multi-crate `tcb/` repositories using `[patch]` overrides inside `tcb/Cargo.toml` itself (only `[workspace]` isolation and workspace-inheritance rejection were tested here), and `cargo check` behavior on `google/zerocopy` `--all-targets` under `vendor-only` config when `dev-dependencies` require host C toolchains.
- **Known not to apply:** Stripping `[env] __ZEROCOPY_LOCAL_DEV` from `zerocopy/.cargo/config.toml` did not fail `--lib --features derive`; behavior of test targets that specifically branch on `__ZEROCOPY_LOCAL_DEV` was not tested.
- **Unknown:** Exact `cargo` release timeline for upstream `gix` `reftable` support in `cargo package`.

## Evidence

- `google/zerocopy@d633d6be90c9699564b24e856b1d51b4bcbe8f47` `.cargo/config.toml`, `Cargo.toml`, `cargo metadata`, `--unit-graph`, and `bwrap` config overlay runs (`cargo 1.100.0` / `cargo 1.102.0-nightly`, `2026-12-11`).
- `git 2.56.1` `reftable` `.invalid` error observed under `cargo 1.100.0` `cargo package --offline --locked`; offline TCB audit verifier executed via `./support/probe_vendor_and_tcb_audit.py` (`2026-12-11`).

## Revalidation

Run the standalone offline TCB audit probe in a clean temporary directory (and optionally pass `--zerocopy-dir <path>` to re-verify `google/zerocopy` config overlays):

```bash
python3 ./support/probe_vendor_and_tcb_audit.py --part audit
```

Confirm `clean_pass_across_non_tcb_churn.ok == true` and all 6 negative controls return `ok == false` with the exact error codes above.
