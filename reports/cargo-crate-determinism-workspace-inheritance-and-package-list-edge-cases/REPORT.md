# Cargo `.crate` Determinism, Workspace Inheritance Mutations, and `package --list` Correspondence

## Summary

Empirical probes on `cargo 1.100.0` and `cargo 1.102.0-nightly` establish four load-bearing invariants for verifying that a published `.crate` archive faithfully corresponds to a reviewed Git tree:

1. **Same-commit `.crate` determinism vs. non-member commit drift:** Packaging the same Git commit across differing clone path lengths, `SOURCE_DATE_EPOCH` values, `TZ`, `USER`, and `-j` concurrency produces **100% bit-for-bit identical `.crate` bytes** on both toolchains (gzip header `mtime = 0`, tar entry `mtime = 1153704088`, `uid = 0`, `gid = 0`), **but** any commit outside the crate still changes `.cargo_vcs_info.json` (`git.sha1`) and thus the raw `.crate` SHA-256 while leaving the archive's normalized content excluding `.cargo_vcs_info.json` byte-identical.
2. **Silent outer-workspace `.crate/Cargo.toml` mutation (`Cargo.toml.orig` unchanged):** When a member crate uses `*.workspace = true` inheritance (`version`, `edition`, `rust-version`, `license`, `[dependencies]`, `[lints]`), mutating the root `[workspace]` manifest (`rust-version`, `[workspace.lints]`, or `[workspace.dependencies]` `features`) leaves the member Git subtree and `.crate/Cargo.toml.orig` **100% unchanged** while silently rewriting `.crate/Cargo.toml` (`rc = 0`).
3. **Shared-workspace member deletion failure & `[patch.crates-io]` lockfile behavior:** Deleting a sibling non-TCB workspace member causes `cargo package -p tcb_pkg --offline --locked --no-verify` to fail (`rc = 101`), whereas `[patch.crates-io]` on a registry dependency colliding with a workspace member name triggers a lockfile package-collision failure (`rc = 101`), and standalone registry dependencies in `.crate/Cargo.lock` emit registry sources (`source = "registry+..."`).
4. **`cargo package --list` includes `build.rs`, `src/bin/*`, `.cargo/config.toml`, and dereferences escaping symlinks:** Setting `build = false` and `autobins = false` normalizes `.crate/Cargo.toml` but still packages `build.rs`, `src/bin/unlisted_bin.rs`, and `.cargo/config.toml` verbatim, and resolves an escaping `120000` symlink (`src/sym.rs -> $TMPDIR/outside_secret.rs`) into a regular tar file (`type = '0'`) matching the external target byte-for-byte.

## Applicability

These findings apply to `cargo 1.100.0 (3acc79c0c 2026-11-05)` and `cargo 1.102.0-nightly (c07ac2c4d 2026-11-06)` running on Linux `7.1.6` (`x86_64`) with `git 2.56.1` under offline vendored registry sources (`--offline --locked --no-verify`). They directly resolve the `Cargo.toml` workspace-inheritance normalization gap noted in [`github-rulesets-auditability-git-subtrees-and-crate-correspondence`](../github-rulesets-auditability-git-subtrees-and-crate-correspondence/REPORT.md).

## Findings

### 1. Same-Commit Determinism vs. Cross-Commit `.cargo_vcs_info.json` Drift

Basis: execution (`cargo 1.100.0`, `cargo 1.102.0-nightly`, `support/probe_crate_correspondence.py`).

Packaging `tcb_pkg` from two clones of the same Git commit placed at different directory lengths (`c_a` vs. `very_long_directory_name_for_path_length_repro_check`) with perturbed environment (`SOURCE_DATE_EPOCH` unset, `TZ=UTC`, `USER=alice`, `-j1` vs. `SOURCE_DATE_EPOCH=1700000000`, `TZ=America/New_York`, `USER=bob`, `-j8`):

| Toolchain | Clone A vs. Clone B (Same Commit) | Unrelated Non-TCB Commit Raw `.crate` SHA-256 | Normalized Digest (Excluding `.cargo_vcs_info.json`) |
| :--- | :--- | :--- | :--- |
| `cargo 1.100.0` | Identical (`4f1ade9b...`, `rc=0`) | Changes (`4f1ade9b...` -> `15a8a196...`) | Identical (`c3486b1a...`) |
| `cargo 1.102.0-nightly` | Identical (`d6ad026a...`, `rc=0`) | Changes (`d6ad026a...` -> `81fdf384...`) | Identical (`c3486b1a...`) |

### 2. Outer-Workspace Mutations & Shared-Workspace Coupling

Basis: execution (`cargo 1.100.0`, `cargo 1.102.0-nightly`, `support/probe_crate_correspondence.py`).

With `tcb_pkg/Cargo.toml` inheriting `version.workspace = true`, `edition.workspace = true`, `rust-version.workspace = true`, `license.workspace = true`, `dep_local.workspace = true`, and `[lints] workspace = true`:

- **Root `[workspace.package]` + `[workspace.lints]` mutation:** Changing root `rust-version = "1.85" -> "1.86"` and `[workspace.lints.rust] unsafe_code = "forbid" -> "allow"` leaves `git rev-parse HEAD:tcb_pkg` and `.crate/Cargo.toml.orig` unchanged, yet `cargo package --offline --locked --no-verify` exits `0` on both toolchains and rewrites `.crate/Cargo.toml` with `rust-version = "1.86"` and `[lints.rust] unsafe_code = "allow"`.
- **Root `[workspace.dependencies]` feature mutation:** Adding `features = ["evil"]` to `dep_local` in root `[workspace.dependencies]` leaves `HEAD:tcb_pkg` and `.crate/Cargo.toml.orig` unchanged, yet `cargo package` exits `0` and injects `features = ["evil"]` into `.crate/Cargo.toml`.
- **Sibling deletion (`non_tcb/` removed):** `cargo package -p tcb_pkg --offline --locked --no-verify` fails with `rc = 101` because Cargo loads every workspace member manifest before packaging a single member.
- **`[patch.crates-io]` collision:** Adding `[patch.crates-io] dep_local = { path = "evil_dep" }` in a workspace already containing member `dep_local` causes `cargo generate-lockfile` / `cargo package --locked` to fail (`rc = 101`, `package collision in the lockfile`).

**Implication (derived):** Subtree-only correspondence (`HEAD:<crate_dir>` + `Cargo.toml.orig`) cannot catch root-workspace tampering if `*.workspace = true` inheritance is permitted. Disjoint standalone `[workspace]` boundaries (or forbidding `*.workspace = true` plus checking normalized `.crate/Cargo.toml` against Git) close this gap structurally.

### 3. `cargo package --list`, `build = false`, `autobins = false`, `.cargo/config.toml`, and Symlinks

Basis: execution (`cargo 1.100.0`, `cargo 1.102.0-nightly`, `support/probe_crate_correspondence.py`).

On a standalone crate (`[workspace]` empty) with `autobins = false`, `build = false`, `src/bin/unlisted_bin.rs`, `build.rs`, `.cargo/config.toml`, and `src/sym.rs -> <outside>/outside_secret.rs`:

- Both `cargo package --list --offline` (`rc = 0`) and `cargo package --offline --no-verify` (`rc = 0`) include all 9 entries (`.cargo/config.toml`, `.cargo_vcs_info.json`, `Cargo.lock`, `Cargo.toml`, `Cargo.toml.orig`, `build.rs`, `src/bin/unlisted_bin.rs`, `src/lib.rs`, `src/sym.rs`).
- `.crate/Cargo.toml` retains explicit `autobins = false` and `build = false`, yet `.cargo/config.toml`, `build.rs`, and `src/bin/unlisted_bin.rs` are still packaged, and `src/sym.rs` is dereferenced into a regular tar file (`type = '0'`) containing the external file's exact bytes (`pub fn leaked() -> u32 { 911 }`).

## Boundaries

- **Non-colliding `[patch.crates-io]` on external-only transitive dependencies (`not examined` here):** Tested `[patch.crates-io]` collision against a same-named workspace member; non-colliding transitive-dependency patches follow `cargo package`'s documented lockfile omission when `[patch]` is ignored by `package`, which was not separately probed on a non-member transitive crate here.
- **Registry upload (`cargo publish`) server-side `.crate` validation (`unsupported` offline):** Only local `cargo package` emission and `package --list` were probed; `crates.io` server-side rejection policies during live upload were not exercised.

## Evidence

- Standalone reproducible probe: [`support/probe_crate_correspondence.py`](support/probe_crate_correspondence.py) (tested `2026-12-11` on `cargo 1.100.0` and `cargo 1.102.0-nightly`, Linux `7.1.6` `x86_64`).
- Observed digest facts:
  - `cargo 1.100.0` `c_a` / `c_b` `.crate` SHA-256: `4f1ade9b411699a59b3bf53884be211544bc8b30289d8fd26f7812e879046425`; non-TCB commit `c`: `15a8a196147942f043d9ec33acc1290290d85fe0ba105f8208400e0e48bb054e`.
  - `cargo 1.102.0-nightly` `c_a` / `c_b` `.crate` SHA-256: `d6ad026afd0ce78f5868749f3891457e0cdfc902fac40dd349a6d464e2e956ab`; non-TCB commit `c`: `81fdf384a4de118c2da574a3421da0682e9e5fb084e2de77c5febced4f3a6911`.
  - Normalized content digest excluding `.cargo_vcs_info.json`: `c3486b1a0634083f081deba99ae5e24fbc2b99b5e6e6c985964ed25c4b50b1a6` (identical on both commits).

## Revalidation

Run the standalone probe script (requires `cargo +1.100.0`, `cargo +nightly`, and `git` on `PATH`):

```bash
python3 support/probe_crate_correspondence.py
```

Verify `same_commit_bit_identical == true`, `non_tcb_commit_normalized_no_vcs_identical == true`, `W2_outer_lints_msrv.normalized_no_vcs_changed == true`, `W3_outer_ws_dep_feature.normalized_no_vcs_changed == true`, `W5_delete_non_tcb_shared_ws.rc == 101`, and `sym_rs_matches_outside == true`.
