# Git Sparse-Checkout Cone-Mode Root Bleed and Multi-Root Canonical TCB Tree-Hash Invariance

## Summary

- **`git sparse-checkout set --cone <tcb_dir>` (Git's default sparse mode) materializes all root-level files outside `<tcb_dir>`**, including root `Cargo.toml`, `.gitattributes`, and `rust-toolchain.toml`. When root `Cargo.toml` defines a `[workspace]` whose other members are excluded from the sparse checkout and `<tcb_dir>/Cargo.toml` lacks its own `[workspace]` table, running `cargo check --offline` inside `<tcb_dir>/` fails immediately (`rc=101`: `No such file or directory` on the missing sibling member). Switching to `--no-cone /<tcb_dir>/` omits root manifests cleanly (`rc=0`), **but does not provide read isolation**: non-TCB blobs remain accessible via `git show HEAD:<non_tcb_path>` in both standard (`rc=0`) and `--filter=blob:none` partial clones (`rc=0` via on-demand lazy fetch).
- **Multi-root canonical `TCB_TREE_HASH` digests remain invariant across concurrent Merge Queue squash-merges while closing subtree symlink blind spots:** A deterministic SHA-256 digest over sorted `git ls-tree -r -z` records restricted to explicit disjoint TCB path prefixes (rejecting `120000` symlinks and `160000` gitlinks) stays **100% invariant** across concurrent non-TCB squash merges and `git merge-tree --write-tree` Merge Queue rebases even as the whole-repository `HEAD^{tree}` OID changes. By contrast, raw `git rev-parse HEAD:<subdir>` stays identical when a file outside `<subdir>` targeted by an inside-`<subdir>` `120000` symlink is mutated.

## Applicability

These findings apply to `git 2.56.1` (`x86_64` Linux) paired with `cargo 1.102.0-nightly (c07ac2c4d)` / `rustc 1.102.0-nightly (3ef0c22cd)` when evaluating single-repository isolation schemes that keep trusted and untrusted code in separate directories on one branch:

- Section 1 characterizes `git clone --sparse`, `git sparse-checkout set --cone` vs. `--no-cone`, and `git clone --filter=blob:none --sparse` (with `uploadpack.allowFilter = true` on the bare remote) as mechanisms for isolating a `tcb/` crate from untrusted repository files and root workspace configuration.
- Section 2 characterizes content-addressed TCB sign-off digests computed across multiple disjoint trusted paths inside one repository (for example, `["tcb/", "Cargo.lock", ".github/workflows/tcb-release.yml"]`) under squash-merge and `git merge-tree --write-tree` concurrency.

## Findings

### 1. `git sparse-checkout` Modes, Cargo Workspace Root Bleed, and Object-Store Visibility

Basis: execution (`support/probe_git_sparse_and_treehash.py`, Git `2.56.1`, Cargo `1.102.0-nightly`)

Constructing a repository containing root `.gitattributes` (`*.rs ident`), root `rust-toolchain.toml`, root `.cargo/config.toml`, root `Cargo.toml` (`[workspace] members = ["non_tcb"]`), `tcb/` (package without `[workspace]`), and `non_tcb/` yields the following observed behavior:

| Checkout Mode (`git 2.56.1`) | Materialized Files in Working Tree | `cargo check --offline` in `tcb/` | Can Read `non_tcb` via `git show`? | Security / Build Implication |
| :--- | :--- | :--- | :--- | :--- |
| **`--sparse` + `sparse-checkout set --cone tcb`** | `.gitattributes`, `Cargo.toml`, `rust-toolchain.toml`, `tcb/Cargo.toml`, `tcb/src/lib.rs` | **FAIL (`rc=101`)**: `failed to read .../non_tcb/Cargo.toml` | **Yes (`rc=0`)** | `--cone` intentionally checks out every file directly in `/` (`.gitattributes`, root `Cargo.toml`, `rust-toolchain.toml`), coupling `tcb/` to root workspace manifests and root dotfiles (though `.cargo/config.toml` under `.cargo/` is skipped). |
| **`--sparse` + `sparse-checkout set --no-cone /tcb/`** | `tcb/Cargo.toml`, `tcb/src/lib.rs` | **PASS (`rc=0`)** | **Yes (`rc=0`)** | Omits root files cleanly, **but** all non-TCB objects remain in `.git/objects` and readable via `git show HEAD:non_tcb/src/lib.rs` (or checkout expansion). |
| **`--filter=blob:none --sparse` + `--no-cone /tcb/`** | `tcb/Cargo.toml`, `tcb/src/lib.rs` (`missing_blobs > 0`) | **PASS (`rc=0`)** | **Yes (`rc=0`, lazy fetch)** | Even when `non_tcb` blobs are omitted initially (`git rev-list --objects --all --missing=print` shows `?` OIDs), `git show HEAD:non_tcb/src/lib.rs` silently fetches missing blobs on demand whenever the remote is reachable. |

**Note on bare-repository `safe.bareRepository` defaults:** Under host Git configurations enforcing `safe.bareRepository = explicit`, invoking `git -C <bare_repo_dir> config ...` fails with `fatal: not in a git directory` unless `--git-dir <bare_repo_dir>` is passed explicitly.

### 2. Multi-Root Canonical `TCB_TREE_HASH` Stability vs. Whole-Tree and Raw Subtree OIDs

Basis: execution (`support/probe_git_sparse_and_treehash.py`, Git `2.56.1`) + derived

To survive GitHub squash-and-merge and concurrent Merge Queue rebases when trusted files span multiple disjoint paths (`TCB_PREFIXES = ["tcb/", "Cargo.lock", ".github/workflows/tcb-release.yml"]`), computing a canonical digest directly over sorted `git ls-tree -r -z` tuples `(mode, oid, path)` filtered to `TCB_PREFIXES`—and failing closed on `120000` (symlinks) or `160000` (gitlinks)—establishes two properties:

1. **Merge-Queue & Non-TCB Churn Invariance:** When `pr_nontcb` (modifying only `non_tcb/proof.lean`) is squash-merged onto `main` ahead of `pr_tcb`, and `git merge-tree --write-tree <main_after_pr1> <pr_tcb>` constructs the post-rebase Merge Queue tree:
   - Whole-repository root tree OID **changes** (`1275215bbcc9ac8307bebf317366d3fe51049afb` pre-queue vs. a distinct post-queue tree OID), invalidating whole-tree sign-offs.
   - Multi-root canonical `TCB_TREE_HASH` remains **bit-for-bit identical** across `main` (`h_base == h_main_after_nontcb_pr1 = 80cf111c...`) and across the Merge Queue rebase (`h_pr2_pre_mq == h_pr2_post_mq = e31acc40...`).
2. **Symlink-Target Blindness of Raw `git rev-parse HEAD:<subdir>`:** Adding `tcb/escape.lean -> ../non_tcb/proof.lean` (`mode 120000`) inside `tcb/` and subsequently mutating `non_tcb/proof.lean` leaves `git rev-parse HEAD:tcb` **unchanged**, because Git subtree objects store only the symlink target path string rather than the dereferenced blob. Rejecting `120000` and `160000` entries inside `TCB_PREFIXES` eliminates this drift vector.

## Boundaries

- **Not examined:** Git sparse-checkout index (`index.sparse = true`) performance on large multi-thousand-file repositories, and `git sparse-checkout` behavior on case-insensitive APFS/NTFS filesystems.
- **Known not to apply:** `git sparse-checkout set --cone` never excludes root-level files (`Cargo.toml`, `.gitattributes`, `rust-toolchain.toml`); omitting them requires `--no-cone` pattern rules (or housing the TCB in a separate repository/orphan branch with no shared root directory).
- **Unknown:** Exact behavior of future `git` versions if `--no-cone` deprecation progresses toward removal upstream.

## Evidence

- **Runnable Probe (`support/probe_git_sparse_and_treehash.py`, executed `2026-12-11` on `x86_64` Linux):**
  - `git version 2.56.1`, `cargo 1.102.0-nightly (c07ac2c4d 2026-11-06)`, `rustc 1.102.0-nightly (3ef0c22cd 2026-11-11)`.
  - Verified live assertions: `cone_cargo_check_rc == 101`, `nocone_cargo_check_rc == 0`, `nocone_git_show_rc == 0`, `blobless_missing_blobs_before_show == 1` (`git show` succeeds `rc == 0`), `h_base == h_main_after_nontcb_pr1`, `h_pr2_pre_mq == h_pr2_post_mq`, `whole_tree_changed_across_mq_rebase == True`, `symlink_rejected_by_strict_tcb_hasher == "forbidden git object mode 120000 at TCB path tcb/escape.lean"`, and `raw_subtree_oid_unchanged_when_target_mutated == True`.

## Revalidation

Run the packaged probe on Linux with `git` and `cargo` on `PATH`:

```bash
python3 -B reports/git-sparse-checkout-cone-trap-and-multi-root-tcb-treehash/support/probe_git_sparse_and_treehash.py
```

Expected: exits `0` with all assertions passing and JSON output matching Section 1 and Section 2 invariants.
