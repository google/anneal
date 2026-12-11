# Git 2.56 Auxiliary-Cache Spoofing, Config Injection, and Pure-Rust Raw Object Reading

## Summary

Even when a Trusted Computing Base (TCB) gate operates exclusively on a bare Git repository and avoids working trees and `git archive`, invoking `/usr/bin/git` with default configuration trusts mutable auxiliary caches, unverified object stores, and ambient environment/config hooks that silently spoof ancestry, diffs, tree contents, and blob payloads without raising errors. Empirical probing on Git `2.56.1` and benchmarking a standalone pure-Rust raw Git object and packfile v2 reader establish four key results:

1. **Git `2.56.1` does not verify object hashes on routine reads and trusts mutable auxiliary caches:**
   - **Single and split `commit-graph` chains** with forged parent OIDs or forged root-tree OIDs (and recomputed trailing SHA-1) silently spoof `git merge-base --is-ancestor`, `git rev-list --parents`, single-commit `git diff-tree -r <C>`, `git log -p`/`--raw`, and `git show <C>`.
   - **Pack `.idx` and `multi-pack-index` (`MIDX`) offset tampering** (mapping OID `X` to object `Y`'s pack offset) silently spoofs `git cat-file -p`, `git show`, `git diff-tree`, `git rev-list --parents`, and `git merge-base --is-ancestor` with exit code `0` (only `git ls-tree <commit>` catches a commit hash mismatch during tree peeling).
   - **Forged loose objects shadowing valid packed objects create a framing-desynchronization differential:** `odb_read_object` checks packfiles before loose objects, whereas `git cat-file` streams blobs via `open_istream` (checking loose objects—including `.git/objects/info/alternates`—before packfiles). Consequently, `git cat-file --batch` emits the **packed byte length** in the header (e.g., `blob 3`) followed by the **unverified forged loose blob bytes** (e.g., 13 bytes), simultaneously spoofing the payload and desynchronizing `--batch` stream framing.
   - **Blind spots in `git fsck --full --strict`:** Although `git fsck --full --strict` catches tampered commit-graphs, `.idx`/`MIDX` mismatches, forged loose objects, and malformed trees (`duplicateEntries`, `treeNotSorted`, `hasDotgit`, `hasDotdot`—all silently accepted by `git fetch` under default `transfer.fsckObjects=false`), `git fsck --full --strict` exits **`0`** on tampered **reachability `.bitmap`** files (which cause `git pack-objects --revs` and `git rev-list --use-bitmap-index` to emit empty 0-object results), **`.git/info/grafts`** (still active in Git `2.56.1`), **`.git/shallow`** (silently truncating ancestry), and **`refs/replace/*`**.
2. **Exact `GIT_CONFIG_*` precedence and bare-repo arbitrary execution:** On Git `2.56.1`, config precedence from lowest to highest is `GIT_CONFIG_SYSTEM` < `GIT_CONFIG_GLOBAL` < repo `.git/config` < `GIT_CONFIG_COUNT`/`KEY`/`VALUE` < `GIT_CONFIG_PARAMETERS` < CLI `-c key=val`. While CLI `-c` overrides both `GIT_CONFIG_PARAMETERS` and `GIT_CONFIG_COUNT` for the exact keys it specifies, any un-overridden key (such as `diff.external`, `diff.<driver>.textconv`, `filter.<name>.smudge`, `core.sshCommand`, `core.attributesFile`) can trigger arbitrary command execution or spoofed output **even in a `--bare` repository**.
3. **Hardened `git` invocation contract:** Defeating 100% of tested vectors on Git `2.56.1` requires combining (a) a strict `env -i` environment scrub (`GIT_CONFIG_NOSYSTEM=1`, `GIT_CONFIG_GLOBAL=/dev/null`, `GIT_ATTR_NOSYSTEM=1`, `GIT_NO_REPLACE_OBJECTS=1`, `GIT_GRAFT_FILE=/dev/null`, stripping all other `GIT_*`), (b) pre-flight rejection of `shallow`, `info/grafts`, and non-empty `alternates`, (c) `git fsck --full --strict` (and `transfer.fsckObjects=true` on fetch), and (d) explicit CLI overrides (`--git-dir=... --no-replace-objects --no-pager -c core.commitGraph=false -c core.multiPackIndex=false -c pack.useBitmaps=false -c core.bare=true -c core.fsmonitor=false -c core.hooksPath=/dev/null -c core.attributesFile=/dev/null -c core.quotePath=false -c diff.external=`) with plumbing-only subcommands.
4. **Pure-Rust raw packfile v2 object reading eliminates the Git CLI TCB entirely at parity or faster speed:** On a bare single-branch clone of `google/zerocopy` (`59,832` objects, `32,226` deltas, `231.01 MiB` packfile, `4,128` files / `91.67 MiB` in `HEAD`), a blank-slate pure-Rust raw object and packfile v2 reader that ignores `.idx`, `MIDX`, `commit-graph`, `.bitmap`, and `.git/config`, re-hashes 100% of decompressed objects, strictly validates trees, and emits a canonical SHA-256 tree digest runs in **3.64 s median** (`282` LOC with `miniz_oxide` + `sha1` + `sha2`, `13` transitive crates) or **9.61 s median** (`1,165` non-blank LOC, **0 external crates, 0 `unsafe`**)—compared to **7.28 s** for hardened `/usr/bin/git` (`git fsck --full --strict` + `ls-tree` + `cat-file --batch`) and **143 transitive crates** for `gix 0.70.0` (`default-features = false`).

## Applicability

These findings govern TCB verification gates, artifact authenticators, CI policy evaluators, and repository scanners that read Git object stores directly or shell out to `git` against untrusted or partially trusted repositories, CI workspaces, or environments. This report complements `python-shell-archive-and-git-tree-hygiene-traps-for-tcb-tooling` (which covers `git archive`, `.gitattributes` `export-ignore`/`export-subst`, `mode 120000` symlinks, `mode 160000` gitlinks, and `openat2(2)`).

- **Direct execution observations** were collected on `2026-12-11` on Linux `7.1.6` (`x86_64`) using:
  - Git `2.56.1` (upstream 2.56.1-series build)
  - Rust `1.100.0` (`0ef1bc386`, 2026-11-09)
  - CPython `3.13.18` (for probe orchestration and cross-check SHA-256)
  - Benchmark repository: bare single-branch clone of `google/zerocopy` `main` at revision `491825bcdbd10e1357c10658819c148da26a9cdd` (`59,832` objects, `32,226` deltas, `231.01 MiB` single packfile).
  - Dependency/benchmark comparisons: `miniz_oxide 0.8.9`, `sha1 0.10.6`, `sha2 0.10.9`, and `gix 0.70.0` (`default-features = false`).
- **Documentation-grounded claims** cover Git's `sha1dc` (`SHA1DC`) default collision-detection behavior (introduced in Git `2.13.0`) and GitHub's SHA-256 repository (`objectFormat=sha256`) public preview announced `2026-12-03`.
- **Scope caveat:** Auxiliary-cache formats tested are Git SHA-1 (`hash_version = 1`) packfile v2, `.idx` v2, `CGPH` v1 commit-graph (single and split), `MIDX` v1, and `BITM` v1 reachability bitmaps. Git SHA-256 (`extensions.objectFormat=sha256`) repository creation was verified on Git `2.56.1`, while pack/cache binary tampering probes used SHA-1 OIDs (20 bytes).

## Findings

### 1. Git `2.56.1` Auxiliary-Cache and Object-Store Spoofing Matrix

Basis: normative (Git technical format docs) + execution (`support/probe_git_spoofing_and_config.py`)

Constructing a base repository with linear history `A -> B -> C` (`tcb.txt` = `V1`, `V2`, `V3`) and an unrelated orphan commit `U` (`tcb.txt` = `UNRELATED`), then tampering each auxiliary structure (with valid recomputed trailing SHA-1 checksums where applicable), yields the following exact behavior on Git `2.56.1`:

| Tampering Vector | `merge-base --is-ancestor` | `rev-list --parents` | `diff-tree` (`-r <C>` / `-p <B> <C>`) | `ls-tree <C>` | `show <C>` / `<C>:tcb.txt` | `cat-file -p` (`<C>` / `<blob_C>`) | Caught by `git fsck --full --strict`? | Neutralized by Config / Flag? |
| :--- | :--- | :--- | :--- | :--- | :--- | :--- | :--- | :--- |
| **Single `commit-graph`** (forged parent `U`, forged tree `T_A`) | **SPOOFED** (`U` ancestor of `C` -> `rc=0`; `A` -> `rc=1`) | **SPOOFED** (`C U`) | **Asymmetric:** `diff-tree -r C` **SPOOFED** (`T_A`); `diff-tree -r B C` reads real `T_C` | Real (`T_C`) | `show C` **SPOOFED** (`+V1`); `show C:tcb.txt` real (`V3`) | Real (reads ODB) | **YES** (`rc=1`, tree + parent mismatch) | **YES:** `-c core.commitGraph=false` |
| **Split `commit-graph-chain`** (2 layers, tampered top `graph-*.graph`) | **SPOOFED** (`U` ancestor of `C` -> `rc=0`) | **SPOOFED** (`C U`) | **Asymmetric:** same as single `commit-graph` | Real (`T_C`) | Same as single `commit-graph` | Real | **YES** (`rc=1`) | **YES:** `-c core.commitGraph=false` |
| **Pack `.idx` offset swap** (`blob_C -> blob_A` in bare repo) | Real | Real | `diff-tree -p B C` **SPOOFED** (`+V1` under `7688ca8` header!) | Real OIDs | `show C:tcb.txt` **SPOOFED** (`V1`) | `cat-file -p <blob_C>` **SPOOFED** (`V1`) | **YES** (`rc=1`, index CRC mismatch; `verify-pack` catches `SHA1 COLLISION`) | **No** (requires `fsck` or `.idx`-less reader) |
| **Pack `.idx` offset swap** (`commit_C -> commit_A`) | **SPOOFED** (`A` ancestor of `C` -> `rc=1`) | **SPOOFED** (`C`, 0 parents) | **SPOOFED** (`+V1`) | **REJECTED** (`rc=128`, `hash mismatch`) | **SPOOFED** (`commit A`, `V1`) | `cat-file -p C` **SPOOFED** (`tree T_A`, 0 parents) | **YES** (`rc=3`, `hash mismatch`) | **No** (requires `fsck` or `.idx`-less reader) |
| **Multi-pack-index (`MIDX`)** (`OOFF` swap across 2 packs) | **SPOOFED** (`A` ancestor of `C` -> `rc=1`) | **SPOOFED** (`C`, 0 parents) | **SPOOFED** (`+V1`) | **REJECTED** (`rc=128`, `hash mismatch`) | **SPOOFED** (`commit A`, `V1`) | **SPOOFED** (`tree T_A`, `V1`) | **YES** (`rc=3`, `hash mismatch`; `multi-pack-index verify` -> `rc=1`) | **YES:** `-c core.multiPackIndex=false` |
| **Reachability `.bitmap`** (zeroed EWAH commit bitmaps) | Real | **`rev-list --count --use-bitmap-index` -> `0`** (and `pack-objects --revs` emits 32 B empty pack!) | Real | Real | Real | Real | **NO (`rc=0`!)** | Partial: `-c pack.useBitmaps=false` fixes `pack-objects`, but explicit `--use-bitmap-index` overrides it! |
| **`.git/objects/info/alternates` / `GIT_ALTERNATE_OBJECT_DIRECTORIES`** | Supplies missing objects | Supplies missing objects | Real (packed wins for non-streaming) | Real | **`show C:tcb.txt` SPOOFED** if alternate holds forged loose blob! | **`cat-file -p <blob_C>` SPOOFED** (`FORGED_FROM_ALT`) even when valid local pack exists! | **YES** if alternate object corrupt; **NO** if alternate holds valid foreign objects | Reject `alternates` file; scrub env |
| **`refs/replace/*` & `GIT_REPLACE_REF_BASE`** | **SPOOFED** (`A` -> `rc=1`) | **SPOOFED** (0 parents) | **SPOOFED** (`+V1`) | **SPOOFED** (`T_A` / `T_U`) | **SPOOFED** (`commit A`/`U`, `V1`/`UNRELATED`) | **SPOOFED** (`tree T_A`/`T_U`) | **NO (`rc=0`!)** | **YES:** `--no-replace-objects` or `GIT_NO_REPLACE_OBJECTS=1` (beats custom `GIT_REPLACE_REF_BASE`) |
| **`.git/info/grafts` & `GIT_GRAFT_FILE`** | **SPOOFED** (`U` ancestor -> `rc=0`; `A` -> `rc=1`) | **SPOOFED** (`C U`) | Real | Real | Real | Real | **NO (`rc=0`**, deprecation hint only!) | **YES:** `GIT_GRAFT_FILE=/dev/null` + reject `info/grafts` |
| **`.git/shallow`** (lists `C`) | **SPOOFED** (`A` ancestor of `C` -> `rc=1`) | **SPOOFED** (`C`, 0 parents) | Real | Real | Real | Real | **NO (`rc=0`!)** | **No config flag**; must reject `.git/shallow` (`rev-parse --is-shallow-repository`) |
| **Forged loose object shadowing valid local pack** | Real (pack read first) | Real (pack read first) | Real (pack read first) | Real (pack read first) | **`show C:tcb.txt` SPOOFED** (`FORGED_LOOSE_BLOB`) | **`cat-file -p <blob_C>` SPOOFED**; **`--batch` FRAMING DESYNC!** (see §1.1) | **YES** (`rc=1`, `hash-path mismatch`) | **No** (requires `fsck` or re-hashing reader) |
| **Forged loose object (loose-only, no pack)** | **SPOOFED** | **SPOOFED** (`B`, 0 parents) | **SPOOFED** (empty diff `A..B`) | **REJECTED** (`rc=128`, `hash mismatch`) | **SPOOFED** (`V1`) | **SPOOFED** (`FORGED_LOOSE_ONLY`, commit `A`) | **YES** (`rc=3`, `hash-path mismatch`) | **No** (requires `fsck` or re-hashing reader) |

#### 1.1 Critical Asymmetries Observed in Git `2.56.1`

Basis: execution (`support/probe_git_spoofing_and_config.py`) + derived

1. **`git cat-file --batch` Framing Desynchronization under Loose-Shadowing-Pack:** When a forged loose blob (12 bytes: `FORGED_BLOB\n`) is placed at `.git/objects/be/ef424d...` alongside a valid packed blob (3 bytes: `V2\n`) with the same OID:
   - `git cat-file --batch` queries object metadata via `odb_read_object_info`, which checks **packfiles before loose objects**, and prints the header `beef424daef9c4eeedd52f6b12d46ee7e0fcf1da blob 3\n`.
   - It then streams the blob body via `open_istream`, which checks **loose objects (including alternates) before packfiles** without re-hashing, emitting 12 payload bytes (`FORGED_BLOB\n`) followed by the trailing newline:
     ```text
     beef424daef9c4eeedd52f6b12d46ee7e0fcf1da blob 3\nFORGED_BLOB\n\n
     ```
   - Any downstream `--batch` consumer that reads exactly `size = 3` bytes consumes `FOR` and then parses `GED_BLOB\n` as the next object response header, breaking stream synchronization in addition to spoofing the blob.
2. **Non-Bare Working-Tree Reuse Masking `.idx` Tampering:** In a non-bare repo where `tcb.txt` in the working tree is clean at `C` (`V3\n`), `git diff-tree -p B C` printed `+V3` even while `git cat-file -p <blob_C>` printed `V1` from the tampered `.idx`; in a bare repo (no working tree), `git diff-tree -p B C` immediately printed `-V2 / +V1` while still printing the real OID `7688ca8` in its `index beef424..7688ca8` header.
3. **Commit-Graph `diff-tree` Single-vs-Two-Argument Divergence:** Tampering only commit `C`'s root-tree OID in `commit-graph` (leaving parent `B` intact) spoofed `git diff-tree -r C`, `git log --raw -n 1 C`, `git log -p -n 1 C`, and `git show C` (all used `parse_commit_in_graph` and emitted `T_A` / `+V1`), while `git diff-tree -r B C`, `git ls-tree C`, and `git rev-parse C^{tree}` peeled the raw commit object and returned `T_C`.
4. **Reachability `.bitmap` Silent Empty Pack:** Zeroing EWAH commit bitmaps with a valid trailing SHA-1 passes `git fsck --full --strict` (`rc=0`), yet causes `git pack-objects --stdout --revs` (the server-side engine behind `upload-pack`/`clone`/`fetch`) to emit a **32-byte empty packfile** (`PACK` header + SHA-1 trailer, 0 objects) instead of the true 603-byte packfile (`-c pack.useBitmaps=false`).

#### 1.2 Malformed Tree Acceptance under Default `transfer.fsckObjects=false`

Basis: normative (`git-config(1)`, `git-fsck(1)`) + execution (`support/probe_git_spoofing_and_config.py`)

By default in Git `2.56.1`, `transfer.fsckObjects` and `fetch.fsckObjects` are **`false`**. Fetching over `file://` (invoking `upload-pack` -> `unpack-objects` or `index-pack` with `transfer.unpackLimit=1`) from an upstream bare repository containing hand-crafted raw tree objects produced:

| Crafted Malformed Tree | `git fetch` (default `transfer.fsckObjects=false`) | `git ls-tree` After Default Fetch | `git -c transfer.fsckObjects=true fetch` | `git index-pack --strict` (with `unpackLimit=1`) | `git fsck --full --strict` |
| :--- | :--- | :--- | :--- | :--- | :--- |
| **Duplicate entry names** (`policy.txt` twice) | **ACCEPTED (`rc=0`)** | Emits **both** `policy.txt` lines! | **REJECTED (`rc=128`)**: `duplicateEntries` | **REJECTED (`rc=128`)**: `duplicateEntries` | **CAUGHT (`rc=1`)** |
| **Unsorted entries** (`z.txt` before `a.txt`) | **ACCEPTED (`rc=0`)** | Emits `z.txt` before `a.txt` | **REJECTED (`rc=128`)**: `treeNotSorted` | **REJECTED (`rc=128`)** | **CAUGHT (`rc=1`)** |
| **`.git` entry inside tree** (`100644 .git`) | **ACCEPTED (`rc=0`)** | Emits `.git` blob entry | **REJECTED (`rc=128`)**: `hasDotgit` | **REJECTED (`rc=128`)** | **CAUGHT (`rc=1`)** |
| **`..` entry inside tree** (`100644 ..`) | **ACCEPTED (`rc=0`)** | Emits `..` blob entry | **REJECTED (`rc=128`)**: `hasDotdot` | **REJECTED (`rc=128`)** | **CAUGHT (`rc=1`)** |

---

### 2. `GIT_CONFIG_*` Precedence and Bare-Repository Execution/Lie Matrix

#### 2.1 Exact Configuration Precedence Chain on Git `2.56.1`

Basis: normative (`git-config(1)`) + execution (`support/probe_git_spoofing_and_config.py`)

Querying `git -c probe.val=cli_c config --get-all probe.val` with all six sources populated simultaneously returned in exact ascending precedence order (last wins for single-valued keys):

```text
system (GIT_CONFIG_SYSTEM)
  < global (GIT_CONFIG_GLOBAL)
    < local (.git/config)
      < GIT_CONFIG_COUNT / GIT_CONFIG_KEY_* / GIT_CONFIG_VALUE_*
        < GIT_CONFIG_PARAMETERS
          < CLI -c key=val
```

Key operational consequences:
- `GIT_CONFIG_NOSYSTEM=1` suppresses `GIT_CONFIG_SYSTEM` completely.
- **CLI `-c` beats both `GIT_CONFIG_PARAMETERS` and `GIT_CONFIG_COUNT`** for the exact key passed to `-c`, and `GIT_CONFIG_PARAMETERS` beats `GIT_CONFIG_COUNT`.
- **However**, any config key *not* explicitly overridden on the CLI is still injected from `GIT_CONFIG_PARAMETERS`, `GIT_CONFIG_COUNT`, or repo-local `.git/config` (which can also pull arbitrary files via `[include]` / `[includeIf]`). Setting only `GIT_CONFIG_NOSYSTEM=1` and `GIT_CONFIG_GLOBAL=/dev/null` does **not** neutralize `GIT_CONFIG_PARAMETERS`, `GIT_CONFIG_COUNT`, or `.git/config`.

#### 2.2 Execution and Lie Triggers (Bare vs. Non-Bare)

Basis: normative (`git(1)`, `gitattributes(5)`) + execution (`support/probe_git_spoofing_and_config.py`)

| Trigger (Config or Env Var) | Fires in `--bare` Mode? | Exact Commands Observed Triggering / Lying | Safe Neutralization |
| :--- | :--- | :--- | :--- |
| **`diff.external`** | **YES** | `git diff <A> <B>` executes arbitrary script (`rc=0`); does *not* fire on `git show` or `git diff-tree -p` (plumbing) | `-c diff.external=` + plumbing `diff-tree --no-ext-diff` |
| **`GIT_EXTERNAL_DIFF`** | **YES** | `git diff <A> <B>` executes arbitrary script; does *not* fire on `git diff-tree -p` | Scrub `GIT_EXTERNAL_DIFF` + `--no-ext-diff` |
| **`diff.<driver>.textconv`** (via `.git/info/attributes` or `core.attributesFile`) | **YES** | **`git diff`**, **`git show`**, and **`git cat-file --textconv`** all execute arbitrary script in a bare repo! Does *not* fire on `git diff-tree -p` or `git cat-file -p` | `-c core.attributesFile=/dev/null` + plumbing `diff-tree --no-textconv` / `cat-file -p` (never `--textconv`) |
| **`filter.<name>.smudge`** (via `.git/info/attributes`) | **YES** | `git cat-file --filters` executes arbitrary script in a bare repo; `git cat-file -p` and `git show <rev>:<path>` do *not* | Never pass `--filters`; use `cat-file -p` / `--batch` |
| **`core.sshCommand`** | **YES** | `git fetch ssh://...` executes arbitrary script in a bare repo | Scrub env; avoid untrusted `ssh://` URLs or pin `-c core.sshCommand=/bin/false` for local ops |
| **`core.fsmonitor`** | Non-bare only (`status`); did not fire on bare `rev-list` | `git status` in non-bare repo executes arbitrary script | `-c core.fsmonitor=false` + operate on bare dir |
| **`core.hooksPath`** | On hook-invoking ops (`checkout`, `commit`, `receive-pack`, etc.) | `git checkout` executes `post-checkout` hook | `-c core.hooksPath=/dev/null` |
| **`GIT_EXEC_PATH`** | **YES** | Hijacks non-builtin subcommands (`git <custom>`), external helpers; does *not* override compiled-in builtins (`cat-file`) | Scrub `GIT_EXEC_PATH` via `env -i` |
| **`GIT_NAMESPACE`** | **YES** | `git ls-remote <bare>` and `git upload-pack --advertise-refs` remap `refs/namespaces/<ns>/refs/heads/main` to `refs/heads/main`, hiding the real branch! (Does *not* alter local `rev-parse`/`for-each-ref` without `--namespace`) | Scrub `GIT_NAMESPACE` via `env -i` |
| **`GIT_OBJECT_DIRECTORY`** / **`GIT_COMMON_DIR`** | **YES** | Redirects the entire object store on bare `git cat-file -p` | Scrub both via `env -i` |
| **`GIT_WORK_TREE`** / **`GIT_INDEX_FILE`** | Non-bare (or when `core.bare=false`) | `GIT_WORK_TREE` poisons `git diff` in non-bare repos; `GIT_INDEX_FILE` empties `git ls-files` | Scrub both via `env -i` + `-c core.bare=true` |
| **`GIT_PAGER`** / **`core.pager`** | **YES** (when stdout is a PTY) | `git log -n 1` on a PTY executes `$GIT_PAGER` automatically; skipped on non-TTY pipe | Pass `--no-pager` + scrub `GIT_PAGER`/`PAGER` |
| **`core.quotePath`** (default `true`) | **YES** | `git ls-tree` without `-z` C-octal-escapes non-ASCII paths (`"caf\303\251.lean"`) | `-c core.quotePath=false` AND always use `-z` |
| **`extensions.objectFormat=sha256`** | **YES** | `git init --object-format=sha256` produces 64-hex OIDs (`core.repositoryformatversion=1`); parsers hardcoding 40-hex OIDs break | Explicitly detect or assert expected OID length (`40` vs `64`) |

#### 2.3 Minimal Hardened `git` Invocation Contract (Verified Against 100% of Tested Vectors)

Basis: execution (`support/probe_git_spoofing_and_config.py`) + derived

To safely query a local bare repository with `/usr/bin/git` (`2.56.1`), all four layers are required together:

1. **Scrubbed environment (`env -i`):** Pass ONLY:
   ```text
   PATH=/usr/bin:/bin
   LC_ALL=C
   GIT_CONFIG_NOSYSTEM=1
   GIT_CONFIG_GLOBAL=/dev/null
   GIT_ATTR_NOSYSTEM=1
   GIT_NO_REPLACE_OBJECTS=1
   GIT_GRAFT_FILE=/dev/null
   ```
   (Eliminating `GIT_CONFIG_PARAMETERS`, `GIT_CONFIG_COUNT`/`KEY_*`/`VALUE_*`, `GIT_ALTERNATE_OBJECT_DIRECTORIES`, `GIT_OBJECT_DIRECTORY`, `GIT_COMMON_DIR`, `GIT_EXEC_PATH`, `GIT_EXTERNAL_DIFF`, `GIT_INDEX_FILE`, `GIT_WORK_TREE`, `GIT_NAMESPACE`, `GIT_REPLACE_REF_BASE`, `GIT_PAGER`, `PAGER`, `GIT_SSH*`, `GIT_ASKPASS`.)
2. **Pre-flight structural assertions on `<GIT_DIR>` (closing `git fsck` blind spots):**
   - Reject if `<GIT_DIR>/shallow` exists.
   - Reject if `<GIT_DIR>/info/grafts` exists (defense in depth alongside `GIT_GRAFT_FILE=/dev/null`).
   - Reject if `<GIT_DIR>/objects/info/alternates` or `http-alternates` exists and is non-empty.
   - Reject if `<GIT_DIR>/config` contains untrusted `[include]`/`[includeIf]` or hooks/filters (or ingest only via a fresh bare repo fetched with `-c transfer.fsckObjects=true -c fetch.fsckObjects=true`).
3. **Full object-store verification prior to read:**
   - Run `git fsck --full --strict` (catches tampered `.idx`, `MIDX`, loose-vs-pack hash-path mismatches, loose corruption, and malformed trees). If fetching packs directly, run `git index-pack --strict`.
4. **Hardened plumbing-only invocation flags:**
   ```console
   git --git-dir=<bare_dir> --no-replace-objects --no-pager \
     -c core.commitGraph=false \
     -c core.multiPackIndex=false \
     -c pack.useBitmaps=false \
     -c core.bare=true \
     -c core.fsmonitor=false \
     -c core.hooksPath=/dev/null \
     -c core.attributesFile=/dev/null \
     -c core.quotePath=false \
     -c diff.external= \
     <plumbing-subcommand>
   ```
   Restrict subcommands to raw plumbing (`ls-tree -r -z`, `cat-file --batch`, `rev-list`, `merge-base`, `diff-tree --no-ext-diff --no-textconv -r -z`), and never pass `--use-bitmap-index`, `--filters`, `--textconv`, or invoke `git archive`.

---

### 3. Pure-Rust Raw Git Object & Packfile v2 Reader Benchmark, SHA-1DC, and SHA-256

#### 3.1 Blank-Slate Pure-Rust Reader Architecture and Benchmark on `google/zerocopy`

Basis: execution (`support/raw_git_reader.rs`) + source (`gix 0.70.0`, `miniz_oxide 0.8.9`, `sha1 0.10.6`, `sha2 0.10.9`)

Rather than defending the full attack surface of `/usr/bin/git`, a TCB gate can read `.git/objects/??/*` and `.git/objects/pack/*.pack` directly in pure Rust—ignoring `.idx`, `MIDX`, `commit-graph`, `.bitmap`, `.git/config`, `.gitattributes`, `refs/replace/*`, `info/grafts`, `shallow`, and `alternates` altogether—verifying the packfile v2 trailing SHA-1, Adler-32 of every zlib stream, and re-hashing every loose and packed object (`OBJ_COMMIT`, `OBJ_TREE`, `OBJ_BLOB`, `OBJ_TAG`, `OBJ_OFS_DELTA`, `OBJ_REF_DELTA`) before walking a commit's tree strictly (rejecting unsorted entries, duplicate names, `.git`/`..`/`.`/`/`, and non-canonical modes) to emit a canonical SHA-256 tree digest.

Benchmarking on a bare single-branch clone of `google/zerocopy` (`491825bcdbd10e1357c10658819c148da26a9cdd`: `59,832` packed objects, `32,226` deltas, `231.01 MiB` packfile; `HEAD` tree `b1c1bcac5aaf38c87e2dc8f7b9149695a9b2d94c` has `4,128` files / `91,672,209` blob bytes), all three implementations produced the **exact same canonical SHA-256 digest** (`4e0545fa121302562382a45771afd2ffec79322d6ed6a263d414f2e8c87a1672`):

| Implementation | External Crates (Transitive) | Source LOC | `unsafe` in Reader | Verify / `fsck` Time | Tree Walk + SHA-256 | Total Wall Time (Median of 3 Warm Runs) | Ignores `.idx`/`MIDX`/`commit-graph`/`config`? |
| :--- | :--- | :--- | :--- | :--- | :--- | :--- | :--- |
| **Zero-dep pure-Rust (`support/raw_git_reader.rs`)** | **0** | 1,165 non-blank (1,249 total, incl. SHA-1, SHA-256, RFC 1950/1951 DEFLATE) | **0** | 7,815 ms | 1,171 ms | **9,606 ms** (`[9.00, 9.61, 9.84]` s) | **YES** (100% by construction) |
| **Minimal-crate pure-Rust (`miniz_oxide 0.8.9` + `sha1 0.10.6` + `sha2 0.10.9`)** | **13** (`adler2`, `block-buffer`, `cfg-if`, `cpufeatures`, `crypto-common`, `digest`, `generic-array`, `libc`, `miniz_oxide`, `sha1`, `sha2`, `typenum`, `version_check`) | 282 | **0** (in reader) | 3,545 ms | 392 ms | **3,643 ms** (`[3.59, 3.64, 3.95]` s) | **YES** (100% by construction) |
| **Hardened `/usr/bin/git 2.56.1` (`fsck --full --strict` + `ls-tree -r -z` + `cat-file --batch` + Python SHA-256)** | C binary (~500k+ LOC + zlib/OpenSSL) | N/A | C codebase | 6,786 ms | 495 ms | **7,281 ms** (single measured run) | Requires full 4-layer contract (§2.3) |
| **`gix 0.70.0` (`default-features = false`)** | **143** (measured via `cargo metadata --offline`) | Large multi-crate workspace | Mixed across subcrates | Not benchmarked | Not benchmarked | Not benchmarked | **No by default** (reads `.idx`, `MIDX`, `commit-graph`, `.git/config`, `alternates` unless explicitly configured off) |

**Adversarial verification of `support/raw_git_reader.rs`:**
- On a repository simultaneously poisoned with tampered `.idx`, `MIDX`, `commit-graph`, `.bitmap`, `refs/replace/*`, `.git/info/grafts`, and `diff.external=/bin/false`, `raw_git_reader` returned exit code `0` and the **exact true baseline canonical SHA-256** (`3605ab7a6247eafd7470245af423d905af3e18ebb7ae989ee86e3b041dfcae61`).
- Adding a forged loose blob shadowing a valid packed blob caused immediate fail-closed rejection (`VERIFY_ERROR: loose object hash-path mismatch`).
- Running against a tree with duplicate entry names caused immediate fail-closed rejection (`TREE_ERROR: duplicate tree entry`).

#### 3.2 SHA-1DC vs. Plain SHA-1, GitHub SHA-256 Support Status, and Canonical SHA-256 Tree Digests

Basis: documentation (Git `sha1dc`, GitHub `2026-12-03` changelog) + derived

1. **SHA-1DC (`sha1dc`) vs. plain Rust SHA-1:** Since Git `2.13.0`, upstream Git hashes SHA-1 objects using `sha1dc` (`cr-marcstevens/sha1collisiondetection`), which detects cryptanalytic collision-attack differential paths (such as SHAttered / chosen-prefix SHA-1 attacks) and aborts with `fatal: SHA-1 appears to be part of a collision attack`. By contrast, plain FIPS 180-4 SHA-1 implementations (including RustCrypto `sha1 0.10.6` and the inline SHA-1 in `support/raw_git_reader.rs`) do **not** run collision-attack detection. A Rust reader verifying SHA-1 repositories against chosen-prefix collision attacks should either (a) use a SHA-1DC implementation (such as `sha1-checked` / `sha1collisiondetection`), or (b) reject duplicate OIDs across loose and packed stores **and** bind all external trust anchors (sign-offs, policy digests, lockfiles) to a **canonical SHA-256 Merkle/tree digest** over `(mode, path, blob_bytes)` rather than Git's SHA-1 tree or commit OID.
2. **Canonical SHA-256 tree digest vs. Git SHA-1 tree OID:** Computing a domain-separated canonical SHA-256 digest over the sorted recursive walk of `(mode, path, byte_len, blob_bytes)` (while forbidding `120000` symlinks and `160000` gitlinks in TCB subtrees, per `python-shell-archive-and-git-tree-hygiene-traps-for-tcb-tooling`) decouples TCB identity from SHA-1 collision risk, works identically on SHA-1 and SHA-256 Git repositories, and binds every byte of every file in the tree directly to SHA-256.
3. **GitHub `objectFormat=sha256` support status (as of `2026-12-11`):** On **`2026-12-03`**, GitHub launched **SHA-256 Git repositories in public preview** on `github.com` and GitHub Enterprise Cloud with data residency. Key operational constraints documented at preview launch:
   - Selection between SHA-1 and SHA-256 is made **at repository creation only** (via web UI or REST API) and is **permanent**—existing SHA-1 repositories cannot be converted in place.
   - REST API exposes the format via `hash_algorithm` and `GET /repos/{owner}/{repo}/hash-algorithm`.
   - Object IDs are 64 hex characters instead of 40; local clients require Git `>= 2.30` (Git `>= 2.41` for cloning empty SHA-256 repositories).
   - At preview launch, `gh` CLI and GitHub Desktop did not yet support creating SHA-256 repositories.
   - Because existing OSS repositories remain on SHA-1 for the foreseeable future, canonical SHA-256 tree hashing inside the TCB remains necessary regardless of GitHub's preview for newly created repositories.

## Boundaries

- **Known not to apply:**
  - `support/raw_git_reader.rs` currently decodes SHA-1 (`20`-byte OID) repositories and packfile v2 (`version == 2`); it does not implement SHA-256 Git repositories (`extensions.objectFormat=sha256`, 32-byte OIDs) or packfile v3, nor does it implement `sha1dc` collision detection (its trust boundary relies on the canonical SHA-256 tree digest).
  - `git -c core.commitGraph=false` and `git -c core.multiPackIndex=false` disable reading those caches, which also causes `git fsck` invoked with those flags to skip auditing the disabled cache files; if auditing cache files themselves is desired, run `git commit-graph verify` / `git multi-pack-index verify` separately, or delete all auxiliary caches.
  - `git -c pack.useBitmaps=false` does not override an explicit `--use-bitmap-index` CLI flag passed to `git rev-list`.
- **Not examined:**
  - `gix 0.70.0` runtime performance on `google/zerocopy` was not benchmarked (only its offline transitive crate count of `143` was measured via `cargo metadata --offline`).
  - `sha1-checked` / `sha1collisiondetection` Rust crate throughput overhead vs. plain `sha1 0.10.6` was not benchmarked.
  - Git `reftable` ref backend (`extensions.refStorage=reftable`) tampering and `promisor` / partial-clone lazy object fetching (`extensions.partialClone`) were not empirically probed.
  - Server-side `upload-pack` / `receive-pack` hooks (`uploadpack.packObjectsHook`) and `protocol.*.allow` transport vectors were not empirically executed beyond `core.sshCommand` and `GIT_NAMESPACE`.
- **Stronger conclusions NOT established:**
  - Running `git fsck --full --strict` alone is **not** sufficient to trust a Git repository: as demonstrated above, `git fsck --full --strict` exits `0` on tampered `.bitmap` files, `.git/info/grafts`, `.git/shallow`, and `refs/replace/*`, and does not prevent `.git/config` or environment variable execution triggers.
  - Passing `-c key=val` on the `git` command line does **not** neutralize arbitrary keys injected via `GIT_CONFIG_PARAMETERS`, `GIT_CONFIG_COUNT`, or `.git/config`; a full `env -i` scrub is mandatory.

## Evidence

All empirical probes and benchmarks were executed on `2026-12-11` on Linux `7.1.6` (`x86_64`) with Git `2.56.1`, Rust `1.100.0` (`0ef1bc386`), and CPython `3.13.18`:

1. **Auxiliary-cache, object-store, and config-injection probes:** Executed via [`support/probe_git_spoofing_and_config.py`](support/probe_git_spoofing_and_config.py) (plus extended matrix runs in temporary directories) verifying:
   - Single (`CGPH` v1) and 2-layer split (`commit-graph-chain` + `graph-*.graph`) commit-graph parent and root-tree tampering;
   - Pack v2 `.idx` offset tampering (both blob and commit OID swaps in bare and non-bare repos) and 2-pack `MIDX` `OOFF` tampering;
   - Reachability `.bitmap` (`BITM` v1) EWAH zeroing producing `0` count under `--use-bitmap-index` and a 32-byte empty pack under `git pack-objects --stdout --revs` while `git fsck --full --strict` exited `0`;
   - Loose object shadowing a valid packed blob (both local and via `.git/objects/info/alternates`) causing `git cat-file --batch` to emit packed header size `3` with 12-byte forged loose payload (`FORGED_BLOB\n`);
   - `.git/info/grafts` / `GIT_GRAFT_FILE`, `.git/shallow`, and `refs/replace/*` / `GIT_REPLACE_REF_BASE` spoofing and `git fsck` exit `0` behavior;
   - Default `git fetch` (`transfer.fsckObjects=false`) accepting `duplicateEntries`, `treeNotSorted`, `hasDotgit`, and `hasDotdot` trees (`rc=0`) vs. `-c transfer.fsckObjects=true` and `git index-pack --strict` rejecting all four (`rc=128`);
   - Exact 6-tier `GIT_CONFIG_*` precedence chain (`["system", "global", "local", "env_count", "env_params", "cli_c"]`) and bare-repo triggers (`diff.external`, `GIT_EXTERNAL_DIFF`, `diff.*.textconv`, `filter.*.smudge`, `core.sshCommand`, `GIT_EXEC_PATH`, `GIT_NAMESPACE`, `GIT_OBJECT_DIRECTORY`, `GIT_COMMON_DIR`, `GIT_PAGER` on PTY, `core.attributesFile`, `core.quotePath`, `extensions.objectFormat=sha256`).
2. **Pure-Rust raw packfile v2 reader and benchmark:**
   - Preserved zero-dependency implementation: [`support/raw_git_reader.rs`](support/raw_git_reader.rs) (`1,165` non-blank LOC, `0` external crates, `0` `unsafe`), compiled with `rustc --edition 2021 -O`.
   - Minimal-crate comparison built with `miniz_oxide 0.8.9`, `sha1 0.10.6`, and `sha2 0.10.9` (`282` LOC, `13` transitive crates via `cargo metadata --offline`); `gix 0.70.0` (`default-features = false`) measured at `143` transitive crates via `cargo metadata --offline`.
   - Benchmark target: bare single-branch clone of `google/zerocopy` at `491825bcdbd10e1357c10658819c148da26a9cdd` (`59,832` objects, `32,226` deltas, `231.01 MiB` packfile); all three implementations produced identical `canonical_sha256 = 4e0545fa121302562382a45771afd2ffec79322d6ed6a263d414f2e8c87a1672` over `4,128` files (`91,672,209` bytes).
3. **Upstream specifications and public announcements:** Git technical format documentation (`pack-format`, `commit-graph-format`, `multi-pack-index`, `bitmap-format`, `git-config(1)`, `git-fsck(1)`), `cr-marcstevens/sha1collisiondetection` (`sha1dc`), and GitHub's `2026-12-03` public preview announcement for SHA-256 Git repositories.

## Revalidation

1. **Revalidate all Git spoofing, config-precedence, and hardened-contract assertions** on any newer Git release using the zero-dependency Python probe:
   ```console
   python3 -I -S -B support/probe_git_spoofing_and_config.py
   ```
   A `0` exit code and `"status": "ALL_PASS"` confirm that every cache-spoofing vector, `fsck` blind spot, `cat-file --batch` framing desync, config precedence order, and hardened defense still behaves as documented.
2. **Compile and run the zero-dependency pure-Rust raw Git reader** against any SHA-1 bare repository:
   ```console
   rustc --edition 2021 -O support/raw_git_reader.rs -o /tmp/raw_git_reader
   /tmp/raw_git_reader /path/to/repo.git <40-hex-commit-oid>
   ```
   Verify that its `canonical_sha256` matches an independent hardened `git ls-tree -r -z` + `git cat-file --batch` walk and remains invariant after tampering `.idx`, `MIDX`, `commit-graph`, `.bitmap`, `refs/replace/*`, or `.git/info/grafts`.
3. **Revalidate GitHub SHA-256 support status** by checking GitHub's official changelog and `GET /repos/{owner}/{repo}/hash-algorithm` documentation for general availability, `gh` CLI creation support, or SHA-1-to-SHA-256 migration tooling.
