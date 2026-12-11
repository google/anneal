# Git Anti-Rollback, Evil Merges, Diff Deception, and Cross-Tool Parser Differentials

## Summary

Review-gated Trusted Computing Base (TCB) workflows fail open along three distinct seams: Git merge semantics and rollback-vulnerable sign-off state machines, human-review diff deception across Lean 4 / Rust / GitHub PR views, and cross-tool serialization and POSIX process-exit differentials. Empirical probing across Git `2.56.1`, Lean `v4.35.0`, `rustc 1.100.0` / `1.102.0-nightly`, CPython `3.13.18`, `jq 1.8.2`, `PyYAML 6.0.3`, and `serde_json` establishes:

1. **Evil merges and criss-cross merges break combined diffs and three-dot PR diffs:**
   - Bare `git diff-tree -r <merge>` emits **empty output** on merge commits; combined diffs (`git diff-tree -c` and `--cc`, also used by `git show <merge>`) emit **empty output** when a conflict-resolution evil merge silently picks parent 2 (`--theirs`), dropping a security fix previously landed on parent 1 (`main`).
   - Under a **criss-cross merge** (two merge bases `A1` and `B1`), `git diff A2...B2` (three-dot diff semantics) arbitrarily selects one merge base and can **completely omit** a TCB regression (`tcb.txt` reverting from `V1_FIXED` to `V0_VULN`), while `git merge-tree --write-tree A2 B2` succeeds cleanly (`rc=0`, zero conflict) with `tcb.txt` silently reverted to `V0_VULN`.
   - **Content-addressed TCB sign-offs require monotonic transition binding, not eternal set membership:** Approving `H(TCB) ∈ ApprovedSet` permits rolling back `TCB_v2` to a previously approved but vulnerable `TCB_v1` (or mix-and-matching disjointly approved components). Anti-rollback requires signing `(repo_id, tcb_epoch, prev_tcb_digest -> next_tcb_digest)` anchored to a non-fast-forward-protected `refs/heads/*` branch or `refs/tags/*` tag—**never** `refs/notes/*` or custom `refs/*`, because GitHub Rulesets `target` only covers `"branch"` (`refs/heads/*`), `"tag"` (`refs/tags/*`), and `"push"`.
2. **Lean `v4.35.0` silently accepts Greek homoglyphs, guillemet-escaped Cyrillic/ZWSP/BiDi identifiers, Trojan Source BiDi RLO, and whitespace-invisible indentation shifts:**
   - Lean `v4.35.0` rejects unescaped Cyrillic `а` (`U+0430`) and `U+200B` ZWSP in identifiers, **but silently accepts with exit `0` and ZERO warnings**: (a) unescaped **Greek homoglyphs** (`def ok` vs. `def οk` using `U+03BF`, `def Auth` vs. `def Αuth` using `U+0391`), (b) **guillemet-escaped identifiers** containing Cyrillic `а`, `U+200B` ZWSP, or `U+202E` BiDi RLO (`def «vаlid»`, `def «foo​bar»`, `def «a‮b»`), and (c) **Trojan Source BiDi RLO (`U+202E`) and `U+200B` ZWSP in comments and string literals**. By contrast, `rustc 1.102.0-nightly` hard-denies BiDi RLO in comments/literals by default (`text_direction_codepoint_in_comment`/`_literal`), while only **warning** (`rc=0`) on Cyrillic/Greek homoglyphs (`confusable_idents`, `mixed_script_confusables`) and accepting `U+200B` silently in comments/strings.
   - Dedenting a statement by 2 spaces in a Lean `v4.35.0` `do` block moves it outside an `if cond then` branch (changing `#eval gate false` from `0` to `10`), while **`git diff -w` and `git diff -b` (matching GitHub's `?w=1` "Hide whitespace") emit zero bytes**.
   - In-tree `.gitattributes` entries (`*.lean binary` / `-diff`) suppress patch output to `Binary files ... differ` unless `--text` is forced; `linguist-generated=true` collapses diffs in GitHub's PR UI; and `core.quotePath=true` (default) C-octal-escapes non-ASCII paths in `git ls-tree`/`diff-tree` unless `-z` or `-c core.quotePath=false` is used.
3. **Serialization, BOM, `> 2^53` integer precision, and POSIX exit-code fail-open traps:**
   - **UTF-8 BOM (`\xEF\xBB\xBF`):** Breaks Linux shebang execution (`ENOEXEC`), Python `tomllib`, Python `json.loads(str)`, and Rust `serde_json`, yet is **accepted** by Python `json.loads(bytes)`, `jq 1.8.2`, and Git `.gitignore`/`.gitattributes`—creating silent cross-tool mismatches (e.g., line-1 `CODEOWNERS` or custom parsers that do not strip BOM).
   - **`> 2^53` integer loss in `jq 1.8.2`:** Although `jq 1.8.2` preserves `9007199254740993` (`2^53 + 1`) and `18446744073709551615` (`u64::MAX`) on pure passthrough via `decnum`, **any arithmetic** (even `+ 0` or `+ 1`) converts through IEEE-754 `double`, turning `9007199254740993 + 0` into `9007199254740992` (`(.b + 0) == .a` is `true`, `(.a + 1) == .a` is `true`) and `u64::MAX + 0` into `18446744073709552000`.
   - **Duplicate JSON keys in `serde_json`:** `serde_json::Value` resolves duplicates **last-wins** (`true`), whereas `#[derive(Deserialize)]` structs **reject** duplicate fields.
   - **POSIX exit-code truncation & signal death:** `std::process::exit(256)` produces `ExitStatus::code() == Some(0)` and `status.success() == true` (mod-256 `WEXITSTATUS` truncation); `SIGKILL` and `SIGPIPE` produce `ExitStatus::code() == None` (`success() == false`), turning `status.code().unwrap_or(0) == 0` into a silent fail-open pass.

## Applicability

These findings apply to human-reviewed PR workflows, GitHub Rulesets governance, Lean 4 + Rust verification repositories, and cross-language CI/TCB gate pipelines (Git, Rust, Lean 4, Python, `jq`, GitHub Actions). This report complements `python-shell-archive-and-git-tree-hygiene-traps-for-tcb-tooling` (which documents the 6-way glob dialect matrix and general archive/PyYAML/tar traps) and `git-256-auxiliary-cache-spoofing-config-injection-and-pure-rust-object-reading` (which covers Git object-store/cache hardening).

- **Direct execution observations** were collected on `2026-12-11` on Linux `7.1.6` (`x86_64`) using:
  - Git `2.56.1` (upstream 2.56.1-series build)
  - Lean `4.35.0` (`eb6cafb7290e8bd5f2937522d8d804f58f02bafc`)
  - Rust `1.100.0` (`0ef1bc386`, 2026-11-09) and `1.102.0-nightly` (`739adecd4`, 2026-11-24)
  - CPython `3.13.18`, `jq 1.8.2`, `PyYAML 6.0.3`, and `serde_json 1.x`
- **Documentation-grounded claims** cover GitHub Rulesets REST API ref-target scope (`target: "branch" | "tag" | "push"`), GitHub PR UI `?w=1` and `linguist-generated=true` behavior, and GitHub Actions YAML anchors/aliases support (rolled out September 2025; merge keys `<<:` remain unsupported).

## Findings

### 1. Evil Merges, Criss-Cross Merges, and Anti-Rollback Sign-Off State Machines

#### 1.1 Empirical Diff Matrix: Evil Merges and Criss-Cross Merges on Git `2.56.1`

Basis: normative (`git-diff-tree(1)`, `git-diff(1)`, `git-merge-tree(1)`) + execution (`support/probe_merges_deception_and_parsers.py`)

Three adversarial merge topologies were constructed and probed on Git `2.56.1`:
- **Scenario A (Untouched-TCB evil merge `E1`):** `M1` edits `app.rs`; `F1` edits `feat.rs`; merge commit `E1` (parents `M1`, `F1`) silently backdoors untouched `tcb.rs` (`true` -> `false`).
- **Scenario B (Conflict-resolution evil merge `E2`):** `M2` adds `&& x < 100 // SECURITY FIX` to `tcb.rs`; `F2` adds a benign comment to the same line; merge commit `E2` resolves the conflict with `--theirs` (`F2`), silently dropping `main`'s security fix.
- **Scenario C (Criss-cross merge `A2`, `B2` with two merge bases `A1`, `B1`):** `Base` has `tcb.txt = V0_VULN`. `A1` fixes `tcb.txt = V1_FIXED`; `B1` (newer timestamp) touches only `b.txt`. `A2` (`main`) merges `B1` keeping `V1_FIXED`; `B2` (PR head) merges `A1` while reverting `tcb.txt` to `V0_VULN`.

| Command | Scenario A: Untouched-TCB Evil Merge (`E1`) | Scenario B: Drop `main`'s Fix via `--theirs` (`E2`) | Scenario C: Criss-Cross Merge (`A2` vs. `B2`) |
| :--- | :--- | :--- | :--- |
| **`git diff-tree -r <E>`** (default) | **EMPTY (`""`)** — ignores merge commits! | **EMPTY (`""`)** | N/A (single-commit form) |
| **`git diff-tree -c -r <E>`** | Shows `MM tcb.rs` | **EMPTY (`""`)** — `E2 == F2`, so combined diff omits `tcb.rs`! | N/A |
| **`git diff-tree --cc -p <E>`** (also `git show <E>`) | Shows `diff --cc tcb.rs` | **EMPTY (`""`)** — completely hides deletion of `SECURITY FIX`! | N/A |
| **`git diff-tree -m -r <E>`** | Emits 2 full diffs (vs `M1` and vs `F1`); note `--first-parent` is **ignored** by `diff-tree`! | Shows diff vs `M2` (and empty vs `F2`) | N/A |
| **`git diff <base>...<head>`** (three-dot) | Shows `feat.rs`, `tcb.rs` (since `merge-base(M1, E1) == M1`) | Shows deletion of `SECURITY FIX` | **OMITS `tcb.txt` COMPLETELY (`rc=0`)** when `merge-base` picks `B1` (emits only stderr warning `multiple merge bases`)! |
| **`git diff <base>..<head>`** (two-dot / `diff-tree -r <base> <head>`) | **CATCHES** `tcb.rs` (`M1..E1`) | **CATCHES** deletion of `SECURITY FIX` (`M2..E2`) | **CATCHES** `-V1_FIXED / +V0_VULN` (`A2..B2`) |
| **`git merge-tree --write-tree P1 P2`** | Clean (`rc=0`), tree `aa650f2a...` **differs** from `E1^{tree}` (`c3bdcfd4...`) | Conflict (`rc=1`) | **CLEAN (`rc=0`) AND SILENTLY REVERTS `tcb.txt` TO `V0_VULN`!** (virtual base `merge(A1,B1)` has `V1_FIXED`, so `B2`'s revert applies cleanly!) |

**Operational invariants (derived):**
1. **Never rely on combined diffs (`-c`, `--cc`, `git show <merge>`) or three-dot diffs (`base...head`) for TCB change detection.** Always evaluate the **actual post-merge candidate tree** `T_cand` directly against the live target branch tree `T_main` (`git diff-tree -r T_main T_cand` or direct canonical SHA-256 comparison of TCB subtrees).
2. **Detect untouched-file evil merges** on clean merges by checking `E^{tree} == git merge-tree --write-tree E^1 E^2`, and reject or require explicit re-review whenever `git merge-base --all base head` returns `> 1` merge base (criss-cross DAG).
3. **Note `git diff-tree` flag gotcha:** Passing `--first-parent` to `git diff-tree -m -r <E>` does **not** restrict output to the first parent (it still emits diffs against both parents); always pass explicit two-tree arguments (`git diff-tree -r <E>^1 <E>`).

#### 1.2 Content-Addressed TCB Sign-Off Anti-Rollback State Machine & GitHub Rulesets Scope

Basis: derived (state-machine analysis) + documentation (GitHub Rulesets REST API)

Consider a repository where modifications to a protected TCB subtree require human cryptographic sign-off:

1. **Vulnerable Eternal-Set Model (`H(TCB_cand) ∈ ApprovedSet`):**
   - Suppose `TCB_v1` (with an undiscovered soundness bug) is signed off (`H_1 ∈ ApprovedSet`). Later `TCB_v2` fixes the bug (`H_2 ∈ ApprovedSet`) and lands on `main`.
   - **Rollback attack:** An attacker submits a PR reverting `TCB` back to `TCB_v1` (possibly disguised via an evil merge or criss-cross revert). Because `H(TCB_v1) == H_1 ∈ ApprovedSet`, the gate accepts the rollback with **zero new human sign-off**!
   - **Mix-and-match attack:** If a system approves multiple independent TCB subtrees (`ApprovedSet_A`, `ApprovedSet_B`) separately rather than binding a single joint canonical root digest, an attacker can combine an older `A_v1` with a newer `B_v2` whose mutual invariants were never verified together.
2. **Monotonic Transition + Epoch-Bound State Machine:**
   - Maintain a monotonic state `(tcb_epoch: u64, tcb_digest: Sha256)` on the protected target branch (`live_main`).
   - A candidate merge tree `T_cand` is authorized iff either:
     - **No-op TCB transition:** `H_sha256(TCB(T_cand)) == H_sha256(TCB(live_main))` (zero TCB byte/mode change against live `main`, eliminating both evil-merge and criss-cross silent reversions); **OR**
     - **Signed monotonic transition:** A valid threshold human signature over domain-separated tuple `(repo_id, target_ref, tcb_epoch_next, prev_tcb_digest, next_tcb_digest)` satisfies:
       `prev_tcb_digest == H_sha256(TCB(live_main))`, `next_tcb_digest == H_sha256(TCB(T_cand))`, and `tcb_epoch_next == epoch(live_main) + 1`, with the epoch file itself inside the hashed TCB subtree so `main` cannot silently reuse an old epoch.
   - Because `prev_tcb_digest` and `tcb_epoch_next` bind strictly to the **current live tip** of `main`, replaying `TCB_v1`'s old sign-off (`prev = H_0, next = H_1, epoch = 1`) fails against `live_main` (`H_2, epoch = 2`), and mix-and-matching is impossible because a single canonical SHA-256 covers the entire joint TCB closure.
3. **GitHub Rulesets Ref-Target Scope (documentation):**
   - GitHub's Rulesets API restricts the `target` parameter strictly to `"branch"` (`conditions.ref_name` patterns under `refs/heads/*`, plus `~DEFAULT_BRANCH`/`~ALL`), `"tag"` (`refs/tags/*`), or `"push"` (repository-wide push restrictions without per-ref conditions).
   - **GitHub Rulesets cannot protect `refs/notes/*` or arbitrary custom refs (`refs/signoffs/*`, `refs/meta/*`).** Any push-access collaborator can overwrite or delete unprotected `refs/notes/*` refs. Therefore, an anti-rollback anchor or sign-off ledger governed by GitHub Rulesets **must** reside on a protected `refs/heads/*` branch (with `deletion` + `non_fast_forward` + linear-history/PR rules) or protected `refs/tags/*` namespace—or outside Git in an external append-only log.

---

### 2. Human-Review Diff Deception (Lean `v4.35.0`, `rustc`, `git diff -w`, `.gitattributes`, Paths)

#### 2.1 Unicode Homoglyph, Zero-Width, and Trojan Source BiDi Matrix: Lean `v4.35.0` vs. `rustc 1.102.0-nightly`

Basis: execution (`support/probe_merges_deception_and_parsers.py`)

| Attack Vector | Lean `v4.35.0` Behavior | `rustc 1.102.0-nightly` Behavior |
| :--- | :--- | :--- |
| **Cyrillic homoglyph in unescaped ident** (`def vаlid` / `fn vаlid`, `U+0430`) | **REJECTED (`rc=1`)**: `error: expected token` (Lean `isIdFirst`/`isIdRest` excludes Cyrillic) | **ACCEPTED (`rc=0`!)** with warnings only (`#[warn(confusable_idents)]`, `#[warn(mixed_script_confusables)]`) |
| **Greek homoglyph in unescaped ident** (`def ok` vs `def οk` `U+03BF`, `def Auth` vs `def Αuth` `U+0391`) | **SILENTLY ACCEPTED (`rc=0`, ZERO warnings!)** — Lean permits Greek in unescaped identifiers! | **ACCEPTED (`rc=0`!)** with warnings only (`confusable_idents`, `mixed_script_confusables`) |
| **Guillemet-escaped ident with Cyrillic `а`, ZWSP `U+200B`, or BiDi RLO `U+202E`** (`def «vаlid»`, `def «foo​bar»`, `def «a‮b»`) | **SILENTLY ACCEPTED (`rc=0`, ZERO warnings!)** | N/A (Rust has no guillemet ident escaping) |
| **Zero-width space (`U+200B`) in unescaped ident** | **REJECTED (`rc=1`)**: `error: expected token` | **REJECTED (`rc=1`)**: `unknown start of token: \u{200b}` |
| **Zero-width space (`U+200B`) in comments and string literals** | **SILENTLY ACCEPTED (`rc=0`, ZERO warnings!)** | **SILENTLY ACCEPTED (`rc=0`, ZERO warnings!)** |
| **Trojan Source BiDi RLO (`U+202E`) in comments** (`/- ‮ ... -/` / `// ‮ ...`) | **SILENTLY ACCEPTED (`rc=0`, ZERO warnings!)** | **HARD-REJECTED (`rc=1`)**: `#[deny(text_direction_codepoint_in_comment)]` on by default |
| **Trojan Source BiDi RLO (`U+202E`) in string literals** (`"user‮"`) | **SILENTLY ACCEPTED (`rc=0`, ZERO warnings!)** | **HARD-REJECTED (`rc=1`)**: `#[deny(text_direction_codepoint_in_literal)]` on by default |

**Hardening invariant (derived):** Because Lean `v4.35.0` emits **zero** diagnostics for Trojan Source BiDi controls, Greek homoglyphs, and guillemet-escaped Cyrillic/ZWSP/BiDi identifiers—and `rustc` only warns (does not deny) on confusable identifiers and ignores `U+200B` in comments/strings—TCB gates should scan all reviewed `.lean`, `.rs`, workflow, and policy blobs at the raw byte/Unicode scalar level and reject:
- All BiDi control characters (`U+061C`, `U+200E`–`U+200F`, `U+202A`–`U+202E`, `U+2066`–`U+2069`);
- Invisible/format characters (`U+200B`–`U+200D`, `U+2060`, `U+FEFF` inside files, non-ASCII whitespace, Unicode tag block `U+E0000`–`U+E007F`);
- Non-ASCII identifiers (or mixed-script / guillemet `«...»` identifiers outside an explicit allowlist of mathematical operators in Lean proofs), plus `-D confusable_idents -D mixed_script_confusables -D uncommon_codepoints` in Rust.

#### 2.2 Lean 4 Indentation-Sensitive Semantics Invisible to `git diff -w` (GitHub `?w=1`)

Basis: execution (`support/probe_merges_deception_and_parsers.py`)

Lean 4's layout-sensitive syntax (`do`, `by`, `where`, `match`, `if ... then`) derives block scoping from column indentation. Empirically on Lean `v4.35.0`:
- **Commit 1 (`v1`):** `x := x + 10` indented 4 spaces (inside `if cond then`):
  ```lean
  def gate (cond : Bool) : Id Nat := do
    let mut x := 0
    if cond then
      x := 1
      x := x + 10
    return x
  #eval gate false  -- outputs: 0
  ```
- **Commit 2 (`v2`):** Dedent `x := x + 10` by 2 spaces (now executes unconditionally outside `if cond then`): `#eval gate false` outputs **`10`** (`rc=0`).
- **Observed diff output:** Both `git diff -w HEAD~1..HEAD` (matching GitHub PR UI `?w=1` "Hide whitespace") and `git diff -b HEAD~1..HEAD` emit **literally zero bytes (`""`)**.

#### 2.3 `.gitattributes` Diff Collapsing and Path Normalization Differentials

Basis: documentation (GitHub Linguist / PR docs) + execution (`support/probe_merges_deception_and_parsers.py`)

1. **`.gitattributes` diff suppression:** Marking `trusted.lean binary` (or `-diff`) in `.gitattributes` causes `git diff` to replace a patch adding `axiom backdoor : False` with `Binary files a/trusted.lean and b/trusted.lean differ` (overridden only by `git diff --text` or reading raw blobs). On GitHub, `linguist-generated=true` collapses the file by default in the PR diff view, and combining `-diff` suppresses the text diff completely. Any PR modifying `.gitattributes` in a TCB-governed repository is itself a TCB-review-surface change.
2. **Path quoting and OS-incompatible path tails:**
   - Default `git ls-tree` (`core.quotePath=true`) quotes `café.lean` as `"caf\303\251.lean"`; naive path-prefix checkers comparing against UTF-8 strings miss quoted paths unless `-z` or `-c core.quotePath=false` is used.
   - Git cleanly stores `tcb.txt.` (trailing dot) and `tcb.txt ` (trailing space) simultaneously in a single tree; Windows NTFS strips trailing dots and spaces, colliding both with `tcb.txt`. (For the full 6-way glob dialect matrix across `fnmatch`, `pathlib`, `git check-ignore`, Bash, `CODEOWNERS`, and Rust `globset`, and NFC/NFD/case collisions, see `python-shell-archive-and-git-tree-hygiene-traps-for-tcb-tooling`.)

---

### 3. Dual-Parser, Serialization, and Process-Exit Differentials

#### 3.1 Duplicate Keys, UTF-8 BOM, `> 2^53` Integer Precision, and YAML 1.1 vs. 1.2

Basis: normative (RFC 8259, TOML v1.0.0, YAML 1.2.2) + documentation (GitHub Actions YAML docs) + execution (`support/probe_merges_deception_and_parsers.py`)

| Input / Feature | Python `3.13.18` (`json` / `tomllib`) | `jq 1.8.2` | Rust `serde_json 1.x` | `PyYAML 6.0.3` (YAML 1.1) | Git `2.56.1` / Linux Kernel / GitHub Actions |
| :--- | :--- | :--- | :--- | :--- | :--- |
| **Duplicate JSON key** (`{"approved": false, "approved": true}`) | `json.loads`: **last-wins** (`True`); rejects only with custom `object_pairs_hook` | **Last-wins** (`true`) | `serde_json::Value`: **last-wins** (`true`); `#[derive(Deserialize)]` struct: **REJECTS** (`duplicate field`) | **Last-wins** (`True`) | N/A |
| **UTF-8 BOM (`\xEF\xBB\xBF`) on byte 0** | `json.loads(str)`: **REJECTS** (`Unexpected UTF-8 BOM`); **`json.loads(bytes)`: ACCEPTS!**; `tomllib.loads`: **REJECTS** | **ACCEPTS** (`rc=0`, parses JSON) | `serde_json::from_str`: **REJECTS** (`expected value at line 1 column 1`) | Strips BOM on `safe_load` | Linux kernel `execve` on BOM `#!/bin/sh`: **FAILS (`ENOEXEC`, errno 8)**; Git `.gitignore` & `.gitattributes`: **strips BOM** (line 1 still matches!), whereas naive line-1 parsers (e.g., custom `CODEOWNERS` scanners reading UTF-8 without `utf-8-sig`) fail to match line 1! |
| **Integer `2^53 + 1` (`9007199254740993`) vs `2^53` (`9007199254740992`) and `u64::MAX`** | Exact arbitrary-precision `int` (`a != b`, `u64::MAX` exact) | **SPLIT BEHAVIOR:** passthrough `.b` preserves `9007199254740993` (`decnum`), **but ANY arithmetic** (`.b + 0`, `.a + 1`, `.u64max + 0`) rounds via IEEE-754 `double`: `(.b + 0) == .a` -> **`true`**, `(.a + 1) == .a` -> **`true`**, `u64::MAX + 0` -> **`18446744073709552000`**! | Exact `u64` (`18446744073709551615` exact) | Exact `int` | JavaScript `JSON.parse` / IEEE-754 `float`: `9007199254740992 == 9007199254740993` is **`true`**! |
| **YAML 1.1 vs. 1.2 & GitHub Actions** | N/A | N/A | N/A | `on:` -> **`True`**; `no` -> **`False`**; `mode: 0755` -> **octal `493`**; supports `<<:` merge keys | GitHub Actions uses YAML 1.2 Core Schema (`on:` = `"on"`, `no` = `"no"`, `0755` = `755`), **added YAML anchors `&` / aliases `*` in September 2025**, and **still rejects `<<:` merge keys** (doc) |

**Security consequences:**
- Comparing 64-bit IDs (such as GitHub run IDs, installation IDs, or 64-bit timestamps/nonces `> 2^53`) in `jq` arithmetic or JavaScript `Number` silently aliases distinct IDs; encode 64-bit identifiers as JSON **strings** whenever they cross `jq`/JS boundaries.
- Combining a `serde_json::Value` or `json.loads` pre-check with a `#[derive(Deserialize)]` consumer (or a first-wins vs. last-wins parser) creates a classic policy-smuggling differential unless duplicate keys are rejected at ingress.
- Reject UTF-8 BOM (`\xEF\xBB\xBF`) outright on all TCB configuration, policy, script, and `CODEOWNERS` files so no tool silently disagrees on line 1.

#### 3.2 POSIX `exit(256) == 0` Truncation and Signal Termination (`ExitStatus::code() == None`)

Basis: normative (POSIX `waitpid(2)` / `WEXITSTATUS`) + execution (`support/probe_merges_deception_and_parsers.py`)

Empirically verified with Rust `1.100.0` (`std::process::Command` + `std::process::exit`):

| Child Termination | Rust `status.code()` | Rust `status.success()` | Fail-Open Bug Pattern |
| :--- | :--- | :--- | :--- |
| **`std::process::exit(256)`** (e.g., `exit(error_count as i32)` when 256 errors occur!) | **`Some(0)`** (POSIX masks status with `& 0xFF`) | **`true`!!** | Returning an unbounded failure count as an exit code silently turns 256, 512, ... errors into exit `0` (**PASS**)! Always clamp non-zero error codes to `1` (or `1..=125`). |
| **`std::process::exit(-1)`** | `Some(255)` | `false` | Sign-extension wraps to `255`. |
| **Killed by `SIGKILL` (OOM killer / `kill -9`)** | **`None`** | `false` | Checking `status.code().unwrap_or(0) != 0` or `status.code() == Some(1)` treats OOM-killed verifiers as **PASS**! |
| **Killed by `SIGPIPE`** (downstream pipe closed early; note Rust's own runtime sets `SIG_IGN`, whereas C/Python/Git subprocesses often die with `SIGPIPE`) | **`None`** | `false` | Same `None` trap; always gate on `status.success()` (which requires normal exit with code `0`), never on `status.code() != Some(1)` or `unwrap_or(0)`. |

## Boundaries

- **Known not to apply:**
  - `git diff-tree -c`/`--cc` empty output in Scenario B occurs specifically when a merge commit's file content matches at least one parent verbatim; if the merge introduces bytes differing from *all* parents (Scenario A), `-c`/`--cc` does report the file.
  - POSIX mod-256 exit-code truncation (`WEXITSTATUS`) is specific to POSIX/Unix kernels (Linux, macOS, BSD); Windows `ExitProcess` preserves 32-bit exit codes.
  - Rust binaries ignore `SIGPIPE` by default in the Rust standard library runtime unless reset to `SIG_DFL` (as done explicitly in the `SIGPIPE` probe); C, Go, Python, and `/usr/bin/git` subprocesses retain default `SIGPIPE` termination (`code() == None`).
- **Not examined:**
  - Live GitHub web UI rendering of GitHub Actions YAML anchors, `?w=1` on Lean 4 files, and live GitHub Rulesets API responses against a hosted repository were not queried over the network; GitHub Rulesets `target` scope, `linguist-generated=true`, and September 2025 Actions YAML anchor support are grounded in official GitHub documentation.
  - Lean 4 `by` tactic-block and `where`-clause indentation shifts (beyond `do`-block indentation) were not separately executed, though the same layout-sensitivity and `git diff -w` blindness mechanism applies.
  - Other JSON/YAML parsers (e.g., `simdjson`, Go `encoding/json`, `serde_yaml`, `yq`, Node.js `JSON.parse` live execution—`node` was not installed on the probe host; IEEE-754 `double` equivalence was verified via Python `float` and `jq 1.8.2` arithmetic).
- **Stronger conclusions NOT established:**
  - Observing `git merge-tree --write-tree P1 P2 == E^{tree}` does **not** prove a merge is safe under criss-cross ancestry: as Scenario C demonstrated, `git merge-tree --write-tree A2 B2` exited `0` while silently reverting `tcb.txt` to `V0_VULN`.
  - Observing `jq 1.8.2` preserve a `> 2^53` integer on `.field` passthrough does **not** mean `jq` supports 64-bit integer arithmetic: even `.field + 0` silently rounds to IEEE-754 `double`.

## Evidence

All empirical probes were executed on `2026-12-11` on Linux `7.1.6` (`x86_64`) via [`support/probe_merges_deception_and_parsers.py`](support/probe_merges_deception_and_parsers.py) and companion targeted runs:

1. **Git `2.56.1` evil-merge and criss-cross merge probes:**
   - Scenario A (`E1`): `diff-tree -r E1` emitted `""`; `diff-tree -m --first-parent -r E1` emitted diffs against *both* parents; `merge-tree --write-tree M1 F1` returned `rc=0` with a tree OID differing from `E1^{tree}`.
   - Scenario B (`E2`, resolving conflict with `--theirs`): `diff-tree -c -r E2`, `diff-tree --cc -r E2`, and `diff-tree --cc -p E2` all emitted `""`, while `diff M2..E2` showed the removal of `x > 0 && x < 100 // SECURITY FIX`.
   - Scenario C (`A2`, `B2` with `B1` newer than `A1`): `merge-base --all A2 B2` returned 2 commits (`B1` and `A1`); `git diff A2...B2` emitted stderr warning `multiple merge bases, using <B1>`, exited `0`, and **omitted `tcb.txt`**; `git diff A2..B2` showed `-V1_FIXED / +V0_VULN`; `git merge-tree --write-tree A2 B2` returned `rc=0` with `tcb.txt == "V0_VULN\n"`.
2. **Lean `v4.35.0` (`eb6cafb7290e8bd5f2937522d8d804f58f02bafc`) and `rustc 1.102.0-nightly` (`739adecd4`) Unicode & indentation probes:**
   - Lean `v4.35.0` exited `0` with empty stdout/stderr on Greek homoglyphs (`ok`/`οk`, `Auth`/`Αuth`), guillemet-escaped identifiers (`«vаlid»`, `«foo​bar»`, `«a‮b»`), BiDi RLO (`U+202E`) in comments/strings, and ZWSP (`U+200B`) in comments/strings; exited `1` (`expected token`) on unescaped Cyrillic `а` and unescaped ZWSP.
   - `rustc 1.102.0-nightly` exited `1` on BiDi RLO in comments (`text_direction_codepoint_in_comment`) and string literals (`text_direction_codepoint_in_literal`), exited `0` with `confusable_idents` + `mixed_script_confusables` warnings on Cyrillic and Greek homoglyph identifiers, and exited `0` silently on ZWSP in comments/strings.
   - Lean `v4.35.0` `do`-block dedent changed `#eval gate false` from `0` to `10` while `git diff -w` and `git diff -b` emitted `""`.
   - `.gitattributes` `trusted.lean binary` collapsed `git diff` to `Binary files ... differ` while `git diff --text` exposed `axiom backdoor : False`; `git ls-tree` escaped `café.lean` as `\303\251` under default `core.quotePath=true`.
3. **Parser, BOM, precision, and POSIX exit probes:**
   - `json.loads(str)` rejected BOM (`JSONDecodeError`) while `json.loads(bytes)` and `jq 1.8.2` accepted it; `tomllib` rejected BOM (`TOMLDecodeError`); Linux `execve` rejected BOM shebang (`errno=8, ENOEXEC`); Git `check-ignore` and `check-attr` stripped BOM on line 1.
   - `jq 1.8.2`: `.b` -> `9007199254740993`, `(.b + 0) == .a` -> `true`, `(.a + 1) == .a` -> `true`, `.u64max + 0` -> `18446744073709552000`.
   - `PyYAML 6.0.3`: `on:` -> `True`, `flag: no` -> `False`, `mode: 0755` -> `493`.
   - Rust `1.100.0` + `serde_json 1.x`: `Value` duplicate key -> `true` (last-wins); derived `struct` -> `Err`; BOM -> `Err`; `u64::MAX` exact; `exit(256)` -> `code() == Some(0), success() == true`; `exit(-1)` -> `Some(255)`; `SIGKILL` and `SIGPIPE` -> `code() == None, success() == false`.
4. **Upstream documentation:** GitHub Repository Rulesets REST API documentation (`target: branch | tag | push`, `conditions.ref_name`), GitHub Actions *Reusing workflow configurations* (YAML anchors `&` and aliases `*` added September 2025; `<<:` unsupported), and GitHub Linguist `.gitattributes` (`linguist-generated=true`, `-diff`).

## Revalidation

Run the self-contained probe script (set `LEAN_BIN` / `RUSTC_BIN` if not on `PATH`):

```console
LEAN_BIN=/path/to/lean RUSTC_BIN=/path/to/rustc \
  python3 -I -B support/probe_merges_deception_and_parsers.py
```

A `0` exit code and `"status": "ALL_PASS"` confirm all Git merge, Lean 4 / `rustc` Unicode and indentation, `.gitattributes`, BOM, `jq`, and POSIX exit-code behaviors still reproduce. Additionally:
- Check future Lean 4 release notes for native BiDi/homoglyph lexer diagnostics (if Lean adds deny-by-default BiDi lints, the `bidi.lean` assertion will fail cleanly).
- Check GitHub's Rulesets API documentation if GitHub adds a `ref` target beyond `branch` (`refs/heads/*`), `tag` (`refs/tags/*`), and `push`.
- Check `jq` release notes if `decnum` arithmetic replaces IEEE-754 `double` for `+`/`-` operations.
