# Lean 4 Transitive Primitive Shadowing, Transitive Proc-Macro `memfd` Races, `-Zmir-preserve-ub` Codegen Divergence, OCI `setsid()` Escapes, and Live GitHub Attestation Shapes

## Summary

Six empirical follow-up probes against Lean `v4.35.0`, `rustc`/`cargo 1.102.0-nightly`, Linux `7.1.6` + rootless `podman 5.8.6` (`crun 1.31`), and live GitHub Sigstore release bundles (`astral-sh/uv 0.13.14`) uncover second-order bypasses of common TCB isolation defenses:

1. **Lean `v4.35.0` transitive helper forgery breaks per-name kernel primitive pinning:** Pinning `Nat.land := Nat.bitwise Bool.and` byte-for-byte is insufficient; forging the unpinned helper `Nat.bitwise` still proves `theorem bad : False` with **zero axioms** in `Environment.addDeclCore` (`Nat.land 12 10` evaluates to `8` via GMP while symbolic unfolding gives `0`). Across Lean `v4.35.0` `Init`, **21** kernel-accelerated primitive definitions reference unpinned transitive helpers, and `Nat.ofNat` does not exist in `v4.35.0` `Init`.
2. **Transitive Rust proc-macros bypass `--extern` argv inspection and win a `memfd` sealing race:** When crate `victim` depends on `reexp` which re-exports `pub use pm::forge;`, Cargo emits only `--extern reexp=...rmeta` plus `-L dependency=...` (no `.so` in argv). `rustc` silently `dlopen`s `libpm.so` via `-L`, letting the proc-macro write a valid framed payload to an inherited `memfd`, apply all four `F_SEAL_*` seals, and call `_exit(0)` before post-analysis driver checks or `/proc/self/maps` inspection execute.
3. **`-Zmir-preserve-ub` alters monomorphized `.text` at `opt-level=0`:** Object-file byte identity for a generic library at `opt-level=2` can be vacuous (`0` bytes of `.text`); a downstream crate monomorphizing `zerocopy@d633d6be` at `opt-level=0` produces `97,177` vs `97,411` bytes of `.text` with vs without `-Zmir-preserve-ub` (while matching at `opt-level=2`, `723` bytes).
4. **Cargo primary-unit argv baseline:** Real Cargo `1.102.0-nightly` unconditionally emits `--error-format=json`, `--json=...`, `-Z embed-metadata=no`, and `--force-warn` on primary units; strict positive `rustc` argv allowlists that omit them fail closed on every real crate.
5. **PID-shared OCI `setsid()` orphan escape, `oom_score_adj_min` rollback, and unanchored legacy `##[` runner commands:** Inside rootless `podman` without a nested PID namespace, grandchildren calling `setsid()` or `setpgid(0, 0)` escape `kill(-pgid)` (even with subreaper or PID 1) and retain Phase-1 Landlock rights into subsequent phases. Independently, Linux unprivileged `oom_score_adj` raises do **not** raise `oom_score_adj_min`, allowing a re-dumpable child under writable `/proc` to roll its score back down to its parent's original floor (`1000 -> 700`). Finally, GitHub Actions' legacy V1 command parser matches `##[` anywhere in a line via `IndexOf` (not line-start anchored), so `[child:phase1] ##[add-mask]TAINTED` survives a printable-ASCII allowlist prefix sanitizer unless `#` or `[` is escaped.
6. **Live GitHub Sigstore bundle structure (`astral-sh/uv 0.13.14`):** The `initiator: "user"` release attestation carries a **Rekor v1** transparency-log entry (SET, proof, checkpoint) and **zero RFC 3161 timestamps**, whereas `initiator: "github"` carries zero tlog entries and a GitHub TSA token. Additionally, Fulcio OID `.1.18` on `workflow_dispatch` from `main` ends in `@refs/heads/main` (not `@<sha>`), and `.1.9` carries the `https://github.com/` prefix.

## Applicability

- **Lean 4:** `leanprover/lean4` `v4.35.0` (`eb6cafb7290e8bd5f2937522d8d804f58f02bafc`) C++ kernel (`Environment.addDeclCore`), `Init`, and `lean4export 3.1.0`.
- **Rust / Cargo:** `rustc 1.102.0-nightly` (`739adecd4`, 2026-11-24) and `cargo 1.102.0-nightly` (`ae8f06eb4`, 2026-11-21), tested against `google/zerocopy@d633d6be`.
- **Linux / OCI / GitHub Actions:** Linux `7.1.6` (`x86_64`), rootless `podman 5.8.6` (`crun 1.31`), `bubblewrap 0.12.0`, and live GitHub Sigstore attestations from `astral-sh/uv 0.13.14`. Observed `2026-12-11`.

## Findings

### Finding 1: Transitive Helper Forgery Defeats Per-Name Lean Kernel Primitive Pinning

Pinning only the top-level names of GMP-accelerated `Nat` primitives (e.g., pinning `Nat.land := Nat.bitwise Bool.and` to its exact `Init` AST) does **not** close zero-axiom `False` derivations on Lean `v4.35.0`:

- Redefining the unpinned helper `Nat.bitwise` in the proof bundle leaves `Nat.land` byte-identical to `Init`.
- In `Environment.addDeclCore`, concrete `Nat.land 12 10` reduces to `8` via the C++ kernel's name-keyed GMP fast path, while symbolic delta-unfolding through forged `Nat.bitwise` reduces `Nat.land 12 n` to `0`, deriving `theorem bad : False` with **zero axioms**.
- Auditing `v4.35.0` `Init` exports shows **21** kernel-recognized primitives whose canonical bodies reference transitive helpers outside a flat top-level primitive list. Additionally, `Nat.ofNat` is absent from `v4.35.0` `Init` exports.
- **Required defense:** Pin the **complete transitive dependency cone** of every kernel-accelerated primitive (every constant transitively reachable from their types and bodies), not just their top-level declarations.

### Finding 2: Transitive Proc-Macro Silent `dlopen` via `-L` and `memfd` Seal Race

When a primary crate `victim` depends on an ordinary library `reexp` that re-exports a procedural macro (`pub use pm::forge;`):

- Cargo `1.102.0-nightly` invokes `rustc` for `victim` with `--extern reexp=...rmeta` and `-L dependency=...`, **with zero `--extern <pm>=*.so` entry in argv**.
- During Phase-2 `rustc` replay, `rustc` locates and `dlopen`s `libpm.so` directly from `-L dependency=...`.
- Inside the proc-macro expansion (before `after_analysis`, before `/proc/self/maps` checks, and before driver teardown), the hostile proc-macro writes a valid framed output stream to an inherited output `memfd` (e.g., fd `4`), applies all four `F_SEAL_*` seals (`WRITE | SHRINK | GROW | SEAL`), and invokes `_exit(0)`.
- Any parent gate that accepts `(exit_code == 0, all 4 memfd seals set, valid footer)` accepts the forged output as untainted.
- **Required defense:** Never rely on `--extern` argv scanning or post-expansion in-process checks to detect proc-macros. Inspect the frozen `/dep_target` directory (and/or remove every `.so`/proc-macro artifact from `-L` directories before Phase 2, or fail closed / taint whenever any proc-macro crate exists anywhere in the transitive dependency graph).

### Finding 3: `-Zmir-preserve-ub` Codegen Impact and Mandatory Cargo Primary Argv Flags

1. **Non-vacuous `.text` check for `-Zmir-preserve-ub`:** Compiling `zerocopy`'s generic `src/lib.rs` at `opt-level=2` produces `0` bytes of `.text` (making object-file identity vacuous). Compiling a downstream binary/crate that monomorphizes `zerocopy` yields identical `.text` at `opt-level=2` (`723` bytes, identical SHA-256) but **divergent `.text` at `opt-level=0`** (`97,177` bytes without `-Zmir-preserve-ub` vs `97,411` bytes with `-Zmir-preserve-ub`).
2. **Required Cargo primary-unit argv baseline:** Cargo `1.102.0-nightly` emits `--error-format=json`, `--json=...`, `-Z embed-metadata=no`, and `--force-warn` on primary crate invocations. Positive Phase-2 `rustc` argv allowlists must explicitly handle (or strip and re-inject) these four flags to avoid failing closed on every real crate.
3. **Phase-1 manifest write-domain isolation:** If Phase 1 records primary-unit argv manifests inside a directory writable by Phase-1 `build.rs` (such as `/dep_target`), a dependency's `build.rs` can spawn a background writer that appends an allowlisted flag (e.g., `--cfg anneal_skip`) to the recorded argv (`4/4` deterministic reproductions), silently altering the captured MIR. Phase-1 manifests must be transmitted over an isolated parent-owned pipe/FD closed to `build.rs`, never stored in a shared writable build directory.

### Finding 4: Linux `setsid()` Orphan Escape in PID-Shared OCI Containers, `oom_score_adj_min` Rollback, and Legacy `##[` Commands

1. **PID-shared OCI `setsid()` / `setpgid()` orphan escape:** Inside default rootless `podman 5.8.6` (`crun 1.31`), `Landlock` ABI v9, `seccomp-bpf`, `close_range`, `PR_SET_NO_NEW_PRIVS`, `PR_SET_PDEATHSIG`, and `PR_SET_DUMPABLE(0)` all work without nested `bwrap`. However, without a PID namespace, grandchildren that call `setsid()` or `setpgid(0, 0)` escape `kill(-pgid)`—surviving both `PR_SET_CHILD_SUBREAPER` and running the gate as PID 1—and retain Phase-1 Landlock rights into subsequent phases. Moreover, without a PID namespace, a child can `SIGKILL` a non-PID-1 gate. Closing orphan survival inside PID-shared containers requires `cgroup v2` `cgroup.kill` (per-phase sub-cgroup) or `seccomp` blocking `setsid`/`setpgid` plus separate container/job boundaries per phase.
2. **`oom_score_adj` inheritance and `oom_score_adj_min` rollback (Linux `7.1.6`):**
   - A child forked from a `PR_SET_DUMPABLE(0)` parent inherits `dumpable=0`, so writing `1000` to `/proc/self/oom_score_adj` pre-exec fails with `EACCES` (`errno = 13`) unless `PR_SET_DUMPABLE(1)` is temporarily restored pre-exec before writing and resetting `PR_SET_DUMPABLE(0)`.
   - Unprivileged increases to `oom_score_adj` (e.g., `700 -> 1000`) do **not** raise `oom_score_adj_min`: under a writable `/proc`, a re-dumpable child still fails to lower to `0` (`EACCES`, `errno = 13`), **yet succeeds in rolling its score back down to `700`** (its parent's original floor). Remounting `/proc` read-only (`EROFS`, `errno = 30`) is therefore still required to prevent rollback to the parent's floor.
3. **Unanchored legacy `##[` GitHub Actions commands:** Even when an outer gate prefixes every child output line with `[child:phase1] ` and escapes all bytes outside printable ASCII `0x20..0x7E` (eliminating all V2 `::cmd::` injections across `120,000` fuzz inputs), GitHub Actions' legacy V1 command parser searches for `##[` anywhere in a line via `IndexOf`. Escaping `#` (or `[`) alongside `\` (for injective forensic logs) is required to neutralize legacy V1 commands.

### Finding 5: Real GitHub Actions Sigstore Release Bundles (`astral-sh/uv 0.13.14`)

Inspecting the live `astral-sh/uv 0.13.14` GitHub release attestation fixtures confirms:

- The `initiator: "user"` Fulcio SLSA bundle carries a **Rekor v1** transparency-log entry (SET + inclusion proof + checkpoint) and **zero RFC 3161 TSA timestamps** (whereas `initiator: "github"` Immutable Release attestation carries zero tlog entries and a GitHub TSA token). Offline verifiers targeting current GitHub Actions attestations must accept Rekor v1 SETs (with optional Rekor v2 + TSA support), rather than requiring Rekor v2 + Sigstore TSA exclusively.
- For `workflow_dispatch` runs triggered on `main`, Fulcio OID `.1.18` (`OIDBuildConfigURI`) ends in `@refs/heads/main` (not `@<40-hex-sha>`), and `.1.9` (`OIDBuildSignerURI`) includes the full `https://github.com/` URL prefix.

## Boundaries

- The GitHub Actions legacy `##[` command check models the runner's `IndexOf` parsing logic locally rather than executing inside a live GitHub Actions runner job.
- `con-ron --verified` rejected the `Nat.bitwise` test stream due to its existing `Nat.div`/`Nat.mod` environment check rather than confirming or refuting whether `con-ron` name-keys `Nat.land` acceleration.
- Container confinement findings were measured on rootless `podman 5.8.6` (`crun 1.31`, Linux `7.1.6`); Docker on hosted Ubuntu 24.04 runners with `cgroup v2` delegation was not directly exercised.

## Evidence

- **Lean `v4.35.0` transitive primitive probe:** `forged_constant: "Nat.bitwise"`, `forged_constant_in_design_prims: false`, `Environment.addDeclCore` accepted `theorem bad : False` with zero axioms, `auditor_spec_faithful.accepts: true`, `design_prims_absent_from_init_export: ["Nat.ofNat"]`, `21` pinned primitives with unpinned transitive helpers.
- **Transitive proc-macro probe (`cargo 1.102.0-nightly` `ae8f06eb4`):** `allowlist_ok: true`, `--extern` list contained only `reexp` (no `.so`), `libpm.so` loaded via `-L dependency=`, forged framed output sealed with 4 `F_SEAL_*` flags and `_exit(0)` accepted as untainted.
- **`-Zmir-preserve-ub` probe (`zerocopy@d633d6be`):** downstream monomorphized `.text` sizes `o2_r0_u0 = 723 B` vs `o2_r1_u1 = 723 B` (identical), `o0_r0_u0 = 97,177 B` (`sha256:dc657a69...`) vs `o0_r1_u1 = 97,411 B` (`sha256:dac4fe68...`).
- **Linux `oom_score_adj` & `podman` probes:** `gate_initial_oom_score_adj = 700`; `literal_writable_proc` returned `raise_1000=errno13`; `redumpable_writable_proc` raised to `1000` then rolled back to `700` (`LOWERED_TO_GATE_ORIG=yes`, `LOWERED_TO_0=no(errno13)`); `redumpable_ro_proc` blocked rollback (`errno30`). `podman` `setsid()`/`setpgid()` orphan survived `kill(-pgid)`.
- **Live Sigstore bundle fixture (`uv_0_13_14_attestations.json`, `sha256:1440c761...`):** `initiator: "user"` carried Rekor v1 SET with zero RFC 3161 timestamps; `.1.18` ended in `@refs/heads/main`; `.1.9` prefixed with `https://github.com/`.

## Revalidation

1. **Lean transitive primitive shadowing:** In Lean `v4.35.0`, construct a fresh environment containing standard `Nat`/`Bool`/`Eq`/`False`, a forged `Nat.bitwise := fun _ _ _ => Nat.zero`, and canonical `Nat.land := Nat.bitwise Bool.and`; verify `Environment.addDeclCore` accepts `theorem bad : False` via `Nat.land 12 10` (`8` vs `0`) with zero axioms.
2. **Transitive proc-macro:** Build `victim -> reexp (pub use pm::forge;) -> pm` on nightly Cargo, record primary-unit `rustc` argv, confirm `pm` is absent from `--extern`, and confirm `pm` executes during direct `rustc` replay with `-L dependency=`.
3. **OCI `setsid()` & `oom_score_adj`:** Inside rootless `podman`, fork a grandchild calling `setsid()`, send `kill(-pgid, SIGKILL)`, and verify the grandchild survives; on Linux `7.1.6`, raise `/proc/self/oom_score_adj` from `700` to `1000` unprivileged and verify writing `700` succeeds while writing `0` returns `EACCES`.

*Authored by an AI agent acting on joshlf's behalf.*
