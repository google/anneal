# Reproducible Minimal Multi-Arch OCI Rootfs Builders, Compression/Whiteout Semantics, and Exhaustively Model-Checked Multi-Tool `VerdictEnvelope` Exit-Code Algebra

## Summary

- **Comparison of four deterministic multi-arch (`linux/amd64` + `linux/arm64`) minimal OCI rootfs builders (`scratch` tar builder vs. `mmdebstrap` vs. `apko` vs. `nix`):**
  - **Pure `FROM scratch` deterministic tar-layer builder** offers the smallest TCB, zero shell/coreutils, zero GPL-3.0 userland, and indefinite upstream longevity (all inputs—static `musl` gate, optional `rustc`+20-rlib sysroot, `con-ron`, optional pinned `cc`—are content-addressed directly), verified live to produce **bit-for-bit identical** layer `diff_id`, compressed blob, config, per-arch manifests, and Image Index SHA-256 across distinct staging directories, skewed mtimes, and reversed file-creation order.
  - **`mmdebstrap` + `snapshot.debian.org`** provides durable multi-year `.deb` archive longevity (`SOURCE_DATE_EPOCH`, `Acquire::Check-Valid-Until "false"`) when a glibc/C-compiler (`cc`-crate) userland is needed, at the cost of a Debian/Perl/APT bootstrap TCB and non-empty base userland.
  - **Chainguard `apko` (`chainguard-dev/apko@33c390cf`)** delivers millisecond declarative multi-arch OCI builds with per-section APK lockfiles (`apko.lock.json`) and automatic SPDX SBOMs, **but faces a severe long-term reproducibility hazard on public Wolfi (`packages.wolfi.dev/os`):** Wolfi's rolling retention policy prunes superseded `.apk` packages after a bounded window (historically ~3–12 months), causing historical `apko.lock.json` rebuilds to fail with HTTP `404` unless paired with an internal caching proxy or mirror.
  - **`nix` (`NixOS/nixpkgs@2821416b` `dockerTools.buildLayeredImage` / `nlewo/nix2container@42d1df94`)** achieves end-to-end derivation-graph reproducibility (`created = "1970-01-01T00:00:01Z"`, `--sort=name --mtime="@$SOURCE_DATE_EPOCH"`) and skips writing tarballs to `/nix/store` under `nix2container`, at the cost of carrying the Nix toolchain/evaluator and cross-compilation infrastructure.
- **Live OCI compression determinism, whiteout, and multi-arch Image Index discoveries (`zstd 1.5.7`, `gzip 1.14`, `GNU tar 1.35`, `podman 5.8.6`):**
  - **`zstd 1.5.7` `--single-thread` vs. `-T1` divergence above 16 MiB:** On a `24 MiB` (`25,165,824 B`) payload exceeding `zstd -3`'s `16 MiB` `ZSTDMT` job threshold, **`zstd -3 --single-thread` (`6,469,167 B`, `sha256:15b69aab...`) differs from `zstd -3 -T1` (`6,492,794 B`, `sha256:914e9493...`)**, while `-T1`, `-T2`, `-T4`, and `-T0` are **bit-for-bit identical** to one another (`ZSTDMT` uses fixed chunking regardless of worker count). Builders must pin **either** `--single-thread` **or** `-T<N>` (`N >= 1`) plus the exact `zstd` version—never mix them. For `gzip 1.14`, `-n` (`mtime=0`) is mandatory (`gzip -6` without `-n` is non-deterministic across file mtimes).
  - **Live `.wh.*` whiteout execution (`podman 5.8.6` / `crun`):** Both explicit whiteouts (`/bin/.wh.remove_me.txt`) and opaque directory whiteouts (`/dir/.wh..wh..opq`) hide lower-layer entries while preserving same-layer files (`/dir/c.txt`) and hiding the `.wh.*` markers themselves (`rc = 0`). Even in `FROM scratch`, rootless `podman` injects `/etc/hostname`, `/etc/hosts`, and `/etc/mtab` at runtime.
  - **Multi-arch Image Index isolation:** Mutating only the `linux/arm64` layer changes the OCI Image Index digest and `arm64` manifest digest while leaving the `linux/amd64` manifest digest bit-for-bit identical.
- **Exhaustively model-checked total `VerdictEnvelope` exit-code algebra (`support/verdict_envelope_model_checker.py`):**
  - Over the complete `3,024`-state Cartesian product (`VerdictKind(7) × TaintState(3) × ZeroTargets(2) × UnloggedAssumptions(2) × InfraErrorClass(6) × ChildExitStatus(6)`), the two-axis bijective encoding `exit_code = base_code(effective_kind) + taint_offset(effective_taint) ∈ [0, 62]` (strictly `< 126`, disjoint from POSIX `126`/`127`/`128+sig` and immune to `mod 256` wraparound) is **exhaustively verified** to satisfy: totality (`3,024/3,024`), bijective conflict-freedom across all `21` canonical `(kind, taint)` states (resolving `tainted + rejected -> 51`, `tainted + cgroup_oom(137) -> 61`, `exited_0 + stream_malformed -> 60`, `unknown_cartridge -> 60`, `0-target unbounded_proof -> 50`), commutativity (`441/441` pairs), associativity (`9,261/9,261` triples), strict taint & bound monotonicity, and **exact zero fail-open transitions (`1` unique exit-`0` state out of `3,024`)**.
- **Four real non-Lean verification checkers confirm exit-code `0` is universally untrustworthy alone:**
  - **`Alive2` (`AliveToolkit/alive2@2ea3344b`, `tools/alive-tv.cpp:264`):** `return verifier.num_errors > 0;`—**exits `0` even when `num_unsound > 0` (incorrect/unsound transformation!), `num_failed > 0` (timeout/unsupported), or `num_correct == 0` (no matched functions)**! Furthermore, `--bidirectional` (`llvm_util/compare.cpp:149-174`) does not increment `num_unsound`/`num_failed` on reverse-direction failures, and `--skip-smt` / `--assume-cache-hit` / `--src-unroll` weaken or bound soundness.
  - **`Kani 0.67.0` (live execution + `model-checking/kani@d79d5fba`):** Exits **`0`** on a `0`-harness file (*"No proof harnesses ... were found to verify."*) AND exits **`0`** (`VERIFICATION:- SUCCESSFUL`) on a 5-iteration loop under `--default-unwind 4 --no-unwinding-checks` (whereas default unwinding checks exit `1` with `unwinding assertion loop 0`).
  - **`Carcara 1.1.0` (`ufmg-smite/carcara@7043482e`):** Exact strict flag is `-s` / `--strict-parsing` (not `--strict`); `-i`/`--ignore-unknown-rules` and `hole`/`lia_generic` rules exit **`0`** with stdout `holey`; `--allowed-rules` skips checking listed rules while exiting **`0`** with stdout **`valid`**.
  - **`cake_lpr v1.0.0` (`tanyongkiam/cake_lpr@033aad53`):** Exits **`0`** on rejected proofs (empty proof, tampered CNF, missing args), communicating acceptance solely via exact stdout `s VERIFIED UNSAT\n`.

## Applicability

These findings apply to hermetic multi-arch (`linux/amd64` + `linux/arm64`) verification container build pipelines and tool-agnostic outer verification gates orchestrating heterogeneous proof checkers, bounded model checkers, and translation validators.

Relationship to sibling corpus reports:
- **Extends without duplicating** [`oci-seccomp-setsid-pid1-reproducible-images-musl-and-runner-commands`](../oci-seccomp-setsid-pid1-reproducible-images-musl-and-runner-commands/REPORT.md) (which measures the 8-file glibc shared-library closure, Lean `v4.35.0` `Init` `.olean.server` closure, and Mode-A / Mode-A+B layer sizes) by comparing all four OCI rootfs builder ecosystems (`scratch`, `mmdebstrap`, `apko`, `nix`), testing `zstd --single-thread` vs. `-T1/-T4/-T0` above the `16 MiB` MT threshold, and validating OCI `.wh.*` / `.wh..wh..opq` whiteouts live in `podman`.
- **Extends without duplicating** [`downstream-lowering-elf-audit-and-multi-tool-certificate-contracts`](../downstream-lowering-elf-audit-and-multi-tool-certificate-contracts/REPORT.md) (which introduces the initial `VerdictEnvelope` schema and audits `cake_lpr`, `Carcara`, SV-COMP Witnesses 2.0, and Kani source) by formalizing and exhaustively model-checking the total exit-code and multi-tool conjunction algebra (`3,024` states), adding primary-source `Alive2` (`alive-tv`) auditing, verifying exact `Carcara` CLI flags (`--strict-parsing`), and executing live `kani 0.67.0` probes.

Execution vs. documentation boundary:
- **Executed locally (`2026-12-11`, Linux `7.1.6` `x86_64`):** `GNU tar 1.35`, `zstd 1.5.7`, `gzip 1.14`, `podman 5.8.6` (`crun`), `rustc 1.102.0-nightly`, `kani 0.67.0`, Python `3.13.18` (exhaustive model checker & OCI builder probe), and `nix 2.33.3` evaluator check.
- **Primary-source inspected (not locally executed):** `chainguard-dev/apko@33c390cf`, `wolfi-dev/os@d796d455`, `mmdebstrap` + `snapshot.debian.org` documentation, `NixOS/nixpkgs@2821416b` (`dockerTools.buildLayeredImage`), `nlewo/nix2container@42d1df94`, `ufmg-smite/carcara@7043482e`, `tanyongkiam/cake_lpr@033aad53`, and `AliveToolkit/alive2@2ea3344b`.

## Findings

### 1. Hermetic Reproducible Multi-Arch OCI Rootfs Builders (`scratch` vs. `mmdebstrap` vs. `apko` vs. `nix`)

Basis: execution (`support/oci_repro_whiteout_probe.py`) + normative (`opencontainers/image-spec@4feed4a6`: `layer.md`, `image-index.md`, `manifest.md`) + source (`chainguard-dev/apko@33c390cf`, `NixOS/nixpkgs@2821416b`, `nlewo/nix2container@42d1df94`, `wolfi-dev/os@d796d455`) + documentation (`mmdebstrap` / `snapshot.debian.org`, Wolfi retention policy)

#### 1.1 Four-Way Architectural Comparison for Multi-Arch Verifier Images

Target workload: `linux/amd64` + `linux/arm64` OCI image containing a static-PIE `musl` outer verifier gate, optional glibc `rustc` + `20`-rlib sysroot, `con-ron`, and optional pinned `/usr/bin/cc` for crates with `cc`-crate build scripts.

| Dimension | (a) Pure `FROM scratch` Deterministic Tar-Layer Builder | (b) `mmdebstrap` + `snapshot.debian.org` | (c) Chainguard `apko` (`chainguard-dev/apko@33c390cf`) | (d) `nix` (`dockerTools.buildLayeredImage` / `nix2container`) |
|---|---|---|---|---|
| **Basis in this report** | **Executed locally** (`tar 1.35`, `zstd 1.5.7`, `gzip 1.14`, `podman 5.8.6`) | Primary documentation (`mmdebstrap` + `snapshot.debian.org`) | Primary source (`apko@33c390cf`, `wolfi-dev/os@d796d455`) + docs | Primary source (`nixpkgs@2821416b`, `nix2container@42d1df94`) + local `nix 2.33.3` check |
| **Determinism mechanism** | Canonical `ustar` (`--sort=name --mtime=@0 --owner=0 --group=0 --numeric-owner`), pinned codec (`zstd --single-thread` or `-T1`, `gzip -n`), sorted canonical OCI JSON, `created: 1970-01-01T00:00:00Z`. | `SOURCE_DATE_EPOCH` forces file mtimes, tar sorting, and metadata clamping (`--format=tar --variant=minbase --aptopt='Acquire::Check-Valid-Until "false"'`). | Fully declarative YAML (zero `RUN` steps); `apko lock` pins package URL + per-section (`signature`, `control`, `data`) ranges & SHA checksums (`pkg/lock/lock.go:38-54`); synthetic `ldconfig`/permissions without root (`docs/build-process.md:54-58`). | Content-addressed Nix store (`SOURCE_DATE_EPOCH`, `created ? "1970-01-01T00:00:01Z"` in `docker/default.nix:636`, `--sort=name --mtime="@$SOURCE_DATE_EPOCH"`). `nix2container` streams layers directly from `/nix/store` without intermediate tarballs. |
| **Rootfs minimalism & GPL surface** | **Minimal:** 0 shell, 0 coreutils, 0 package DB; only static gate (+ optional exact 8 glibc libs / `rustc` / `con-ron` / pinned `cc`). Zero GPL-3.0 userland. | Minimal Debian (`minbase` still includes `dpkg`, `bash`/`dash`, `coreutils`, `apt` unless stripped via custom hooks). Carries Debian GPL-3.0 base packages. | **Distroless-grade:** installs only named `.apk`s (no shell unless `busybox` added); generates SPDX SBOMs automatically (`pkg/sbom/generator/spdx/`). | **Distroless-grade:** copies exact closure of derivations (0 shell/coreutils unless listed); fine-grained multi-layer deduplication via `maxLayers` popularity heuristic. |
| **Upstream archive longevity (multi-year rebuilds)** | **Indefinite** when inputs (Rust/Lean/musl/LLVM tarballs or `.deb`/`.apk` blobs) are mirrored/content-addressed directly. | **High (`snapshot.debian.org`):** Debian snapshots retain historical `.deb` archives by `YYYYMMDDThhmmssZ` timestamp for years (subject to `snapshot.debian.org` availability/rate limits). | **LOW on public Wolfi without a private mirror:** Wolfi is a rolling undistro whose public repo (`packages.wolfi.dev/os`) prunes non-latest `.apk` versions after a bounded retention window (~3–12 months), causing historical `apko.lock.json` builds to **404** unless backed by an immutable caching proxy/mirror. | **High** when flake lockfile (`flake.lock`) + Nix binary cache / source mirrors are retained; rebuilding from source works as long as fixed-output source tarballs are mirrored. |
| **Adding optional `/usr/bin/cc` (`cc`-crate builds)** | Requires extracting/pinning a self-contained C toolchain (e.g., `zig cc` or pinned `gcc`/`binutils`/glibc headers) into a dedicated optional layer. | **Native (`--include=gcc,libc6-dev`)** with pinned `snapshot.debian.org` digests. | **Native** (add `build-base` / `gcc` / `glibc-dev` `.apk`s in `apko.yaml`), subject to APK mirror retention. | **Native** (add `pkgs.gcc` / `pkgs.stdenv.cc` to image closure, cleanly isolated into a separate `nix2container` layer). |
| **Builder TCB & CI portability** | **Tiny (~150 LOC Python/Rust)**; runs unprivileged on any Linux/macOS CI runner with zero daemon or root. | Requires `mmdebstrap` (Perl) + `apt` + `dpkg` + unprivileged userns (or fakechroot); Linux-only. | Single static Go binary (`apko`); runs unprivileged on Linux/macOS with zero root or daemon. | Requires Nix installation/daemon (or sandboxed builder) and cross-arch Nix build hosts/binfmt for `aarch64-linux`. |

#### 1.2 Live Local Reproducibility, Compression Determinism, Whiteout, and Image Index Measurements

Executed via `support/oci_repro_whiteout_probe.py` on Linux `7.1.6` (`x86_64`, `rustc 1.102.0-nightly`, `GNU tar 1.35`, `zstd 1.5.7`, `gzip 1.14`, `podman 5.8.6` / `crun`):

| Probe Experiment | Inputs & Conditions | Exact Measured Result |
|---|---|---|
| **Normalized vs. unnormalized GNU `tar 1.35`** | Two distinct staging directories (`stage_a` vs. `stage_b`), skewed mtimes (`1700000111` vs. `1799999999`), reversed file-creation order, containing a `5,569,408 B` static-PIE Rust ELF (`sha256:f5fa2dc8...`) + config files | Normalized (`--sort=name --mtime=@0 --owner=0 --group=0 --numeric-owner --format=ustar`): **`identical = true`** (`sha256:60412bfa...`). Default unnormalized `tar`: **`identical = false`**. |
| **`zstd 1.5.7` `--single-thread` vs. `-T1/-T2/-T4/-T0` (above 16 MiB MT threshold)** | `25,165,824 B` (`24 MiB`) deterministic payload (`> 16 MiB` `zstd -3` `ZSTDMT` job size) | **`--single-thread`:** `6,469,167 B` (`sha256:15b69aab...`, repeatable `true`). **`-T1`, `-T2`, `-T4`, `-T0`:** ALL produce **`6,492,794 B`** (`sha256:914e9493...`, **`-T1 == -T2 == -T4 == -T0` is `true`**, **`--single-thread == -T1` is `false`**, `+23,627 B` / `+0.37%` delta!). |
| **`gzip 1.14` `-n` vs. default** | Identical normalized tar written to two files with distinct mtimes | `gzip -6 -n`: **`identical = true`** (`1,586,057 B`). Default `gzip -6` (embeds file mtime/name in RFC 1952 header): **`identical = false`**. |
| **Multi-arch (`amd64` + `arm64`) OCI Layout reproducibility** | Built twice into separate layout directories; static ELF `amd64` layer (`1,464,815 B` `zstd -3 -T1` vs. `1,583,532 B` `gzip -6`, **`-7.5%` smaller with `zstd`**) | `zstd` Index (`sha256:da9f2c63...`) and `gzip` Index (`sha256:c564cea2...`) both **`run1 == run2: true`**. |
| **Multi-arch Image Index vs. per-platform manifest digest isolation** | Mutate only the `arm64` binary payload (`V1 -> V2`), keep `amd64` untouched | **`arm64_mutation_changes_index = true`**, **`arm64_mutation_preserves_amd64_manifest = true`** (`sha256:5bcf18ac...` unchanged). Confirms that pinning only a per-arch manifest digest does NOT authenticate sibling architectures in the Index, whereas pinning the Image Index digest transitively pins every listed platform manifest. |
| **OCI `.wh.*` explicit & `.wh..wh..opq` opaque whiteouts (`podman 5.8.6` / `crun`)** | Layer 0: `/bin/{probe,keep.txt,remove_me.txt}`, `/dir/{a.txt,b.txt}`, `/etc/base.txt`. Layer 1: `/bin/.wh.remove_me.txt`, `/dir/.wh..wh..opq`, `/dir/c.txt`. Executed via `podman run --rm --network=none oci:<layout>` | **`rc = 0`**: `/bin = ["keep.txt", "probe"]` (`remove_me.txt` and `.wh.remove_me.txt` both absent), `/dir = ["c.txt"]` (`a.txt`, `b.txt`, and `.wh..wh..opq` absent, same-layer `c.txt` preserved per `image-spec/layer.md:251-252,336-345`). Runtime side effect observed: `/etc` contains `["base.txt", "hostname", "hosts", "mtab"]` injected by `podman`/`crun`. |

---

### 2. Exhaustively Model-Checked Total Multi-Tool `VerdictEnvelope` Exit-Code Algebra

Basis: derived + execution (`support/verdict_envelope_model_checker.py`)

#### 2.1 Finite State Space and Total Normalization Function

Every outer-gate execution produces a raw 6-tuple over the finite Cartesian product (`7 × 3 × 2 × 2 × 6 × 6 = 3,024` states):
- **`raw_verdict_kind` (`7`):** `unbounded_proof (0) < bounded_check (1) < holey_or_partial (2) < inconclusive (3) < refuted (4) < rejected (5) < infra_error (6)` (explicitly separating harness/sandbox/stream/cartridge `infra_error` from checker-reported `inconclusive`).
- **`taint_state` (`3`):** `clean (0) < tainted (1) < taint_unknown (2)`.
- **`verified_target_count_is_zero` (`2`):** `False | True`.
- **`unlogged_assumptions_nonempty` (`2`):** `False | True`.
- **`infra_error_class` (`6`):** `none | cgroup_oom | stream_malformed_or_truncated | unknown_cartridge | sandbox_or_env_failure | timeout_kill`.
- **`child_exit_status` (`6`):** `exited_0 | exited_nonzero (1..125) | exited_256_wrapped | signaled_sigkill_9 (137) | signaled_other (128+sig, Rust code()==None) | spawn_failed`.

**Total Normalization Rules (`normalize(inp) -> (effective_kind, effective_taint, effective_bound, exit_code, reasons)`):**
1. **Infra / signal / stream dominance:** If `infra_error_class != none` OR `child_exit_status ∈ {signaled_sigkill_9, signaled_other, spawn_failed}` -> `effective_kind = max(effective_kind, infra_error)` (`6`). Covers `cgroup OOM (137)`, lone-surrogate / truncated UTF-8 stdout even when `child_exit_status == exited_0`, `unknown_cartridge`, `timeout_kill`, and all POSIX signal deaths (`code() == None`).
2. **Wraparound & non-zero exit guard:** If `child_exit_status == exited_256_wrapped` (child invoked `exit(256)` wrapping to `0` without valid positive certificate token) -> `effective_kind = max(effective_kind, rejected)`. If `child_exit_status == exited_nonzero` and `effective_kind ∈ {unbounded_proof, bounded_check}` -> `effective_kind = max(effective_kind, rejected)`.
3. **Unlogged assumptions / banned flags:** If `unlogged_assumptions_nonempty == True` -> `effective_kind = max(effective_kind, rejected)`.
4. **Anti-vacuity guard:** If `verified_target_count_is_zero == True` and `effective_kind ∈ {unbounded_proof, bounded_check, holey_or_partial}` -> `effective_kind = max(effective_kind, rejected)`.
5. **Orthogonal taint preservation:** `effective_taint = inp.taint_state` (never erased or masked by `rejected` or `infra_error`).
6. **Bound homomorphism:** `effective_bound = unbounded (0)` iff `effective_kind == unbounded_proof`, `bounded_horizon (1)` iff `effective_kind == bounded_check`, `not_verified (2)` otherwise.

#### 2.2 Bijective Conflict-Free Exit-Code Table & Join-Semilattice Multi-Tool Conjunction

To eliminate **all** conflicts between verdict severity and taint state while staying strictly below POSIX reserved codes (`126`, `127`, `128+sig`) and immune to `mod 256` wraparound, the gate encodes:

```text
gate_exit_code = base_code(effective_kind) + taint_offset(effective_taint)   ∈ [0, 62]
```

| `effective_kind` | `base_code` | `clean (+0)` | `tainted (+1)` | `taint_unknown (+2)` | `effective_bound` | Semantic Interpretation |
|---|---:|---:|---:|---:|---|---|
| `unbounded_proof` | `0` | **`0`** *(unique pass)* | `1` | `2` | `unbounded` | Exit `0` **iff** clean, complete, `>= 1` target, `0` unlogged assumptions, `0` infra errors, `child == exited_0`. |
| `bounded_check` | `10` | `10` | `11` | `12` | `bounded_horizon` | Horizon-bounded check succeeded (never exits `0`, preventing silent promotion by naive CI scripts). |
| `holey_or_partial` | `20` | `20` | `21` | `22` | `not_verified` | Proof contains holes/waivers (`Carcara` `holey`, Lean `sorryAx`). |
| `inconclusive` | `30` | `30` | `31` | `32` | `not_verified` | Checker-reported solver unknown / undetermined / timeout. |
| `refuted` | `40` | `40` | `41` | `42` | `not_verified` | Verified counterexample / unsound transformation (`Kani` failure, `Alive2` `UNSOUND`). |
| `rejected` | `50` | `50` | **`51`** | `52` | `not_verified` | Invalid proof, `0` targets, banned flag, policy violation (`tainted + rejected -> 51`). |
| `infra_error` | `60` | `60` | **`61`** | `62` | `not_verified` | Harness/OOM/signal/malformed-stream/unknown-cartridge (`tainted + cgroup OOM 137 -> 61`). |

**Multi-tool conjunction (`⊕`):** For two normalized tool verdicts `V1 = (k1, t1, b1)` and `V2 = (k2, t2, b2)`, define `V1 ⊕ V2 = (max(k1, k2), max(t1, t2), max(b1, b2))` with `reasons = reasons1 ∪ reasons2`.

**Exhaustive model-checker results (`support/verdict_envelope_model_checker.py`, executed `2026-12-11`):**
- **Total Cartesian states checked:** **`3,024 / 3,024`** (`100%` total; `0` unhandled states).
- **Exit-`0` states:** **`1 / 3,024`** (exclusively `(unbounded_proof, clean, zero_targets=False, unlogged_assumptions=False, infra_error=none, child_exit=exited_0)`); **`0` fail-open transitions**.
- **Bijective exit codes:** **`21 / 21`** canonical `(kind, taint)` states map 1-to-1 to `{0, 1, 2, 10, 11, 12, 20, 21, 22, 30, 31, 32, 40, 41, 42, 50, 51, 52, 60, 61, 62}` (`0` collisions; all `<= 62 < 126`).
- **Join-semilattice laws:** Commutativity verified on **`441 / 441`** pairs; associativity verified on **`9,261 / 9,261`** triples; idempotence, unique identity `(unbounded_proof, clean)`, strict taint monotonicity, strict bound monotonicity, and `bound(max(k1, k2)) == max(bound(k1), bound(k2))` homomorphism all verified exhaustively.
- **Key contradictory states resolved unambiguously:**
  - `tainted + rejected` -> `exit 51` (`effective_kind=rejected`, `effective_taint=tainted`)
  - `tainted + cgroup OOM (137)` -> `exit 61` (`effective_kind=infra_error`, `effective_taint=tainted`, `reasons=["child:signaled_sigkill_9", "infra:cgroup_oom", "taint:tainted"]`) — tells CI auto-retriers that an infra OOM occurred **on a tainted run**!
  - `exited_0 + lone-surrogate/truncated stdout` -> `exit 60` (`infra_error`)
  - `unknown_cartridge` -> `exit 60` (`infra_error`)
  - `non-Lean unbounded_proof + 0 verified targets` -> `exit 50` (`rejected`)
  - `POSIX SIGSEGV (139) / code() == None` -> `exit 60` (`infra_error`)
  - `Lean unbounded_proof (0) ⊕ Kani bounded_check (10)` -> `exit 10` (`bounded_check`, never promoted to `0`).

---

### 3. Primary-Source CLI & Certificate Grounding Across Four Real Non-Lean Tool Classes

Basis: source (`ufmg-smite/carcara@7043482e`, `tanyongkiam/cake_lpr@033aad53`, `model-checking/kani@d79d5fba`, `AliveToolkit/alive2@2ea3344b`) + live execution (`support/kani_live_probe.py` on `kani 0.67.0`)

| Tool Class & Subject | Exact CLI / Output Contract | Exit-`0` Fail-Open Traps & Soundness-Bypass Flags | Mandatory Cartridge Adapter Mapping into `VerdictEnvelope` |
|---|---|---|---|
| **1. SMT proof checker:** `Carcara 1.1.0` (Alethe) (`ufmg-smite/carcara@7043482e` `src/bin/cli/{main.rs:52-66,app.rs:144-226}`) | `carcara check -s --check-granularity elaborated <proof> <problem>`. Exact strict flag is **`-s` / `--strict-parsing`** (`app.rs:150-151`). Stdout: `valid` (`exit 0`), `holey` (`exit 0`), or `invalid` (`exit 1`). | (1) `hole` / `lia_generic` rules and **`-i`/`--ignore-unknown-rules`** print `holey` with **`exit 0`**. (2) **`--allowed-rules <r>...`** skips checking listed rules **without setting `is_holey`** (prints `valid`, `exit 0`!). (3) Omitting `<problem>` infers path from `<proof>`. (4) `--allow-int-real-subtyping`, `-x`, `--sat-ref-checker`, `--check-hole-rewrites` delegate outside core checker. | Require explicit SHA-256-pinned `<problem>` file; forbid `--allowed-rules` and `-x` (`unlogged_assumptions_nonempty = True` -> `rejected` `50`). Map `rc==0 ∧ stdout=="valid\n"` -> `unbounded_proof` (`0`); `rc==0 ∧ stdout=="holey\n"` -> `holey_or_partial` (`20`); `rc!=0 ∨ stdout=="invalid\n"` -> `rejected` (`50`). |
| **2. SAT proof checker:** `cake_lpr v1.0.0` (LRAT/LPR) (`tanyongkiam/cake_lpr@033aad53`) | `./cake_lpr <formula.cnf> <proof.lpr>`. Valid proof prints exact stdout **`s VERIFIED UNSAT\n`** with empty stderr and `rc = 0`. | **Exits `rc = 0` on EVERY rejected proof** (empty proof, tampered CNF, missing args), printing diagnostic `c ...` to stderr with empty stdout. Only CakeML runtime/FFI fatal errors exit `3`. | Pin SHA-256 of `<formula.cnf>` (`argv[1]`). Require `rc==0 ∧ stdout=="s VERIFIED UNSAT\n" ∧ stderr==""` AND `verified_target_count == 1` -> `unbounded_proof` (`0`). Any `rc==0` lacking exact token -> `rejected` (`50`). `rc==3` -> `inconclusive` (`30`) or `infra_error` (`60`). |
| **3. Bounded model checker:** `Kani 0.67.0` / CBMC (live execution `support/kani_live_probe.py` + `model-checking/kani@d79d5fba`) | `kani [--default-unwind <N>] <input>`. Summary prints `Complete - <S> successfully verified harnesses, <F> failures, <T> total.` and `VERIFICATION:- SUCCESSFUL \| FAILED`. | **Observed live (`kani 0.67.0`):** (1) `0`-harness file prints `"No proof harnesses (functions with #[kani::proof]) were found to verify."` and **exits `rc = 0`**! (2) 5-iteration loop with `--default-unwind 4 --no-unwinding-checks` prints **`VERIFICATION:- SUCCESSFUL`** (`1 succeeded, 0 failures`) and **exits `rc = 0`** (silent loop truncation!), whereas default unwinding checks fail (`rc = 1`, `unwinding assertion loop 0`). | Parse exact harness counts (`verified_target_count = S`). If `T == 0` -> `verified_target_count_is_zero = True` -> `rejected` (`50`). If `--no-unwinding-checks` (or `--no-default-checks` or bounded input sizes) -> map `SUCCESSFUL` strictly to **`bounded_check`** (`exit 10`) with explicit `horizon: {unwind_bound: N, unwinding_assertions: false}`. Map `FAILED` (+ `--concrete-playback` replayable test) -> **`refuted`** (`40`). |
| **4. Translation validator:** `Alive2` (`alive-tv`) (`AliveToolkit/alive2@2ea3344b` `tools/alive-tv.cpp:250-265`, `llvm_util/{compare.cpp:100-175,cmd_args_list.h:22-192}`) | `alive-tv <src.ll> <tgt.ll>`. Per-function verdicts: `Transformation seems to be correct!`, `Transformation doesn't verify!`, or `ERROR:` / failure reason. Prints 4-line `Summary:` (`num_correct`, `num_unsound`, `num_failed`, `num_errors`). | **`alive-tv.cpp:264` returns `verifier.num_errors > 0` — EXITS `0` when `num_unsound > 0` (miscompilation!), `num_failed > 0` (timeout/unsupported), OR `num_correct == 0` (no matching function names)!** Under `--bidirectional`, `compare.cpp:149-174` does **not** increment `num_unsound`/`num_failed` on reverse-direction failures! Soundness/bounding flags: `--skip-smt`, `--assume-cache-hit`, `--src-unroll`/`--tgt-unroll` (finite loop bound!), `--disable-undef-input`, `--disable-poison-input`, `--max-offset-in-bits`, `--single-vscale`, and default `--fail-src-ub=false` (vacuous UB pass). | Ban `--skip-smt`, `--assume-cache-hit`, `--disable-{undef,poison}-input` (`unlogged_assumptions_nonempty = True` -> `rejected` `50`). Require exact function-name match set (`verified_target_count = num_correct`, fail if `0` or `< expected_fn_count`). Map `num_unsound > 0` (or reverse failure string under `--bidirectional`) -> **`refuted`** (`40`); `num_failed > 0` -> **`inconclusive`** (`30`); `num_errors > 0` -> **`infra_error`** (`60`); `num_correct == expected > 0 ∧ num_unsound == num_failed == num_errors == 0` -> **`bounded_check`** (`10`) if `--src-unroll`/`--tgt-unroll > 0` or scalable vectors with `--single-vscale`, else **`unbounded_proof`** (`0`) with `fail-src-ub=true` logged. |

## Boundaries

- **Local execution of `apko`, `mmdebstrap`, `Carcara`, `cake_lpr`, and `alive-tv` (`not examined` dynamically in this package):** These five binaries were not installed in the observation environment (`nix 2.33.3` evaluator was present and verified functional via `nix eval`, but full `dockerTools.buildLayeredImage` / `nix2container` image builds were not run). Their exact CLI flags, exit codes, lockfile structures, and reproducibility constraints are grounded in pinned upstream source (`chainguard-dev/apko@33c390cf`, `NixOS/nixpkgs@2821416b`, `nlewo/nix2container@42d1df94`, `ufmg-smite/carcara@7043482e`, `AliveToolkit/alive2@2ea3344b`) and the sibling report's live `cake_lpr v1.0.0` execution; `tar 1.35`, `zstd 1.5.7`, `gzip 1.14`, `podman 5.8.6`, `rustc 1.102.0-nightly`, and `kani 0.67.0` were executed live.
- **Cross-version `zstd` compressed-stream stability (`known not to apply` across encoder upgrades):** While `zstd 1.5.7` is strictly bit-identical across worker counts `-T1`/`-T2`/`-T4`/`-T0` (and separately bit-identical under `--single-thread`), the compressed layer SHA-256 can still change across different `zstd` library/CLI versions or implementations (e.g., C `libzstd` vs. Go `klauspost/compress/zstd`). Only the uncompressed OCI `diff_id` is compressor-version-independent; bit-for-bit compressed layer reproducibility requires pinning the exact compressor binary version and threading mode.
- **Alive2 `--fail-src-ub` & loop-free scope (`not examined` dynamically):** Confirming whether a specific LLVM IR module contains loops or scalable vectors (requiring `--src-unroll`/`--single-vscale` classification as `bounded_check` vs. `unbounded_proof`) depends on static IR inspection in the Alive2 domain cartridge and was not executed on a live LLVM IR corpus here.

## Evidence

All live probes, exhaustive model-checking runs, and primary-source audits were performed on `2026-12-11` on Linux `7.1.6` (`x86_64`, Python `3.13.18`, `GNU tar 1.35`, `zstd 1.5.7`, `gzip 1.14`, `podman 5.8.6`, `rustc 1.102.0-nightly`, `kani 0.67.0`, `nix 2.33.3`):

- **Preserved runnable artifacts in `support/`:**
  - [`support/oci_repro_whiteout_probe.py`](support/oci_repro_whiteout_probe.py): Builds multi-arch (`amd64`/`arm64`) `FROM scratch` OCI layouts across distinct directories/mtimes, proves `zstd -3 --single-thread` (`6,469,167 B`, `sha256:15b69aab...`) != `zstd -3 -T1` (`6,492,794 B`, `sha256:914e9493...`) == `-T2/-T4/-T0` on `24 MiB`, proves `gzip -6 -n` determinism vs. default `gzip -6` non-determinism, proves multi-arch Image Index vs. `amd64` manifest digest isolation, and runs live `.wh.*` + `.wh..wh..opq` whiteout layers inside rootless `podman 5.8.6` (`rc = 0`).
  - [`support/verdict_envelope_model_checker.py`](support/verdict_envelope_model_checker.py): Exhaustively verifies all `3,024` states in the Cartesian product (`exit_0_state_count = 1`, `fail_open_transitions = 0`, `exit_code_table_bijective = true`), `441` commutative pairs, `9,261` associative triples, strict taint & bound monotonicity, and `12` concrete tricky/real-checker cases.
  - [`support/kani_live_probe.py`](support/kani_live_probe.py): Live `kani 0.67.0` probe verifying `zero_harness -> rc=0`, `loop5_unwind4_default_checks -> rc=1`, `loop5_unwind4_no_unwinding_checks -> rc=0` (`VERIFICATION:- SUCCESSFUL`), `loop3_unwind5_default_checks -> rc=0`, and `failing_assertion -> rc=1`.
- **Pinned primary sources:**
  - `opencontainers/image-spec@4feed4a6674e59d301b9294f187ac46acb2de99f`: `layer.md`, `image-index.md`, `manifest.md`.
  - `chainguard-dev/apko@33c390cf04987c19356704d4ad77f07389f6d43b`: `README.md`, `docs/build-process.md`, `pkg/lock/lock.go`.
  - `wolfi-dev/os@d796d4557108edf0a55477bb6b4485ca6d24dd07`: `README.md`.
  - `NixOS/nixpkgs@2821416bd7c9fdb2a38b0023c1a7e483dbbaced2`: `pkgs/build-support/docker/default.nix`.
  - `nlewo/nix2container@42d1df94f001a9416ef08be7b305144074aca9d2`: `README.md`.
  - `ufmg-smite/carcara@7043482ea0335e4146a13449e264299fbb904e8b`: `src/bin/cli/{main.rs,app.rs}`.
  - `tanyongkiam/cake_lpr@033aad53d1733bd4b8ca41cf6f1b5fb5d84f8de2`: `cake_lpr/v1.0.0`.
  - `model-checking/kani@d79d5fba1ddb5f6eabb5831a670755aeb873e2a3` and local `kani 0.67.0`.
  - `AliveToolkit/alive2@2ea3344b5eab7370898189810814732bd6990e9b`: `tools/alive-tv.cpp`, `llvm_util/compare.cpp`, `llvm_util/cmd_args_list.h`.

## Revalidation

1. **Re-run all three preserved probes:**
   ```bash
   python3 support/oci_repro_whiteout_probe.py
   python3 support/verdict_envelope_model_checker.py
   python3 support/kani_live_probe.py
   ```
   Verify `zstd_index_run1_eq_run2 == true`, `podman_whiteout_execution.rc == 0`, `cartesian_states_checked == 3024` with `fail_open_transitions == 0`, and Kani's `0`-harness and `--no-unwinding-checks` exit-`0` behaviors.
2. **Re-check `zstd` determinism after toolchain upgrades:** Re-run `support/oci_repro_whiteout_probe.py` whenever upgrading `zstd` to verify whether `--single-thread` vs. `-T1/-T4` chunking or compressed SHA-256 digests changed.
3. **Re-check upstream checker exit codes before upgrading cartridges:** Diff `AliveToolkit/alive2` `tools/alive-tv.cpp:250-265` and `llvm_util/compare.cpp:149-175`, `ufmg-smite/carcara` `src/bin/cli/{main.rs,app.rs}`, and `model-checking/kani` harness exit handling if upgrading any checker version.
