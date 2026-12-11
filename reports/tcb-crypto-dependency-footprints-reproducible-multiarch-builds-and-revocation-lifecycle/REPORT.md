# TCB Crypto Dependency Footprints, Reproducible Multi-Arch Builds, and Release Revocation Lifecycles

## Summary

- **Empirical `x86_64-unknown-linux-gnu` crypto/archive TCB footprint spans more than three orders of magnitude — and default Cargo features introduce hidden proc-macro and syscall explosions:**
  - `sigstore 0.13` (`default-features = false, features = ["verify", "rustls-tls"]`) pulls **348 crates**, **40 `build.rs`**, **29 proc-macros**, **7 `*-sys`/links crates** (simultaneously pulling `aws-lc-sys`, `aws-lc-fips-sys`, `ring`, `clang-sys`, and `bindgen`), **1,798 C/H files**, **2,158 asm/Perl files**, **3.70M `.rs` LOC**, and **35,430 `unsafe` tokens**.
  - Pure-Rust RustCrypto + archive verification (`p384`, `p256`, `ecdsa`, `x509-cert`, `der`, `sha2`, `miniz_oxide`, `ruzstd`, `tar`) drops from **55 crates / 900,482 LOC / 9,907 `unsafe` / 3 proc-macros** (default features, where `tar`'s default `xattr` feature pulls `rustix` + `linux-raw-sys` totaling 700,402 LOC alone) to **43 crates / 327,745 LOC / 1 proc-macro (`der_derive`)** when stripping defaults — because `x509-cert 0.2.5` unconditionally pulls `der_derive` (`syn`, `quote`, `proc-macro2`) even with `default-features = false` (and adding `x509-cert/std` pulls `tls_codec_derive` and `zeroize_derive`). Replacing `x509-cert` with direct `der 0.7.10` parsing (`default-features = false, features = ["oid"]`: 2 crates, 0 `build.rs`, 0 proc-macros, 0 `unsafe`) achieves **33 crates, 3 `build.rs`, 0 proc-macros, 0 `*-sys`, 0 C/asm, 255,375 LOC, 1,041 `unsafe`**.
  - Minimal Ed25519 via `ed25519-compact 2.6.1` (`default-features = false`) requires **1 crate, 0 `build.rs`, 0 proc-macros, 6,479 LOC, 1 `unsafe` token** (vs. `ed25519-dalek 2.2.0` no-default-features: **21 crates, 4 `build.rs`, 1 proc-macro `curve25519-dalek-derive`, 130,168 LOC**). Factoring offline provenance auditing (`cosign`, `gh attestation verify`, or a standalone auditor binary) completely out of the runtime verifier TCB reduces the runtime TCB crypto surface to **0-dep ~120-LOC FIPS 180-4 SHA-256** (or `sha2 0.10.9` no-default-features: 9 crates, 28,775 LOC).
- **Multi-arch (`x86_64` + `aarch64`) toolchain availability is complete for Rust and Lean 4, and historical Rust nightlies retain both `.sha256` and PGP `.asc` signatures:** Live release manifests confirm `rustc`, `rustc-dev`, `rust-std`, `llvm-tools-preview`, and `cargo` are all available on `x86_64-unknown-linux-gnu`, `aarch64-unknown-linux-gnu`, `x86_64-unknown-linux-musl`, `aarch64-unknown-linux-musl`, and `aarch64-apple-darwin` (both `1.100.0` and `nightly-2026-11-25`); `static.rust-lang.org` retains historical nightlies back to at least `2020-01-01` and continues publishing RSA-4096 PGP signatures (`channel-rust-nightly.toml.asc`, key ID `85AB96E6FA1BE5FE`). `leanprover/lean4` (`v4.35.0` and `v4.36.0`) ships `linux_aarch64.tar.zst` (~595–609 MiB) with bundled `leanexport` (`src/LeanExport.lean`), and GitHub provides standard public `ubuntu-24.04-arm` runners.
- **Real cross-directory bit-for-bit reproducible builds expose a critical Cargo `-C metadata` + LTO trap:**
  - Across completely different host directories, `TZ`, `USER`, `SOURCE_DATE_EPOCH`, and `-j 1` vs `-j 8`, **`cargo package` `.crate` tarballs are 100% bit-for-bit identical** on both `rustc 1.100.0` and `1.102.0-nightly` (`nightly-2026-11-25`) without extra flags, and standalone single-crate binaries match bit-for-bit under `--remap-path-prefix`, `-C debuginfo=0`, `-C strip=symbols`, `-C link-arg=-Wl,--build-id=none`, `-C codegen-units=1`, `CARGO_INCREMENTAL=0`, and normalized `tar --sort=name --mtime=@0 --owner=0 --group=0 --numeric-owner | gzip -n`.
  - **Key trap for multi-crate workspaces with `path` dependencies:** Cargo hashes absolute path-dependency directories (and `RUSTFLAGS`) into `-C metadata=<hash>`. Even with `--remap-path-prefix=<dir>=/src --remap-path-scope=all` (note: `--remap-path-scope` is now a stable flag; `-Zremap-path-scope` errors on `1.102.0-nightly`), differing `-C metadata` hashes change mangled symbol names (`17h<hash>E`), which **(a) ALWAYS break unstripped (`-C strip=none`) binaries** and **(b) break `rustc 1.100.0` binaries under `lto = "thin"` or `lto = "fat"`** (16-byte `.text` layout shift with zero string leaks), while `lto = false` matches bit-for-bit. Reproducible LTO builds of multi-crate workspaces therefore require building inside a canonical mount path (e.g., `/src` in a container) so `-C metadata` is identical across hosts.
- **Emergency revocation & break-glass lifecycles:** Empirical local-registry probes on Cargo `1.100.0` confirm `cargo yank` **never** breaks existing `Cargo.lock` builds (`rc=0`), **blocks** fresh resolution without a lockfile (`rc=101`), and **blocks** `cargo install --version =X.Y.Z` both with and without `--locked` (`rc=101`). Modern Cargo `1.100.0` also bundles `Cargo.lock` in `cargo package --list` for **both** `[[bin]]` and `[lib]`-only crates. GitHub Immutable Releases permanently prevent asset deletion/overwrite and tag reuse (even after release/repo deletion), GHCR retains deleted tags by immutable `@sha256:` digest (and blocks deleting public packages with >5,000 downloads), TUF timestamp/snapshot expiry defends against freeze attacks where static `revoked-releases.toml` on `main` or RustSec advisories do not, and `prevent_self_review: true` / gatekeeper deadlocks require pre-documented break-glass quorum paths.

## Applicability

- **Measured toolchains & host:** `rustc 1.100.0 (0ef1bc386 2026-11-09)` and `rustc 1.102.0-nightly (739adecd4 2026-11-24)` (`nightly-2026-11-25`) on Linux `x86_64-unknown-linux-gnu`.
- **Dependency footprints:** Measured with `cargo +1.100.0 metadata --filter-platform x86_64-unknown-linux-gnu --format-version 1` over resolved crate graphs on `2026-12-11` (excluding `tests/`, `benches/`, `examples/`, and `fuzz/` directories from `.rs` LOC and `unsafe` token counts). Unfiltered cross-platform metadata adds Windows/macOS platform crates (`windows-sys`, `winapi`) and inflates LOC figures substantially.
- **Multi-arch availability & revocation:** Grounded in live manifests (`static.rust-lang.org`, `leanprover/lean4` `v4.35.0` & `v4.36.0`), `github/docs@6c6156e2`, `theupdateframework/specification@e2bc7d83`, and local Cargo registry execution on `2026-12-11`.

## Findings

### 1. Empirical Crypto & Archive Verification Dependency Footprint Matrix

Basis: execution (`cargo +1.100.0 metadata --filter-platform x86_64-unknown-linux-gnu`, source tree scan across unpacked crates, `2026-12-11`) + source (`sigstore/sigstore-rs@7aea22aa`).

| Stack / Configuration (`x86_64-unknown-linux-gnu`) | Total Crates | `build.rs` | Proc-Macros | `*-sys` / `links` | C/H Files | Asm/Perl Files | `.rs` LOC | `unsafe` Tokens | Key Proc-Macros / Native Crates |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---|
| **A: 0-dep hand-rolled Sigstore v0.3** *(analytical)* | 0 | 0 | 0 | 0 | 0 | 0 | ~8k–15k est. | 0 possible | Unaudited custom P-384/P-256/Ed25519 + X.509/DER + RFC 3161 CMS + C2SP checkpoint + gzip/zstd (high crypto-audit & side-channel/parser-bug risk). |
| **B1: RustCrypto + archive (default features)** (`p384`, `p256`, `ecdsa`, `x509-cert`, `der`, `sha2`, `miniz_oxide`, `ruzstd`, `tar`) | **55** | 6 | **3** | 1 | 0 | 0 | **900,482** | **9,907** | `der_derive`, `tls_codec_derive`, `zeroize_derive`; `linux-raw-sys` + `rustix` (via `tar` default `xattr`). |
| **B2: Same crates, `--no-default-features` + `x509-cert/std`** | **46** | 5 | **3** | 0 | 0 | 0 | **332,542** | **1,135** | `der_derive`, `tls_codec_derive`, `zeroize_derive` (`x509-cert/std` re-pulls `tls_codec_derive` + `zeroize_derive`). |
| **B3: Same crates, `--no-default-features` (no `x509-cert/std`)** | **43** | 5 | **1** | 0 | 0 | 0 | **327,745** | **1,135** | `der_derive` (`x509-cert 0.2.5` unconditionally enables `der/derive` -> `syn`, `quote`, `proc-macro2`). |
| **B4: Drop `x509-cert`, use `der` (`oid`) directly (no-default-features)** | **33** | 3 | **0** | 0 | 0 | 0 | **255,375** | **1,041** | Zero proc-macros, zero C/asm (`build.rs`: `filetime`, `generic-array`, `libc`). |
| **C1: `ring 0.17.14`** | **8** | 2 | 0 | 1 | 47 | 128 | **178,919** | **1,207** | `ring` C + BoringSSL-derived Perl/asm (`build.rs`: `libc`, `ring`). |
| **C2: `aws-lc-rs 1.19.0`** | **13** | 3 | 0 | 2 | **892** | **1,067** | **578,160** | **12,646** | `aws-lc-sys` (AWS-LC C/asm, requires C compiler/cmake). |
| **C3: `sigstore 0.13` (`no-default-features`, `verify,rustls-tls`)** | **348** | **40** | **29** | **7** | **1,798** | **2,158** | **3,700,855** | **35,430** | Pulls `aws-lc-sys`, `aws-lc-fips-sys`, `ring`, `clang-sys`, `bindgen`, `tokio`, `prost`, `syn`, `serde_derive`. |
| **C4: `sigstore 0.13` (default features)** | **371** | **43** | **35** | **8** | **1,800** | **2,158** | **3,792,814** | **37,710** | Adds `openssl`, `reqwest`, `openidconnect`, `oci-client`, `tough`. |
| **Stack D (compact Ed25519): `ed25519-compact 2.6.1` (`default-features = false`)** | **1** | **0** | **0** | **0** | 0 | 0 | **6,479** | **1** | Pure-Rust, zero dependencies, zero proc-macros, zero `build.rs`. |
| **Stack D (dalek Ed25519): `ed25519-dalek 2.2.0` (`default-features = false`)** | **21** | 4 | **1** | 0 | 0 | 0 | **130,168** | **305** | `curve25519-dalek-derive` (`syn`, `quote`, `proc-macro2`). Default features: 32 crates / 318,168 LOC / 1,205 `unsafe`. |
| **Stack D (digest crate): `sha2 0.10.9` (`default-features = false`)** | **9** | 1 | **0** | 0 | 0 | 0 | **28,775** | **120** | `build.rs`: `generic-array` only. |
| **Stack D (split offline audit): 0-dep SHA-256 inside runtime TCB** | **0** | **0** | **0** | **0** | 0 | 0 | **~120** | **0** | Offline `cosign` / `gh attestation verify` / standalone auditor verifies Sigstore bundles; runtime verifier checks only pinned SHA-256 digests. |

#### Per-Crate Feature-Stripping Diagnostics (Stack B)

Basis: execution (`cargo +1.100.0 metadata --filter-platform x86_64-unknown-linux-gnu`).

- **`tar 0.4.46`:** Default features (`xattr`) = **9 crates, 700,402 LOC, 9,481 `unsafe`** (due to `rustix` + `linux-raw-sys`); `default-features = false` = **4 crates (`cfg-if`, `filetime`, `libc`, `tar`), 140,519 LOC, 845 `unsafe`**.
- **`x509-cert 0.2.5`:** Default = **16 crates, 3 proc-macros** (`der_derive`, `tls_codec_derive`, `zeroize_derive`); `default-features = false` = **12 crates, 1 proc-macro (`der_derive` -> `syn`, `quote`, `proc-macro2`)**.
- **`der 0.7.10`:** Default = **1 crate, 0 `build.rs`, 0 proc-macros, 0 `unsafe`, 11,433 LOC**; `features = ["oid"]` = **2 crates (`der`, `const-oid`), 16,666 LOC, 0 `unsafe`**.
- **`p384 0.13.1` / `p256 0.13.2`:** Default = 33 / 32 crates (`232k` / `221k` LOC, pulls `libc` via `getrandom`); `default-features = false, features = ["ecdsa", "sha384"|"sha256"]` = **26 crates each, 0 proc-macros, 1 `build.rs` (`generic-array`), 92,075 / 81,259 LOC, 153 `unsafe`**.
- **`miniz_oxide 0.8.9` (`with-alloc`)** = **2 crates (`adler2`, `miniz_oxide`), 0 `build.rs`, 7,390 LOC, 4 `unsafe`**. **`ruzstd 0.8.3`** (`default-features = false`) = **1 crate, 0 `build.rs`, 12,241 LOC, 39 `unsafe`** (default: 2 crates, 17,113 LOC).

---

### 2. Multi-Arch (`x86_64` + `aarch64`) Toolchain Availability and Real Cross-Host Reproducible Builds

#### 2.1 Multi-Arch Toolchain Availability & Historical Nightly Retention

Basis: execution (live manifest inspection on `2026-12-11` against `static.rust-lang.org`, `leanprover/lean4`, `ammkrn/nanoda_lib`, and `github/docs@6c6156e2`).

| Component / Infrastructure | `x86_64-unknown-linux-gnu` | `aarch64-unknown-linux-gnu` | `aarch64-unknown-linux-musl` | Primary Evidence & Caveats |
|---|---|---|---|---|
| **Rust `rustc`, `rustc-dev`, `rust-std`, `llvm-tools-preview`, `cargo`** (`1.100.0` & `nightly-2026-11-25`) | **Available** | **Available** | **Available** (all 5 components `available = true` in TOML) | `channel-rust-1.100.0.toml` & `2026-11-25/channel-rust-nightly.toml`. Also available for `x86_64-unknown-linux-musl` and `aarch64-apple-darwin`. |
| **Rust historical nightly retention & PGP `.asc` signatures** | **Retained (`2020-01-01`..`2026-11-25` HTTP 200)** | Same | Same | `static.rust-lang.org/dist/{2020,2023,2024,2025}-01-01/channel-rust-nightly.toml.sha256` and `2026-11-25/channel-rust-nightly.toml{.toml,.sha256,.asc}` all return HTTP 200. `.asc` is signed with Rust's RSA-4096 key (`85AB96E6FA1BE5FE`, SHA-512), enabling independent offline GPG/Sequoia verification even though `rustup >= 1.26.0` dropped GPG verification. |
| **Lean 4 (`leanprover/lean4` `v4.35.0` & `v4.36.0`) + bundled `leanexport`** | **Available** (`lean-4.35.0-linux.tar.zst`, `594.5 MiB`) | **Available** (`lean-4.35.0-linux_aarch64.tar.zst`, `594.9 MiB`) | N/A (glibc tarballs only) | `src/LeanExport.lean` is built in-tree (`bin/leanexport` ships inside Lean 4 tarballs). Releases have `"immutable": false` and zero upstream signatures/attestations; pin exact SHA-256 digests (`v4.35.0` `linux`: `7289597a...`; `linux_aarch64`: `c8f0f8a3...`). |
| **External Lean checkers (`nanoda_lib` / `nanoda_bin`, `con-ron`)** | Built from pure Rust source | Built from pure Rust source | Cross-compilable pure Rust | `ammkrn/nanoda_lib@7aa17cf6d5ac` has pure Rust dependencies (`indexmap`, `rustc-hash`, `num-bigint`) with no prebuilt release binaries (`v0.3.1`/`v0.3.2` assets empty); `con-ron` is likewise built from Rust source rather than platform-locked prebuilts. |
| **GitHub-hosted ARM64 Linux runners** | `ubuntu-24.04` | **`ubuntu-24.04-arm`**, `ubuntu-22.04-arm`, `ubuntu-26.04-arm` | Build via `cross`/musl on `ubuntu-24.04-arm` | `github/docs@6c6156e2` (`supported-github-runners.md:49-53,143-147`): standard `arm64` Linux runners are available for both public and private/internal repositories. |

#### 2.2 Real Cross-Directory Bit-for-Bit Reproducibility Ablation (`rustc 1.100.0` & `1.102.0-nightly`)

Basis: execution (`support/probe_repro_yank_and_toolchains.py`, `2026-12-11`), compiling across two completely different absolute host paths (`.../a/ws` vs `.../beta_very_long_different_host_dir_name/ws`), different `TZ` (`UTC` vs `America/New_York`), `USER`/`LOGNAME`, `SOURCE_DATE_EPOCH` (`1700000000` vs `1790000000`), and `-j 1` vs `-j 8` with `CARGO_INCREMENTAL=0`:

- **Flag stabilization change (`rustc 1.100.0` & `1.102.0-nightly`):** `--remap-path-scope=<macro,diagnostics,debuginfo,coverage,object,all>` is a **stable** top-level `rustc` flag on both `1.100.0` and `nightly-2026-11-25`. Passing the legacy unstable spelling `-Zremap-path-scope=all` now fails immediately with `error: unknown unstable option: remap-path-scope`. `-Zremap-cwd-prefix=/src` remains nightly-only.

| Scenario (App + Local Path Dependency `localdep`, Varying Dir/TZ/User/SDE/Jobs) | `rustc 1.100.0` Binary Equal? | `rustc 1.102.0-nightly` Binary Equal? | Deterministic `tar \| gzip -n` Equal? | Raw `tar -czf` Equal? | Root Cause of Any Divergence |
|---|---|---|---|---|---|
| **Standalone single-crate binary** (`--remap-path-prefix`, `-C debuginfo=0`, `-C strip=symbols`, `-Clink-arg=-Wl,--build-id=none`, `-C codegen-units=1`) | **YES** (`d6217cb7...`) | **YES** (`b6294e85...`) | **YES** | **NO** | Raw `tar -czf` embeds gzip header timestamps, file mtimes, and UID/GID. |
| **Workspace + path dep: default unhardened (`-C debuginfo=2 -C strip=none`)** | **NO** | **NO** | **NO** | **NO** | Leaks absolute host path into DWARF (`leaks_ws_path: true`) and produces distinct GNU Build IDs. |
| **Workspace + path dep: `-C debuginfo=2` + `--remap-path-prefix` (and `-Zremap-cwd-prefix` on nightly)** | **NO** | **NO** | **NO** | **NO** | Even with zero path string leaks (`leaks_ws_path: false`), unstripped `.symtab`/DWARF retains differing Cargo `-C metadata=<hash>` symbol suffixes (`17h<hash>E`). |
| **Workspace + path dep: hardened (`--remap-path-prefix`, `--remap-path-scope=all`, `-C debuginfo=0`, `-C strip=symbols`, `-Wl,--build-id=none`, `-C codegen-units=1`) with `lto = "thin"` or `lto = "fat"`** | **NO (path-hash-dependent)** *(16-byte `.text` shift)* | **YES** (`f8d5fa90...`) | Matches binary | **NO** | Cargo hashes absolute path-dep directories and `RUSTFLAGS` into `-C metadata=` (`6e132b85...` vs `48cd2832...`), changing mangled symbol names. Under LTO (`thin`/`fat`) on `1.100.0`, symbol-hash sort order can shift `.text` by 16 bytes (`0x3a7e5` vs `0x3a7f5`) despite zero string diffs (while other random directory pairs may coincidentally preserve sort order). |
| **Workspace + path dep: hardened with `lto = false`** | **YES** (`a110d8c4...`) | **YES** | **YES** | **NO** | Disabling cross-crate LTO avoids symbol-hash-order layout perturbation across differing `-C metadata` hashes. |
| **Workspace + path dep: hardened, omitting `-C strip=symbols` (`-C debuginfo=0 -C strip=none`)** | **NO** | **NO** | **NO** | **NO** | Leaving `.symtab`/`.strtab` unstripped exposes differing `-C metadata=` symbol suffixes (`17h<hash>E`) whenever build paths or `RUSTFLAGS` differ. |
| **`cargo package` `.crate` tarball** (varying dir, source mtimes `1700000000` vs `1790000000`, `TZ`, `USER`, `SOURCE_DATE_EPOCH`) | **YES** (`ba776f64...`) | **YES** (`ba776f64...`) | N/A | N/A | Cargo normalizes `.crate` tar/gzip headers deterministically across both toolchains (producing the exact same SHA-256 across `1.100.0` and `1.102.0-nightly`). |

**Operational takeaway for cross-host LTO reproducibility:** Passing `--remap-path-prefix=<host_dir>=/src` is necessary to scrub paths from strings/macros, **but** because Cargo hashes both path-dep paths and `RUSTFLAGS` into `-C metadata=`, guaranteed bit-for-bit reproducibility with LTO (`thin`/`fat`) across independent builders requires either (1) building inside a **canonical mount path** (e.g., `/src` inside a container/chroot so `RUSTFLAGS` and `-C metadata` are identical across hosts), or (2) disabling LTO (`lto = false`) alongside `-C strip=symbols -C debuginfo=0 -C codegen-units=1 -Clink-arg=-Wl,--build-id=none`. Omitting `-Wl,--build-id=none` preserves a deterministic `NT_GNU_BUILD_ID` hash *only* when all input object sections are already identical; any upstream `.symtab`/metadata mismatch immediately changes Build ID.

---

### 3. Emergency Revocation, `cargo yank`, Immutable Releases, Anti-Freeze, and Break-Glass Recovery

#### 3.1 Empirical `cargo yank` and `cargo package --list` Lockfile Behavior

Basis: execution (`support/probe_repro_yank_and_toolchains.py`, local Git-index Cargo registry with `cargo +1.100.0`, `2026-12-11`).

| Test Case (`cargo +1.100.0`) | Exit Code | Observed Behavior & Revocation Implication |
|---|---|---|
| **Existing `Cargo.lock` build after yank (`cargo check --locked`)** | **`0` (PASS)** | Cargo continues resolving and compiling yanked versions pinned in an existing `Cargo.lock`. `cargo yank` does **not** break or alert existing locked builds. |
| **Fresh dependency resolution after yank (no `Cargo.lock`)** | **`101` (FAIL)** | `error: failed to select a version ... version 0.1.0 is yanked`. Blocks new dependents from selecting the yanked release. |
| **`cargo install --version =0.1.0` on yanked crate (with OR without `--locked`)** | **`101` (FAIL)** | `error: cannot install package 'yankee', it has been yanked from registry ...`. Even exact `=X.Y.Z` pins with `--locked` fail for fresh top-level CLI installs. |
| **`cargo package --list` lockfile inclusion (`[[bin]]` AND `[lib]`-only crates)** | **`0` (PASS)** | In Cargo `1.100.0` (since Cargo 1.84+), `cargo package --list` includes `Cargo.lock` for **both** `bin_crate` and `lib_crate` when a lockfile is present — superseding pre-1.84 behavior where `[lib]`-only crates excluded `Cargo.lock`. |

#### 3.2 Immutable Releases, GHCR Digest Retention, Anti-Freeze Controls, and Break-Glass Deadlocks

Basis: normative documentation (`github/docs@6c6156e2`: `deleting-and-restoring-a-package.md`, `working-with-the-container-registry.md`, `immutable-releases.md`; `theupdateframework/specification@e2bc7d83`) + derived synthesis.

- **GitHub Immutable Releases permanence:** Once published, an Immutable Release permanently locks assets against deletion/modification and locks the Git tag against move/delete/reuse (even if the release or entire repository is deleted and recreated). Emergency revocation therefore **cannot** delete or overwrite a compromised immutable release — revocation must be out-of-band (marking the release notes/pre-release warning, publishing a superseding patched version, yanking on `crates.io`, and updating a consumer-checked revocation feed).
- **GHCR tag deletion vs. digest retention (`deleting-and-restoring-a-package.md:23-31`, `working-with-the-container-registry.md:97-150`):**
  - Moving or deleting a mutable OCI tag (`:v1.2.3`) does **not** invalidate consumers pinned to the immutable manifest digest (`@sha256:...`), which remains pullable as an untagged package version unless that specific version digest is explicitly deleted.
  - Critically, GitHub **prohibits deleting any public GHCR package or package version with >5,000 downloads** via UI/API (requiring GitHub Support intervention). Digest-pinned OCI consumers therefore cannot rely on GHCR deletion as an emergency kill switch.
- **Anti-freeze comparison for consumer revocation checks:**

| Revocation / Freshness Mechanism | Defends Against Freeze / Replay Attack? | Offline / Air-Gapped Behavior | Operational Burden |
|---|---|---|---|
| **TUF (`timestamp.json` + `snapshot.json` short expiry, e.g., 1–7 days)** | **Yes.** Compromised mirror/MITM cannot replay stale `revoked` metadata past `timestamp.expires` without online timestamp key. | Fails closed once `timestamp.expires` elapses (intentional freshness guarantee). | Requires automated signing job (e.g., scheduled workflow or KMS/HSM online role) refreshing `timestamp`/`snapshot` before expiry. |
| **Static `revoked-releases.toml` on `origin/main`** | **No.** A network attacker or mirror serving a stale commit of `origin/main` freezes the verifier on an empty/old revocation list indefinitely unless paired with a signed freshness bound. | Works offline, but provides zero freeze protection. | Minimal (PR merge to `main`), auditable in Git history. |
| **RustSec Advisory DB (`rustsec/advisory-db` + `cargo-audit` / `cargo-deny`)** | **Weak / Best-effort.** Relies on HTTPS fetch of GitHub repo HEAD (no TUF expiry); only alerts consumers who actively run `cargo-audit`/`cargo-deny` in CI. | Stale local clone silently misses new advisories. | Low (submit advisory PR to RustSec); covers transitive Rust crates automatically. |

- **Break-glass deadlock recovery (`prevent_self_review`, gatekeeper bugs, and maintainer unavailability):**
  - **Self-approval deadlock under `prevent_self_review: true`:** When a Deployment Environment has `prevent_self_review: true` and `can_admins_bypass: false`, if only 1 human maintainer is reachable (others OOO/offboarded), that maintainer cannot approve their own triggered release run. Mitigation: maintain **>=3 active reviewers** (up to GitHub's 6-reviewer Environment cap) or an org team in `required_reviewers`, plus a documented org-owner break-glass rotation procedure (since Org Owners can update org rulesets and repo admins can edit repo Environment reviewers with audit-log visibility).
  - **Self-hosted gatekeeper / `prev_tag` / epoch deadlock:** If a release workflow verifies the *new* release using the *previous* release's verifier binary (or enforces a strict monotonic `tcb_epoch` / `prev_tag` chain), a bug in release `N` (e.g., rejecting valid `N+1` artifacts or breaking after a toolchain update) permanently deadlocks automated release `N+1`. Mitigation: separate the **emergency break-glass workflow** (or explicit `break_glass_reason` / pinned fallback verifier digest gated by a dedicated 2-person Environment + org-owner approval and immutable audit trail) from normal monotonic releases, and test recovery periodically via dry-run tags rather than discovering deadlocks during an active security incident.

## Boundaries

- **Linker uniformity (`not examined` across `ld.bfd` vs `lld` vs `mold` individually):** Local reproducibility ablations ran through the host's configured Cargo wrapper (using `mold` on Linux `x86_64`); whether GNU `ld.bfd` or `lld` shifts `.text` identically under `rustc 1.100.0` LTO + differing `-C metadata` hashes was not separately ablated, though the underlying cause (differing Cargo `-C metadata` hashes embedded into mangled symbol names) is linker-independent.
- **Cross-architecture host execution (`not examined` natively on `aarch64`):** Multi-arch `aarch64` availability was verified from upstream release manifests (`static.rust-lang.org`, `leanprover/lean4`, `github/docs`), not by compiling and running the reproducibility probe natively on an `aarch64` host.
- **Cross-host bit-for-bit equality across differing OS/glibc versions (`known not to apply` without musl or hermetic sysroot):** Dynamic glibc binaries compiled against different host `crt1.o`/`libc` versions will not match bit-for-bit across differing Linux distributions unless built inside a pinned container image or against a pinned `musl` sysroot.
- **Stack A (0-dep hand-rolled Sigstore v0.3) LOC (`derived` estimate):** Stack A was not implemented from scratch; its ~8k–15k LOC range is an engineering estimate derived from the minimal scope of P-256/P-384/Ed25519 + SHA-256/384/512 + X.509/ASN.1 DER + RFC 3161 CMS + C2SP checkpoint + gzip/zstd parsers.
- **Private GHCR packages (`known not to apply` to the 5,000-download deletion lock):** GitHub's 5,000-download deletion restriction applies to public packages (`deleting-and-restoring-a-package.md:25-30`); private packages have different deletion rules.

## Evidence

All primary sources and local executions were acquired on `2026-12-11`:

1. **Self-contained runnable probe:** [`support/probe_repro_yank_and_toolchains.py`](support/probe_repro_yank_and_toolchains.py) (reproduces cross-dir binary & `.crate` reproducibility ablations, local Git-index `cargo yank` semantics, `cargo package --list` lockfile inclusion, and optional `--live-toolchains` checks).
2. **Dependency footprint measurements (`2026-12-11`):** `cargo +1.100.0 metadata --filter-platform x86_64-unknown-linux-gnu --format-version 1` across 27 isolated package configurations covering Stack B variants, per-crate Stack B ablations, Stack C (`ring@0.17.14`, `aws-lc-rs@1.19.0`, `sigstore@0.13`), and Stack D (`ed25519-compact@2.6.1`, `ed25519-dalek@2.2.0`, `sha2@0.10.9`). Cross-checked against `sigstore/sigstore-rs@7aea22aa7bfab5d4fa0c910871d3d4297e9c677a:Cargo.toml`.
3. **Reproducible build ablations (`2026-12-11`):** Executed on `rustc 1.100.0 (0ef1bc386 2026-11-09)` and `rustc 1.102.0-nightly (739adecd4 2026-11-24)` across differing host directories, `TZ`, `USER`, `SOURCE_DATE_EPOCH`, file mtimes, and `-j 1` vs `-j 8`, inspecting ELF sections (`readelf -S`, `readelf -n`), `strings`, and Cargo `-v` `-C metadata=` flags.
4. **Multi-arch & upstream release manifests (`2026-12-11`):**
   - `https://static.rust-lang.org/dist/channel-rust-1.100.0.toml` and `https://static.rust-lang.org/dist/2026-11-25/channel-rust-nightly.toml{.asc,.sha256}` (`gpg --list-packets`: RSA-4096 key ID `85AB96E6FA1BE5FE`, digest algo 10 SHA-512); historical HTTP 200 checks for `2020-01-01`, `2023-01-01`, `2024-01-01`, `2025-01-01`.
   - `leanprover/lean4` releases `v4.35.0` (`lean-4.35.0-linux.tar.zst` `sha256:7289597a...`, `lean-4.35.0-linux_aarch64.tar.zst` `sha256:c8f0f8a3...`) and `v4.36.0` (`lean-4.36.0-linux_aarch64.tar.zst` `sha256:35471998...`); `src/LeanExport.lean` in-tree search.
   - `ammkrn/nanoda_lib@7aa17cf6d5ac:Cargo.toml` and GitHub releases API.
   - `github/docs@6c6156e23d1f3cd3a4425a4d1b0575c101895c78`: `data/reusables/actions/supported-github-runners.md`, `content/packages/learn-github-packages/deleting-and-restoring-a-package.md`, `content/packages/working-with-a-github-packages-registry/working-with-the-container-registry.md`.
   - `theupdateframework/specification@e2bc7d83d0740aaae8dd7133dd4f237ce3d86b16`.

## Revalidation

Run the packaged probe on both stable and nightly Rust toolchains (optionally adding `--live-toolchains` to re-check `static.rust-lang.org`):

```bash
python3 -B reports/tcb-crypto-dependency-footprints-reproducible-multiarch-builds-and-revocation-lifecycle/support/probe_repro_yank_and_toolchains.py --toolchain 1.100.0
python3 -B reports/tcb-crypto-dependency-footprints-reproducible-multiarch-builds-and-revocation-lifecycle/support/probe_repro_yank_and_toolchains.py --toolchain nightly-2026-11-25 --live-toolchains
```

Expected: exits `0` with `[PASS]`, asserting `hardened_no_lto.equal_bin == true`, `equal_det_tar == true`, `equal_raw_tar == false`, `cargo_package_crate_equal == true`, `existing_lockfile_post_yank_rc == 0`, `fresh_resolve_post_yank_rc != 0`, `cargo_install_locked_exact_yanked_rc != 0`, and `includes_cargo_lock == true` for both `bin_crate` and `lib_crate`. Re-measure dependency footprints via `cargo metadata --filter-platform x86_64-unknown-linux-gnu` whenever upgrading `x509-cert`, `tar`, `sigstore`, or `ed25519-*` major versions.
